module

public import PaperLib.Geometry.Polygon.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace

import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Euclidean Polygonal Linkages, Metric Necessity, and Planar Side-Length Realization

This module develops the weak and strict polygon inequality predicates, metric and strictly convex
necessity for polygon edge lengths, admissible chord-length contraction, and constructive planar
Euclidean realization of closed polygonal linkages on top of `PaperLib.Geometry.Polygon.Basic`:

* **Weak and strict polygon inequalities**: `PaperLib.Polygon.HasPolygonInequality` and
  `PaperLib.Polygon.HasStrictPolygonInequality` on `a : Fin k → ℝ`, equivalence with deleted-sum
  bounds `a i ≤ ∑ j ∈ Finset.univ.erase i, a j` (resp. `<`), invariance under arbitrary index
  bijections `Fin m ≃ Fin k`, positive scalar homogeneity, and low-order degeneracy for `k ≤ 2`.
* **Metric and strictly convex necessity**: `PaperLib.Polygon.hasPolygonInequality_edgeLength` in
  arbitrary pseudometric spaces, together with
  `PaperLib.Polygon.hasStrictPolygonInequality_edgeLength_of_strictConvexSpace` and
  `PaperLib.Polygon.hasStrictPolygonInequality_edgeLength` showing that nondegenerate edges and a
  non-collinear vertex set in a strictly convex real normed torsor (in particular,
  `EuclideanSpace ℝ (Fin 2)`) force
  `PaperLib.Polygon.HasStrictPolygonInequality poly.edgeLength`.
* **Planar triangle completion and admissible chord-length selection**:
  `PaperLib.Polygon.exists_planar_triangle_completion` and
  `PaperLib.Polygon.exists_planar_strict_triangle_completion` via an explicit planar orthonormal
  frame and Heron's factorization, together with the weak and strict chord-interval bounds
  `PaperLib.Polygon.max_abs_sub_le_min_add_prefixSum` and
  `PaperLib.Polygon.max_abs_sub_lt_min_add_prefixSum` and edge-contraction theorems
  `PaperLib.Polygon.hasPolygonInequality_contract_of_mem_Icc`,
  `PaperLib.Polygon.hasStrictPolygonInequality_contract_of_mem_Ioo`, and
  `PaperLib.Polygon.hasStrictPolygonInequality_contract_midpoint` for `2 ≤ m`.
* **Planar Euclidean realization for `3 ≤ k`**:
  `PaperLib.Polygon.exists_planar_edgeLength_eq_iff` and
  `PaperLib.Polygon.exists_planar_strict_edgeLength_eq_iff`, constructively realizing every weak
  (resp. strict) polygon-inequality tuple `a : Fin k → ℝ` (`3 ≤ k`) as the edge-length vector of a
  planar (resp. nondegenerate, non-collinear planar) `k`-gon in `EuclideanSpace ℝ (Fin 2)`.

## Main definitions

* `PaperLib.Polygon.HasPolygonInequality`: weak polygon inequality predicate on `a : Fin k → ℝ`.
* `PaperLib.Polygon.HasStrictPolygonInequality`: strict polygon inequality predicate on
  `a : Fin k → ℝ`.

## Main results

* `PaperLib.Polygon.hasPolygonInequality_iff_le_sum_erase`,
  `PaperLib.Polygon.hasPolygonInequality_comp_equiv`,
  `PaperLib.Polygon.hasStrictPolygonInequality_iff_lt_sum_erase`,
  `PaperLib.Polygon.hasStrictPolygonInequality_comp_equiv`,
  `PaperLib.Polygon.HasStrictPolygonInequality.hasPolygonInequality`,
  `PaperLib.Polygon.HasStrictPolygonInequality.three_le`: weak and strict polygon inequality
  structural API.
* `PaperLib.Polygon.hasPolygonInequality_edgeLength`,
  `PaperLib.Polygon.hasStrictPolygonInequality_edgeLength_of_strictConvexSpace`,
  `PaperLib.Polygon.hasStrictPolygonInequality_edgeLength`: metric and strictly convex necessity.
* `PaperLib.Polygon.exists_planar_triangle_completion`,
  `PaperLib.Polygon.exists_planar_strict_triangle_completion`: planar triangle completion from
  prescribed base endpoints.
* `PaperLib.Polygon.max_abs_sub_le_min_add_prefixSum`,
  `PaperLib.Polygon.hasPolygonInequality_contract_of_mem_Icc`,
  `PaperLib.Polygon.max_abs_sub_lt_min_add_prefixSum`,
  `PaperLib.Polygon.hasStrictPolygonInequality_contract_of_mem_Ioo`,
  `PaperLib.Polygon.hasStrictPolygonInequality_contract_midpoint`: admissible chord-length
  intervals and edge contraction (`2 ≤ m`).
* `PaperLib.Polygon.exists_planar_edgeLength_eq_iff`,
  `PaperLib.Polygon.exists_planar_strict_edgeLength_eq_iff`: planar Euclidean side-length
  realization (`3 ≤ k`).

## References

* M. Kapovich and J. J. Millson, *On the moduli space of polygons in the Euclidean plane*, Journal
  of Differential Geometry 42 (1995), no. 1, 133–164, DOI `10.4310/jdg/1214457034`.
* E. D. Demaine and J. O'Rourke, *Geometric Folding Algorithms: Linkages, Origami, Polyhedra*,
  Cambridge University Press, 2007, DOI `10.1017/cbo9780511735172`.
* R. Connelly, E. D. Demaine, and G. Rote, *Blowing Up Polygonal Linkages*, Discrete &
  Computational Geometry (2003), DOI `10.1007/s00454-003-0006-7`.
* M. Berger, *Geometry I*, Springer, 1987, ISBN `978-3-540-11658-5`,
  DOI `10.1007/978-3-540-93815-6`.
* Julian Kern, *Computer-aided solution to the $k$-bonacci pick-up sticks problem*,
  arXiv:2508.07943 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polygon

/-! ### Weak and strict polygon inequalities -/

section PolygonInequality

variable {m k : ℕ}

/-- A real `k`-tuple `a : Fin k → ℝ` satisfies the **weak polygon inequality** (or **polygon
inequality**) if every entry is nonnegative and twice each entry is at most the total sum
`∑ j, a j`. -/
def HasPolygonInequality (a : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∀ i, 2 * a i ≤ ∑ j, a j

/-- Definitional unfolding of `PaperLib.Polygon.HasPolygonInequality`. -/
theorem hasPolygonInequality_def (a : Fin k → ℝ) :
    HasPolygonInequality a = ((∀ i, 0 ≤ a i) ∧ ∀ i, 2 * a i ≤ ∑ j, a j) := by rfl

/-- Characterization of `PaperLib.Polygon.HasPolygonInequality` by entrywise nonnegativity and the
perimeter bound `2 * a i ≤ ∑ j, a j`. -/
@[grind =]
theorem hasPolygonInequality_iff {a : Fin k → ℝ} :
    HasPolygonInequality a ↔ (∀ i, 0 ≤ a i) ∧ ∀ i, 2 * a i ≤ ∑ j, a j := by exact Iff.rfl

/-- Every entry of a tuple satisfying `PaperLib.Polygon.HasPolygonInequality` is nonnegative. -/
theorem HasPolygonInequality.nonneg {a : Fin k → ℝ} (h : HasPolygonInequality a) (i : Fin k) :
    0 ≤ a i := h.1 i

/-- Twice any entry of a tuple satisfying `PaperLib.Polygon.HasPolygonInequality` is at most the
sum. -/
theorem HasPolygonInequality.two_mul_le_sum {a : Fin k → ℝ} (h : HasPolygonInequality a)
    (i : Fin k) : 2 * a i ≤ ∑ j, a j := h.2 i

/-- Deleted-sum characterization of `PaperLib.Polygon.HasPolygonInequality`: each entry is
nonnegative and at most the sum of all other entries. -/
theorem hasPolygonInequality_iff_le_sum_erase {a : Fin k → ℝ} :
    HasPolygonInequality a ↔
      (∀ i, 0 ≤ a i) ∧ ∀ i, a i ≤ ∑ j ∈ Finset.univ.erase i, a j := by
  rw [hasPolygonInequality_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  have hsum : ∑ j : Fin k, a j = a i + ∑ j ∈ Finset.univ.erase i, a j :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm
  rw [hsum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Each entry of a tuple satisfying `PaperLib.Polygon.HasPolygonInequality` is bounded above by
the sum of the remaining entries. -/
theorem HasPolygonInequality.le_sum_erase {a : Fin k → ℝ} (h : HasPolygonInequality a)
    (i : Fin k) : a i ≤ ∑ j ∈ Finset.univ.erase i, a j :=
  (hasPolygonInequality_iff_le_sum_erase.mp h).2 i

/-- `PaperLib.Polygon.HasPolygonInequality` is invariant under reindexing by any equivalence
`e : Fin m ≃ Fin k`. -/
@[simp, grind =]
theorem hasPolygonInequality_comp_equiv (a : Fin k → ℝ) (e : Fin m ≃ Fin k) :
    HasPolygonInequality (a ∘ e) ↔ HasPolygonInequality a := by
  simp only [hasPolygonInequality_def, Function.comp_apply, Equiv.sum_comp e a]
  exact and_congr ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩
    ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩

/-- Nonnegative scalar multiplication preserves `PaperLib.Polygon.HasPolygonInequality`. -/
theorem HasPolygonInequality.smul {a : Fin k → ℝ} (h : HasPolygonInequality a) {c : ℝ}
    (hc : 0 ≤ c) : HasPolygonInequality (c • a) := by
  refine ⟨fun i ↦ mul_nonneg hc (h.1 i), fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  nlinarith [h.2 i]

/-- A `1`-tuple `a : Fin 1 → ℝ` satisfies `PaperLib.Polygon.HasPolygonInequality` iff `a 0 = 0`. -/
theorem hasPolygonInequality_one_iff {a : Fin 1 → ℝ} :
    HasPolygonInequality a ↔ a 0 = 0 := by
  rw [hasPolygonInequality_iff]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one]
  exact ⟨fun ⟨h0, h2⟩ ↦ by linarith [h0, h2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- A `2`-tuple `a : Fin 2 → ℝ` satisfies `PaperLib.Polygon.HasPolygonInequality` if and only if
`0 ≤ a 0` and `a 0 = a 1`. -/
theorem hasPolygonInequality_two_iff {a : Fin 2 → ℝ} :
    HasPolygonInequality a ↔ 0 ≤ a 0 ∧ a 0 = a 1 := by
  rw [hasPolygonInequality_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two]
  exact ⟨fun ⟨⟨h0, _⟩, h20, h21⟩ ↦ ⟨h0, by linarith [h20, h21]⟩,
    fun ⟨h0, heq⟩ ↦ ⟨⟨h0, heq ▸ h0⟩, by linarith, by linarith⟩⟩

/-- A real `k`-tuple `a : Fin k → ℝ` satisfies the **strict polygon inequality** if every entry is
strictly positive and twice each entry is strictly less than the total sum `∑ j, a j`. -/
def HasStrictPolygonInequality (a : Fin k → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ i, 2 * a i < ∑ j, a j

/-- Definitional unfolding of `PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_def (a : Fin k → ℝ) :
    HasStrictPolygonInequality a = ((∀ i, 0 < a i) ∧ ∀ i, 2 * a i < ∑ j, a j) := by rfl

/-- Characterization of `PaperLib.Polygon.HasStrictPolygonInequality` by entrywise strict
positivity and the strict perimeter bound `2 * a i < ∑ j, a j`. -/
@[grind =]
theorem hasStrictPolygonInequality_iff {a : Fin k → ℝ} :
    HasStrictPolygonInequality a ↔ (∀ i, 0 < a i) ∧ ∀ i, 2 * a i < ∑ j, a j := by exact Iff.rfl

/-- Every entry of a tuple satisfying `PaperLib.Polygon.HasStrictPolygonInequality` is strictly
positive. -/
theorem HasStrictPolygonInequality.pos {a : Fin k → ℝ} (h : HasStrictPolygonInequality a)
    (i : Fin k) : 0 < a i := h.1 i

/-- Twice any entry of a tuple satisfying `PaperLib.Polygon.HasStrictPolygonInequality` is strictly
less than the total sum. -/
theorem HasStrictPolygonInequality.two_mul_lt_sum {a : Fin k → ℝ}
    (h : HasStrictPolygonInequality a) (i : Fin k) : 2 * a i < ∑ j, a j := h.2 i

/-- Deleted-sum characterization of `PaperLib.Polygon.HasStrictPolygonInequality`: each entry is
strictly positive and strictly less than the sum of all other entries. -/
theorem hasStrictPolygonInequality_iff_lt_sum_erase {a : Fin k → ℝ} :
    HasStrictPolygonInequality a ↔
      (∀ i, 0 < a i) ∧ ∀ i, a i < ∑ j ∈ Finset.univ.erase i, a j := by
  rw [hasStrictPolygonInequality_iff]
  refine and_congr_right' (forall_congr' fun i ↦ ?_)
  have hsum : ∑ j : Fin k, a j = a i + ∑ j ∈ Finset.univ.erase i, a j :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm
  rw [hsum]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Each entry of a tuple satisfying `PaperLib.Polygon.HasStrictPolygonInequality` is strictly less
than the sum of the remaining entries. -/
theorem HasStrictPolygonInequality.lt_sum_erase {a : Fin k → ℝ} (h : HasStrictPolygonInequality a)
    (i : Fin k) : a i < ∑ j ∈ Finset.univ.erase i, a j :=
  (hasStrictPolygonInequality_iff_lt_sum_erase.mp h).2 i

/-- `PaperLib.Polygon.HasStrictPolygonInequality` is invariant under reindexing by any equivalence
`e : Fin m ≃ Fin k`. -/
@[simp, grind =]
theorem hasStrictPolygonInequality_comp_equiv (a : Fin k → ℝ) (e : Fin m ≃ Fin k) :
    HasStrictPolygonInequality (a ∘ e) ↔ HasStrictPolygonInequality a := by
  simp only [hasStrictPolygonInequality_def, Function.comp_apply, Equiv.sum_comp e a]
  exact and_congr ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩
    ⟨fun h j ↦ by simpa using h (e.symm j), fun h i ↦ h (e i)⟩

/-- Every tuple satisfying `PaperLib.Polygon.HasStrictPolygonInequality` also satisfies
`PaperLib.Polygon.HasPolygonInequality`. -/
theorem HasStrictPolygonInequality.hasPolygonInequality {a : Fin k → ℝ}
    (h : HasStrictPolygonInequality a) : HasPolygonInequality a :=
  ⟨fun i ↦ (h.1 i).le, fun i ↦ (h.2 i).le⟩

/-- Positive scalar multiplication preserves and reflects
`PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_smul_iff {a : Fin k → ℝ} {c : ℝ} (hc : 0 < c) :
    HasStrictPolygonInequality (c • a) ↔ HasStrictPolygonInequality a := by
  simp only [hasStrictPolygonInequality_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  refine and_congr (forall_congr' fun i ↦ mul_pos_iff_of_pos_left hc) (forall_congr' fun i ↦ ?_)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Any nonempty tuple (`[NeZero k]`) satisfying `PaperLib.Polygon.HasStrictPolygonInequality` has
at least `3` entries. -/
theorem HasStrictPolygonInequality.three_le [NeZero k] {a : Fin k → ℝ}
    (h : HasStrictPolygonInequality a) : 3 ≤ k := by
  by_contra hlt
  have hk0 : k ≠ 0 := NeZero.ne k
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · have hpos := h.1 0
    have hsum := h.2 0
    rw [Fin.sum_univ_one] at hsum
    linarith
  · have hsum0 := h.2 0
    have hsum1 := h.2 1
    rw [Fin.sum_univ_two] at hsum0 hsum1
    linarith

end PolygonInequality

/-! ### Metric and strictly convex necessity -/

section MetricNecessity

/-- In any pseudometric space, the edge-length tuple of a polygon satisfies
`PaperLib.Polygon.HasPolygonInequality`. -/
theorem hasPolygonInequality_edgeLength {P : Type*} [PseudoMetricSpace P] {k : ℕ}
    (poly : Polygon P k) : HasPolygonInequality poly.edgeLength :=
  ⟨poly.edgeLength_nonneg, fun i ↦ by
    rw [← poly.perimeter_def]
    exact poly.two_mul_edgeLength_le_perimeter i⟩

private lemma vertexSet_iterate_rotate {P : Type*} {k : ℕ} (s : ℕ) (poly : Polygon P k) :
    ((Polygon.rotate)^[s] poly).vertexSet = poly.vertexSet := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', Polygon.vertexSet_rotate, ih]

private lemma perimeter_iterate_rotate {P : Type*} [PseudoMetricSpace P] {k : ℕ} (s : ℕ)
    (poly : Polygon P k) :
    ((Polygon.rotate)^[s] poly).perimeter = poly.perimeter := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', Polygon.perimeter_rotate, ih]

private lemma edgeLength_iterate_rotate {P : Type*} [PseudoMetricSpace P] {k : ℕ} (s : ℕ)
    (poly : Polygon P k) (j : Fin k) :
    ((Polygon.rotate)^[s] poly).edgeLength j = poly.edgeLength ((finRotate k)^[s] j) := by
  induction s generalizing j with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Polygon.edgeLength_rotate, ih, ← Function.iterate_succ_apply]

private lemma iterate_finRotate_last_eq {m : ℕ} (i : Fin (m + 1)) :
    (finRotate (m + 1))^[i.val + 1] (Fin.last m) = i := by
  have hpow : ∀ s : ℕ, (finRotate (m + 1))^[s] (Fin.last m) =
      (finRotate (m + 1) ^ s) (Fin.last m) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]
  ext
  rw [hpow, Fin.coe_finRotate_pow, Fin.val_last,
    show m + (i.val + 1) = i.val + (m + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma dist_le_sum_castSucc {P : Type*} [PseudoMetricSpace P] :
    ∀ {m : ℕ} (q : Fin (m + 1) → P),
      dist (q 0) (q (Fin.last m)) ≤ ∑ j : Fin m, dist (q j.castSucc) (q j.succ)
  | 0, q => by simp
  | m + 1, q => by
    rw [Fin.sum_univ_castSucc]
    have hsum_eq : ∑ i : Fin m, dist (q i.castSucc.castSucc) (q i.castSucc.succ) =
        ∑ j : Fin m, dist (q j.castSucc.castSucc) (q j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
    have hlast_eq : q (Fin.last m).succ = q (Fin.last (m + 1)) := rfl
    rw [hsum_eq, hlast_eq]
    have ih := dist_le_sum_castSucc (fun r : Fin (m + 1) ↦ q r.castSucc)
    simp only [Fin.castSucc_zero] at ih
    linarith [dist_triangle (q 0) (q (Fin.last m).castSucc) (q (Fin.last (m + 1)))]

private lemma wbtw_of_sum_dist_eq {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] :
    ∀ {m : ℕ} {q : Fin (m + 1) → P},
      ∑ j : Fin m, dist (q j.castSucc) (q j.succ) = dist (q 0) (q (Fin.last m)) →
      ∀ r : Fin (m + 1), Wbtw ℝ (q 0) (q r) (q (Fin.last m))
  | 0, q, _ => fun r ↦ by
    rw [Fin.eq_zero r, show Fin.last 0 = (0 : Fin 1) from rfl]
    exact wbtw_self_left ℝ (q 0) (q 0)
  | m + 1, q, hsum => by
    rw [Fin.sum_univ_castSucc] at hsum
    have hsum_eq : ∑ i : Fin m, dist (q i.castSucc.castSucc) (q i.castSucc.succ) =
        ∑ j : Fin m, dist (q j.castSucc.castSucc) (q j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
    have hlast_eq : q (Fin.last m).succ = q (Fin.last (m + 1)) := rfl
    rw [hsum_eq, hlast_eq] at hsum
    let q' : Fin (m + 1) → P := fun s ↦ q s.castSucc
    have hle1 : dist (q 0) (q (Fin.last m).castSucc) ≤
        ∑ j : Fin m, dist (q j.castSucc.castSucc) (q j.succ.castSucc) :=
      dist_le_sum_castSucc q'
    have htri := dist_triangle (q 0) (q (Fin.last m).castSucc) (q (Fin.last (m + 1)))
    have heq1 : ∑ j : Fin m, dist (q' j.castSucc) (q' j.succ) =
        dist (q' 0) (q' (Fin.last m)) := by
      dsimp [q']
      linarith
    have heq2 : dist (q 0) (q (Fin.last m).castSucc) +
        dist (q (Fin.last m).castSucc) (q (Fin.last (m + 1))) =
        dist (q 0) (q (Fin.last (m + 1))) := by
      linarith
    have hw_last : Wbtw ℝ (q 0) (q (Fin.last m).castSucc) (q (Fin.last (m + 1))) :=
      dist_add_dist_eq_iff.mp heq2
    have ih := wbtw_of_sum_dist_eq heq1
    intro r
    induction r using Fin.lastCases with
    | last => exact wbtw_self_right ℝ (q 0) (q (Fin.last (m + 1)))
    | cast s => exact hw_last.trans_left (ih s)

/-- In a metric affine torsor over a strictly convex real normed space, any polygon with
nondegenerate edges and non-collinear vertex set satisfies
`PaperLib.Polygon.HasStrictPolygonInequality poly.edgeLength`. -/
theorem hasStrictPolygonInequality_edgeLength_of_strictConvexSpace {V P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {k : ℕ} {poly : Polygon P k} (hnd : poly.HasNondegenerateEdges)
    (hnc : ¬ Collinear ℝ poly.vertexSet) :
    HasStrictPolygonInequality poly.edgeLength := by
  refine ⟨poly.hasNondegenerateEdges_iff_edgeLength_pos.mp hnd, fun i ↦ ?_⟩
  rw [← poly.perimeter_def]
  refine lt_of_le_of_ne (poly.two_mul_edgeLength_le_perimeter i) fun heq ↦ hnc ?_
  cases k with
  | zero => exact i.elim0
  | succ m =>
    let q : Polygon P (m + 1) := (Polygon.rotate)^[i.val + 1] poly
    have hq_perim : q.perimeter = poly.perimeter := perimeter_iterate_rotate (i.val + 1) poly
    have hq_last : dist (q 0) (q (Fin.last m)) = poly.edgeLength i := by
      rw [dist_comm, ← finRotate_last, ← q.edgeLength_def, edgeLength_iterate_rotate,
        iterate_finRotate_last_eq]
    have hchain : ∑ j : Fin m, dist (q j.castSucc) (q j.succ) = dist (q 0) (q (Fin.last m)) := by
      have hperim_split : q.perimeter =
          (∑ j : Fin m, dist (q j.castSucc) (q j.succ)) + dist (q 0) (q (Fin.last m)) := by
        rw [q.perimeter_def, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [q.edgeLength_def, Fin.finRotate_castSucc]
        · rw [q.edgeLength_def, finRotate_last, dist_comm]
      linarith
    have hwbtw : ∀ r : Fin (m + 1), Wbtw ℝ (q 0) (q r) (q (Fin.last m)) :=
      wbtw_of_sum_dist_eq hchain
    rw [← vertexSet_iterate_rotate (i.val + 1) poly, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨q 0, q (Fin.last m) -ᵥ q 0, ?_⟩
    rintro _ ⟨r, rfl⟩
    obtain ⟨t, -, ht⟩ := hwbtw r
    exact ⟨t, ht.symm⟩

/-- In `EuclideanSpace ℝ (Fin 2)`, any polygon with nondegenerate edges and non-collinear vertex
set satisfies `PaperLib.Polygon.HasStrictPolygonInequality poly.edgeLength`. -/
theorem hasStrictPolygonInequality_edgeLength {k : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) k} (hnd : poly.HasNondegenerateEdges)
    (hnc : ¬ Collinear ℝ poly.vertexSet) :
    HasStrictPolygonInequality poly.edgeLength :=
  hasStrictPolygonInequality_edgeLength_of_strictConvexSpace hnd hnc

end MetricNecessity

/-! ### Planar Euclidean realization of side-length tuples (`3 ≤ k`) -/

section PlanarRealization

private lemma norm_sq_planar (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma dist_sq_planar (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_planar, PiLp.sub_apply, PiLp.sub_apply]

private lemma planar_frame_completion {u v : EuclideanSpace ℝ (Fin 2)} (ht_pos : 0 < dist u v)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht_le : dist u v ≤ b + c) (hb_le : b ≤ dist u v + c)
    (hc_le : c ≤ dist u v + b) :
    let t := dist u v
    let e₁ : EuclideanSpace ℝ (Fin 2) := t⁻¹ • (v - u)
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-e₁ 1, e₁ 0]
    let x : ℝ := (t ^ 2 + c ^ 2 - b ^ 2) / (2 * t)
    let y : ℝ := Real.sqrt (c ^ 2 - x ^ 2)
    let r : EuclideanSpace ℝ (Fin 2) := u + x • e₁ + y • e₂
    dist u r = c ∧ dist r v = b ∧
      4 * t ^ 2 * (c ^ 2 - x ^ 2) =
        (b + c - t) * (t + c - b) * (t + b - c) * (t + b + c) ∧
      (0 < y → ¬ Collinear ℝ ({u, v, r} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro t e₁ e₂ x y r
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), ← dist_eq_norm, dist_comm v u,
      inv_mul_cancel₀ ht_pos.ne']
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    rw [← norm_sq_planar, he₁_norm, one_pow]
  have hv_sub_u : v - u = t • e₁ := by
    dsimp [e₁]
    rw [smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
  have hheron : 4 * t ^ 2 * (c ^ 2 - x ^ 2) =
      (b + c - t) * (t + c - b) * (t + b - c) * (t + b + c) := by
    dsimp [x]
    field_simp [ht_ne]
    ring
  have hrad_nonneg : 0 ≤ c ^ 2 - x ^ 2 := by
    have hprod_nonneg : 0 ≤ (b + c - t) * (t + c - b) * (t + b - c) * (t + b + c) := by
      have : 0 ≤ b + c - t := by linarith
      have : 0 ≤ t + c - b := by linarith
      have : 0 ≤ t + b - c := by linarith
      have : 0 ≤ t + b + c := by linarith
      positivity
    have h4t : 0 < 4 * t ^ 2 := by positivity
    nlinarith
  have hy_sq : y ^ 2 = c ^ 2 - x ^ 2 := Real.sq_sqrt hrad_nonneg
  have hortho : ∀ α β : ℝ, ‖α • e₁ + β • e₂‖ ^ 2 = α ^ 2 + β ^ 2 := fun α β ↦ by
    rw [norm_sq_planar]
    simp only [e₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (α ^ 2 + β ^ 2) * he₁_sq
  have hr_sub_u : r - u = x • e₁ + y • e₂ := by dsimp [r]; abel
  refine ⟨?_, ?_, hheron, ?_⟩
  · refine (sq_eq_sq₀ dist_nonneg hc).mp ?_
    rw [dist_comm, dist_eq_norm, hr_sub_u, hortho, hy_sq]
    ring
  · refine (sq_eq_sq₀ dist_nonneg hb).mp ?_
    have hr_sub_v : r - v = (x - t) • e₁ + y • e₂ := by
      have h1 : r - v = (r - u) - (v - u) := by abel
      rw [h1, hr_sub_u, hv_sub_u, sub_smul]
      abel
    rw [dist_eq_norm, hr_sub_v, hortho, hy_sq]
    dsimp [x]
    field_simp [ht_ne]
    ring
  · intro hy_pos hcol
    rw [collinear_iff_of_mem (by simp : u ∈ ({u, v, r} : Set (EuclideanSpace ℝ (Fin 2))))] at hcol
    obtain ⟨w, hw⟩ := hcol
    obtain ⟨s₁, hs₁⟩ := hw v (by simp)
    obtain ⟨s₂, hs₂⟩ := hw r (by simp)
    have hvu_eq : s₁ • w = t • e₁ := by
      rw [← hv_sub_u, hs₁, vadd_eq_add, add_sub_cancel_right]
    have hs₁_ne : s₁ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hvu_eq
      have htnorm : ‖t • e₁‖ = 0 := by rw [← hvu_eq, norm_zero]
      rw [norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg ht_pos.le] at htnorm
      exact ht_pos.ne' htnorm
    have hw_eq : w = (s₁⁻¹ * t) • e₁ := by
      rw [mul_smul, ← hvu_eq, inv_smul_smul₀ hs₁_ne]
    have hru_eq : x • e₁ + y • e₂ = (s₂ * (s₁⁻¹ * t)) • e₁ := by
      rw [← hr_sub_u, hs₂, hw_eq, smul_smul, vadd_eq_add, add_sub_cancel_right]
    let γ : ℝ := s₂ * (s₁⁻¹ * t) - x
    have hy_vec : y • e₂ = γ • e₁ := by
      dsimp [γ]
      rw [sub_smul, ← hru_eq]
      abel
    have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hy_vec
    have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hy_vec
    simp only [e₂, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hc0 hc1
    have hy0 : y = 0 := by
      calc
        y = y * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by rw [he₁_sq, mul_one]
        _ = (y * e₁ 0) * e₁ 0 - (y * -e₁ 1) * e₁ 1 := by ring
        _ = (γ * e₁ 1) * e₁ 0 - (γ * e₁ 0) * e₁ 1 := by rw [hc1, hc0]
        _ = 0 := by ring
    exact hy_pos.ne' hy0

/-- **Planar triangle completion (weak form)**: given base points `u, v` in
`EuclideanSpace ℝ (Fin 2)` at distance `t = dist u v` and nonnegative side lengths `b, c`
satisfying the weak triangle inequalities with `t`, there exists `r : EuclideanSpace ℝ (Fin 2)`
such that `dist u r = c` and `dist r v = b`. -/
theorem exists_planar_triangle_completion (u v : EuclideanSpace ℝ (Fin 2)) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ht_le : dist u v ≤ b + c) (hb_le : b ≤ dist u v + c)
    (hc_le : c ≤ dist u v + b) :
    ∃ r : EuclideanSpace ℝ (Fin 2), dist u r = c ∧ dist r v = b := by
  rcases eq_or_lt_of_le (dist_nonneg (x := u) (y := v)) with ht0 | ht_pos
  · have huv : u = v := dist_eq_zero.mp ht0.symm
    have hbc : b = c := by linarith
    have hc_dist : dist u (u + !₂[c, 0]) = c := by
      refine (sq_eq_sq₀ dist_nonneg hc).mp ?_
      rw [dist_sq_planar]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨u + !₂[c, 0], hc_dist, by rw [← huv, hbc, dist_comm, hc_dist]⟩
  · obtain ⟨hur, hrv, -, -⟩ := planar_frame_completion ht_pos hb hc ht_le hb_le hc_le
    exact ⟨_, hur, hrv⟩

/-- **Planar triangle completion (strict form)**: when `t = dist u v > 0`, `b > 0`, `c > 0`, and
all three triangle inequalities are strict, there exists `r : EuclideanSpace ℝ (Fin 2)` with
`dist u r = c`, `dist r v = b`, and `¬ Collinear ℝ {u, v, r}`. -/
theorem exists_planar_strict_triangle_completion (u v : EuclideanSpace ℝ (Fin 2)) {b c : ℝ}
    (ht_pos : 0 < dist u v) (hb : 0 < b) (hc : 0 < c) (ht_lt : dist u v < b + c)
    (hb_lt : b < dist u v + c) (hc_lt : c < dist u v + b) :
    ∃ r : EuclideanSpace ℝ (Fin 2),
      dist u r = c ∧ dist r v = b ∧ ¬ Collinear ℝ ({u, v, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨hur, hrv, hheron, hnc⟩ :=
    planar_frame_completion ht_pos hb.le hc.le ht_lt.le hb_lt.le hc_lt.le
  have hrad_pos : 0 < c ^ 2 - ((dist u v ^ 2 + c ^ 2 - b ^ 2) / (2 * dist u v)) ^ 2 := by
    have hprod_pos :
        0 < (b + c - dist u v) * (dist u v + c - b) * (dist u v + b - c) *
          (dist u v + b + c) := by
      have hf1 : 0 < b + c - dist u v := by linarith
      have hf2 : 0 < dist u v + c - b := by linarith
      have hf3 : 0 < dist u v + b - c := by linarith
      have hf4 : 0 < dist u v + b + c := by linarith
      exact mul_pos (mul_pos (mul_pos hf1 hf2) hf3) hf4
    nlinarith
  exact ⟨_, hur, hrv, hnc (Real.sqrt_pos.mpr hrad_pos)⟩

private lemma sum_fin_succ_succ_split {m : ℕ} (a : Fin (m + 2) → ℝ) :
    ∑ i : Fin (m + 2), a i =
      (∑ j : Fin m, a j.castSucc.castSucc) + a (Fin.last m).castSucc + a (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]

private lemma sum_lastCases_eq {m : ℕ} (t : ℝ) (b : Fin m → ℝ) :
    ∑ r : Fin (m + 1), Fin.lastCases t b r = (∑ j : Fin m, b j) + t := by
  rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Fin.lastCases_castSucc j

private lemma edgeLength_insertVertex_last {P : Type*} [PseudoMetricSpace P] {m : ℕ}
    (q : Polygon P (m + 1)) (r : P) :
    (∀ j : Fin m,
      (q.insertVertex (Fin.last m) r).edgeLength j.castSucc.castSucc = q.edgeLength j.castSucc) ∧
    (q.insertVertex (Fin.last m) r).edgeLength (Fin.last m).castSucc = dist (q (Fin.last m)) r ∧
    (q.insertVertex (Fin.last m) r).edgeLength (Fin.last (m + 1)) = dist r (q 0) := by
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · have hne : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
    have hsuccAbove : (Fin.last m).succ.succAbove j.castSucc = j.castSucc.castSucc :=
      congrFun Fin.succAbove_last j.castSucc
    rw [← hsuccAbove, Polygon.edgeLength_def, Fin.finRotate_succ_succAbove_of_ne hne,
      Polygon.insertVertex_apply_succAbove, Polygon.insertVertex_apply_succAbove,
      Polygon.edgeLength_def]
  · rw [Polygon.edgeLength_def, Fin.finRotate_castSucc, Polygon.insertVertex_apply_castSucc_self,
      Polygon.insertVertex_apply_succ_self]
  · have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hlast, Polygon.edgeLength_def, Polygon.insertVertex_apply_succ_self,
      Polygon.insertVertex_apply_finRotate_succ_self, finRotate_last]

/-- **Admissible chord-length interval nonemptiness (weak form)**: for `2 ≤ m` and any
`(m + 2)`-tuple `a : Fin (m + 2) → ℝ` satisfying `PaperLib.Polygon.HasPolygonInequality a`, the
lower chord bound `max |a_m - a_{m+1}| (2 M' - S')` is at most the upper chord bound
`min (a_m + a_{m+1}) S'`, where `S'` and `M'` are the sum and maximum of the first `m` entries. -/
theorem max_abs_sub_le_min_add_prefixSum {m : ℕ} (hm : 2 ≤ m) {a : Fin (m + 2) → ℝ}
    (ha : HasPolygonInequality a) :
    max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
        (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j : Fin m ↦ a j.castSucc.castSucc) -
          ∑ j : Fin m, a j.castSucc.castSucc) ≤
      min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
        (∑ j : Fin m, a j.castSucc.castSucc) := by
  let b : Fin m → ℝ := fun j ↦ a j.castSucc.castSucc
  let u : ℝ := a (Fin.last m).castSucc
  let v : ℝ := a (Fin.last (m + 1))
  let S' : ℝ := ∑ j : Fin m, b j
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let M' : ℝ := Finset.univ.sup' hne b
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne b
  have hM'_eq : M' = b j₀ := hj₀
  have hsum_a : ∑ i : Fin (m + 2), a i = S' + u + v := sum_fin_succ_succ_split a
  have hu0 : 0 ≤ u := ha.1 _
  have hv0 : 0 ≤ v := ha.1 _
  have hau : 2 * u ≤ S' + u + v := hsum_a ▸ ha.2 (Fin.last m).castSucc
  have hav : 2 * v ≤ S' + u + v := hsum_a ▸ ha.2 (Fin.last (m + 1))
  have haj₀ : 2 * M' ≤ S' + u + v := by
    rw [hM'_eq]
    exact hsum_a ▸ ha.2 j₀.castSucc.castSucc
  have hM'_le_S' : M' ≤ S' := by
    rw [hM'_eq]
    exact Finset.single_le_sum (fun j _ ↦ ha.1 j.castSucc.castSucc) (Finset.mem_univ j₀)
  refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · linarith
  · linarith

/-- **Admissible chord-length contraction (weak form)**: for `2 ≤ m`, any `(m + 2)`-tuple
`a : Fin (m + 2) → ℝ` satisfying `PaperLib.Polygon.HasPolygonInequality a`, and every chord
length `t : ℝ` in the closed interval
`[max |a_m - a_{m+1}| (2 M' - S'), min (a_m + a_{m+1}) S']`, `t` is nonnegative, satisfies the
three weak triangle inequalities with `a_m` and `a_{m+1}`, and makes the contracted `(m + 1)`-tuple
`(a_0, …, a_{m-1}, t)` satisfy `PaperLib.Polygon.HasPolygonInequality`. -/
theorem hasPolygonInequality_contract_of_mem_Icc {m : ℕ} (hm : 2 ≤ m) {a : Fin (m + 2) → ℝ}
    (ha : HasPolygonInequality a) {t : ℝ}
    (ht_lo :
      max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
          (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun j : Fin m ↦ a j.castSucc.castSucc) -
            ∑ j : Fin m, a j.castSucc.castSucc) ≤ t)
    (ht_hi :
      t ≤ min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
          (∑ j : Fin m, a j.castSucc.castSucc)) :
    0 ≤ t ∧
      t ≤ a (Fin.last m).castSucc + a (Fin.last (m + 1)) ∧
      a (Fin.last m).castSucc ≤ t + a (Fin.last (m + 1)) ∧
      a (Fin.last (m + 1)) ≤ t + a (Fin.last m).castSucc ∧
      HasPolygonInequality (Fin.lastCases t (fun j : Fin m ↦ a j.castSucc.castSucc)) := by
  let b : Fin m → ℝ := fun j ↦ a j.castSucc.castSucc
  let S' : ℝ := ∑ j : Fin m, b j
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let M' : ℝ := Finset.univ.sup' hne b
  have ht_abs : |a (Fin.last m).castSucc - a (Fin.last (m + 1))| ≤ t :=
    (le_max_left _ _).trans ht_lo
  have ht_M' : 2 * M' - S' ≤ t := (le_max_right _ _).trans ht_lo
  have ht_uv : t ≤ a (Fin.last m).castSucc + a (Fin.last (m + 1)) :=
    ht_hi.trans (min_le_left _ _)
  have ht_S' : t ≤ S' := ht_hi.trans (min_le_right _ _)
  have habs := abs_le.mp ht_abs
  have ht0 : 0 ≤ t := (abs_nonneg _).trans ht_abs
  refine ⟨ht0, ht_uv, by linarith, by linarith, fun r ↦ ?_, fun r ↦ ?_⟩
  · induction r using Fin.lastCases with
    | last => simp [ht0]
    | cast j => simp [ha.1 j.castSucc.castSucc]
  · rw [sum_lastCases_eq]
    induction r using Fin.lastCases with
    | last =>
      dsimp only
      rw [Fin.lastCases_last]
      linarith
    | cast j =>
      dsimp only
      rw [Fin.lastCases_castSucc]
      have hbj_le_M' : b j ≤ M' := Finset.le_sup' b (Finset.mem_univ j)
      linarith

/-- **Admissible chord-length interval nonemptiness (strict form)**: for `2 ≤ m` and any
`(m + 2)`-tuple `a : Fin (m + 2) → ℝ` satisfying `PaperLib.Polygon.HasStrictPolygonInequality a`,
the lower chord bound `max |a_m - a_{m+1}| (2 M' - S')` is strictly less than the upper chord
bound `min (a_m + a_{m+1}) S'`, where `S'` and `M'` are the sum and maximum of the first `m`
entries. -/
theorem max_abs_sub_lt_min_add_prefixSum {m : ℕ} (hm : 2 ≤ m) {a : Fin (m + 2) → ℝ}
    (ha : HasStrictPolygonInequality a) :
    max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
        (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j : Fin m ↦ a j.castSucc.castSucc) -
          ∑ j : Fin m, a j.castSucc.castSucc) <
      min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
        (∑ j : Fin m, a j.castSucc.castSucc) := by
  let b : Fin m → ℝ := fun j ↦ a j.castSucc.castSucc
  let u : ℝ := a (Fin.last m).castSucc
  let v : ℝ := a (Fin.last (m + 1))
  let S' : ℝ := ∑ j : Fin m, b j
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let M' : ℝ := Finset.univ.sup' hne b
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne b
  have hM'_eq : M' = b j₀ := hj₀
  have hsum_a : ∑ i : Fin (m + 2), a i = S' + u + v := sum_fin_succ_succ_split a
  have hu0 : 0 < u := ha.1 _
  have hv0 : 0 < v := ha.1 _
  have hau : 2 * u < S' + u + v := hsum_a ▸ ha.2 (Fin.last m).castSucc
  have hav : 2 * v < S' + u + v := hsum_a ▸ ha.2 (Fin.last (m + 1))
  have haj₀ : 2 * M' < S' + u + v := by
    rw [hM'_eq]
    exact hsum_a ▸ ha.2 j₀.castSucc.castSucc
  have hM'_lt_S' : M' < S' := by
    rw [hM'_eq]
    let j₁ : Fin m := if j₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₁_ne : j₁ ≠ j₀ := by
      dsimp [j₁]
      split_ifs with h0 <;> intro heq <;> have := congrArg Fin.val heq <;> simp_all
    have hsplit : S' = b j₀ + ∑ j ∈ Finset.univ.erase j₀, b j :=
      (Finset.add_sum_erase Finset.univ b (Finset.mem_univ j₀)).symm
    have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
      Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩
    have hb₁_le : b j₁ ≤ ∑ j ∈ Finset.univ.erase j₀, b j :=
      Finset.single_le_sum (fun j _ ↦ (ha.1 j.castSucc.castSucc).le) hj₁_mem
    have hb₁_pos : 0 < b j₁ := ha.1 j₁.castSucc.castSucc
    linarith
  refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · linarith
  · linarith

/-- **Admissible chord-length contraction on the open interval (strict form)**: for `2 ≤ m`, any
`(m + 2)`-tuple `a : Fin (m + 2) → ℝ` satisfying `PaperLib.Polygon.HasStrictPolygonInequality a`,
and every chord length `t : ℝ` in the open interval
`(max |a_m - a_{m+1}| (2 M' - S'), min (a_m + a_{m+1}) S')`, `t` is strictly positive, satisfies
the three strict triangle inequalities with `a_m` and `a_{m+1}`, and makes the contracted
`(m + 1)`-tuple `(a_0, …, a_{m-1}, t)` satisfy `PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_contract_of_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {a : Fin (m + 2) → ℝ}
    (ha : HasStrictPolygonInequality a) {t : ℝ}
    (ht_lo :
      max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
          (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun j : Fin m ↦ a j.castSucc.castSucc) -
            ∑ j : Fin m, a j.castSucc.castSucc) < t)
    (ht_hi :
      t < min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
          (∑ j : Fin m, a j.castSucc.castSucc)) :
    0 < t ∧
      t < a (Fin.last m).castSucc + a (Fin.last (m + 1)) ∧
      a (Fin.last m).castSucc < t + a (Fin.last (m + 1)) ∧
      a (Fin.last (m + 1)) < t + a (Fin.last m).castSucc ∧
      HasStrictPolygonInequality (Fin.lastCases t (fun j : Fin m ↦ a j.castSucc.castSucc)) := by
  let b : Fin m → ℝ := fun j ↦ a j.castSucc.castSucc
  let S' : ℝ := ∑ j : Fin m, b j
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let M' : ℝ := Finset.univ.sup' hne b
  have ht_abs : |a (Fin.last m).castSucc - a (Fin.last (m + 1))| < t :=
    (le_max_left _ _).trans_lt ht_lo
  have ht_M' : 2 * M' - S' < t := (le_max_right _ _).trans_lt ht_lo
  have ht_uv : t < a (Fin.last m).castSucc + a (Fin.last (m + 1)) :=
    ht_hi.trans_le (min_le_left _ _)
  have ht_S' : t < S' := ht_hi.trans_le (min_le_right _ _)
  have habs := abs_lt.mp ht_abs
  have ht0 : 0 < t := (abs_nonneg _).trans_lt ht_abs
  refine ⟨ht0, ht_uv, by linarith, by linarith, fun r ↦ ?_, fun r ↦ ?_⟩
  · induction r using Fin.lastCases with
    | last => simp [ht0]
    | cast j => simp [ha.1 j.castSucc.castSucc]
  · rw [sum_lastCases_eq]
    induction r using Fin.lastCases with
    | last =>
      dsimp only
      rw [Fin.lastCases_last]
      linarith
    | cast j =>
      dsimp only
      rw [Fin.lastCases_castSucc]
      have hbj_le_M' : b j ≤ M' := Finset.le_sup' b (Finset.mem_univ j)
      linarith

/-- **Midpoint chord-length contraction (strict form)**: for `2 ≤ m` and any `(m + 2)`-tuple
`a : Fin (m + 2) → ℝ` satisfying `PaperLib.Polygon.HasStrictPolygonInequality a`, the midpoint
`t` of the admissible open chord interval
`(max |a_m - a_{m+1}| (2 M' - S'), min (a_m + a_{m+1}) S')` is strictly positive, satisfies the
three strict triangle inequalities with `a_m` and `a_{m+1}`, and makes the contracted
`(m + 1)`-tuple `(a_0, …, a_{m-1}, t)` satisfy `PaperLib.Polygon.HasStrictPolygonInequality`. -/
theorem hasStrictPolygonInequality_contract_midpoint {m : ℕ} (hm : 2 ≤ m) {a : Fin (m + 2) → ℝ}
    (ha : HasStrictPolygonInequality a) :
    let t : ℝ :=
      (max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
          (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun j : Fin m ↦ a j.castSucc.castSucc) -
            ∑ j : Fin m, a j.castSucc.castSucc) +
        min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
          (∑ j : Fin m, a j.castSucc.castSucc)) / 2
    0 < t ∧
      t < a (Fin.last m).castSucc + a (Fin.last (m + 1)) ∧
      a (Fin.last m).castSucc < t + a (Fin.last (m + 1)) ∧
      a (Fin.last (m + 1)) < t + a (Fin.last m).castSucc ∧
      HasStrictPolygonInequality (Fin.lastCases t (fun j : Fin m ↦ a j.castSucc.castSucc)) := by
  intro t
  have hlt := max_abs_sub_lt_min_add_prefixSum hm ha
  exact hasStrictPolygonInequality_contract_of_mem_Ioo hm ha
    (by dsimp [t]; linarith) (by dsimp [t]; linarith)

/-- **Planar Euclidean side-length realization theorem (`3 ≤ k`, weak form)**: a `k`-tuple
`a : Fin k → ℝ` (`3 ≤ k`) is the edge-length tuple of a planar `k`-gon in
`EuclideanSpace ℝ (Fin 2)` if and only if `PaperLib.Polygon.HasPolygonInequality a` holds. -/
theorem exists_planar_edgeLength_eq_iff {k : ℕ} (hk : 3 ≤ k) (a : Fin k → ℝ) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) k, poly.edgeLength = a) ↔
      HasPolygonInequality a := by
  refine ⟨fun ⟨poly, hpoly⟩ ↦ hpoly ▸ hasPolygonInequality_edgeLength poly, ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    intro ha
    have hsum : ∑ j : Fin 3, a j = a 0 + a 1 + a 2 := Fin.sum_univ_three a
    have ha0 : 0 ≤ a 0 := ha.1 0
    have ha1 : 0 ≤ a 1 := ha.1 1
    have ha2 : 0 ≤ a 2 := ha.1 2
    have h0 : 2 * a 0 ≤ a 0 + a 1 + a 2 := hsum ▸ ha.2 0
    have h1 : 2 * a 1 ≤ a 0 + a 1 + a 2 := hsum ▸ ha.2 1
    have h2 : 2 * a 2 ≤ a 0 + a 1 + a 2 := hsum ▸ ha.2 2
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[a 0, 0]
    have hp₀₁ : dist p₀ p₁ = a 0 := by
      refine (sq_eq_sq₀ dist_nonneg ha0).mp ?_
      rw [dist_sq_planar]
      simp [p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨p₂, hp₀₂, hp₂₁⟩ := exists_planar_triangle_completion p₀ p₁ ha1 ha2
      (by linarith) (by linarith) (by linarith)
    refine ⟨⟨![p₀, p₁, p₂]⟩, funext fun i ↦ ?_⟩
    fin_cases i
    · simpa [Polygon.edgeLength_def] using hp₀₁
    · simpa [Polygon.edgeLength_def, dist_comm] using hp₂₁
    · simpa [Polygon.edgeLength_def, dist_comm] using hp₀₂
  | succ k hk_ge ih =>
    intro ha
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    let t : ℝ := max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
      (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun j : Fin m ↦ a j.castSucc.castSucc) -
        ∑ j : Fin m, a j.castSucc.castSucc)
    obtain ⟨-, ht_le, hu_le, hv_le, ha'⟩ :=
      hasPolygonInequality_contract_of_mem_Icc hm ha (t := t) le_rfl
        (max_abs_sub_le_min_add_prefixSum hm ha)
    obtain ⟨q, hq⟩ := ih _ ha'
    have hdist_q : dist (q (Fin.last m)) (q 0) = t := by
      have hlast := congrFun hq (Fin.last m)
      simpa [Polygon.edgeLength_def, finRotate_last] using hlast
    obtain ⟨r, hqr, hr0⟩ := exists_planar_triangle_completion (q (Fin.last m)) (q 0)
      (ha.1 (Fin.last (m + 1))) (ha.1 (Fin.last m).castSucc)
      (by linarith) (by linarith) (by linarith)
    refine ⟨q.insertVertex (Fin.last m) r, funext fun i ↦ ?_⟩
    obtain ⟨hedges, hcast, hlast⟩ := edgeLength_insertVertex_last q r
    induction i using Fin.lastCases with
    | last => exact hlast.trans hr0
    | cast s =>
      induction s using Fin.lastCases with
      | last => exact hcast.trans hqr
      | cast j =>
        rw [hedges j, hq]
        exact Fin.lastCases_castSucc j

/-- **Planar Euclidean side-length realization theorem (`3 ≤ k`, strict form)**: a `k`-tuple
`a : Fin k → ℝ` (`3 ≤ k`) is the edge-length tuple of a planar `k`-gon in
`EuclideanSpace ℝ (Fin 2)` with nondegenerate edges and non-collinear vertex set if and only if
`PaperLib.Polygon.HasStrictPolygonInequality a` holds. -/
theorem exists_planar_strict_edgeLength_eq_iff {k : ℕ} (hk : 3 ≤ k) (a : Fin k → ℝ) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) k,
      poly.HasNondegenerateEdges ∧ ¬ Collinear ℝ poly.vertexSet ∧ poly.edgeLength = a) ↔
      HasStrictPolygonInequality a := by
  refine ⟨fun ⟨poly, hnd, hnc, hpoly⟩ ↦ hpoly ▸ hasStrictPolygonInequality_edgeLength hnd hnc, ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    intro ha
    have hsum : ∑ j : Fin 3, a j = a 0 + a 1 + a 2 := Fin.sum_univ_three a
    have ha0 : 0 < a 0 := ha.1 0
    have ha1 : 0 < a 1 := ha.1 1
    have ha2 : 0 < a 2 := ha.1 2
    have h0 : 2 * a 0 < a 0 + a 1 + a 2 := hsum ▸ ha.2 0
    have h1 : 2 * a 1 < a 0 + a 1 + a 2 := hsum ▸ ha.2 1
    have h2 : 2 * a 2 < a 0 + a 1 + a 2 := hsum ▸ ha.2 2
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[a 0, 0]
    have hp₀₁ : dist p₀ p₁ = a 0 := by
      refine (sq_eq_sq₀ dist_nonneg ha0.le).mp ?_
      rw [dist_sq_planar]
      simp [p₀, p₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨p₂, hp₀₂, hp₂₁, hnc⟩ := exists_planar_strict_triangle_completion p₀ p₁
      (hp₀₁.symm ▸ ha0) ha1 ha2 (by linarith) (by linarith) (by linarith)
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![p₀, p₁, p₂]⟩
    have hedge : poly.edgeLength = a := funext fun i ↦ by
      fin_cases i
      · simpa [poly, Polygon.edgeLength_def] using hp₀₁
      · simpa [poly, Polygon.edgeLength_def, dist_comm] using hp₂₁
      · simpa [poly, Polygon.edgeLength_def, dist_comm] using hp₀₂
    have hvset : poly.vertexSet = ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext z
      simp only [poly, Polygon.mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    refine ⟨poly, ?_, hvset ▸ hnc, hedge⟩
    rw [poly.hasNondegenerateEdges_iff_edgeLength_pos, hedge]
    exact ha.1
  | succ k hk_ge ih =>
    intro ha
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : 2 ≤ m := by omega
    let t : ℝ :=
      (max |a (Fin.last m).castSucc - a (Fin.last (m + 1))|
          (2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              (fun j : Fin m ↦ a j.castSucc.castSucc) -
            ∑ j : Fin m, a j.castSucc.castSucc) +
        min (a (Fin.last m).castSucc + a (Fin.last (m + 1)))
          (∑ j : Fin m, a j.castSucc.castSucc)) / 2
    obtain ⟨-, ht_lt, hu_lt, hv_lt, ha'⟩ :
        0 < t ∧
          t < a (Fin.last m).castSucc + a (Fin.last (m + 1)) ∧
          a (Fin.last m).castSucc < t + a (Fin.last (m + 1)) ∧
          a (Fin.last (m + 1)) < t + a (Fin.last m).castSucc ∧
          HasStrictPolygonInequality (Fin.lastCases t (fun j : Fin m ↦ a j.castSucc.castSucc)) :=
      hasStrictPolygonInequality_contract_midpoint hm ha
    obtain ⟨q, -, hnc_q, hq⟩ := ih _ ha'
    have hdist_q : dist (q (Fin.last m)) (q 0) = t := by
      have hlast := congrFun hq (Fin.last m)
      simpa [Polygon.edgeLength_def, finRotate_last] using hlast
    obtain ⟨r, hqr, hr0⟩ := exists_planar_triangle_completion (q (Fin.last m)) (q 0)
      (ha.1 (Fin.last (m + 1))).le (ha.1 (Fin.last m).castSucc).le
      (by linarith) (by linarith) (by linarith)
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 2) := q.insertVertex (Fin.last m) r
    have hedge : poly.edgeLength = a := funext fun i ↦ by
      obtain ⟨hedges, hcast, hlast⟩ := edgeLength_insertVertex_last q r
      induction i using Fin.lastCases with
      | last => exact hlast.trans hr0
      | cast s =>
        induction s using Fin.lastCases with
        | last => exact hcast.trans hqr
        | cast j =>
          rw [hedges j, hq]
          exact Fin.lastCases_castSucc j
    have hvset : poly.vertexSet = insert r q.vertexSet := q.vertexSet_insertVertex (Fin.last m) r
    refine ⟨poly, ?_, ?_, hedge⟩
    · rw [poly.hasNondegenerateEdges_iff_edgeLength_pos, hedge]
      exact ha.1
    · intro hcol
      rw [hvset] at hcol
      exact hnc_q (hcol.subset (Set.subset_insert r q.vertexSet))

end PlanarRealization

end PaperLib.Polygon
