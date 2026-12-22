module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantitative Inscribed Polytope Approximation and Outer-Ball Projection Stability

This module develops reusable Euclidean convex-approximation and projection-stability theory in
`namespace Convex`:

1. **Inscribed polytopes and canonical polytope bridges**:
   - `Convex.IsInscribedPolytope`: polytopes given as the convex hull of a nonempty finite subset of
     the boundary `frontier Ω`, together with inclusion, convexity, compactness, nonemptiness, and
     bridges to `Convex.IsPolytope`, `Convex.IsCompactPolyhedron`, and `TauCeti.IsConvexPolyhedron`.
2. **Bronshtein–Ivanov / Dudley quantitative inscribed polytope approximation**:
   - `Convex.exists_inscribedPolytope_hausdorffDist_le`: for `2 ≤ n` and any nonempty compact convex
     set `Ω : Set (EuclideanSpace ℝ (Fin n))`, there exists `C > 0` such that for every `s ≥ 1`
     there is a nonempty finite subset `S ⊆ frontier Ω` with `S.card ≤ s` and
     `Metric.hausdorffDist (convexHull ℝ (↑S : Set _)) Ω ≤ C / (s : ℝ) ^ (2 / ((n : ℝ) - 1))`.
   - `Convex.infinite_frontier_of_nontrivial_compact_convex`,
     `Convex.exists_inscribedPolytope_card_eq_hausdorffDist_le`, and
     `Convex.exists_inscribedPolytope_tendsto_hausdorffDist`: infinitude of the boundary of
     nontrivial compact convex sets in dimension `n ≥ 2`, exact-cardinality inscribed approximation,
     and sequential Hausdorff convergence.
3. **Uniform outer-ball support and projection-perturbation bounds**:
   - `Convex.HasOuterBallSupport`: uniform outer supporting ball of radius `ν⁻¹` at every boundary
     support direction of `Ω` in a real inner product space `E`.
   - `Convex.hasOuterBallSupport_closedBall`: every closed ball of radius `R > 0` has outer-ball
     support with parameter `R⁻¹`.
   - `Convex.norm_hilbertProjection_sub_le_sqrt_of_hasOuterBallSupport` and
     `Convex.norm_hilbertProjection_sub_le_arccos_of_hasOuterBallSupport`: global uniform-in-`z`
     error bounds `√(2 * h / ν)` and `(2 / ν) * Real.arccos (1 - ν * h) + h` for `ν * h ≤ 2`
     between Hilbert projections onto `Ω` and any complete convex subset `D ⊆ Ω` at Hausdorff
     distance at most `h`.
4. **Concrete witnesses and sharpness**:
   - `Convex.hasOuterBallSupport_unitDisk_finTwo`,
     `Convex.exists_inscribedPolytope_hausdorffDist_unitDisk_finTwo`: nontrivial positive witnesses
     on the unit disk in `EuclideanSpace ℝ (Fin 2)`.
   - `Convex.unitSquareFinTwo`, `Convex.slantedUnitSquareFinTwo`,
     `Convex.exists_unbounded_projection_perturbation_unitSquareFinTwo`: sharpness counterexample on
     the unit square `[0, 1]²`, showing that without outer-ball support (or bounded query domain),
     arbitrarily small Hausdorff perturbations `h > 0` can induce projection error at least `1 / 2`.

## Main declarations

- `Convex.IsInscribedPolytope`, `Convex.isInscribedPolytope_def`,
  `Convex.isInscribedPolytope_iff`, `Convex.IsInscribedPolytope.subset`,
  `Convex.IsInscribedPolytope.convex`, `Convex.IsInscribedPolytope.isCompact`,
  `Convex.IsInscribedPolytope.nonempty`, `Convex.IsInscribedPolytope.isPolytope`,
  `Convex.IsInscribedPolytope.isCompactPolyhedron`,
  `Convex.IsInscribedPolytope.isConvexPolyhedron`: inscribed polytopes and canonical polytope
  bridges.
- `Convex.exists_inscribedPolytope_hausdorffDist_le`,
  `Convex.infinite_frontier_of_nontrivial_compact_convex`,
  `Convex.exists_inscribedPolytope_card_eq_hausdorffDist_le`,
  `Convex.exists_inscribedPolytope_tendsto_hausdorffDist`: quantitative inscribed approximation,
  boundary infinitude, exact-cardinality refinement, and sequential convergence.
- `Convex.HasOuterBallSupport`, `Convex.hasOuterBallSupport_def`, `Convex.hasOuterBallSupport_iff`,
  `Convex.hasOuterBallSupport_closedBall`,
  `Convex.norm_hilbertProjection_sub_le_sqrt_of_hasOuterBallSupport`,
  `Convex.norm_hilbertProjection_sub_le_arccos_of_hasOuterBallSupport`: uniform outer-ball support
  and global projection-perturbation estimates.
- `Convex.hasOuterBallSupport_unitDisk_finTwo`,
  `Convex.exists_inscribedPolytope_hausdorffDist_unitDisk_finTwo`,
  `Convex.unitSquareFinTwo`, `Convex.unitSquareFinTwo_def`, `Convex.mem_unitSquareFinTwo_iff`,
  `Convex.slantedUnitSquareFinTwo`, `Convex.slantedUnitSquareFinTwo_def`,
  `Convex.mem_slantedUnitSquareFinTwo_iff`,
  `Convex.exists_unbounded_projection_perturbation_unitSquareFinTwo`: positive disk witnesses and
  planar square sharpness counterexample.

## References

* Gehui Xu, Guanpu Chen, Hongsheng Qi, Yiguang Hong, *Efficient algorithm for approximating Nash
  equilibrium of distributed aggregative games*, arXiv:2108.12142 (2021) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace Convex

/-! ### Inscribed polytopes and canonical polytope bridges -/

section PolyhedronAndInscribed

/-- A subset `D` of `EuclideanSpace ℝ (Fin n)` is an *inscribed polytope* of `Ω` if it is the
convex hull of a nonempty finite set of vertices contained in `frontier Ω`. -/
def IsInscribedPolytope {n : ℕ} (Ω D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
    S.Nonempty ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
      D = convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `Convex.IsInscribedPolytope`. -/
theorem isInscribedPolytope_def {n : ℕ} (Ω D : Set (EuclideanSpace ℝ (Fin n))) :
    IsInscribedPolytope Ω D =
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        S.Nonempty ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
          D = convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n))) :=
  rfl

/-- Characterization of `Convex.IsInscribedPolytope`. -/
@[simp, grind =]
theorem isInscribedPolytope_iff {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))} :
    IsInscribedPolytope Ω D ↔
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        S.Nonempty ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
          D = convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n))) :=
  Iff.rfl

/-- Any polytope inscribed in a closed convex set `Ω` is a subset of `Ω`. -/
theorem IsInscribedPolytope.subset {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) : D ⊆ Ω := by
  rcases hD with ⟨S, _, hS_sub, rfl⟩
  exact convexHull_min (hS_sub.trans (frontier_subset_iff_isClosed.mpr hclosed)) hconv

/-- Every inscribed polytope is convex. -/
theorem IsInscribedPolytope.convex {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : Convex ℝ D := by
  rcases hD with ⟨S, _, _, rfl⟩
  exact convex_convexHull ℝ _

/-- Every inscribed polytope is compact. -/
theorem IsInscribedPolytope.isCompact {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : IsCompact D := by
  rcases hD with ⟨S, _, _, rfl⟩
  exact S.finite_toSet.isCompact_convexHull ℝ

/-- Every inscribed polytope is nonempty. -/
theorem IsInscribedPolytope.nonempty {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : D.Nonempty := by
  rcases hD with ⟨S, hSne, _, rfl⟩
  exact hSne.to_set.convexHull

/-- Every inscribed polytope satisfies `Convex.IsPolytope`. -/
theorem IsInscribedPolytope.isPolytope {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : Convex.IsPolytope D := by
  rcases hD with ⟨S, _, _, rfl⟩
  exact isPolytope_convexHull_finset S

/-- Every inscribed polytope satisfies `Convex.IsCompactPolyhedron`. -/
theorem IsInscribedPolytope.isCompactPolyhedron {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : Convex.IsCompactPolyhedron D :=
  isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hD.nonempty, hD.isPolytope⟩

/-- Every inscribed polytope satisfies `TauCeti.IsConvexPolyhedron`. -/
theorem IsInscribedPolytope.isConvexPolyhedron {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsInscribedPolytope Ω D) : TauCeti.IsConvexPolyhedron D :=
  hD.isCompactPolyhedron.isConvexPolyhedron

end PolyhedronAndInscribed

/-! ### Quantitative inscribed polytope approximation (Bronshtein–Ivanov / Dudley) -/

section InscribedApproximation

private lemma exists_radius_subset_closedBall {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 1 ≤ R ∧ Ω ⊆ Metric.closedBall x₀ R := by
  obtain ⟨x₀, _⟩ := hne
  obtain ⟨r, hr⟩ := hcomp.isBounded.subset_closedBall x₀
  exact ⟨x₀, max 1 r, le_max_left _ _,
    hr.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

private noncomputable def gridCoord (R : ℝ) (k : ℕ) (m : Fin (k + 1)) : ℝ :=
  -2 * R + (4 * R / (k : ℝ)) * (m : ℝ)

private lemma exists_gridCoord_dist_le {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht_lo : -2 * R ≤ t) (ht_hi : t ≤ 2 * R) :
    ∃ m : Fin (k + 1), |t - gridCoord R k m| ≤ 2 * R / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set u : ℝ := (t + 2 * R) * (k : ℝ) / (4 * R)
  have hu_nonneg : 0 ≤ u := by
    have : 0 ≤ t + 2 * R := by linarith
    positivity
  have hu_le : u ≤ k := by
    have h1 : t + 2 * R ≤ 4 * R := by linarith
    have h4R : (0 : ℝ) < 4 * R := by positivity
    rw [div_le_iff₀ h4R]
    nlinarith
  set idx : ℕ := min k (Nat.floor (u + 1 / 2))
  have hidx_lt : idx < k + 1 := Nat.lt_succ_of_le (min_le_left _ _)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  have hdiff : t - gridCoord R k ⟨idx, hidx_lt⟩ = (4 * R / (k : ℝ)) * (u - (idx : ℝ)) := by
    simp only [gridCoord, u]
    field_simp [hk_pos.ne', hR.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  have habs_le : |u - (idx : ℝ)| ≤ 1 / 2 := by
    by_cases hfl : Nat.floor (u + 1 / 2) ≤ k
    · have hidx_eq : idx = Nat.floor (u + 1 / 2) := min_eq_right hfl
      rw [hidx_eq]
      have hlo : (Nat.floor (u + 1 / 2) : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by linarith)
      have hhi : u + 1 / 2 < (Nat.floor (u + 1 / 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      constructor <;> linarith
    · push Not at hfl
      have hidx_eq : idx = k := min_eq_left hfl.le
      rw [hidx_eq]
      have hk_lt : (k : ℝ) < u + 1 / 2 := by
        have hk1 : k + 1 ≤ Nat.floor (u + 1 / 2) := hfl
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ u + 1 / 2 :=
          (Nat.cast_le.mpr hk1).trans (Nat.floor_le (by linarith))
        push_cast at h1
        linarith
      rw [abs_le]
      constructor <;> linarith
  calc (4 * R / (k : ℝ)) * |u - (idx : ℝ)|
      ≤ (4 * R / (k : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left habs_le (by positivity)
    _ = 2 * R / (k : ℝ) := by ring

private noncomputable def facePoint {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (k : ℕ)
    (i : Fin n) (s : Bool) (c : {j : Fin n // j ≠ i} → Fin (k + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + WithLp.toLp 2 (fun j : Fin n ↦
    if h : j = i then (if s then 2 * R else -2 * R) else gridCoord R k (c ⟨j, h⟩))

private noncomputable def cubeFaceNet {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  Finset.univ.biUnion fun i : Fin n ↦
    Finset.univ.biUnion fun s : Bool ↦
      Finset.univ.image (facePoint x₀ R k i s)

private lemma card_cubeFaceNet_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) (k : ℕ) :
    (cubeFaceNet x₀ R k).card ≤ 2 * n * (k + 1) ^ (n - 1) := by
  classical
  have h1 : (cubeFaceNet x₀ R k).card ≤
      ∑ i : Fin n, (Finset.univ.biUnion fun s : Bool ↦
        Finset.univ.image (facePoint x₀ R k i s)).card :=
    Finset.card_biUnion_le
  refine h1.trans ?_
  have h2 : ∀ i : Fin n,
      (Finset.univ.biUnion fun s : Bool ↦ Finset.univ.image (facePoint x₀ R k i s)).card ≤
        2 * (k + 1) ^ (n - 1) := fun i ↦ by
    refine Finset.card_biUnion_le.trans ?_
    have hface : ∀ s : Bool,
        (Finset.univ.image (facePoint x₀ R k i s)).card ≤ (k + 1) ^ (n - 1) := fun s ↦ by
      refine Finset.card_image_le.trans ?_
      simp [Fintype.card_subtype_compl]
    calc ∑ s : Bool, (Finset.univ.image (facePoint x₀ R k i s)).card
        ≤ ∑ _s : Bool, (k + 1) ^ (n - 1) := Finset.sum_le_sum fun s _ ↦ hface s
      _ = 2 * (k + 1) ^ (n - 1) := by simp
  calc ∑ i : Fin n, (Finset.univ.biUnion fun s : Bool ↦
          Finset.univ.image (facePoint x₀ R k i s)).card
      ≤ ∑ _i : Fin n, 2 * (k + 1) ^ (n - 1) := Finset.sum_le_sum fun i _ ↦ h2 i
    _ = 2 * n * (k + 1) ^ (n - 1) := by simp [mul_comm, mul_left_comm]

private lemma cubeFaceNet_nonempty {n : ℕ} (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    (R : ℝ) (k : ℕ) : (cubeFaceNet x₀ R k).Nonempty := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let c₀ : {j : Fin n // j ≠ i₀} → Fin (k + 1) := fun _ ↦ ⟨0, Nat.succ_pos k⟩
  refine ⟨facePoint x₀ R k i₀ true c₀, ?_⟩
  simp only [cubeFaceNet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨i₀, true, c₀, rfl⟩

private lemma exists_mem_cubeFaceNet_dist_le {n : ℕ} (hn : 1 ≤ n)
    {x₀ y : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k)
    (hy_le : ∀ j, |(y - x₀).ofLp j| ≤ 2 * R)
    (hy_eq : ∃ i : Fin n, |(y - x₀).ofLp i| = 2 * R) :
    ∃ g ∈ cubeFaceNet x₀ R k, ‖y - g‖ ≤ 2 * R * Real.sqrt n / (k : ℝ) := by
  classical
  obtain ⟨i, hi⟩ := hy_eq
  have hsign : (y - x₀).ofLp i = 2 * R ∨ (y - x₀).ofLp i = -(2 * R) :=
    (abs_eq (by positivity)).mp hi
  let s : Bool := decide ((y - x₀).ofLp i = 2 * R)
  have hs_val : (if s then 2 * R else -2 * R) = (y - x₀).ofLp i := by
    rcases hsign with hpos | hneg
    · simp [s, hpos]
    · have hne : (y - x₀).ofLp i ≠ 2 * R := by linarith
      have hs_false : s = false := decide_eq_false hne
      rw [hs_false]
      simp [hneg]
  have hcoord : ∀ j : {j : Fin n // j ≠ i},
      ∃ m : Fin (k + 1), |(y - x₀).ofLp j.val - gridCoord R k m| ≤ 2 * R / (k : ℝ) := fun j ↦ by
    have hj := abs_le.mp (hy_le j.val)
    exact exists_gridCoord_dist_le hR hk (by linarith) (by linarith)
  let c : {j : Fin n // j ≠ i} → Fin (k + 1) := fun j ↦ (hcoord j).choose
  let g : EuclideanSpace ℝ (Fin n) := facePoint x₀ R k i s c
  have hg_mem : g ∈ cubeFaceNet x₀ R k := by
    simp only [cubeFaceNet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨i, s, c, rfl⟩
  refine ⟨g, hg_mem, ?_⟩
  have hsq : ‖y - g‖ ^ 2 ≤ (2 * R * Real.sqrt n / (k : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin n, ‖(y - g).ofLp j‖ ^ 2 ≤ (2 * R / (k : ℝ)) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs]
      have hj_eq : (y - g).ofLp j =
          (y - x₀).ofLp j -
            (if h : j = i then (if s then 2 * R else -2 * R) else gridCoord R k (c ⟨j, h⟩)) := by
        simp [g, facePoint, sub_sub]
      rw [hj_eq]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceDIte, hs_val, sub_self, abs_zero, zero_pow two_ne_zero]
        positivity
      · simp only [hji, ↓reduceDIte]
        have hc := (hcoord ⟨j, hji⟩).choose_spec
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have hsum : ∑ j : Fin n, ‖(y - g).ofLp j‖ ^ 2 ≤ ∑ _j : Fin n, (2 * R / (k : ℝ)) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    calc ∑ j : Fin n, ‖(y - g).ofLp j‖ ^ 2
        ≤ (n : ℝ) * (2 * R / (k : ℝ)) ^ 2 := by simpa using hsum
      _ = (2 * R * Real.sqrt n / (k : ℝ)) ^ 2 := by
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_nonneg]
        ring
  have hrhs_nonneg : 0 ≤ 2 * R * Real.sqrt n / (k : ℝ) := by positivity
  nlinarith [norm_nonneg (y - g)]

private lemma radialProject_sphere_eq {n : ℕ} {x₀ w : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hw : 2 * R ≤ ‖w - x₀‖) :
    GameTheory.hilbertProjection (Metric.closedBall x₀ (2 * R))
        (Metric.nonempty_closedBall.mpr (by positivity))
        (Metric.isClosed_closedBall.isComplete) (convex_closedBall x₀ (2 * R)) w =
      x₀ + ((2 * R) / ‖w - x₀‖) • (w - x₀) := by
  set p : EuclideanSpace ℝ (Fin n) := x₀ + ((2 * R) / ‖w - x₀‖) • (w - x₀)
  have hw_pos : 0 < ‖w - x₀‖ := lt_of_lt_of_le (by positivity) hw
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, show p - x₀ = ((2 * R) / ‖w - x₀‖) • (w - x₀) by
      simp [p], norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hw_pos.ne']
  · have hwp : w - p = (1 - (2 * R) / ‖w - x₀‖) • (w - x₀) := by
      simp only [p, sub_smul, one_smul]
      abel
    have hcoeff : 0 ≤ 1 - (2 * R) / ‖w - x₀‖ := by
      rw [sub_nonneg, div_le_one hw_pos]
      exact hw
    have hy_norm : ‖y - x₀‖ ≤ 2 * R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcs : inner ℝ (w - x₀) (y - x₀) ≤ ‖w - x₀‖ * ‖y - x₀‖ := real_inner_le_norm _ _
    have hin : inner ℝ (w - x₀) (y - p) ≤ 0 := by
      have hsplit : y - p = (y - x₀) - ((2 * R) / ‖w - x₀‖) • (w - x₀) := by
        simp only [p]
        abel
      rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hmul : (2 * R) / ‖w - x₀‖ * ‖w - x₀‖ ^ 2 = 2 * R * ‖w - x₀‖ := by
        field_simp [hw_pos.ne']
      rw [hmul]
      nlinarith [hy_norm, hcs, hw_pos]
    rw [hwp, inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff hin

private lemma exists_sphere_net {n : ℕ} (hn : 1 ≤ n) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      N.Nonempty ∧ N.card ≤ 2 * n * (k + 1) ^ (n - 1) ∧
        (∀ y' ∈ N, ‖y' - x₀‖ = 2 * R) ∧
        (∀ y : EuclideanSpace ℝ (Fin n), ‖y - x₀‖ = 2 * R →
          ∃ y' ∈ N, ‖y' - y‖ ≤ 2 * R * Real.sqrt n / (k : ℝ)) := by
  classical
  have hB_ne : (Metric.closedBall x₀ (2 * R)).Nonempty :=
    Metric.nonempty_closedBall.mpr (by positivity)
  have hB_comp : IsComplete (Metric.closedBall x₀ (2 * R)) := Metric.isClosed_closedBall.isComplete
  have hB_conv : Convex ℝ (Metric.closedBall x₀ (2 * R)) := convex_closedBall x₀ (2 * R)
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    GameTheory.hilbertProjection (Metric.closedBall x₀ (2 * R)) hB_ne hB_comp hB_conv
  let G := cubeFaceNet x₀ R k
  let N := G.image proj
  refine ⟨N, (cubeFaceNet_nonempty hn x₀ R k).image proj,
    Finset.card_image_le.trans (card_cubeFaceNet_le x₀ R k), ?_, ?_⟩
  · intro y' hy'
    rcases Finset.mem_image.mp hy' with ⟨g, hg, rfl⟩
    have hg_ge : 2 * R ≤ ‖g - x₀‖ := by
      simp only [G, cubeFaceNet, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at hg
      rcases hg with ⟨i, s, c, rfl⟩
      have hcoord : |(facePoint x₀ R k i s c - x₀).ofLp i| = 2 * R := by
        simp only [facePoint, add_sub_cancel_left]
        cases s <;> simp [abs_of_pos hR]
      calc 2 * R = |(facePoint x₀ R k i s c - x₀).ofLp i| := hcoord.symm
        _ = ‖(facePoint x₀ R k i s c - x₀).ofLp i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖facePoint x₀ R k i s c - x₀‖ := PiLp.norm_apply_le _ i
    have hproj := radialProject_sphere_eq hR hg_ge
    have hg_pos : 0 < ‖g - x₀‖ := lt_of_lt_of_le (by positivity) hg_ge
    change ‖proj g - x₀‖ = 2 * R
    rw [show proj g = x₀ + ((2 * R) / ‖g - x₀‖) • (g - x₀) from hproj, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hg_pos.ne']
  · intro y hy
    have hy_pos : 0 < ‖y - x₀‖ := by linarith
    have hsup_pos : ∃ i : Fin n, 0 < |(y - x₀).ofLp i| ∧
        ∀ j : Fin n, |(y - x₀).ofLp j| ≤ |(y - x₀).ofLp i| := by
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |(y - x₀).ofLp j|) hne_fin
      refine ⟨i, ?_, fun j ↦ hi j (Finset.mem_univ j)⟩
      by_contra hle
      push Not at hle
      have hall : ∀ j : Fin n, (y - x₀).ofLp j = 0 := fun j ↦
        abs_eq_zero.mp (le_antisymm ((hi j (Finset.mem_univ j)).trans hle) (abs_nonneg _))
      have hy0 : y - x₀ = 0 := by ext j; exact hall j
      rw [hy0, norm_zero] at hy_pos
      exact lt_irrefl 0 hy_pos
    obtain ⟨i, hi_pos, hi_max⟩ := hsup_pos
    let M : ℝ := |(y - x₀).ofLp i|
    have hM_le : M ≤ 2 * R := by
      calc M = ‖(y - x₀).ofLp i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖y - x₀‖ := PiLp.norm_apply_le _ i
        _ = 2 * R := hy
    let lam : ℝ := (2 * R) / M
    have hlam_ge : 1 ≤ lam := (one_le_div hi_pos).mpr hM_le
    let w : EuclideanSpace ℝ (Fin n) := x₀ + lam • (y - x₀)
    have hw_norm : ‖w - x₀‖ = lam * (2 * R) := by
      rw [show w - x₀ = lam • (y - x₀) by simp [w], norm_smul,
        Real.norm_of_nonneg (by positivity), hy]
    have hw_ge : 2 * R ≤ ‖w - x₀‖ := by
      rw [hw_norm]; nlinarith
    have hw_proj : proj w = y := by
      change GameTheory.hilbertProjection (Metric.closedBall x₀ (2 * R)) hB_ne hB_comp hB_conv w = y
      rw [radialProject_sphere_eq hR hw_ge, show w - x₀ = lam • (y - x₀) by simp [w],
        norm_smul, Real.norm_of_nonneg (by positivity), hy, smul_smul]
      have hlam_pos : 0 < lam := by positivity
      have hcoeff : 2 * R / (lam * (2 * R)) * lam = 1 := by
        field_simp [hR.ne', hlam_pos.ne']
      rw [hcoeff, one_smul, add_sub_cancel]
    have hw_le : ∀ j, |(w - x₀).ofLp j| ≤ 2 * R := fun j ↦ by
      have hlam_pos : 0 < lam := by positivity
      have hcoord : (w - x₀).ofLp j = lam * (y - x₀).ofLp j := by simp [w]
      rw [hcoord, abs_mul, abs_of_pos hlam_pos]
      calc lam * |(y - x₀).ofLp j| ≤ lam * M := mul_le_mul_of_nonneg_left (hi_max j) hlam_pos.le
        _ = 2 * R := div_mul_cancel₀ (2 * R) hi_pos.ne'
    have hw_eq : ∃ j : Fin n, |(w - x₀).ofLp j| = 2 * R := by
      refine ⟨i, ?_⟩
      have hlam_pos : 0 < lam := by positivity
      have hcoord : (w - x₀).ofLp i = lam * (y - x₀).ofLp i := by simp [w]
      rw [hcoord, abs_mul, abs_of_pos hlam_pos]
      exact div_mul_cancel₀ (2 * R) hi_pos.ne'
    obtain ⟨g, hgG, hgw⟩ := exists_mem_cubeFaceNet_dist_le hn hR hk hw_le hw_eq
    refine ⟨proj g, Finset.mem_image_of_mem proj hgG, ?_⟩
    have hlip := GameTheory.lipschitzWith_one_hilbertProjection
      (Metric.closedBall x₀ (2 * R)) hB_ne hB_comp hB_conv
    have hdist : dist (proj g) (proj w) ≤ 1 * dist g w := by
      simpa [proj] using lipschitzWith_iff_dist_le_mul.mp hlip g w
    rw [hw_proj, one_mul, dist_eq_norm, dist_eq_norm, norm_sub_rev g w] at hdist
    exact hdist.trans hgw

private lemma hilbertProjection_mem_frontier_of_not_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {z : E} (hz : z ∉ K) :
    GameTheory.hilbertProjection K hne hcomp hconv z ∈ frontier K := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv z
  have hpK : p ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv z
  have hp_cl : p ∈ closure K := subset_closure hpK
  refine ⟨hp_cl, ?_⟩
  intro hp_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
  obtain ⟨r, hr, hball⟩ := hp_int
  have hne_zp : z - p ≠ 0 := sub_ne_zero.mpr fun heq ↦ hz (heq ▸ hpK)
  have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr hne_zp
  let t : ℝ := min 1 ((r / 2) / ‖z - p‖)
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  let y : E := p + t • (z - p)
  have hy_ball : y ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show y - p = t • (z - p) by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖z - p‖ ≤ ((r / 2) / ‖z - p‖) * ‖z - p‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = r / 2 := div_mul_cancel₀ _ hnorm_pos.ne'
      _ < r := by linarith
  have hyK : y ∈ K := hball hy_ball
  have hle : inner ℝ (z - p) (y - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hyK
  have hpos : 0 < inner ℝ (z - p) (y - p) := by
    rw [show y - p = t • (z - p) by simp [y], inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  linarith

private lemma norm_sub_hilbertProjection_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) {w : E} (hw : w ∈ K) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ≤ ‖z - w‖ := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv z
  have hobt : inner ℝ (z - p) (w - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hw
  have hsplit : z - w = (z - p) - (w - p) := by abel
  have hsq : ‖z - p‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    have hrhs : ‖z - w‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * inner ℝ (z - p) (w - p) + ‖w - p‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real]
    nlinarith [hrhs, sq_nonneg ‖w - p‖, hobt]
  nlinarith [norm_nonneg (z - p), norm_nonneg (z - w)]

private lemma exists_inscribedPolytope_grid_bound {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hΩ_sub : Ω ⊆ Metric.closedBall x₀ R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
      S.Nonempty ∧ S.card ≤ 2 * n * (k + 1) ^ (n - 1) ∧
        (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
        Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
          2 * R * (n : ℝ) / ((k : ℝ) ^ 2) := by
  classical
  have hΩ_compl : IsComplete Ω := hcomp.isComplete
  let projΩ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    GameTheory.hilbertProjection Ω hne hΩ_compl hconv
  obtain ⟨N, hN_ne, hN_card, hN_sph, hN_net⟩ := exists_sphere_net hn x₀ hR hk
  let S : Finset (EuclideanSpace ℝ (Fin n)) := N.image projΩ
  have hS_ne : S.Nonempty := hN_ne.image projΩ
  have hS_card : S.card ≤ 2 * n * (k + 1) ^ (n - 1) := Finset.card_image_le.trans hN_card
  have hS_front : (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨y', hy'N, rfl⟩
    have hy'_not : y' ∉ Ω := by
      intro hy'Ω
      have hle : ‖y' - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hΩ_sub hy'Ω
      linarith [hN_sph y' hy'N]
    exact hilbertProjection_mem_frontier_of_not_mem hne hΩ_compl hconv hy'_not
  let P : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))
  have hP_sub : P ⊆ Ω :=
    convexHull_min (hS_front.trans (frontier_subset_iff_isClosed.mpr hcomp.isClosed)) hconv
  have hP_ne : P.Nonempty := hS_ne.to_set.convexHull
  have hP_comp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  let δ : ℝ := 2 * R * Real.sqrt n / (k : ℝ)
  have hbound_nonneg : 0 ≤ 2 * R * (n : ℝ) / ((k : ℝ) ^ 2) := by positivity
  refine ⟨S, hS_ne, hS_card, hS_front, ?_⟩
  refine Metric.hausdorffDist_le_of_mem_dist hbound_nonneg ?_ ?_
  · intro z hzP
    exact ⟨z, hP_sub hzP, by simp [hbound_nonneg]⟩
  · intro z hzΩ
    let p : EuclideanSpace ℝ (Fin n) :=
      GameTheory.hilbertProjection P hP_ne hP_comp.isComplete hP_conv z
    have hpP : p ∈ P := GameTheory.hilbertProjection_mem P hP_ne hP_comp.isComplete hP_conv z
    refine ⟨p, hpP, ?_⟩
    by_cases hzp : z = p
    · rw [hzp, dist_self]; exact hbound_nonneg
    · have hnorm_pos : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzp)
      let u : EuclideanSpace ℝ (Fin n) := ‖z - p‖⁻¹ • (z - p)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨x, hxΩ, hx_max⟩ :=
        hcomp.exists_isMaxOn hne
          (continuous_const.inner continuous_id : Continuous fun w ↦ inner ℝ u w).continuousOn
      have hx_ball : ‖x - x₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hΩ_sub hxΩ
      let φ : ℝ → ℝ := fun t ↦ ‖(x + t • u) - x₀‖
      have hφ_cont : Continuous φ :=
        ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm
      have hφ_lo : φ R ≤ 2 * R := by
        dsimp only [φ]
        calc ‖(x + R • u) - x₀‖ = ‖(x - x₀) + R • u‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖R • u‖ := norm_add_le _ _
          _ ≤ R + R := by
            rw [norm_smul, Real.norm_of_nonneg hR.le, hu_norm, mul_one]
            linarith
          _ = 2 * R := by ring
      have hφ_hi : 2 * R ≤ φ (3 * R) := by
        dsimp only [φ]
        have htri := norm_sub_norm_le ((3 * R) • u) (x₀ - x)
        have hsub_eq : (3 * R) • u - (x₀ - x) = (x + (3 * R) • u) - x₀ := by abel
        rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one,
          norm_sub_rev x₀ x] at htri
        linarith
      have hmem_Icc : 2 * R ∈ Icc (φ R) (φ (3 * R)) := ⟨hφ_lo, hφ_hi⟩
      obtain ⟨t, ht_Icc, ht_eq⟩ :=
        intermediate_value_Icc (show R ≤ 3 * R by linarith) hφ_cont.continuousOn hmem_Icc
      let y : EuclideanSpace ℝ (Fin n) := x + t • u
      have hy_sph : ‖y - x₀‖ = 2 * R := ht_eq
      obtain ⟨y', hy'N, hy'_dist⟩ := hN_net y hy_sph
      let x' : EuclideanSpace ℝ (Fin n) := projΩ y'
      have hx'S : x' ∈ (↑S : Set (EuclideanSpace ℝ (Fin n))) :=
        Finset.mem_image_of_mem projΩ hy'N
      have hx'P : x' ∈ P := subset_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n))) hx'S
      have hmin : ‖y' - x'‖ ≤ ‖y' - x‖ :=
        norm_sub_hilbertProjection_le hne hΩ_compl hconv y' hxΩ
      have hsq_le : ‖y' - x'‖ ^ 2 ≤ ‖y' - x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmin 2
      have hsplit1 : y' - x' = (y' - y) + (t • u + (x - x')) := by
        simp only [y]; abel
      have hsplit2 : y' - x = (y' - y) + t • u := by
        simp only [y]; abel
      have hquad : 2 * t * inner ℝ u (x - x') ≤ ‖y' - y‖ ^ 2 := by
        have h1 : ‖y' - x'‖ ^ 2 =
            ‖y' - y‖ ^ 2 + 2 * inner ℝ (y' - y) (t • u + (x - x')) + ‖t • u + (x - x')‖ ^ 2 := by
          rw [hsplit1, norm_add_sq_real]
        have h2 : ‖y' - x‖ ^ 2 =
            ‖y' - y‖ ^ 2 + 2 * inner ℝ (y' - y) (t • u) + ‖t • u‖ ^ 2 := by
          rw [hsplit2, norm_add_sq_real]
        have h3 : ‖t • u + (x - x')‖ ^ 2 =
            ‖t • u‖ ^ 2 + 2 * t * inner ℝ u (x - x') + ‖x - x'‖ ^ 2 := by
          rw [norm_add_sq_real, inner_smul_left, conj_trivial]
          ring
        have h4 : inner ℝ (y' - y) (t • u + (x - x')) =
            inner ℝ (y' - y) (t • u) + inner ℝ (y' - y) (x - x') := inner_add_right _ _ _
        have hcs : -inner ℝ (y' - y) (x - x') ≤ ‖y' - y‖ * ‖x - x'‖ := by
          rw [← inner_neg_right]
          exact (real_inner_le_norm (y' - y) (-(x - x'))).trans_eq (by rw [norm_neg])
        have ham : 2 * (‖y' - y‖ * ‖x - x'‖) ≤ ‖y' - y‖ ^ 2 + ‖x - x'‖ ^ 2 := by
          nlinarith [sq_nonneg (‖y' - y‖ - ‖x - x'‖)]
        linarith [hsq_le, h1, h2, h3, h4, hcs, ham]
      have hzp_eq : ‖z - p‖ = inner ℝ u (z - p) := by
        simp only [u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hnorm_pos.ne']
      have hzp_le_uxp : inner ℝ u (z - p) ≤ inner ℝ u (x - p) := by
        have hzx : inner ℝ u z ≤ inner ℝ u x := hx_max hzΩ
        rw [inner_sub_right, inner_sub_right]
        linarith
      have huxp_le_uxx' : inner ℝ u (x - p) ≤ inner ℝ u (x - x') := by
        have hobt : inner ℝ (z - p) (x' - p) ≤ 0 :=
          GameTheory.inner_hilbertProjection_le_zero hP_ne hP_comp.isComplete hP_conv z hx'P
        have hu_obt : inner ℝ u (x' - p) ≤ 0 := by
          simp only [u, inner_smul_left, conj_trivial]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hobt
        rw [inner_sub_right] at hu_obt
        rw [inner_sub_right, inner_sub_right]
        linarith
      have hinner_le : inner ℝ u (x - x') ≤ δ ^ 2 / (2 * R) := by
        have hsq_δ : ‖y' - y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy'_dist 2
        have ht_pos : 0 < t := lt_of_lt_of_le hR ht_Icc.1
        have hinner_nonneg : 0 ≤ inner ℝ u (x - x') := by
          linarith [hnorm_pos, hzp_eq, hzp_le_uxp, huxp_le_uxx']
        have h2R_le : 2 * R * inner ℝ u (x - x') ≤ 2 * t * inner ℝ u (x - x') := by
          nlinarith [ht_Icc.1, hinner_nonneg]
        have h2R_δ : 2 * R * inner ℝ u (x - x') ≤ δ ^ 2 := by linarith [h2R_le, hquad, hsq_δ]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
        linarith
      have hδ_simp : δ ^ 2 / (2 * R) = 2 * R * (n : ℝ) / ((k : ℝ) ^ 2) := by
        simp only [δ]
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_nonneg]
        field_simp [hR.ne', hk_ne]
      rw [dist_eq_norm]
      linarith [hzp_eq, hzp_le_uxp, huxp_le_uxx', hinner_le, hδ_simp]

/-- Quantitative Bronshtein–Ivanov / Dudley inscribed polytope approximation theorem: in dimension
`n ≥ 2`, every nonempty compact convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)` admits a constant `C > 0`
such that for every vertex budget `s ≥ 1` there is a nonempty finite subset `S ⊆ frontier Ω` with
`S.card ≤ s` whose convex hull lies within Hausdorff distance `C / s ^ (2 / (n - 1))` of `Ω`. -/
theorem exists_inscribedPolytope_hausdorffDist_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) :
    ∃ C > 0, ∀ s : ℕ, 1 ≤ s →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        S.Nonempty ∧ S.card ≤ s ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
          Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
            C / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
  classical
  obtain ⟨x₀, R, hR1, hΩ_sub⟩ := exists_radius_subset_closedBall hcomp hne
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hn1 : 1 ≤ n := by omega
  have hm_pos : 0 < n - 1 := by omega
  have hm_real : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub hn1
  have hm_real_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    rw [← hm_real]; exact Nat.cast_pos.mpr hm_pos
  let s₀ : ℕ := 2 * n * 2 ^ (n - 1)
  have hs₀_pos : 0 < s₀ := by positivity
  let C₁ : ℝ := 2 * R * (s₀ : ℝ) ^ (2 / ((n : ℝ) - 1))
  let C₂ : ℝ := 18 * R * (n : ℝ) * ((2 * n : ℕ) : ℝ) ^ (2 / ((n : ℝ) - 1))
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C₁) (le_max_left _ _)
  refine ⟨C, hC_pos, fun s hs ↦ ?_⟩
  by_cases hs_small : s < s₀
  · -- Small `s`: a single boundary point suffices since `Ω ⊆ closedBall x₀ R` has diameter `≤ 2 R`.
    obtain ⟨S₁, hS₁_ne, _, hS₁_front, _⟩ :=
      exists_inscribedPolytope_grid_bound hn1 hne hcomp hconv hR_pos hΩ_sub (k := 1) le_rfl
    obtain ⟨q, hqS₁⟩ := hS₁_ne
    refine ⟨{q}, Finset.singleton_nonempty q, by simpa using hs, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact hx ▸ hS₁_front hqS₁
    · have hqΩ : q ∈ Ω := frontier_subset_iff_isClosed.mpr hcomp.isClosed (hS₁_front hqS₁)
      have hq_ball : ‖q - x₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hΩ_sub hqΩ
      have hhd_le : Metric.hausdorffDist (convexHull ℝ ({q} : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
          2 * R := by
        rw [convexHull_singleton]
        refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          exact ⟨q, hqΩ, by rw [hx, dist_self]; positivity⟩
        · intro z hz
          refine ⟨q, Set.mem_singleton q, ?_⟩
          rw [dist_eq_norm]
          have hz_ball : ‖z - x₀‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hΩ_sub hz
          calc ‖z - q‖ = ‖(z - x₀) - (q - x₀)‖ := by congr 1; abel
            _ ≤ ‖z - x₀‖ + ‖q - x₀‖ := norm_sub_le _ _
            _ ≤ R + R := add_le_add hz_ball hq_ball
            _ = 2 * R := by ring
      have hs_le_s₀ : (s : ℝ) ≤ (s₀ : ℝ) := Nat.cast_le.mpr hs_small.le
      have hrpow_le : (s : ℝ) ^ (2 / ((n : ℝ) - 1)) ≤ (s₀ : ℝ) ^ (2 / ((n : ℝ) - 1)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg s) hs_le_s₀ (by positivity)
      have hrpow_pos : 0 < (s : ℝ) ^ (2 / ((n : ℝ) - 1)) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) _
      have h2R_le : 2 * R ≤ C₁ / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
        rw [le_div_iff₀ hrpow_pos]
        dsimp only [C₁]
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hC₁_le : C₁ / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) ≤ C / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hrpow_pos.le
      simpa using hhd_le.trans (h2R_le.trans hC₁_le)
  · -- Large `s ≥ s₀`: choose `k = floor((s / (2n))^(1 / (n - 1))) - 1 ≥ 1`.
    push Not at hs_small
    set t : ℝ := ((s : ℝ) / ((2 * n : ℕ) : ℝ)) ^ (1 / ((n : ℝ) - 1))
    have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_ge_two : (2 : ℝ) ≤ t := by
      have hdiv : (2 : ℝ) ^ (n - 1) ≤ (s : ℝ) / ((2 * n : ℕ) : ℝ) := by
        rw [le_div_iff₀ h2n_pos]
        have hs₀_le : ((2 * n * 2 ^ (n - 1) : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_small
        push_cast at hs₀_le ⊢
        linarith
      have h2_eq : (2 : ℝ) = ((2 : ℝ) ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (n - 1), ← Real.rpow_mul zero_le_two, hm_real,
          mul_one_div_cancel hm_real_pos.ne', Real.rpow_one]
      rw [h2_eq]
      exact Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    let m : ℕ := Nat.floor t
    have hm_ge2 : 2 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact ht_ge_two)
    let k : ℕ := m - 1
    have hk1 : 1 ≤ k := by omega
    have hk_add : k + 1 = m := by omega
    obtain ⟨S, hS_ne, hS_card, hS_front, hS_dist⟩ :=
      exists_inscribedPolytope_grid_bound hn1 hne hcomp hconv hR_pos hΩ_sub hk1
    refine ⟨S, hS_ne, ?_, hS_front, ?_⟩
    · -- Cardinality bound `2n * (k + 1)^(n - 1) ≤ s`.
      have hm_le_t : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
      have hm_pow_le : ((m : ℝ) ^ (n - 1)) ≤ (s : ℝ) / ((2 * n : ℕ) : ℝ) := by
        have h1 : (m : ℝ) ^ (n - 1) ≤ t ^ (n - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_t (n - 1)
        have ht_pow : t ^ (n - 1) = (s : ℝ) / ((2 * n : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast t (n - 1)]
          dsimp only [t]
          rw [← Real.rpow_mul (by positivity), hm_real, one_div_mul_cancel hm_real_pos.ne',
            Real.rpow_one]
        exact h1.trans_eq ht_pow
      have hreal_le : ((2 * n * (k + 1) ^ (n - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
        rw [hk_add]
        have hmul := (le_div_iff₀ h2n_pos).mp hm_pow_le
        push_cast at hmul ⊢
        linarith
      exact hS_card.trans (Nat.cast_le.mp hreal_le)
    · -- Hausdorff bound `2 R n / k^2 ≤ C / s^(2 / (n - 1))`.
      have ht_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have hm_le_3k : (m : ℝ) + 1 ≤ 3 * (k : ℝ) := by
        have hnat : m + 1 ≤ 3 * k := by omega
        exact_mod_cast hnat
      have ht_le_3k : t ≤ 3 * (k : ℝ) := le_trans ht_lt.le hm_le_3k
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_two ht_ge_two
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hinv_k : 1 / (k : ℝ) ^ 2 ≤ 9 / t ^ 2 := by
        have hsq : t ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by nlinarith [ht_le_3k, ht_pos]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have ht_sq :
          t ^ 2 = (s : ℝ) ^ (2 / ((n : ℝ) - 1)) / ((2 * n : ℕ) : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
        rw [← Real.rpow_natCast t 2]
        dsimp only [t]
        rw [← Real.rpow_mul (by positivity), Nat.cast_ofNat, one_div_mul_eq_div,
          Real.div_rpow (Nat.cast_nonneg s) h2n_pos.le]
      have hstep : 2 * R * (n : ℝ) / (k : ℝ) ^ 2 ≤ C₂ / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
        have hmul : 2 * R * (n : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 2 * R * (n : ℝ) * (9 / t ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_k (by positivity)
        have hlhs : 2 * R * (n : ℝ) * (1 / (k : ℝ) ^ 2) = 2 * R * (n : ℝ) / (k : ℝ) ^ 2 := by ring
        have hrhs : 2 * R * (n : ℝ) * (9 / t ^ 2) = C₂ / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
          rw [ht_sq]
          dsimp only [C₂]
          have hs_rpow_ne : (s : ℝ) ^ (2 / ((n : ℝ) - 1)) ≠ 0 :=
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) _).ne'
          have h2n_rpow_ne : ((2 * n : ℕ) : ℝ) ^ (2 / ((n : ℝ) - 1)) ≠ 0 :=
            (Real.rpow_pos_of_pos h2n_pos _).ne'
          field_simp [hs_rpow_ne, h2n_rpow_ne]
          ring
        linarith
      have hC₂_le : C₂ / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) ≤ C / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) :=
        div_le_div_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg s) _)
      exact hS_dist.trans (hstep.trans hC₂_le)

/-- In dimension `n ≥ 2`, the topological boundary `frontier Ω` of any nontrivial compact convex
subset `Ω ⊆ EuclideanSpace ℝ (Fin n)` is infinite. -/
theorem infinite_frontier_of_nontrivial_compact_convex {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hnt : Ω.Nontrivial) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) : (frontier Ω).Infinite := by
  classical
  -- Either `Ω` has empty interior (so `frontier Ω = Ω`, which contains an infinite segment),
  -- or `Ω` contains a closed ball around an interior point (whose radial boundary points inject
  -- from the infinite unit sphere in dimension `n ≥ 2`).
  by_cases hint : (interior Ω).Nonempty
  · obtain ⟨c, hc_int⟩ := hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hc_int
    obtain ⟨r, hr_pos, hball⟩ := hc_int
    -- Construct a unit pair `e₀, e₁` in `EuclideanSpace ℝ (Fin n)`.
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have horth : inner ℝ e₀ e₁ = 0 := by
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hi₀₁ h).elim), mul_zero]
    let u : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
    have hu_norm : ∀ θ, ‖u θ‖ = 1 := fun θ ↦ by
      have hsq : ‖u θ‖ ^ 2 = 1 := by
        dsimp only [u]
        rw [norm_add_sq_real, norm_smul, norm_smul, he₀, he₁, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, horth]
        simp only [conj_trivial, mul_zero]
        nlinarith [Real.cos_sq_add_sin_sq θ]
      nlinarith [norm_nonneg (u θ)]
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall c
    -- For each angle `θ ∈ Ioo 0 (π / 2)`, take the maximal radial parameter `t(θ) ≥ r / 2` with
    -- `c + t(θ) • u θ ∈ Ω`.
    let radSet : ℝ → Set ℝ := fun θ ↦ {t : ℝ | 0 ≤ t ∧ c + t • u θ ∈ Ω}
    have hrad_bdd : ∀ θ, BddAbove (radSet θ) := fun θ ↦ ⟨max M 0, fun t ⟨ht0, htΩ⟩ ↦ by
      have hle : ‖(c + t • u θ) - c‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hM htΩ
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, hu_norm θ, mul_one] at hle
      exact hle.trans (le_max_left _ _)⟩
    have hrad_half : ∀ θ, r / 2 ∈ radSet θ := fun θ ↦ by
      refine ⟨by positivity, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu_norm θ, mul_one]
      linarith
    let rad : ℝ → ℝ := fun θ ↦ sSup (radSet θ)
    have hrad_pos : ∀ θ, 0 < rad θ := fun θ ↦
      lt_of_lt_of_le (by positivity : (0 : ℝ) < r / 2) (le_csSup (hrad_bdd θ) (hrad_half θ))
    let f : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ c + rad θ • u θ
    have hf_front : ∀ θ, f θ ∈ frontier Ω := fun θ ↦ by
      have hclosed_ray : IsClosed (radSet θ) := by
        have hcont : Continuous (fun t : ℝ ↦ c + t • u θ) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact isClosed_Ici.inter (hcomp.isClosed.preimage hcont)
      have hmem : rad θ ∈ radSet θ := hclosed_ray.csSup_mem ⟨r / 2, hrad_half θ⟩ (hrad_bdd θ)
      refine ⟨subset_closure hmem.2, ?_⟩
      intro hint_f
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint_f
      obtain ⟨ε, hε, hε_ball⟩ := hint_f
      have hmore : rad θ + ε / 2 ∈ radSet θ := by
        refine ⟨by linarith [hrad_pos θ], hε_ball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (c + (rad θ + ε / 2) • u θ) - f θ = (ε / 2) • u θ := by
          simp only [f, add_smul]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm θ, mul_one]
        linarith
      linarith [le_csSup (hrad_bdd θ) hmore]
    have hf_inj : InjOn f (Ioo 0 (Real.pi / 2)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have hsub : rad θ₁ • u θ₁ = rad θ₂ • u θ₂ := by
        simpa [f] using congrArg (fun x ↦ x - c) heq
      have hnorm_eq : rad θ₁ = rad θ₂ := by
        have h1 := congrArg (fun x ↦ ‖x‖) hsub
        simp only [norm_smul, Real.norm_of_nonneg (hrad_pos _).le, hu_norm, mul_one] at h1
        exact h1
      have hu_eq : u θ₁ = u θ₂ := by
        rw [hnorm_eq] at hsub
        exact smul_right_injective _ (hrad_pos θ₂).ne' hsub
      have hcos : Real.cos θ₁ = Real.cos θ₂ := by
        have h := congrArg (fun x ↦ inner ℝ e₀ x) hu_eq
        simp only [u, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow,
          horth, mul_zero, mul_one, add_zero] at h
        exact h
      exact Real.injOn_cos ⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩
        ⟨hθ₂.1.le, by linarith [hθ₂.2, Real.pi_pos]⟩ hcos
    have hinf_Ioo : (Ioo (0 : ℝ) (Real.pi / 2)).Infinite :=
      Set.Ioo_infinite (by positivity)
    exact (hinf_Ioo.image hf_inj).mono (by rintro _ ⟨θ, _, rfl⟩; exact hf_front θ)
  · rw [Set.not_nonempty_iff_eq_empty] at hint
    have hfront_eq : frontier Ω = Ω := by
      rw [frontier, hcomp.isClosed.closure_eq, hint, sdiff_empty]
    rw [hfront_eq]
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
    have hg_mem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Ω := fun t ⟨ht0, ht1⟩ ↦
      hconv hx hy (by linarith) ht0 (by ring)
    have hg_inj : InjOn g (Icc (0 : ℝ) 1) := by
      intro t₁ _ t₂ _ heq
      have hsub : (t₁ - t₂) • (y - x) = 0 := by
        have h1 : g t₁ - g t₂ = 0 := sub_eq_zero.mpr heq
        have h2 : g t₁ - g t₂ = (t₁ - t₂) • (y - x) := by
          simp only [g, sub_smul, smul_sub, one_smul]
          abel
        rw [← h2]; exact h1
      rcases smul_eq_zero.mp hsub with h0 | hyx
      · exact sub_eq_zero.mp h0
      · exact (hxy (sub_eq_zero.mp hyx).symm).elim
    exact (Set.Icc_infinite zero_lt_one).image hg_inj |>.mono
      (by rintro _ ⟨t, ht, rfl⟩; exact hg_mem t ht)

/-- Exact-cardinality refinement of `Convex.exists_inscribedPolytope_hausdorffDist_le`: when
`frontier Ω` is infinite, the inscribed vertex set can be padded to have exact cardinality `s`. -/
theorem exists_inscribedPolytope_card_eq_hausdorffDist_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) (hinf : (frontier Ω).Infinite) :
    ∃ C > 0, ∀ s : ℕ, 1 ≤ s →
      ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        S.card = s ∧ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω ∧
          Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
            C / (s : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
  classical
  obtain ⟨C, hC, happrox⟩ := exists_inscribedPolytope_hausdorffDist_le hn hne hcomp hconv
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  obtain ⟨S₀, hS₀_ne, hS₀_card, hS₀_front, hS₀_dist⟩ := happrox s hs
  have hdiff_inf : (frontier Ω \ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))).Infinite :=
    hinf.sdiff S₀.finite_toSet
  obtain ⟨T, hT_sub, hT_card⟩ := hdiff_inf.exists_subset_card_eq (s - S₀.card)
  have hdisj : Disjoint S₀ T := by
    rw [Finset.disjoint_left]
    intro x hxS₀ hxT
    exact (hT_sub hxT).2 hxS₀
  let S : Finset (EuclideanSpace ℝ (Fin n)) := S₀ ∪ T
  have hS_card : S.card = s := by
    rw [Finset.card_union_of_disjoint hdisj, hT_card]
    omega
  have hS_front : (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ frontier Ω := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS₀ | hxT
    · exact hS₀_front hxS₀
    · exact (hT_sub hxT).1
  have hP₀_sub_P : convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_mono (by intro x hx; exact Finset.mem_union_left T hx)
  have hP_sub_Ω : convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ω :=
    convexHull_min (hS_front.trans (frontier_subset_iff_isClosed.mpr hcomp.isClosed)) hconv
  have hP₀_comp : IsCompact (convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
    S₀.finite_toSet.isCompact_convexHull ℝ
  have hP₀_ne : (convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
    hS₀_ne.to_set.convexHull
  have hhd_le : Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) Ω ≤
      Metric.hausdorffDist (convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))) Ω := by
    have hfin : Metric.hausdorffEDist
        (convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))) Ω ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hP₀_ne hne
        hP₀_comp.isBounded hcomp.isBounded
    refine Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg ?_ ?_
    · intro x hxP
      rw [Metric.infDist_zero_of_mem (hP_sub_Ω hxP)]
      exact Metric.hausdorffDist_nonneg
    · intro z hzΩ
      have hmono : Metric.infDist z (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin n)))) ≤
          Metric.infDist z (convexHull ℝ (↑S₀ : Set (EuclideanSpace ℝ (Fin n)))) :=
        Metric.infDist_le_infDist_of_subset hP₀_sub_P hP₀_ne
      have hle := Metric.infDist_le_hausdorffDist_of_mem hzΩ (by rwa [Metric.hausdorffEDist_comm])
      rw [Metric.hausdorffDist_comm] at hle
      exact hmono.trans hle
  exact ⟨S, hS_card, hS_front, hhd_le.trans hS₀_dist⟩

/-- Sequential Hausdorff convergence of inscribed polytopes: in dimension `n ≥ 2`, every nonempty
compact convex set `Ω` admits a sequence of inscribed polytopes `D_k` with `D_k → Ω` in Hausdorff
distance. -/
theorem exists_inscribedPolytope_tendsto_hausdorffDist {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) :
    ∃ D : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, IsInscribedPolytope Ω (D k)) ∧
        Tendsto (fun k ↦ Metric.hausdorffDist (D k) Ω) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, happrox⟩ := exists_inscribedPolytope_hausdorffDist_le hn hne hcomp hconv
  let S : ℕ → Finset (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (happrox (k + 1) (Nat.succ_pos k)).choose
  let D : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    convexHull ℝ (↑(S k) : Set (EuclideanSpace ℝ (Fin n)))
  refine ⟨D, fun k ↦ ?_, ?_⟩
  · have hspec := (happrox (k + 1) (Nat.succ_pos k)).choose_spec
    exact ⟨S k, hspec.1, hspec.2.2.1, rfl⟩
  · have hexp_pos : (0 : ℝ) < 2 / ((n : ℝ) - 1) := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      positivity
    have htend_rhs : Tendsto (fun k : ℕ ↦ C / ((k + 1 : ℕ) : ℝ) ^ (2 / ((n : ℝ) - 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(2 / ((n : ℝ) - 1)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hexp_pos
      have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h3 := (h1.comp h2).const_mul C
      rw [mul_zero] at h3
      refine h3.congr fun k ↦ ?_
      simp only [Function.comp_apply, div_eq_mul_inv]
      rw [Real.rpow_neg (Nat.cast_nonneg (k + 1))]
    refine squeeze_zero (fun k ↦ Metric.hausdorffDist_nonneg) (fun k ↦ ?_) htend_rhs
    exact (happrox (k + 1) (Nat.succ_pos k)).choose_spec.2.2.2

end InscribedApproximation

/-! ### Uniform outer-ball support and projection-perturbation bounds -/

section OuterBallSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `Ω` of a real inner product space `E` has *uniform outer-ball support* with curvature
parameter `ν > 0` if at every point `x ∈ Ω` and every outward unit normal `u` supporting `Ω` at
`x`, the entire set `Ω` is contained in the closed ball of radius `ν⁻¹` centered at
`x - ν⁻¹ • u`. -/
def HasOuterBallSupport (ν : ℝ) (Ω : Set E) : Prop :=
  0 < ν ∧ ∀ x ∈ Ω, ∀ u : E, ‖u‖ = 1 → (∀ w ∈ Ω, inner ℝ u (w - x) ≤ 0) →
    Ω ⊆ Metric.closedBall (x - ν⁻¹ • u) ν⁻¹

/-- Definitional unfolding of `Convex.HasOuterBallSupport`. -/
theorem hasOuterBallSupport_def (ν : ℝ) (Ω : Set E) :
    HasOuterBallSupport ν Ω =
      (0 < ν ∧ ∀ x ∈ Ω, ∀ u : E, ‖u‖ = 1 → (∀ w ∈ Ω, inner ℝ u (w - x) ≤ 0) →
        Ω ⊆ Metric.closedBall (x - ν⁻¹ • u) ν⁻¹) :=
  rfl

/-- Characterization of `Convex.HasOuterBallSupport`. -/
@[simp, grind =]
theorem hasOuterBallSupport_iff {ν : ℝ} {Ω : Set E} :
    HasOuterBallSupport ν Ω ↔
      0 < ν ∧ ∀ x ∈ Ω, ∀ u : E, ‖u‖ = 1 → (∀ w ∈ Ω, inner ℝ u (w - x) ≤ 0) →
        Ω ⊆ Metric.closedBall (x - ν⁻¹ • u) ν⁻¹ :=
  Iff.rfl

/-- Every closed ball `Metric.closedBall c R` of positive radius `R > 0` in a real inner product
space satisfies `Convex.HasOuterBallSupport R⁻¹`. -/
theorem hasOuterBallSupport_closedBall {c : E} {R : ℝ} (hR : 0 < R) :
    HasOuterBallSupport R⁻¹ (Metric.closedBall c R) := by
  refine ⟨inv_pos.mpr hR, fun x hx u hu hsupp ↦ ?_⟩
  rw [inv_inv]
  have hxc : ‖x - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hmem_c : c + R • u ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le, hu, mul_one]
  have hle : inner ℝ u ((c + R • u) - x) ≤ 0 := hsupp _ hmem_c
  have hsplit : (c + R • u) - x = R • u - (x - c) := by abel
  rw [hsplit, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
    mul_one] at hle
  have hcs : inner ℝ u (x - c) ≤ R := by
    calc inner ℝ u (x - c) ≤ ‖u‖ * ‖x - c‖ := real_inner_le_norm _ _
      _ = ‖x - c‖ := by rw [hu, one_mul]
      _ ≤ R := hxc
  have hinner_eq : inner ℝ u (x - c) = R := le_antisymm hcs (by linarith)
  have hsq : ‖(x - c) - R • u‖ ^ 2 = 0 := by
    have hnonneg : 0 ≤ ‖(x - c) - R • u‖ ^ 2 := sq_nonneg _
    have hxc_sq : ‖x - c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxc 2
    have hle0 : ‖(x - c) - R • u‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one,
        inner_smul_right, real_inner_comm, hinner_eq]
      linarith [hxc_sq]
    exact le_antisymm hle0 hnonneg
  have hxc_eq : x - c = R • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hcenter : x - R • u = c := by rw [← hxc_eq]; abel
  rw [hcenter]

/-- Global square-root projection-perturbation bound under uniform outer-ball support: if `Ω`
satisfies `HasOuterBallSupport ν Ω`, `D ⊆ Ω` is a nonempty complete convex subset with
`Metric.hausdorffDist D Ω ≤ h`, `0 ≤ h`, and `ν * h ≤ 2`, then for every query point `z : E`
(with no boundedness restriction on `z`),
`‖Π_Ω(z) - Π_D(z)‖ ≤ Real.sqrt (2 * h / ν)`. -/
theorem norm_hilbertProjection_sub_le_sqrt_of_hasOuterBallSupport {ν h : ℝ} {Ω D : Set E}
    (hobs : HasOuterBallSupport ν Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω) (hΩ_conv : Convex ℝ Ω)
    (hD_ne : D.Nonempty) (hD_comp : IsComplete D) (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ Ω) (hfin : Metric.hausdorffEDist D Ω ≠ ⊤)
    (hdist : Metric.hausdorffDist D Ω ≤ h) (hh : 0 ≤ h) (hνh : ν * h ≤ 2) (z : E) :
    ‖GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z -
        GameTheory.hilbertProjection D hD_ne hD_comp hD_conv z‖ ≤
      Real.sqrt (2 * h / ν) := by
  have hν : 0 < ν := hobs.1
  set x : E := GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z
  set y : E := GameTheory.hilbertProjection D hD_ne hD_comp hD_conv z
  have hxΩ : x ∈ Ω := GameTheory.hilbertProjection_mem Ω hΩ_ne hΩ_comp hΩ_conv z
  have hyD : y ∈ D := GameTheory.hilbertProjection_mem D hD_ne hD_comp hD_conv z
  have hyΩ : y ∈ Ω := hD_sub hyD
  have hxy_inf : Metric.infDist x D ≤ h := by
    have h1 := Metric.infDist_le_hausdorffDist_of_mem hxΩ (by rwa [Metric.hausdorffEDist_comm])
    rw [Metric.hausdorffDist_comm] at h1
    exact h1.trans hdist
  set y₀ : E := GameTheory.hilbertProjection D hD_ne hD_comp hD_conv x
  have hy₀D : y₀ ∈ D := GameTheory.hilbertProjection_mem D hD_ne hD_comp hD_conv x
  have hxy₀ : ‖x - y₀‖ ≤ h := by
    have hinf_eq : ‖x - y₀‖ = Metric.infDist x D := by
      rw [Metric.infDist_eq_iInf]
      have h2 := GameTheory.norm_sub_hilbertProjection_eq_iInf D hD_ne hD_comp hD_conv x
      simpa [y₀, dist_eq_norm] using h2
    linarith
  have hsq_bound : ‖x - y‖ ^ 2 ≤ 2 * h / ν := by
    by_cases hzx : z = x
    · have hy_eq : y = y₀ := by simp [y, y₀, hzx]
      rw [hy_eq]
      have h1 : ‖x - y₀‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy₀ 2
      have h2 : h ^ 2 ≤ 2 * h / ν := by
        rw [le_div_iff₀ hν]
        nlinarith [hνh, hh]
      exact h1.trans h2
    · have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
      set u : E := ‖z - x‖⁻¹ • (z - x)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hzx_pos.ne']
      have hu_supp : ∀ w ∈ Ω, inner ℝ u (w - x) ≤ 0 := fun w hw ↦ by
        simp only [u, inner_smul_left, conj_trivial]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (GameTheory.inner_hilbertProjection_le_zero hΩ_ne hΩ_comp hΩ_conv z hw)
      have hball : Ω ⊆ Metric.closedBall (x - ν⁻¹ • u) ν⁻¹ := hobs.2 x hxΩ u hu_norm hu_supp
      have hy_ball : ‖y - (x - ν⁻¹ • u)‖ ≤ ν⁻¹ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hball hyΩ
      have hy_sq : ‖(y - x) + ν⁻¹ • u‖ ^ 2 ≤ (ν⁻¹) ^ 2 := by
        have heq : (y - x) + ν⁻¹ • u = y - (x - ν⁻¹ • u) := by abel
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hy_ball 2
      have hcurv : ‖x - y‖ ^ 2 ≤ (2 / ν) * inner ℝ u (x - y) := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one,
          inner_smul_right] at hy_sq
        have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
        have hneg : inner ℝ (y - x) u = -inner ℝ u (x - y) := by
          rw [real_inner_comm, show y - x = -(x - y) by abel, inner_neg_right]
        rw [hrev, hneg] at hy_sq
        have hmul : ‖x - y‖ ^ 2 ≤ 2 * ν⁻¹ * inner ℝ u (x - y) := by linarith
        simpa [div_eq_mul_inv] using hmul
      have hmin_D : ‖z - y‖ ≤ ‖z - y₀‖ :=
        norm_sub_hilbertProjection_le hD_ne hD_comp hD_conv z hy₀D
      have hmin_sq : ‖z - y‖ ^ 2 ≤ ‖z - y₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmin_D 2
      have hsplit_y : z - y = (z - x) + (x - y) := by abel
      have hsplit_y₀ : z - y₀ = (z - x) + (x - y₀) := by abel
      have hexp_y : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * inner ℝ (z - x) (x - y) + ‖x - y‖ ^ 2 := by
        rw [hsplit_y, norm_add_sq_real]
      have hexp_y₀ : ‖z - y₀‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * inner ℝ (z - x) (x - y₀) + ‖x - y₀‖ ^ 2 := by
        rw [hsplit_y₀, norm_add_sq_real]
      have hzx_eq : z - x = ‖z - x‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hzx_pos.ne', one_smul]
      have hin_y : inner ℝ (z - x) (x - y) = ‖z - x‖ * inner ℝ u (x - y) := by
        conv_lhs => rw [hzx_eq]
        rw [inner_smul_left, conj_trivial]
      have hin_y₀ : inner ℝ (z - x) (x - y₀) = ‖z - x‖ * inner ℝ u (x - y₀) := by
        conv_lhs => rw [hzx_eq]
        rw [inner_smul_left, conj_trivial]
      have hcs_y₀ : inner ℝ u (x - y₀) ≤ h := by
        calc inner ℝ u (x - y₀) ≤ ‖u‖ * ‖x - y₀‖ := real_inner_le_norm _ _
          _ = ‖x - y₀‖ := by rw [hu_norm, one_mul]
          _ ≤ h := hxy₀
      have hquad_main : 2 * ‖z - x‖ * inner ℝ u (x - y) + ‖x - y‖ ^ 2 ≤
          2 * ‖z - x‖ * h + h ^ 2 := by
        have hxy₀_sq : ‖x - y₀‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy₀ 2
        have hmul_cs : 2 * ‖z - x‖ * inner ℝ u (x - y₀) ≤ 2 * ‖z - x‖ * h :=
          mul_le_mul_of_nonneg_left hcs_y₀ (by positivity)
        linarith [hmin_sq, hexp_y, hexp_y₀, hin_y, hin_y₀, hxy₀_sq, hmul_cs]
      have hcurv_mul : (ν / 2) * ‖x - y‖ ^ 2 ≤ inner ℝ u (x - y) := by
        have h1 := mul_le_mul_of_nonneg_left hcurv (show 0 ≤ ν / 2 by positivity)
        have h2 : (ν / 2) * ((2 / ν) * inner ℝ u (x - y)) = inner ℝ u (x - y) := by
          field_simp [hν.ne']
        linarith
      have hcomb : (ν * ‖z - x‖ + 1) * ‖x - y‖ ^ 2 ≤ 2 * ‖z - x‖ * h + h ^ 2 := by
        have hmul : 2 * ‖z - x‖ * ((ν / 2) * ‖x - y‖ ^ 2) ≤ 2 * ‖z - x‖ * inner ℝ u (x - y) :=
          mul_le_mul_of_nonneg_left hcurv_mul (by positivity)
        nlinarith [hmul, hquad_main]
      have hrhs_le : 2 * ‖z - x‖ * h + h ^ 2 ≤ (ν * ‖z - x‖ + 1) * (2 * h / ν) := by
        have hident : (ν * ‖z - x‖ + 1) * (2 * h / ν) = 2 * ‖z - x‖ * h + 2 * h / ν := by
          field_simp [hν.ne']
        rw [hident]
        have h2 : h ^ 2 ≤ 2 * h / ν := by
          rw [le_div_iff₀ hν]
          nlinarith [hνh, hh]
        linarith
      have hpos_fac : 0 < ν * ‖z - x‖ + 1 := by positivity
      exact le_of_mul_le_mul_left (hcomb.trans hrhs_le) hpos_fac
  have hsqrt : Real.sqrt (‖x - y‖ ^ 2) ≤ Real.sqrt (2 * h / ν) := Real.sqrt_le_sqrt hsq_bound
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- Arccos-form global projection-perturbation bound under uniform outer-ball support: if `Ω`
satisfies `HasOuterBallSupport ν Ω`, `D ⊆ Ω` is a nonempty complete convex subset with
`Metric.hausdorffDist D Ω ≤ h`, `0 ≤ h`, and `ν * h ≤ 2`, then for every `z : E`,
`‖Π_Ω(z) - Π_D(z)‖ ≤ (2 / ν) * Real.arccos (1 - ν * h) + h`. -/
theorem norm_hilbertProjection_sub_le_arccos_of_hasOuterBallSupport {ν h : ℝ} {Ω D : Set E}
    (hobs : HasOuterBallSupport ν Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_comp : IsComplete Ω) (hΩ_conv : Convex ℝ Ω)
    (hD_ne : D.Nonempty) (hD_comp : IsComplete D) (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ Ω) (hfin : Metric.hausdorffEDist D Ω ≠ ⊤)
    (hdist : Metric.hausdorffDist D Ω ≤ h) (hh : 0 ≤ h) (hνh : ν * h ≤ 2) (z : E) :
    ‖GameTheory.hilbertProjection Ω hΩ_ne hΩ_comp hΩ_conv z -
        GameTheory.hilbertProjection D hD_ne hD_comp hD_conv z‖ ≤
      (2 / ν) * Real.arccos (1 - ν * h) + h := by
  have hν : 0 < ν := hobs.1
  have hsqrt := norm_hilbertProjection_sub_le_sqrt_of_hasOuterBallSupport hobs hΩ_ne hΩ_comp
    hΩ_conv hD_ne hD_comp hD_conv hD_sub hfin hdist hh hνh z
  set θ : ℝ := Real.arccos (1 - ν * h)
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hcos_θ : Real.cos θ = 1 - ν * h :=
    Real.cos_arccos (by linarith) (by nlinarith [hν, hh])
  have hhalf_nonneg : 0 ≤ θ / 2 := by positivity
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hhalf_nonneg
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hhalf_nonneg (by linarith [Real.arccos_le_pi (1 - ν * h)])
  have hcos_half : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2), h2]
  have hνh_le : ν * h ≤ θ ^ 2 / 2 := by
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
      pow_le_pow_left₀ hsin_nonneg hsin_le 2
    nlinarith [hcos_θ, hcos_half, hsin_sq]
  have hsq_le : 2 * h / ν ≤ (θ / ν) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hν (by positivity : (0 : ℝ) < ν ^ 2)]
    nlinarith [hνh_le, hν]
  have hsqrt_le : Real.sqrt (2 * h / ν) ≤ θ / ν := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hstep : θ / ν ≤ (2 / ν) * θ + h := by
    have h1 : 0 ≤ θ / ν := by positivity
    have h2 : (2 / ν) * θ = 2 * (θ / ν) := by ring
    linarith
  exact hsqrt.trans (hsqrt_le.trans hstep)

end OuterBallSupport

/-! ### Concrete witnesses and sharpness counterexample -/

section ConcreteWitnesses

/-- The closed unit disk in `EuclideanSpace ℝ (Fin 2)` satisfies uniform outer-ball support with
curvature parameter `1`. -/
theorem hasOuterBallSupport_unitDisk_finTwo :
    HasOuterBallSupport (1 : ℝ) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  simpa using hasOuterBallSupport_closedBall (c := (0 : EuclideanSpace ℝ (Fin 2))) (R := 1)
    zero_lt_one

/-- Quantitative `O(s⁻²)` inscribed polygon approximation of the closed unit disk in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_inscribedPolytope_hausdorffDist_unitDisk_finTwo :
    ∃ C > 0, ∀ s : ℕ, 1 ≤ s →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = s ∧
          (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
          Metric.hausdorffDist (convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin 2))))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ C / (s : ℝ) ^ (2 : ℝ) := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    Metric.nonempty_closedBall.mpr zero_le_one
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_closedBall _ _
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    convex_closedBall _ _
  have hnt : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nontrivial := by
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, EuclideanSpace.single 0 1, ?_, ?_⟩
    · simp [Metric.mem_closedBall, dist_eq_norm]
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp at h0
  have hinf := infinite_frontier_of_nontrivial_compact_convex (n := 2) le_rfl hnt hcomp hconv
  obtain ⟨C, hC, happrox⟩ :=
    exists_inscribedPolytope_card_eq_hausdorffDist_le (n := 2) le_rfl hne hcomp hconv hinf
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  obtain ⟨S, hcard, hfront, hdist⟩ := happrox s hs
  have hexp : (2 : ℝ) / (((2 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
  rw [hexp] at hdist
  exact ⟨S, hcard, hfront, hdist⟩

/-- The closed unit square `[0, 1]² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def unitSquareFinTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1}

/-- Definitional unfolding of `Convex.unitSquareFinTwo`. -/
theorem unitSquareFinTwo_def :
    unitSquareFinTwo =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1} :=
  rfl

/-- Membership characterization for `Convex.unitSquareFinTwo`. -/
@[simp, grind =]
theorem mem_unitSquareFinTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareFinTwo ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 :=
  Iff.rfl

/-- The slanted sub-trapezoid `{0 ≤ x₀ ≤ 1, 0 ≤ x₁ ≤ 1 - h x₀}` inside `[0, 1]²`. -/
def slantedUnitSquareFinTwo (h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 - h * x.ofLp 0}

/-- Definitional unfolding of `Convex.slantedUnitSquareFinTwo`. -/
theorem slantedUnitSquareFinTwo_def (h : ℝ) :
    slantedUnitSquareFinTwo h =
      {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 - h * x.ofLp 0} :=
  rfl

/-- Membership characterization for `Convex.slantedUnitSquareFinTwo`. -/
@[simp, grind =]
theorem mem_slantedUnitSquareFinTwo_iff {h : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ slantedUnitSquareFinTwo h ↔
      0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ 1 - h * x.ofLp 0 :=
  Iff.rfl

private lemma unitSquareFinTwo_props :
    unitSquareFinTwo.Nonempty ∧ IsCompact unitSquareFinTwo ∧ Convex ℝ unitSquareFinTwo := by
  have hne : unitSquareFinTwo.Nonempty := ⟨0, by simp [unitSquareFinTwo]⟩
  have hconv : Convex ℝ unitSquareFinTwo := by
    intro x hx y hy a b ha hb hab
    simp only [mem_unitSquareFinTwo_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hclosed : IsClosed unitSquareFinTwo := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
    have heq : unitSquareFinTwo =
        {x | 0 ≤ x.ofLp 0} ∩ {x | x.ofLp 0 ≤ 1} ∩ {x | 0 ≤ x.ofLp 1} ∩ {x | x.ofLp 1 ≤ 1} := by
      ext x; simp [unitSquareFinTwo, and_assoc]
    rw [heq]
    exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
      (isClosed_le continuous_const h1)).inter (isClosed_le h1 continuous_const)
  have hsub_ball : unitSquareFinTwo ⊆ Metric.closedBall 0 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    nlinarith [norm_nonneg x]
  exact ⟨hne, (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed
    hsub_ball, hconv⟩

private lemma slantedUnitSquareFinTwo_props {h : ℝ} (hh0 : 0 < h) :
    (slantedUnitSquareFinTwo h).Nonempty ∧ IsCompact (slantedUnitSquareFinTwo h) ∧
      Convex ℝ (slantedUnitSquareFinTwo h) ∧ slantedUnitSquareFinTwo h ⊆ unitSquareFinTwo := by
  have hne : (slantedUnitSquareFinTwo h).Nonempty := ⟨0, by simp [slantedUnitSquareFinTwo]⟩
  have hsub : slantedUnitSquareFinTwo h ⊆ unitSquareFinTwo := fun x hx ↦
    ⟨hx.1, hx.2.1, hx.2.2.1, by nlinarith [hx.1, hx.2.2.2, hh0]⟩
  have hconv : Convex ℝ (slantedUnitSquareFinTwo h) := by
    intro x hx y hy a b ha hb hab
    simp only [mem_slantedUnitSquareFinTwo_iff, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hclosed : IsClosed (slantedUnitSquareFinTwo h) := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
    have heq : slantedUnitSquareFinTwo h =
        {x | 0 ≤ x.ofLp 0} ∩ {x | x.ofLp 0 ≤ 1} ∩ {x | 0 ≤ x.ofLp 1} ∩
          {x | x.ofLp 1 ≤ 1 - h * x.ofLp 0} := by
      ext x; simp [slantedUnitSquareFinTwo, and_assoc]
    rw [heq]
    exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
      (isClosed_le continuous_const h1)).inter
      (isClosed_le h1 (continuous_const.sub (continuous_const.mul h0)))
  have hcomp : IsCompact (slantedUnitSquareFinTwo h) :=
    unitSquareFinTwo_props.2.1.of_isClosed_subset hclosed hsub
  exact ⟨hne, hcomp, hconv, hsub⟩

/-- Sharpness counterexample on the unit square `[0, 1]²`: for every `h ∈ (0, 1]`, the slanted
convex trapezoid `slantedUnitSquareFinTwo h ⊆ unitSquareFinTwo` lies at Hausdorff distance at most
`h` from `unitSquareFinTwo`, yet there exists a query point `z : EuclideanSpace ℝ (Fin 2)` whose
Hilbert projections onto the two sets differ in norm by at least `1 / 2`. Thus a curvature /
outer-ball-support (or bounded-query-domain) hypothesis is genuinely necessary for a uniform-in-`z`
projection-perturbation bound. -/
theorem exists_unbounded_projection_perturbation_unitSquareFinTwo {h : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1) :
    ∃ (hΩ_ne : unitSquareFinTwo.Nonempty) (hΩ_comp : IsComplete unitSquareFinTwo)
      (hΩ_conv : Convex ℝ unitSquareFinTwo)
      (hD_ne : (slantedUnitSquareFinTwo h).Nonempty)
      (hD_comp : IsComplete (slantedUnitSquareFinTwo h))
      (hD_conv : Convex ℝ (slantedUnitSquareFinTwo h)),
      slantedUnitSquareFinTwo h ⊆ unitSquareFinTwo ∧
        Metric.hausdorffDist (slantedUnitSquareFinTwo h) unitSquareFinTwo ≤ h ∧
        ∃ z : EuclideanSpace ℝ (Fin 2),
          (1 / 2 : ℝ) ≤
            ‖GameTheory.hilbertProjection unitSquareFinTwo hΩ_ne hΩ_comp hΩ_conv z -
              GameTheory.hilbertProjection (slantedUnitSquareFinTwo h)
                hD_ne hD_comp hD_conv z‖ := by
  obtain ⟨hΩ_ne, hΩ_cpt, hΩ_conv⟩ := unitSquareFinTwo_props
  obtain ⟨hD_ne, hD_cpt, hD_conv, hD_sub⟩ := slantedUnitSquareFinTwo_props hh0
  refine ⟨hΩ_ne, hΩ_cpt.isComplete, hΩ_conv, hD_ne, hD_cpt.isComplete, hD_conv, hD_sub, ?_, ?_⟩
  · -- Hausdorff distance `≤ h`: every `x ∈ [0, 1]²` drops vertically by at most `h x₀ ≤ h`.
    refine Metric.hausdorffDist_le_of_mem_dist hh0.le ?_ ?_
    · intro x hx
      exact ⟨x, hD_sub hx, by simp [hh0.le]⟩
    · intro x hx
      let y : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![x.ofLp 0, min (x.ofLp 1) (1 - h * x.ofLp 0)]
      have hyD : y ∈ slantedUnitSquareFinTwo h := by
        simp only [mem_slantedUnitSquareFinTwo_iff, y, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨hx.1, hx.2.1, le_min hx.2.2.1 (by nlinarith [hx.2.1, hh1]), min_le_right _ _⟩
      refine ⟨y, hyD, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 ≤ h ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (x - y).ofLp 0 = 0 := by simp [y]
        have h1 : (x - y).ofLp 1 = x.ofLp 1 - min (x.ofLp 1) (1 - h * x.ofLp 0) := by simp [y]
        rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
        have hdiff_nonneg : 0 ≤ x.ofLp 1 - min (x.ofLp 1) (1 - h * x.ofLp 0) :=
          sub_nonneg.mpr (min_le_left _ _)
        have hdiff_le : x.ofLp 1 - min (x.ofLp 1) (1 - h * x.ofLp 0) ≤ h := by
          rcases le_total (x.ofLp 1) (1 - h * x.ofLp 0) with hle | hge
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hge]; nlinarith [hx.2.1, hx.2.2.2, hh0]
        nlinarith
      nlinarith [norm_nonneg (x - y), hh0]
  · -- Choose `z = (1 / 2, 1 + 1 / h)`: `Π_Ω(z) = (1 / 2, 1)` while `Π_D(z) = (0, 1)`.
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1 + 1 / h]
    let pΩ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 1]
    let pD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hpΩ_eq : pΩ = GameTheory.hilbertProjection unitSquareFinTwo hΩ_ne hΩ_cpt.isComplete
        hΩ_conv z := by
      rw [GameTheory.eq_hilbertProjection_iff]
      refine ⟨by simp [pΩ, unitSquareFinTwo]; norm_num, fun y hy ↦ ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [pΩ, z, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
      have hpos : 0 < 1 / h := by positivity
      nlinarith [hy.2.2.2]
    have hpD_eq : pD = GameTheory.hilbertProjection (slantedUnitSquareFinTwo h) hD_ne
        hD_cpt.isComplete hD_conv z := by
      rw [GameTheory.eq_hilbertProjection_iff]
      refine ⟨by simp [pD, slantedUnitSquareFinTwo], fun y hy ↦ ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [pD, z, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
      have hpos : 0 < 1 / h := by positivity
      have hmul : (1 / h) * (y.ofLp 1 - 1) ≤ -y.ofLp 0 := by
        have h1 : y.ofLp 1 - 1 ≤ -h * y.ofLp 0 := by linarith [hy.2.2.2]
        have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
        have h3 : (1 / h) * (-h * y.ofLp 0) = -y.ofLp 0 := by field_simp [hh0.ne']
        linarith
      nlinarith [hy.1, hmul]
    refine ⟨z, ?_⟩
    rw [← hpΩ_eq, ← hpD_eq]
    have hnorm : ‖pΩ - pD‖ = 1 / 2 := by
      have hsq : ‖pΩ - pD‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [pΩ, pD]
      nlinarith [norm_nonneg (pΩ - pD)]
    linarith

end ConcreteWitnesses

end Convex
