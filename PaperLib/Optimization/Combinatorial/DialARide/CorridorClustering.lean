module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inner-Product Segment Projection and Spatial Corridor Clustering

Reusable geometric and combinatorial optimization infrastructure for spatial corridor clustering in
Dial-a-Ride routing:

1. **Clamped segment projection and point-to-segment distance in real inner product spaces**:
   clamped projection parameter `PaperLib.DialARide.segmentProjParam`, closest segment point
   `PaperLib.DialARide.segmentClosestPt`, point-to-segment distance
   `PaperLib.DialARide.pointToSegmentDist`, exact variational optimality and uniqueness over
   `segment ℝ a b`, equality with `Metric.infDist`, endpoint symmetry, endpoint distance bounds,
   zero-distance segment characterization, and `1`-Lipschitz continuity.
2. **Spatial corridor candidate clustering and disjoint request decomposition**: mean vertex
   corridor distance `PaperLib.DialARide.meanCorridorDist`, strict pickup/dropoff radius candidate
   sets `PaperLib.DialARide.corridorCandidates`, eligible vehicle sets
   `PaperLib.DialARide.eligibleVehicles`, vehicle-exclusive clusters
   `PaperLib.DialARide.exclusiveCandidates`, multi-cluster request pool
   `PaperLib.DialARide.multiClusterRequests`, pairwise disjointness, and exact union and
   cardinality decomposition of all clustered requests.

## Main definitions

- `PaperLib.DialARide.segmentProjParam`: clamped projection parameter onto `segment ℝ a b`.
- `PaperLib.DialARide.segmentClosestPt`: closest point on `segment ℝ a b` to `x`.
- `PaperLib.DialARide.pointToSegmentDist`: distance `dist x (segmentClosestPt a b x)`.
- `PaperLib.DialARide.meanCorridorDist`: arithmetic-mean vertex distance to a vehicle corridor.
- `PaperLib.DialARide.corridorCandidates`: requests whose pickup and dropoff lie within radius.
- `PaperLib.DialARide.eligibleVehicles`: vehicles whose candidate cluster contains a request.
- `PaperLib.DialARide.exclusiveCandidates`: vehicle-exclusive candidate cluster.
- `PaperLib.DialARide.multiClusterRequests`: requests belonging to at least two candidate clusters.

## Main results

- `PaperLib.DialARide.norm_sub_segmentClosestPt_sq_add_le`: variational projection inequality.
- `PaperLib.DialARide.eq_segmentClosestPt_of_mem_segment_of_dist_le`,
  `PaperLib.DialARide.dist_eq_pointToSegmentDist_iff`: uniqueness of the closest segment point.
- `PaperLib.DialARide.isLeast_dist_segment`,
  `PaperLib.DialARide.infDist_segment_eq_pointToSegmentDist`: coincidence with `Metric.infDist`.
- `PaperLib.DialARide.pointToSegmentDist_comm`, `PaperLib.DialARide.segmentClosestPt_comm`,
  `PaperLib.DialARide.pointToSegmentDist_eq_zero_iff`,
  `PaperLib.DialARide.abs_pointToSegmentDist_sub_le`: symmetry, zero locus, and `1`-Lipschitz
  continuity.
- `PaperLib.DialARide.mem_exclusiveCandidates_iff_eligibleVehicles_eq_singleton`,
  `PaperLib.DialARide.pairwiseDisjoint_exclusiveCandidates`,
  `PaperLib.DialARide.disjoint_exclusiveCandidates_multiClusterRequests`,
  `PaperLib.DialARide.biUnion_candidates_eq_union`,
  `PaperLib.DialARide.card_biUnion_candidates_eq`: disjoint decomposition and cardinality
  additivity of clustered requests.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017. DOI: `10.1007/978-3-319-48311-5`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  DOI: `10.1017/cbo9780511804441`.
- G. Berbeglia, J.-F. Cordeau, I. Gribkovskaia, and G. Laporte, *Static pickup and delivery
  problems: a classification scheme and survey*, TOP 15 (2007), 1–31.
  DOI: `10.1007/s11750-007-0009-0`.
* Maikel W. M. C. Bertens, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L.
  IJzerman, *An Iterative Least-Squares Method for the Hyperbolic Monge–Ampère Equation with
  Transport Boundary Condition*, arXiv:2303.15459 (2023) (source licensed under CC BY 4.0).

## Tags

dial-a-ride, corridor clustering, segment projection, metric projection, combinatorial optimization
-/

public section

namespace PaperLib.DialARide

/-! ### Clamped segment projection and point-to-segment distance -/

section SegmentProjection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Clamped projection parameter of `x` onto the directed segment from `a` to `b` in a real inner
product space, equal to `0` when `a = b` and to
`max 0 (min 1 (⟪x - a, b - a⟫_ℝ / ‖b - a‖ ^ 2))` when `a ≠ b`. -/
noncomputable def segmentProjParam (a b x : E) : ℝ := by
  classical exact if a = b then 0 else max 0 (min 1 (@inner ℝ E _ (x - a) (b - a) / ‖b - a‖ ^ 2))

@[simp, grind =] lemma segmentProjParam_self (a x : E) : segmentProjParam a a x = 0 := by
  classical simp [segmentProjParam]

/-- Explicit clamping formula for `segmentProjParam a b x` when the endpoints `a` and `b` are
distinct. -/
lemma segmentProjParam_of_ne {a b : E} (hab : a ≠ b) (x : E) :
    segmentProjParam a b x = max 0 (min 1 (@inner ℝ E _ (x - a) (b - a) / ‖b - a‖ ^ 2)) := by
  classical simp [segmentProjParam, hab]

@[simp, grind =] lemma segmentProjParam_left (a b : E) : segmentProjParam a b a = 0 := by
  classical
  by_cases hab : a = b
  · simp [hab]
  · simp [segmentProjParam_of_ne hab]

/-- Projecting the right endpoint `b` onto a non-degenerate segment `[a, b]` yields parameter
`1`. -/
lemma segmentProjParam_right {a b : E} (hab : a ≠ b) : segmentProjParam a b b = 1 := by
  have hsub : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hsq : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hsub)
  rw [segmentProjParam_of_ne hab, real_inner_self_eq_norm_sq, div_self hsq, min_self,
    max_eq_right zero_le_one]

/-- The clamped projection parameter is always nonnegative. -/
lemma segmentProjParam_nonneg (a b x : E) : 0 ≤ segmentProjParam a b x := by
  classical
  by_cases hab : a = b
  · simp [hab]
  · rw [segmentProjParam_of_ne hab]
    exact le_max_left 0 _

/-- The clamped projection parameter never exceeds `1`. -/
lemma segmentProjParam_le_one (a b x : E) : segmentProjParam a b x ≤ 1 := by
  classical
  by_cases hab : a = b
  · simp [hab]
  · rw [segmentProjParam_of_ne hab]
    exact max_le zero_le_one (min_le_left 1 _)

/-- The clamped projection parameter lies in the unit interval `[0, 1]`. -/
lemma segmentProjParam_mem_Icc (a b x : E) : segmentProjParam a b x ∈ Set.Icc 0 1 :=
  ⟨segmentProjParam_nonneg a b x, segmentProjParam_le_one a b x⟩

/-- Closest point `a + segmentProjParam a b x • (b - a)` to `x` on the closed line segment
`segment ℝ a b`. -/
noncomputable def segmentClosestPt (a b x : E) : E :=
  a + segmentProjParam a b x • (b - a)

/-- Explicit affine combination formula for `segmentClosestPt a b x`. -/
lemma segmentClosestPt_eq (a b x : E) :
    segmentClosestPt a b x = a + segmentProjParam a b x • (b - a) := by
  unfold segmentClosestPt; rfl

@[simp, grind =] lemma segmentClosestPt_self (a x : E) : segmentClosestPt a a x = a := by
  simp [segmentClosestPt]

@[simp, grind =] lemma segmentClosestPt_left (a b : E) : segmentClosestPt a b a = a := by
  simp [segmentClosestPt]

@[simp, grind =] lemma segmentClosestPt_right (a b : E) : segmentClosestPt a b b = b := by
  classical
  by_cases hab : a = b
  · subst hab; simp
  · rw [segmentClosestPt_eq, segmentProjParam_right hab, one_smul, add_sub_cancel]

/-- The clamped segment projection point `segmentClosestPt a b x` belongs to `segment ℝ a b`. -/
theorem segmentClosestPt_mem_segment (a b x : E) : segmentClosestPt a b x ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨segmentProjParam a b x, segmentProjParam_mem_Icc a b x, (segmentClosestPt_eq a b x).symm⟩

/-- Point-to-segment distance `dist x (segmentClosestPt a b x)` from `x` to `segment ℝ a b`. -/
noncomputable def pointToSegmentDist (a b x : E) : ℝ :=
  dist x (segmentClosestPt a b x)

/-- Formula for `pointToSegmentDist a b x` as `dist x (segmentClosestPt a b x)`. -/
lemma pointToSegmentDist_eq (a b x : E) :
    pointToSegmentDist a b x = dist x (segmentClosestPt a b x) := by
  unfold pointToSegmentDist; rfl

/-- Point-to-segment distance is everywhere nonnegative. -/
@[simp] lemma pointToSegmentDist_nonneg (a b x : E) : 0 ≤ pointToSegmentDist a b x := by
  rw [pointToSegmentDist_eq]; exact dist_nonneg

/-- On a degenerate singleton segment `[a, a]`, `pointToSegmentDist a a x` equals `dist x a`. -/
@[simp, grind =] lemma pointToSegmentDist_self (a x : E) :
    pointToSegmentDist a a x = dist x a := by
  simp [pointToSegmentDist]

private lemma clamp_unit_variational {t₀ θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    0 ≤ (max 0 (min 1 t₀) - θ) * (t₀ - max 0 (min 1 t₀)) := by
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hclamp : max 0 (min 1 t₀) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left ht₀.le]
    rw [hclamp]; nlinarith
  · simp
  · rcases le_or_gt t₀ 1 with ht₁ | ht₁
    · have hclamp : max 0 (min 1 t₀) = t₀ := by
        rw [min_eq_right ht₁, max_eq_right ht₀.le]
      rw [hclamp]; ring_nf; rfl
    · have hclamp : max 0 (min 1 t₀) = 1 := by
        rw [min_eq_left ht₁.le, max_eq_right zero_le_one]
      rw [hclamp]; nlinarith

/-- Variational inequality for metric projection onto `segment ℝ a b`: for every
`z ∈ segment ℝ a b`,
`‖x - segmentClosestPt a b x‖ ^ 2 + ‖segmentClosestPt a b x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem norm_sub_segmentClosestPt_sq_add_le {a b x z : E} (hz : z ∈ segment ℝ a b) :
    ‖x - segmentClosestPt a b x‖ ^ 2 + ‖segmentClosestPt a b x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  classical
  rcases segment_eq_image' ℝ a b ▸ hz with ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩
  by_cases hab : a = b
  · subst hab; simp
  · set u : E := x - a
    set v : E := b - a
    set θstar : ℝ := segmentProjParam a b x
    set t₀ : ℝ := @inner ℝ E _ u v / ‖v‖ ^ 2
    have hv_ne : v ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
    have hθstar : θstar = max 0 (min 1 t₀) := segmentProjParam_of_ne hab x
    have hx_sub_proj : x - segmentClosestPt a b x = u - θstar • v := by
      simp only [u, v, θstar, segmentClosestPt_eq]; abel
    have hproj_sub_z : segmentClosestPt a b x - (a + θ • (b - a)) = (θstar - θ) • v := by
      simp only [v, θstar, segmentClosestPt_eq, sub_smul]; abel
    have hx_sub_z : x - (a + θ • (b - a)) = (u - θstar • v) + (θstar - θ) • v := by
      simp only [u, v, sub_smul]; abel
    have hinner_uv : @inner ℝ E _ u v = t₀ * ‖v‖ ^ 2 :=
      (div_mul_cancel₀ (@inner ℝ E _ u v) hv_sq_pos.ne').symm
    have hinner_nonneg : 0 ≤ @inner ℝ E _ (u - θstar • v) ((θstar - θ) • v) := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hinner_uv]
      have hfactor :
          (θstar - θ) * (t₀ * ‖v‖ ^ 2 - θstar * ‖v‖ ^ 2) =
            ((θstar - θ) * (t₀ - θstar)) * ‖v‖ ^ 2 := by ring
      rw [hfactor, hθstar]
      exact mul_nonneg (clamp_unit_variational hθ₀ hθ₁) hv_sq_pos.le
    rw [hx_sub_proj, hproj_sub_z, hx_sub_z, norm_add_sq_real]
    linarith

/-- `pointToSegmentDist a b x` is bounded above by `dist x z` for every `z ∈ segment ℝ a b`. -/
theorem pointToSegmentDist_le_dist_of_mem_segment {a b x z : E} (hz : z ∈ segment ℝ a b) :
    pointToSegmentDist a b x ≤ dist x z := by
  rw [pointToSegmentDist_eq, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [norm_sub_segmentClosestPt_sq_add_le (x := x) hz,
    sq_nonneg ‖segmentClosestPt a b x - z‖]

/-- Uniqueness of the closest point on `segment ℝ a b`: any `z ∈ segment ℝ a b` with
`dist x z ≤ pointToSegmentDist a b x` coincides with `segmentClosestPt a b x`. -/
theorem eq_segmentClosestPt_of_mem_segment_of_dist_le {a b x z : E} (hz : z ∈ segment ℝ a b)
    (hle : dist x z ≤ pointToSegmentDist a b x) : z = segmentClosestPt a b x := by
  rw [pointToSegmentDist_eq, dist_eq_norm, dist_eq_norm] at hle
  have hsq_le : ‖x - z‖ ^ 2 ≤ ‖x - segmentClosestPt a b x‖ ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hle
  have hdiff_sq : ‖segmentClosestPt a b x - z‖ ^ 2 = 0 := by
    linarith [norm_sub_segmentClosestPt_sq_add_le (x := x) hz,
      sq_nonneg ‖segmentClosestPt a b x - z‖]
  have hdiff : segmentClosestPt a b x - z = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq)
  exact (sub_eq_zero.1 hdiff).symm

/-- For `z ∈ segment ℝ a b`, `dist x z` attains `pointToSegmentDist a b x` if and only if
`z = segmentClosestPt a b x`. -/
theorem dist_eq_pointToSegmentDist_iff {a b x z : E} (hz : z ∈ segment ℝ a b) :
    dist x z = pointToSegmentDist a b x ↔ z = segmentClosestPt a b x :=
  ⟨fun h ↦ eq_segmentClosestPt_of_mem_segment_of_dist_le hz h.le,
    fun h ↦ h ▸ (pointToSegmentDist_eq a b x).symm⟩

/-- Any point `x ∈ segment ℝ a b` projects onto itself. -/
theorem segmentClosestPt_eq_self_of_mem_segment {a b x : E} (hx : x ∈ segment ℝ a b) :
    segmentClosestPt a b x = x :=
  (eq_segmentClosestPt_of_mem_segment_of_dist_le hx (by simp)).symm

/-- `pointToSegmentDist a b x` is the least value of `dist x` over `segment ℝ a b`. -/
theorem isLeast_dist_segment (a b x : E) :
    IsLeast ((dist x) '' segment ℝ a b) (pointToSegmentDist a b x) := by
  refine ⟨⟨segmentClosestPt a b x, segmentClosestPt_mem_segment a b x,
    (pointToSegmentDist_eq a b x).symm⟩, ?_⟩
  rintro d ⟨z, hz, rfl⟩
  exact pointToSegmentDist_le_dist_of_mem_segment hz

/-- `Metric.infDist x (segment ℝ a b)` coincides with `pointToSegmentDist a b x`. -/
theorem infDist_segment_eq_pointToSegmentDist (a b x : E) :
    Metric.infDist x (segment ℝ a b) = pointToSegmentDist a b x :=
  (Metric.isGLB_infDist ⟨a, left_mem_segment ℝ a b⟩).unique (isLeast_dist_segment a b x).isGLB

/-- Point-to-segment distance is symmetric under reversing the segment endpoints `a` and `b`. -/
theorem pointToSegmentDist_comm (a b x : E) :
    pointToSegmentDist a b x = pointToSegmentDist b a x := by
  rw [← infDist_segment_eq_pointToSegmentDist, ← infDist_segment_eq_pointToSegmentDist,
    segment_symm]

/-- Closest-point projection onto `segment ℝ a b` is invariant under swapping `a` and `b`. -/
theorem segmentClosestPt_comm (a b x : E) :
    segmentClosestPt a b x = segmentClosestPt b a x := by
  symm
  apply eq_segmentClosestPt_of_mem_segment_of_dist_le
  · rw [segment_symm]
    exact segmentClosestPt_mem_segment b a x
  · rw [← pointToSegmentDist_eq, pointToSegmentDist_comm]

/-- Point-to-segment distance never exceeds the distance to the left endpoint `a`. -/
lemma pointToSegmentDist_le_dist_left (a b x : E) : pointToSegmentDist a b x ≤ dist x a :=
  pointToSegmentDist_le_dist_of_mem_segment (left_mem_segment ℝ a b)

/-- Point-to-segment distance never exceeds the distance to the right endpoint `b`. -/
lemma pointToSegmentDist_le_dist_right (a b x : E) : pointToSegmentDist a b x ≤ dist x b :=
  pointToSegmentDist_le_dist_of_mem_segment (right_mem_segment ℝ a b)

/-- Point-to-segment distance is bounded above by `min (dist x a) (dist x b)`. -/
lemma pointToSegmentDist_le_min_dist (a b x : E) :
    pointToSegmentDist a b x ≤ min (dist x a) (dist x b) :=
  le_min (pointToSegmentDist_le_dist_left a b x) (pointToSegmentDist_le_dist_right a b x)

/-- `pointToSegmentDist a b x = 0` holds if and only if `x` lies on the closed segment
`segment ℝ a b`. -/
theorem pointToSegmentDist_eq_zero_iff {a b x : E} :
    pointToSegmentDist a b x = 0 ↔ x ∈ segment ℝ a b := by
  constructor
  · intro h
    rw [pointToSegmentDist_eq, dist_eq_zero] at h
    exact h ▸ segmentClosestPt_mem_segment a b x
  · intro hx
    have hle := pointToSegmentDist_le_dist_of_mem_segment (x := x) hx
    rw [dist_self] at hle
    exact le_antisymm hle (pointToSegmentDist_nonneg a b x)

/-- Point-to-segment distance is `1`-Lipschitz:
`|pointToSegmentDist a b x - pointToSegmentDist a b y| ≤ dist x y`. -/
theorem abs_pointToSegmentDist_sub_le (a b x y : E) :
    |pointToSegmentDist a b x - pointToSegmentDist a b y| ≤ dist x y := by
  have hstep : ∀ u v : E, pointToSegmentDist a b u ≤ dist u v + pointToSegmentDist a b v :=
    fun u v ↦
      (pointToSegmentDist_le_dist_of_mem_segment (segmentClosestPt_mem_segment a b v)).trans
        (by rw [pointToSegmentDist_eq]; exact dist_triangle u v (segmentClosestPt a b v))
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hstep x y], ?_⟩
  have hyx := hstep y x
  rw [dist_comm] at hyx
  linarith

end SegmentProjection

/-! ### Spatial corridor candidate clustering and disjoint decomposition -/

section MeanCorridorDist
variable {V K : Type*} [Fintype V]

/-- Arithmetic-mean corridor distance `(∑ v : V, d v k) / Fintype.card V` of vehicle `k` across a
finite vertex set `V`. -/
noncomputable def meanCorridorDist (d : V → K → ℝ) (k : K) : ℝ :=
  (∑ v : V, d v k) / (Fintype.card V : ℝ)

/-- Formula for `meanCorridorDist d k` as `(∑ v : V, d v k) / Fintype.card V`. -/
lemma meanCorridorDist_eq (d : V → K → ℝ) (k : K) :
    meanCorridorDist d k = (∑ v : V, d v k) / (Fintype.card V : ℝ) := by
  unfold meanCorridorDist; rfl

/-- Nonnegative vertex-to-corridor distances yield a nonnegative `meanCorridorDist`. -/
lemma meanCorridorDist_nonneg {d : V → K → ℝ} {k : K} (hd : ∀ v, 0 ≤ d v k) :
    0 ≤ meanCorridorDist d k := by
  rw [meanCorridorDist_eq]
  exact div_nonneg (Finset.sum_nonneg fun v _ ↦ hd v) (Nat.cast_nonneg _)

/-- Strictly positive vertex-to-corridor distances on a nonempty finite vertex set `V` yield a
strictly positive `meanCorridorDist`. -/
lemma meanCorridorDist_pos [Nonempty V] {d : V → K → ℝ} {k : K} (hd : ∀ v, 0 < d v k) :
    0 < meanCorridorDist d k := by
  rw [meanCorridorDist_eq]
  exact div_pos (Finset.sum_pos (fun v _ ↦ hd v) Finset.univ_nonempty)
    (Nat.cast_pos.2 Fintype.card_pos)

variable (V) in
/-- Constant corridor distance `c` on a nonempty finite vertex set `V` has mean `c`. -/
lemma meanCorridorDist_const [Nonempty V] (c : ℝ) (k : K) :
    meanCorridorDist (fun (_ : V) (_ : K) ↦ c) k = c := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [meanCorridorDist_eq, mul_div_cancel_left₀ c hcard]

end MeanCorridorDist

section CorridorCandidates
variable {R K : Type*} [Fintype R]

/-- Candidate request cluster `{r ∈ R : dp r k < rad k ∧ dd r k < rad k}` of vehicle `k`, selecting
all requests whose pickup distance `dp r k` and dropoff distance `dd r k` both lie strictly below
the corridor radius `rad k`. -/
noncomputable def corridorCandidates (dp dd : R → K → ℝ) (rad : K → ℝ) (k : K) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ dp r k < rad k ∧ dd r k < rad k

@[simp, grind =] lemma mem_corridorCandidates_iff {dp dd : R → K → ℝ} {rad : K → ℝ} {k : K}
    {r : R} :
    r ∈ corridorCandidates dp dd rad k ↔ dp r k < rad k ∧ dd r k < rad k := by
  classical simp [corridorCandidates]

/-- Enlarging corridor radius `rad₁ k ≤ rad₂ k` monotonically enlarges `corridorCandidates`. -/
lemma corridorCandidates_mono_rad {dp dd : R → K → ℝ} {rad₁ rad₂ : K → ℝ} {k : K}
    (hrad : rad₁ k ≤ rad₂ k) :
    corridorCandidates dp dd rad₁ k ⊆ corridorCandidates dp dd rad₂ k := by
  intro r hr
  rw [mem_corridorCandidates_iff] at hr ⊢
  exact ⟨hr.1.trans_le hrad, hr.2.trans_le hrad⟩

/-- Nonpositive radius `rad k ≤ 0` yields an empty candidate cluster whenever pickup distances are
nonnegative. -/
lemma corridorCandidates_eq_empty_of_rad_le_zero {dp dd : R → K → ℝ} {rad : K → ℝ} {k : K}
    (hdp : ∀ r, 0 ≤ dp r k) (hrad : rad k ≤ 0) :
    corridorCandidates dp dd rad k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_corridorCandidates_iff] at hr
  linarith [hdp r, hr.1]

end CorridorCandidates

section ExclusiveClusters
variable {R K : Type*}

/-- Vehicle-exclusive candidate cluster `{r ∈ L k : ∀ k' ≠ k, r ∉ L k'}` consisting of requests in
`L k` that belong to no other vehicle's candidate cluster. -/
noncomputable def exclusiveCandidates (L : K → Finset R) (k : K) : Finset R := by
  classical exact (L k).filter fun r ↦ ∀ k' : K, k' ≠ k → r ∉ L k'

/-- Membership in `exclusiveCandidates L k` holds iff `r ∈ L k` and `r ∉ L k'` for all `k' ≠ k`. -/
@[grind =] lemma mem_exclusiveCandidates_iff {L : K → Finset R} {k : K} {r : R} :
    r ∈ exclusiveCandidates L k ↔ r ∈ L k ∧ ∀ k' : K, k' ≠ k → r ∉ L k' := by
  classical simp [exclusiveCandidates]

/-- Every vehicle-exclusive candidate cluster is a subset of its parent candidate cluster `L k`. -/
lemma exclusiveCandidates_subset (L : K → Finset R) (k : K) :
    exclusiveCandidates L k ⊆ L k := by
  intro r hr
  exact (mem_exclusiveCandidates_iff.1 hr).1

/-- Vehicle-exclusive candidate clusters `exclusiveCandidates L k` are pairwise disjoint across
distinct vehicles. -/
theorem pairwiseDisjoint_exclusiveCandidates (L : K → Finset R) :
    Pairwise fun k₁ k₂ ↦ Disjoint (exclusiveCandidates L k₁) (exclusiveCandidates L k₂) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  exact (mem_exclusiveCandidates_iff.1 hr₁).2 k₂ hne.symm (mem_exclusiveCandidates_iff.1 hr₂).1

end ExclusiveClusters

section EligibleVehicles
variable {R K : Type*} [Fintype K]

/-- Set of eligible vehicles `{k ∈ K : r ∈ L k}` whose candidate cluster contains request `r`. -/
noncomputable def eligibleVehicles (L : K → Finset R) (r : R) : Finset K := by
  classical exact Finset.univ.filter fun k ↦ r ∈ L k

@[simp, grind =] lemma mem_eligibleVehicles_iff {L : K → Finset R} {r : R} {k : K} :
    k ∈ eligibleVehicles L r ↔ r ∈ L k := by
  classical simp [eligibleVehicles]

/-- Request `r` has at least one eligible vehicle if and only if `r ∈ L k` for some `k : K`. -/
lemma eligibleVehicles_nonempty_iff {L : K → Finset R} {r : R} :
    (eligibleVehicles L r).Nonempty ↔ ∃ k : K, r ∈ L k := by
  simp [Finset.Nonempty]

/-- Request `r` belongs to vehicle `k`'s exclusive cluster `exclusiveCandidates L k` if and only if
its eligible vehicle set is the singleton `{k}`. -/
theorem mem_exclusiveCandidates_iff_eligibleVehicles_eq_singleton {L : K → Finset R} {k : K}
    {r : R} :
    r ∈ exclusiveCandidates L k ↔ eligibleVehicles L r = {k} := by
  rw [mem_exclusiveCandidates_iff, Finset.ext_iff]
  simp only [mem_eligibleVehicles_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hrk, hnot⟩ k'
    exact ⟨fun hrk' ↦ by_contra fun hne ↦ hnot k' hne hrk', fun hk' ↦ hk' ▸ hrk⟩
  · intro hall
    exact ⟨(hall k).2 rfl, fun k' hne hrk' ↦ hne ((hall k').1 hrk')⟩

end EligibleVehicles

section CorridorPartition
variable {R K : Type*} [Fintype R] [Fintype K]

/-- Multi-cluster request pool `{r ∈ R : 2 ≤ (eligibleVehicles L r).card}` of requests belonging to
at least two vehicles' candidate clusters. -/
noncomputable def multiClusterRequests (L : K → Finset R) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ 2 ≤ (eligibleVehicles L r).card

@[simp, grind =] lemma mem_multiClusterRequests_iff {L : K → Finset R} {r : R} :
    r ∈ multiClusterRequests L ↔ 2 ≤ (eligibleVehicles L r).card := by
  classical simp [multiClusterRequests]

/-- Every vehicle-exclusive cluster `exclusiveCandidates L k` is disjoint from the multi-cluster
request pool `multiClusterRequests L`. -/
theorem disjoint_exclusiveCandidates_multiClusterRequests (L : K → Finset R) (k : K) :
    Disjoint (exclusiveCandidates L k) (multiClusterRequests L) := by
  rw [Finset.disjoint_left]
  intro r hrex hrmc
  rw [mem_exclusiveCandidates_iff_eligibleVehicles_eq_singleton] at hrex
  rw [mem_multiClusterRequests_iff, hrex, Finset.card_singleton] at hrmc
  omega

/-- Every clustered request in `⋃ k, L k` belongs either to a vehicle-exclusive cluster
`exclusiveCandidates L k` or to the multi-cluster pool `multiClusterRequests L`. -/
theorem biUnion_candidates_eq_union (L : K → Finset R) :
    (by classical exact Finset.univ.biUnion L : Finset R) = by
      classical exact Finset.univ.biUnion (exclusiveCandidates L) ∪ multiClusterRequests L := by
  classical
  ext r
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    mem_multiClusterRequests_iff]
  constructor
  · rintro ⟨k, hrk⟩
    by_cases hcard : 2 ≤ (eligibleVehicles L r).card
    · exact Or.inr hcard
    · have hpos : 1 ≤ (eligibleVehicles L r).card :=
        Finset.one_le_card.2 ⟨k, mem_eligibleVehicles_iff.2 hrk⟩
      have heq1 : (eligibleVehicles L r).card = 1 := by omega
      rcases Finset.card_eq_one.1 heq1 with ⟨k₀, hk₀⟩
      exact Or.inl ⟨k₀, mem_exclusiveCandidates_iff_eligibleVehicles_eq_singleton.2 hk₀⟩
  · rintro (⟨k, hrk⟩ | hcard)
    · exact ⟨k, exclusiveCandidates_subset L k hrk⟩
    · have hpos : 0 < (eligibleVehicles L r).card := by omega
      rcases Finset.card_pos.1 hpos with ⟨k, hk⟩
      exact ⟨k, mem_eligibleVehicles_iff.1 hk⟩

/-- The cardinality of the union of all candidate clusters `⋃ k, L k` equals the sum of the
exclusive cluster cardinalities plus the cardinality of `multiClusterRequests L`. -/
theorem card_biUnion_candidates_eq (L : K → Finset R) :
    (by classical exact Finset.univ.biUnion L : Finset R).card =
      (∑ k : K, (exclusiveCandidates L k).card) + (multiClusterRequests L).card := by
  classical
  have hunion :
      Finset.univ.biUnion L =
        Finset.univ.biUnion (exclusiveCandidates L) ∪ multiClusterRequests L :=
    biUnion_candidates_eq_union L
  have hdisj : Disjoint (Finset.univ.biUnion (exclusiveCandidates L)) (multiClusterRequests L) :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun k _ ↦
      disjoint_exclusiveCandidates_multiClusterRequests L k
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ pairwiseDisjoint_exclusiveCandidates L hne]

/-- Specialization of `biUnion_candidates_eq_union` when `[DecidableEq R]` is available directly in
context. -/
theorem biUnion_candidates_eq_union_of_decidableEq [DecidableEq R] (L : K → Finset R) :
    Finset.univ.biUnion L =
      Finset.univ.biUnion (exclusiveCandidates L) ∪ multiClusterRequests L := by
  convert biUnion_candidates_eq_union L

/-- Specialization of `card_biUnion_candidates_eq` when `[DecidableEq R]` is available directly in
context. -/
theorem card_biUnion_candidates_eq_of_decidableEq [DecidableEq R] (L : K → Finset R) :
    (Finset.univ.biUnion L).card =
      (∑ k : K, (exclusiveCandidates L k).card) + (multiClusterRequests L).card := by
  convert card_biUnion_candidates_eq L

end CorridorPartition

/-! ### Non-degenerate planar `EuclideanSpace ℝ (Fin 2)` witness -/

section PlanarWitness

/-- Origin endpoint `(0, 0)` of the planar corridors in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeOrigin : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Destination endpoint `(4, 0)` of horizontal corridor `0` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeHorizEnd : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]

/-- Destination endpoint `(0, 4)` of vertical corridor `1` in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeVertEnd : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]

/-- Destination endpoint map for `Fin 2` corridors (`0` horizontal, `1` vertical) in the plane. -/
private noncomputable def planeCorridorEnd : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => planeHorizEnd
  | 1 => planeVertEnd

/-- Pickup locations in `EuclideanSpace ℝ (Fin 2)` for `Fin 3` requests: request `0` near the
horizontal corridor only, request `1` near the shared origin corner, and request `2` far from both
corridors. -/
private noncomputable def planePickupPt : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[3, 1]
  | 1 => !₂[1, 1]
  | 2 => !₂[4, 4]

/-- Dropoff locations in `EuclideanSpace ℝ (Fin 2)` for `Fin 3` requests. -/
private noncomputable def planeDropoffPt : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[4, 1]
  | 1 => !₂[0, 1]
  | 2 => !₂[4, 3]

/-- Pickup-to-corridor segment distance matrix on `Fin 3 × Fin 2` induced by `pointToSegmentDist` in
`EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planePickupDist (r : Fin 3) (k : Fin 2) : ℝ :=
  pointToSegmentDist planeOrigin (planeCorridorEnd k) (planePickupPt r)

/-- Dropoff-to-corridor segment distance matrix on `Fin 3 × Fin 2` induced by `pointToSegmentDist`
in `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def planeDropoffDist (r : Fin 3) (k : Fin 2) : ℝ :=
  pointToSegmentDist planeOrigin (planeCorridorEnd k) (planeDropoffPt r)

/-- Candidate corridor clusters on `Fin 3` requests for `Fin 2` planar corridors of radius `2`. -/
private noncomputable def planeClusters (k : Fin 2) : Finset (Fin 3) :=
  corridorCandidates planePickupDist planeDropoffDist (fun _ ↦ 2) k

private lemma planeDist_horiz_eq {px py : ℝ} (hpx₀ : 0 ≤ px) (hpx₁ : px ≤ 4) (hpy : 0 ≤ py) :
    pointToSegmentDist planeOrigin planeHorizEnd !₂[px, py] = py := by
  have hne : planeOrigin ≠ planeHorizEnd := by
    intro h
    have h0 : planeOrigin 0 = planeHorizEnd 0 := congrArg (fun v ↦ v 0) h
    norm_num [planeOrigin, planeHorizEnd] at h0
  have hnorm_sq : ‖planeHorizEnd - planeOrigin‖ ^ 2 = 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [planeOrigin, planeHorizEnd]
  have hinner :
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (!₂[px, py] - planeOrigin)
          (planeHorizEnd - planeOrigin) = 4 * px := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planeOrigin, planeHorizEnd, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  have hparam : segmentProjParam planeOrigin planeHorizEnd !₂[px, py] = px / 4 := by
    rw [segmentProjParam_of_ne hne, hinner, hnorm_sq]
    have hdiv : 4 * px / 16 = px / 4 := by ring
    rw [hdiv, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hdist_sq : pointToSegmentDist planeOrigin planeHorizEnd !₂[px, py] ^ 2 = py ^ 2 := by
    rw [pointToSegmentDist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, segmentClosestPt_eq,
      hparam]
    simp only [planeOrigin, planeHorizEnd, Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (pointToSegmentDist_nonneg _ _ _) hpy).1 hdist_sq

private lemma planeDist_vert_eq {px py : ℝ} (hpx : 0 ≤ px) (hpy₀ : 0 ≤ py) (hpy₁ : py ≤ 4) :
    pointToSegmentDist planeOrigin planeVertEnd !₂[px, py] = px := by
  have hne : planeOrigin ≠ planeVertEnd := by
    intro h
    have h1 : planeOrigin 1 = planeVertEnd 1 := congrArg (fun v ↦ v 1) h
    norm_num [planeOrigin, planeVertEnd] at h1
  have hnorm_sq : ‖planeVertEnd - planeOrigin‖ ^ 2 = 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [planeOrigin, planeVertEnd]
  have hinner :
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (!₂[px, py] - planeOrigin)
          (planeVertEnd - planeOrigin) = 4 * py := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [planeOrigin, planeVertEnd, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    ring
  have hparam : segmentProjParam planeOrigin planeVertEnd !₂[px, py] = py / 4 := by
    rw [segmentProjParam_of_ne hne, hinner, hnorm_sq]
    have hdiv : 4 * py / 16 = py / 4 := by ring
    rw [hdiv, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hdist_sq : pointToSegmentDist planeOrigin planeVertEnd !₂[px, py] ^ 2 = px ^ 2 := by
    rw [pointToSegmentDist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, segmentClosestPt_eq,
      hparam]
    simp only [planeOrigin, planeVertEnd, Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    ring
  exact (sq_eq_sq₀ (pointToSegmentDist_nonneg _ _ _) hpx).1 hdist_sq

/-- Non-degenerate planar `EuclideanSpace ℝ (Fin 2)` witness verifying:
1. interior projection of `!₂[1, 3]` onto `[!₂[0, 0], !₂[4, 0]]` with parameter `1 / 4` and
   distance `3`;
2. clamped endpoint projection of `!₂[-3, 4]` onto `[!₂[0, 0], !₂[4, 0]]` with parameter `0` and
   distance `5`;
3. simultaneous nonempty `exclusiveCandidates` (`{0}`), nonempty `multiClusterRequests` (`{1}`),
   an unclustered request (`2`), exact total clustered cardinality `2`, and positive mean corridor
   distance `8 / 3`. -/
private theorem corridorClustering_plane_witness :
    segmentProjParam planeOrigin planeHorizEnd !₂[1, 3] = 1 / 4 ∧
      pointToSegmentDist planeOrigin planeHorizEnd !₂[1, 3] = 3 ∧
      segmentProjParam planeOrigin planeHorizEnd !₂[-3, 4] = 0 ∧
      pointToSegmentDist planeOrigin planeHorizEnd !₂[-3, 4] = 5 ∧
      exclusiveCandidates planeClusters 0 = {0} ∧
      multiClusterRequests planeClusters = {1} ∧
      (2 : Fin 3) ∉ (by classical exact Finset.univ.biUnion planeClusters : Finset (Fin 3)) ∧
      (by classical exact Finset.univ.biUnion planeClusters : Finset (Fin 3)).card = 2 ∧
      meanCorridorDist planePickupDist 1 = 8 / 3 := by
  have hne : planeOrigin ≠ planeHorizEnd := by
    intro h
    have h0 : planeOrigin 0 = planeHorizEnd 0 := congrArg (fun v ↦ v 0) h
    norm_num [planeOrigin, planeHorizEnd] at h0
  have hnorm_sq : ‖planeHorizEnd - planeOrigin‖ ^ 2 = 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [planeOrigin, planeHorizEnd]
  have hparam_int : segmentProjParam planeOrigin planeHorizEnd !₂[1, 3] = 1 / 4 := by
    have hinner :
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (!₂[(1 : ℝ), 3] - planeOrigin)
            (planeHorizEnd - planeOrigin) = 4 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [planeOrigin, planeHorizEnd]
    rw [segmentProjParam_of_ne hne, hinner, hnorm_sq]
    norm_num
  have hdist_int : pointToSegmentDist planeOrigin planeHorizEnd !₂[1, 3] = 3 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hparam_clamp : segmentProjParam planeOrigin planeHorizEnd !₂[-3, 4] = 0 := by
    have hinner :
        @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (!₂[(-3 : ℝ), 4] - planeOrigin)
            (planeHorizEnd - planeOrigin) = -12 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      norm_num [planeOrigin, planeHorizEnd]
    rw [segmentProjParam_of_ne hne, hinner, hnorm_sq]
    norm_num
  have hdist_clamp : pointToSegmentDist planeOrigin planeHorizEnd !₂[-3, 4] = 5 := by
    have hsq : pointToSegmentDist planeOrigin planeHorizEnd !₂[-3, 4] ^ 2 = 5 ^ 2 := by
      rw [pointToSegmentDist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, segmentClosestPt_eq,
        hparam_clamp, zero_smul, add_zero]
      norm_num [planeOrigin, Real.dist_eq]
    exact (sq_eq_sq₀ (pointToSegmentDist_nonneg _ _ _) (by norm_num)).1 hsq
  have hp00 : planePickupDist 0 0 = 1 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hd00 : planeDropoffDist 0 0 = 1 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hp10 : planePickupDist 1 0 = 1 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hd10 : planeDropoffDist 1 0 = 1 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hp20 : planePickupDist 2 0 = 4 :=
    planeDist_horiz_eq (by norm_num) (by norm_num) (by norm_num)
  have hp01 : planePickupDist 0 1 = 3 :=
    planeDist_vert_eq (by norm_num) (by norm_num) (by norm_num)
  have hp11 : planePickupDist 1 1 = 1 :=
    planeDist_vert_eq (by norm_num) (by norm_num) (by norm_num)
  have hd11 : planeDropoffDist 1 1 = 0 :=
    planeDist_vert_eq (by norm_num) (by norm_num) (by norm_num)
  have hp21 : planePickupDist 2 1 = 4 :=
    planeDist_vert_eq (by norm_num) (by norm_num) (by norm_num)
  have hL0 : planeClusters 0 = {0, 1} := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · simp [planeClusters, hp00, hd00]
    · simp [planeClusters, hp10, hd10]
    · simp [planeClusters, hp20]; norm_num
    · omega
  have hL1 : planeClusters 1 = {1} := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · simp [planeClusters, hp01]; norm_num
    · simp [planeClusters, hp11, hd11]
    · simp [planeClusters, hp21]; norm_num
    · omega
  have hex0 : exclusiveCandidates planeClusters 0 = {0} := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL0, hL1]
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL0, hL1]
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL0]
    · omega
  have hex1 : exclusiveCandidates planeClusters 1 = ∅ := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL1]
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL0, hL1]
    · simp [mem_exclusiveCandidates_iff, Fin.forall_fin_two, hL1]
    · omega
  have helig1 : eligibleVehicles planeClusters 1 = {0, 1} := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp [hL0]
    · simp [hL1]
    · omega
  have helig0 : eligibleVehicles planeClusters 0 = {0} := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp [hL0]
    · simp [hL1]
    · omega
  have helig2 : eligibleVehicles planeClusters 2 = ∅ := by
    ext ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp [hL0]
    · simp [hL1]
    · omega
  have hmc : multiClusterRequests planeClusters = {1} := by
    ext ⟨r, hr⟩
    rcases r with _ | _ | _ | r
    · simp [helig0]
    · simp [helig1]
    · simp [helig2]
    · omega
  have huncl :
      (2 : Fin 3) ∉ (by classical exact Finset.univ.biUnion planeClusters : Finset (Fin 3)) := by
    simp [Fin.exists_fin_two, hL0, hL1]
  have hcard :
      (by classical exact Finset.univ.biUnion planeClusters : Finset (Fin 3)).card = 2 := by
    rw [card_biUnion_candidates_eq_of_decidableEq, Fin.sum_univ_two, hex0, hex1, hmc]
    decide
  have hmean : meanCorridorDist planePickupDist 1 = 8 / 3 := by
    rw [meanCorridorDist_eq, Fin.sum_univ_three, hp01, hp11, hp21, Fintype.card_fin]
    norm_num
  exact ⟨hparam_int, hdist_int, hparam_clamp, hdist_clamp, hex0, hmc, huncl, hcard, hmean⟩

end PlanarWitness

end PaperLib.DialARide
