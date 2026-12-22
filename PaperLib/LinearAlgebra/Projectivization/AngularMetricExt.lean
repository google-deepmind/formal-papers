module

public import PaperLib.LinearAlgebra.Projectivization.ChordalMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Card

import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Projective Angular Metric, Midpoint Property, and Multi-Packings

This module develops two closely linked metric-geometric pillars:
1. **Open-ball packings, `L`-fold multi-packings, and maximal packing radii under the metric
   midpoint property** (`Metric` namespace): general `PseudoMetricSpace` definitions of
   `Metric.IsBallPacking`, `Metric.IsMultiPacking`, `Metric.HasMidpointProperty`, and
   `Metric.minPairwiseDist`, unconditional equivalence between `1`-fold multi-packings and open-ball
   packings across arbitrary index types, and the exact midpoint characterization of packing radii
   up to `Metric.minPairwiseDist x / 2`.
2. **Projective angular (Fubini–Study / geodesic) metric on `ℙ 𝕜 E`** (`Projectivization` and
   `Projectivization.Angular` namespaces): definition of `Projectivization.angleDist` over
   `RCLike 𝕜`, unit and arbitrary representative formulas, metric axioms and Euclidean-angle
   triangle inequality via phase alignment, `LinearIsometryEquiv` invariance, the scoped
   `MetricSpace (ℙ 𝕜 E)` instance, the projective acute-bisector midpoint property, unit-vector
   coherence and half-angle packing formulas, and concrete separation/packing witnesses on `ℝ` and
   `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

- `Metric.IsBallPacking`, `Metric.isBallPacking_def`, `Metric.isBallPacking_iff`,
  `Metric.IsBallPacking.anti_radius`, `Metric.isBallPacking_iff_forall_point`,
  `Metric.isBallPacking_iff_subsingleton`.
- `Metric.IsMultiPacking`, `Metric.isMultiPacking_def`, `Metric.isMultiPacking_iff`,
  `Metric.isMultiPacking_iff_ncard`, `Metric.isMultiPacking_iff_card_filter`,
  `Metric.isMultiPacking_one_iff_isBallPacking`, `Metric.IsMultiPacking.mono_mul`,
  `Metric.IsMultiPacking.anti_radius`, `Metric.isBallPacking_and_ncard_gt_real_fin_three`.
- `Metric.HasMidpointProperty`, `Metric.hasMidpointProperty_def`,
  `Metric.hasMidpointProperty_iff`, `Metric.hasMidpointProperty_normedSpace`,
  `Metric.minPairwiseDist`, `Metric.minPairwiseDist_def`, `Metric.minPairwiseDist_nonneg`,
  `Metric.minPairwiseDist_le_dist`, `Metric.le_minPairwiseDist_iff`,
  `Metric.exists_ne_dist_eq_minPairwiseDist`, `Metric.minPairwiseDist_pos_iff_injective`,
  `Metric.isBallPacking_of_le_half_minPairwiseDist`,
  `Metric.isBallPacking_iff_le_half_minPairwiseDist`,
  `Metric.isGreatest_isBallPacking_half_minPairwiseDist`.
- `Projectivization.angleDist`, `Projectivization.angleDist_def`,
  `Projectivization.angleDist_mk_of_norm_eq_one`, `Projectivization.angleDist_mk`,
  `Projectivization.angleDist_nonneg`, `Projectivization.angleDist_le_pi_div_two`,
  `Projectivization.cos_angleDist`, `Projectivization.cos_angleDist_mk_of_norm_eq_one`,
  `Projectivization.cos_angleDist_mk`, `Projectivization.angleDist_self`,
  `Projectivization.angleDist_comm`, `Projectivization.angleDist_eq_zero_iff`,
  `Projectivization.angleDist_triangle`, `Projectivization.angleDist_linearIsometryEquiv`.
- `Projectivization.Angular.instMetricSpace`, `Projectivization.Angular.dist_eq_angleDist`,
  `Projectivization.Angular.hasMidpointProperty`,
  `Projectivization.Angular.minPairwiseDist_le_pi_div_two`,
  `Projectivization.Angular.cos_half_minPairwiseDist`,
  `Projectivization.Angular.le_minPairwiseDist_mk_iff`,
  `Projectivization.Angular.isGreatest_norm_inner_cos_minPairwiseDist_mk`,
  `Projectivization.Angular.injective_mk_iff_norm_inner_lt_one`,
  `Projectivization.Angular.isBallPacking_mk_iff_le_half_minPairwiseDist`,
  `Projectivization.Angular.isGreatest_isBallPacking_half_minPairwiseDist`,
  `Projectivization.Angular.isGreatest_isBallPacking_mk_half_minPairwiseDist`.
- `Projectivization.angleDist_euclidean_basis_zero_one`,
  `Projectivization.angleDist_euclidean_basis_midpoint`,
  `Projectivization.mercedesVec`, `Projectivization.mercedesLine`,
  `Projectivization.angleDist_mercedesLine_of_ne`,
  `Projectivization.Angular.minPairwiseDist_mercedesLine`,
  `Projectivization.Angular.isGreatest_isBallPacking_mercedesLine`.

## References

* Wedad Alharbi, Daniel Freeman, Dorsa Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony,
  *Declipping and the recovery of vectors from saturated measurements*, arXiv:2402.03237 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization InnerProductSpace

/-! ### Open-ball packings, `L`-fold multi-packings, and the metric midpoint property -/

namespace Metric

section Packing

variable {X J : Type*} [PseudoMetricSpace X]

/-- An indexed family `x : J → X` in a pseudometric space is an open-ball packing of radius `ε`
if the open balls `Metric.ball (x i) ε` are pairwise disjoint. -/
def IsBallPacking (x : J → X) (ε : ℝ) : Prop :=
  Pairwise fun i j ↦ Disjoint (ball (x i) ε) (ball (x j) ε)

/-- Unfolding equation for `Metric.IsBallPacking`. -/
theorem isBallPacking_def (x : J → X) (ε : ℝ) :
    IsBallPacking x ε = Pairwise fun i j ↦ Disjoint (ball (x i) ε) (ball (x j) ε) := by rfl

/-- Characterization of `Metric.IsBallPacking` by pairwise disjointness of open balls. -/
@[simp, grind =]
theorem isBallPacking_iff {x : J → X} {ε : ℝ} :
    IsBallPacking x ε ↔ Pairwise fun i j ↦ Disjoint (ball (x i) ε) (ball (x j) ε) := Iff.rfl

/-- `Metric.IsBallPacking` is antitone in the ball radius `ε`. -/
theorem IsBallPacking.anti_radius {x : J → X} {ε ε' : ℝ} (h : IsBallPacking x ε) (hε : ε' ≤ ε) :
    IsBallPacking x ε' :=
  fun _ _ hij ↦ Disjoint.mono (ball_subset_ball hε) (ball_subset_ball hε) (h hij)

/-- Pointwise characterization of `Metric.IsBallPacking`: every point `p : X` lies within distance
`< ε` of at most one member `x i` of the family. -/
theorem isBallPacking_iff_forall_point {x : J → X} {ε : ℝ} :
    IsBallPacking x ε ↔ ∀ p : X, ∀ ⦃i j : J⦄, dist p (x i) < ε → dist p (x j) < ε → i = j := by
  rw [isBallPacking_iff]
  constructor
  · intro h p i j hi hj
    by_contra hij
    exact Set.disjoint_left.mp (h hij) hi hj
  · intro h i j hij
    rw [Set.disjoint_left]
    intro p hi hj
    exact hij (h p hi hj)

/-- Subsingleton-fiber characterization of `Metric.IsBallPacking`. -/
theorem isBallPacking_iff_subsingleton {x : J → X} {ε : ℝ} :
    IsBallPacking x ε ↔ ∀ p : X, {j : J | dist p (x j) < ε}.Subsingleton := by
  rw [isBallPacking_iff_forall_point]
  exact forall_congr' fun _ ↦ ⟨fun h _ hi _ hj ↦ h hi hj, fun h _ _ hi hj ↦ h hi hj⟩

/-- An indexed family `x : J → X` in a pseudometric space is an `L`-fold open-ball multi-packing of
radius `ε` if every point `p : X` lies in finitely many open balls `Metric.ball (x j) ε`, and at
most `L` of them. -/
def IsMultiPacking (x : J → X) (ε : ℝ) (L : ℕ) : Prop :=
  ∀ p : X, {j : J | dist p (x j) < ε}.Finite ∧ Set.ncard {j : J | dist p (x j) < ε} ≤ L

/-- Unfolding equation for `Metric.IsMultiPacking`. -/
theorem isMultiPacking_def (x : J → X) (ε : ℝ) (L : ℕ) :
    IsMultiPacking x ε L =
      ∀ p : X, {j : J | dist p (x j) < ε}.Finite ∧ Set.ncard {j : J | dist p (x j) < ε} ≤ L := by
  rfl

/-- Characterization of `Metric.IsMultiPacking` by finiteness and `Set.ncard` bound on every
point's open-ball incidence set. -/
@[simp, grind =]
theorem isMultiPacking_iff {x : J → X} {ε : ℝ} {L : ℕ} :
    IsMultiPacking x ε L ↔
      ∀ p : X, {j : J | dist p (x j) < ε}.Finite ∧ Set.ncard {j : J | dist p (x j) < ε} ≤ L :=
  Iff.rfl

/-- Over a finite index type `J`, `Metric.IsMultiPacking` reduces to the `Set.ncard` bound at every
point. -/
@[simp high]
theorem isMultiPacking_iff_ncard [Finite J] {x : J → X} {ε : ℝ} {L : ℕ} :
    IsMultiPacking x ε L ↔ ∀ p : X, Set.ncard {j : J | dist p (x j) < ε} ≤ L :=
  ⟨fun h p ↦ (h p).2, fun h p ↦ ⟨Set.toFinite _, h p⟩⟩

/-- Over a `Fintype` index type `J`, `Metric.IsMultiPacking` is equivalent to bounding the
`Finset.card` of `{j | dist p (x j) < ε}` by `L` at every point `p : X`. -/
theorem isMultiPacking_iff_card_filter [Fintype J] {x : J → X} {ε : ℝ} {L : ℕ} :
    IsMultiPacking x ε L ↔
      ∀ p : X, (Finset.univ.filter fun j ↦ dist p (x j) < ε).card ≤ L := by
  rw [isMultiPacking_iff_ncard]
  refine forall_congr' fun p ↦ ?_
  have hset : {j : J | dist p (x j) < ε} = ↑(Finset.univ.filter fun j ↦ dist p (x j) < ε) := by
    ext j; simp
  rw [hset, Set.ncard_coe_finset]

/-- Unconditional equivalence between `1`-fold multi-packings and open-ball packings over any
pseudometric space `X` and any (possibly infinite) index type `J`. -/
theorem isMultiPacking_one_iff_isBallPacking {x : J → X} {ε : ℝ} :
    IsMultiPacking x ε 1 ↔ IsBallPacking x ε := by
  rw [isMultiPacking_iff, isBallPacking_iff_subsingleton]
  refine forall_congr' fun p ↦ ?_
  set S : Set J := {j : J | dist p (x j) < ε}
  constructor
  · rintro ⟨hfin, hle⟩ i hi j hj
    by_contra hij
    have hsub : ({i, j} : Set J) ⊆ S := by
      intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl | hkj
      · exact hi
      · exact (Set.mem_singleton_iff.mp hkj) ▸ hj
    have h2 : 2 ≤ S.ncard := by
      calc 2 = ({i, j} : Set J).ncard := (Set.ncard_pair hij).symm
        _ ≤ S.ncard := Set.ncard_le_ncard hsub hfin
    omega
  · intro hsub
    refine ⟨hsub.finite, ?_⟩
    rcases hsub.eq_empty_or_singleton with h0 | ⟨j, hj⟩
    · simp [h0]
    · simp [hj]

/-- `Metric.IsMultiPacking` is monotone in the multiplicity bound `L`. -/
theorem IsMultiPacking.mono_mul {x : J → X} {ε : ℝ} {L L' : ℕ}
    (h : IsMultiPacking x ε L) (hL : L ≤ L') : IsMultiPacking x ε L' :=
  fun p ↦ ⟨(h p).1, (h p).2.trans hL⟩

/-- `Metric.IsMultiPacking` is antitone in the ball radius `ε`. -/
theorem IsMultiPacking.anti_radius {x : J → X} {ε ε' : ℝ} {L : ℕ}
    (h : IsMultiPacking x ε L) (hε : ε' ≤ ε) : IsMultiPacking x ε' L := by
  intro p
  have hsub : {j : J | dist p (x j) < ε'} ⊆ {j : J | dist p (x j) < ε} :=
    fun _ hj ↦ lt_of_lt_of_le hj hε
  exact ⟨(h p).1.subset hsub, (Set.ncard_le_ncard hsub (h p).1).trans (h p).2⟩

end Packing

section Midpoint

/-- A pseudometric space `M` satisfies `Metric.HasMidpointProperty` if every pair of points `x, y`
admits a metric midpoint `z` with `dist x z = dist x y / 2` and `dist y z = dist x y / 2`. -/
def HasMidpointProperty (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ x y : M, ∃ z : M, dist x z = dist x y / 2 ∧ dist y z = dist x y / 2

/-- Unfolding equation for `Metric.HasMidpointProperty`. -/
theorem hasMidpointProperty_def (M : Type*) [PseudoMetricSpace M] :
    HasMidpointProperty M =
      ∀ x y : M, ∃ z : M, dist x z = dist x y / 2 ∧ dist y z = dist x y / 2 := by rfl

/-- Characterization of `Metric.HasMidpointProperty` by existence of metric midpoints. -/
@[simp, grind =]
theorem hasMidpointProperty_iff (M : Type*) [PseudoMetricSpace M] :
    HasMidpointProperty M ↔
      ∀ x y : M, ∃ z : M, dist x z = dist x y / 2 ∧ dist y z = dist x y / 2 := Iff.rfl

/-- Every real normed space satisfies `Metric.HasMidpointProperty` via the arithmetic midpoint
`(2 : ℝ)⁻¹ • (x + y)`. -/
theorem hasMidpointProperty_normedSpace (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V] :
    HasMidpointProperty V := by
  intro x y
  refine ⟨(2 : ℝ)⁻¹ • (x + y), ?_, ?_⟩
  · have h1 : x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) := by module
    rw [dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
    norm_num [div_eq_inv_mul]
  · have h2 : y - (2 : ℝ)⁻¹ • (x + y) = -((2 : ℝ)⁻¹ • (x - y)) := by module
    rw [dist_eq_norm, dist_eq_norm, h2, norm_neg, norm_smul, Real.norm_eq_abs]
    norm_num [div_eq_inv_mul]

/-- The minimum pairwise distance `min_{i ≠ j} dist (x i) (x j)` of a finite family `x : J → M`,
defaulting to `0` when `J` has at most one element. -/
noncomputable def minPairwiseDist {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (x : J → M) : ℝ := by
  classical
  exact if hP : ((Finset.univ : Finset (J × J)).filter fun p ↦ p.1 ≠ p.2).Nonempty then
    ((Finset.univ : Finset (J × J)).filter fun p ↦ p.1 ≠ p.2).inf' hP
      (fun p ↦ dist (x p.1) (x p.2))
  else 0

/-- Unfolding formula for `Metric.minPairwiseDist` given any `DecidableEq J` instance. -/
theorem minPairwiseDist_def {M J : Type*} [PseudoMetricSpace M] [Fintype J] [DecidableEq J]
    (x : J → M) :
    minPairwiseDist x =
      let P : Finset (J × J) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      if hP : P.Nonempty then P.inf' hP (fun p ↦ dist (x p.1) (x p.2)) else 0 := by
  unfold minPairwiseDist
  dsimp only
  congr!

/-- When `Fintype.card J ≤ 1`, `Metric.minPairwiseDist x = 0`. -/
theorem minPairwiseDist_eq_zero_of_card_le_one {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (hJ : Fintype.card J ≤ 1) (x : J → M) : minPairwiseDist x = 0 := by
  classical
  rw [minPairwiseDist_def]
  dsimp only
  split_ifs with hP
  · obtain ⟨⟨i, j⟩, hp⟩ := hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact absurd (Fintype.card_le_one_iff.mp hJ i j) hp
  · rfl

/-- `Metric.minPairwiseDist x` is always nonnegative. -/
theorem minPairwiseDist_nonneg {M J : Type*} [PseudoMetricSpace M] [Fintype J] (x : J → M) :
    0 ≤ minPairwiseDist x := by
  classical
  rw [minPairwiseDist_def]
  dsimp only
  split_ifs with hP
  · exact Finset.le_inf' hP _ fun _ _ ↦ dist_nonneg
  · exact le_rfl

/-- For any distinct indices `i ≠ j`, `Metric.minPairwiseDist x ≤ dist (x i) (x j)`. -/
theorem minPairwiseDist_le_dist {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (x : J → M) {i j : J} (hij : i ≠ j) : minPairwiseDist x ≤ dist (x i) (x j) := by
  classical
  rw [minPairwiseDist_def]
  dsimp only
  have hmem : (i, j) ∈ (Finset.univ : Finset (J × J)).filter fun p ↦ p.1 ≠ p.2 := by
    simp [hij]
  split_ifs with hP
  · exact Finset.inf'_le (fun p : J × J ↦ dist (x p.1) (x p.2)) hmem
  · exact absurd ⟨(i, j), hmem⟩ hP

/-- When `1 < Fintype.card J`, `r ≤ Metric.minPairwiseDist x` holds if and only if
`r ≤ dist (x i) (x j)` for all `i ≠ j`. -/
theorem le_minPairwiseDist_iff {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (hJ : 1 < Fintype.card J) (x : J → M) {r : ℝ} :
    r ≤ minPairwiseDist x ↔ ∀ i j : J, i ≠ j → r ≤ dist (x i) (x j) := by
  classical
  rw [minPairwiseDist_def]
  dsimp only
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hJ
  have hP0 : ((Finset.univ : Finset (J × J)).filter fun p ↦ p.1 ≠ p.2).Nonempty :=
    ⟨(i₀, j₀), by simp [hij₀]⟩
  split_ifs
  rw [Finset.le_inf'_iff]
  constructor
  · intro h i j hij
    exact h (i, j) (by simp [hij])
  · rintro h ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact h i j hp

/-- When `1 < Fintype.card J`, `Metric.minPairwiseDist x` is attained on some distinct pair
`i ≠ j`. -/
theorem exists_ne_dist_eq_minPairwiseDist {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    (hJ : 1 < Fintype.card J) (x : J → M) :
    ∃ i j : J, i ≠ j ∧ dist (x i) (x j) = minPairwiseDist x := by
  classical
  rw [minPairwiseDist_def]
  dsimp only
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hJ
  have hP0 : ((Finset.univ : Finset (J × J)).filter fun p ↦ p.1 ≠ p.2).Nonempty :=
    ⟨(i₀, j₀), by simp [hij₀]⟩
  split_ifs
  obtain ⟨⟨i, j⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_inf' hP0 (fun p : J × J ↦ dist (x p.1) (x p.2))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨i, j, hp, heq.symm⟩

/-- In a metric space `M` with `1 < Fintype.card J`, `0 < Metric.minPairwiseDist x` holds if and
only if `x` is injective. -/
theorem minPairwiseDist_pos_iff_injective {M J : Type*} [MetricSpace M] [Fintype J]
    (hJ : 1 < Fintype.card J) (x : J → M) :
    0 < minPairwiseDist x ↔ Function.Injective x := by
  constructor
  · intro hpos i j hxeq
    by_contra hij
    have hle := minPairwiseDist_le_dist x hij
    rw [hxeq, dist_self] at hle
    linarith
  · intro hinj
    obtain ⟨i, j, hij, heq⟩ := exists_ne_dist_eq_minPairwiseDist hJ x
    rw [← heq]
    exact dist_pos.mpr (hinj.ne hij)

/-- In any pseudometric space, `ε ≤ Metric.minPairwiseDist x / 2` guarantees `Metric.IsBallPacking`
for every finite family `x : J → M`. -/
theorem isBallPacking_of_le_half_minPairwiseDist {M J : Type*} [PseudoMetricSpace M] [Fintype J]
    {x : J → M} {ε : ℝ} (hε : ε ≤ minPairwiseDist x / 2) : IsBallPacking x ε := by
  rw [isBallPacking_iff_forall_point]
  intro p i j hi hj
  by_contra hij
  have hmin := minPairwiseDist_le_dist x hij
  have htri : dist (x i) (x j) ≤ dist p (x i) + dist p (x j) := by
    rw [dist_comm p (x i)]
    exact dist_triangle (x i) p (x j)
  linarith

/-- In a pseudometric space `M` satisfying `Metric.HasMidpointProperty` with `1 < Fintype.card J`,
a family `x : J → M` is an open-ball `ε`-packing if and only if
`ε ≤ Metric.minPairwiseDist x / 2`. -/
theorem isBallPacking_iff_le_half_minPairwiseDist {M J : Type*} [PseudoMetricSpace M]
    (hmid : HasMidpointProperty M) [Fintype J] (hJ : 1 < Fintype.card J) (x : J → M) (ε : ℝ) :
    IsBallPacking x ε ↔ ε ≤ minPairwiseDist x / 2 := by
  refine ⟨fun hpack ↦ ?_, isBallPacking_of_le_half_minPairwiseDist⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨i, j, hij, hdist⟩ := exists_ne_dist_eq_minPairwiseDist hJ x
  obtain ⟨z, hzi, hzj⟩ := hmid (x i) (x j)
  have hzi' : dist z (x i) < ε := by rw [dist_comm, hzi, hdist]; exact hgt
  have hzj' : dist z (x j) < ε := by rw [dist_comm, hzj, hdist]; exact hgt
  exact Set.disjoint_left.mp (hpack hij) hzi' hzj'

/-- Maximal open-ball packing radius theorem: in a metric space `M` satisfying
`Metric.HasMidpointProperty` with `1 < Fintype.card J`, for any injective family `x : J → M`,
`Metric.minPairwiseDist x / 2` is the greatest positive open-ball packing radius of `x`. -/
theorem isGreatest_isBallPacking_half_minPairwiseDist {M J : Type*} [MetricSpace M]
    (hmid : HasMidpointProperty M) [Fintype J] (hJ : 1 < Fintype.card J) {x : J → M}
    (hx : Function.Injective x) :
    IsGreatest {ε : ℝ | 0 < ε ∧ IsBallPacking x ε} (minPairwiseDist x / 2) := by
  have hpos : 0 < minPairwiseDist x := (minPairwiseDist_pos_iff_injective hJ x).mpr hx
  refine ⟨⟨half_pos hpos, isBallPacking_of_le_half_minPairwiseDist le_rfl⟩, ?_⟩
  rintro ε ⟨-, hpack⟩
  exact (isBallPacking_iff_le_half_minPairwiseDist hmid hJ x ε).mp hpack

/-- Concrete separation witness on `ℝ`: the `3`-point family `x = (0, 2, 4)` on `Fin 3` is an
open-ball `(1 / 2)`-packing (so every point's `< 1 / 2` incidence set has cardinality `≤ 1`),
whereas the strict exterior index set `{j : Fin 3 | 1 / 2 < dist 0 (x j)}` has cardinality `2`. -/
theorem isBallPacking_and_ncard_gt_real_fin_three :
    let x : Fin 3 → ℝ := fun j ↦ 2 * (j : ℝ)
    IsBallPacking x (1 / 2) ∧ Set.ncard {j : Fin 3 | (1 / 2 : ℝ) < dist (0 : ℝ) (x j)} = 2 := by
  set x : Fin 3 → ℝ := fun j ↦ 2 * (j : ℝ)
  refine ⟨?_, ?_⟩
  · rw [isBallPacking_iff_forall_point]
    intro p i j hi hj
    rw [Real.dist_eq] at hi hj
    fin_cases i <;> fin_cases j <;>
      simp only [x, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hi hj ⊢ <;>
      linarith [abs_lt.mp hi, abs_lt.mp hj]
  · have hset : {j : Fin 3 | (1 / 2 : ℝ) < dist (0 : ℝ) (x j)} = ({1, 2} : Set (Fin 3)) := by
      ext j
      fin_cases j <;> simp [x, Real.dist_eq] <;> norm_num
    rw [hset, Set.ncard_pair (by decide)]

end Midpoint

end Metric

/-! ### Projective angular (Fubini–Study / geodesic) metric on `ℙ 𝕜 E` -/

namespace Projectivization

section AngularBasic

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The projective angular (Fubini–Study / geodesic) distance on `ℙ 𝕜 E`, defined as
`Real.arccos ‖⟪p.unitRep, q.unitRep⟫_𝕜‖`. -/
noncomputable def angleDist (p q : ℙ 𝕜 E) : ℝ :=
  Real.arccos ‖⟪p.unitRep, q.unitRep⟫_𝕜‖

/-- Unfolding equation for `Projectivization.angleDist`. -/
theorem angleDist_def (p q : ℙ 𝕜 E) :
    p.angleDist q = Real.arccos ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ := by rfl

private lemma norm_inner_unitRep_eq_of_norm_eq_one {u v : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) {p q : ℙ 𝕜 E} (hp : mk 𝕜 u hu0 = p) (hq : mk 𝕜 v hv0 = q) :
    ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ = ‖⟪u, v⟫_𝕜‖ := by
  obtain ⟨ζ₁, hζ₁, h₁⟩ := exists_unit_norm_smul_eq_unitRep hu0 hu1 hp
  obtain ⟨ζ₂, hζ₂, h₂⟩ := exists_unit_norm_smul_eq_unitRep hv0 hv1 hq
  rw [← h₁, ← h₂, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
    hζ₁, hζ₂, one_mul, one_mul]

private lemma norm_inner_unitRep_le_one (p q : ℙ 𝕜 E) : ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ ≤ 1 := by
  calc ‖⟪p.unitRep, q.unitRep⟫_𝕜‖
      ≤ ‖p.unitRep‖ * ‖q.unitRep‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [p.norm_unitRep, q.norm_unitRep, mul_one]

/-- On unit-norm representatives `u, v : E`, `([u]).angleDist [v] = Real.arccos ‖⟪u, v⟫_𝕜‖`. -/
theorem angleDist_mk_of_norm_eq_one {u v : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    (mk 𝕜 u hu0).angleDist (mk 𝕜 v hv0) = Real.arccos ‖⟪u, v⟫_𝕜‖ := by
  rw [angleDist_def, norm_inner_unitRep_eq_of_norm_eq_one hu0 hv0 hu1 hv1 rfl rfl]

/-- For arbitrary nonzero vectors `u, v : E`,
`([u]).angleDist [v] = Real.arccos (‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖))`. -/
theorem angleDist_mk {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    (mk 𝕜 u hu).angleDist (mk 𝕜 v hv) = Real.arccos (‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖)) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let cu : 𝕜 := ((‖u‖ : ℝ) : 𝕜)⁻¹
  let cv : 𝕜 := ((‖v‖ : ℝ) : 𝕜)⁻¹
  have hcu1 : ‖cu • u‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcv1 : ‖cv • v‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hcu0 : cu • u ≠ 0 := norm_ne_zero_iff.mp (hcu1.symm ▸ one_ne_zero)
  have hcv0 : cv • v ≠ 0 := norm_ne_zero_iff.mp (hcv1.symm ▸ one_ne_zero)
  have hmku : mk 𝕜 u hu = mk 𝕜 (cu • u) hcu0 := ((mk_eq_mk_iff' 𝕜 _ _ _ _).mpr ⟨cu, rfl⟩).symm
  have hmkv : mk 𝕜 v hv = mk 𝕜 (cv • v) hcv0 := ((mk_eq_mk_iff' 𝕜 _ _ _ _).mpr ⟨cv, rfl⟩).symm
  rw [hmku, hmkv, angleDist_mk_of_norm_eq_one hcu0 hcv0 hcu1 hcv1,
    inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
  have hncu : ‖cu‖ = ‖u‖⁻¹ := by simp [cu]
  have hncv : ‖cv‖ = ‖v‖⁻¹ := by simp [cv]
  rw [hncu, hncv]
  congr 1
  field_simp [hu_pos.ne', hv_pos.ne']

/-- The projective angular distance is always nonnegative. -/
theorem angleDist_nonneg (p q : ℙ 𝕜 E) : 0 ≤ p.angleDist q :=
  Real.arccos_nonneg _

/-- The projective angular distance is at most `π / 2`. -/
theorem angleDist_le_pi_div_two (p q : ℙ 𝕜 E) : p.angleDist q ≤ Real.pi / 2 := by
  rw [angleDist_def, ← Real.arccos_zero]
  exact Real.arccos_le_arccos (norm_nonneg _)

/-- `Real.cos (p.angleDist q)` equals `‖⟪p.unitRep, q.unitRep⟫_𝕜‖`. -/
@[simp]
theorem cos_angleDist (p q : ℙ 𝕜 E) :
    Real.cos (p.angleDist q) = ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ :=
  Real.cos_arccos (by linarith [norm_nonneg ⟪p.unitRep, q.unitRep⟫_𝕜])
    (norm_inner_unitRep_le_one p q)

/-- For unit-norm vectors `u, v : E`, `Real.cos (([u]).angleDist [v]) = ‖⟪u, v⟫_𝕜‖`. -/
theorem cos_angleDist_mk_of_norm_eq_one {u v : E} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    Real.cos ((mk 𝕜 u hu0).angleDist (mk 𝕜 v hv0)) = ‖⟪u, v⟫_𝕜‖ := by
  rw [cos_angleDist, norm_inner_unitRep_eq_of_norm_eq_one hu0 hv0 hu1 hv1 rfl rfl]

/-- For nonzero vectors `u, v : E`,
`Real.cos (([u]).angleDist [v]) = ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖)`. -/
theorem cos_angleDist_mk {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos ((mk 𝕜 u hu).angleDist (mk 𝕜 v hv)) = ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖) := by
  rw [angleDist_mk hu hv]
  have hnn : 0 ≤ ‖⟪u, v⟫_𝕜‖ / (‖u‖ * ‖v‖) := by positivity
  refine Real.cos_arccos (by linarith) ?_
  rw [div_le_one (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))]
  exact norm_inner_le_norm u v

/-- The projective angular distance from a point to itself is zero. -/
@[simp]
theorem angleDist_self (p : ℙ 𝕜 E) : p.angleDist p = 0 := by
  rw [angleDist_def, inner_self_eq_norm_sq_to_K, p.norm_unitRep]
  simp

/-- The projective angular distance is symmetric. -/
theorem angleDist_comm (p q : ℙ 𝕜 E) : p.angleDist q = q.angleDist p := by
  rw [angleDist_def, angleDist_def, norm_inner_symm]

/-- `p.angleDist q = 0` holds if and only if `p = q`. -/
@[simp, grind =]
theorem angleDist_eq_zero_iff (p q : ℙ 𝕜 E) : p.angleDist q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun hpq ↦ hpq ▸ angleDist_self p⟩
  rw [angleDist_def, Real.arccos_eq_zero] at h0
  have heq : ‖⟪p.unitRep, q.unitRep⟫_𝕜‖ = ‖p.unitRep‖ * ‖q.unitRep‖ := by
    rw [p.norm_unitRep, q.norm_unitRep, mul_one]
    exact le_antisymm (norm_inner_unitRep_le_one p q) h0
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff p.unitRep_ne_zero q.unitRep_ne_zero).mp heq
  rw [← p.mk_unitRep, ← q.mk_unitRep]
  exact ((mk_eq_mk_iff' 𝕜 _ _ _ _).mpr ⟨r, hr.symm⟩).symm

variable (𝕜) in
private lemma exists_unit_scalar_inner_right_eq_norm (u v : E) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ ⟪u, c • v⟫_𝕜 = (‖⟪u, v⟫_𝕜‖ : 𝕜) := by
  set z : 𝕜 := ⟪u, v⟫_𝕜
  by_cases hz : z = 0
  · refine ⟨1, norm_one, ?_⟩
    simp [z, hz]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨(‖z‖ : 𝕜) * z⁻¹, ?_, ?_⟩
    · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
        mul_inv_cancel₀ hnz]
    · rw [inner_smul_right]
      exact inv_mul_cancel_right₀ hz (‖z‖ : 𝕜)

variable (𝕜) in
private lemma exists_unit_scalar_inner_left_eq_norm (u v : E) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ ⟪c • u, v⟫_𝕜 = (‖⟪u, v⟫_𝕜‖ : 𝕜) := by
  obtain ⟨c, hc1, hc⟩ := exists_unit_scalar_inner_right_eq_norm 𝕜 v u
  refine ⟨c, hc1, ?_⟩
  have hconj := congrArg (starRingEnd 𝕜) hc
  rwa [inner_conj_symm, RCLike.conj_ofReal, norm_inner_symm] at hconj

/-- Triangle inequality for the projective angular distance `Projectivization.angleDist`. -/
theorem angleDist_triangle (p q r : ℙ 𝕜 E) :
    p.angleDist r ≤ p.angleDist q + q.angleDist r := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  obtain ⟨c₁, hc₁, h₁⟩ := exists_unit_scalar_inner_left_eq_norm 𝕜 p.unitRep q.unitRep
  obtain ⟨c₂, hc₂, h₂⟩ := exists_unit_scalar_inner_right_eq_norm 𝕜 q.unitRep r.unitRep
  let u : E := c₁ • p.unitRep
  let v : E := q.unitRep
  let w : E := c₂ • r.unitRep
  have hu1 : ‖u‖ = 1 := by rw [norm_smul, hc₁, p.norm_unitRep, mul_one]
  have hv1 : ‖v‖ = 1 := q.norm_unitRep
  have hw1 : ‖w‖ = 1 := by rw [norm_smul, hc₂, r.norm_unitRep, mul_one]
  have huv : InnerProductGeometry.angle u v = p.angleDist q := by
    rw [InnerProductGeometry.angle, real_inner_eq_re_inner 𝕜, h₁, RCLike.ofReal_re,
      hu1, hv1, mul_one, div_one, angleDist_def]
  have hvw : InnerProductGeometry.angle v w = q.angleDist r := by
    rw [InnerProductGeometry.angle, real_inner_eq_re_inner 𝕜, h₂, RCLike.ofReal_re,
      hv1, hw1, mul_one, div_one, angleDist_def]
  have huw_le : p.angleDist r ≤ InnerProductGeometry.angle u w := by
    rw [InnerProductGeometry.angle, hu1, hw1, mul_one, div_one, angleDist_def]
    refine Real.arccos_le_arccos ?_
    calc ⟪u, w⟫_ℝ = RCLike.re ⟪u, w⟫_𝕜 := rfl
      _ ≤ ‖⟪u, w⟫_𝕜‖ := RCLike.re_le_norm _
      _ = ‖⟪p.unitRep, r.unitRep⟫_𝕜‖ := by
        simp [u, w, inner_smul_left, inner_smul_right, hc₁, hc₂]
  calc p.angleDist r ≤ InnerProductGeometry.angle u w := huw_le
    _ ≤ InnerProductGeometry.angle u v + InnerProductGeometry.angle v w :=
      InnerProductGeometry.angle_le_angle_add_angle u v w
    _ = p.angleDist q + q.angleDist r := by rw [huv, hvw]

/-- Any `𝕜`-linear isometry equivalence `e : E ≃ₗᵢ[𝕜] F` preserves `Projectivization.angleDist`. -/
theorem angleDist_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
      (e : E ≃ₗᵢ[𝕜] F) (p q : ℙ 𝕜 E) :
    (map e.toLinearEquiv.toLinearMap e.injective p).angleDist
      (map e.toLinearEquiv.toLinearMap e.injective q) = p.angleDist q := by
  have heu0 : e p.unitRep ≠ 0 := map_zero e ▸ e.injective.ne p.unitRep_ne_zero
  have hev0 : e q.unitRep ≠ 0 := map_zero e ▸ e.injective.ne q.unitRep_ne_zero
  have hp : map e.toLinearEquiv.toLinearMap e.injective p = mk 𝕜 (e p.unitRep) heu0 := by
    conv_lhs => rw [← p.mk_unitRep]
    rfl
  have hq : map e.toLinearEquiv.toLinearMap e.injective q = mk 𝕜 (e q.unitRep) hev0 := by
    conv_lhs => rw [← q.mk_unitRep]
    rfl
  rw [hp, hq, angleDist_mk_of_norm_eq_one heu0 hev0
    (by rw [e.norm_map, p.norm_unitRep]) (by rw [e.norm_map, q.norm_unitRep]),
    e.inner_map_map, angleDist_def]

/-! ### Scoped angular `MetricSpace`, midpoint property, and projective packings -/

namespace Angular

/-- The projective angular (Fubini–Study / geodesic) `MetricSpace` structure on `ℙ 𝕜 E`, scoped
inside `Projectivization.Angular`. -/
noncomputable scoped instance instMetricSpace : MetricSpace (ℙ 𝕜 E) where
  dist := angleDist
  dist_self := angleDist_self
  dist_comm := angleDist_comm
  dist_triangle := angleDist_triangle
  eq_of_dist_eq_zero h := (angleDist_eq_zero_iff _ _).mp h

/-- The distance in the scoped projective angular metric space agrees definitionally with
`Projectivization.angleDist`. -/
@[simp, grind =]
theorem dist_eq_angleDist (p q : ℙ 𝕜 E) : dist p q = p.angleDist q := by rfl

/-- Equipped with the projective angular metric, `ℙ 𝕜 E` satisfies `Metric.HasMidpointProperty`
via the acute-angle bisector `[u + v]` of phase-aligned unit representatives. -/
theorem hasMidpointProperty : Metric.HasMidpointProperty (ℙ 𝕜 E) := by
  intro p q
  set θ : ℝ := p.angleDist q
  set t : ℝ := ‖⟪p.unitRep, q.unitRep⟫_𝕜‖
  have ht_cos : t = Real.cos θ := (cos_angleDist p q).symm
  have hθ0 : 0 ≤ θ := angleDist_nonneg p q
  have hθ_pi2 : θ ≤ Real.pi / 2 := angleDist_le_pi_div_two p q
  have hcos_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hhalf_sq : 1 + t = 2 * Real.cos (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    rw [ht_cos]
    nth_rw 1 [h2]
    rw [Real.cos_two_mul]
    ring
  have ht0 : 0 ≤ t := norm_nonneg _
  have h1t : 0 ≤ 1 + t := by linarith
  have hcos_pos : 0 < Real.cos (θ / 2) := by nlinarith
  obtain ⟨c, hc1, hc⟩ := exists_unit_scalar_inner_left_eq_norm 𝕜 p.unitRep q.unitRep
  let u : E := c • p.unitRep
  let v : E := q.unitRep
  have hu1 : ‖u‖ = 1 := by rw [norm_smul, hc1, p.norm_unitRep, mul_one]
  have hv1 : ‖v‖ = 1 := q.norm_unitRep
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu1.symm ▸ one_ne_zero)
  have hv0 : v ≠ 0 := q.unitRep_ne_zero
  have hmku : mk 𝕜 u hu0 = p := by
    rw [← p.mk_unitRep]
    exact (mk_eq_mk_iff' 𝕜 _ _ _ _).mpr ⟨c, rfl⟩
  have hmkv : mk 𝕜 v hv0 = q := q.mk_unitRep
  let w : E := u + v
  have hvu : ⟪v, u⟫_𝕜 = (t : 𝕜) := by
    have hconj := congrArg (starRingEnd 𝕜) hc
    simpa [u, v, t, inner_conj_symm] using hconj
  have hnorm_w_sq : ‖w‖ ^ 2 = (2 * Real.cos (θ / 2)) ^ 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), hu1, hv1, show RCLike.re ⟪u, v⟫_𝕜 = t by simp [u, v, hc, t]]
    nlinarith [hhalf_sq]
  have hnorm_w : ‖w‖ = 2 * Real.cos (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg w) (by positivity)).mp hnorm_w_sq
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨mk 𝕜 w hw0, ?_, ?_⟩
  · rw [dist_eq_angleDist, dist_eq_angleDist, ← hmku, angleDist_mk hu0 hw0, hu1, one_mul, hnorm_w]
    have huw : ⟪u, w⟫_𝕜 = ((1 + t : ℝ) : 𝕜) := by
      simp [w, inner_add_right, inner_self_eq_norm_sq_to_K, hu1, u, v, hc, t]
    have hnuw : ‖⟪u, w⟫_𝕜‖ = 2 * Real.cos (θ / 2) ^ 2 := by
      rw [huw, RCLike.norm_ofReal, abs_of_nonneg h1t]
      exact hhalf_sq
    rw [hnuw]
    have hdiv : 2 * Real.cos (θ / 2) ^ 2 / (2 * Real.cos (θ / 2)) = Real.cos (θ / 2) := by
      field_simp [hcos_pos.ne']
    rw [hdiv, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos]), hmku]
  · rw [dist_eq_angleDist, dist_eq_angleDist, ← hmkv, angleDist_mk hv0 hw0, hv1, one_mul, hnorm_w]
    have hvw : ⟪v, w⟫_𝕜 = ((1 + t : ℝ) : 𝕜) := by
      rw [show w = u + v from rfl, inner_add_right, hvu, inner_self_eq_norm_sq_to_K, hv1]
      simp [add_comm]
    have hnvw : ‖⟪v, w⟫_𝕜‖ = 2 * Real.cos (θ / 2) ^ 2 := by
      rw [hvw, RCLike.norm_ofReal, abs_of_nonneg h1t]
      exact hhalf_sq
    rw [hnvw]
    have hdiv : 2 * Real.cos (θ / 2) ^ 2 / (2 * Real.cos (θ / 2)) = Real.cos (θ / 2) := by
      field_simp [hcos_pos.ne']
    rw [hdiv, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos]), hmkv]

/-- For any finite family `p : J → ℙ 𝕜 E`, `Metric.minPairwiseDist p ≤ π / 2` in the projective
angular metric. -/
theorem minPairwiseDist_le_pi_div_two {J : Type*} [Fintype J] (p : J → ℙ 𝕜 E) :
    Metric.minPairwiseDist p ≤ Real.pi / 2 := by
  by_cases hJ : 1 < Fintype.card J
  · obtain ⟨i, j, -, heq⟩ := Metric.exists_ne_dist_eq_minPairwiseDist hJ p
    rw [← heq, dist_eq_angleDist]
    exact angleDist_le_pi_div_two (p i) (p j)
  · rw [Metric.minPairwiseDist_eq_zero_of_card_le_one (not_lt.mp hJ)]
    positivity

/-- Half-angle cosine identity for `Metric.minPairwiseDist p` on `ℙ 𝕜 E` equipped with the
projective angular metric. -/
theorem cos_half_minPairwiseDist {J : Type*} [Fintype J] (p : J → ℙ 𝕜 E) :
    Real.cos (Metric.minPairwiseDist p / 2) =
      Real.sqrt ((1 + Real.cos (Metric.minPairwiseDist p)) / 2) := by
  set δ : ℝ := Metric.minPairwiseDist p
  have hδ0 : 0 ≤ δ := Metric.minPairwiseDist_nonneg p
  have hδ_pi2 : δ ≤ Real.pi / 2 := minPairwiseDist_le_pi_div_two p
  have hcos_nonneg : 0 ≤ Real.cos (δ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsq : (1 + Real.cos δ) / 2 = Real.cos (δ / 2) ^ 2 := by
    have h2 : δ = 2 * (δ / 2) := by ring
    nth_rw 1 [h2]
    rw [Real.cos_two_mul]
    ring
  rw [hsq, Real.sqrt_sq hcos_nonneg]

/-- Lower-bound characterization of `Metric.minPairwiseDist` for a family of unit vectors
`x : J → E` (`‖x j‖ = 1`, `1 < Fintype.card J`). -/
theorem le_minPairwiseDist_mk_iff {J : Type*} [Fintype J] (hJ : 1 < Fintype.card J)
    {x : J → E} (hx : ∀ j, x j ≠ 0) (hx1 : ∀ j, ‖x j‖ = 1) {r : ℝ} :
    r ≤ Metric.minPairwiseDist (fun j ↦ mk 𝕜 (x j) (hx j)) ↔
      ∀ i j : J, i ≠ j → r ≤ Real.arccos ‖⟪x i, x j⟫_𝕜‖ := by
  rw [Metric.le_minPairwiseDist_iff hJ]
  refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  rw [dist_eq_angleDist, angleDist_mk_of_norm_eq_one (hx i) (hx j) (hx1 i) (hx1 j)]

/-- Coherence identity for unit vectors: when `1 < Fintype.card J` and `∀ j, ‖x j‖ = 1`,
`Real.cos (Metric.minPairwiseDist (fun j ↦ mk 𝕜 (x j) (hx j)))` is the greatest pairwise
inner-product modulus `‖⟪x i, x j⟫_𝕜‖` (`i ≠ j`). -/
theorem isGreatest_norm_inner_cos_minPairwiseDist_mk {J : Type*} [Fintype J]
    (hJ : 1 < Fintype.card J) {x : J → E} (hx : ∀ j, x j ≠ 0) (hx1 : ∀ j, ‖x j‖ = 1) :
    IsGreatest {t : ℝ | ∃ i j : J, i ≠ j ∧ t = ‖⟪x i, x j⟫_𝕜‖}
      (Real.cos (Metric.minPairwiseDist (fun j ↦ mk 𝕜 (x j) (hx j)))) := by
  set p : J → ℙ 𝕜 E := fun j ↦ mk 𝕜 (x j) (hx j)
  refine ⟨?_, ?_⟩
  · obtain ⟨i, j, hij, heq⟩ := Metric.exists_ne_dist_eq_minPairwiseDist hJ p
    refine ⟨i, j, hij, ?_⟩
    rw [← heq, dist_eq_angleDist, cos_angleDist_mk_of_norm_eq_one (hx i) (hx j) (hx1 i) (hx1 j)]
  · rintro _ ⟨i, j, hij, rfl⟩
    have hle : Metric.minPairwiseDist p ≤ (p i).angleDist (p j) :=
      Metric.minPairwiseDist_le_dist p hij
    have hδ_mem : Metric.minPairwiseDist p ∈ Set.Icc 0 Real.pi :=
      ⟨Metric.minPairwiseDist_nonneg p,
        (minPairwiseDist_le_pi_div_two p).trans (by linarith [Real.pi_pos])⟩
    have hθ_mem : (p i).angleDist (p j) ∈ Set.Icc 0 Real.pi :=
      ⟨angleDist_nonneg _ _, (angleDist_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
    have hcos_le : Real.cos ((p i).angleDist (p j)) ≤ Real.cos (Metric.minPairwiseDist p) :=
      Real.antitoneOn_cos hδ_mem hθ_mem hle
    rwa [cos_angleDist_mk_of_norm_eq_one (hx i) (hx j) (hx1 i) (hx1 j)] at hcos_le

/-- A family of unit vectors `x : J → E` defines pairwise distinct projective points if and only if
`‖⟪x i, x j⟫_𝕜‖ < 1` for all `i ≠ j`. -/
theorem injective_mk_iff_norm_inner_lt_one {J : Type*} {x : J → E} (hx : ∀ j, x j ≠ 0)
    (hx1 : ∀ j, ‖x j‖ = 1) :
    Function.Injective (fun j ↦ mk 𝕜 (x j) (hx j)) ↔
      ∀ i j : J, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ < 1 := by
  constructor
  · intro hinj i j hij
    have hne : (mk 𝕜 (x i) (hx i)).angleDist (mk 𝕜 (x j) (hx j)) ≠ 0 :=
      (angleDist_eq_zero_iff _ _).not.mpr (hinj.ne hij)
    rw [angleDist_mk_of_norm_eq_one (hx i) (hx j) (hx1 i) (hx1 j), Ne,
      Real.arccos_eq_zero, not_le] at hne
    exact hne
  · intro hlt i j heq
    by_contra hij
    have h0 : (mk 𝕜 (x i) (hx i)).angleDist (mk 𝕜 (x j) (hx j)) = 0 :=
      (angleDist_eq_zero_iff _ _).mpr heq
    rw [angleDist_mk_of_norm_eq_one (hx i) (hx j) (hx1 i) (hx1 j), Real.arccos_eq_zero] at h0
    linarith [hlt i j hij]

/-- Open-ball packing radius characterization for unit-vector projective families: when
`1 < Fintype.card J`, `p j = [x j]` is an open-ball `ε`-packing in `ℙ 𝕜 E` if and only if
`ε ≤ Metric.minPairwiseDist p / 2`. -/
theorem isBallPacking_mk_iff_le_half_minPairwiseDist {J : Type*} [Fintype J]
    (hJ : 1 < Fintype.card J) {x : J → E} (hx : ∀ j, x j ≠ 0) (ε : ℝ) :
    Metric.IsBallPacking (fun j ↦ mk 𝕜 (x j) (hx j)) ε ↔
      ε ≤ Metric.minPairwiseDist (fun j ↦ mk 𝕜 (x j) (hx j)) / 2 :=
  Metric.isBallPacking_iff_le_half_minPairwiseDist hasMidpointProperty hJ _ ε

/-- Maximal open-ball packing radius theorem on `ℙ 𝕜 E` in the projective angular metric: for any
injective family `p : J → ℙ 𝕜 E` with `1 < Fintype.card J`, `Metric.minPairwiseDist p / 2` is the
greatest positive open-ball packing radius of `p`. -/
theorem isGreatest_isBallPacking_half_minPairwiseDist {J : Type*} [Fintype J]
    (hJ : 1 < Fintype.card J) {p : J → ℙ 𝕜 E} (hp : Function.Injective p) :
    IsGreatest {ε : ℝ | 0 < ε ∧ Metric.IsBallPacking p ε} (Metric.minPairwiseDist p / 2) :=
  Metric.isGreatest_isBallPacking_half_minPairwiseDist hasMidpointProperty hJ hp

/-- Maximal open-ball packing radius theorem for unit vectors `x : J → E` (`‖x j‖ = 1`,
`1 < Fintype.card J`) satisfying `∀ i ≠ j, ‖⟪x i, x j⟫_𝕜‖ < 1`: half the minimum pairwise
angular distance `Metric.minPairwiseDist p / 2` is the greatest positive open-ball packing radius
of `p j = [x j]`. -/
theorem isGreatest_isBallPacking_mk_half_minPairwiseDist {J : Type*} [Fintype J]
    (hJ : 1 < Fintype.card J) {x : J → E} (hx : ∀ j, x j ≠ 0) (hx1 : ∀ j, ‖x j‖ = 1)
    (hcoh : ∀ i j : J, i ≠ j → ‖⟪x i, x j⟫_𝕜‖ < 1) :
    IsGreatest {ε : ℝ | 0 < ε ∧ Metric.IsBallPacking (fun j ↦ mk 𝕜 (x j) (hx j)) ε}
      (Metric.minPairwiseDist (fun j ↦ mk 𝕜 (x j) (hx j)) / 2) :=
  isGreatest_isBallPacking_half_minPairwiseDist hJ
    ((injective_mk_iff_norm_inner_lt_one hx hx1).mpr hcoh)

end Angular

end AngularBasic

/-! ### Concrete `[Nontrivial]` witnesses on `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` -/

section Witnesses

private lemma euclidean_fin_two_single_norm (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

/-- Concrete angular distance witness on `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`: the orthogonal basis
lines `[e₀]` and `[e₁]` lie at angular distance `π / 2`. -/
theorem angleDist_euclidean_basis_zero_one :
    (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).angleDist
      (mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)) = Real.pi / 2 := by
  rw [angleDist_mk_of_norm_eq_one (by simp) (by simp)
    (euclidean_fin_two_single_norm 0) (euclidean_fin_two_single_norm 1)]
  simp [EuclideanSpace.inner_single_right]

/-- `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` is nontrivial, witnessed by the orthogonal basis lines `[e₀]`
and `[e₁]`. -/
local instance instNontrivialRealEuclideanFinTwo : Nontrivial (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨⟨mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp),
    mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp), fun h ↦ ?_⟩⟩
  have hd : (mk ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (by simp)).angleDist
      (mk ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (by simp)) = 0 :=
    (angleDist_eq_zero_iff _ _).mpr h
  rw [angleDist_euclidean_basis_zero_one] at hd
  linarith [Real.pi_pos]

/-- Concrete midpoint witness on `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`: the bisector line `[e₀ + e₁]`
lies at angular distance `π / 4` from both `[e₀]` and `[e₁]`. -/
theorem angleDist_euclidean_basis_midpoint :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hm : e₀ + e₁ ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
      simp [e₀, e₁] at h0
    (mk ℝ e₀ (by simp [e₀])).angleDist (mk ℝ (e₀ + e₁) hm) = Real.pi / 4 ∧
      (mk ℝ e₁ (by simp [e₁])).angleDist (mk ℝ (e₀ + e₁) hm) = Real.pi / 4 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hm : e₀ + e₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e₀, e₁] at h0
  have hnorm_m : ‖e₀ + e₁‖ = Real.sqrt 2 := by
    rw [PiLp.norm_eq_of_L2]
    simp [e₀, e₁, Fin.sum_univ_two]
    norm_num
  have harccos : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
    refine Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [Real.cos_pi_div_four, div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [angleDist_mk (by simp) hm, euclidean_fin_two_single_norm 0, one_mul, hnorm_m]
    have hinner : ⟪e₀, e₀ + e₁⟫_ℝ = 1 := by
      simp [e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left]
    rw [hinner, Real.norm_eq_abs, abs_one, harccos]
  · rw [angleDist_mk (by simp) hm, euclidean_fin_two_single_norm 1, one_mul, hnorm_m]
    have hinner : ⟪e₁, e₀ + e₁⟫_ℝ = 1 := by
      simp [e₀, e₁, inner_add_right, EuclideanSpace.inner_single_left]
    rw [hinner, Real.norm_eq_abs, abs_one, harccos]

/-- The three unit vectors of the planar Mercedes-Benz equiangular frame in
`EuclideanSpace ℝ (Fin 2)`: `(1, 0)`, `(-1/2, √3/2)`, and `(-1/2, -√3/2)`. -/
noncomputable def mercedesVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -(Real.sqrt 3 / 2)]

/-- Every vector `mercedesVec j` has Euclidean norm `1`. -/
@[simp]
theorem norm_mercedesVec (j : Fin 3) : ‖mercedesVec j‖ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;>
  · rw [PiLp.norm_eq_of_L2]
    simp only [mercedesVec, Fin.isValue, Fin.sum_univ_two, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rw [show _ + _ = (1 : ℝ) by nlinarith [hsq3], Real.sqrt_one]

/-- Every vector `mercedesVec j` is nonzero. -/
theorem mercedesVec_ne_zero (j : Fin 3) : mercedesVec j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_mercedesVec]; exact one_ne_zero)

/-- The three equiangular lines in `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` spanned by `mercedesVec`. -/
noncomputable def mercedesLine (j : Fin 3) : ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mk ℝ (mercedesVec j) (mercedesVec_ne_zero j)

private lemma inner_mercedesVec_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ⟪mercedesVec i, mercedesVec j⟫_ℝ = -1 / 2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (rw [PiLp.inner_apply]; simp only [mercedesVec, Fin.isValue, Fin.sum_univ_two,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial]; nlinarith [hsq3])

/-- Every pair of distinct Mercedes-Benz lines in `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` lies at
angular distance `π / 3`. -/
theorem angleDist_mercedesLine_of_ne {i j : Fin 3} (hij : i ≠ j) :
    (mercedesLine i).angleDist (mercedesLine j) = Real.pi / 3 := by
  rw [mercedesLine, mercedesLine,
    angleDist_mk_of_norm_eq_one _ _ (norm_mercedesVec i) (norm_mercedesVec j),
    inner_mercedesVec_of_ne hij, Real.norm_eq_abs]
  have habs : |(-1 / 2 : ℝ)| = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]; norm_num
  rw [habs, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

namespace Angular

/-- The minimum pairwise angular distance of the `3`-line Mercedes-Benz configuration in
`ℙ ℝ (EuclideanSpace ℝ (Fin 2))` equals `π / 3`. -/
theorem minPairwiseDist_mercedesLine : Metric.minPairwiseDist mercedesLine = Real.pi / 3 := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  refine le_antisymm ?_ ?_
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hle := Metric.minPairwiseDist_le_dist mercedesLine h01
    rwa [dist_eq_angleDist, angleDist_mercedesLine_of_ne h01] at hle
  · rw [Metric.le_minPairwiseDist_iff hcard]
    intro i j hij
    rw [dist_eq_angleDist, angleDist_mercedesLine_of_ne hij]

/-- Concrete `3`-line equiangular packing witness on `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`: `π / 6` is
the greatest positive open-ball packing radius of `mercedesLine`. -/
theorem isGreatest_isBallPacking_mercedesLine :
    IsGreatest {ε : ℝ | 0 < ε ∧ Metric.IsBallPacking mercedesLine ε} (Real.pi / 6) := by
  have hcard : 1 < Fintype.card (Fin 3) := by decide
  have hcoh : ∀ i j : Fin 3, i ≠ j → ‖⟪mercedesVec i, mercedesVec j⟫_ℝ‖ < 1 := by
    intro i j hij
    rw [inner_mercedesVec_of_ne hij, Real.norm_eq_abs]
    norm_num
  have hgreat := isGreatest_isBallPacking_mk_half_minPairwiseDist hcard
    mercedesVec_ne_zero norm_mercedesVec hcoh
  change IsGreatest {ε : ℝ | 0 < ε ∧ Metric.IsBallPacking mercedesLine ε}
    (Metric.minPairwiseDist mercedesLine / 2) at hgreat
  rwa [minPairwiseDist_mercedesLine, show Real.pi / 3 / 2 = Real.pi / 6 by ring] at hgreat

end Angular

end Witnesses

end Projectivization
