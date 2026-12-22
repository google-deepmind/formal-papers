module

public import PaperLib.Geometry.Euclidean.CevianSimplex.Volume
public import PaperLib.Geometry.Euclidean.SegmentRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Simplex Barycentric Frames, Non-Interior Cevians, and Segment-Ratio Bridges

This module develops origin-free and vertex-based barycentric frame expansions for arbitrary
`n`-simplices (`Affine.Simplex`), extends the `PaperLib.Affine.Simplex.cevianPoint` API from
open simplex interiors to arbitrary points `M ∈ affineSpan ℝ (Set.range s.points)` satisfying
`barycentricCoord s M i ≠ 1`, bridges simplex barycentric coordinates and cevian points to the
directed segment ratios `EuclideanGeometry.segmentIntegralRatio` and
`EuclideanGeometry.segmentFractionalRatio`, and proves the dimension-free reciprocal cevian ratio
identities.

## Main declarations

* `Affine.Simplex.eq_zero_of_sum_smul_vsub_eq_zero`,
  `Affine.Simplex.vsub_eq_sum_barycentricCoord_smul`,
  `Affine.Simplex.barycentricCoord_eq_iff_sum_smul_vsub`,
  `Affine.Simplex.mem_affineSpan_iff_exists_sum_smul_vsub`,
  `Affine.Simplex.existsUnique_sum_smul_vsub_of_mem_affineSpan`,
  `Affine.Simplex.vsub_eq_sum_sub_barycentricCoord_smul`,
  `Affine.Simplex.vsub_vertex_eq_sum_erase_barycentricCoord`,
  `Affine.Simplex.mem_affineSpan_of_vsub_vertex_eq_sum_erase`,
  `Affine.Simplex.barycentricCoord_eq_of_vsub_vertex_eq_sum_erase`,
  `Affine.Simplex.mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero`,
  `Affine.Simplex.barycentricCoord_eq_iff_affineCombination`: origin-free and vertex-based
  simplex frame characterizations.
* `Affine.Simplex.ne_point_of_barycentricCoord_ne_one`,
  `Affine.Simplex.sum_cevianWeights_eq_one_of_ne`,
  `Affine.Simplex.barycentricCoord_cevianPoint_of_ne`,
  `Affine.Simplex.cevianPoint_mem_affineSpan_of_ne`,
  `Affine.Simplex.cevianPoint_mem_affineSpan_faceOpposite_of_ne`,
  `Affine.Simplex.lineMap_cevianPoint_self_of_ne`,
  `Affine.Simplex.cevianPoint_eq_lineMap_of_ne`,
  `Affine.Simplex.cevianPoint_ne_point_of_ne`,
  `Affine.Simplex.mem_line_point_cevianPoint_of_ne`,
  `Affine.Simplex.cevianPoint_mem_line_point_of_ne`,
  `Affine.Simplex.collinear_point_self_cevianPoint_of_ne`,
  `Affine.Simplex.cevianPoint_unique_of_ne`,
  `Affine.Simplex.cevianPoint_unique_collinear_of_ne`: general non-interior cevian point API.
* `Affine.Simplex.barycentricCoord_line_zero`,
  `Affine.Simplex.barycentricCoord_line_one`,
  `Affine.Simplex.barycentricCoord_line_zero_of_ne`,
  `Affine.Simplex.barycentricCoord_line_one_of_ne`,
  `Affine.Simplex.segmentIntegralRatio_cevianPoint_point_of_ne`,
  `Affine.Simplex.segmentIntegralRatio_point_cevianPoint_of_ne`,
  `Affine.Simplex.segmentFractionalRatio_cevianPoint_point_of_ne`,
  `Affine.Simplex.segmentFractionalRatio_point_cevianPoint_of_ne`,
  `Affine.Simplex.sum_segmentIntegralRatio_cevianPoint_point_eq_one`,
  `Affine.Simplex.sum_segmentIntegralRatio_point_cevianPoint_eq`,
  `Affine.Simplex.sum_inv_one_add_segmentFractionalRatio_eq_one`: bridges to directed segment
  ratios and universal `n`-simplex reciprocal cevian identities.
* `Affine.Simplex.simplexBarycentric_witness_exterior`: concrete 3D exterior-point witness.

## References

* Mathew Miltonhardy, *The One-Seventh Area Triangle in the Complex Plane: Proving the
  Proportionality Using Features of the Complex Number System*, arXiv:2510.15918 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Affine.Simplex

open PaperLib.Affine.Simplex

section SimplexFrame

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- Uniqueness of zero-sum affine combinations relative to an arbitrary origin `O`: if
`∑ i, c i = 0` and `∑ i, c i • (s.points i -ᵥ O) = 0`, then `c i = 0` for every vertex `i`. -/
theorem eq_zero_of_sum_smul_vsub_eq_zero {n : ℕ} (s : Simplex ℝ P n)
    {c : Fin (n + 1) → ℝ} (hc : ∑ i, c i = 0) {O : P}
    (hv : ∑ i, c i • (s.points i -ᵥ O) = 0) :
    ∀ i, c i = 0 := by
  let w : Fin (n + 1) → ℝ := fun i ↦ c i + if i = 0 then 1 else 0
  have hw : ∑ i, w i = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc,
      zero_add]
  have hcomb : Finset.univ.affineCombination ℝ s.points w = s.points 0 := by
    apply eq_of_vsub_eq_zero
    have hv1 : Finset.univ.affineCombination ℝ s.points w -ᵥ O = s.points 0 -ᵥ O := by
      rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w s.points
        hw O, vadd_vsub, Finset.weightedVSubOfPoint_apply]
      have hsplit : ∑ i : Fin (n + 1), w i • (s.points i -ᵥ O) =
          (∑ i, c i • (s.points i -ᵥ O)) +
            ∑ i : Fin (n + 1), (if i = 0 then (1 : ℝ) else 0) • (s.points i -ᵥ O) := by
        simp only [w, add_smul, Finset.sum_add_distrib]
      rw [hsplit, hv, zero_add]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← vsub_sub_vsub_cancel_right (Finset.univ.affineCombination ℝ s.points w) (s.points 0) O,
      hv1, sub_self]
  have hbw := congrArg (barycentricCoord s) hcomb
  rw [barycentricCoord_affineCombination s hw, barycentricCoord_points s 0] at hbw
  intro i
  have hi := congrFun hbw i
  by_cases h0 : i = 0
  · subst h0
    simpa [w] using hi
  · simpa [w, h0] using hi

/-- Origin-free barycentric expansion of `p -ᵥ O` for any point `p` in the affine span of
`s`. -/
theorem vsub_eq_sum_barycentricCoord_smul {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) (O : P) :
    p -ᵥ O = ∑ i, barycentricCoord s p i • (s.points i -ᵥ O) := by
  nth_rw 1 [← affineCombination_barycentricCoord s hp]
  rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ s.points
    (sum_barycentricCoord_eq_one s hp) O, vadd_vsub, Finset.weightedVSubOfPoint_apply]

/-- Characterization of `barycentricCoord s p = w` via origin-free expansion relative to `O`. -/
theorem barycentricCoord_eq_iff_sum_smul_vsub {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) {w : Fin (n + 1) → ℝ}
    (hw : ∑ i, w i = 1) (O : P) :
    barycentricCoord s p = w ↔ p -ᵥ O = ∑ i, w i • (s.points i -ᵥ O) := by
  constructor
  · rintro rfl
    exact s.vsub_eq_sum_barycentricCoord_smul hp O
  · intro hv
    let c : Fin (n + 1) → ℝ := fun i ↦ barycentricCoord s p i - w i
    have hc : ∑ i, c i = 0 := by
      simp only [c, Finset.sum_sub_distrib, sum_barycentricCoord_eq_one s hp, hw, sub_self]
    have hvc : ∑ i, c i • (s.points i -ᵥ O) = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib,
        ← s.vsub_eq_sum_barycentricCoord_smul hp O, ← hv, sub_self]
    funext i
    exact sub_eq_zero.mp (s.eq_zero_of_sum_smul_vsub_eq_zero hc hvc i)

/-- Membership in `affineSpan ℝ (Set.range s.points)` expressed via origin-free weights summing
to `1`. -/
theorem mem_affineSpan_iff_exists_sum_smul_vsub {n : ℕ} (s : Simplex ℝ P n) (p O : P) :
    p ∈ affineSpan ℝ (Set.range s.points) ↔
      ∃ w : Fin (n + 1) → ℝ, ∑ i, w i = 1 ∧ p -ᵥ O = ∑ i, w i • (s.points i -ᵥ O) := by
  constructor
  · intro hp
    exact ⟨barycentricCoord s p, sum_barycentricCoord_eq_one s hp,
      s.vsub_eq_sum_barycentricCoord_smul hp O⟩
  · rintro ⟨w, hw, hv⟩
    have hcomb : p = Finset.univ.affineCombination ℝ s.points w := by
      apply eq_of_vsub_eq_zero
      have hsub : p -ᵥ O = Finset.univ.affineCombination ℝ s.points w -ᵥ O := by
        rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one w s.points
          hw O, vadd_vsub, Finset.weightedVSubOfPoint_apply]
        exact hv
      rw [← vsub_sub_vsub_cancel_right p (Finset.univ.affineCombination ℝ s.points w) O, hsub,
        sub_self]
    rw [hcomb]
    exact affineCombination_mem_affineSpan hw s.points

/-- Unique origin-free expansion for any point in the affine span of `s`. -/
theorem existsUnique_sum_smul_vsub_of_mem_affineSpan {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) (O : P) :
    ∃! w : Fin (n + 1) → ℝ, ∑ i, w i = 1 ∧ p -ᵥ O = ∑ i, w i • (s.points i -ᵥ O) := by
  refine ⟨barycentricCoord s p,
    ⟨sum_barycentricCoord_eq_one s hp, s.vsub_eq_sum_barycentricCoord_smul hp O⟩, ?_⟩
  rintro w ⟨hw, hv⟩
  exact ((s.barycentricCoord_eq_iff_sum_smul_vsub hp hw O).mpr hv).symm

/-- Difference vector `p -ᵥ q` between two points in the affine span of `s` expanded in an
arbitrary origin frame `O`. -/
theorem vsub_eq_sum_sub_barycentricCoord_smul {n : ℕ} (s : Simplex ℝ P n) {p q : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points))
    (hq : q ∈ affineSpan ℝ (Set.range s.points)) (O : P) :
    p -ᵥ q = ∑ i, (barycentricCoord s p i - barycentricCoord s q i) • (s.points i -ᵥ O) := by
  rw [← vsub_sub_vsub_cancel_right p q O, s.vsub_eq_sum_barycentricCoord_smul hp O,
    s.vsub_eq_sum_barycentricCoord_smul hq O, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_smul]

/-- Vertex-based expansion of `p -ᵥ s.points i₀` in terms of `s.points j -ᵥ s.points i₀` for
`j ≠ i₀`. -/
theorem vsub_vertex_eq_sum_erase_barycentricCoord {n : ℕ} (s : Simplex ℝ P n) {p : P}
    (hp : p ∈ affineSpan ℝ (Set.range s.points)) (i₀ : Fin (n + 1)) :
    p -ᵥ s.points i₀ =
      ∑ j ∈ Finset.univ.erase i₀, barycentricCoord s p j • (s.points j -ᵥ s.points i₀) := by
  rw [s.vsub_eq_sum_barycentricCoord_smul hp (s.points i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), vsub_self, smul_zero, zero_add]

private def vertexEraseWeights {n : ℕ} (i₀ : Fin (n + 1)) (c : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun j ↦ if j = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, c k else c j

private lemma sum_vertexEraseWeights {n : ℕ} (i₀ : Fin (n + 1)) (c : Fin (n + 1) → ℝ) :
    ∑ j, vertexEraseWeights i₀ c j = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hcongr :
      ∑ j ∈ Finset.univ.erase i₀, vertexEraseWeights i₀ c j =
        ∑ j ∈ Finset.univ.erase i₀, c j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [vertexEraseWeights, Finset.ne_of_mem_erase hj]
  rw [hcongr]
  simp [vertexEraseWeights]

private lemma sum_vertexEraseWeights_smul {n : ℕ} (s : Simplex ℝ P n) (i₀ : Fin (n + 1))
    (c : Fin (n + 1) → ℝ) :
    ∑ j, vertexEraseWeights i₀ c j • (s.points j -ᵥ s.points i₀) =
      ∑ j ∈ Finset.univ.erase i₀, c j • (s.points j -ᵥ s.points i₀) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), vsub_self, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [vertexEraseWeights, Finset.ne_of_mem_erase hj]

/-- A point satisfying `p -ᵥ s.points i₀ = ∑ j ∈ univ.erase i₀, c j • (s.points j -ᵥ s.points i₀)`
lies in `affineSpan ℝ (Set.range s.points)`. -/
theorem mem_affineSpan_of_vsub_vertex_eq_sum_erase {n : ℕ} (s : Simplex ℝ P n) (i₀ : Fin (n + 1))
    {p : P} (c : Fin (n + 1) → ℝ)
    (hp : p -ᵥ s.points i₀ =
      ∑ j ∈ Finset.univ.erase i₀, c j • (s.points j -ᵥ s.points i₀)) :
    p ∈ affineSpan ℝ (Set.range s.points) := by
  refine (s.mem_affineSpan_iff_exists_sum_smul_vsub p (s.points i₀)).mpr
    ⟨vertexEraseWeights i₀ c, sum_vertexEraseWeights i₀ c, ?_⟩
  rw [hp, sum_vertexEraseWeights_smul]

/-- Recovering `barycentricCoord s p` from a vertex-based expansion at `s.points i₀`. -/
theorem barycentricCoord_eq_of_vsub_vertex_eq_sum_erase {n : ℕ} (s : Simplex ℝ P n)
    (i₀ : Fin (n + 1)) {p : P} (c : Fin (n + 1) → ℝ)
    (hp : p -ᵥ s.points i₀ =
      ∑ j ∈ Finset.univ.erase i₀, c j • (s.points j -ᵥ s.points i₀)) :
    barycentricCoord s p = fun j ↦
      if j = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, c k else c j := by
  have hp_span : p ∈ affineSpan ℝ (Set.range s.points) :=
    s.mem_affineSpan_of_vsub_vertex_eq_sum_erase i₀ c hp
  refine (s.barycentricCoord_eq_iff_sum_smul_vsub hp_span (sum_vertexEraseWeights i₀ c)
    (s.points i₀)).mpr ?_
  rw [hp, sum_vertexEraseWeights_smul]

/-- For a point `p` in the affine span of `s`, `p` lies in the affine span of the opposite face
`s.faceOpposite i` iff `barycentricCoord s p i = 0`. -/
theorem mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {p : P} (hp : p ∈ affineSpan ℝ (Set.range s.points)) (i : Fin (n + 1)) :
    p ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) ↔ barycentricCoord s p i = 0 := by
  nth_rw 1 [← affineCombination_barycentricCoord s hp]
  exact s.affineCombination_mem_affineSpan_faceOpposite_iff (sum_barycentricCoord_eq_one s hp)

/-- Equivalence between `p = Finset.univ.affineCombination ℝ s.points w` and
`p ∈ affineSpan ℝ (Set.range s.points) ∧ barycentricCoord s p = w` when `∑ i, w i = 1`. -/
theorem barycentricCoord_eq_iff_affineCombination {n : ℕ} (s : Simplex ℝ P n) (p : P)
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    p = Finset.univ.affineCombination ℝ s.points w ↔
      p ∈ affineSpan ℝ (Set.range s.points) ∧ barycentricCoord s p = w := by
  constructor
  · rintro rfl
    exact ⟨affineCombination_mem_affineSpan hw s.points, barycentricCoord_affineCombination s hw⟩
  · rintro ⟨hp, rfl⟩
    exact (affineCombination_barycentricCoord s hp).symm

end SimplexFrame

section GeneralCevian

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]

/-- Any point `M` with `barycentricCoord s M i ≠ 1` is distinct from vertex `s.points i`. -/
theorem ne_point_of_barycentricCoord_ne_one {n : ℕ} (s : Simplex ℝ P n) {M : P}
    {i : Fin (n + 1)} (hi : barycentricCoord s M i ≠ 1) :
    M ≠ s.points i := by
  rintro rfl
  rw [barycentricCoord_points s i, Pi.single_eq_same] at hi
  exact hi rfl

/-- Generalizing `sum_cevianWeights_eq_one` to any point `M ∈ affineSpan ℝ (Set.range s.points)`
with `barycentricCoord s M i ≠ 1`. -/
theorem sum_cevianWeights_eq_one_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    ∑ j : Fin (n + 1),
      (if j = i then (0 : ℝ) else barycentricCoord s M j / (1 - barycentricCoord s M i)) = 1 := by
  have hsum : ∑ j : Fin (n + 1), barycentricCoord s M j = 1 := sum_barycentricCoord_eq_one s hM
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hi.symm
  have herase :
      ∑ j ∈ Finset.univ.erase i, barycentricCoord s M j = 1 - barycentricCoord s M i := by
    have hadd := Finset.add_sum_erase Finset.univ (barycentricCoord s M) (Finset.mem_univ i)
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  have hcongr :
      ∑ j ∈ Finset.univ.erase i,
        (if j = i then (0 : ℝ) else barycentricCoord s M j / (1 - barycentricCoord s M i)) =
      ∑ j ∈ Finset.univ.erase i, barycentricCoord s M j / (1 - barycentricCoord s M i) :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hcongr, ← Finset.sum_div, herase, div_self hne]

/-- Barycentric coordinates of `cevianPoint s M i` for any `M ∈ affineSpan ℝ (Set.range s.points)`
with `barycentricCoord s M i ≠ 1`. -/
theorem barycentricCoord_cevianPoint_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    barycentricCoord s (cevianPoint s M i) =
      fun j ↦ if j = i then 0 else barycentricCoord s M j / (1 - barycentricCoord s M i) := by
  rw [cevianPoint_def s M i]
  exact barycentricCoord_affineCombination s (s.sum_cevianWeights_eq_one_of_ne hM hi)

/-- `cevianPoint s M i` lies in the affine span of `s` whenever `M` does and
`barycentricCoord s M i ≠ 1`. -/
theorem cevianPoint_mem_affineSpan_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    cevianPoint s M i ∈ affineSpan ℝ (Set.range s.points) := by
  rw [cevianPoint_def s M i]
  exact affineCombination_mem_affineSpan (s.sum_cevianWeights_eq_one_of_ne hM hi) s.points

/-- `cevianPoint s M i` lies in the affine span of the opposite face `s.faceOpposite i` whenever
`M ∈ affineSpan ℝ (Set.range s.points)` and `barycentricCoord s M i ≠ 1`. -/
theorem cevianPoint_mem_affineSpan_faceOpposite_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    cevianPoint s M i ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
  rw [cevianPoint_def s M i,
    s.affineCombination_mem_affineSpan_faceOpposite_iff (s.sum_cevianWeights_eq_one_of_ne hM hi)]
  simp

/-- `M` equals `AffineMap.lineMap (cevianPoint s M i) (s.points i) (barycentricCoord s M i)`
for any `M ∈ affineSpan ℝ (Set.range s.points)` with `barycentricCoord s M i ≠ 1`. -/
theorem lineMap_cevianPoint_self_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    AffineMap.lineMap (cevianPoint s M i) (s.points i) (barycentricCoord s M i) = M := by
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hi.symm
  rw [cevianPoint_def s M i,
    ← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
    Finset.lineMap_affineCombination]
  conv_rhs => rw [← affineCombination_barycentricCoord s hM]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp [AffineMap.lineMap_apply_module]
  · simp [AffineMap.lineMap_apply_module, hj, mul_div_cancel₀ _ hne]

/-- Expressing `cevianPoint s M i` as `AffineMap.lineMap M (s.points i) _`. -/
theorem cevianPoint_eq_lineMap_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    cevianPoint s M i =
      AffineMap.lineMap M (s.points i)
        (-(barycentricCoord s M i / (1 - barycentricCoord s M i))) := by
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hi.symm
  have hline :
      AffineMap.lineMap M (s.points i)
        (-(barycentricCoord s M i / (1 - barycentricCoord s M i))) =
        Finset.univ.affineCombination ℝ s.points
          (AffineMap.lineMap (barycentricCoord s M) (Pi.single i (1 : ℝ))
            (-(barycentricCoord s M i / (1 - barycentricCoord s M i)))) := by
    nth_rw 1 [← affineCombination_barycentricCoord s hM]
    rw [← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
      Finset.lineMap_affineCombination]
  rw [cevianPoint_def s M i, hline]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceIte, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one]
    field_simp [hne]
    ring
  · simp only [hj, ↓reduceIte, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero, add_zero]
    field_simp [hne]
    ring

/-- The `i`-th cevian point `cevianPoint s M i` is distinct from `s.points i`. -/
theorem cevianPoint_ne_point_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    cevianPoint s M i ≠ s.points i := by
  intro h
  have hmem := s.cevianPoint_mem_affineSpan_faceOpposite_of_ne hM hi
  rw [h, s.mem_affineSpan_faceOpposite_iff_barycentricCoord_eq_zero
    (subset_affineSpan ℝ _ ⟨i, rfl⟩) i, barycentricCoord_points s i, Pi.single_eq_same] at hmem
  exact one_ne_zero hmem

/-- `M` lies on the cevian line `line[ℝ, s.points i, cevianPoint s M i]`. -/
theorem mem_line_point_cevianPoint_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    M ∈ line[ℝ, s.points i, cevianPoint s M i] := by
  have hmem :
      AffineMap.lineMap (cevianPoint s M i) (s.points i) (barycentricCoord s M i) ∈
        line[ℝ, s.points i, cevianPoint s M i] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact AffineMap.lineMap_mem_affineSpan_pair (barycentricCoord s M i)
      (cevianPoint s M i) (s.points i)
  rwa [s.lineMap_cevianPoint_self_of_ne hM hi] at hmem

/-- `cevianPoint s M i` lies on the line `line[ℝ, s.points i, M]`. -/
theorem cevianPoint_mem_line_point_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    cevianPoint s M i ∈ line[ℝ, s.points i, M] := by
  rw [s.cevianPoint_eq_lineMap_of_ne hM hi, AffineSubspace.affineSpan_pair_comm]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- `s.points i`, `M`, and `cevianPoint s M i` are collinear. -/
theorem collinear_point_self_cevianPoint_of_ne {n : ℕ} (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    Collinear ℝ ({s.points i, M, cevianPoint s M i} : Set P) := by
  have hmem : cevianPoint s M i ∈ line[ℝ, M, s.points i] := by
    rw [s.cevianPoint_eq_lineMap_of_ne hM hi]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  exact (collinear_insert_of_mem_affineSpan_pair hmem).subset (by grind)

/-- Line-intersection characterization of `cevianPoint s M i`: any point `N` lying both on the
opposite face span and on `line[ℝ, s.points i, M]` equals `cevianPoint s M i`. -/
theorem cevianPoint_unique_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) {N : P}
    (hN_face : N ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hN_line : N ∈ line[ℝ, s.points i, M]) :
    N = cevianPoint s M i := by
  have hne : 1 - barycentricCoord s M i ≠ 0 := sub_ne_zero.mpr hi.symm
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hN_line
  set w : Fin (n + 1) → ℝ :=
    AffineMap.lineMap (Pi.single i (1 : ℝ)) (barycentricCoord s M) t
  have hline_comb :
      AffineMap.lineMap (s.points i) M t = Finset.univ.affineCombination ℝ s.points w := by
    nth_rw 1 [← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ i),
      ← affineCombination_barycentricCoord s hM, Finset.lineMap_affineCombination]
  have hw_sum : ∑ j : Fin (n + 1), w j = 1 := by
    simp only [w, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single' i (1 : ℝ) Finset.univ,
      Finset.mem_univ, ↓reduceIte, sum_barycentricCoord_eq_one s hM]
    ring
  rw [hline_comb, s.affineCombination_mem_affineSpan_faceOpposite_iff hw_sum] at hN_face
  have ht : t = 1 / (1 - barycentricCoord s M i) := by
    have hwi : (1 - t) * 1 + t * barycentricCoord s M i = 0 := by
      simpa [w, AffineMap.lineMap_apply_module] using hN_face
    have hmul : t * (1 - barycentricCoord s M i) = 1 := by linarith
    exact eq_div_of_mul_eq hne hmul
  rw [hline_comb, cevianPoint_def s M i]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simpa [ite_eq_left rfl] using hN_face
  · simp only [w, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero, zero_add, ht, ite_eq_right hj]
    ring

/-- Collinearity form of `cevianPoint_unique_of_ne`. -/
theorem cevianPoint_unique_collinear_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n) {M : P}
    (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) {N : P}
    (hN_face : N ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points))
    (hN_col : Collinear ℝ ({s.points i, M, N} : Set P)) :
    N = cevianPoint s M i := by
  have hne_pt : s.points i ≠ M := (s.ne_point_of_barycentricCoord_ne_one hi).symm
  have hN_line : N ∈ line[ℝ, s.points i, M] :=
    hN_col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne_pt
  exact s.cevianPoint_unique_of_ne hM hi hN_face hN_line

end GeneralCevian

section EuclideanBridge

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [AddTorsor V P]

private lemma lineMap_eq_affineCombination_two (s : Simplex ℝ P 1) (t : ℝ) :
    AffineMap.lineMap (s.points 0) (s.points 1) t =
      Finset.univ.affineCombination ℝ s.points ![1 - t, t] := by
  have hw : ∑ i : Fin 2, ![1 - t, t] i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  apply eq_of_vsub_eq_zero
  have h1 : AffineMap.lineMap (s.points 0) (s.points 1) t -ᵥ s.points 0 =
      t • (s.points 1 -ᵥ s.points 0) := AffineMap.lineMap_vsub_left _ _ _
  have h2 : Finset.univ.affineCombination ℝ s.points ![1 - t, t] -ᵥ s.points 0 =
      t • (s.points 1 -ᵥ s.points 0) := by
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one ![1 - t, t]
      s.points hw (s.points 0), vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two]
    simp
  rw [← vsub_sub_vsub_cancel_right (AffineMap.lineMap (s.points 0) (s.points 1) t)
    (Finset.univ.affineCombination ℝ s.points ![1 - t, t]) (s.points 0), h1, h2, sub_self]

private lemma barycentricCoord_line_eq (s : Simplex ℝ P 1) {p : P}
    (hp : p ∈ line[ℝ, s.points 0, s.points 1]) :
    barycentricCoord s p =
      ![1 - EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p,
        EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p] := by
  have hw : ∑ i : Fin 2,
      ![1 - EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p,
        EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p] i = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  nth_rw 1 [EuclideanGeometry.eq_lineMap_segmentIntegralRatio hp,
    lineMap_eq_affineCombination_two s _, barycentricCoord_affineCombination s hw]

/-- On a 1-simplex `s`, `barycentricCoord s p 0` equals
`1 - segmentIntegralRatio (s.points 0) (s.points 1) p` for `p ∈ line[ℝ, s.points 0, s.points 1]`.
-/
theorem barycentricCoord_line_zero (s : Simplex ℝ P 1) {p : P}
    (hp : p ∈ line[ℝ, s.points 0, s.points 1]) :
    barycentricCoord s p 0 =
      1 - EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p := by
  rw [barycentricCoord_line_eq s hp]
  rfl

/-- On a 1-simplex `s`, `barycentricCoord s p 1 = segmentIntegralRatio (s.points 0) (s.points 1) p`
for every `p ∈ line[ℝ, s.points 0, s.points 1]`. -/
theorem barycentricCoord_line_one (s : Simplex ℝ P 1) {p : P}
    (hp : p ∈ line[ℝ, s.points 0, s.points 1]) :
    barycentricCoord s p 1 =
      EuclideanGeometry.segmentIntegralRatio (s.points 0) (s.points 1) p := by
  rw [barycentricCoord_line_eq s hp]
  rfl

/-- On a 1-simplex `s` with `p ≠ s.points 1`,
`barycentricCoord s p 0 = (1 + segmentFractionalRatio (s.points 0) (s.points 1) p)⁻¹`. -/
theorem barycentricCoord_line_zero_of_ne (s : Simplex ℝ P 1) {p : P}
    (hp : p ∈ line[ℝ, s.points 0, s.points 1]) (hp1 : p ≠ s.points 1) :
    barycentricCoord s p 0 =
      (1 + EuclideanGeometry.segmentFractionalRatio (s.points 0) (s.points 1) p)⁻¹ := by
  have h1 : 1 + EuclideanGeometry.segmentFractionalRatio (s.points 0) (s.points 1) p ≠ 0 :=
    EuclideanGeometry.one_add_segmentFractionalRatio_ne_zero hp hp1
  rw [s.barycentricCoord_line_zero hp,
    EuclideanGeometry.segmentIntegralRatio_eq_segmentFractionalRatio_div hp hp1]
  field_simp [h1]
  ring

/-- On a 1-simplex `s` with `p ≠ s.points 1`, `barycentricCoord s p 1 = λ / (1 + λ)` where
`λ = segmentFractionalRatio (s.points 0) (s.points 1) p`. -/
theorem barycentricCoord_line_one_of_ne (s : Simplex ℝ P 1) {p : P}
    (hp : p ∈ line[ℝ, s.points 0, s.points 1]) (hp1 : p ≠ s.points 1) :
    barycentricCoord s p 1 =
      EuclideanGeometry.segmentFractionalRatio (s.points 0) (s.points 1) p /
        (1 + EuclideanGeometry.segmentFractionalRatio (s.points 0) (s.points 1) p) := by
  rw [s.barycentricCoord_line_one hp,
    EuclideanGeometry.segmentIntegralRatio_eq_segmentFractionalRatio_div hp hp1]

/-- Integral ratio along the cevian segment from `cevianPoint s M i` to vertex `s.points i`
equals `barycentricCoord s M i`. -/
theorem segmentIntegralRatio_cevianPoint_point_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    EuclideanGeometry.segmentIntegralRatio (cevianPoint s M i) (s.points i) M =
      barycentricCoord s M i := by
  calc
    EuclideanGeometry.segmentIntegralRatio (cevianPoint s M i) (s.points i) M
        = EuclideanGeometry.segmentIntegralRatio (cevianPoint s M i) (s.points i)
            (AffineMap.lineMap (cevianPoint s M i) (s.points i) (barycentricCoord s M i)) := by
          rw [s.lineMap_cevianPoint_self_of_ne hM hi]
    _ = barycentricCoord s M i :=
      EuclideanGeometry.segmentIntegralRatio_lineMap (s.cevianPoint_ne_point_of_ne hM hi) _

/-- Integral ratio along the cevian segment from vertex `s.points i` to `cevianPoint s M i`
equals `1 - barycentricCoord s M i`. -/
theorem segmentIntegralRatio_point_cevianPoint_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    EuclideanGeometry.segmentIntegralRatio (s.points i) (cevianPoint s M i) M =
      1 - barycentricCoord s M i := by
  have hM_line : M ∈ line[ℝ, s.points i, cevianPoint s M i] :=
    s.mem_line_point_cevianPoint_of_ne hM hi
  have hne : s.points i ≠ cevianPoint s M i := (s.cevianPoint_ne_point_of_ne hM hi).symm
  have hsum := EuclideanGeometry.segmentIntegralRatio_add_symm hM_line hne
  rw [s.segmentIntegralRatio_cevianPoint_point_of_ne hM hi] at hsum
  linarith

/-- Fractional ratio along the cevian segment from `cevianPoint s M i` to `s.points i` equals
`barycentricCoord s M i / (1 - barycentricCoord s M i)`. -/
theorem segmentFractionalRatio_cevianPoint_point_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi : barycentricCoord s M i ≠ 1) :
    EuclideanGeometry.segmentFractionalRatio (cevianPoint s M i) (s.points i) M =
      barycentricCoord s M i / (1 - barycentricCoord s M i) := by
  have hM_line : M ∈ line[ℝ, cevianPoint s M i, s.points i] := by
    rw [AffineSubspace.affineSpan_pair_comm]
    exact s.mem_line_point_cevianPoint_of_ne hM hi
  have hMV : M ≠ s.points i := s.ne_point_of_barycentricCoord_ne_one hi
  rw [EuclideanGeometry.segmentFractionalRatio_eq_segmentIntegralRatio_div hM_line hMV,
    s.segmentIntegralRatio_cevianPoint_point_of_ne hM hi]

/-- Fractional ratio along the cevian segment from vertex `s.points i` to `cevianPoint s M i`
equals `(1 - barycentricCoord s M i) / barycentricCoord s M i` when
`barycentricCoord s M i ≠ 0`. -/
theorem segmentFractionalRatio_point_cevianPoint_of_ne {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points)) {i : Fin (n + 1)}
    (hi0 : barycentricCoord s M i ≠ 0) (hi1 : barycentricCoord s M i ≠ 1) :
    EuclideanGeometry.segmentFractionalRatio (s.points i) (cevianPoint s M i) M =
      (1 - barycentricCoord s M i) / barycentricCoord s M i := by
  have hM_line : M ∈ line[ℝ, s.points i, cevianPoint s M i] :=
    s.mem_line_point_cevianPoint_of_ne hM hi1
  have hMA : M ≠ cevianPoint s M i := by
    intro h
    have hi_zero : barycentricCoord s M i = 0 := by
      rw [h, s.barycentricCoord_cevianPoint_of_ne hM hi1]
      simp
    exact hi0 hi_zero
  rw [EuclideanGeometry.segmentFractionalRatio_eq_segmentIntegralRatio_div hM_line hMA,
    s.segmentIntegralRatio_point_cevianPoint_of_ne hM hi1]
  ring_nf

/-- Sum of directed integral ratios from all cevian feet to their opposite vertices equals `1`. -/
theorem sum_segmentIntegralRatio_cevianPoint_point_eq_one {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points))
    (hnot : ∀ i, barycentricCoord s M i ≠ 1) :
    ∑ i : Fin (n + 1),
      EuclideanGeometry.segmentIntegralRatio (cevianPoint s M i) (s.points i) M = 1 := by
  have hcongr :
      ∑ i : Fin (n + 1),
        EuclideanGeometry.segmentIntegralRatio (cevianPoint s M i) (s.points i) M =
      ∑ i : Fin (n + 1), barycentricCoord s M i :=
    Finset.sum_congr rfl fun i _ ↦ s.segmentIntegralRatio_cevianPoint_point_of_ne hM (hnot i)
  rw [hcongr, sum_barycentricCoord_eq_one s hM]

/-- Sum of directed integral ratios from all vertices to their opposite cevian feet equals `n`. -/
theorem sum_segmentIntegralRatio_point_cevianPoint_eq {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points))
    (hnot : ∀ i, barycentricCoord s M i ≠ 1) :
    ∑ i : Fin (n + 1),
      EuclideanGeometry.segmentIntegralRatio (s.points i) (cevianPoint s M i) M = (n : ℝ) := by
  have hcongr :
      ∑ i : Fin (n + 1),
        EuclideanGeometry.segmentIntegralRatio (s.points i) (cevianPoint s M i) M =
      ∑ i : Fin (n + 1), (1 - barycentricCoord s M i) :=
    Finset.sum_congr rfl fun i _ ↦ s.segmentIntegralRatio_point_cevianPoint_of_ne hM (hnot i)
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sum_barycentricCoord_eq_one s hM]
  push_cast
  ring

/-- Universal `n`-simplex reciprocal cevian ratio identity:
$\sum_i (1 + \lambda_{V_i P_i}(M))^{-1} = 1$. -/
theorem sum_inv_one_add_segmentFractionalRatio_eq_one {n : ℕ} [NeZero n]
    (s : Simplex ℝ P n) {M : P} (hM : M ∈ affineSpan ℝ (Set.range s.points))
    (hi0 : ∀ i, barycentricCoord s M i ≠ 0) (hi1 : ∀ i, barycentricCoord s M i ≠ 1) :
    ∑ i : Fin (n + 1),
      (1 + EuclideanGeometry.segmentFractionalRatio (s.points i) (cevianPoint s M i) M)⁻¹ =
        1 := by
  have hcongr :
      ∑ i : Fin (n + 1),
        (1 + EuclideanGeometry.segmentFractionalRatio (s.points i) (cevianPoint s M i) M)⁻¹ =
      ∑ i : Fin (n + 1), barycentricCoord s M i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [s.segmentFractionalRatio_point_cevianPoint_of_ne hM (hi0 i) (hi1 i)]
    have h0 := hi0 i
    field_simp [h0]
    ring
  rw [hcongr, sum_barycentricCoord_eq_one s hM]

end EuclideanBridge

section Witnesses

/-- Concrete 3D exterior-point witness for `PaperLib.Affine.Simplex.standardOrthogonalTetrahedron`
showing that `cevianPoint` and the reciprocal ratio identity hold outside `s.interior`. -/
theorem simplexBarycentric_witness_exterior :
    let s := standardOrthogonalTetrahedron
    let M : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, -1]
    M ∈ affineSpan ℝ (Set.range s.points) ∧
      M ∉ s.interior ∧
      barycentricCoord s M = ![-2, 2, 2, -1] ∧
      (∀ i : Fin 4, cevianPoint s M i ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points)) ∧
      ∑ i : Fin 4,
        (1 + EuclideanGeometry.segmentFractionalRatio (s.points i) (cevianPoint s M i) M)⁻¹ =
          1 := by
  intro s M
  have hw : ∑ i : Fin 4, (![-2, 2, 2, -1] : Fin 4 → ℝ) i = 1 := by
    rw [Fin.sum_univ_four]
    norm_num
  have hcomb : Finset.univ.affineCombination ℝ s.points ![-2, 2, 2, -1] = M := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    ext j
    fin_cases j <;>
      simp [Fin.sum_univ_four, s, standardOrthogonalTetrahedron_points,
        standardOrthogonalTetrahedronVertices_def, M]
  have hM : M ∈ affineSpan ℝ (Set.range s.points) := by
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw s.points
  have hcoord : barycentricCoord s M = ![-2, 2, 2, -1] := by
    rw [← hcomb]
    exact barycentricCoord_affineCombination s hw
  have hnot_int : M ∉ s.interior := by
    intro hint
    have hpos := barycentricCoord_pos_of_mem_interior s hint 0
    rw [hcoord] at hpos
    norm_num at hpos
  have hi0 : ∀ i : Fin 4, barycentricCoord s M i ≠ 0 := by
    intro i
    fin_cases i <;> rw [hcoord] <;> norm_num
  have hi1 : ∀ i : Fin 4, barycentricCoord s M i ≠ 1 := by
    intro i
    fin_cases i <;> rw [hcoord] <;> norm_num
  refine ⟨hM, hnot_int, hcoord, ?_, ?_⟩
  · intro i
    exact s.cevianPoint_mem_affineSpan_faceOpposite_of_ne hM (hi1 i)
  · exact s.sum_inv_one_add_segmentFractionalRatio_eq_one hM hi0 hi1

end Witnesses

end Affine.Simplex
