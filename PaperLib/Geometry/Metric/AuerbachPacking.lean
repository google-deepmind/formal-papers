module

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumetric Ball Packing, Auerbach Pivot Bases, and Subspace Cube Nets

This module develops two self-contained pillars of finite-dimensional Banach-space geometry and
metric entropy under standard Lean axioms, following Auerbach (1930), Pisier (1989), and
Vershynin (2018):

1. **Volumetric ball-packing and covering bounds in finite-dimensional real normed spaces**:
   using additive Haar measure scaling on open and closed balls, any `δ`-separated finite subset
   `S` of a radius-`R` closed ball in a finite-dimensional real normed space `W` has cardinality
   at most `(1 + 2 * R / δ) ^ Module.finrank ℝ W`, while any radius-`δ` closed-ball covering of a
   radius-`R` closed ball has cardinality at least `(R / δ) ^ Module.finrank ℝ W`. Maximality
   yields `δ`-nets of size at most `(1 + 2 * R / δ) ^ Module.finrank ℝ W`, `δ`-separated unit-ball
   packings in `EuclideanSpace ℝ (Fin d)` of size at least `(1 / δ) ^ d`, and a volumetric
   `n`-point Euclidean subset forcing `(1 / 4) * Real.log n ≤ m` for every `(1 + ε)`-distortion
   Euclidean embedding with `ε ≤ 1 / 2`.
2. **Auerbach maximum-determinant pivot bases and quantized `ℓ_∞` subspace-cube codes**:
   every linear subspace `W ≤ (Fin p → ℝ)` of dimension `s` admits a matrix
   `B : Matrix (Fin p) (Fin s) ℝ` with entries in `[-1, 1]` and an injective pivot map
   `I : Fin s → Fin p` such that `B.submatrix I id = 1` and `u = B.mulVec (fun t ↦ u (I t))` for
   all `u ∈ W`. Combining entrywise uniform quantization of `B` with volumetric `(1 / 10)`-nets
   on quantized `m`-dimensional subspaces yields an explicit finite covering code of size
   `(40 * m + 1) ^ (p * m) * 41 ^ (r * m)` approximating every `r`-tuple in
   `(LinearMap.range T) ∩ [-1, 1]^p` within `3 / 20` in the supremum norm.

## Main declarations

- `Metric.pairwise_disjoint_ball_half_of_sep`: half-radius open balls around a `δ`-separated set
  are pairwise disjoint.
- `Metric.card_le_of_mem_closedBall_of_pairwise_dist_ge`,
  `Metric.card_le_of_norm_le_of_pairwise_norm_sub_ge`: volumetric upper bound
  `(S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W` for `δ`-separated subsets of closed balls.
- `Metric.pow_div_le_card_of_closedBall_subset_biUnion`,
  `Metric.pow_div_le_card_of_norm_covering`: volumetric lower bound
  `(R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ)` for radius-`δ` coverings of closed balls.
- `Metric.exists_maximal_separated_finset_closedBall`, `Metric.exists_net_closedBall`:
  simultaneous maximal `δ`-separated packings and `δ`-nets in `{x : W | ‖x‖ ≤ R}`.
- `Metric.exists_separated_finset_unitBall_euclidean`,
  `Metric.exists_volumetric_jl_lower_bound`: Euclidean unit-ball packings of size `(1 / δ) ^ d`
  and volumetric dimension lower bound `(1 / 4) * Real.log n ≤ m`.
- `Metric.exists_auerbach_pivot_matrix_submodule`, `Metric.exists_auerbach_pivot_matrix`:
  Auerbach's maximum-determinant pivot-basis interpolation theorem in `Fin p → ℝ`.
- `Metric.uniformCubeGrid`, `Metric.abs_uniformCubeGrid_le_one`,
  `Metric.exists_uniformCubeGrid_approx`, `Metric.exists_linf_subspace_cube_code`: uniform scalar
  quantization on `[-1, 1]` and quantized `ℓ_∞` subspace-cube covering codes.
- `Metric.cubeCornersFin3`, `Metric.card_cubeCornersFin3_eq_bound`,
  `Metric.auerbachPlaneMapFin3`, `Metric.exists_auerbach_pivot_matrix_fin3_witness`: concrete
  non-degenerate witnesses in `Fin 3 → ℝ`.

## References

* Vishesh Jain, Duan Tu, *On graphically local versions of metric embeddings*, arXiv:2608.15779
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Matrix

namespace Metric

/-! ### Volumetric Ball Packing and Covering Bounds -/

section DisjointHalfBalls

variable {X : Type*} [PseudoMetricSpace X]

/-- If every pair of distinct points in `S : Set X` has distance at least `δ`, then the open balls
of radius `δ / 2` centered at points of `S` are pairwise disjoint. -/
theorem pairwise_disjoint_ball_half_of_sep {S : Set X} {δ : ℝ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    S.PairwiseDisjoint (fun x ↦ ball x (δ / 2)) := by
  intro x hx y hy hxy
  change Disjoint (ball x (δ / 2)) (ball y (δ / 2))
  rw [Set.disjoint_left]
  intro z hzx hzy
  rw [mem_ball] at hzx hzy
  have hsep : δ ≤ dist x y := hS x hx y hy hxy
  have htri : dist x y ≤ dist z x + dist z y := by
    rw [dist_comm z x]
    exact dist_triangle x z y
  linarith

end DisjointHalfBalls

section VolumetricBounds

private theorem card_le_of_mem_closedBall_borel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (c : W) (S : Finset W)
    (hS_ball : ∀ x ∈ S, x ∈ closedBall c R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W := by
  classical
  let s : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin s) ℝ W := Module.finBasis ℝ W
  let μ : MeasureTheory.Measure W := b.addHaar
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hRδ : 0 ≤ R + δ / 2 := by positivity
  have hdisj : (S : Set W).PairwiseDisjoint (fun x ↦ ball x (δ / 2)) :=
    pairwise_disjoint_ball_half_of_sep fun x hx y hy hxy ↦
      hS_sep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  have hsub : (⋃ x ∈ S, ball x (δ / 2)) ⊆ closedBall c (R + δ / 2) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hxS, hzx⟩
    rw [mem_ball] at hzx
    have hxc : dist x c ≤ R := mem_closedBall.mp (hS_ball x hxS)
    rw [mem_closedBall]
    exact (dist_triangle z x c).trans (by linarith)
  have hmeas : ∀ x ∈ S, MeasurableSet (ball x (δ / 2)) := fun _ _ ↦ measurableSet_ball
  have hsum_le : (∑ x ∈ S, μ (ball x (δ / 2))) ≤ μ (closedBall c (R + δ / 2)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas]
    exact MeasureTheory.measure_mono hsub
  have hball_eq : ∀ x ∈ S,
      μ (ball x (δ / 2)) = ENNReal.ofReal ((δ / 2) ^ s) * μ (ball (0 : W) 1) :=
    fun x _ ↦ MeasureTheory.Measure.addHaar_ball_of_pos μ x hδ2
  have hsum_eq :
      (∑ x ∈ S, μ (ball x (δ / 2))) =
        ENNReal.ofReal ((S.card : ℝ) * (δ / 2) ^ s) * μ (ball (0 : W) 1) := by
    rw [Finset.sum_congr rfl hball_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum_eq, MeasureTheory.Measure.addHaar_closedBall μ c hRδ] at hsum_le
  have h0_pos : 0 < μ (ball (0 : W) 1) :=
    isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
  have h0_lt_top : μ (ball (0 : W) 1) < ⊤ := MeasureTheory.measure_ball_lt_top
  have hofReal_le :
      ENNReal.ofReal ((S.card : ℝ) * (δ / 2) ^ s) ≤ ENNReal.ofReal ((R + δ / 2) ^ s) :=
    (ENNReal.mul_le_mul_iff_left h0_pos.ne' h0_lt_top.ne).mp hsum_le
  have hreal_le : (S.card : ℝ) * (δ / 2) ^ s ≤ (R + δ / 2) ^ s :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le
  have hpow_pos : 0 < (δ / 2) ^ s := pow_pos hδ2 s
  have hdiv : (S.card : ℝ) ≤ (R + δ / 2) ^ s / (δ / 2) ^ s :=
    (le_div_iff₀ hpow_pos).mpr hreal_le
  have hratio : (R + δ / 2) / (δ / 2) = 1 + 2 * R / δ := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rwa [← div_pow, hratio] at hdiv

/-- Volumetric packing upper bound in a finite-dimensional real normed space: any `δ`-separated
finite subset `S` of a closed ball `closedBall c R` (`0 ≤ R`, `0 < δ`) satisfies
`(S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W`. -/
theorem card_le_of_mem_closedBall_of_pairwise_dist_ge
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (c : W) (S : Finset W)
    (hS_ball : ∀ x ∈ S, x ∈ closedBall c R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    (S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W :=
  @card_le_of_mem_closedBall_borel W _ _ _ (borel W) (@BorelSpace.mk W _ (borel W) rfl)
    R δ hR hδ c S hS_ball hS_sep

/-- Norm-ball volumetric packing upper bound in a finite-dimensional real normed space: if
`0 ≤ R`, `0 < δ`, every `x ∈ S` satisfies `‖x‖ ≤ R`, and every distinct `x, y ∈ S` satisfy
`δ ≤ ‖x - y‖`, then `(S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W`. -/
theorem card_le_of_norm_le_of_pairwise_norm_sub_ge
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (S : Finset W)
    (hS_norm : ∀ x ∈ S, ‖x‖ ≤ R)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W := by
  refine card_le_of_mem_closedBall_of_pairwise_dist_ge hR hδ 0 S ?_ ?_
  · intro x hx
    rw [mem_closedBall_zero_iff]
    exact hS_norm x hx
  · intro x hx y hy hxy
    rw [dist_eq_norm]
    exact hS_sep x hx y hy hxy

private theorem pow_div_le_card_of_closedBall_subset_biUnion_borel
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (c : W) (N : Finset W)
    (hcov : closedBall c R ⊆ ⋃ z ∈ N, closedBall z δ) :
    (R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ) := by
  let s : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin s) ℝ W := Module.finBasis ℝ W
  let μ : MeasureTheory.Measure W := b.addHaar
  have hle_sum : μ (closedBall c R) ≤ ∑ z ∈ N, μ (closedBall z δ) :=
    (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_biUnion_finset_le N _)
  have hcball_eq : ∀ z ∈ N,
      μ (closedBall z δ) = ENNReal.ofReal (δ ^ s) * μ (ball (0 : W) 1) :=
    fun z _ ↦ MeasureTheory.Measure.addHaar_closedBall μ z hδ.le
  have hsum_eq :
      (∑ z ∈ N, μ (closedBall z δ)) =
        ENNReal.ofReal ((N.card : ℝ) * δ ^ s) * μ (ball (0 : W) 1) := by
    rw [Finset.sum_congr rfl hcball_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [MeasureTheory.Measure.addHaar_closedBall μ c hR, hsum_eq] at hle_sum
  have h0_pos : 0 < μ (ball (0 : W) 1) :=
    isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
  have h0_lt_top : μ (ball (0 : W) 1) < ⊤ := MeasureTheory.measure_ball_lt_top
  have hofReal_le : ENNReal.ofReal (R ^ s) ≤ ENNReal.ofReal ((N.card : ℝ) * δ ^ s) :=
    (ENNReal.mul_le_mul_iff_left h0_pos.ne' h0_lt_top.ne).mp hle_sum
  have hreal_le : R ^ s ≤ (N.card : ℝ) * δ ^ s :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal_le
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hδ s)).mpr hreal_le

/-- Volumetric covering lower bound in a finite-dimensional real normed space: if `0 ≤ R`,
`0 < δ`, and `closedBall c R` is covered by the closed balls `closedBall z δ` for `z ∈ N`, then
`(R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ)`. -/
theorem pow_div_le_card_of_closedBall_subset_biUnion
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (c : W) (N : Finset W)
    (hcov : closedBall c R ⊆ ⋃ z ∈ N, closedBall z δ) :
    (R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ) :=
  @pow_div_le_card_of_closedBall_subset_biUnion_borel W _ _ _ (borel W)
    (@BorelSpace.mk W _ (borel W) rfl) R δ hR hδ c N hcov

/-- Norm-ball volumetric covering lower bound: if `0 ≤ R`, `0 < δ`, and every `x : W` with
`‖x‖ ≤ R` lies within norm distance `δ` of some `z ∈ N`, then
`(R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ)`. -/
theorem pow_div_le_card_of_norm_covering
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (N : Finset W)
    (hcov : ∀ x : W, ‖x‖ ≤ R → ∃ z ∈ N, ‖x - z‖ ≤ δ) :
    (R / δ) ^ Module.finrank ℝ W ≤ (N.card : ℝ) := by
  refine pow_div_le_card_of_closedBall_subset_biUnion hR hδ 0 N ?_
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  obtain ⟨z, hzN, hxz⟩ := hcov x hx
  exact Set.mem_biUnion hzN (mem_closedBall.mpr (by simpa [dist_eq_norm] using hxz))

/-- Existence of a maximal `δ`-separated finite subset `P` of `{x : W | ‖x‖ ≤ R}` in any
finite-dimensional real normed space `W`: `P` is `δ`-separated, strictly covers
`{x : W | ‖x‖ ≤ R}` at radius `δ`, and satisfies both volumetric cardinality bounds
`(R / δ) ^ Module.finrank ℝ W ≤ (P.card : ℝ)` and
`(P.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W`. -/
theorem exists_maximal_separated_finset_closedBall
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ P : Finset W,
      (∀ z ∈ P, ‖z‖ ≤ R) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ ‖x - y‖) ∧
      (∀ x : W, ‖x‖ ≤ R → ∃ z ∈ P, ‖x - z‖ < δ) ∧
      (R / δ) ^ Module.finrank ℝ W ≤ (P.card : ℝ) ∧
      (P.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W := by
  classical
  let s : ℕ := Module.finrank ℝ W
  let bound : ℝ := (1 + 2 * R / δ) ^ s
  let K : ℕ := ⌊bound⌋₊
  let adm : Finset W → Prop := fun S ↦
    (∀ z ∈ S, ‖z‖ ≤ R) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖
  have hadm_le : ∀ S : Finset W, adm S → (S.card : ℝ) ≤ bound :=
    fun S hS ↦ card_le_of_norm_le_of_pairwise_norm_sub_ge hR hδ S hS.1 hS.2
  have hadm_nat : ∀ S : Finset W, adm S → S.card ≤ K :=
    fun S hS ↦ Nat.le_floor (hadm_le S hS)
  let validCards : Finset ℕ :=
    (Finset.range (K + 1)).filter fun k ↦ ∃ S : Finset W, adm S ∧ S.card = k
  have hzero_mem : 0 ∈ validCards := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (Nat.zero_lt_succ K), ∅, ?_, Finset.card_empty⟩
    exact ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  let kmax : ℕ := validCards.max' ⟨0, hzero_mem⟩
  have hkmax_mem : kmax ∈ validCards := Finset.max'_mem validCards ⟨0, hzero_mem⟩
  obtain ⟨_, P, hP_adm, hP_card⟩ := Finset.mem_filter.mp hkmax_mem
  have hP_cov_lt : ∀ x : W, ‖x‖ ≤ R → ∃ z ∈ P, ‖x - z‖ < δ := by
    intro x hxR
    by_contra! hfar
    have hx_not_mem : x ∉ P := by
      intro hxP
      have hself : δ ≤ ‖x - x‖ := hfar x hxP
      rw [sub_self, norm_zero] at hself
      linarith
    let P' : Finset W := insert x P
    have hP'_adm : adm P' := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact hxR
        · exact hP_adm.1 z hzP
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huP
        · rcases Finset.mem_insert.mp hv with rfl | hvP
          · exact False.elim (huv rfl)
          · exact hfar v hvP
        · rcases Finset.mem_insert.mp hv with rfl | hvP
          · rw [norm_sub_rev]
            exact hfar u huP
          · exact hP_adm.2 u huP v hvP huv
    have hP'_card : P'.card = kmax + 1 := by
      rw [Finset.card_insert_of_notMem hx_not_mem, hP_card]
    have hP'_le : kmax + 1 ≤ K := hP'_card ▸ hadm_nat P' hP'_adm
    have hmem_succ : kmax + 1 ∈ validCards := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hP'_le), P', hP'_adm, hP'_card⟩
    have hle_max : kmax + 1 ≤ kmax := Finset.le_max' validCards (kmax + 1) hmem_succ
    omega
  have hP_lo : (R / δ) ^ s ≤ (P.card : ℝ) := by
    refine pow_div_le_card_of_norm_covering hR hδ P fun x hxR ↦ ?_
    obtain ⟨z, hzP, hxz⟩ := hP_cov_lt x hxR
    exact ⟨z, hzP, hxz.le⟩
  exact ⟨P, hP_adm.1, hP_adm.2, hP_cov_lt, hP_lo, hadm_le P hP_adm⟩

/-- Existence of a finite `δ`-net inside `{x : W | ‖x‖ ≤ R}` of cardinality at most
`(1 + 2 * R / δ) ^ Module.finrank ℝ W` in any finite-dimensional real normed space `W`. -/
theorem exists_net_closedBall
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ N : Finset W,
      (∀ z ∈ N, ‖z‖ ≤ R) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ W ∧
      ∀ x : W, ‖x‖ ≤ R → ∃ z ∈ N, ‖x - z‖ ≤ δ := by
  obtain ⟨N, hN_norm, _, hN_cov, _, hN_hi⟩ :=
    exists_maximal_separated_finset_closedBall (W := W) hR hδ
  refine ⟨N, hN_norm, hN_hi, fun x hx ↦ ?_⟩
  obtain ⟨z, hzN, hxz⟩ := hN_cov x hx
  exact ⟨z, hzN, hxz.le⟩

end VolumetricBounds

/-! ### Euclidean Unit-Ball Packings and Volumetric Dimension Lower Bounds -/

section EuclideanVolumetricLowerBound

/-- Existence of a `δ`-separated finite subset `P` in the closed unit ball of
`EuclideanSpace ℝ (Fin d)` of cardinality at least `(1 / δ) ^ d`. -/
theorem exists_separated_finset_unitBall_euclidean (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ P, ‖x‖ ≤ 1) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ ‖x - y‖) ∧
      (1 / δ) ^ d ≤ (P.card : ℝ) := by
  obtain ⟨P, hP_norm, hP_sep, _, hP_lo, _⟩ :=
    exists_maximal_separated_finset_closedBall
      (W := EuclideanSpace ℝ (Fin d)) zero_le_one hδ
  rw [finrank_euclideanSpace_fin] at hP_lo
  exact ⟨P, hP_norm, hP_sep, hP_lo⟩

private lemma log_twenty_five_le_four : Real.log 25 ≤ 4 := by
  have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
    have hmul : (5 : ℝ) * 5 ≤ Real.exp 2 * Real.exp 2 :=
      mul_le_mul hexp2 hexp2 (by norm_num) (by positivity)
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp4

/-- Volumetric Euclidean bi-Lipschitz dimension lower bound: for `1 ≤ n` and `(n : ℝ) ≤ 4 ^ d`,
there exists an `n`-point subset `X` of the unit ball in `EuclideanSpace ℝ (Fin d)` whose distinct
pairwise distances all lie in `[1 / 4, 2]`, such that any `(1 + ε)`-bi-Lipschitz distortion
embedding `f : X → EuclideanSpace ℝ (Fin m)` with `ε ≤ 1 / 2` satisfies
`(1 / 4) * Real.log n ≤ m`. -/
theorem exists_volumetric_jl_lower_bound
    {n d : ℕ} (hn : 1 ≤ n) (hnd : (n : ℝ) ≤ (4 : ℝ) ^ d) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = n ∧
      (∀ x ∈ X, ‖x‖ ≤ 1) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → (1 / 4 : ℝ) ≤ dist x y ∧ dist x y ≤ 2) ∧
      ∀ ⦃m : ℕ⦄ ⦃ε : ℝ⦄ (f : X → EuclideanSpace ℝ (Fin m)),
        ε ≤ 1 / 2 → IsBiLipschitzDistortion (1 + ε) f →
          (1 / 4 : ℝ) * Real.log (n : ℝ) ≤ (m : ℝ) := by
  classical
  obtain ⟨P, hP_norm, hP_sep, hP_card⟩ :=
    exists_separated_finset_unitBall_euclidean d (δ := 1 / 4) (by norm_num)
  have h4 : (1 / (1 / 4 : ℝ)) ^ d = (4 : ℝ) ^ d := by norm_num
  rw [h4] at hP_card
  have hnP : n ≤ P.card := Nat.cast_le.mp (hnd.trans hP_card)
  obtain ⟨X, hXP, hX_card⟩ := Finset.exists_subset_card_eq hnP
  have hX_norm : ∀ x ∈ X, ‖x‖ ≤ 1 := fun x hx ↦ hP_norm x (hXP hx)
  have hX_dist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (1 / 4 : ℝ) ≤ dist x y ∧ dist x y ≤ 2 := by
    intro x hx y hy hxy
    rw [dist_eq_norm]
    refine ⟨hP_sep x (hXP hx) y (hXP hy) hxy, ?_⟩
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add (hX_norm x hx) (hX_norm y hy)
      _ = 2 := by norm_num
  refine ⟨X, hX_card, hX_norm, hX_dist, ?_⟩
  intro m ε f hε hf
  obtain ⟨g₀, hg₀⟩ := hf.exists_normalized
  have hX_nonempty : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hX_nonempty
  let z₀ : X := ⟨x₀, hx₀⟩
  let g : X → EuclideanSpace ℝ (Fin m) := fun u ↦ g₀ u - g₀ z₀
  have hg_sep : ∀ u v : X, u ≠ v → (1 / 4 : ℝ) ≤ ‖g u - g v‖ := by
    intro u v huv
    have hsub : g u - g v = g₀ u - g₀ v := sub_sub_sub_cancel_right (g₀ u) (g₀ v) (g₀ z₀)
    have h1 : (1 / 4 : ℝ) ≤ dist u v :=
      (hX_dist u.val u.property v.val v.property (Subtype.coe_ne_coe.mpr huv)).1
    have h2 : dist u v ≤ dist (g₀ u) (g₀ v) := (hg₀ u v).1
    rw [hsub, ← dist_eq_norm]
    exact h1.trans h2
  have hg_inj : Function.Injective g := by
    intro u v huv
    by_contra hne
    have hpos : (1 / 4 : ℝ) ≤ ‖g u - g v‖ := hg_sep u v hne
    rw [huv, sub_self, norm_zero] at hpos
    linarith
  have hg_norm : ∀ u : X, ‖g u‖ ≤ 3 := by
    intro u
    by_cases huz : u = z₀
    · simp [g, huz]
    · have hdu : dist u z₀ ≤ 2 :=
        (hX_dist u.val u.property z₀.val z₀.property (Subtype.coe_ne_coe.mpr huz)).2
      have hup : dist (g₀ u) (g₀ z₀) ≤ (1 + ε) * dist u z₀ := (hg₀ u z₀).2
      have hd_nonneg : 0 ≤ dist u z₀ := dist_nonneg
      rw [show ‖g u‖ = dist (g₀ u) (g₀ z₀) from (dist_eq_norm (g₀ u) (g₀ z₀)).symm]
      calc dist (g₀ u) (g₀ z₀)
          ≤ (1 + ε) * dist u z₀ := hup
        _ ≤ (3 / 2) * dist u z₀ := mul_le_mul_of_nonneg_right (by linarith) hd_nonneg
        _ ≤ (3 / 2) * 2 := mul_le_mul_of_nonneg_left hdu (by norm_num)
        _ = 3 := by norm_num
  let S : Finset (EuclideanSpace ℝ (Fin m)) := Finset.univ.image g
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hX_card]
  have hS_norm : ∀ w ∈ S, ‖w‖ ≤ 3 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
    exact hg_norm u
  have hS_sep : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → (1 / 4 : ℝ) ≤ ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂ hne
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, rfl⟩
    exact hg_sep u₁ u₂ fun h ↦ hne (congrArg g h)
  have hpack :
      (S.card : ℝ) ≤
        (1 + 2 * (3 : ℝ) / (1 / 4)) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
    card_le_of_norm_le_of_pairwise_norm_sub_ge (by norm_num) (by norm_num) S hS_norm hS_sep
  rw [hS_card, finrank_euclideanSpace_fin] at hpack
  have h25 : (1 + 2 * (3 : ℝ) / (1 / 4)) = 25 := by norm_num
  rw [h25] at hpack
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (n : ℝ) ≤ Real.log ((25 : ℝ) ^ m) := Real.log_le_log hn_pos hpack
  rw [Real.log_pow] at hlog
  have hlog25 : Real.log 25 ≤ 4 := log_twenty_five_le_four
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlog_le : Real.log (n : ℝ) ≤ (m : ℝ) * 4 :=
    hlog.trans (mul_le_mul_of_nonneg_left hlog25 hm_nonneg)
  linarith

end EuclideanVolumetricLowerBound

/-! ### Auerbach Maximum-Determinant Pivot Bases -/

section AuerbachPivotBasis

private lemma det_updateRow_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (t : n) (v : n → R) :
    ((1 : Matrix n n R).updateRow t v).det = v t := by
  simpa using (Matrix.cramer_transpose_apply (1 : Matrix n n R) v t).symm

private lemma exists_submatrix_det_ne_zero_of_linearIndependent_cols
    {p s : ℕ} (M : Matrix (Fin p) (Fin s) ℝ)
    (hM : LinearIndependent ℝ (fun t : Fin s ↦ fun i : Fin p ↦ M i t)) :
    ∃ I : Fin s → Fin p, (M.submatrix I id).det ≠ 0 := by
  induction s with
  | zero =>
    exact ⟨Fin.elim0, by simp⟩
  | succ s ih =>
    let M₀ : Matrix (Fin p) (Fin s) ℝ := fun i r ↦ M i r.castSucc
    have hM₀ : LinearIndependent ℝ (fun r : Fin s ↦ fun i : Fin p ↦ M₀ i r) :=
      hM.comp Fin.castSucc (Fin.castSucc_injective s)
    obtain ⟨I₀, hdet₀⟩ := ih M₀ hM₀
    let A₀ : Matrix (Fin s) (Fin s) ℝ := M₀.submatrix I₀ id
    have hA₀_unit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdet₀
    let vLast : Fin p → ℝ := fun i ↦ M i (Fin.last s)
    let w : Fin s → ℝ := A₀⁻¹ *ᵥ fun r ↦ vLast (I₀ r)
    let res : Fin p → ℝ := fun i ↦ vLast i - (M₀ *ᵥ w) i
    have hres_exists : ∃ iLast : Fin p, res iLast ≠ 0 := by
      by_contra! hzero
      have hv_eq : vLast = M₀ *ᵥ w := funext fun i ↦ sub_eq_zero.mp (hzero i)
      let coeff : Fin (s + 1) → ℝ := Fin.snoc w (-1)
      have hcomb : (∑ t : Fin (s + 1), coeff t • fun i : Fin p ↦ M i t) = 0 := by
        ext i
        rw [Fin.sum_univ_castSucc]
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          coeff, Fin.snoc_castSucc, Fin.snoc_last, neg_one_mul]
        have hmul : (∑ r : Fin s, w r * M i r.castSucc) = (M₀ *ᵥ w) i := by
          simp [Matrix.mulVec, dotProduct, M₀, mul_comm]
        rw [hmul, ← hv_eq]
        ring
      have hcoeff_zero := Fintype.linearIndependent_iff.mp hM coeff hcomb (Fin.last s)
      simp [coeff] at hcoeff_zero
    obtain ⟨iLast, hiLast⟩ := hres_exists
    let I : Fin (s + 1) → Fin p := Fin.snoc I₀ iLast
    refine ⟨I, ?_⟩
    let C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := M.submatrix I id
    have hC_inj : Function.Injective C.mulVec := by
      intro x y hxy
      suffices hz : ∀ z : Fin (s + 1) → ℝ, C *ᵥ z = 0 → z = 0 by
        exact sub_eq_zero.mp (hz (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
      intro z hz
      let z₀ : Fin s → ℝ := fun r ↦ z r.castSucc
      let α : ℝ := z (Fin.last s)
      have hfirst : A₀ *ᵥ z₀ = (-α) • fun r : Fin s ↦ vLast (I₀ r) := by
        ext r
        have hrow := congrFun hz r.castSucc
        simp only [C, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, I,
          Fin.snoc_castSucc, Fin.sum_univ_castSucc, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
          at hrow ⊢
        change (∑ j : Fin s, A₀ r j * z₀ j) + vLast (I₀ r) * α = 0 at hrow
        linarith
      have hz₀_eq : z₀ = (-α) • w := by
        have hinv := congrArg (A₀⁻¹ *ᵥ ·) hfirst
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₀ hA₀_unit, Matrix.one_mulVec,
          Matrix.mulVec_smul] at hinv
        exact hinv
      have hlast := congrFun hz (Fin.last s)
      simp only [C, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, I, Fin.snoc_last,
        Fin.sum_univ_castSucc, Pi.zero_apply] at hlast
      change (M₀ *ᵥ z₀) iLast + vLast iLast * α = 0 at hlast
      rw [hz₀_eq, Matrix.mulVec_smul] at hlast
      simp only [Pi.smul_apply, smul_eq_mul] at hlast
      have hres_mul : α * res iLast = 0 := by
        dsimp [res]
        linarith
      have hα : α = 0 := (mul_eq_zero.mp hres_mul).resolve_right hiLast
      have hz₀_zero : z₀ = 0 := by simp [hz₀_eq, hα]
      ext t
      refine Fin.lastCases ?_ ?_ t
      · exact hα
      · intro r
        exact congrFun hz₀_zero r
    have hC_unit : IsUnit C := Matrix.mulVec_injective_iff_isUnit.mp hC_inj
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det C |>.mp hC_unit)

/-- Auerbach's maximum-determinant pivot-basis theorem for an arbitrary linear subspace
`W : Submodule ℝ (Fin p → ℝ)` of dimension `s := Module.finrank ℝ W`: there exist a matrix
`B : Matrix (Fin p) (Fin s) ℝ` and an injective pivot map `I : Fin s → Fin p` such that
`B.submatrix I id = 1`, every column of `B` belongs to `W`, `|B i t| ≤ 1` for all `i, t`, and
`u = B.mulVec (fun t ↦ u (I t))` for every `u ∈ W`. -/
theorem exists_auerbach_pivot_matrix_submodule
    {p : ℕ} (W : Submodule ℝ (Fin p → ℝ)) :
    ∃ (B : Matrix (Fin p) (Fin (Module.finrank ℝ W)) ℝ)
      (I : Fin (Module.finrank ℝ W) → Fin p),
      Function.Injective I ∧
      B.submatrix I id = 1 ∧
      (∀ t : Fin (Module.finrank ℝ W), (fun i ↦ B i t) ∈ W) ∧
      (∀ i : Fin p, ∀ t : Fin (Module.finrank ℝ W), |B i t| ≤ 1) ∧
      ∀ u ∈ W, u = B.mulVec (fun t ↦ u (I t)) := by
  classical
  let s : ℕ := Module.finrank ℝ W
  let b : Module.Basis (Fin s) ℝ W := Module.finBasis ℝ W
  let M : Matrix (Fin p) (Fin s) ℝ := fun i t ↦ (b t : Fin p → ℝ) i
  have hM_lin : LinearIndependent ℝ (fun t : Fin s ↦ fun i : Fin p ↦ M i t) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  obtain ⟨I₀, hdet₀⟩ := exists_submatrix_det_ne_zero_of_linearIndependent_cols M hM_lin
  obtain ⟨I, _, hI_max⟩ :=
    Finset.exists_max_image Finset.univ (fun J : Fin s → Fin p ↦ |(M.submatrix J id).det|)
      ⟨I₀, Finset.mem_univ I₀⟩
  let A : Matrix (Fin s) (Fin s) ℝ := M.submatrix I id
  have hA_pos : 0 < |A.det| :=
    (abs_pos.mpr hdet₀).trans_le (hI_max I₀ (Finset.mem_univ I₀))
  have hA_ne : A.det ≠ 0 := abs_pos.mp hA_pos
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_ne
  let B : Matrix (Fin p) (Fin s) ℝ := M * A⁻¹
  have hsub_mul : ∀ J : Fin s → Fin p, B.submatrix J id = M.submatrix J id * A⁻¹ := by
    intro J
    ext r t
    simp [B, Matrix.mul_apply]
  have hBI : B.submatrix I id = 1 := by
    rw [hsub_mul I]
    exact Matrix.mul_nonsing_inv A hA_unit
  have hI_inj : Function.Injective I := by
    intro t₁ t₂ hEq
    by_contra hne
    have h0 : B (I t₁) t₂ = 0 := by
      simpa [hne] using congrFun (congrFun hBI t₁) t₂
    have h1 : B (I t₂) t₂ = 1 := by
      simpa using congrFun (congrFun hBI t₂) t₂
    rw [hEq] at h0
    linarith
  have hB_col_mem : ∀ t : Fin s, (fun i ↦ B i t) ∈ W := by
    intro t
    have hcol : (fun i : Fin p ↦ B i t) = ∑ k : Fin s, A⁻¹ k t • (b k : Fin p → ℝ) := by
      ext i
      have hmul : B i t = ∑ k : Fin s, M i k * A⁻¹ k t := Matrix.mul_apply
      rw [hmul]
      simp [M, mul_comm]
    rw [hcol]
    exact Submodule.sum_mem W fun k _ ↦ Submodule.smul_mem W (A⁻¹ k t) (b k).property
  have hB_abs : ∀ i : Fin p, ∀ t : Fin s, |B i t| ≤ 1 := by
    intro i t
    let I' : Fin s → Fin p := Function.update I t i
    have hBI'_eq : B.submatrix I' id = (1 : Matrix (Fin s) (Fin s) ℝ).updateRow t (B i) := by
      ext r j
      by_cases hrt : r = t
      · subst hrt
        simp [I']
      · have hrow : B (I r) j = (1 : Matrix (Fin s) (Fin s) ℝ) r j := by
          simpa using congrFun (congrFun hBI r) j
        simp only [Matrix.submatrix_apply, id_eq, I', Function.update_of_ne hrt,
          Matrix.updateRow_ne hrt, hrow]
    have hdet_BI' : (B.submatrix I' id).det = B i t := by
      rw [hBI'_eq, det_updateRow_one]
    have hdet_prod : (B.submatrix I' id).det = (M.submatrix I' id).det * (A⁻¹).det := by
      rw [hsub_mul I', Matrix.det_mul]
    have hinv_det : (A⁻¹).det = (A.det)⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [← hdet_BI', hdet_prod, hinv_det, abs_mul, abs_inv, ← div_eq_mul_inv]
    exact (div_le_one hA_pos).mpr (hI_max I' (Finset.mem_univ I'))
  have hB_interp : ∀ u ∈ W, u = B.mulVec (fun t ↦ u (I t)) := by
    intro u hu
    let c : Fin s → ℝ := b.repr ⟨u, hu⟩
    have hu_eq : u = M *ᵥ c := by
      have hval : (↑(∑ k : Fin s, c k • b k) : Fin p → ℝ) = u :=
        congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      rw [Submodule.coe_sum] at hval
      ext i
      rw [← hval]
      simp [M, c, Matrix.mulVec, dotProduct, mul_comm]
    have huI : (fun t : Fin s ↦ u (I t)) = A *ᵥ c := by
      ext t
      have hi := congrFun hu_eq (I t)
      simpa [A, Matrix.mulVec, dotProduct] using hi
    rw [huI, Matrix.mulVec_mulVec]
    have hBA : B * A = M := by
      dsimp [B]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_unit, Matrix.mul_one]
    rw [hBA, ← hu_eq]
  exact ⟨B, I, hI_inj, hBI, hB_col_mem, hB_abs, hB_interp⟩

/-- Auerbach's pivot-basis theorem for the range of a linear map
`T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)`: there exist `s ≤ m`, a matrix `B : Matrix (Fin p) (Fin s) ℝ`,
and an injective pivot map `I : Fin s → Fin p` such that `B.submatrix I id = 1`, every column of
`B` lies in `LinearMap.range T`, `|B i t| ≤ 1` for all `i, t`, and
`u = B.mulVec (fun t ↦ u (I t))` for every `u ∈ LinearMap.range T`. -/
theorem exists_auerbach_pivot_matrix {p m : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) :
    ∃ (s : ℕ) (B : Matrix (Fin p) (Fin s) ℝ) (I : Fin s → Fin p),
      s ≤ m ∧
      Function.Injective I ∧
      B.submatrix I id = 1 ∧
      (∀ t : Fin s, (fun i ↦ B i t) ∈ LinearMap.range T) ∧
      (∀ i : Fin p, ∀ t : Fin s, |B i t| ≤ 1) ∧
      ∀ u ∈ LinearMap.range T, u = B.mulVec (fun t ↦ u (I t)) := by
  let W : Submodule ℝ (Fin p → ℝ) := LinearMap.range T
  have hs_le : Module.finrank ℝ W ≤ m := by
    calc Module.finrank ℝ W ≤ Module.finrank ℝ (Fin m → ℝ) := LinearMap.finrank_range_le T
      _ = m := Module.finrank_fin_fun ℝ
  obtain ⟨B, I, hI_inj, hBI, hB_col, hB_abs, hB_interp⟩ :=
    exists_auerbach_pivot_matrix_submodule W
  exact ⟨Module.finrank ℝ W, B, I, hs_le, hI_inj, hBI, hB_col, hB_abs, hB_interp⟩

end AuerbachPivotBasis

/-! ### Uniform Cube Quantization and Subspace-Cube Covering Codes -/

section SubspaceCubeCode

/-- Uniform `(2 * N + 1)`-point quantization grid on `[-1, 1]`, mapping `q : Fin (2 * N + 1)` to
`((q.1 : ℝ) - N) / N` (equal to `0` when `N = 0`). -/
noncomputable def uniformCubeGrid (N : ℕ) (q : Fin (2 * N + 1)) : ℝ :=
  ((q.val : ℝ) - (N : ℝ)) / (N : ℝ)

/-- Unapplied definitional unfolding of `Metric.uniformCubeGrid`. -/
theorem uniformCubeGrid_def (N : ℕ) :
    uniformCubeGrid N = fun q : Fin (2 * N + 1) ↦ ((q.val : ℝ) - (N : ℝ)) / (N : ℝ) := by
  rfl

@[simp, grind =]
theorem uniformCubeGrid_apply (N : ℕ) (q : Fin (2 * N + 1)) :
    uniformCubeGrid N q = ((q.val : ℝ) - (N : ℝ)) / (N : ℝ) := by
  rfl

/-- Every point of `Metric.uniformCubeGrid N` lies in `[-1, 1]`. -/
theorem abs_uniformCubeGrid_le_one (N : ℕ) (q : Fin (2 * N + 1)) :
    |uniformCubeGrid N q| ≤ 1 := by
  rw [uniformCubeGrid_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hq_le : (q.val : ℝ) ≤ 2 * (N : ℝ) := by
      have hnat : q.val ≤ 2 * N := Nat.le_of_lt_succ q.isLt
      exact_mod_cast hnat
    have hq_nonneg : 0 ≤ (q.val : ℝ) := Nat.cast_nonneg q.val
    rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos, abs_le]
    constructor <;> linarith

/-- Uniform quantization bound on `[-1, 1]`: for `1 ≤ N` and any `x ∈ [-1, 1]`, there exists a
grid index `q : Fin (2 * N + 1)` such that `|x - uniformCubeGrid N q| ≤ 1 / N`. -/
theorem exists_uniformCubeGrid_approx {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ q : Fin (2 * N + 1), |x - uniformCubeGrid N q| ≤ 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  let y : ℝ := (x + 1) * (N : ℝ)
  have hy_nonneg : 0 ≤ y := mul_nonneg (by linarith) hN_pos.le
  have hy_hi : y ≤ ((2 * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  let k : ℕ := ⌊y⌋₊
  have hk_le_y : (k : ℝ) ≤ y := Nat.floor_le hy_nonneg
  have hy_lt_succ : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
  have hk_le_2N : k ≤ 2 * N := Nat.floor_le_of_le hy_hi
  let q : Fin (2 * N + 1) := ⟨k, Nat.lt_succ_of_le hk_le_2N⟩
  refine ⟨q, ?_⟩
  rw [uniformCubeGrid_apply]
  have hdiff : x - ((q.val : ℝ) - (N : ℝ)) / (N : ℝ) = (y - (k : ℝ)) / (N : ℝ) := by
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    dsimp [q, y]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hN_pos]
  have habs_le : |y - (k : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  exact div_le_div_of_nonneg_right habs_le hN_pos.le

private lemma padded_auerbach_mulVec_eq
    {p s m : ℕ} (hs : s ≤ m) (B : Matrix (Fin p) (Fin s) ℝ) (I : Fin s → Fin p)
    (u : Fin p → ℝ) (hu : u = B.mulVec (fun t ↦ u (I t))) :
    let BPad : Matrix (Fin p) (Fin m) ℝ :=
      fun i k ↦ if hk : k.val < s then B i ⟨k.val, hk⟩ else 0
    let cPad : Fin m → ℝ :=
      fun k ↦ if hk : k.val < s then u (I ⟨k.val, hk⟩) else 0
    u = BPad.mulVec cPad := by
  intro BPad cPad
  ext i
  have hi := congrFun hu i
  rw [hi]
  dsimp [Matrix.mulVec, dotProduct]
  let emb : Fin s ↪ Fin m :=
    ⟨fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hs⟩,
      fun t₁ t₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsum_map :
      (∑ t : Fin s, B i t * u (I t)) = ∑ k ∈ Finset.univ.map emb, BPad i k * cPad k := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : (emb t).val < s := t.isLt
    have heq : (⟨(emb t).val, ht⟩ : Fin s) = t := Fin.ext rfl
    simp [BPad, cPad, ht, heq]
  rw [hsum_map]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not_mem ↦ ?_
  have hk_not_lt : ¬ k.val < s := by
    intro hk_lt
    apply hk_not_mem
    rw [Finset.mem_map]
    exact ⟨⟨k.val, hk_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [BPad, cPad, hk_not_lt]

private lemma exists_subspace_net_fin41_pow {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) :
    ∃ netFn : Fin (41 ^ m) → (Fin p → ℝ),
      ∀ w ∈ LinearMap.range A.mulVecLin, ‖w‖ ≤ 2 →
        ∃ idx : Fin (41 ^ m), ‖w - netFn idx‖ ≤ 1 / 10 := by
  classical
  let W : Submodule ℝ (Fin p → ℝ) := LinearMap.range A.mulVecLin
  obtain ⟨netSet, _, hnet_card, hnet_cov⟩ :=
    exists_net_closedBall (W := W) (R := 2) (δ := 1 / 10) (by norm_num) (by norm_num)
  have h41 : (1 + 2 * (2 : ℝ) / (1 / 10)) = 41 := by norm_num
  rw [h41] at hnet_card
  have hdim_le : Module.finrank ℝ W ≤ m := by
    calc Module.finrank ℝ W
        ≤ Module.finrank ℝ (Fin m → ℝ) := LinearMap.finrank_range_le A.mulVecLin
      _ = m := Module.finrank_fin_fun ℝ
  have hpow_le : (41 : ℝ) ^ Module.finrank ℝ W ≤ (41 : ℝ) ^ m :=
    pow_le_pow_right₀ (by norm_num) hdim_le
  have hcard_nat : netSet.card ≤ 41 ^ m := by
    have hcast : (netSet.card : ℝ) ≤ ((41 ^ m : ℕ) : ℝ) := by
      simpa using hnet_card.trans hpow_le
    exact Nat.cast_le.mp hcast
  let L : List W := netSet.toList
  have hlen : L.length ≤ 41 ^ m := by simpa [L] using hcard_nat
  let netFn : Fin (41 ^ m) → (Fin p → ℝ) :=
    fun idx ↦ if h : idx.val < L.length then (L[idx.val]).val else 0
  refine ⟨netFn, ?_⟩
  intro w hw_mem hw_norm
  obtain ⟨y, hy_mem, hwy⟩ := hnet_cov ⟨w, hw_mem⟩ hw_norm
  have hy_list : y ∈ L := Finset.mem_toList.mpr hy_mem
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hy_list
  let idx : Fin (41 ^ m) := ⟨k, lt_of_lt_of_le hk_lt hlen⟩
  refine ⟨idx, ?_⟩
  have hidx : netFn idx = y.val := by simp [netFn, idx, hk_lt, hk_eq]
  rw [hidx]
  exact hwy

/-- Quantized `ℓ_∞` subspace-cube covering code: for all `p m r : ℕ` with `1 ≤ m`, there exist
`K = (40 * m + 1) ^ (p * m) * 41 ^ (r * m)` and a decoding family
`decode : Fin K → Fin r → Fin p → ℝ` such that for every linear map
`T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)` and every `r`-tuple `u : Fin r → Fin p → ℝ` satisfying
`u j ∈ LinearMap.range T` and `∀ i, |u j i| ≤ 1` for each `j`, some codeword `code : Fin K`
approximates `u` within `3 / 20` in every coordinate `(j, i)`. -/
theorem exists_linf_subspace_cube_code {p m r : ℕ} (hm : 1 ≤ m) :
    ∃ (K : ℕ) (decode : Fin K → Fin r → Fin p → ℝ),
      K = (40 * m + 1) ^ (p * m) * 41 ^ (r * m) ∧
      (K : ℝ) ≤ ((40 * m + 1 : ℕ) : ℝ) ^ (p * m) * (41 : ℝ) ^ (r * m) ∧
      ∀ (T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (u : Fin r → Fin p → ℝ),
        (∀ j : Fin r, u j ∈ LinearMap.range T ∧ ∀ i : Fin p, |u j i| ≤ 1) →
        ∃ code : Fin K, ∀ j : Fin r, ∀ i : Fin p,
          |u j i - decode code j i| ≤ 3 / 20 := by
  classical
  let N : ℕ := 20 * m
  have hN1 : 1 ≤ N := by omega
  have h2N : 2 * N + 1 = 40 * m + 1 := by omega
  let GridIdx : Type := Fin (40 * m + 1)
  let grid : GridIdx → ℝ := fun q ↦ uniformCubeGrid N (q.cast h2N.symm)
  have hgrid_approx : ∀ x : ℝ, |x| ≤ 1 → ∃ q : GridIdx, |x - grid q| ≤ 1 / (N : ℝ) := by
    intro x hx
    obtain ⟨q₀, hq₀⟩ := exists_uniformCubeGrid_approx hN1 hx
    refine ⟨q₀.cast h2N, ?_⟩
    simpa [grid] using hq₀
  let qMat : (Fin p → Fin m → GridIdx) → Matrix (Fin p) (Fin m) ℝ :=
    fun Q i k ↦ grid (Q i k)
  let subOfQ : (Fin p → Fin m → GridIdx) → Submodule ℝ (Fin p → ℝ) :=
    fun Q ↦ LinearMap.range (qMat Q).mulVecLin
  have hnet_exists :
      ∀ Q : Fin p → Fin m → GridIdx,
        ∃ netFn : Fin (41 ^ m) → (Fin p → ℝ),
          ∀ w ∈ subOfQ Q, ‖w‖ ≤ 2 → ∃ idx : Fin (41 ^ m), ‖w - netFn idx‖ ≤ 1 / 10 :=
    fun Q ↦ exists_subspace_net_fin41_pow (qMat Q)
  choose netFn hnetFn using hnet_exists
  let CodeSpace : Type := (Fin p → Fin m → GridIdx) × (Fin r → Fin (41 ^ m))
  let K : ℕ := Fintype.card CodeSpace
  have hK_eq : K = (40 * m + 1) ^ (p * m) * 41 ^ (r * m) := by
    simp only [K, CodeSpace, GridIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m p, Nat.mul_comm m r]
  have hK_real : (K : ℝ) ≤ ((40 * m + 1 : ℕ) : ℝ) ^ (p * m) * (41 : ℝ) ^ (r * m) := by
    rw [hK_eq]
    push_cast
    exact le_rfl
  let eCode : Fin K ≃ CodeSpace := (Fintype.equivFin CodeSpace).symm
  let decode : Fin K → Fin r → Fin p → ℝ :=
    fun code j ↦ netFn (eCode code).1 ((eCode code).2 j)
  refine ⟨K, decode, hK_eq, hK_real, ?_⟩
  intro T u hu
  obtain ⟨s, B, I, hs_le, _, _, _, hB_abs, hB_interp⟩ := exists_auerbach_pivot_matrix T
  let BPad : Matrix (Fin p) (Fin m) ℝ :=
    fun i k ↦ if hk : k.val < s then B i ⟨k.val, hk⟩ else 0
  have hBPad_abs : ∀ i : Fin p, ∀ k : Fin m, |BPad i k| ≤ 1 := by
    intro i k
    by_cases hk : k.val < s
    · simp [BPad, hk, hB_abs i ⟨k.val, hk⟩]
    · simp [BPad, hk]
  let cPad : Fin r → Fin m → ℝ :=
    fun j k ↦ if hk : k.val < s then u j (I ⟨k.val, hk⟩) else 0
  have hcPad_abs : ∀ j : Fin r, ∀ k : Fin m, |cPad j k| ≤ 1 := by
    intro j k
    by_cases hk : k.val < s
    · simp [cPad, hk, (hu j).2 (I ⟨k.val, hk⟩)]
    · simp [cPad, hk]
  have hu_pad : ∀ j : Fin r, u j = BPad.mulVec (cPad j) :=
    fun j ↦ padded_auerbach_mulVec_eq hs_le B I (u j) (hB_interp (u j) (hu j).1)
  have hQ_exists :
      ∀ i : Fin p, ∀ k : Fin m, ∃ q : GridIdx, |BPad i k - grid q| ≤ 1 / (N : ℝ) :=
    fun i k ↦ hgrid_approx (BPad i k) (hBPad_abs i k)
  choose Q hQ using hQ_exists
  let w : Fin r → Fin p → ℝ := fun j ↦ (qMat Q).mulVec (cPad j)
  have hw_err : ∀ j : Fin r, ∀ i : Fin p, |u j i - w j i| ≤ 1 / 20 := by
    intro j i
    have hdiff :
        u j i - w j i = ∑ k : Fin m, (BPad i k - qMat Q i k) * cPad j k := by
      rw [hu_pad j]
      simp [w, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc |∑ k : Fin m, (BPad i k - qMat Q i k) * cPad j k|
        ≤ ∑ k : Fin m, |(BPad i k - qMat Q i k) * cPad j k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin m, |BPad i k - qMat Q i k| * |cPad j k| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ _k : Fin m, (1 / (N : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul (hQ i k) (hcPad_abs j k) (abs_nonneg _) (by positivity)
      _ = (m : ℝ) * (1 / (20 * (m : ℝ))) := by
          simp [N]
      _ = 1 / 20 := by
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  have hw_mem : ∀ j : Fin r, w j ∈ subOfQ Q := fun j ↦ ⟨cPad j, rfl⟩
  have hw_norm : ∀ j : Fin r, ‖w j‖ ≤ 2 := by
    intro j
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have h1 : |u j i| ≤ 1 := (hu j).2 i
    have h2 : |u j i - w j i| ≤ 1 / 20 := hw_err j i
    have htri : |w j i| ≤ |u j i| + |u j i - w j i| := by
      calc |w j i| = |u j i - (u j i - w j i)| := by ring_nf
        _ ≤ |u j i| + |u j i - w j i| := abs_sub _ _
    linarith
  have hidx_exists :
      ∀ j : Fin r, ∃ idx : Fin (41 ^ m), ‖w j - netFn Q idx‖ ≤ 1 / 10 :=
    fun j ↦ hnetFn Q (w j) (hw_mem j) (hw_norm j)
  choose idxTuple hidxTuple using hidx_exists
  let code : Fin K := eCode.symm (Q, idxTuple)
  refine ⟨code, ?_⟩
  intro j i
  have hdec : decode code j = netFn Q (idxTuple j) := by
    simp [decode, code]
  rw [hdec]
  have hcoord : |w j i - netFn Q (idxTuple j) i| ≤ 1 / 10 := by
    have hpi : ‖(w j - netFn Q (idxTuple j)) i‖ ≤ ‖w j - netFn Q (idxTuple j)‖ :=
      norm_le_pi_norm (w j - netFn Q (idxTuple j)) i
    simpa [Real.norm_eq_abs] using hpi.trans (hidxTuple j)
  have herr1 : |u j i - w j i| ≤ 1 / 20 := hw_err j i
  calc |u j i - netFn Q (idxTuple j) i|
      = |(u j i - w j i) + (w j i - netFn Q (idxTuple j) i)| := by ring_nf
    _ ≤ |u j i - w j i| + |w j i - netFn Q (idxTuple j) i| := abs_add_le _ _
    _ ≤ 1 / 20 + 1 / 10 := add_le_add herr1 hcoord
    _ = 3 / 20 := by norm_num

end SubspaceCubeCode

/-! ### Concrete Non-Degenerate Witnesses in `Fin 3 → ℝ` -/

section ConcreteWitnesses

/-- The `8` sign-corner vertices `{-1, 1}^3` of the unit cube in `Fin 3 → ℝ`. -/
noncomputable def cubeCornersFin3 : Finset (Fin 3 → ℝ) :=
  (Finset.univ : Finset (Fin 3 → Bool)).image
    fun b i ↦ if b i then (1 : ℝ) else (-1 : ℝ)

/-- Definitional unfolding of `Metric.cubeCornersFin3`. -/
theorem cubeCornersFin3_def :
    cubeCornersFin3 =
      (Finset.univ : Finset (Fin 3 → Bool)).image
        (fun b i ↦ if b i then (1 : ℝ) else (-1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_cubeCornersFin3 {x : Fin 3 → ℝ} :
    x ∈ cubeCornersFin3 ↔ ∃ b : Fin 3 → Bool, x = fun i ↦ if b i then (1 : ℝ) else (-1 : ℝ) := by
  classical
  rw [cubeCornersFin3_def, Finset.mem_image]
  constructor
  · rintro ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, Finset.mem_univ b, rfl⟩

/-- Sharpness witness for `Metric.card_le_of_norm_le_of_pairwise_norm_sub_ge` on `Fin 3 → ℝ`:
the `8`-point set `Metric.cubeCornersFin3` lies in the unit `ℓ_∞` ball, is `2`-separated, and
attains the exact volumetric upper bound `(1 + 2 * 1 / 2) ^ Module.finrank ℝ (Fin 3 → ℝ) = 8`. -/
theorem card_cubeCornersFin3_eq_bound :
    (∀ x ∈ cubeCornersFin3, ‖x‖ ≤ 1) ∧
    (∀ x ∈ cubeCornersFin3, ∀ y ∈ cubeCornersFin3, x ≠ y → (2 : ℝ) ≤ ‖x - y‖) ∧
    cubeCornersFin3.card = 8 ∧
    (cubeCornersFin3.card : ℝ) =
      (1 + 2 * (1 : ℝ) / 2) ^ Module.finrank ℝ (Fin 3 → ℝ) := by
  let corner : (Fin 3 → Bool) → (Fin 3 → ℝ) :=
    fun b i ↦ if b i then (1 : ℝ) else (-1 : ℝ)
  have hcorner_inj : Function.Injective corner := by
    intro b₁ b₂ hEq
    ext i
    have hi := congrFun hEq i
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [corner, hb₁, hb₂] at hi ⊢
    all_goals norm_num at hi
  have hcard : cubeCornersFin3.card = 8 := by
    rw [cubeCornersFin3_def, Finset.card_image_of_injective _ hcorner_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  refine ⟨?_, ?_, hcard, ?_⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := mem_cubeCornersFin3.mp hx
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    cases b i <;> simp
  · intro x hx y hy hxy
    obtain ⟨b₁, rfl⟩ := mem_cubeCornersFin3.mp hx
    obtain ⟨b₂, rfl⟩ := mem_cubeCornersFin3.mp hy
    have hne_b : b₁ ≠ b₂ := fun h ↦ hxy (congrArg corner h)
    have hex_i : ∃ i : Fin 3, b₁ i ≠ b₂ i := by
      by_contra! hall
      exact hne_b (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    have hcoord : (2 : ℝ) ≤ ‖(corner b₁ - corner b₂) i‖ := by
      cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [corner, hb₁, hb₂] at hi ⊢
      all_goals norm_num
    exact hcoord.trans (norm_le_pi_norm (corner b₁ - corner b₂) i)
  · rw [hcard, Module.finrank_fin_fun]
    norm_num

/-- Non-axis-aligned two-dimensional plane embedding `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)` sending
`(x₀, x₁)` to `(x₀ + x₁, x₀ - x₁, 2 * x₀)`. -/
def auerbachPlaneMapFin3 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 0 + v 1, v 0 - v 1, 2 * v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Unapplied definitional characterization of `Metric.auerbachPlaneMapFin3`. -/
theorem auerbachPlaneMapFin3_def :
    (auerbachPlaneMapFin3 : (Fin 2 → ℝ) → (Fin 3 → ℝ)) =
      fun v ↦ ![v 0 + v 1, v 0 - v 1, 2 * v 0] := by
  rfl

@[simp, grind =]
theorem auerbachPlaneMapFin3_apply (v : Fin 2 → ℝ) :
    auerbachPlaneMapFin3 v = ![v 0 + v 1, v 0 - v 1, 2 * v 0] := by
  rfl

/-- Concrete non-degenerate `Fin 3 → ℝ` witness for `Metric.exists_auerbach_pivot_matrix`: the
range of `Metric.auerbachPlaneMapFin3` has dimension `s = 2` (`0 < s < 3`) and admits an Auerbach
pivot matrix `B : Matrix (Fin 3) (Fin 2) ℝ` with `|B i t| ≤ 1` and injective pivot indices
`I : Fin 2 → Fin 3`. -/
theorem exists_auerbach_pivot_matrix_fin3_witness :
    Module.finrank ℝ (LinearMap.range auerbachPlaneMapFin3) = 2 ∧
    ∃ (B : Matrix (Fin 3) (Fin 2) ℝ) (I : Fin 2 → Fin 3),
      Function.Injective I ∧
      B.submatrix I id = 1 ∧
      (∀ i : Fin 3, ∀ t : Fin 2, |B i t| ≤ 1) ∧
      ∀ u ∈ LinearMap.range auerbachPlaneMapFin3, u = B.mulVec (fun t ↦ u (I t)) := by
  have hinj : Function.Injective auerbachPlaneMapFin3 := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [auerbachPlaneMapFin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i
    fin_cases i <;> simp at * <;> linarith
  have hdim : Module.finrank ℝ (LinearMap.range auerbachPlaneMapFin3) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  refine ⟨hdim, ?_⟩
  obtain ⟨B, I, hI_inj, hBI, _, hB_abs, hB_interp⟩ :=
    exists_auerbach_pivot_matrix_submodule (LinearMap.range auerbachPlaneMapFin3)
  let e : Fin (Module.finrank ℝ (LinearMap.range auerbachPlaneMapFin3)) ≃ Fin 2 :=
    finCongr hdim
  let B' : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i t ↦ B i (e.symm t)
  let I' : Fin 2 → Fin 3 := fun t ↦ I (e.symm t)
  refine ⟨B', I', hI_inj.comp e.symm.injective, ?_, ?_, ?_⟩
  · ext r t
    have hentry := congrFun (congrFun hBI (e.symm r)) (e.symm t)
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, e.symm.injective.eq_iff] at hentry
    simpa [B', I', Matrix.one_apply] using hentry
  · intro i t
    simpa [B'] using hB_abs i (e.symm t)
  · intro u hu
    conv_lhs => rw [hB_interp u hu]
    ext i
    dsimp [Matrix.mulVec, dotProduct, B', I']
    exact e.symm.sum_comp (fun k ↦ B i k * u (I k)) |>.symm

end ConcreteWitnesses

end Metric
