/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.MinkowskiContent.BoxEquivalence

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Steiner Sausage Formula and Minkowski Content of Embedded Unit Cubes

This module develops the embedded unit $m$-cube
$K_m = [0, 1]^m \times \{0\}^{n - m} \subseteq \mathbb{R}^n$ (`MeasureTheory.embeddedUnitCube m n`)
for $m \le n$, its $k$-dimensional face counts `MeasureTheory.cubeFaceCount m k`, the exact
Steiner polynomial volume formula `MeasureTheory.volume_cthickening_embeddedUnitCube` for the
closed $\varepsilon$-thickening (`Metric.cthickening`), its planar square specialization
`MeasureTheory.volume_cthickening_embeddedUnitCube_two_two`, and the resulting $m$-dimensional
Minkowski measurability, Minkowski non-degeneracy, and box-counting dimension evaluations.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MeasureTheory.embeddedUnitCube`: the embedded unit $m$-cube
  $[0, 1]^m \times \{0\}^{n - m} \subseteq \mathbb{R}^n$.
* `MeasureTheory.cubeFaceCount`: $k$-dimensional face count $\binom{m}{k} 2^{m - k}$.

## Main results

* `MeasureTheory.mem_embeddedUnitCube_iff`, `MeasureTheory.zero_mem_embeddedUnitCube`,
  `MeasureTheory.nonempty_embeddedUnitCube`, `MeasureTheory.isCompact_embeddedUnitCube`,
  `MeasureTheory.isClosed_embeddedUnitCube`, `MeasureTheory.isBounded_embeddedUnitCube`:
  coordinatewise membership and topological API for `MeasureTheory.embeddedUnitCube`.
* `MeasureTheory.cubeFaceCount_self`, `MeasureTheory.cubeFaceCount_zero`,
  `MeasureTheory.cubeFaceCount_two_zero`, `MeasureTheory.cubeFaceCount_two_one`:
  face-count evaluations.
* `MeasureTheory.volume_cthickening_embeddedUnitCube`,
  `MeasureTheory.volume_cthickening_embeddedUnitCube_eq_sum_choose`,
  `MeasureTheory.volume_cthickening_embeddedUnitCube_two_two`: exact Steiner sausage volume
  polynomial for $K_m \subseteq \mathbb{R}^n$ ($m \le n$) and the $m = n = 2$ specialization
  $1 + 4\varepsilon + \pi\varepsilon^2$.
* `MeasureTheory.tendsto_volume_cthickening_embeddedUnitCube`,
  `MeasureTheory.hasMinkowskiContent_embeddedUnitCube`,
  `MeasureTheory.isMinkowskiNonDegenerate_embeddedUnitCube`,
  `MeasureTheory.upperBoxDim_embeddedUnitCube`,
  `MeasureTheory.lowerBoxDim_embeddedUnitCube`: normalized $m$-dimensional Minkowski content
  limit `1`, Minkowski non-degeneracy, and upper/lower box-counting dimensions equal to `m`.

## References

* H. Federer, *Geometric Measure Theory*, Springer, 1996, doi:10.1007/978-3-642-62010-2.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Univ. Press, 2000, doi:10.1093/oso/9780198502456.001.0001.
* E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, 1984,
  doi:10.1007/978-1-4684-9486-0.
* Siniša Miličić, *Box counting dimensions of generalised fractal nests*, arXiv:1802.00870
  (2018) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Real Topology
open Set

namespace MeasureTheory

/-! ### Embedded Unit $m$-Cube and Face Counts -/

section Definitions

/-- The unit $m$-cube $[0, 1]^m \times \{0\}^{n - m}$ embedded in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def embeddedUnitCube (m n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, if (i : ℕ) < m then x i ∈ Set.Icc (0 : ℝ) 1 else x i = 0}

/-- Definitional unfolding of `MeasureTheory.embeddedUnitCube`. -/
theorem embeddedUnitCube_def (m n : ℕ) :
    embeddedUnitCube m n =
      {x | ∀ i : Fin n, if (i : ℕ) < m then x i ∈ Set.Icc (0 : ℝ) 1 else x i = 0} :=
  rfl

/-- Coordinatewise membership characterization of `MeasureTheory.embeddedUnitCube`. -/
theorem mem_embeddedUnitCube_iff {m n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ embeddedUnitCube m n ↔
      ∀ i : Fin n, if (i : ℕ) < m then x i ∈ Set.Icc (0 : ℝ) 1 else x i = 0 :=
  Iff.rfl

/-- The origin belongs to `MeasureTheory.embeddedUnitCube m n`. -/
theorem zero_mem_embeddedUnitCube (m n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ embeddedUnitCube m n := by
  intro i
  split_ifs <;> simp

/-- `MeasureTheory.embeddedUnitCube m n` is nonempty. -/
theorem nonempty_embeddedUnitCube (m n : ℕ) : (embeddedUnitCube m n).Nonempty :=
  ⟨0, zero_mem_embeddedUnitCube m n⟩

/-- `MeasureTheory.embeddedUnitCube m n` is compact. -/
theorem isCompact_embeddedUnitCube (m n : ℕ) : IsCompact (embeddedUnitCube m n) := by
  let S : Set (Fin n → ℝ) :=
    Set.pi Set.univ (fun i : Fin n ↦ if (i : ℕ) < m then Set.Icc (0 : ℝ) 1 else {0})
  have hS : IsCompact S := isCompact_univ_pi fun i ↦ by
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_singleton
  have himg : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' S =
      embeddedUnitCube m n := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_embeddedUnitCube_iff, S]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i
      by_cases hi : (i : ℕ) < m <;> simpa [hi] using hyi
    · intro hx
      refine ⟨WithLp.ofLp x, fun i ↦ ?_, rfl⟩
      have hxi := hx i
      by_cases hi : (i : ℕ) < m <;> simpa [hi] using hxi
  rw [← himg]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- `MeasureTheory.embeddedUnitCube m n` is closed. -/
theorem isClosed_embeddedUnitCube (m n : ℕ) : IsClosed (embeddedUnitCube m n) :=
  (isCompact_embeddedUnitCube m n).isClosed

/-- `MeasureTheory.embeddedUnitCube m n` is bounded. -/
theorem isBounded_embeddedUnitCube (m n : ℕ) : Bornology.IsBounded (embeddedUnitCube m n) :=
  (isCompact_embeddedUnitCube m n).isBounded

/-- The number of $k$-dimensional faces of the $m$-dimensional cube, $\binom{m}{k} 2^{m - k}$. -/
@[expose] def cubeFaceCount (m k : ℕ) : ℕ := m.choose k * 2 ^ (m - k)

/-- Definitional unfolding of `MeasureTheory.cubeFaceCount`. -/
theorem cubeFaceCount_def (m k : ℕ) : cubeFaceCount m k = m.choose k * 2 ^ (m - k) := rfl

/-- An $m$-cube has a single $m$-dimensional face (itself). -/
@[simp, grind =]
theorem cubeFaceCount_self (m : ℕ) : cubeFaceCount m m = 1 := by
  simp [cubeFaceCount]

/-- An $m$-cube has $2^m$ vertices ($0$-dimensional faces). -/
@[simp, grind =]
theorem cubeFaceCount_zero (m : ℕ) : cubeFaceCount m 0 = 2 ^ m := by
  simp [cubeFaceCount]

/-- A $2$-cube (square) has $4$ vertices ($0$-dimensional faces). -/
theorem cubeFaceCount_two_zero : cubeFaceCount 2 0 = 4 := by
  rw [cubeFaceCount_zero]
  norm_num

/-- A $2$-cube (square) has $4$ edges ($1$-dimensional faces). -/
theorem cubeFaceCount_two_one : cubeFaceCount 2 1 = 4 := by
  norm_num [cubeFaceCount]

end Definitions

/-! ### Steiner Sausage Volume Formula -/

section SteinerVolume

private noncomputable def unitComplShift (t : ℝ) : ℝ :=
  if t < 0 then t else t - 1

private noncomputable def unitDistCoord (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0 : ℝ) 1 then 0 else unitComplShift t

private lemma unitDistCoord_eq_sub_clamp (t : ℝ) :
    unitDistCoord t = t - max 0 (min 1 t) := by
  dsimp only [unitDistCoord, unitComplShift]
  split_ifs with h1 h2
  · rw [min_eq_right h1.2, max_eq_right h1.1, sub_self]
  · rw [min_eq_right (by linarith), max_eq_left h2.le, sub_zero]
  · have ht1 : 1 < t := by
      by_contra! h
      exact h1 ⟨not_lt.mp h2, h⟩
    rw [min_eq_left ht1.le, max_eq_right zero_le_one]

private lemma continuous_unitDistCoord : Continuous unitDistCoord := by
  have h : unitDistCoord = fun t : ℝ ↦ t - max 0 (min 1 t) :=
    funext unitDistCoord_eq_sub_clamp
  rw [h]
  fun_prop

private lemma abs_sub_clamp_le {t z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |t - max 0 (min 1 t)| ≤ |t - z| := by
  rw [← unitDistCoord_eq_sub_clamp]
  dsimp only [unitDistCoord, unitComplShift]
  split_ifs with h1 h2
  · rw [abs_zero]
    exact abs_nonneg _
  · rw [abs_of_neg h2, abs_of_neg (by linarith [hz.1])]
    linarith [hz.1]
  · have ht1 : 1 < t := by
      by_contra! h
      exact h1 ⟨not_lt.mp h2, h⟩
    rw [abs_of_pos (sub_pos.mpr ht1), abs_of_pos (sub_pos.mpr (hz.2.trans_lt ht1))]
    linarith [hz.2]

private lemma mem_cthickening_embeddedUnitCube_iff {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ Metric.cthickening ε (embeddedUnitCube m n) ↔
      ∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2 := by
  rw [(isCompact_embeddedUnitCube m n).cthickening_eq_biUnion_closedBall hε, Set.mem_iUnion₂]
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ if (i : ℕ) < m then max 0 (min 1 (x i)) else 0)
  have hy_mem : y ∈ embeddedUnitCube m n := by
    intro i
    dsimp [y]
    split_ifs with hi
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · rfl
  have hdist_y : dist x y ^ 2 =
      ∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
    dsimp [y]
    split_ifs
    · rw [unitDistCoord_eq_sub_clamp]
    · rw [sub_zero]
  constructor
  · rintro ⟨z, hz, hxz⟩
    rw [Metric.mem_closedBall] at hxz
    have hle : dist x y ^ 2 ≤ dist x z ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      have hzi := hz i
      dsimp [y]
      split_ifs with hi
      · simp only [hi, ↓reduceIte] at hzi
        exact sq_le_sq.mpr (by simpa [abs_abs] using abs_sub_clamp_le hzi)
      · simp only [hi, ↓reduceIte] at hzi
        rw [hzi, sub_zero]
    rw [← hdist_y]
    exact hle.trans (pow_le_pow_left₀ dist_nonneg hxz 2)
  · intro hsum
    refine ⟨y, hy_mem, ?_⟩
    rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hε, hdist_y]
    exact hsum

private lemma measurePreserving_unitComplShift :
    MeasurePreserving unitComplShift ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)ᶜ)
      volume where
  measurable := Measurable.ite measurableSet_Iio measurable_id (measurable_id.sub_const 1)
  map_eq := by
    have hcompl : (Set.Icc (0 : ℝ) 1)ᶜ = Set.Iio 0 ∪ Set.Ioi 1 := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
    have hdisj_l : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun t ht0 ht1 ↦
        (Set.mem_Iio.mp ht0).not_ge (zero_le_one.trans (Set.mem_Ioi.mp ht1).le)
    have hcompl0 : ({0} : Set ℝ)ᶜ = Set.Iio 0 ∪ Set.Ioi 0 := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio,
        Set.mem_Ioi, ne_iff_lt_or_gt]
    have hdisj_r : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun t ht0 ht1 ↦ (Set.mem_Iio.mp ht0).not_gt (Set.mem_Ioi.mp ht1)
    have hm : Measurable unitComplShift :=
      Measurable.ite measurableSet_Iio measurable_id (measurable_id.sub_const 1)
    ext s hs
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), hcompl,
      Set.inter_union_distrib_left,
      measure_union (hdisj_l.mono Set.inter_subset_right Set.inter_subset_right)
        ((hm hs).inter measurableSet_Ioi)]
    have h1 : unitComplShift ⁻¹' s ∩ Set.Iio 0 = s ∩ Set.Iio 0 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
      exact ⟨fun ⟨hts, ht0⟩ ↦ ⟨by simpa [unitComplShift, ht0] using hts, ht0⟩,
        fun ⟨hts, ht0⟩ ↦ ⟨by simpa [unitComplShift, ht0] using hts, ht0⟩⟩
    have h2 : unitComplShift ⁻¹' s ∩ Set.Ioi 1 = (fun t : ℝ ↦ t - 1) ⁻¹' (s ∩ Set.Ioi 0) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
      constructor
      · rintro ⟨hts, ht1⟩
        have ht0 : ¬ t < 0 := not_lt.mpr (by linarith)
        simp only [unitComplShift, ht0, ↓reduceIte] at hts
        exact ⟨hts, by linarith⟩
      · rintro ⟨hts, ht0'⟩
        have ht1 : 1 < t := by linarith
        have ht0 : ¬ t < 0 := not_lt.mpr (by linarith)
        exact ⟨by simpa [unitComplShift, ht0] using hts, ht1⟩
    have hsub : volume ((fun t : ℝ ↦ t - 1) ⁻¹' (s ∩ Set.Ioi 0)) = volume (s ∩ Set.Ioi 0) :=
      (measurePreserving_sub_right (volume : Measure ℝ) 1).measure_preimage
        (hs.inter measurableSet_Ioi).nullMeasurableSet
    rw [h1, h2, hsub, ← measure_union
        (hdisj_r.mono Set.inter_subset_right Set.inter_subset_right)
        (hs.inter measurableSet_Ioi), ← Set.inter_union_distrib_left, ← hcompl0,
      ← Measure.restrict_apply hs, restrict_compl_singleton]

private lemma volume_unitBall_pi {ι : Type*} [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε) :
    volume {z : ι → ℝ | ∑ i : ι, z i ^ 2 ≤ ε ^ 2} =
      ENNReal.ofReal ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) /
        Real.Gamma ((Fintype.card ι : ℝ) / 2 + 1)) * ε ^ Fintype.card ι) := by
  by_cases hne : Nonempty ι
  · have : Nonempty ι := hne
    have hset : {z : ι → ℝ | ∑ i : ι, z i ^ 2 ≤ ε ^ 2} =
        {z : ι → ℝ | (∑ i : ι, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ε} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      have hsq : ∑ i : ι, |z i| ^ (2 : ℝ) = ∑ i : ι, z i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.rpow_two, sq_abs]
      rw [hsq, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hε, h⟩⟩).symm
    rw [hset, MeasureTheory.volume_sum_rpow_le ι (p := (2 : ℝ)) (by norm_num) ε,
      ← ENNReal.ofReal_pow hε, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hgamma_half : 2 * Real.Gamma (1 / 2 + 1) = √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [hgamma_half, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul Real.pi_pos.le, one_div_mul_eq_div]
    ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hset : {z : ι → ℝ | ∑ i : ι, z i ^ 2 ≤ ε ^ 2} = Set.univ := by
      ext z
      simp [sq_nonneg]
    rw [hset, MeasureTheory.volume_pi, Measure.pi_of_empty (fun _ ↦ volume),
      Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, Fintype.card_eq_zero]
    simp

private def memFinsetPred {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : Prop :=
  i ∈ J

private lemma measurableSet_cubePiece {m n : ℕ} (ε : ℝ) (M J : Finset (Fin n)) :
    MeasurableSet {x : Fin n → ℝ |
      (∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2) ∧
      ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} := by
  classical
  have hsplit : {x : Fin n → ℝ |
      (∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2) ∧
      ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} =
      {x : Fin n → ℝ |
        ∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2} ∩
      ⋂ i ∈ M, {x : Fin n → ℝ | i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp
  rw [hsplit]
  refine MeasurableSet.inter ?_ (M.measurableSet_biInter fun i hi ↦ ?_)
  · have hcont : Continuous (fun x : Fin n → ℝ ↦
        ∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2) := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      split_ifs
      · exact (continuous_unitDistCoord.comp (continuous_apply i)).pow 2
      · exact (continuous_apply i).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  · have hmem : ∀ i ∈ M, {x : Fin n → ℝ | i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} =
        (fun x ↦ x i) ⁻¹' (if i ∈ J then Set.Icc (0 : ℝ) 1 else (Set.Icc (0 : ℝ) 1)ᶜ) := by
      intro i _
      ext x
      by_cases hi : i ∈ J <;> simp [hi]
    rw [hmem i hi]
    split_ifs
    · exact measurableSet_Icc.preimage (measurable_pi_apply i)
    · exact measurableSet_Icc.compl.preimage (measurable_pi_apply i)

private lemma volume_cubePiece_preimage {m n : ℕ} (ε : ℝ)
    (M J : Finset (Fin n)) [DecidablePred (memFinsetPred J)]
    (hM : M = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m))
    (hJM : J ⊆ M) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (memFinsetPred J)).symm ⁻¹'
        {x : Fin n → ℝ |
          (∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2) ∧
          ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} =
      (Set.univ.pi fun _ : {i : Fin n // memFinsetPred J i} ↦ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.univ.pi (fun i : {i : Fin n // ¬ memFinsetPred J i} ↦
        if i.val ∈ M then (Set.Icc (0 : ℝ) 1)ᶜ else Set.univ) ∩
      (fun y (i : {i : Fin n // ¬ memFinsetPred J i}) ↦
        if i.val ∈ M then unitComplShift (y i) else y i) ⁻¹'
        {z : {i : Fin n // ¬ memFinsetPred J i} → ℝ | ∑ i, z i ^ 2 ≤ ε ^ 2}) := by
  classical
  let p := memFinsetPred J
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  ext ⟨y₁, y₂⟩
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i =
        (∑ i : {i : Fin n // p i}, f i.val) + (∑ i : {i : Fin n // ¬ p i}, f i.val) :=
    fun f ↦ (Fintype.sum_subtype_add_sum_subtype p f).symm
  have hsum_eq :
      ∑ i : Fin n,
        (if (i : ℕ) < m then unitDistCoord (e.symm (y₁, y₂) i) else e.symm (y₁, y₂) i) ^ 2 =
        (∑ i : {i : Fin n // p i}, (unitDistCoord (y₁ i)) ^ 2) +
        (∑ i : {i : Fin n // ¬ p i},
          (if i.val ∈ M then unitDistCoord (y₂ i) else y₂ i) ^ 2) := by
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiM : (i.val : ℕ) < m := by
        have := hJM i.property
        rw [hM, Finset.mem_filter] at this
        exact this.2
      have hval : e.symm (y₁, y₂) i.val = y₁ i := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.property]
      simp only [hiM, ↓reduceIte, hval]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : e.symm (y₁, y₂) i.val = y₂ i := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.property]
      rw [hval]
      by_cases him : (i.val : ℕ) < m
      · have himM : i.val ∈ M := by simp [hM, him]
        simp [him, himM]
      · have himM : i.val ∉ M := by simp [hM, him]
        simp [him, himM]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff,
    Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hsum, hiff⟩
    have hy₁ : ∀ i : {i : Fin n // p i}, y₁ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hval : e.symm (y₁, y₂) i.val = y₁ i := by
        simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.property]
      exact hval ▸ (hiff i.val (hJM i.property)).mp i.property
    have hy₂_S : ∀ i : {i : Fin n // ¬ p i},
        y₂ i ∈ if i.val ∈ M then (Set.Icc (0 : ℝ) 1)ᶜ else Set.univ := fun i ↦ by
      split_ifs with hiM
      · have hval : e.symm (y₁, y₂) i.val = y₂ i := by
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, i.property]
        rw [← hval, Set.mem_compl_iff, ← hiff i.val hiM]
        exact i.property
      · trivial
    have hzero₁ : ∑ i : {i : Fin n // p i}, (unitDistCoord (y₁ i)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [unitDistCoord, hy₁ i]
    have hsum₂ : ∑ i : {i : Fin n // ¬ p i},
        (if i.val ∈ M then unitComplShift (y₂ i) else y₂ i) ^ 2 ≤ ε ^ 2 := by
      rw [hsum_eq, hzero₁, zero_add] at hsum
      refine le_trans (le_of_eq ?_) hsum
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hiM
      · have hnot : y₂ i ∉ Set.Icc (0 : ℝ) 1 := by simpa [hiM] using hy₂_S i
        simp [unitDistCoord, hnot]
      · rfl
    exact ⟨hy₁, hy₂_S, hsum₂⟩
  · rintro ⟨hy₁, hy₂_S, hsum₂⟩
    refine ⟨?_, ?_⟩
    · have hzero₁ : ∑ i : {i : Fin n // p i}, (unitDistCoord (y₁ i)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [unitDistCoord, hy₁ i]
      rw [hsum_eq, hzero₁, zero_add]
      refine le_trans (le_of_eq ?_) hsum₂
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hiM
      · have hnot : y₂ i ∉ Set.Icc (0 : ℝ) 1 := by simpa [hiM] using hy₂_S i
        simp [unitDistCoord, hnot]
      · rfl
    · intro i hiM
      by_cases hiJ : p i
      · have hval : e.symm (y₁, y₂) i = y₁ ⟨i, hiJ⟩ := by
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hiJ]
        exact hval ▸ ⟨fun _ ↦ hy₁ ⟨i, hiJ⟩, fun _ ↦ hiJ⟩
      · have hval : e.symm (y₁, y₂) i = y₂ ⟨i, hiJ⟩ := by
          simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hiJ]
        have hnot : y₂ ⟨i, hiJ⟩ ∉ Set.Icc (0 : ℝ) 1 := by simpa [hiM] using hy₂_S ⟨i, hiJ⟩
        exact hval ▸ ⟨fun h ↦ absurd h hiJ, fun h ↦ absurd h hnot⟩

private lemma volume_cubePiece {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (M J : Finset (Fin n)) (hM : M = Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m))
    (hJM : J ⊆ M) :
    volume {x : Fin n → ℝ |
        (∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2) ∧
        ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} =
      ENNReal.ofReal ((Real.pi ^ (((n - J.card : ℕ) : ℝ) / 2) /
        Real.Gamma (((n - J.card : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - J.card)) := by
  classical
  let p : Fin n → Prop := memFinsetPred J
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p).symm
  let A : Set ({i : Fin n // p i} → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let S : {i : Fin n // ¬ p i} → Set ℝ :=
    fun i ↦ if i.val ∈ M then (Set.Icc (0 : ℝ) 1)ᶜ else Set.univ
  let F : ({i : Fin n // ¬ p i} → ℝ) → ({i : Fin n // ¬ p i} → ℝ) :=
    fun y i ↦ if i.val ∈ M then unitComplShift (y i) else y i
  let C : Set ({i : Fin n // ¬ p i} → ℝ) := {z | ∑ i, z i ^ 2 ≤ ε ^ 2}
  let B : Set ({i : Fin n // ¬ p i} → ℝ) := Set.univ.pi S ∩ F ⁻¹' C
  have hpre : e.symm ⁻¹' {x : Fin n → ℝ |
      (∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2) ∧
      ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1} = A ×ˢ B :=
    volume_cubePiece_preimage ε M J hM hJM
  have hpiece_meas := measurableSet_cubePiece (m := m) ε M J
  rw [← hmp.measure_preimage hpiece_meas.nullMeasurableSet, hpre, Measure.volume_eq_prod,
    Measure.prod_prod]
  have hA : volume A = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  have hF_mp : MeasurePreserving F (Measure.pi fun i ↦ (volume : Measure ℝ).restrict (S i))
      volume := by
    rw [MeasureTheory.volume_pi]
    refine measurePreserving_pi (fun i ↦ (volume : Measure ℝ).restrict (S i))
      (fun _ ↦ (volume : Measure ℝ)) (f := fun i t ↦ if i.val ∈ M then unitComplShift t else t)
      fun i ↦ ?_
    dsimp only [S]
    split_ifs
    · exact measurePreserving_unitComplShift
    · simp only [Measure.restrict_univ]
      exact MeasurePreserving.id volume
  have hC_meas : MeasurableSet C := by
    have hcont : Continuous (fun z : {i : Fin n // ¬ p i} → ℝ ↦ ∑ i, z i ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  have hB : volume B = volume C := by
    have hS_meas : MeasurableSet (Set.univ.pi S) := by
      refine MeasurableSet.univ_pi fun i ↦ ?_
      dsimp only [S]
      split_ifs
      · exact measurableSet_Icc.compl
      · exact MeasurableSet.univ
    dsimp only [B]
    rw [Set.inter_comm, ← Measure.restrict_apply' hS_meas, MeasureTheory.volume_pi,
      Measure.restrict_pi_pi]
    exact hF_mp.measure_preimage hC_meas.nullMeasurableSet
  have hcard_p : Fintype.card {i : Fin n // p i} = J.card := by
    rw [← Fintype.card_coe J]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  have hcard : Fintype.card {i : Fin n // ¬ p i} = n - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_p]
  rw [hA, one_mul, hB, volume_unitBall_pi hε, hcard]

/-- Exact Steiner sausage volume formula for the closed $\varepsilon$-thickening of the embedded
unit $m$-cube $K_m \subseteq \mathbb{R}^n$ ($m \le n$, $\varepsilon \ge 0$). -/
theorem volume_cthickening_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε (embeddedUnitCube m n)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (m + 1),
        (Real.pi ^ (((n - k : ℕ) : ℝ) / 2) / Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) *
          (ε / 2) ^ (m - k) * (cubeFaceCount m k : ℝ) * ε ^ (n - m)) := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m)
  have hM_card : M.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · rw [Finset.mem_range] at hk
      exact ⟨⟨k, hk.trans_le hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  let E : Set (Fin n → ℝ) :=
    {x | ∑ i : Fin n, (if (i : ℕ) < m then unitDistCoord (x i) else x i) ^ 2 ≤ ε ^ 2}
  let piece : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun J ↦ {x | x ∈ E ∧ ∀ i ∈ M, i ∈ J ↔ x i ∈ Set.Icc (0 : ℝ) 1}
  have hE_eq : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      Metric.cthickening ε (embeddedUnitCube m n) = E := by
    ext x
    rw [Set.mem_preimage, mem_cthickening_embeddedUnitCube_iff hε]
    rfl
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      Metric.isClosed_cthickening.measurableSet.nullMeasurableSet, hE_eq]
  have hE_union : E = ⋃ J ∈ M.powerset, piece J := by
    ext x
    constructor
    · intro hx
      refine Set.mem_biUnion
        (Finset.mem_powerset.mpr (Finset.filter_subset (fun i : Fin n ↦ x i ∈ Set.Icc (0 : ℝ) 1) M))
        ?_
      refine ⟨hx, fun i hi ↦ ?_⟩
      simp [hi]
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hxE, _⟩
      exact hxE
  have hdisj :
      Set.Pairwise (M.powerset : Set (Finset (Fin n))) (Function.onFun Disjoint piece) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    rw [Finset.mem_coe, Finset.mem_powerset] at hJ₁ hJ₂
    constructor
    · intro hi₁
      exact (hx₂.2 i (hJ₁ hi₁)).mpr ((hx₁.2 i (hJ₁ hi₁)).mp hi₁)
    · intro hi₂
      exact (hx₁.2 i (hJ₂ hi₂)).mpr ((hx₂.2 i (hJ₂ hi₂)).mp hi₂)
  have hmeas_piece : ∀ J ∈ M.powerset, MeasurableSet (piece J) :=
    fun J _ ↦ measurableSet_cubePiece (m := m) ε M J
  rw [hE_union, measure_biUnion_finset hdisj hmeas_piece]
  have hterm : ∀ J ∈ M.powerset, volume (piece J) =
      ENNReal.ofReal ((Real.pi ^ (((n - J.card : ℕ) : ℝ) / 2) /
        Real.Gamma (((n - J.card : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - J.card)) :=
    fun J hJ ↦ volume_cubePiece hε M J rfl (Finset.mem_powerset.mp hJ)
  rw [Finset.sum_congr rfl hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := M.powerset) (t := Finset.range (m + 1))
    (g := Finset.card) (f := fun J : Finset (Fin n) ↦
      ENNReal.ofReal ((Real.pi ^ (((n - J.card : ℕ) : ℝ) / 2) /
        Real.Gamma (((n - J.card : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - J.card)))
    (fun J hJ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans_eq hM_card)))
  rw [← hfib]
  have hgroup : ∀ k ∈ Finset.range (m + 1),
      (∑ J ∈ M.powerset with J.card = k,
        ENNReal.ofReal ((Real.pi ^ (((n - J.card : ℕ) : ℝ) / 2) /
          Real.Gamma (((n - J.card : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - J.card))) =
        ENNReal.ofReal ((Real.pi ^ (((n - k : ℕ) : ℝ) / 2) /
          Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) * (ε / 2) ^ (m - k) *
            (cubeFaceCount m k : ℝ) * ε ^ (n - m)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilter_eq : M.powerset.filter (fun J ↦ J.card = k) = M.powersetCard k := by
      ext J
      simp [Finset.mem_powersetCard, Finset.mem_powerset]
    have hsum_congr : ∑ J ∈ M.powerset with J.card = k,
        ENNReal.ofReal ((Real.pi ^ (((n - J.card : ℕ) : ℝ) / 2) /
          Real.Gamma (((n - J.card : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - J.card)) =
        ∑ _J ∈ M.powersetCard k,
          ENNReal.ofReal ((Real.pi ^ (((n - k : ℕ) : ℝ) / 2) /
            Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) * ε ^ (n - k)) := by
      rw [hfilter_eq]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [(Finset.mem_powersetCard.mp hJ).2]
    rw [hsum_congr, Finset.sum_const, Finset.card_powersetCard, hM_card, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hpow_split : ε ^ (n - k) = ε ^ (m - k) * ε ^ (n - m) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_split, cubeFaceCount_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
    have htwo : (2 : ℝ) ^ (m - k) ≠ 0 := by positivity
    field_simp [htwo]
  rw [Finset.sum_congr rfl hgroup, ← ENNReal.ofReal_sum_of_nonneg]
  intro k _
  have hgamma_pos : 0 < Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Binomial-coefficient form of the exact Steiner sausage volume formula for the embedded unit
$m$-cube $K_m \subseteq \mathbb{R}^n$ ($m \le n$, $\varepsilon \ge 0$). -/
theorem volume_cthickening_embeddedUnitCube_eq_sum_choose {m n : ℕ} (hmn : m ≤ n) {ε : ℝ}
    (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε (embeddedUnitCube m n)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) *
          (Real.pi ^ (((n - k : ℕ) : ℝ) / 2) / Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) *
          ε ^ (n - k)) := by
  rw [volume_cthickening_embeddedUnitCube hmn hε]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : ε ^ (n - k) = ε ^ (m - k) * ε ^ (n - m) := by
    rw [← pow_add]
    congr 1
    omega
  have hcancel : (ε / 2) ^ (m - k) * (2 : ℝ) ^ (m - k) = ε ^ (m - k) := by
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  rw [hpow, cubeFaceCount_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (m.choose k : ℝ) *
          (Real.pi ^ (((n - k : ℕ) : ℝ) / 2) / Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) *
          ((ε / 2) ^ (m - k) * (2 : ℝ) ^ (m - k)) * ε ^ (n - m) := by ring
    _ = _ := by
      rw [hcancel]
      ring

/-- Exact Steiner sausage volume for the unit square $K_2 \subseteq \mathbb{R}^2$. -/
theorem volume_cthickening_embeddedUnitCube_two_two {ε : ℝ} (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε (embeddedUnitCube 2 2)) =
      ENNReal.ofReal (1 + 4 * ε + Real.pi * ε ^ 2) := by
  rw [volume_cthickening_embeddedUnitCube (m := 2) (n := 2) le_rfl hε]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : Real.Gamma (((2 - 0 : ℕ) : ℝ) / 2 + 1) = 1 := by
    norm_num [show (1 : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
  have h1 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi : Real.pi ^ (1 / 2 : ℝ) / (√Real.pi / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.reduceSub, cubeFaceCount_two_zero,
    cubeFaceCount_two_one, cubeFaceCount_self]
  norm_num [h0]
  rw [h1, hpi]
  ring_nf

end SteinerVolume

/-! ### Minkowski Content and Box-Counting Dimension -/

section MinkowskiContent

/-- The normalized Minkowski content of the embedded unit $m$-cube $K_m \subseteq \mathbb{R}^n$
($m \le n$) equals `1` as $\varepsilon \to 0^+$. -/
theorem tendsto_volume_cthickening_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ volume (Metric.cthickening ε (embeddedUnitCube m n)) /
        (ENNReal.ofReal (Real.pi ^ (((n - m : ℕ) : ℝ) / 2) /
            Real.Gamma (((n - m : ℕ) : ℝ) / 2 + 1)) *
          ENNReal.ofReal (ε ^ ((n : ℝ) - (m : ℝ)))))
      (𝓝[>] 0) (𝓝 1) := by
  let c : ℝ := Real.pi ^ (((n - m : ℕ) : ℝ) / 2) /
    Real.Gamma (((n - m : ℕ) : ℝ) / 2 + 1)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))
  let g : ℝ → ℝ := fun ε ↦
    1 + ∑ k ∈ Finset.range m,
      ((Real.pi ^ (((n - k : ℕ) : ℝ) / 2) / Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) / c) *
        (cubeFaceCount m k : ℝ) * (ε / 2) ^ (m - k)
  have hg : Filter.Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have hzero_sum : (0 : ℝ) = ∑ _k ∈ Finset.range m, (0 : ℝ) := by simp
    have hsum : Filter.Tendsto (fun ε : ℝ ↦ ∑ k ∈ Finset.range m,
        ((Real.pi ^ (((n - k : ℕ) : ℝ) / 2) / Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) / c) *
          (cubeFaceCount m k : ℝ) * (ε / 2) ^ (m - k))
        (𝓝[>] 0) (𝓝 (∑ _k ∈ Finset.range m, (0 : ℝ))) := by
      refine tendsto_finsetSum (Finset.range m) fun k hk ↦ ?_
      have hmk : 0 < m - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
      have hpow : Filter.Tendsto (fun ε : ℝ ↦ (ε / 2) ^ (m - k)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun ε : ℝ ↦ (ε / 2) ^ (m - k)) 0 := by fun_prop
        simpa [zero_pow hmk.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul hpow)
    rw [← hzero_sum] at hsum
    simpa [g] using tendsto_const_nhds.add hsum
  have hofReal : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (g ε)) (𝓝[>] 0) (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hg
  refine hofReal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε_pow : ε ^ ((n : ℝ) - (m : ℝ)) = ε ^ (n - m) := by
    rw [← Nat.cast_sub hmn, Real.rpow_natCast]
  have hdenom : 0 < c * ε ^ (n - m) := mul_pos hc (pow_pos hε _)
  rw [volume_cthickening_embeddedUnitCube hmn hε.le, hε_pow,
    ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_div_of_pos hdenom]
  congr 1
  rw [Finset.sum_range_succ, add_div, Finset.sum_div]
  have hlast : (Real.pi ^ (((n - m : ℕ) : ℝ) / 2) / Real.Gamma (((n - m : ℕ) : ℝ) / 2 + 1)) *
      (ε / 2) ^ (m - m) * (cubeFaceCount m m : ℝ) * ε ^ (n - m) / (c * ε ^ (n - m)) = 1 := by
    simp only [Nat.sub_self, pow_zero, cubeFaceCount_self, Nat.cast_one, mul_one]
    change c * ε ^ (n - m) / (c * ε ^ (n - m)) = 1
    exact div_self hdenom.ne'
  rw [hlast, add_comm]
  dsimp only [g]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow_ne : ε ^ (n - m) ≠ 0 := (pow_pos hε _).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hc_ne, hpow_ne]

/-- For $m \le n$, the embedded unit $m$-cube $K_m \subseteq \mathbb{R}^n$ has exact
$m$-dimensional normalized Minkowski content equal to `1`. -/
theorem hasMinkowskiContent_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) :
    HasMinkowskiContent (m : ℝ) (embeddedUnitCube m n) 1 := by
  rw [hasMinkowskiContent_iff_tendsto]
  have h := tendsto_volume_cthickening_embeddedUnitCube hmn
  simp_rw [Nat.cast_sub hmn] at h
  simpa only [minkowskiRatio_def, unitBallVolConst_def] using h

/-- For $m \le n$, the embedded unit $m$-cube $K_m \subseteq \mathbb{R}^n$ is Minkowski
non-degenerate of dimension $m$. -/
theorem isMinkowskiNonDegenerate_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) :
    IsMinkowskiNonDegenerate (m : ℝ) (embeddedUnitCube m n) := by
  obtain ⟨hlo, hhi⟩ := (hasMinkowskiContent_iff _ _ _).mp (hasMinkowskiContent_embeddedUnitCube hmn)
  rw [isMinkowskiNonDegenerate_iff, hlo, hhi]
  exact ⟨zero_lt_one, ENNReal.one_lt_top⟩

/-- For $m \le n$, the upper box-counting dimension of $K_m \subseteq \mathbb{R}^n$ equals `m`. -/
theorem upperBoxDim_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) :
    Metric.upperBoxDim (embeddedUnitCube m n) = (m : ℝ≥0∞) := by
  rw [(isMinkowskiNonDegenerate_embeddedUnitCube hmn).upperBoxDim_eq, ENNReal.ofReal_natCast]

/-- For $m \le n$, the lower box-counting dimension of $K_m \subseteq \mathbb{R}^n$ equals `m`. -/
theorem lowerBoxDim_embeddedUnitCube {m n : ℕ} (hmn : m ≤ n) :
    Metric.lowerBoxDim (embeddedUnitCube m n) = (m : ℝ≥0∞) := by
  rw [(isMinkowskiNonDegenerate_embeddedUnitCube hmn).lowerBoxDim_eq, ENNReal.ofReal_natCast]

end MinkowskiContent

end MeasureTheory
