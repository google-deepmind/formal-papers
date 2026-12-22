module

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Integral.HadwigerEuler
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Axis-Aligned Closed Rectangles and Planar Steiner Thickening Area

Planar nearest-point projection `EuclideanGeometry.clampToRect` onto the canonical axis-aligned
closed rectangle `closedRect a b c d` in `EuclideanSpace ℝ (Fin 2)` (from
`PaperLib.Geometry.Integral.HadwigerEuler`), Lebesgue area formulas, the exact coordinatewise
characterization of `Metric.cthickening ε (closedRect a b c d)`, and the exact planar Steiner
thickening volume formula
$$(b - a)(d - c) + 2((b - a) + (d - c))\varepsilon + \pi\varepsilon^2$$
for $a \le b$, $c \le d$, and $\varepsilon \ge 0$, together with concrete non-vacuity and empty-case
witnesses.

## Main declarations

* `EuclideanGeometry.isClosed_closedRect`, `EuclideanGeometry.measurableSet_closedRect`,
  `EuclideanGeometry.volume_closedRect`, `EuclideanGeometry.volume_real_closedRect`,
  `EuclideanGeometry.closedRect_centeredSquare`.
* `EuclideanGeometry.clampToRect`, `EuclideanGeometry.clampToRect_mem_closedRect`,
  `EuclideanGeometry.clampToRect_eq_self`, `EuclideanGeometry.dist_clampToRect_le`.
* `EuclideanGeometry.mem_cthickening_closedRect_iff`,
  `EuclideanGeometry.volume_cthickening_closedRect`,
  `EuclideanGeometry.volume_real_cthickening_closedRect`.
* `EuclideanGeometry.volume_real_cthickening_closedRect_witness`,
  `EuclideanGeometry.volume_cthickening_closedRect_empty`.

## References

* Anna Pandolfi, Kerstin Weinberg, Michael Ortiz, *A comparative accuracy and convergence study
  of eigenerosion and phase-field models of fracture*, arXiv:2101.12520 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set

/-! ### Closed axis-aligned rectangles and nearest-point projection -/

section ClosedRect

private lemma closedRect_eq_Icc_box (a b c d : ℝ) :
    closedRect a b c d = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d} := by
  ext p
  simp only [mem_closedRect, mem_ofPred_eq, mem_Icc, and_assoc]

/-- `closedRect a b c d` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
lemma isClosed_closedRect (a b c d : ℝ) : IsClosed (closedRect a b c d) :=
  (isCompact_closedRect a b c d).isClosed

/-- `closedRect a b c d` is Borel measurable. -/
lemma measurableSet_closedRect (a b c d : ℝ) : MeasurableSet (closedRect a b c d) :=
  (isClosed_closedRect a b c d).measurableSet

/-- Exact planar Lebesgue measure of `closedRect a b c d`. -/
theorem volume_closedRect (a b c d : ℝ) :
    volume (closedRect a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [closedRect_eq_Icc_box]
  exact volume_box a b c d

/-- Real-valued planar Lebesgue measure of `closedRect a b c d` for $a \le b$ and $c \le d$. -/
theorem volume_real_closedRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (closedRect a b c d) = (b - a) * (d - c) := by
  rw [measureReal_def, volume_closedRect, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

/-- `EuclideanGeometry.centeredSquare L` coincides with
`closedRect (-L / 2) (L / 2) (-L / 2) (L / 2)`. -/
lemma closedRect_centeredSquare (L : ℝ) :
    closedRect (-L / 2) (L / 2) (-L / 2) (L / 2) = centeredSquare L := by
  ext p
  rw [closedRect_eq_Icc_box]
  exact mem_centeredSquare_iff.symm

/-- Coordinatewise nearest-point projection onto `closedRect a b c d`. -/
noncomputable def clampToRect (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (max a (min b (p 0))) (max c (min d (p 1)))

/-- Definitional unfolding of `EuclideanGeometry.clampToRect`. -/
lemma clampToRect_def (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToRect a b c d p = planarPoint (max a (min b (p 0))) (max c (min d (p 1))) := by
  rfl

/-- First coordinate of `EuclideanGeometry.clampToRect`. -/
@[simp, grind =]
lemma clampToRect_apply_zero (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToRect a b c d p 0 = max a (min b (p 0)) := by
  rw [clampToRect_def, planarPoint_apply_zero]

/-- Second coordinate of `EuclideanGeometry.clampToRect`. -/
@[simp, grind =]
lemma clampToRect_apply_one (a b c d : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    clampToRect a b c d p 1 = max c (min d (p 1)) := by
  rw [clampToRect_def, planarPoint_apply_one]

/-- For $a \le b$ and $c \le d$, `EuclideanGeometry.clampToRect` maps every planar point into
`closedRect a b c d`. -/
lemma clampToRect_mem_closedRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (p : EuclideanSpace ℝ (Fin 2)) :
    clampToRect a b c d p ∈ closedRect a b c d := by
  simp only [mem_closedRect, clampToRect_apply_zero, clampToRect_apply_one]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _),
    le_max_left _ _, max_le hcd (min_le_left _ _)⟩

/-- `EuclideanGeometry.clampToRect` fixes every point already in `closedRect a b c d`. -/
lemma clampToRect_eq_self {a b c d : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closedRect a b c d) :
    clampToRect a b c d p = p := by
  rw [mem_closedRect] at hp
  ext i
  fin_cases i
  · simp [min_eq_right hp.2.1, max_eq_right hp.1]
  · simp [min_eq_right hp.2.2.2, max_eq_right hp.2.2.1]

private lemma abs_clamp_interval_sub_le {u v t x : ℝ} (hx : x ∈ Icc u v) :
    |max u (min v t) - x| ≤ |t - x| := by
  rw [abs_le]
  rcases hx with ⟨hux, hxv⟩
  constructor
  · by_cases h1 : t ≤ u
    · rw [min_eq_right (h1.trans (hux.trans hxv)), max_eq_left h1, abs_of_nonpos (by linarith)]
      linarith
    · push Not at h1
      by_cases h2 : v ≤ t
      · rw [min_eq_left h2, max_eq_right (hux.trans hxv)]
        linarith [abs_nonneg (t - x)]
      · push Not at h2
        rw [min_eq_right h2.le, max_eq_right h1.le]
        exact neg_abs_le (t - x)
  · by_cases h2 : v ≤ t
    · rw [min_eq_left h2, max_eq_right (hux.trans hxv), abs_of_nonneg (by linarith)]
      linarith
    · push Not at h2
      by_cases h1 : t ≤ u
      · rw [min_eq_right h2.le, max_eq_left h1]
        linarith [abs_nonneg (t - x)]
      · push Not at h1
        rw [min_eq_right h2.le, max_eq_right h1.le]
        exact le_abs_self (t - x)

private lemma dist_sq_planar (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Non-expansiveness of `EuclideanGeometry.clampToRect` toward any point of
`closedRect a b c d`. -/
theorem dist_clampToRect_le {a b c d : ℝ} (p : EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedRect a b c d) :
    dist (clampToRect a b c d p) x ≤ dist p x := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_planar, dist_sq_planar,
    clampToRect_apply_zero, clampToRect_apply_one]
  rw [mem_closedRect] at hx
  have h0 : (max a (min b (p 0)) - x 0) ^ 2 ≤ (p 0 - x 0) ^ 2 := by
    rw [← sq_abs (max a (min b (p 0)) - x 0), ← sq_abs (p 0 - x 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_interval_sub_le ⟨hx.1, hx.2.1⟩) 2
  have h1 : (max c (min d (p 1)) - x 1) ^ 2 ≤ (p 1 - x 1) ^ 2 := by
    rw [← sq_abs (max c (min d (p 1)) - x 1), ← sq_abs (p 1 - x 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_interval_sub_le ⟨hx.2.2.1, hx.2.2.2⟩) 2
  linarith

end ClosedRect

/-! ### Closed $\varepsilon$-thickening characterization and planar Steiner area -/

section SteinerThickening

private lemma interval_dist_sq {u v t : ℝ} (huv : u ≤ v) :
    (t - max u (min v t)) ^ 2 =
      if t < u then (t - u) ^ 2 else if v < t then (t - v) ^ 2 else 0 := by
  by_cases h1 : t < u
  · simp only [h1, ite_true]
    rw [min_eq_right (h1.le.trans huv), max_eq_left h1.le]
  · simp only [h1, ite_false]
    push Not at h1
    by_cases h2 : v < t
    · simp only [h2, ite_true]
      rw [min_eq_left h2.le, max_eq_right huv]
    · simp only [h2, ite_false]
      push Not at h2
      rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow two_ne_zero]

private lemma nonempty_closedRect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (closedRect a b c d).Nonempty :=
  ⟨planarPoint a c, by simp [mem_closedRect, hab, hcd]⟩

private lemma abs_sub_clamp_interval_le {u v t x : ℝ} (huv : u ≤ v) (hx : x ∈ Icc u v) :
    |t - max u (min v t)| ≤ |t - x| := by
  rcases hx with ⟨hux, hxv⟩
  by_cases h1 : t ≤ u
  · rw [min_eq_right (h1.trans huv), max_eq_left h1,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · push Not at h1
    by_cases h2 : v ≤ t
    · rw [min_eq_left h2, max_eq_right huv,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at h2
      rw [min_eq_right h2.le, max_eq_right h1.le, sub_self, abs_zero]
      exact abs_nonneg _

private lemma dist_self_clampToRect_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (p : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedRect a b c d) :
    dist p (clampToRect a b c d p) ≤ dist p x := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_planar, dist_sq_planar,
    clampToRect_apply_zero, clampToRect_apply_one]
  rw [mem_closedRect] at hx
  have h0 : (p 0 - max a (min b (p 0))) ^ 2 ≤ (p 0 - x 0) ^ 2 := by
    rw [← sq_abs (p 0 - max a (min b (p 0))), ← sq_abs (p 0 - x 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clamp_interval_le hab ⟨hx.1, hx.2.1⟩) 2
  have h1 : (p 1 - max c (min d (p 1))) ^ 2 ≤ (p 1 - x 1) ^ 2 := by
    rw [← sq_abs (p 1 - max c (min d (p 1))), ← sq_abs (p 1 - x 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clamp_interval_le hcd ⟨hx.2.2.1, hx.2.2.2⟩) 2
  linarith

/-- Exact coordinatewise characterization of membership in the closed $\varepsilon$-thickening
`Metric.cthickening ε (closedRect a b c d)` for $a \le b$, $c \le d$, and $\varepsilon \ge 0$. -/
theorem mem_cthickening_closedRect_iff {a b c d ε : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hε : 0 ≤ ε)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ Metric.cthickening ε (closedRect a b c d) ↔
      (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
  rw [(isCompact_closedRect a b c d).cthickening_eq_biUnion_closedBall hε, mem_iUnion₂]
  constructor
  · rintro ⟨x, hx, hpx⟩
    rw [mem_closedBall] at hpx
    have hcl : dist p (clampToRect a b c d p) ≤ dist p x :=
      dist_self_clampToRect_le hab hcd p hx
    have hsq := (sq_le_sq₀ dist_nonneg hε).mpr (hcl.trans hpx)
    rwa [dist_sq_planar, clampToRect_apply_zero, clampToRect_apply_one] at hsq
  · intro hsq
    refine ⟨clampToRect a b c d p, clampToRect_mem_closedRect hab hcd p, ?_⟩
    rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hε, dist_sq_planar,
      clampToRect_apply_zero, clampToRect_apply_one]
    exact hsq

private lemma measurableSet_cthickening_closedRect (a b c d ε : ℝ) :
    MeasurableSet (Metric.cthickening ε (closedRect a b c d)) :=
  Metric.isClosed_cthickening.measurableSet

private lemma volume_closedBall_ne_top (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma mem_closedBall_planar_iff {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_sq_planar]

private lemma volume_real_closedBall_inter_quadrant_of_symm (k : Fin 8)
    (p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (Q : Set (EuclideanSpace ℝ (Fin 2)))
    (hpre : squareSymmetry k ⁻¹'
        (closedBall (squareSymmetry k p) r ∩
          {q | squareSymmetry k p 0 ≤ q 0 ∧ squareSymmetry k p 1 ≤ q 1}) =
      closedBall p r ∩ Q) :
    volume.real (closedBall p r ∩ Q) = Real.pi * r ^ 2 / 4 := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (squareSymmetry k p) r ∩
      {q | squareSymmetry k p 0 ≤ q 0 ∧ squareSymmetry k p 1 ≤ q 1}
  have hT_meas : MeasurableSet T :=
    (isClosed_closedBall.inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))).measurableSet
  rw [measureReal_def, ← hpre, (volume_preserving_squareSymmetry k).measure_preimage
    hT_meas.nullMeasurableSet, ← measureReal_def]
  exact volume_real_closedBall_inter_quadrant_ne (squareSymmetry k p) hr

private lemma volume_real_closedBall_inter_quadrant_nw (p : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r ∩ {q | q 0 ≤ p 0 ∧ p 1 ≤ q 1}) = Real.pi * r ^ 2 / 4 := by
  refine volume_real_closedBall_inter_quadrant_of_symm 1 p hr _ ?_
  ext q
  simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq]
  rw [IsometryEquiv.dist_eq, squareSymmetry_one_apply, squareSymmetry_one_apply]
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  constructor <;> rintro ⟨hd, h1, h2⟩ <;> exact ⟨hd, by linarith, by linarith⟩

private lemma volume_real_closedBall_inter_quadrant_sw (p : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r ∩ {q | q 0 ≤ p 0 ∧ q 1 ≤ p 1}) = Real.pi * r ^ 2 / 4 := by
  refine volume_real_closedBall_inter_quadrant_of_symm 2 p hr _ ?_
  ext q
  simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq]
  rw [IsometryEquiv.dist_eq, squareSymmetry_two_apply, squareSymmetry_two_apply]
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  constructor <;> rintro ⟨hd, h1, h2⟩ <;> exact ⟨hd, by linarith, by linarith⟩

private lemma volume_real_closedBall_inter_quadrant_se (p : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r ∩ {q | p 0 ≤ q 0 ∧ q 1 ≤ p 1}) = Real.pi * r ^ 2 / 4 := by
  refine volume_real_closedBall_inter_quadrant_of_symm 3 p hr _ ?_
  ext q
  simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq]
  rw [IsometryEquiv.dist_eq, squareSymmetry_three_apply, squareSymmetry_three_apply]
  simp only [planarPoint_apply_zero, planarPoint_apply_one]
  constructor <;> rintro ⟨hd, h1, h2⟩ <;> exact ⟨hd, by linarith, by linarith⟩

private lemma volume_real_eq_of_axes_diff {c : EuclideanSpace ℝ (Fin 2)}
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hAB : A ⊆ B)
    (hdiff : B \ A ⊆ {p : EuclideanSpace ℝ (Fin 2) | p 0 = c 0} ∪ {p | p 1 = c 1}) :
    volume.real A = volume.real B := by
  have hnull : volume ({p : EuclideanSpace ℝ (Fin 2) | p 0 = c 0} ∪ {p | p 1 = c 1}) = 0 :=
    measure_union_null (volume_vertical_line (c 0)) (volume_horizontal_line (c 1))
  have hvol : volume A = volume B := by
    refine le_antisymm (measure_mono hAB) ?_
    calc volume B ≤ volume (A ∪ (B \ A)) :=
          measure_mono fun p hp ↦ (em (p ∈ A)).elim Or.inl fun hna ↦ Or.inr ⟨hp, hna⟩
      _ ≤ volume A + volume (B \ A) := measure_union_le _ _
      _ ≤ volume A + volume ({p : EuclideanSpace ℝ (Fin 2) | p 0 = c 0} ∪ {p | p 1 = c 1}) :=
          add_le_add_right (measure_mono hdiff) _
      _ = volume A := by rw [hnull, add_zero]
  rw [measureReal_def, hvol, ← measureReal_def]

private lemma volume_real_closedBall_inter_quadrant_strict_ne (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | c 0 < p 0 ∧ c 1 < p 1}) = Real.pi * r ^ 2 / 4 := by
  rw [volume_real_eq_of_axes_diff (c := c)
    (A := closedBall c r ∩ {p | c 0 < p 0 ∧ c 1 < p 1})
    (B := closedBall c r ∩ {p | c 0 ≤ p 0 ∧ c 1 ≤ p 1})
    (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.le, h3.le⟩)]
  · exact volume_real_closedBall_inter_quadrant_ne c hr
  · intro p ⟨⟨hb, h0, h1⟩, hna⟩
    by_cases he0 : p 0 = c 0
    · exact Or.inl he0
    · refine Or.inr ?_
      by_contra he1
      exact hna ⟨hb, lt_of_le_of_ne h0 (Ne.symm he0), lt_of_le_of_ne h1 (Ne.symm he1)⟩

private lemma volume_real_closedBall_inter_quadrant_strict_nw (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | p 0 < c 0 ∧ c 1 < p 1}) = Real.pi * r ^ 2 / 4 := by
  rw [volume_real_eq_of_axes_diff (c := c)
    (A := closedBall c r ∩ {p | p 0 < c 0 ∧ c 1 < p 1})
    (B := closedBall c r ∩ {p | p 0 ≤ c 0 ∧ c 1 ≤ p 1})
    (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.le, h3.le⟩)]
  · exact volume_real_closedBall_inter_quadrant_nw c hr
  · intro p ⟨⟨hb, h0, h1⟩, hna⟩
    by_cases he0 : p 0 = c 0
    · exact Or.inl he0
    · refine Or.inr ?_
      by_contra he1
      exact hna ⟨hb, lt_of_le_of_ne h0 he0, lt_of_le_of_ne h1 (Ne.symm he1)⟩

private lemma volume_real_closedBall_inter_quadrant_strict_sw (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | p 0 < c 0 ∧ p 1 < c 1}) = Real.pi * r ^ 2 / 4 := by
  rw [volume_real_eq_of_axes_diff (c := c)
    (A := closedBall c r ∩ {p | p 0 < c 0 ∧ p 1 < c 1})
    (B := closedBall c r ∩ {p | p 0 ≤ c 0 ∧ p 1 ≤ c 1})
    (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.le, h3.le⟩)]
  · exact volume_real_closedBall_inter_quadrant_sw c hr
  · intro p ⟨⟨hb, h0, h1⟩, hna⟩
    by_cases he0 : p 0 = c 0
    · exact Or.inl he0
    · refine Or.inr ?_
      by_contra he1
      exact hna ⟨hb, lt_of_le_of_ne h0 he0, lt_of_le_of_ne h1 he1⟩

private lemma volume_real_closedBall_inter_quadrant_strict_se (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ {p | c 0 < p 0 ∧ p 1 < c 1}) = Real.pi * r ^ 2 / 4 := by
  rw [volume_real_eq_of_axes_diff (c := c)
    (A := closedBall c r ∩ {p | c 0 < p 0 ∧ p 1 < c 1})
    (B := closedBall c r ∩ {p | c 0 ≤ p 0 ∧ p 1 ≤ c 1})
    (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.le, h3.le⟩)]
  · exact volume_real_closedBall_inter_quadrant_se c hr
  · intro p ⟨⟨hb, h0, h1⟩, hna⟩
    by_cases he0 : p 0 = c 0
    · exact Or.inl he0
    · refine Or.inr ?_
      by_contra he1
      exact hna ⟨hb, lt_of_le_of_ne h0 (Ne.symm he0), lt_of_le_of_ne h1 he1⟩

private lemma volume_real_openClosedBox {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ico u₁ v₁ ∧ p 1 ∈ Icc u₂ v₂} =
      (v₁ - u₁) * (v₂ - u₂) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ico u₁ v₁ ∧ p 1 ∈ Icc u₂ v₂} =
      planarMeasurableEquiv ⁻¹' (Ico u₁ v₁ ×ˢ Icc u₂ v₂) := by
    ext p
    simp [planarMeasurableEquiv_apply]
  rw [measureReal_def, hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

private lemma volume_real_closedOpenBox {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioc u₁ v₁ ∧ p 1 ∈ Icc u₂ v₂} =
      (v₁ - u₁) * (v₂ - u₂) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Ioc u₁ v₁ ∧ p 1 ∈ Icc u₂ v₂} =
      planarMeasurableEquiv ⁻¹' (Ioc u₁ v₁ ×ˢ Icc u₂ v₂) := by
    ext p
    simp [planarMeasurableEquiv_apply]
  rw [measureReal_def, hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

private lemma volume_real_vertStripLo {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc u₁ v₁ ∧ p 1 ∈ Ico u₂ v₂} =
      (v₁ - u₁) * (v₂ - u₂) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc u₁ v₁ ∧ p 1 ∈ Ico u₂ v₂} =
      planarMeasurableEquiv ⁻¹' (Icc u₁ v₁ ×ˢ Ico u₂ v₂) := by
    ext p
    simp [planarMeasurableEquiv_apply]
  rw [measureReal_def, hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Ico).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

private lemma volume_real_vertStripHi {u₁ v₁ u₂ v₂ : ℝ} (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) :
    volume.real {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc u₁ v₁ ∧ p 1 ∈ Ioc u₂ v₂} =
      (v₁ - u₁) * (v₂ - u₂) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc u₁ v₁ ∧ p 1 ∈ Ioc u₂ v₂} =
      planarMeasurableEquiv ⁻¹' (Icc u₁ v₁ ×ˢ Ioc u₂ v₂) := by
    ext p
    simp [planarMeasurableEquiv_apply]
  rw [measureReal_def, hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Ioc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

/-- **Planar Steiner formula for closed axis-aligned rectangles** (real-valued Lebesgue area):
for $a \le b$, $c \le d$, and $\varepsilon \ge 0$, the closed $\varepsilon$-thickening of
$[a, b] \times [c, d]$ has planar area
$$(b - a)(d - c) + 2((b - a) + (d - c))\varepsilon + \pi \varepsilon^2.$$ -/
theorem volume_real_cthickening_closedRect {a b c d ε : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hε : 0 ≤ ε) :
    volume.real (Metric.cthickening ε (closedRect a b c d)) =
      (b - a) * (d - c) + 2 * ((b - a) + (d - c)) * ε + Real.pi * ε ^ 2 := by
  let R₀ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d}
  let SL : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ico (a - ε) a ∧ p 1 ∈ Icc c d}
  let SR : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ioc b (b + ε) ∧ p 1 ∈ Icc c d}
  let SB : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a b ∧ p 1 ∈ Ico (c - ε) c}
  let ST : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc a b ∧ p 1 ∈ Ioc d (d + ε)}
  let Qsw : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (planarPoint a c) ε ∩ {p | p 0 < a ∧ p 1 < c}
  let Qnw : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (planarPoint a d) ε ∩ {p | p 0 < a ∧ d < p 1}
  let Qse : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (planarPoint b c) ε ∩ {p | b < p 0 ∧ p 1 < c}
  let Qne : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (planarPoint b d) ε ∩ {p | b < p 0 ∧ d < p 1}
  have hpart : Metric.cthickening ε (closedRect a b c d) =
      (((((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ∪ Qnw) ∪ Qse) ∪ Qne := by
    ext p
    rw [mem_cthickening_closedRect_iff hab hcd hε]
    have hR0 : p ∈ R₀ →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨⟨ha0, hb0⟩, ⟨hc1, hd1⟩⟩
      rw [min_eq_right hb0, max_eq_right ha0, min_eq_right hd1, max_eq_right hc1,
        sub_self, sub_self, zero_pow two_ne_zero, add_zero]
      exact sq_nonneg ε
    have hSL : p ∈ SL →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨⟨h0l, h0u⟩, ⟨hc1, hd1⟩⟩
      rw [min_eq_right (h0u.le.trans hab), max_eq_left h0u.le,
        min_eq_right hd1, max_eq_right hc1, sub_self, zero_pow two_ne_zero, add_zero]
      nlinarith [sq_nonneg (p 0 - (a - ε))]
    have hSR : p ∈ SR →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨⟨h0l, h0u⟩, ⟨hc1, hd1⟩⟩
      rw [min_eq_left h0l.le, max_eq_right hab,
        min_eq_right hd1, max_eq_right hc1, sub_self, zero_pow two_ne_zero, add_zero]
      nlinarith [sq_nonneg (p 0 - (b + ε))]
    have hSB : p ∈ SB →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨⟨ha0, hb0⟩, ⟨h1l, h1u⟩⟩
      rw [min_eq_right hb0, max_eq_right ha0, sub_self, zero_pow two_ne_zero, zero_add,
        min_eq_right (h1u.le.trans hcd), max_eq_left h1u.le]
      nlinarith [sq_nonneg (p 1 - (c - ε))]
    have hST : p ∈ ST →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨⟨ha0, hb0⟩, ⟨h1l, h1u⟩⟩
      rw [min_eq_right hb0, max_eq_right ha0, sub_self, zero_pow two_ne_zero, zero_add,
        min_eq_left h1l.le, max_eq_right hcd]
      nlinarith [sq_nonneg (p 1 - (d + ε))]
    have hQsw : p ∈ Qsw →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨hball, h0l, h1l⟩
      rw [mem_closedBall_planar_iff hε, planarPoint_apply_zero, planarPoint_apply_one] at hball
      rw [min_eq_right (h0l.le.trans hab), max_eq_left h0l.le,
        min_eq_right (h1l.le.trans hcd), max_eq_left h1l.le]
      exact hball
    have hQnw : p ∈ Qnw →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨hball, h0l, h1u⟩
      rw [mem_closedBall_planar_iff hε, planarPoint_apply_zero, planarPoint_apply_one] at hball
      rw [min_eq_right (h0l.le.trans hab), max_eq_left h0l.le,
        min_eq_left h1u.le, max_eq_right hcd]
      exact hball
    have hQse : p ∈ Qse →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨hball, h0u, h1l⟩
      rw [mem_closedBall_planar_iff hε, planarPoint_apply_zero, planarPoint_apply_one] at hball
      rw [min_eq_left h0u.le, max_eq_right hab,
        min_eq_right (h1l.le.trans hcd), max_eq_left h1l.le]
      exact hball
    have hQne : p ∈ Qne →
        (p 0 - max a (min b (p 0))) ^ 2 + (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      rintro ⟨hball, h0u, h1u⟩
      rw [mem_closedBall_planar_iff hε, planarPoint_apply_zero, planarPoint_apply_one] at hball
      rw [min_eq_left h0u.le, max_eq_right hab, min_eq_left h1u.le, max_eq_right hcd]
      exact hball
    constructor
    · intro hsq
      have hx_cases : p 0 < a ∨ (a ≤ p 0 ∧ p 0 ≤ b) ∨ b < p 0 := by
        rcases lt_or_ge (p 0) a with hx0 | hx0
        · exact Or.inl hx0
        · rcases lt_or_ge b (p 0) with hx1 | hx1
          · exact Or.inr (Or.inr hx1)
          · exact Or.inr (Or.inl ⟨hx0, hx1⟩)
      have hy_cases : p 1 < c ∨ (c ≤ p 1 ∧ p 1 ≤ d) ∨ d < p 1 := by
        rcases lt_or_ge (p 1) c with hy0 | hy0
        · exact Or.inl hy0
        · rcases lt_or_ge d (p 1) with hy1 | hy1
          · exact Or.inr (Or.inr hy1)
          · exact Or.inr (Or.inl ⟨hy0, hy1⟩)
      rcases hx_cases with hxL | ⟨hx0, hx1⟩ | hxR <;> rcases hy_cases with hyB | ⟨hy0, hy1⟩ | hyT
      · rw [min_eq_right (hxL.le.trans hab), max_eq_left hxL.le,
          min_eq_right (hyB.le.trans hcd), max_eq_left hyB.le] at hsq
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr
          ⟨(mem_closedBall_planar_iff hε).mpr (by simpa using hsq), hxL, hyB⟩
      · rw [min_eq_right (hxL.le.trans hab), max_eq_left hxL.le,
          min_eq_right hy1, max_eq_right hy0, sub_self, zero_pow two_ne_zero, add_zero] at hsq
        have hdx : a - ε ≤ p 0 := by nlinarith [sq_nonneg (p 0 - (a - ε))]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
          Or.inr ⟨⟨hdx, hxL⟩, ⟨hy0, hy1⟩⟩
      · rw [min_eq_right (hxL.le.trans hab), max_eq_left hxL.le,
          min_eq_left hyT.le, max_eq_right hcd] at hsq
        exact Or.inl <| Or.inl <| Or.inr
          ⟨(mem_closedBall_planar_iff hε).mpr (by simpa using hsq), hxL, hyT⟩
      · rw [min_eq_right hx1, max_eq_right hx0, sub_self, zero_pow two_ne_zero, zero_add,
          min_eq_right (hyB.le.trans hcd), max_eq_left hyB.le] at hsq
        have hdy : c - ε ≤ p 1 := by nlinarith [sq_nonneg (p 1 - (c - ε))]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨hx0, hx1⟩, ⟨hdy, hyB⟩⟩
      · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
          Or.inl ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      · rw [min_eq_right hx1, max_eq_right hx0, sub_self, zero_pow two_ne_zero, zero_add,
          min_eq_left hyT.le, max_eq_right hcd] at hsq
        have hdy : p 1 ≤ d + ε := by nlinarith [sq_nonneg (p 1 - (d + ε))]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨hx0, hx1⟩, ⟨hyT, hdy⟩⟩
      · rw [min_eq_left hxR.le, max_eq_right hab,
          min_eq_right (hyB.le.trans hcd), max_eq_left hyB.le] at hsq
        exact Or.inl <| Or.inr ⟨(mem_closedBall_planar_iff hε).mpr (by simpa using hsq), hxR, hyB⟩
      · rw [min_eq_left hxR.le, max_eq_right hab,
          min_eq_right hy1, max_eq_right hy0, sub_self, zero_pow two_ne_zero, add_zero] at hsq
        have hdx : p 0 ≤ b + ε := by nlinarith [sq_nonneg (p 0 - (b + ε))]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
          Or.inr ⟨⟨hxR, hdx⟩, ⟨hy0, hy1⟩⟩
      · rw [min_eq_left hxR.le, max_eq_right hab, min_eq_left hyT.le, max_eq_right hcd] at hsq
        exact Or.inr ⟨(mem_closedBall_planar_iff hε).mpr (by simpa using hsq), hxR, hyT⟩
    · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
      · exact hR0 h
      · exact hSL h
      · exact hSR h
      · exact hSB h
      · exact hST h
      · exact hQsw h
      · exact hQnw h
      · exact hQse h
      · exact hQne h
  have hm_R0 : MeasurableSet R₀ := by
    dsimp only [R₀]
    rw [← closedRect_eq_Icc_box]
    exact measurableSet_closedRect a b c d
  have hm_SL : MeasurableSet SL :=
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hm_SR : MeasurableSet SR :=
    (measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hm_SB : MeasurableSet SB :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hm_ST : MeasurableSet ST :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
      (measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hm_Qsw : MeasurableSet Qsw :=
    isClosed_closedBall.measurableSet.inter
      ((measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
          measurable_const).inter
        (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          measurable_const))
  have hm_Qnw : MeasurableSet Qnw :=
    isClosed_closedBall.measurableSet.inter
      ((measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
          measurable_const).inter
        (measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable))
  have hm_Qse : MeasurableSet Qse :=
    isClosed_closedBall.measurableSet.inter
      ((measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
        (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
          measurable_const))
  have hm_Qne : MeasurableSet Qne :=
    isClosed_closedBall.measurableSet.inter
      ((measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
        (measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable))
  have hfin_box : ∀ u₁ v₁ u₂ v₂ : ℝ,
      volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc u₁ v₁ ∧ p 1 ∈ Icc u₂ v₂} ≠ ⊤ := by
    intro u₁ v₁ u₂ v₂
    rw [volume_box]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin_R0 : volume R₀ ≠ ⊤ := hfin_box a b c d
  have hfin_SL : volume SL ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_box (a - ε) a c d)
      (measure_mono fun _ h ↦ ⟨Ico_subset_Icc_self h.1, h.2⟩)
  have hfin_SR : volume SR ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_box b (b + ε) c d)
      (measure_mono fun _ h ↦ ⟨Ioc_subset_Icc_self h.1, h.2⟩)
  have hfin_SB : volume SB ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_box a b (c - ε) c)
      (measure_mono fun _ h ↦ ⟨h.1, Ico_subset_Icc_self h.2⟩)
  have hfin_ST : volume ST ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin_box a b d (d + ε))
      (measure_mono fun _ h ↦ ⟨h.1, Ioc_subset_Icc_self h.2⟩)
  have hfin_Qsw : volume Qsw ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ _) (measure_mono inter_subset_left)
  have hfin_Qnw : volume Qnw ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ _) (measure_mono inter_subset_left)
  have hfin_Qse : volume Qse ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ _) (measure_mono inter_subset_left)
  have hfin_Qne : volume Qne ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_closedBall_ne_top _ _) (measure_mono inter_subset_left)
  have hd1 : Disjoint R₀ SL := Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [h1.1.1, h2.1.2]
  have hd2 : Disjoint (R₀ ∪ SL) SR := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with h | h <;> linarith [h.1.2, h2.1.1]
  have hd3 : Disjoint ((R₀ ∪ SL) ∪ SR) SB := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with (h | h) | h <;> linarith [h.2.1, h2.2.2]
  have hd4 : Disjoint (((R₀ ∪ SL) ∪ SR) ∪ SB) ST := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases h1 with ((h | h) | h) | h <;> linarith [h.2.2, h2.2.1]
  have hd5 : Disjoint ((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) Qsw :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with (((h | h) | h) | h) | h
      · linarith [h.1.1, h2.2.1]
      · linarith [h.2.1, h2.2.2]
      · linarith [h.1.1, h2.2.1]
      · linarith [h.1.1, h2.2.1]
      · linarith [h.1.1, h2.2.1]
  have hd6 : Disjoint (((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) Qnw :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with ((((h | h) | h) | h) | h) | h
      · linarith [h.1.1, h2.2.1]
      · linarith [h.2.2, h2.2.2]
      · linarith [h.1.1, h2.2.1]
      · linarith [h.1.1, h2.2.1]
      · linarith [h.1.1, h2.2.1]
      · linarith [h.2.2, h2.2.2]
  have hd7 : Disjoint ((((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ∪ Qnw) Qse :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with (((((h | h) | h) | h) | h) | h) | h
      · linarith [h.1.2, h2.2.1]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.2.1, h2.2.2]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.2.1, h2.2.1]
      · linarith [h.2.1, h2.2.1]
  have hd8 : Disjoint (((((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ∪ Qnw) ∪ Qse) Qne :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with ((((((h | h) | h) | h) | h) | h) | h) | h
      · linarith [h.1.2, h2.2.1]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.2.2, h2.2.2]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.1.2, h2.2.1]
      · linarith [h.2.1, h2.2.1]
      · linarith [h.2.1, h2.2.1]
      · linarith [h.2.2, h2.2.2]
  have hfin_1 : volume (R₀ ∪ SL) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_R0, hfin_SL⟩) (measure_union_le _ _)
  have hfin_2 : volume ((R₀ ∪ SL) ∪ SR) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_1, hfin_SR⟩) (measure_union_le _ _)
  have hfin_3 : volume (((R₀ ∪ SL) ∪ SR) ∪ SB) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_2, hfin_SB⟩) (measure_union_le _ _)
  have hfin_4 : volume ((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_3, hfin_ST⟩) (measure_union_le _ _)
  have hfin_5 : volume (((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_4, hfin_Qsw⟩) (measure_union_le _ _)
  have hfin_6 : volume ((((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ∪ Qnw) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_5, hfin_Qnw⟩) (measure_union_le _ _)
  have hfin_7 : volume (((((((R₀ ∪ SL) ∪ SR) ∪ SB) ∪ ST) ∪ Qsw) ∪ Qnw) ∪ Qse) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_6, hfin_Qse⟩) (measure_union_le _ _)
  rw [hpart,
    measureReal_union hd8 hm_Qne hfin_7 hfin_Qne,
    measureReal_union hd7 hm_Qse hfin_6 hfin_Qse,
    measureReal_union hd6 hm_Qnw hfin_5 hfin_Qnw,
    measureReal_union hd5 hm_Qsw hfin_4 hfin_Qsw,
    measureReal_union hd4 hm_ST hfin_3 hfin_ST,
    measureReal_union hd3 hm_SB hfin_2 hfin_SB,
    measureReal_union hd2 hm_SR hfin_1 hfin_SR,
    measureReal_union hd1 hm_SL hfin_R0 hfin_SL]
  have vR0 : volume.real R₀ = (b - a) * (d - c) := by
    dsimp only [R₀]
    rw [← closedRect_eq_Icc_box]
    exact volume_real_closedRect hab hcd
  have vSL : volume.real SL = ε * (d - c) := by
    have h := volume_real_openClosedBox (u₁ := a - ε) (v₁ := a) (u₂ := c) (v₂ := d)
      (by linarith) hcd
    simpa only [SL, sub_sub_cancel] using h
  have vSR : volume.real SR = ε * (d - c) := by
    simpa [SR, add_sub_cancel_left] using
      volume_real_closedOpenBox (u₁ := b) (v₁ := b + ε) (u₂ := c) (v₂ := d) (by linarith) hcd
  have vSB : volume.real SB = (b - a) * ε := by
    have h := volume_real_vertStripLo (u₁ := a) (v₁ := b) (u₂ := c - ε) (v₂ := c) hab
      (by linarith)
    simpa only [SB, sub_sub_cancel] using h
  have vST : volume.real ST = (b - a) * ε := by
    simpa [ST, add_sub_cancel_left] using
      volume_real_vertStripHi (u₁ := a) (v₁ := b) (u₂ := d) (v₂ := d + ε) hab (by linarith)
  have vQsw : volume.real Qsw = Real.pi * ε ^ 2 / 4 := by
    simpa [Qsw] using volume_real_closedBall_inter_quadrant_strict_sw (planarPoint a c) hε
  have vQnw : volume.real Qnw = Real.pi * ε ^ 2 / 4 := by
    simpa [Qnw] using volume_real_closedBall_inter_quadrant_strict_nw (planarPoint a d) hε
  have vQse : volume.real Qse = Real.pi * ε ^ 2 / 4 := by
    simpa [Qse] using volume_real_closedBall_inter_quadrant_strict_se (planarPoint b c) hε
  have vQne : volume.real Qne = Real.pi * ε ^ 2 / 4 := by
    simpa [Qne] using volume_real_closedBall_inter_quadrant_strict_ne (planarPoint b d) hε
  rw [vR0, vSL, vSR, vSB, vST, vQsw, vQnw, vQse, vQne]
  ring

/-- **Planar Steiner formula for closed axis-aligned rectangles** (`ENNReal` volume): for $a \le b$,
$c \le d$, and $\varepsilon \ge 0$, the closed $\varepsilon$-thickening of $[a, b] \times [c, d]$
has planar Lebesgue measure
$$\mathrm{ofReal}\bigl((b - a)(d - c) + 2((b - a) + (d - c))\varepsilon + \pi\varepsilon^2\bigr).$$
-/
theorem volume_cthickening_closedRect {a b c d ε : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε (closedRect a b c d)) =
      ENNReal.ofReal ((b - a) * (d - c) + 2 * ((b - a) + (d - c)) * ε + Real.pi * ε ^ 2) := by
  have hsub : Metric.cthickening ε (closedRect a b c d) ⊆
      closedRect (a - ε) (b + ε) (c - ε) (d + ε) := by
    intro p hp
    rw [mem_cthickening_closedRect_iff hab hcd hε] at hp
    have h0 : (p 0 - max a (min b (p 0))) ^ 2 ≤ ε ^ 2 := by
      linarith [sq_nonneg (p 1 - max c (min d (p 1)))]
    have h1 : (p 1 - max c (min d (p 1))) ^ 2 ≤ ε ^ 2 := by
      linarith [sq_nonneg (p 0 - max a (min b (p 0)))]
    rw [interval_dist_sq hab] at h0
    rw [interval_dist_sq hcd] at h1
    rw [mem_closedRect]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hlt : p 0 < a
      · simp only [hlt, ite_true] at h0
        nlinarith [sq_nonneg (p 0 - (a - ε))]
      · linarith
    · by_cases hlt : p 0 < a
      · linarith
      · simp only [hlt, ite_false] at h0
        by_cases hgt : b < p 0
        · simp only [hgt, ite_true] at h0
          nlinarith [sq_nonneg (p 0 - (b + ε))]
        · linarith
    · by_cases hlt : p 1 < c
      · simp only [hlt, ite_true] at h1
        nlinarith [sq_nonneg (p 1 - (c - ε))]
      · linarith
    · by_cases hlt : p 1 < c
      · linarith
      · simp only [hlt, ite_false] at h1
        by_cases hgt : d < p 1
        · simp only [hgt, ite_true] at h1
          nlinarith [sq_nonneg (p 1 - (d + ε))]
        · linarith
  have hfin : volume (Metric.cthickening ε (closedRect a b c d)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [volume_closedRect]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
    volume_real_cthickening_closedRect hab hcd hε]

end SteinerThickening

/-! ### Non-vacuity and empty-rectangle witnesses -/

section Witnesses

/-- Concrete non-vacuity witness: the nondegenerate closed rectangle $[1, 4] \times [-2, 0]$
thickened by $\varepsilon = 2$ has planar area $6 + 20 + 4\pi = 26 + 4\pi$. -/
theorem volume_real_cthickening_closedRect_witness :
    volume.real (Metric.cthickening 2 (closedRect 1 4 (-2) 0)) = 26 + 4 * Real.pi := by
  rw [volume_real_cthickening_closedRect (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Boundary / empty-rectangle sharpness witness: when $b < a$ (so $[a, b] \times [c, d]$ is
empty), the closed $\varepsilon$-thickening is empty and has planar Lebesgue measure $0$. -/
theorem volume_cthickening_closedRect_empty (ε : ℝ) :
    volume (Metric.cthickening ε (closedRect 2 1 0 3)) = 0 := by
  have hempty : closedRect 2 1 0 3 = ∅ := by
    ext p
    simp only [mem_closedRect, mem_empty_iff_false, iff_false]
    intro ⟨h0, h1, _⟩
    linarith
  rw [hempty, Metric.cthickening_empty, measure_empty]

end Witnesses

end EuclideanGeometry
