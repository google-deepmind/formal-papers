module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Gluing

/-!
# Pointed Hausdorff Distance and Admissible Metric Gluing

This module develops Gromov's pointed Hausdorff distance `Metric.pointedHausdorffDist` on subsets
of a pseudometric space, its completeness on closed subsets `Metric.PointedCloseds`, countable
and three-space admissible metric gluings along isometric spans, and basepoint identification on
disjoint unions.

## Main declarations

- `Metric.IsPointedHausdorffApprox`, `Metric.isPointedHausdorffApprox_iff`,
  `Metric.IsPointedHausdorffApprox.mono`: symmetric $\varepsilon$-pointed Hausdorff inclusion based
  at $z \in Z$ and upward monotonicity in $\varepsilon > 0$.
- `Metric.pointedHausdorffDist`, `Metric.pointedHausdorffDist_def`,
  `Metric.pointedHausdorffDist_nonneg`, `Metric.pointedHausdorffDist_le_half`,
  `Metric.pointedHausdorffDist_self`, `Metric.pointedHausdorffDist_comm`,
  `Metric.pointedHausdorffDist_triangle`, `Metric.pointedHausdorffDist_closure_left`,
  `Metric.pointedHausdorffDist_closure_right`, `Metric.pointedHausdorffDist_eq_zero_iff_closure_eq`:
  pointed Hausdorff distance $H_z(X, Y)$ capped at $1/2$, pseudometric axioms, and closure
  invariance.
- `Metric.pointedHausdorffDist_mono_ambient`, `Isometry.pointedHausdorffDist_image`,
  `Metric.pointedHausdorffDist_range_le_of_dist_le`,
  `Metric.exists_not_pointedHausdorffDist_mono_without_basepoint_bound`: ambient comparison under
  basepoint-radius control and necessity witness on $\{0, 1\}$.
- `Metric.PointedCloseds`, `Metric.tendsto_pointedHausdorffDist_limsup_of_cauchy`,
  `Metric.mem_iInter_closure_iUnion_of_forall_mem`, `Metric.PointedCloseds.instCompleteSpace`:
  metric space of closed subsets with $H_z$ and Cauchy completeness via the closed upper limit.
- `Metric.exists_metricSpace_glue_seq_consecutive`, `Metric.exists_metricSpace_glue_seq`,
  `Metric.exists_metricSpace_glue_three`, `Metric.not_exists_metricSpace_glue_monodromy`:
  admissible metric gluing of sequences and triples of metric spaces, plus monodromy obstruction.
- `Metric.basepointShiftDist`, `Metric.basepointShiftPseudometric`, `Metric.basepointShiftMetric`,
  `Metric.basepointQuotDist`, `Metric.basepointQuotPseudometric`,
  `Metric.basepointQuotDist_universal`, `Metric.exists_metricSpace_quot_same_basepoint`,
  `Metric.exists_metricSpace_same_basepoint_add_dist`: basepoint-shifting metrics and basepoint
  identification quotients on disjoint unions.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter TopologicalSpace Function
open scoped Topology ENNReal

universe u v w

namespace Metric

/-! ### Subsection 1: Pointed Hausdorff distance and completeness on closed subsets -/

section PointedHausdorff

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Symmetric `ε`-pointed Hausdorff inclusion based at `z : Z` between subsets `X, Y : Set Z`. -/
def IsPointedHausdorffApprox (z : Z) (X Y : Set Z) (ε : ℝ) : Prop :=
  (∀ x ∈ X ∩ closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε) ∧
    (∀ y ∈ Y ∩ closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε)

@[simp, grind =]
theorem isPointedHausdorffApprox_iff (z : Z) (X Y : Set Z) (ε : ℝ) :
    IsPointedHausdorffApprox z X Y ε ↔
      (∀ x ∈ X ∩ closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε) ∧
        (∀ y ∈ Y ∩ closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε) := Iff.rfl

/-- Upward monotonicity of `Metric.IsPointedHausdorffApprox` in the radius parameter `ε > 0`. -/
theorem IsPointedHausdorffApprox.mono {z : Z} {X Y : Set Z} {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ ε') (h : IsPointedHausdorffApprox z X Y ε) :
    IsPointedHausdorffApprox z X Y ε' := by
  have hrad : 1 / ε' ≤ 1 / ε := one_div_le_one_div_of_le hε hε'
  exact ⟨fun x hx ↦ let ⟨y, hy, hd⟩ := h.1 x ⟨hx.1, hx.2.trans hrad⟩; ⟨y, hy, hd.trans hε'⟩,
    fun y hy ↦ let ⟨x, hx, hd⟩ := h.2 y ⟨hy.1, hy.2.trans hrad⟩; ⟨x, hx, hd.trans hε'⟩⟩

/-- Pointed Hausdorff distance based at `z : Z` between subsets `X, Y : Set Z`, capped at
`1 / 2`. -/
def pointedHausdorffDist (z : Z) (X Y : Set Z) : ℝ :=
  sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧
    (∀ x ∈ X ∩ Metric.closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε) ∧
    (∀ y ∈ Y ∩ Metric.closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε)} ∪ {1 / 2})

/-- Unfolding lemma for `Metric.pointedHausdorffDist`. -/
theorem pointedHausdorffDist_def (z : Z) (X Y : Set Z) :
    pointedHausdorffDist z X Y =
      sInf ({ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧
        (∀ x ∈ X ∩ Metric.closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε) ∧
        (∀ y ∈ Y ∩ Metric.closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε)} ∪ {1 / 2}) := rfl

private abbrev pointedHausdorffSet (z : Z) (X Y : Set Z) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ε < 1 / 2 ∧
    (∀ x ∈ X ∩ closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε) ∧
    (∀ y ∈ Y ∩ closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε)} ∪ {1 / 2}

private theorem pointedHausdorffSet_bddBelow (z : Z) (X Y : Set Z) :
    BddBelow (pointedHausdorffSet z X Y) :=
  ⟨0, fun _ hε ↦ hε.elim (fun h ↦ h.1.le) (by rintro rfl; norm_num)⟩

private theorem pointedHausdorffSet_nonempty (z : Z) (X Y : Set Z) :
    (pointedHausdorffSet z X Y).Nonempty := ⟨1 / 2, Or.inr rfl⟩

/-- The pointed Hausdorff distance is nonnegative. -/
theorem pointedHausdorffDist_nonneg (z : Z) (X Y : Set Z) : 0 ≤ pointedHausdorffDist z X Y :=
  le_csInf (pointedHausdorffSet_nonempty z X Y) fun _ hε ↦
    hε.elim (fun h ↦ h.1.le) (by rintro rfl; norm_num)

/-- The pointed Hausdorff distance is bounded above by `1 / 2`. -/
theorem pointedHausdorffDist_le_half (z : Z) (X Y : Set Z) : pointedHausdorffDist z X Y ≤ 1 / 2 :=
  csInf_le (pointedHausdorffSet_bddBelow z X Y) (Or.inr rfl)

/-- Upper bound criterion for `Metric.pointedHausdorffDist` from symmetric `ε`-inclusions. -/
theorem pointedHausdorffDist_le_of_forall_closedBall {z : Z} {X Y : Set Z} {ε : ℝ} (hε : 0 < ε)
    (hXY : ∀ x ∈ X ∩ closedBall z (1 / ε), ∃ y ∈ Y, dist x y ≤ ε)
    (hYX : ∀ y ∈ Y ∩ closedBall z (1 / ε), ∃ x ∈ X, dist y x ≤ ε) :
    pointedHausdorffDist z X Y ≤ ε :=
  if hlt : ε < 1 / 2 then csInf_le (pointedHausdorffSet_bddBelow z X Y) (Or.inl ⟨hε, hlt, hXY, hYX⟩)
  else (pointedHausdorffDist_le_half z X Y).trans (not_lt.1 hlt)

/-- Upper bound for `Metric.pointedHausdorffDist` from `Metric.IsPointedHausdorffApprox`. -/
theorem pointedHausdorffDist_le_of_isPointedHausdorffApprox {z : Z} {X Y : Set Z} {ε : ℝ}
    (hε : 0 < ε) (h : IsPointedHausdorffApprox z X Y ε) : pointedHausdorffDist z X Y ≤ ε :=
  pointedHausdorffDist_le_of_forall_closedBall hε h.1 h.2

/-- Strict upper bound `pointedHausdorffDist z X Y < ε` (with `ε ≤ 1 / 2`) yields an intermediate
parameter `η ∈ (0, ε)` with `η < 1 / 2` satisfying `IsPointedHausdorffApprox z X Y η`. -/
theorem exists_isPointedHausdorffApprox_of_pointedHausdorffDist_lt {z : Z} {X Y : Set Z} {ε : ℝ}
    (h : pointedHausdorffDist z X Y < ε) (hε : ε ≤ 1 / 2) :
    ∃ η, 0 < η ∧ η < ε ∧ η < 1 / 2 ∧ IsPointedHausdorffApprox z X Y η := by
  obtain ⟨η, ⟨hη0, hηhalf, h1, h2⟩ | rfl, hηlt⟩ :=
    (csInf_lt_iff (pointedHausdorffSet_bddBelow z X Y) (pointedHausdorffSet_nonempty z X Y)).1 h
  · exact ⟨η, hη0, hηlt, hηhalf, h1, h2⟩
  · linarith

/-- If `pointedHausdorffDist z X Y < ε` and `ε ≤ 1 / 2`, then `IsPointedHausdorffApprox z X Y ε`. -/
theorem isPointedHausdorffApprox_of_pointedHausdorffDist_lt {z : Z} {X Y : Set Z} {ε : ℝ}
    (h : pointedHausdorffDist z X Y < ε) (hε : ε ≤ 1 / 2) : IsPointedHausdorffApprox z X Y ε := by
  obtain ⟨η, hη0, hηlt, -, hη⟩ := exists_isPointedHausdorffApprox_of_pointedHausdorffDist_lt h hε
  exact hη.mono hη0 hηlt.le

/-- Lower bound criterion: if every `η` with `0 < η < 1 / 2` satisfying
`IsPointedHausdorffApprox z X Y η` obeys `r ≤ η` and `r ≤ 1 / 2`, then
`r ≤ pointedHausdorffDist z X Y`. -/
theorem le_pointedHausdorffDist_of_forall {z : Z} {X Y : Set Z} {r : ℝ} (hr : r ≤ 1 / 2)
    (h : ∀ η, 0 < η → η < 1 / 2 → IsPointedHausdorffApprox z X Y η → r ≤ η) :
    r ≤ pointedHausdorffDist z X Y :=
  le_csInf (pointedHausdorffSet_nonempty z X Y) fun η hη ↦
    hη.elim (fun ⟨h0, hlt, h1, h2⟩ ↦ h η h0 hlt ⟨h1, h2⟩) (by rintro rfl; exact hr)

/-- The pointed Hausdorff distance from any set to itself is zero. -/
@[simp]
theorem pointedHausdorffDist_self (z : Z) (X : Set Z) : pointedHausdorffDist z X X = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (pointedHausdorffDist_nonneg z X X)
  rw [zero_add]; have hε0 : 0 < min (δ / 2) (1 / 4) := by positivity
  refine (pointedHausdorffDist_le_of_isPointedHausdorffApprox hε0 ?_).trans
    ((min_le_left _ _).trans (by linarith))
  exact ⟨fun x hx ↦ ⟨x, hx.1, (dist_self x).trans_le hε0.le⟩,
    fun x hx ↦ ⟨x, hx.1, (dist_self x).trans_le hε0.le⟩⟩

/-- Symmetry of the pointed Hausdorff distance. -/
theorem pointedHausdorffDist_comm (z : Z) (X Y : Set Z) :
    pointedHausdorffDist z X Y = pointedHausdorffDist z Y X := by
  simp only [pointedHausdorffDist, and_comm]

/-- Shifting the basepoint to a zero-distance point preserves `Metric.pointedHausdorffDist`. -/
theorem pointedHausdorffDist_congr_basepoint {z z' : Z} (hzz' : dist z z' = 0) (X Y : Set Z) :
    pointedHausdorffDist z X Y = pointedHausdorffDist z' X Y := by
  have hball : ∀ r : ℝ, closedBall z r = closedBall z' r := fun r ↦ Set.ext fun w ↦ by
    simp only [mem_closedBall]
    exact ⟨fun h ↦ (dist_triangle w z z').trans (by linarith),
      fun h ↦ (dist_triangle w z' z).trans (by rw [dist_comm z' z]; linarith)⟩
  simp only [pointedHausdorffDist_def, hball]

private theorem add_one_div_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1 / 2) :
    a + 1 / (a + b) ≤ 1 / b := by
  have hnum : 1 / b - (a + 1 / (a + b)) = a * (1 - b * (a + b)) / (b * (a + b)) := by
    field_simp; ring
  rw [← sub_nonneg, hnum]; exact div_nonneg (mul_nonneg ha.le (by nlinarith)) (by positivity)

/-- Triangle inequality for the pointed Hausdorff distance. -/
theorem pointedHausdorffDist_triangle (z : Z) (X W Y : Set Z) :
    pointedHausdorffDist z X Y ≤ pointedHausdorffDist z X W + pointedHausdorffDist z W Y := by
  set a := pointedHausdorffDist z X W; set b := pointedHausdorffDist z W Y
  have ha0 := pointedHausdorffDist_nonneg z X W; have hb0 := pointedHausdorffDist_nonneg z W Y
  by_cases hab : 1 / 2 ≤ a + b
  · exact (pointedHausdorffDist_le_half z X Y).trans hab
  have hab' : a + b < 1 / 2 := not_le.1 hab
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set δ' := min (δ / 3) ((1 / 2 - (a + b)) / 4)
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by linarith)
  have hδ'r : δ' ≤ (1 / 2 - (a + b)) / 4 := min_le_right _ _
  set η₁ := a + δ'; set η₂ := b + δ'; set η := η₁ + η₂
  have hη₁0 : 0 < η₁ := by linarith
  have hη₂0 : 0 < η₂ := by linarith
  have hXW := isPointedHausdorffApprox_of_pointedHausdorffDist_lt (z := z) (X := X) (Y := W)
    (ε := η₁) (by linarith) (by linarith)
  have hWY := isPointedHausdorffApprox_of_pointedHausdorffDist_lt (z := z) (X := W) (Y := Y)
    (ε := η₂) (by linarith) (by linarith)
  have hXY : IsPointedHausdorffApprox z X Y η := ⟨fun x hx ↦ by
    obtain ⟨w, hwW, hxw⟩ := hXW.1 x ⟨hx.1, hx.2.trans (one_div_le_one_div_of_le hη₁0 (by linarith))⟩
    obtain ⟨y, hyY, hwy⟩ := hWY.1 w ⟨hwW, (dist_triangle w x z).trans <| by
      rw [dist_comm w x]
      exact (add_le_add hxw hx.2).trans (add_one_div_add_le hη₁0 hη₂0 (by linarith))⟩
    exact ⟨y, hyY, (dist_triangle x w y).trans (add_le_add hxw hwy)⟩, fun y hy ↦ by
    obtain ⟨w, hwW, hyw⟩ := hWY.2 y ⟨hy.1, hy.2.trans (one_div_le_one_div_of_le hη₂0 (by linarith))⟩
    obtain ⟨x, hxX, hwx⟩ := hXW.2 w ⟨hwW, (dist_triangle w y z).trans <| by
      rw [dist_comm w y]
      exact (add_le_add hyw hy.2).trans
        (by simpa [η, add_comm] using add_one_div_add_le hη₂0 hη₁0 (by linarith))⟩
    exact ⟨x, hxX, (dist_triangle y w x).trans (by linarith)⟩⟩
  have hle := pointedHausdorffDist_le_of_isPointedHausdorffApprox (by positivity) hXY
  linarith [min_le_left (δ / 3) ((1 / 2 - (a + b)) / 4)]

/-- The pointed Hausdorff distance between `X` and `closure X` is zero. -/
@[simp]
theorem pointedHausdorffDist_closure_self (z : Z) (X : Set Z) :
    pointedHausdorffDist z X (closure X) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (pointedHausdorffDist_nonneg z X _)
  rw [zero_add]; set ε := min (δ / 2) (1 / 4); have hε0 : 0 < ε := by positivity
  refine (pointedHausdorffDist_le_of_isPointedHausdorffApprox hε0
    ⟨fun x hx ↦ ⟨x, subset_closure hx.1, (dist_self x).trans_le hε0.le⟩, fun y hy ↦ ?_⟩).trans
    ((min_le_left _ _).trans (by linarith))
  obtain ⟨x, hxX, hxy⟩ := Metric.mem_closure_iff.1 hy.1 ε hε0; exact ⟨x, hxX, hxy.le⟩

@[simp]
theorem pointedHausdorffDist_closure_left (z : Z) (X Y : Set Z) :
    pointedHausdorffDist z (closure X) Y = pointedHausdorffDist z X Y :=
  le_antisymm
    (by simpa [pointedHausdorffDist_comm z (closure X) X] using
      pointedHausdorffDist_triangle z (closure X) X Y)
    (by simpa using pointedHausdorffDist_triangle z X (closure X) Y)

@[simp]
theorem pointedHausdorffDist_closure_right (z : Z) (X Y : Set Z) :
    pointedHausdorffDist z X (closure Y) = pointedHausdorffDist z X Y := by
  rw [pointedHausdorffDist_comm, pointedHausdorffDist_closure_left, pointedHausdorffDist_comm]

private theorem subset_closure_of_pointedHausdorffDist_eq_zero {z : Z} {X Y : Set Z}
    (h : pointedHausdorffDist z X Y = 0) : X ⊆ closure Y := fun x hx ↦
  Metric.mem_closure_iff.2 fun δ hδ ↦ by
    set ε := min (min (δ / 2) (1 / 4)) (1 / (dist x z + 1))
    have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hrad : dist x z ≤ 1 / ε := by
      have := one_div_le_one_div_of_le hε0 (min_le_right _ _)
      rw [one_div_one_div] at this; linarith
    obtain ⟨y, hyY, hxy⟩ := (isPointedHausdorffApprox_of_pointedHausdorffDist_lt (z := z) (X := X)
      (Y := Y) (ε := ε) (by linarith)
      ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num)))).1 x ⟨hx, hrad⟩
    exact ⟨y, hyY,
      hxy.trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))⟩

/-- The pointed Hausdorff distance vanishes if and only if `closure X = closure Y`. -/
theorem pointedHausdorffDist_eq_zero_iff_closure_eq (z : Z) (X Y : Set Z) :
    pointedHausdorffDist z X Y = 0 ↔ closure X = closure Y := by
  refine ⟨fun h ↦ subset_antisymm
    (closure_minimal (subset_closure_of_pointedHausdorffDist_eq_zero h) isClosed_closure)
    (closure_minimal (subset_closure_of_pointedHausdorffDist_eq_zero
      (pointedHausdorffDist_comm z Y X ▸ h)) isClosed_closure), fun h ↦ ?_⟩
  rw [← pointedHausdorffDist_closure_left, ← pointedHausdorffDist_closure_right, h,
    pointedHausdorffDist_self]

/-- On closed subsets of a pseudometric space, `pointedHausdorffDist z X Y = 0` holds iff
`X = Y`. -/
theorem pointedHausdorffDist_eq_zero_iff_of_isClosed {z : Z} {X Y : Set Z} (hX : IsClosed X)
    (hY : IsClosed Y) : pointedHausdorffDist z X Y = 0 ↔ X = Y := by
  rw [pointedHausdorffDist_eq_zero_iff_closure_eq, hX.closure_eq, hY.closure_eq]

/-- Monotonicity of `Metric.pointedHausdorffDist` with respect to two ambient pseudometrics `m₁, m₂`
when `m₂` dominates `m₁` between `X` and `Y` and `m₁` dominates `m₂` on basepoint radii. -/
theorem pointedHausdorffDist_mono_ambient {Z₀ : Type*} (m₁ m₂ : PseudoMetricSpace Z₀) (z : Z₀)
    (X Y : Set Z₀)
    (hx : ∀ x ∈ X, @dist Z₀ m₂.toDist x z ≤ @dist Z₀ m₁.toDist x z)
    (hy : ∀ y ∈ Y, @dist Z₀ m₂.toDist y z ≤ @dist Z₀ m₁.toDist y z)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, @dist Z₀ m₁.toDist x y ≤ @dist Z₀ m₂.toDist x y) :
    @pointedHausdorffDist Z₀ m₁ z X Y ≤ @pointedHausdorffDist Z₀ m₂ z X Y := by
  refine le_csInf (@pointedHausdorffSet_nonempty Z₀ m₂ z X Y) ?_
  rintro ε (⟨hε0, -, h1, h2⟩ | rfl)
  · refine @pointedHausdorffDist_le_of_isPointedHausdorffApprox Z₀ m₁ z X Y ε hε0
      ⟨fun x hxm ↦ ?_, fun y hym ↦ ?_⟩
    · obtain ⟨y, hyY, hd⟩ := h1 x ⟨hxm.1, (hx x hxm.1).trans hxm.2⟩
      exact ⟨y, hyY, (hxy x hxm.1 y hyY).trans hd⟩
    · obtain ⟨x, hxX, hd⟩ := h2 y ⟨hym.1, (hy y hym.1).trans hym.2⟩
      exact ⟨x, hxX, by
        rw [@dist_comm Z₀ m₁ y x]; exact (hxy x hxX y hym.1).trans (by rwa [@dist_comm Z₀ m₂ x y])⟩
  · exact @pointedHausdorffDist_le_half Z₀ m₁ z X Y

/-- Counterexample showing that `Metric.pointedHausdorffDist_mono_ambient` fails without the
basepoint-radius control `dist₂ x z ≤ dist₁ x z`: on `Fin 2` with `z = 0`, `X = {1}`, `Y = ∅`,
`d₁(1, 0) = 2`, and `d₂(1, 0) = 10`, one has `d₁ ≤ d₂` everywhere yet `H_0^{d₁}(X, Y) = 1 / 2 >
1 / 10 = H_0^{d₂}(X, Y)`. -/
theorem exists_not_pointedHausdorffDist_mono_without_basepoint_bound :
    ∃ (m₁ m₂ : MetricSpace (Fin 2)),
      (∀ a b : Fin 2, @dist (Fin 2) m₁.toDist a b ≤ @dist (Fin 2) m₂.toDist a b) ∧
      @pointedHausdorffDist (Fin 2) m₁.toPseudoMetricSpace 0 {1} ∅ = 1 / 2 ∧
      @pointedHausdorffDist (Fin 2) m₂.toPseudoMetricSpace 0 {1} ∅ = 1 / 10 := by
  let f₁ : Fin 2 → ℝ := ![0, 2]
  let f₂ : Fin 2 → ℝ := ![0, 10]
  have hf₁ : Function.Injective f₁ := fun i j h ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [f₁] at h
    · norm_num [f₁] at h
    · rfl
  have hf₂ : Function.Injective f₂ := fun i j h ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [f₂] at h
    · norm_num [f₂] at h
    · rfl
  let m₁ : MetricSpace (Fin 2) := MetricSpace.induced f₁ hf₁ inferInstance
  let m₂ : MetricSpace (Fin 2) := MetricSpace.induced f₂ hf₂ inferInstance
  refine ⟨m₁, m₂, fun a b ↦ ?_, ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      change |f₁ _ - f₁ _| ≤ |f₂ _ - f₂ _| <;> norm_num [f₁, f₂]
  · refine le_antisymm (@pointedHausdorffDist_le_half (Fin 2) m₁.toPseudoMetricSpace 0 {1} ∅)
      (@le_pointedHausdorffDist_of_forall (Fin 2) m₁.toPseudoMetricSpace 0 {1} ∅ (1 / 2) le_rfl
        fun η hη0 hηhalf hap ↦ ?_)
    have hrad : @dist (Fin 2) m₁.toDist 1 0 ≤ 1 / η := by
      change |f₁ 1 - f₁ 0| ≤ 1 / η
      have h2 : (2 : ℝ) ≤ 1 / η := by rw [le_one_div _ hη0] <;> linarith
      simpa [f₁] using h2
    obtain ⟨y, hy, -⟩ := hap.1 1 ⟨rfl, hrad⟩; exact hy.elim
  · refine le_antisymm ?_
      (@le_pointedHausdorffDist_of_forall (Fin 2) m₂.toPseudoMetricSpace 0 {1} ∅ (1 / 10)
        (by norm_num) fun η hη0 _ hap ↦ ?_)
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set ε := min (1 / 10 + δ / 2) (1 / 4)
      have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
      have hεgt : 1 / 10 < ε := lt_min (by linarith) (by norm_num)
      refine (@pointedHausdorffDist_le_of_isPointedHausdorffApprox (Fin 2) m₂.toPseudoMetricSpace
        0 {1} ∅ ε hε0 ⟨fun x hx ↦ ?_, fun y hy ↦ hy.1.elim⟩).trans
        ((min_le_left _ _).trans (by linarith))
      rcases hx with ⟨rfl, hrad⟩
      have hd10 : @dist (Fin 2) m₂.toDist 1 0 = 10 := by
        change |f₂ 1 - f₂ 0| = 10; norm_num [f₂]
      have hrad' : (10 : ℝ) ≤ 1 / ε :=
        hd10 ▸ (@mem_closedBall (Fin 2) m₂.toPseudoMetricSpace 0 1 (1 / ε)).1 hrad
      have hlt10 : 1 / ε < 10 := by rw [div_lt_iff₀ hε0]; linarith
      linarith
    · by_contra! hlt
      have hrad : @dist (Fin 2) m₂.toDist 1 0 ≤ 1 / η := by
        change |f₂ 1 - f₂ 0| ≤ 1 / η
        have h10 : (10 : ℝ) ≤ 1 / η := by rw [le_one_div _ hη0] <;> linarith
        simpa [f₂] using h10
      obtain ⟨y, hy, -⟩ := hap.1 1 ⟨rfl, hrad⟩; exact hy.elim

/-- Invariance of `Metric.pointedHausdorffDist` along an isometric embedding. -/
theorem _root_.Isometry.pointedHausdorffDist_image {W : Type*} [PseudoMetricSpace W] {φ : Z → W}
    (hφ : Isometry φ) (z : Z) (X Y : Set Z) :
    pointedHausdorffDist (φ z) (φ '' X) (φ '' Y) = pointedHausdorffDist z X Y := by
  have hdir : ∀ {A B : Set Z} {ε : ℝ},
      (∀ x ∈ φ '' A ∩ closedBall (φ z) (1 / ε), ∃ y ∈ φ '' B, dist x y ≤ ε) ↔
        (∀ x ∈ A ∩ closedBall z (1 / ε), ∃ y ∈ B, dist x y ≤ ε) := fun {A B ε} ↦
    ⟨fun h x hx ↦ by
      obtain ⟨_, ⟨y, hyB, rfl⟩, hxy⟩ :=
        h (φ x) ⟨⟨x, hx.1, rfl⟩, by simpa [mem_closedBall, hφ.dist_eq] using hx.2⟩
      exact ⟨y, hyB, by simpa [hφ.dist_eq] using hxy⟩,
    fun h ↦ by
      rintro _ ⟨⟨x, hxA, rfl⟩, hx⟩
      obtain ⟨y, hyB, hxy⟩ := h x ⟨hxA, by simpa [mem_closedBall, hφ.dist_eq] using hx⟩
      exact ⟨φ y, ⟨y, hyB, rfl⟩, by simpa [hφ.dist_eq] using hxy⟩⟩
  simp only [pointedHausdorffDist_def, hdir]

/-- Transfer inequality for `Metric.pointedHausdorffDist` between two pointed couplings of `(X, x)`
and `(Y, y)` whose cross-distances satisfy `dist (f₁ u) (g₁ v) ≤ dist (f₂ u) (g₂ v)`. -/
theorem pointedHausdorffDist_range_le_of_dist_le {X Y Z₁ Z₂ : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z₁] [PseudoMetricSpace Z₂]
    {x : X} {y : Y} {z₁ : Z₁} {z₂ : Z₂} {f₁ : X → Z₁} {g₁ : Y → Z₁} {f₂ : X → Z₂} {g₂ : Y → Z₂}
    (hf₁ : Isometry f₁) (hg₁ : Isometry g₁) (hf₂ : Isometry f₂) (hg₂ : Isometry g₂)
    (hfx₁ : f₁ x = z₁) (hgy₁ : g₁ y = z₁) (hfx₂ : f₂ x = z₂) (hgy₂ : g₂ y = z₂)
    (hcross : ∀ u v, dist (f₁ u) (g₁ v) ≤ dist (f₂ u) (g₂ v)) :
    pointedHausdorffDist z₁ (range f₁) (range g₁) ≤
      pointedHausdorffDist z₂ (range f₂) (range g₂) := by
  let m₁ : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced (Sum.elim f₁ g₁) inferInstance
  let m₂ : PseudoMetricSpace (X ⊕ Y) := PseudoMetricSpace.induced (Sum.elim f₂ g₂) inferInstance
  have hi₁ := @_root_.Isometry.pointedHausdorffDist_image (X ⊕ Y) m₁ Z₁ _ (Sum.elim f₁ g₁)
    (@Isometry.of_dist_eq (X ⊕ Y) Z₁ m₁ _ _ fun _ _ ↦ rfl) (.inl x) (range Sum.inl) (range Sum.inr)
  have hi₂ := @_root_.Isometry.pointedHausdorffDist_image (X ⊕ Y) m₂ Z₂ _ (Sum.elim f₂ g₂)
    (@Isometry.of_dist_eq (X ⊕ Y) Z₂ m₂ _ _ fun _ _ ↦ rfl) (.inl x) (range Sum.inl) (range Sum.inr)
  simp only [← range_comp, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, hfx₁, hfx₂]
    at hi₁ hi₂
  rw [hi₁, hi₂]
  refine pointedHausdorffDist_mono_ambient m₁ m₂ (.inl x) (range Sum.inl) (range Sum.inr) ?_ ?_ ?_
  · rintro _ ⟨u, rfl⟩
    change dist (f₂ u) (f₂ x) ≤ dist (f₁ u) (f₁ x); rw [hf₁.dist_eq, hf₂.dist_eq]
  · rintro _ ⟨v, rfl⟩; change dist (g₂ v) (f₂ x) ≤ dist (g₁ v) (f₁ x)
    rw [hfx₁, ← hgy₁, hg₁.dist_eq, hfx₂, ← hgy₂, hg₂.dist_eq]
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact hcross u v

/-- Type wrapper around `TopologicalSpace.Closeds Z` equipped with
`Metric.pointedHausdorffDist z`. -/
structure PointedCloseds {Z₀ : Type*} [TopologicalSpace Z₀] (z : Z₀) where
  /-- Underlying closed subset of `Z₀`. -/
  toCloseds : Closeds Z₀

namespace PointedCloseds

/-- `SetLike` instance identifying `PointedCloseds z` with closed subsets of `Z₀`. -/
instance instSetLike {Z₀ : Type*} [TopologicalSpace Z₀] (z : Z₀) :
    SetLike (PointedCloseds z) Z₀ where
  coe s := s.toCloseds
  coe_injective s t h := by cases s; cases t; congr; exact SetLike.ext' h

@[ext]
theorem ext {Z₀ : Type*} [TopologicalSpace Z₀] {z : Z₀} {s t : PointedCloseds z}
    (h : (s : Set Z₀) = (t : Set Z₀)) : s = t := SetLike.ext' h

/-- Every `s : PointedCloseds z` is closed in `Z₀`. -/
theorem isClosed {Z₀ : Type*} [TopologicalSpace Z₀] {z : Z₀} (s : PointedCloseds z) :
    IsClosed (s : Set Z₀) := s.toCloseds.isClosed

/-- Default inhabited element `∅` of `PointedCloseds z`. -/
instance instInhabited {Z₀ : Type*} [TopologicalSpace Z₀] (z : Z₀) :
    Inhabited (PointedCloseds z) := ⟨⟨⊥⟩⟩

/-- Canonical `MetricSpace` structure on `PointedCloseds z` with distance
`Metric.pointedHausdorffDist z` when `Z₀` is a metric space. -/
instance instMetricSpace {Z₀ : Type*} [MetricSpace Z₀] (z : Z₀) :
    MetricSpace (PointedCloseds z) where
  dist s t := pointedHausdorffDist z s t
  dist_self s := pointedHausdorffDist_self z s
  dist_comm s t := pointedHausdorffDist_comm z s t
  dist_triangle s u t := pointedHausdorffDist_triangle z s u t
  eq_of_dist_eq_zero {s t} h :=
    ext ((pointedHausdorffDist_eq_zero_iff_of_isClosed s.isClosed t.isClosed).1 h)

@[simp, grind =]
theorem dist_eq {Z₀ : Type*} [MetricSpace Z₀] {z : Z₀} (s t : PointedCloseds z) :
    dist s t = pointedHausdorffDist z s t := rfl

end PointedCloseds

/-- If `z ∈ S n` for every `n : ℕ`, then `z` belongs to the closed upper limit
`⋂ N : ℕ, closure (⋃ m ≥ N, S m)`. -/
theorem mem_iInter_closure_iUnion_of_forall_mem {Z₀ : Type*} [TopologicalSpace Z₀] {z : Z₀}
    {S : ℕ → Set Z₀} (hz : ∀ n, z ∈ S n) :
    z ∈ ⋂ N : ℕ, closure (⋃ m ≥ N, S m) :=
  mem_iInter.2 fun N ↦ subset_closure (mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨le_rfl, hz N⟩⟩)

/-- Explicit Cauchy completeness of `Metric.pointedHausdorffDist` on subsets of a complete metric
space: every `pointedHausdorffDist`-Cauchy sequence `S : ℕ → Set Z₀` converges in
`pointedHausdorffDist z` to the closed upper limit `L = ⋂ N, closure (⋃ m ≥ N, S m)`. -/
theorem tendsto_pointedHausdorffDist_limsup_of_cauchy {Z₀ : Type*} [MetricSpace Z₀]
    [CompleteSpace Z₀] (z : Z₀) (S : ℕ → Set Z₀)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, pointedHausdorffDist z (S m) (S n) < ε) :
    Tendsto (fun n ↦ pointedHausdorffDist z (S n) (⋂ N : ℕ, closure (⋃ m ≥ N, S m)))
      atTop (𝓝 0) := by
  set L : Set Z₀ := ⋂ N : ℕ, closure (⋃ m ≥ N, S m)
  let B : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3)
  have hBpos : ∀ k, 0 < B k := fun _ ↦ by positivity
  have hB8 : ∀ k, B k ≤ 1 / 8 := fun k ↦
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 3 ≤ k + 3)).trans_eq
      (by norm_num)
  have hBhalf : ∀ k, B k ≤ 1 / 2 := fun k ↦ (hB8 k).trans (by norm_num)
  have hrad_aux : ∀ n l : ℕ, 1 / (2 * B n) + 1 ≤ 1 / B (n + l) := fun n l ↦ by
    rw [show 1 / (2 * B n) = (2 : ℝ) ^ (n + 2) by simp [B]; ring,
      show 1 / B (n + l) = (2 : ℝ) ^ (n + l + 3) by simp [B]]
    calc (2 : ℝ) ^ (n + 2) + 1 ≤ (2 : ℝ) ^ (n + 2) + (2 : ℝ) ^ (n + 2) := by
          gcongr; exact one_le_pow₀ (by norm_num)
      _ = (2 : ℝ) ^ (n + 3) := by ring
      _ ≤ (2 : ℝ) ^ (n + l + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  choose idx hidx using fun k ↦ hcauchy (B k) (hBpos k)
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (idx 0) fun j prev ↦ max (prev + 1) (idx (j + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ k, idx k ≤ φ k := fun k ↦ by cases k <;> simp [φ]
  have hφ_dist : ∀ k m n, φ k ≤ m → φ k ≤ n → pointedHausdorffDist z (S m) (S n) < B k :=
    fun k m n hm hn ↦ hidx k m ((hφ_ge k).trans hm) n ((hφ_ge k).trans hn)
  have hsub_le : ∀ n : ℕ, pointedHausdorffDist z (S (φ n)) L ≤ 2 * B n := fun n ↦ by
    refine pointedHausdorffDist_le_of_isPointedHausdorffApprox (by positivity)
      ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxr : dist x z ≤ 1 / (2 * B n) := mem_closedBall.1 hx.2
      have hstep : ∀ (l : ℕ)
          (u : {w : Z₀ // w ∈ S (φ (n + l)) ∧ dist w x ≤ 2 * B n * (1 - (1 / 2 : ℝ) ^ l)}),
          ∃ u' : {w : Z₀ // w ∈ S (φ (n + (l + 1))) ∧
              dist w x ≤ 2 * B n * (1 - (1 / 2 : ℝ) ^ (l + 1))},
            dist u.val u'.val ≤ (2 * B n) / 2 / 2 ^ l := fun l ⟨u, huS, hux⟩ ↦ by
        have hux' : dist u x ≤ 2 * B n := by
          have : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
          nlinarith [hBpos n]
        have huball : dist u z ≤ 1 / B (n + l) := by
          linarith [dist_triangle u x z, hrad_aux n l, hB8 n]
        obtain ⟨w, hwS, huw⟩ := (isPointedHausdorffApprox_of_pointedHausdorffDist_lt
          (hφ_dist (n + l) (φ (n + l)) (φ (n + (l + 1))) le_rfl
            (hφ_mono.monotone (Nat.add_le_add_left (Nat.le_succ l) n)))
          (hBhalf (n + l))).1 u ⟨huS, huball⟩
        have hBeq : B (n + l) = (2 * B n) / 2 / 2 ^ l := by simp [B, pow_add, div_eq_mul_inv]; ring
        have hwx : dist w x ≤ 2 * B n * (1 - (1 / 2 : ℝ) ^ (l + 1)) := by
          have htri : dist w x ≤ dist u w + dist u x := by
            rw [dist_comm u w]; exact dist_triangle w u x
          have halg : (2 * B n) / 2 / 2 ^ l + 2 * B n * (1 - (1 / 2 : ℝ) ^ l) =
              2 * B n * (1 - (1 / 2 : ℝ) ^ (l + 1)) := by rw [pow_succ, one_div_pow]; ring
          linarith [hBeq ▸ huw]
        exact ⟨⟨w, hwS, hwx⟩, hBeq ▸ huw⟩
      let seq : ∀ l : ℕ,
          {w : Z₀ // w ∈ S (φ (n + l)) ∧ dist w x ≤ 2 * B n * (1 - (1 / 2 : ℝ) ^ l)} :=
        fun l ↦ Nat.recOn l ⟨x, hx.1, by simp⟩ fun k cur ↦ (hstep k cur).choose
      have hseq_dist : ∀ l : ℕ, dist (seq l).val (seq (l + 1)).val ≤ (2 * B n) / 2 / 2 ^ l :=
        fun l ↦ (hstep l (seq l)).choose_spec
      obtain ⟨y, hylim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hseq_dist)
      refine ⟨y, mem_iInter.2 fun N ↦ mem_closure_of_tendsto hylim <| eventually_atTop.2
        ⟨N, fun l hl ↦ mem_iUnion.2 ⟨φ (n + l), mem_iUnion.2
          ⟨hl.trans ((Nat.le_add_left l n).trans (hφ_mono.id_le _)), (seq l).property.1⟩⟩⟩, ?_⟩
      simpa [seq] using dist_le_of_le_geometric_two_of_tendsto₀ hseq_dist hylim
    · obtain ⟨w, hwU, hxw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hx.1 (φ n)) (B n) (hBpos n)
      simp only [mem_iUnion, exists_prop] at hwU; obtain ⟨m, hm, hwS⟩ := hwU
      have hwball : dist w z ≤ 1 / B n := by
        have h1 : dist w z ≤ dist x w + dist x z := by rw [dist_comm x w]; exact dist_triangle w x z
        linarith [mem_closedBall.1 hx.2, hrad_aux n 0, hB8 n]
      obtain ⟨y, hyS, hwy⟩ := (isPointedHausdorffApprox_of_pointedHausdorffDist_lt
        (hφ_dist n m (φ n) hm le_rfl) (hBhalf n)).1 w ⟨hwS, hwball⟩
      exact ⟨y, hyS, (dist_triangle x w y).trans (by linarith)⟩
  have hlim : Tendsto (fun k ↦ 3 * B k) atTop (𝓝 0) := by
    rw [show (fun k ↦ 3 * B k) = fun k ↦ (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ k from
      funext fun k ↦ by simp [B, pow_add]; ring]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (3 / 8 : ℝ)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists_forall_of_atTop
  refine eventually_atTop.2 ⟨φ K, fun m hm ↦ ?_⟩
  have hd3 : pointedHausdorffDist z (S m) L < 3 * B K :=
    lt_of_le_of_lt (pointedHausdorffDist_triangle z (S m) (S (φ K)) L)
      (by linarith [hφ_dist K m (φ K) hm le_rfl, hsub_le K])
  have hBK : |3 * B K - 0| < ε := by simpa [Real.dist_eq] using hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pointedHausdorffDist_nonneg z (S m) L)]
  linarith [abs_lt.1 hBK]

/-- If `Z₀` is complete, `Metric.PointedCloseds z` is a complete metric space. -/
instance PointedCloseds.instCompleteSpace {Z₀ : Type*} [MetricSpace Z₀] [CompleteSpace Z₀]
    (z : Z₀) : CompleteSpace (PointedCloseds z) :=
  Metric.complete_of_cauchySeq_tendsto fun s hs ↦
    ⟨⟨⟨⋂ N : ℕ, closure (⋃ m ≥ N, (s m : Set Z₀)), isClosed_iInter fun _ ↦ isClosed_closure⟩⟩,
      tendsto_iff_dist_tendsto_zero.2 <|
        tendsto_pointedHausdorffDist_limsup_of_cauchy z (fun m ↦ (s m : Set Z₀)) fun ε hε ↦
          Metric.cauchySeq_iff.1 hs ε hε⟩

end PointedHausdorff

/-! ### Subsection 2: Admissible metric gluing and basepoint identification -/

section SequenceGluing

/-- If `Y` is covered by the ranges of continuous maps from two separable spaces `A` and `B`, then
`Y` is separable. -/
theorem separableSpace_of_surj_sum {A B Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] [SeparableSpace A] [SeparableSpace B]
    {f : A → Y} {g : B → Y} (hf : Continuous f) (hg : Continuous g)
    (hsurj : ∀ y : Y, y ∈ range f ∪ range g) : SeparableSpace Y := by
  obtain ⟨sA, hsAc, hsAd⟩ := exists_countable_dense A
  obtain ⟨sB, hsBc, hsBd⟩ := exists_countable_dense B
  refine ⟨f '' sA ∪ g '' sB, (hsAc.image f).union (hsBc.image g), fun y ↦ ?_⟩
  rcases hsurj y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact closure_mono subset_union_left (hf.range_subset_closure_image_dense hsAd ⟨a, rfl⟩)
  · exact closure_mono subset_union_right (hg.range_subset_closure_image_dense hsBd ⟨b, rfl⟩)

/-- Separability of the metric `SeparationQuotient` of a disjoint union `A ⊕ B` when `A` and `B`
are separable and the canonical projections are continuous. -/
theorem separableSpace_separationQuotient_sum {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [SeparableSpace A] [SeparableSpace B]
    (pm : PseudoMetricSpace (A ⊕ B))
    (hinl : @Continuous A (@SeparationQuotient (A ⊕ B) pm.toUniformSpace.toTopologicalSpace) _
      (@SeparationQuotient.instMetricSpace (A ⊕ B) pm).toUniformSpace.toTopologicalSpace
      (fun a ↦ @SeparationQuotient.mk (A ⊕ B) pm.toUniformSpace.toTopologicalSpace (.inl a)))
    (hinr : @Continuous B (@SeparationQuotient (A ⊕ B) pm.toUniformSpace.toTopologicalSpace) _
      (@SeparationQuotient.instMetricSpace (A ⊕ B) pm).toUniformSpace.toTopologicalSpace
      (fun b ↦ @SeparationQuotient.mk (A ⊕ B) pm.toUniformSpace.toTopologicalSpace (.inr b))) :
    @SeparableSpace (@SeparationQuotient (A ⊕ B) pm.toUniformSpace.toTopologicalSpace)
      (@SeparationQuotient.instMetricSpace (A ⊕ B) pm).toUniformSpace.toTopologicalSpace := by
  let t := pm.toUniformSpace.toTopologicalSpace
  let tQ := (@SeparationQuotient.instMetricSpace (A ⊕ B) pm).toUniformSpace.toTopologicalSpace
  refine @separableSpace_of_surj_sum A B (@SeparationQuotient (A ⊕ B) t) _ _ tQ _ _ _ _ hinl hinr ?_
  intro z; obtain ⟨a | b, rfl⟩ := @SeparationQuotient.surjective_mk (A ⊕ B) t z
  exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩]

private structure PushoutStep {W A B : Type u} [MetricSpace W] [MetricSpace A] [MetricSpace B]
    {Zp : Type w} [PseudoMetricSpace Zp] (ψ : A → W) (f : A → Zp) (g : B → Zp) : Type (u + 1) where
  space : Type u
  instMetric : MetricSpace space
  σ : W → space
  ψ' : B → space
  isom_σ : @Isometry W space _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace σ
  isom_ψ' : @Isometry B space _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace ψ'
  dist_eq : ∀ (a : A) (b : B), @dist space instMetric.toDist (σ (ψ a)) (ψ' b) = dist (f a) (g b)
  surj_sep : SeparableSpace W → SeparableSpace A → SeparableSpace B →
    @SeparableSpace space instMetric.toUniformSpace.toTopologicalSpace

attribute [local instance] PushoutStep.instMetric

private def mkPushoutStep {W A B : Type u} [MetricSpace W] [MetricSpace A] [MetricSpace B]
    {Zp : Type w} [PseudoMetricSpace Zp] (ψ : A → W) (f : A → Zp) (g : B → Zp)
    (hψ : Isometry ψ) (hf : Isometry f) (hg : Isometry g) : PushoutStep ψ f g := by
  classical
  let pm : PseudoMetricSpace (A ⊕ B) := PseudoMetricSpace.induced (Sum.elim f g) inferInstance
  let Y : Type u := @SeparationQuotient (A ⊕ B) pm.toUniformSpace.toTopologicalSpace
  let instY : MetricSpace Y := @SeparationQuotient.instMetricSpace (A ⊕ B) pm
  let _ : MetricSpace Y := instY
  let qAB := @SeparationQuotient.mk (A ⊕ B) pm.toUniformSpace.toTopologicalSpace
  let α : A → Y := fun a ↦ qAB (.inl a); let β : B → Y := fun b ↦ qAB (.inr b)
  have hα : Isometry α := Isometry.of_dist_eq fun a₁ a₂ ↦ hf.dist_eq a₁ a₂
  have hβ : Isometry β := Isometry.of_dist_eq fun b₁ b₂ ↦ hg.dist_eq b₁ b₂
  have hYsep : SeparableSpace A → SeparableSpace B → SeparableSpace Y := fun _ _ ↦
    separableSpace_separationQuotient_sum pm hα.continuous hβ.continuous
  by_cases hA : Nonempty A
  · refine ⟨GlueSpace hψ hα, inferInstance, toGlueL hψ hα, toGlueR hψ hα ∘ β,
      toGlueL_isometry hψ hα, (toGlueR_isometry hψ hα).comp hβ, fun a b ↦ ?_,
      fun _ hAs hBs ↦ have := hYsep hAs hBs
        separableSpace_separationQuotient_sum (gluePremetric hψ hα)
          (toGlueL_isometry hψ hα).continuous (toGlueR_isometry hψ hα).continuous⟩
    have hcomm : toGlueL hψ hα (ψ a) = toGlueR hψ hα (α a) := congr_fun (toGlue_commute hψ hα) a
    rw [hcomm, Function.comp_apply, (toGlueR_isometry hψ hα).dist_eq]; rfl
  · have : IsEmpty A := not_nonempty_iff.1 hA
    let _ : MetricSpace (W ⊕ Y) := metricSpaceSum
    exact ⟨W ⊕ Y, metricSpaceSum, Sum.inl, Sum.inr ∘ β, isometry_inl, isometry_inr.comp hβ,
      fun a ↦ isEmptyElim a, fun _ hAs hBs ↦ have := hYsep hAs hBs
        separableSpace_of_surj_sum isometry_inl.continuous isometry_inr.continuous fun z ↦
          z.rec (fun w ↦ Or.inl ⟨w, rfl⟩) (fun y ↦ Or.inr ⟨y, rfl⟩)⟩

private structure SeqStage (X : ℕ → Type u) [∀ i, MetricSpace (X i)] (n : ℕ) : Type (u + 1) where
  W : Type u
  instMetric : MetricSpace W
  ψ : X n → W
  isom_ψ : @Isometry (X n) W _ instMetric.toPseudoMetricSpace.toPseudoEMetricSpace ψ
  sep_of_sep : (∀ i, SeparableSpace (X i)) →
    @SeparableSpace W instMetric.toUniformSpace.toTopologicalSpace

attribute [local instance] SeqStage.instMetric

private structure SeqStep {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {Z_pair : ℕ → Type w} [∀ i, PseudoMetricSpace (Z_pair i)]
    (f : ∀ i, X i → Z_pair i) (g : ∀ i, X (i + 1) → Z_pair i)
    (n : ℕ) (st : SeqStage X n) : Type (u + 1) where
  next : SeqStage X (n + 1)
  σ : st.W → next.W
  isom_σ : Isometry σ
  dist_eq : ∀ (u : X n) (v : X (n + 1)), dist (σ (st.ψ u)) (next.ψ v) = dist (f n u) (g n v)

private def mkSeqStep {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {Z_pair : ℕ → Type w} [∀ i, PseudoMetricSpace (Z_pair i)]
    (f : ∀ i, X i → Z_pair i) (g : ∀ i, X (i + 1) → Z_pair i)
    (hf : ∀ i, Isometry (f i)) (hg : ∀ i, Isometry (g i))
    (n : ℕ) (st : SeqStage X n) : SeqStep f g n st :=
  let s := mkPushoutStep st.ψ (f n) (g n) st.isom_ψ (hf n) (hg n)
  ⟨⟨s.space, s.instMetric, s.ψ', s.isom_ψ',
      fun hs ↦ s.surj_sep (st.sep_of_sep hs) (hs n) (hs (n + 1))⟩,
    s.σ, s.isom_σ, s.dist_eq⟩

/-- Admissible metric gluing of a countable sequence of metric spaces `(X i)` along consecutive
isometric couplings `X i → Z_pair i ← X (i + 1)`, preserving separability and zero-distance
basepoint chains. -/
theorem exists_metricSpace_glue_seq_consecutive {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {Z_pair : ℕ → Type w} [∀ i, PseudoMetricSpace (Z_pair i)]
    (f : ∀ i, X i → Z_pair i) (g : ∀ i, X (i + 1) → Z_pair i)
    (hf : ∀ i, Isometry (f i)) (hg : ∀ i, Isometry (g i)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (φ : ∀ i, X i → Z),
      (∀ i, Isometry (φ i)) ∧
      (∀ i (u : X i) (v : X (i + 1)), dist (φ i u) (φ (i + 1) v) = dist (f i u) (g i v)) ∧
      (∀ {i j : ℕ}, i ≤ j → ∀ w : ∀ k, X k,
        dist (φ i (w i)) (φ j (w j)) ≤ ∑ k ∈ Finset.Ico i j, dist (f k (w k)) (g k (w (k + 1)))) ∧
      ((∀ i, SeparableSpace (X i)) → SeparableSpace Z) ∧
      (∀ x : ∀ i, X i, (∀ i, dist (f i (x i)) (g i (x (i + 1))) = 0) →
        ∀ i, φ i (x i) = φ 0 (x 0)) := by
  let stages : ∀ n : ℕ, SeqStage X n := fun n ↦
    Nat.recOn n ⟨X 0, inferInstance, id, isometry_id, fun hs ↦ hs 0⟩ fun k st ↦
      (mkSeqStep f g hf hg k st).next
  let Wfam : ℕ → Type u := fun n ↦ (stages n).W
  let instW : ∀ n, MetricSpace (Wfam n) := fun n ↦ (stages n).instMetric
  let σ : ∀ n, Wfam n → Wfam (n + 1) := fun n ↦ (mkSeqStep f g hf hg n (stages n)).σ
  have hσ : ∀ n, @Isometry (Wfam n) (Wfam (n + 1))
      (instW n).toPseudoMetricSpace.toPseudoEMetricSpace
      (instW (n + 1)).toPseudoMetricSpace.toPseudoEMetricSpace (σ n) :=
    fun n ↦ (mkSeqStep f g hf hg n (stages n)).isom_σ
  let Z : Type u := @InductiveLimit Wfam instW σ hσ
  let ι : ∀ n, Wfam n → Z := @toInductiveLimit Wfam instW σ hσ
  have hι : ∀ n, @Isometry (Wfam n) Z
      (instW n).toPseudoMetricSpace.toPseudoEMetricSpace _ (ι n) :=
    @toInductiveLimit_isometry Wfam instW σ hσ
  let φ : ∀ n, X n → Z := fun n x ↦ ι n ((stages n).ψ x)
  have hφ : ∀ n, Isometry (φ n) := fun n ↦
    @Isometry.comp (X n) (Wfam n) Z _ (instW n).toPseudoMetricSpace.toPseudoEMetricSpace _
      (ι n) ((stages n).ψ) (hι n) (stages n).isom_ψ
  have hconsec : ∀ i (u : X i) (v : X (i + 1)),
      dist (φ i u) (φ (i + 1) v) = dist (f i u) (g i v) := fun i u v ↦ by
    have hcomm := congr_fun (@toInductiveLimit_commute Wfam instW σ hσ i) ((stages i).ψ u)
    dsimp only [Function.comp_apply] at hcomm
    change dist (@toInductiveLimit Wfam instW σ hσ i ((stages i).ψ u))
      (@toInductiveLimit Wfam instW σ hσ i.succ ((stages (i + 1)).ψ v)) = _
    rw [← hcomm, (hι (i + 1)).dist_eq]; exact (mkSeqStep f g hf hg i (stages i)).dist_eq u v
  refine ⟨Z, inferInstance, φ, hφ, hconsec, fun {i j} hij w ↦ ?_, fun hs ↦
    let hsW : ∀ n, @SeparableSpace (Wfam n) (instW n).toUniformSpace.toTopologicalSpace :=
      fun n ↦ (stages n).sep_of_sep hs
    @separableSpaceInductiveLimit_of_separableSpace Wfam instW hsW σ hσ,
    fun x hx0 i ↦ Nat.recOn i rfl fun k ih ↦
      (eq_of_dist_eq_zero (by rw [dist_comm, hconsec, hx0 k])).trans ih⟩
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    rw [Finset.sum_Ico_succ_top him, ← hconsec m (w m) (w (m + 1))]
    exact (dist_triangle _ _ _).trans (add_le_add ih le_rfl)

/-- Admissible metric gluing of `(X i)` with couplings `(Z_ij, ζ_ij)` for all `i ≤ j` under chain
compatibility on `i + 1 < j`. -/
theorem exists_metricSpace_glue_seq {X : ℕ → Type u} [∀ i, MetricSpace (X i)]
    {Z_ij : ∀ i j, i ≤ j → Type w} [∀ i j h, PseudoMetricSpace (Z_ij i j h)]
    (f : ∀ i j (h : i ≤ j), X i → Z_ij i j h) (g : ∀ i j (h : i ≤ j), X j → Z_ij i j h)
    (hf : ∀ i j h, Isometry (f i j h)) (hg : ∀ i j h, Isometry (g i j h))
    (hdiag : ∀ i (u v : X i), dist (f i i le_rfl u) (g i i le_rfl v) = dist u v)
    (hcompat : ∀ i j (hij : i ≤ j), i + 1 < j → ∀ (u : X i) (v : X j), ∀ δ > 0,
      ∃ w : ∀ k, X k, w i = u ∧ w j = v ∧
        ∑ k ∈ Finset.Ico i j,
          dist (f k (k + 1) (Nat.le_succ k) (w k)) (g k (k + 1) (Nat.le_succ k) (w (k + 1))) ≤
            dist (f i j hij u) (g i j hij v) + δ) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (φ : ∀ i, X i → Z),
      (∀ i, Isometry (φ i)) ∧
      (∀ i j (hij : i ≤ j) (u : X i) (v : X j),
        dist (φ i u) (φ j v) ≤ dist (f i j hij u) (g i j hij v)) ∧
      (∀ i (u : X i) (v : X (i + 1)),
        dist (φ i u) (φ (i + 1) v) =
          dist (f i (i + 1) (Nat.le_succ i) u) (g i (i + 1) (Nat.le_succ i) v)) ∧
      ((∀ i, SeparableSpace (X i)) → SeparableSpace Z) := by
  obtain ⟨Z, instZ, φ, hφ, hconsec, hchain, hsep, -⟩ := exists_metricSpace_glue_seq_consecutive
    (fun i ↦ f i (i + 1) (Nat.le_succ i)) (fun i ↦ g i (i + 1) (Nat.le_succ i))
    (fun i ↦ hf i (i + 1) (Nat.le_succ i)) (fun i ↦ hg i (i + 1) (Nat.le_succ i))
  let _ : MetricSpace Z := instZ
  refine ⟨Z, instZ, φ, hφ, fun i j hij u v ↦ ?_, hconsec, hsep⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [(hφ i).dist_eq, hdiag i u v]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hgt
    · subst hsucc; exact (hconsec i u v).le
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨w, hwi, hwj, hwsum⟩ := hcompat i j hij hgt u v δ hδ
      calc dist (φ i u) (φ j v) = dist (φ i (w i)) (φ j (w j)) := by rw [hwi, hwj]
        _ ≤ _ := hchain hij w
        _ ≤ dist (f i j hij u) (g i j hij v) + δ := hwsum

/-- Three-space metric gluing along `X₁ → Z₁₂ ← X₂` and `X₂ → Z₂₃ ← X₃`. -/
theorem exists_metricSpace_glue_three {X₁ : Type u} {X₂ : Type v} {X₃ : Type w}
    [MetricSpace X₁] [MetricSpace X₂] [MetricSpace X₃]
    {Z₁₂ Z₂₃ : Type*} [PseudoMetricSpace Z₁₂] [PseudoMetricSpace Z₂₃]
    (f₁ : X₁ → Z₁₂) (g₁ : X₂ → Z₁₂) (f₂ : X₂ → Z₂₃) (g₂ : X₃ → Z₂₃)
    (hf₁ : Isometry f₁) (hg₁ : Isometry g₁) (hf₂ : Isometry f₂) (hg₂ : Isometry g₂) :
    ∃ (Z : Type (max u (max v w))) (_ : MetricSpace Z)
      (ψ₁ : X₁ → Z) (ψ₂ : X₂ → Z) (ψ₃ : X₃ → Z),
      Isometry ψ₁ ∧ Isometry ψ₂ ∧ Isometry ψ₃ ∧
      (∀ u v, dist (ψ₁ u) (ψ₂ v) = dist (f₁ u) (g₁ v)) ∧
      (∀ v w, dist (ψ₂ v) (ψ₃ w) = dist (f₂ v) (g₂ w)) := by
  let s₁ := mkPushoutStep (id : ULift.{max v w} X₁ → ULift.{max v w} X₁)
    (f₁ ∘ ULift.down : ULift.{max v w} X₁ → Z₁₂) (g₁ ∘ ULift.down : ULift.{max u w} X₂ → Z₁₂)
    isometry_id (hf₁.comp (Isometry.of_dist_eq fun _ _ ↦ rfl))
    (hg₁.comp (Isometry.of_dist_eq fun _ _ ↦ rfl))
  let s₂ := mkPushoutStep s₁.ψ'
    (f₂ ∘ ULift.down : ULift.{max u w} X₂ → Z₂₃) (g₂ ∘ ULift.down : ULift.{max u v} X₃ → Z₂₃)
    s₁.isom_ψ' (hf₂.comp (Isometry.of_dist_eq fun _ _ ↦ rfl))
    (hg₂.comp (Isometry.of_dist_eq fun _ _ ↦ rfl))
  refine ⟨s₂.space, s₂.instMetric,
    fun u ↦ s₂.σ (s₁.σ (ULift.up u)), fun v ↦ s₂.σ (s₁.ψ' (ULift.up v)),
    fun w ↦ s₂.ψ' (ULift.up w),
    s₂.isom_σ.comp (s₁.isom_σ.comp (Isometry.of_dist_eq fun _ _ ↦ rfl)),
    s₂.isom_σ.comp (s₁.isom_ψ'.comp (Isometry.of_dist_eq fun _ _ ↦ rfl)),
    s₂.isom_ψ'.comp (Isometry.of_dist_eq fun _ _ ↦ rfl),
    fun u v ↦ by dsimp only; rw [s₂.isom_σ.dist_eq]; exact s₁.dist_eq (ULift.up u) (ULift.up v),
    fun v w ↦ s₂.dist_eq (ULift.up v) (ULift.up w)⟩

/-- Monodromy counterexample showing that non-consecutive couplings `(Z_ij, ζ_ij)` in sequence
gluing cannot be chosen independently without chain compatibility. -/
theorem not_exists_metricSpace_glue_monodromy :
    let S : Set ℝ := ({0, 5, 10} : Set ℝ)
    let g₀₂ : S → ℝ := fun w ↦ 10 - w.val
    Isometry (Subtype.val : S → ℝ) ∧ Isometry g₀₂ ∧
      ¬ ∃ (Z : Type) (_ : MetricSpace Z) (φ₀ φ₁ φ₂ : S → Z),
        Isometry φ₀ ∧ Isometry φ₁ ∧ Isometry φ₂ ∧
        (∀ u v : S, dist (φ₀ u) (φ₁ v) ≤ dist u.val v.val) ∧
        (∀ u v : S, dist (φ₁ u) (φ₂ v) ≤ dist u.val v.val) ∧
        (∀ u v : S, dist (φ₀ u) (φ₂ v) ≤ dist u.val (g₀₂ v)) := by
  intro S g₀₂
  refine ⟨isometry_subtypeVal, Isometry.of_dist_eq fun u v ↦ by
    simp only [g₀₂, Real.dist_eq]
    rw [show (10 - u.val) - (10 - v.val) = -(u.val - v.val) by ring, abs_neg]; rfl, ?_⟩
  rintro ⟨Z, _, φ₀, φ₁, φ₂, hφ₀, -, -, h01, h12, h02⟩
  let p0 : S := ⟨0, by simp [S]⟩; let p10 : S := ⟨10, by simp [S]⟩
  have hd01 : dist (φ₀ p0) (φ₁ p0) ≤ 0 := by simpa [p0] using h01 p0 p0
  have hd12 : dist (φ₁ p0) (φ₂ p0) ≤ 0 := by simpa [p0] using h12 p0 p0
  have hd02 : dist (φ₀ p10) (φ₂ p0) ≤ 0 := by
    simpa [show dist p10.val (g₀₂ p0) = 0 by norm_num [g₀₂, p0, p10, Real.dist_eq]] using h02 p10 p0
  have h10 : dist (φ₀ p0) (φ₀ p10) = 10 := by
    rw [hφ₀.dist_eq]; norm_num [p0, p10, Subtype.dist_eq, Real.dist_eq]
  have htri := dist_triangle4 (φ₀ p0) (φ₁ p0) (φ₂ p0) (φ₀ p10)
  rw [dist_comm (φ₂ p0) (φ₀ p10)] at htri; linarith

end SequenceGluing

section BasepointGluing

section Pseudo

variable {X : Type u} {Y : Type v} {Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [PseudoMetricSpace Z]

/-- Shifted disjoint-union distance for `X, Y` embedded in `(Z, ζ)` with basepoints `x : X` and
`y : Y`, setting cross-distances to `dist (iX u) (iY v) + dist (iX x) (iY y)`. -/
def basepointShiftDist (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) : X ⊕ Y → X ⊕ Y → ℝ
  | .inl u, .inl u' => dist u u' | .inr v, .inr v' => dist v v'
  | .inl u, .inr v => dist (iX u) (iY v) + dist (iX x) (iY y)
  | .inr v, .inl u => dist (iY v) (iX u) + dist (iX x) (iY y)

/-- Unfolding lemma for `Metric.basepointShiftDist`. -/
theorem basepointShiftDist_def (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) :
    basepointShiftDist iX iY x y = fun a b ↦ match a, b with
      | .inl u, .inl u' => dist u u' | .inr v, .inr v' => dist v v'
      | .inl u, .inr v => dist (iX u) (iY v) + dist (iX x) (iY y)
      | .inr v, .inl u => dist (iY v) (iX u) + dist (iX x) (iY y) := rfl

@[simp, grind =]
theorem basepointShiftDist_inl_inl (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) (u u' : X) :
    basepointShiftDist iX iY x y (.inl u) (.inl u') = dist u u' := rfl

@[simp, grind =]
theorem basepointShiftDist_inr_inr (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) (v v' : Y) :
    basepointShiftDist iX iY x y (.inr v) (.inr v') = dist v v' := rfl

@[simp, grind =]
theorem basepointShiftDist_inl_inr (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) (u : X) (v : Y) :
    basepointShiftDist iX iY x y (.inl u) (.inr v) = dist (iX u) (iY v) + dist (iX x) (iY y) := rfl

@[simp, grind =]
theorem basepointShiftDist_inr_inl (iX : X → Z) (iY : Y → Z) (x : X) (y : Y) (v : Y) (u : X) :
    basepointShiftDist iX iY x y (.inr v) (.inl u) = dist (iY v) (iX u) + dist (iX x) (iY y) := rfl

/-- `Metric.basepointShiftDist` defines a pseudometric on `X ⊕ Y` extending `X` and `Y`. -/
@[instance_reducible]
def basepointShiftPseudometric {iX : X → Z} {iY : Y → Z} (hiX : Isometry iX) (hiY : Isometry iY)
    (x : X) (y : Y) : PseudoMetricSpace (X ⊕ Y) where
  dist := basepointShiftDist iX iY x y
  dist_self | .inl u => dist_self u | .inr v => dist_self v
  dist_comm
    | .inl u, .inl u' => dist_comm u u' | .inr v, .inr v' => dist_comm v v'
    | .inl _, .inr _ | .inr _, .inl _ => by simp [basepointShiftDist, dist_comm]
  dist_triangle
    | .inl u₁, .inl u₂, .inl u₃ => dist_triangle u₁ u₂ u₃
    | .inr v₁, .inr v₂, .inr v₃ => dist_triangle v₁ v₂ v₃
    | .inl u₁, .inr v, .inl u₂ => by
        simp only [basepointShiftDist]
        linarith [hiX.dist_eq u₁ u₂, dist_triangle (iX u₁) (iY v) (iX u₂),
          @dist_nonneg Z _ (iX x) (iY y)]
    | .inr v₁, .inl u, .inr v₂ => by
        simp only [basepointShiftDist]
        linarith [hiY.dist_eq v₁ v₂, dist_triangle (iY v₁) (iX u) (iY v₂),
          @dist_nonneg Z _ (iX x) (iY y)]
    | .inl u₁, .inl u₂, .inr v => by
        simp only [basepointShiftDist]
        linarith [hiX.dist_eq u₁ u₂, dist_triangle (iX u₁) (iX u₂) (iY v)]
    | .inl u, .inr v₁, .inr v₂ => by
        simp only [basepointShiftDist]
        linarith [hiY.dist_eq v₁ v₂, dist_triangle (iX u) (iY v₁) (iY v₂)]
    | .inr v, .inl u₁, .inl u₂ => by
        simp only [basepointShiftDist]
        linarith [hiX.dist_eq u₁ u₂, dist_triangle (iY v) (iX u₁) (iX u₂)]
    | .inr v₁, .inr v₂, .inl u => by
        simp only [basepointShiftDist]
        linarith [hiY.dist_eq v₁ v₂, dist_triangle (iY v₁) (iY v₂) (iX u)]

/-- Basepoint-dominance inequalities for `Metric.basepointShiftDist`. -/
theorem basepointShiftDist_le_cross {iX : X → Z} {iY : Y → Z} (hiX : Isometry iX)
    (hiY : Isometry iY) (x : X) (y : Y) :
    (∀ u : X, basepointShiftDist iX iY x y (.inl u) (.inl x) ≤
      basepointShiftDist iX iY x y (.inl u) (.inr y)) ∧
    (∀ v : Y, basepointShiftDist iX iY x y (.inr v) (.inr y) ≤
      basepointShiftDist iX iY x y (.inr v) (.inl x)) :=
  ⟨fun u ↦ by
    simp only [basepointShiftDist]
    linarith [hiX.dist_eq u x, dist_comm (iX x) (iY y), dist_triangle (iX u) (iY y) (iX x)],
  fun v ↦ by
    simp only [basepointShiftDist]; linarith [hiY.dist_eq v y, dist_triangle (iY v) (iX x) (iY y)]⟩

end Pseudo

/-- When `iX x ≠ iY y` in a metric space `Z`, `Metric.basepointShiftDist` equips `X ⊕ Y` with a
`MetricSpace` structure inducing the disjoint-union uniformity. -/
@[instance_reducible]
def basepointShiftMetric {X : Type u} {Y : Type v} {Z : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] {iX : X → Z} {iY : Y → Z} (hiX : Isometry iX) (hiY : Isometry iY)
    {x : X} {y : Y} (hne : iX x ≠ iY y) : MetricSpace (X ⊕ Y) := by
  let pm := basepointShiftPseudometric hiX hiY x y
  have hpos : 0 < dist (iX x) (iY y) := dist_pos.2 hne
  refine
    { dist := basepointShiftDist iX iY x y
      dist_self := pm.dist_self
      dist_comm := pm.dist_comm
      dist_triangle := pm.dist_triangle
      toUniformSpace := Sum.instUniformSpace
      uniformity_dist := uniformity_dist_of_mem_uniformity _ _ fun s ↦ by
        simp only [Sum.uniformity, Filter.mem_sup, Filter.mem_map, mem_uniformity_dist,
          mem_preimage]
        refine ⟨?_, fun ⟨δ, hδ0, H⟩ ↦ ⟨⟨δ, hδ0, fun _ _ h ↦ H h⟩, ⟨δ, hδ0, fun _ _ h ↦ H h⟩⟩⟩
        rintro ⟨⟨δX, hδX, hX⟩, ⟨δY, hδY, hY⟩⟩
        refine ⟨min (min δX δY) (dist (iX x) (iY y)), lt_min (lt_min hδX hδY) hpos, ?_⟩
        rintro (u₁ | v₁) (u₂ | v₂) h <;> simp only [lt_min_iff, basepointShiftDist] at h
        · exact hX h.1.1
        · linarith [@dist_nonneg Z _ (iX u₁) (iY v₂), h.2]
        · linarith [@dist_nonneg Z _ (iY v₁) (iX u₂), h.2]
        · exact hY h.1.2
      eq_of_dist_eq_zero := by
        rintro (u₁ | v₁) (u₂ | v₂) h
        · exact congr_arg Sum.inl (eq_of_dist_eq_zero h)
        · change dist (iX u₁) (iY v₂) + dist (iX x) (iY y) = 0 at h
          exfalso; linarith [@dist_nonneg Z _ (iX u₁) (iY v₂)]
        · change dist (iY v₁) (iX u₂) + dist (iX x) (iY y) = 0 at h
          exfalso; linarith [@dist_nonneg Z _ (iY v₁) (iX u₂)]
        · exact congr_arg Sum.inr (eq_of_dist_eq_zero h) }

/-- Quotient pseudodistance on `X ⊕ Y` identifying `.inl x` with `.inr y` under `m`. -/
def basepointQuotDist {X : Type u} {Y : Type v} (m : PseudoMetricSpace (X ⊕ Y)) (x : X) (y : Y)
    (a b : X ⊕ Y) : ℝ :=
  min (@dist (X ⊕ Y) m.toDist a b)
    (min (@dist (X ⊕ Y) m.toDist a (.inl x) + @dist (X ⊕ Y) m.toDist (.inr y) b)
      (@dist (X ⊕ Y) m.toDist a (.inr y) + @dist (X ⊕ Y) m.toDist (.inl x) b))

/-- Unfolding lemma for `Metric.basepointQuotDist`. -/
theorem basepointQuotDist_def {X : Type u} {Y : Type v} (m : PseudoMetricSpace (X ⊕ Y)) (x : X)
    (y : Y) (a b : X ⊕ Y) :
    basepointQuotDist m x y a b =
      min (@dist (X ⊕ Y) m.toDist a b)
        (min (@dist (X ⊕ Y) m.toDist a (.inl x) + @dist (X ⊕ Y) m.toDist (.inr y) b)
          (@dist (X ⊕ Y) m.toDist a (.inr y) + @dist (X ⊕ Y) m.toDist (.inl x) b)) := rfl

/-- `Metric.basepointQuotDist` defines a pseudometric on `X ⊕ Y` bounded above by `m` and
identifying `.inl x` with `.inr y`. -/
@[instance_reducible]
def basepointQuotPseudometric {X : Type u} {Y : Type v} (m : PseudoMetricSpace (X ⊕ Y)) (x : X)
    (y : Y) : PseudoMetricSpace (X ⊕ Y) := by
  let d := @dist (X ⊕ Y) m.toDist
  have hself : ∀ a : X ⊕ Y, d a a = 0 := @dist_self (X ⊕ Y) m
  have hcomm : ∀ a b : X ⊕ Y, d a b = d b a := @dist_comm (X ⊕ Y) m
  have hnn : ∀ a b : X ⊕ Y, 0 ≤ d a b := fun a b ↦ @dist_nonneg (X ⊕ Y) m a b
  have htri : ∀ a b c : X ⊕ Y, d a c ≤ d a b + d b c := @dist_triangle (X ⊕ Y) m
  refine
    { dist := basepointQuotDist m x y
      dist_self := fun a ↦ by
        change min (d a a) (min (d a (.inl x) + d (.inr y) a) (d a (.inr y) + d (.inl x) a)) = 0
        rw [hself a]
        exact min_eq_left (le_min (add_nonneg (hnn _ _) (hnn _ _)) (add_nonneg (hnn _ _) (hnn _ _)))
      dist_comm := fun a b ↦ by
        change min (d a b) (min (d a (.inl x) + d (.inr y) b) (d a (.inr y) + d (.inl x) b)) =
          min (d b a) (min (d b (.inl x) + d (.inr y) a) (d b (.inr y) + d (.inl x) a))
        rw [hcomm a b, hcomm a (.inl x), hcomm (.inr y) b, hcomm a (.inr y), hcomm (.inl x) b]
        ac_rfl
      dist_triangle := fun a b c ↦ by
        change min (d a c) (min (d a (.inl x) + d (.inr y) c) (d a (.inr y) + d (.inl x) c)) ≤
          min (d a b) (min (d a (.inl x) + d (.inr y) b) (d a (.inr y) + d (.inl x) b)) +
            min (d b c) (min (d b (.inl x) + d (.inr y) c) (d b (.inr y) + d (.inl x) c))
        rcases min_cases (d a b) (min (d a (.inl x) + d (.inr y) b) (d a (.inr y) + d (.inl x) b))
          with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases min_cases (d b c) (min (d b (.inl x) + d (.inr y) c) (d b (.inr y) + d (.inl x) c))
          with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2]
        · exact (min_le_left _ _).trans (htri a b c)
        · rcases min_cases (d b (.inl x) + d (.inr y) c) (d b (.inr y) + d (.inl x) c)
            with ⟨h2', -⟩ | ⟨h2', -⟩ <;> rw [h2']
          · exact (min_le_of_right_le (min_le_left _ _)).trans (by linarith [htri a b (.inl x)])
          · exact (min_le_of_right_le (min_le_right _ _)).trans (by linarith [htri a b (.inr y)])
        · rcases min_cases (d a (.inl x) + d (.inr y) b) (d a (.inr y) + d (.inl x) b)
            with ⟨h1', -⟩ | ⟨h1', -⟩ <;> rw [h1']
          · exact (min_le_of_right_le (min_le_left _ _)).trans (by linarith [htri (.inr y) b c])
          · exact (min_le_of_right_le (min_le_right _ _)).trans (by linarith [htri (.inl x) b c])
        · rcases min_cases (d a (.inl x) + d (.inr y) b) (d a (.inr y) + d (.inl x) b)
            with ⟨h1', -⟩ | ⟨h1', -⟩ <;>
          rcases min_cases (d b (.inl x) + d (.inr y) c) (d b (.inr y) + d (.inl x) c)
            with ⟨h2', -⟩ | ⟨h2', -⟩ <;> rw [h1', h2']
          · exact (min_le_of_right_le (min_le_left _ _)).trans
              (by linarith [hnn (.inr y) b, hnn b (.inl x)])
          · exact (min_le_left _ _).trans
              (by linarith [htri a (.inl x) c, hnn (.inr y) b, hnn b (.inr y)])
          · exact (min_le_left _ _).trans
              (by linarith [htri a (.inr y) c, hnn (.inl x) b, hnn b (.inl x)])
          · exact (min_le_of_right_le (min_le_right _ _)).trans
              (by linarith [hnn (.inl x) b, hnn b (.inr y)]) }

/-- Universal property of `Metric.basepointQuotPseudometric`: it is the largest pseudometric on
`X ⊕ Y` bounded above by `m` that vanishes between `.inl x` and `.inr y`. -/
theorem basepointQuotDist_universal {X : Type u} {Y : Type v} (m : PseudoMetricSpace (X ⊕ Y))
    (x : X) (y : Y) :
    basepointQuotDist m x y (.inl x) (.inr y) = 0 ∧
    (∀ a b, basepointQuotDist m x y a b ≤ @dist (X ⊕ Y) m.toDist a b) ∧
    (∀ m' : PseudoMetricSpace (X ⊕ Y),
      (∀ a b, @dist (X ⊕ Y) m'.toDist a b ≤ @dist (X ⊕ Y) m.toDist a b) →
      @dist (X ⊕ Y) m'.toDist (.inl x) (.inr y) = 0 →
      ∀ a b, @dist (X ⊕ Y) m'.toDist a b ≤ basepointQuotDist m x y a b) := by
  refine ⟨le_antisymm ?_ (@dist_nonneg (X ⊕ Y) (basepointQuotPseudometric m x y) (.inl x) (.inr y)),
    fun _ _ ↦ min_le_left _ _, fun m' hle hxy a b ↦ le_min (hle a b) (le_min ?_ ?_)⟩
  · have h0 : @dist (X ⊕ Y) m.toDist (.inl x) (.inl x) +
        @dist (X ⊕ Y) m.toDist (.inr y) (.inr y) = 0 := by
      rw [@dist_self (X ⊕ Y) m (.inl x), @dist_self (X ⊕ Y) m (.inr y), add_zero]
    exact (min_le_of_right_le (min_le_left _ _)).trans h0.le
  · linarith [@dist_triangle4 (X ⊕ Y) m' a (.inl x) (.inr y) b, hle a (.inl x), hle (.inr y) b]
  · have hyx : @dist (X ⊕ Y) m'.toDist (.inr y) (.inl x) = 0 := by
      rw [@dist_comm (X ⊕ Y) m' (.inr y) (.inl x), hxy]
    linarith [@dist_triangle4 (X ⊕ Y) m' a (.inr y) (.inl x) b, hle a (.inr y), hle (.inl x) b]

/-- Under basepoint dominance on `X`, `Metric.basepointQuotDist` preserves distances on `.inl`. -/
theorem basepointQuotDist_inl_eq {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    (m : PseudoMetricSpace (X ⊕ Y)) (x : X) (y : Y)
    (hinl : @Isometry X (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inl)
    (hdomX : ∀ u : X, @dist (X ⊕ Y) m.toDist (.inl u) (.inl x) ≤
      @dist (X ⊕ Y) m.toDist (.inl u) (.inr y))
    (u₁ u₂ : X) : basepointQuotDist m x y (.inl u₁) (.inl u₂) = dist u₁ u₂ := by
  have hm12 := @Isometry.dist_eq X (X ⊕ Y) _ m Sum.inl hinl u₁ u₂
  have hm1x := @Isometry.dist_eq X (X ⊕ Y) _ m Sum.inl hinl u₁ x
  have hmx2 := @Isometry.dist_eq X (X ⊕ Y) _ m Sum.inl hinl x u₂
  have hd2 := hdomX u₂
  rw [@dist_comm (X ⊕ Y) m (.inl u₂) (.inl x), @dist_comm (X ⊕ Y) m (.inl u₂) (.inr y)] at hd2
  simp only [basepointQuotDist, hm12]
  exact min_eq_left
    (le_min (by linarith [dist_triangle u₁ x u₂]) (by linarith [hdomX u₁, dist_triangle u₁ x u₂]))

/-- Under basepoint dominance on `Y`, `Metric.basepointQuotDist` preserves distances on `.inr`. -/
theorem basepointQuotDist_inr_eq {X : Type u} {Y : Type v} [PseudoMetricSpace Y]
    (m : PseudoMetricSpace (X ⊕ Y)) (x : X) (y : Y)
    (hinr : @Isometry Y (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inr)
    (hdomY : ∀ v : Y, @dist (X ⊕ Y) m.toDist (.inr v) (.inr y) ≤
      @dist (X ⊕ Y) m.toDist (.inr v) (.inl x))
    (v₁ v₂ : Y) : basepointQuotDist m x y (.inr v₁) (.inr v₂) = dist v₁ v₂ := by
  have hm12 := @Isometry.dist_eq Y (X ⊕ Y) _ m Sum.inr hinr v₁ v₂
  have hm1y := @Isometry.dist_eq Y (X ⊕ Y) _ m Sum.inr hinr v₁ y
  have hmy2 := @Isometry.dist_eq Y (X ⊕ Y) _ m Sum.inr hinr y v₂
  have hd2 := hdomY v₂
  rw [@dist_comm (X ⊕ Y) m (.inr v₂) (.inr y), @dist_comm (X ⊕ Y) m (.inr v₂) (.inl x)] at hd2
  simp only [basepointQuotDist, hm12]
  exact min_eq_left
    (le_min (by linarith [hdomY v₁, dist_triangle v₁ y v₂]) (by linarith [dist_triangle v₁ y v₂]))

/-- Separation quotient of `Metric.basepointQuotPseudometric m x y` under basepoint dominance. -/
theorem exists_metricSpace_quot_same_basepoint {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] (m : PseudoMetricSpace (X ⊕ Y)) (x : X) (y : Y)
    (hinl : @Isometry X (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inl)
    (hinr : @Isometry Y (X ⊕ Y) _ m.toPseudoEMetricSpace Sum.inr)
    (hdomX : ∀ u : X, @dist (X ⊕ Y) m.toDist (.inl u) (.inl x) ≤
      @dist (X ⊕ Y) m.toDist (.inl u) (.inr y))
    (hdomY : ∀ v : Y, @dist (X ⊕ Y) m.toDist (.inr v) (.inr y) ≤
      @dist (X ⊕ Y) m.toDist (.inr v) (.inl x)) :
    ∃ (Z' : Type (max u v)) (_ : MetricSpace Z') (ιX : X → Z') (ιY : Y → Z'),
      Isometry ιX ∧ Isometry ιY ∧ ιX x = ιY y ∧
      (∀ (u : X) (v : Y), dist (ιX u) (ιY v) ≤ @dist (X ⊕ Y) m.toDist (.inl u) (.inr v)) ∧
      ((SeparableSpace X ∧ SeparableSpace Y) → SeparableSpace Z') := by
  let qm := basepointQuotPseudometric m x y
  let Z' : Type (max u v) := @SeparationQuotient (X ⊕ Y) qm.toUniformSpace.toTopologicalSpace
  let instZ' : MetricSpace Z' := @SeparationQuotient.instMetricSpace (X ⊕ Y) qm
  let _ : MetricSpace Z' := instZ'
  let q := @SeparationQuotient.mk (X ⊕ Y) qm.toUniformSpace.toTopologicalSpace
  let ιX : X → Z' := fun u ↦ q (.inl u); let ιY : Y → Z' := fun v ↦ q (.inr v)
  have hisoX : Isometry ιX := Isometry.of_dist_eq (basepointQuotDist_inl_eq m x y hinl hdomX)
  have hisoY : Isometry ιY := Isometry.of_dist_eq (basepointQuotDist_inr_eq m x y hinr hdomY)
  refine ⟨Z', instZ', ιX, ιY, hisoX, hisoY,
    (@SeparationQuotient.mk_eq_mk (X ⊕ Y) qm.toUniformSpace.toTopologicalSpace (.inl x) (.inr y)).2
      ((@Metric.inseparable_iff (X ⊕ Y) qm (.inl x) (.inr y)).2
        (basepointQuotDist_universal m x y).1),
    fun u v ↦ (basepointQuotDist_universal m x y).2.1 (.inl u) (.inr v), ?_⟩
  rintro ⟨_, _⟩
  exact separableSpace_separationQuotient_sum qm hisoX.continuous hisoY.continuous

/-- Given any isometric coupling `iX : X → Z`, `iY : Y → Z` and basepoints `x : X`, `y : Y`, there
exist a metric space `Z'` and pointed isometric embeddings `ιX, ιY` with `ιX x = ιY y` and
`dist (ιX u) (ιY v) ≤ dist (iX u) (iY v) + dist (iX x) (iY y)`. -/
theorem exists_metricSpace_same_basepoint_add_dist {X : Type u} {Y : Type v} {Z : Type*}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    {iX : X → Z} {iY : Y → Z} (hiX : Isometry iX) (hiY : Isometry iY) (x : X) (y : Y) :
    ∃ (Z' : Type (max u v)) (_ : MetricSpace Z') (ιX : X → Z') (ιY : Y → Z'),
      Isometry ιX ∧ Isometry ιY ∧ ιX x = ιY y ∧
      (∀ (u : X) (v : Y), dist (ιX u) (ιY v) ≤ dist (iX u) (iY v) + dist (iX x) (iY y)) ∧
      ((SeparableSpace X ∧ SeparableSpace Y) → SeparableSpace Z') := by
  let m := basepointShiftPseudometric hiX hiY x y
  have hdom := basepointShiftDist_le_cross hiX hiY x y
  exact exists_metricSpace_quot_same_basepoint m x y
    (@Isometry.of_dist_eq X (X ⊕ Y) _ m Sum.inl fun _ _ ↦ rfl)
    (@Isometry.of_dist_eq Y (X ⊕ Y) _ m Sum.inr fun _ _ ↦ rfl) hdom.1 hdom.2

end BasepointGluing

end Metric
