module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Planks, Open-Plank Expansion, Bang's Lemma, and Tarski's Plank Theorem for Balls

Reusable Euclidean plank-covering infrastructure in general real inner product spaces:

- **Bundled planks** (`Convex.Plank`): a plank is parametrized by a nonzero cross-normal vector
  $v \in E$ (whose norm is the width $w = \|v\| > 0$ and whose direction is the unit normal
  $u = w^{-1} v$) together with a central shift $t \in \mathbb{R}$, defining the closed plank
  $\{x \in E : |\langle x, u \rangle - t| \le w / 2\}$, open plank
  $\{x \in E : |\langle x, u \rangle - t| < w / 2\}$, and central hyperplane
  $\{x \in E : \langle x, u \rangle = t\}$, with topological, convexity, measurability, width
  scaling, translation, linear isometry, and normal-negation APIs.
- **Finite plank collections and open-plank expansion**: `Convex.Plank.totalWidth`,
  `Convex.Plank.closedUnion`, `Convex.Plank.openUnion`, `Convex.Plank.ClosedCovers`,
  `Convex.Plank.OpenCovers`, and the open-plank expansion lemma
  `Convex.Plank.exists_openCovers_of_closedCovers_totalWidth_lt`.
- **Bang's point set and Bang's lemma (1951)**: `Convex.Plank.bangPoint`,
  `Convex.Plank.bangSetFamily`, `Convex.Plank.bangSet`, Bang's lemma
  (`Convex.Plank.exists_bangPoint_add_notMem_openSet`,
  `Convex.Plank.exists_mem_vadd_bangSetFamily_notMem_openSet`,
  `Convex.Plank.not_openCovers_vadd_bangSet`), diameter bounds
  (`Convex.Plank.norm_bangPoint_le_half_totalWidth`, `Convex.Plank.dist_bangPoint_le_totalWidth`,
  `Convex.Plank.diam_bangSet_le_totalWidth`), and Tarski's plank theorem for closed Euclidean balls
  (`Convex.Plank.two_mul_le_totalWidth_of_closedCovers_closedBall`).
- **Non-vacuity and separation witnesses**: explicit witnesses on `EuclideanSpace ℝ (Fin 2)` via
  `Convex.Plank.unitHorizPlank2`.

## Main declarations

- `Convex.Plank`, `Convex.Plank.width`, `Convex.Plank.unitNormal`, `Convex.Plank.ofUnitNormal`,
  `Convex.Plank.closedSet`, `Convex.Plank.openSet`, `Convex.Plank.centralHyperplane`.
- `Convex.Plank.scaleWidth`, `Convex.Plank.translate`, `Convex.Plank.mapLinearIsometryEquiv`,
  `Convex.Plank.negNormal`.
- `Convex.Plank.totalWidth`, `Convex.Plank.closedUnion`, `Convex.Plank.openUnion`,
  `Convex.Plank.ClosedCovers`, `Convex.Plank.OpenCovers`,
  `Convex.Plank.exists_openCovers_of_closedCovers_totalWidth_lt`,
  `Convex.Plank.le_totalWidth_of_closedCovers_of_forall_openCovers`.
- `Convex.Plank.bangPoint`, `Convex.Plank.bangSetFamily`, `Convex.Plank.bangSet`,
  `Convex.Plank.exists_bangPoint_add_notMem_openSet`,
  `Convex.Plank.exists_mem_vadd_bangSetFamily_notMem_openSet`,
  `Convex.Plank.not_openCovers_vadd_bangSet`,
  `Convex.Plank.norm_bangPoint_le_half_totalWidth`, `Convex.Plank.dist_bangPoint_le_totalWidth`,
  `Convex.Plank.diam_bangSet_le_totalWidth`,
  `Convex.Plank.two_mul_le_totalWidth_of_closedCovers_closedBall`.
- `Convex.Plank.unitHorizPlank2`, `Convex.Plank.zero_mem_closedSet_unitHorizPlank2`,
  `Convex.Plank.two_notMem_closedSet_unitHorizPlank2`,
  `Convex.Plank.closedCovers_singleton_unitHorizPlank2_closedBall`,
  `Convex.Plank.not_openCovers_singleton_unitHorizPlank2_closedBall`.

## References

* Oscar Ortega-Moreno, *The complex plank problem, revisited*, arXiv:2111.03961 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Bundled planks and basic geometry -/

/-- A Euclidean plank in a vector space `E`, parametrized by a nonzero cross-normal vector
`crossNormal` whose norm represents the plank width and a real `shift` recording the signed
distance from the central hyperplane to the origin along the unit normal. -/
@[ext]
structure Plank (E : Type*) [Zero E] where
  /-- Nonzero cross-normal vector $v \in E$ perpendicular to the bounding hyperplanes, whose
  Euclidean norm equals the plank width. -/
  crossNormal : E
  /-- Signed distance $t \in \mathbb{R}$ from the central hyperplane to the origin along the
  unit normal $u = v / \|v\|$. -/
  shift : ℝ
  /-- Nondegeneracy: the cross-normal vector is nonzero, so the plank has positive width. -/
  crossNormal_ne_zero : crossNormal ≠ 0

namespace Plank

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- The Euclidean width $\|v\|$ of a plank `P` with cross-normal vector $v$. -/
def width (P : Plank E) : ℝ := ‖P.crossNormal‖

lemma width_def (P : Plank E) : P.width = ‖P.crossNormal‖ := rfl

lemma width_pos (P : Plank E) : 0 < P.width := norm_pos_iff.mpr P.crossNormal_ne_zero

lemma width_ne_zero (P : Plank E) : P.width ≠ 0 := P.width_pos.ne'

lemma width_nonneg (P : Plank E) : 0 ≤ P.width := P.width_pos.le

/-- Negating both the cross-normal vector and the shift leaves the geometric plank unchanged. -/
def negNormal (P : Plank E) : Plank E where
  crossNormal := -P.crossNormal
  shift := -P.shift
  crossNormal_ne_zero := neg_ne_zero.mpr P.crossNormal_ne_zero

@[simp] lemma crossNormal_negNormal (P : Plank E) : P.negNormal.crossNormal = -P.crossNormal := rfl

@[simp] lemma shift_negNormal (P : Plank E) : P.negNormal.shift = -P.shift := rfl

@[simp] lemma width_negNormal (P : Plank E) : P.negNormal.width = P.width := by simp [width]

variable [NormedSpace ℝ E]

/-- The unit normal vector $u = \|v\|^{-1} v$ of a plank `P`. -/
noncomputable def unitNormal (P : Plank E) : E := P.width⁻¹ • P.crossNormal

lemma unitNormal_def (P : Plank E) : P.unitNormal = P.width⁻¹ • P.crossNormal := rfl

@[simp]
lemma norm_unitNormal (P : Plank E) : ‖P.unitNormal‖ = 1 := by
  rw [unitNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr P.width_nonneg)]
  exact inv_mul_cancel₀ P.width_ne_zero

lemma unitNormal_ne_zero (P : Plank E) : P.unitNormal ≠ 0 := fun h ↦ by
  have h1 := P.norm_unitNormal; rw [h, norm_zero] at h1; norm_num at h1

@[simp]
lemma width_smul_unitNormal (P : Plank E) : P.width • P.unitNormal = P.crossNormal := by
  rw [unitNormal, smul_smul, mul_inv_cancel₀ P.width_ne_zero, one_smul]

@[simp]
lemma unitNormal_negNormal (P : Plank E) : P.negNormal.unitNormal = -P.unitNormal := by
  simp [unitNormal, width_negNormal]

/-- Construct a plank from a unit normal vector `u`, positive width `w`, and signed shift `t`. -/
def ofUnitNormal (u : E) (hu : ‖u‖ = 1) (w : ℝ) (hw : 0 < w) (t : ℝ) : Plank E where
  crossNormal := w • u
  shift := t
  crossNormal_ne_zero := smul_ne_zero hw.ne' fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu

@[simp] lemma crossNormal_ofUnitNormal (u : E) (hu : ‖u‖ = 1) (w : ℝ) (hw : 0 < w) (t : ℝ) :
    (ofUnitNormal u hu w hw t).crossNormal = w • u := rfl

@[simp] lemma shift_ofUnitNormal (u : E) (hu : ‖u‖ = 1) (w : ℝ) (hw : 0 < w) (t : ℝ) :
    (ofUnitNormal u hu w hw t).shift = t := rfl

@[simp]
lemma width_ofUnitNormal (u : E) (hu : ‖u‖ = 1) (w : ℝ) (hw : 0 < w) (t : ℝ) :
    (ofUnitNormal u hu w hw t).width = w := by
  rw [width, crossNormal_ofUnitNormal, norm_smul, Real.norm_of_nonneg hw.le, hu, mul_one]

@[simp]
lemma unitNormal_ofUnitNormal (u : E) (hu : ‖u‖ = 1) (w : ℝ) (hw : 0 < w) (t : ℝ) :
    (ofUnitNormal u hu w hw t).unitNormal = u := by
  rw [unitNormal, width_ofUnitNormal, crossNormal_ofUnitNormal, smul_smul,
    inv_mul_cancel₀ hw.ne', one_smul]

/-- Scale the width of a plank `P` by a positive factor `r`, keeping the unit normal and central
hyperplane fixed. -/
def scaleWidth (P : Plank E) (r : ℝ) (hr : 0 < r) : Plank E where
  crossNormal := r • P.crossNormal
  shift := P.shift
  crossNormal_ne_zero := smul_ne_zero hr.ne' P.crossNormal_ne_zero

@[simp] lemma crossNormal_scaleWidth (P : Plank E) (r : ℝ) (hr : 0 < r) :
    (P.scaleWidth r hr).crossNormal = r • P.crossNormal := rfl

@[simp] lemma shift_scaleWidth (P : Plank E) (r : ℝ) (hr : 0 < r) :
    (P.scaleWidth r hr).shift = P.shift := rfl

@[simp]
lemma width_scaleWidth (P : Plank E) (r : ℝ) (hr : 0 < r) :
    (P.scaleWidth r hr).width = r * P.width := by
  rw [width, crossNormal_scaleWidth, norm_smul, Real.norm_of_nonneg hr.le, width]

@[simp]
lemma unitNormal_scaleWidth (P : Plank E) (r : ℝ) (hr : 0 < r) :
    (P.scaleWidth r hr).unitNormal = P.unitNormal := by
  rw [unitNormal, width_scaleWidth, crossNormal_scaleWidth, smul_smul, unitNormal]
  congr 1; field_simp [hr.ne', P.width_ne_zero]

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
lemma inner_crossNormal_unitNormal (P : Plank E) : ⟪P.crossNormal, P.unitNormal⟫ = P.width := by
  conv_lhs => rw [← P.width_smul_unitNormal]
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, P.norm_unitNormal]; ring

@[simp]
lemma inner_unitNormal_crossNormal (P : Plank E) : ⟪P.unitNormal, P.crossNormal⟫ = P.width := by
  rw [real_inner_comm, P.inner_crossNormal_unitNormal]

private lemma abs_inner_sub_shift_convex_le (P : Plank E) {x y : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |⟪a • x + b • y, P.unitNormal⟫ - P.shift| ≤
      a * |⟪x, P.unitNormal⟫ - P.shift| + b * |⟪y, P.unitNormal⟫ - P.shift| := by
  have hlin : ⟪a • x + b • y, P.unitNormal⟫ - P.shift =
      a * (⟪x, P.unitNormal⟫ - P.shift) + b * (⟪y, P.unitNormal⟫ - P.shift) := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    linear_combination P.shift * hab
  rw [hlin]
  calc |a * (⟪x, P.unitNormal⟫ - P.shift) + b * (⟪y, P.unitNormal⟫ - P.shift)|
      ≤ |a * (⟪x, P.unitNormal⟫ - P.shift)| + |b * (⟪y, P.unitNormal⟫ - P.shift)| :=
        abs_add_le _ _
    _ = a * |⟪x, P.unitNormal⟫ - P.shift| + b * |⟪y, P.unitNormal⟫ - P.shift| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The closed plank $\{x \in E : |\langle x, u \rangle - t| \le w / 2\}$ associated to `P`. -/
def closedSet (P : Plank E) : Set E := {x | |⟪x, P.unitNormal⟫ - P.shift| ≤ P.width / 2}

lemma closedSet_def (P : Plank E) :
    P.closedSet = {x | |⟪x, P.unitNormal⟫ - P.shift| ≤ P.width / 2} := rfl

@[simp, grind =] lemma mem_closedSet_iff (P : Plank E) (x : E) :
    x ∈ P.closedSet ↔ |⟪x, P.unitNormal⟫ - P.shift| ≤ P.width / 2 := Iff.rfl

/-- The closed plank `P.closedSet` is closed in `E`. -/
theorem isClosed_closedSet (P : Plank E) : IsClosed P.closedSet :=
  isClosed_le
    (continuous_abs.comp ((continuous_id.inner (continuous_const : Continuous fun _ : E ↦
      P.unitNormal)).sub continuous_const))
    continuous_const

/-- The closed plank `P.closedSet` is convex. -/
theorem convex_closedSet (P : Plank E) : Convex ℝ P.closedSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedSet_iff] at hx hy ⊢
  calc |⟪a • x + b • y, P.unitNormal⟫ - P.shift|
      ≤ a * |⟪x, P.unitNormal⟫ - P.shift| + b * |⟪y, P.unitNormal⟫ - P.shift| :=
        P.abs_inner_sub_shift_convex_le ha hb hab
    _ ≤ a * (P.width / 2) + b * (P.width / 2) := by gcongr
    _ = P.width / 2 := by linear_combination (P.width / 2) * hab

/-- The closed plank `P.closedSet` is measurable for any Borel-compatible measurable space. -/
theorem measurableSet_closedSet [MeasurableSpace E] [OpensMeasurableSpace E] (P : Plank E) :
    MeasurableSet P.closedSet :=
  P.isClosed_closedSet.measurableSet

/-- The open plank $\{x \in E : |\langle x, u \rangle - t| < w / 2\}$ associated to `P`. -/
def openSet (P : Plank E) : Set E := {x | |⟪x, P.unitNormal⟫ - P.shift| < P.width / 2}

lemma openSet_def (P : Plank E) :
    P.openSet = {x | |⟪x, P.unitNormal⟫ - P.shift| < P.width / 2} := rfl

@[simp, grind =] lemma mem_openSet_iff (P : Plank E) (x : E) :
    x ∈ P.openSet ↔ |⟪x, P.unitNormal⟫ - P.shift| < P.width / 2 := Iff.rfl

/-- The open plank `P.openSet` is open in `E`. -/
theorem isOpen_openSet (P : Plank E) : IsOpen P.openSet :=
  isOpen_lt
    (continuous_abs.comp ((continuous_id.inner (continuous_const : Continuous fun _ : E ↦
      P.unitNormal)).sub continuous_const))
    continuous_const

/-- The open plank `P.openSet` is convex. -/
theorem convex_openSet (P : Plank E) : Convex ℝ P.openSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_openSet_iff] at hx hy ⊢
  have hle := P.abs_inner_sub_shift_convex_le (x := x) (y := y) ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * (P.width / 2) + b * (P.width / 2) = P.width / 2 := by
      linear_combination (P.width / 2) * hab
    linarith

/-- The open plank `P.openSet` is measurable for any Borel-compatible measurable space. -/
theorem measurableSet_openSet [MeasurableSpace E] [OpensMeasurableSpace E] (P : Plank E) :
    MeasurableSet P.openSet :=
  P.isOpen_openSet.measurableSet

lemma openSet_subset_closedSet (P : Plank E) : P.openSet ⊆ P.closedSet := fun x hx ↦
  (mem_closedSet_iff P x).mpr ((mem_openSet_iff P x).mp hx).le

/-- The topological interior of a closed plank equals its open plank. -/
theorem interior_closedSet_eq_openSet (P : Plank E) : interior P.closedSet = P.openSet := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    have hplus : x + (ε / 2) • P.unitNormal ∈ P.closedSet := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), P.norm_unitNormal, mul_one]; linarith
    have hminus : x - (ε / 2) • P.unitNormal ∈ P.closedSet := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), P.norm_unitNormal, mul_one]; linarith
    rw [mem_closedSet_iff, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one, abs_le] at hplus
    rw [mem_closedSet_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one, abs_le] at hminus
    rw [mem_openSet_iff, abs_lt]; constructor <;> linarith
  · exact interior_maximal P.openSet_subset_closedSet P.isOpen_openSet

/-- The topological closure of an open plank equals its closed plank. -/
theorem closure_openSet_eq_closedSet (P : Plank E) : closure P.openSet = P.closedSet := by
  apply Set.Subset.antisymm
  · exact closure_minimal P.openSet_subset_closedSet P.isClosed_closedSet
  · intro x hx
    rw [mem_closedSet_iff, abs_le] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (P.width / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith [P.width_pos])
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_w : δ ≤ P.width / 4 := min_le_right _ _
    by_cases hd : ⟪x, P.unitNormal⟫ - P.shift ≤ 0
    · refine ⟨x + δ • P.unitNormal, ?_, ?_⟩
      · rw [mem_openSet_iff, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one, abs_lt]
        constructor <;> linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ_pos.le, P.norm_unitNormal, mul_one]; exact hδ_lt_ε
    · refine ⟨x - δ • P.unitNormal, ?_, ?_⟩
      · rw [mem_openSet_iff, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, P.norm_unitNormal, one_pow, mul_one, abs_lt]
        constructor <;> linarith
      · rw [dist_eq_norm, sub_sub_cancel, norm_smul,
          Real.norm_of_nonneg hδ_pos.le, P.norm_unitNormal, mul_one]; exact hδ_lt_ε

/-- The central hyperplane $\{x \in E : \langle x, u \rangle = t\}$ of a plank `P`. -/
def centralHyperplane (P : Plank E) : Set E := {x | ⟪x, P.unitNormal⟫ = P.shift}

lemma centralHyperplane_def (P : Plank E) :
    P.centralHyperplane = {x | ⟪x, P.unitNormal⟫ = P.shift} := rfl

@[simp, grind =] lemma mem_centralHyperplane_iff (P : Plank E) (x : E) :
    x ∈ P.centralHyperplane ↔ ⟪x, P.unitNormal⟫ = P.shift := Iff.rfl

lemma centralHyperplane_subset_openSet (P : Plank E) : P.centralHyperplane ⊆ P.openSet := by
  intro x hx
  rw [mem_centralHyperplane_iff] at hx
  rw [mem_openSet_iff, hx, sub_self, abs_zero]; linarith [P.width_pos]

lemma closedSet_subset_openSet_scaleWidth (P : Plank E) {r : ℝ} (hr : 1 < r) :
    P.closedSet ⊆ (P.scaleWidth r (zero_lt_one.trans hr)).openSet := by
  intro x hx
  rw [mem_closedSet_iff] at hx
  rw [mem_openSet_iff, unitNormal_scaleWidth, shift_scaleWidth, width_scaleWidth]
  have hw := P.width_pos; nlinarith

lemma closedSet_subset_closedSet_scaleWidth (P : Plank E) {r : ℝ} (hr : 1 ≤ r) :
    P.closedSet ⊆ (P.scaleWidth r (zero_lt_one.trans_le hr)).closedSet := by
  intro x hx
  rw [mem_closedSet_iff] at hx ⊢
  rw [unitNormal_scaleWidth, shift_scaleWidth, width_scaleWidth]
  have hw := P.width_pos; nlinarith

/-- Translate a plank `P` by a vector `c : E`. -/
noncomputable def translate (P : Plank E) (c : E) : Plank E where
  crossNormal := P.crossNormal
  shift := P.shift + ⟪c, P.unitNormal⟫
  crossNormal_ne_zero := P.crossNormal_ne_zero

@[simp] lemma crossNormal_translate (P : Plank E) (c : E) :
    (P.translate c).crossNormal = P.crossNormal := rfl

@[simp] lemma shift_translate (P : Plank E) (c : E) :
    (P.translate c).shift = P.shift + ⟪c, P.unitNormal⟫ := rfl

@[simp] lemma width_translate (P : Plank E) (c : E) : (P.translate c).width = P.width := rfl

@[simp] lemma unitNormal_translate (P : Plank E) (c : E) :
    (P.translate c).unitNormal = P.unitNormal := rfl

/-- Translating a plank translates its closed plank set by `c`. -/
theorem closedSet_translate (P : Plank E) (c : E) :
    (P.translate c).closedSet = c +ᵥ P.closedSet := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_closedSet_iff,
    mem_closedSet_iff, unitNormal_translate, shift_translate, width_translate, inner_sub_left]
  have heq : ⟪x, P.unitNormal⟫ - (P.shift + ⟪c, P.unitNormal⟫) =
      ⟪x, P.unitNormal⟫ - ⟪c, P.unitNormal⟫ - P.shift := by ring
  rw [heq]

/-- Translating a plank translates its open plank set by `c`. -/
theorem openSet_translate (P : Plank E) (c : E) :
    (P.translate c).openSet = c +ᵥ P.openSet := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_openSet_iff,
    mem_openSet_iff, unitNormal_translate, shift_translate, width_translate, inner_sub_left]
  have heq : ⟪x, P.unitNormal⟫ - (P.shift + ⟪c, P.unitNormal⟫) =
      ⟪x, P.unitNormal⟫ - ⟪c, P.unitNormal⟫ - P.shift := by ring
  rw [heq]

section MapLinearIsometryEquiv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Push a plank `P` forward along a linear isometry equivalence `U : E ≃ₗᵢ[ℝ] F`. -/
def mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) : Plank F where
  crossNormal := U P.crossNormal
  shift := P.shift
  crossNormal_ne_zero := fun h ↦ P.crossNormal_ne_zero (U.injective (h.trans U.map_zero.symm))

@[simp] lemma crossNormal_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).crossNormal = U P.crossNormal := rfl

@[simp] lemma shift_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).shift = P.shift := rfl

@[simp]
lemma width_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).width = P.width := by
  rw [width, crossNormal_mapLinearIsometryEquiv, U.norm_map, width]

@[simp]
lemma unitNormal_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).unitNormal = U P.unitNormal := by
  rw [unitNormal, width_mapLinearIsometryEquiv, crossNormal_mapLinearIsometryEquiv,
    ← U.map_smul, unitNormal]

/-- Pushing a plank forward along a linear isometry equivalence `U` maps its closed plank set to
`U '' P.closedSet`. -/
theorem closedSet_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).closedSet = U '' P.closedSet := by
  ext y
  constructor
  · intro hy
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    rw [mem_closedSet_iff, unitNormal_mapLinearIsometryEquiv, shift_mapLinearIsometryEquiv,
      width_mapLinearIsometryEquiv] at hy
    rw [mem_closedSet_iff, ← U.inner_map_map, U.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedSet_iff] at hx ⊢
    rw [unitNormal_mapLinearIsometryEquiv, shift_mapLinearIsometryEquiv,
      width_mapLinearIsometryEquiv, U.inner_map_map]
    exact hx

/-- Pushing a plank forward along a linear isometry equivalence `U` maps its open plank set to
`U '' P.openSet`. -/
theorem openSet_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (P : Plank E) :
    (P.mapLinearIsometryEquiv U).openSet = U '' P.openSet := by
  ext y
  constructor
  · intro hy
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    rw [mem_openSet_iff, unitNormal_mapLinearIsometryEquiv, shift_mapLinearIsometryEquiv,
      width_mapLinearIsometryEquiv] at hy
    rw [mem_openSet_iff, ← U.inner_map_map, U.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    rw [mem_openSet_iff] at hx ⊢
    rw [unitNormal_mapLinearIsometryEquiv, shift_mapLinearIsometryEquiv,
      width_mapLinearIsometryEquiv, U.inner_map_map]
    exact hx

end MapLinearIsometryEquiv

@[simp]
lemma closedSet_negNormal (P : Plank E) : P.negNormal.closedSet = P.closedSet := by
  ext x
  rw [mem_closedSet_iff, mem_closedSet_iff, unitNormal_negNormal, shift_negNormal, width_negNormal,
    inner_neg_right]
  have heq : -⟪x, P.unitNormal⟫ - -P.shift = -(⟪x, P.unitNormal⟫ - P.shift) := by ring
  rw [heq, abs_neg]

@[simp]
lemma openSet_negNormal (P : Plank E) : P.negNormal.openSet = P.openSet := by
  ext x
  rw [mem_openSet_iff, mem_openSet_iff, unitNormal_negNormal, shift_negNormal, width_negNormal,
    inner_neg_right]
  have heq : -⟪x, P.unitNormal⟫ - -P.shift = -(⟪x, P.unitNormal⟫ - P.shift) := by ring
  rw [heq, abs_neg]

end InnerProduct

/-! ### 2. Finite plank collections and open-plank expansion -/

section CollectionsWidth

variable {E : Type*} [NormedAddCommGroup E]

/-- The total width $\sum_{P \in C} w(P)$ of a finite collection `C` of planks. -/
def totalWidth (C : Finset (Plank E)) : ℝ := ∑ P ∈ C, P.width

lemma totalWidth_def (C : Finset (Plank E)) : totalWidth C = ∑ P ∈ C, P.width := rfl

@[simp] lemma totalWidth_empty : totalWidth (∅ : Finset (Plank E)) = 0 := by simp [totalWidth]

@[simp] lemma totalWidth_singleton (P : Plank E) :
    totalWidth ({P} : Finset (Plank E)) = P.width := by simp [totalWidth]

lemma totalWidth_nonneg (C : Finset (Plank E)) : 0 ≤ totalWidth C :=
  Finset.sum_nonneg fun P _ ↦ P.width_nonneg

lemma totalWidth_insert_of_notMem [DecidableEq (Plank E)] {P : Plank E} {C : Finset (Plank E)}
    (hP : P ∉ C) : totalWidth (insert P C) = P.width + totalWidth C :=
  Finset.sum_insert hP

lemma totalWidth_union_of_disjoint [DecidableEq (Plank E)] {C₁ C₂ : Finset (Plank E)}
    (hdisj : Disjoint C₁ C₂) : totalWidth (C₁ ∪ C₂) = totalWidth C₁ + totalWidth C₂ :=
  Finset.sum_union hdisj

lemma totalWidth_mono {C₁ C₂ : Finset (Plank E)} (h : C₁ ⊆ C₂) :
    totalWidth C₁ ≤ totalWidth C₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun P _ _ ↦ P.width_nonneg

end CollectionsWidth

section CollectionsCovers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The union of the closed planks in a finite collection `C`. -/
def closedUnion (C : Finset (Plank E)) : Set E := ⋃ P ∈ C, P.closedSet

lemma closedUnion_def (C : Finset (Plank E)) : closedUnion C = ⋃ P ∈ C, P.closedSet := rfl

@[simp, grind =] lemma mem_closedUnion_iff (C : Finset (Plank E)) (x : E) :
    x ∈ closedUnion C ↔ ∃ P ∈ C, x ∈ P.closedSet := by simp [closedUnion]

@[simp]
lemma closedUnion_empty : closedUnion (∅ : Finset (Plank E)) = ∅ := by simp [closedUnion]

@[simp] lemma closedUnion_singleton (P : Plank E) :
    closedUnion ({P} : Finset (Plank E)) = P.closedSet := by simp [closedUnion]

/-- The union of the open planks in a finite collection `C`. -/
def openUnion (C : Finset (Plank E)) : Set E := ⋃ P ∈ C, P.openSet

lemma openUnion_def (C : Finset (Plank E)) : openUnion C = ⋃ P ∈ C, P.openSet := rfl

@[simp, grind =] lemma mem_openUnion_iff (C : Finset (Plank E)) (x : E) :
    x ∈ openUnion C ↔ ∃ P ∈ C, x ∈ P.openSet := by simp [openUnion]

@[simp] lemma openUnion_empty : openUnion (∅ : Finset (Plank E)) = ∅ := by simp [openUnion]

@[simp] lemma openUnion_singleton (P : Plank E) :
    openUnion ({P} : Finset (Plank E)) = P.openSet := by simp [openUnion]

lemma openUnion_subset_closedUnion (C : Finset (Plank E)) : openUnion C ⊆ closedUnion C := by
  intro x hx
  rcases (mem_openUnion_iff C x).mp hx with ⟨P, hP, hxP⟩
  exact (mem_closedUnion_iff C x).mpr ⟨P, hP, P.openSet_subset_closedSet hxP⟩

/-- A finite collection `C` of closed planks covers a subset `S ⊆ E`. -/
def ClosedCovers (C : Finset (Plank E)) (S : Set E) : Prop := S ⊆ closedUnion C

lemma closedCovers_def (C : Finset (Plank E)) (S : Set E) :
    ClosedCovers C S = (S ⊆ closedUnion C) := rfl

@[simp, grind =] lemma closedCovers_iff (C : Finset (Plank E)) (S : Set E) :
    ClosedCovers C S ↔ ∀ x ∈ S, ∃ P ∈ C, x ∈ P.closedSet := by
  simp [ClosedCovers, Set.subset_def]

lemma ClosedCovers.mono_left {C₁ C₂ : Finset (Plank E)} {S : Set E}
    (h : ClosedCovers C₁ S) (hC : C₁ ⊆ C₂) : ClosedCovers C₂ S := by
  rw [closedCovers_iff] at h ⊢
  intro x hx; rcases h x hx with ⟨P, hP, hxP⟩; exact ⟨P, hC hP, hxP⟩

lemma ClosedCovers.mono_right {C : Finset (Plank E)} {S₁ S₂ : Set E}
    (h : ClosedCovers C S₂) (hS : S₁ ⊆ S₂) : ClosedCovers C S₁ :=
  hS.trans h

/-- A finite collection `C` of open planks covers a subset `S ⊆ E`. -/
def OpenCovers (C : Finset (Plank E)) (S : Set E) : Prop := S ⊆ openUnion C

lemma openCovers_def (C : Finset (Plank E)) (S : Set E) :
    OpenCovers C S = (S ⊆ openUnion C) := rfl

@[simp, grind =] lemma openCovers_iff (C : Finset (Plank E)) (S : Set E) :
    OpenCovers C S ↔ ∀ x ∈ S, ∃ P ∈ C, x ∈ P.openSet := by
  simp [OpenCovers, Set.subset_def]

lemma OpenCovers.closedCovers {C : Finset (Plank E)} {S : Set E} (h : OpenCovers C S) :
    ClosedCovers C S :=
  h.trans (openUnion_subset_closedUnion C)

lemma OpenCovers.mono_left {C₁ C₂ : Finset (Plank E)} {S : Set E}
    (h : OpenCovers C₁ S) (hC : C₁ ⊆ C₂) : OpenCovers C₂ S := by
  rw [openCovers_iff] at h ⊢
  intro x hx; rcases h x hx with ⟨P, hP, hxP⟩; exact ⟨P, hC hP, hxP⟩

lemma OpenCovers.mono_right {C : Finset (Plank E)} {S₁ S₂ : Set E}
    (h : OpenCovers C S₂) (hS : S₁ ⊆ S₂) : OpenCovers C S₁ :=
  hS.trans h

/-- Open-plank expansion lemma: any finite covering of a set `S` by closed planks of total width
strictly less than `W` can be slightly thickened into a finite covering of `S` by open planks of
total width still strictly less than `W`. -/
theorem exists_openCovers_of_closedCovers_totalWidth_lt {C : Finset (Plank E)} {S : Set E} {W : ℝ}
    (hC : ClosedCovers C S) (hW : totalWidth C < W) :
    ∃ C' : Finset (Plank E), OpenCovers C' S ∧ totalWidth C' < W := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, ?_, hW⟩
    rw [openCovers_iff]
    intro x hx
    rcases (closedCovers_iff ∅ S).mp hC x hx with ⟨P, hP, _⟩
    exact absurd hP (Finset.notMem_empty P)
  · have hpos : 0 < totalWidth C := by
      rcases hne with ⟨P, hP⟩
      exact lt_of_lt_of_le P.width_pos (Finset.single_le_sum (fun Q _ ↦ Q.width_nonneg) hP)
    set r : ℝ := (totalWidth C + W) / (2 * totalWidth C)
    have hr1 : 1 < r := by rw [one_lt_div (by positivity)]; linarith
    have hr0 : 0 < r := zero_lt_one.trans hr1
    let f : Plank E → Plank E := fun P ↦ P.scaleWidth r hr0
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ h
      refine Plank.ext ?_ ?_
      · exact smul_right_injective E hr0.ne' (congrArg Plank.crossNormal h)
      · have hsh : (f P₁).shift = (f P₂).shift := congrArg Plank.shift h
        simpa [f] using hsh
    refine ⟨C.image f, ?_, ?_⟩
    · rw [openCovers_iff]
      intro x hx
      rcases (closedCovers_iff C S).mp hC x hx with ⟨P, hP, hxP⟩
      exact ⟨f P, Finset.mem_image_of_mem f hP, P.closedSet_subset_openSet_scaleWidth hr1 hxP⟩
    · have hsum : totalWidth (C.image f) = r * totalWidth C := by
        rw [totalWidth, Finset.sum_image (fun P₁ _ P₂ _ h ↦ hf_inj h)]
        simp only [f, width_scaleWidth, ← Finset.mul_sum, totalWidth]
      have hmul : r * totalWidth C = (totalWidth C + W) / 2 := by
        dsimp only [r]; field_simp [hpos.ne']
      linarith

/-- Any lower bound `W` on the total width of finite open-plank coverings of `S` automatically
extends to all finite closed-plank coverings of `S`. -/
theorem le_totalWidth_of_closedCovers_of_forall_openCovers {S : Set E} {W : ℝ}
    (hopen : ∀ C' : Finset (Plank E), OpenCovers C' S → W ≤ totalWidth C')
    {C : Finset (Plank E)} (hC : ClosedCovers C S) :
    W ≤ totalWidth C := by
  by_contra hlt
  push Not at hlt
  rcases exists_openCovers_of_closedCovers_totalWidth_lt hC hlt with ⟨C', hC', hW'⟩
  exact not_lt_of_ge (hopen C' hC') hW'

end CollectionsCovers

/-! ### 3. Bang's point set, Bang's lemma (1951), and Tarski's plank theorem for balls -/

section BangModule

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Bang's sign-combination point $\sum_{i \in \iota} \pm \frac{1}{2} v_i$ associated to an
indexed finite family of planks `P` and a sign choice `ε : ι → Bool`. -/
noncomputable def bangPoint {ι : Type*} [Fintype ι] (P : ι → Plank E) (ε : ι → Bool) : E :=
  ∑ i : ι, (if ε i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (P i).crossNormal

lemma bangPoint_def {ι : Type*} [Fintype ι] (P : ι → Plank E) (ε : ι → Bool) :
    bangPoint P ε =
      ∑ i : ι, (if ε i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (P i).crossNormal := rfl

/-- The finite set of all $2^{|\iota|}$ Bang points associated to an indexed family of planks. -/
noncomputable def bangSetFamily {ι : Type*} [Fintype ι] (P : ι → Plank E) : Set E :=
  Set.range (bangPoint P)

lemma bangSetFamily_def {ι : Type*} [Fintype ι] (P : ι → Plank E) :
    bangSetFamily P = Set.range (bangPoint P) := rfl

@[simp, grind =]
lemma mem_bangSetFamily_iff {ι : Type*} [Fintype ι] (P : ι → Plank E) (x : E) :
    x ∈ bangSetFamily P ↔ ∃ ε : ι → Bool, bangPoint P ε = x := Iff.rfl

lemma nonempty_bangSetFamily {ι : Type*} [Fintype ι] (P : ι → Plank E) :
    (bangSetFamily P).Nonempty := ⟨bangPoint P (fun _ ↦ true), ⟨fun _ ↦ true, rfl⟩⟩

lemma finite_bangSetFamily {ι : Type*} [Fintype ι] (P : ι → Plank E) :
    (bangSetFamily P).Finite := Set.finite_range _

/-- The finite set of Bang points associated to a `Finset` of planks `C`. -/
noncomputable def bangSet (C : Finset (Plank E)) : Set E :=
  bangSetFamily (fun P : C ↦ P.val)

lemma bangSet_def (C : Finset (Plank E)) :
    bangSet C = bangSetFamily (fun P : C ↦ P.val) := rfl

@[simp, grind =] lemma mem_bangSet_iff (C : Finset (Plank E)) (x : E) :
    x ∈ bangSet C ↔ ∃ ε : C → Bool, bangPoint (fun P : C ↦ P.val) ε = x := Iff.rfl

lemma nonempty_bangSet (C : Finset (Plank E)) : (bangSet C).Nonempty := nonempty_bangSetFamily _

lemma finite_bangSet (C : Finset (Plank E)) : (bangSet C).Finite := finite_bangSetFamily _

end BangModule

section BangNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma isBounded_bangSet (C : Finset (Plank E)) : Bornology.IsBounded (bangSet C) :=
  (finite_bangSet C).isBounded

/-- Each Bang point has norm at most half the sum of the widths of the planks. -/
theorem norm_bangPoint_le_half_totalWidth {ι : Type*} [Fintype ι]
    (P : ι → Plank E) (ε : ι → Bool) :
    ‖bangPoint P ε‖ ≤ (∑ i : ι, (P i).width) / 2 := by
  calc ‖bangPoint P ε‖
      ≤ ∑ i : ι, ‖(if ε i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) •
          (P i).crossNormal‖ := norm_sum_le _ _
    _ = ∑ i : ι, (1 / 2 : ℝ) * (P i).width := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, width]; cases ε i <;> norm_num
    _ = (∑ i : ι, (P i).width) / 2 := by rw [← Finset.mul_sum]; ring

/-- Any two Bang points for the same family of planks are at distance at most the sum of widths. -/
theorem dist_bangPoint_le_totalWidth {ι : Type*} [Fintype ι]
    (P : ι → Plank E) (ε₁ ε₂ : ι → Bool) :
    dist (bangPoint P ε₁) (bangPoint P ε₂) ≤ ∑ i : ι, (P i).width := by
  rw [dist_eq_norm]
  calc ‖bangPoint P ε₁ - bangPoint P ε₂‖
      ≤ ‖bangPoint P ε₁‖ + ‖bangPoint P ε₂‖ := norm_sub_le _ _
    _ ≤ (∑ i : ι, (P i).width) / 2 + (∑ i : ι, (P i).width) / 2 :=
        add_le_add (norm_bangPoint_le_half_totalWidth P ε₁)
          (norm_bangPoint_le_half_totalWidth P ε₂)
    _ = ∑ i : ι, (P i).width := add_halves _

/-- The metric diameter of the Bang point set `bangSet C` is at most `totalWidth C`. -/
theorem diam_bangSet_le_totalWidth (C : Finset (Plank E)) :
    Metric.diam (bangSet C) ≤ totalWidth C := by
  refine Metric.diam_le_of_forall_dist_le (totalWidth_nonneg C) ?_
  intro x hx y hy
  rcases (mem_bangSet_iff C x).mp hx with ⟨ε₁, rfl⟩
  rcases (mem_bangSet_iff C y).mp hy with ⟨ε₂, rfl⟩
  have hsum : (∑ P : C, P.val.width) = totalWidth C := by
    rw [totalWidth, Finset.sum_coe_sort C (fun P ↦ P.width)]
  exact (dist_bangPoint_le_totalWidth (fun P : C ↦ P.val) ε₁ ε₂).trans_eq hsum

end BangNormed

section BangInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bang's lemma (1951): for any finite indexed family of planks `P` in a real inner product space
and any basepoint `c`, some Bang point translate `c + bangPoint P ε` escapes every open plank
`(P i).openSet`. -/
theorem exists_bangPoint_add_notMem_openSet {ι : Type*} [Fintype ι]
    (P : ι → Plank E) (c : E) :
    ∃ ε : ι → Bool, ∀ i : ι, c + bangPoint P ε ∉ (P i).openSet := by
  classical
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let obj : (ι → Bool) → ℝ := fun ε ↦
    ‖c + bangPoint P ε‖ ^ 2 - ∑ j : ι, sgn (ε j) * (P j).width * (P j).shift
  have huniv : (Finset.univ : Finset (ι → Bool)).Nonempty :=
    ⟨fun _ ↦ true, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ obj huniv with ⟨ε, _, hmax⟩
  refine ⟨ε, fun i hi ↦ ?_⟩
  let ε' : ι → Bool := Function.update ε i (!ε i)
  have hobj_ge : obj ε' ≤ obj ε := hmax ε' (Finset.mem_univ ε')
  have hsgn_half : ∀ b : Bool, (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = sgn b / 2 := by
    intro b; cases b <;> norm_num [sgn]
  have hsgn_not : ∀ b : Bool, sgn (!b) = -sgn b := fun b ↦ by cases b <;> simp [sgn]
  have hsgn_sq : sgn (ε i) ^ 2 = 1 := by cases ε i <;> simp [sgn]
  have hsgn_abs : |sgn (ε i)| = 1 := by cases ε i <;> simp [sgn]
  let a : E := c + bangPoint P ε - (sgn (ε i) / 2) • (P i).crossNormal
  have hx_eq : c + bangPoint P ε = a + (sgn (ε i) / 2) • (P i).crossNormal := by simp [a]
  have hx'_eq : c + bangPoint P ε' = a - (sgn (ε i) / 2) • (P i).crossNormal := by
    have hdiff : bangPoint P ε - bangPoint P ε' = sgn (ε i) • (P i).crossNormal := by
      rw [bangPoint, bangPoint, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp only [ε', Function.update_self, hsgn_half, hsgn_not, ← sub_smul]; congr 1; ring
      · intro j _ hji; simp [ε', Function.update_of_ne hji]
      · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
    have h1 : c + bangPoint P ε' = c + bangPoint P ε - sgn (ε i) • (P i).crossNormal := by
      rw [← hdiff]; abel
    rw [h1, hx_eq, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul,
      sub_eq_add_neg, ← neg_smul]
    congr 2; ring
  have hnorm_diff : ‖c + bangPoint P ε‖ ^ 2 - ‖c + bangPoint P ε'‖ ^ 2 =
      2 * sgn (ε i) * ⟪a, (P i).crossNormal⟫ := by
    rw [hx_eq, hx'_eq, norm_add_sq_real a ((sgn (ε i) / 2) • (P i).crossNormal),
      norm_sub_sq_real a ((sgn (ε i) / 2) • (P i).crossNormal), inner_smul_right]; ring
  have hlin_diff :
      (∑ j : ι, sgn (ε j) * (P j).width * (P j).shift) -
        (∑ j : ι, sgn (ε' j) * (P j).width * (P j).shift) =
      2 * sgn (ε i) * (P i).width * (P i).shift := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [ε', Function.update_self, hsgn_not]; ring
    · intro j _ hji; simp [ε', Function.update_of_ne hji]
    · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
  have hdiff_nonneg :
      0 ≤ 2 * (P i).width * (sgn (ε i) * (⟪a, (P i).unitNormal⟫ - (P i).shift)) := by
    have hstep : 0 ≤ obj ε - obj ε' := sub_nonneg.mpr hobj_ge
    have hinner : ⟪a, (P i).crossNormal⟫ = (P i).width * ⟪a, (P i).unitNormal⟫ := by
      conv_lhs => rw [← (P i).width_smul_unitNormal]
      rw [inner_smul_right]
    have hrewrite : obj ε - obj ε' =
        2 * (P i).width * (sgn (ε i) * (⟪a, (P i).unitNormal⟫ - (P i).shift)) := by
      dsimp only [obj]
      linear_combination hnorm_diff - hlin_diff + 2 * sgn (ε i) * hinner
    linarith
  have hsign_nonneg : 0 ≤ sgn (ε i) * (⟪a, (P i).unitNormal⟫ - (P i).shift) := by
    have hw2 : 0 < 2 * (P i).width := by linarith [(P i).width_pos]
    nlinarith
  have hproj :
      sgn (ε i) * (⟪c + bangPoint P ε, (P i).unitNormal⟫ - (P i).shift) =
      sgn (ε i) * (⟪a, (P i).unitNormal⟫ - (P i).shift) + (P i).width / 2 := by
    rw [hx_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      (P i).inner_crossNormal_unitNormal]
    linear_combination (P i).width / 2 * hsgn_sq
  have hge_half :
      (P i).width / 2 ≤ |⟪c + bangPoint P ε, (P i).unitNormal⟫ - (P i).shift| := by
    have h1 : (P i).width / 2 ≤
        sgn (ε i) * (⟪c + bangPoint P ε, (P i).unitNormal⟫ - (P i).shift) := by linarith
    have h2 : |sgn (ε i) * (⟪c + bangPoint P ε, (P i).unitNormal⟫ - (P i).shift)| =
        |⟪c + bangPoint P ε, (P i).unitNormal⟫ - (P i).shift| := by
      rw [abs_mul, hsgn_abs, one_mul]
    exact h1.trans ((le_abs_self _).trans_eq h2)
  rw [mem_openSet_iff] at hi; linarith

/-- Bang's lemma in translated set form for an indexed family of planks: every translate
`c +ᵥ bangSetFamily P` contains a point lying outside all open planks `(P i).openSet`. -/
theorem exists_mem_vadd_bangSetFamily_notMem_openSet {ι : Type*} [Fintype ι]
    (P : ι → Plank E) (c : E) :
    ∃ x ∈ c +ᵥ bangSetFamily P, ∀ i : ι, x ∉ (P i).openSet := by
  rcases exists_bangPoint_add_notMem_openSet P c with ⟨ε, hε⟩
  exact ⟨c + bangPoint P ε, ⟨bangPoint P ε, ⟨ε, rfl⟩, rfl⟩, hε⟩

/-- No finite collection `C` of open planks can cover any translate of its Bang point set
`bangSet C`. -/
theorem not_openCovers_vadd_bangSet (C : Finset (Plank E)) (c : E) :
    ¬ OpenCovers C (c +ᵥ bangSet C) := by
  intro hcov
  rcases exists_mem_vadd_bangSetFamily_notMem_openSet (fun P : C ↦ P.val) c with ⟨x, hx, hnot⟩
  rcases (openCovers_iff C (c +ᵥ bangSet C)).mp hcov x hx with ⟨P, hP, hxP⟩
  exact hnot ⟨P, hP⟩ hxP

/-- Tarski's plank theorem for closed Euclidean balls: any finite collection of closed planks
covering `Metric.closedBall c r` has total width at least `2 * r`. -/
theorem two_mul_le_totalWidth_of_closedCovers_closedBall {c : E} {r : ℝ} {C : Finset (Plank E)}
    (hC : ClosedCovers C (Metric.closedBall c r)) :
    2 * r ≤ totalWidth C := by
  refine le_totalWidth_of_closedCovers_of_forall_openCovers ?_ hC
  intro C' hC'
  by_contra hlt
  push Not at hlt
  have hsub : c +ᵥ bangSet C' ⊆ Metric.closedBall c r := by
    rintro y ⟨x, hx, rfl⟩
    rcases (mem_bangSet_iff C' x).mp hx with ⟨ε, rfl⟩
    rw [Metric.mem_closedBall]
    change dist (c + bangPoint (fun P : C' ↦ P.val) ε) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left]
    have hnorm : ‖bangPoint (fun P : C' ↦ P.val) ε‖ ≤ totalWidth C' / 2 := by
      have hsum : (∑ P : C', P.val.width) = totalWidth C' := by
        rw [totalWidth, Finset.sum_coe_sort C' (fun P ↦ P.width)]
      exact (norm_bangPoint_le_half_totalWidth (fun P : C' ↦ P.val) ε).trans_eq
        (congrArg (· / 2) hsum)
    linarith
  exact not_openCovers_vadd_bangSet C' c (hC'.mono_right hsub)

end BangInnerProduct

/-! ### 4. Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The horizontal unit-width plank $\{x \in \mathbb{R}^2 : 0 \le x_0 \le 1\}$ in
`EuclideanSpace ℝ (Fin 2)` with cross-normal $e_0$ and shift $1 / 2$. -/
noncomputable def unitHorizPlank2 : Plank (EuclideanSpace ℝ (Fin 2)) where
  crossNormal := EuclideanSpace.single 0 1
  shift := 1 / 2
  crossNormal_ne_zero := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; simp at h0

@[simp]
lemma width_unitHorizPlank2 : unitHorizPlank2.width = 1 := by
  rw [width, unitHorizPlank2, PiLp.norm_single]; norm_num

@[simp]
lemma unitNormal_unitHorizPlank2 :
    unitHorizPlank2.unitNormal = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [unitNormal, width_unitHorizPlank2, inv_one, one_smul]; rfl

/-- Positive membership witness: the origin lies in `unitHorizPlank2.closedSet`. -/
theorem zero_mem_closedSet_unitHorizPlank2 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitHorizPlank2.closedSet := by
  rw [mem_closedSet_iff, inner_zero_left, width_unitHorizPlank2]; simp [unitHorizPlank2]

/-- Negative membership witness: the point $(2, 0)$ lies outside `unitHorizPlank2.closedSet`. -/
theorem two_notMem_closedSet_unitHorizPlank2 :
    EuclideanSpace.single (0 : Fin 2) (2 : ℝ) ∉ unitHorizPlank2.closedSet := by
  rw [mem_closedSet_iff, unitNormal_unitHorizPlank2, width_unitHorizPlank2]
  have hinner :
      ⟪EuclideanSpace.single (0 : Fin 2) (2 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = 2 := by
    simp [EuclideanSpace.inner_single_left]
  rw [hinner]; norm_num [unitHorizPlank2]

/-- Positive closed-covering witness (attaining equality in Tarski's ball theorem): the single
plank `{unitHorizPlank2}` covers the closed disk of radius `1 / 2` centered at `(1 / 2, 0)`. -/
theorem closedCovers_singleton_unitHorizPlank2_closedBall :
    ClosedCovers {unitHorizPlank2}
      (Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (1 / 2)) := by
  rw [closedCovers_iff]
  intro x hx
  refine ⟨unitHorizPlank2, Finset.mem_singleton_self _, ?_⟩
  rw [mem_closedSet_iff, unitNormal_unitHorizPlank2, width_unitHorizPlank2]
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hinner :
      ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ - unitHorizPlank2.shift =
      ⟪x - EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ),
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ := by
    rw [inner_sub_left]; simp [EuclideanSpace.inner_single_right, unitHorizPlank2]
  rw [hinner]
  calc |⟪x - EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ),
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫|
      ≤ ‖x - EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)‖ *
          ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := abs_real_inner_le_norm _ _
    _ ≤ (1 / 2 : ℝ) * 1 := by gcongr; rw [PiLp.norm_single]; norm_num
    _ = 1 / 2 := mul_one _

/-- Negative open-covering witness: `{unitHorizPlank2}` does not open-cover the same closed disk
since the origin lies on its boundary. -/
theorem not_openCovers_singleton_unitHorizPlank2_closedBall :
    ¬ OpenCovers {unitHorizPlank2}
      (Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (1 / 2)) := by
  intro hcov
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg, PiLp.norm_single]; norm_num
  rcases (openCovers_iff _ _).mp hcov 0 h0 with ⟨P, hP, h0P⟩
  rw [Finset.mem_singleton] at hP; subst hP
  rw [mem_openSet_iff, inner_zero_left, width_unitHorizPlank2] at h0P
  norm_num [unitHorizPlank2] at h0P

end Witnesses

end Plank

end Convex
