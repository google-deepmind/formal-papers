module

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Laguerre Tessellations, Affine-Power Invariance, and Euclidean Cone Covering Bounds

Deterministic Laguerre tessellations, half-space convexity, affine-power invariance, empty-ball and
cone-covering bounds, Euclidean grid cones (`StdConeIdx`, `stdConeFamily`), and planar witnesses.

## References

* Thomas van der Jagt, Geurt Jongbloed, Martina Vittorietti, *Inverting Poisson-Laguerre
  tessellations*, arXiv:2606.02065 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Function MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Metric
section NormedAddCommGroup
variable {E : Type*} [NormedAddCommGroup E]

/-- The additive-weight Laguerre power distance `‖y - p.1‖ ^ 2 + p.2` from `y` to `p`. -/
def laguerreWeightPower (y : E) (p : E × ℝ) : ℝ := ‖y - p.1‖ ^ 2 + p.2

/-- Definitional equality for `Metric.laguerreWeightPower`. -/
lemma laguerreWeightPower_def (y : E) :
    laguerreWeightPower y = fun p ↦ ‖y - p.1‖ ^ 2 + p.2 := rfl

/-- Pointwise evaluation of `Metric.laguerreWeightPower`. -/
@[simp, grind =] lemma laguerreWeightPower_apply (y : E) (p : E × ℝ) :
    laguerreWeightPower y p = ‖y - p.1‖ ^ 2 + p.2 := rfl

/-- Evaluating `laguerreWeightPower` of `p = (x, h)` at `x` yields `h`. -/
lemma laguerreWeightPower_self (p : E × ℝ) : laguerreWeightPower p.1 p = p.2 := by simp

/-- Compatibility between `Metric.laguerreWeightPower` and `Metric.laguerrePower`. -/
lemma laguerreWeightPower_eq_laguerrePower (y : E) (p : E × ℝ) :
    laguerreWeightPower y p = laguerrePower p.1 (-p.2) y := by
  simp [laguerreWeightPower_apply, laguerrePower_def, dist_eq_norm, sub_neg_eq_add]

private lemma continuous_laguerreWeightPower (p : E × ℝ) : Continuous (laguerreWeightPower · p) :=
  ((continuous_id.sub continuous_const).norm.pow 2).add continuous_const

/-- The closed Laguerre cell of `p` relative to `S`. -/
def laguerreCell (S : Set (E × ℝ)) (p : E × ℝ) : Set E :=
  {y | ∀ q ∈ S, laguerreWeightPower y p ≤ laguerreWeightPower y q}

/-- Definitional equality for `Metric.laguerreCell`. -/
lemma laguerreCell_def (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell S p = {y | ∀ q ∈ S, laguerreWeightPower y p ≤ laguerreWeightPower y q} := rfl

/-- Membership characterization for `Metric.laguerreCell`. -/
@[simp, grind =] lemma mem_laguerreCell_iff {S : Set (E × ℝ)} {p : E × ℝ} {y : E} :
    y ∈ laguerreCell S p ↔ ∀ q ∈ S, laguerreWeightPower y p ≤ laguerreWeightPower y q := .rfl

/-- Enlarging the site set shrinks every closed Laguerre cell. -/
lemma laguerreCell_antitone (p : E × ℝ) : Antitone (laguerreCell · p) :=
  fun _ _ hST _ hy q hqT ↦ hy q (hST hqT)

/-- The closed Laguerre cell relative to `∅` is `Set.univ`. -/
@[simp, grind =] lemma laguerreCell_empty (p : E × ℝ) : laguerreCell ∅ p = Set.univ := by ext; simp

/-- The closed Laguerre cell of `p` relative to `{p}` is `Set.univ`. -/
@[simp, grind =] lemma laguerreCell_singleton_self (p : E × ℝ) :
    laguerreCell {p} p = Set.univ := by ext; simp

/-- Inserting `p` into `S` leaves `laguerreCell S p` unchanged. -/
@[simp] lemma laguerreCell_insert_self (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell (insert p S) p = laguerreCell S p := by ext; simp

/-- The closed Laguerre cell relative to `S ∪ T` is the intersection of the two cells. -/
lemma laguerreCell_union (S T : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell (S ∪ T) p = laguerreCell S p ∩ laguerreCell T p := by
  ext; simp [or_imp, forall_and]

/-- The closed Laguerre cell relative to `⋃ i, S i` is `⋂ i, laguerreCell (S i) p`. -/
lemma laguerreCell_iUnion {ι : Sort*} (S : ι → Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell (⋃ i, S i) p = ⋂ i, laguerreCell (S i) p := by
  ext; simp only [mem_laguerreCell_iff, mem_iUnion, mem_iInter, forall_exists_index]
  exact forall_comm

/-- A closed Laguerre cell coincides with a `PowerDiagram` cell with negated weights. -/
theorem laguerreCell_eq_powerCell {S : Set (E × ℝ)} {p : E × ℝ} (hp : p ∈ S) :
    laguerreCell S p = powerCell (fun q : S ↦ q.val.1) (fun q : S ↦ -q.val.2) ⟨p, hp⟩ := by
  ext y; simp only [mem_laguerreCell_iff, mem_powerCell_iff, Subtype.forall,
    ← laguerreWeightPower_eq_laguerrePower]

/-- The open Laguerre cell of `p` relative to `S`. -/
def openLaguerreCell (S : Set (E × ℝ)) (p : E × ℝ) : Set E :=
  {y | ∀ q ∈ S, q ≠ p → laguerreWeightPower y p < laguerreWeightPower y q}

/-- Definitional equality for `Metric.openLaguerreCell`. -/
lemma openLaguerreCell_def (S : Set (E × ℝ)) (p : E × ℝ) : openLaguerreCell S p =
    {y | ∀ q ∈ S, q ≠ p → laguerreWeightPower y p < laguerreWeightPower y q} := rfl

/-- Membership characterization for `Metric.openLaguerreCell`. -/
@[simp, grind =] lemma mem_openLaguerreCell_iff {S : Set (E × ℝ)} {p : E × ℝ} {y : E} :
    y ∈ openLaguerreCell S p ↔
      ∀ q ∈ S, q ≠ p → laguerreWeightPower y p < laguerreWeightPower y q := .rfl

/-- Enlarging the site set shrinks every open Laguerre cell. -/
lemma openLaguerreCell_antitone (p : E × ℝ) : Antitone (openLaguerreCell · p) :=
  fun _ _ hST _ hy q hqT hqp ↦ hy q (hST hqT) hqp

/-- Every open Laguerre cell is contained in the corresponding closed Laguerre cell. -/
lemma openLaguerreCell_subset_laguerreCell (S : Set (E × ℝ)) (p : E × ℝ) :
    openLaguerreCell S p ⊆ laguerreCell S p :=
  fun _ hy q hq ↦ (eq_or_ne q p).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hy q hq h).le

/-- Open Laguerre cells associated with distinct sites in `S` are disjoint. -/
theorem disjoint_openLaguerreCell {S : Set (E × ℝ)} {p₁ p₂ : E × ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hne : p₁ ≠ p₂) : Disjoint (openLaguerreCell S p₁) (openLaguerreCell S p₂) :=
  Set.disjoint_left.2 fun _ hy₁ hy₂ ↦ ((hy₁ p₂ hp₂ hne.symm).trans (hy₂ p₁ hp₁ hne)).false

/-- Every closed Laguerre cell in a real normed group is closed. -/
theorem isClosed_laguerreCell (S : Set (E × ℝ)) (p : E × ℝ) : IsClosed (laguerreCell S p) :=
  (show laguerreCell S p = ⋂ q ∈ S, {y | laguerreWeightPower y p ≤ laguerreWeightPower y q} by
    ext; simp) ▸ isClosed_biInter fun q _ ↦
    isClosed_le (continuous_laguerreWeightPower p) (continuous_laguerreWeightPower q)

/-- Every closed Laguerre cell in a Borel-measurable real normed group is Borel measurable. -/
theorem measurableSet_laguerreCell [MeasurableSpace E] [BorelSpace E] (S : Set (E × ℝ))
    (p : E × ℝ) : MeasurableSet (laguerreCell S p) := (isClosed_laguerreCell S p).measurableSet

/-- Whenever `S \ {p}` is finite, `openLaguerreCell S p` is open. -/
theorem isOpen_openLaguerreCell_of_finite_diff {S : Set (E × ℝ)} {p : E × ℝ}
    (hS : (S \ {p}).Finite) : IsOpen (openLaguerreCell S p) :=
  (show openLaguerreCell S p = ⋂ q ∈ S \ {p},
      {y | laguerreWeightPower y p < laguerreWeightPower y q} by ext; simp [and_imp]) ▸
    hS.isOpen_biInter fun q _ ↦
      isOpen_lt (continuous_laguerreWeightPower p) (continuous_laguerreWeightPower q)

/-- For any finite site set `S`, every open Laguerre cell is open. -/
theorem isOpen_openLaguerreCell_of_finite {S : Set (E × ℝ)} (hS : S.Finite) (p : E × ℝ) :
    IsOpen (openLaguerreCell S p) := isOpen_openLaguerreCell_of_finite_diff hS.sdiff

/-- The Laguerre diagram of `S`: all nonempty closed Laguerre cells `laguerreCell S p`, `p ∈ S`. -/
def laguerreDiagram (S : Set (E × ℝ)) : Set (Set E) :=
  {C | ∃ p ∈ S, C = laguerreCell S p ∧ C.Nonempty}

/-- Definitional equality for `Metric.laguerreDiagram`. -/
lemma laguerreDiagram_def (S : Set (E × ℝ)) :
    laguerreDiagram S = {C | ∃ p ∈ S, C = laguerreCell S p ∧ C.Nonempty} := rfl

/-- Membership characterization for `Metric.laguerreDiagram`. -/
@[simp, grind =] lemma mem_laguerreDiagram_iff {S : Set (E × ℝ)} {C : Set E} :
    C ∈ laguerreDiagram S ↔ ∃ p ∈ S, C = laguerreCell S p ∧ C.Nonempty := .rfl

/-- The Laguerre diagram of the empty site set is empty. -/
@[simp, grind =] lemma laguerreDiagram_empty : laguerreDiagram (∅ : Set (E × ℝ)) = ∅ := by ext; simp

/-- A nonempty closed Laguerre cell of `p ∈ S` belongs to `laguerreDiagram S`. -/
lemma laguerreCell_mem_laguerreDiagram {S : Set (E × ℝ)} {p : E × ℝ} (hp : p ∈ S)
    (hne : (laguerreCell S p).Nonempty) : laguerreCell S p ∈ laguerreDiagram S := ⟨p, hp, rfl, hne⟩

/-- Subtracting `v` from both point and center preserves `laguerreWeightPower`. -/
lemma laguerreWeightPower_sub (y v : E) (p : E × ℝ) :
    laguerreWeightPower (y - v) (p.1 - v, p.2) = laguerreWeightPower y p := by
  simp [sub_sub_sub_cancel_right]

/-- Adding `v` to both point and center preserves `laguerreWeightPower`. -/
lemma laguerreWeightPower_add (y v : E) (p : E × ℝ) :
    laguerreWeightPower (y + v) (p.1 + v, p.2) = laguerreWeightPower y p := by
  simp [add_sub_add_right_eq_sub]

/-- Shifting a site's weight by `z` shifts `laguerreWeightPower` by `z`. -/
lemma laguerreWeightPower_shiftWeight (y : E) (p : E × ℝ) (z : ℝ) :
    laguerreWeightPower y (p.1, p.2 + z) = laguerreWeightPower y p + z := by simp; ring

private lemma laguerreWeightPower_sub_right (y v : E) (q : E × ℝ) :
    laguerreWeightPower y (q.1 - v, q.2) = laguerreWeightPower (y + v) q := by
  simp [sub_sub_eq_add_sub]

/-- Translation equivariance of closed Laguerre cells under spatial subtraction. -/
theorem laguerreCell_image_sub (v : E) (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell ((fun q ↦ (q.1 - v, q.2)) '' S) (p.1 - v, p.2) = (-v) +ᵥ laguerreCell S p := by
  ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm v y,
    mem_laguerreCell_iff, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    laguerreWeightPower_sub_right]

/-- Translation equivariance of closed Laguerre cells under spatial addition. -/
theorem laguerreCell_image_add (v : E) (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell ((fun q ↦ (q.1 + v, q.2)) '' S) (p.1 + v, p.2) = v +ᵥ laguerreCell S p := by
  simpa using laguerreCell_image_sub (-v) S p

/-- Translation equivariance of closed Laguerre cells under `v +ᵥ ·`. -/
theorem laguerreCell_vadd (v : E) (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell ((fun q ↦ (v +ᵥ q.1, q.2)) '' S) (v +ᵥ p.1, p.2) = v +ᵥ laguerreCell S p := by
  simpa only [vadd_eq_add, add_comm v] using laguerreCell_image_add v S p

/-- Translation equivariance of open Laguerre cells under spatial subtraction. -/
theorem openLaguerreCell_image_sub (v : E) (S : Set (E × ℝ)) (p : E × ℝ) :
    openLaguerreCell ((fun q ↦ (q.1 - v, q.2)) '' S) (p.1 - v, p.2) =
      (-v) +ᵥ openLaguerreCell S p := by
  ext y; simp only [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm v y,
    mem_openLaguerreCell_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, laguerreWeightPower_sub_right]; simp [Prod.ext_iff]

/-- Translation equivariance of Laguerre diagrams under spatial subtraction. -/
theorem laguerreDiagram_image_sub (v : E) (S : Set (E × ℝ)) :
    laguerreDiagram ((fun q ↦ (q.1 - v, q.2)) '' S) = ((-v) +ᵥ ·) '' laguerreDiagram S := by
  ext C; simp only [mem_laguerreDiagram_iff, mem_image]
  refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, hC, hne⟩ ↦ ?_, fun ⟨_, ⟨p, hp, rfl, hne⟩, heq⟩ ↦
    heq ▸ ⟨_, ⟨p, hp, rfl⟩, (laguerreCell_image_sub v S p).symm, hne.vadd_set⟩⟩
  subst hC; rw [laguerreCell_image_sub] at hne ⊢; exact ⟨_, ⟨p, hp, rfl, by simpa using hne⟩, rfl⟩

/-- Translation equivariance of Laguerre diagrams under spatial addition. -/
theorem laguerreDiagram_image_add (v : E) (S : Set (E × ℝ)) :
    laguerreDiagram ((fun q ↦ (q.1 + v, q.2)) '' S) = (v +ᵥ ·) '' laguerreDiagram S := by
  simpa using laguerreDiagram_image_sub (-v) S

/-- Shifting all weights by `z` leaves every closed Laguerre cell unchanged. -/
theorem laguerreCell_shiftWeight (z : ℝ) (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell ((fun q ↦ (q.1, q.2 + z)) '' S) (p.1, p.2 + z) = laguerreCell S p := by
  ext; simp only [mem_laguerreCell_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, laguerreWeightPower_shiftWeight, add_le_add_iff_right]

/-- Shifting all weights by `z` preserves the Laguerre diagram. -/
theorem laguerreDiagram_shiftWeight (z : ℝ) (S : Set (E × ℝ)) :
    laguerreDiagram ((fun q ↦ (q.1, q.2 + z)) '' S) = laguerreDiagram S := by
  ext; simp only [mem_laguerreDiagram_iff, mem_image, exists_exists_and_eq_and,
    laguerreCell_shiftWeight]

/-- Exclusion region `laguerreEmptyBallRegion p r` for `closedBall p.1 r ⊆ laguerreCell S p`. -/
def laguerreEmptyBallRegion (p : E × ℝ) (r : ℝ) : Set (E × ℝ) :=
  {q | q.2 ≤ r ^ 2 + p.2 ∧ ‖p.1 - q.1‖ < r + Real.sqrt (r ^ 2 + p.2 - q.2)}

/-- Definitional equality for `Metric.laguerreEmptyBallRegion`. -/
lemma laguerreEmptyBallRegion_def (p : E × ℝ) (r : ℝ) : laguerreEmptyBallRegion p r =
    {q | q.2 ≤ r ^ 2 + p.2 ∧ ‖p.1 - q.1‖ < r + Real.sqrt (r ^ 2 + p.2 - q.2)} := rfl

/-- Membership characterization for `Metric.laguerreEmptyBallRegion`. -/
@[simp, grind =] lemma mem_laguerreEmptyBallRegion_iff {p q : E × ℝ} {r : ℝ} :
    q ∈ laguerreEmptyBallRegion p r ↔
      q.2 ≤ r ^ 2 + p.2 ∧ ‖p.1 - q.1‖ < r + Real.sqrt (r ^ 2 + p.2 - q.2) := .rfl

/-- Every empty-ball exclusion region is Borel measurable in `E × ℝ`. -/
theorem measurableSet_laguerreEmptyBallRegion [MeasurableSpace E] [BorelSpace E]
    (p : E × ℝ) (r : ℝ) : MeasurableSet (laguerreEmptyBallRegion p r) := by
  rw [laguerreEmptyBallRegion_def, Set.ofPred_and]; exact (isClosed_le continuous_snd
    continuous_const).measurableSet.inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

/-- Translation equivariance of `Metric.laguerreEmptyBallRegion`. -/
lemma mem_laguerreEmptyBallRegion_add_iff {p q : E × ℝ} {v : E} {r : ℝ} :
    q ∈ laguerreEmptyBallRegion (p.1 + v, p.2) r ↔
      (q.1 - v, q.2) ∈ laguerreEmptyBallRegion p r := by
  simp [show p.1 + v - q.1 = p.1 - (q.1 - v) by abel]

/-- If `(S \ {p}) ∩ laguerreEmptyBallRegion p r = ∅`, then `closedBall p.1 r ⊆ laguerreCell S p`. -/
theorem closedBall_subset_laguerreCell_of_disjoint {S : Set (E × ℝ)} {p : E × ℝ} {r : ℝ}
    (hdisj : ∀ q ∈ S, q ≠ p → q ∉ laguerreEmptyBallRegion p r) :
    Metric.closedBall p.1 r ⊆ laguerreCell S p := by
  intro y hy q hqS; by_cases hqp : q = p; · subst hqp; exact le_rfl
  by_contra! hlt; apply hdisj q hqS hqp
  simp only [mem_closedBall, dist_eq_norm] at hy; simp only [laguerreWeightPower_apply] at hlt
  have htri := dist_triangle p.1 y q.1; simp only [dist_eq_norm, norm_sub_rev p.1 y] at htri
  have hsq : ‖y - q.1‖ < Real.sqrt (r ^ 2 + p.2 - q.2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [norm_nonneg (y - p.1)])
  exact ⟨by nlinarith [norm_nonneg (y - p.1), sq_nonneg ‖y - q.1‖], by linarith⟩

/-- Open-ball variant of `Metric.closedBall_subset_laguerreCell_of_disjoint`. -/
theorem ball_subset_laguerreCell_of_disjoint {S : Set (E × ℝ)} {p : E × ℝ} {r : ℝ}
    (hdisj : ∀ q ∈ S, q ≠ p → q ∉ laguerreEmptyBallRegion p r) :
    Metric.ball p.1 r ⊆ laguerreCell S p :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_laguerreCell_of_disjoint hdisj)
end NormedAddCommGroup

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed Laguerre bisector half-space of `p` against `q`. -/
def laguerreHalfSpace (p q : E × ℝ) : Set E :=
  {y | 2 * ⟪y, q.1 - p.1⟫ ≤ ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2}

/-- Definitional equality for `Metric.laguerreHalfSpace`. -/
lemma laguerreHalfSpace_def (p q : E × ℝ) : laguerreHalfSpace p q =
    {y | 2 * ⟪y, q.1 - p.1⟫ ≤ ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2} := rfl

/-- Membership characterization for `Metric.laguerreHalfSpace`. -/
@[simp, grind =] lemma mem_laguerreHalfSpace_iff {p q : E × ℝ} {y : E} :
    y ∈ laguerreHalfSpace p q ↔ 2 * ⟪y, q.1 - p.1⟫ ≤ ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2 := .rfl

/-- The open Laguerre bisector half-space of `p` against `q`. -/
def openLaguerreHalfSpace (p q : E × ℝ) : Set E :=
  {y | 2 * ⟪y, q.1 - p.1⟫ < ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2}

/-- Definitional equality for `Metric.openLaguerreHalfSpace`. -/
lemma openLaguerreHalfSpace_def (p q : E × ℝ) : openLaguerreHalfSpace p q =
    {y | 2 * ⟪y, q.1 - p.1⟫ < ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2} := rfl

/-- Membership characterization for `Metric.openLaguerreHalfSpace`. -/
@[simp, grind =] lemma mem_openLaguerreHalfSpace_iff {p q : E × ℝ} {y : E} :
    y ∈ openLaguerreHalfSpace p q ↔ 2 * ⟪y, q.1 - p.1⟫ < ‖q.1‖ ^ 2 - ‖p.1‖ ^ 2 + q.2 - p.2 := .rfl

private lemma isLinearMap_two_mul_inner (v : E) : IsLinearMap ℝ (fun y : E ↦ 2 * ⟪y, v⟫) where
  map_add _ _ := by rw [inner_add_left]; ring
  map_smul _ _ := by rw [real_inner_smul_left]; simp [mul_left_comm]

/-- Every closed Laguerre bisector half-space is convex. -/
theorem convex_laguerreHalfSpace (p q : E × ℝ) : Convex ℝ (laguerreHalfSpace p q) :=
  convex_halfSpace_le (isLinearMap_two_mul_inner (q.1 - p.1)) _

/-- Every closed Laguerre bisector half-space is closed. -/
theorem isClosed_laguerreHalfSpace (p q : E × ℝ) :
    IsClosed (laguerreHalfSpace p q) := isClosed_le (by fun_prop) continuous_const

/-- Every open Laguerre bisector half-space is convex. -/
theorem convex_openLaguerreHalfSpace (p q : E × ℝ) : Convex ℝ (openLaguerreHalfSpace p q) :=
  convex_halfSpace_lt (isLinearMap_two_mul_inner (q.1 - p.1)) _

/-- Every open Laguerre bisector half-space is open. -/
theorem isOpen_openLaguerreHalfSpace (p q : E × ℝ) :
    IsOpen (openLaguerreHalfSpace p q) := isOpen_lt (by fun_prop) continuous_const

/-- `laguerreWeightPower y p ≤ laguerreWeightPower y q` iff `y ∈ laguerreHalfSpace p q`. -/
theorem laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace
    {p q : E × ℝ} {y : E} :
    laguerreWeightPower y p ≤ laguerreWeightPower y q ↔ y ∈ laguerreHalfSpace p q := by
  simp only [laguerreWeightPower_apply, mem_laguerreHalfSpace_iff, norm_sub_sq_real,
    inner_sub_right]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- `laguerreWeightPower y p < laguerreWeightPower y q` iff `y ∈ openLaguerreHalfSpace p q`. -/
theorem laguerreWeightPower_lt_laguerreWeightPower_iff_mem_openLaguerreHalfSpace
    {p q : E × ℝ} {y : E} :
    laguerreWeightPower y p < laguerreWeightPower y q ↔ y ∈ openLaguerreHalfSpace p q := by
  simp only [laguerreWeightPower_apply, mem_openLaguerreHalfSpace_iff, norm_sub_sq_real,
    inner_sub_right]
  exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Half-space intersection representation of `laguerreCell S p`. -/
theorem laguerreCell_eq_biInter_laguerreHalfSpace (S : Set (E × ℝ)) (p : E × ℝ) :
    laguerreCell S p = ⋂ q ∈ S, laguerreHalfSpace p q := by
  ext; simp only [mem_laguerreCell_iff, mem_iInter,
    laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace]

/-- Half-space intersection representation of `openLaguerreCell S p`. -/
theorem openLaguerreCell_eq_biInter_openLaguerreHalfSpace (S : Set (E × ℝ)) (p : E × ℝ) :
    openLaguerreCell S p = ⋂ q ∈ S \ {p}, openLaguerreHalfSpace p q := by
  ext; simp only [mem_openLaguerreCell_iff, mem_iInter, mem_sdiff, mem_singleton_iff, and_imp,
    laguerreWeightPower_lt_laguerreWeightPower_iff_mem_openLaguerreHalfSpace]

/-- Compatibility between `Metric.laguerreHalfSpace` and `Metric.powerHalfSpace`. -/
theorem laguerreHalfSpace_eq_powerHalfSpace (p q : E × ℝ) :
    laguerreHalfSpace p q = powerHalfSpace p.1 (-p.2) q.1 (-q.2) := by
  ext y; simp only [mem_laguerreHalfSpace_iff, mem_powerHalfSpace_iff, real_inner_comm]
  constructor <;> intro h <;> linarith

/-- Compatibility between `Metric.openLaguerreHalfSpace` and `Metric.openPowerHalfSpace`. -/
theorem openLaguerreHalfSpace_eq_openPowerHalfSpace (p q : E × ℝ) :
    openLaguerreHalfSpace p q = openPowerHalfSpace p.1 (-p.2) q.1 (-q.2) := by
  ext y; simp only [mem_openLaguerreHalfSpace_iff, mem_openPowerHalfSpace_iff, real_inner_comm]
  constructor <;> intro h <;> linarith

/-- Every closed Laguerre cell in a real inner product space is convex. -/
theorem convex_laguerreCell (S : Set (E × ℝ)) (p : E × ℝ) : Convex ℝ (laguerreCell S p) :=
  laguerreCell_eq_biInter_laguerreHalfSpace S p ▸ convex_iInter₂ fun _ _ ↦
    convex_laguerreHalfSpace p _

/-- Every open Laguerre cell in a real inner product space is convex. -/
theorem convex_openLaguerreCell (S : Set (E × ℝ)) (p : E × ℝ) : Convex ℝ (openLaguerreCell S p) :=
  openLaguerreCell_eq_biInter_openLaguerreHalfSpace S p ▸ convex_iInter₂ fun q _ ↦
    convex_openLaguerreHalfSpace p q

/-- The affine-power transformation on `E × ℝ` with scale `lam`, shift `c`, and weight `z`. -/
def laguerreTransform (lam : ℝ) (c : E) (z : ℝ) (p : E × ℝ) : E × ℝ :=
  (lam • p.1 + c, lam * p.2 - lam * (lam - 1) * ‖p.1‖ ^ 2 - 2 * lam * ⟪p.1, c⟫ + z)

/-- Definitional equality for `Metric.laguerreTransform`. -/
lemma laguerreTransform_def (lam : ℝ) (c : E) (z : ℝ) : laguerreTransform lam c z = fun p ↦
    (lam • p.1 + c, lam * p.2 - lam * (lam - 1) * ‖p.1‖ ^ 2 - 2 * lam * ⟪p.1, c⟫ + z) := rfl

/-- Pointwise evaluation of `Metric.laguerreTransform`. -/
@[simp, grind =] lemma laguerreTransform_apply (lam : ℝ) (c : E) (z : ℝ) (p : E × ℝ) :
    laguerreTransform lam c z p =
      (lam • p.1 + c, lam * p.2 - lam * (lam - 1) * ‖p.1‖ ^ 2 - 2 * lam * ⟪p.1, c⟫ + z) := rfl

/-- Parameters `(1, 0, 0)` act as the identity on weighted sites. -/
lemma laguerreTransform_one_zero (p : E × ℝ) :
    laguerreTransform 1 (0 : E) 0 p = p := by ext <;> simp

/-- Exact power-distance identity under `Metric.laguerreTransform`. -/
theorem laguerreWeightPower_laguerreTransform (lam : ℝ) (c : E) (z : ℝ) (y : E) (p : E × ℝ) :
    laguerreWeightPower y (laguerreTransform lam c z p) =
      lam * laguerreWeightPower y p + ‖y - c‖ ^ 2 - lam * ‖y‖ ^ 2 + z := by
  simp only [laguerreWeightPower_apply, laguerreTransform_apply]
  rw [show y - (lam • p.1 + c) = (y - c) - lam • p.1 by abel, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left,
    inner_smul_right, inner_smul_right, real_inner_comm c p.1]; ring

/-- For `0 < lam`, `Metric.laguerreTransform lam c z` preserves `≤` power comparisons. -/
theorem laguerreWeightPower_laguerreTransform_le_iff {lam : ℝ} (hlam : 0 < lam) (c : E) (z : ℝ)
    (y : E) (p q : E × ℝ) : laguerreWeightPower y (laguerreTransform lam c z p) ≤
      laguerreWeightPower y (laguerreTransform lam c z q) ↔
      laguerreWeightPower y p ≤ laguerreWeightPower y q := by
  rw [laguerreWeightPower_laguerreTransform, laguerreWeightPower_laguerreTransform]
  simp only [add_le_add_iff_right, sub_le_sub_iff_right, mul_le_mul_iff_of_pos_left hlam]

/-- For `0 < lam`, `Metric.laguerreTransform lam c z` preserves `<` power comparisons. -/
theorem laguerreWeightPower_laguerreTransform_lt_iff {lam : ℝ} (hlam : 0 < lam) (c : E) (z : ℝ)
    (y : E) (p q : E × ℝ) : laguerreWeightPower y (laguerreTransform lam c z p) <
      laguerreWeightPower y (laguerreTransform lam c z q) ↔
      laguerreWeightPower y p < laguerreWeightPower y q := by
  rw [laguerreWeightPower_laguerreTransform, laguerreWeightPower_laguerreTransform]
  simp only [add_lt_add_iff_right, sub_lt_sub_iff_right, mul_lt_mul_iff_of_pos_left hlam]

/-- Composition law for `Metric.laguerreTransform`. -/
theorem laguerreTransform_comp (lam₁ lam₂ : ℝ) (c₁ c₂ : E) (z₁ z₂ : ℝ) (p : E × ℝ) :
    laguerreTransform lam₁ c₁ z₁ (laguerreTransform lam₂ c₂ z₂ p) =
      laguerreTransform (lam₁ * lam₂) (lam₁ • c₂ + c₁)
        (lam₁ * z₂ - lam₁ * (lam₁ - 1) * ‖c₂‖ ^ 2 - 2 * lam₁ * ⟪c₂, c₁⟫ + z₁) p := by
  ext
  · simp [smul_add, smul_smul, add_assoc]
  · simp only [laguerreTransform_apply]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right]; ring

/-- Left inverse identity for `Metric.laguerreTransform` when `lam ≠ 0`. -/
theorem laguerreTransform_inv {lam : ℝ} (hlam : lam ≠ 0) (c : E) (z : ℝ) (p : E × ℝ) :
    laguerreTransform lam⁻¹ (-lam⁻¹ • c) (-lam⁻¹ * z - (lam⁻¹ + lam⁻¹ ^ 2) * ‖c‖ ^ 2)
      (laguerreTransform lam c z p) = p := by
  rw [laguerreTransform_comp, inv_mul_cancel₀ hlam]; ext <;> simp [neg_smul, inner_smul_right]; ring

/-- Right inverse identity for `Metric.laguerreTransform` when `lam ≠ 0`. -/
theorem laguerreTransform_right_inv {lam : ℝ} (hlam : lam ≠ 0) (c : E) (z : ℝ) (p : E × ℝ) :
    laguerreTransform lam c z (laguerreTransform lam⁻¹ (-lam⁻¹ • c)
      (-lam⁻¹ * z - (lam⁻¹ + lam⁻¹ ^ 2) * ‖c‖ ^ 2) p) = p := by
  rw [laguerreTransform_comp, mul_inv_cancel₀ hlam]; ext <;>
    simp [smul_smul, hlam, norm_smul, real_inner_smul_left, mul_pow]; field_simp [hlam]; ring

/-- When `c = 0`, the inverse parameters simplify to `(lam⁻¹, 0, -lam⁻¹ * z)`. -/
theorem laguerreTransform_inv_zero {lam : ℝ} (hlam : lam ≠ 0) (z : ℝ) (p : E × ℝ) :
    laguerreTransform lam⁻¹ (0 : E) (-lam⁻¹ * z) (laguerreTransform lam 0 z p) = p := by
  simpa using laguerreTransform_inv hlam (0 : E) z p

/-- Partial inverse recovering `p` up to weight shift `(lam⁻¹ + lam⁻¹ ^ 2) * ‖c‖ ^ 2`. -/
theorem laguerreTransform_inv_shift {lam : ℝ} (hlam : lam ≠ 0) (c : E) (z : ℝ) (p : E × ℝ) :
    laguerreTransform lam⁻¹ (-lam⁻¹ • c) (-lam⁻¹ * z) (laguerreTransform lam c z p) =
      (p.1, p.2 + (lam⁻¹ + lam⁻¹ ^ 2) * ‖c‖ ^ 2) := by
  rw [laguerreTransform_comp, inv_mul_cancel₀ hlam]; ext <;> simp [neg_smul, inner_smul_right]; ring

/-- Injectivity of `Metric.laguerreTransform lam c z` for `lam ≠ 0`. -/
theorem laguerreTransform_injective {lam : ℝ} (hlam : lam ≠ 0) (c : E) (z : ℝ) :
    Function.Injective (laguerreTransform lam c z) :=
  LeftInverse.injective (laguerreTransform_inv hlam c z)

/-- Surjectivity of `Metric.laguerreTransform lam c z` for `lam ≠ 0`. -/
theorem laguerreTransform_surjective {lam : ℝ} (hlam : lam ≠ 0) (c : E) (z : ℝ) :
    Function.Surjective (laguerreTransform lam c z) :=
  RightInverse.surjective (laguerreTransform_right_inv hlam c z)

/-- Forward affine-power invariance of closed Laguerre cells for `0 < lam`. -/
theorem laguerreCell_image_laguerreTransform {lam : ℝ} (hlam : 0 < lam) (c : E) (z : ℝ)
    (S : Set (E × ℝ)) (p : E × ℝ) : laguerreCell (laguerreTransform lam c z '' S)
      (laguerreTransform lam c z p) = laguerreCell S p := by
  ext y; simp only [mem_laguerreCell_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, laguerreWeightPower_laguerreTransform_le_iff hlam]

/-- Forward affine-power invariance of open Laguerre cells for `0 < lam`. -/
theorem openLaguerreCell_image_laguerreTransform {lam : ℝ} (hlam : 0 < lam) (c : E) (z : ℝ)
    (S : Set (E × ℝ)) (p : E × ℝ) : openLaguerreCell (laguerreTransform lam c z '' S)
      (laguerreTransform lam c z p) = openLaguerreCell S p := by
  ext y; simp only [mem_openLaguerreCell_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, (laguerreTransform_injective hlam.ne' c z).ne_iff,
    laguerreWeightPower_laguerreTransform_lt_iff hlam]

/-- Forward affine-power invariance of Laguerre diagrams for `0 < lam`. -/
theorem laguerreDiagram_image_laguerreTransform {lam : ℝ} (hlam : 0 < lam) (c : E) (z : ℝ)
    (S : Set (E × ℝ)) : laguerreDiagram (laguerreTransform lam c z '' S) = laguerreDiagram S := by
  ext; simp only [mem_laguerreDiagram_iff, mem_image, exists_exists_and_eq_and,
    laguerreCell_image_laguerreTransform hlam]

/-- **Cell-in-ball inclusion** under a `(3 / 4)`-cosine cone covering around `p`. -/
theorem laguerreCell_subset_ball_of_coneCover {S : Set (E × ℝ)} {p : E × ℝ} {z R : ℝ}
    {ι : Type*} (hz : 0 ≤ z) (hp2 : 0 ≤ p.2) (C : ι → Set E) (hcov : (⋃ j, C j) = Set.univ)
    (hang : ∀ j, ∀ u ∈ C j, ∀ v ∈ C j, (3 / 4 : ℝ) * ‖u‖ * ‖v‖ ≤ ⟪u, v⟫)
    (hS : ∀ j, ∃ q ∈ S, q.2 ≤ z ∧ 2 * Real.sqrt z < ‖q.1 - p.1‖ ∧ ‖q.1 - p.1‖ < R ∧
      q.1 - p.1 ∈ C j) : laguerreCell S p ⊆ Metric.ball p.1 R := by
  intro y hy; obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (y - p.1))
  obtain ⟨q, hqS, _, _, hq_hi, hqC⟩ := hS j
  have hpow := hy q hqS; simp only [laguerreWeightPower_apply] at hpow
  rw [show y - q.1 = (y - p.1) - (q.1 - p.1) by abel, norm_sub_sq_real, norm_sub_sq_real,
    norm_sub_sq_real] at hpow
  refine Metric.mem_ball.mpr (dist_eq_norm y p.1 ▸ lt_trans (lt_of_mul_lt_mul_right ?_
    (norm_nonneg (q.1 - p.1))) hq_hi)
  nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg z, hang j (y - p.1) hj (q.1 - p.1) hqC]
end InnerProductSpace

section StdConeFamily
/-- Index type `(axis, sign, cell)` for the hypercube-face grid cone decomposition of
`EuclideanSpace ℝ (Fin d)` with `4 * d + 1` subdivisions per transverse coordinate. -/
abbrev StdConeIdx (d : ℕ) := Σ axis : Fin d, Bool × ({i : Fin d // i ≠ axis} → Fin (4 * d + 1))

/-- Sign multiplier `±1` associated with a boolean orientation bit. -/
def coneSign (s : Bool) : ℝ := if s then 1 else -1

@[simp] private lemma coneSign_sq (s : Bool) : coneSign s ^ 2 = 1 := by cases s <;> simp [coneSign]

private lemma abs_coneSign (s : Bool) : |coneSign s| = 1 := by cases s <;> norm_num [coneSign]

/-- Lower endpoint of the `t`-th uniform subinterval of `[-1, 1]` with `4 * d + 1` subdivisions. -/
def coneIntervalLo (d : ℕ) (t : Fin (4 * d + 1)) : ℝ := -1 + 2 * (t : ℝ) / ((4 * d + 1 : ℕ) : ℝ)

/-- Upper endpoint of the `t`-th uniform subinterval of `[-1, 1]` with `4 * d + 1` subdivisions. -/
def coneIntervalHi (d : ℕ) (t : Fin (4 * d + 1)) : ℝ :=
  -1 + 2 * ((t : ℝ) + 1) / ((4 * d + 1 : ℕ) : ℝ)

private lemma exists_coneInterval_mem {d : ℕ} {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ∃ t : Fin (4 * d + 1), u ∈ Icc (coneIntervalLo d t) (coneIntervalHi d t) := by
  have hN : (0 : ℝ) < (4 * d + 1 : ℕ) := by positivity
  let s := (u + 1) / 2 * ((4 * d + 1 : ℕ) : ℝ)
  have hs : 0 ≤ s := mul_nonneg (div_nonneg (by linarith [hu.1]) zero_le_two) hN.le
  set k := min ⌊s⌋₊ (4 * d)
  have hk : (k : ℝ) ≤ s := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hs)
  have hhi : s ≤ (k : ℝ) + 1 := (le_or_gt ⌊s⌋₊ (4 * d)).elim
    (fun h ↦ by simp only [k, min_eq_left h]; exact (Nat.lt_floor_add_one s).le)
    fun h ↦ by simp only [k, min_eq_right h.le]; dsimp [s]; push_cast at hN ⊢; nlinarith [hu.2, hN]
  refine ⟨⟨k, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_, ?_⟩ <;>
    [rw [coneIntervalLo, ← sub_nonneg]; rw [coneIntervalHi, ← sub_nonneg]] <;>
    { dsimp [s] at hk hhi; field_simp [hN.ne']; linarith }

private lemma coneInterval_Ioo_disjoint {d : ℕ} {t₁ t₂ : Fin (4 * d + 1)} (hne : t₁ ≠ t₂) :
    Disjoint (Ioo (coneIntervalLo d t₁) (coneIntervalHi d t₁))
      (Ioo (coneIntervalLo d t₂) (coneIntervalHi d t₂)) := by
  wlog h : t₁.val < t₂.val
  · exact (this hne.symm ((Fin.val_ne_of_ne hne).lt_or_gt.resolve_left h)).symm
  have : coneIntervalHi d t₁ ≤ coneIntervalLo d t₂ := by
    simp only [coneIntervalHi, coneIntervalLo]; gcongr; exact_mod_cast h
  exact Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]

/-- Explicit finite hypercube-face grid cone decomposition of `EuclideanSpace ℝ (Fin d)`. -/
def stdConeFamily (d : ℕ) (j : StdConeIdx d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ coneSign j.2.1 * x j.1 ∧ ∀ (i : Fin d) (hi : i ≠ j.1),
    coneIntervalLo d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1) ≤ x i ∧
      x i ≤ coneIntervalHi d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1)}

/-- Definitional equality for `Metric.stdConeFamily`. -/
lemma stdConeFamily_def (d : ℕ) (j : StdConeIdx d) : stdConeFamily d j =
    {x | 0 ≤ coneSign j.2.1 * x j.1 ∧ ∀ (i : Fin d) (hi : i ≠ j.1),
      coneIntervalLo d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1) ≤ x i ∧
        x i ≤ coneIntervalHi d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1)} := rfl

/-- Membership characterization for `Metric.stdConeFamily`. -/
@[simp, grind =] lemma mem_stdConeFamily_iff {d : ℕ} {j : StdConeIdx d}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ stdConeFamily d j ↔
      0 ≤ coneSign j.2.1 * x j.1 ∧ ∀ (i : Fin d) (hi : i ≠ j.1),
        coneIntervalLo d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1) ≤ x i ∧
          x i ≤ coneIntervalHi d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1) := .rfl

/-- The origin belongs to every cone of `Metric.stdConeFamily d`. -/
lemma zero_mem_stdConeFamily (d : ℕ) (j : StdConeIdx d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ stdConeFamily d j := by simp

/-- Each cone of `Metric.stdConeFamily d` is closed under nonnegative scalar multiplication. -/
lemma smul_mem_stdConeFamily {d : ℕ} {j : StdConeIdx d} {c : ℝ} (hc : 0 ≤ c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stdConeFamily d j) : c • x ∈ stdConeFamily d j := by
  refine ⟨by simpa [mul_left_comm] using mul_nonneg hc hx.1, fun i hi ↦ ?_⟩
  have h := hx.2 i hi; simp only [PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

/-- Every cone in `Metric.stdConeFamily d` is closed. -/
theorem isClosed_stdConeFamily (d : ℕ) (j : StdConeIdx d) : IsClosed (stdConeFamily d j) := by
  simp only [stdConeFamily_def, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))

/-- Every cone in `Metric.stdConeFamily d` is Borel measurable. -/
theorem measurableSet_stdConeFamily (d : ℕ) (j : StdConeIdx d) :
    MeasurableSet (stdConeFamily d j) := (isClosed_stdConeFamily d j).measurableSet

/-- Every cone in `Metric.stdConeFamily d` is convex. -/
theorem convex_stdConeFamily (d : ℕ) (j : StdConeIdx d) : Convex ℝ (stdConeFamily d j) := by
  intro x hx y hy a b ha hb _; simp only [mem_stdConeFamily_iff, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨by nlinarith, fun i hi ↦ ⟨by nlinarith [hx.2 i hi, hy.2 i hi],
    by nlinarith [hx.2 i hi, hy.2 i hi]⟩⟩

/-- For `1 ≤ d`, the cones of `Metric.stdConeFamily d` cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_stdConeFamily {d : ℕ} (hd : 1 ≤ d) :
    (⋃ j : StdConeIdx d, stdConeFamily d j) = Set.univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |x i|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases eq_or_ne (x k) 0 with hk0 | hkne
  · have hx0 : x = 0 := by ext i; simpa [hk0] using hk i (Finset.mem_univ i)
    exact ⟨⟨k, true, fun _ ↦ 0⟩, hx0 ▸ zero_mem_stdConeFamily d _⟩
  let s := decide (0 ≤ x k)
  have hM : coneSign s * x k = |x k| := by
    by_cases h : 0 ≤ x k <;> simp [s, h, coneSign, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hMp : 0 < coneSign s * x k := hM.symm ▸ abs_pos.mpr hkne
  choose m hm using fun i : {i : Fin d // i ≠ k} ↦ exists_coneInterval_mem (d := d) <| by
    rw [mem_Icc, le_div_iff₀ hMp, div_le_iff₀ hMp, neg_one_mul, one_mul]
    exact abs_le.mp (hM.symm ▸ hk i.val (Finset.mem_univ i.val))
  exact ⟨⟨k, s, m⟩, hMp.le, fun i hi ↦ by
    simpa [mem_Icc, le_div_iff₀ hMp, div_le_iff₀ hMp] using hm ⟨i, hi⟩⟩

/-- Uniform angle lower bound on each cone of `Metric.stdConeFamily d`. -/
theorem inner_ge_three_fourths_mul_norm_of_mem_stdConeFamily (d : ℕ) (j : StdConeIdx d)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ stdConeFamily d j) (hv : v ∈ stdConeFamily d j) :
    (3 / 4 : ℝ) * ‖u‖ * ‖v‖ ≤ ⟪u, v⟫ := by
  have hzero {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ stdConeFamily d j)
      (hw0 : coneSign j.2.1 * w j.1 = 0) : w = 0 := by
    ext i; rcases eq_or_ne i j.1 with rfl | hik
    · exact (mul_eq_zero.mp hw0).resolve_left (by cases j.2.1 <;> norm_num [coneSign])
    · have hwi := hw.2 i hik; rw [hw0, mul_zero, mul_zero] at hwi; exact le_antisymm hwi.2 hwi.1
  rcases eq_or_lt_of_le hu.1 with ha0 | ha_pos; · simp [hzero hu ha0.symm]
  rcases eq_or_lt_of_le hv.1 with hb0 | hb_pos; · simp [hzero hv hb0.symm]
  set a := coneSign j.2.1 * u j.1; set b := coneSign j.2.1 * v j.1
  have hsq (w : EuclideanSpace ℝ (Fin d)) : (coneSign j.2.1 * w j.1) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [mul_pow, coneSign_sq, one_mul, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j.1)
  have hab : a * b ≤ ‖u‖ * ‖v‖ := mul_le_mul (abs_le_of_sq_le_sq' (hsq u) (norm_nonneg u)).2
    (abs_le_of_sq_le_sq' (hsq v) (norm_nonneg v)).2 hb_pos.le (norm_nonneg u)
  let N : ℝ := ((4 * d + 1 : ℕ) : ℝ)
  have hsum : ‖b • u - a • v‖ ^ 2 ≤ ∑ _ : Fin d, (2 / N * a * b) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rcases eq_or_ne i j.1 with rfl | hik
    · rw [show b * u j.1 - a * v j.1 = 0 by dsimp [a, b]; ring, zero_pow two_ne_zero]; positivity
    · have hw : coneIntervalHi d (j.2.2 ⟨i, hik⟩) - coneIntervalLo d (j.2.2 ⟨i, hik⟩) = 2 / N := by
        simp only [coneIntervalHi, coneIntervalLo, N]; ring
      exact sq_le_sq' (by linarith [mul_le_mul_of_nonneg_left (hu.2 i hik).1 hb_pos.le,
          mul_le_mul_of_nonneg_left (hv.2 i hik).2 ha_pos.le,
          show b * (coneIntervalLo d (j.2.2 ⟨i, hik⟩) * a) -
            a * (coneIntervalHi d (j.2.2 ⟨i, hik⟩) * b) = -(2 / N * a * b) by rw [← hw]; ring])
        (by linarith [mul_le_mul_of_nonneg_left (hu.2 i hik).2 hb_pos.le,
          mul_le_mul_of_nonneg_left (hv.2 i hik).1 ha_pos.le,
          show b * (coneIntervalHi d (j.2.2 ⟨i, hik⟩) * a) -
            a * (coneIntervalLo d (j.2.2 ⟨i, hik⟩) * b) = 2 / N * a * b by rw [← hw]; ring])
  have hc : (∑ _ : Fin d, (2 / N * a * b) ^ 2) = (4 * (d : ℝ) / N ^ 2) * (a ^ 2 * b ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h4d : 4 * (d : ℝ) / N ^ 2 ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).2 (by dsimp [N]; push_cast; nlinarith)
  have hdiff : ‖b • u - a • v‖ ^ 2 ≤ (1 / 2) * a ^ 2 * b ^ 2 := by nlinarith [sq_nonneg (a * b)]
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hb_pos.le,
    Real.norm_of_nonneg ha_pos.le, real_inner_smul_left, real_inner_smul_right] at hdiff
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * (a * b))
  nlinarith [mul_nonneg ha_pos.le hb_pos.le, sq_nonneg (b * ‖u‖ - a * ‖v‖)]

private def openStdCone (d : ℕ) (j : StdConeIdx d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < coneSign j.2.1 * x j.1 ∧ ∀ (i : Fin d) (hi : i ≠ j.1),
    coneIntervalLo d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1) < x i ∧
      x i < coneIntervalHi d (j.2.2 ⟨i, hi⟩) * (coneSign j.2.1 * x j.1)}

private lemma interior_stdConeFamily_eq (d : ℕ) (j : StdConeIdx d) :
    interior (stdConeFamily d j) = openStdCone d j := by
  refine Set.Subset.antisymm ?_ (interior_maximal
    (fun _ hx ↦ ⟨hx.1.le, fun i hi ↦ ⟨(hx.2 i hi).1.le, (hx.2 i hi).2.le⟩⟩) <| by
      simp only [openStdCone, Set.ofPred_and, Set.ofPred_forall]
      exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_iInter_of_finite fun _ ↦
        isOpen_iInter_of_finite fun _ ↦ (isOpen_lt (by fun_prop) (by fun_prop)).inter
          (isOpen_lt (by fun_prop) (by fun_prop))))
  intro x hx; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hxm := mem_stdConeFamily_iff.mp (interior_subset hx)
  have hpert (idx : Fin d) (sgn : ℝ) (hsgn : |sgn| = 1) :
      x + (ε / 2 * sgn) • EuclideanSpace.single idx (1 : ℝ) ∈ stdConeFamily d j :=
    hball (Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        hsgn, mul_one, abs_of_pos hε, abs_two, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hε)
  refine ⟨lt_of_le_of_ne hxm.1 fun h0 ↦ ?_, fun i hi ↦ ⟨lt_of_le_of_ne (hxm.2 i hi).1 fun _ ↦
    by have hy := ((hpert i (-1) (by norm_num)).2 i hi).1; simp [hi.symm] at hy; linarith,
    lt_of_le_of_ne (hxm.2 i hi).2 fun _ ↦
      by have hy := ((hpert i 1 (by norm_num)).2 i hi).2; simp [hi.symm] at hy; linarith⟩⟩
  have hy := (hpert j.1 (-coneSign j.2.1) (by simp [abs_coneSign])).1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte] at hy
  nlinarith [coneSign_sq j.2.1]

/-- The interior of each cone in `Metric.stdConeFamily d` is closed under positive scaling. -/
lemma smul_mem_interior_stdConeFamily {d : ℕ} {j : StdConeIdx d} {c : ℝ} (hc : 0 < c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior (stdConeFamily d j)) :
    c • x ∈ interior (stdConeFamily d j) := by
  rw [interior_stdConeFamily_eq] at hx ⊢
  refine ⟨by simpa [mul_left_comm] using mul_pos hc hx.1, fun i hi ↦ ?_⟩
  have h := hx.2 i hi; simp only [PiLp.smul_apply, smul_eq_mul]; exact ⟨by nlinarith, by nlinarith⟩

/-- The cones of `Metric.stdConeFamily d` have pairwise disjoint interiors. -/
theorem pairwise_disjoint_interior_stdConeFamily (d : ℕ) :
    Pairwise (Disjoint on (fun j : StdConeIdx d ↦ interior (stdConeFamily d j))) := by
  rintro ⟨k₁, s₁, m₁⟩ ⟨k₂, s₂, m₂⟩ hne
  rw [Function.onFun, interior_stdConeFamily_eq, interior_stdConeFamily_eq, Set.disjoint_iff]
  rintro x ⟨hx1, hx2⟩; have hN : (0 : ℝ) < (4 * d + 1 : ℕ) := by positivity
  have hmax (j : StdConeIdx d) (hx : x ∈ openStdCone d j) (i : Fin d) (hi : i ≠ j.1) :
      |x i| < |x j.1| := by
    have hM := hx.1; have hxi := hx.2 i hi
    have hlo : -1 ≤ coneIntervalLo d (j.2.2 ⟨i, hi⟩) := by
      rw [coneIntervalLo, le_add_iff_nonneg_right]; positivity
    have hhi : coneIntervalHi d (j.2.2 ⟨i, hi⟩) ≤ 1 := by
      rw [coneIntervalHi, neg_add_le_iff_le_add, div_le_iff₀ hN]
      exact_mod_cast Nat.mul_le_mul_left 2 (j.2.2 ⟨i, hi⟩).isLt
    rw [show |x j.1| = coneSign j.2.1 * x j.1 by
      rw [← abs_of_pos hM, abs_mul, abs_coneSign, one_mul], abs_lt]
    exact ⟨by nlinarith, by nlinarith⟩
  have hk : k₁ = k₂ := by_contra fun h ↦ ((hmax _ hx1 k₂ (Ne.symm h)).trans (hmax _ hx2 k₁ h)).false
  subst hk; have hs : s₁ = s₂ := by_contra fun _ ↦ by
    have h1 := hx1.1; have h2 := hx2.1; cases s₁ <;> cases s₂ <;> simp_all [coneSign] <;> linarith
  subst hs; have hm : m₁ = m₂ := funext fun ⟨i, hi⟩ ↦ by_contra fun hm_ne ↦ Set.disjoint_left.mp
    (coneInterval_Ioo_disjoint hm_ne)
    ⟨(lt_div_iff₀ hx1.1).mpr (hx1.2 i hi).1, (div_lt_iff₀ hx1.1).mpr (hx1.2 i hi).2⟩
    ⟨(lt_div_iff₀ hx1.1).mpr (hx2.2 i hi).1, (div_lt_iff₀ hx1.1).mpr (hx2.2 i hi).2⟩
  exact hne (by simp [hm])

/-- Every cone of `Metric.stdConeFamily d` has nonempty interior. -/
theorem nonempty_interior_stdConeFamily (d : ℕ) (j : StdConeIdx d) :
    (interior (stdConeFamily d j)).Nonempty := by
  let v₀ : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 _).symm fun i ↦ if hi : i = j.1 then
    coneSign j.2.1 else (coneIntervalLo d (j.2.2 ⟨i, hi⟩) + coneIntervalHi d (j.2.2 ⟨i, hi⟩)) / 2
  have hM : coneSign j.2.1 * v₀ j.1 = 1 := by simp [v₀, ← sq]
  refine ⟨v₀, interior_stdConeFamily_eq d j ▸ ⟨hM.symm ▸ zero_lt_one, fun i hi ↦ ?_⟩⟩
  have hlt : coneIntervalLo d (j.2.2 ⟨i, hi⟩) < coneIntervalHi d (j.2.2 ⟨i, hi⟩) := by
    simp only [coneIntervalLo, coneIntervalHi]; gcongr; linarith
  rw [hM, mul_one, mul_one]; simp only [v₀, hi, ↓reduceDIte, WithLp.equiv_symm_apply]
  exact ⟨by linarith, by linarith⟩

private lemma exists_norm_mem_interior_stdConeFamily {d : ℕ} (j : StdConeIdx d) {r : ℝ}
    (hr : 0 < r) : ∃ v ∈ interior (stdConeFamily d j), ‖v‖ = r := by
  obtain ⟨v₀, hv₀⟩ := nonempty_interior_stdConeFamily d j
  have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [interior_stdConeFamily_eq, h0] at hv₀; simpa [openStdCone] using hv₀.1
  refine ⟨(r / ‖v₀‖) • v₀, smul_mem_interior_stdConeFamily (div_pos hr hpos) hv₀, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_pos hr hpos).le]; field_simp [hpos.ne']

/-- Every nonempty centered annulus intersects `interior (stdConeFamily d j)` in positive volume. -/
theorem volume_annulus_inter_interior_stdConeFamily_pos {d : ℕ} (hd : 1 ≤ d) (j : StdConeIdx d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < volume ((Metric.ball 0 b \ Metric.closedBall 0 a) ∩ interior (stdConeFamily d j)) := by
  obtain ⟨v, hv, hvn⟩ := exists_norm_mem_interior_stdConeFamily j (by linarith : 0 < (a + b) / 2)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).inter isOpen_interior).measure_pos
    volume ⟨v, ?_, hv⟩
  simp only [mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le, hvn]
  exact ⟨by linarith, by linarith⟩

/-- Every nonempty centered annulus intersects `stdConeFamily d j` in positive volume. -/
theorem volume_annulus_inter_stdConeFamily_pos {d : ℕ} (hd : 1 ≤ d) (j : StdConeIdx d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < volume ((Metric.ball 0 b \ Metric.closedBall 0 a) ∩ stdConeFamily d j) :=
  (volume_annulus_inter_interior_stdConeFamily_pos hd j ha hab).trans_le
    (measure_mono (inter_subset_inter_right _ interior_subset))

/-- Specialization of `Metric.laguerreCell_subset_ball_of_coneCover` to `Metric.stdConeFamily d`. -/
theorem laguerreCell_subset_ball_of_stdConeFamily {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d) × ℝ)} {p : EuclideanSpace ℝ (Fin d) × ℝ} {z R : ℝ}
    (hz : 0 ≤ z) (hp2 : 0 ≤ p.2) (hS : ∀ j : StdConeIdx d, ∃ q ∈ S, q.2 ≤ z ∧
      2 * Real.sqrt z < ‖q.1 - p.1‖ ∧ ‖q.1 - p.1‖ < R ∧ q.1 - p.1 ∈ stdConeFamily d j) :
    laguerreCell S p ⊆ Metric.ball p.1 R :=
  laguerreCell_subset_ball_of_coneCover hz hp2 (stdConeFamily d) (iUnion_stdConeFamily hd)
    (fun j _ hu _ hv ↦ inner_ge_three_fourths_mul_norm_of_mem_stdConeFamily d j hu hv) hS

private lemma plane_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma plane_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Non-degenerate evaluation in `ℝ²` exhibiting nonempty and empty Laguerre cells. -/
theorem laguerreCell_plane_witness : let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {(!₂[0, 0], 0), (!₂[2, 0], 0), (!₂[0, 2], 1), (!₂[1, 0], 2)}
    laguerreCell S (!₂[0, 0], 0) = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 1 ∧ y 1 ≤ 5 / 4} ∧
      laguerreCell S (!₂[1, 0], 2) = ∅ ∧ !₂[0, 2] ∈ laguerreCell S (!₂[0, 2], 1) ∧
      {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 1 ∧ y 1 ≤ 5 / 4} ∈ laguerreDiagram S ∧
      ∅ ∉ laguerreDiagram S := by
  intro S; have hc0 : laguerreCell S (!₂[0, 0], 0) = {y | y 0 ≤ 1 ∧ y 1 ≤ 5 / 4} := by
    ext y; rw [laguerreCell_eq_biInter_laguerreHalfSpace]
    simp only [S, mem_iInter, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
      mem_laguerreHalfSpace_iff, plane_inner_eq, plane_norm_sq_eq, mem_ofPred_eq, sub_zero,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  refine ⟨hc0, eq_empty_of_forall_notMem fun y hy ↦ by
      have := hy (!₂[0, 0], 0) (by simp [S]); have := hy (!₂[2, 0], 0) (by simp [S])
      simp [plane_norm_sq_eq, PiLp.sub_apply] at *; linarith,
    fun q hq ↦ by rcases hq with rfl | rfl | rfl | rfl <;>
      simp [laguerreWeightPower_apply, plane_norm_sq_eq, PiLp.sub_apply] <;> norm_num,
    hc0 ▸ laguerreCell_mem_laguerreDiagram (by simp [S]) ⟨0, by simp [hc0]; norm_num⟩,
    fun ⟨_, _, _, hne⟩ ↦ hne.ne_empty rfl⟩

/-- Affine-power invariance and round-trip inversion witness in `ℝ²`. -/
theorem laguerreTransform_plane_witness : let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {(!₂[0, 0], 0), (!₂[2, 0], 0), (!₂[0, 2], 1), (!₂[1, 0], 2)}
    let T := laguerreTransform 2 (!₂[1, -3] : EuclideanSpace ℝ (Fin 2)) 5
    laguerreCell (T '' S) (T (!₂[0, 0], 0)) =
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 1 ∧ y 1 ≤ 5 / 4} ∧
      laguerreDiagram (T '' S) = laguerreDiagram S ∧
      laguerreTransform (2⁻¹ : ℝ) (-(2⁻¹ : ℝ) • (!₂[1, -3] : EuclideanSpace ℝ (Fin 2)))
        (-2⁻¹ * 5 - (2⁻¹ + (2⁻¹ : ℝ) ^ 2) * ‖(!₂[1, -3] : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
        (T (!₂[0, 2], 1)) = (!₂[0, 2], 1) := by
  intro S T
  exact ⟨by rw [laguerreCell_image_laguerreTransform two_pos, laguerreCell_plane_witness.1],
    laguerreDiagram_image_laguerreTransform two_pos _ _ _, laguerreTransform_inv two_ne_zero _ _ _⟩

/-- Ball-in-cell witness in `ℝ²` using `Metric.closedBall_subset_laguerreCell_of_disjoint`. -/
theorem closedBall_subset_plane_witness : let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {(!₂[0, 0], 0), (!₂[2, 0], 0), (!₂[0, 2], 1), (!₂[1, 0], 2)}
    Metric.closedBall (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      laguerreCell S (!₂[0, 0], 0) := by
  intro S
  refine closedBall_subset_laguerreCell_of_disjoint (S := S) (p := (!₂[0, 0], 0)) (r := 1 / 2)
    fun q hq hne hmem ↦ ?_
  rw [mem_laguerreEmptyBallRegion_iff] at hmem
  rcases hmem with ⟨hq2, hdist⟩
  dsimp only [S] at hq
  rcases hq with rfl | rfl | rfl | rfl; · exact hne rfl
  · have : ‖(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[2, 0]‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_two, plane_norm_sq_eq]; simp
    rw [this, add_zero, sub_zero, Real.sqrt_sq (by norm_num)] at hdist; norm_num at hdist
  all_goals norm_num at hq2

/-- Concrete cone-cover cell-in-ball witness in `ℝ²` using `Metric.stdConeFamily 2`. -/
theorem boundedCell_stdConeFamily_plane_witness :
    let p : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 0], 1 / 2)
    let S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := insert p
      {q | ∃ j : StdConeIdx 2, ∃ v ∈ interior (stdConeFamily 2 j), ‖v‖ = 3 ∧ q = (v, 1)}
    laguerreCell S p ⊆ Metric.ball (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) 4 := by
  intro p S; have hp0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> simp
  refine laguerreCell_subset_ball_of_stdConeFamily (by decide) zero_le_one (by norm_num [p])
    fun j ↦ ?_
  obtain ⟨v, hv_int, hv_norm⟩ := exists_norm_mem_interior_stdConeFamily j three_pos
  exact ⟨(_, 1), Or.inr ⟨j, v, hv_int, hv_norm, rfl⟩, le_rfl, by simp [p, hp0, hv_norm]; norm_num,
    by simp [p, hp0, hv_norm]; norm_num, by simpa [p, hp0] using interior_subset hv_int⟩
end StdConeFamily
end Metric
end
