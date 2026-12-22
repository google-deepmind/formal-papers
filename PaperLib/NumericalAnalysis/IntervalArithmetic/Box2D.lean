module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Analysis.Convex.Basic

/-!
# Interval Hausdorff Distance, Axis-Aligned 2D Boxes, and Exact Range Intervals

Set-theoretic, metric, and exact-range extensions of `NumericalAnalysis.RealInterval`, together
with two-dimensional closed axis-aligned boxes `NumericalAnalysis.Box2D` and the uniform supremum
norm `NumericalAnalysis.supNormOn2D`, formalized under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.RealInterval.toSet`, `NumericalAnalysis.RealInterval.subset`,
  `NumericalAnalysis.RealInterval.mag`, `NumericalAnalysis.RealInterval.hausdorffDist`,
  `NumericalAnalysis.RealInterval.hausdorffDist_eq_metric`,
  `NumericalAnalysis.RealInterval.ofBddNonempty`,
  `NumericalAnalysis.RealInterval.toSet_ofBddNonempty_of_isConnected_isCompact`,
  `NumericalAnalysis.RealInterval.exactRange1D`.
- `NumericalAnalysis.Box2D`, `NumericalAnalysis.Box2D.toSet`, `NumericalAnalysis.Box2D.mem`,
  `NumericalAnalysis.Box2D.mid`, `NumericalAnalysis.Box2D.rad`, `NumericalAnalysis.Box2D.wid`,
  `NumericalAnalysis.Box2D.subset`, `NumericalAnalysis.Box2D.IsSquare`,
  `NumericalAnalysis.Box2D.ofSquare`, `NumericalAnalysis.Box2D.unitBox`,
  `NumericalAnalysis.RealInterval.exactRange2D`, `NumericalAnalysis.supNormOn2D`,
  `NumericalAnalysis.supNormOn2D_eq_exactRange2D_mag`.
- `NumericalAnalysis.exactRange1D_sq_unitInterval`,
  `NumericalAnalysis.exactRange2D_add_sq_unitBox`,
  `NumericalAnalysis.supNormOn2D_add_sq_unitBox`.

## References

* Bingwei Zhang, Thomas Chen, Kai Hormann, Chee Yap, *Bivariate range functions with superior
  convergence order*, arXiv:2604.14400 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace NumericalAnalysis

noncomputable section

/-! ### Part 1: Set, order, magnitude, and Hausdorff extensions of `RealInterval` -/

namespace RealInterval

/-- Underlying closed real interval `Set.Icc I.lo I.hi` of `I : RealInterval`. -/
def toSet (I : RealInterval) : Set ℝ := Set.Icc I.lo I.hi

theorem toSet_def (I : RealInterval) : I.toSet = Set.Icc I.lo I.hi := by rfl

@[simp, grind =] theorem mem_toSet_iff (I : RealInterval) (x : ℝ) : x ∈ I.toSet ↔ I.mem x :=
  (I.mem_Icc_iff x).symm

/-- Every `RealInterval` has a nonempty underlying set. -/
theorem nonempty_toSet (I : RealInterval) : I.toSet.Nonempty := Set.nonempty_Icc.mpr I.le

/-- The underlying set of any `RealInterval` is compact. -/
theorem isCompact_toSet (I : RealInterval) : IsCompact I.toSet := isCompact_Icc

/-- The underlying set of any `RealInterval` is connected. -/
theorem isConnected_toSet (I : RealInterval) : IsConnected I.toSet := isConnected_Icc I.le

/-- The underlying set of any `RealInterval` is bounded below. -/
theorem bddBelow_toSet (I : RealInterval) : BddBelow I.toSet := bddBelow_Icc

/-- The underlying set of any `RealInterval` is bounded above. -/
theorem bddAbove_toSet (I : RealInterval) : BddAbove I.toSet := bddAbove_Icc

/-- Infimum of `I.toSet` equals the lower endpoint `I.lo`. -/
theorem sInf_toSet (I : RealInterval) : sInf I.toSet = I.lo := csInf_Icc I.le

/-- Supremum of `I.toSet` equals the upper endpoint `I.hi`. -/
theorem sSup_toSet (I : RealInterval) : sSup I.toSet = I.hi := csSup_Icc I.le

/-- Every interval contains its midpoint `I.mid` in `I.toSet`. -/
theorem mem_mid (I : RealInterval) : I.mid ∈ I.toSet := by
  rw [mem_toSet_iff, mem_iff_abs_sub_mid_le_rad, sub_self, abs_zero]
  exact I.rad_nonneg

/-- Set-membership soundness of interval addition `I.add J`. -/
theorem mem_add_toSet {I J : RealInterval} {x y : ℝ} (hx : x ∈ I.toSet) (hy : y ∈ J.toSet) :
    x + y ∈ (I.add J).toSet := by
  rw [mem_toSet_iff] at *; exact mem_add hx hy

/-- Pointwise Minkowski sum `I.toSet + J.toSet` coincides with `(I.add J).toSet`. -/
theorem toSet_add (I J : RealInterval) : I.toSet + J.toSet = (I.add J).toSet := by
  ext z
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ mem_add_toSet hx hy, fun hz ↦ ?_⟩
  rw [mem_toSet_iff, mem_def, add_lo, add_hi] at hz
  refine ⟨Min.min I.hi (z - J.lo), ?_, z - Min.min I.hi (z - J.lo), ?_, add_sub_cancel _ _⟩
  · rw [mem_toSet_iff, mem_def]
    exact ⟨le_min I.le (by linarith [hz.1]), min_le_left _ _⟩
  · rw [mem_toSet_iff, mem_def]
    refine ⟨by linarith [min_le_right I.hi (z - J.lo)], ?_⟩
    rcases le_total I.hi (z - J.lo) with hle | hle
    · rw [min_eq_left hle]; linarith [hz.2]
    · rw [min_eq_right hle]; linarith [J.le]

/-- Endpoint inclusion preorder on `RealInterval`: `J.lo ≤ I.lo ∧ I.hi ≤ J.hi`. -/
def subset (I J : RealInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem subset_def (I J : RealInterval) : I.subset J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := by rfl

@[simp, grind =] theorem subset_iff_toSet (I J : RealInterval) :
    I.subset J ↔ I.toSet ⊆ J.toSet := by
  refine ⟨fun ⟨hlo, hhi⟩ x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_toSet_iff] at *; exact mem_of_le hlo hhi hx
  · have hlo : I.lo ∈ J.toSet := h ((mem_toSet_iff I I.lo).mpr I.mem_lo)
    have hhi : I.hi ∈ J.toSet := h ((mem_toSet_iff I I.hi).mpr I.mem_hi)
    rw [mem_toSet_iff, mem_def] at hlo hhi
    exact ⟨hlo.1, hhi.2⟩

/-- Reflexivity of `RealInterval.subset`. -/
theorem subset_refl (I : RealInterval) : I.subset I := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `RealInterval.subset`. -/
theorem subset_trans {I J K : RealInterval} (hIJ : I.subset J) (hJK : J.subset K) :
    I.subset K :=
  ⟨le_trans hJK.1 hIJ.1, le_trans hIJ.2 hJK.2⟩

/-- Interval width is monotone under `RealInterval.subset`. -/
theorem wid_mono_of_subset {I J : RealInterval} (h : I.subset J) : I.wid ≤ J.wid := by
  rw [subset_def, wid_def, wid_def] at *; linarith [h.1, h.2]

/-- Interval radius is monotone under `RealInterval.subset`. -/
theorem rad_mono_of_subset {I J : RealInterval} (h : I.subset J) : I.rad ≤ J.rad := by
  rw [subset_def, rad_def, rad_def] at *; linarith [h.1, h.2]

/-- Magnitude `max |I.lo| |I.hi|` of a closed real interval `I`. -/
def mag (I : RealInterval) : ℝ := Max.max |I.lo| |I.hi|

theorem mag_def (I : RealInterval) : I.mag = Max.max |I.lo| |I.hi| := by rfl

/-- Magnitude `I.mag` equals the upper endpoint `I.abs.hi` of `I.abs`. -/
theorem mag_eq_abs_hi (I : RealInterval) : I.mag = I.abs.hi := (abs_hi_eq_max_abs I).symm

/-- Interval magnitude is always nonnegative. -/
theorem mag_nonneg (I : RealInterval) : 0 ≤ I.mag := by
  rw [mag_def]; exact le_trans (abs_nonneg I.lo) (le_max_left _ _)

/-- Every member `x ∈ I.toSet` satisfies `|x| ≤ I.mag`. -/
theorem abs_le_mag_of_mem {I : RealInterval} {x : ℝ} (hx : x ∈ I.toSet) : |x| ≤ I.mag := by
  rw [mag_eq_abs_hi]; exact abs_le_of_mem ((mem_toSet_iff I x).mp hx)

/-- Interval width is at most twice the interval magnitude. -/
theorem wid_le_two_mul_mag (I : RealInterval) : I.wid ≤ 2 * I.mag := by
  rw [wid_def, mag_def]
  have hlo : -I.lo ≤ Max.max |I.lo| |I.hi| := le_trans (neg_le_abs I.lo) (le_max_left _ _)
  have hhi : I.hi ≤ Max.max |I.lo| |I.hi| := le_trans (le_abs_self I.hi) (le_max_right _ _)
  linarith

/-- Interval magnitude is monotone under `RealInterval.subset`. -/
theorem mag_mono_of_subset {I J : RealInterval} (h : I.subset J) : I.mag ≤ J.mag := by
  have hsub : I.toSet ⊆ J.toSet := (subset_iff_toSet I J).mp h
  rw [mag_def]
  exact max_le (abs_le_mag_of_mem (hsub ((mem_toSet_iff I I.lo).mpr I.mem_lo)))
    (abs_le_mag_of_mem (hsub ((mem_toSet_iff I I.hi).mpr I.mem_hi)))

@[simp, grind =] theorem mag_singleton (x : ℝ) : (singleton x).mag = |x| := by
  rw [mag_def, singleton_lo, singleton_hi, max_self]

/-- Subadditivity of interval magnitude under interval addition. -/
theorem mag_add_le (I J : RealInterval) : (I.add J).mag ≤ I.mag + J.mag := by
  rw [mag_def, mag_def, mag_def, add_lo, add_hi]
  exact max_le
    (le_trans (abs_add_le I.lo J.lo)
      (add_le_add (le_max_left |I.lo| |I.hi|) (le_max_left |J.lo| |J.hi|)))
    (le_trans (abs_add_le I.hi J.hi)
      (add_le_add (le_max_right |I.lo| |I.hi|) (le_max_right |J.lo| |J.hi|)))

/-- Magnitude of `smul c unitInterval` equals `c` for `0 ≤ c`. -/
theorem mag_smul_unitInterval {c : ℝ} (hc : 0 ≤ c) : (smul c unitInterval).mag = c := by
  rw [mag_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, unitInterval_lo, unitInterval_hi]
  have h1 : |c * -1| = c := by rw [mul_neg_one, abs_neg, abs_of_nonneg hc]
  have h2 : |c * 1| = c := by rw [mul_one, abs_of_nonneg hc]
  rw [h1, h2, max_self]

/-- Width of `smul c unitInterval` equals `2 * c` for `0 ≤ c`. -/
theorem wid_smul_unitInterval {c : ℝ} (hc : 0 ≤ c) : (smul c unitInterval).wid = 2 * c := by
  rw [wid_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, unitInterval_lo, unitInterval_hi]
  ring

/-- Membership in `(smul c unitInterval).toSet` for `0 ≤ c` is equivalent to `|x| ≤ c`. -/
theorem mem_smul_unitInterval_iff {c x : ℝ} (hc : 0 ≤ c) :
    x ∈ (smul c unitInterval).toSet ↔ |x| ≤ c := by
  rw [mem_toSet_iff, mem_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc,
    unitInterval_lo, unitInterval_hi, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Endpoint Hausdorff distance `max |I.lo - J.lo| |I.hi - J.hi|` between closed intervals. -/
def hausdorffDist (I J : RealInterval) : ℝ := Max.max |I.lo - J.lo| |I.hi - J.hi|

theorem hausdorffDist_def (I J : RealInterval) :
    I.hausdorffDist J = Max.max |I.lo - J.lo| |I.hi - J.hi| := by rfl

/-- The Hausdorff distance from an interval to itself is zero. -/
@[simp, grind =] theorem hausdorffDist_self (I : RealInterval) : I.hausdorffDist I = 0 := by
  rw [hausdorffDist_def, sub_self, abs_zero, sub_self, abs_zero, max_self]

/-- Symmetry of `RealInterval.hausdorffDist`. -/
theorem hausdorffDist_comm (I J : RealInterval) : I.hausdorffDist J = J.hausdorffDist I := by
  rw [hausdorffDist_def, hausdorffDist_def, abs_sub_comm I.lo J.lo, abs_sub_comm I.hi J.hi]

/-- Nonnegativity of `RealInterval.hausdorffDist`. -/
theorem hausdorffDist_nonneg (I J : RealInterval) : 0 ≤ I.hausdorffDist J := by
  rw [hausdorffDist_def]; exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Triangle inequality for `RealInterval.hausdorffDist`. -/
theorem hausdorffDist_triangle (I J K : RealInterval) :
    I.hausdorffDist K ≤ I.hausdorffDist J + J.hausdorffDist K := by
  rw [hausdorffDist_def, hausdorffDist_def, hausdorffDist_def]
  exact max_le
    (le_trans (abs_sub_le I.lo J.lo K.lo) (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (abs_sub_le I.hi J.hi K.hi) (add_le_add (le_max_right _ _) (le_max_right _ _)))

private lemma exists_mem_toSet_dist_le (I J : RealInterval) {x : ℝ} (hx : x ∈ I.toSet) :
    ∃ y ∈ J.toSet, dist x y ≤ I.hausdorffDist J := by
  rw [mem_toSet_iff, mem_def] at hx
  refine ⟨Min.min J.hi (Max.max J.lo x), ?_, ?_⟩
  · rw [mem_toSet_iff, mem_def]; exact ⟨le_min J.le (le_max_left _ _), min_le_left _ _⟩
  · rw [Real.dist_eq, hausdorffDist_def]
    rcases lt_or_ge x J.lo with hlt | hge
    · rw [max_eq_left hlt.le, min_eq_right J.le]
      have h1 : |x - J.lo| ≤ |I.lo - J.lo| := by
        rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith [hx.1])]; linarith [hx.1]
      exact le_trans h1 (le_max_left _ _)
    · rcases le_or_gt x J.hi with hle | hgt
      · rw [max_eq_right hge, min_eq_right hle, sub_self, abs_zero]
        exact le_trans (abs_nonneg _) (le_max_left _ _)
      · rw [max_eq_right hge, min_eq_left hgt.le]
        have h2 : |x - J.hi| ≤ |I.hi - J.hi| := by
          rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2]
        exact le_trans h2 (le_max_right _ _)

private lemma lo_sub_lo_le_metric_hausdorffDist (I J : RealInterval) :
    J.lo - I.lo ≤ Metric.hausdorffDist I.toSet J.toSet := by
  have hfin : Metric.hausdorffEDist I.toSet J.toSet ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded I.nonempty_toSet J.nonempty_toSet
      I.isCompact_toSet.isBounded J.isCompact_toSet.isBounded
  refine le_trans ?_
    (Metric.infDist_le_hausdorffDist_of_mem ((mem_toSet_iff I I.lo).mpr I.mem_lo) hfin)
  rw [Metric.le_infDist J.nonempty_toSet]
  intro y hy
  rw [mem_toSet_iff, mem_def] at hy
  rw [Real.dist_eq, abs_sub_comm]
  exact le_trans (by linarith [hy.1] : J.lo - I.lo ≤ y - I.lo) (le_abs_self _)

private lemma hi_sub_hi_le_metric_hausdorffDist (I J : RealInterval) :
    I.hi - J.hi ≤ Metric.hausdorffDist I.toSet J.toSet := by
  have hfin : Metric.hausdorffEDist I.toSet J.toSet ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded I.nonempty_toSet J.nonempty_toSet
      I.isCompact_toSet.isBounded J.isCompact_toSet.isBounded
  refine le_trans ?_
    (Metric.infDist_le_hausdorffDist_of_mem ((mem_toSet_iff I I.hi).mpr I.mem_hi) hfin)
  rw [Metric.le_infDist J.nonempty_toSet]
  intro y hy
  rw [mem_toSet_iff, mem_def] at hy
  rw [Real.dist_eq]
  exact le_trans (by linarith [hy.2] : I.hi - J.hi ≤ I.hi - y) (le_abs_self _)

/-- The endpoint formula `I.hausdorffDist J` coincides with the metric Hausdorff distance
`Metric.hausdorffDist I.toSet J.toSet` between the closed intervals in `ℝ`. -/
theorem hausdorffDist_eq_metric (I J : RealInterval) :
    I.hausdorffDist J = Metric.hausdorffDist I.toSet J.toSet := by
  refine le_antisymm ?_ ?_
  · rw [hausdorffDist_def]
    refine max_le (abs_sub_le_iff.mpr ⟨?_, lo_sub_lo_le_metric_hausdorffDist I J⟩)
      (abs_sub_le_iff.mpr ⟨hi_sub_hi_le_metric_hausdorffDist I J, ?_⟩)
    · rw [Metric.hausdorffDist_comm]; exact lo_sub_lo_le_metric_hausdorffDist J I
    · rw [Metric.hausdorffDist_comm]; exact hi_sub_hi_le_metric_hausdorffDist J I
  · refine Metric.hausdorffDist_le_of_mem_dist (hausdorffDist_nonneg I J)
      (fun x hx ↦ exists_mem_toSet_dist_le I J hx) (fun y hy ↦ ?_)
    rw [hausdorffDist_comm]; exact exists_mem_toSet_dist_le J I hy

/-- Interval hull `[sInf s, sSup s]` of a nonempty bounded set `s : Set ℝ`. -/
def ofBddNonempty (s : Set ℝ) (hne : s.Nonempty) (hlo : BddBelow s) (hhi : BddAbove s) :
    RealInterval :=
  ⟨sInf s, sSup s, by rcases hne with ⟨x, hx⟩; exact le_trans (csInf_le hlo hx) (le_csSup hhi hx)⟩

@[simp] theorem ofBddNonempty_lo (s : Set ℝ) (hne : s.Nonempty) (hlo : BddBelow s)
    (hhi : BddAbove s) : (ofBddNonempty s hne hlo hhi).lo = sInf s := by rfl

@[simp] theorem ofBddNonempty_hi (s : Set ℝ) (hne : s.Nonempty) (hlo : BddBelow s)
    (hhi : BddAbove s) : (ofBddNonempty s hne hlo hhi).hi = sSup s := by rfl

/-- Every nonempty bounded set `s` is contained in `(ofBddNonempty s hne hlo hhi).toSet`. -/
theorem subset_ofBddNonempty {s : Set ℝ} (hne : s.Nonempty)
    (hlo : BddBelow s) (hhi : BddAbove s) : s ⊆ (ofBddNonempty s hne hlo hhi).toSet := by
  intro x hx
  rw [mem_toSet_iff, mem_def, ofBddNonempty_lo, ofBddNonempty_hi]
  exact ⟨csInf_le hlo hx, le_csSup hhi hx⟩

/-- Minimality of `ofBddNonempty`: if `s ⊆ I.toSet`, then
`(ofBddNonempty s hne hlo hhi).subset I`. -/
theorem ofBddNonempty_subset_of_subset {s : Set ℝ} {I : RealInterval}
    {hne : s.Nonempty} {hlo : BddBelow s} {hhi : BddAbove s} (h : s ⊆ I.toSet) :
    (ofBddNonempty s hne hlo hhi).subset I := by
  rw [subset_def, ofBddNonempty_lo, ofBddNonempty_hi]
  exact ⟨le_csInf hne (fun x hx ↦ ((mem_toSet_iff I x).mp (h hx)).1),
    csSup_le hne (fun x hx ↦ ((mem_toSet_iff I x).mp (h hx)).2)⟩

/-- If `s : Set ℝ` is connected and compact, `(ofBddNonempty s hne hlo hhi).toSet` equals `s`. -/
theorem toSet_ofBddNonempty_of_isConnected_isCompact {s : Set ℝ}
    {hne : s.Nonempty} {hlo : BddBelow s} {hhi : BddAbove s}
    (hconn : IsConnected s) (hcomp : IsCompact s) :
    (ofBddNonempty s hne hlo hhi).toSet = s := by
  refine Set.Subset.antisymm ?_ (subset_ofBddNonempty hne hlo hhi)
  rw [toSet_def, ofBddNonempty_lo, ofBddNonempty_hi]
  exact hconn.Icc_subset (hcomp.sInf_mem hne) (hcomp.sSup_mem hne)

/-- Exact closed-interval range `f '' I.toSet` of `f : ℝ → ℝ` continuous on `I.toSet`. -/
def exactRange1D (f : ℝ → ℝ) (I : RealInterval) (hf : ContinuousOn f I.toSet) : RealInterval :=
  ofBddNonempty (f '' I.toSet) (I.nonempty_toSet.image f)
    (I.isCompact_toSet.image_of_continuousOn hf).bddBelow
    (I.isCompact_toSet.image_of_continuousOn hf).bddAbove

@[simp] theorem exactRange1D_lo (f : ℝ → ℝ) (I : RealInterval) (hf : ContinuousOn f I.toSet) :
    (exactRange1D f I hf).lo = sInf (f '' I.toSet) := by rfl

@[simp] theorem exactRange1D_hi (f : ℝ → ℝ) (I : RealInterval) (hf : ContinuousOn f I.toSet) :
    (exactRange1D f I hf).hi = sSup (f '' I.toSet) := by rfl

/-- The underlying set of `exactRange1D f I hf` is the exact image `f '' I.toSet`. -/
@[simp, grind =] theorem exactRange1D_toSet (f : ℝ → ℝ) (I : RealInterval)
    (hf : ContinuousOn f I.toSet) : (exactRange1D f I hf).toSet = f '' I.toSet :=
  toSet_ofBddNonempty_of_isConnected_isCompact (I.isConnected_toSet.image f hf)
    (I.isCompact_toSet.image_of_continuousOn hf)

/-- Every point `x ∈ I.toSet` maps into `(exactRange1D f I hf).toSet`. -/
theorem mem_exactRange1D_of_mem {f : ℝ → ℝ} {I : RealInterval}
    (hf : ContinuousOn f I.toSet) {x : ℝ} (hx : x ∈ I.toSet) :
    f x ∈ (exactRange1D f I hf).toSet := by
  rw [exactRange1D_toSet]; exact Set.mem_image_of_mem f hx

end RealInterval

/-! ### Part 2: Two-dimensional boxes (`Box2D`), exact 2D ranges, and supremum norm -/

/-- An axis-aligned closed rectangle `x × y ⊆ ℝ × ℝ` with closed real interval sides. -/
@[ext]
structure Box2D where
  /-- Horizontal closed real interval side. -/
  x : RealInterval
  /-- Vertical closed real interval side. -/
  y : RealInterval

namespace Box2D

/-- Underlying closed rectangle `B.x.toSet ×ˢ B.y.toSet ⊆ ℝ × ℝ`. -/
def toSet (B : Box2D) : Set (ℝ × ℝ) := B.x.toSet ×ˢ B.y.toSet

/-- Componentwise membership predicate on `Box2D`. -/
def mem (B : Box2D) (p : ℝ × ℝ) : Prop := B.x.mem p.1 ∧ B.y.mem p.2

theorem toSet_def (B : Box2D) : B.toSet = B.x.toSet ×ˢ B.y.toSet := by rfl

theorem mem_def (B : Box2D) (p : ℝ × ℝ) : B.mem p ↔ B.x.mem p.1 ∧ B.y.mem p.2 := by rfl

@[simp, grind =] theorem mem_mk (Ix Iy : RealInterval) (p : ℝ × ℝ) :
    (Box2D.mk Ix Iy).mem p ↔ Ix.mem p.1 ∧ Iy.mem p.2 := by rfl

@[simp, grind =] theorem mem_toSet_iff (B : Box2D) (p : ℝ × ℝ) : p ∈ B.toSet ↔ B.mem p := by
  rw [toSet_def, Set.mem_prod, RealInterval.mem_toSet_iff, RealInterval.mem_toSet_iff, mem_def]

/-- Every `Box2D` has a nonempty underlying set. -/
theorem nonempty_toSet (B : Box2D) : B.toSet.Nonempty :=
  B.x.nonempty_toSet.prod B.y.nonempty_toSet

/-- The underlying set of any `Box2D` is compact. -/
theorem isCompact_toSet (B : Box2D) : IsCompact B.toSet :=
  B.x.isCompact_toSet.prod B.y.isCompact_toSet

/-- The underlying set of any `Box2D` is connected. -/
theorem isConnected_toSet (B : Box2D) : IsConnected B.toSet :=
  B.x.isConnected_toSet.prod B.y.isConnected_toSet

/-- Convexity of `B.toSet` in `ℝ × ℝ`. -/
theorem convex_toSet (B : Box2D) : Convex ℝ B.toSet := by
  rw [toSet_def, RealInterval.toSet_def, RealInterval.toSet_def]
  exact (convex_Icc B.x.lo B.x.hi).prod (convex_Icc B.y.lo B.y.hi)

/-- Midpoint `(B.x.mid, B.y.mid)` of a 2D box `B`. -/
def mid (B : Box2D) : ℝ × ℝ := (B.x.mid, B.y.mid)

/-- Radius pair `(B.x.rad, B.y.rad)` of a 2D box `B`. -/
def rad (B : Box2D) : ℝ × ℝ := (B.x.rad, B.y.rad)

/-- Maximum side width `2 * max B.x.rad B.y.rad` of a 2D box `B`. -/
def wid (B : Box2D) : ℝ := 2 * Max.max B.x.rad B.y.rad

theorem mid_def (B : Box2D) : B.mid = (B.x.mid, B.y.mid) := by rfl

@[simp] theorem mid_fst (B : Box2D) : B.mid.1 = B.x.mid := by rfl

@[simp] theorem mid_snd (B : Box2D) : B.mid.2 = B.y.mid := by rfl

theorem rad_def (B : Box2D) : B.rad = (B.x.rad, B.y.rad) := by rfl

@[simp] theorem rad_fst (B : Box2D) : B.rad.1 = B.x.rad := by rfl

@[simp] theorem rad_snd (B : Box2D) : B.rad.2 = B.y.rad := by rfl

theorem wid_def (B : Box2D) : B.wid = 2 * Max.max B.x.rad B.y.rad := by rfl

/-- Box width equals the maximum of its two coordinate widths `max B.x.wid B.y.wid`. -/
theorem wid_eq_max_wid (B : Box2D) : B.wid = Max.max B.x.wid B.y.wid := by
  rw [wid_def, B.x.wid_eq_two_mul_rad, B.y.wid_eq_two_mul_rad,
    mul_max_of_nonneg B.x.rad B.y.rad (by norm_num)]

/-- The width of any `Box2D` is nonnegative. -/
theorem wid_nonneg (B : Box2D) : 0 ≤ B.wid := by
  rw [wid_eq_max_wid]; exact le_trans B.x.wid_nonneg (le_max_left _ _)

/-- Every 2D box contains its midpoint `B.mid` in `B.toSet`. -/
theorem mem_mid (B : Box2D) : B.mid ∈ B.toSet := by
  rw [toSet_def, mid_def]; exact ⟨B.x.mem_mid, B.y.mem_mid⟩

/-- First-coordinate midpoint deviation bound `|p.1 - B.mid.1| ≤ B.x.rad` for `p ∈ B.toSet`. -/
theorem abs_sub_mid_fst_le {B : Box2D} {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |p.1 - B.mid.1| ≤ B.x.rad := by
  rw [mem_toSet_iff, mem_def] at hp; rw [mid_fst]; exact RealInterval.abs_sub_mid_le_rad hp.1

/-- Second-coordinate midpoint deviation bound `|p.2 - B.mid.2| ≤ B.y.rad` for `p ∈ B.toSet`. -/
theorem abs_sub_mid_snd_le {B : Box2D} {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |p.2 - B.mid.2| ≤ B.y.rad := by
  rw [mem_toSet_iff, mem_def] at hp; rw [mid_snd]; exact RealInterval.abs_sub_mid_le_rad hp.2

/-- Componentwise inclusion preorder on `Box2D`. -/
def subset (B B₀ : Box2D) : Prop := B.x.subset B₀.x ∧ B.y.subset B₀.y

theorem subset_def (B B₀ : Box2D) : B.subset B₀ ↔ B.x.subset B₀.x ∧ B.y.subset B₀.y := by rfl

@[simp, grind =] theorem subset_iff_toSet (B B₀ : Box2D) : B.subset B₀ ↔ B.toSet ⊆ B₀.toSet := by
  rw [subset_def, RealInterval.subset_iff_toSet, RealInterval.subset_iff_toSet,
    toSet_def, toSet_def, Set.prod_subset_prod_iff]
  refine ⟨Or.inl, ?_⟩
  rintro (h | hx | hy)
  · exact h
  · exact False.elim (B.x.nonempty_toSet.ne_empty hx)
  · exact False.elim (B.y.nonempty_toSet.ne_empty hy)

/-- Reflexivity of `Box2D.subset`. -/
theorem subset_refl (B : Box2D) : B.subset B := ⟨B.x.subset_refl, B.y.subset_refl⟩

/-- Transitivity of `Box2D.subset`. -/
theorem subset_trans {B₁ B₂ B₃ : Box2D} (h₁₂ : B₁.subset B₂) (h₂₃ : B₂.subset B₃) :
    B₁.subset B₃ := by
  exact ⟨RealInterval.subset_trans h₁₂.1 h₂₃.1, RealInterval.subset_trans h₁₂.2 h₂₃.2⟩

/-- Box width is monotone under `Box2D.subset`. -/
theorem wid_mono_of_subset {B B₀ : Box2D} (h : B.subset B₀) : B.wid ≤ B₀.wid := by
  rw [subset_def] at h
  rw [wid_eq_max_wid, wid_eq_max_wid]
  exact max_le_max (RealInterval.wid_mono_of_subset h.1) (RealInterval.wid_mono_of_subset h.2)

/-- A 2D box `B` is a square if its coordinate radii are equal (`B.x.rad = B.y.rad`). -/
def IsSquare (B : Box2D) : Prop := B.x.rad = B.y.rad

theorem isSquare_def (B : Box2D) : B.IsSquare ↔ B.x.rad = B.y.rad := by rfl

@[simp, grind =] theorem isSquare_iff (B : Box2D) : B.IsSquare ↔ B.x.rad = B.y.rad := by rfl

/-- Width of a square box `B` equals `2 * B.x.rad`. -/
theorem wid_of_isSquare {B : Box2D} (h : B.IsSquare) : B.wid = 2 * B.x.rad := by
  rw [wid_def, (isSquare_def B).mp h, max_self]

/-- Horizontal radius of a square box `B` equals `B.wid / 2`. -/
theorem rad_eq_wid_div_two_of_isSquare {B : Box2D} (h : B.IsSquare) : B.x.rad = B.wid / 2 := by
  rw [wid_of_isSquare h]; ring

/-- Vertical radius of a square box `B` equals `B.wid / 2`. -/
theorem y_rad_eq_wid_div_two_of_isSquare {B : Box2D} (h : B.IsSquare) : B.y.rad = B.wid / 2 := by
  rw [← (isSquare_def B).mp h]; exact rad_eq_wid_div_two_of_isSquare h

/-- Square 2D box centered at `m` with common side radius `r ≥ 0`. -/
def ofSquare (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : Box2D :=
  ⟨RealInterval.ofMidRad m.1 r hr, RealInterval.ofMidRad m.2 r hr⟩

theorem ofSquare_def (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    ofSquare m r hr = ⟨RealInterval.ofMidRad m.1 r hr, RealInterval.ofMidRad m.2 r hr⟩ := by rfl

@[simp] theorem ofSquare_x (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (ofSquare m r hr).x = RealInterval.ofMidRad m.1 r hr := by rfl

@[simp] theorem ofSquare_y (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (ofSquare m r hr).y = RealInterval.ofMidRad m.2 r hr := by rfl

@[simp] theorem ofSquare_mid (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : (ofSquare m r hr).mid = m := by
  rw [ofSquare_def, mid_def]
  exact Prod.ext (RealInterval.mid_ofMidRad m.1 r hr) (RealInterval.mid_ofMidRad m.2 r hr)

/-- Horizontal radius of `ofSquare m r hr` equals `r`. -/
theorem ofSquare_x_rad (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : (ofSquare m r hr).x.rad = r :=
  RealInterval.rad_ofMidRad m.1 r hr

/-- Vertical radius of `ofSquare m r hr` equals `r`. -/
theorem ofSquare_y_rad (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : (ofSquare m r hr).y.rad = r :=
  RealInterval.rad_ofMidRad m.2 r hr

/-- Every box constructed via `ofSquare` satisfies `IsSquare`. -/
theorem isSquare_ofSquare (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) : (ofSquare m r hr).IsSquare := by
  rw [isSquare_def, ofSquare_x_rad, ofSquare_y_rad]

@[simp] theorem ofSquare_wid (m : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (ofSquare m r hr).wid = 2 * r := by
  rw [wid_of_isSquare (isSquare_ofSquare m r hr), ofSquare_x_rad]

/-- The standard closed unit square `[-1, 1] × [-1, 1]`. -/
def unitBox : Box2D := ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩

theorem unitBox_def : unitBox = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ := by rfl

@[simp] theorem unitBox_x : unitBox.x = RealInterval.unitInterval := by rfl

@[simp] theorem unitBox_y : unitBox.y = RealInterval.unitInterval := by rfl

/-- The standard unit box `[-1, 1] × [-1, 1]` is a square. -/
theorem isSquare_unitBox : unitBox.IsSquare := by rw [isSquare_def, unitBox_x, unitBox_y]

@[simp] theorem unitBox_wid : unitBox.wid = 2 := by
  rw [wid_of_isSquare isSquare_unitBox, unitBox_x, RealInterval.rad_unitInterval, mul_one]

/-- `Box2D` is nontrivial, witnessed by distinct degenerate squares at `(0, 0)` and `(1, 0)`. -/
instance instNontrivial : Nontrivial Box2D :=
  ⟨⟨ofSquare (0, 0) 0 le_rfl, ofSquare (1, 0) 0 le_rfl, fun h ↦ by
    have hmid := congrArg mid h; simp at hmid⟩⟩

end Box2D

/-- Exact closed-interval range `f '' B.toSet` of a bivariate function `f : ℝ × ℝ → ℝ`
continuous on `B.toSet`. -/
def RealInterval.exactRange2D (f : ℝ × ℝ → ℝ) (B : Box2D)
    (hf : ContinuousOn f B.toSet) : RealInterval :=
  RealInterval.ofBddNonempty (f '' B.toSet) (B.nonempty_toSet.image f)
    (B.isCompact_toSet.image_of_continuousOn hf).bddBelow
    (B.isCompact_toSet.image_of_continuousOn hf).bddAbove

@[simp] theorem RealInterval.exactRange2D_lo (f : ℝ × ℝ → ℝ) (B : Box2D)
    (hf : ContinuousOn f B.toSet) :
    (RealInterval.exactRange2D f B hf).lo = sInf (f '' B.toSet) := by rfl

@[simp] theorem RealInterval.exactRange2D_hi (f : ℝ × ℝ → ℝ) (B : Box2D)
    (hf : ContinuousOn f B.toSet) :
    (RealInterval.exactRange2D f B hf).hi = sSup (f '' B.toSet) := by rfl

/-- The underlying set of `RealInterval.exactRange2D f B hf` is the exact image `f '' B.toSet`. -/
@[simp, grind =] theorem RealInterval.exactRange2D_toSet (f : ℝ × ℝ → ℝ) (B : Box2D)
    (hf : ContinuousOn f B.toSet) : (RealInterval.exactRange2D f B hf).toSet = f '' B.toSet :=
  RealInterval.toSet_ofBddNonempty_of_isConnected_isCompact
    (B.isConnected_toSet.image f hf) (B.isCompact_toSet.image_of_continuousOn hf)

/-- Every point `p ∈ B.toSet` maps into `(RealInterval.exactRange2D f B hf).toSet`. -/
theorem RealInterval.mem_exactRange2D_of_mem {f : ℝ × ℝ → ℝ} {B : Box2D}
    (hf : ContinuousOn f B.toSet) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    f p ∈ (RealInterval.exactRange2D f B hf).toSet := by
  rw [RealInterval.exactRange2D_toSet]; exact Set.mem_image_of_mem f hp

/-- Uniform supremum norm `sup_{p ∈ B.toSet} |f p|` of `f : ℝ × ℝ → ℝ` over a 2D box `B`. -/
def supNormOn2D (f : ℝ × ℝ → ℝ) (B : Box2D) : ℝ := sSup ((fun p ↦ |f p|) '' B.toSet)

theorem supNormOn2D_def (f : ℝ × ℝ → ℝ) (B : Box2D) :
    supNormOn2D f B = sSup ((fun p ↦ |f p|) '' B.toSet) := by rfl

/-- For `f` continuous on `B.toSet`, `supNormOn2D f B` equals the magnitude of the exact range
`RealInterval.exactRange2D f B hf`. -/
theorem supNormOn2D_eq_exactRange2D_mag {f : ℝ × ℝ → ℝ} {B : Box2D}
    (hf : ContinuousOn f B.toSet) :
    supNormOn2D f B = (RealInterval.exactRange2D f B hf).mag := by
  rw [supNormOn2D_def]
  set E := RealInterval.exactRange2D f B hf
  have hbdd : BddAbove ((fun p ↦ |f p|) '' B.toSet) :=
    (B.isCompact_toSet.image_of_continuousOn hf.norm).bddAbove
  refine le_antisymm (csSup_le (B.nonempty_toSet.image _) ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact RealInterval.abs_le_mag_of_mem (RealInterval.mem_exactRange2D_of_mem hf hp)
  · rw [RealInterval.mag_def]
    have hlo : E.lo ∈ f '' B.toSet := by
      rw [← RealInterval.exactRange2D_toSet f B hf, RealInterval.mem_toSet_iff]; exact E.mem_lo
    have hhi : E.hi ∈ f '' B.toSet := by
      rw [← RealInterval.exactRange2D_toSet f B hf, RealInterval.mem_toSet_iff]; exact E.mem_hi
    rcases hlo with ⟨p₁, hp₁, hp₁eq⟩
    rcases hhi with ⟨p₂, hp₂, hp₂eq⟩
    exact max_le (hp₁eq ▸ le_csSup hbdd (Set.mem_image_of_mem (fun p ↦ |f p|) hp₁))
      (hp₂eq ▸ le_csSup hbdd (Set.mem_image_of_mem (fun p ↦ |f p|) hp₂))

/-- Nonnegativity of `supNormOn2D f B` for `f` continuous on `B.toSet`. -/
theorem supNormOn2D_nonneg {f : ℝ × ℝ → ℝ} {B : Box2D} (hf : ContinuousOn f B.toSet) :
    0 ≤ supNormOn2D f B := by
  rw [supNormOn2D_eq_exactRange2D_mag hf]; exact (RealInterval.exactRange2D f B hf).mag_nonneg

/-- Pointwise bound `|f p| ≤ supNormOn2D f B` for `f` continuous on `B.toSet` and `p ∈ B.toSet`. -/
theorem abs_le_supNormOn2D {f : ℝ × ℝ → ℝ} {B : Box2D} (hf : ContinuousOn f B.toSet)
    {p : ℝ × ℝ} (hp : p ∈ B.toSet) : |f p| ≤ supNormOn2D f B := by
  rw [supNormOn2D_eq_exactRange2D_mag hf]
  exact RealInterval.abs_le_mag_of_mem (RealInterval.mem_exactRange2D_of_mem hf hp)

/-- Monotonicity of `supNormOn2D` under subbox inclusion `B.subset B₀`. -/
theorem supNormOn2D_mono_of_subset {f : ℝ × ℝ → ℝ} {B B₀ : Box2D}
    (hf : ContinuousOn f B₀.toSet) (hsub : B.subset B₀) :
    supNormOn2D f B ≤ supNormOn2D f B₀ := by
  have hset : B.toSet ⊆ B₀.toSet := (Box2D.subset_iff_toSet B B₀).mp hsub
  have hfB : ContinuousOn f B.toSet := hf.mono hset
  rw [supNormOn2D_eq_exactRange2D_mag hfB, supNormOn2D_eq_exactRange2D_mag hf]
  apply RealInterval.mag_mono_of_subset
  rw [RealInterval.subset_iff_toSet, RealInterval.exactRange2D_toSet,
    RealInterval.exactRange2D_toSet]
  exact Set.image_mono hset

/-! ### Part 3: Concrete exact-range and supremum-norm witnesses -/

/-- Exact range of `x ↦ x ^ 2` on `unitInterval = [-1, 1]` is `[0, 1]`. -/
theorem exactRange1D_sq_unitInterval :
    RealInterval.exactRange1D (fun x ↦ x ^ 2) RealInterval.unitInterval
      (continuous_pow 2).continuousOn = ⟨0, 1, zero_le_one⟩ := by
  set E := RealInterval.exactRange1D (fun x ↦ x ^ 2) RealInterval.unitInterval
    (continuous_pow 2).continuousOn
  have hsub : (fun x : ℝ ↦ x ^ 2) '' RealInterval.unitInterval.toSet ⊆
      (⟨0, 1, zero_le_one⟩ : RealInterval).toSet := by
    rintro _ ⟨x, hx, rfl⟩
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_unitInterval_iff] at hx
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_mk]; dsimp only
    exact ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩
  have h0 : (0 : ℝ) ∈ E.toSet := by
    rw [RealInterval.exactRange1D_toSet]
    exact ⟨0, by rw [RealInterval.mem_toSet_iff, RealInterval.mem_unitInterval_iff]; norm_num,
      by norm_num⟩
  have h1 : (1 : ℝ) ∈ E.toSet := by
    rw [RealInterval.exactRange1D_toSet]
    exact ⟨1, by rw [RealInterval.mem_toSet_iff, RealInterval.mem_unitInterval_iff]; norm_num,
      by norm_num⟩
  have hEsub : E.subset ⟨0, 1, zero_le_one⟩ := by
    rw [RealInterval.subset_iff_toSet, RealInterval.exactRange1D_toSet]; exact hsub
  rw [RealInterval.mem_toSet_iff, RealInterval.mem_def] at h0 h1
  rw [RealInterval.subset_def] at hEsub
  ext <;> dsimp <;> linarith

/-- Exact 2D range of `(x, y) ↦ x + y ^ 2` on `Box2D.unitBox = [-1, 1]^2` is `[-1, 2]`. -/
theorem exactRange2D_add_sq_unitBox :
    RealInterval.exactRange2D (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) Box2D.unitBox
      (by fun_prop) = ⟨-1, 2, by norm_num⟩ := by
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) Box2D.unitBox.toSet := by fun_prop
  set E := RealInterval.exactRange2D (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) Box2D.unitBox hf
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) '' Box2D.unitBox.toSet ⊆
      (⟨-1, 2, by norm_num⟩ : RealInterval).toSet := by
    rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    rw [Box2D.mem_toSet_iff, Box2D.mem_def, Box2D.unitBox_x, Box2D.unitBox_y,
      RealInterval.mem_unitInterval_iff, RealInterval.mem_unitInterval_iff] at hp
    rw [RealInterval.mem_toSet_iff, RealInterval.mem_mk]
    exact ⟨by nlinarith [hp.1.1, sq_nonneg y], by nlinarith [hp.1.2, hp.2.1, hp.2.2]⟩
  have hlo : (-1 : ℝ) ∈ E.toSet := by
    rw [RealInterval.exactRange2D_toSet]; refine ⟨(-1, 0), ?_, by norm_num⟩
    rw [Box2D.mem_toSet_iff, Box2D.mem_def, Box2D.unitBox_x, Box2D.unitBox_y,
      RealInterval.mem_unitInterval_iff, RealInterval.mem_unitInterval_iff]
    norm_num
  have hhi : (2 : ℝ) ∈ E.toSet := by
    rw [RealInterval.exactRange2D_toSet]; refine ⟨(1, 1), ?_, by norm_num⟩
    rw [Box2D.mem_toSet_iff, Box2D.mem_def, Box2D.unitBox_x, Box2D.unitBox_y,
      RealInterval.mem_unitInterval_iff]
    norm_num
  have hEsub : E.subset ⟨-1, 2, by norm_num⟩ := by
    rw [RealInterval.subset_iff_toSet, RealInterval.exactRange2D_toSet]; exact hsub
  rw [RealInterval.mem_toSet_iff, RealInterval.mem_def] at hlo hhi
  rw [RealInterval.subset_def] at hEsub
  ext <;> dsimp <;> linarith

/-- Supremum norm of `(x, y) ↦ x + y ^ 2` on `Box2D.unitBox = [-1, 1]^2` equals `2`. -/
theorem supNormOn2D_add_sq_unitBox :
    supNormOn2D (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) Box2D.unitBox = 2 := by
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 + p.2 ^ 2) Box2D.unitBox.toSet := by fun_prop
  rw [supNormOn2D_eq_exactRange2D_mag hf, exactRange2D_add_sq_unitBox, RealInterval.mag_def]
  norm_num

end

end NumericalAnalysis
