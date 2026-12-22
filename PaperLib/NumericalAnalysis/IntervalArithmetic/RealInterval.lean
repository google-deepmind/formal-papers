module

public import PaperLib.Data.Rat.Interval

import Mathlib.Tactic.Positivity

/-!
# Real Closed Interval Arithmetic

Exact real closed intervals `[lo, hi]` with invariant `lo ≤ hi`, enclosing real numbers via
`NumericalAnalysis.RealInterval.mem`, together with center–radius representations, bridges from
computable rational and integer-scaled intervals (`RatInterval` and `ScaledInterval`), and
sound interval operations (`add`, `neg`, `sub`, `smul`, `mul`, `sq`, `inv?`, `div?`, `sqrt?`,
`sqrtOfNonneg`, `intersect?`, `hull`, `abs`).

## Main declarations

- `NumericalAnalysis.RealInterval`, `NumericalAnalysis.RealInterval.mem`,
  `NumericalAnalysis.RealInterval.mem_lo`, `NumericalAnalysis.RealInterval.mem_hi`,
  `NumericalAnalysis.RealInterval.nonempty`, `NumericalAnalysis.RealInterval.exists_not_mem`,
  `NumericalAnalysis.RealInterval.instNontrivial`, `NumericalAnalysis.RealInterval.mem_of_le`,
  `NumericalAnalysis.RealInterval.mem_Icc_iff`.
- `NumericalAnalysis.RealInterval.mid`, `NumericalAnalysis.RealInterval.rad`,
  `NumericalAnalysis.RealInterval.wid`, `NumericalAnalysis.RealInterval.rad_nonneg`,
  `NumericalAnalysis.RealInterval.wid_nonneg`,
  `NumericalAnalysis.RealInterval.wid_eq_two_mul_rad`,
  `NumericalAnalysis.RealInterval.abs_sub_mid_le_rad`,
  `NumericalAnalysis.RealInterval.mem_iff_abs_sub_mid_le_rad`.
- `NumericalAnalysis.RealInterval.singleton`, `NumericalAnalysis.RealInterval.ofMidRad`,
  `NumericalAnalysis.RealInterval.ofRatInterval`,
  `NumericalAnalysis.RealInterval.ofScaledInterval`,
  `NumericalAnalysis.RealInterval.unitInterval`.
- `NumericalAnalysis.RealInterval.add`, `NumericalAnalysis.RealInterval.neg`,
  `NumericalAnalysis.RealInterval.sub`, `NumericalAnalysis.RealInterval.smul`,
  `NumericalAnalysis.RealInterval.mul`, `NumericalAnalysis.RealInterval.sq`,
  `NumericalAnalysis.RealInterval.inv?`, `NumericalAnalysis.RealInterval.div?`,
  `NumericalAnalysis.RealInterval.sqrtOfNonneg`, `NumericalAnalysis.RealInterval.sqrt?`,
  `NumericalAnalysis.RealInterval.intersect?`, `NumericalAnalysis.RealInterval.hull`,
  `NumericalAnalysis.RealInterval.abs`.

## References

* Jared L. Aurentz, Behnam Hashemi, *The Laurent-Horner method for validated evaluation of
  Chebyshev expansions*, arXiv:2409.14952 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

noncomputable section

/-! ### Core type and membership -/

/-- A nonempty closed real interval `[lo, hi]` with ordering invariant `lo ≤ hi`. -/
@[ext]
structure RealInterval where
  /-- Lower real endpoint. -/
  lo : ℝ
  /-- Upper real endpoint. -/
  hi : ℝ
  /-- Ordering invariant `lo ≤ hi`. -/
  le : lo ≤ hi

namespace RealInterval

/-- Membership predicate: `x ∈ ℝ` belongs to the closed interval `[I.lo, I.hi]`. -/
def mem (I : RealInterval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

/-- Definitional characterization of real-interval membership. -/
theorem mem_def (I : RealInterval) (x : ℝ) : I.mem x ↔ I.lo ≤ x ∧ x ≤ I.hi := Iff.rfl

/-- Simplification of membership for a constructor application `RealInterval.mk`. -/
@[simp, grind =]
lemma mem_mk (lo hi : ℝ) (h : lo ≤ hi) (x : ℝ) :
    (RealInterval.mk lo hi h).mem x ↔ lo ≤ x ∧ x ≤ hi := Iff.rfl

/-- Every interval encloses its lower endpoint. -/
theorem mem_lo (I : RealInterval) : I.mem I.lo := ⟨le_rfl, I.le⟩

/-- Every interval encloses its upper endpoint. -/
theorem mem_hi (I : RealInterval) : I.mem I.hi := ⟨I.le, le_rfl⟩

/-- Non-vacuity: every real closed interval encloses at least one real number. -/
theorem nonempty (I : RealInterval) : ∃ x : ℝ, I.mem x := ⟨I.lo, I.mem_lo⟩

/-- Negative membership witness: every real closed interval excludes some real number. -/
theorem exists_not_mem (I : RealInterval) : ∃ x : ℝ, ¬ I.mem x :=
  ⟨I.hi + 1, fun h ↦ by linarith [h.2]⟩

/-- Degenerate singleton interval `[x, x]`. -/
def singleton (x : ℝ) : RealInterval := ⟨x, x, le_rfl⟩

/-- Lower endpoint of a singleton interval. -/
@[simp]
lemma singleton_lo (x : ℝ) : (singleton x).lo = x := rfl

/-- Upper endpoint of a singleton interval. -/
@[simp]
lemma singleton_hi (x : ℝ) : (singleton x).hi = x := rfl

/-- Membership in a singleton interval `[x, x]` is equality `y = x`. -/
@[simp]
theorem mem_singleton (x y : ℝ) : (singleton x).mem y ↔ y = x :=
  ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- `RealInterval` is nontrivial, witnessed by `[0, 0] ≠ [1, 1]`. -/
instance instNontrivial : Nontrivial RealInterval :=
  ⟨⟨singleton 0, singleton 1, fun h ↦ by
    have hlo := congrArg lo h
    simp at hlo⟩⟩

/-- Interval widening: if `J.lo ≤ I.lo` and `I.hi ≤ J.hi`, then `I` is enclosed by `J`. -/
theorem mem_of_le {I J : RealInterval} {x : ℝ}
    (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) (hx : I.mem x) : J.mem x :=
  ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩

/-- Equivalence between `I.mem x` and `Set.Icc` membership. -/
theorem mem_Icc_iff (I : RealInterval) (x : ℝ) : I.mem x ↔ x ∈ Set.Icc I.lo I.hi := Iff.rfl

/-! ### Midpoint, radius, and width -/

/-- Midpoint `(I.lo + I.hi) / 2` of an interval. -/
def mid (I : RealInterval) : ℝ := (I.lo + I.hi) / 2

/-- Radius `(I.hi - I.lo) / 2` of an interval. -/
def rad (I : RealInterval) : ℝ := (I.hi - I.lo) / 2

/-- Width `I.hi - I.lo` of an interval. -/
def wid (I : RealInterval) : ℝ := I.hi - I.lo

/-- Definitional formula for the interval midpoint. -/
theorem mid_def (I : RealInterval) : I.mid = (I.lo + I.hi) / 2 := rfl

/-- Definitional formula for the interval radius. -/
theorem rad_def (I : RealInterval) : I.rad = (I.hi - I.lo) / 2 := rfl

/-- Definitional formula for the interval width. -/
theorem wid_def (I : RealInterval) : I.wid = I.hi - I.lo := rfl

/-- The radius of any `RealInterval` is nonnegative. -/
theorem rad_nonneg (I : RealInterval) : 0 ≤ I.rad :=
  div_nonneg (sub_nonneg.mpr I.le) (by norm_num)

/-- The width of any `RealInterval` is nonnegative. -/
theorem wid_nonneg (I : RealInterval) : 0 ≤ I.wid :=
  sub_nonneg.mpr I.le

/-- Width equals twice the radius. -/
theorem wid_eq_two_mul_rad (I : RealInterval) : I.wid = 2 * I.rad := by
  rw [wid_def, rad_def]; ring

/-- Lower endpoint expressed as `I.mid - I.rad`. -/
theorem lo_eq_mid_sub_rad (I : RealInterval) : I.lo = I.mid - I.rad := by
  rw [mid_def, rad_def]; ring

/-- Upper endpoint expressed as `I.mid + I.rad`. -/
theorem hi_eq_mid_add_rad (I : RealInterval) : I.hi = I.mid + I.rad := by
  rw [mid_def, rad_def]; ring

/-- Distance from any member of `I` to `I.mid` is at most `I.rad`. -/
theorem abs_sub_mid_le_rad {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    |x - I.mid| ≤ I.rad := by
  rw [abs_sub_le_iff, mem_def] at *
  rw [mid_def, rad_def]
  constructor <;> linarith [hx.1, hx.2]

/-- Characterization of interval membership in center–radius form `|x - I.mid| ≤ I.rad`. -/
theorem mem_iff_abs_sub_mid_le_rad (I : RealInterval) (x : ℝ) :
    I.mem x ↔ |x - I.mid| ≤ I.rad := by
  constructor
  · exact abs_sub_mid_le_rad
  · intro h
    rw [abs_sub_le_iff, mem_def] at *
    rw [mid_def, rad_def] at h
    constructor <;> linarith [h.1, h.2]

/-- Midpoint of a singleton interval. -/
@[simp]
theorem mid_singleton (x : ℝ) : (singleton x).mid = x := by
  rw [mid_def, singleton_lo, singleton_hi]; ring

/-- Radius of a singleton interval. -/
@[simp]
theorem rad_singleton (x : ℝ) : (singleton x).rad = 0 := by
  rw [rad_def, singleton_lo, singleton_hi]; ring

/-- Width of a singleton interval. -/
@[simp]
theorem wid_singleton (x : ℝ) : (singleton x).wid = 0 := by
  rw [wid_def, singleton_lo, singleton_hi]; ring

/-! ### Constructors and bridges -/

/-- Interval `[m - r, m + r]` constructed from midpoint `m` and nonnegative radius `r`. -/
def ofMidRad (m r : ℝ) (hr : 0 ≤ r) : RealInterval := ⟨m - r, m + r, by linarith⟩

/-- Lower endpoint of `ofMidRad`. -/
@[simp]
lemma ofMidRad_lo (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).lo = m - r := rfl

/-- Upper endpoint of `ofMidRad`. -/
@[simp]
lemma ofMidRad_hi (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).hi = m + r := rfl

/-- Midpoint of `ofMidRad`. -/
@[simp]
theorem mid_ofMidRad (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).mid = m := by
  rw [mid_def, ofMidRad_lo, ofMidRad_hi]; ring

/-- Radius of `ofMidRad`. -/
@[simp]
theorem rad_ofMidRad (m r : ℝ) (hr : 0 ≤ r) : (ofMidRad m r hr).rad = r := by
  rw [rad_def, ofMidRad_lo, ofMidRad_hi]; ring

/-- Membership in `ofMidRad m r hr` is equivalent to `|x - m| ≤ r`. -/
theorem mem_ofMidRad_iff (m r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    (ofMidRad m r hr).mem x ↔ |x - m| ≤ r := by
  rw [mem_iff_abs_sub_mid_le_rad, mid_ofMidRad, rad_ofMidRad]

/-- Coercion from an exact rational interval `RatInterval` into `RealInterval`. -/
def ofRatInterval (I : RatInterval) : RealInterval :=
  ⟨I.lo, I.hi, Rat.cast_le.mpr I.le⟩

/-- Lower endpoint of `ofRatInterval`. -/
@[simp]
lemma ofRatInterval_lo (I : RatInterval) : (ofRatInterval I).lo = (I.lo : ℝ) := rfl

/-- Upper endpoint of `ofRatInterval`. -/
@[simp]
lemma ofRatInterval_hi (I : RatInterval) : (ofRatInterval I).hi = (I.hi : ℝ) := rfl

/-- Real membership in `ofRatInterval I` coincides with `RatInterval.mem I`. -/
theorem mem_ofRatInterval (I : RatInterval) (x : ℝ) : (ofRatInterval I).mem x ↔ I.mem x := by
  rw [mem_def, ofRatInterval_lo, ofRatInterval_hi, RatInterval.mem_def]

/-- Coercion from an ordered integer-scaled interval `ScaledInterval` at positive scale `S`. -/
def ofScaledInterval {S : ℕ} (hS : 0 < S) (I : ScaledInterval) (hI : I.lo ≤ I.hi) :
    RealInterval :=
  ⟨(I.lo : ℝ) / S, (I.hi : ℝ) / S,
    div_le_div_of_nonneg_right (Int.cast_le.mpr hI) (Nat.cast_pos.mpr hS).le⟩

/-- Lower endpoint of `ofScaledInterval`. -/
@[simp]
lemma ofScaledInterval_lo {S : ℕ} (hS : 0 < S) (I : ScaledInterval) (hI : I.lo ≤ I.hi) :
    (ofScaledInterval hS I hI).lo = (I.lo : ℝ) / S := rfl

/-- Upper endpoint of `ofScaledInterval`. -/
@[simp]
lemma ofScaledInterval_hi {S : ℕ} (hS : 0 < S) (I : ScaledInterval) (hI : I.lo ≤ I.hi) :
    (ofScaledInterval hS I hI).hi = (I.hi : ℝ) / S := rfl

/-- Real membership in `ofScaledInterval hS I hI` coincides with `ScaledInterval.mem S I`. -/
theorem mem_ofScaledInterval {S : ℕ} (hS : 0 < S) (I : ScaledInterval) (hI : I.lo ≤ I.hi)
    (x : ℝ) : (ofScaledInterval hS I hI).mem x ↔ I.mem S x := by
  rw [mem_def, ofScaledInterval_lo, ofScaledInterval_hi, ScaledInterval.mem_def]

/-- The standard closed unit interval `[-1, 1]`. -/
def unitInterval : RealInterval := ⟨-1, 1, by norm_num⟩

/-- Lower endpoint of `unitInterval`. -/
@[simp]
lemma unitInterval_lo : unitInterval.lo = -1 := rfl

/-- Upper endpoint of `unitInterval`. -/
@[simp]
lemma unitInterval_hi : unitInterval.hi = 1 := rfl

/-- Membership in `unitInterval` is equivalent to `-1 ≤ x ∧ x ≤ 1`. -/
theorem mem_unitInterval_iff (x : ℝ) : unitInterval.mem x ↔ -1 ≤ x ∧ x ≤ 1 := Iff.rfl

/-- Membership in `unitInterval` is equivalent to `|x| ≤ 1`. -/
theorem mem_unitInterval_iff_abs (x : ℝ) : unitInterval.mem x ↔ |x| ≤ 1 := by
  rw [mem_unitInterval_iff, abs_le]

/-- Midpoint of `unitInterval`. -/
@[simp]
theorem mid_unitInterval : unitInterval.mid = 0 := by
  rw [mid_def, unitInterval_lo, unitInterval_hi]; norm_num

/-- Radius of `unitInterval`. -/
@[simp]
theorem rad_unitInterval : unitInterval.rad = 1 := by
  rw [rad_def, unitInterval_lo, unitInterval_hi]; norm_num

/-- Positive non-vacuity witness for `unitInterval`. -/
theorem unitInterval_nonempty : ∃ x : ℝ, unitInterval.mem x := unitInterval.nonempty

/-- Negative membership witness showing `2 ∉ [-1, 1]`. -/
theorem two_not_mem_unitInterval : ¬ unitInterval.mem 2 := by
  rw [mem_unitInterval_iff]; norm_num

/-! ### Private arithmetic helpers -/

private lemma real_mul_mem_corners {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    Min.min (Min.min (a * c) (a * d)) (Min.min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) := by
  have hrow : ∀ t : ℝ, Min.min (t * c) (t * d) ≤ t * y ∧
      t * y ≤ Max.max (t * c) (t * d) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ht),
        le_trans (mul_le_mul_of_nonneg_left hy.2 ht) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ht),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ht) (le_max_left _ _)⟩
  have hcol : Min.min (a * y) (b * y) ≤ x * y ∧ x * y ≤ Max.max (a * y) (b * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  exact ⟨le_trans (min_le_min (hrow a).1 (hrow b).1) hcol.1,
    le_trans hcol.2 (max_le_max (hrow a).2 (hrow b).2)⟩

private lemma abs_mul_sub_mid_le {I J : RealInterval} {a b : ℝ}
    (ha : I.mem a) (hb : J.mem b) :
    |a * b - I.mid * J.mid| ≤ |I.mid| * J.rad + I.rad * |J.mid| + I.rad * J.rad := by
  have ha' : |a - I.mid| ≤ I.rad := abs_sub_mid_le_rad ha
  have hb' : |b - J.mid| ≤ J.rad := abs_sub_mid_le_rad hb
  have hid : a * b - I.mid * J.mid =
      I.mid * (b - J.mid) + (a - I.mid) * J.mid + (a - I.mid) * (b - J.mid) := by ring
  rw [hid]
  calc
    |I.mid * (b - J.mid) + (a - I.mid) * J.mid + (a - I.mid) * (b - J.mid)|
      ≤ |I.mid * (b - J.mid) + (a - I.mid) * J.mid| + |(a - I.mid) * (b - J.mid)| :=
          abs_add_le _ _
    _ ≤ (|I.mid * (b - J.mid)| + |(a - I.mid) * J.mid|) + |(a - I.mid) * (b - J.mid)| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ = |I.mid| * |b - J.mid| + |a - I.mid| * |J.mid| + |a - I.mid| * |b - J.mid| := by
          simp only [abs_mul]
    _ ≤ |I.mid| * J.rad + I.rad * |J.mid| + I.rad * J.rad := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right ha' (abs_nonneg _)
          · exact mul_le_mul ha' hb' (abs_nonneg _) I.rad_nonneg

private lemma dite_some_mk_eq_some_iff {P : Prop} [Decidable P] {lo hi : ℝ}
    (hle : P → lo ≤ hi) (K : RealInterval) :
    (if h : P then some (RealInterval.mk lo hi (hle h)) else none) = some K ↔
      P ∧ K.lo = lo ∧ K.hi = hi := by
  split_ifs with h
  · exact ⟨fun hK ↦ by obtain rfl := Option.some.inj hK; exact ⟨h, rfl, rfl⟩,
      fun ⟨_, hlo, hhi⟩ ↦ congrArg some (RealInterval.ext hlo.symm hhi.symm)⟩
  · exact ⟨fun hK ↦ by simp at hK, fun ⟨h', _⟩ ↦ absurd h' h⟩

/-! ### Interval arithmetic operations -/

/-- Exact Minkowski sum `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : RealInterval) : RealInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩

/-- Lower endpoint of `I.add J`. -/
@[simp]
lemma add_lo (I J : RealInterval) : (I.add J).lo = I.lo + J.lo := rfl

/-- Upper endpoint of `I.add J`. -/
@[simp]
lemma add_hi (I J : RealInterval) : (I.add J).hi = I.hi + J.hi := rfl

/-- Soundness of real interval addition. -/
theorem mem_add {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  rw [mem_def, add_lo, add_hi]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Midpoint of `I.add J`. -/
theorem mid_add (I J : RealInterval) : (I.add J).mid = I.mid + J.mid := by
  rw [mid_def, mid_def, mid_def, add_lo, add_hi]; ring

/-- Radius of `I.add J`. -/
theorem rad_add (I J : RealInterval) : (I.add J).rad = I.rad + J.rad := by
  rw [rad_def, rad_def, rad_def, add_lo, add_hi]; ring

/-- Exact interval negation `-[a, b] = [-b, -a]`. -/
def neg (I : RealInterval) : RealInterval := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩

/-- Lower endpoint of `I.neg`. -/
@[simp]
lemma neg_lo (I : RealInterval) : I.neg.lo = -I.hi := rfl

/-- Upper endpoint of `I.neg`. -/
@[simp]
lemma neg_hi (I : RealInterval) : I.neg.hi = -I.lo := rfl

/-- Soundness of real interval negation. -/
theorem mem_neg {I : RealInterval} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  rw [mem_def, neg_lo, neg_hi]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-- Equivalence characterizing membership in `I.neg`. -/
theorem mem_neg_iff (I : RealInterval) (x : ℝ) : I.neg.mem x ↔ I.mem (-x) := by
  rw [mem_def, neg_lo, neg_hi, mem_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Double negation of an interval is the identity. -/
@[simp]
theorem neg_neg (I : RealInterval) : I.neg.neg = I := by
  ext <;> simp

/-- Midpoint of `I.neg`. -/
theorem mid_neg (I : RealInterval) : I.neg.mid = -I.mid := by
  rw [mid_def, mid_def, neg_lo, neg_hi]; ring

/-- Radius of `I.neg`. -/
theorem rad_neg (I : RealInterval) : I.neg.rad = I.rad := by
  rw [rad_def, rad_def, neg_lo, neg_hi]; ring

/-- Exact interval subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : RealInterval) : RealInterval :=
  ⟨I.lo - J.hi, I.hi - J.lo, sub_le_sub I.le J.le⟩

/-- Lower endpoint of `I.sub J`. -/
@[simp]
lemma sub_lo (I J : RealInterval) : (I.sub J).lo = I.lo - J.hi := rfl

/-- Upper endpoint of `I.sub J`. -/
@[simp]
lemma sub_hi (I J : RealInterval) : (I.sub J).hi = I.hi - J.lo := rfl

/-- Soundness of real interval subtraction. -/
theorem mem_sub {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  rw [mem_def, sub_lo, sub_hi]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- Midpoint of `I.sub J`. -/
theorem mid_sub (I J : RealInterval) : (I.sub J).mid = I.mid - J.mid := by
  rw [mid_def, mid_def, mid_def, sub_lo, sub_hi]; ring

/-- Radius of `I.sub J`. -/
theorem rad_sub (I J : RealInterval) : (I.sub J).rad = I.rad + J.rad := by
  rw [rad_def, rad_def, rad_def, sub_lo, sub_hi]; ring

/-- Exact scalar multiplication `c • [a, b] = [min (c * a) (c * b), max (c * a) (c * b)]`. -/
def smul (c : ℝ) (I : RealInterval) : RealInterval :=
  ⟨Min.min (c * I.lo) (c * I.hi), Max.max (c * I.lo) (c * I.hi), min_le_max⟩

/-- Lower endpoint of `smul c I`. -/
@[simp]
lemma smul_lo (c : ℝ) (I : RealInterval) : (smul c I).lo = Min.min (c * I.lo) (c * I.hi) := rfl

/-- Upper endpoint of `smul c I`. -/
@[simp]
lemma smul_hi (c : ℝ) (I : RealInterval) : (smul c I).hi = Max.max (c * I.lo) (c * I.hi) := rfl

/-- Lower endpoint of `smul c I` for `0 ≤ c`. -/
theorem smul_lo_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : RealInterval) :
    (smul c I).lo = c * I.lo :=
  min_eq_left (mul_le_mul_of_nonneg_left I.le hc)

/-- Upper endpoint of `smul c I` for `0 ≤ c`. -/
theorem smul_hi_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : RealInterval) :
    (smul c I).hi = c * I.hi :=
  max_eq_right (mul_le_mul_of_nonneg_left I.le hc)

/-- Lower endpoint of `smul c I` for `c ≤ 0`. -/
theorem smul_lo_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : RealInterval) :
    (smul c I).lo = c * I.hi :=
  min_eq_right (mul_le_mul_of_nonpos_left I.le hc)

/-- Upper endpoint of `smul c I` for `c ≤ 0`. -/
theorem smul_hi_of_nonpos {c : ℝ} (hc : c ≤ 0) (I : RealInterval) :
    (smul c I).hi = c * I.lo :=
  max_eq_left (mul_le_mul_of_nonpos_left I.le hc)

/-- Soundness of real interval scalar multiplication. -/
theorem mem_smul {c : ℝ} {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (smul c I).mem (c * x) := by
  rcases le_total 0 c with hc | hc
  · rw [mem_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩
  · rw [mem_def, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hc, mul_le_mul_of_nonpos_left hx.1 hc⟩

/-- Midpoint of `smul c I`. -/
theorem mid_smul (c : ℝ) (I : RealInterval) : (smul c I).mid = c * I.mid := by
  rcases le_total 0 c with hc | hc
  · rw [mid_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, mid_def]; ring
  · rw [mid_def, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, mid_def]; ring

/-- Radius of `smul c I`. -/
theorem rad_smul (c : ℝ) (I : RealInterval) : (smul c I).rad = |c| * I.rad := by
  rcases le_total 0 c with hc | hc
  · rw [rad_def, smul_lo_of_nonneg hc, smul_hi_of_nonneg hc, rad_def, abs_of_nonneg hc]; ring
  · rw [rad_def, smul_lo_of_nonpos hc, smul_hi_of_nonpos hc, rad_def, abs_of_nonpos hc]; ring

/-- Exact interval absolute value `{|x| : x ∈ I}`. -/
def abs (I : RealInterval) : RealInterval :=
  ⟨Max.max 0 (Max.max I.lo (-I.hi)), Max.max (-I.lo) I.hi, by
    refine max_le ?_ (max_le (le_trans I.le (le_max_right _ _))
      (le_trans (neg_le_neg I.le) (le_max_left _ _)))
    rcases le_total 0 I.hi with h | h
    · exact le_trans h (le_max_right _ _)
    · exact le_trans (neg_nonneg.mpr (le_trans I.le h)) (le_max_left _ _)⟩

/-- Lower endpoint of `I.abs`. -/
@[simp]
lemma abs_lo (I : RealInterval) : I.abs.lo = Max.max 0 (Max.max I.lo (-I.hi)) := rfl

/-- Upper endpoint of `I.abs`. -/
@[simp]
lemma abs_hi (I : RealInterval) : I.abs.hi = Max.max (-I.lo) I.hi := rfl

/-- Lower endpoint of `I.abs` is always nonnegative. -/
theorem abs_lo_nonneg (I : RealInterval) : 0 ≤ I.abs.lo := by
  rw [abs_lo]; exact le_max_left _ _

/-- Upper endpoint of `I.abs` equals `max |I.lo| |I.hi|`. -/
theorem abs_hi_eq_max_abs (I : RealInterval) : I.abs.hi = Max.max |I.lo| |I.hi| := by
  rw [abs_hi]
  refine le_antisymm ?_ ?_
  · exact max_le (le_trans (neg_le_abs _) (le_max_left _ _))
      (le_trans (le_abs_self _) (le_max_right _ _))
  · refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · exact neg_le.mp (le_max_left _ _)
    · exact le_trans I.le (le_max_right _ _)
    · exact neg_le.mp (le_trans (neg_le_neg I.le) (le_max_left _ _))
    · exact le_max_right _ _

/-- Upper endpoint of `I.abs` equals `|I.mid| + I.rad`. -/
theorem abs_hi_eq_abs_mid_add_rad (I : RealInterval) : I.abs.hi = |I.mid| + I.rad := by
  rw [abs_hi, lo_eq_mid_sub_rad, hi_eq_mid_add_rad]
  have hr : 0 ≤ I.rad := I.rad_nonneg
  rcases le_total 0 I.mid with hm | hm
  · rw [abs_of_nonneg hm, max_eq_right (by linarith)]
  · rw [abs_of_nonpos hm, max_eq_left (by linarith)]; ring

/-- Soundness of real interval absolute value. -/
theorem mem_abs {I : RealInterval} {x : ℝ} (hx : I.mem x) : I.abs.mem |x| := by
  rw [mem_def, abs_lo, abs_hi]
  refine ⟨max_le (abs_nonneg x) (max_le (le_trans hx.1 (le_abs_self x))
    (le_trans (neg_le_neg hx.2) (neg_le_abs x))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hx.1, le_max_left (-I.lo) I.hi]
  · linarith [hx.2, le_max_right (-I.lo) I.hi]

/-- Uniform bound on `|x|` for any member `x ∈ I`. -/
theorem abs_le_of_mem {I : RealInterval} {x : ℝ} (hx : I.mem x) : |x| ≤ I.abs.hi :=
  (mem_abs hx).2

/-- Exact interval multiplication via the four corner products. -/
def mul (I J : RealInterval) : RealInterval :=
  let p₁ := I.lo * J.lo
  let p₂ := I.lo * J.hi
  let p₃ := I.hi * J.lo
  let p₄ := I.hi * J.hi
  ⟨Min.min (Min.min p₁ p₂) (Min.min p₃ p₄), Max.max (Max.max p₁ p₂) (Max.max p₃ p₄),
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _))⟩

/-- Lower endpoint of `I.mul J`. -/
lemma mul_lo (I J : RealInterval) :
    (I.mul J).lo =
      Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi)) (Min.min (I.hi * J.lo) (I.hi * J.hi)) :=
  rfl

/-- Upper endpoint of `I.mul J`. -/
lemma mul_hi (I J : RealInterval) :
    (I.mul J).hi =
      Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi)) (Max.max (I.hi * J.lo) (I.hi * J.hi)) :=
  rfl

/-- Soundness of real interval multiplication. -/
theorem mem_mul {I J : RealInterval} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  rw [mem_def, mul_lo, mul_hi]
  exact real_mul_mem_corners hx hy

/-- Radius bound for real interval multiplication in terms of midpoints and radii. -/
theorem rad_mul_le (I J : RealInterval) :
    (I.mul J).rad ≤ |I.mid| * J.rad + I.rad * |J.mid| + I.rad * J.rad := by
  set R : ℝ := |I.mid| * J.rad + I.rad * |J.mid| + I.rad * J.rad
  have h1 := abs_sub_le_iff.mp (abs_mul_sub_mid_le I.mem_lo J.mem_lo)
  have h2 := abs_sub_le_iff.mp (abs_mul_sub_mid_le I.mem_lo J.mem_hi)
  have h3 := abs_sub_le_iff.mp (abs_mul_sub_mid_le I.mem_hi J.mem_lo)
  have h4 := abs_sub_le_iff.mp (abs_mul_sub_mid_le I.mem_hi J.mem_hi)
  have hlo : I.mid * J.mid - R ≤ (I.mul J).lo := by
    rw [mul_lo]
    exact le_min (le_min (by linarith [h1.2]) (by linarith [h2.2]))
      (le_min (by linarith [h3.2]) (by linarith [h4.2]))
  have hhi : (I.mul J).hi ≤ I.mid * J.mid + R := by
    rw [mul_hi]
    exact max_le (max_le (by linarith [h1.1]) (by linarith [h2.1]))
      (max_le (by linarith [h3.1]) (by linarith [h4.1]))
  rw [rad_def]
  linarith

/-- Coarser radius bound `(I.mul J).rad ≤ I.abs.hi * J.rad + I.rad * J.abs.hi`. -/
theorem rad_mul_le_abs (I J : RealInterval) :
    (I.mul J).rad ≤ I.abs.hi * J.rad + I.rad * J.abs.hi := by
  have hI : I.abs.hi = |I.mid| + I.rad := I.abs_hi_eq_abs_mid_add_rad
  have hJ : J.abs.hi = |J.mid| + J.rad := J.abs_hi_eq_abs_mid_add_rad
  nlinarith [I.rad_mul_le J, I.rad_nonneg, J.rad_nonneg]

/-- Exact interval square `{x ^ 2 : x ∈ I}`, preserving `0` when `0 ∈ I`. -/
def sq (I : RealInterval) : RealInterval :=
  ⟨if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else Min.min (I.lo ^ 2) (I.hi ^ 2),
    Max.max (I.lo ^ 2) (I.hi ^ 2), by
    split_ifs
    · exact le_trans (sq_nonneg I.lo) (le_max_left _ _)
    · exact le_trans (min_le_left _ _) (le_max_left _ _)⟩

/-- Lower endpoint of `I.sq`. -/
lemma sq_lo (I : RealInterval) :
    I.sq.lo = if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else Min.min (I.lo ^ 2) (I.hi ^ 2) := rfl

/-- Upper endpoint of `I.sq`. -/
lemma sq_hi (I : RealInterval) : I.sq.hi = Max.max (I.lo ^ 2) (I.hi ^ 2) := rfl

/-- Lower endpoint of `I.sq` is nonnegative. -/
theorem sq_lo_nonneg (I : RealInterval) : 0 ≤ I.sq.lo := by
  rw [sq_lo]
  split_ifs
  · exact le_rfl
  · exact le_min (sq_nonneg _) (sq_nonneg _)

/-- Soundness of real interval squaring. -/
theorem mem_sq {I : RealInterval} {x : ℝ} (hx : I.mem x) : I.sq.mem (x ^ 2) := by
  rw [mem_def, sq_lo, sq_hi]
  constructor
  · split_ifs with h0
    · exact sq_nonneg x
    · have hcase : 0 < I.lo ∨ I.hi < 0 := by
        by_contra h
        push Not at h
        exact h0 ⟨h.1, h.2⟩
      rcases hcase with hpos | hneg
      · exact le_trans (min_le_left _ _) (pow_le_pow_left₀ hpos.le hx.1 2)
      · refine le_trans (min_le_right _ _) ?_
        rw [← neg_sq I.hi, ← neg_sq x]
        exact pow_le_pow_left₀ (neg_nonneg.mpr hneg.le) (neg_le_neg hx.2) 2
  · rcases le_total 0 x with hx0 | hx0
    · exact le_trans (pow_le_pow_left₀ hx0 hx.2 2) (le_max_right _ _)
    · rw [← neg_sq x, ← neg_sq I.lo]
      exact le_trans (pow_le_pow_left₀ (neg_nonneg.mpr hx0) (neg_le_neg hx.1) 2)
        (le_max_left _ _)

/-- Partial interval reciprocal, returning `some [I.hi⁻¹, I.lo⁻¹]` when `0 ∉ I`. -/
def inv? (I : RealInterval) : Option RealInterval :=
  if h : 0 < I.lo ∨ I.hi < 0 then
    some ⟨I.hi⁻¹, I.lo⁻¹, by
      rcases h with hpos | hneg
      · exact inv_anti₀ hpos I.le
      · exact (inv_le_inv_of_neg hneg (lt_of_le_of_lt I.le hneg)).mpr I.le⟩
  else none

/-- Characterization of when `I.inv?` returns `some K`. -/
theorem inv?_eq_some_iff (I K : RealInterval) :
    I.inv? = some K ↔ (0 < I.lo ∨ I.hi < 0) ∧ K.lo = I.hi⁻¹ ∧ K.hi = I.lo⁻¹ := by
  unfold inv?
  exact dite_some_mk_eq_some_iff _ K

/-- Characterization of when `I.inv?` is defined. -/
theorem inv?_isSome_iff (I : RealInterval) : I.inv?.isSome ↔ 0 < I.lo ∨ I.hi < 0 := by
  unfold inv?
  split_ifs with h <;> simp [h]

/-- Characterization of when `I.inv?` returns `none`. -/
theorem inv?_eq_none_iff (I : RealInterval) : I.inv? = none ↔ I.mem 0 := by
  unfold inv?
  split_ifs with h
  · constructor
    · intro h'
      simp at h'
    · intro hz
      rcases h with hpos | hneg <;> linarith [hz.1, hz.2]
  · constructor
    · intro _
      by_contra hz
      rw [mem_def, not_and_or, not_le, not_le] at hz
      exact h hz
    · intro _
      rfl

/-- Soundness of real interval reciprocal. -/
theorem mem_inv? {I K : RealInterval} {x : ℝ}
    (hK : I.inv? = some K) (hx : I.mem x) : K.mem x⁻¹ := by
  obtain ⟨h, hlo, hhi⟩ := (inv?_eq_some_iff I K).mp hK
  rw [mem_def, hlo, hhi]
  rcases h with hpos | hneg
  · exact ⟨inv_anti₀ (lt_of_lt_of_le hpos hx.1) hx.2, inv_anti₀ hpos hx.1⟩
  · have hx0 : x < 0 := lt_of_le_of_lt hx.2 hneg
    exact ⟨(inv_le_inv_of_neg hneg hx0).mpr hx.2,
      (inv_le_inv_of_neg hx0 (lt_of_le_of_lt hx.1 hx0)).mpr hx.1⟩

/-- Partial interval division `I / J`, defined when `0 ∉ J`. -/
def div? (I J : RealInterval) : Option RealInterval :=
  J.inv?.map (I.mul ·)

/-- Characterization of when `I.div? J` returns `some K`. -/
theorem div?_eq_some_iff (I J K : RealInterval) :
    I.div? J = some K ↔ ∃ Jinv, J.inv? = some Jinv ∧ K = I.mul Jinv := by
  simp [div?, eq_comm]

/-- Characterization of when `I.div? J` is defined. -/
theorem div?_isSome_iff (I J : RealInterval) :
    (I.div? J).isSome ↔ 0 < J.lo ∨ J.hi < 0 := by
  simp [div?, inv?_isSome_iff]

/-- Characterization of when `I.div? J` returns `none`. -/
theorem div?_eq_none_iff (I J : RealInterval) : I.div? J = none ↔ J.mem 0 := by
  simp [div?, inv?_eq_none_iff]

/-- Soundness of real interval division. -/
theorem mem_div? {I J K : RealInterval} {x y : ℝ}
    (hK : I.div? J = some K) (hx : I.mem x) (hy : J.mem y) : K.mem (x / y) := by
  obtain ⟨Jinv, hJinv, rfl⟩ := (div?_eq_some_iff I J K).mp hK
  rw [div_eq_mul_inv]
  exact mem_mul hx (mem_inv? hJinv hy)

/-- Square root of a nonnegative real interval `[I.lo, I.hi]` with `0 ≤ I.lo`. -/
def sqrtOfNonneg (I : RealInterval) (hI : 0 ≤ I.lo) : RealInterval :=
  ⟨Real.sqrt I.lo, Real.sqrt I.hi,
    (Real.sqrt_le_sqrt_iff (le_trans hI I.le)).mpr I.le⟩

/-- Lower endpoint of `I.sqrtOfNonneg hI`. -/
@[simp]
lemma sqrtOfNonneg_lo (I : RealInterval) (hI : 0 ≤ I.lo) :
    (I.sqrtOfNonneg hI).lo = Real.sqrt I.lo := rfl

/-- Upper endpoint of `I.sqrtOfNonneg hI`. -/
@[simp]
lemma sqrtOfNonneg_hi (I : RealInterval) (hI : 0 ≤ I.lo) :
    (I.sqrtOfNonneg hI).hi = Real.sqrt I.hi := rfl

/-- Lower endpoint of `I.sqrtOfNonneg hI` is nonnegative. -/
theorem sqrtOfNonneg_lo_nonneg (I : RealInterval) (hI : 0 ≤ I.lo) :
    0 ≤ (I.sqrtOfNonneg hI).lo :=
  Real.sqrt_nonneg _

/-- Soundness of `sqrtOfNonneg`. -/
theorem mem_sqrtOfNonneg {I : RealInterval} (hI : 0 ≤ I.lo) {x : ℝ} (hx : I.mem x) :
    (I.sqrtOfNonneg hI).mem (Real.sqrt x) := by
  rw [mem_def, sqrtOfNonneg_lo, sqrtOfNonneg_hi]
  exact ⟨Real.sqrt_le_sqrt hx.1, Real.sqrt_le_sqrt hx.2⟩

/-- Partial interval square root, returning `some (I.sqrtOfNonneg h)` when `0 ≤ I.lo`. -/
def sqrt? (I : RealInterval) : Option RealInterval :=
  if h : 0 ≤ I.lo then some (I.sqrtOfNonneg h) else none

/-- Characterization of when `I.sqrt?` returns `some K`. -/
theorem sqrt?_eq_some_iff (I K : RealInterval) :
    I.sqrt? = some K ↔ 0 ≤ I.lo ∧ K.lo = Real.sqrt I.lo ∧ K.hi = Real.sqrt I.hi := by
  unfold sqrt? sqrtOfNonneg
  exact dite_some_mk_eq_some_iff _ K

/-- Characterization of when `I.sqrt?` is defined. -/
theorem sqrt?_isSome_iff (I : RealInterval) : I.sqrt?.isSome ↔ 0 ≤ I.lo := by
  unfold sqrt?
  split_ifs with h <;> simp [h]

/-- Characterization of when `I.sqrt?` returns `none`. -/
theorem sqrt?_eq_none_iff (I : RealInterval) : I.sqrt? = none ↔ I.lo < 0 := by
  unfold sqrt?
  split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- Soundness of partial real interval square root. -/
theorem mem_sqrt? {I K : RealInterval} {x : ℝ}
    (hK : I.sqrt? = some K) (hx : I.mem x) : K.mem (Real.sqrt x) := by
  obtain ⟨h, hlo, hhi⟩ := (sqrt?_eq_some_iff I K).mp hK
  have hmem := mem_sqrtOfNonneg h hx
  rw [mem_def, sqrtOfNonneg_lo, sqrtOfNonneg_hi] at hmem
  rwa [mem_def, hlo, hhi]

/-- Partial interval intersection `[max I.lo J.lo, min I.hi J.hi]`, returning `none` if
disjoint. -/
def intersect? (I J : RealInterval) : Option RealInterval :=
  if h : Max.max I.lo J.lo ≤ Min.min I.hi J.hi then
    some ⟨Max.max I.lo J.lo, Min.min I.hi J.hi, h⟩
  else none

/-- Characterization of when `I.intersect? J` returns `some K`. -/
theorem intersect?_eq_some_iff (I J K : RealInterval) :
    I.intersect? J = some K ↔
      Max.max I.lo J.lo ≤ Min.min I.hi J.hi ∧
        K.lo = Max.max I.lo J.lo ∧ K.hi = Min.min I.hi J.hi := by
  unfold intersect?
  exact dite_some_mk_eq_some_iff (fun h ↦ h) K

/-- Characterization of membership in a nonempty interval intersection `I.intersect? J = some K`. -/
theorem mem_intersect?_iff {I J K : RealInterval} (hK : I.intersect? J = some K) (x : ℝ) :
    K.mem x ↔ I.mem x ∧ J.mem x := by
  obtain ⟨_, hlo, hhi⟩ := (intersect?_eq_some_iff I J K).mp hK
  rw [mem_def, hlo, hhi, mem_def, mem_def, max_le_iff, le_min_iff]
  tauto

/-- Soundness of real interval intersection. -/
theorem mem_intersect? {I J K : RealInterval} {x : ℝ}
    (hK : I.intersect? J = some K) (hxI : I.mem x) (hxJ : J.mem x) : K.mem x :=
  (mem_intersect?_iff hK x).mpr ⟨hxI, hxJ⟩

/-- Characterization of when `I.intersect? J` is nonempty. -/
theorem intersect?_isSome_iff (I J : RealInterval) :
    (I.intersect? J).isSome ↔ Max.max I.lo J.lo ≤ Min.min I.hi J.hi := by
  unfold intersect?
  split_ifs with h <;> simp [h]

/-- Characterization of when `I.intersect? J` returns `none`. -/
theorem intersect?_eq_none_iff (I J : RealInterval) :
    I.intersect? J = none ↔ Min.min I.hi J.hi < Max.max I.lo J.lo := by
  unfold intersect?
  split_ifs with h
  · simp [not_lt_of_ge h]
  · simp [lt_of_not_ge h]

/-- Equivalence between nonemptiness of `I.intersect? J` and existence of a common member. -/
theorem intersect?_isSome_iff_exists_mem (I J : RealInterval) :
    (I.intersect? J).isSome ↔ ∃ x : ℝ, I.mem x ∧ J.mem x := by
  rw [intersect?_isSome_iff]
  constructor
  · intro h
    refine ⟨Max.max I.lo J.lo, ⟨le_max_left _ _, le_trans h (min_le_left _ _)⟩,
      ⟨le_max_right _ _, le_trans h (min_le_right _ _)⟩⟩
  · rintro ⟨x, hxI, hxJ⟩
    exact le_trans (max_le hxI.1 hxJ.1) (le_min hxI.2 hxJ.2)

/-- Existence of the intersection interval whenever `I` and `J` share a real member. -/
theorem exists_intersect?_of_mem {I J : RealInterval} {x : ℝ}
    (hxI : I.mem x) (hxJ : J.mem x) :
    ∃ K : RealInterval, I.intersect? J = some K ∧ K.mem x := by
  have hle : Max.max I.lo J.lo ≤ Min.min I.hi J.hi :=
    le_trans (max_le hxI.1 hxJ.1) (le_min hxI.2 hxJ.2)
  have his : (I.intersect? J).isSome := (intersect?_isSome_iff I J).mpr hle
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp his
  exact ⟨K, hK, mem_intersect? hK hxI hxJ⟩

/-- Intersection does not increase radius relative to the left operand. -/
theorem rad_intersect?_le_left {I J K : RealInterval} (hK : I.intersect? J = some K) :
    K.rad ≤ I.rad := by
  obtain ⟨_, hlo, hhi⟩ := (intersect?_eq_some_iff I J K).mp hK
  rw [rad_def, rad_def, hlo, hhi]
  linarith [le_max_left I.lo J.lo, min_le_left I.hi J.hi]

/-- Intersection does not increase radius relative to the right operand. -/
theorem rad_intersect?_le_right {I J K : RealInterval} (hK : I.intersect? J = some K) :
    K.rad ≤ J.rad := by
  obtain ⟨_, hlo, hhi⟩ := (intersect?_eq_some_iff I J K).mp hK
  rw [rad_def, rad_def, hlo, hhi]
  linarith [le_max_right I.lo J.lo, min_le_right I.hi J.hi]

/-- Interval hull `[min I.lo J.lo, max I.hi J.hi]`, the smallest interval enclosing `I ∪ J`. -/
def hull (I J : RealInterval) : RealInterval :=
  ⟨Min.min I.lo J.lo, Max.max I.hi J.hi,
    le_trans (min_le_left _ _) (le_trans I.le (le_max_left _ _))⟩

/-- Lower endpoint of `I.hull J`. -/
@[simp]
lemma hull_lo (I J : RealInterval) : (I.hull J).lo = Min.min I.lo J.lo := rfl

/-- Upper endpoint of `I.hull J`. -/
@[simp]
lemma hull_hi (I J : RealInterval) : (I.hull J).hi = Max.max I.hi J.hi := rfl

/-- Left enclosure in `I.hull J`. -/
theorem mem_hull_left {I J : RealInterval} {x : ℝ} (hx : I.mem x) : (I.hull J).mem x :=
  mem_of_le (min_le_left _ _) (le_max_left _ _) hx

/-- Right enclosure in `I.hull J`. -/
theorem mem_hull_right {I J : RealInterval} {x : ℝ} (hx : J.mem x) : (I.hull J).mem x :=
  mem_of_le (min_le_right _ _) (le_max_right _ _) hx

/-- Soundness of interval hull for disjunction of memberships. -/
theorem mem_hull {I J : RealInterval} {x : ℝ} (hx : I.mem x ∨ J.mem x) : (I.hull J).mem x :=
  hx.elim mem_hull_left mem_hull_right

/-- Commutativity of interval hull. -/
theorem hull_comm (I J : RealInterval) : I.hull J = J.hull I := by
  ext <;> simp [min_comm, max_comm]

/-- Idempotence of interval hull. -/
@[simp]
theorem hull_self (I : RealInterval) : I.hull I = I := by
  ext <;> simp

end RealInterval

end

end NumericalAnalysis
