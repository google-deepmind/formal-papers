module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Real Interval Matrices and Modified Midpoint–Radius Splittings

Entrywise real closed interval matrices `IntervalMatrix m n` with lower bound matrix `lo`, upper
bound matrix `hi`, and entrywise invariant `∀ i j, lo i j ≤ hi i j`, together with elementwise
membership, midpoint–radius–width representations, the Deif–Rohn modified midpoint–radius splitting
`modMid` and `modRad`, and symmetric interval matrices `IsSymmetric`.

## Main declarations

- `NumericalAnalysis.IntervalMatrix`, `NumericalAnalysis.IntervalMatrix.entry`,
  `NumericalAnalysis.IntervalMatrix.ofEntry`, `NumericalAnalysis.IntervalMatrix.singleton`,
  `NumericalAnalysis.IntervalMatrix.mem`, `NumericalAnalysis.IntervalMatrix.mem_lo`,
  `NumericalAnalysis.IntervalMatrix.mem_hi`, `NumericalAnalysis.IntervalMatrix.nonempty`,
  `NumericalAnalysis.IntervalMatrix.exists_not_mem`,
  `NumericalAnalysis.IntervalMatrix.instNontrivial`,
  `NumericalAnalysis.IntervalMatrix.mem_of_le`,
  `NumericalAnalysis.IntervalMatrix.abs_le_max_abs_of_mem`.
- `NumericalAnalysis.IntervalMatrix.mid`, `NumericalAnalysis.IntervalMatrix.rad`,
  `NumericalAnalysis.IntervalMatrix.wid`, `NumericalAnalysis.IntervalMatrix.mem_mid`,
  `NumericalAnalysis.IntervalMatrix.abs_sub_mid_le_rad`,
  `NumericalAnalysis.IntervalMatrix.mem_iff_abs_sub_mid_le_rad`,
  `NumericalAnalysis.IntervalMatrix.ofMidRad`.
- `NumericalAnalysis.IntervalMatrix.modMid`, `NumericalAnalysis.IntervalMatrix.modRad`,
  `NumericalAnalysis.IntervalMatrix.modMid_add_diagonal_rad`,
  `NumericalAnalysis.IntervalMatrix.modRad_add_diagonal_rad`,
  `NumericalAnalysis.IntervalMatrix.modRad_add_map_abs_diagonal_rad`.
- `NumericalAnalysis.IntervalMatrix.IsSymmetric`, and symmetry / Hermiticity inheritance for
  `lo`, `hi`, `mid`, `rad`, `wid`, `modMid`, `modRad`, and `hi - lo`.

## References

* Krishan Kumar, Ashutosh Sharma, Gauransh Dingwani, Nikhil Gupta, Vaishnavi Gupta, et al.,
  *INTHOP: A Second-Order Globally Convergent Method for Nonconvex Optimization*,
  arXiv:2510.22342 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

noncomputable section

/-! ### Core type, entry projections, and membership -/

/-- A nonempty entrywise real closed interval matrix `[lo, hi]` with invariant `lo ≤ hi`. -/
@[ext]
structure IntervalMatrix (m n : Type*) where
  /-- Matrix of lower endpoints. -/
  lo : Matrix m n ℝ
  /-- Matrix of upper endpoints. -/
  hi : Matrix m n ℝ
  /-- Entrywise ordering invariant `lo i j ≤ hi i j`. -/
  le : ∀ i j, lo i j ≤ hi i j

namespace IntervalMatrix

section Rect

variable {m n : Type*}

/-- The `(i, j)` entry of an interval matrix as a `RealInterval`. -/
def entry (A : IntervalMatrix m n) (i : m) (j : n) : RealInterval :=
  ⟨A.lo i j, A.hi i j, A.le i j⟩

/-- Definitional expansion of `IntervalMatrix.entry`. -/
theorem entry_def (A : IntervalMatrix m n) (i : m) (j : n) :
    A.entry i j = ⟨A.lo i j, A.hi i j, A.le i j⟩ := rfl

/-- Lower endpoint of `A.entry i j`. -/
@[simp, grind =]
theorem entry_lo (A : IntervalMatrix m n) (i : m) (j : n) : (A.entry i j).lo = A.lo i j := rfl

/-- Upper endpoint of `A.entry i j`. -/
@[simp, grind =]
theorem entry_hi (A : IntervalMatrix m n) (i : m) (j : n) : (A.entry i j).hi = A.hi i j := rfl

/-- Construct an interval matrix from a table of `RealInterval` entries. -/
def ofEntry (f : m → n → RealInterval) : IntervalMatrix m n :=
  ⟨Matrix.of fun i j ↦ (f i j).lo, Matrix.of fun i j ↦ (f i j).hi, fun i j ↦ (f i j).le⟩

/-- Definitional expansion of `IntervalMatrix.ofEntry`. -/
theorem ofEntry_def (f : m → n → RealInterval) :
    ofEntry f =
      ⟨Matrix.of fun i j ↦ (f i j).lo, Matrix.of fun i j ↦ (f i j).hi, fun i j ↦ (f i j).le⟩ :=
  rfl

/-- Lower endpoint matrix of `ofEntry f`. -/
@[simp, grind =]
theorem ofEntry_lo (f : m → n → RealInterval) :
    (ofEntry f).lo = Matrix.of fun i j ↦ (f i j).lo := rfl

/-- Upper endpoint matrix of `ofEntry f`. -/
@[simp, grind =]
theorem ofEntry_hi (f : m → n → RealInterval) :
    (ofEntry f).hi = Matrix.of fun i j ↦ (f i j).hi := rfl

/-- Evaluating an entry of `ofEntry f` recovers `f i j`. -/
@[simp, grind =]
theorem entry_ofEntry (f : m → n → RealInterval) (i : m) (j : n) :
    (ofEntry f).entry i j = f i j := by
  ext <;> simp

/-- Reconstructing an interval matrix from its entries recovers `A`. -/
@[simp, grind =]
theorem ofEntry_entry (A : IntervalMatrix m n) : ofEntry A.entry = A := by
  ext i j <;> simp

/-- Entrywise extensionality for `IntervalMatrix`. -/
theorem ext_entry {A B : IntervalMatrix m n} (h : ∀ i j, A.entry i j = B.entry i j) : A = B := by
  ext i j
  · exact congrArg RealInterval.lo (h i j)
  · exact congrArg RealInterval.hi (h i j)

/-- Degenerate singleton interval matrix `[M, M]`. -/
def singleton (M : Matrix m n ℝ) : IntervalMatrix m n := ⟨M, M, fun _ _ ↦ le_rfl⟩

/-- Definitional expansion of `IntervalMatrix.singleton`. -/
theorem singleton_def (M : Matrix m n ℝ) :
    singleton M = ⟨M, M, fun _ _ ↦ le_rfl⟩ := rfl

/-- Lower endpoint matrix of a singleton interval matrix. -/
@[simp, grind =]
theorem singleton_lo (M : Matrix m n ℝ) : (singleton M).lo = M := rfl

/-- Upper endpoint matrix of a singleton interval matrix. -/
@[simp, grind =]
theorem singleton_hi (M : Matrix m n ℝ) : (singleton M).hi = M := rfl

/-- Each entry of `singleton M` is the singleton interval `[M i j, M i j]`. -/
@[simp, grind =]
theorem entry_singleton (M : Matrix m n ℝ) (i : m) (j : n) :
    (singleton M).entry i j = RealInterval.singleton (M i j) := by
  ext <;> simp

/-- Entrywise membership predicate: `M ∈ [A.lo, A.hi]`. -/
def mem (A : IntervalMatrix m n) (M : Matrix m n ℝ) : Prop :=
  ∀ i j, A.lo i j ≤ M i j ∧ M i j ≤ A.hi i j

/-- Definitional characterization of interval-matrix membership. -/
theorem mem_def (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.mem M ↔ ∀ i j, A.lo i j ≤ M i j ∧ M i j ≤ A.hi i j := Iff.rfl

/-- Simplification of membership for `IntervalMatrix.mk`. -/
@[simp, grind =]
theorem mem_mk (lo hi : Matrix m n ℝ) (hle : ∀ i j, lo i j ≤ hi i j) (M : Matrix m n ℝ) :
    (IntervalMatrix.mk lo hi hle).mem M ↔ ∀ i j, lo i j ≤ M i j ∧ M i j ≤ hi i j := Iff.rfl

/-- Equivalence between matrix membership and entrywise `RealInterval` membership. -/
theorem mem_iff_forall_mem_entry (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.mem M ↔ ∀ i j, (A.entry i j).mem (M i j) := by
  simp [mem_def, RealInterval.mem_def]

/-- Membership in a singleton interval matrix `singleton M` is equality `N = M`. -/
@[simp, grind =]
theorem mem_singleton (M N : Matrix m n ℝ) : (singleton M).mem N ↔ N = M := by
  rw [mem_def, singleton_lo, singleton_hi]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    exact le_antisymm (h i j).2 (h i j).1
  · subst h
    intro i j
    exact ⟨le_rfl, le_rfl⟩

/-- Membership in `ofEntry f` is entrywise membership in `f i j`. -/
@[simp, grind =]
theorem mem_ofEntry (f : m → n → RealInterval) (M : Matrix m n ℝ) :
    (ofEntry f).mem M ↔ ∀ i j, (f i j).mem (M i j) := by
  simp [mem_iff_forall_mem_entry]

/-- Every interval matrix encloses its lower endpoint matrix `A.lo`. -/
theorem mem_lo (A : IntervalMatrix m n) : A.mem A.lo := fun i j ↦ ⟨le_rfl, A.le i j⟩

/-- Every interval matrix encloses its upper endpoint matrix `A.hi`. -/
theorem mem_hi (A : IntervalMatrix m n) : A.mem A.hi := fun i j ↦ ⟨A.le i j, le_rfl⟩

/-- Non-vacuity: every interval matrix encloses at least one real matrix. -/
theorem nonempty (A : IntervalMatrix m n) : ∃ M : Matrix m n ℝ, A.mem M := ⟨A.lo, A.mem_lo⟩

/-- Negative membership witness on nonempty dimensions: every interval matrix excludes some real
matrix. -/
theorem exists_not_mem [Nonempty m] [Nonempty n] (A : IntervalMatrix m n) :
    ∃ M : Matrix m n ℝ, ¬ A.mem M := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine ⟨Matrix.of fun i j ↦ A.hi i j + 1, fun hmem ↦ ?_⟩
  have h := (hmem i₀ j₀).2
  simp only [Matrix.of_apply] at h
  linarith

/-- `IntervalMatrix m n` is nontrivial whenever both index types are nonempty. -/
instance instNontrivial [Nonempty m] [Nonempty n] : Nontrivial (IntervalMatrix m n) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine ⟨⟨singleton 0, singleton (Matrix.of fun _ _ ↦ 1), fun h ↦ ?_⟩⟩
  have h01 := congrFun (congrFun (congrArg lo h) i₀) j₀
  simp at h01

/-- Interval matrix widening: if `B.lo ≤ A.lo` and `A.hi ≤ B.hi` entrywise, then `A ⊆ B`. -/
theorem mem_of_le {A B : IntervalMatrix m n} {M : Matrix m n ℝ}
    (hlo : ∀ i j, B.lo i j ≤ A.lo i j) (hhi : ∀ i j, A.hi i j ≤ B.hi i j)
    (hM : A.mem M) : B.mem M :=
  fun i j ↦ ⟨le_trans (hlo i j) (hM i j).1, le_trans (hM i j).2 (hhi i j)⟩

/-- Entrywise absolute value bound `|M i j| ≤ max |A.lo i j| |A.hi i j|` for `M ∈ A`. -/
theorem abs_le_max_abs_of_mem {A : IntervalMatrix m n} {M : Matrix m n ℝ}
    (hM : A.mem M) (i : m) (j : n) : |M i j| ≤ Max.max |A.lo i j| |A.hi i j| := by
  rw [← entry_lo A i j, ← entry_hi A i j, ← (A.entry i j).abs_hi_eq_max_abs]
  exact (A.entry i j).abs_le_of_mem ((A.mem_iff_forall_mem_entry M).mp hM i j)

/-! ### Midpoint, radius, width, and center–radius reconstruction -/

/-- Entrywise midpoint matrix `(A.lo + A.hi) / 2`. -/
def mid (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A.lo i j + A.hi i j) / 2

/-- Definitional expansion of `IntervalMatrix.mid`. -/
theorem mid_def (A : IntervalMatrix m n) :
    A.mid = Matrix.of fun i j ↦ (A.lo i j + A.hi i j) / 2 := rfl

/-- Entry evaluation of `A.mid`. -/
@[simp, grind =]
theorem mid_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.mid i j = (A.lo i j + A.hi i j) / 2 := rfl

/-- Each entry of `A.mid` equals the midpoint of `A.entry i j`. -/
theorem mid_apply_eq_entry_mid (A : IntervalMatrix m n) (i : m) (j : n) :
    A.mid i j = (A.entry i j).mid := by
  rw [mid_apply, RealInterval.mid_def, entry_lo, entry_hi]

/-- Midpoint of a singleton interval matrix. -/
@[simp, grind =]
theorem mid_singleton (M : Matrix m n ℝ) : (singleton M).mid = M := by
  ext i j
  simp only [mid_apply, singleton_lo, singleton_hi]
  ring

/-- Entrywise radius matrix `(A.hi - A.lo) / 2`. -/
def rad (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A.hi i j - A.lo i j) / 2

/-- Definitional expansion of `IntervalMatrix.rad`. -/
theorem rad_def (A : IntervalMatrix m n) :
    A.rad = Matrix.of fun i j ↦ (A.hi i j - A.lo i j) / 2 := rfl

/-- Entry evaluation of `A.rad`. -/
@[simp, grind =]
theorem rad_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.rad i j = (A.hi i j - A.lo i j) / 2 := rfl

/-- Each entry of `A.rad` equals the radius of `A.entry i j`. -/
theorem rad_apply_eq_entry_rad (A : IntervalMatrix m n) (i : m) (j : n) :
    A.rad i j = (A.entry i j).rad := by
  rw [rad_apply, RealInterval.rad_def, entry_lo, entry_hi]

/-- Every entry of `A.rad` is nonnegative. -/
theorem rad_nonneg (A : IntervalMatrix m n) (i : m) (j : n) : 0 ≤ A.rad i j := by
  rw [rad_apply]
  exact div_nonneg (sub_nonneg.mpr (A.le i j)) (by norm_num)

/-- Radius of a singleton interval matrix. -/
@[simp, grind =]
theorem rad_singleton (M : Matrix m n ℝ) : (singleton M).rad = 0 := by
  ext i j
  simp

/-- Entrywise absolute value leaves `A.rad` unchanged. -/
@[simp, grind =]
theorem map_abs_rad (A : IntervalMatrix m n) : A.rad.map abs = A.rad := by
  ext i j
  simp only [Matrix.map_apply, abs_of_nonneg (A.rad_nonneg i j)]

/-- Entrywise width matrix `A.hi - A.lo`. -/
def wid (A : IntervalMatrix m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ A.hi i j - A.lo i j

/-- Definitional expansion of `IntervalMatrix.wid`. -/
theorem wid_def (A : IntervalMatrix m n) :
    A.wid = Matrix.of fun i j ↦ A.hi i j - A.lo i j := rfl

/-- Entry evaluation of `A.wid`. -/
@[simp, grind =]
theorem wid_apply (A : IntervalMatrix m n) (i : m) (j : n) :
    A.wid i j = A.hi i j - A.lo i j := rfl

/-- Each entry of `A.wid` equals the width of `A.entry i j`. -/
theorem wid_apply_eq_entry_wid (A : IntervalMatrix m n) (i : m) (j : n) :
    A.wid i j = (A.entry i j).wid := by
  rw [wid_apply, RealInterval.wid_def, entry_lo, entry_hi]

/-- Every entry of `A.wid` is nonnegative. -/
theorem wid_nonneg (A : IntervalMatrix m n) (i : m) (j : n) : 0 ≤ A.wid i j :=
  sub_nonneg.mpr (A.le i j)

/-- Entrywise width equals twice the radius. -/
theorem wid_apply_eq_two_mul_rad (A : IntervalMatrix m n) (i : m) (j : n) :
    A.wid i j = 2 * A.rad i j := by
  rw [wid_apply, rad_apply]
  ring

/-- Matrix equality `A.wid = A.hi - A.lo`. -/
theorem wid_eq_hi_sub_lo (A : IntervalMatrix m n) : A.wid = A.hi - A.lo := by
  ext i j
  simp

/-- Width of a singleton interval matrix. -/
@[simp, grind =]
theorem wid_singleton (M : Matrix m n ℝ) : (singleton M).wid = 0 := by
  ext i j
  simp

/-- Lower endpoint matrix expressed as `A.mid - A.rad`. -/
theorem lo_eq_mid_sub_rad (A : IntervalMatrix m n) : A.lo = A.mid - A.rad := by
  ext i j
  simp only [Matrix.sub_apply, mid_apply, rad_apply]
  ring

/-- Upper endpoint matrix expressed as `A.mid + A.rad`. -/
theorem hi_eq_mid_add_rad (A : IntervalMatrix m n) : A.hi = A.mid + A.rad := by
  ext i j
  simp only [Matrix.add_apply, mid_apply, rad_apply]
  ring

/-- Every interval matrix encloses its midpoint matrix `A.mid`. -/
theorem mem_mid (A : IntervalMatrix m n) : A.mem A.mid := by
  intro i j
  rw [mid_apply]
  have h := A.le i j
  constructor <;> linarith

/-- Entrywise distance from any member `M ∈ A` to `A.mid` is bounded by `A.rad`. -/
theorem abs_sub_mid_le_rad {A : IntervalMatrix m n} {M : Matrix m n ℝ}
    (hM : A.mem M) (i : m) (j : n) : |M i j - A.mid i j| ≤ A.rad i j := by
  rw [mid_apply_eq_entry_mid, rad_apply_eq_entry_rad]
  exact RealInterval.abs_sub_mid_le_rad ((A.mem_iff_forall_mem_entry M).mp hM i j)

/-- Center–radius characterization of interval matrix membership. -/
theorem mem_iff_abs_sub_mid_le_rad (A : IntervalMatrix m n) (M : Matrix m n ℝ) :
    A.mem M ↔ ∀ i j, |M i j - A.mid i j| ≤ A.rad i j := by
  rw [mem_iff_forall_mem_entry]
  refine forall₂_congr fun i j ↦ ?_
  rw [mid_apply_eq_entry_mid, rad_apply_eq_entry_rad, RealInterval.mem_iff_abs_sub_mid_le_rad]

/-- Construct an interval matrix `[M - R, M + R]` from midpoint matrix `M` and nonnegative radius
matrix `R`. -/
def ofMidRad (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) : IntervalMatrix m n :=
  ⟨M - R, M + R, fun i j ↦ by
    simp only [Matrix.sub_apply, Matrix.add_apply]
    linarith [hR i j]⟩

/-- Definitional expansion of `IntervalMatrix.ofMidRad`. -/
theorem ofMidRad_def (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    ofMidRad M R hR =
      ⟨M - R, M + R, fun i j ↦ by
        simp only [Matrix.sub_apply, Matrix.add_apply]
        linarith [hR i j]⟩ := rfl

/-- Lower endpoint of `ofMidRad`. -/
@[simp, grind =]
theorem ofMidRad_lo (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    (ofMidRad M R hR).lo = M - R := rfl

/-- Upper endpoint of `ofMidRad`. -/
@[simp, grind =]
theorem ofMidRad_hi (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    (ofMidRad M R hR).hi = M + R := rfl

/-- Midpoint of `ofMidRad`. -/
@[simp, grind =]
theorem mid_ofMidRad (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    (ofMidRad M R hR).mid = M := by
  ext i j
  simp only [mid_apply, ofMidRad_lo, ofMidRad_hi, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Radius of `ofMidRad`. -/
@[simp, grind =]
theorem rad_ofMidRad (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) :
    (ofMidRad M R hR).rad = R := by
  ext i j
  simp only [rad_apply, ofMidRad_lo, ofMidRad_hi, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Membership in `ofMidRad M R hR` is equivalent to `∀ i j, |N i j - M i j| ≤ R i j`. -/
theorem mem_ofMidRad_iff (M R : Matrix m n ℝ) (hR : ∀ i j, 0 ≤ R i j) (N : Matrix m n ℝ) :
    (ofMidRad M R hR).mem N ↔ ∀ i j, |N i j - M i j| ≤ R i j := by
  rw [mem_iff_abs_sub_mid_le_rad, mid_ofMidRad, rad_ofMidRad]

end Rect

/-! ### Modified midpoint–radius splitting and symmetric interval matrices -/

section Square

variable {n : Type*}

/-- Modified midpoint matrix `\tilde{A}_M` with `A.lo i i` on the diagonal and `A.mid i j` off
the diagonal. -/
def modMid [DecidableEq n] (A : IntervalMatrix n n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then A.lo i i else A.mid i j

/-- Definitional expansion of `IntervalMatrix.modMid`. -/
theorem modMid_def [DecidableEq n] (A : IntervalMatrix n n) :
    A.modMid = Matrix.of fun i j ↦ if i = j then A.lo i i else A.mid i j := rfl

/-- Entry evaluation of `A.modMid`. -/
@[simp, grind =]
theorem modMid_apply [DecidableEq n] (A : IntervalMatrix n n) (i j : n) :
    A.modMid i j = if i = j then A.lo i i else A.mid i j := rfl

/-- Diagonal entries of `A.modMid` equal `A.lo i i`. -/
theorem modMid_apply_self [DecidableEq n] (A : IntervalMatrix n n) (i : n) :
    A.modMid i i = A.lo i i := by
  simp

/-- Off-diagonal entries of `A.modMid` equal `A.mid i j`. -/
theorem modMid_apply_of_ne [DecidableEq n] (A : IntervalMatrix n n) {i j : n} (hij : i ≠ j) :
    A.modMid i j = A.mid i j := by simp [hij]

/-- Modified midpoint of a singleton interval matrix `singleton M` is `M`. -/
@[simp, grind =]
theorem modMid_singleton [DecidableEq n] (M : Matrix n n ℝ) : (singleton M).modMid = M := by
  ext i j
  simp only [modMid_apply, singleton_lo, mid_singleton]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Modified radius matrix `\widetilde{\Delta A}` with `0` on the diagonal and `A.rad i j` off
the diagonal. -/
def modRad [DecidableEq n] (A : IntervalMatrix n n) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else A.rad i j

/-- Definitional expansion of `IntervalMatrix.modRad`. -/
theorem modRad_def [DecidableEq n] (A : IntervalMatrix n n) :
    A.modRad = Matrix.of fun i j ↦ if i = j then 0 else A.rad i j := rfl

/-- Entry evaluation of `A.modRad`. -/
@[simp, grind =]
theorem modRad_apply [DecidableEq n] (A : IntervalMatrix n n) (i j : n) :
    A.modRad i j = if i = j then 0 else A.rad i j := rfl

/-- Diagonal entries of `A.modRad` vanish. -/
theorem modRad_apply_self [DecidableEq n] (A : IntervalMatrix n n) (i : n) :
    A.modRad i i = 0 := by
  simp

/-- Off-diagonal entries of `A.modRad` equal `A.rad i j`. -/
theorem modRad_apply_of_ne [DecidableEq n] (A : IntervalMatrix n n) {i j : n} (hij : i ≠ j) :
    A.modRad i j = A.rad i j := by simp [hij]

/-- Every entry of `A.modRad` is nonnegative. -/
theorem modRad_nonneg [DecidableEq n] (A : IntervalMatrix n n) (i j : n) : 0 ≤ A.modRad i j := by
  rw [modRad_apply]
  split_ifs
  · exact le_rfl
  · exact A.rad_nonneg i j

/-- Modified radius of a singleton interval matrix is `0`. -/
@[simp, grind =]
theorem modRad_singleton [DecidableEq n] (M : Matrix n n ℝ) : (singleton M).modRad = 0 := by
  ext i j
  simp

/-- Entrywise absolute value leaves `A.modRad` unchanged. -/
@[simp, grind =]
theorem map_abs_modRad [DecidableEq n] (A : IntervalMatrix n n) :
    A.modRad.map abs = A.modRad := by
  ext i j
  simp only [Matrix.map_apply, abs_of_nonneg (A.modRad_nonneg i j)]

/-- Adding the diagonal of `A.rad` to `A.modMid` recovers `A.mid`. -/
theorem modMid_add_diagonal_rad [DecidableEq n] (A : IntervalMatrix n n) :
    A.modMid + Matrix.diagonal (fun i ↦ A.rad i i) = A.mid := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, modMid_apply, ↓reduceIte, Matrix.diagonal_apply_eq, mid_apply,
      rad_apply]
    ring
  · simp [hij]

/-- Adding the diagonal of `A.rad` to `A.modRad` recovers `A.rad`. -/
theorem modRad_add_diagonal_rad [DecidableEq n] (A : IntervalMatrix n n) :
    A.modRad + Matrix.diagonal (fun i ↦ A.rad i i) = A.rad := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Adding `|(diagonal (fun i ↦ A.rad i i))|` to `A.modRad` recovers `A.rad`. -/
theorem modRad_add_map_abs_diagonal_rad [DecidableEq n] (A : IntervalMatrix n n) :
    A.modRad + (Matrix.diagonal (fun i ↦ A.rad i i)).map abs = A.rad := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, modRad_apply, ↓reduceIte, Matrix.map_apply,
      Matrix.diagonal_apply_eq, abs_of_nonneg (A.rad_nonneg i i), zero_add]
  · simp [hij]

/-- Symmetry predicate for square interval matrices: both endpoint matrices `lo` and `hi` are
symmetric. -/
def IsSymmetric (A : IntervalMatrix n n) : Prop := A.lo.IsSymm ∧ A.hi.IsSymm

/-- Definitional expansion of `IntervalMatrix.IsSymmetric`. -/
theorem isSymmetric_def (A : IntervalMatrix n n) :
    A.IsSymmetric ↔ A.lo.IsSymm ∧ A.hi.IsSymm := Iff.rfl

/-- Characterization of `IntervalMatrix.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff (A : IntervalMatrix n n) :
    A.IsSymmetric ↔ A.lo.IsSymm ∧ A.hi.IsSymm := Iff.rfl

/-- Entrywise characterization of `IntervalMatrix.IsSymmetric`. -/
theorem isSymmetric_iff_entry_symm (A : IntervalMatrix n n) :
    A.IsSymmetric ↔ ∀ i j, A.entry j i = A.entry i j := by
  rw [isSymmetric_iff, Matrix.IsSymm.ext_iff, Matrix.IsSymm.ext_iff]
  constructor
  · intro ⟨hlo, hhi⟩ i j
    ext <;> simp [hlo i j, hhi i j]
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa only [entry_lo] using congrArg RealInterval.lo (h i j)
    · simpa only [entry_hi] using congrArg RealInterval.hi (h i j)

/-- A singleton interval matrix `singleton M` is symmetric iff `M` is symmetric. -/
theorem isSymmetric_singleton (M : Matrix n n ℝ) : (singleton M).IsSymmetric ↔ M.IsSymm := by
  simp [isSymmetric_iff]

/-- Lower endpoint matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_lo {A : IntervalMatrix n n} (h : A.IsSymmetric) : A.lo.IsSymm := h.1

/-- Upper endpoint matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_hi {A : IntervalMatrix n n} (h : A.IsSymmetric) : A.hi.IsSymm := h.2

/-- Lower endpoint matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_lo {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.lo.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.1

/-- Upper endpoint matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_hi {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.hi.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.2

/-- Midpoint matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_mid {A : IntervalMatrix n n} (h : A.IsSymmetric) : A.mid.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [mid_apply, h.1.apply i j, h.2.apply i j]

/-- Midpoint matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_mid {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.mid.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_mid

/-- Radius matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_rad {A : IntervalMatrix n n} (h : A.IsSymmetric) : A.rad.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [rad_apply, h.1.apply i j, h.2.apply i j]

/-- Radius matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_rad {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.rad.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_rad

/-- Width matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_wid {A : IntervalMatrix n n} (h : A.IsSymmetric) : A.wid.IsSymm := by
  rw [wid_eq_hi_sub_lo]
  exact h.2.sub h.1

/-- Width matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_wid {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.wid.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_wid

/-- Modified midpoint matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_modMid [DecidableEq n] {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.modMid.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [modMid_apply]
  split_ifs with hji hij hij
  · subst hji; rfl
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · exact h.isSymm_mid.apply i j

/-- Modified midpoint matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_modMid [DecidableEq n] {A : IntervalMatrix n n}
    (h : A.IsSymmetric) : A.modMid.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_modMid

/-- Modified radius matrix of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_modRad [DecidableEq n] {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    A.modRad.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro i j
  simp only [modRad_apply]
  split_ifs with hji hij hij
  · rfl
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · exact h.isSymm_rad.apply i j

/-- Modified radius matrix of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_modRad [DecidableEq n] {A : IntervalMatrix n n}
    (h : A.IsSymmetric) : A.modRad.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_modRad

/-- Difference `A.hi - A.lo` of a symmetric interval matrix is symmetric. -/
theorem IsSymmetric.isSymm_hi_sub_lo {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    (A.hi - A.lo).IsSymm :=
  h.2.sub h.1

/-- Difference `A.hi - A.lo` of a symmetric interval matrix is Hermitian. -/
theorem IsSymmetric.isHermitian_hi_sub_lo {A : IntervalMatrix n n} (h : A.IsSymmetric) :
    (A.hi - A.lo).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr h.isSymm_hi_sub_lo

end Square

end IntervalMatrix

end

end NumericalAnalysis
