module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Axis-Aligned Interval Boxes, Signed Affine Bounds, and Branch-and-Bound Covers

Reusable mathematical foundations under standard Lean axioms for signed linear bound propagation,
axis-aligned closed boxes in `Fin d → ℝ`, closed-form affine extrema, coordinate bisection, and
finite branch-and-bound box covers:

1. **Positive/negative scalar, vector, and matrix decompositions**: `NumericalAnalysis.posPart`,
   `NumericalAnalysis.negPart`, `NumericalAnalysis.vecPos`, `NumericalAnalysis.vecNeg`,
   `NumericalAnalysis.matPos`, and `NumericalAnalysis.matNeg`, with signed interval-product
   bounds (`mul_le_of_mem_Icc`, `mulVec_le_of_bounds`, `affine_mulVec_bounds`).
2. **Axis-aligned `IntervalBox (d : ℕ)`, closed-form affine extrema, and branch-and-bound covers**:
   `NumericalAnalysis.IntervalBox`, bridges to `NumericalAnalysis.RealInterval`, midpoint/radius
   APIs, exact affine maximization/minimization (`affineBoxMax`, `affineBoxMin`) with attainment
   witnesses (`maxWitness`, `minWitness`, `isGreatest_affineBoxMax`, `isLeast_affineBoxMin`),
   all-coordinate bisection (`splitAll`, `mem_iff_exists_splitAll`, `rad_splitAll`), and finite
   box-cover bound soundness (`BoxCover`, `cover_bounds_sound`).
3. **Non-vacuity and sharpness witness**: `NumericalAnalysis.exists_affineBox_strict_witness`.

## Main declarations

- Positive/negative decomposition: `NumericalAnalysis.posPart`, `NumericalAnalysis.negPart`,
  `NumericalAnalysis.posPart_add_negPart`, `NumericalAnalysis.mul_le_of_mem_Icc`,
  `NumericalAnalysis.le_mul_of_mem_Icc`, `NumericalAnalysis.vecPos`, `NumericalAnalysis.vecNeg`,
  `NumericalAnalysis.matPos`, `NumericalAnalysis.matNeg`,
  `NumericalAnalysis.mulVec_le_of_bounds`, `NumericalAnalysis.le_mulVec_of_bounds`,
  `NumericalAnalysis.affine_mulVec_bounds`.
- `IntervalBox` and covers: `NumericalAnalysis.IntervalBox`,
  `NumericalAnalysis.IntervalBox.mem`, `NumericalAnalysis.IntervalBox.toInterval`,
  `NumericalAnalysis.IntervalBox.mid`, `NumericalAnalysis.IntervalBox.rad`,
  `NumericalAnalysis.IntervalBox.mem_set_eq_pi`,
  `NumericalAnalysis.IntervalBox.affineBoxMax`, `NumericalAnalysis.IntervalBox.affineBoxMin`,
  `NumericalAnalysis.IntervalBox.maxWitness`, `NumericalAnalysis.IntervalBox.minWitness`,
  `NumericalAnalysis.IntervalBox.isGreatest_affineBoxMax`,
  `NumericalAnalysis.IntervalBox.isLeast_affineBoxMin`,
  `NumericalAnalysis.IntervalBox.splitAll`, `NumericalAnalysis.IntervalBox.splitAll_sub`,
  `NumericalAnalysis.IntervalBox.mem_iff_exists_splitAll`,
  `NumericalAnalysis.IntervalBox.rad_splitAll`, `NumericalAnalysis.BoxCover`,
  `NumericalAnalysis.cover_bounds_sound`, `NumericalAnalysis.exists_affineBox_strict_witness`.

## References

* Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, et al.,
  *Efficient Error Certification for Physics-Informed Neural Networks*, arXiv:2305.10157 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open scoped Matrix

noncomputable section

/-! ### Positive and Negative Decompositions -/

section PosNegDecomposition

/-- Positive part `max x 0` of a real number `x`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Negative part `min x 0` of a real number `x` (always nonpositive). -/
def negPart (x : ℝ) : ℝ := min x 0

/-- Definitional formula for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Definitional formula for `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = min x 0 := by rfl

/-- `posPart x` is nonnegative for every `x : ℝ`. -/
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- `negPart x` is nonpositive for every `x : ℝ`. -/
theorem negPart_nonpos (x : ℝ) : negPart x ≤ 0 := min_le_right x 0

/-- Decomposition `posPart x + negPart x = x`. -/
@[simp, grind =]
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = x := by
  rw [posPart_def, negPart_def]
  exact (max_add_min x 0).trans (add_zero x)

/-- Simplification of `posPart x` when `0 ≤ x`. -/
@[simp, grind =]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- Simplification of `posPart x` when `x ≤ 0`. -/
@[simp, grind =]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- Simplification of `negPart x` when `0 ≤ x`. -/
@[simp, grind =]
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 := min_eq_right hx

/-- Simplification of `negPart x` when `x ≤ 0`. -/
@[simp, grind =]
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = x := min_eq_left hx

/-- `posPart 0 = 0`. -/
@[grind =] theorem posPart_zero : posPart 0 = 0 := posPart_of_nonneg le_rfl

/-- `negPart 0 = 0`. -/
@[grind =] theorem negPart_zero : negPart 0 = 0 := negPart_of_nonneg le_rfl

/-- Negation swaps `posPart` and `-negPart`. -/
@[simp]
theorem posPart_neg (x : ℝ) : posPart (-x) = -negPart x := by
  rw [posPart_def, negPart_def]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left (neg_nonneg.mpr hx), min_eq_left hx]
  · rw [max_eq_right (neg_nonpos.mpr hx), min_eq_right hx, neg_zero]

/-- Negation swaps `negPart` and `-posPart`. -/
@[simp]
theorem negPart_neg (x : ℝ) : negPart (-x) = -posPart x := by
  have h := posPart_neg (-x)
  rw [neg_neg] at h
  linarith

/-- Upper bound for `a * x` when `lo ≤ x ≤ hi`, using `posPart a` and `negPart a`. -/
theorem mul_le_of_bounds {a lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    a * x ≤ posPart a * hi + negPart a * lo := by
  have hpos := mul_le_mul_of_nonneg_left hhi (posPart_nonneg a)
  have hneg := mul_le_mul_of_nonpos_left hlo (negPart_nonpos a)
  have hsplit : a * x = posPart a * x + negPart a * x := by rw [← add_mul, posPart_add_negPart]
  linarith

/-- Lower bound for `a * x` when `lo ≤ x ≤ hi`, using `posPart a` and `negPart a`. -/
theorem le_mul_of_bounds {a lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    posPart a * lo + negPart a * hi ≤ a * x := by
  have hpos := mul_le_mul_of_nonneg_left hlo (posPart_nonneg a)
  have hneg := mul_le_mul_of_nonpos_left hhi (negPart_nonpos a)
  have hsplit : a * x = posPart a * x + negPart a * x := by rw [← add_mul, posPart_add_negPart]
  linarith

/-- Upper bound for `a * x` when `x ∈ Set.Icc lo hi`. -/
theorem mul_le_of_mem_Icc {a lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    a * x ≤ posPart a * hi + negPart a * lo :=
  mul_le_of_bounds hx.1 hx.2

/-- Lower bound for `a * x` when `x ∈ Set.Icc lo hi`. -/
theorem le_mul_of_mem_Icc {a lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    posPart a * lo + negPart a * hi ≤ a * x :=
  le_mul_of_bounds hx.1 hx.2

/-- Componentwise positive part of a vector `v : Fin n → ℝ`. -/
def vecPos {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ posPart (v i)

/-- Componentwise negative part of a vector `v : Fin n → ℝ`. -/
def vecNeg {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ negPart (v i)

/-- Definitional formula for `vecPos`. -/
theorem vecPos_def {n : ℕ} (v : Fin n → ℝ) : vecPos v = fun i ↦ posPart (v i) := by rfl

/-- Definitional formula for `vecNeg`. -/
theorem vecNeg_def {n : ℕ} (v : Fin n → ℝ) : vecNeg v = fun i ↦ negPart (v i) := by rfl

/-- Componentwise evaluation of `vecPos`. -/
@[simp, grind =] lemma vecPos_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecPos v i = posPart (v i) := by rfl

/-- Componentwise evaluation of `vecNeg`. -/
@[simp, grind =] lemma vecNeg_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecNeg v i = negPart (v i) := by rfl

/-- Every coordinate of `vecPos v` is nonnegative. -/
theorem vecPos_nonneg {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : 0 ≤ vecPos v i :=
  posPart_nonneg (v i)

/-- Every coordinate of `vecNeg v` is nonpositive. -/
theorem vecNeg_nonpos {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : vecNeg v i ≤ 0 :=
  negPart_nonpos (v i)

/-- Vector decomposition `vecPos v + vecNeg v = v`. -/
@[simp, grind =]
theorem vecPos_add_vecNeg {n : ℕ} (v : Fin n → ℝ) : vecPos v + vecNeg v = v := by
  ext i
  exact posPart_add_negPart (v i)

/-- Upper bound for `v ⬝ᵥ x` under coordinatewise bounds `lo ≤ x ≤ hi`. -/
theorem dotProduct_le_of_bounds {n : ℕ} (v : Fin n → ℝ) {lo x hi : Fin n → ℝ}
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i) :
    v ⬝ᵥ x ≤ vecPos v ⬝ᵥ hi + vecNeg v ⬝ᵥ lo := by
  simp only [dotProduct, vecPos_apply, vecNeg_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_of_bounds (hlo i) (hhi i)

/-- Lower bound for `v ⬝ᵥ x` under coordinatewise bounds `lo ≤ x ≤ hi`. -/
theorem le_dotProduct_of_bounds {n : ℕ} (v : Fin n → ℝ) {lo x hi : Fin n → ℝ}
    (hlo : ∀ i, lo i ≤ x i) (hhi : ∀ i, x i ≤ hi i) :
    vecPos v ⬝ᵥ lo + vecNeg v ⬝ᵥ hi ≤ v ⬝ᵥ x := by
  simp only [dotProduct, vecPos_apply, vecNeg_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ le_mul_of_bounds (hlo i) (hhi i)

/-- Entrywise positive part of a real matrix `W : Matrix (Fin m) (Fin n) ℝ`. -/
def matPos {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ posPart (W i j)

/-- Entrywise negative part of a real matrix `W : Matrix (Fin m) (Fin n) ℝ`. -/
def matNeg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ negPart (W i j)

/-- Definitional formula for `matPos`. -/
theorem matPos_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matPos W = Matrix.of fun i j ↦ posPart (W i j) := by rfl

/-- Definitional formula for `matNeg`. -/
theorem matNeg_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matNeg W = Matrix.of fun i j ↦ negPart (W i j) := by rfl

/-- Entrywise evaluation of `matPos`. -/
@[simp, grind =] lemma matPos_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : matPos W i j = posPart (W i j) := by rfl

/-- Entrywise evaluation of `matNeg`. -/
@[simp, grind =] lemma matNeg_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : matNeg W i j = negPart (W i j) := by rfl

/-- Every entry of `matPos W` is nonnegative. -/
theorem matPos_nonneg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    0 ≤ matPos W i j := posPart_nonneg (W i j)

/-- Every entry of `matNeg W` is nonpositive. -/
theorem matNeg_nonpos {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matNeg W i j ≤ 0 := negPart_nonpos (W i j)

/-- Matrix decomposition `matPos W + matNeg W = W`. -/
@[simp, grind =]
theorem matPos_add_matNeg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matPos W + matNeg W = W := by
  ext i j
  exact posPart_add_negPart (W i j)

/-- Row `j` of `matPos W` equals `vecPos (W j)`. -/
@[simp] lemma matPos_row {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    matPos W j = vecPos (W j) := by rfl

/-- Row `j` of `matNeg W` equals `vecNeg (W j)`. -/
@[simp] lemma matNeg_row {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) :
    matNeg W j = vecNeg (W j) := by rfl

/-- Componentwise upper bound for `W *ᵥ y` under interval bounds `lo ≤ y ≤ hi`. -/
theorem mulVec_le_of_bounds {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    {lo y hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ y i) (hhi : ∀ i, y i ≤ hi i) :
    W *ᵥ y ≤ matPos W *ᵥ hi + matNeg W *ᵥ lo := by
  intro j
  change W j ⬝ᵥ y ≤ (matPos W) j ⬝ᵥ hi + (matNeg W) j ⬝ᵥ lo
  rw [matPos_row, matNeg_row]
  exact dotProduct_le_of_bounds (W j) hlo hhi

/-- Componentwise lower bound for `W *ᵥ y` under interval bounds `lo ≤ y ≤ hi`. -/
theorem le_mulVec_of_bounds {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    {lo y hi : Fin n → ℝ} (hlo : ∀ i, lo i ≤ y i) (hhi : ∀ i, y i ≤ hi i) :
    matPos W *ᵥ lo + matNeg W *ᵥ hi ≤ W *ᵥ y := by
  intro j
  change (matPos W) j ⬝ᵥ lo + (matNeg W) j ⬝ᵥ hi ≤ W j ⬝ᵥ y
  rw [matPos_row, matNeg_row]
  exact le_dotProduct_of_bounds (W j) hlo hhi

/-- Affine-bound propagation through a linear layer `W *ᵥ y`: if `aL i ⬝ᵥ x + cL i ≤ y i` and
`y i ≤ aU i ⬝ᵥ x + cU i` for every `i`, then `(W *ᵥ y) j` admits explicit affine lower and upper
bounds in `x` built from `matPos W` and `matNeg W`. -/
theorem affine_mulVec_bounds {m n d : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (aL aU : Matrix (Fin n) (Fin d) ℝ) (cL cU : Fin n → ℝ)
    {x : Fin d → ℝ} {y : Fin n → ℝ}
    (hL : ∀ i, aL i ⬝ᵥ x + cL i ≤ y i) (hU : ∀ i, y i ≤ aU i ⬝ᵥ x + cU i) (j : Fin m) :
    ((matPos W * aL + matNeg W * aU) j ⬝ᵥ x + (matPos W *ᵥ cL + matNeg W *ᵥ cU) j ≤
        (W *ᵥ y) j) ∧
      ((W *ᵥ y) j ≤
        (matPos W * aU + matNeg W * aL) j ⬝ᵥ x + (matPos W *ᵥ cU + matNeg W *ᵥ cL) j) := by
  have hlo := le_mulVec_of_bounds W hL hU j
  have hhi := mulVec_le_of_bounds W hL hU j
  have hdot : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin n) (Fin d) ℝ) (c : Fin n → ℝ),
      (M *ᵥ fun i ↦ A i ⬝ᵥ x + c i) j = (M * A) j ⬝ᵥ x + (M *ᵥ c) j := fun M A c ↦ by
    have heq : (fun i ↦ A i ⬝ᵥ x + c i) = A *ᵥ x + c := by rfl
    rw [heq, Matrix.mulVec_add, Pi.add_apply]
    change M j ⬝ᵥ (A *ᵥ x) + (M *ᵥ c) j = (M * A) j ⬝ᵥ x + (M *ᵥ c) j
    rw [Matrix.dotProduct_mulVec, Matrix.mul_apply_eq_vecMul]
  have hadd : ∀ (M₁ M₂ : Matrix (Fin m) (Fin d) ℝ), (M₁ + M₂) j = M₁ j + M₂ j := fun _ _ ↦ rfl
  simp only [Pi.add_apply] at hlo hhi
  rw [hdot (matPos W) aL cL, hdot (matNeg W) aU cU] at hlo
  rw [hdot (matPos W) aU cU, hdot (matNeg W) aL cL] at hhi
  rw [hadd (matPos W * aL) (matNeg W * aU), add_dotProduct, Pi.add_apply]
  rw [hadd (matPos W * aU) (matNeg W * aL), add_dotProduct, Pi.add_apply]
  exact ⟨by linarith, by linarith⟩

end PosNegDecomposition

/-! ### Axis-Aligned `IntervalBox`, Affine Extrema, Bisection, and Covers -/

section IntervalBoxSection

/-- A nonempty closed axis-aligned box `∏ i, [lo i, hi i]` in `Fin d → ℝ`. -/
@[ext]
structure IntervalBox (d : ℕ) where
  /-- Coordinatewise lower endpoints. -/
  lo : Fin d → ℝ
  /-- Coordinatewise upper endpoints. -/
  hi : Fin d → ℝ
  /-- Coordinatewise ordering invariant `lo i ≤ hi i`. -/
  le : ∀ i, lo i ≤ hi i

namespace IntervalBox

/-- Membership predicate: `x : Fin d → ℝ` belongs to `B` iff `B.lo i ≤ x i ≤ B.hi i` for all
coordinates `i`. -/
@[expose] def mem {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) : Prop :=
  ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i

/-- Definitional characterization of `IntervalBox.mem`. -/
theorem mem_def {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) :
    B.mem x ↔ ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i := by rfl

/-- Simplification of `B.mem x` to coordinatewise inequalities. -/
@[simp, grind =]
theorem mem_iff {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) :
    B.mem x ↔ ∀ i, B.lo i ≤ x i ∧ x i ≤ B.hi i := by rfl

/-- Simplification of membership for `IntervalBox.mk`. -/
@[grind =]
lemma mem_mk {d : ℕ} (lo hi : Fin d → ℝ) (hle : ∀ i, lo i ≤ hi i) (x : Fin d → ℝ) :
    (IntervalBox.mk lo hi hle).mem x ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by rfl

/-- Projection of coordinate `i` of `B` as a `RealInterval`. -/
def toInterval {d : ℕ} (B : IntervalBox d) (i : Fin d) : RealInterval := ⟨B.lo i, B.hi i, B.le i⟩

/-- Lower endpoint of `B.toInterval i`. -/
@[simp, grind =] lemma toInterval_lo {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    (B.toInterval i).lo = B.lo i := by rfl

/-- Upper endpoint of `B.toInterval i`. -/
@[simp, grind =] lemma toInterval_hi {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    (B.toInterval i).hi = B.hi i := by rfl

/-- Membership in `B.toInterval i` matches coordinate `i` bounds of `B`. -/
theorem mem_toInterval_iff {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) (i : Fin d) :
    (B.toInterval i).mem (x i) ↔ B.lo i ≤ x i ∧ x i ≤ B.hi i := by
  rw [RealInterval.mem_def, toInterval_lo, toInterval_hi]

/-- Box membership expressed via coordinatewise `RealInterval` membership. -/
theorem mem_iff_forall_toInterval {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) :
    B.mem x ↔ ∀ i, (B.toInterval i).mem (x i) := by
  simp only [mem_iff, mem_toInterval_iff]

/-- Midpoint vector `((B.lo i + B.hi i) / 2)_i` of an `IntervalBox`. -/
def mid {d : ℕ} (B : IntervalBox d) : Fin d → ℝ := fun i ↦ (B.lo i + B.hi i) / 2

/-- Radius vector `((B.hi i - B.lo i) / 2)_i` of an `IntervalBox`. -/
def rad {d : ℕ} (B : IntervalBox d) : Fin d → ℝ := fun i ↦ (B.hi i - B.lo i) / 2

/-- Definitional formula for `B.mid`. -/
theorem mid_def {d : ℕ} (B : IntervalBox d) : B.mid = fun i ↦ (B.lo i + B.hi i) / 2 := by rfl

/-- Definitional formula for `B.rad`. -/
theorem rad_def {d : ℕ} (B : IntervalBox d) : B.rad = fun i ↦ (B.hi i - B.lo i) / 2 := by rfl

/-- Coordinate evaluation of `B.mid`. -/
@[simp, grind =] lemma mid_apply {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    B.mid i = (B.lo i + B.hi i) / 2 := by rfl

/-- Coordinate evaluation of `B.rad`. -/
@[simp, grind =] lemma rad_apply {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    B.rad i = (B.hi i - B.lo i) / 2 := by rfl

/-- Coordinate `i` of `B.mid` agrees with `(B.toInterval i).mid`. -/
theorem mid_eq_toInterval_mid {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    B.mid i = (B.toInterval i).mid := by
  rw [mid_apply, RealInterval.mid_def, toInterval_lo, toInterval_hi]

/-- Coordinate `i` of `B.rad` agrees with `(B.toInterval i).rad`. -/
theorem rad_eq_toInterval_rad {d : ℕ} (B : IntervalBox d) (i : Fin d) :
    B.rad i = (B.toInterval i).rad := by
  rw [rad_apply, RealInterval.rad_def, toInterval_lo, toInterval_hi]

/-- Every coordinate radius of an `IntervalBox` is nonnegative. -/
theorem rad_nonneg {d : ℕ} (B : IntervalBox d) (i : Fin d) : 0 ≤ B.rad i := by
  rw [rad_apply]; linarith [B.le i]

/-- Every `IntervalBox` contains its lower corner `B.lo`. -/
theorem mem_lo {d : ℕ} (B : IntervalBox d) : B.mem B.lo := fun i ↦ ⟨le_rfl, B.le i⟩

/-- Every `IntervalBox` contains its upper corner `B.hi`. -/
theorem mem_hi {d : ℕ} (B : IntervalBox d) : B.mem B.hi := fun i ↦ ⟨B.le i, le_rfl⟩

/-- Every `IntervalBox` contains its midpoint `B.mid`. -/
theorem mem_mid {d : ℕ} (B : IntervalBox d) : B.mem B.mid := by
  intro i; rw [mid_apply]; constructor <;> linarith [B.le i]

/-- Non-vacuity: every `IntervalBox` is nonempty. -/
theorem nonempty {d : ℕ} (B : IntervalBox d) : ∃ x : Fin d → ℝ, B.mem x := ⟨B.lo, B.mem_lo⟩

/-- Negative membership witness in positive dimension `0 < d`: some point lies outside `B`. -/
theorem exists_not_mem {d : ℕ} (hd : 0 < d) (B : IntervalBox d) :
    ∃ x : Fin d → ℝ, ¬ B.mem x := by
  refine ⟨fun i ↦ B.hi i + 1, fun hmem ↦ ?_⟩
  linarith [(hmem ⟨0, hd⟩).2]

/-- `IntervalBox d` is nontrivial whenever `d ≠ 0`. -/
instance instNontrivial {d : ℕ} [NeZero d] : Nontrivial (IntervalBox d) :=
  ⟨⟨⟨0, 0, fun _ ↦ le_rfl⟩, ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ le_rfl⟩, fun h ↦ by
    have hlo : (0 : Fin d → ℝ) = fun _ ↦ 1 := congrArg IntervalBox.lo h
    have h0 := congrFun hlo ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    norm_num at h0⟩⟩

/-- Set-theoretic equality `{x | B.mem x} = Set.pi Set.univ fun i ↦ Set.Icc (B.lo i) (B.hi i)`. -/
theorem mem_set_eq_pi {d : ℕ} (B : IntervalBox d) :
    {x : Fin d → ℝ | B.mem x} = Set.pi Set.univ fun i ↦ Set.Icc (B.lo i) (B.hi i) :=
  Set.ext fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i (Set.mem_univ i)⟩

/-- Closed-form maximum of `x ↦ v ⬝ᵥ x + c` over `B`. -/
def affineBoxMax {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) : ℝ :=
  vecPos v ⬝ᵥ B.hi + vecNeg v ⬝ᵥ B.lo + c

/-- Closed-form minimum of `x ↦ v ⬝ᵥ x + c` over `B`. -/
def affineBoxMin {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) : ℝ :=
  vecPos v ⬝ᵥ B.lo + vecNeg v ⬝ᵥ B.hi + c

/-- Definitional formula for `affineBoxMax`. -/
theorem affineBoxMax_def {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    B.affineBoxMax v c = vecPos v ⬝ᵥ B.hi + vecNeg v ⬝ᵥ B.lo + c := by rfl

/-- Definitional formula for `affineBoxMin`. -/
theorem affineBoxMin_def {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    B.affineBoxMin v c = vecPos v ⬝ᵥ B.lo + vecNeg v ⬝ᵥ B.hi + c := by rfl

/-- Soundness of `affineBoxMin`: `B.affineBoxMin v c ≤ v ⬝ᵥ x + c` for all `x ∈ B`. -/
theorem affineBoxMin_le {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ)
    {x : Fin d → ℝ} (hx : B.mem x) : B.affineBoxMin v c ≤ v ⬝ᵥ x + c := by
  rw [affineBoxMin_def]
  linarith [le_dotProduct_of_bounds v (fun i ↦ (hx i).1) (fun i ↦ (hx i).2)]

/-- Soundness of `affineBoxMax`: `v ⬝ᵥ x + c ≤ B.affineBoxMax v c` for all `x ∈ B`. -/
theorem le_affineBoxMax {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ)
    {x : Fin d → ℝ} (hx : B.mem x) : v ⬝ᵥ x + c ≤ B.affineBoxMax v c := by
  rw [affineBoxMax_def]
  linarith [dotProduct_le_of_bounds v (fun i ↦ (hx i).1) (fun i ↦ (hx i).2)]

/-- Corner witness maximizing `x ↦ v ⬝ᵥ x + c` over `B`. -/
def maxWitness {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if 0 ≤ v i then B.hi i else B.lo i

/-- Corner witness minimizing `x ↦ v ⬝ᵥ x + c` over `B`. -/
def minWitness {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if 0 ≤ v i then B.lo i else B.hi i

/-- Coordinate evaluation of `maxWitness`. -/
@[simp, grind =] lemma maxWitness_apply {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (i : Fin d) :
    B.maxWitness v i = if 0 ≤ v i then B.hi i else B.lo i := by rfl

/-- Coordinate evaluation of `minWitness`. -/
@[simp, grind =] lemma minWitness_apply {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (i : Fin d) :
    B.minWitness v i = if 0 ≤ v i then B.lo i else B.hi i := by rfl

/-- `maxWitness` belongs to `B`. -/
theorem maxWitness_mem {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) : B.mem (B.maxWitness v) :=
  fun i ↦ by rw [maxWitness_apply]; split_ifs <;> [exact ⟨B.le i, le_rfl⟩; exact ⟨le_rfl, B.le i⟩]

/-- `minWitness` belongs to `B`. -/
theorem minWitness_mem {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) : B.mem (B.minWitness v) :=
  fun i ↦ by rw [minWitness_apply]; split_ifs <;> [exact ⟨le_rfl, B.le i⟩; exact ⟨B.le i, le_rfl⟩]

private lemma dotProduct_ite_eq {d : ℕ} (v a b : Fin d → ℝ) :
    v ⬝ᵥ (fun i ↦ if 0 ≤ v i then a i else b i) = vecPos v ⬝ᵥ a + vecNeg v ⬝ᵥ b := by
  simp only [dotProduct, vecPos_apply, vecNeg_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hv
  · simp [posPart_of_nonneg hv, negPart_of_nonneg hv]
  · have hle : v i ≤ 0 := (not_le.mp hv).le
    simp [posPart_of_nonpos hle, negPart_of_nonpos hle]

/-- `maxWitness` attains `B.affineBoxMax v c`. -/
theorem dotProduct_maxWitness_add {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    v ⬝ᵥ B.maxWitness v + c = B.affineBoxMax v c := by
  rw [affineBoxMax_def]
  have h : v ⬝ᵥ B.maxWitness v = vecPos v ⬝ᵥ B.hi + vecNeg v ⬝ᵥ B.lo :=
    dotProduct_ite_eq v B.hi B.lo
  linarith

/-- `minWitness` attains `B.affineBoxMin v c`. -/
theorem dotProduct_minWitness_add {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    v ⬝ᵥ B.minWitness v + c = B.affineBoxMin v c := by
  rw [affineBoxMin_def]
  have h : v ⬝ᵥ B.minWitness v = vecPos v ⬝ᵥ B.lo + vecNeg v ⬝ᵥ B.hi :=
    dotProduct_ite_eq v B.lo B.hi
  linarith

/-- `B.affineBoxMax v c` is the greatest value of `x ↦ v ⬝ᵥ x + c` on `B`. -/
theorem isGreatest_affineBoxMax {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    IsGreatest ((fun x ↦ v ⬝ᵥ x + c) '' {x | B.mem x}) (B.affineBoxMax v c) :=
  ⟨⟨B.maxWitness v, B.maxWitness_mem v, B.dotProduct_maxWitness_add v c⟩,
    fun _ ⟨_, hx, h⟩ ↦ h ▸ B.le_affineBoxMax v c hx⟩

/-- `B.affineBoxMin v c` is the least value of `x ↦ v ⬝ᵥ x + c` on `B`. -/
theorem isLeast_affineBoxMin {d : ℕ} (B : IntervalBox d) (v : Fin d → ℝ) (c : ℝ) :
    IsLeast ((fun x ↦ v ⬝ᵥ x + c) '' {x | B.mem x}) (B.affineBoxMin v c) :=
  ⟨⟨B.minWitness v, B.minWitness_mem v, B.dotProduct_minWitness_add v c⟩,
    fun _ ⟨_, hx, h⟩ ↦ h ▸ B.affineBoxMin_le v c hx⟩

/-- Sub-box obtained by bisecting every coordinate `i` at `B.mid i`, selecting the lower half
`[B.lo i, B.mid i]` when `s i = false` and the upper half `[B.mid i, B.hi i]` when `s i = true`. -/
def splitAll {d : ℕ} (B : IntervalBox d) (s : Fin d → Bool) : IntervalBox d where
  lo := fun i ↦ if s i then B.mid i else B.lo i
  hi := fun i ↦ if s i then B.hi i else B.mid i
  le := fun i ↦ by split_ifs <;> [exact (B.mem_mid i).2; exact (B.mem_mid i).1]

/-- Lower endpoint of `B.splitAll s`. -/
@[simp, grind =] lemma splitAll_lo {d : ℕ} (B : IntervalBox d) (s : Fin d → Bool) (i : Fin d) :
    (B.splitAll s).lo i = if s i then B.mid i else B.lo i := by rfl

/-- Upper endpoint of `B.splitAll s`. -/
@[simp, grind =] lemma splitAll_hi {d : ℕ} (B : IntervalBox d) (s : Fin d → Bool) (i : Fin d) :
    (B.splitAll s).hi i = if s i then B.hi i else B.mid i := by rfl

/-- Every bisected child box `B.splitAll s` is a subset of `B`. -/
theorem splitAll_sub {d : ℕ} (B : IntervalBox d) (s : Fin d → Bool) :
    {x : Fin d → ℝ | (B.splitAll s).mem x} ⊆ {x : Fin d → ℝ | B.mem x} := by
  intro x hx i
  have hxi := hx i
  rw [splitAll_lo, splitAll_hi] at hxi
  split_ifs at hxi
  · exact ⟨le_trans (B.mem_mid i).1 hxi.1, hxi.2⟩
  · exact ⟨hxi.1, le_trans hxi.2 (B.mem_mid i).2⟩

/-- A point belongs to `B` iff it belongs to at least one bisected child box `B.splitAll s`. -/
theorem mem_iff_exists_splitAll {d : ℕ} (B : IntervalBox d) (x : Fin d → ℝ) :
    B.mem x ↔ ∃ s : Fin d → Bool, (B.splitAll s).mem x := by
  classical
  constructor
  · intro hx
    refine ⟨fun i ↦ decide (B.mid i ≤ x i), fun i ↦ ?_⟩
    rw [splitAll_lo, splitAll_hi]
    by_cases hmid : B.mid i ≤ x i
    · simp only [decide_eq_true hmid, ite_true]
      exact ⟨hmid, (hx i).2⟩
    · simp only [decide_eq_false hmid, Bool.false_eq_true, ite_false]
      exact ⟨(hx i).1, (not_le.mp hmid).le⟩
  · rintro ⟨s, hs⟩
    exact B.splitAll_sub s hs

/-- Bisecting all coordinates halves every coordinate radius. -/
theorem rad_splitAll {d : ℕ} (B : IntervalBox d) (s : Fin d → Bool) (i : Fin d) :
    (B.splitAll s).rad i = B.rad i / 2 := by
  rw [rad_apply, splitAll_lo, splitAll_hi, rad_apply, mid_apply]
  split_ifs <;> ring

end IntervalBox

/-- A finite list of sub-boxes covering a domain box `B : IntervalBox d`. -/
@[ext]
structure BoxCover {d : ℕ} (B : IntervalBox d) where
  /-- The sub-boxes forming the cover. -/
  boxes : List (IntervalBox d)
  /-- Covering property: every point of `B` belongs to some sub-box in `boxes`. -/
  covers : ∀ ⦃x : Fin d → ℝ⦄, B.mem x → ∃ B' ∈ boxes, B'.mem x

namespace BoxCover

/-- Minimum value of `f` over a nonempty list `L`. -/
def listFoldMin {α : Type*} (f : α → ℝ) : (L : List α) → L ≠ [] → ℝ
  | [a], _ => f a
  | a :: b :: t, _ => min (f a) (listFoldMin f (b :: t) (List.cons_ne_nil _ _))

/-- Maximum value of `f` over a nonempty list `L`. -/
def listFoldMax {α : Type*} (f : α → ℝ) : (L : List α) → L ≠ [] → ℝ
  | [a], _ => f a
  | a :: b :: t, _ => max (f a) (listFoldMax f (b :: t) (List.cons_ne_nil _ _))

/-- Every element value lies at or above `listFoldMin`. -/
lemma listFoldMin_le_mem {α : Type*} (f : α → ℝ) :
    ∀ (L : List α) (hL : L ≠ []) {a : α}, a ∈ L → listFoldMin f L hL ≤ f a
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | a :: b :: t, _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (listFoldMin_le_mem f (b :: t) (List.cons_ne_nil _ _) hmem)

/-- Every element value lies at or below `listFoldMax`. -/
lemma mem_le_listFoldMax {α : Type*} (f : α → ℝ) :
    ∀ (L : List α) (hL : L ≠ []) {a : α}, a ∈ L → f a ≤ listFoldMax f L hL
  | [a], _, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
  | a :: b :: t, _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (mem_le_listFoldMax f (b :: t) (List.cons_ne_nil _ _) hmem) (le_max_right _ _)

/-- Any `BoxCover` of `B` has a nonempty list of sub-boxes because `B` is nonempty. -/
theorem boxes_nonempty {d : ℕ} {B : IntervalBox d} (C : BoxCover B) : C.boxes ≠ [] := by
  intro hemp
  obtain ⟨B', hmem, _⟩ := C.covers B.mem_lo
  rw [hemp] at hmem
  simp at hmem

/-- Trivial one-box cover `[B]` of `B`. -/
def singleton {d : ℕ} (B : IntervalBox d) : BoxCover B where
  boxes := [B]
  covers _ hx := ⟨B, by simp, hx⟩

/-- Full `2^d`-subbox bisection cover of `B` via `IntervalBox.splitAll`. -/
def bisectAll {d : ℕ} (B : IntervalBox d) : BoxCover B where
  boxes := (Finset.univ : Finset (Fin d → Bool)).toList.map B.splitAll
  covers x hx := by
    obtain ⟨s, hs⟩ := (B.mem_iff_exists_splitAll x).mp hx
    exact ⟨B.splitAll s, List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ s), rfl⟩,
      hs⟩

/-- Minimum lower bound across all sub-boxes of `C`. -/
def coverLower {d : ℕ} {B : IntervalBox d} (C : BoxCover B) (lb : IntervalBox d → ℝ) : ℝ :=
  listFoldMin lb C.boxes C.boxes_nonempty

/-- Maximum upper bound across all sub-boxes of `C`. -/
def coverUpper {d : ℕ} {B : IntervalBox d} (C : BoxCover B) (ub : IntervalBox d → ℝ) : ℝ :=
  listFoldMax ub C.boxes C.boxes_nonempty

/-- `C.coverLower lb` lies below `lb B'` for every sub-box `B' ∈ C.boxes`. -/
theorem coverLower_le_of_mem {d : ℕ} {B : IntervalBox d} (C : BoxCover B)
    (lb : IntervalBox d → ℝ) {B' : IntervalBox d} (hB' : B' ∈ C.boxes) :
    C.coverLower lb ≤ lb B' :=
  listFoldMin_le_mem lb C.boxes C.boxes_nonempty hB'

/-- `ub B'` lies below `C.coverUpper ub` for every sub-box `B' ∈ C.boxes`. -/
theorem le_coverUpper_of_mem {d : ℕ} {B : IntervalBox d} (C : BoxCover B)
    (ub : IntervalBox d → ℝ) {B' : IntervalBox d} (hB' : B' ∈ C.boxes) :
    ub B' ≤ C.coverUpper ub :=
  mem_le_listFoldMax ub C.boxes C.boxes_nonempty hB'

end BoxCover

/-- Soundness of box-cover bounding: if `lb B' ≤ f x ≤ ub B'` on every sub-box `B'` of a
cover `C : BoxCover B`, then `C.coverLower lb ≤ f x ≤ C.coverUpper ub` on all of `B`. -/
theorem cover_bounds_sound {d : ℕ} {B : IntervalBox d} (C : BoxCover B)
    (f : (Fin d → ℝ) → ℝ) (lb ub : IntervalBox d → ℝ)
    (hsound : ∀ B' ∈ C.boxes, ∀ x : Fin d → ℝ, B'.mem x → lb B' ≤ f x ∧ f x ≤ ub B') :
    ∀ x : Fin d → ℝ, B.mem x → C.coverLower lb ≤ f x ∧ f x ≤ C.coverUpper ub := by
  intro x hx
  obtain ⟨B', hB', hxB'⟩ := C.covers hx
  obtain ⟨hl, hu⟩ := hsound B' hB' x hxB'
  exact ⟨le_trans (C.coverLower_le_of_mem lb hB') hl,
    le_trans hu (C.le_coverUpper_of_mem ub hB')⟩

end IntervalBoxSection

/-! ### Non-Vacuity and Sharpness Witness -/

section Witness

/-- Non-vacuity and mixed-sign sharpness witness for `IntervalBox`: on `[0, 2] × [-1, 3]` with
`v = ![2, -3]` and `c = 1`, the interior point `![1, 1]` lies strictly between `affineBoxMin` and
`affineBoxMax`. -/
theorem exists_affineBox_strict_witness :
    ∃ (B : IntervalBox 2) (v : Fin 2 → ℝ) (c : ℝ) (x : Fin 2 → ℝ),
      B.mem x ∧ B.affineBoxMin v c < v ⬝ᵥ x + c ∧ v ⬝ᵥ x + c < B.affineBoxMax v c := by
  let B : IntervalBox 2 := ⟨![0, -1], ![2, 3], fun i ↦ by fin_cases i <;> norm_num⟩
  let v : Fin 2 → ℝ := ![2, -3]
  let x : Fin 2 → ℝ := ![1, 1]
  refine ⟨B, v, 1, x, fun i ↦ by fin_cases i <;> norm_num [B, x], ?_, ?_⟩
  · rw [IntervalBox.affineBoxMin_def]
    simp only [dotProduct, Fin.sum_univ_two, vecPos_apply, vecNeg_apply, B, v, x]; norm_num
  · rw [IntervalBox.affineBoxMax_def]
    simp only [dotProduct, Fin.sum_univ_two, vecPos_apply, vecNeg_apply, B, v, x]; norm_num


end Witness

end

end NumericalAnalysis
