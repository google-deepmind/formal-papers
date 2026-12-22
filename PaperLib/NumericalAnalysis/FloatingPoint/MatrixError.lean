module

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entrywise Matrix Norms, Complex Matrix Splitting, and Floating-Point Matrix Error Analysis

Componentwise and normwise forward rounding-error analysis for real and complex matrix operations
(following Higham, *Accuracy and Stability of Numerical Algorithms*, Chapter 3):

1. **Entrywise matrix absolute value (`Matrix.entryAbs`)**: subadditivity, submultiplicativity
   $|A B|_{ik} \le (|A| |B|)_{ik}$, and monotonicity `Matrix.mul_le_mul_of_entry_nonneg` via direct
   entrywise inequalities (without any orphan `PartialOrder` on `Matrix I J ℝ`).
2. **Real and complex matrix max norms and `Matrix.ofReIm`**: `Matrix.maxNorm`,
   `Matrix.complexPairMaxNorm`, `Matrix.ofReIm`, and `Matrix.complexMaxNorm` with full algebraic
   and entrywise APIs.
3. **Floating-point matrix arithmetic (`FloatingPoint`)**: `flMatAdd`, `flMatSub`, `flMatScale`,
   and `flMatMul` with Higham's bound $|A B - \mathrm{fl}(A B)|_{ij} \le ((1+u)^n-1)(|A||B|)_{ij}$,
   explicit binomial quadratic remainder, and $O(u^2)$ asymptotic form.
4. **Higham's Gauss complex matrix multiplication (`FloatingPoint`)**: `complexMatMulRe`,
   `complexMatMulIm`, `GaussMatMulRound` with its `BoundedBy` predicate,
   `flGaussMatMulRe`/`flGaussMatMulIm`/`flGaussMatMul`, and sharp forward bounds in
   multiplicative, quadratic-remainder, and $O(u^2)$ forms.

## References

* Zhen Dai, Lek-Heng Lim, *Numerical stability and tensor nuclear norm*, arXiv:2207.08769 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Matrix

/-! ### Entrywise matrix absolute value -/

section EntryAbs

variable {I J K : Type*}

/-- Entrywise absolute value `|A|` of a real matrix, defined by `(entryAbs A) i j = |A i j|`. -/
def entryAbs (A : Matrix I J ℝ) : Matrix I J ℝ := Matrix.of fun i j ↦ |A i j|

/-- Definitional expansion of `Matrix.entryAbs`. -/
theorem entryAbs_def (A : Matrix I J ℝ) : entryAbs A = Matrix.of fun i j ↦ |A i j| := by rfl

@[simp, grind =] theorem entryAbs_apply (A : Matrix I J ℝ) (i : I) (j : J) :
    entryAbs A i j = |A i j| := by rfl

theorem entryAbs_nonneg (A : Matrix I J ℝ) (i : I) (j : J) : 0 ≤ entryAbs A i j := abs_nonneg _

@[simp, grind =] theorem entryAbs_zero : entryAbs (0 : Matrix I J ℝ) = 0 := by ext i j; simp

@[simp, grind =] theorem entryAbs_neg (A : Matrix I J ℝ) : entryAbs (-A) = entryAbs A := by
  ext i j; simp

@[simp, grind =] theorem entryAbs_smul (c : ℝ) (A : Matrix I J ℝ) :
    entryAbs (c • A) = |c| • entryAbs A := by ext i j; simp [abs_mul]

/-- Entrywise triangle inequality for matrix addition. -/
theorem entryAbs_add_le (A B : Matrix I J ℝ) (i : I) (j : J) :
    entryAbs (A + B) i j ≤ (entryAbs A + entryAbs B) i j := by
  simpa only [entryAbs_apply, Matrix.add_apply] using abs_add_le (A i j) (B i j)

/-- Entrywise triangle inequality for matrix subtraction. -/
theorem entryAbs_sub_le (A B : Matrix I J ℝ) (i : I) (j : J) :
    entryAbs (A - B) i j ≤ (entryAbs A + entryAbs B) i j := by
  simpa only [entryAbs_apply, Matrix.sub_apply, Matrix.add_apply] using abs_sub (A i j) (B i j)

@[simp, grind =] theorem entryAbs_eq_zero_iff (A : Matrix I J ℝ) : entryAbs A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact entryAbs_zero⟩
  ext i j; exact abs_eq_zero.mp (by rw [← entryAbs_apply, h]; rfl)

theorem entryAbs_le_iff (A B : Matrix I J ℝ) :
    (∀ i j, entryAbs A i j ≤ B i j) ↔ ∀ i j, |A i j| ≤ B i j := Iff.rfl

/-- Entrywise submultiplicativity: `entryAbs (A * B) i k ≤ (entryAbs A * entryAbs B) i k`. -/
theorem entryAbs_mul_le [Fintype J] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (i : I) (k : K) :
    entryAbs (A * B) i k ≤ (entryAbs A * entryAbs B) i k := by
  simp only [entryAbs_apply, Matrix.mul_apply]
  calc |∑ j : J, A i j * B j k|
      ≤ ∑ j : J, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : J, |A i j| * |B j k| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _

/-- Monotonicity of matrix multiplication for entrywise nonnegative matrices. -/
theorem mul_le_mul_of_entry_nonneg [Fintype J] {A₁ A₂ : Matrix I J ℝ} {B₁ B₂ : Matrix J K ℝ}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ j k, B₁ j k ≤ B₂ j k)
    (hB₁ : ∀ j k, 0 ≤ B₁ j k) (hA₂ : ∀ i j, 0 ≤ A₂ i j) (i : I) (k : K) :
    (A₁ * B₁) i k ≤ (A₂ * B₂) i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul (hA i j) (hB j k) (hB₁ j k) (hA₂ i j)

end EntryAbs

/-! ### Real and complex matrix max norms and `Matrix.ofReIm` -/

section MaxNorm

open scoped Matrix.Norms.Elementwise

variable {I J K : Type*}

/-- Non-scoped alias for the elementwise supremum (max) norm `max_{i,j} |A i j|` on
`Matrix I J ℝ` (from `Matrix.Norms.Elementwise`). -/
noncomputable def maxNorm [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ := ‖A‖

theorem maxNorm_def [Fintype I] [Fintype J] (A : Matrix I J ℝ) : maxNorm A = ‖A‖ := by rfl

theorem maxNorm_nonneg [Fintype I] [Fintype J] (A : Matrix I J ℝ) : 0 ≤ maxNorm A := norm_nonneg A

theorem abs_apply_le_maxNorm [Fintype I] [Fintype J] (A : Matrix I J ℝ) (i : I) (j : J) :
    |A i j| ≤ maxNorm A := by
  rw [maxNorm_def, ← Real.norm_eq_abs]; exact Matrix.norm_apply_le_norm A

theorem maxNorm_le_iff [Fintype I] [Fintype J] {A : Matrix I J ℝ} {r : ℝ} (hr : 0 ≤ r) :
    maxNorm A ≤ r ↔ ∀ i j, |A i j| ≤ r := by
  rw [maxNorm_def, Matrix.norm_le_iff hr]; simp only [Real.norm_eq_abs]

@[simp, grind =] theorem maxNorm_zero [Fintype I] [Fintype J] :
    maxNorm (0 : Matrix I J ℝ) = 0 := norm_zero

@[simp, grind =] theorem maxNorm_neg [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    maxNorm (-A) = maxNorm A := norm_neg A

@[simp, grind =] theorem maxNorm_smul [Fintype I] [Fintype J] (c : ℝ) (A : Matrix I J ℝ) :
    maxNorm (c • A) = |c| * maxNorm A := by
  rw [maxNorm_def, maxNorm_def, norm_smul, Real.norm_eq_abs]

theorem maxNorm_add_le [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    maxNorm (A + B) ≤ maxNorm A + maxNorm B := norm_add_le A B

@[simp, grind =] theorem maxNorm_eq_zero_iff [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    maxNorm A = 0 ↔ A = 0 := norm_eq_zero

/-- Monotonicity of `maxNorm` under an entrywise absolute-value bound. -/
theorem maxNorm_mono_of_entryAbs_le [Fintype I] [Fintype J] {A B : Matrix I J ℝ}
    (h : ∀ i j, entryAbs A i j ≤ B i j) : maxNorm A ≤ maxNorm B := by
  rw [maxNorm_le_iff (maxNorm_nonneg B)]
  exact fun i j ↦ le_trans (h i j) (le_trans (le_abs_self _) (abs_apply_le_maxNorm B i j))

/-- Submultiplicativity of `maxNorm` up to the inner dimension `Fintype.card J`. -/
theorem maxNorm_mul_le [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    maxNorm (A * B) ≤ (Fintype.card J : ℝ) * maxNorm A * maxNorm B := by
  have hA := maxNorm_nonneg A; have hB := maxNorm_nonneg B
  rw [maxNorm_le_iff (by positivity)]
  intro i k; simp only [Matrix.mul_apply]
  calc |∑ j : J, A i j * B j k|
      ≤ ∑ j : J, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, maxNorm A * maxNorm B := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (abs_apply_le_maxNorm A i j)
          (abs_apply_le_maxNorm B j k) (abs_nonneg _) hA
    _ = (Fintype.card J : ℝ) * maxNorm A * maxNorm B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Pairwise max norm `max (maxNorm A) (maxNorm B)` for split real/imaginary matrices. -/
noncomputable def complexPairMaxNorm [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  max (maxNorm A) (maxNorm B)

theorem complexPairMaxNorm_def [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    complexPairMaxNorm A B = max (maxNorm A) (maxNorm B) := by rfl

theorem complexPairMaxNorm_le_iff [Fintype I] [Fintype J] {A B : Matrix I J ℝ} {r : ℝ}
    (hr : 0 ≤ r) :
    complexPairMaxNorm A B ≤ r ↔ (∀ i j, |A i j| ≤ r) ∧ (∀ i j, |B i j| ≤ r) := by
  rw [complexPairMaxNorm_def, max_le_iff, maxNorm_le_iff hr, maxNorm_le_iff hr]

theorem complexPairMaxNorm_nonneg [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    0 ≤ complexPairMaxNorm A B := le_trans (maxNorm_nonneg A) (le_max_left _ _)

@[simp, grind =] theorem complexPairMaxNorm_zero [Fintype I] [Fintype J] :
    complexPairMaxNorm (0 : Matrix I J ℝ) 0 = 0 := by simp [complexPairMaxNorm_def]

@[simp, grind =] theorem complexPairMaxNorm_neg [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    complexPairMaxNorm (-A) (-B) = complexPairMaxNorm A B := by simp [complexPairMaxNorm_def]

theorem complexPairMaxNorm_add_le [Fintype I] [Fintype J] (A₁ B₁ A₂ B₂ : Matrix I J ℝ) :
    complexPairMaxNorm (A₁ + A₂) (B₁ + B₂) ≤
      complexPairMaxNorm A₁ B₁ + complexPairMaxNorm A₂ B₂ := by
  rw [complexPairMaxNorm_def, complexPairMaxNorm_def, complexPairMaxNorm_def]
  exact max_le
    (le_trans (maxNorm_add_le A₁ A₂) (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (le_trans (maxNorm_add_le B₁ B₂) (add_le_add (le_max_right _ _) (le_max_right _ _)))

@[simp, grind =] theorem complexPairMaxNorm_smul [Fintype I] [Fintype J]
    (c : ℝ) (A B : Matrix I J ℝ) :
    complexPairMaxNorm (c • A) (c • B) = |c| * complexPairMaxNorm A B := by
  rw [complexPairMaxNorm_def, complexPairMaxNorm_def, maxNorm_smul, maxNorm_smul,
    mul_max_of_nonneg _ _ (abs_nonneg c)]

@[simp, grind =] theorem complexPairMaxNorm_eq_zero_iff [Fintype I] [Fintype J]
    (A B : Matrix I J ℝ) : complexPairMaxNorm A B = 0 ↔ A = 0 ∧ B = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact complexPairMaxNorm_zero⟩
  exact ⟨(maxNorm_eq_zero_iff A).mp (le_antisymm (h ▸ le_max_left _ _) (maxNorm_nonneg A)),
    (maxNorm_eq_zero_iff B).mp (le_antisymm (h ▸ le_max_right _ _) (maxNorm_nonneg B))⟩

theorem complexPairMaxNorm_mono [Fintype I] [Fintype J] {A₁ B₁ A₂ B₂ : Matrix I J ℝ}
    (hA : ∀ i j, entryAbs A₁ i j ≤ A₂ i j) (hB : ∀ i j, entryAbs B₁ i j ≤ B₂ i j) :
    complexPairMaxNorm A₁ B₁ ≤ complexPairMaxNorm A₂ B₂ :=
  max_le_max (maxNorm_mono_of_entryAbs_le hA) (maxNorm_mono_of_entryAbs_le hB)

theorem abs_re_le_complexPairMaxNorm [Fintype I] [Fintype J]
    (A B : Matrix I J ℝ) (i : I) (j : J) : |A i j| ≤ complexPairMaxNorm A B :=
  le_trans (abs_apply_le_maxNorm A i j) (le_max_left _ _)

theorem abs_im_le_complexPairMaxNorm [Fintype I] [Fintype J]
    (A B : Matrix I J ℝ) (i : I) (j : J) : |B i j| ≤ complexPairMaxNorm A B :=
  le_trans (abs_apply_le_maxNorm B i j) (le_max_right _ _)

/-- Construct a complex matrix `A + i B` from real and imaginary part matrices. -/
def ofReIm (A B : Matrix I J ℝ) : Matrix I J ℂ := Matrix.of fun i j ↦ ⟨A i j, B i j⟩

@[simp, grind =] theorem ofReIm_apply (A B : Matrix I J ℝ) (i : I) (j : J) :
    ofReIm A B i j = ⟨A i j, B i j⟩ := by rfl

theorem ofReIm_apply_re (A B : Matrix I J ℝ) (i : I) (j : J) :
    (ofReIm A B i j).re = A i j := by rfl

theorem ofReIm_apply_im (A B : Matrix I J ℝ) (i : I) (j : J) :
    (ofReIm A B i j).im = B i j := by rfl

@[simp, grind =] theorem map_re_ofReIm (A B : Matrix I J ℝ) :
    (ofReIm A B).map Complex.re = A := by ext i j; simp

@[simp, grind =] theorem map_im_ofReIm (A B : Matrix I J ℝ) :
    (ofReIm A B).map Complex.im = B := by ext i j; simp

@[simp, grind =] theorem ofReIm_re_im (Z : Matrix I J ℂ) :
    ofReIm (Z.map Complex.re) (Z.map Complex.im) = Z := by
  ext i j; apply Complex.ext <;> simp

theorem ofReIm_inj {A₁ B₁ A₂ B₂ : Matrix I J ℝ} :
    ofReIm A₁ B₁ = ofReIm A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← map_re_ofReIm A₁ B₁, ← map_re_ofReIm A₂ B₂, h]
  · rw [← map_im_ofReIm A₁ B₁, ← map_im_ofReIm A₂ B₂, h]

@[simp, grind =] theorem ofReIm_zero : ofReIm (0 : Matrix I J ℝ) 0 = 0 := by
  ext i j; apply Complex.ext <;> simp

@[simp, grind =] theorem ofReIm_one [DecidableEq I] : ofReIm (1 : Matrix I I ℝ) 0 = 1 := by
  ext i j; apply Complex.ext <;> (by_cases h : i = j <;> simp [Matrix.one_apply, h])

@[simp, grind =] theorem ofReIm_add (A₁ B₁ A₂ B₂ : Matrix I J ℝ) :
    ofReIm A₁ B₁ + ofReIm A₂ B₂ = ofReIm (A₁ + A₂) (B₁ + B₂) := by
  ext i j; apply Complex.ext <;> simp

@[simp, grind =] theorem ofReIm_sub (A₁ B₁ A₂ B₂ : Matrix I J ℝ) :
    ofReIm A₁ B₁ - ofReIm A₂ B₂ = ofReIm (A₁ - A₂) (B₁ - B₂) := by
  ext i j; apply Complex.ext <;> simp

@[simp, grind =] theorem ofReIm_smul (c : ℝ) (A B : Matrix I J ℝ) :
    c • ofReIm A B = ofReIm (c • A) (c • B) := by
  ext i j; apply Complex.ext <;> simp

/-- Multiplication law `(A + i B) * (C + i D) = (A * C - B * D) + i (A * D + B * C)`. -/
@[simp, grind =] theorem ofReIm_mul [Fintype J]
    (A B : Matrix I J ℝ) (C D : Matrix J K ℝ) :
    ofReIm A B * ofReIm C D = ofReIm (A * C - B * D) (A * D + B * C) := by
  ext i k; apply Complex.ext
  · simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]
  · simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

/-- Componentwise real/imaginary max norm `max (maxNorm (Re Z)) (maxNorm (Im Z))`. -/
noncomputable def complexMaxNorm [Fintype I] [Fintype J] (Z : Matrix I J ℂ) : ℝ :=
  complexPairMaxNorm (Z.map Complex.re) (Z.map Complex.im)

theorem complexMaxNorm_def [Fintype I] [Fintype J] (Z : Matrix I J ℂ) :
    complexMaxNorm Z = complexPairMaxNorm (Z.map Complex.re) (Z.map Complex.im) := by rfl

@[simp, grind =] theorem complexMaxNorm_ofReIm [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    complexMaxNorm (ofReIm A B) = complexPairMaxNorm A B := by
  rw [complexMaxNorm_def, map_re_ofReIm, map_im_ofReIm]

theorem complexMaxNorm_le_iff [Fintype I] [Fintype J] {Z : Matrix I J ℂ} {r : ℝ} (hr : 0 ≤ r) :
    complexMaxNorm Z ≤ r ↔ (∀ i j, |(Z i j).re| ≤ r) ∧ (∀ i j, |(Z i j).im| ≤ r) := by
  rw [complexMaxNorm_def, complexPairMaxNorm_le_iff hr]; simp only [Matrix.map_apply]

theorem complexMaxNorm_nonneg [Fintype I] [Fintype J] (Z : Matrix I J ℂ) :
    0 ≤ complexMaxNorm Z := complexPairMaxNorm_nonneg _ _

@[simp, grind =] theorem complexMaxNorm_zero [Fintype I] [Fintype J] :
    complexMaxNorm (0 : Matrix I J ℂ) = 0 := by
  rw [← ofReIm_zero, complexMaxNorm_ofReIm, complexPairMaxNorm_zero]

@[simp, grind =] theorem complexMaxNorm_neg [Fintype I] [Fintype J] (Z : Matrix I J ℂ) :
    complexMaxNorm (-Z) = complexMaxNorm Z := by
  rw [complexMaxNorm_def, complexMaxNorm_def]
  have hre : (-Z).map Complex.re = -(Z.map Complex.re) := by ext i j; simp
  have him : (-Z).map Complex.im = -(Z.map Complex.im) := by ext i j; simp
  rw [hre, him, complexPairMaxNorm_neg]

theorem complexMaxNorm_add_le [Fintype I] [Fintype J] (Z₁ Z₂ : Matrix I J ℂ) :
    complexMaxNorm (Z₁ + Z₂) ≤ complexMaxNorm Z₁ + complexMaxNorm Z₂ := by
  rw [complexMaxNorm_def, complexMaxNorm_def, complexMaxNorm_def]
  have hre : (Z₁ + Z₂).map Complex.re = Z₁.map Complex.re + Z₂.map Complex.re := by ext i j; simp
  have him : (Z₁ + Z₂).map Complex.im = Z₁.map Complex.im + Z₂.map Complex.im := by ext i j; simp
  rw [hre, him]; exact complexPairMaxNorm_add_le _ _ _ _

theorem complexMaxNorm_sub_comm [Fintype I] [Fintype J] (Z₁ Z₂ : Matrix I J ℂ) :
    complexMaxNorm (Z₁ - Z₂) = complexMaxNorm (Z₂ - Z₁) := by
  rw [← complexMaxNorm_neg, neg_sub]

@[simp, grind =] theorem complexMaxNorm_eq_zero_iff [Fintype I] [Fintype J] (Z : Matrix I J ℂ) :
    complexMaxNorm Z = 0 ↔ Z = 0 := by
  rw [complexMaxNorm_def, complexPairMaxNorm_eq_zero_iff]
  refine ⟨fun ⟨hre, him⟩ ↦ by rw [← ofReIm_re_im Z, hre, him, ofReIm_zero], ?_⟩
  rintro rfl; constructor <;> (ext i j; simp)

theorem abs_re_le_complexMaxNorm [Fintype I] [Fintype J] (Z : Matrix I J ℂ) (i : I) (j : J) :
    |(Z i j).re| ≤ complexMaxNorm Z :=
  abs_re_le_complexPairMaxNorm (Z.map Complex.re) (Z.map Complex.im) i j

theorem abs_im_le_complexMaxNorm [Fintype I] [Fintype J] (Z : Matrix I J ℂ) (i : I) (j : J) :
    |(Z i j).im| ≤ complexMaxNorm Z :=
  abs_im_le_complexPairMaxNorm (Z.map Complex.re) (Z.map Complex.im) i j

end MaxNorm

end Matrix

namespace FloatingPoint

/-! ### Floating-point real matrix operations and Higham bounds -/

section RealMatrixOps

variable {I J K : Type*}

/-- Entrywise floating-point matrix addition. -/
def flMatAdd (A B δ : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flAdd (A i j) (B i j) (δ i j)

/-- Entrywise floating-point matrix subtraction. -/
def flMatSub (A B δ : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flSub (A i j) (B i j) (δ i j)

/-- Entrywise floating-point scalar-matrix multiplication. -/
def flMatScale (c : ℝ) (A δ : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flMul c (A i j) (δ i j)

@[simp, grind =] theorem flMatAdd_apply (A B δ : Matrix I J ℝ) (i : I) (j : J) :
    flMatAdd A B δ i j = (A i j + B i j) * (1 + δ i j) := flAdd_def (A i j) (B i j) (δ i j)

@[simp, grind =] theorem flMatSub_apply (A B δ : Matrix I J ℝ) (i : I) (j : J) :
    flMatSub A B δ i j = (A i j - B i j) * (1 + δ i j) := flSub_def (A i j) (B i j) (δ i j)

@[simp, grind =] theorem flMatScale_apply (c : ℝ) (A δ : Matrix I J ℝ) (i : I) (j : J) :
    flMatScale c A δ i j = c * A i j * (1 + δ i j) := flMul_def c (A i j) (δ i j)

@[simp, grind =] theorem flMatAdd_zero_pert (A B : Matrix I J ℝ) :
    flMatAdd A B 0 = A + B := by ext i j; simp

@[simp, grind =] theorem flMatSub_zero_pert (A B : Matrix I J ℝ) :
    flMatSub A B 0 = A - B := by ext i j; simp

@[simp, grind =] theorem flMatScale_zero_pert (c : ℝ) (A : Matrix I J ℝ) :
    flMatScale c A 0 = c • A := by ext i j; simp

private theorem abs_one_add_le_of_abs_le {δ u : ℝ} (hδ : |δ| ≤ u) : |1 + δ| ≤ 1 + u := by
  calc |1 + δ| ≤ |1| + |δ| := abs_add_le 1 δ
    _ = 1 + |δ| := by simp
    _ ≤ 1 + u := by linarith

/-- Exact componentwise rounding error bound for `flMatAdd`. -/
theorem entryAbs_add_sub_flMatAdd_le (A B δ : Matrix I J ℝ) {u : ℝ}
    (hδ : ∀ i j, |δ i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (A + B - flMatAdd A B δ) i j ≤ (u • Matrix.entryAbs (A + B)) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.add_apply, flMatAdd_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hid : A i j + B i j - (A i j + B i j) * (1 + δ i j) = -(δ i j * (A i j + B i j)) := by ring
  rw [hid, abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_right (hδ i j) (abs_nonneg _)

/-- Perturbed addition error bound for `flMatAdd`. -/
theorem entryAbs_add_sub_flMatAdd_of_le {A B Ahat Bhat δ EA EB MA MB : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hEA : ∀ i j, Matrix.entryAbs (A - Ahat) i j ≤ EA i j)
    (hEB : ∀ i j, Matrix.entryAbs (B - Bhat) i j ≤ EB i j)
    (hMA : ∀ i j, Matrix.entryAbs Ahat i j ≤ MA i j)
    (hMB : ∀ i j, Matrix.entryAbs Bhat i j ≤ MB i j) (i : I) (j : J) :
    Matrix.entryAbs (A + B - flMatAdd Ahat Bhat δ) i j ≤ (EA + EB + u • (MA + MB)) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.add_apply, flMatAdd_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [show A i j + B i j - (Ahat i j + Bhat i j) * (1 + δ i j) =
      (A i j - Ahat i j) + (B i j - Bhat i j) - (Ahat i j + Bhat i j) * δ i j by ring]
  have h4 : |(Ahat i j + Bhat i j) * δ i j| ≤ u * (MA i j + MB i j) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hδ i j) (le_trans (abs_add_le _ _) (add_le_add (hMA i j) (hMB i j)))
      (abs_nonneg _) hu
  linarith [show |A i j - Ahat i j| ≤ EA i j from hEA i j,
    show |B i j - Bhat i j| ≤ EB i j from hEB i j, abs_add_le (A i j - Ahat i j) (B i j - Bhat i j),
    abs_sub ((A i j - Ahat i j) + (B i j - Bhat i j)) ((Ahat i j + Bhat i j) * δ i j)]

/-- Magnitude propagation for `flMatAdd`. -/
theorem entryAbs_flMatAdd_of_le {Ahat Bhat δ MA MB : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hMA : ∀ i j, Matrix.entryAbs Ahat i j ≤ MA i j)
    (hMB : ∀ i j, Matrix.entryAbs Bhat i j ≤ MB i j) (i : I) (j : J) :
    Matrix.entryAbs (flMatAdd Ahat Bhat δ) i j ≤ ((1 + u) • (MA + MB)) i j := by
  simp only [Matrix.entryAbs_apply, flMatAdd_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]; rw [abs_mul, mul_comm]
  exact mul_le_mul (abs_one_add_le_of_abs_le (hδ i j))
    (le_trans (abs_add_le _ _) (add_le_add (hMA i j) (hMB i j))) (abs_nonneg _) (by linarith)

/-- Perturbed subtraction error bound for `flMatSub`. -/
theorem entryAbs_sub_sub_flMatSub_of_le {A B Ahat Bhat δ EA EB MA MB : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hEA : ∀ i j, Matrix.entryAbs (A - Ahat) i j ≤ EA i j)
    (hEB : ∀ i j, Matrix.entryAbs (B - Bhat) i j ≤ EB i j)
    (hMA : ∀ i j, Matrix.entryAbs Ahat i j ≤ MA i j)
    (hMB : ∀ i j, Matrix.entryAbs Bhat i j ≤ MB i j) (i : I) (j : J) :
    Matrix.entryAbs (A - B - flMatSub Ahat Bhat δ) i j ≤ (EA + EB + u • (MA + MB)) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.add_apply, flMatSub_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [show A i j - B i j - (Ahat i j - Bhat i j) * (1 + δ i j) =
      (A i j - Ahat i j) - (B i j - Bhat i j) - (Ahat i j - Bhat i j) * δ i j by ring]
  have h4 : |(Ahat i j - Bhat i j) * δ i j| ≤ u * (MA i j + MB i j) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (hδ i j) (le_trans (abs_sub _ _) (add_le_add (hMA i j) (hMB i j)))
      (abs_nonneg _) hu
  linarith [show |A i j - Ahat i j| ≤ EA i j from hEA i j,
    show |B i j - Bhat i j| ≤ EB i j from hEB i j, abs_sub (A i j - Ahat i j) (B i j - Bhat i j),
    abs_sub ((A i j - Ahat i j) - (B i j - Bhat i j)) ((Ahat i j - Bhat i j) * δ i j)]

/-- Magnitude propagation for `flMatSub`. -/
theorem entryAbs_flMatSub_of_le {Ahat Bhat δ MA MB : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hMA : ∀ i j, Matrix.entryAbs Ahat i j ≤ MA i j)
    (hMB : ∀ i j, Matrix.entryAbs Bhat i j ≤ MB i j) (i : I) (j : J) :
    Matrix.entryAbs (flMatSub Ahat Bhat δ) i j ≤ ((1 + u) • (MA + MB)) i j := by
  simp only [Matrix.entryAbs_apply, flMatSub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]; rw [abs_mul, mul_comm]
  exact mul_le_mul (abs_one_add_le_of_abs_le (hδ i j))
    (le_trans (abs_sub _ _) (add_le_add (hMA i j) (hMB i j))) (abs_nonneg _) (by linarith)

/-- Exact rounding error bound for `flMatScale`. -/
theorem entryAbs_smul_sub_flMatScale_le (c : ℝ) (A δ : Matrix I J ℝ) {u : ℝ}
    (hδ : ∀ i j, |δ i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (c • A - flMatScale c A δ) i j ≤ ((u * |c|) • Matrix.entryAbs A) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, flMatScale_apply,
    smul_eq_mul]
  have hid : c * A i j - c * A i j * (1 + δ i j) = -(δ i j * (c * A i j)) := by ring
  rw [hid, abs_neg, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hδ i j) (abs_nonneg c)) (abs_nonneg _)

/-- Magnitude bound for `flMatScale`. -/
theorem entryAbs_flMatScale_le (c : ℝ) (A δ : Matrix I J ℝ) {u : ℝ}
    (hδ : ∀ i j, |δ i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (flMatScale c A δ) i j ≤ (((1 + u) * |c|) • Matrix.entryAbs A) i j := by
  simp only [Matrix.entryAbs_apply, flMatScale_apply, Matrix.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_mul]
  calc |c| * |A i j| * |1 + δ i j| = |1 + δ i j| * |c| * |A i j| := by ring
    _ ≤ (1 + u) * |c| * |A i j| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_one_add_le_of_abs_le (hδ i j)) (abs_nonneg c))
        (abs_nonneg _)

/-- Perturbed scaling error bound for `flMatScale`. -/
theorem entryAbs_smul_sub_flMatScale_of_le (c : ℝ) {A Ahat δ EA MA : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u)
    (hEA : ∀ i j, Matrix.entryAbs (A - Ahat) i j ≤ EA i j)
    (hMA : ∀ i j, Matrix.entryAbs Ahat i j ≤ MA i j) (i : I) (j : J) :
    Matrix.entryAbs (c • A - flMatScale c Ahat δ) i j ≤ (|c| • EA + (u * |c|) • MA) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    flMatScale_apply, smul_eq_mul]
  have hid : c * A i j - c * Ahat i j * (1 + δ i j) =
      c * (A i j - Ahat i j) - c * Ahat i j * δ i j := by ring
  rw [hid]
  have h1 : |c * (A i j - Ahat i j)| ≤ |c| * EA i j := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hEA i j) (abs_nonneg c)
  have h2 : |c * Ahat i j * δ i j| ≤ u * |c| * MA i j := by
    rw [abs_mul, abs_mul]
    calc |c| * |Ahat i j| * |δ i j| = |δ i j| * (|c| * |Ahat i j|) := by ring
      _ ≤ u * (|c| * MA i j) := mul_le_mul (hδ i j)
          (mul_le_mul_of_nonneg_left (hMA i j) (abs_nonneg c)) (by positivity) hu
      _ = u * |c| * MA i j := by ring
  exact le_trans (abs_sub _ _) (add_le_add h1 h2)

/-- Conventional floating-point matrix multiplication computed via entrywise inner products. -/
def flMatMul {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) J ℝ)
    (δ η : I → J → Fin n → ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ flDot (fun k ↦ A i k) (fun k ↦ B k j) (δ i j) (η i j)

@[simp, grind =] theorem flMatMul_apply {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) (δ η : I → J → Fin n → ℝ) (i : I) (j : J) :
    flMatMul A B δ η i j = flDot (fun k ↦ A i k) (fun k ↦ B k j) (δ i j) (η i j) := by rfl

@[simp, grind =] theorem flMatMul_zero_pert {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) : flMatMul A B 0 0 = A * B := by ext i j; simp [Matrix.mul_apply]

/-- Entrywise error bound for conventional floating-point matrix multiplication
(multiplicative form). -/
theorem entryAbs_mul_sub_flMatMul_le_mul {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) (δ η : I → J → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (A * B - flMatMul A B δ η) i j ≤
      (((1 + u) ^ n - 1) • (Matrix.entryAbs A * Matrix.entryAbs B)) i j := by
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.mul_apply, flMatMul_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact abs_dot_sub_flDot_le_mul (fun k ↦ A i k) (fun k ↦ B k j) (δ i j) (η i j)
    hu (hδ i j) (hη i j)

/-- Magnitude propagation for conventional floating-point matrix multiplication. -/
theorem entryAbs_flMatMul_le {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) J ℝ)
    (δ η : I → J → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (flMatMul A B δ η) i j ≤
      ((1 + u) ^ n • (Matrix.entryAbs A * Matrix.entryAbs B)) i j := by
  have herr := entryAbs_mul_sub_flMatMul_le_mul A B δ η hu hδ hη i j
  have hab := Matrix.entryAbs_mul_le A B i j
  simp only [Matrix.entryAbs_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at herr hab ⊢
  have htri : |flMatMul A B δ η i j| - |(A * B) i j| ≤ |(A * B) i j - flMatMul A B δ η i j| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  linarith

/-- Entrywise error bound for conventional floating-point matrix multiplication
(linear-plus-quadratic form). -/
theorem entryAbs_mul_sub_flMatMul_le {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) (δ η : I → J → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (A * B - flMatMul A B δ η) i j ≤
      (((n : ℝ) * u + binomQuadRem n u) • (Matrix.entryAbs A * Matrix.entryAbs B)) i j := by
  rw [← one_add_pow_sub_one_eq_add_binomQuadRem]
  exact entryAbs_mul_sub_flMatMul_le_mul A B δ η hu hδ hη i j

private theorem isBigO_max_zero_sub_linear_of_pow_bound {f : ℝ → ℝ} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u : ℝ, 0 ≤ u → f u ≤ ((1 + u) ^ k - 1) * M) :
    (fun u : ℝ ↦ max 0 (f u - (k : ℝ) * u * M)) =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  have hC : 0 ≤ binomQuadCoeff k 1 * M := mul_nonneg (binomQuadCoeff_nonneg k zero_le_one) hM
  refine isBigO_mul_sq_of_nonneg_of_le_one (C := binomQuadCoeff k 1 * M) fun u hu hu1 ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg u)) ?_
  have hbound := hf u hu
  rw [one_add_pow_sub_one_eq_add_binomQuadRem, binomQuadRem_eq_binomQuadCoeff_mul_sq] at hbound
  have hmono : binomQuadCoeff k u ≤ binomQuadCoeff k 1 := binomQuadCoeff_mono_right k hu hu1
  have hterm : binomQuadCoeff k u * u ^ 2 * M ≤ binomQuadCoeff k 1 * M * u ^ 2 := by
    calc binomQuadCoeff k u * u ^ 2 * M = binomQuadCoeff k u * M * u ^ 2 := by ring
      _ ≤ binomQuadCoeff k 1 * M * u ^ 2 := by gcongr
  linarith

/-- Asymptotic $O(u^2)$ remainder bound for conventional matrix multiplication in
`Matrix.maxNorm`. -/
theorem isBigO_mul_sub_flMatMul [Fintype I] [Fintype J] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) J ℝ) (δ η : ℝ → I → J → Fin n → ℝ)
    (hδ : ∀ u : ℝ, 0 ≤ u → ∀ i j k, |δ u i j k| ≤ u)
    (hη : ∀ u : ℝ, 0 ≤ u → ∀ i j k, |η u i j k| ≤ u) :
    (fun u : ℝ ↦ max 0
      (Matrix.maxNorm (A * B - flMatMul A B (δ u) (η u)) -
        (n : ℝ) * u * Matrix.maxNorm (Matrix.entryAbs A * Matrix.entryAbs B)))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  refine isBigO_max_zero_sub_linear_of_pow_bound (Matrix.maxNorm_nonneg _) fun u hu ↦ ?_
  have hmat := entryAbs_mul_sub_flMatMul_le_mul A B (δ u) (η u) hu (hδ u hu) (hη u hu)
  have hcoeff : 0 ≤ (1 + u) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  calc Matrix.maxNorm (A * B - flMatMul A B (δ u) (η u))
      ≤ Matrix.maxNorm (((1 + u) ^ n - 1) • (Matrix.entryAbs A * Matrix.entryAbs B)) :=
        Matrix.maxNorm_mono_of_entryAbs_le hmat
    _ = ((1 + u) ^ n - 1) * Matrix.maxNorm (Matrix.entryAbs A * Matrix.entryAbs B) := by
        rw [Matrix.maxNorm_smul, abs_of_nonneg hcoeff]

end RealMatrixOps

/-! ### Higham's Gauss complex matrix multiplication error analysis -/

section GaussComplexMatMul

variable {I J : Type*}

/-- Exact real part `A * C - B * D` of the complex matrix product `(A + i B)(C + i D)`. -/
def complexMatMulRe {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) :
    Matrix I J ℝ := A * C - B * D

/-- Exact imaginary part `A * D + B * C` of the complex matrix product `(A + i B)(C + i D)`. -/
def complexMatMulIm {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) :
    Matrix I J ℝ := A * D + B * C

theorem complexMatMulRe_def {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) : complexMatMulRe A B C D = A * C - B * D := by rfl

theorem complexMatMulIm_def {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) : complexMatMulIm A B C D = A * D + B * C := by rfl

theorem ofReIm_complexMatMul {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) :
    Matrix.ofReIm (complexMatMulRe A B C D) (complexMatMulIm A B C D) =
      Matrix.ofReIm A B * Matrix.ofReIm C D := by
  rw [Matrix.ofReIm_mul, complexMatMulRe_def, complexMatMulIm_def]

/-- Rounding-error schedule for Gauss's 3-multiplication complex matrix product. -/
@[ext] structure GaussMatMulRound (I J : Type*) (n : ℕ) where
  /-- Multiplication rounding errors for `P₁ = fl(A * C)`. -/
  mulAC : I → J → Fin n → ℝ
  /-- Addition rounding errors for `P₁ = fl(A * C)`. -/
  addAC : I → J → Fin n → ℝ
  /-- Multiplication rounding errors for `P₂ = fl(B * D)`. -/
  mulBD : I → J → Fin n → ℝ
  /-- Addition rounding errors for `P₂ = fl(B * D)`. -/
  addBD : I → J → Fin n → ℝ
  /-- Entrywise rounding errors for `S_A = fl(A + B)`. -/
  sumAB : Matrix I (Fin n) ℝ
  /-- Entrywise rounding errors for `S_C = fl(C + D)`. -/
  sumCD : Matrix (Fin n) J ℝ
  /-- Multiplication rounding errors for `P₃ = fl(S_A * S_C)`. -/
  mulSum : I → J → Fin n → ℝ
  /-- Addition rounding errors for `P₃ = fl(S_A * S_C)`. -/
  addSum : I → J → Fin n → ℝ
  /-- Entrywise subtraction rounding errors for `E = fl(P₁ - P₂)`. -/
  subRe : Matrix I J ℝ
  /-- Entrywise subtraction rounding errors for `T = fl(P₃ - P₁)`. -/
  subIm1 : Matrix I J ℝ
  /-- Entrywise subtraction rounding errors for `F = fl(T - P₂)`. -/
  subIm2 : Matrix I J ℝ

namespace GaussMatMulRound

/-- Unit-roundoff bound predicate: every rounding perturbation in `ρ` has `|·| ≤ u`. -/
def BoundedBy {n : ℕ} (ρ : GaussMatMulRound I J n) (u : ℝ) : Prop :=
  (∀ i j k, |ρ.mulAC i j k| ≤ u) ∧ (∀ i j k, |ρ.addAC i j k| ≤ u) ∧
  (∀ i j k, |ρ.mulBD i j k| ≤ u) ∧ (∀ i j k, |ρ.addBD i j k| ≤ u) ∧
  (∀ i k, |ρ.sumAB i k| ≤ u) ∧ (∀ k j, |ρ.sumCD k j| ≤ u) ∧
  (∀ i j k, |ρ.mulSum i j k| ≤ u) ∧ (∀ i j k, |ρ.addSum i j k| ≤ u) ∧
  (∀ i j, |ρ.subRe i j| ≤ u) ∧ (∀ i j, |ρ.subIm1 i j| ≤ u) ∧ (∀ i j, |ρ.subIm2 i j| ≤ u)

theorem boundedBy_iff {n : ℕ} (ρ : GaussMatMulRound I J n) (u : ℝ) :
    ρ.BoundedBy u ↔
      (∀ i j k, |ρ.mulAC i j k| ≤ u) ∧ (∀ i j k, |ρ.addAC i j k| ≤ u) ∧
      (∀ i j k, |ρ.mulBD i j k| ≤ u) ∧ (∀ i j k, |ρ.addBD i j k| ≤ u) ∧
      (∀ i k, |ρ.sumAB i k| ≤ u) ∧ (∀ k j, |ρ.sumCD k j| ≤ u) ∧
      (∀ i j k, |ρ.mulSum i j k| ≤ u) ∧ (∀ i j k, |ρ.addSum i j k| ≤ u) ∧
      (∀ i j, |ρ.subRe i j| ≤ u) ∧ (∀ i j, |ρ.subIm1 i j| ≤ u) ∧
      (∀ i j, |ρ.subIm2 i j| ≤ u) := by rfl

/-- Zero rounding schedule (exact arithmetic). -/
def zero (I J : Type*) (n : ℕ) : GaussMatMulRound I J n := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Constant rounding schedule with every perturbation equal to `δ`. -/
def uniform (I J : Type*) (n : ℕ) (δ : ℝ) : GaussMatMulRound I J n :=
  ⟨fun _ _ _ ↦ δ, fun _ _ _ ↦ δ, fun _ _ _ ↦ δ, fun _ _ _ ↦ δ,
    Matrix.of fun _ _ ↦ δ, Matrix.of fun _ _ ↦ δ, fun _ _ _ ↦ δ, fun _ _ _ ↦ δ,
    Matrix.of fun _ _ ↦ δ, Matrix.of fun _ _ ↦ δ, Matrix.of fun _ _ ↦ δ⟩

theorem boundedBy_zero {n : ℕ} {u : ℝ} (hu : 0 ≤ u) : (zero I J n).BoundedBy u := by
  simp [boundedBy_iff, zero, hu]

theorem boundedBy_uniform {n : ℕ} {δ u : ℝ} (hδ : |δ| ≤ u) : (uniform I J n δ).BoundedBy u := by
  simp [boundedBy_iff, uniform, hδ]

/-- Existence of a nonzero `Fin 2 × Fin 2` rounding schedule satisfying `BoundedBy u`. -/
theorem exists_boundedBy :
    ∃ (u : ℝ) (ρ : GaussMatMulRound (Fin 2) (Fin 2) 2),
      0 < u ∧ ρ ≠ zero (Fin 2) (Fin 2) 2 ∧ ρ.BoundedBy u := by
  refine ⟨1 / 4, uniform (Fin 2) (Fin 2) 2 (1 / 4), by norm_num, fun h ↦ ?_,
    boundedBy_uniform (by norm_num)⟩
  have h0 : (uniform (Fin 2) (Fin 2) 2 (1 / 4)).subRe 0 0 =
      (zero (Fin 2) (Fin 2) 2).subRe 0 0 := by rw [h]
  simp [uniform, zero] at h0

/-- Existence of a `Fin 2 × Fin 2` rounding schedule violating `BoundedBy u`. -/
theorem exists_not_boundedBy :
    ∃ (u : ℝ) (ρ : GaussMatMulRound (Fin 2) (Fin 2) 2), 0 < u ∧ ¬ ρ.BoundedBy u := by
  refine ⟨1 / 4, uniform (Fin 2) (Fin 2) 2 1, by norm_num, fun h ↦ ?_⟩
  have hsub := h.2.2.2.2.2.2.2.2.1 0 0; simp [uniform] at hsub; linarith

end GaussMatMulRound

/-- Real part computed by Gauss's 3-multiplication complex matrix product. -/
def flGaussMatMulRe {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) : Matrix I J ℝ :=
  flMatSub (flMatMul A C ρ.mulAC ρ.addAC) (flMatMul B D ρ.mulBD ρ.addBD) ρ.subRe

/-- Imaginary part computed by Gauss's 3-multiplication complex matrix product. -/
def flGaussMatMulIm {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) : Matrix I J ℝ :=
  flMatSub (flMatSub
    (flMatMul (flMatAdd A B ρ.sumAB) (flMatAdd C D ρ.sumCD) ρ.mulSum ρ.addSum)
    (flMatMul A C ρ.mulAC ρ.addAC) ρ.subIm1) (flMatMul B D ρ.mulBD ρ.addBD) ρ.subIm2

/-- Complex matrix product computed by Gauss's 3-multiplication method. -/
def flGaussMatMul {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) : Matrix I J ℂ :=
  Matrix.ofReIm (flGaussMatMulRe A B C D ρ) (flGaussMatMulIm A B C D ρ)

theorem flGaussMatMulRe_def {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) :
    flGaussMatMulRe A B C D ρ =
      flMatSub (flMatMul A C ρ.mulAC ρ.addAC) (flMatMul B D ρ.mulBD ρ.addBD) ρ.subRe := by rfl

theorem flGaussMatMulIm_def {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) :
    flGaussMatMulIm A B C D ρ =
      flMatSub (flMatSub
        (flMatMul (flMatAdd A B ρ.sumAB) (flMatAdd C D ρ.sumCD) ρ.mulSum ρ.addSum)
        (flMatMul A C ρ.mulAC ρ.addAC) ρ.subIm1)
      (flMatMul B D ρ.mulBD ρ.addBD) ρ.subIm2 := by rfl

theorem flGaussMatMul_def {n : ℕ} (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ)
    (ρ : GaussMatMulRound I J n) :
    flGaussMatMul A B C D ρ =
      Matrix.ofReIm (flGaussMatMulRe A B C D ρ) (flGaussMatMulIm A B C D ρ) := by rfl

@[simp, grind =] theorem map_re_flGaussMatMul {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n) :
    (flGaussMatMul A B C D ρ).map Complex.re = flGaussMatMulRe A B C D ρ := by
  rw [flGaussMatMul_def, Matrix.map_re_ofReIm]

@[simp, grind =] theorem map_im_flGaussMatMul {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n) :
    (flGaussMatMul A B C D ρ).map Complex.im = flGaussMatMulIm A B C D ρ := by
  rw [flGaussMatMul_def, Matrix.map_im_ofReIm]

@[simp, grind =] theorem flGaussMatMulRe_zero_pert {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) :
    flGaussMatMulRe A B C D (GaussMatMulRound.zero I J n) = complexMatMulRe A B C D := by
  simp [flGaussMatMulRe_def, complexMatMulRe_def, GaussMatMulRound.zero]

@[simp, grind =] theorem flGaussMatMulIm_zero_pert {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) :
    flGaussMatMulIm A B C D (GaussMatMulRound.zero I J n) = complexMatMulIm A B C D := by
  ext i j; simp only [flGaussMatMulIm_def, GaussMatMulRound.zero, flMatAdd_zero_pert,
    flMatMul_zero_pert, flMatSub_zero_pert, complexMatMulIm_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_apply, Matrix.add_apply]; ring

@[simp, grind =] theorem flGaussMatMul_zero_pert {n : ℕ} (A B : Matrix I (Fin n) ℝ)
    (C D : Matrix (Fin n) J ℝ) :
    flGaussMatMul A B C D (GaussMatMulRound.zero I J n) =
      Matrix.ofReIm A B * Matrix.ofReIm C D := by
  rw [flGaussMatMul_def, flGaussMatMulRe_zero_pert, flGaussMatMulIm_zero_pert,
    ofReIm_complexMatMul]

/-- Higham's Gauss complex matrix multiplication bound for the real part (multiplicative form). -/
theorem entryAbs_complexMatMulRe_sub_flGaussMatMulRe_le_mul {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hρ : ρ.BoundedBy u) (i : I) (j : J) :
    Matrix.entryAbs (complexMatMulRe A B C D - flGaussMatMulRe A B C D ρ) i j ≤
      (((1 + u) ^ (n + 1) - 1) •
        (Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D)) i j := by
  rcases hρ with ⟨hmAC, haAC, hmBD, haBD, _, _, _, _, hsubRe, _, _⟩
  rw [complexMatMulRe_def, flGaussMatMulRe_def]
  have hij := entryAbs_sub_sub_flMatSub_of_le hu hsubRe
    (entryAbs_mul_sub_flMatMul_le_mul A C ρ.mulAC ρ.addAC hu hmAC haAC)
    (entryAbs_mul_sub_flMatMul_le_mul B D ρ.mulBD ρ.addBD hu hmBD haBD)
    (entryAbs_flMatMul_le A C ρ.mulAC ρ.addAC hu hmAC haAC)
    (entryAbs_flMatMul_le B D ρ.mulBD ρ.addBD hu hmBD haBD) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  have halg : ((1 + u) ^ n - 1) * (Matrix.entryAbs A * Matrix.entryAbs C) i j +
      ((1 + u) ^ n - 1) * (Matrix.entryAbs B * Matrix.entryAbs D) i j +
      u * ((1 + u) ^ n * (Matrix.entryAbs A * Matrix.entryAbs C) i j +
        (1 + u) ^ n * (Matrix.entryAbs B * Matrix.entryAbs D) i j) =
      ((1 + u) ^ (n + 1) - 1) * ((Matrix.entryAbs A * Matrix.entryAbs C) i j +
        (Matrix.entryAbs B * Matrix.entryAbs D) i j) := by rw [pow_succ]; ring
  linarith

private theorem mul_entry_le_smul_mul {n : ℕ} {X A : Matrix I (Fin n) ℝ} {Y B : Matrix (Fin n) J ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hA : ∀ i k, 0 ≤ A i k)
    (hX : ∀ i k, Matrix.entryAbs X i k ≤ (a • A) i k)
    (hY : ∀ k j, Matrix.entryAbs Y k j ≤ (b • B) k j) (i : I) (j : J) :
    (Matrix.entryAbs X * Matrix.entryAbs Y) i j ≤ ((a * b : ℝ) • (A * B)) i j := by
  have hij := Matrix.mul_le_mul_of_entry_nonneg hX hY (Matrix.entryAbs_nonneg Y)
    (fun i' k' ↦ mul_nonneg ha (hA i' k')) i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  calc ∑ k : Fin n, |X i k| * |Y k j| ≤ ∑ k : Fin n, a * A i k * (b * B k j) := hij
    _ = a * b * ∑ k : Fin n, A i k * B k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem mul_entry_nonneg_of_nonneg {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) J ℝ)
    (hA : ∀ i k, 0 ≤ A i k) (hB : ∀ k j, 0 ≤ B k j) (i : I) (j : J) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

private theorem entryAbs_add_sub_flMatAdd_le_add {X Y δ : Matrix I J ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hδ : ∀ i j, |δ i j| ≤ u) (i : I) (j : J) :
    Matrix.entryAbs (X + Y - flMatAdd X Y δ) i j ≤
      (u • (Matrix.entryAbs X + Matrix.entryAbs Y)) i j := by
  have h1 := entryAbs_add_sub_flMatAdd_le X Y δ hδ i j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  exact le_trans h1 (mul_le_mul_of_nonneg_left (Matrix.entryAbs_add_le X Y i j) hu)

private theorem entryAbs_sum_mul_sub_flP3_le {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hsAB : ∀ i k, |ρ.sumAB i k| ≤ u) (hsCD : ∀ k j, |ρ.sumCD k j| ≤ u)
    (hmSum : ∀ i j k, |ρ.mulSum i j k| ≤ u) (haSum : ∀ i j k, |ρ.addSum i j k| ≤ u)
    (i : I) (j : J) :
    Matrix.entryAbs ((A + B) * (C + D) -
      flMatMul (flMatAdd A B ρ.sumAB) (flMatAdd C D ρ.sumCD) ρ.mulSum ρ.addSum) i j ≤
      (((1 + u) ^ (n + 2) - 1) •
        ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D)))
        i j := by
  set SA := flMatAdd A B ρ.sumAB; set SC := flMatAdd C D ρ.sumCD
  set M_AB := Matrix.entryAbs A + Matrix.entryAbs B
  set M_CD := Matrix.entryAbs C + Matrix.entryAbs D
  have hM_AB_nn : ∀ i' k', 0 ≤ M_AB i' k' := fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hSA_mag := entryAbs_flMatAdd_of_le (Ahat := A) (Bhat := B) hu hsAB
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hSC_mag := entryAbs_flMatAdd_of_le (Ahat := C) (Bhat := D) hu hsCD
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  have hSASC_mag := mul_entry_le_smul_mul (by linarith) hM_AB_nn hSA_mag hSC_mag i j
  have hAB_CD_diff : Matrix.entryAbs ((A + B) * (C + D) - SA * SC) i j ≤
      ((2 * u + u ^ 2 : ℝ) • (M_AB * M_CD)) i j := by
    rw [show (A + B) * (C + D) - SA * SC = (A + B - SA) * SC + (A + B) * (C + D - SC) by
      simp [Matrix.sub_mul, Matrix.mul_sub]]
    have h1 := le_trans (Matrix.entryAbs_mul_le (A + B - SA) SC i j)
      (mul_entry_le_smul_mul hu hM_AB_nn (entryAbs_add_sub_flMatAdd_le_add hu hsAB) hSC_mag i j)
    have h2 := le_trans (Matrix.entryAbs_mul_le (A + B) (C + D - SC) i j)
      (mul_entry_le_smul_mul zero_le_one hM_AB_nn
        (fun i' k' ↦ by simpa only [one_smul] using Matrix.entryAbs_add_le A B i' k')
        (entryAbs_add_sub_flMatAdd_le_add hu hsCD) i j)
    have htri := Matrix.entryAbs_add_le ((A + B - SA) * SC) ((A + B) * (C + D - SC)) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at htri h1 h2 ⊢; linarith
  have hP3_err := entryAbs_mul_sub_flMatMul_le_mul SA SC ρ.mulSum ρ.addSum hu hmSum haSum i j
  have htri : Matrix.entryAbs ((A + B) * (C + D) - flMatMul SA SC ρ.mulSum ρ.addSum) i j ≤
      Matrix.entryAbs ((A + B) * (C + D) - SA * SC) i j +
        Matrix.entryAbs (SA * SC - flMatMul SA SC ρ.mulSum ρ.addSum) i j := by
    simpa only [Matrix.entryAbs_apply, Matrix.sub_apply, sub_add_sub_cancel] using
      abs_add_le (((A + B) * (C + D) - SA * SC) i j)
        ((SA * SC - flMatMul SA SC ρ.mulSum ρ.addSum) i j)
  have hterm2 : Matrix.entryAbs (SA * SC - flMatMul SA SC ρ.mulSum ρ.addSum) i j ≤
      ((1 + u) ^ n - 1) * ((1 + u) * (1 + u) * (M_AB * M_CD) i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul] at hP3_err hSASC_mag ⊢
    exact le_trans hP3_err
      (mul_le_mul_of_nonneg_left hSASC_mag (sub_nonneg.mpr (one_le_pow₀ (by linarith))))
  simp only [Matrix.smul_apply, smul_eq_mul] at hAB_CD_diff ⊢
  have halg : (2 * u + u ^ 2) * (M_AB * M_CD) i j +
      ((1 + u) ^ n - 1) * ((1 + u) * (1 + u) * (M_AB * M_CD) i j) =
      ((1 + u) ^ (n + 2) - 1) * (M_AB * M_CD) i j := by rw [pow_add]; ring
  linarith

/-- Higham's Gauss complex matrix multiplication bound for the imaginary part
(multiplicative form). -/
theorem entryAbs_complexMatMulIm_sub_flGaussMatMulIm_le_mul {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hρ : ρ.BoundedBy u) (i : I) (j : J) :
    Matrix.entryAbs (complexMatMulIm A B C D - flGaussMatMulIm A B C D ρ) i j ≤
      (((1 + u) ^ (n + 4) - 1) •
        ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
          Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D)) i j := by
  rcases hρ with ⟨hmAC, haAC, hmBD, haBD, hsAB, hsCD, hmSum, haSum, _, hsubIm1, hsubIm2⟩
  set P₁ := flMatMul A C ρ.mulAC ρ.addAC; set P₂ := flMatMul B D ρ.mulBD ρ.addBD
  set SA := flMatAdd A B ρ.sumAB; set SC := flMatAdd C D ρ.sumCD
  set P₃ := flMatMul SA SC ρ.mulSum ρ.addSum
  set M_AB := Matrix.entryAbs A + Matrix.entryAbs B
  set M_CD := Matrix.entryAbs C + Matrix.entryAbs D
  set M_AC := Matrix.entryAbs A * Matrix.entryAbs C
  set M_BD := Matrix.entryAbs B * Matrix.entryAbs D; set M_P3 := M_AB * M_CD
  have hM_AB_nn : ∀ i' k', 0 ≤ M_AB i' k' := fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hM3 : ∀ i' j', Matrix.entryAbs P₃ i' j' ≤ ((1 + u) ^ (n + 2) • M_P3) i' j' := fun i' j' ↦ by
    have hP3_mag := entryAbs_flMatMul_le SA SC ρ.mulSum ρ.addSum hu hmSum haSum i' j'
    have h2 := mul_entry_le_smul_mul (by linarith) hM_AB_nn
      (entryAbs_flMatAdd_of_le (Ahat := A) (Bhat := B) hu hsAB
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl))
      (entryAbs_flMatAdd_of_le (Ahat := C) (Bhat := D) hu hsCD
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)) i' j'
    simp only [Matrix.smul_apply, smul_eq_mul] at hP3_mag h2 ⊢
    calc Matrix.entryAbs P₃ i' j' ≤ (1 + u) ^ n * ((1 + u) * (1 + u) * M_P3 i' j') :=
          le_trans hP3_mag (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) n))
      _ = (1 + u) ^ (n + 2) * M_P3 i' j' := by rw [pow_add]; ring
  have hM1 := entryAbs_flMatMul_le A C ρ.mulAC ρ.addAC hu hmAC haAC
  have hM2 := entryAbs_flMatMul_le B D ρ.mulBD ρ.addBD hu hmBD haBD
  have hij := entryAbs_sub_sub_flMatSub_of_le hu hsubIm2
    (entryAbs_sub_sub_flMatSub_of_le hu hsubIm1
      (entryAbs_sum_mul_sub_flP3_le A B C D ρ hu hsAB hsCD hmSum haSum)
      (entryAbs_mul_sub_flMatMul_le_mul A C ρ.mulAC ρ.addAC hu hmAC haAC) hM3 hM1)
    (entryAbs_mul_sub_flMatMul_le_mul B D ρ.mulBD ρ.addBD hu hmBD haBD)
    (entryAbs_flMatSub_of_le hu hsubIm1 hM3 hM1) hM2 i j
  rw [show complexMatMulIm A B C D = (A + B) * (C + D) - A * C - B * D by
    ext i' j'; simp only [complexMatMulIm_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply,
      Matrix.add_apply]; ring, flGaussMatMulIm_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  have hpow2 : (1 + u) ^ (n + 2) ≤ (1 + u) ^ (n + 4) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpow14 : (1 + u) ^ (n + 1) ≤ (1 + u) ^ (n + 4) := pow_le_pow_right₀ (by linarith) (by omega)
  have hAC_c : ((1 + u) ^ n - 1) + u * (1 + u) ^ n + u * ((1 + u) * (1 + u) ^ n) ≤
      (1 + u) ^ (n + 4) - 1 := by
    have : ((1 + u) ^ n - 1) + u * (1 + u) ^ n + u * ((1 + u) * (1 + u) ^ n) =
        (1 + u) ^ (n + 2) - 1 := by rw [pow_add]; ring
    linarith
  have hBD_c : ((1 + u) ^ n - 1) + u * (1 + u) ^ n ≤ (1 + u) ^ (n + 4) - 1 := by
    have : ((1 + u) ^ n - 1) + u * (1 + u) ^ n = (1 + u) ^ (n + 1) - 1 := by rw [pow_succ]; ring
    linarith
  have hP3_c : ((1 + u) ^ (n + 2) - 1) + u * (1 + u) ^ (n + 2) +
      u * ((1 + u) * (1 + u) ^ (n + 2)) = (1 + u) ^ (n + 4) - 1 := by
    rw [show n + 4 = (n + 2) + 2 by omega, pow_add]; ring
  have h1 := mul_le_mul_of_nonneg_right hAC_c
    (mul_entry_nonneg_of_nonneg _ _ (Matrix.entryAbs_nonneg A) (Matrix.entryAbs_nonneg C) i j)
  have h2 := mul_le_mul_of_nonneg_right hBD_c
    (mul_entry_nonneg_of_nonneg _ _ (Matrix.entryAbs_nonneg B) (Matrix.entryAbs_nonneg D) i j)
  have hcomb :
      (((1 + u) ^ (n + 2) - 1) * M_P3 i j + ((1 + u) ^ n - 1) * M_AC i j +
        u * ((1 + u) ^ (n + 2) * M_P3 i j + (1 + u) ^ n * M_AC i j)) +
        ((1 + u) ^ n - 1) * M_BD i j +
        u * ((1 + u) * ((1 + u) ^ (n + 2) * M_P3 i j + (1 + u) ^ n * M_AC i j) +
          (1 + u) ^ n * M_BD i j) =
      (((1 + u) ^ (n + 2) - 1) + u * (1 + u) ^ (n + 2) + u * ((1 + u) * (1 + u) ^ (n + 2))) *
        M_P3 i j +
      (((1 + u) ^ n - 1) + u * (1 + u) ^ n + u * ((1 + u) * (1 + u) ^ n)) * M_AC i j +
      (((1 + u) ^ n - 1) + u * (1 + u) ^ n) * M_BD i j := by ring
  exact le_trans hij (by rw [hcomb, hP3_c]; linarith)

/-- Higham's Gauss complex matrix multiplication bound for the real part
(linear-plus-quadratic form). -/
theorem entryAbs_complexMatMulRe_sub_flGaussMatMulRe_le {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hρ : ρ.BoundedBy u) (i : I) (j : J) :
    Matrix.entryAbs (complexMatMulRe A B C D - flGaussMatMulRe A B C D ρ) i j ≤
      ((((n + 1 : ℕ) : ℝ) * u + binomQuadRem (n + 1) u) •
        (Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D)) i j := by
  rw [← one_add_pow_sub_one_eq_add_binomQuadRem]
  exact entryAbs_complexMatMulRe_sub_flGaussMatMulRe_le_mul A B C D ρ hu hρ i j

/-- Higham's Gauss complex matrix multiplication bound for the imaginary part
(linear-plus-quadratic form). -/
theorem entryAbs_complexMatMulIm_sub_flGaussMatMulIm_le {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hρ : ρ.BoundedBy u) (i : I) (j : J) :
    Matrix.entryAbs (complexMatMulIm A B C D - flGaussMatMulIm A B C D ρ) i j ≤
      ((((n + 4 : ℕ) : ℝ) * u + binomQuadRem (n + 4) u) •
        ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
          Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D)) i j := by
  rw [← one_add_pow_sub_one_eq_add_binomQuadRem]
  exact entryAbs_complexMatMulIm_sub_flGaussMatMulIm_le_mul A B C D ρ hu hρ i j

/-- Combined `Matrix.complexMaxNorm` bound for Gauss's complex matrix multiplication. -/
theorem complexMaxNorm_mul_sub_flGaussMatMul_le_mul [Fintype I] [Fintype J] {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : GaussMatMulRound I J n)
    {u : ℝ} (hu : 0 ≤ u) (hρ : ρ.BoundedBy u) :
    Matrix.complexMaxNorm (Matrix.ofReIm A B * Matrix.ofReIm C D - flGaussMatMul A B C D ρ) ≤
      ((1 + u) ^ (n + 4) - 1) *
        Matrix.maxNorm
          ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
            Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D) := by
  set M_all : Matrix I J ℝ :=
    (Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
      Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D
  rw [← ofReIm_complexMatMul, flGaussMatMul_def, Matrix.ofReIm_sub, Matrix.complexMaxNorm_ofReIm,
    Matrix.complexPairMaxNorm_def]
  have hRe := entryAbs_complexMatMulRe_sub_flGaussMatMulRe_le_mul A B C D ρ hu hρ
  have hIm := entryAbs_complexMatMulIm_sub_flGaussMatMulIm_le_mul A B C D ρ hu hρ
  have hcoeff_nn : 0 ≤ (1 + u) ^ (n + 4) - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hRe' : ∀ i j, Matrix.entryAbs (complexMatMulRe A B C D - flGaussMatMulRe A B C D ρ) i j ≤
      (((1 + u) ^ (n + 4) - 1) • M_all) i j := fun i j ↦ by
    have hij := hRe i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij ⊢
    have hpow : (1 + u) ^ (n + 1) ≤ (1 + u) ^ (n + 4) := pow_le_pow_right₀ (by linarith) (by omega)
    have hP3_nn := mul_entry_nonneg_of_nonneg
      (Matrix.entryAbs A + Matrix.entryAbs B) (Matrix.entryAbs C + Matrix.entryAbs D)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) i j
    have hACBD_nn := add_nonneg
      (mul_entry_nonneg_of_nonneg _ _ (Matrix.entryAbs_nonneg A) (Matrix.entryAbs_nonneg C) i j)
      (mul_entry_nonneg_of_nonneg _ _ (Matrix.entryAbs_nonneg B) (Matrix.entryAbs_nonneg D) i j)
    have h1 := mul_le_mul_of_nonneg_right
      (show (1 + u) ^ (n + 1) - 1 ≤ (1 + u) ^ (n + 4) - 1 by linarith) hACBD_nn
    have h2 : ((1 + u) ^ (n + 4) - 1) * ((Matrix.entryAbs A * Matrix.entryAbs C) i j +
        (Matrix.entryAbs B * Matrix.entryAbs D) i j) ≤ ((1 + u) ^ (n + 4) - 1) * M_all i j :=
      mul_le_mul_of_nonneg_left (by simp only [M_all, Matrix.add_apply]; linarith) hcoeff_nn
    exact le_trans hij (le_trans h1 h2)
  have hnorm_smul : Matrix.maxNorm (((1 + u) ^ (n + 4) - 1) • M_all) =
      ((1 + u) ^ (n + 4) - 1) * Matrix.maxNorm M_all := by
    rw [Matrix.maxNorm_smul, abs_of_nonneg hcoeff_nn]
  exact max_le (hnorm_smul ▸ Matrix.maxNorm_mono_of_entryAbs_le hRe')
    (hnorm_smul ▸ Matrix.maxNorm_mono_of_entryAbs_le hIm)

/-- Asymptotic $O(u^2)$ remainder bound for Gauss's complex matrix multiplication in
`Matrix.complexMaxNorm`. -/
theorem isBigO_complexMatMul_sub_flGaussMatMul [Fintype I] [Fintype J] {n : ℕ}
    (A B : Matrix I (Fin n) ℝ) (C D : Matrix (Fin n) J ℝ) (ρ : ℝ → GaussMatMulRound I J n)
    (hρ : ∀ u : ℝ, 0 ≤ u → (ρ u).BoundedBy u) :
    (fun u : ℝ ↦ max 0
      (Matrix.complexMaxNorm
          (Matrix.ofReIm A B * Matrix.ofReIm C D - flGaussMatMul A B C D (ρ u)) -
        ((n + 4 : ℕ) : ℝ) * u *
          Matrix.maxNorm
            ((Matrix.entryAbs A + Matrix.entryAbs B) * (Matrix.entryAbs C + Matrix.entryAbs D) +
              Matrix.entryAbs A * Matrix.entryAbs C + Matrix.entryAbs B * Matrix.entryAbs D)))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 :=
  isBigO_max_zero_sub_linear_of_pow_bound (Matrix.maxNorm_nonneg _)
    fun u hu ↦ complexMaxNorm_mul_sub_flGaussMatMul_le_mul A B C D (ρ u) hu (hρ u hu)

end GaussComplexMatMul

end FloatingPoint
