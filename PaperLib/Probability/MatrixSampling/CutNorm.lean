module

public import PaperLib.Probability.MatrixSampling.DecouplingContraction
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cut Norm, `ℓ_∞ → ℓ_1` Norm, and Random Principal Submatrix Cut-Norm Decay

Building on `PaperLib.Probability.MatrixSampling.DecouplingContraction`, this module develops:

1. **Cut Norm, `ℓ_∞ → ℓ_1` Norm, and Column Euclidean Sum (`Matrix.cutNorm`, `Matrix.linfToL1Norm`,
   `Matrix.colEuclideanSum`)**:
   Proves transpose invariance, subadditivity, the two-sided norm equivalence
   `A.cutNorm ≤ A.linfToL1Norm ≤ 4 * A.cutNorm`, and the Cauchy–Schwarz inequality
   `A.colEuclideanSum ≤ √|n| * ‖A‖_F`.
2. **Row-Bernoulli `ℓ_∞ → ℓ_1` Sampling and Random Principal Submatrix Cut-Norm Decay**:
   Proves `Matrix.row_bernoulli_linfToL1Norm_le` by Giné–Zinn symmetrization and Talagrand
   contraction, and combines it with Bourgain–Tzafriri off-diagonal decoupling to establish the
   three-term cut-norm submatrix decay inequality (`Matrix.expected_submatrix_cutNorm_le`), along
   with a concrete `Fin 2` instantiation (`Matrix.exists_cutNorm_submatrix_decay_witness`).

## Main declarations

* `Matrix.cutNorm`, `Matrix.cutNorm_def`, `Matrix.abs_sum_submatrix_le_cutNorm`,
  `Matrix.cutNorm_nonneg`, `Matrix.cutNorm_zero`, `Matrix.cutNorm_transpose`,
  `Matrix.cutNorm_add_le`
* `Matrix.linfToL1Norm`, `Matrix.linfToL1Norm_def`, `Matrix.linfToL1Norm_eq_sup_sum_abs`,
  `Matrix.linfToL1Norm_nonneg`, `Matrix.linfToL1Norm_transpose`,
  `Matrix.cutNorm_le_linfToL1Norm`, `Matrix.linfToL1Norm_le_four_mul_cutNorm`
* `Matrix.colEuclideanSum`, `Matrix.colEuclideanSum_def`, `Matrix.colEuclideanSum_nonneg`,
  `Matrix.colEuclideanSum_le_sqrt_card_mul_frobenius`
* `Matrix.row_bernoulli_linfToL1Norm_le`, `Matrix.expected_submatrix_cutNorm_le`,
  `Matrix.exists_cutNorm_submatrix_decay_witness`
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Cut Norm, `ℓ_∞ → ℓ_1` Norm, Column Euclidean Sum, and Submatrix Cut-Norm Decay -/

namespace Matrix

section CutNormDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Cut norm** `‖A‖_C = max_{I ⊆ m, J ⊆ n} |∑_{i ∈ I, j ∈ J} A_{ij}|` of a real matrix. -/
def cutNorm (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Finset m × Finset n ↦
    |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|

/-- Definitional formula for `Matrix.cutNorm`. -/
theorem cutNorm_def (A : Matrix m n ℝ) :
    A.cutNorm = Finset.univ.sup' Finset.univ_nonempty fun p : Finset m × Finset n ↦
      |∑ i ∈ p.1, ∑ j ∈ p.2, A i j| := by rfl

/-- For any `I : Finset m` and `J : Finset n`, `|∑_{i ∈ I, j ∈ J} A_{ij}| ≤ A.cutNorm`. -/
theorem abs_sum_submatrix_le_cutNorm (A : Matrix m n ℝ) (I : Finset m) (J : Finset n) :
    |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ A.cutNorm :=
  Finset.le_sup' (fun p : Finset m × Finset n ↦ |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)
    (Finset.mem_univ (I, J))

/-- Nonnegativity of `Matrix.cutNorm`. -/
theorem cutNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.cutNorm := by
  simpa using A.abs_sum_submatrix_le_cutNorm ∅ ∅

/-- The cut norm of the zero matrix is zero. -/
@[simp, grind =]
theorem cutNorm_zero : (0 : Matrix m n ℝ).cutNorm = 0 := by
  apply le_antisymm _ (cutNorm_nonneg 0)
  rw [cutNorm_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by simp

/-- Symmetry of the cut norm under matrix transposition: `Aᵀ.cutNorm = A.cutNorm`. -/
@[simp, grind =]
theorem cutNorm_transpose (A : Matrix m n ℝ) : Aᵀ.cutNorm = A.cutNorm := by
  apply le_antisymm
  · rw [cutNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨J, I⟩ _ ↦ ?_
    have hsw : ∑ j ∈ J, ∑ i ∈ I, Aᵀ j i = ∑ i ∈ I, ∑ j ∈ J, A i j := Finset.sum_comm
    rw [hsw]; exact A.abs_sum_submatrix_le_cutNorm I J
  · rw [cutNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I, J⟩ _ ↦ ?_
    have hsw : ∑ i ∈ I, ∑ j ∈ J, A i j = ∑ j ∈ J, ∑ i ∈ I, Aᵀ j i := Finset.sum_comm
    rw [hsw]; exact Aᵀ.abs_sum_submatrix_le_cutNorm J I

/-- Triangle inequality for `Matrix.cutNorm`. -/
theorem cutNorm_add_le (A B : Matrix m n ℝ) : (A + B).cutNorm ≤ A.cutNorm + B.cutNorm := by
  rw [cutNorm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I, J⟩ _ ↦ ?_
  have hsum : ∑ i ∈ I, ∑ j ∈ J, (A + B) i j =
      (∑ i ∈ I, ∑ j ∈ J, A i j) + ∑ i ∈ I, ∑ j ∈ J, B i j := by
    simp_rw [Matrix.add_apply, Finset.sum_add_distrib]
  rw [hsum]
  exact (abs_add_le _ _).trans
    (add_le_add (A.abs_sum_submatrix_le_cutNorm I J) (B.abs_sum_submatrix_le_cutNorm I J))

end CutNormDefs

section LinfToL1Defs

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **`ℓ_∞ → ℓ_1` operator norm** over `{-1, 1}^m × {-1, 1}^n`. -/
def linfToL1Norm (A : Matrix m n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q : (m → ℤˣ) × (n → ℤˣ) ↦
    ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)

/-- Definitional formula for `Matrix.linfToL1Norm`. -/
theorem linfToL1Norm_def (A : Matrix m n ℝ) :
    A.linfToL1Norm = Finset.univ.sup' Finset.univ_nonempty fun q : (m → ℤˣ) × (n → ℤˣ) ↦
      ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ) := by rfl

/-- Row-sum characterization `A.linfToL1Norm = max_{x ∈ {-1,1}^n} ∑_i |∑_j A_{ij} x_j|`. -/
theorem linfToL1Norm_eq_sup_sum_abs (A : Matrix m n ℝ) :
    A.linfToL1Norm = Finset.univ.sup' Finset.univ_nonempty fun x : n → ℤˣ ↦
      ∑ i : m, |∑ j : n, A i j * (x j : ℝ)| := by
  apply le_antisymm
  · rw [linfToL1Norm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨y, x⟩ _ ↦ ?_
    refine le_trans ?_
      (Finset.le_sup' (fun z : n → ℤˣ ↦ ∑ i : m, |∑ j : n, A i j * (z j : ℝ)|)
        (Finset.mem_univ x))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpull : ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) =
        (y i : ℝ) * ∑ j : n, A i j * (x j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]
    rcases Int.units_eq_one_or (y i) with hy | hy
    · simp [hy, le_abs_self]
    · simp [hy, neg_le_abs]
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    let y : m → ℤˣ := fun i ↦ if 0 ≤ ∑ j : n, A i j * (x j : ℝ) then 1 else -1
    rw [linfToL1Norm_def]
    refine le_trans ?_
      (Finset.le_sup' (fun q : (m → ℤˣ) × (n → ℤˣ) ↦
        ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)) (Finset.mem_univ (y, x)))
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hpull : ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) =
        (y i : ℝ) * ∑ j : n, A i j * (x j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]; dsimp only [y]
    split_ifs with h0
    · simp [abs_of_nonneg h0]
    · push Not at h0; simp [abs_of_neg h0]

/-- Nonnegativity of `Matrix.linfToL1Norm`. -/
theorem linfToL1Norm_nonneg (A : Matrix m n ℝ) : 0 ≤ A.linfToL1Norm := by
  rw [linfToL1Norm_eq_sup_sum_abs]
  exact le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.le_sup' (fun x : n → ℤˣ ↦ ∑ i : m, |∑ j : n, A i j * (x j : ℝ)|)
      (Finset.mem_univ (fun _ ↦ 1)))

/-- Transposition invariance `Aᵀ.linfToL1Norm = A.linfToL1Norm`. -/
@[simp, grind =]
theorem linfToL1Norm_transpose (A : Matrix m n ℝ) : Aᵀ.linfToL1Norm = A.linfToL1Norm := by
  rw [linfToL1Norm_def, linfToL1Norm_def]
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨x, y⟩ _ ↦ ?_
    have hsw : ∑ j : n, ∑ i : m, (x j : ℝ) * Aᵀ j i * (y i : ℝ) =
        ∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [transpose_apply]; ring
    rw [hsw]
    exact Finset.le_sup' (fun q : (m → ℤˣ) × (n → ℤˣ) ↦
      ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)) (Finset.mem_univ (y, x))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨y, x⟩ _ ↦ ?_
    have hsw : ∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) =
        ∑ j : n, ∑ i : m, (x j : ℝ) * Aᵀ j i * (y i : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp [transpose_apply]; ring
    rw [hsw]
    exact Finset.le_sup' (fun q : (n → ℤˣ) × (m → ℤˣ) ↦
      ∑ j : n, ∑ i : m, (q.1 j : ℝ) * Aᵀ j i * (q.2 i : ℝ)) (Finset.mem_univ (x, y))

/-- **Equivalence lower bound:** `A.cutNorm ≤ A.linfToL1Norm`. -/
theorem cutNorm_le_linfToL1Norm (A : Matrix m n ℝ) : A.cutNorm ≤ A.linfToL1Norm := by
  rw [cutNorm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I, J⟩ _ ↦ ?_
  let f (s₁ s₂ : ℤˣ) : ℝ :=
    ∑ i : m, ∑ j : n,
      (if i ∈ I then (1 : ℝ) else (s₁ : ℝ)) * A i j * (if j ∈ J then (1 : ℝ) else (s₂ : ℝ))
  have hbilin (s₁ s₂ : ℤˣ) : |f s₁ s₂| ≤ A.linfToL1Norm := by
    let y : m → ℤˣ := fun i ↦ if i ∈ I then 1 else s₁
    let x : n → ℤˣ := fun j ↦ if j ∈ J then 1 else s₂
    have hfyx : f s₁ s₂ = ∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [y, x]
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]
    rw [hfyx, linfToL1Norm_def]
    rcases le_total 0 (∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ)) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact Finset.le_sup' (fun q : (m → ℤˣ) × (n → ℤˣ) ↦
        ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)) (Finset.mem_univ (y, x))
    · rw [abs_of_nonpos h0]
      have hneg : -(∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ)) =
          ∑ i : m, ∑ j : n, (((-y, x).1 i : ℤˣ) : ℝ) * A i j * (((-y, x).2 j : ℤˣ) : ℝ) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]
      exact Finset.le_sup' (fun q : (m → ℤˣ) × (n → ℤˣ) ↦
        ∑ i : m, ∑ j : n, (q.1 i : ℝ) * A i j * (q.2 j : ℝ)) (Finset.mem_univ (-y, x))
  set S₁ := f 1 1
  set S₂ := f 1 (-1)
  set S₃ := f (-1) 1
  set S₄ := f (-1) (-1)
  have hid : ∑ i ∈ I, ∑ j ∈ J, A i j = (1 / 4 : ℝ) * (S₁ + S₂ + S₃ + S₄) := by
    have hI : ∑ i ∈ I, ∑ j ∈ J, A i j =
        ∑ i : m, ∑ j : n, if i ∈ I then (if j ∈ J then A i j else 0) else 0 := by
      have h1 := (Finset.sum_ite_mem Finset.univ I (fun i ↦ ∑ j ∈ J, A i j)).symm
      rw [Finset.univ_inter] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte]
        have h2 := (Finset.sum_ite_mem Finset.univ J (fun j ↦ A i j)).symm
        rwa [Finset.univ_inter] at h2
      · simp [hi]
    rw [hI]; dsimp only [S₁, S₂, S₃, S₄, f]
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]; ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [hbilin 1 1, hbilin 1 (-1), hbilin (-1) 1, hbilin (-1) (-1),
    abs_add_le (S₁ + S₂ + S₃) S₄, abs_add_le (S₁ + S₂) S₃, abs_add_le S₁ S₂]

/-- **Equivalence upper bound:** `A.linfToL1Norm ≤ 4 * A.cutNorm`. -/
theorem linfToL1Norm_le_four_mul_cutNorm (A : Matrix m n ℝ) :
    A.linfToL1Norm ≤ 4 * A.cutNorm := by
  rw [linfToL1Norm_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨y, x⟩ _ ↦ ?_
  let Ip : Finset m := Finset.univ.filter fun i ↦ y i = 1
  let Im : Finset m := Finset.univ.filter fun i ↦ y i = -1
  let Jp : Finset n := Finset.univ.filter fun j ↦ x j = 1
  let Jm : Finset n := Finset.univ.filter fun j ↦ x j = -1
  have hrect (c d : ℤˣ) :
      ∑ i ∈ Finset.univ.filter (fun i : m ↦ y i = c),
        ∑ j ∈ Finset.univ.filter (fun j : n ↦ x j = d), A i j =
      ∑ i : m, ∑ j : n, if y i = c ∧ x j = d then A i j else 0 := by
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hy : y i = c <;> simp [hy]
  have hsplit : ∑ i : m, ∑ j : n, (y i : ℝ) * A i j * (x j : ℝ) =
      (∑ i ∈ Ip, ∑ j ∈ Jp, A i j) - (∑ i ∈ Ip, ∑ j ∈ Jm, A i j) -
        (∑ i ∈ Im, ∑ j ∈ Jp, A i j) + (∑ i ∈ Im, ∑ j ∈ Jm, A i j) := by
    simp only [Ip, Im, Jp, Jm, hrect, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Int.units_eq_one_or (y i) with hy | hy <;>
      rcases Int.units_eq_one_or (x j) with hx | hx <;> simp [hy, hx]
  rw [hsplit]
  linarith [(le_abs_self _).trans (A.abs_sum_submatrix_le_cutNorm Ip Jp),
    (neg_le_abs _).trans (A.abs_sum_submatrix_le_cutNorm Ip Jm),
    (neg_le_abs _).trans (A.abs_sum_submatrix_le_cutNorm Im Jp),
    (le_abs_self _).trans (A.abs_sum_submatrix_le_cutNorm Im Jm)]

end LinfToL1Defs

section ColEuclideanDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Sum of Euclidean column norms** `‖A‖_Col = ∑_{j : n} √(∑_{i : m} A_{ij}^2)`. -/
def colEuclideanSum (A : Matrix m n ℝ) : ℝ :=
  ∑ j : n, Real.sqrt (∑ i : m, (A i j) ^ 2)

/-- Definitional formula for `Matrix.colEuclideanSum`. -/
theorem colEuclideanSum_def (A : Matrix m n ℝ) :
    A.colEuclideanSum = ∑ j : n, Real.sqrt (∑ i : m, (A i j) ^ 2) := by rfl

/-- Nonnegativity of `Matrix.colEuclideanSum`. -/
theorem colEuclideanSum_nonneg (A : Matrix m n ℝ) : 0 ≤ A.colEuclideanSum :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- **Cauchy–Schwarz bound between `colEuclideanSum` and Frobenius norm:**
`A.colEuclideanSum ≤ √|n| * ‖A‖_F`. -/
theorem colEuclideanSum_le_sqrt_card_mul_frobenius (A : Matrix m n ℝ) :
    A.colEuclideanSum ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
  have hfrob : ‖A‖ ^ 2 = ∑ j : n, ∑ i : m, (A i j) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      show (1 / 2 : ℝ) * 2 = 1 by ring, Real.rpow_one, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : n ↦ (1 : ℝ)) (fun j : n ↦ Real.sqrt (∑ i : m, (A i j) ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq_sum : ∑ j : n, (Real.sqrt (∑ i : m, (A i j) ^ 2)) ^ 2 = ‖A‖ ^ 2 := by
    rw [hfrob]
    exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rwa [hsq_sum, Real.sqrt_sq (norm_nonneg A)] at hcs

end ColEuclideanDefs

section CutNormSampling

private lemma integrable_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) : Integrable (fun a ↦ ∑ i ∈ s, f i a) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_sup'_local {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integral_sum_local {ι α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ a, (∑ i ∈ s, f i a) ∂ν = ∑ i ∈ s, ∫ a, f i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := integrable_sum_local s' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_sum_local {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s' hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))


private lemma measurePreserving_prodFourSwap_cn {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μA : Measure A) (μB : Measure B) [SigmaFinite μA] [SigmaFinite μB] :
    ∃ eSwap : ((A × B) × (A × B)) ≃ᵐ ((A × B) × (A × B)),
      (∀ a₁ b₁ a₂ b₂, eSwap ((a₁, b₁), (a₂, b₂)) = ((a₂, b₁), (a₁, b₂))) ∧
      MeasurePreserving eSwap ((μA.prod μB).prod (μA.prod μB))
        ((μA.prod μB).prod (μA.prod μB)) := by
  let e1 : ((A × B) × (A × B)) ≃ᵐ (A × (B × (A × B))) := MeasurableEquiv.prodAssoc
  let e2 : (B × (A × B)) ≃ᵐ (A × (B × B)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl B)).trans
        MeasurableEquiv.prodAssoc)
  let eRearr : ((A × B) × (A × B)) ≃ᵐ ((A × A) × (B × B)) :=
    e1.trans (((MeasurableEquiv.refl A).prodCongr e2).trans MeasurableEquiv.prodAssoc.symm)
  let eCore : ((A × A) × (B × B)) ≃ᵐ ((A × A) × (B × B)) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (B × B))
  let eSwap := eRearr.trans (eCore.trans eRearr.symm)
  have hmp1 := measurePreserving_prodAssoc μA μB (μA.prod μB)
  have hmp2 : MeasurePreserving e2 (μB.prod (μA.prod μB)) (μA.prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μB μB).comp
      (((Measure.measurePreserving_swap (μ := μB) (ν := μA)).prod (MeasurePreserving.id μB)).comp
        (measurePreserving_prodAssoc μB μA μB).symm)
  have hmpRearr : MeasurePreserving eRearr ((μA.prod μB).prod (μA.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (measurePreserving_prodAssoc μA μA (μB.prod μB)).symm.comp
      (((MeasurePreserving.id μA).prod hmp2).comp hmp1)
  have hmpCore : MeasurePreserving eCore ((μA.prod μA).prod (μB.prod μB))
      ((μA.prod μA).prod (μB.prod μB)) :=
    (Measure.measurePreserving_swap (μ := μA) (ν := μA)).prod (MeasurePreserving.id _)
  refine ⟨eSwap, fun _ _ _ _ ↦ rfl, hmpRearr.symm.comp (hmpCore.comp hmpRearr)⟩

private def swapFinCoord_cn {m : ℕ} {α : Type*} (k : Fin (m + 1))
    (q : (Fin (m + 1) → α) × (Fin (m + 1) → α)) : (Fin (m + 1) → α) × (Fin (m + 1) → α) :=
  (Function.update q.1 k (q.2 k), Function.update q.2 k (q.1 k))

private lemma measurePreserving_swapFinCoord_cn {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Fin (m + 1) → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (k : Fin (m + 1)) :
    MeasurePreserving (swapFinCoord_cn k) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let π' := Measure.pi (fun j : Fin m ↦ ν (k.succAbove j))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) k
  have hmp_e : MeasurePreserving e (Measure.pi ν) ((ν k).prod π') :=
    measurePreserving_piFinSuccAbove ν k
  obtain ⟨eSwap, heSwap, hmp_mid⟩ := measurePreserving_prodFourSwap_cn (ν k) π'
  have htot : MeasurePreserving
      (fun q : (Fin (m + 1) → α) × (Fin (m + 1) → α) ↦
        (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2))
      ((Measure.pi ν).prod (Measure.pi ν)) ((Measure.pi ν).prod (Measure.pi ν)) :=
    (hmp_e.symm.prod hmp_e.symm).comp (hmp_mid.comp (hmp_e.prod hmp_e))
  have heq : (swapFinCoord_cn k : ((Fin (m + 1) → α) × (Fin (m + 1) → α)) → _) =
      fun q ↦ (e.symm (eSwap (e q.1, e q.2)).1, e.symm (eSwap (e q.1, e q.2)).2) := by
    ext ⟨x, y⟩ i <;> simp only [heSwap, swapFinCoord_cn]
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
    · by_cases hik : i = k
      · subst hik; simp [e]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; simp [e, Fin.succAbove_ne]; rfl
  rwa [heq]

private def flipFinSet_cn {m : ℕ} {α : Type*} (s : Finset (Fin m))
    (q : (Fin m → α) × (Fin m → α)) : (Fin m → α) × (Fin m → α) :=
  (fun i ↦ if i ∈ s then q.2 i else q.1 i, fun i ↦ if i ∈ s then q.1 i else q.2 i)

private lemma measurePreserving_flipFinSet_cn {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (ν i)] (s : Finset (Fin m)) :
    MeasurePreserving (flipFinSet_cn s) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  rcases m with _ | m'
  · have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    have heq : (flipFinSet_cn (∅ : Finset (Fin 0)) : ((Fin 0 → α) × (Fin 0 → α)) → _) = id := by
      ext ⟨_, _⟩ i <;> exact Fin.elim0 i
    rw [heq]; exact MeasurePreserving.id _
  · classical
    induction s using Finset.induction with
    | empty =>
      have heq : (flipFinSet_cn (∅ : Finset (Fin (m' + 1))) :
          ((Fin (m' + 1) → α) × (Fin (m' + 1) → α)) → _) = id := by
        ext ⟨_, _⟩ i <;> simp [flipFinSet_cn]
      rw [heq]; exact MeasurePreserving.id _
    | @insert k s' hk ih =>
      have heq : flipFinSet_cn (insert k s') =
          (swapFinCoord_cn k : ((Fin (m' + 1) → α) × _) → _) ∘ flipFinSet_cn s' := by
        ext ⟨x, y⟩ i <;> simp only [Function.comp_apply, flipFinSet_cn, swapFinCoord_cn,
          Finset.mem_insert]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
        · by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
      rw [heq]
      exact (measurePreserving_swapFinCoord_cn ν k).comp ih


variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private lemma sum_abs_diag_le_two_mul_cutNorm_diagonal (d : n → ℝ) :
    ∑ i : n, |d i| ≤ 2 * (diagonal d).cutNorm := by
  let Ip : Finset n := Finset.univ.filter fun i ↦ 0 ≤ d i
  let In : Finset n := Finset.univ.filter fun i ↦ d i < 0
  have hp : ∑ i ∈ Ip, d i ≤ (diagonal d).cutNorm := by
    have heq : ∑ i ∈ Ip, d i = ∑ i ∈ Ip, ∑ j ∈ Ip, diagonal d i j := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne' _ hji])
        (fun hni ↦ absurd hi hni), diagonal_apply_eq]
    rw [heq]; exact (le_abs_self _).trans ((diagonal d).abs_sum_submatrix_le_cutNorm Ip Ip)
  have hn : ∑ i ∈ In, (-d i) ≤ (diagonal d).cutNorm := by
    have heq : ∑ i ∈ In, (-d i) = -(∑ i ∈ In, ∑ j ∈ In, diagonal d i j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne' _ hji])
        (fun hni ↦ absurd hi hni), diagonal_apply_eq]
    rw [heq]; exact (neg_le_abs _).trans ((diagonal d).abs_sum_submatrix_le_cutNorm In In)
  have hsplit : ∑ i : n, |d i| = (∑ i ∈ Ip, d i) + ∑ i ∈ In, (-d i) := by
    simp_rw [Ip, In, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_or_gt 0 (d i) with h0 | h0
    · simp [h0, not_lt.mpr h0, abs_of_nonneg h0]
    · simp [not_le.mpr h0, h0, abs_of_neg h0]
  linarith

private lemma cutNorm_submatrix_eq_masked (A : Matrix n n ℝ) (Q : Finset n) :
    (A.submatrix (fun i : Q ↦ (i : n)) (fun j : Q ↦ (j : n))).cutNorm =
      (Matrix.of fun i j : n ↦ if i ∈ Q ∧ j ∈ Q then A i j else 0).cutNorm := by
  set M : Matrix n n ℝ := Matrix.of fun i j : n ↦ if i ∈ Q ∧ j ∈ Q then A i j else 0
  apply le_antisymm
  · rw [cutNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I', J'⟩ _ ↦ ?_
    let emb : Q ↪ n := ⟨Subtype.val, Subtype.val_injective⟩
    have heq : ∑ i ∈ I', ∑ j ∈ J', A.submatrix (fun i : Q ↦ (i : n)) (fun j : Q ↦ (j : n)) i j =
        ∑ i ∈ I'.map emb, ∑ j ∈ J'.map emb, M i j := by
      simp only [Finset.sum_map, emb, Function.Embedding.coeFn_mk, submatrix_apply, M, of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [i.property, j.property]
    rw [heq]
    exact M.abs_sum_submatrix_le_cutNorm (I'.map emb) (J'.map emb)
  · rw [M.cutNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I₀, J₀⟩ _ ↦ ?_
    let I' : Finset Q := Q.attach.filter fun i ↦ i.val ∈ I₀
    let J' : Finset Q := Q.attach.filter fun j ↦ j.val ∈ J₀
    have heq : ∑ i ∈ I₀, ∑ j ∈ J₀, M i j =
        ∑ i ∈ I', ∑ j ∈ J', A.submatrix (fun i : Q ↦ (i : n)) (fun j : Q ↦ (j : n)) i j := by
      have h1 (i : n) : ∑ j ∈ J₀, M i j = if i ∈ Q then ∑ j ∈ J', A i j.val else 0 := by
        by_cases hi : i ∈ Q
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          simp only [M, of_apply, hi, true_and, ← Finset.sum_filter]
          exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun j hj ↦ by simp [J', (Finset.mem_filter.mp hj).1])
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun y hy ↦ ⟨y.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, y.property⟩,
              Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        · simp [M, hi]
      simp_rw [h1, ← Finset.sum_filter]
      exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi ↦ by simp [I', (Finset.mem_filter.mp hi).1])
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, x.property⟩,
          Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [heq]
    exact (A.submatrix Subtype.val Subtype.val).abs_sum_submatrix_le_cutNorm I' J'

private lemma pi_gine_zinn_sup_vec_core {m : ℕ} {T : Type*} [Fintype T]
    (ν : Fin m → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)]
    {p : ℝ} (hp_bdd : |p| ≤ 1) (w : Fin m → T → ℝ)
    (hcoord_bdd : ∀ᵐ u ∂(Measure.pi ν), ∀ k : Fin m, |u k| ≤ 1)
    (hmean_p : ∀ k : Fin m, ∫ u, u k ∂(Measure.pi ν) = p)
    (hcoord_int : ∀ k : Fin m, Integrable (fun u : Fin m → ℝ ↦ u k) (Measure.pi ν))
    (hprod_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ k, (q.1 k - q.2 k) • w k‖) ((Measure.pi ν).prod (Measure.pi ν))) :
    ∫ u, ‖∑ k, (u k - p) • w k‖ ∂(Measure.pi ν) ≤
      2 * ∫ u, (𝔼 ε : Fin m → ℤˣ, ‖∑ k, ((ε k : ℝ) * u k) • w k‖) ∂(Measure.pi ν) := by
  let piM : Measure (Fin m → ℝ) := Measure.pi ν
  let K : ℝ := ∑ k : Fin m, 2 * ‖w k‖
  have hjensen : ∫ u, ‖∑ k, (u k - p) • w k‖ ∂piM ≤
      ∫ q, ‖∑ k, (q.1 k - q.2 k) • w k‖ ∂(piM.prod piM) := by
    have hpt : ∀ᵐ u ∂piM, ‖∑ k, (u k - p) • w k‖ ≤ ∫ y, ‖∑ k, (u k - y k) • w k‖ ∂piM := by
      filter_upwards [hprod_int.prod_right_ae] with u _
      have heq : ∑ k, (u k - p) • w k = ∫ y, (∑ k, (u k - y k) • w k) ∂piM := by
        have hk_int (k : Fin m) : Integrable (fun y : Fin m → ℝ ↦ (u k - y k) • w k) piM := by
          simpa only [Pi.sub_apply] using
            ((integrable_const (u k)).sub (hcoord_int k)).smul_const (w k)
        rw [integral_sum_local _ fun k _ ↦ hk_int k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_smul_const, integral_sub (integrable_const (u k)) (hcoord_int k),
          integral_const, probReal_univ, smul_eq_mul, one_mul, hmean_p k]
      rw [heq]; exact norm_integral_le_integral_norm _
    have hlhs_int : Integrable (fun u : Fin m → ℝ ↦ ‖∑ k, (u k - p) • w k‖) piM := by
      have hc : Continuous (fun u : Fin m → ℝ ↦ ‖∑ k, (u k - p) • w k‖) :=
        continuous_norm.comp (continuous_sum_local _ fun k _ ↦
          ((continuous_apply k).sub continuous_const).smul continuous_const)
      refine Integrable.of_bound hc.aestronglyMeasurable K ?_
      filter_upwards [hcoord_bdd] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hu k])) (norm_nonneg _)
    exact (integral_mono_ae hlhs_int hprod_int.integral_prod_left hpt).trans_eq
      (integral_prod _ hprod_int).symm
  have hrad_int (ε : Fin m → ℤˣ) : Integrable (fun u : Fin m → ℝ ↦
      ‖∑ k, ((ε k : ℝ) * u k) • w k‖) piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ ‖∑ k, ((ε k : ℝ) * u k) • w k‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        (continuous_const.mul (continuous_apply k)).smul continuous_const)
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [hcoord_bdd] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hε : |(ε k : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
    rw [hε, one_mul]
    exact mul_le_mul_of_nonneg_right ((hu k).trans (by norm_num)) (norm_nonneg _)
  have hflip (ε : Fin m → ℤˣ) :
      ∫ q, ‖∑ k, (q.1 k - q.2 k) • w k‖ ∂(piM.prod piM) ≤
        2 * ∫ u, ‖∑ k, ((ε k : ℝ) * u k) • w k‖ ∂piM := by
    classical
    let s : Finset (Fin m) := Finset.univ.filter fun k ↦ ε k = -1
    have hmp := measurePreserving_flipFinSet_cn ν s
    have h1 : ∫ q, ‖∑ k, (q.1 k - q.2 k) • w k‖ ∂(piM.prod piM) =
        ∫ q, ‖∑ k, ((ε k : ℝ) * (q.1 k - q.2 k)) • w k‖ ∂(piM.prod piM) := by
      have hc_q : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
          ‖∑ k, (q.1 k - q.2 k) • w k‖) :=
        continuous_norm.comp (continuous_sum_local _ fun k _ ↦
          (((continuous_apply k).comp continuous_fst).sub
            ((continuous_apply k).comp continuous_snd)).smul continuous_const)
      have hmap_f := integral_map (μ := piM.prod piM) hmp.measurable.aemeasurable
        hc_q.aestronglyMeasurable
      rw [hmp.map_eq] at hmap_f
      rw [hmap_f]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨u, y⟩ ↦ ?_)
      dsimp only
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases Int.units_eq_one_or (ε k) with h | h <;> simp [flipFinSet_cn, s, h, neg_sub]
    rw [h1]
    have hl_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ‖∑ k, ((ε k : ℝ) * (q.1 k - q.2 k)) • w k‖) (piM.prod piM) := by
      refine (hmp.integrable_comp_of_integrable hprod_int).congr
        (Filter.Eventually.of_forall fun ⟨u, y⟩ ↦ ?_)
      dsimp only [Function.comp_apply]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases Int.units_eq_one_or (ε k) with h | h <;> simp [flipFinSet_cn, s, h, neg_sub]
    have hpt (q : (Fin m → ℝ) × (Fin m → ℝ)) :
        ‖∑ k, ((ε k : ℝ) * (q.1 k - q.2 k)) • w k‖ ≤
          ‖∑ k, ((ε k : ℝ) * q.1 k) • w k‖ + ‖∑ k, ((ε k : ℝ) * q.2 k) • w k‖ := by
      simp_rw [mul_sub, sub_smul, Finset.sum_sub_distrib]; exact norm_sub_le _ _
    have hr1 := (hrad_int ε).comp_fst piM
    have hr2 := (hrad_int ε).comp_snd piM
    have hint := integral_mono hl_int (hr1.add hr2) hpt
    dsimp only [Pi.add_apply] at hint
    have hfst : ∫ q : (Fin m → ℝ) × (Fin m → ℝ),
        ‖∑ k, ((ε k : ℝ) * q.1 k) • w k‖ ∂(piM.prod piM) =
      ∫ u, ‖∑ k, ((ε k : ℝ) * u k) • w k‖ ∂piM := by
      simpa using integral_fun_fst (μ := piM) (ν := piM) (fun u ↦ ‖∑ k, ((ε k : ℝ) * u k) • w k‖)
    have hsnd : ∫ q : (Fin m → ℝ) × (Fin m → ℝ),
        ‖∑ k, ((ε k : ℝ) * q.2 k) • w k‖ ∂(piM.prod piM) =
      ∫ y, ‖∑ k, ((ε k : ℝ) * y k) • w k‖ ∂piM := by
      simpa using integral_fun_snd (μ := piM) (ν := piM) (fun y ↦ ‖∑ k, ((ε k : ℝ) * y k) • w k‖)
    rw [integral_add hr1 hr2, hfst, hsnd] at hint
    linarith
  have hmain_pi : ∫ u, ‖∑ k, (u k - p) • w k‖ ∂piM ≤
      2 * ∫ u, (𝔼 ε : Fin m → ℤˣ, ‖∑ k, ((ε k : ℝ) * u k) • w k‖) ∂piM := by
    have hconst : ∫ q, ‖∑ k, (q.1 k - q.2 k) • w k‖ ∂(piM.prod piM) =
        𝔼 _ε : Fin m → ℤˣ, ∫ q, ‖∑ k, (q.1 k - q.2 k) • w k‖ ∂(piM.prod piM) :=
      (Finset.expect_const Finset.univ_nonempty _).symm
    refine hjensen.trans ?_
    rw [hconst]
    refine (Finset.expect_le_expect fun ε _ ↦ hflip ε).trans_eq ?_
    rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card]
    congr 1; simp_rw [Fintype.expect_eq_sum_div_card]
    rw [← integral_sum_local _ fun ε _ ↦ hrad_int ε, div_eq_mul_inv, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact hmain_pi

private lemma gine_zinn_sup_vec_le {I T : Type*} [Fintype I] [DecidableEq I]
    [Fintype T] [Nonempty T] {δ : I → Ω → ℝ}
    (hδ_ind : iIndepFun δ μ) (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_bdd : ∀ i, ∀ᵐ ω ∂μ, |δ i ω| ≤ (1 : ℝ))
    {p : ℝ} (hp_mean : ∀ i, ∫ ω, δ i ω ∂μ = p) (hp_bdd : |p| ≤ 1)
    (v : I → T → ℝ) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ |∑ i, (δ i ω - p) * v i t|) ∂μ ≤
      2 * ∫ ω, (𝔼 ε : I → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ |∑ i, (ε i : ℝ) * (δ i ω * v i t)|) ∂μ := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let m : ℕ := Fintype.card I
  let η : Fin m → Ω → ℝ := fun k ↦ δ (e.symm k)
  let w : Fin m → T → ℝ := fun k ↦ v (e.symm k)
  have hη_meas (k : Fin m) : Measurable (η k) := hδ_meas (e.symm k)
  have hη_ind : iIndepFun η μ := hδ_ind.precomp e.symm.injective
  have hη_bdd (k : Fin m) : ∀ᵐ ω ∂μ, |η k ω| ≤ 1 := hδ_bdd (e.symm k)
  let ν : Fin m → Measure ℝ := fun k ↦ μ.map (η k)
  have inst_prob : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff (hη_meas k).aemeasurable).mpr inferInstance
  let piM : Measure (Fin m → ℝ) := Measure.pi ν
  have hvec_m : Measurable (fun ω k ↦ η k ω) := Measurable.of_eval hη_meas
  have hmap : μ.map (fun ω k ↦ η k ω) = piM :=
    hη_ind.map_fun_eq_pi_map fun k ↦ (hη_meas k).aemeasurable
  have hcoord_bdd : ∀ᵐ u ∂piM, ∀ k : Fin m, |u k| ≤ 1 := by
    have hms : MeasurableSet {u : Fin m → ℝ | ∀ k : Fin m, |u k| ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply k)) measurable_const
    rw [← hmap, ae_map_iff hvec_m.aemeasurable hms]
    exact ae_all_iff.mpr hη_bdd
  have hmean_p (k : Fin m) : ∫ u, u k ∂piM = p := by
    have hmp := measurePreserving_eval ν k
    have h1 := integral_map (μ := piM) (measurable_pi_apply k).aemeasurable
      (f := id) aestronglyMeasurable_id
    rw [show piM.map (Function.eval k) = ν k from hmp.map_eq] at h1
    exact (h1.symm.trans (integral_map (hη_meas k).aemeasurable aestronglyMeasurable_id)).trans
      (hp_mean (e.symm k))
  let normT (f : T → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t ↦ |f t|
  have hnormT_eq (f : T → ℝ) : normT f = ‖f‖ := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm f t
    · refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _)
        (Finset.le_sup' (fun s ↦ |f s|) (Finset.mem_univ (Classical.arbitrary T))))).mpr fun t ↦ ?_
      simpa [Real.norm_eq_abs] using Finset.le_sup' (fun s ↦ |f s|) (Finset.mem_univ t)
  set K : ℝ := ∑ k : Fin m, 2 * ‖w k‖
  have hcoord_int (k : Fin m) : Integrable (fun u : Fin m → ℝ ↦ u k) piM := by
    refine Integrable.of_bound (measurable_pi_apply k).aestronglyMeasurable 1 ?_
    filter_upwards [hcoord_bdd] with u hu; simpa [Real.norm_eq_abs] using hu k
  have hprod_int : Integrable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
      ‖∑ k, (q.1 k - q.2 k) • w k‖) (piM.prod piM) := by
    have hc : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ ‖∑ k, (q.1 k - q.2 k) • w k‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        (((continuous_apply k).comp continuous_fst).sub
          ((continuous_apply k).comp continuous_snd)).smul continuous_const)
    refine Integrable.of_bound hc.aestronglyMeasurable K ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)
      ((MeasureTheory.measurePreserving_snd (μ := piM)
        (ν := piM)).quasiMeasurePreserving.tendsto_ae.eventually hcoord_bdd)] with q ⟨hu, hy⟩
    let u := q.1
    let y := q.2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hu k, hy k]))
      (norm_nonneg _)
  have hmain_pi := pi_gine_zinn_sup_vec_core ν hp_bdd w hcoord_bdd hmean_p
    hcoord_int hprod_int
  have hlhs_map : ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ |∑ i, (δ i ω - p) * v i t|) ∂μ =
      ∫ u, ‖∑ k, (u k - p) • w k‖ ∂piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦ ‖∑ k, (u k - p) • w k‖) :=
      continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        ((continuous_apply k).sub continuous_const).smul continuous_const)
    rw [← hmap, integral_map hvec_m.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← hnormT_eq]; dsimp only [normT]
    congr 1; ext t; congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (e.symm.sum_comp (fun i ↦ (δ i ω - p) * v i t)).symm
  have hrhs_map : ∫ ω, (𝔼 ε : I → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun t ↦ |∑ i, (ε i : ℝ) * (δ i ω * v i t)|) ∂μ =
      ∫ u, (𝔼 ε : Fin m → ℤˣ, ‖∑ k, ((ε k : ℝ) * u k) • w k‖) ∂piM := by
    have hc : Continuous (fun u : Fin m → ℝ ↦
        𝔼 ε : Fin m → ℤˣ, ‖∑ k, ((ε k : ℝ) * u k) • w k‖) := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      refine Continuous.div_const (continuous_sum_local _ fun ε _ ↦ ?_) _
      exact continuous_norm.comp (continuous_sum_local _ fun k _ ↦
        (continuous_const.mul (continuous_apply k)).smul continuous_const)
    rw [← hmap, integral_map hvec_m.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    refine Fintype.expect_equiv (e.arrowCongr (Equiv.refl ℤˣ)) _ _ fun ε ↦ ?_
    rw [← hnormT_eq]; dsimp only [normT]
    congr 1; ext t; congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e.symm.sum_comp (fun i ↦ (ε i : ℝ) * (δ i ω * v i t))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [η, w, mul_assoc]
  rw [hlhs_map, hrhs_map]
  exact hmain_pi

private lemma row_bernoulli_rademacher_col_bound (B : Matrix n n ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    {δ : n → Ω → ℝ} (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_01 : ∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1)
    (hδ_int : ∀ i, Integrable (δ i) μ) (hδ_mean : ∀ i, ∫ ω, δ i ω ∂μ = p) :
    let v : n → (n → ℤˣ) → ℝ := fun i x ↦ |∑ j : n, B i j * (x j : ℝ)|
    (∀ᵐ ω ∂μ, (𝔼 ε : n → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun x : n → ℤˣ ↦ |∑ i : n, (ε i : ℝ) * (δ i ω * v i x)|) ≤
      2 * ∑ j : n, Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) ∧
    (∀ j : n, Integrable (fun ω ↦ Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) μ) ∧
    ∫ ω, (∑ j : n, Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) ∂μ ≤
      Real.sqrt p * B.colEuclideanSum := by
  intro v
  have hδ_bdd (i : n) : ∀ᵐ ω ∂μ, |δ i ω| ≤ 1 := by
    filter_upwards [hδ_01 i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hcontr_ae : ∀ᵐ ω ∂μ,
      (𝔼 ε : n → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
          fun x : n → ℤˣ ↦ |∑ i : n, (ε i : ℝ) * (δ i ω * v i x)|) ≤
        2 * ∑ j : n, Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2) := by
    filter_upwards [ae_all_iff.mpr hδ_01] with ω hω
    have hrew (ε : n → ℤˣ) (x : n → ℤˣ) :
        |∑ i : n, (ε i : ℝ) * (δ i ω * v i x)| =
          abs (∑ i : n, (ε i : ℝ) * |∑ j : n, (δ i ω * B i j) * (x j : ℝ)|) := by
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hnn : 0 ≤ δ i ω := by rcases hω i with h | h <;> linarith
      simp_rw [mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_nonneg hnn]; rfl
    simp_rw [hrew]
    refine (rademacher_sup_abs_inner_le_l1 (fun i j ↦ δ i ω * B i j)).trans ?_
    rw [Finset.expect_sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le_two
    have hcs := TauCeti.rademacherMoment_one_le_rademacherSecondMoment
      (fun i : n ↦ δ i ω * B i j)
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one,
      TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℝ] at hcs
    have h2 : ‖WithLp.toLp 2 (fun i : n ↦ δ i ω * B i j)‖ =
        Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2) := by
      have hsq : ‖WithLp.toLp 2 (fun i : n ↦ δ i ω * B i j)‖ ^ 2 =
          ∑ i : n, δ i ω * (B i j) ^ 2 := by
        rw [show ‖WithLp.toLp 2 (fun i : n ↦ δ i ω * B i j)‖ ^ 2 =
            ∑ i : n, (δ i ω * B i j) ^ 2 by
          simpa [Real.norm_eq_abs, sq_abs] using
            PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℝ) (WithLp.toLp 2 _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases hω i with h | h <;> simp [h]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have heq_m1 : (𝔼 ε : n → ℤˣ, |∑ i : n, (ε i : ℝ) * (δ i ω * B i j)|) =
        𝔼 ε : n → ℤˣ, ‖∑ i : n, ε i • (δ i ω * B i j)‖ ^ (1 : ℝ) := by
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      simp [Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul]
    rw [heq_m1]; linarith
  have hterm_int (j : n) : Integrable (fun ω ↦ Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) μ := by
    have hm : Measurable (fun ω ↦ Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp
        (Finset.measurable_sum _ fun i _ ↦ (hδ_meas i).mul_const _)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.sqrt (∑ i : n, (B i j) ^ 2)) ?_
    filter_upwards [ae_all_iff.mpr hδ_01] with ω hω
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rcases hω i with h0 | h1 <;> [simp [h0, sq_nonneg (B i j)]; simp [h1]]
  have hcol_int_le : ∫ ω, (∑ j : n, Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) ∂μ ≤
      Real.sqrt p * B.colEuclideanSum := by
    rw [integral_sum_local _ fun j _ ↦ hterm_int j, colEuclideanSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlin_int : Integrable (fun ω ↦ ∑ i : n, δ i ω * (B i j) ^ 2) μ :=
      integrable_sum_local _ fun i _ ↦ (hδ_int i).mul_const _
    have hae_sq : ((fun x : ℝ ↦ x ^ 2) ∘ fun ω ↦ Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2)) =ᵐ[μ]
        fun ω ↦ ∑ i : n, δ i ω * (B i j) ^ 2 := by
      filter_upwards [ae_all_iff.mpr hδ_01] with ω hω
      dsimp only [Function.comp_apply]
      refine Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ ?_)
      rcases hω i with h0 | h1 <;> [simp [h0]; simp [h1, sq_nonneg (B i j)]]
    have hsq_j : (∫ ω, Real.sqrt (∑ i : n, δ i ω * (B i j) ^ 2) ∂μ) ^ 2 ≤
        p * ∑ i : n, (B i j) ^ 2 := by
      have hj := ((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) (hterm_int j)
        (hlin_int.congr hae_sq.symm)).trans_eq (integral_congr_ae hae_sq)
      have hmean_sum : ∫ ω, (∑ i : n, δ i ω * (B i j) ^ 2) ∂μ = p * ∑ i : n, (B i j) ^ 2 := by
        rw [integral_sum_local _ fun i _ ↦ (hδ_int i).mul_const _, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, hδ_mean i]
      rwa [hmean_sum] at hj
    have hrhs_sq : p * ∑ i : n, (B i j) ^ 2 =
        (Real.sqrt p * Real.sqrt (∑ i : n, (B i j) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hrhs_sq] at hsq_j
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (by positivity)).mp hsq_j
  exact ⟨hcontr_ae, hterm_int, hcol_int_le⟩

/-- **Row-Bernoulli `ℓ_∞ → ℓ_1` sampling inequality.** For `B : Matrix n n ℝ`, `p ∈ [0, 1]`, and
independent `{0, 1}`-valued indicators `δ : n → Ω → ℝ` with `∫ ω, δ i ω ∂μ = p`,
`∫ ω, (Matrix.of fun i j ↦ δ i ω * B i j).linfToL1Norm ∂μ ≤
  p * B.linfToL1Norm + 4 * √p * B.colEuclideanSum`. -/
theorem row_bernoulli_linfToL1Norm_le (B : Matrix n n ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : n → Ω → ℝ} (hδ_ind : iIndepFun δ μ) (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_01 : ∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) (hδ_mean : ∀ i, ∫ ω, δ i ω ∂μ = p) :
    ∫ ω, (Matrix.of fun i j ↦ δ i ω * B i j).linfToL1Norm ∂μ ≤
      p * B.linfToL1Norm + 4 * Real.sqrt p * B.colEuclideanSum := by
  let v : n → (n → ℤˣ) → ℝ := fun i x ↦ |∑ j : n, B i j * (x j : ℝ)|
  have hδ_bdd (i : n) : ∀ᵐ ω ∂μ, |δ i ω| ≤ 1 := by
    filter_upwards [hδ_01 i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hδ_int (i : n) : Integrable (δ i) μ :=
    Integrable.of_bound (hδ_meas i).aestronglyMeasurable 1
      (by filter_upwards [hδ_bdd i] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hpt_ae : ∀ᵐ ω ∂μ, (Matrix.of fun i j ↦ δ i ω * B i j).linfToL1Norm ≤
      p * B.linfToL1Norm +
        Finset.univ.sup' Finset.univ_nonempty
          fun x : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i x| := by
    filter_upwards [ae_all_iff.mpr hδ_01] with ω hω
    rw [linfToL1Norm_eq_sup_sum_abs]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    have hrow (i : n) : |∑ j : n, (Matrix.of fun r c ↦ δ r ω * B r c) i j * (x j : ℝ)| =
        δ i ω * v i x := by
      simp only [of_apply, mul_assoc]
      rw [← Finset.mul_sum, abs_mul]
      have hnn : 0 ≤ δ i ω := by rcases hω i with h | h <;> linarith
      rw [abs_of_nonneg hnn]
    simp_rw [hrow]
    have hsplit : ∑ i : n, δ i ω * v i x =
        p * (∑ i : n, v i x) + ∑ i : n, (δ i ω - p) * v i x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit]
    have hB_x : ∑ i : n, v i x ≤ B.linfToL1Norm := by
      rw [B.linfToL1Norm_eq_sup_sum_abs]
      exact Finset.le_sup' (fun z : n → ℤˣ ↦ ∑ i : n, v i z) (Finset.mem_univ x)
    have hdev_x := Finset.le_sup'
      (fun z : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i z|) (Finset.mem_univ x)
    linarith [mul_le_mul_of_nonneg_left hB_x hp0, le_abs_self (∑ i : n, (δ i ω - p) * v i x)]
  have hsym := gine_zinn_sup_vec_le hδ_ind hδ_meas hδ_bdd hδ_mean
    (by rw [abs_le]; constructor <;> linarith) v
  obtain ⟨hcontr_ae, hterm_int, hcol_int_le⟩ :=
    row_bernoulli_rademacher_col_bound B hp0 hδ_meas hδ_01 hδ_int hδ_mean
  have hlhs_int : Integrable (fun ω ↦ (Matrix.of fun i j ↦ δ i ω * B i j).linfToL1Norm) μ := by
    have hm : Measurable (fun ω ↦ (Matrix.of fun i j ↦ δ i ω * B i j).linfToL1Norm) := by
      simp_rw [linfToL1Norm_def]
      refine measurable_sup'_local Finset.univ Finset.univ_nonempty fun q _ ↦ ?_
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        ((measurable_const.mul ((hδ_meas i).mul_const (B i j))).mul_const _)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (∑ i : n, ∑ j : n, |B i j|) ?_
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω hω
    rw [Real.norm_of_nonneg (linfToL1Norm_nonneg _), linfToL1Norm_eq_sup_sum_abs]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [of_apply, abs_mul]
    have hx : |(x j : ℝ)| = 1 := by rcases Int.units_eq_one_or (x j) with h | h <;> simp [h]
    rw [hx, mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) (hω i)
  have hdev_int : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      fun x : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i x|) μ := by
    have hm : Measurable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        fun x : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i x|) :=
      measurable_sup'_local Finset.univ Finset.univ_nonempty fun x _ ↦
        continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
          ((hδ_meas i).sub_const p).mul_const (v i x))
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : n, 2 * ∑ j : n, |B i j|) ?_
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω hω
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        fun x : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i x| :=
      le_trans (abs_nonneg _) (Finset.le_sup'
        (fun x : n → ℤˣ ↦ |∑ i : n, (δ i ω - p) * v i x|) (Finset.mem_univ (fun _ ↦ 1)))
    rw [Real.norm_of_nonneg hsup_nn]
    refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have hv_le : |v i x| ≤ ∑ j : n, |B i j| := by
      dsimp only [v]; rw [abs_abs]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      rcases Int.units_eq_one_or (x j) with h | h <;> simp [h]
    exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_of_nonneg hp0]; linarith [hω i]))
      hv_le (abs_nonneg _) zero_le_two
  have hrad_int : Integrable (fun ω ↦ 𝔼 ε : n → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
      fun x : n → ℤˣ ↦ |∑ i : n, (ε i : ℝ) * (δ i ω * v i x)|) μ := by
    have hm : Measurable (fun ω ↦ 𝔼 ε : n → ℤˣ, Finset.univ.sup' Finset.univ_nonempty
        fun x : n → ℤˣ ↦ |∑ i : n, (ε i : ℝ) * (δ i ω * v i x)|) := by
      simp_rw [Fintype.expect_eq_sum_div_card]
      refine Measurable.div_const (Finset.measurable_sum _ fun ε _ ↦ ?_) _
      exact measurable_sup'_local Finset.univ Finset.univ_nonempty fun x _ ↦
        continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul ((hδ_meas i).mul_const (v i x)))
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : n, ∑ j : n, |B i j|) ?_
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ ↦ le_trans (abs_nonneg _)
      (Finset.le_sup' (fun x : n → ℤˣ ↦ |∑ i : n, _ * (δ i ω * v i x)|)
        (Finset.mem_univ (fun _ ↦ 1))))]
    refine (Finset.expect_le_expect fun ε _ ↦
      Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_).trans_eq
        (Finset.expect_const Finset.univ_nonempty _)
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hε : |(ε i : ℝ)| = 1 := by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    have hv_le : |v i x| ≤ ∑ j : n, |B i j| := by
      dsimp only [v]; rw [abs_abs]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; rcases Int.units_eq_one_or (x j) with h | h <;> simp [h]
    rw [hε, one_mul]
    simpa using mul_le_mul (hω i) hv_le (abs_nonneg _) zero_le_one
  have hc_int : Integrable (fun _ : Ω ↦ p * B.linfToL1Norm) μ := integrable_const _
  have h1 := integral_mono_ae hlhs_int (hc_int.add hdev_int) hpt_ae
  dsimp only [Pi.add_apply] at h1
  rw [integral_add hc_int hdev_int, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  have hsum_term_int := (integrable_sum_local Finset.univ fun j _ ↦ hterm_int j).const_mul 2
  have h2 := integral_mono_ae hrad_int hsum_term_int hcontr_ae
  rw [integral_const_mul] at h2
  linarith

private lemma piNorm_offDiag_bilin_eq_linfToL1Norm (A₀ : Matrix n n ℝ)
    (hA₀_diag : ∀ i : n, A₀ i i = 0) (u v : n → ℝ) :
    let T := (n → ℤˣ) × (n → ℤˣ)
    let x : n → n → (T → ℝ) := fun i j ↦
      if i = j then 0 else fun q ↦ (q.1 i : ℝ) * A₀ i j * (q.2 j : ℝ)
    ‖∑ i : n, ∑ j : n, (u i * v j) • x i j‖ =
      (Matrix.of fun i j ↦ u i * v j * A₀ i j).linfToL1Norm := by
  intro T x
  let M : Matrix n n ℝ := Matrix.of fun i j ↦ u i * v j * A₀ i j
  have heval (q : T) : (∑ i : n, ∑ j : n, (u i * v j) • x i j) q =
      ∑ i : n, ∑ j : n, (q.1 i : ℝ) * M i j * (q.2 j : ℝ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [x, hA₀_diag i]
    · simp [x, hij]; ring
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (linfToL1Norm_nonneg M)).mpr fun q ↦ ?_
    rw [Real.norm_eq_abs, heval q, M.linfToL1Norm_def]
    rcases le_total 0 (∑ i : n, ∑ j : n, (q.1 i : ℝ) * M i j * (q.2 j : ℝ)) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact Finset.le_sup' (fun r : T ↦ ∑ i : n, ∑ j : n, (r.1 i : ℝ) * M i j * (r.2 j : ℝ))
        (Finset.mem_univ q)
    · rw [abs_of_nonpos h0]
      have hneg : -(∑ i : n, ∑ j : n, (q.1 i : ℝ) * M i j * (q.2 j : ℝ)) =
          ∑ i : n, ∑ j : n, (((-q.1, q.2).1 i : ℤˣ) : ℝ) * M i j *
            (((-q.1, q.2).2 j : ℤˣ) : ℝ) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]
      exact Finset.le_sup' (fun r : T ↦ ∑ i : n, ∑ j : n, (r.1 i : ℝ) * M i j * (r.2 j : ℝ))
        (Finset.mem_univ (-q.1, q.2))
  · rw [M.linfToL1Norm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
    have := norm_le_pi_norm (∑ i : n, ∑ j : n, (u i * v j) • x i j) q
    rw [Real.norm_eq_abs, heval q] at this
    exact (le_abs_self _).trans this

private lemma offDiag_bernoulli_prod_linfToL1Norm_le (A : Matrix n n ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {δ : n → Ω → ℝ}
    (hδ_ind : iIndepFun δ μ) (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_01 : ∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1)
    (hδ_bdd : ∀ i, ∀ᵐ ω ∂μ, |δ i ω| ≤ 1)
    (hδ_int : ∀ i, Integrable (δ i) μ)
    (hδ_mean : ∀ i, ∫ ω, δ i ω ∂μ = p) :
    let A₀ : Matrix n n ℝ := A - diagonal A.diag
    ∫ q : Ω × Ω,
        (Matrix.of fun i j ↦ δ i q.1 * δ j q.2 * A₀ i j).linfToL1Norm ∂(μ.prod μ) ≤
      p ^ 2 * A₀.linfToL1Norm + 4 * p ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum) := by
  intro A₀
  have hA₀_diag (i : n) : A₀ i i = 0 := by simp [A₀]
  let T := (n → ℤˣ) × (n → ℤˣ)
  let x : n → n → (T → ℝ) := fun i j ↦
    if i = j then 0 else fun q ↦ (q.1 i : ℝ) * A₀ i j * (q.2 j : ℝ)
  have hnorm_x (u v : n → ℝ) :
      ‖∑ i : n, ∑ j : n, (u i * v j) • x i j‖ =
        (Matrix.of fun i j ↦ u i * v j * A₀ i j).linfToL1Norm :=
    piNorm_offDiag_bilin_eq_linfToL1Norm A₀ hA₀_diag u v
  let B_mat (ω₂ : Ω) : Matrix n n ℝ := Matrix.of fun i j ↦ δ j ω₂ * A₀ i j
  have hprod_int : Integrable (fun q : Ω × Ω ↦
      (Matrix.of fun i j ↦ δ i q.1 * δ j q.2 * A₀ i j).linfToL1Norm) (μ.prod μ) := by
    simp_rw [← hnorm_x]
    have inst_cnt : Countable (n × n → ℤˣ) := Finite.to_countable
    have hm : Measurable (fun q : Ω × Ω ↦
        ‖∑ i : n, ∑ j : n, (δ i q.1 * δ j q.2) • x i j‖) :=
      continuous_norm.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦
          (((hδ_meas i).comp measurable_fst).mul
            ((hδ_meas j).comp measurable_snd)).smul_const (x i j))
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : n, ∑ j : n, ‖x i j‖) ?_
    filter_upwards [Filter.Eventually.and
      ((MeasureTheory.measurePreserving_fst (μ := μ)
        (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (ae_all_iff.mpr hδ_bdd))
      ((MeasureTheory.measurePreserving_snd (μ := μ)
        (ν := μ)).quasiMeasurePreserving.tendsto_ae.eventually (ae_all_iff.mpr hδ_bdd))] with
      q ⟨h1, h2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    nlinarith [h1 i, h2 j, abs_nonneg (δ i q.1), abs_nonneg (δ j q.2)]
  rw [integral_prod_symm _ hprod_int]
  have hinner_le : ∀ᵐ ω₂ ∂μ,
      ∫ ω₁, (Matrix.of fun i j ↦ δ i ω₁ * δ j ω₂ * A₀ i j).linfToL1Norm ∂μ ≤
        p * (Matrix.of fun j i ↦ δ j ω₂ * A₀ᵀ j i).linfToL1Norm +
          4 * Real.sqrt p * ∑ j : n, δ j ω₂ * Real.sqrt (∑ i : n, (A i j) ^ 2) := by
    filter_upwards [ae_all_iff.mpr hδ_01] with ω₂ hω₂
    have h1 := row_bernoulli_linfToL1Norm_le (B_mat ω₂) hp0 hp1 hδ_ind hδ_meas hδ_01 hδ_mean
    have hrew_mat (ω₁ : Ω) : (Matrix.of fun i j ↦ δ i ω₁ * (B_mat ω₂) i j) =
        Matrix.of fun i j ↦ δ i ω₁ * δ j ω₂ * A₀ i j := by
      refine Matrix.ext fun i j ↦ ?_; simp [B_mat, mul_assoc]
    simp_rw [hrew_mat] at h1
    have htr : (B_mat ω₂).linfToL1Norm = (Matrix.of fun j i ↦ δ j ω₂ * A₀ᵀ j i).linfToL1Norm := by
      rw [← (B_mat ω₂).linfToL1Norm_transpose]; rfl
    have hcol_le : (B_mat ω₂).colEuclideanSum ≤
        ∑ j : n, δ j ω₂ * Real.sqrt (∑ i : n, (A i j) ^ 2) := by
      rw [colEuclideanSum_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnn : 0 ≤ δ j ω₂ := by rcases hω₂ j with h | h <;> linarith
      have hsq_eq : ∑ i : n, ((B_mat ω₂) i j) ^ 2 =
          (δ j ω₂) ^ 2 * ∑ i : n, (A₀ i j) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [B_mat]; ring
      rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)) hnn
      by_cases hij : i = j
      · subst hij; simp [hA₀_diag i, sq_nonneg (A i i)]
      · simp [A₀, diagonal_apply_ne _ hij]
    rw [htr] at h1
    exact h1.trans (by gcongr)
  have hr1_int : Integrable (fun ω₂ ↦
      p * (Matrix.of fun j i ↦ δ j ω₂ * A₀ᵀ j i).linfToL1Norm) μ := by
    have hm : Measurable (fun ω₂ ↦ (Matrix.of fun j i ↦ δ j ω₂ * A₀ᵀ j i).linfToL1Norm) := by
      simp_rw [linfToL1Norm_def]
      exact measurable_sup'_local Finset.univ Finset.univ_nonempty fun q _ ↦
        Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
          ((measurable_const.mul ((hδ_meas j).mul_const (A₀ᵀ j i))).mul_const _)
    refine (Integrable.of_bound hm.aestronglyMeasurable
      (∑ j : n, ∑ i : n, |A₀ᵀ j i|) ?_).const_mul p
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω₂ hω₂
    rw [Real.norm_of_nonneg (linfToL1Norm_nonneg _), linfToL1Norm_eq_sup_sum_abs]
    refine Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ Finset.sum_le_sum fun j _ ↦
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [of_apply, abs_mul]
    have hx : |(z i : ℝ)| = 1 := by rcases Int.units_eq_one_or (z i) with h | h <;> simp [h]
    rw [hx, mul_one]
    exact mul_le_of_le_one_left (abs_nonneg _) (hω₂ j)
  have hr2_int : Integrable (fun ω₂ ↦
      4 * Real.sqrt p * ∑ j : n, δ j ω₂ * Real.sqrt (∑ i : n, (A i j) ^ 2)) μ :=
    (integrable_sum_local _ fun j _ ↦ (hδ_int j).mul_const _).const_mul _
  have hint := integral_mono_ae hprod_int.integral_prod_right (hr1_int.add hr2_int) hinner_le
  dsimp only [Pi.add_apply] at hint
  rw [integral_add hr1_int hr2_int, integral_const_mul, integral_const_mul,
    integral_sum_local _ fun j _ ↦ (hδ_int j).mul_const _] at hint
  have hsum_mean : ∑ j : n, ∫ ω₂, δ j ω₂ * Real.sqrt (∑ i : n, (A i j) ^ 2) ∂μ =
      p * A.colEuclideanSum := by
    rw [colEuclideanSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, hδ_mean j]
  have htr_row := row_bernoulli_linfToL1Norm_le A₀ᵀ hp0 hp1 hδ_ind hδ_meas hδ_01 hδ_mean
  have hA₀t_col : A₀ᵀ.colEuclideanSum ≤ Aᵀ.colEuclideanSum := by
    rw [colEuclideanSum_def, colEuclideanSum_def]
    refine Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hij : j = i
    · subst hij; simp [transpose_apply, hA₀_diag j, sq_nonneg (A j j)]
    · simp [transpose_apply, A₀, diagonal_apply_ne _ (Ne.symm hij)]
  have hp32 : p * Real.sqrt p = p ^ (3 / 2 : ℝ) := by
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hp0 (by norm_num)]
      norm_num
  rw [hsum_mean] at hint
  rw [A₀.linfToL1Norm_transpose] at htr_row
  have hmul_p := mul_le_mul_of_nonneg_left
    (htr_row.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hA₀t_col (by positivity)) _)) hp0
  calc ∫ ω₂, (∫ ω₁, (Matrix.of fun i j ↦ δ i ω₁ * δ j ω₂ * A₀ i j).linfToL1Norm ∂μ) ∂μ
      ≤ p * (p * A₀.linfToL1Norm + 4 * Real.sqrt p * Aᵀ.colEuclideanSum) +
          4 * Real.sqrt p * (p * A.colEuclideanSum) := by linarith
    _ = p ^ 2 * A₀.linfToL1Norm +
          4 * (p * Real.sqrt p) * (A.colEuclideanSum + Aᵀ.colEuclideanSum) := by ring
    _ = p ^ 2 * A₀.linfToL1Norm +
          4 * p ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum) := by rw [hp32]

/-- **Rudelson–Vershynin Cut-Norm Decay for Bernoulli-Selected Principal Submatrices.** For
`A : Matrix n n ℝ`, `p ∈ [0, 1]`, and independent `{0, 1}`-valued indicators `δ : n → Ω → ℝ`
(`∫ ω, δ i ω ∂μ = p`),
`∫ ω, (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm ∂μ ≤
  160 * (p^2 * (A - diagonal A.diag).cutNorm + p * (diagonal A.diag).cutNorm +
    p^(3/2) * (A.colEuclideanSum + Aᵀ.colEuclideanSum))`. -/
theorem expected_bernoulli_cutNorm_le (A : Matrix n n ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : n → Ω → ℝ} (hδ_ind : iIndepFun δ μ) (hδ_meas : ∀ i, Measurable (δ i))
    (hδ_01 : ∀ i, ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1) (hδ_mean : ∀ i, ∫ ω, δ i ω ∂μ = p) :
    ∫ ω, (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm ∂μ ≤
      160 * (p ^ 2 * (A - diagonal A.diag).cutNorm + p * (diagonal A.diag).cutNorm +
        p ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum)) := by
  set A₀ : Matrix n n ℝ := A - diagonal A.diag
  have hA₀_diag (i : n) : A₀ i i = 0 := by simp [A₀]
  let T := (n → ℤˣ) × (n → ℤˣ)
  let x : n → n → (T → ℝ) := fun i j ↦
    if i = j then 0 else fun q ↦ (q.1 i : ℝ) * A₀ i j * (q.2 j : ℝ)
  have hx_diag (i : n) : x i i = 0 := by simp [x]
  have hnorm_x (u v : n → ℝ) :
      ‖∑ i : n, ∑ j : n, (u i * v j) • x i j‖ =
        (Matrix.of fun i j ↦ u i * v j * A₀ i j).linfToL1Norm :=
    piNorm_offDiag_bilin_eq_linfToL1Norm A₀ hA₀_diag u v
  have hδ_bdd (i : n) : ∀ᵐ ω ∂μ, |δ i ω| ≤ 1 := by
    filter_upwards [hδ_01 i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hδ_int (i : n) : Integrable (δ i) μ :=
    Integrable.of_bound (hδ_meas i).aestronglyMeasurable 1
      (by filter_upwards [hδ_bdd i] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hpt_ae : ∀ᵐ ω ∂μ, (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm ≤
      (∑ i : n, δ i ω * |A i i|) + ‖∑ i : n, ∑ j : n, (δ i ω * δ j ω) • x i j‖ := by
    filter_upwards [ae_all_iff.mpr hδ_01] with ω hω
    rw [hnorm_x]
    have hmask_eq : (Matrix.of fun i j : n ↦ δ i ω * δ j ω * A i j) =
        diagonal (fun i ↦ δ i ω * A i i) + Matrix.of fun i j ↦ δ i ω * δ j ω * A₀ i j := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [of_apply, Matrix.add_apply]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, hA₀_diag i, mul_zero, add_zero]
        rcases hω i with h | h <;> simp [h]
      · simp [diagonal_apply_ne _ hij, A₀]
    rw [hmask_eq]
    have hdiag_le : (diagonal (fun i ↦ δ i ω * A i i)).cutNorm ≤ ∑ i : n, δ i ω * |A i i| := by
      rw [cutNorm_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I', J'⟩ _ ↦ ?_
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ I', |∑ j ∈ J', diagonal (fun k ↦ δ k ω * A k k) i j|
          ≤ ∑ i : n, |∑ j ∈ J', diagonal (fun k ↦ δ k ω * A k k) i j| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
        _ ≤ ∑ i : n, δ i ω * |A i i| := Finset.sum_le_sum fun i _ ↦ by
            have hnn : 0 ≤ δ i ω := by rcases hω i with h | h <;> linarith
            by_cases hiJ : i ∈ J'
            · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne' _ hji])
                (fun hni ↦ absurd hiJ hni), diagonal_apply_eq, abs_mul, abs_of_nonneg hnn]
            · rw [Finset.sum_eq_zero (fun j hj ↦ by
                refine diagonal_apply_ne _ fun hij ↦ ?_
                subst hij; exact hiJ hj),
                abs_zero]
              exact mul_nonneg hnn (abs_nonneg _)
    exact (cutNorm_add_le _ _).trans
      (add_le_add hdiag_le (cutNorm_le_linfToL1Norm _))
  have hbt := bourgain_tzafriri_offDiag_le hδ_ind hδ_meas zero_le_one hδ_bdd hx_diag
  simp_rw [hnorm_x] at hbt
  have hprod_fub :
      ∫ q : Ω × Ω, (Matrix.of fun i j ↦ δ i q.1 * δ j q.2 * A₀ i j).linfToL1Norm ∂(μ.prod μ) ≤
        p ^ 2 * A₀.linfToL1Norm +
          4 * p ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum) :=
    offDiag_bernoulli_prod_linfToL1Norm_le A hp0 hp1 hδ_ind hδ_meas hδ_01 hδ_bdd hδ_int hδ_mean
  have hlhs_int : Integrable (fun ω ↦
      (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm) μ := by
    have hm : Measurable (fun ω ↦
        (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm) := by
      simp_rw [cutNorm_def]
      refine measurable_sup'_local Finset.univ Finset.univ_nonempty fun pq _ ↦
        continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦
          Finset.measurable_sum _ fun j _ ↦ ?_)
      exact ((hδ_meas i).mul (hδ_meas j)).mul_const (A i j)
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : n, ∑ j : n, |A i j|) ?_
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω hω
    rw [Real.norm_of_nonneg (cutNorm_nonneg _), cutNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨I₀, J₀⟩ _ ↦ ?_
    refine (abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
        (Finset.sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_))))
    simp only [of_apply, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    nlinarith [hω i, hω j, abs_nonneg (δ i ω), abs_nonneg (δ j ω)]
  have hdiag_int : Integrable (fun ω ↦ ∑ i : n, δ i ω * |A i i|) μ :=
    integrable_sum_local _ fun i _ ↦ (hδ_int i).mul_const _
  have hoff_int : Integrable (fun ω ↦ ‖∑ i : n, ∑ j : n, (δ i ω * δ j ω) • x i j‖) μ := by
    have inst_cnt : Countable (n × n → ℤˣ) := Finite.to_countable
    have hm : Measurable (fun ω ↦ ‖∑ i : n, ∑ j : n, (δ i ω * δ j ω) • x i j‖) :=
      continuous_norm.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦ ((hδ_meas i).mul (hδ_meas j)).smul_const (x i j))
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : n, ∑ j : n, ‖x i j‖) ?_
    filter_upwards [ae_all_iff.mpr hδ_bdd] with ω hω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    nlinarith [hω i, hω j, abs_nonneg (δ i ω), abs_nonneg (δ j ω)]
  have htot := integral_mono_ae hlhs_int (hdiag_int.add hoff_int) hpt_ae
  dsimp only [Pi.add_apply] at htot
  rw [integral_add hdiag_int hoff_int,
    integral_sum_local _ fun i _ ↦ (hδ_int i).mul_const _] at htot
  simp_rw [hnorm_x] at htot
  have hdiag_mean : ∑ i : n, ∫ ω, δ i ω * |A i i| ∂μ ≤ 2 * p * (diagonal A.diag).cutNorm := by
    have heq : ∑ i : n, ∫ ω, δ i ω * |A i i| ∂μ = p * ∑ i : n, |A.diag i| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, hδ_mean i]; rfl
    rw [heq]
    have := mul_le_mul_of_nonneg_left (sum_abs_diag_le_two_mul_cutNorm_diagonal A.diag) hp0
    linarith
  have hA₀_four := A₀.linfToL1Norm_le_four_mul_cutNorm
  have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
  have hp32_nn : 0 ≤ p ^ (3 / 2 : ℝ) := Real.rpow_nonneg hp0 _
  have hc1 : 0 ≤ A₀.cutNorm := A₀.cutNorm_nonneg
  have hc2 : 0 ≤ (diagonal A.diag).cutNorm := (diagonal A.diag).cutNorm_nonneg
  have hc3 : 0 ≤ A.colEuclideanSum + Aᵀ.colEuclideanSum :=
    add_nonneg A.colEuclideanSum_nonneg Aᵀ.colEuclideanSum_nonneg
  nlinarith

/-- **Rudelson–Vershynin Cut-Norm Decay of Random `Finset` Principal Submatrices.** For
`A : Matrix n n ℝ`, `p ∈ [0, 1]`, and a random subset `Q : Ω → Finset n` whose coordinate
indicators `fun ω ↦ if i ∈ Q ω then (1 : ℝ) else 0` are mutually independent with expectation `p`,
`∫ ω, (A.submatrix (fun i : Q ω ↦ (i : n)) (fun j : Q ω ↦ (j : n))).cutNorm ∂μ ≤
  160 * (p^2 * (A - diagonal A.diag).cutNorm + p * (diagonal A.diag).cutNorm +
    p^(3/2) * (A.colEuclideanSum + Aᵀ.colEuclideanSum))`. -/
theorem expected_submatrix_cutNorm_le (A : Matrix n n ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Q : Ω → Finset n}
    (hQ_ind : iIndepFun (fun i ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) μ)
    (hQ_meas : ∀ i, Measurable (fun ω ↦ if i ∈ Q ω then (1 : ℝ) else 0))
    (hQ_mean : ∀ i, ∫ ω, (if i ∈ Q ω then (1 : ℝ) else 0) ∂μ = p) :
    ∫ ω, (A.submatrix (fun i : Q ω ↦ (i : n)) (fun j : Q ω ↦ (j : n))).cutNorm ∂μ ≤
      160 * (p ^ 2 * (A - diagonal A.diag).cutNorm + p * (diagonal A.diag).cutNorm +
        p ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum)) := by
  let δ : n → Ω → ℝ := fun i ω ↦ if i ∈ Q ω then 1 else 0
  have hδ_01 (i : n) : ∀ᵐ ω ∂μ, δ i ω = 0 ∨ δ i ω = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp only [δ]; split_ifs <;> simp
  have heq (ω : Ω) :
      (A.submatrix (fun i : Q ω ↦ (i : n)) (fun j : Q ω ↦ (j : n))).cutNorm =
        (Matrix.of fun i j ↦ δ i ω * δ j ω * A i j).cutNorm := by
    rw [cutNorm_submatrix_eq_masked]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    dsimp only [δ, of_apply]
    by_cases hi : i ∈ Q ω <;> by_cases hj : j ∈ Q ω <;> simp [hi, hj]
  simp_rw [heq]
  exact expected_bernoulli_cutNorm_le A hp0 hp1 hQ_ind hQ_meas hδ_01 hQ_mean

/-- Non-vacuity witness on nontrivial `Matrix (Fin 2) (Fin 2) ℝ` verifying positive cut norm and
`expected_submatrix_cutNorm_le` at `p = 1`. -/
theorem exists_cutNorm_submatrix_decay_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : Measure (Fin 2 → Bool))
      (Q : (Fin 2 → Bool) → Finset (Fin 2)),
      Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsProbabilityMeasure μ ∧
      0 < A.cutNorm ∧
      iIndepFun (fun i ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) μ ∧
      (∀ i, ∫ ω, (if i ∈ Q ω then (1 : ℝ) else 0) ∂μ = (1 : ℝ)) ∧
      ∫ ω, (A.submatrix (fun i : Q ω ↦ (i : Fin 2)) (fun j : Q ω ↦ (j : Fin 2))).cutNorm ∂μ ≤
        160 * ((1 : ℝ) ^ 2 * (A - diagonal A.diag).cutNorm +
          (1 : ℝ) * (diagonal A.diag).cutNorm +
          (1 : ℝ) ^ (3 / 2 : ℝ) * (A.colEuclideanSum + Aᵀ.colEuclideanSum)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let μ : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ Measure.dirac true
  let Q : (Fin 2 → Bool) → Finset (Fin 2) := fun ω ↦ Finset.univ.filter fun i ↦ ω i = true
  have hcut : 0 < A.cutNorm := by
    have hge := A.abs_sum_submatrix_le_cutNorm Finset.univ Finset.univ
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, A i j = 2 := by
      simp [A, Fin.sum_univ_two]
      norm_num
    rw [hsum] at hge; norm_num at hge; linarith
  have hQ_ind : iIndepFun (fun i ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) μ := by
    have heq : (fun i (ω : Fin 2 → Bool) ↦ if i ∈ Q ω then (1 : ℝ) else 0) =
        fun i (ω : Fin 2 → Bool) ↦ (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) (ω i) := by
      ext i ω; simp [Q]
    rw [heq]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp _
      (fun _ ↦ Measurable.ite (measurableSet_singleton true) measurable_const measurable_const)
  have hQ_meas (i : Fin 2) : Measurable (fun ω ↦ if i ∈ Q ω then (1 : ℝ) else 0) := by
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  have hQ_mean (i : Fin 2) : ∫ ω, (if i ∈ Q ω then (1 : ℝ) else 0) ∂μ = (1 : ℝ) := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ Measure.dirac true) i
    have h1 := integral_map (μ := μ) (measurable_pi_apply i).aemeasurable
      (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
      (Measurable.ite (measurableSet_singleton true)
        measurable_const measurable_const).aestronglyMeasurable
    rw [show μ.map (Function.eval i) = Measure.dirac true from hmp.map_eq, integral_dirac] at h1
    simpa [Q] using h1.symm
  have hbd := expected_submatrix_cutNorm_le A zero_le_one le_rfl hQ_ind hQ_meas hQ_mean
  exact ⟨A, μ, Q, inferInstance, inferInstance, hcut, hQ_ind, hQ_mean, hbd⟩

end CutNormSampling

end Matrix

end
