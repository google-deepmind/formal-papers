module

public import PaperLib.Algebra.ClusterScattering.TropicalSeed
public import PaperLib.Algebra.ClusterScattering.ScatteringSignCoherence

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tropical $g$-Vectors, First and Second Dualities, and Sign-Rectified Pairing

Develops Fomin–Zelevinsky tropical $g$-vectors and $g$-matrices, $\hat{c}$-vectors, sign-rectified
$c^+$- and $\hat{c}^+$-vectors, Nakanishi–Zelevinsky tropical $c$-matrix duality for $-B_0^T$, and
the Fomin–Zelevinsky / Nakanishi–Zelevinsky first and second dualities on top of
`PaperLib.Algebra.ClusterScattering.TropicalSeed` and
`PaperLib.Algebra.ClusterScattering.ScatteringSignCoherence`:

1. **Negation and transpose equivariance of matrix mutation**:
   `ClusterAlgebra.squareMatrixMutation_neg`, `ClusterAlgebra.squareMatrixMutation_neg_transpose`,
   `ClusterAlgebra.matrixAtWord_neg`, `ClusterAlgebra.matrixAtWord_transpose`,
   `ClusterAlgebra.matrixAtWord_neg_transpose`, `Matrix.IsSkewSymmetrizer.transpose`, and
   `Matrix.IsSkewSymmetrizer.neg_transpose`.
2. **Tropical $g$-matrices, $g$-vectors, $\hat{c}$-vectors, and sign-rectified vectors**:
   `ClusterAlgebra.gMatrixStep`, `ClusterAlgebra.gMatrix`, `ClusterAlgebra.gVector`,
   `ClusterAlgebra.cHatVector`, `ClusterAlgebra.signRectifiedCVector`, and
   `ClusterAlgebra.signRectifiedCHatVector`, together with equivalence between positive-part,
   negative-part, and sign-coherent $g$-matrix updates.
3. **First duality and sign-coherent $g$-vector dynamics**: nonnegativity and pivot invariance of
   `ClusterAlgebra.signRectifiedCVector` and `ClusterAlgebra.signRectifiedCHatVector`,
   Fomin–Zelevinsky first duality `ClusterAlgebra.gMatrix_mul_matrixAtWord`, simplified
   sign-coherent $g$-vector recurrence
   `ClusterAlgebra.gVector_append_singleton_same_of_isSkewSymmetrizer`, and two-step involutivity
   `ClusterAlgebra.ySeedAtWord_append_pair_same` and `ClusterAlgebra.gMatrix_append_pair_same`.
4. **Weighted pairing, Nakanishi–Zelevinsky $c$-matrix duality, and second duality**:
   `ClusterAlgebra.weightedInnerProd` with symmetry, bilinearity, and skew-symmetry of
   `B_w.mulVec`, tropical $c$-matrix duality `ClusterAlgebra.diagonal_mul_cMatrix_neg_transpose`,
   integer-cleared second duality
   `ClusterAlgebra.transpose_gMatrix_mul_diagonal_mul_transpose_cMatrix` and
   `ClusterAlgebra.weightedInnerProd_gVector_cMatrix`, exact `GL_K(ℤ)` inverse duality
   `ClusterAlgebra.cMatrix_neg_transpose_mul_gMatrix` and
   `ClusterAlgebra.gMatrix_mul_cMatrix_neg_transpose`, and unimodularity
   `ClusterAlgebra.det_gMatrix`.
5. **Nontrivial positive and negative witnesses**: rank-two `(1, 4)` witness
   `ClusterAlgebra.b14ExchangeMatrix` verifying concrete $c$-, $g$-, and mixed-sign
   $\hat{c}^+$-vectors along `[0, 1, 0]` (refuting sign-coherence of $\hat{c}^+$), paired with
   polymorphic `[Nontrivial K]` positive and negative witnesses showing failure of first duality and
   $g$-matrix unimodularity without skew-symmetrizability.

## Main declarations

- `ClusterAlgebra.squareMatrixMutation_neg`, `ClusterAlgebra.squareMatrixMutation_neg_transpose`,
  `ClusterAlgebra.matrixAtWord_neg`, `ClusterAlgebra.matrixAtWord_transpose`,
  `ClusterAlgebra.matrixAtWord_neg_transpose`, `Matrix.IsSkewSymmetrizer.transpose`,
  `Matrix.IsSkewSymmetrizer.neg_transpose`
- `ClusterAlgebra.gMatrixStep`, `ClusterAlgebra.gMatrix`, `ClusterAlgebra.gVector`,
  `ClusterAlgebra.cHatVector`, `ClusterAlgebra.signRectifiedCVector`,
  `ClusterAlgebra.signRectifiedCHatVector`
- `ClusterAlgebra.signRectifiedCVector_nonneg`,
  `ClusterAlgebra.cVectorSign_cMatrix_append_singleton_same`,
  `ClusterAlgebra.signRectifiedCVector_append_singleton_same`,
  `ClusterAlgebra.signRectifiedCHatVector_append_singleton_same`,
  `ClusterAlgebra.gMatrix_mul_matrixAtWord`,
  `ClusterAlgebra.gVector_append_singleton_same_of_isSkewSymmetrizer`,
  `ClusterAlgebra.gMatrix_append_pair_same`
- `ClusterAlgebra.weightedInnerProd`, `ClusterAlgebra.mul_cMatrix_neg_transpose_apply`,
  `ClusterAlgebra.diagonal_mul_cMatrix_neg_transpose`,
  `ClusterAlgebra.weightedInnerProd_gVector_cMatrix`,
  `ClusterAlgebra.transpose_gMatrix_mul_diagonal_mul_transpose_cMatrix`,
  `ClusterAlgebra.cMatrix_mul_diagonal_mul_gMatrix`,
  `ClusterAlgebra.cMatrix_neg_transpose_mul_gMatrix`,
  `ClusterAlgebra.gMatrix_mul_cMatrix_neg_transpose`, `ClusterAlgebra.det_gMatrix`,
  `ClusterAlgebra.isUnit_det_gMatrix`
- `ClusterAlgebra.b14ExchangeMatrix`, `ClusterAlgebra.b14Symmetrizer`,
  `ClusterAlgebra.not_isSignCoherentVec_signRectifiedCHatVector_b14ExchangeMatrix`,
  `ClusterAlgebra.exists_skewSymmetrizable_not_isSignCoherentVec_signRectifiedCHatVector`,
  `ClusterAlgebra.exists_zero_diag_not_firstDuality_and_not_isUnit_det_gMatrix`

## References

* Feiyang Lin, Gregg Musiker, Tomoki Nakanishi, *Two Formulas for $F$-Polynomials*,
  arXiv:2112.11839 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Matrix.IsSkewSymmetrizer

section SkewSymmetrizerTranspose

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- If `d` skew-symmetrizes `B` on a finite index set `K`, then the complementary product weights
`fun i ↦ ∏ m ∈ Finset.univ.erase i, d m` skew-symmetrize `Bᵀ`. -/
protected theorem transpose {B : Matrix K K ℤ} {d : K → ℤ} (hB : B.IsSkewSymmetrizer d) :
    Bᵀ.IsSkewSymmetrizer (fun i ↦ ∏ m ∈ Finset.univ.erase i, d m) := by
  let d' : K → ℤ := fun i ↦ ∏ m ∈ Finset.univ.erase i, d m
  refine ⟨fun i ↦ Finset.prod_pos fun m _ ↦ hB.pos m, fun i j ↦ ?_⟩
  apply mul_left_cancel₀ (mul_pos (hB.pos i) (hB.pos j)).ne'
  have hi : d i * d' i = ∏ m : K, d m := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
  have hj : d j * d' j = ∏ m : K, d m := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)
  have hmul : d j * B j i = -(d i * B i j) := hB.mul_apply j i
  simp only [transpose_apply]
  linear_combination (d j * B j i) * hi + (∏ m : K, d m) * hmul + (d i * B i j) * hj

/-- If `d` skew-symmetrizes `B` on a finite index set `K`, then the complementary product weights
`fun i ↦ ∏ m ∈ Finset.univ.erase i, d m` skew-symmetrize `-Bᵀ`. -/
protected theorem neg_transpose {B : Matrix K K ℤ} {d : K → ℤ} (hB : B.IsSkewSymmetrizer d) :
    (-Bᵀ).IsSkewSymmetrizer (fun i ↦ ∏ m ∈ Finset.univ.erase i, d m) :=
  hB.transpose.neg

end SkewSymmetrizerTranspose

end Matrix.IsSkewSymmetrizer

namespace ClusterAlgebra

open TauCeti

/-! ### 1. Negation and Transpose Equivariance of Matrix Mutation -/

section MutationNegTranspose

variable {K : Type*} [DecidableEq K]

/-- Square matrix mutation commutes with negation. -/
theorem squareMatrixMutation_neg (B : Matrix K K ℤ) (k : K) :
    squareMatrixMutation (-B) k = -squareMatrixMutation B k := by
  rw [squareMatrixMutation_def, squareMatrixMutation_def, matrixMutation_neg]

/-- Square matrix mutation of `-Bᵀ` equals `-(squareMatrixMutation B k)ᵀ`. -/
theorem squareMatrixMutation_neg_transpose (B : Matrix K K ℤ) (k : K) :
    squareMatrixMutation (-Bᵀ) k = -(squareMatrixMutation B k)ᵀ := by
  rw [squareMatrixMutation_neg, ← squareMatrixMutation_transpose]

/-- Word-iterated matrix mutation commutes with negation. -/
theorem matrixAtWord_neg (B₀ : Matrix K K ℤ) (w : List K) :
    matrixAtWord (-B₀) w = -matrixAtWord B₀ w := by
  induction w generalizing B₀ with
  | nil => rfl
  | cons k w ih => rw [matrixAtWord_cons, matrixAtWord_cons, squareMatrixMutation_neg, ih]

/-- Word-iterated matrix mutation commutes with transposition. -/
theorem matrixAtWord_transpose (B₀ : Matrix K K ℤ) (w : List K) :
    matrixAtWord B₀ᵀ w = (matrixAtWord B₀ w)ᵀ := by
  induction w generalizing B₀ with
  | nil => rfl
  | cons k w ih =>
    rw [matrixAtWord_cons, matrixAtWord_cons, ← squareMatrixMutation_transpose, ih]

/-- Word-iterated matrix mutation of `-B₀ᵀ` equals `-(matrixAtWord B₀ w)ᵀ`. -/
theorem matrixAtWord_neg_transpose (B₀ : Matrix K K ℤ) (w : List K) :
    matrixAtWord (-B₀ᵀ) w = -(matrixAtWord B₀ w)ᵀ := by
  rw [matrixAtWord_neg, matrixAtWord_transpose]

end MutationNegTranspose

/-! ### 2. Tropical `g`-Matrices, `g`-Vectors, `ĉ`-Vectors, and Sign-Rectified Vectors -/

section GMatrixAndVectors

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Single-step Fomin–Zelevinsky `g`-matrix update in direction `k` (columns are `g`-vectors):
columns `j ≠ k` are fixed, while entry `(i, k)` becomes
`-G i k + ∑ m, (B m k)⁺ * G i m - ∑ m, (C k m)⁺ * B₀ i m`. -/
def gMatrixStep (B₀ G B C : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦
    if j = k then -G i k + (∑ m : K, (B m k)⁺ * G i m) - ∑ m : K, (C k m)⁺ * B₀ i m else G i j

theorem gMatrixStep_def (B₀ G B C : Matrix K K ℤ) (k : K) :
    gMatrixStep B₀ G B C k = Matrix.of fun i j ↦
      if j = k then -G i k + (∑ m : K, (B m k)⁺ * G i m) - ∑ m : K, (C k m)⁺ * B₀ i m
      else G i j := rfl

theorem gMatrixStep_apply (B₀ G B C : Matrix K K ℤ) (k i j : K) :
    gMatrixStep B₀ G B C k i j =
      if j = k then -G i k + (∑ m : K, (B m k)⁺ * G i m) - ∑ m : K, (C k m)⁺ * B₀ i m
      else G i j := rfl

@[simp, grind =]
theorem gMatrixStep_apply_same (B₀ G B C : Matrix K K ℤ) (k i : K) :
    gMatrixStep B₀ G B C k i k =
      -G i k + (∑ m : K, (B m k)⁺ * G i m) - ∑ m : K, (C k m)⁺ * B₀ i m := by
  simp [gMatrixStep_apply]

/-- Off the mutated column `k`, `ClusterAlgebra.gMatrixStep` leaves column `j` unchanged. -/
theorem gMatrixStep_apply_of_ne (B₀ G B C : Matrix K K ℤ) {k j : K} (hj : j ≠ k) (i : K) :
    gMatrixStep B₀ G B C k i j = G i j := by simp [gMatrixStep_apply, hj]

/-- Whenever `(G * B) i k = (B₀ * Cᵀ) i k`, the positive-part and negative-part Fomin–Zelevinsky
`g`-matrix step formulas at `(i, k)` coincide. -/
theorem gMatrixStep_apply_same_eq_negPart {B₀ G B C : Matrix K K ℤ} {k i : K}
    (hduality : (G * B) i k = (B₀ * Cᵀ) i k) :
    gMatrixStep B₀ G B C k i k =
      -G i k + (∑ m : K, (B m k)⁻ * G i m) - ∑ m : K, (C k m)⁻ * B₀ i m := by
  rw [gMatrixStep_apply_same]
  have hB : (∑ m : K, (B m k)⁺ * G i m) - ∑ m : K, (B m k)⁻ * G i m = (G * B) i k := by
    rw [← Finset.sum_sub_distrib, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    linear_combination G i m * posPart_sub_negPart (B m k)
  have hC : (∑ m : K, (C k m)⁺ * B₀ i m) - ∑ m : K, (C k m)⁻ * B₀ i m = (B₀ * Cᵀ) i k := by
    rw [← Finset.sum_sub_distrib, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [transpose_apply]
    linear_combination B₀ i m * posPart_sub_negPart (C k m)
  linear_combination hB - hC + hduality

/-- When `(G * B) i k = (B₀ * Cᵀ) i k` and pivot row `C k` is nonzero and sign-coherent,
`ClusterAlgebra.gMatrixStep` reduces to `-G i k + ∑ m, (-cVectorSign (C k) * B m k)⁺ * G i m`. -/
theorem gMatrixStep_apply_same_of_isSignCoherentVec {B₀ G B C : Matrix K K ℤ} {k i : K}
    (hduality : (G * B) i k = (B₀ * Cᵀ) i k) (hc0 : C k ≠ 0) (hc : IsSignCoherentVec (C k)) :
    gMatrixStep B₀ G B C k i k =
      -G i k + ∑ m : K, (-cVectorSign (C k) * B m k)⁺ * G i m := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc0
  rcases isSignCoherentVec_iff.mp hc with hpos | hneg
  · have hsign : cVectorSign (C k) = 1 :=
      cVectorSign_eq_one_iff.mpr ⟨m₀, lt_of_le_of_ne (hpos m₀) (Ne.symm hm₀)⟩
    have hC0 : ∑ m : K, (C k m)⁻ * B₀ i m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [negPart_eq_zero.mpr (hpos m), zero_mul]
    rw [gMatrixStep_apply_same_eq_negPart hduality, hC0, sub_zero, hsign]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_one_mul, posPart_neg]
  · have hsign : cVectorSign (C k) = -1 := cVectorSign_eq_neg_one_iff.mpr hneg
    have hC0 : ∑ m : K, (C k m)⁺ * B₀ i m = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [posPart_eq_zero.mpr (hneg m), zero_mul]
    rw [gMatrixStep_apply_same, hC0, sub_zero, hsign]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_neg, one_mul]

private theorem foldl_mutate_gMatrixStep_fst (B₀ : Matrix K K ℤ) (S : TropicalYSeed K)
    (G : Matrix K K ℤ) (w : List K) :
    (w.foldl (fun (p : TropicalYSeed K × Matrix K K ℤ) k ↦
      (p.1.mutate k, gMatrixStep B₀ p.2 p.1.exchange p.1.cMatrix k)) (S, G)).1 =
      w.foldl TropicalYSeed.mutate S := by
  induction w generalizing S G with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

/-- The tropical `g`-matrix at mutation word `w` starting from `1` alongside `initialYSeed B₀`,
whose `j`-th column is the `j`-th `g`-vector. -/
def gMatrix (B₀ : Matrix K K ℤ) (w : List K) : Matrix K K ℤ :=
  (w.foldl (fun (p : TropicalYSeed K × Matrix K K ℤ) k ↦
    (p.1.mutate k, gMatrixStep B₀ p.2 p.1.exchange p.1.cMatrix k)) (initialYSeed B₀, 1)).2

theorem gMatrix_def (B₀ : Matrix K K ℤ) (w : List K) :
    gMatrix B₀ w = (w.foldl (fun (p : TropicalYSeed K × Matrix K K ℤ) k ↦
      (p.1.mutate k, gMatrixStep B₀ p.2 p.1.exchange p.1.cMatrix k)) (initialYSeed B₀, 1)).2 := rfl

@[simp, grind =] theorem gMatrix_nil (B₀ : Matrix K K ℤ) : gMatrix B₀ [] = 1 := rfl

@[simp, grind =]
theorem gMatrix_append_singleton (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    gMatrix B₀ (w ++ [k]) =
      gMatrixStep B₀ (gMatrix B₀ w) (matrixAtWord B₀ w) (ySeedAtWord B₀ w).cMatrix k := by
  rw [gMatrix_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_mutate_gMatrixStep_fst, ← ySeedAtWord_def, ySeedAtWord_exchange, ← gMatrix_def]

/-- Single-letter `g`-matrix evaluation at `[k]`. -/
theorem gMatrix_singleton (B₀ : Matrix K K ℤ) (k : K) :
    gMatrix B₀ [k] = gMatrixStep B₀ 1 B₀ 1 k := by
  simpa using gMatrix_append_singleton B₀ [] k

/-- The `j`-th `g`-vector at mutation word `w`, i.e., column `j` of
`ClusterAlgebra.gMatrix B₀ w`. -/
def gVector (B₀ : Matrix K K ℤ) (w : List K) (j : K) : K → ℤ := fun i ↦ gMatrix B₀ w i j

theorem gVector_def (B₀ : Matrix K K ℤ) (w : List K) (j : K) :
    gVector B₀ w j = fun i ↦ gMatrix B₀ w i j := rfl

@[simp, grind =]
theorem gVector_apply (B₀ : Matrix K K ℤ) (w : List K) (j i : K) :
    gVector B₀ w j i = gMatrix B₀ w i j := rfl

@[simp, grind =]
theorem gVector_nil (B₀ : Matrix K K ℤ) (j : K) : gVector B₀ [] j = Pi.single j 1 := by
  ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- Mutating in direction `k` fixes `gVector B₀ w j` for `j ≠ k`. -/
theorem gVector_append_singleton_of_ne (B₀ : Matrix K K ℤ) (w : List K) {j k : K} (hj : j ≠ k) :
    gVector B₀ (w ++ [k]) j = gVector B₀ w j := by
  ext i
  rw [gVector_apply, gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hj, gVector_apply]

/-- Positive-part vector recurrence for `gVector B₀ (w ++ [k]) k` using `B₀.mulVec`. -/
theorem gVector_append_singleton_same (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    gVector B₀ (w ++ [k]) k =
      -gVector B₀ w k + (∑ m : K, (matrixAtWord B₀ w m k)⁺ • gVector B₀ w m) -
        B₀.mulVec (fun m ↦ ((ySeedAtWord B₀ w).cMatrix k m)⁺) := by
  ext i
  simp only [gVector_apply, gMatrix_append_singleton, gMatrixStep_apply_same, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- The `k`-th `ĉ`-vector at mutation word `w`, defined by
`B₀.mulVec ((ySeedAtWord B₀ w).cMatrix k)`. -/
def cHatVector (B₀ : Matrix K K ℤ) (w : List K) (k : K) : K → ℤ :=
  B₀.mulVec ((ySeedAtWord B₀ w).cMatrix k)

theorem cHatVector_def (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    cHatVector B₀ w k = B₀.mulVec ((ySeedAtWord B₀ w).cMatrix k) := rfl

@[simp, grind =]
theorem cHatVector_apply (B₀ : Matrix K K ℤ) (w : List K) (k i : K) :
    cHatVector B₀ w k i = ∑ m : K, B₀ i m * (ySeedAtWord B₀ w).cMatrix k m := rfl

@[simp, grind =]
theorem cHatVector_nil (B₀ : Matrix K K ℤ) (k : K) : cHatVector B₀ [] k = fun i ↦ B₀ i k := by
  ext i
  rw [cHatVector_apply, ySeedAtWord_nil, initialYSeed_cMatrix]
  rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

@[simp, grind =]
theorem cHatVector_append_singleton_same (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    cHatVector B₀ (w ++ [k]) k = -cHatVector B₀ w k := by
  rw [cHatVector_def, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
    cMatrixMutation_apply_same, mulVec_neg, ← cHatVector_def]

/-- The sign-rectified `k`-th `c`-vector `c_{k; w}^+ = ε_{k; w} • c_{k; w}` at word `w`, where
`ε_{k; w} = cVectorSign ((ySeedAtWord B₀ w).cMatrix k)`. -/
def signRectifiedCVector (B₀ : Matrix K K ℤ) (w : List K) (k : K) : K → ℤ :=
  cVectorSign ((ySeedAtWord B₀ w).cMatrix k) • (ySeedAtWord B₀ w).cMatrix k

theorem signRectifiedCVector_def (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    signRectifiedCVector B₀ w k =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) • (ySeedAtWord B₀ w).cMatrix k := rfl

@[simp, grind =]
theorem signRectifiedCVector_apply (B₀ : Matrix K K ℤ) (w : List K) (k i : K) :
    signRectifiedCVector B₀ w k i =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * (ySeedAtWord B₀ w).cMatrix k i := rfl

@[simp, grind =]
theorem signRectifiedCVector_nil (B₀ : Matrix K K ℤ) (k : K) :
    signRectifiedCVector B₀ [] k = Pi.single k 1 := by
  have hrow : (1 : Matrix K K ℤ) k = Pi.single k 1 := by
    ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  ext i
  rw [signRectifiedCVector_apply, ySeedAtWord_nil, initialYSeed_cMatrix, hrow,
    cVectorSign_single_one, one_mul]

/-- Every sign-rectified `c`-vector `signRectifiedCVector B₀ w k` is nonzero. -/
theorem signRectifiedCVector_ne_zero (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    signRectifiedCVector B₀ w k ≠ 0 := by
  intro h0
  apply ySeedAtWord_cMatrix_ne_zero B₀ w k
  ext i
  have hi := congr_fun h0 i
  rw [signRectifiedCVector_apply, Pi.zero_apply, mul_eq_zero] at hi
  rcases hi with hs0 | hc0
  · rcases cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w).cMatrix k) with hs | hs <;> omega
  · exact hc0

/-- The sign-rectified `k`-th `ĉ`-vector `ĉ_{k; w}^+ = ε_{k; w} • ĉ_{k; w}` at word `w`. -/
def signRectifiedCHatVector (B₀ : Matrix K K ℤ) (w : List K) (k : K) : K → ℤ :=
  cVectorSign ((ySeedAtWord B₀ w).cMatrix k) • cHatVector B₀ w k

theorem signRectifiedCHatVector_def (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    signRectifiedCHatVector B₀ w k =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) • cHatVector B₀ w k := rfl

@[simp, grind =]
theorem signRectifiedCHatVector_apply (B₀ : Matrix K K ℤ) (w : List K) (k i : K) :
    signRectifiedCHatVector B₀ w k i =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * cHatVector B₀ w k i := rfl

/-- `signRectifiedCHatVector B₀ w k` equals `B₀.mulVec (signRectifiedCVector B₀ w k)`. -/
theorem signRectifiedCHatVector_eq_mulVec_signRectifiedCVector
    (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    signRectifiedCHatVector B₀ w k = B₀.mulVec (signRectifiedCVector B₀ w k) := by
  rw [signRectifiedCHatVector_def, cHatVector_def, signRectifiedCVector_def, mulVec_smul]

@[simp, grind =]
theorem signRectifiedCHatVector_nil (B₀ : Matrix K K ℤ) (k : K) :
    signRectifiedCHatVector B₀ [] k = fun i ↦ B₀ i k := by
  rw [signRectifiedCHatVector_eq_mulVec_signRectifiedCVector, signRectifiedCVector_nil]
  ext i; simp [mulVec_single, one_smul]

end GMatrixAndVectors

/-! ### 3. First Duality and Sign-Coherent `g`-Vector Dynamics -/

section FirstDuality

variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem posPart_mutation_sub_identity (x y ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    -(-ε * x)⁺ * y + x⁺ * y⁺ - x⁻ * y⁻ = x * (ε * y)⁺ := by
  have hx := posPart_sub_negPart x
  have hy := posPart_sub_negPart y
  rcases hε with rfl | rfl
  · have h1 : (-1 * x)⁺ = x⁻ := by rw [neg_one_mul, posPart_neg]
    have h2 : (1 * y)⁺ = y⁺ := by rw [one_mul]
    rw [h1, h2]; linear_combination x⁻ * hy + hx * y⁺
  · have h1 : (-(-1 : ℤ) * x)⁺ = x⁺ := by rw [neg_neg, one_mul]
    have h2 : (-1 * y)⁺ = y⁻ := by rw [neg_one_mul, posPart_neg]
    rw [h1, h2]; linear_combination x⁺ * hy + hx * y⁻

/-- Under a skew-symmetrizer `d` of `B₀`, every coordinate of `signRectifiedCVector B₀ w k` is
nonnegative. -/
theorem signRectifiedCVector_nonneg {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k i : K) :
    0 ≤ signRectifiedCVector B₀ w k i := by
  have hc0 := ySeedAtWord_cMatrix_ne_zero B₀ w k
  have hc := isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hc0
  rw [signRectifiedCVector_apply]
  rcases isSignCoherentVec_iff.mp hc with hpos | hneg
  · rw [cVectorSign_eq_one_iff.mpr ⟨m₀, lt_of_le_of_ne (hpos m₀) (Ne.symm hm₀)⟩, one_mul]
    exact hpos i
  · rw [cVectorSign_eq_neg_one_iff.mpr hneg, neg_one_mul, neg_nonneg]
    exact hneg i

/-- When `cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1` for skew-symmetrizable `B₀`, the
coordinatewise positive part of `(ySeedAtWord B₀ w).cMatrix k` equals `signRectifiedCVector B₀ w k`
and its negative part vanishes. -/
theorem posPart_cMatrix_of_cVectorSign_eq_one {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) {w : List K} {k : K}
    (hs : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = 1) :
    (fun i ↦ ((ySeedAtWord B₀ w).cMatrix k i)⁺) = signRectifiedCVector B₀ w k ∧
      (fun i ↦ ((ySeedAtWord B₀ w).cMatrix k i)⁻) = 0 := by
  have hnonneg : ∀ i, 0 ≤ (ySeedAtWord B₀ w).cMatrix k i := fun i ↦ by
    have h := signRectifiedCVector_nonneg hB₀ w k i
    rwa [signRectifiedCVector_apply, hs, one_mul] at h
  refine ⟨?_, ?_⟩ <;> ext i
  · rw [posPart_eq_self.mpr (hnonneg i), signRectifiedCVector_apply, hs, one_mul]
  · exact negPart_eq_zero.mpr (hnonneg i)

/-- When `cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = -1`, the coordinatewise positive part of
`(ySeedAtWord B₀ w).cMatrix k` vanishes and its negative part equals
`signRectifiedCVector B₀ w k`. -/
theorem negPart_cMatrix_of_cVectorSign_eq_neg_one {B₀ : Matrix K K ℤ} {w : List K} {k : K}
    (hs : cVectorSign ((ySeedAtWord B₀ w).cMatrix k) = -1) :
    (fun i ↦ ((ySeedAtWord B₀ w).cMatrix k i)⁺) = 0 ∧
      (fun i ↦ ((ySeedAtWord B₀ w).cMatrix k i)⁻) = signRectifiedCVector B₀ w k := by
  have hnonpos : ∀ i, (ySeedAtWord B₀ w).cMatrix k i ≤ 0 := cVectorSign_eq_neg_one_iff.mp hs
  refine ⟨?_, ?_⟩ <;> ext i
  · exact posPart_eq_zero.mpr (hnonpos i)
  · rw [← posPart_neg, posPart_eq_self.mpr (neg_nonneg.mpr (hnonpos i)),
      signRectifiedCVector_apply, hs, neg_one_mul]

/-- For skew-symmetrizable `B₀`, mutating in direction `k` negates the tropical sign of row `k` of
`cMatrix`. -/
theorem cVectorSign_cMatrix_append_singleton_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) =
      -cVectorSign ((ySeedAtWord B₀ w).cMatrix k) := by
  rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  exact cVectorSign_neg_of_isSignCoherentVec (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

/-- For skew-symmetrizable `B₀`, mutating `ySeedAtWord B₀ w` twice consecutively in direction `k`
recovers `ySeedAtWord B₀ w`. -/
theorem ySeedAtWord_append_pair_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    ySeedAtWord B₀ (w ++ [k, k]) = ySeedAtWord B₀ w := by
  have hpair : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  rw [hpair, ySeedAtWord_append_singleton, ySeedAtWord_append_singleton]
  exact mutate_mutate_of_isSignCoherentVec (ySeedAtWord B₀ w)
    (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

/-- For skew-symmetrizable `B₀`, `signRectifiedCVector` in direction `k` is invariant under
mutating in direction `k`. -/
theorem signRectifiedCVector_append_singleton_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    signRectifiedCVector B₀ (w ++ [k]) k = signRectifiedCVector B₀ w k := by
  ext i
  rw [signRectifiedCVector_apply, cVectorSign_cMatrix_append_singleton_same hB₀ w k,
    ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same,
    Pi.neg_apply, neg_mul_neg, signRectifiedCVector_apply]

/-- For skew-symmetrizable `B₀`, `signRectifiedCHatVector` in direction `k` is invariant under
mutating in direction `k`. -/
theorem signRectifiedCHatVector_append_singleton_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    signRectifiedCHatVector B₀ (w ++ [k]) k = signRectifiedCHatVector B₀ w k := by
  rw [signRectifiedCHatVector_eq_mulVec_signRectifiedCVector,
    signRectifiedCVector_append_singleton_same hB₀,
    ← signRectifiedCHatVector_eq_mulVec_signRectifiedCVector]

/-- **First Duality** (Fomin–Zelevinsky IV, Eq. (6.14)): for any skew-symmetrizable initial matrix
`B₀` and any word `w`, `gMatrix B₀ w * matrixAtWord B₀ w = B₀ * ((ySeedAtWord B₀ w).cMatrix)ᵀ`. -/
theorem gMatrix_mul_matrixAtWord {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    gMatrix B₀ w * matrixAtWord B₀ w = B₀ * ((ySeedAtWord B₀ w).cMatrix)ᵀ := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    let G := gMatrix B₀ u
    let B := matrixAtWord B₀ u
    let C := (ySeedAtWord B₀ u).cMatrix
    let ε := cVectorSign (C k)
    have hBu : B.IsSkewSymmetrizer d := hB₀.matrixAtWord u
    have hdiag : B k k = 0 := hBu.apply_self k
    have hc0 : C k ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ u k
    have hc : IsSignCoherentVec (C k) := isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ u k
    have hG_col : ∀ i : K, gMatrixStep B₀ G B C k i k =
        -G i k + ∑ r : K, (-ε * B r k)⁺ * G i r := fun i ↦
      gMatrixStep_apply_same_of_isSignCoherentVec (congr_fun (congr_fun ih i) k) hc0 hc
    ext i j
    rw [gMatrix_append_singleton, matrixAtWord_append, matrixAtWord_singleton,
      ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]
    change (gMatrixStep B₀ G B C k * squareMatrixMutation B k) i j =
      (B₀ * (cMatrixMutation C B k)ᵀ) i j
    by_cases hjk : j = k
    · subst j
      have hLHS : (gMatrixStep B₀ G B C k * squareMatrixMutation B k) i k = -(G * B) i k := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [squareMatrixMutation_apply_col]
        by_cases hrk : r = k
        · subst r; rw [hdiag, neg_zero, mul_zero, mul_zero, neg_zero]
        · rw [gMatrixStep_apply_of_ne _ _ _ _ hrk, mul_neg]
      have hRHS : (B₀ * (cMatrixMutation C B k)ᵀ) i k = -(B₀ * Cᵀ) i k := by
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [transpose_apply, cMatrixMutation_apply_same, Pi.neg_apply, mul_neg]
      rw [hLHS, hRHS, ih]
    · rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        hG_col i, squareMatrixMutation_apply_row]
      have hrest : ∑ r ∈ Finset.univ.erase k,
          gMatrixStep B₀ G B C k i r * squareMatrixMutation B k r j =
            ∑ r ∈ Finset.univ.erase k,
              G i r * (B r j + (B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r ≠ k := Finset.ne_of_mem_erase hr
        rw [gMatrixStep_apply_of_ne _ _ _ _ hrk, squareMatrixMutation_apply_of_ne hrk hjk]
      have hsplit : ∑ r ∈ Finset.univ.erase k,
          G i r * (B r j + (B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻) =
            (∑ r ∈ Finset.univ.erase k, G i r * B r j) +
              ∑ r : K, G i r * ((B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻) := by
        rw [← Finset.add_sum_erase _
          (fun r ↦ G i r * ((B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻)) (Finset.mem_univ k),
          hdiag]
        simp only [posPart_zero, negPart_zero, zero_mul, sub_self, mul_zero, zero_add,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hGB_ij : G i k * B k j + ∑ r ∈ Finset.univ.erase k, G i r * B r j = (G * B) i j := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hcomb : (-G i k + ∑ r : K, (-ε * B r k)⁺ * G i r) * (-B k j) +
          ((∑ r ∈ Finset.univ.erase k, G i r * B r j) +
            ∑ r : K, G i r * ((B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻)) =
          (G * B) i j + (G * B) i k * (ε * B k j)⁺ := by
        have hsum : (∑ r : K, (-ε * B r k)⁺ * G i r) * (-B k j) +
            ∑ r : K, G i r * ((B r k)⁺ * (B k j)⁺ - (B r k)⁻ * (B k j)⁻) =
              (G * B) i k * (ε * B k j)⁺ := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hid := posPart_mutation_sub_identity (B r k) (B k j) ε
            (cVectorSign_eq_one_or_neg_one (C k))
          linear_combination G i r * hid
        linear_combination hsum + hGB_ij
      have hRHS : (B₀ * (cMatrixMutation C B k)ᵀ) i j =
          (B₀ * Cᵀ) i j + (B₀ * Cᵀ) i k * (ε * B k j)⁺ := by
        rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [transpose_apply, cMatrixMutation_apply_of_ne hjk]
        change B₀ i m * (C j m + (ε * B k j)⁺ * C k m) =
          B₀ i m * C j m + B₀ i m * C k m * (ε * B k j)⁺
        ring
      rw [hrest, hsplit, hcomb, hRHS, ih]

/-- **First Duality** stated in terms of `(ySeedAtWord B₀ w).exchange`. -/
theorem gMatrix_mul_exchange {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    gMatrix B₀ w * (ySeedAtWord B₀ w).exchange = B₀ * ((ySeedAtWord B₀ w).cMatrix)ᵀ := by
  rw [ySeedAtWord_exchange, gMatrix_mul_matrixAtWord hB₀]

/-- By first duality, `cHatVector B₀ w k` equals column `k` of
`gMatrix B₀ w * matrixAtWord B₀ w`. -/
theorem cHatVector_eq_gMatrix_mul_matrixAtWord {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k i : K) :
    cHatVector B₀ w k i = (gMatrix B₀ w * matrixAtWord B₀ w) i k := by
  rw [gMatrix_mul_matrixAtWord hB₀, Matrix.mul_apply, cHatVector_apply]; rfl

/-- Negative-part recurrence for `gVector B₀ (w ++ [k]) k` when `B₀` is skew-symmetrizable. -/
theorem gVector_append_singleton_same_negPart {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    gVector B₀ (w ++ [k]) k =
      -gVector B₀ w k + (∑ m : K, (matrixAtWord B₀ w m k)⁻ • gVector B₀ w m) -
        B₀.mulVec (fun m ↦ ((ySeedAtWord B₀ w).cMatrix k m)⁻) := by
  ext i
  rw [gVector_apply, gMatrix_append_singleton,
    gMatrixStep_apply_same_eq_negPart
      (congr_fun (congr_fun (gMatrix_mul_matrixAtWord hB₀ w) i) k)]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, gVector_apply, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Sign-coherent simplified recurrence for `gMatrix B₀ (w ++ [k]) i k` when `B₀` is
skew-symmetrizable. -/
theorem gMatrix_append_singleton_apply_same_of_isSkewSymmetrizer {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k i : K) :
    gMatrix B₀ (w ++ [k]) i k =
      -gMatrix B₀ w i k +
        ∑ m : K, (-cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w m k)⁺ *
          gMatrix B₀ w i m := by
  rw [gMatrix_append_singleton]
  exact gMatrixStep_apply_same_of_isSignCoherentVec
    (congr_fun (congr_fun (gMatrix_mul_matrixAtWord hB₀ w) i) k)
    (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

/-- Sign-coherent simplified vector recurrence for `gVector B₀ (w ++ [k]) k` when `B₀` is
skew-symmetrizable. -/
theorem gVector_append_singleton_same_of_isSkewSymmetrizer {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    gVector B₀ (w ++ [k]) k =
      -gVector B₀ w k +
        ∑ m : K, (-cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w m k)⁺ •
          gVector B₀ w m := by
  ext i
  rw [gVector_apply, gMatrix_append_singleton_apply_same_of_isSkewSymmetrizer hB₀]
  simp [Finset.sum_apply]

/-- For skew-symmetrizable `B₀`, mutating `gMatrix B₀ w` twice consecutively in direction `k`
recovers `gMatrix B₀ w`. -/
theorem gMatrix_append_pair_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    gMatrix B₀ (w ++ [k, k]) = gMatrix B₀ w := by
  have hpair : w ++ [k, k] = (w ++ [k]) ++ [k] := by simp
  ext i j
  rw [hpair]
  by_cases hjk : j = k
  · subst j
    rw [gMatrix_append_singleton_apply_same_of_isSkewSymmetrizer hB₀ (w ++ [k]) k i,
      gMatrix_append_singleton_apply_same_of_isSkewSymmetrizer hB₀ w k i,
      cVectorSign_cMatrix_append_singleton_same hB₀ w k, matrixAtWord_append,
      matrixAtWord_singleton]
    have hdiag : matrixAtWord B₀ w k k = 0 := (hB₀.matrixAtWord w).apply_self k
    have hsum : ∑ m : K,
        (-(-cVectorSign ((ySeedAtWord B₀ w).cMatrix k)) *
            squareMatrixMutation (matrixAtWord B₀ w) k m k)⁺ *
          gMatrix B₀ (w ++ [k]) i m =
        ∑ m : K, (-cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w m k)⁺ *
          gMatrix B₀ w i m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [squareMatrixMutation_apply_col, neg_neg, mul_neg, ← neg_mul]
      by_cases hmk : m = k
      · subst m; rw [hdiag, mul_zero, posPart_zero, zero_mul, zero_mul]
      · rw [gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hmk]
    rw [hsum]; ring
  · rw [gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hjk,
      gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hjk]

/-- For skew-symmetrizable `B₀`, mutating `gVector B₀ w j` twice consecutively in direction `k`
recovers `gVector B₀ w j`. -/
theorem gVector_append_pair_same {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k j : K) :
    gVector B₀ (w ++ [k, k]) j = gVector B₀ w j := by
  ext i; rw [gVector_apply, gMatrix_append_pair_same hB₀, gVector_apply]

end FirstDuality

/-! ### 4. Weighted Pairing, Nakanishi–Zelevinsky `c`-Matrix Duality, and Second Duality -/

section WeightedInnerProd

variable {K : Type*} [Fintype K]

/-- Integer-scaled symmetric bilinear pairing `⟨u, v⟩_d = ∑ i, u i * d i * v i` on `K → ℤ`
associated to a weight tuple `d : K → ℤ`. -/
def weightedInnerProd (d u v : K → ℤ) : ℤ := ∑ i : K, u i * d i * v i

theorem weightedInnerProd_def (d u v : K → ℤ) :
    weightedInnerProd d u v = ∑ i : K, u i * d i * v i := rfl

/-- `ClusterAlgebra.weightedInnerProd` is symmetric in `u` and `v`. -/
theorem weightedInnerProd_comm (d u v : K → ℤ) :
    weightedInnerProd d u v = weightedInnerProd d v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem weightedInnerProd_zero_left (d v : K → ℤ) :
    weightedInnerProd d 0 v = 0 := by simp [weightedInnerProd_def]

@[simp, grind =] theorem weightedInnerProd_zero_right (d u : K → ℤ) :
    weightedInnerProd d u 0 = 0 := by simp [weightedInnerProd_def]

@[simp, grind =] theorem weightedInnerProd_neg_left (d u v : K → ℤ) :
    weightedInnerProd d (-u) v = -weightedInnerProd d u v := by
  simp [weightedInnerProd_def, ← Finset.sum_neg_distrib]

@[simp, grind =] theorem weightedInnerProd_neg_right (d u v : K → ℤ) :
    weightedInnerProd d u (-v) = -weightedInnerProd d u v := by
  simp [weightedInnerProd_def, ← Finset.sum_neg_distrib]

theorem weightedInnerProd_add_left (d u₁ u₂ v : K → ℤ) :
    weightedInnerProd d (u₁ + u₂) v = weightedInnerProd d u₁ v + weightedInnerProd d u₂ v := by
  rw [weightedInnerProd_def, weightedInnerProd_def, weightedInnerProd_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

theorem weightedInnerProd_add_right (d u v₁ v₂ : K → ℤ) :
    weightedInnerProd d u (v₁ + v₂) = weightedInnerProd d u v₁ + weightedInnerProd d u v₂ := by
  rw [weightedInnerProd_comm, weightedInnerProd_add_left, weightedInnerProd_comm d v₁,
    weightedInnerProd_comm d v₂]

theorem weightedInnerProd_sub_left (d u₁ u₂ v : K → ℤ) :
    weightedInnerProd d (u₁ - u₂) v = weightedInnerProd d u₁ v - weightedInnerProd d u₂ v := by
  rw [sub_eq_add_neg, weightedInnerProd_add_left, weightedInnerProd_neg_left, ← sub_eq_add_neg]

theorem weightedInnerProd_sub_right (d u v₁ v₂ : K → ℤ) :
    weightedInnerProd d u (v₁ - v₂) = weightedInnerProd d u v₁ - weightedInnerProd d u v₂ := by
  rw [sub_eq_add_neg, weightedInnerProd_add_right, weightedInnerProd_neg_right, ← sub_eq_add_neg]

theorem weightedInnerProd_smul_left (d : K → ℤ) (a : ℤ) (u v : K → ℤ) :
    weightedInnerProd d (a • u) v = a * weightedInnerProd d u v := by
  rw [weightedInnerProd_def, weightedInnerProd_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem weightedInnerProd_smul_right (d : K → ℤ) (a : ℤ) (u v : K → ℤ) :
    weightedInnerProd d u (a • v) = a * weightedInnerProd d u v := by
  rw [weightedInnerProd_comm, weightedInnerProd_smul_left, weightedInnerProd_comm]

theorem weightedInnerProd_sum_left {ι : Type*} (s : Finset ι) (d : K → ℤ) (f : ι → K → ℤ)
    (v : K → ℤ) :
    weightedInnerProd d (∑ x ∈ s, f x) v = ∑ x ∈ s, weightedInnerProd d (f x) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weightedInnerProd_add_left, ih, Finset.sum_insert ha]

theorem weightedInnerProd_sum_right {ι : Type*} (s : Finset ι) (d u : K → ℤ) (f : ι → K → ℤ) :
    weightedInnerProd d u (∑ x ∈ s, f x) = ∑ x ∈ s, weightedInnerProd d u (f x) := by
  rw [weightedInnerProd_comm, weightedInnerProd_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ weightedInnerProd_comm d _ u

/-- If `d` skew-symmetrizes `B`, then `B.mulVec` is skew-adjoint with respect to
`ClusterAlgebra.weightedInnerProd d`. -/
theorem weightedInnerProd_mulVec_right {B : Matrix K K ℤ} {d : K → ℤ}
    (hB : B.IsSkewSymmetrizer d) (u v : K → ℤ) :
    weightedInnerProd d u (B.mulVec v) = -weightedInnerProd d (B.mulVec u) v := by
  simp only [weightedInnerProd_def, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  have hswap : ∑ i : K, ∑ j : K, u i * d i * (B i j * v j) =
      ∑ j : K, ∑ i : K, -(B j i * u i * d j * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination u i * v j * hB.mul_apply i j
  rw [hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]

end WeightedInnerProd

section SecondDuality

private theorem cVectorSign_eq_of_pos_mul {K : Type*} [Fintype K] {d : K → ℤ}
    (hd : ∀ m, 0 < d m) {c₁ c₂ : K → ℤ} (dk : ℤ) (hdk : 0 < dk)
    (hmul : ∀ m, dk * c₁ m = c₂ m * d m) :
    cVectorSign c₁ = cVectorSign c₂ := by
  have heq : (∃ m : K, 0 < c₁ m) ↔ ∃ m : K, 0 < c₂ m :=
    exists_congr fun m ↦ by
      rw [← mul_pos_iff_of_pos_left hdk, hmul m, mul_comm, mul_pos_iff_of_pos_left (hd m)]
  by_cases h : ∃ m : K, 0 < c₂ m
  · rw [cVectorSign_eq_one_iff.mpr (heq.mpr h), cVectorSign_eq_one_iff.mpr h]
  · have h' : ¬ ∃ m : K, 0 < c₁ m := mt heq.mp h
    rw [cVectorSign_eq_neg_one_iff.mpr fun m ↦ not_lt.mp fun hm ↦ h' ⟨m, hm⟩,
      cVectorSign_eq_neg_one_iff.mpr fun m ↦ not_lt.mp fun hm ↦ h ⟨m, hm⟩]

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- For skew-symmetrizable `B₀`, `(matrixAtWord B₀ w).mulVec` is skew-adjoint with respect to
`ClusterAlgebra.weightedInnerProd d`. -/
theorem weightedInnerProd_matrixAtWord_mulVec {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (u v : K → ℤ) :
    weightedInnerProd d u ((matrixAtWord B₀ w).mulVec v) =
      -weightedInnerProd d ((matrixAtWord B₀ w).mulVec u) v :=
  weightedInnerProd_mulVec_right (hB₀.matrixAtWord w) u v

/-- Skew-adjointness of `(ySeedAtWord B₀ w).exchange.mulVec` under `weightedInnerProd d`. -/
theorem weightedInnerProd_exchange_mulVec {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (u v : K → ℤ) :
    weightedInnerProd d u ((ySeedAtWord B₀ w).exchange.mulVec v) =
      -weightedInnerProd d ((ySeedAtWord B₀ w).exchange.mulVec u) v := by
  rw [ySeedAtWord_exchange]
  exact weightedInnerProd_matrixAtWord_mulVec hB₀ w u v

/-- Skew-symmetry transfers `B₀` between `signRectifiedCVector`/`cHatVector` and
`signRectifiedCHatVector`/`cMatrix` inside `ClusterAlgebra.weightedInnerProd d`. -/
theorem weightedInnerProd_signRectifiedCVector_cHatVector {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w₁ w₂ : List K) (k₁ k₂ : K) :
    weightedInnerProd d (signRectifiedCVector B₀ w₁ k₁) (cHatVector B₀ w₂ k₂) =
      -weightedInnerProd d (signRectifiedCHatVector B₀ w₁ k₁)
        ((ySeedAtWord B₀ w₂).cMatrix k₂) := by
  rw [cHatVector_def, weightedInnerProd_mulVec_right hB₀,
    ← signRectifiedCHatVector_eq_mulVec_signRectifiedCVector]

/-- Entrywise **Nakanishi–Zelevinsky tropical `c`-matrix duality**: under
`hB₀ : B₀.IsSkewSymmetrizer d`,
`d i * (ySeedAtWord (-B₀ᵀ) w).cMatrix i j = (ySeedAtWord B₀ w).cMatrix i j * d j`. -/
theorem mul_cMatrix_neg_transpose_apply {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (i j : K) :
    d i * (ySeedAtWord (-B₀ᵀ) w).cMatrix i j = (ySeedAtWord B₀ w).cMatrix i j * d j := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [ySeedAtWord_nil, initialYSeed_cMatrix, Matrix.one_apply]
    by_cases hij : i = j
    · subst i; ring
    · simp [hij]
  | append_singleton u k ih =>
    have hsign := cVectorSign_eq_of_pos_mul hB₀.pos (d k) (hB₀.pos k) (ih k)
    rw [ySeedAtWord_append_singleton, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
      TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange, ySeedAtWord_exchange,
      matrixAtWord_neg_transpose]
    by_cases hik : i = k
    · subst i
      simp only [cMatrixMutation_apply_same, Pi.neg_apply]
      linear_combination -ih k j
    · rw [cMatrixMutation_apply_of_ne hik, cMatrixMutation_apply_of_ne hik, hsign]
      let ε := cVectorSign ((ySeedAtWord B₀ u).cMatrix k)
      have hBu : (matrixAtWord B₀ u).IsSkewSymmetrizer d := hB₀.matrixAtWord u
      have hskew : d i * (ε * (-(matrixAtWord B₀ u)ᵀ) k i) =
          d k * (ε * matrixAtWord B₀ u k i) := by
        rw [Matrix.neg_apply, Matrix.transpose_apply]
        linear_combination -ε * hBu.mul_apply i k
      have hpos : d i * (ε * (-(matrixAtWord B₀ u)ᵀ) k i)⁺ =
          (ε * matrixAtWord B₀ u k i)⁺ * d k := by
        rw [mul_comm _ (d k), posPart_def, posPart_def, mul_max_of_nonneg _ _ (hB₀.pos i).le,
          mul_max_of_nonneg _ _ (hB₀.pos k).le, hskew, mul_zero, mul_zero]
      calc
        d i * ((ySeedAtWord (-B₀ᵀ) u).cMatrix i j +
            (ε * (-(matrixAtWord B₀ u)ᵀ) k i)⁺ * (ySeedAtWord (-B₀ᵀ) u).cMatrix k j)
          = d i * (ySeedAtWord (-B₀ᵀ) u).cMatrix i j +
              (ε * matrixAtWord B₀ u k i)⁺ * (d k * (ySeedAtWord (-B₀ᵀ) u).cMatrix k j) := by
            linear_combination (ySeedAtWord (-B₀ᵀ) u).cMatrix k j * hpos
        _ = ((ySeedAtWord B₀ u).cMatrix i j +
              (ε * matrixAtWord B₀ u k i)⁺ * (ySeedAtWord B₀ u).cMatrix k j) * d j := by
            rw [ih i j, ih k j]; ring

/-- For skew-symmetrizable `B₀`, row `k` of `(ySeedAtWord (-B₀ᵀ) w).cMatrix` and row `k` of
`(ySeedAtWord B₀ w).cMatrix` have the same tropical sign. -/
theorem cVectorSign_cMatrix_neg_transpose {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (k : K) :
    cVectorSign ((ySeedAtWord (-B₀ᵀ) w).cMatrix k) =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) :=
  cVectorSign_eq_of_pos_mul hB₀.pos (d k) (hB₀.pos k) (mul_cMatrix_neg_transpose_apply hB₀ w k)

/-- Matrix form of **Nakanishi–Zelevinsky tropical `c`-matrix duality**:
`diagonal d * (ySeedAtWord (-B₀ᵀ) w).cMatrix = (ySeedAtWord B₀ w).cMatrix * diagonal d`. -/
theorem diagonal_mul_cMatrix_neg_transpose {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    Matrix.diagonal d * (ySeedAtWord (-B₀ᵀ) w).cMatrix =
      (ySeedAtWord B₀ w).cMatrix * Matrix.diagonal d := by
  ext i j; rw [diagonal_mul, mul_diagonal]; exact mul_cMatrix_neg_transpose_apply hB₀ w i j

/-- Pairing any vector `u : K → ℤ` with row `j` of `(ySeedAtWord B₀ w).cMatrix` under
`weightedInnerProd d` equals `d j` times the ordinary dot product with row `j` of
`(ySeedAtWord (-B₀ᵀ) w).cMatrix`. -/
theorem weightedInnerProd_cMatrix_eq_mul_dotProduct_neg_transpose {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (u : K → ℤ) (j : K) :
    weightedInnerProd d u ((ySeedAtWord B₀ w).cMatrix j) =
      d j * (u ⬝ᵥ (ySeedAtWord (-B₀ᵀ) w).cMatrix j) := by
  rw [weightedInnerProd_def, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  linear_combination -u m * mul_cMatrix_neg_transpose_apply hB₀ w j m

/-- **Second Duality** in vector pairing form: for any skew-symmetrizable `B₀`,
`weightedInnerProd d (gVector B₀ w i) ((ySeedAtWord B₀ w).cMatrix j) = if i = j then d j else 0`. -/
theorem weightedInnerProd_gVector_cMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (i j : K) :
    weightedInnerProd d (gVector B₀ w i) ((ySeedAtWord B₀ w).cMatrix j) =
      if i = j then d j else 0 := by
  induction w using List.reverseRecOn generalizing i j with
  | nil =>
    rw [gVector_nil, ySeedAtWord_nil, initialYSeed_cMatrix, weightedInnerProd_def]
    rw [Finset.sum_eq_single i (fun m _ hmi ↦ by simp [hmi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    by_cases hij : i = j
    · subst i; simp
    · simp [hij, eq_comm]
  | append_singleton u k ih =>
    let B := matrixAtWord B₀ u
    let C := (ySeedAtWord B₀ u).cMatrix
    let ε := cVectorSign (C k)
    have hBu : B.IsSkewSymmetrizer d := hB₀.matrixAtWord u
    have hdiag : B k k = 0 := hBu.apply_self k
    have hc_ne : ∀ r : K, r ≠ k → (ySeedAtWord B₀ (u ++ [k])).cMatrix r =
        C r + (ε * B k r)⁺ • C k := by
      intro r hr; ext m
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
        cMatrixMutation_apply_of_ne hr]; rfl
    have hc_eq : (ySeedAtWord B₀ (u ++ [k])).cMatrix k = -C k := by
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
        cMatrixMutation_apply_same]
    have hsum_k : ∑ m : K, weightedInnerProd d ((-ε * B m k)⁺ • gVector B₀ u m) (C k) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [weightedInnerProd_smul_left, ih m k]
      by_cases hmk : m = k
      · subst m; simp [hdiag]
      · simp [hmk]
    by_cases hik : i = k
    · subst i
      rw [gVector_append_singleton_same_of_isSkewSymmetrizer hB₀ u k]
      by_cases hjk : j = k
      · subst j
        rw [hc_eq, weightedInnerProd_neg_right, weightedInnerProd_add_left,
          weightedInnerProd_neg_left, weightedInnerProd_sum_left, ih k k, hsum_k]
        simp
      · rw [hc_ne j hjk]
        simp only [Ne.symm hjk, ↓reduceIte]
        rw [weightedInnerProd_add_right, weightedInnerProd_smul_right,
          weightedInnerProd_add_left, weightedInnerProd_add_left,
          weightedInnerProd_neg_left, weightedInnerProd_neg_left,
          weightedInnerProd_sum_left, weightedInnerProd_sum_left,
          ih k j, ih k k, hsum_k]
        simp only [Ne.symm hjk, ↓reduceIte, neg_zero, zero_add, add_zero]
        have hsum_j : ∑ m : K,
            weightedInnerProd d ((-ε * B m k)⁺ • gVector B₀ u m) (C j) =
              (-ε * B j k)⁺ * d j := by
          rw [Finset.sum_eq_single j
            (fun m _ hmj ↦ by rw [weightedInnerProd_smul_left, ih m j]; simp [hmj])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]
          rw [weightedInnerProd_smul_left, ih j j]; simp
        have hskew : d j * (-ε * B j k) = d k * (ε * B k j) := by
          linear_combination -ε * hBu.mul_apply j k
        have hpos : (-ε * B j k)⁺ * d j = (ε * B k j)⁺ * d k := by
          rw [mul_comm _ (d j), mul_comm _ (d k), posPart_def, posPart_def,
            mul_max_of_nonneg _ _ (hB₀.pos j).le, mul_max_of_nonneg _ _ (hB₀.pos k).le,
            hskew, mul_zero, mul_zero]
        rw [hsum_j, hpos]; ring
    · rw [gVector_append_singleton_of_ne B₀ u hik]
      by_cases hjk : j = k
      · subst j; rw [hc_eq, weightedInnerProd_neg_right, ih i k]; simp [hik]
      · rw [hc_ne j hjk, weightedInnerProd_add_right, weightedInnerProd_smul_right,
          ih i j, ih i k]; simp [hik]

/-- **Second Duality** in matrix form (Nakanishi–Zelevinsky, integer-cleared):
`(gMatrix B₀ w)ᵀ * Matrix.diagonal d * ((ySeedAtWord B₀ w).cMatrix)ᵀ = Matrix.diagonal d`. -/
theorem transpose_gMatrix_mul_diagonal_mul_transpose_cMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    (gMatrix B₀ w)ᵀ * Matrix.diagonal d * ((ySeedAtWord B₀ w).cMatrix)ᵀ =
      Matrix.diagonal d := by
  ext i j
  have hlhs : ((gMatrix B₀ w)ᵀ * Matrix.diagonal d * ((ySeedAtWord B₀ w).cMatrix)ᵀ) i j =
      weightedInnerProd d (gVector B₀ w i) ((ySeedAtWord B₀ w).cMatrix j) := by
    rw [Matrix.mul_apply, weightedInnerProd_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_diagonal, transpose_apply, transpose_apply, gVector_apply]
  rw [hlhs, weightedInnerProd_gVector_cMatrix hB₀ w i j, diagonal_apply]
  by_cases hij : i = j
  · subst i; simp
  · simp [hij]

/-- Transposed matrix form of **Second Duality**:
`(ySeedAtWord B₀ w).cMatrix * Matrix.diagonal d * gMatrix B₀ w = Matrix.diagonal d`. -/
theorem cMatrix_mul_diagonal_mul_gMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    (ySeedAtWord B₀ w).cMatrix * Matrix.diagonal d * gMatrix B₀ w = Matrix.diagonal d := by
  have h := congr_arg Matrix.transpose
    (transpose_gMatrix_mul_diagonal_mul_transpose_cMatrix hB₀ w)
  simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using h

/-- For skew-symmetrizable `B₀`, `(ySeedAtWord (-B₀ᵀ) w).cMatrix` is a left inverse of
`gMatrix B₀ w` over `ℤ`. -/
theorem cMatrix_neg_transpose_mul_gMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    (ySeedAtWord (-B₀ᵀ) w).cMatrix * gMatrix B₀ w = 1 := by
  have hD : Matrix.diagonal d * ((ySeedAtWord (-B₀ᵀ) w).cMatrix * gMatrix B₀ w) =
      Matrix.diagonal d := by
    rw [← Matrix.mul_assoc, diagonal_mul_cMatrix_neg_transpose hB₀ w,
      cMatrix_mul_diagonal_mul_gMatrix hB₀ w]
  ext i j
  have hij := congr_fun (congr_fun hD i) j
  rw [diagonal_mul] at hij
  apply mul_left_cancel₀ (hB₀.pos i).ne'
  rw [hij]
  by_cases h : i = j
  · subst i; simp
  · simp [diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- For skew-symmetrizable `B₀`, `(ySeedAtWord (-B₀ᵀ) w).cMatrix` is a right inverse of
`gMatrix B₀ w` over `ℤ`. -/
theorem gMatrix_mul_cMatrix_neg_transpose {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    gMatrix B₀ w * (ySeedAtWord (-B₀ᵀ) w).cMatrix = 1 :=
  mul_eq_one_comm.mp (cMatrix_neg_transpose_mul_gMatrix hB₀ w)

/-- Unweighted dot-product duality between `gVector B₀ w i` and row `j` of
`(ySeedAtWord (-B₀ᵀ) w).cMatrix`. -/
theorem dotProduct_gVector_cMatrix_neg_transpose {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) (i j : K) :
    gVector B₀ w i ⬝ᵥ (ySeedAtWord (-B₀ᵀ) w).cMatrix j = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun (cMatrix_neg_transpose_mul_gMatrix hB₀ w) j) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [dotProduct]
  convert h using 1
  · exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  · simp [eq_comm]

/-- For skew-symmetrizable `B₀`, `(gMatrix B₀ w).det = (-1) ^ w.length`. -/
theorem det_gMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    (gMatrix B₀ w).det = (-1 : ℤ) ^ w.length := by
  have hdet := congr_arg Matrix.det (cMatrix_neg_transpose_mul_gMatrix hB₀ w)
  rw [det_mul, det_cMatrix_ySeedAtWord, det_one] at hdet
  have hsq : ((-1 : ℤ) ^ w.length) * ((-1 : ℤ) ^ w.length) = 1 := by
    rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow]
  linear_combination (-1 : ℤ) ^ w.length * hdet - (gMatrix B₀ w).det * hsq

/-- For skew-symmetrizable `B₀`, `(gMatrix B₀ w).det` is a unit in `ℤ`. -/
theorem isUnit_det_gMatrix {B₀ : Matrix K K ℤ} {d : K → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List K) :
    IsUnit (gMatrix B₀ w).det := by
  rw [det_gMatrix hB₀ w]; exact IsUnit.pow _ isUnit_neg_one

end SecondDuality

/-! ### 5. Concrete `(1, 4)` and Polymorphic `[Nontrivial K]` Witnesses -/

section Witnesses

private def b14PairMatrix {K : Type*} [DecidableEq K] (u v : K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ if i = u ∧ j = v then 1 else if i = v ∧ j = u then -4 else 0

@[simp]
private theorem b14PairMatrix_apply {K : Type*} [DecidableEq K] (u v i j : K) :
    b14PairMatrix u v i j = if i = u ∧ j = v then 1 else if i = v ∧ j = u then -4 else 0 := rfl

private theorem isSkewSymmetrizer_b14PairMatrix {K : Type*} [DecidableEq K] {u v : K}
    (huv : u ≠ v) :
    (b14PairMatrix u v).IsSkewSymmetrizer (Function.update (fun _ ↦ 1) u 4) where
  pos i := by
    by_cases hiu : i = u
    · subst i; simp
    · simp [Function.update_of_ne hiu]
  mul_apply i j := by
    by_cases hiu : i = u
    · subst i
      by_cases hjv : j = v
      · subst j; simp [huv, huv.symm]
      · simp [huv, hjv]
    · by_cases hiv : i = v
      · subst i
        by_cases hju : j = u
        · subst j; simp [huv, huv.symm]
        · simp [huv.symm, hju]
      · simp [hiu, hiv]

/-- The rank-two non-skew-symmetric skew-symmetrizable exchange matrix with `(0, 1)`-entry `1` and
`(1, 0)`-entry `-4`. -/
def b14ExchangeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -4 else 0

theorem b14ExchangeMatrix_def :
    b14ExchangeMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -4 else 0 := rfl

@[simp, grind =]
theorem b14ExchangeMatrix_apply (i j : Fin 2) :
    b14ExchangeMatrix i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -4 else 0 := rfl

/-- The positive integer skew-symmetrizer `![4, 1]` of `ClusterAlgebra.b14ExchangeMatrix`. -/
def b14Symmetrizer : Fin 2 → ℤ := ![4, 1]

theorem b14Symmetrizer_def : b14Symmetrizer = ![4, 1] := rfl

@[simp, grind =] theorem b14Symmetrizer_zero : b14Symmetrizer 0 = 4 := rfl

@[simp, grind =] theorem b14Symmetrizer_one : b14Symmetrizer 1 = 1 := rfl

/-- `b14ExchangeMatrix` is skew-symmetrized by `b14Symmetrizer = ![4, 1]`. -/
theorem isSkewSymmetrizer_b14ExchangeMatrix :
    b14ExchangeMatrix.IsSkewSymmetrizer b14Symmetrizer where
  pos i := by fin_cases i <;> simp
  mul_apply i j := by fin_cases i <;> fin_cases j <;> simp

/-- `b14ExchangeMatrix` is genuinely non-skew-symmetric
(`b14ExchangeMatrixᵀ ≠ -b14ExchangeMatrix`). -/
theorem transpose_b14ExchangeMatrix_ne_neg :
    b14ExchangeMatrixᵀ ≠ -b14ExchangeMatrix := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1; simp at h01

private theorem b14_step1_exchange :
    matrixAtWord b14ExchangeMatrix [0] = -b14ExchangeMatrix := by
  ext i j; rw [matrixAtWord_singleton]
  fin_cases i <;> fin_cases j <;>
    simp [squareMatrixMutation_apply_row, squareMatrixMutation_apply_col,
      squareMatrixMutation_apply_of_ne]

private theorem b14_step1_cMatrix :
    (ySeedAtWord b14ExchangeMatrix [0]).cMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 then 1 else 0 := by
  have hs0 : cVectorSign ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨0, by simp⟩
  ext i j
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_exchange,
    initialYSeed_cMatrix, cMatrixMutation_apply, hs0]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

private theorem b14_step2_exchange :
    matrixAtWord b14ExchangeMatrix [0, 1] = b14ExchangeMatrix := by
  have hpair : ([0, 1] : List (Fin 2)) = [0] ++ [1] := rfl
  rw [hpair, matrixAtWord_append, b14_step1_exchange, matrixAtWord_singleton]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [squareMatrixMutation_apply_row, squareMatrixMutation_apply_col,
      squareMatrixMutation_apply_of_ne]

private theorem b14_step2_cMatrix :
    (ySeedAtWord b14ExchangeMatrix [0, 1]).cMatrix =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 4 else -1 := by
  have hpair : ([0, 1] : List (Fin 2)) = [0] ++ [1] := rfl
  have hs1 : cVectorSign ((ySeedAtWord b14ExchangeMatrix [0]).cMatrix 1) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨0, by rw [b14_step1_cMatrix]; simp⟩
  ext i j
  rw [hpair, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
    cMatrixMutation_apply, hs1, b14_step1_cMatrix, b14_step1_exchange]
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete tropical `c`-vectors of `b14ExchangeMatrix` along `[0]`, `[0, 1]`, and `[0, 1, 0]`:
`c_{0; [0]} = ![-1, 0]`, `c_{1; [0, 1]} = ![-1, -1]`, and `c_{0; [0, 1, 0]} = ![-3, -4]`. -/
theorem cMatrix_b14ExchangeMatrix_steps :
    (ySeedAtWord b14ExchangeMatrix [0]).cMatrix 0 = ![-1, 0] ∧
      (ySeedAtWord b14ExchangeMatrix [0, 1]).cMatrix 1 = ![-1, -1] ∧
      (ySeedAtWord b14ExchangeMatrix [0, 1, 0]).cMatrix 0 = ![-3, -4] := by
  have htriple : ([0, 1, 0] : List (Fin 2)) = [0, 1] ++ [0] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [b14_step1_cMatrix]; ext j; fin_cases j <;> simp
  · rw [b14_step2_cMatrix]; ext j; fin_cases j <;> simp
  · ext j
    rw [htriple, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
      cMatrixMutation_apply_same, Pi.neg_apply, b14_step2_cMatrix]
    fin_cases j <;> simp

/-- Concrete `g`-vectors of `b14ExchangeMatrix` along `[0]`, `[0, 1]`, and `[0, 1, 0]`:
`g_{0; [0]} = ![-1, 4]`, `g_{1; [0, 1]} = ![-1, 3]`, and `g_{0; [0, 1, 0]} = ![-3, 8]`. -/
theorem gVector_b14ExchangeMatrix_steps :
    gVector b14ExchangeMatrix [0] 0 = ![-1, 4] ∧
      gVector b14ExchangeMatrix [0, 1] 1 = ![-1, 3] ∧
      gVector b14ExchangeMatrix [0, 1, 0] 0 = ![-3, 8] := by
  have hG1 : gMatrix b14ExchangeMatrix [0] =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 4 else
          if i = 1 ∧ j = 1 then 1 else 0 := by
    ext i j; rw [gMatrix_singleton, gMatrixStep_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, posPart_def]
  have hG2 : gMatrix b14ExchangeMatrix [0, 1] =
      Matrix.of fun i j ↦ if i = 0 then -1 else if j = 0 then 4 else 3 := by
    have hpair : ([0, 1] : List (Fin 2)) = [0] ++ [1] := rfl
    ext i j
    rw [hpair, gMatrix_append_singleton, gMatrixStep_apply, hG1, b14_step1_exchange,
      b14_step1_cMatrix]
    fin_cases i <;> fin_cases j <;> simp [posPart_def]
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [hG1]
  · ext i; fin_cases i <;> simp [hG2]
  · have htriple : ([0, 1, 0] : List (Fin 2)) = [0, 1] ++ [0] := rfl
    ext i
    rw [gVector_apply, htriple, gMatrix_append_singleton, gMatrixStep_apply_same, hG2,
      b14_step2_exchange, b14_step2_cMatrix]
    fin_cases i <;> simp [posPart_def]

/-- Concrete sign-rectified `ĉ^+`-vectors of `b14ExchangeMatrix` along `[0]`, `[0, 1]`, and
`[0, 1, 0]`: `![0, -4]`, `![1, -4]`, and `![4, -12]`. -/
theorem signRectifiedCHatVector_b14ExchangeMatrix_steps :
    signRectifiedCHatVector b14ExchangeMatrix [0] 0 = ![0, -4] ∧
      signRectifiedCHatVector b14ExchangeMatrix [0, 1] 1 = ![1, -4] ∧
      signRectifiedCHatVector b14ExchangeMatrix [0, 1, 0] 0 = ![4, -12] := by
  obtain ⟨hc1, hc2, hc3⟩ := cMatrix_b14ExchangeMatrix_steps
  have hs1 : cVectorSign (![-1, 0] : Fin 2 → ℤ) = -1 :=
    cVectorSign_eq_neg_one_iff.mpr fun j ↦ by fin_cases j <;> decide
  have hs2 : cVectorSign (![-1, -1] : Fin 2 → ℤ) = -1 :=
    cVectorSign_eq_neg_one_iff.mpr fun j ↦ by fin_cases j <;> decide
  have hs3 : cVectorSign (![-3, -4] : Fin 2 → ℤ) = -1 :=
    cVectorSign_eq_neg_one_iff.mpr fun j ↦ by fin_cases j <;> decide
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [signRectifiedCHatVector_apply, cHatVector_apply, hc1, hs1]; fin_cases i <;> simp
  · ext i; rw [signRectifiedCHatVector_apply, cHatVector_apply, hc2, hs2]; fin_cases i <;> simp
  · ext i; rw [signRectifiedCHatVector_apply, cHatVector_apply, hc3, hs3]; fin_cases i <;> simp

/-- Negative witness: `signRectifiedCHatVector b14ExchangeMatrix [0, 1] 1 = ![1, -4]` is **not**
sign-coherent, even though `b14ExchangeMatrix` is skew-symmetrizable and all `c^+`-vectors are
nonnegative. -/
theorem not_isSignCoherentVec_signRectifiedCHatVector_b14ExchangeMatrix :
    ¬ IsSignCoherentVec (signRectifiedCHatVector b14ExchangeMatrix [0, 1] 1) := by
  rw [signRectifiedCHatVector_b14ExchangeMatrix_steps.2.1, isSignCoherentVec_iff]
  rintro (hpos | hneg)
  · exact absurd (hpos 1) (by decide)
  · exact absurd (hneg 0) (by decide)

/-- Polymorphic `[Nontrivial K]` witness: on every nontrivial finite index type `K`, there exists a
non-skew-symmetric skew-symmetrizable matrix `B₀` and a step `(w, k)` where `signRectifiedCVector`
is nonnegative and nonzero, `gMatrix B₀ w ≠ 1`, yet `signRectifiedCHatVector B₀ w k` fails to be
sign-coherent. -/
theorem exists_skewSymmetrizable_not_isSignCoherentVec_signRectifiedCHatVector
    {K : Type*} [Fintype K] [DecidableEq K] [Nontrivial K] :
    ∃ (B₀ : Matrix K K ℤ) (d : K → ℤ) (w : List K) (k : K),
      B₀.IsSkewSymmetrizer d ∧ B₀ᵀ ≠ -B₀ ∧ gMatrix B₀ w ≠ 1 ∧
      (∀ i, 0 ≤ signRectifiedCVector B₀ w k i) ∧
      ¬ IsSignCoherentVec (signRectifiedCHatVector B₀ w k) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne K
  have hd := isSkewSymmetrizer_b14PairMatrix huv
  have hnonSkew : (b14PairMatrix u v)ᵀ ≠ -b14PairMatrix u v := fun h ↦ by
    have huv_eq := congr_fun (congr_fun h u) v; simp [huv, huv.symm] at huv_eq
  have h1u : cVectorSign ((1 : Matrix K K ℤ) u) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨u, by simp⟩
  have hC_uv_v : (ySeedAtWord (b14PairMatrix u v) [u, v]).cMatrix v =
      -(Pi.single u 1 + Pi.single v 1) := by
    have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
    rw [hpair, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
      cMatrixMutation_apply_same]
    ext m
    rw [Pi.neg_apply, Pi.neg_apply, ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix,
      initialYSeed_exchange, initialYSeed_cMatrix, cMatrixMutation_apply_of_ne huv.symm, h1u]
    have hBuv : b14PairMatrix u v u v = 1 := by simp
    rw [hBuv]
    congr 1
    have hp : ((1 : ℤ) * 1)⁺ = 1 := rfl
    rw [hp, one_mul]
    by_cases hvm : v = m <;> by_cases hum : u = m <;> simp [Matrix.one_apply, hvm, hum, eq_comm]
  have hsign_uv : cVectorSign ((ySeedAtWord (b14PairMatrix u v) [u, v]).cMatrix v) = -1 := by
    rw [hC_uv_v, cVectorSign_eq_neg_one_iff]; intro m; simp only [Pi.neg_apply, Pi.add_apply]
    by_cases hum : m = u
    · subst m; simp [huv]
    · by_cases hvm : m = v
      · subst m; simp [hum]
      · simp [Pi.single_eq_of_ne hum, Pi.single_eq_of_ne hvm]
  have hchat_u : signRectifiedCHatVector (b14PairMatrix u v) [u, v] v u = 1 := by
    rw [signRectifiedCHatVector_apply, hsign_uv, cHatVector_apply, hC_uv_v]
    rw [Finset.sum_eq_single v (fun m _ hmv ↦ by simp [hmv, huv])
      (fun hv ↦ absurd (Finset.mem_univ v) hv)]
    simp [huv.symm]
  have hchat_v : signRectifiedCHatVector (b14PairMatrix u v) [u, v] v v = -4 := by
    rw [signRectifiedCHatVector_apply, hsign_uv, cHatVector_apply, hC_uv_v]
    rw [Finset.sum_eq_single u (fun m _ hmu ↦ by simp [hmu, huv.symm])
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    simp [huv]
  have hG_ne : gMatrix (b14PairMatrix u v) [u, v] ≠ 1 := fun hG1 ↦ by
    have hvu := congr_fun (congr_fun (cMatrix_mul_diagonal_mul_gMatrix hd [u, v]) v) u
    rw [hG1, Matrix.mul_one, mul_diagonal, diagonal_apply_ne _ huv.symm, hC_uv_v] at hvu
    simp [huv.symm] at hvu
  refine ⟨b14PairMatrix u v, Function.update (fun _ ↦ 1) u 4, [u, v], v, hd, hnonSkew, hG_ne,
    signRectifiedCVector_nonneg hd [u, v] v, ?_⟩
  rw [isSignCoherentVec_iff]
  rintro (hpos | hneg) <;> [have := hpos v; have := hneg u] <;> omega

private theorem nonSkewPair_step1_cMatrix_v {K : Type*} [Fintype K] [DecidableEq K]
    {u v : K} (huv : u ≠ v) :
    (ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u]).cMatrix v = Pi.single v 1 := by
  have h1u : cVectorSign ((1 : Matrix K K ℤ) u) = 1 :=
    cVectorSign_eq_one_iff.mpr ⟨u, by simp⟩
  ext m
  rw [ySeedAtWord_singleton, TropicalYSeed.mutate_cMatrix, initialYSeed_exchange,
    initialYSeed_cMatrix, cMatrixMutation_apply_of_ne huv.symm, h1u]
  have hBuv : nonSkewSymmetrizablePairMatrix u v u v = -1 := by
    rw [nonSkewSymmetrizablePairMatrix_apply]; simp [huv]
  have hp : ((1 : ℤ) * (-1))⁺ = 0 := rfl
  rw [hBuv, hp, zero_mul, add_zero]
  by_cases hvm : v = m <;> simp [Matrix.one_apply, hvm, eq_comm]

private theorem nonSkewPair_step1_gMatrix_u {K : Type*} [Fintype K] [DecidableEq K]
    {u v : K} (huv : u ≠ v) (i : K) :
    gMatrix (nonSkewSymmetrizablePairMatrix u v) [u] i u =
      if i = u then -1 else if i = v then 1 else 0 := by
  rw [gMatrix_singleton, gMatrixStep_apply_same]
  have hBsum : ∑ m : K,
      (nonSkewSymmetrizablePairMatrix u v m u)⁺ * (1 : Matrix K K ℤ) i m = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hle : nonSkewSymmetrizablePairMatrix u v m u ≤ 0 := by
      rw [nonSkewSymmetrizablePairMatrix_apply]; split_ifs <;> omega
    rw [posPart_eq_zero.mpr hle, zero_mul]
  have hCsum : ∑ m : K, ((1 : Matrix K K ℤ) u m)⁺ *
      nonSkewSymmetrizablePairMatrix u v i m = nonSkewSymmetrizablePairMatrix u v i u := by
    rw [Finset.sum_eq_single u (fun m _ hmu ↦ by simp [Ne.symm hmu])
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    simp
  rw [hBsum, hCsum, add_zero, Matrix.one_apply, nonSkewSymmetrizablePairMatrix_apply]
  by_cases hiu : i = u
  · subst i; simp [huv]
  · by_cases hiv : i = v
    · subst i; simp [hiu]
    · simp [hiu, hiv]

/-- On the zero-diagonal non-skew-symmetrizable matrix `nonSkewSymmetrizablePairMatrix u v`
(`u ≠ v`), the `v`-th `g`-vector after mutating along `[u, v]` vanishes identically. -/
theorem gVector_nonSkewSymmetrizablePairMatrix_eq_zero {K : Type*} [Fintype K] [DecidableEq K]
    {u v : K} (huv : u ≠ v) :
    gVector (nonSkewSymmetrizablePairMatrix u v) [u, v] v = 0 := by
  have hB1_col : ∀ m : K,
      (matrixAtWord (nonSkewSymmetrizablePairMatrix u v) [u] m v)⁺ =
        if m = u then 1 else 0 := by
    intro m; rw [matrixAtWord_singleton]
    by_cases hmu : m = u
    · subst m; rw [squareMatrixMutation_apply_row, nonSkewSymmetrizablePairMatrix_apply]
      simp [huv]
    · by_cases hmv : m = v
      · subst m; rw [squareMatrixMutation_apply_of_ne hmu hmu, nonSkewSymmetrizablePairMatrix_apply]
        simp [huv, huv.symm]
      · rw [squareMatrixMutation_apply_of_ne hmu huv.symm]
        have hm1 : nonSkewSymmetrizablePairMatrix u v m v = 0 := by
          rw [nonSkewSymmetrizablePairMatrix_apply]; simp [hmu, hmv]
        have hm2 : nonSkewSymmetrizablePairMatrix u v m u = 0 := by
          rw [nonSkewSymmetrizablePairMatrix_apply]; simp [hmu, hmv]
        rw [hm1, hm2]; simp [hmu]
  ext i
  have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
  rw [gVector_apply, hpair, gMatrix_append_singleton, gMatrixStep_apply_same, Pi.zero_apply]
  have hG1_iv : gMatrix (nonSkewSymmetrizablePairMatrix u v) [u] i v =
      if i = v then 1 else 0 := by
    rw [gMatrix_singleton, gMatrixStep_apply_of_ne _ _ _ _ huv.symm, Matrix.one_apply]
  have hsumB : ∑ m : K,
      (matrixAtWord (nonSkewSymmetrizablePairMatrix u v) [u] m v)⁺ *
        gMatrix (nonSkewSymmetrizablePairMatrix u v) [u] i m =
      gMatrix (nonSkewSymmetrizablePairMatrix u v) [u] i u := by
    rw [Finset.sum_eq_single u (fun m _ hmu ↦ by rw [hB1_col m]; simp [hmu])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), hB1_col u]
    simp
  have hsumC : ∑ m : K,
      ((ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u]).cMatrix v m)⁺ *
        nonSkewSymmetrizablePairMatrix u v i m =
      nonSkewSymmetrizablePairMatrix u v i v := by
    rw [nonSkewPair_step1_cMatrix_v huv, Finset.sum_eq_single v
      (fun m _ hmv ↦ by simp [hmv]) (fun hv ↦ absurd (Finset.mem_univ v) hv)]
    simp
  rw [hG1_iv, hsumB, nonSkewPair_step1_gMatrix_u huv i, hsumC, nonSkewSymmetrizablePairMatrix_apply]
  by_cases hiu : i = u
  · subst i; simp [huv]
  · by_cases hiv : i = v
    · subst i; simp [hiu]
    · simp [hiu, hiv]

/-- For `u ≠ v`, `nonSkewSymmetrizablePairMatrix u v` violates `det (gMatrix B₀ [u, v]) ∈ ℤˣ`. -/
theorem not_isUnit_det_gMatrix_nonSkewSymmetrizablePairMatrix
    {K : Type*} [Fintype K] [DecidableEq K] {u v : K} (huv : u ≠ v) :
    ¬ IsUnit (gMatrix (nonSkewSymmetrizablePairMatrix u v) [u, v]).det := by
  have hdet0 : (gMatrix (nonSkewSymmetrizablePairMatrix u v) [u, v]).det = 0 :=
    det_eq_zero_of_column_eq_zero v fun i ↦
      congr_fun (gVector_nonSkewSymmetrizablePairMatrix_eq_zero huv) i
  rw [hdet0]; exact not_isUnit_zero

/-- For `u ≠ v`, `nonSkewSymmetrizablePairMatrix u v` violates Fomin–Zelevinsky first duality at
word `[u, v]`. -/
theorem gMatrix_mul_matrixAtWord_nonSkewSymmetrizablePairMatrix_ne
    {K : Type*} [Fintype K] [DecidableEq K] {u v : K} (huv : u ≠ v) :
    gMatrix (nonSkewSymmetrizablePairMatrix u v) [u, v] *
        matrixAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v] ≠
      nonSkewSymmetrizablePairMatrix u v *
        ((ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]).cMatrix)ᵀ := by
  intro heq
  have hvv := congr_fun (congr_fun heq v) v
  have hlhs : (gMatrix (nonSkewSymmetrizablePairMatrix u v) [u, v] *
      matrixAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]) v v = -1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single u
      (fun r _ hru ↦ by
        by_cases hrv : r = v
        · subst r
          have h0 := congr_fun (gVector_nonSkewSymmetrizablePairMatrix_eq_zero huv) v
          rw [gVector_apply, Pi.zero_apply] at h0; rw [h0, zero_mul]
        · have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
          rw [hpair, gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ hrv,
            gMatrix_singleton, gMatrixStep_apply_of_ne _ _ _ _ hru,
            Matrix.one_apply_ne (Ne.symm hrv), zero_mul])
      (fun hu ↦ absurd (Finset.mem_univ u) hu)]
    have hGu : gMatrix (nonSkewSymmetrizablePairMatrix u v) [u, v] v u = 1 := by
      have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
      rw [hpair, gMatrix_append_singleton, gMatrixStep_apply_of_ne _ _ _ _ huv,
        nonSkewPair_step1_gMatrix_u huv v]
      simp [huv.symm]
    have hBuv : matrixAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v] u v = -1 := by
      have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
      rw [hpair, matrixAtWord_append, matrixAtWord_singleton, matrixAtWord_singleton,
        squareMatrixMutation_apply_col, squareMatrixMutation_apply_row,
        nonSkewSymmetrizablePairMatrix_apply]
      simp [huv]
    rw [hGu, hBuv, one_mul]
  have hrhs : (nonSkewSymmetrizablePairMatrix u v *
      ((ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]).cMatrix)ᵀ) v v = 0 := by
    have hpair : ([u, v] : List K) = [u] ++ [v] := rfl
    have hCv : (ySeedAtWord (nonSkewSymmetrizablePairMatrix u v) [u, v]).cMatrix v =
        -Pi.single v 1 := by
      rw [hpair, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
        cMatrixMutation_apply_same, nonSkewPair_step1_cMatrix_v huv]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [transpose_apply, hCv]
    by_cases hmv : m = v
    · subst m; rw [nonSkewSymmetrizablePairMatrix_apply_self huv, zero_mul]
    · simp [hmv]
  rw [hlhs, hrhs] at hvv; omega

/-- Polymorphic `[Nontrivial K]` negative witness: on every nontrivial finite index type `K`, there
exists a zero-diagonal square integer matrix `B₀` and a length-2 word `w` for which both
Fomin–Zelevinsky first duality and `g`-matrix unimodularity fail (showing `B₀.IsSkewSymmetrizer d`
is indispensable). -/
theorem exists_zero_diag_not_firstDuality_and_not_isUnit_det_gMatrix
    {K : Type*} [Fintype K] [DecidableEq K] [Nontrivial K] :
    ∃ (B₀ : Matrix K K ℤ) (w : List K),
      (∀ i, B₀ i i = 0) ∧
      (∀ d : K → ℤ, ¬ B₀.IsSkewSymmetrizer d) ∧
      gMatrix B₀ w * matrixAtWord B₀ w ≠ B₀ * ((ySeedAtWord B₀ w).cMatrix)ᵀ ∧
      ¬ IsUnit (gMatrix B₀ w).det := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne K
  exact ⟨nonSkewSymmetrizablePairMatrix u v, [u, v],
    nonSkewSymmetrizablePairMatrix_apply_self huv,
    not_isSkewSymmetrizer_nonSkewSymmetrizablePairMatrix huv,
    gMatrix_mul_matrixAtWord_nonSkewSymmetrizablePairMatrix_ne huv,
    not_isUnit_det_gMatrix_nonSkewSymmetrizablePairMatrix huv⟩

end Witnesses

end ClusterAlgebra
