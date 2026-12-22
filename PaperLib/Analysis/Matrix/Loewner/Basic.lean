module

public import TauCeti.Analysis.Matrix.GeometricMean

import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.PosDef

/-!
# Quadratic-Over-Linear Form, Kiefer Subadditivity, Inversion Order, and Parallel Sum

For Hermitian positive semidefinite and positive definite matrices over an `RCLike` scalar field
`𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module develops the matrix quadratic-over-linear form,
block Schur positivity, Kiefer's finite-sum subadditivity, Loewner order properties of inversion,
and the Anderson–Duffin matrix parallel sum with its operator mean chain:

1. `Matrix.quadOverLin X Y = Xᴴ * Y⁻¹ * X` and `Matrix.parallelSum A B = A * (A + B)⁻¹ * B`.
2. Block Schur positivity `(fromBlocks Y X Xᴴ Z).PosSemidef ↔ quadOverLin X Y ≤ Z` for `Y > 0`,
   Kiefer's finite-sum subadditivity, joint Loewner convexity of `quadOverLin`, and Loewner
   antitonicity and convexity of matrix inversion.
3. Parallel sum reciprocal formula `(A⁻¹ + B⁻¹)⁻¹`, commutativity, positivity, difference identity,
   monotonicity, joint superadditivity and concavity, Anderson–Duffin Euclidean splitting infimum,
   and harmonic–geometric–arithmetic operator mean chain with `TauCeti.geometricMean`.

## Main declarations

- `Matrix.quadOverLin`, `Matrix.parallelSum`: quadratic-over-linear form and parallel sum.
- `Matrix.PosDef.posSemidef_fromBlocks_iff_quadOverLin_le`, `Matrix.PosDef.finset_sum`,
  `Matrix.quadOverLin_sum_le`, `Matrix.quadOverLin_univ_sum_le`,
  `Matrix.quadOverLin_one_sub_smul_add_smul_le`, `Matrix.convexOn_quadOverLin`.
- `Matrix.PosDef.inv_le_inv`, `Matrix.PosDef.antitoneOn_inv`,
  `Matrix.PosDef.inv_one_sub_smul_add_smul_le`, `Matrix.convexOn_posDef_inv`.
- `Matrix.PosDef.add_inv_posDef`, `Matrix.PosDef.parallelSum_eq_inv_add_inv`,
  `Matrix.PosDef.parallelSum_comm`, `Matrix.PosDef.posDef_parallelSum`,
  `Matrix.PosDef.parallelSum_self`, `Matrix.PosDef.parallelSum_eq_sub_quadOverLin`,
  `Matrix.PosDef.parallelSum_mono`, `Matrix.PosDef.parallelSum_add_parallelSum_le`,
  `Matrix.concaveOn_parallelSum`, `Matrix.PosDef.re_inner_parallelSum_le_add`,
  `Matrix.PosDef.re_inner_parallelSum_eq_add`, `Matrix.PosDef.isLeast_re_inner_parallelSum`,
  `Matrix.PosDef.two_smul_parallelSum_le_geometricMean`,
  `Matrix.PosDef.geometricMean_le_half_smul_add`.

## Source correspondence

- `Matrix.quadOverLin`, `Matrix.quadOverLin_def`,
  `Matrix.parallelSum`, `Matrix.parallelSum_def`.
- `Matrix.PosDef.posSemidef_fromBlocks_iff_quadOverLin_le`,
  `Matrix.PosDef.finset_sum`, `Matrix.quadOverLin_sum_le`, `Matrix.quadOverLin_univ_sum_le`,
  `Matrix.quadOverLin_one_sub_smul_add_smul_le`, `Matrix.convexOn_quadOverLin`,
  `Matrix.PosDef.inv_le_inv`, `Matrix.PosDef.antitoneOn_inv`,
  `Matrix.PosDef.inv_one_sub_smul_add_smul_le`, `Matrix.convexOn_posDef_inv`.
- `Matrix.PosDef.add_inv_posDef`,
  `Matrix.PosDef.parallelSum_eq_inv_add_inv`, `Matrix.PosDef.parallelSum_comm`,
  `Matrix.PosDef.posDef_parallelSum`, `Matrix.PosDef.parallelSum_self`,
  `Matrix.PosDef.parallelSum_eq_sub_quadOverLin`, `Matrix.PosDef.parallelSum_mono`,
  `Matrix.PosDef.parallelSum_add_parallelSum_le`, `Matrix.concaveOn_parallelSum`,
  `Matrix.PosDef.re_inner_parallelSum_le_add`, `Matrix.PosDef.re_inner_parallelSum_eq_add`,
  `Matrix.PosDef.isLeast_re_inner_parallelSum`,
  `Matrix.PosDef.two_smul_parallelSum_le_geometricMean`,
  `Matrix.PosDef.geometricMean_le_half_smul_add`.
-/

public section

noncomputable section

open Set
open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace Matrix

/-! ### Quadratic-Over-Linear Form and Anderson–Duffin Matrix Parallel Sum -/

section Defs

variable {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The quadratic-over-linear matrix form $\mathcal{Q}(X, Y) = X^{\mathrm{H}} Y^{-1} X$ associated
with `X : Matrix m n R` and a square denominator `Y : Matrix m m R`. -/
def quadOverLin [StarRing R] (X : Matrix m n R) (Y : Matrix m m R) : Matrix n n R :=
  Xᴴ * Y⁻¹ * X

/-- Definitional expansion of `Matrix.quadOverLin`. -/
lemma quadOverLin_def [StarRing R] (X : Matrix m n R) (Y : Matrix m m R) :
    quadOverLin X Y = Xᴴ * Y⁻¹ * X := by rfl

/-- The quadratic-over-linear form vanishes when its left matrix argument is `0`. -/
@[simp, grind =]
lemma quadOverLin_zero_left [StarRing R] (Y : Matrix m m R) :
    quadOverLin (0 : Matrix m n R) Y = 0 := by simp [quadOverLin_def]

/-- The quadratic-over-linear form vanishes when its denominator matrix is `0`. -/
@[simp, grind =]
lemma quadOverLin_zero_right [StarRing R] (X : Matrix m n R) :
    quadOverLin X (0 : Matrix m m R) = 0 := by simp [quadOverLin_def]

/-- With denominator `1`, `quadOverLin X 1` simplifies to the Gram matrix `Xᴴ * X`. -/
@[simp, grind =]
lemma quadOverLin_one_right [StarRing R] (X : Matrix m n R) :
    quadOverLin X (1 : Matrix m m R) = Xᴴ * X := by simp [quadOverLin_def]

/-- With numerator `1`, `quadOverLin 1 Y` simplifies to `Y⁻¹`. -/
@[simp, grind =]
lemma quadOverLin_one_left [StarRing R] (Y : Matrix m m R) :
    quadOverLin (1 : Matrix m m R) Y = Y⁻¹ := by simp [quadOverLin_def]

/-- When `Y` is Hermitian, `quadOverLin X Y` is Hermitian for every `X`. -/
lemma isHermitian_quadOverLin [StarRing R] (X : Matrix m n R) {Y : Matrix m m R}
    (hY : Y.IsHermitian) : (quadOverLin X Y).IsHermitian :=
  isHermitian_conjTranspose_mul_mul X hY.inv

/-- When `Y` is positive semidefinite, `quadOverLin X Y` is positive semidefinite for every `X`. -/
lemma posSemidef_quadOverLin [PartialOrder R] [StarRing R] [Finite n] (X : Matrix m n R)
    {Y : Matrix m m R} (hY : Y.PosSemidef) : (quadOverLin X Y).PosSemidef := by
  cases nonempty_fintype n
  exact hY.inv.conjTranspose_mul_mul_same X

end Defs

section ParallelSumDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The Anderson–Duffin parallel sum $A : B = A (A + B)^{-1} B$ of two square matrices. -/
def parallelSum (A B : Matrix n n R) : Matrix n n R := A * (A + B)⁻¹ * B

/-- Definitional expansion of `Matrix.parallelSum`. -/
lemma parallelSum_def (A B : Matrix n n R) : parallelSum A B = A * (A + B)⁻¹ * B := by rfl

/-- The Anderson–Duffin parallel sum with `0` on the left is `0`. -/
@[simp, grind =]
lemma parallelSum_zero_left (B : Matrix n n R) :
    parallelSum (0 : Matrix n n R) B = 0 := by simp [parallelSum_def]

/-- The Anderson–Duffin parallel sum with `0` on the right is `0`. -/
@[simp, grind =]
lemma parallelSum_zero_right (A : Matrix n n R) :
    parallelSum A (0 : Matrix n n R) = 0 := by simp [parallelSum_def]

end ParallelSumDefs

/-! ### Block Schur Positivity and Kiefer's Quadratic-Over-Linear Subadditivity -/

section PosDefFinsetSum

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- A nonempty finite sum of positive definite matrices is positive definite. -/
theorem PosDef.finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {Y : ι → Matrix m m 𝕜}
    (hY : ∀ k ∈ s, (Y k).PosDef) : (∑ k ∈ s, Y k).PosDef := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hY a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [Finset.sum_cons]
    exact (hY a (Finset.mem_cons_self a t)).add
      (ih fun k hk ↦ hY k (Finset.mem_cons_of_mem hk))

end PosDefFinsetSum

section KieferSchur

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma inv_real_smul (c : ℝ) (Y : Matrix m m 𝕜) : (c • Y)⁻¹ = c⁻¹ • Y⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c Y, RCLike.real_smul_eq_coe_smul (K := 𝕜) c⁻¹ Y⁻¹]
    let _ : Invertible (c : 𝕜) := invertibleOfNonzero (RCLike.ofReal_ne_zero.mpr hc)
    by_cases hdet : IsUnit Y.det
    · rw [Matrix.inv_smul Y (c : 𝕜) hdet, invOf_eq_inv, RCLike.ofReal_inv]
    · have hcdet : ¬ IsUnit ((c : 𝕜) • Y).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

private lemma quadOverLin_smul_same {c : ℝ} (hc : 0 < c) (X : Matrix m n 𝕜) (Y : Matrix m m 𝕜) :
    quadOverLin (c • X) (c • Y) = c • quadOverLin X Y := by
  have hconj : conjTranspose (c • X) = c • Xᴴ := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c X, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [quadOverLin_def, quadOverLin_def, hconj, inv_real_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', mul_one]

section KieferSchurFinite

variable [Finite n]

/-- Block Schur positivity characterization: for positive definite `Y`, `fromBlocks Y X Xᴴ Z` is
positive semidefinite if and only if `quadOverLin X Y ≤ Z`. -/
theorem PosDef.posSemidef_fromBlocks_iff_quadOverLin_le {Y : Matrix m m 𝕜} (hY : Y.PosDef)
    (X : Matrix m n 𝕜) (Z : Matrix n n 𝕜) :
    (fromBlocks Y X Xᴴ Z).PosSemidef ↔ quadOverLin X Y ≤ Z := by
  cases nonempty_fintype n
  let _ : Invertible Y := hY.isUnit.invertible
  rw [hY.fromBlocks₁₁ X Z, quadOverLin_def, Matrix.le_iff]

/-- Kiefer's matrix Cauchy–Schwarz subadditivity over a nonempty `Finset`: for positive definite
denominators `Y k`, `quadOverLin (∑ k ∈ s, X k) (∑ k ∈ s, Y k) ≤ ∑ k ∈ s, quadOverLin (X k) (Y k)`.
-/
theorem quadOverLin_sum_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (X : ι → Matrix m n 𝕜) {Y : ι → Matrix m m 𝕜} (hY : ∀ k ∈ s, (Y k).PosDef) :
    quadOverLin (∑ k ∈ s, X k) (∑ k ∈ s, Y k) ≤ ∑ k ∈ s, quadOverLin (X k) (Y k) := by
  rw [← (PosDef.finset_sum hs hY).posSemidef_fromBlocks_iff_quadOverLin_le]
  have hblocks :
      fromBlocks (∑ k ∈ s, Y k) (∑ k ∈ s, X k) (∑ k ∈ s, X k)ᴴ (∑ k ∈ s, quadOverLin (X k) (Y k)) =
        ∑ k ∈ s, fromBlocks (Y k) (X k) (X k)ᴴ (quadOverLin (X k) (Y k)) := by
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply, conjTranspose_sum]
  rw [hblocks]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun k hk ↦ ((hY k hk).posSemidef_fromBlocks_iff_quadOverLin_le (X k) _).mpr le_rfl

/-- Kiefer's matrix Cauchy–Schwarz subadditivity over a nonempty `Fintype`. -/
theorem quadOverLin_univ_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → Matrix m n 𝕜) {Y : ι → Matrix m m 𝕜} (hY : ∀ k, (Y k).PosDef) :
    quadOverLin (∑ k, X k) (∑ k, Y k) ≤ ∑ k, quadOverLin (X k) (Y k) :=
  quadOverLin_sum_le Finset.univ_nonempty X fun k _ ↦ hY k

/-- Joint Loewner convexity inequality for `quadOverLin`: for positive definite `Y₁, Y₂` and
`t ∈ [0, 1]`, `(1 - t) • Y₁ + t • Y₂` is positive definite and
`quadOverLin ((1 - t) • X₁ + t • X₂) ((1 - t) • Y₁ + t • Y₂) ≤
  (1 - t) • quadOverLin X₁ Y₁ + t • quadOverLin X₂ Y₂`. -/
theorem quadOverLin_one_sub_smul_add_smul_le (X₁ X₂ : Matrix m n 𝕜)
    {Y₁ Y₂ : Matrix m m 𝕜} (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • Y₁ + t • Y₂).PosDef ∧
      quadOverLin ((1 - t) • X₁ + t • X₂) ((1 - t) • Y₁ + t • Y₂) ≤
        (1 - t) • quadOverLin X₁ Y₁ + t • quadOverLin X₂ Y₂ := by
  refine ⟨hY₁.one_sub_smul_add_smul hY₂ ht, ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hk := quadOverLin_univ_sum_le ![(1 - t) • X₁, t • X₂] (Y := ![(1 - t) • Y₁, t • Y₂])
    (fun k ↦ by fin_cases k; exacts [hY₁.smul h1t, hY₂.smul ht0])
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    quadOverLin_smul_same h1t, quadOverLin_smul_same ht0] using hk

/-- The quadratic-over-linear map `(X, Y) ↦ quadOverLin X Y` is jointly Loewner convex on
`Set.univ ×ˢ {Y | Y.PosDef}`. -/
theorem convexOn_quadOverLin :
    ConvexOn ℝ (Set.univ ×ˢ {Y : Matrix m m 𝕜 | Y.PosDef})
      (fun p : Matrix m n 𝕜 × Matrix m m 𝕜 ↦ quadOverLin p.1 p.2) := by
  refine ⟨convex_univ.prod TauCeti.convex_setOfPred_posDef, ?_⟩
  rintro ⟨X₁, Y₁⟩ ⟨-, hY₁⟩ ⟨X₂, Y₂⟩ ⟨-, hY₂⟩ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  exact (quadOverLin_one_sub_smul_add_smul_le X₁ X₂ hY₁ hY₂ ⟨hb, by linarith⟩).2

end KieferSchurFinite

end KieferSchur

/-! ### Loewner Antitonicity and Convexity of Matrix Inversion -/

section InversionOrder

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Matrix inversion is Loewner antitone on positive definite matrices: `0 < A ≤ B → B⁻¹ ≤ A⁻¹`. -/
theorem PosDef.inv_le_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hab : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  have hblockA : (fromBlocks A (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜)ᴴ A⁻¹).PosSemidef := by
    rw [hA.posSemidef_fromBlocks_iff_quadOverLin_le, quadOverLin_one_left]
  have hpad : (fromBlocks (B - A) (0 : Matrix n n 𝕜) 0 0).PosSemidef := by
    let P : Matrix n (n ⊕ n) 𝕜 := fromCols 1 0
    have hmul : Pᴴ * (B - A) * P = fromBlocks (B - A) (0 : Matrix n n 𝕜) 0 0 := by
      simp only [P, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
        conjTranspose_zero, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul,
        Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
      ext (i | i) (j | j) <;> rfl
    exact hmul ▸ (Matrix.le_iff.mp hab).conjTranspose_mul_mul_same P
  have hblockB : (fromBlocks B (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜)ᴴ A⁻¹).PosSemidef := by
    convert hblockA.add hpad using 1; ext (i | i) (j | j) <;> simp
  simpa only [quadOverLin_one_left] using
    (hB.posSemidef_fromBlocks_iff_quadOverLin_le 1 A⁻¹).mp hblockB

/-- Matrix inversion is `AntitoneOn` the positive definite cone. -/
theorem PosDef.antitoneOn_inv : AntitoneOn (fun A : Matrix n n 𝕜 ↦ A⁻¹) {A | A.PosDef} :=
  fun _ hA _ _ hab ↦ hA.inv_le_inv hab

/-- Matrix inversion is Loewner convex on positive definite matrices:
`((1 - t) • A + t • B)⁻¹ ≤ (1 - t) • A⁻¹ + t • B⁻¹` for `t ∈ [0, 1]`. -/
theorem PosDef.inv_one_sub_smul_add_smul_le {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B)⁻¹ ≤ (1 - t) • A⁻¹ + t • B⁻¹ := by
  have h := (quadOverLin_one_sub_smul_add_smul_le (1 : Matrix n n 𝕜) 1 hA hB ht).2
  rwa [← add_smul, sub_add_cancel, one_smul, quadOverLin_one_left, quadOverLin_one_left,
    quadOverLin_one_left] at h

/-- Matrix inversion is `ConvexOn` the positive definite cone `{A | A.PosDef}`. -/
theorem convexOn_posDef_inv : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ A⁻¹) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  exact hA.inv_one_sub_smul_add_smul_le hB ⟨hb, by linarith⟩

end InversionOrder

/-! ### Parallel Sum Algebra, Variational Infimum, Superadditivity, and Operator Mean Chain -/

section ParallelSumMeans

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For positive definite `A` and `B`, the sum of inverses `A⁻¹ + B⁻¹` is positive definite. -/
theorem PosDef.add_inv_posDef {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (A⁻¹ + B⁻¹).PosDef := hA.inv.add hB.inv

/-- Reciprocal formula for the parallel sum of positive definite matrices:
`parallelSum A B = (A⁻¹ + B⁻¹)⁻¹`. -/
theorem PosDef.parallelSum_eq_inv_add_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    parallelSum A B = (A⁻¹ + B⁻¹)⁻¹ := by
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible (A + B) := (hA.add hB).isUnit.invertible
  symm; apply Matrix.inv_eq_right_inv; rw [parallelSum_def]
  calc (A⁻¹ + B⁻¹) * (A * (A + B)⁻¹ * B)
      = ((A⁻¹ + B⁻¹) * A) * (A + B)⁻¹ * B := by simp only [Matrix.mul_assoc]
    _ = (1 + B⁻¹ * A) * (A + B)⁻¹ * B := by rw [Matrix.add_mul, Matrix.inv_mul_of_invertible]
    _ = (B⁻¹ * (B + A)) * (A + B)⁻¹ * B := by rw [Matrix.mul_add, Matrix.inv_mul_of_invertible]
    _ = B⁻¹ * ((A + B) * (A + B)⁻¹) * B := by rw [add_comm B A]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]

/-- Commutativity of the parallel sum on positive definite matrices. -/
theorem PosDef.parallelSum_comm {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    parallelSum A B = parallelSum B A := by
  rw [hA.parallelSum_eq_inv_add_inv hB, hB.parallelSum_eq_inv_add_inv hA, add_comm]

/-- The parallel sum of two positive definite matrices is positive definite. -/
theorem PosDef.posDef_parallelSum {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (parallelSum A B).PosDef :=
  hA.parallelSum_eq_inv_add_inv hB ▸ (hA.add_inv_posDef hB).inv

/-- Self-idempotence up to halving: `parallelSum A A = (1 / 2 : ℝ) • A` for positive definite `A`.
-/
theorem PosDef.parallelSum_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    parallelSum A A = (1 / 2 : ℝ) • A := by
  let _ : Invertible A := hA.isUnit.invertible
  rw [hA.parallelSum_eq_inv_add_inv hA, ← two_smul ℝ A⁻¹, inv_real_smul,
    Matrix.inv_inv_of_invertible, one_div]

/-- Difference identity for the parallel sum of positive definite matrices:
`parallelSum A B = A - A * (A + B)⁻¹ * A`. -/
theorem PosDef.parallelSum_eq_sub_quadOverLin {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    parallelSum A B = A - A * (A + B)⁻¹ * A := by
  let _ : Invertible (A + B) := (hA.add hB).isUnit.invertible
  calc parallelSum A B
      = A * (A + B)⁻¹ * ((A + B) - A) := by rw [parallelSum_def, add_sub_cancel_left]
    _ = A * ((A + B)⁻¹ * (A + B)) - A * (A + B)⁻¹ * A := by
          rw [Matrix.mul_sub, Matrix.mul_assoc A (A + B)⁻¹ (A + B)]
    _ = A - A * (A + B)⁻¹ * A := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]

/-- Loewner monotonicity of the parallel sum on positive definite matrices:
if `0 < A₁ ≤ A₂` and `0 < B₁ ≤ B₂`, then `parallelSum A₁ B₁ ≤ parallelSum A₂ B₂`. -/
theorem PosDef.parallelSum_mono {A₁ A₂ B₁ B₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef) (hB₁ : B₁.PosDef)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : parallelSum A₁ B₁ ≤ parallelSum A₂ B₂ := by
  have hA₂ : A₂.PosDef := by
    simpa only [add_sub_cancel] using hA₁.add_posSemidef (Matrix.le_iff.mp hA)
  have hB₂ : B₂.PosDef := by
    simpa only [add_sub_cancel] using hB₁.add_posSemidef (Matrix.le_iff.mp hB)
  rw [hA₁.parallelSum_eq_inv_add_inv hB₁, hA₂.parallelSum_eq_inv_add_inv hB₂]
  exact (hA₂.add_inv_posDef hB₂).inv_le_inv
    (add_le_add (hA₁.inv_le_inv hA) (hB₁.inv_le_inv hB))

/-- Joint Loewner superadditivity of the parallel sum on positive definite matrices:
`parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂)`. -/
theorem PosDef.parallelSum_add_parallelSum_le {A₁ A₂ B₁ B₂ : Matrix n n 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    parallelSum A₁ B₁ + parallelSum A₂ B₂ ≤ parallelSum (A₁ + A₂) (B₁ + B₂) := by
  have hA12 : (A₁ + A₂).PosDef := hA₁.add hA₂
  rw [hA₁.parallelSum_eq_sub_quadOverLin hB₁, hA₂.parallelSum_eq_sub_quadOverLin hB₂,
    hA12.parallelSum_eq_sub_quadOverLin (hB₁.add hB₂)]
  have hk := quadOverLin_univ_sum_le ![A₁, A₂] (Y := ![A₁ + B₁, A₂ + B₂])
    (fun k ↦ by fin_cases k; exacts [hA₁.add hB₁, hA₂.add hB₂])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    quadOverLin_def, hA₁.isHermitian.eq, hA₂.isHermitian.eq, hA12.isHermitian.eq] at hk
  rw [show A₁ + B₁ + (A₂ + B₂) = A₁ + A₂ + (B₁ + B₂) by abel] at hk
  rw [show A₁ - A₁ * (A₁ + B₁)⁻¹ * A₁ + (A₂ - A₂ * (A₂ + B₂)⁻¹ * A₂) =
    (A₁ + A₂) - (A₁ * (A₁ + B₁)⁻¹ * A₁ + A₂ * (A₂ + B₂)⁻¹ * A₂) by abel]
  exact sub_le_sub_left hk (A₁ + A₂)

/-- Joint Loewner concavity of `(A, B) ↦ parallelSum A B` on `{A | A.PosDef} ×ˢ {B | B.PosDef}`. -/
theorem concaveOn_parallelSum :
    ConcaveOn ℝ ({A : Matrix n n 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
      (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ parallelSum p.1 p.2) := by
  refine ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef, ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha0
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb0
  · obtain rfl : a = 1 := by linarith
    simp
  have hhom : ∀ {c : ℝ}, 0 < c → ∀ X Y : Matrix n n 𝕜,
      parallelSum (c • X) (c • Y) = c • parallelSum X Y := fun {c} hc X Y ↦ by
    rw [parallelSum_def, parallelSum_def, ← smul_add, inv_real_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', mul_one]
  calc a • parallelSum A₁ B₁ + b • parallelSum A₂ B₂
      = parallelSum (a • A₁) (a • B₁) + parallelSum (b • A₂) (b • B₂) := by rw [hhom ha0, hhom hb0]
    _ ≤ parallelSum (a • A₁ + b • A₂) (a • B₁ + b • B₂) :=
          PosDef.parallelSum_add_parallelSum_le (hA₁.smul ha0) (hA₂.smul hb0)
            (hB₁.smul ha0) (hB₂.smul hb0)

private lemma re_inner_hermitian_add_self {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    (v u : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪v + u, M.toEuclideanLin (v + u)⟫_𝕜 =
      RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 + 2 * RCLike.re ⟪u, M.toEuclideanLin v⟫_𝕜 +
        RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 := by
  have hsymm : RCLike.re ⟪v, M.toEuclideanLin u⟫_𝕜 = RCLike.re ⟪u, M.toEuclideanLin v⟫_𝕜 := by
    have hadj : ⟪v, M.toEuclideanLin u⟫_𝕜 = ⟪M.toEuclideanLin v, u⟫_𝕜 := by
      conv_rhs =>
        rw [← hM.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj, ← RCLike.conj_re, inner_conj_symm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add, map_add, hsymm]
  ring

private lemma posSemidef_re_inner_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    (u : EuclideanSpace 𝕜 n) : 0 ≤ RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 := by
  have heq : ⟪u, M.toEuclideanLin u⟫_𝕜 = star u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact heq ▸ hM.re_dotProduct_nonneg u.ofLp

private lemma toEuclideanLin_mul_apply (P Q : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    P.toEuclideanLin (Q.toEuclideanLin x) = (P * Q).toEuclideanLin x := by
  simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

/-- Exact attainment of the Anderson–Duffin variational infimum at
`y_* = (A + B)⁻¹ B x` and `z_* = (A + B)⁻¹ A x`. -/
theorem PosDef.re_inner_parallelSum_eq_add {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (x : EuclideanSpace 𝕜 n) :
    let y₀ : EuclideanSpace 𝕜 n := (A + B)⁻¹.toEuclideanLin (B.toEuclideanLin x)
    let z₀ : EuclideanSpace 𝕜 n := (A + B)⁻¹.toEuclideanLin (A.toEuclideanLin x)
    y₀ + z₀ = x ∧
      RCLike.re ⟪x, (parallelSum A B).toEuclideanLin x⟫_𝕜 =
        RCLike.re ⟪y₀, A.toEuclideanLin y₀⟫_𝕜 + RCLike.re ⟪z₀, B.toEuclideanLin z₀⟫_𝕜 := by
  intro y₀ z₀
  let _ : Invertible (A + B) := (hA.add hB).isUnit.invertible
  have hyz₀ : y₀ + z₀ = x := by
    calc y₀ + z₀ = (A + B)⁻¹.toEuclideanLin (B.toEuclideanLin x + A.toEuclideanLin x) := by
          rw [map_add]
      _ = (A + B)⁻¹.toEuclideanLin ((A + B).toEuclideanLin x) := by
          congr 1; ext i; simp [toLpLin_apply, add_comm]
      _ = x := by rw [toEuclideanLin_mul_apply, Matrix.inv_mul_of_invertible]; ext i; simp
  have hAy₀ : A.toEuclideanLin y₀ = (parallelSum A B).toEuclideanLin x := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, parallelSum_def]
  have hBz₀ : B.toEuclideanLin z₀ = (parallelSum A B).toEuclideanLin x := by
    rw [hA.parallelSum_comm hB, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      parallelSum_def, add_comm A B]
  exact ⟨hyz₀, by rw [hAy₀, hBz₀, ← map_add, ← inner_add_left, hyz₀]⟩

/-- Anderson–Duffin variational inequality: for positive definite `A, B` and any Euclidean splitting
`y + z = x`, `Re ⟪x, (parallelSum A B) x⟫ ≤ Re ⟪y, A y⟫ + Re ⟪z, B z⟫`. -/
theorem PosDef.re_inner_parallelSum_le_add {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (x y z : EuclideanSpace 𝕜 n) (hxyz : y + z = x) :
    RCLike.re ⟪x, (parallelSum A B).toEuclideanLin x⟫_𝕜 ≤
      RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 + RCLike.re ⟪z, B.toEuclideanLin z⟫_𝕜 := by
  let y₀ : EuclideanSpace 𝕜 n := (A + B)⁻¹.toEuclideanLin (B.toEuclideanLin x)
  let z₀ : EuclideanSpace 𝕜 n := (A + B)⁻¹.toEuclideanLin (A.toEuclideanLin x)
  obtain ⟨hyz₀, -⟩ := hA.re_inner_parallelSum_eq_add hB x
  have hAy₀ : A.toEuclideanLin y₀ = (parallelSum A B).toEuclideanLin x := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, parallelSum_def]
  have hBz₀ : B.toEuclideanLin z₀ = (parallelSum A B).toEuclideanLin x := by
    rw [hA.parallelSum_comm hB, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      parallelSum_def, add_comm A B]
  let u : EuclideanSpace 𝕜 n := y - y₀
  have hy_eq : y = y₀ + u := (add_sub_cancel y₀ y).symm
  have hz_eq : z = z₀ + (-u) := by
    rw [eq_sub_of_add_eq' hxyz, ← hyz₀, hy_eq]; abel
  rw [hy_eq, hz_eq, re_inner_hermitian_add_self hA.isHermitian y₀ u,
    re_inner_hermitian_add_self hB.isHermitian z₀ (-u), hAy₀, hBz₀]
  have hneg : RCLike.re ⟪-u, (parallelSum A B).toEuclideanLin x⟫_𝕜 =
      -RCLike.re ⟪u, (parallelSum A B).toEuclideanLin x⟫_𝕜 := by rw [inner_neg_left, map_neg]
  have hquad_neg : RCLike.re ⟪-u, B.toEuclideanLin (-u)⟫_𝕜 =
      RCLike.re ⟪u, B.toEuclideanLin u⟫_𝕜 := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hsum_base : RCLike.re ⟪y₀, (parallelSum A B).toEuclideanLin x⟫_𝕜 +
        RCLike.re ⟪z₀, (parallelSum A B).toEuclideanLin x⟫_𝕜 =
      RCLike.re ⟪x, (parallelSum A B).toEuclideanLin x⟫_𝕜 := by
    rw [← map_add, ← inner_add_left, hyz₀]
  linarith [posSemidef_re_inner_nonneg hA.posSemidef u, posSemidef_re_inner_nonneg hB.posSemidef u]

/-- `IsLeast` formulation of the Anderson–Duffin variational characterization of the parallel sum.
-/
theorem PosDef.isLeast_re_inner_parallelSum {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (x : EuclideanSpace 𝕜 n) :
    IsLeast
      {r : ℝ | ∃ y z : EuclideanSpace 𝕜 n, y + z = x ∧
        r = RCLike.re ⟪y, A.toEuclideanLin y⟫_𝕜 + RCLike.re ⟪z, B.toEuclideanLin z⟫_𝕜}
      (RCLike.re ⟪x, (parallelSum A B).toEuclideanLin x⟫_𝕜) := by
  obtain ⟨hyz, heq⟩ := hA.re_inner_parallelSum_eq_add hB x
  exact ⟨⟨_, _, hyz, heq⟩,
    fun _ ⟨y, z, hyz', hr⟩ ↦ hr ▸ hA.re_inner_parallelSum_le_add hB x y z hyz'⟩

/-- Arithmetic–geometric operator mean inequality on positive definite matrices:
`TauCeti.geometricMean A B ≤ (1 / 2 : ℝ) • (A + B)`. -/
theorem PosDef.geometricMean_le_half_smul_add {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    TauCeti.geometricMean A B ≤ (1 / 2 : ℝ) • (A + B) := by
  have h2 := TauCeti.geometricMean_add_geometricMean_le (a := A) (b := B)
    hA.isStrictlyPositive hB.posSemidef.nonneg
  have hsmul := smul_le_smul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2)
  rwa [← two_smul ℝ (TauCeti.geometricMean A B), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hsmul

/-- Harmonic–geometric operator mean inequality on positive definite matrices:
`(2 : ℝ) • parallelSum A B ≤ TauCeti.geometricMean A B`. -/
theorem PosDef.two_smul_parallelSum_le_geometricMean {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    (2 : ℝ) • parallelSum A B ≤ TauCeti.geometricMean A B := by
  have hG : (TauCeti.geometricMean A B).PosDef :=
    isStrictlyPositive_iff_posDef.mp
      ((TauCeti.isStrictlyPositive_geometricMean_iff hA.isStrictlyPositive).mpr
        hB.isStrictlyPositive)
  have hinv_eq : TauCeti.geometricMean A⁻¹ B⁻¹ = (TauCeti.geometricMean A B)⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      TauCeti.geometricMean_ringInverse_ringInverse (a := A) (b := B)
        hA.isStrictlyPositive hB.isStrictlyPositive
  have hag : (TauCeti.geometricMean A B)⁻¹ ≤ (1 / 2 : ℝ) • (A⁻¹ + B⁻¹) :=
    hinv_eq ▸ hA.inv.geometricMean_le_half_smul_add hB.inv
  have hinv_anti := hG.inv.inv_le_inv hag
  let _ : Invertible (TauCeti.geometricMean A B) := hG.isUnit.invertible
  rwa [Matrix.inv_inv_of_invertible, inv_real_smul, one_div, inv_inv,
    ← hA.parallelSum_eq_inv_add_inv hB] at hinv_anti

end ParallelSumMeans

end Matrix
