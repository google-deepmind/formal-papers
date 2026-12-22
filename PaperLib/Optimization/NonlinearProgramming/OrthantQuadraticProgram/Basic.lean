module

public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Orthant-Constrained Positive-Definite Quadratic Programming

This module develops the finite-dimensional theory of strictly convex quadratic programming over a
shifted upper orthant `{x : ι → ℝ | ∀ i, a i ≤ x i}` with respect to the inverse `S⁻¹` of a
positive-definite matrix `S : Matrix ι ι ℝ` (Savage 1962; Hashorva 2005):

1. **Shifted upper orthants and matrix quadratic forms**:
   `PaperLib.OrthantQuadraticProgram.upperOrthant`, `PaperLib.OrthantQuadraticProgram.quadForm`,
   convexity, closedness, symmetric parallelogram / Taylor identities (`quadForm_add`,
   `quadForm_sub_eq`), and positive-definite positivity and strict convexity.
2. **Global minimizer existence, uniqueness, and KKT characterization**:
   `PaperLib.OrthantQuadraticProgram.IsOrthantQPMinimizer`,
   `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer`, global unique solvability
   (`existsUnique_isOrthantQPMinimizer`), and the 3-way equivalence between global optimality,
   the Stampacchia variational inequality, and Karush–Kuhn–Tucker complementarity
   (`isOrthantQPMinimizer_iff_variational`, `isOrthantQPMinimizer_iff_kkt`).
3. **Minimal active index set and block Schur reduction**:
   `PaperLib.OrthantQuadraticProgram.activeSet`, active coordinate equality
   (`orthantQPMinimizer_eq_of_mem_activeSet`), nonemptiness and positive minimum value when
   `∃ i, 0 < a i`, principal block multiplier positivity (`mulVec_inv_activeSet_eq`,
   `mulVec_inv_activeSet_pos`), dual Schur-complement formulas for inactive coordinates
   (`orthantQPMinimizer_compl_eq_submatrix`, `orthantQPMinimizer_compl_eq_neg_inv`), universal
   linear and quadratic reductions (`dotProduct_inv_mulVec_orthantQPMinimizer`,
   `quadForm_inv_orthantQPMinimizer_eq`, `quadForm_inv_smul_orthantQPMinimizer_add`), unique
   active-set certification (`eq_orthantQPMinimizer_and_activeSet_of_block`), and Savage's
   interior positivity criterion (`forall_pos_inv_mulVec_iff`).
4. **Complementary minor determinants, block Cholesky decoupling, and correlation cardinality**:
   Jacobi–Schur determinant identity `det_mul_det_inv_compl_eq_det_submatrix`, block Gram-factor
   decoupling `transpose_submatrix_mul_self_eq_inv_submatrix_iff` and `(C⁻¹)_JJ = C_JJ⁻¹`, and the
   constant-threshold active-set cardinality bound `two_le_card_activeSet_of_isStandardized`.

## Main declarations

* `PaperLib.OrthantQuadraticProgram.upperOrthant`: shifted upper orthant
  `{x : ι → ℝ | ∀ i, a i ≤ x i}`.
* `PaperLib.OrthantQuadraticProgram.quadForm`: matrix quadratic form `x ⬝ᵥ (M *ᵥ x)`.
* `PaperLib.OrthantQuadraticProgram.IsOrthantQPMinimizer`: global minimizer predicate of
  `quadForm S⁻¹` on `upperOrthant a`.
* `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer`: unique minimizer `aBar` when `S.PosDef`
  (and `a` otherwise).
* `PaperLib.OrthantQuadraticProgram.existsUnique_isOrthantQPMinimizer`,
  `PaperLib.OrthantQuadraticProgram.isOrthantQPMinimizer_iff_variational`,
  `PaperLib.OrthantQuadraticProgram.isOrthantQPMinimizer_iff_kkt`: existence, uniqueness,
  variational inequality, and KKT complementarity equivalence.
* `PaperLib.OrthantQuadraticProgram.activeSet`: minimal active set
  `{i | 0 < (S⁻¹ *ᵥ aBar) i}`.
* `PaperLib.OrthantQuadraticProgram.mulVec_inv_activeSet_eq`,
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer_compl_eq_submatrix`,
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer_compl_eq_neg_inv`,
  `PaperLib.OrthantQuadraticProgram.dotProduct_inv_mulVec_orthantQPMinimizer`,
  `PaperLib.OrthantQuadraticProgram.quadForm_inv_orthantQPMinimizer_eq`: block Schur identities
  and linear / quadratic active-set reductions.
* `PaperLib.OrthantQuadraticProgram.eq_orthantQPMinimizer_and_activeSet_of_block`,
  `PaperLib.OrthantQuadraticProgram.forall_pos_inv_mulVec_iff`: unique certification of
  `(activeSet, aBar)` and Savage's interior regime characterization.
* `PaperLib.OrthantQuadraticProgram.det_mul_det_inv_compl_eq_det_submatrix`,
  `PaperLib.OrthantQuadraticProgram.transpose_submatrix_mul_self_eq_inv_submatrix_iff`,
  `PaperLib.OrthantQuadraticProgram.inv_submatrix_eq_of_submatrix_eq_zero`,
  `PaperLib.OrthantQuadraticProgram.two_le_card_activeSet_of_isStandardized`: complementary
  minor determinant identity, block Gram-factor decoupling, and correlation active-set cardinality
  bound.
-/

public section

open Matrix Set

namespace PaperLib.OrthantQuadraticProgram

/-! ### 1. Shifted upper orthant and matrix quadratic form -/

section UpperOrthant

variable {ι : Type*}

/-- The shifted upper orthant `{x : ι → ℝ | ∀ i, a i ≤ x i}` at threshold vector `a`. -/
@[expose]
def upperOrthant (a : ι → ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, a i ≤ x i}

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.upperOrthant`. -/
theorem upperOrthant_def (a : ι → ℝ) :
    upperOrthant a = {x : ι → ℝ | ∀ i, a i ≤ x i} :=
  rfl

@[simp, grind =]
theorem mem_upperOrthant {a x : ι → ℝ} :
    x ∈ upperOrthant a ↔ ∀ i, a i ≤ x i :=
  Iff.rfl

/-- The threshold vector `a` belongs to `upperOrthant a`. -/
theorem self_mem_upperOrthant (a : ι → ℝ) : a ∈ upperOrthant a :=
  fun _ ↦ le_rfl

/-- Every shifted upper orthant `upperOrthant a` is nonempty. -/
theorem nonempty_upperOrthant (a : ι → ℝ) : (upperOrthant a).Nonempty :=
  ⟨a, self_mem_upperOrthant a⟩

/-- The shifted upper orthant `upperOrthant a` is convex. -/
theorem convex_upperOrthant (a : ι → ℝ) : Convex ℝ (upperOrthant a) := by
  intro x hx y hy u v hu hv huv i
  calc a i = (u + v) * a i := by rw [huv, one_mul]
    _ = u * a i + v * a i := add_mul u v (a i)
    _ ≤ u * x i + v * y i := add_le_add (mul_le_mul_of_nonneg_left (hx i) hu)
        (mul_le_mul_of_nonneg_left (hy i) hv)

/-- The shifted upper orthant `upperOrthant a` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_upperOrthant (a : ι → ℝ) : IsClosed (upperOrthant a) := by
  have heq : upperOrthant a = ⋂ i : ι, {x : ι → ℝ | a i ≤ x i} := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

end UpperOrthant

section QuadForm

variable {ι : Type*} [Fintype ι]

/-- The real quadratic form `x ⬝ᵥ (M *ᵥ x)` associated with a square matrix `M`. -/
@[expose]
def quadForm (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x)

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.quadForm`. -/
theorem quadForm_def (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x = x ⬝ᵥ (M *ᵥ x) :=
  rfl

/-- Coordinate evaluation formula for `PaperLib.OrthantQuadraticProgram.quadForm`. -/
@[grind =]
theorem quadForm_apply (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadForm M x = x ⬝ᵥ (M *ᵥ x) :=
  rfl

/-- Every matrix quadratic form vanishes at `0`. -/
@[simp, grind =]
theorem quadForm_zero (M : Matrix ι ι ℝ) : quadForm M 0 = 0 := by
  simp [quadForm]

/-- Every matrix quadratic form is even: `quadForm M (-x) = quadForm M x`. -/
@[simp, grind =]
theorem quadForm_neg (M : Matrix ι ι ℝ) (x : ι → ℝ) : quadForm M (-x) = quadForm M x := by
  simp [quadForm, mulVec_neg]

/-- Every matrix quadratic form is homogeneous of degree `2`. -/
theorem quadForm_smul (M : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  simp only [quadForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma dotProduct_mulVec_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

/-- Symmetric expansion of `quadForm M (x + y)` for a symmetric matrix `M`. -/
theorem quadForm_add {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    quadForm M (x + y) = quadForm M x + 2 * (y ⬝ᵥ (M *ᵥ x)) + quadForm M y := by
  simp only [quadForm, mulVec_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_symm hM x y]
  ring

/-- Second-order Taylor difference identity for `quadForm M` when `M` is symmetric. -/
theorem quadForm_sub_eq {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) :
    quadForm M y - quadForm M x = 2 * ((y - x) ⬝ᵥ (M *ᵥ x)) + quadForm M (y - x) := by
  have hy : y = x + (y - x) := (add_sub_cancel x y).symm
  conv_lhs => rw [hy, quadForm_add hM x (y - x)]
  ring

/-- Continuity of `quadForm M` on `ι → ℝ`. -/
theorem continuous_quadForm (M : Matrix ι ι ℝ) : Continuous (quadForm M) := by
  unfold quadForm
  fun_prop

/-- Nonnegativity of `quadForm M` when `M` is positive definite. -/
theorem quadForm_nonneg_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : ι → ℝ) :
    0 ≤ quadForm M x := by
  simpa [quadForm] using hM.posSemidef.dotProduct_mulVec_nonneg x

/-- Strict positivity of `quadForm M x` for `x ≠ 0` when `M` is positive definite. -/
theorem quadForm_pos_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quadForm M x := by
  simpa [quadForm] using hM.dotProduct_mulVec_pos hx

/-- `quadForm M x = 0 ↔ x = 0` when `M` is positive definite. -/
theorem quadForm_eq_zero_iff_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : ι → ℝ} :
    quadForm M x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (quadForm_pos_of_posDef hM hx).ne' h

/-- Strict convexity of `quadForm M` on any convex set when `M` is positive definite. -/
theorem strictConvexOn_quadForm_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {s : Set (ι → ℝ)}
    (hs : Convex ℝ s) : StrictConvexOn ℝ s (quadForm M) := by
  have hsymm : M.IsSymm := isHermitian_iff_isSymm.mp hM.isHermitian
  refine ⟨hs, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y = x + b • (y - x) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']
    ring
  have hdiff : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hqpos : 0 < quadForm M (y - x) := quadForm_pos_of_posDef hM hdiff
  have hexp : a * quadForm M x + b * quadForm M y - quadForm M (a • x + b • y) =
      a * b * quadForm M (y - x) := by
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    have hqy : quadForm M y = quadForm M x + 2 * ((y - x) ⬝ᵥ (M *ᵥ x)) + quadForm M (y - x) := by
      linarith [quadForm_sub_eq hsymm x y]
    rw [hcomb, quadForm_add hsymm x (b • (y - x)), smul_dotProduct, quadForm_smul, ha', hqy]
    simp only [smul_eq_mul]
    ring
  have hab_pos : 0 < a * b * quadForm M (y - x) := mul_pos (mul_pos ha hb) hqpos
  simp only [smul_eq_mul]
  linarith

end QuadForm

/-! ### 2. Existence, uniqueness, and KKT characterization of the global minimizer -/

section Minimizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `IsOrthantQPMinimizer S a x` asserts that `x` globally minimizes `quadForm S⁻¹` over the
shifted upper orthant `upperOrthant a`. -/
@[expose]
def IsOrthantQPMinimizer (S : Matrix ι ι ℝ) (a x : ι → ℝ) : Prop :=
  x ∈ upperOrthant a ∧ ∀ y ∈ upperOrthant a, quadForm S⁻¹ x ≤ quadForm S⁻¹ y

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.IsOrthantQPMinimizer`. -/
theorem isOrthantQPMinimizer_def (S : Matrix ι ι ℝ) (a x : ι → ℝ) :
    IsOrthantQPMinimizer S a x ↔
      x ∈ upperOrthant a ∧ ∀ y ∈ upperOrthant a, quadForm S⁻¹ x ≤ quadForm S⁻¹ y :=
  Iff.rfl

@[grind =]
theorem isOrthantQPMinimizer_iff {S : Matrix ι ι ℝ} {a x : ι → ℝ} :
    IsOrthantQPMinimizer S a x ↔
      x ∈ upperOrthant a ∧ ∀ y ∈ upperOrthant a, quadForm S⁻¹ x ≤ quadForm S⁻¹ y :=
  Iff.rfl

/-- Equivalence between global orthant minimization and the Stampacchia variational inequality when
`S` is positive definite. -/
theorem isOrthantQPMinimizer_iff_variational {S : Matrix ι ι ℝ} (hS : S.PosDef) {a x : ι → ℝ} :
    IsOrthantQPMinimizer S a x ↔
      x ∈ upperOrthant a ∧ ∀ y ∈ upperOrthant a, 0 ≤ (y - x) ⬝ᵥ (S⁻¹ *ᵥ x) := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hsymm : S⁻¹.IsSymm := isHermitian_iff_isSymm.mp hinv.isHermitian
  refine ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩, fun ⟨hx, hvi⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    set d := -((y - x) ⬝ᵥ (S⁻¹ *ᵥ x))
    have hd : 0 < d := neg_pos.mpr hlt
    set q := quadForm S⁻¹ (y - x)
    have hq_nonneg : 0 ≤ q := quadForm_nonneg_of_posDef hinv (y - x)
    set t := min (1 / 2) (d / (q + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hd (by linarith))
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_bound : t * (q + 1) ≤ d := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hmem : (1 - t) • x + t • y ∈ upperOrthant a :=
      convex_upperOrthant a hx hy (by linarith) ht_pos.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hle := hmin ((1 - t) • x + t • y) hmem
    rw [hcomb, quadForm_add hsymm x (t • (y - x)), smul_dotProduct, quadForm_smul] at hle
    simp only [smul_eq_mul] at hle
    have hlin : (y - x) ⬝ᵥ (S⁻¹ *ᵥ x) = -d := by ring
    change quadForm S⁻¹ x ≤ quadForm S⁻¹ x + 2 * (t * ((y - x) ⬝ᵥ (S⁻¹ *ᵥ x))) + t ^ 2 * q at hle
    rw [hlin] at hle
    nlinarith
  · have hsub := quadForm_sub_eq hsymm x y
    linarith [hvi y hy, quadForm_nonneg_of_posDef hinv (y - x)]

/-- Equivalence between global orthant minimization and the Karush–Kuhn–Tucker complementarity
conditions when `S` is positive definite. -/
theorem isOrthantQPMinimizer_iff_kkt {S : Matrix ι ι ℝ} (hS : S.PosDef) {a x : ι → ℝ} :
    IsOrthantQPMinimizer S a x ↔
      (∀ i, a i ≤ x i) ∧ (∀ i, 0 ≤ (S⁻¹ *ᵥ x) i) ∧ ∀ i, (x i - a i) * (S⁻¹ *ᵥ x) i = 0 := by
  rw [isOrthantQPMinimizer_iff_variational hS]
  refine ⟨fun ⟨hx, hvi⟩ ↦ ?_, fun ⟨hx, hdual, hcomp⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  · have hdual : ∀ i, 0 ≤ (S⁻¹ *ᵥ x) i := fun i ↦ by
      have hmem : x + Pi.single i 1 ∈ upperOrthant a := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa using le_add_of_le_of_nonneg (hx j) zero_le_one
        · simpa [Pi.single_eq_of_ne hji] using hx j
      simpa [add_sub_cancel_left] using hvi (x + Pi.single i 1) hmem
    refine ⟨hx, hdual, fun i ↦ ?_⟩
    have hge : 0 ≤ (x i - a i) * (S⁻¹ *ᵥ x) i := mul_nonneg (sub_nonneg.mpr (hx i)) (hdual i)
    let y : ι → ℝ := Function.update x i (a i)
    have hy : y ∈ upperOrthant a := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [y]
      · simpa [y, hji] using hx j
    have hysub : y - x = Pi.single i (a i - x i) := by
      ext j; by_cases hji : j = i <;> simp [y, hji]
    have hle' := hvi y hy
    rw [hysub, single_dotProduct] at hle'
    linarith
  · rw [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hdecomp : (y i - x i) * (S⁻¹ *ᵥ x) i =
        (y i - a i) * (S⁻¹ *ᵥ x) i - (x i - a i) * (S⁻¹ *ᵥ x) i := by ring
    rw [Pi.sub_apply, hdecomp, hcomp i, sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (hy i)) (hdual i)

/-- Uniqueness of the orthant quadratic-programming minimizer when `S` is positive definite. -/
theorem eq_of_isOrthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef) {a x₁ x₂ : ι → ℝ}
    (hx₁ : IsOrthantQPMinimizer S a x₁) (hx₂ : IsOrthantQPMinimizer S a x₂) : x₁ = x₂ := by
  have hinv : S⁻¹.PosDef := hS.inv
  have hsymm : S⁻¹.IsSymm := isHermitian_iff_isSymm.mp hinv.isHermitian
  have hsub := quadForm_sub_eq hsymm x₁ x₂
  have hzero : quadForm S⁻¹ (x₂ - x₁) = 0 := by
    linarith [hx₂.2 x₁ hx₁.1, ((isOrthantQPMinimizer_iff_variational hS).mp hx₁).2 x₂ hx₂.1,
      quadForm_nonneg_of_posDef hinv (x₂ - x₁)]
  exact (sub_eq_zero.mp ((quadForm_eq_zero_iff_of_posDef hinv).mp hzero)).symm

private lemma sq_apply_le_diag_mul_quadForm_inv {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : ι → ℝ) (i : ι) :
    (x i) ^ 2 ≤ S i i * quadForm S⁻¹ x := by
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let _ := hS.isUnit.invertible
  set u : ι → ℝ := S⁻¹ *ᵥ x
  have hSu : S *ᵥ u = x := by simp [u]
  have hquad_u : quadForm S u = quadForm S⁻¹ x := by
    simp only [quadForm, hSu]; exact dotProduct_comm u x
  have he : quadForm S (Pi.single i 1) = S i i := by simp [quadForm]
  have hdiag : 0 < S i i := by
    simpa [he] using quadForm_pos_of_posDef hS
      (fun h0 ↦ by simpa using congrFun h0 i : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0)
  have hnonneg := quadForm_nonneg_of_posDef hS ((x i / S i i) • Pi.single i 1 + -u)
  rw [quadForm_add hsymm, quadForm_smul, he, quadForm_neg, hquad_u] at hnonneg
  have hdot : (-u) ⬝ᵥ (S *ᵥ ((x i / S i i) • Pi.single i 1)) = -(x i ^ 2 / S i i) := by
    rw [dotProduct_mulVec_symm hsymm, mulVec_neg, hSu, dotProduct_neg, smul_dotProduct,
      single_dotProduct]
    simp only [smul_eq_mul, one_mul]; ring
  rw [hdot] at hnonneg
  have hmul := mul_le_mul_of_nonneg_left hnonneg hdiag.le
  have hne : S i i ≠ 0 := hdiag.ne'
  have hsimp : S i i * ((x i / S i i) ^ 2 * S i i + 2 * -(x i ^ 2 / S i i) + quadForm S⁻¹ x) =
      S i i * quadForm S⁻¹ x - x i ^ 2 := by field_simp; ring
  linarith

/-- Existence and uniqueness of the global minimizer of `quadForm S⁻¹` over `upperOrthant a` for
any positive-definite matrix `S`. -/
theorem existsUnique_isOrthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ) :
    ∃! x, IsOrthantQPMinimizer S a x := by
  let Kset : Set (ι → ℝ) := upperOrthant a ∩ {x | quadForm S⁻¹ x ≤ quadForm S⁻¹ a}
  have haK : a ∈ Kset := ⟨self_mem_upperOrthant a, Set.mem_ofPred.mpr le_rfl⟩
  have hK_closed : IsClosed Kset :=
    (isClosed_upperOrthant a).inter (isClosed_le (continuous_quadForm S⁻¹) continuous_const)
  have hK_bdd : Bornology.IsBounded Kset := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨∑ i : ι, Real.sqrt (S i i * quadForm S⁻¹ a), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    intro i
    have hdiag : 0 ≤ S i i := by
      simpa [quadForm] using quadForm_nonneg_of_posDef hS (Pi.single i 1)
    have hsq : |x i| ≤ Real.sqrt (S i i * quadForm S⁻¹ a) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ((sq_apply_le_diag_mul_quadForm_inv hS x i).trans
        (mul_le_mul_of_nonneg_left hx.2 hdiag))
    exact hsq.trans (Finset.single_le_sum (f := fun j ↦ Real.sqrt (S j j * quadForm S⁻¹ a))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ i))
  have hK_compact : IsCompact Kset := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    hK_compact.exists_isMinOn ⟨a, haK⟩ (continuous_quadForm S⁻¹).continuousOn
  have hx₀ : IsOrthantQPMinimizer S a x₀ := by
    refine ⟨hx₀K.1, fun y hy ↦ ?_⟩
    by_cases hyK : quadForm S⁻¹ y ≤ quadForm S⁻¹ a
    · exact hx₀_min ⟨hy, hyK⟩
    · exact hx₀K.2.trans (le_of_not_ge hyK)
  exact ⟨x₀, hx₀, fun y hy ↦ eq_of_isOrthantQPMinimizer hS hy hx₀⟩

/-- The unique global minimizer `aBar` of `quadForm S⁻¹` over `upperOrthant a` when `S` is
positive definite, defaulting to `a` when `¬ S.PosDef`. -/
noncomputable def orthantQPMinimizer (S : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ := by
  classical
  exact if hS : S.PosDef then (existsUnique_isOrthantQPMinimizer hS a).choose else a

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer`. -/
theorem orthantQPMinimizer_def (S : Matrix ι ι ℝ) (a : ι → ℝ) :
    orthantQPMinimizer S a = by
      classical
      exact if hS : S.PosDef then (existsUnique_isOrthantQPMinimizer hS a).choose else a := by
  rfl

/-- `orthantQPMinimizer S a` satisfies `IsOrthantQPMinimizer S a` whenever `S.PosDef`. -/
theorem isOrthantQPMinimizer_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ) :
    IsOrthantQPMinimizer S a (orthantQPMinimizer S a) := by
  classical
  simpa [orthantQPMinimizer, hS] using (existsUnique_isOrthantQPMinimizer hS a).choose_spec.1

/-- `x` minimizes `quadForm S⁻¹` on `upperOrthant a` iff `x = orthantQPMinimizer S a`. -/
theorem eq_orthantQPMinimizer_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) {a x : ι → ℝ} :
    IsOrthantQPMinimizer S a x ↔ x = orthantQPMinimizer S a :=
  ⟨fun hx ↦ eq_of_isOrthantQPMinimizer hS hx (isOrthantQPMinimizer_orthantQPMinimizer hS a),
    fun h ↦ h ▸ isOrthantQPMinimizer_orthantQPMinimizer hS a⟩

/-- Uniqueness helper: any minimizer equals `orthantQPMinimizer S a`. -/
theorem eq_orthantQPMinimizer_of_isOrthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a x : ι → ℝ} (hx : IsOrthantQPMinimizer S a x) : x = orthantQPMinimizer S a :=
  (eq_orthantQPMinimizer_iff hS).mp hx

/-- Coordinatewise feasibility `a i ≤ orthantQPMinimizer S a i`. -/
theorem le_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ) (i : ι) :
    a i ≤ orthantQPMinimizer S a i :=
  (isOrthantQPMinimizer_orthantQPMinimizer hS a).1 i

/-- Dual nonnegativity `0 ≤ (S⁻¹ *ᵥ orthantQPMinimizer S a) i` for every coordinate `i`. -/
theorem inv_mulVec_orthantQPMinimizer_nonneg {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (i : ι) : 0 ≤ (S⁻¹ *ᵥ orthantQPMinimizer S a) i :=
  ((isOrthantQPMinimizer_iff_kkt hS).mp (isOrthantQPMinimizer_orthantQPMinimizer hS a)).2.1 i

/-- Complementary slackness `(aBar i - a i) * (S⁻¹ *ᵥ aBar) i = 0`. -/
theorem sub_mul_inv_mulVec_orthantQPMinimizer_eq_zero {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a : ι → ℝ) (i : ι) :
    (orthantQPMinimizer S a i - a i) * (S⁻¹ *ᵥ orthantQPMinimizer S a) i = 0 :=
  ((isOrthantQPMinimizer_iff_kkt hS).mp (isOrthantQPMinimizer_orthantQPMinimizer hS a)).2.2 i

/-- Global optimality inequality `quadForm S⁻¹ (orthantQPMinimizer S a) ≤ quadForm S⁻¹ y` for all
`y ∈ upperOrthant a`. -/
theorem quadForm_inv_orthantQPMinimizer_le {S : Matrix ι ι ℝ} (hS : S.PosDef) {a y : ι → ℝ}
    (hy : y ∈ upperOrthant a) :
    quadForm S⁻¹ (orthantQPMinimizer S a) ≤ quadForm S⁻¹ y :=
  (isOrthantQPMinimizer_orthantQPMinimizer hS a).2 y hy

end Minimizer

/-! ### 3. Minimal active index set and block Schur reduction -/

section SubmatrixHelpers

variable {ι : Type*}

/-- Every principal submatrix of a positive-definite matrix indexed by a `Finset` subtype is
positive definite. -/
theorem posDef_submatrix_coe {S : Matrix ι ι ℝ} (hS : S.PosDef) (K : Finset ι) :
    (S.submatrix (↑· : K → ι) (↑· : K → ι)).PosDef :=
  hS.submatrix Subtype.val_injective

/-- Off-diagonal entries of a positive-definite standardized matrix strictly satisfy `|S i j| < 1`
for distinct indices `i ≠ j`. -/
theorem abs_apply_lt_one_of_posDef_isStandardized {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hstd : S.IsStandardized) {i j : ι} (hij : i ≠ j) : |S i j| < 1 := by
  have hsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let f : Fin 2 → ι := ![i, j]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl
  have h2pos : (S.submatrix f f).PosDef := hS.submatrix hf
  have hdet : 0 < (S.submatrix f f).det := h2pos.det_pos
  rw [det_fin_two] at hdet
  simp only [submatrix_apply, f, Matrix.cons_val_zero, Matrix.cons_val_one, hstd i, hstd j,
    hsymm.apply i j, one_mul] at hdet
  have hsq : (S i j) ^ 2 < 1 := by nlinarith
  exact abs_lt.mpr ⟨by nlinarith [hsq], by nlinarith [hsq]⟩

private lemma sum_finset_eq_sum_subtype {K : Finset ι} (f : ι → ℝ) :
    ∑ i ∈ K, f i = ∑ i : K, f i.val := by
  simpa using (Finset.sum_attach K f).symm

end SubmatrixHelpers

section ActiveSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The minimal active index set `{i | 0 < (S⁻¹ *ᵥ orthantQPMinimizer S a) i}` of the orthant
quadratic program for `(S, a)`. -/
noncomputable def activeSet (S : Matrix ι ι ℝ) (a : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < (S⁻¹ *ᵥ orthantQPMinimizer S a) i

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.activeSet`. -/
theorem activeSet_def (S : Matrix ι ι ℝ) (a : ι → ℝ) :
    activeSet S a = Finset.univ.filter fun i ↦ 0 < (S⁻¹ *ᵥ orthantQPMinimizer S a) i := by
  rfl

@[simp, grind =]
theorem mem_activeSet_iff {S : Matrix ι ι ℝ} {a : ι → ℝ} {i : ι} :
    i ∈ activeSet S a ↔ 0 < (S⁻¹ *ᵥ orthantQPMinimizer S a) i := by
  simp [activeSet]

/-- On the minimal active set, the minimizer agrees with the threshold: `aBar i = a i`. -/
theorem orthantQPMinimizer_eq_of_mem_activeSet {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ι → ℝ}
    {i : ι} (hi : i ∈ activeSet S a) : orthantQPMinimizer S a i = a i := by
  have hpos : 0 < (S⁻¹ *ᵥ orthantQPMinimizer S a) i := mem_activeSet_iff.mp hi
  have hcomp := sub_mul_inv_mulVec_orthantQPMinimizer_eq_zero hS a i
  have hsub : orthantQPMinimizer S a i - a i = 0 :=
    (mul_eq_zero.mp hcomp).resolve_right hpos.ne'
  exact sub_eq_zero.mp hsub

/-- Off the minimal active set, the dual multiplier vanishes: `(S⁻¹ *ᵥ aBar) j = 0`. -/
theorem inv_mulVec_orthantQPMinimizer_eq_zero_of_notMem {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a : ι → ℝ} {j : ι} (hj : j ∉ activeSet S a) : (S⁻¹ *ᵥ orthantQPMinimizer S a) j = 0 := by
  have hle : (S⁻¹ *ᵥ orthantQPMinimizer S a) j ≤ 0 :=
    not_lt.mp (by simpa [mem_activeSet_iff] using hj)
  exact le_antisymm hle (inv_mulVec_orthantQPMinimizer_nonneg hS a j)

/-- Whenever `a` has at least one strictly positive coordinate, the minimizer is nonzero and
`quadForm S⁻¹ (orthantQPMinimizer S a) > 0`. -/
theorem quadForm_inv_orthantQPMinimizer_pos_of_exists_pos {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a : ι → ℝ} (ha : ∃ i, 0 < a i) :
    0 < quadForm S⁻¹ (orthantQPMinimizer S a) := by
  obtain ⟨i, hi⟩ := ha
  have hne : orthantQPMinimizer S a ≠ 0 := by
    intro h0
    have hle := le_orthantQPMinimizer hS a i
    rw [h0, Pi.zero_apply] at hle
    linarith
  exact quadForm_pos_of_posDef hS.inv hne

/-- Whenever `a` has at least one strictly positive coordinate, `activeSet S a` is nonempty. -/
theorem activeSet_nonempty_of_exists_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ι → ℝ}
    (ha : ∃ i, 0 < a i) : (activeSet S a).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : S⁻¹ *ᵥ orthantQPMinimizer S a = 0 := by
    ext j
    have hj : j ∉ activeSet S a := by simp [hempty]
    exact inv_mulVec_orthantQPMinimizer_eq_zero_of_notMem hS hj
  have hq := quadForm_inv_orthantQPMinimizer_pos_of_exists_pos hS ha
  rw [quadForm_apply, hzero, dotProduct_zero] at hq
  exact lt_irrefl 0 hq

private lemma sum_activeSet_eq_sum_univ {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (f : ι → ℝ) :
    ∑ j ∈ activeSet S a, f j * (S⁻¹ *ᵥ orthantQPMinimizer S a) j =
      ∑ j : ι, f j * (S⁻¹ *ᵥ orthantQPMinimizer S a) j :=
  Finset.sum_subset (Finset.subset_univ (activeSet S a)) fun j _ hj ↦ by
    rw [inv_mulVec_orthantQPMinimizer_eq_zero_of_notMem hS hj, mul_zero]

/-- On the minimal active set `I = activeSet S a`, the active principal inverse applied to `a_I`
equals the restriction of `S⁻¹ *ᵥ aBar` to `I`. -/
theorem mulVec_inv_activeSet_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (i : activeSet S a) :
    ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
      (a ∘ Subtype.val)) i = (S⁻¹ *ᵥ orthantQPMinimizer S a) i.val := by
  let _ := hS.isUnit.invertible
  have hSv : S *ᵥ (S⁻¹ *ᵥ orthantQPMinimizer S a) = orthantQPMinimizer S a := by simp
  have hblock : S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι) *ᵥ
      ((S⁻¹ *ᵥ orthantQPMinimizer S a) ∘ Subtype.val) = a ∘ Subtype.val := by
    ext k
    calc (S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι) *ᵥ
            ((S⁻¹ *ᵥ orthantQPMinimizer S a) ∘ Subtype.val)) k
        = ∑ j ∈ activeSet S a, S k.val j * (S⁻¹ *ᵥ orthantQPMinimizer S a) j :=
          (sum_finset_eq_sum_subtype (fun j ↦ S k.val j * (S⁻¹ *ᵥ orthantQPMinimizer S a) j)).symm
      _ = ∑ j : ι, S k.val j * (S⁻¹ *ᵥ orthantQPMinimizer S a) j :=
          sum_activeSet_eq_sum_univ hS a (fun j ↦ S k.val j)
      _ = orthantQPMinimizer S a k.val := congrFun hSv k.val
      _ = a k.val := orthantQPMinimizer_eq_of_mem_activeSet hS k.property
  let _ := (posDef_submatrix_coe hS (activeSet S a)).isUnit.invertible
  have hinv := congrArg
    ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ ·) hblock
  simpa [mulVec_mulVec] using congrFun hinv.symm i

/-- Strict coordinatewise positivity `0 < (S_II⁻¹ *ᵥ a_I) i` on the active set `I`. -/
theorem mulVec_inv_activeSet_pos {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (i : activeSet S a) :
    0 < ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
      (a ∘ Subtype.val)) i := by
  rw [mulVec_inv_activeSet_eq hS a i]
  exact mem_activeSet_iff.mp i.property

/-- Inactive-coordinate formula `aBar_J = S_JI *ᵥ (S_II⁻¹ *ᵥ a_I)` on `J = (activeSet S a)ᶜ`. -/
theorem orthantQPMinimizer_compl_eq_submatrix {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (j : ↥(activeSet S a)ᶜ) :
    orthantQPMinimizer S a j.val =
      (S.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : activeSet S a → ι) *ᵥ
        ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
          (a ∘ Subtype.val))) j := by
  let _ := hS.isUnit.invertible
  have hSv : S *ᵥ (S⁻¹ *ᵥ orthantQPMinimizer S a) = orthantQPMinimizer S a := by simp
  have hvec : (S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
      (a ∘ Subtype.val) = (S⁻¹ *ᵥ orthantQPMinimizer S a) ∘ Subtype.val :=
    funext (mulVec_inv_activeSet_eq hS a)
  rw [hvec]
  symm
  calc (S.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : activeSet S a → ι) *ᵥ
          ((S⁻¹ *ᵥ orthantQPMinimizer S a) ∘ Subtype.val)) j
      = ∑ i ∈ activeSet S a, S j.val i * (S⁻¹ *ᵥ orthantQPMinimizer S a) i :=
        (sum_finset_eq_sum_subtype (fun i ↦ S j.val i * (S⁻¹ *ᵥ orthantQPMinimizer S a) i)).symm
    _ = ∑ i : ι, S j.val i * (S⁻¹ *ᵥ orthantQPMinimizer S a) i :=
        sum_activeSet_eq_sum_univ hS a (fun i ↦ S j.val i)
    _ = orthantQPMinimizer S a j.val := congrFun hSv j.val

/-- Dual inactive-coordinate formula `aBar_J = -((S⁻¹)_JJ⁻¹ *ᵥ ((S⁻¹)_JI *ᵥ a_I))` on
`J = (activeSet S a)ᶜ`. -/
theorem orthantQPMinimizer_compl_eq_neg_inv {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (j : ↥(activeSet S a)ᶜ) :
    orthantQPMinimizer S a j.val =
      -((S⁻¹.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : ↥(activeSet S a)ᶜ → ι))⁻¹ *ᵥ
        (S⁻¹.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : activeSet S a → ι) *ᵥ
          (a ∘ Subtype.val))) j := by
  have hzero :
      S⁻¹.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : ↥(activeSet S a)ᶜ → ι) *ᵥ
        (orthantQPMinimizer S a ∘ Subtype.val) +
      S⁻¹.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : activeSet S a → ι) *ᵥ
        (a ∘ Subtype.val) = 0 := by
    ext k
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, submatrix_apply,
      Function.comp_apply]
    rw [← sum_finset_eq_sum_subtype (fun m ↦ S⁻¹ k.val m * orthantQPMinimizer S a m),
      ← sum_finset_eq_sum_subtype (fun m ↦ S⁻¹ k.val m * a m)]
    have hI : ∑ m ∈ activeSet S a, S⁻¹ k.val m * a m =
        ∑ m ∈ activeSet S a, S⁻¹ k.val m * orthantQPMinimizer S a m :=
      Finset.sum_congr rfl fun m hm ↦ by rw [orthantQPMinimizer_eq_of_mem_activeSet hS hm]
    rw [hI, add_comm,
      Finset.sum_add_sum_compl (activeSet S a) (fun m ↦ S⁻¹ k.val m * orthantQPMinimizer S a m)]
    exact inv_mulVec_orthantQPMinimizer_eq_zero_of_notMem hS (Finset.mem_compl.mp k.property)
  let _ := (posDef_submatrix_coe hS.inv (activeSet S a)ᶜ).isUnit.invertible
  have hinv := congrArg
    ((S⁻¹.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : ↥(activeSet S a)ᶜ → ι))⁻¹ *ᵥ ·)
    (eq_neg_of_add_eq_zero_left hzero)
  simpa [mulVec_mulVec, mulVec_neg] using congrFun hinv j

/-- Feasibility bound on the inactive block: `a j ≤ (S_JI *ᵥ (S_II⁻¹ *ᵥ a_I)) j`. -/
theorem le_orthantQPMinimizer_compl {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ)
    (j : ↥(activeSet S a)ᶜ) :
    a j.val ≤
      (S.submatrix (↑· : ↥(activeSet S a)ᶜ → ι) (↑· : activeSet S a → ι) *ᵥ
        ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
          (a ∘ Subtype.val))) j := by
  rw [← orthantQPMinimizer_compl_eq_submatrix hS a j]
  exact le_orthantQPMinimizer hS a j.val

/-- Universal active-set linear reduction: for every `x : ι → ℝ`,
`x ⬝ᵥ (S⁻¹ *ᵥ aBar) = (x ∘ Subtype.val) ⬝ᵥ (S_II⁻¹ *ᵥ (a ∘ Subtype.val))`. -/
theorem dotProduct_inv_mulVec_orthantQPMinimizer {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a x : ι → ℝ) :
    x ⬝ᵥ (S⁻¹ *ᵥ orthantQPMinimizer S a) =
      (x ∘ (↑· : activeSet S a → ι)) ⬝ᵥ
        ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
          (a ∘ (↑· : activeSet S a → ι))) := by
  rw [dotProduct, dotProduct, ← sum_activeSet_eq_sum_univ hS a x, sum_finset_eq_sum_subtype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, mulVec_inv_activeSet_eq hS a i]

/-- Optimal quadratic value identity:
`quadForm S⁻¹ (orthantQPMinimizer S a) = a_I ⬝ᵥ (S_II⁻¹ *ᵥ a_I)`. -/
theorem quadForm_inv_orthantQPMinimizer_eq {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ) :
    quadForm S⁻¹ (orthantQPMinimizer S a) =
      (a ∘ (↑· : activeSet S a → ι)) ⬝ᵥ
        ((S.submatrix (↑· : activeSet S a → ι) (↑· : activeSet S a → ι))⁻¹ *ᵥ
          (a ∘ (↑· : activeSet S a → ι))) := by
  rw [quadForm_apply, dotProduct_inv_mulVec_orthantQPMinimizer hS a (orthantQPMinimizer S a)]
  have heq : orthantQPMinimizer S a ∘ (↑· : activeSet S a → ι) =
      a ∘ (↑· : activeSet S a → ι) :=
    funext fun i ↦ orthantQPMinimizer_eq_of_mem_activeSet hS i.property
  rw [heq]

/-- Quadratic Taylor expansion around `u • aBar` with block-rescaled perturbation `z`, isolating
the linear term strictly onto the active block `activeSet S a`. -/
theorem quadForm_inv_smul_orthantQPMinimizer_add {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a y : ι → ℝ) (u wI wJ : ℝ) :
    let I := activeSet S a
    let z : ι → ℝ := fun i ↦ if i ∈ I then y i / wI else y i / wJ
    quadForm S⁻¹ (u • orthantQPMinimizer S a + z) =
      u ^ 2 * quadForm S⁻¹ (orthantQPMinimizer S a) +
        (2 * u / wI) *
          ((y ∘ (↑· : I → ι)) ⬝ᵥ
            ((S.submatrix (↑· : I → ι) (↑· : I → ι))⁻¹ *ᵥ (a ∘ (↑· : I → ι)))) +
        quadForm S⁻¹ z := by
  intro I z
  have hsymm : S⁻¹.IsSymm := isHermitian_iff_isSymm.mp hS.inv.isHermitian
  rw [quadForm_add hsymm, quadForm_smul, mulVec_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_inv_mulVec_orthantQPMinimizer hS a z]
  have hzI : z ∘ (↑· : I → ι) = (wI⁻¹) • (y ∘ (↑· : I → ι)) := by
    ext i; simp [z, i.property, div_eq_inv_mul]
  rw [hzI, smul_dotProduct, smul_eq_mul]
  ring

/-- Unique active-set certification: if `K : Finset ι` and `x : ι → ℝ` satisfy `x_K = a_K`,
`S_KK⁻¹ *ᵥ a_K > 0`, and `x_{Kᶜ} = S_{Kᶜ K} *ᵥ (S_KK⁻¹ *ᵥ a_K) ≥ a_{Kᶜ}`, then
`x = orthantQPMinimizer S a` and `K = activeSet S a`. -/
theorem eq_orthantQPMinimizer_and_activeSet_of_block {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {a x : ι → ℝ} (K : Finset ι)
    (hxK : ∀ i ∈ K, x i = a i)
    (hpos : ∀ i : K, 0 < ((S.submatrix (↑· : K → ι) (↑· : K → ι))⁻¹ *ᵥ (a ∘ Subtype.val)) i)
    (hxJ : ∀ j : ↥Kᶜ, x j.val =
      (S.submatrix (↑· : ↥Kᶜ → ι) (↑· : K → ι) *ᵥ
        ((S.submatrix (↑· : K → ι) (↑· : K → ι))⁻¹ *ᵥ (a ∘ Subtype.val))) j)
    (hleJ : ∀ j : ↥Kᶜ, a j.val ≤ x j.val) :
    x = orthantQPMinimizer S a ∧ K = activeSet S a := by
  set vK : K → ℝ := (S.submatrix (↑· : K → ι) (↑· : K → ι))⁻¹ *ᵥ (a ∘ Subtype.val)
  let w : ι → ℝ := fun i ↦ if hi : i ∈ K then vK ⟨i, hi⟩ else 0
  have hSw : S *ᵥ w = x := by
    ext r
    simp only [mulVec, dotProduct]
    have hsum : ∑ m : ι, S r m * w m = ∑ m ∈ K, S r m * w m :=
      (Finset.sum_subset (Finset.subset_univ K) fun m _ hm ↦ by simp [w, hm]).symm
    rw [hsum, sum_finset_eq_sum_subtype,
      Finset.sum_congr rfl fun m _ ↦ show S r m.val * w m.val =
          S r m.val * vK m by simp [w, m.property]]
    by_cases hr : r ∈ K
    · rw [hxK r hr]
      let _ := (posDef_submatrix_coe hS K).isUnit.invertible
      have hmul : S.submatrix (↑· : K → ι) (↑· : K → ι) *ᵥ vK = a ∘ Subtype.val := by
        simp [vK, mulVec_mulVec]
      simpa [mulVec, dotProduct, submatrix_apply] using congrFun hmul ⟨r, hr⟩
    · simpa [mulVec, dotProduct, submatrix_apply] using (hxJ ⟨r, Finset.mem_compl.mpr hr⟩).symm
  let _ := hS.isUnit.invertible
  have hinv_x : S⁻¹ *ᵥ x = w := by
    rw [← hSw, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  have hmin : IsOrthantQPMinimizer S a x := by
    rw [isOrthantQPMinimizer_iff_kkt hS]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i ∈ K
      · rw [hxK i hi]
      · exact hleJ ⟨i, Finset.mem_compl.mpr hi⟩
    · rw [hinv_x]; by_cases hi : i ∈ K
      · simpa [w, hi] using (hpos ⟨i, hi⟩).le
      · simp [w, hi]
    · rw [hinv_x]; by_cases hi : i ∈ K
      · simp [hxK i hi]
      · simp [w, hi]
  have hxeq : x = orthantQPMinimizer S a := eq_orthantQPMinimizer_of_isOrthantQPMinimizer hS hmin
  refine ⟨hxeq, ?_⟩
  ext i
  rw [mem_activeSet_iff, ← hxeq, hinv_x]
  by_cases hi : i ∈ K <;> simp [w, hi, hpos]

/-- Savage's interior positivity criterion: `S⁻¹ *ᵥ a > 0` coordinatewise if and only if
`activeSet S a = Finset.univ` and `orthantQPMinimizer S a = a`. -/
theorem forall_pos_inv_mulVec_iff {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ι → ℝ) :
    (∀ i, 0 < (S⁻¹ *ᵥ a) i) ↔ activeSet S a = Finset.univ ∧ orthantQPMinimizer S a = a := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hI, haBar⟩ i ↦ ?_⟩
  · have hmin : IsOrthantQPMinimizer S a a :=
      (isOrthantQPMinimizer_iff_kkt hS).mpr ⟨fun _ ↦ le_rfl, fun i ↦ (hpos i).le, fun _ ↦ by simp⟩
    have haBar : orthantQPMinimizer S a = a :=
      (eq_orthantQPMinimizer_of_isOrthantQPMinimizer hS hmin).symm
    exact ⟨by ext i; simp [mem_activeSet_iff, haBar, hpos i], haBar⟩
  · have hpos := mem_activeSet_iff.mp (by simp [hI] : i ∈ activeSet S a)
    rwa [haBar] at hpos

end ActiveSet

/-! ### 4. Complementary minors, block Cholesky decoupling, and correlation cardinality -/

section BlockSchurAndCorrelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def finsetSumEquiv (K : Finset ι) : ↥K ⊕ ↥Kᶜ ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if hi : i ∈ K then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.property]
    | inr j => simp [Finset.mem_compl.mp j.property]
  right_inv i := by by_cases hi : i ∈ K <;> simp [hi]

private lemma submatrix_finsetSumEquiv (M : Matrix ι ι ℝ) (K : Finset ι) :
    M.submatrix (finsetSumEquiv K) (finsetSumEquiv K) =
      fromBlocks (M.submatrix (↑· : K → ι) (↑· : K → ι))
        (M.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι))
        (M.submatrix (↑· : ↥Kᶜ → ι) (↑· : K → ι))
        (M.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι)) := by
  ext (i | j) (i' | j') <;> rfl

private lemma isUnit_of_transpose_mul_self_posDef {α : Type*} [Fintype α] [DecidableEq α]
    {C M : Matrix α α ℝ} (hM : M.PosDef) (hC : Cᵀ * C = M) : IsUnit C := by
  rw [isUnit_iff_isUnit_det]
  have hdet_sq : C.det * C.det = M.det := by
    simpa [det_mul, det_transpose] using congrArg det hC
  have hdet_pos : 0 < M.det := hM.det_pos
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hdet_sq; linarith

/-- Jacobi–Schur complementary minor determinant identity for positive-definite matrices:
`S.det * (S⁻¹_JJ).det = (S_KK).det` where `J = Kᶜ`. -/
theorem det_mul_det_inv_compl_eq_det_submatrix {S : Matrix ι ι ℝ} (hS : S.PosDef) (K : Finset ι) :
    S.det * (S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι)).det =
      (S.submatrix (↑· : K → ι) (↑· : K → ι)).det := by
  let e := finsetSumEquiv K
  set M := S.submatrix e e
  set A := S.submatrix (↑· : K → ι) (↑· : K → ι)
  set B := S.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι)
  set C := S.submatrix (↑· : ↥Kᶜ → ι) (↑· : K → ι)
  set D := S.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι)
  have hM : M = fromBlocks A B C D := submatrix_finsetSumEquiv S K
  have hSdet : M.det = S.det := det_submatrix_equiv_self e S
  let _ : Invertible A := (posDef_submatrix_coe hS K).isUnit.invertible
  let _ : Invertible M := (hS.submatrix e.injective).isUnit.invertible
  let _ : Invertible (fromBlocks A B C D) := hM ▸ inferInstance
  let _ : Invertible (D - C * ⅟A * B) := invertibleOfFromBlocks₁₁Invertible A B C D
  have hMinv : M⁻¹ = S⁻¹.submatrix e e :=
    inv_eq_right_inv (by let _ := hS.isUnit.invertible; simp [M])
  have hinv_eq : (fromBlocks A B C D)⁻¹ =
      fromBlocks (⅟A + ⅟A * B * ⅟(D - C * ⅟A * B) * C * ⅟A)
        (-(⅟A * B * ⅟(D - C * ⅟A * B))) (-(⅟(D - C * ⅟A * B) * C * ⅟A))
        (⅟(D - C * ⅟A * B)) := by
    rw [← invOf_eq_nonsing_inv]
    exact invOf_fromBlocks₁₁_eq A B C D
  have hJJ : S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) = ⅟(D - C * ⅟A * B) := by
    ext j₁ j₂
    have h1 := congrFun (congrFun hMinv (Sum.inr j₁)) (Sum.inr j₂)
    have h2 := congrFun (congrFun hinv_eq (Sum.inr j₁)) (Sum.inr j₂)
    rw [hM] at h1
    simpa [e, finsetSumEquiv] using h1.symm.trans h2
  have hdetM : M.det = A.det * (D - C * ⅟A * B).det := by rw [hM]; exact det_fromBlocks₁₁ A B C D
  rw [← hSdet, hdetM, hJJ, mul_assoc, ← det_mul, mul_invOf_self, det_one, mul_one]

/-- Block Gram-factor decoupling: if `Cᵀ * C = S⁻¹`, then
`C_JJᵀ * C_JJ = (S⁻¹)_JJ ↔ C_KJ = 0` where `J = Kᶜ`. -/
theorem transpose_submatrix_mul_self_eq_inv_submatrix_iff {S C : Matrix ι ι ℝ}
    (hC : Cᵀ * C = S⁻¹) (K : Finset ι) :
    (C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))ᵀ *
        C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) =
      S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) ↔
      C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι) = 0 := by
  have hblock :
      (C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι))ᵀ * C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι) +
      (C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))ᵀ * C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) =
      S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) := by
    ext j₁ j₂
    have h1 := congrFun (congrFun hC j₁.val) j₂.val
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, submatrix_apply] at h1 ⊢
    rw [← sum_finset_eq_sum_subtype (fun i ↦ C i j₁.val * C i j₂.val),
      ← sum_finset_eq_sum_subtype (fun i ↦ C i j₁.val * C i j₂.val),
      Finset.sum_add_sum_compl K (fun i ↦ C i j₁.val * C i j₂.val)]
    exact h1
  refine ⟨fun hJJ ↦ ?_, fun h0 ↦ by rwa [h0, transpose_zero, Matrix.zero_mul, zero_add] at hblock⟩
  have hzero : (C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι))ᵀ *
      C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι) = 0 := add_eq_right.mp (hJJ ▸ hblock)
  ext i j
  have hdiag := congrFun (congrFun hzero j) j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, Matrix.zero_apply] at hdiag ⊢
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    fun k (_ : k ∈ (Finset.univ : Finset K)) ↦ mul_self_nonneg (C k.val j.val)).mp hdiag i
    (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

/-- When `Cᵀ * C = S⁻¹` with `S.PosDef` and the off-diagonal block `C_KJ = 0`, the `(J, J)` block
of `C⁻¹` equals `(C_JJ)⁻¹` (where `J = Kᶜ`). -/
theorem inv_submatrix_eq_of_submatrix_eq_zero {S C : Matrix ι ι ℝ} (hS : S.PosDef)
    (hC : Cᵀ * C = S⁻¹) (K : Finset ι)
    (hKJ : C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι) = 0) :
    C⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) =
      (C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))⁻¹ := by
  let e := finsetSumEquiv K
  have hCunit : IsUnit C := isUnit_of_transpose_mul_self_posDef hS.inv hC
  let _ := hCunit.invertible
  set C₁₁ := C.submatrix (↑· : K → ι) (↑· : K → ι)
  set C₂₁ := C.submatrix (↑· : ↥Kᶜ → ι) (↑· : K → ι)
  set C₂₂ := C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι)
  have hCblock : C.submatrix e e = fromBlocks C₁₁ 0 C₂₁ C₂₂ := by
    rw [submatrix_finsetSumEquiv C K, hKJ]
  have hCblock_unit : IsUnit (fromBlocks C₁₁ 0 C₂₁ C₂₂) := by
    rw [← hCblock, isUnit_iff_isUnit_det, det_submatrix_equiv_self, ← isUnit_iff_isUnit_det]
    exact hCunit
  have hCinv_block : (C.submatrix e e)⁻¹ = C⁻¹.submatrix e e := inv_eq_right_inv (by simp)
  have hinv_from : (fromBlocks C₁₁ 0 C₂₁ C₂₂)⁻¹ =
      fromBlocks C₁₁⁻¹ 0 (-(C₂₂⁻¹ * C₂₁ * C₁₁⁻¹)) C₂₂⁻¹ :=
    inv_fromBlocks_zero₁₂_of_isUnit_iff C₁₁ C₂₁ C₂₂
      (iff_of_true (isUnit_fromBlocks_zero₁₂.mp hCblock_unit).1
        (isUnit_fromBlocks_zero₁₂.mp hCblock_unit).2)
  ext j₁ j₂
  have h1 := congrFun (congrFun hCinv_block (Sum.inr j₁)) (Sum.inr j₂)
  have h2 := congrFun (congrFun hinv_from (Sum.inr j₁)) (Sum.inr j₂)
  rw [hCblock] at h1
  simpa [e, finsetSumEquiv] using h1.symm.trans h2

/-- When `Cᵀ * C = S⁻¹` with `S.PosDef` and `C_KJ = 0`, the inverse block `C_JJ⁻¹` satisfies
`C_JJ⁻¹ * (C_JJ⁻¹)ᵀ = ((S⁻¹)_JJ)⁻¹`. -/
theorem inv_mul_inv_transpose_submatrix_eq {S C : Matrix ι ι ℝ} (hS : S.PosDef)
    (hC : Cᵀ * C = S⁻¹) (K : Finset ι)
    (hKJ : C.submatrix (↑· : K → ι) (↑· : ↥Kᶜ → ι) = 0) :
    (C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))⁻¹ *
        ((C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))⁻¹)ᵀ =
      (S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι))⁻¹ := by
  set C₂₂ := C.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι)
  have hJJ : C₂₂ᵀ * C₂₂ = S⁻¹.submatrix (↑· : ↥Kᶜ → ι) (↑· : ↥Kᶜ → ι) :=
    (transpose_submatrix_mul_self_eq_inv_submatrix_iff hC K).mpr hKJ
  let _ := (isUnit_of_transpose_mul_self_posDef (posDef_submatrix_coe hS.inv Kᶜ) hJJ).invertible
  rw [← hJJ]
  refine (inv_eq_right_inv ?_).symm
  calc (C₂₂ᵀ * C₂₂) * (C₂₂⁻¹ * (C₂₂⁻¹)ᵀ)
      = C₂₂ᵀ * (C₂₂ * C₂₂⁻¹) * (C₂₂⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (C₂₂⁻¹ * C₂₂)ᵀ := by rw [mul_inv_of_invertible, Matrix.mul_one, transpose_mul]
    _ = 1 := by rw [inv_mul_of_invertible, transpose_one]

/-- For a positive-definite standardized correlation matrix on `≥ 2` coordinates and a positive
constant threshold `fun _ ↦ c` (`0 < c`), the minimal active set has cardinality at least `2`. -/
theorem two_le_card_activeSet_of_isStandardized {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hstd : S.IsStandardized) (hcard : 2 ≤ Fintype.card ι) {c : ℝ} (hc : 0 < c) :
    2 ≤ (activeSet S (fun _ ↦ c)).card := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hpos_card : 1 ≤ (activeSet S (fun _ ↦ c)).card :=
    Finset.one_le_card.mpr (activeSet_nonempty_of_exists_pos hS ⟨i₀, hc⟩)
  by_contra hlt
  have hcard1 : (activeSet S (fun _ ↦ c)).card = 1 := by omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
  have htot := Finset.card_add_card_compl (activeSet S (fun _ ↦ c))
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (activeSet S (fun _ ↦ c))ᶜ.card)
  have hjk : j ≠ k := fun heq ↦ Finset.mem_compl.mp hj (by simp [hk, heq])
  have hle := le_orthantQPMinimizer_compl hS (fun _ ↦ c) ⟨j, hj⟩
  have hsub_eq_one : S.submatrix (↑· : activeSet S (fun _ ↦ c) → ι)
      (↑· : activeSet S (fun _ ↦ c) → ι) = 1 := by
    ext x y
    have hx : x.val = k := by simpa [hk] using x.property
    have hy : y.val = k := by simpa [hk] using y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy; simp [hstd x.val]
  rw [hsub_eq_one, inv_one, one_mulVec] at hle
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply] at hle
  rw [← sum_finset_eq_sum_subtype (fun i ↦ S j i * c), hk, Finset.sum_singleton] at hle
  have hlt1 : S j k < 1 := (abs_lt.mp (abs_apply_lt_one_of_posDef_isStandardized hS hstd hjk)).2
  nlinarith

end BlockSchurAndCorrelation

end PaperLib.OrthantQuadraticProgram
