module

public import PaperLib.Optimization.Conic.StandardQuadratic.Basic

/-!
# Strict Copositivity and Positive Diagonal Congruence Invariance

Foundational theory for strictly copositive real square matrices and congruence invariance of
copositivity and strict copositivity under positive diagonal scalings and nonnegative-cone
projections:

1. **Strict copositivity**: `PaperLib.Matrix.IsStrictlyCopositive Q` requiring `0 < x ⬝ᵥ (Q *ᵥ x)`
   for every nonzero entrywise nonnegative vector `x : ι → ℝ`, together with
   unfolding/characterization lemmas (`PaperLib.Matrix.isStrictlyCopositive_def`,
   `PaperLib.Matrix.isStrictlyCopositive_iff`), implication to copositivity
   (`PaperLib.Matrix.IsStrictlyCopositive.isCopositive`), entrywise positivity criterion
   (`PaperLib.Matrix.isStrictlyCopositive_of_pos_entries`), and positive-definiteness criterion
   (`PaperLib.Matrix.IsPosDef.isStrictlyCopositive`).
2. **Congruence and cone restriction**: invariance of `Matrix.IsCopositive` and
   `PaperLib.Matrix.IsStrictlyCopositive` under positive diagonal congruence
   `diagonal d * Q * diagonal d` (`PaperLib.Matrix.isCopositive_diagonal_congr_iff`,
   `PaperLib.Matrix.isStrictlyCopositive_diagonal_congr_iff`), and preservation under `Wᵀ * Q * W`
   when `W` has entrywise nonnegative entries and nonzero columns
   (`PaperLib.Matrix.isCopositive_transpose_mul_self`,
   `PaperLib.Matrix.isStrictlyCopositive_transpose_mul_self`).

## Main definitions

- `PaperLib.Matrix.IsStrictlyCopositive`: strict copositivity predicate on real square matrices.

## Main results

- `PaperLib.Matrix.isStrictlyCopositive_def`, `PaperLib.Matrix.isStrictlyCopositive_iff`,
  `PaperLib.Matrix.IsStrictlyCopositive.isCopositive`,
  `PaperLib.Matrix.isStrictlyCopositive_of_pos_entries`,
  `PaperLib.Matrix.IsPosDef.isStrictlyCopositive`.
- `PaperLib.Matrix.isCopositive_diagonal_congr_iff`,
  `PaperLib.Matrix.isStrictlyCopositive_diagonal_congr_iff`,
  `PaperLib.Matrix.isCopositive_transpose_mul_self`,
  `PaperLib.Matrix.isStrictlyCopositive_transpose_mul_self`.

## References

- R. W. Cottle, G. J. Habetler, and C. E. Lemke, *On classes of copositive matrices*, Linear
  Algebra Appl. 3 (1970), 295–310, `doi:10.1016/0024-3795(70)90002-9`.
- I. M. Bomze, *On Standard Quadratic Optimization Problems*, J. Global Optim. 13 (1998), 369–387,
  `doi:10.1023/a:1008369322970`.
- I. M. Bomze, M. Dür, E. de Klerk, C. Roos, A. J. Quist, and T. Terlaky, *On Copositive
  Programming and Standard Quadratic Optimization Problems*, J. Global Optim. 18 (2000), 301–320,
  `doi:10.1023/a:1026583532263`.
- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  `doi:10.1142/9789812795212`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
* Jia Xu, Yong Yao, *An algorithm for determining copositive matrices*, arXiv:1011.2039 (2010)
  (source licensed under CC BY 3.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section StrictCopositive

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `Q` is strictly copositive if `0 < x ⬝ᵥ (Q *ᵥ x)` for every nonzero
entrywise nonnegative vector `x : ι → ℝ`. -/
@[expose] def IsStrictlyCopositive (Q : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)

/-- Definitional unfolding of `PaperLib.Matrix.IsStrictlyCopositive`. -/
theorem isStrictlyCopositive_def (Q : Matrix ι ι ℝ) :
    IsStrictlyCopositive Q = ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsStrictlyCopositive`. -/
@[grind =]
theorem isStrictlyCopositive_iff {Q : Matrix ι ι ℝ} :
    IsStrictlyCopositive Q ↔ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x) :=
  Iff.rfl

/-- Every strictly copositive matrix is copositive. -/
theorem IsStrictlyCopositive.isCopositive {Q : Matrix ι ι ℝ} (hQ : IsStrictlyCopositive Q) :
    Q.IsCopositive := by
  intro x hx
  by_cases hx0 : x = 0
  · simp [hx0]
  · exact (hQ x hx hx0).le

/-- Any matrix with all entries strictly positive is strictly copositive. -/
theorem isStrictlyCopositive_of_pos_entries {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 < Q i j) :
    IsStrictlyCopositive Q := by
  intro x hx hx0
  have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx0
  obtain ⟨i₀, hi₀⟩ := hex
  have hxi₀ : 0 < x i₀ := lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)
  have hrow_pos : 0 < ∑ j : ι, Q i₀ j * x j := by
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hQ i₀ j).le (hx j)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_pos (hQ i₀ i₀) hxi₀⟩
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hx i)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hQ i j).le (hx j))) ?_
  exact ⟨i₀, Finset.mem_univ i₀, mul_pos hxi₀ hrow_pos⟩

/-- Every positive definite real matrix is strictly copositive. -/
theorem IsPosDef.isStrictlyCopositive {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    IsStrictlyCopositive Q := by
  intro x _ hx0
  simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx0

end StrictCopositive

section Congruence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma dotProduct_diagonal_congr [DecidableEq ι] (Q : Matrix ι ι ℝ) (d x : ι → ℝ) :
    x ⬝ᵥ ((diagonal d * Q * diagonal d) *ᵥ x) = (d * x) ⬝ᵥ (Q *ᵥ (d * x)) := by
  simp only [dotProduct, Matrix.mulVec, diagonal_mul, mul_diagonal, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Congruence by a diagonal matrix with strictly positive diagonal entries preserves and
reflects copositivity. -/
theorem isCopositive_diagonal_congr_iff [DecidableEq ι] {Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    (diagonal d * Q * diagonal d).IsCopositive ↔ Q.IsCopositive := by
  constructor
  · intro h x hx
    have hdx : ∀ i, 0 ≤ (fun j ↦ (d j)⁻¹ * x j) i := fun i ↦
      mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i)
    have hq := h (fun j ↦ (d j)⁻¹ * x j) hdx
    rw [dotProduct_diagonal_congr] at hq
    have hmul : d * (fun j ↦ (d j)⁻¹ * x j) = x := by
      ext i
      simp [(hd i).ne']
    rwa [hmul] at hq
  · intro h x hx
    rw [dotProduct_diagonal_congr]
    exact h (d * x) fun i ↦ mul_nonneg (hd i).le (hx i)

/-- Congruence by a diagonal matrix with strictly positive diagonal entries preserves and
reflects strict copositivity. -/
theorem isStrictlyCopositive_diagonal_congr_iff [DecidableEq ι] {Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsStrictlyCopositive (diagonal d * Q * diagonal d) ↔ IsStrictlyCopositive Q := by
  constructor
  · intro h x hx hx0
    have hdx : ∀ i, 0 ≤ (fun j ↦ (d j)⁻¹ * x j) i := fun i ↦
      mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i)
    have hdx0 : (fun j ↦ (d j)⁻¹ * x j) ≠ 0 := by
      intro hzero
      apply hx0
      ext i
      have hi := congr_fun hzero i
      simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero, (hd i).ne', false_or] at hi
      exact hi
    have hq := h (fun j ↦ (d j)⁻¹ * x j) hdx hdx0
    rw [dotProduct_diagonal_congr] at hq
    have hmul : d * (fun j ↦ (d j)⁻¹ * x j) = x := by
      ext i
      simp [(hd i).ne']
    rwa [hmul] at hq
  · intro h x hx hx0
    rw [dotProduct_diagonal_congr]
    have hdx0 : d * x ≠ 0 := by
      intro hzero
      apply hx0
      ext i
      have hi := congr_fun hzero i
      simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero, (hd i).ne', false_or] at hi
      exact hi
    exact h (d * x) (fun i ↦ mul_nonneg (hd i).le (hx i)) hdx0

private lemma dotProduct_transpose_mul_self (Q : Matrix ι ι ℝ) (W : Matrix ι κ ℝ) (y : κ → ℝ) :
    y ⬝ᵥ ((Wᵀ * Q * W) *ᵥ y) = (W *ᵥ y) ⬝ᵥ (Q *ᵥ (W *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- If `W` has entrywise nonnegative entries, then `Wᵀ * Q * W` is copositive whenever `Q` is
copositive. -/
theorem isCopositive_transpose_mul_self {Q : Matrix ι ι ℝ} (hQ : Q.IsCopositive)
    {W : Matrix ι κ ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    (Wᵀ * Q * W).IsCopositive := by
  intro y hy
  rw [dotProduct_transpose_mul_self]
  exact hQ (W *ᵥ y) fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hy j)

/-- If `W` has entrywise nonnegative entries and no zero columns, then `Wᵀ * Q * W` is strictly
copositive whenever `Q` is strictly copositive. -/
theorem isStrictlyCopositive_transpose_mul_self {Q : Matrix ι ι ℝ} (hQ : IsStrictlyCopositive Q)
    {W : Matrix ι κ ℝ} (hW : ∀ i j, 0 ≤ W i j) (hcol : ∀ j, (fun i ↦ W i j) ≠ 0) :
    IsStrictlyCopositive (Wᵀ * Q * W) := by
  intro y hy hy0
  rw [dotProduct_transpose_mul_self]
  have hWy_nn : ∀ i, 0 ≤ (W *ᵥ y) i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hy j)
  have hWy_ne : W *ᵥ y ≠ 0 := by
    intro hzero
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy0
    have hyj₀ : 0 < y j₀ := lt_of_le_of_ne (hy j₀) (Ne.symm hj₀)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hcol j₀)
    have hWi₀j₀ : 0 < W i₀ j₀ := lt_of_le_of_ne (hW i₀ j₀) (Ne.symm hi₀)
    have hsum := congr_fun hzero i₀
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hsum
    have hpos : 0 < ∑ j : κ, W i₀ j * y j := by
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hW i₀ j) (hy j)) ?_
      exact ⟨j₀, Finset.mem_univ j₀, mul_pos hWi₀j₀ hyj₀⟩
    linarith
  exact hQ (W *ᵥ y) hWy_nn hWy_ne

end Congruence

end PaperLib.Matrix
