module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Equidistant Grids and Tridiagonal Moment Systems for Natural Cubic Splines

Equidistant interval discretizations and symmetric positive definite tridiagonal moment systems for
uniform natural cubic spline interpolation on a compact interval $[a, b]$ ($a < b$, $n + 2$ nodes
with $n \in \mathbb{N}$), proved under standard Lean axioms:

1. **Equidistant grid** (`equidistantStep`, `equidistantNode`, `equidistantCell`): step size
   $h = (b - a) / (n + 1)$, strictly monotone nodal coordinates $\theta_r = a + r h$ for
   $r \in \mathrm{Fin}\,(n + 2)$, and active cell localization on $[a, b]$.
2. **Tridiagonal moment matrix and natural moments** (`splineMomentMatrix`,
   `splineMomentLinearEquiv`, `splineMoments`): the symmetric $m \times m$ tridiagonal matrix $A_m$
   with diagonal $4$ and off-diagonals $1$, coercive quadratic-form bound
   $v^{\mathsf{T}} A_m v \ge 2 \|v\|_2^2$, nonsingularity and bundled linear equivalence, and the
   linear natural-moment operator $y \mapsto M$ with $M_0 = M_{n+1} = 0$ solving
   $M_i + 4 M_{i+1} + M_{i+2} = \frac{6}{h^2}(y_i - 2 y_{i+1} + y_{i+2})$.
3. **Concrete witnesses** (`splineMoments_witness_fin3_bump`,
   `not_strictMono_equidistantNode_degenerate`): explicit `n = 1` non-affine bump moments on
   `[0, 2]` and failure of strict node monotonicity on the degenerate interval `[0, 0]`.

## Main declarations

* `NumericalAnalysis.equidistantStep`, `NumericalAnalysis.equidistantNode`,
  `NumericalAnalysis.equidistantNode_zero`, `NumericalAnalysis.equidistantNode_last`,
  `NumericalAnalysis.equidistantNode_succ`, `NumericalAnalysis.equidistantNode_strictMono`,
  `NumericalAnalysis.equidistantNode_mem_Icc`, `NumericalAnalysis.equidistantCell`,
  `NumericalAnalysis.mem_Icc_equidistantCell`.
* `NumericalAnalysis.splineMomentMatrix`, `NumericalAnalysis.splineMomentMatrix_symm`,
  `NumericalAnalysis.splineMomentMatrix_quadForm_ge`,
  `NumericalAnalysis.splineMomentMatrix_mulVec_injective`,
  `NumericalAnalysis.isUnit_det_splineMomentMatrix`,
  `NumericalAnalysis.splineMomentLinearEquiv`.
* `NumericalAnalysis.splineMomentRHS`, `NumericalAnalysis.splineMoments`,
  `NumericalAnalysis.splineMoments_zero`, `NumericalAnalysis.splineMoments_last`,
  `NumericalAnalysis.splineMoments_tridiag`, `NumericalAnalysis.eq_splineMoments_of_tridiag`,
  `NumericalAnalysis.splineMoments_affine`.
* `NumericalAnalysis.splineMoments_witness_fin3_bump`,
  `NumericalAnalysis.not_strictMono_equidistantNode_degenerate`.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### 1. Equidistant Grids on Compact Intervals -/

section Grid

/-- Equidistant step size `(b - a) / (n + 1)` for `n + 2` nodes on `[a, b]`. -/
noncomputable def equidistantStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n + 1 : ℕ) : ℝ)

/-- Definitional expansion of `NumericalAnalysis.equidistantStep`. -/
theorem equidistantStep_def (a b : ℝ) (n : ℕ) :
    equidistantStep a b n = (b - a) / ((n + 1 : ℕ) : ℝ) := by rfl

/-- On a degenerate interval `[a, a]`, `NumericalAnalysis.equidistantStep` vanishes. -/
@[simp, grind =]
theorem equidistantStep_self (a : ℝ) (n : ℕ) : equidistantStep a a n = 0 := by
  simp [equidistantStep]

/-- Positivity of `NumericalAnalysis.equidistantStep` when `a < b`. -/
theorem equidistantStep_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < equidistantStep a b n :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.succ_pos n))

/-- Nonnegativity of `NumericalAnalysis.equidistantStep` when `a ≤ b`. -/
theorem equidistantStep_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) : 0 ≤ equidistantStep a b n :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)

/-- Nonvanishing of `NumericalAnalysis.equidistantStep` when `a < b`. -/
theorem equidistantStep_ne_zero {a b : ℝ} (hab : a < b) (n : ℕ) :
    equidistantStep a b n ≠ 0 :=
  (equidistantStep_pos hab n).ne'

/-- Multiplying the step size by `n + 1` recovers `b - a`. -/
theorem natCast_add_one_mul_equidistantStep (a b : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * equidistantStep a b n = b - a := by
  rw [equidistantStep_def]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

/-- The `r`-th equidistant node `a + r * equidistantStep a b n` among `n + 2` nodes on `[a, b]`. -/
noncomputable def equidistantNode (a b : ℝ) (n : ℕ) (r : Fin (n + 2)) : ℝ :=
  a + (r : ℝ) * equidistantStep a b n

/-- Definitional expansion of `NumericalAnalysis.equidistantNode`. -/
theorem equidistantNode_def (a b : ℝ) (n : ℕ) (r : Fin (n + 2)) :
    equidistantNode a b n r = a + (r : ℝ) * equidistantStep a b n := by rfl

/-- The initial equidistant node equals the left endpoint `a`. -/
@[simp, grind =]
theorem equidistantNode_zero (a b : ℝ) (n : ℕ) : equidistantNode a b n 0 = a := by
  simp [equidistantNode]

/-- The final equidistant node `Fin.last (n + 1)` equals the right endpoint `b`. -/
@[simp, grind =]
theorem equidistantNode_last (a b : ℝ) (n : ℕ) :
    equidistantNode a b n (Fin.last (n + 1)) = b := by
  rw [equidistantNode_def, Fin.val_last, natCast_add_one_mul_equidistantStep]; ring

/-- Stepping to the successor node increments `NumericalAnalysis.equidistantNode` by one step. -/
@[simp, grind =]
theorem equidistantNode_succ (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    equidistantNode a b n r.succ = equidistantNode a b n r.castSucc + equidistantStep a b n := by
  simp only [equidistantNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- Adjacent equidistant nodes differ by `NumericalAnalysis.equidistantStep a b n`. -/
theorem equidistantNode_sub_castSucc (a b : ℝ) (n : ℕ) (r : Fin (n + 1)) :
    equidistantNode a b n r.succ - equidistantNode a b n r.castSucc = equidistantStep a b n := by
  rw [equidistantNode_succ]; ring

/-- When `a < b`, the equidistant nodes are strictly increasing. -/
theorem equidistantNode_strictMono {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (equidistantNode a b n) := by
  intro i j hij
  rw [equidistantNode_def, equidistantNode_def]
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith [mul_lt_mul_of_pos_right hij_real (equidistantStep_pos hab n)]

/-- When `a ≤ b`, the equidistant nodes are monotone nondecreasing. -/
theorem equidistantNode_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (equidistantNode a b n) := by
  intro i j hij
  rw [equidistantNode_def, equidistantNode_def]
  have hij_real : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith [mul_le_mul_of_nonneg_right hij_real (equidistantStep_nonneg hab n)]

/-- Adjacent nodes satisfy `θ_{r.castSucc} < θ_{r.succ}` whenever `a < b`. -/
theorem equidistantNode_castSucc_lt_succ {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1)) :
    equidistantNode a b n r.castSucc < equidistantNode a b n r.succ :=
  equidistantNode_strictMono hab n r.castSucc_lt_succ

/-- Every equidistant node lies in `Set.Icc a b` when `a ≤ b`. -/
theorem equidistantNode_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (r : Fin (n + 2)) :
    equidistantNode a b n r ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa only [equidistantNode_zero] using equidistantNode_mono hab n (Fin.zero_le r)
  · simpa only [equidistantNode_last] using equidistantNode_mono hab n (Fin.le_last r)

/-- Active subinterval cell index `r : Fin (n + 1)` assigned to `t : ℝ` on `[a, b]`. -/
noncomputable def equidistantCell (a b : ℝ) (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨min ⌊(t - a) / equidistantStep a b n⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Definitional expansion of `NumericalAnalysis.equidistantCell`. -/
theorem equidistantCell_def (a b : ℝ) (n : ℕ) (t : ℝ) :
    equidistantCell a b n t =
      ⟨min ⌊(t - a) / equidistantStep a b n⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  by rfl

/-- On each half-open cell `[θ_r, θ_{r+1})`, `equidistantCell a b n t` equals `r`. -/
theorem equidistantCell_of_mem_Ico {a b : ℝ} (hab : a < b) (n : ℕ) (r : Fin (n + 1))
    {t : ℝ}
    (ht : t ∈ Set.Ico (equidistantNode a b n r.castSucc) (equidistantNode a b n r.succ)) :
    equidistantCell a b n t = r := by
  have hpos : 0 < equidistantStep a b n := equidistantStep_pos hab n
  have hlow : (r : ℝ) ≤ (t - a) / equidistantStep a b n := by
    rw [le_div_iff₀ hpos]
    have ht1 : a + (r : ℝ) * equidistantStep a b n ≤ t := by
      simpa only [equidistantNode_def, Fin.val_castSucc] using ht.1
    linarith
  have hhigh : (t - a) / equidistantStep a b n < ((r : ℕ) + 1 : ℝ) := by
    rw [div_lt_iff₀ hpos]
    have ht2 : t < a + (((r : ℕ) : ℝ) + 1) * equidistantStep a b n := by
      simpa only [equidistantNode_def, Fin.val_succ, Nat.cast_add, Nat.cast_one] using ht.2
    linarith
  have hfloor : ⌊(t - a) / equidistantStep a b n⌋₊ = r.val :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hlow)).mpr ⟨hlow, hhigh⟩
  ext
  simp only [equidistantCell_def, hfloor]
  exact min_eq_left (Nat.le_of_lt_succ r.isLt)

/-- At the right endpoint `b`, `equidistantCell a b n b` equals the last cell `Fin.last n`. -/
theorem equidistantCell_right_endpoint {a b : ℝ} (hab : a < b) (n : ℕ) :
    equidistantCell a b n b = Fin.last n := by
  have hne : equidistantStep a b n ≠ 0 := equidistantStep_ne_zero hab n
  have hdiv : (b - a) / equidistantStep a b n = ((n + 1 : ℕ) : ℝ) := by
    rw [← natCast_add_one_mul_equidistantStep a b n]
    exact mul_div_cancel_right₀ _ hne
  ext
  simp only [equidistantCell_def, hdiv, Nat.floor_natCast, Fin.val_last]
  exact min_eq_right (Nat.le_succ n)

/-- Every `t ∈ Set.Icc a b` lies in the closed cell indexed by `equidistantCell a b n t`. -/
theorem mem_Icc_equidistantCell {a b : ℝ} (hab : a < b) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    t ∈ Set.Icc
      (equidistantNode a b n (equidistantCell a b n t).castSucc)
      (equidistantNode a b n (equidistantCell a b n t).succ) := by
  rcases ht.2.eq_or_lt with rfl | htb
  · rw [equidistantCell_right_endpoint hab n, Fin.succ_last, equidistantNode_last]
    exact ⟨(equidistantNode_mem_Icc hab.le n _).2, le_rfl⟩
  · have hpos : 0 < equidistantStep a b n := equidistantStep_pos hab n
    have hnonneg : 0 ≤ (t - a) / equidistantStep a b n :=
      div_nonneg (sub_nonneg.mpr ht.1) hpos.le
    have hlt_n1 : (t - a) / equidistantStep a b n < ((n + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hpos, natCast_add_one_mul_equidistantStep]
      linarith
    have hfloor_lt : ⌊(t - a) / equidistantStep a b n⌋₊ < n + 1 :=
      (Nat.floor_lt hnonneg).mpr hlt_n1
    have hmin : min ⌊(t - a) / equidistantStep a b n⌋₊ n =
        ⌊(t - a) / equidistantStep a b n⌋₊ :=
      min_eq_left (Nat.lt_succ_iff.mp hfloor_lt)
    have hle : (⌊(t - a) / equidistantStep a b n⌋₊ : ℝ) ≤ (t - a) / equidistantStep a b n :=
      Nat.floor_le hnonneg
    have hlt : (t - a) / equidistantStep a b n <
        (⌊(t - a) / equidistantStep a b n⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [le_div_iff₀ hpos] at hle
    rw [div_lt_iff₀ hpos] at hlt
    refine ⟨?_, ?_⟩
    · simp only [equidistantNode_def, equidistantCell_def, Fin.val_castSucc, hmin]
      linarith
    · simp only [equidistantNode_def, equidistantCell_def, Fin.val_succ, hmin, Nat.cast_add,
        Nat.cast_one]
      linarith

end Grid

/-! ### 2. Symmetric Positive Definite Tridiagonal Moment Matrix and Natural Moments -/

section Moments

/-- The `m × m` symmetric tridiagonal matrix with `4` on the main diagonal and `1` on the
subdiagonal and superdiagonal. -/
def splineMomentMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if i = j then 4
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1
    else 0

/-- Definitional expansion of `NumericalAnalysis.splineMomentMatrix`. -/
theorem splineMomentMatrix_def (m : ℕ) :
    splineMomentMatrix m = Matrix.of fun (i j : Fin m) ↦
      if i = j then 4
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1
      else 0 := by rfl

private lemma splineMomentMatrix_apply_eq (m : ℕ) (i j : Fin m) :
    splineMomentMatrix m i j =
      if i = j then 4
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1
      else 0 := rfl

/-- Main-diagonal entries of `NumericalAnalysis.splineMomentMatrix` equal `4`. -/
@[simp, grind =]
theorem splineMomentMatrix_apply_self {m : ℕ} (i : Fin m) :
    splineMomentMatrix m i i = 4 := by
  simp [splineMomentMatrix_apply_eq]

/-- Superdiagonal entries of `NumericalAnalysis.splineMomentMatrix` equal `1`. -/
@[simp, grind =]
theorem splineMomentMatrix_apply_succ {m : ℕ} (i : Fin (m - 1)) :
    splineMomentMatrix m ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ = 1 := by
  have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [splineMomentMatrix_apply_eq, hne]

/-- Subdiagonal entries of `NumericalAnalysis.splineMomentMatrix` equal `1`. -/
@[simp, grind =]
theorem splineMomentMatrix_apply_pred {m : ℕ} (i : Fin (m - 1)) :
    splineMomentMatrix m ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = 1 := by
  have hne : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [splineMomentMatrix_apply_eq, hne]

/-- Off-tridiagonal entries of `NumericalAnalysis.splineMomentMatrix` vanish. -/
theorem splineMomentMatrix_apply_of_dist_gt_one {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) (h1 : (i : ℕ) + 1 ≠ j) (h2 : (j : ℕ) + 1 ≠ i) :
    splineMomentMatrix m i j = 0 := by
  simp [splineMomentMatrix_apply_eq, hij, h1, h2]

/-- Transpose invariance of `NumericalAnalysis.splineMomentMatrix`. -/
@[simp, grind =]
theorem splineMomentMatrix_transpose (m : ℕ) :
    (splineMomentMatrix m)ᵀ = splineMomentMatrix m := by
  ext i j
  rw [Matrix.transpose_apply, splineMomentMatrix_apply_eq, splineMomentMatrix_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- `NumericalAnalysis.splineMomentMatrix m` is symmetric. -/
theorem splineMomentMatrix_symm (m : ℕ) : (splineMomentMatrix m).IsSymm :=
  splineMomentMatrix_transpose m

private lemma splineMomentMatrix_quadForm_eq_succ (p : ℕ) (v : Fin (p + 1) → ℝ) :
    ∑ i : Fin (p + 1), v i * (splineMomentMatrix (p + 1) *ᵥ v) i =
      2 * ∑ i : Fin (p + 1), v i ^ 2 + v 0 ^ 2 + v (Fin.last p) ^ 2 +
        ∑ r : Fin p, (v r.castSucc + v r.succ) ^ 2 := by
  have hmul : ∀ i : Fin (p + 1),
      v i * (splineMomentMatrix (p + 1) *ᵥ v) i =
        ∑ j : Fin (p + 1),
          ((if j = i then 4 * v i ^ 2 else 0) +
            (if (i : ℕ) + 1 = j then v i * v j else 0) +
            (if (j : ℕ) + 1 = i then v i * v j else 0)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [splineMomentMatrix_apply_self]; ring
    · have hij : i ≠ j := Ne.symm hji
      by_cases h1 : (i : ℕ) + 1 = j
      · have h2 : ¬ ((j : ℕ) + 1 = i) := by omega
        simp [splineMomentMatrix_apply_eq, hij, hji, h1, h2]
      · by_cases h2 : (j : ℕ) + 1 = i
        · simp [splineMomentMatrix_apply_eq, hij, hji, h1, h2]
        · simp [splineMomentMatrix_apply_of_dist_gt_one hij h1 h2, hji, h1, h2]
  have hdiag : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (if j = i then 4 * v i ^ 2 else 0) =
      4 * ∑ i : Fin (p + 1), v i ^ 2 := by
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have hsup : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (if (i : ℕ) + 1 = j then v i * v j else 0) =
      ∑ r : Fin p, v r.castSucc * v r.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (p + 1),
        (if ((Fin.last p : Fin (p + 1)) : ℕ) + 1 = j then
          v (Fin.last p) * v j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · exfalso; rw [Fin.val_last] at h; omega
      · rfl
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcond : ∀ j : Fin (p + 1), ((r.castSucc : ℕ) + 1 = j ↔ j = r.succ) := by
      intro j; rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
    simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsub : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (if (j : ℕ) + 1 = i then v i * v j else 0) =
      ∑ r : Fin p, v r.castSucc * v r.succ := by
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin (p + 1), ∑ i : Fin (p + 1), (if (j : ℕ) + 1 = i then v i * v j else 0)
          = ∑ j : Fin (p + 1), ∑ i : Fin (p + 1),
              (if (j : ℕ) + 1 = i then v j * v i else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp [mul_comm]
      _ = ∑ r : Fin p, v r.castSucc * v r.succ := hsup
  have hsplit1 : ∑ i : Fin (p + 1), v i ^ 2 =
      ∑ r : Fin p, v r.castSucc ^ 2 + v (Fin.last p) ^ 2 := Fin.sum_univ_castSucc _
  have hsplit2 : ∑ i : Fin (p + 1), v i ^ 2 =
      v 0 ^ 2 + ∑ r : Fin p, v r.succ ^ 2 := Fin.sum_univ_succ _
  have hsq : ∑ r : Fin p, (v r.castSucc + v r.succ) ^ 2 =
      ∑ r : Fin p, v r.castSucc ^ 2 + 2 * ∑ r : Fin p, v r.castSucc * v r.succ +
        ∑ r : Fin p, v r.succ ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp_rw [hmul, Finset.sum_add_distrib, hdiag, hsup, hsub]
  linarith

/-- Coercive quadratic-form bound:
`2 * ∑ i, v i ^ 2 ≤ ∑ i, v i * (splineMomentMatrix m *ᵥ v) i`. -/
theorem splineMomentMatrix_quadForm_ge (m : ℕ) (v : Fin m → ℝ) :
    2 * ∑ i : Fin m, v i ^ 2 ≤ ∑ i : Fin m, v i * (splineMomentMatrix m *ᵥ v) i := by
  cases m with
  | zero => simp
  | succ p =>
    rw [splineMomentMatrix_quadForm_eq_succ]
    have h1 : 0 ≤ v 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ v (Fin.last p) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ∑ r : Fin p, (v r.castSucc + v r.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- `Matrix.mulVec (splineMomentMatrix m)` is injective for every `m : ℕ`. -/
theorem splineMomentMatrix_mulVec_injective (m : ℕ) :
    Function.Injective (splineMomentMatrix m).mulVec := by
  intro u v huv
  have hzero : splineMomentMatrix m *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hge := splineMomentMatrix_quadForm_ge m (u - v)
  rw [hzero] at hge
  simp only [Pi.zero_apply, Pi.sub_apply, mul_zero, Finset.sum_const_zero] at hge
  have hsum_le : ∑ i : Fin m, (u i - v i) ^ 2 ≤ 0 := by linarith
  have hsum_ge : 0 ≤ ∑ i : Fin m, (u i - v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_eq : ∑ i : Fin m, (u i - v i) ^ 2 = 0 := le_antisymm hsum_le hsum_ge
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)), (u i - v i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum_eq
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hterm i (Finset.mem_univ i)))

/-- `NumericalAnalysis.splineMomentMatrix m` is a unit in `Matrix (Fin m) (Fin m) ℝ`. -/
theorem isUnit_splineMomentMatrix (m : ℕ) : IsUnit (splineMomentMatrix m) :=
  Matrix.mulVec_injective_iff_isUnit.mp (splineMomentMatrix_mulVec_injective m)

/-- The determinant of `NumericalAnalysis.splineMomentMatrix m` is a unit (nonzero) in `ℝ`. -/
theorem isUnit_det_splineMomentMatrix (m : ℕ) : IsUnit (splineMomentMatrix m).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_splineMomentMatrix m)

/-- `Matrix.mulVec (splineMomentMatrix m)` is surjective for every `m : ℕ`. -/
theorem splineMomentMatrix_mulVec_surjective (m : ℕ) :
    Function.Surjective (splineMomentMatrix m).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (isUnit_splineMomentMatrix m)

/-- Bundled linear equivalence `(Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)` given by
`v ↦ splineMomentMatrix m *ᵥ v`. -/
noncomputable def splineMomentLinearEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofBijective (Matrix.mulVecLin (splineMomentMatrix m))
    ⟨splineMomentMatrix_mulVec_injective m, splineMomentMatrix_mulVec_surjective m⟩

/-- Forward evaluation of `NumericalAnalysis.splineMomentLinearEquiv` as matrix-vector product. -/
@[simp, grind =]
theorem splineMomentLinearEquiv_apply (m : ℕ) (v : Fin m → ℝ) :
    splineMomentLinearEquiv m v = splineMomentMatrix m *ᵥ v := by rfl

/-- Right-inverse identity for `NumericalAnalysis.splineMomentLinearEquiv`. -/
@[simp, grind =]
theorem splineMomentLinearEquiv_mulVec_symm (m : ℕ) (b : Fin m → ℝ) :
    splineMomentMatrix m *ᵥ (splineMomentLinearEquiv m).symm b = b :=
  (splineMomentLinearEquiv m).apply_symm_apply b

/-- Left-inverse identity for `NumericalAnalysis.splineMomentLinearEquiv`. -/
@[simp, grind =]
theorem splineMomentLinearEquiv_symm_mulVec (m : ℕ) (v : Fin m → ℝ) :
    (splineMomentLinearEquiv m).symm (splineMomentMatrix m *ᵥ v) = v :=
  (splineMomentLinearEquiv m).symm_apply_apply v

/-- Linear map assigning to nodal data `y : Fin (n + 2) → ℝ` the interior right-hand side
`(6 / h ^ 2) * (y_i - 2 * y_{i+1} + y_{i+2})` of the natural cubic spline moment system. -/
noncomputable def splineMomentRHS (a b : ℝ) (n : ℕ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i :=
    (6 / equidistantStep a b n ^ 2) *
      (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ)
  map_add' y₁ y₂ := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c y := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional expansion of `NumericalAnalysis.splineMomentRHS`. -/
theorem splineMomentRHS_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineMomentRHS a b n y = fun i ↦
      (6 / equidistantStep a b n ^ 2) *
        (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ) := by rfl

/-- Coordinate evaluation of `NumericalAnalysis.splineMomentRHS`. -/
@[simp, grind =]
theorem splineMomentRHS_apply (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) (i : Fin n) :
    splineMomentRHS a b n y i =
      (6 / equidistantStep a b n ^ 2) *
        (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ) := by rfl

/-- Linear operator mapping nodal values `y : Fin (n + 2) → ℝ` to the natural cubic spline
moments `M : Fin (n + 2) → ℝ` (`M 0 = 0`, `M (Fin.last (n + 1)) = 0`, and tridiagonal interior
solve). -/
noncomputable def splineMoments (a b : ℝ) (n : ℕ) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun y := Fin.cons 0 (Fin.snoc ((splineMomentLinearEquiv n).symm (splineMomentRHS a b n y)) 0)
  map_add' y₁ y₂ := by
    ext j
    refine Fin.cases (by simp) (fun k ↦ Fin.lastCases (by simp) (fun i ↦ ?_) k) j
    simp only [Fin.cons_succ, Fin.snoc_castSucc, map_add, Pi.add_apply]
  map_smul' c y := by
    ext j
    refine Fin.cases (by simp) (fun k ↦ Fin.lastCases (by simp) (fun i ↦ ?_) k) j
    simp only [Fin.cons_succ, Fin.snoc_castSucc, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]

/-- Definitional expansion of `NumericalAnalysis.splineMoments`. -/
theorem splineMoments_def (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineMoments a b n y =
      Fin.cons 0 (Fin.snoc ((splineMomentLinearEquiv n).symm (splineMomentRHS a b n y)) 0) :=
  by rfl

/-- Natural boundary condition at the left endpoint: `splineMoments a b n y 0 = 0`. -/
@[simp, grind =]
theorem splineMoments_zero (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineMoments a b n y 0 = 0 := by
  simp [splineMoments_def]

/-- Natural boundary condition at the right endpoint:
`splineMoments a b n y (Fin.last (n + 1)) = 0`. -/
@[simp, grind =]
theorem splineMoments_last (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    splineMoments a b n y (Fin.last (n + 1)) = 0 := by
  simp [splineMoments_def, ← Fin.succ_last]

/-- For `n = 0` (`2` nodes, no interior knots), `splineMoments a b 0 y = ![0, 0]`. -/
@[simp, grind =]
theorem splineMoments_zero_n (a b : ℝ) (y : Fin 2 → ℝ) :
    splineMoments a b 0 y = ![0, 0] := by
  ext i
  fin_cases i
  · exact splineMoments_zero a b 0 y
  · exact splineMoments_last a b 0 y

private lemma mulVec_splineMomentMatrix_eq (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    (splineMomentMatrix n *ᵥ w) i =
      (Fin.cons (0 : ℝ) (Fin.snoc w 0) : Fin (n + 2) → ℝ) i.castSucc.castSucc +
        4 * (Fin.cons (0 : ℝ) (Fin.snoc w 0) : Fin (n + 2) → ℝ) i.castSucc.succ +
        (Fin.cons (0 : ℝ) (Fin.snoc w 0) : Fin (n + 2) → ℝ) i.succ.succ := by
  let extW : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc w 0)
  have hpoint : ∀ j : Fin n,
      splineMomentMatrix n i j * w j =
        (if j = i then 4 * w i else 0) +
          (if (j : ℕ) + 1 = i then w j else 0) +
          (if (i : ℕ) + 1 = j then w j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [splineMomentMatrix_apply_self]
    · have hij : i ≠ j := Ne.symm hji
      by_cases h1 : (i : ℕ) + 1 = j
      · have h2 : ¬ ((j : ℕ) + 1 = i) := by omega
        simp [splineMomentMatrix_apply_eq, hij, hji, h1, h2]
      · by_cases h2 : (j : ℕ) + 1 = i
        · simp [splineMomentMatrix_apply_eq, hij, hji, h1, h2]
        · simp [splineMomentMatrix_apply_of_dist_gt_one hij h1 h2, hji, h1, h2]
  have hsum : (splineMomentMatrix n *ᵥ w) i =
      4 * w i + (∑ j : Fin n, if (j : ℕ) + 1 = i then w j else 0) +
        (∑ j : Fin n, if (i : ℕ) + 1 = j then w j else 0) := by
    simp only [Matrix.mulVec, dotProduct, hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hleft :
      (∑ j : Fin n, if (j : ℕ) + 1 = i then w j else 0) = extW i.castSucc.castSucc := by
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i.castSucc.castSucc = 0 := by ext; simp [hi0]
      rw [hi_eq]; simp only [extW, Fin.cons_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ ((j : ℕ) + 1 = i) by omega]
    · let j₀ : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hj₀ : j₀.castSucc.succ = i.castSucc.castSucc := by
        ext; simp only [Fin.val_succ, Fin.val_castSucc, j₀]; omega
      have hcond : ∀ j : Fin n, ((j : ℕ) + 1 = i ↔ j = j₀) := by
        intro j; rw [Fin.ext_iff]; dsimp [j₀]; omega
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← hj₀]; simp [extW]
  have hright : (∑ j : Fin n, if (i : ℕ) + 1 = j then w j else 0) = extW i.succ.succ := by
    by_cases hilast : (i : ℕ) + 1 < n
    · let j₁ : Fin n := ⟨(i : ℕ) + 1, hilast⟩
      have hj₁ : j₁.castSucc.succ = i.succ.succ := by
        ext; simp only [Fin.val_succ, Fin.val_castSucc, j₁]
      have hcond : ∀ j : Fin n, ((i : ℕ) + 1 = j ↔ j = j₁) := by
        intro j; rw [Fin.ext_iff]; dsimp [j₁]; omega
      simp_rw [hcond, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← hj₁]; simp [extW]
    · have hi_eq : i.succ.succ = Fin.last (n + 1) := by
        ext; simp only [Fin.val_succ, Fin.val_last]; omega
      rw [hi_eq, ← Fin.succ_last]
      simp only [extW, Fin.cons_succ, Fin.snoc_last]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show ¬ ((i : ℕ) + 1 = j) by omega]
  change (splineMomentMatrix n *ᵥ w) i =
    extW i.castSucc.castSucc + 4 * extW i.castSucc.succ + extW i.succ.succ
  rw [hsum, hleft, hright]
  simp only [extW, Fin.cons_succ, Fin.snoc_castSucc]; ring

/-- **Exact tridiagonal moment identity**: for every interior index `i : Fin n`,
`M_i + 4 M_{i+1} + M_{i+2} = (6 / h^2) * (y_i - 2 y_{i+1} + y_{i+2})`. -/
theorem splineMoments_tridiag (a b : ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) (i : Fin n) :
    splineMoments a b n y i.castSucc.castSucc +
      4 * splineMoments a b n y i.castSucc.succ +
      splineMoments a b n y i.succ.succ =
      (6 / equidistantStep a b n ^ 2) *
        (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ) := by
  rw [splineMoments_def, ← mulVec_splineMomentMatrix_eq,
    splineMomentLinearEquiv_mulVec_symm, splineMomentRHS_apply]

/-- Uniqueness characterization of `NumericalAnalysis.splineMoments`: any vector `M` vanishing at
`0` and `Fin.last (n + 1)` and solving the tridiagonal system equals `splineMoments a b n y`. -/
theorem eq_splineMoments_of_tridiag {a b : ℝ} {n : ℕ} {y M : Fin (n + 2) → ℝ}
    (h0 : M 0 = 0) (hlast : M (Fin.last (n + 1)) = 0)
    (htri : ∀ i : Fin n,
      M i.castSucc.castSucc + 4 * M i.castSucc.succ + M i.succ.succ =
        (6 / equidistantStep a b n ^ 2) *
          (y i.castSucc.castSucc - 2 * y i.castSucc.succ + y i.succ.succ)) :
    M = splineMoments a b n y := by
  let M_int : Fin n → ℝ := fun i ↦ M i.castSucc.succ
  have hM_ext : (Fin.cons (0 : ℝ) (Fin.snoc M_int 0) : Fin (n + 2) → ℝ) = M := by
    ext j
    refine Fin.cases (by rw [Fin.cons_zero, h0]) (fun k ↦ ?_) j
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [hlast]
    · simp [M_int]
  have hmul : splineMomentMatrix n *ᵥ M_int = splineMomentRHS a b n y := by
    ext i
    rw [mulVec_splineMomentMatrix_eq, hM_ext, htri i, splineMomentRHS_apply]
  rw [splineMoments_def, ← hmul, splineMomentLinearEquiv_symm_mulVec, hM_ext]

/-- Natural spline moments vanish identically on nodal samples of any affine function. -/
theorem splineMoments_affine (a b : ℝ) (n : ℕ) (c₀ c₁ : ℝ) :
    splineMoments a b n (fun r ↦ c₀ + c₁ * equidistantNode a b n r) = 0 := by
  symm
  refine eq_splineMoments_of_tridiag rfl rfl fun i ↦ ?_
  simp only [Pi.zero_apply, mul_zero, add_zero]
  have hd : (c₀ + c₁ * equidistantNode a b n i.castSucc.castSucc) -
      2 * (c₀ + c₁ * equidistantNode a b n i.castSucc.succ) +
      (c₀ + c₁ * equidistantNode a b n i.succ.succ) = 0 := by
    simp only [equidistantNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hd, mul_zero]

end Moments

/-! ### 3. Moment and Grid Witnesses -/

section MomentWitnesses

/-- Positive non-affine witness: on `[0, 2]` with `n = 1` (`3` nodes `0, 1, 2`), interpolating
`![0, 1, 0]` produces nonzero interior moment `M = ![0, -3, 0]`. -/
theorem splineMoments_witness_fin3_bump :
    splineMoments 0 2 1 ![0, 1, 0] = ![0, -3, 0] ∧
      splineMoments 0 2 1 ![0, 1, 0] 1 ≠ 0 := by
  have hstep : equidistantStep 0 2 1 = 1 := by rw [equidistantStep_def]; norm_num
  have hM : splineMoments 0 2 1 ![0, 1, 0] = ![0, -3, 0] := by
    symm
    refine eq_splineMoments_of_tridiag rfl rfl fun i ↦ ?_
    obtain rfl : i = 0 := Fin.eq_zero i
    have hi0 : (0 : Fin 1).castSucc.castSucc = 0 := rfl
    have hi1 : (0 : Fin 1).castSucc.succ = 1 := rfl
    have hi2 : (0 : Fin 1).succ.succ = 2 := rfl
    rw [hstep, hi0, hi1, hi2]; norm_num
  refine ⟨hM, ?_⟩; rw [hM]; norm_num

/-- Negative witness: when `a = b`, `NumericalAnalysis.equidistantNode` is constant and fails
strict monotonicity, justifying the standing `a < b` assumption. -/
theorem not_strictMono_equidistantNode_degenerate :
    ¬ StrictMono (equidistantNode 0 0 1) := by
  intro h
  have hlt := h (by decide : (0 : Fin 3) < 1)
  simp only [equidistantNode_def, equidistantStep_self, mul_zero, add_zero] at hlt
  exact lt_irrefl 0 hlt

end MomentWitnesses

end NumericalAnalysis
