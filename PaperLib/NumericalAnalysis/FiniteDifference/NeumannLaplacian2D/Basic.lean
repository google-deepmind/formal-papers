module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Two-Dimensional Cell-Centered Staggered Neumann Laplacian: Operators, IBP, and M-Matrices

Two-dimensional cell-centered staggered finite-difference calculus on uniform Cartesian grids
with homogeneous Neumann boundary conditions:

1. **Staggered 2D cell-centered Neumann grid and operators**: `neumannCellCoord`,
   `neumannEdgeCoord`, `staggeredGradX`, `staggeredGradY`, `staggeredDiv`,
   `neumannLaplacian2DApply`, `neumannLaplacian2DMatrix`, Kronecker-sum matrix equivalence,
   symmetry, zero row sums, diagonal bounds `[-4 / h^2, 0]`, and nonnegative off-diagonals.
2. **Discrete inner products, norms, and summation by parts**: `cellInner`, `edgeAvgX`, `edgeAvgY`,
   `edgeInnerX`, `edgeInnerY`, `gradInner`, `cellNormSq`, `gradNormSq`, `discreteH1NormSq`,
   `gridLinftyNorm`, $L^2_h$-stability of cell-to-edge averaging, Cauchy–Schwarz and area bounds,
   and discrete integration by parts (`cellInner_neg_neumannLaplacian2DApply_eq_gradInner`,
   `cellInner_neumannLaplacian2DApply_sub_eq`, `cellInner_neumannLaplacian2DApply_self_sub_eq`).
3. **Diagonally dominant M-matrix $\ell^\infty$ coercivity and discrete Grönwall inequalities**:
   `linfty_norm_le_of_sub_diagDom`, `isUnit_sub_of_diagDom`, `neumannLaplacian2DMatrix_diagDom`,
   `linfty_norm_le_of_sub_neumannLaplacian2DMatrix`, `isUnit_sub_neumannLaplacian2DMatrix`,
   `discrete_gronwall_sum_le`, `discrete_gronwall_const_sum_le`, `discrete_gronwall_step_le`,
   `discrete_gronwall_const_step_le`.
4. **Non-vacuity and sharpness witnesses** for the `2 × 2` staggered grid, discrete IBP, and
   diagonally dominant M-matrices.

## References

* Dianming Hou, Zhonghua Qiao, Lili Ju, *A linear doubly stabilized Crank-Nicolson scheme for
  the Allen-Cahn equation with a general mobility*, arXiv:2310.19663 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Kronecker Matrix Topology NNReal

namespace NumericalAnalysis

/-! ### 1. Staggered 2D Cell-Centered Neumann Grid and Operators -/

section GridAndOperators

/-- Cell-center coordinate `((i : ℝ) + 1 / 2) * h` on a uniform cell-centered grid of `M` cells. -/
@[expose]
noncomputable def neumannCellCoord (h : ℝ) {M : ℕ} (i : Fin M) : ℝ := ((i : ℝ) + 1 / 2) * h

theorem neumannCellCoord_def (h : ℝ) {M : ℕ} :
    (neumannCellCoord h : Fin M → ℝ) = fun i : Fin M ↦ ((i : ℝ) + 1 / 2) * h := rfl

@[simp, grind =] theorem neumannCellCoord_apply (h : ℝ) {M : ℕ} (i : Fin M) :
    neumannCellCoord h i = ((i : ℝ) + 1 / 2) * h := rfl

/-- Edge coordinate `(i : ℝ) * h` on a uniform staggered grid of `M + 1` edges. -/
@[expose]
noncomputable def neumannEdgeCoord (h : ℝ) {M : ℕ} (i : Fin (M + 1)) : ℝ := (i : ℝ) * h

theorem neumannEdgeCoord_def (h : ℝ) {M : ℕ} :
    (neumannEdgeCoord h : Fin (M + 1) → ℝ) = fun i : Fin (M + 1) ↦ (i : ℝ) * h := rfl

@[simp, grind =] theorem neumannEdgeCoord_apply (h : ℝ) {M : ℕ} (i : Fin (M + 1)) :
    neumannEdgeCoord h i = (i : ℝ) * h := rfl

/-- Cell-center coordinates lie strictly inside `(0, LΩ)` when `0 < LΩ` and `h = LΩ / M`. -/
theorem neumannCellCoord_mem_Ioo {M : ℕ} {LΩ : ℝ} (hLΩ : 0 < LΩ) (i : Fin M) :
    neumannCellCoord (LΩ / (M : ℝ)) i ∈ Set.Ioo 0 LΩ := by
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hh_pos : 0 < LΩ / (M : ℝ) := div_pos hLΩ hM_real
  have hi_le : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine ⟨by rw [neumannCellCoord_apply]; positivity, ?_⟩
  rw [neumannCellCoord_apply]
  calc ((i : ℝ) + 1 / 2) * (LΩ / (M : ℝ))
      < (M : ℝ) * (LΩ / (M : ℝ)) := mul_lt_mul_of_pos_right (by linarith) hh_pos
    _ = LΩ := mul_div_cancel₀ LΩ hM_real.ne'

/-- Staggered `x`-derivative operator on `Fin M × Fin M → ℝ` with homogeneous Neumann fluxes. -/
@[expose]
noncomputable def staggeredGradX (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    Fin (M + 1) × Fin M → ℝ :=
  fun p ↦ if hi : 0 < p.1.val ∧ p.1.val < M then
    (U (⟨p.1.val, hi.2⟩, p.2) - U (⟨p.1.val - 1, by omega⟩, p.2)) / h else 0

theorem staggeredGradX_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    staggeredGradX M h U = fun p ↦ if hi : 0 < p.1.val ∧ p.1.val < M then
      (U (⟨p.1.val, hi.2⟩, p.2) - U (⟨p.1.val - 1, by omega⟩, p.2)) / h else 0 := rfl

@[simp, grind =] theorem staggeredGradX_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ)
    (p : Fin (M + 1) × Fin M) :
    staggeredGradX M h U p = if hi : 0 < p.1.val ∧ p.1.val < M then
      (U (⟨p.1.val, hi.2⟩, p.2) - U (⟨p.1.val - 1, by omega⟩, p.2)) / h else 0 := rfl

@[simp] theorem staggeredGradX_add (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    staggeredGradX M h (U + V) = staggeredGradX M h U + staggeredGradX M h V := by
  ext p; simp only [staggeredGradX_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem staggeredGradX_sub (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    staggeredGradX M h (U - V) = staggeredGradX M h U - staggeredGradX M h V := by
  ext p; simp only [staggeredGradX_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem staggeredGradX_smul (M : ℕ) (h c : ℝ) (U : Fin M × Fin M → ℝ) :
    staggeredGradX M h (c • U) = c • staggeredGradX M h U := by
  ext p; simp only [staggeredGradX_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem staggeredGradX_const (M : ℕ) (h c : ℝ) :
    staggeredGradX M h (fun _ ↦ c) = 0 := by ext p; simp [staggeredGradX_apply]

/-- Staggered `y`-derivative operator on `Fin M × Fin M → ℝ` with homogeneous Neumann fluxes. -/
@[expose]
noncomputable def staggeredGradY (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    Fin M × Fin (M + 1) → ℝ :=
  fun p ↦ if hj : 0 < p.2.val ∧ p.2.val < M then
    (U (p.1, ⟨p.2.val, hj.2⟩) - U (p.1, ⟨p.2.val - 1, by omega⟩)) / h else 0

theorem staggeredGradY_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    staggeredGradY M h U = fun p ↦ if hj : 0 < p.2.val ∧ p.2.val < M then
      (U (p.1, ⟨p.2.val, hj.2⟩) - U (p.1, ⟨p.2.val - 1, by omega⟩)) / h else 0 := rfl

@[simp, grind =] theorem staggeredGradY_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ)
    (p : Fin M × Fin (M + 1)) :
    staggeredGradY M h U p = if hj : 0 < p.2.val ∧ p.2.val < M then
      (U (p.1, ⟨p.2.val, hj.2⟩) - U (p.1, ⟨p.2.val - 1, by omega⟩)) / h else 0 := rfl

@[simp] theorem staggeredGradY_add (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    staggeredGradY M h (U + V) = staggeredGradY M h U + staggeredGradY M h V := by
  ext p; simp only [staggeredGradY_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem staggeredGradY_sub (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    staggeredGradY M h (U - V) = staggeredGradY M h U - staggeredGradY M h V := by
  ext p; simp only [staggeredGradY_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem staggeredGradY_smul (M : ℕ) (h c : ℝ) (U : Fin M × Fin M → ℝ) :
    staggeredGradY M h (c • U) = c • staggeredGradY M h U := by
  ext p; simp only [staggeredGradY_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem staggeredGradY_const (M : ℕ) (h c : ℝ) :
    staggeredGradY M h (fun _ ↦ c) = 0 := by ext p; simp [staggeredGradY_apply]

/-- Staggered cell-centered divergence operator mapping `(Ux, Uy)` to `Fin M × Fin M → ℝ`. -/
@[expose]
noncomputable def staggeredDiv (M : ℕ) (h : ℝ)
    (Ux : Fin (M + 1) × Fin M → ℝ) (Uy : Fin M × Fin (M + 1) → ℝ) : Fin M × Fin M → ℝ :=
  fun p ↦ (Ux (p.1.succ, p.2) - Ux (p.1.castSucc, p.2)) / h +
    (Uy (p.1, p.2.succ) - Uy (p.1, p.2.castSucc)) / h

theorem staggeredDiv_def (M : ℕ) (h : ℝ)
    (Ux : Fin (M + 1) × Fin M → ℝ) (Uy : Fin M × Fin (M + 1) → ℝ) :
    staggeredDiv M h Ux Uy = fun p ↦ (Ux (p.1.succ, p.2) - Ux (p.1.castSucc, p.2)) / h +
      (Uy (p.1, p.2.succ) - Uy (p.1, p.2.castSucc)) / h := rfl

@[simp, grind =] theorem staggeredDiv_apply (M : ℕ) (h : ℝ)
    (Ux : Fin (M + 1) × Fin M → ℝ) (Uy : Fin M × Fin (M + 1) → ℝ) (p : Fin M × Fin M) :
    staggeredDiv M h Ux Uy p = (Ux (p.1.succ, p.2) - Ux (p.1.castSucc, p.2)) / h +
      (Uy (p.1, p.2.succ) - Uy (p.1, p.2.castSucc)) / h := rfl

@[simp] theorem staggeredDiv_add (M : ℕ) (h : ℝ)
    (Ux Vx : Fin (M + 1) × Fin M → ℝ) (Uy Vy : Fin M × Fin (M + 1) → ℝ) :
    staggeredDiv M h (Ux + Vx) (Uy + Vy) = staggeredDiv M h Ux Uy + staggeredDiv M h Vx Vy := by
  ext p; simp only [staggeredDiv_apply, Pi.add_apply]; ring

@[simp] theorem staggeredDiv_sub (M : ℕ) (h : ℝ)
    (Ux Vx : Fin (M + 1) × Fin M → ℝ) (Uy Vy : Fin M × Fin (M + 1) → ℝ) :
    staggeredDiv M h (Ux - Vx) (Uy - Vy) = staggeredDiv M h Ux Uy - staggeredDiv M h Vx Vy := by
  ext p; simp only [staggeredDiv_apply, Pi.sub_apply]; ring

@[simp] theorem staggeredDiv_smul (M : ℕ) (h c : ℝ)
    (Ux : Fin (M + 1) × Fin M → ℝ) (Uy : Fin M × Fin (M + 1) → ℝ) :
    staggeredDiv M h (c • Ux) (c • Uy) = c • staggeredDiv M h Ux Uy := by
  ext p; simp only [staggeredDiv_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem staggeredDiv_const (M : ℕ) (h cx cy : ℝ) :
    staggeredDiv M h (fun _ ↦ cx) (fun _ ↦ cy) = 0 := by ext p; simp [staggeredDiv_apply]

/-- Two-dimensional cell-centered staggered Neumann Laplacian operator `Δ_h U = ∇_h · (∇_h U)`. -/
@[expose]
noncomputable def neumannLaplacian2DApply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    Fin M × Fin M → ℝ :=
  staggeredDiv M h (staggeredGradX M h U) (staggeredGradY M h U)

theorem neumannLaplacian2DApply_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    neumannLaplacian2DApply M h U =
      staggeredDiv M h (staggeredGradX M h U) (staggeredGradY M h U) := rfl

@[simp, grind =] theorem neumannLaplacian2DApply_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ)
    (p : Fin M × Fin M) :
    neumannLaplacian2DApply M h U p =
      staggeredDiv M h (staggeredGradX M h U) (staggeredGradY M h U) p := rfl

@[simp] theorem neumannLaplacian2DApply_add (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    neumannLaplacian2DApply M h (U + V) =
      neumannLaplacian2DApply M h U + neumannLaplacian2DApply M h V := by
  rw [neumannLaplacian2DApply_def, staggeredGradX_add, staggeredGradY_add, staggeredDiv_add]; rfl

@[simp] theorem neumannLaplacian2DApply_sub (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    neumannLaplacian2DApply M h (U - V) =
      neumannLaplacian2DApply M h U - neumannLaplacian2DApply M h V := by
  rw [neumannLaplacian2DApply_def, staggeredGradX_sub, staggeredGradY_sub, staggeredDiv_sub]; rfl

@[simp] theorem neumannLaplacian2DApply_smul (M : ℕ) (h c : ℝ) (U : Fin M × Fin M → ℝ) :
    neumannLaplacian2DApply M h (c • U) = c • neumannLaplacian2DApply M h U := by
  rw [neumannLaplacian2DApply_def, staggeredGradX_smul, staggeredGradY_smul, staggeredDiv_smul]; rfl

@[simp] theorem neumannLaplacian2DApply_const (M : ℕ) (h c : ℝ) :
    neumannLaplacian2DApply M h (fun _ ↦ c) = 0 := by
  rw [neumannLaplacian2DApply_def, staggeredGradX_const, staggeredGradY_const]
  exact staggeredDiv_const M h 0 0

/-- Matrix representation of the 2D cell-centered staggered Neumann Laplacian on `Fin M × Fin M`. -/
@[expose]
noncomputable def neumannLaplacian2DMatrix (M : ℕ) (h : ℝ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  Matrix.kroneckerSum
    (-(1 / h ^ 2) • Matrix.neumannLaplacian1D M)
    (-(1 / h ^ 2) • Matrix.neumannLaplacian1D M)

theorem neumannLaplacian2DMatrix_def (M : ℕ) (h : ℝ) :
    neumannLaplacian2DMatrix M h =
      Matrix.kroneckerSum (-(1 / h ^ 2) • Matrix.neumannLaplacian1D M)
        (-(1 / h ^ 2) • Matrix.neumannLaplacian1D M) := rfl

@[simp, grind =] theorem neumannLaplacian2DMatrix_apply (M : ℕ) (h : ℝ) (p q : Fin M × Fin M) :
    neumannLaplacian2DMatrix M h p q =
      (if p.2 = q.2 then -(1 / h ^ 2) * Matrix.neumannLaplacian1D M p.1 q.1 else 0) +
        (if p.1 = q.1 then -(1 / h ^ 2) * Matrix.neumannLaplacian1D M p.2 q.2 else 0) := by
  rw [neumannLaplacian2DMatrix_def, Matrix.kroneckerSum_apply]
  simp [Matrix.smul_apply, smul_eq_mul]

private lemma neumannLaplacian1D_mulVec_eq_staggered (M : ℕ) (h : ℝ) (x : Fin M → ℝ) (i : Fin M) :
    ((-(1 / h ^ 2) • Matrix.neumannLaplacian1D M) *ᵥ x) i =
      ((if hi : 0 < (i.succ : ℕ) ∧ (i.succ : ℕ) < M then
          (x ⟨i.succ, hi.2⟩ - x ⟨(i.succ : ℕ) - 1, by omega⟩) / h else 0) -
       (if hi : 0 < (i.castSucc : ℕ) ∧ (i.castSucc : ℕ) < M then
          (x ⟨i.castSucc, hi.2⟩ - x ⟨(i.castSucc : ℕ) - 1, by omega⟩) / h else 0)) / h := by
  have hM : 0 < M := Nat.zero_lt_of_lt i.isLt
  let f : ℤ → ℝ := fun r ↦
    x ⟨min r.toNat (M - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
  have hf_fin : ∀ j : Fin M, f (j.val : ℤ) = x j := fun j ↦ by
    dsimp [f]; congr 1; ext; simp [Nat.min_eq_left (by omega : j.val ≤ M - 1)]
  have hf_neg1 : f (-1) = f 0 := rfl
  have hf_M : f (M : ℤ) = f ((M : ℤ) - 1) := by
    dsimp [f]; congr 1; ext
    simp only [show ((M : ℤ) - 1).toNat = M - 1 by omega]
    omega
  have h1d : (Matrix.neumannLaplacian1D M *ᵥ x) i =
      2 * f (i.val : ℤ) - f ((i.val : ℤ) - 1) - f ((i.val : ℤ) + 1) := by
    have hmul : Matrix.neumannLaplacian1D M *ᵥ x =
        (Matrix.neumannDiffMatrix M)ᵀ *ᵥ (Matrix.neumannDiffMatrix M *ᵥ x) := by
      rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff, Matrix.mulVec_mulVec]
    have hdiff : ∀ r : Fin (M - 1),
        (Matrix.neumannDiffMatrix M *ᵥ x) r = f ((r.val : ℤ) + 1) - f (r.val : ℤ) := fun r ↦ by
      rw [Matrix.neumannDiffMatrix_mulVec, ← hf_fin ⟨r.val +
          1, by omega⟩, ← hf_fin ⟨r.val, by omega⟩]
      push_cast; rfl
    have htr : ∀ w : Fin (M - 1) → ℝ, ((Matrix.neumannDiffMatrix M)ᵀ *ᵥ w) i =
        (if h1 : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0) -
          (if h2 : i.val + 1 < M then w ⟨i.val, by omega⟩ else 0) := fun w ↦ by
      have hpt : ∀ r : Fin (M - 1), Matrix.neumannDiffMatrix M r i * w r =
          (if i.val = r.val + 1 then w r else 0) - (if i.val = r.val then w r else 0) := fun r ↦ by
        simp only [Matrix.neumannDiffMatrix_apply]; split_ifs <;> try omega
        all_goals ring
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      simp_rw [hpt, Finset.sum_sub_distrib]
      congr 1
      · split_ifs with h1
        · have heq : ∀ r : Fin (M - 1),
              (if i.val = r.val + 1 then w r else 0) = if r =
                  ⟨i.val - 1, by omega⟩ then w r else 0 :=
            fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
          simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]
      · split_ifs with h2
        · have heq : ∀ r : Fin (M - 1),
              (if i.val = r.val then w r else 0) = if r = ⟨i.val, by omega⟩ then w r else 0 :=
            fun r ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
          simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · exact Finset.sum_eq_zero fun r _ ↦ by split_ifs <;> [omega; rfl]
    rw [hmul, htr]
    have ha : (if h1 : 0 < i.val then (Matrix.neumannDiffMatrix M *ᵥ x) ⟨i.val - 1, by omega⟩
        else 0) = f (i.val : ℤ) - f ((i.val : ℤ) - 1) := by
      split_ifs with h1
      · rw [hdiff, show (((i.val - 1 : ℕ) : ℤ) + 1) = (i.val : ℤ) by omega,
          show ((i.val - 1 : ℕ) : ℤ) = (i.val : ℤ) - 1 by omega]
      · rw [show i.val = 0 by omega, Nat.cast_zero, zero_sub, hf_neg1, sub_self]
    have hb : (if h2 : i.val + 1 < M then (Matrix.neumannDiffMatrix M *ᵥ x) ⟨i.val, by omega⟩
        else 0) = f ((i.val : ℤ) + 1) - f (i.val : ℤ) := by
      split_ifs with h2
      · rw [hdiff]
      · rw [show (i.val : ℤ) + 1 = (M : ℤ) by omega, show (i.val : ℤ) = (M : ℤ) - 1 by omega,
          hf_M, sub_self]
    rw [ha, hb]; ring
  have hstep : ∀ k : Fin (M + 1),
      (if hk : 0 < k.val ∧ k.val < M then (x ⟨k.val, hk.2⟩ - x ⟨k.val - 1, by omega⟩) / h else 0) =
        (f (k.val : ℤ) - f ((k.val : ℤ) - 1)) / h := fun k ↦ by
    split_ifs with hk
    · rw [← hf_fin ⟨k.val, hk.2⟩, ← hf_fin ⟨k.val - 1, by omega⟩]; congr 2; rw [Nat.cast_pred hk.1]
    · rcases (by have := k.isLt; omega : k.val = 0 ∨ k.val = M) with hk0 | hkM
      · rw [hk0, Nat.cast_zero, zero_sub, hf_neg1, sub_self, zero_div]
      · rw [hkM, hf_M, sub_self, zero_div]
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, h1d, hstep i.succ, hstep i.castSucc,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
    show (i.val : ℤ) + 1 - 1 = (i.val : ℤ) by ring]
  ring

/-- The matrix-vector product `neumannLaplacian2DMatrix M h *ᵥ U` equals
`neumannLaplacian2DApply M h U`. -/
theorem neumannLaplacian2DMatrix_mulVec_eq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    neumannLaplacian2DMatrix M h *ᵥ U = neumannLaplacian2DApply M h U := by
  ext ⟨i, j⟩
  rw [neumannLaplacian2DMatrix_def, Matrix.kroneckerSum_mulVec_apply,
    neumannLaplacian1D_mulVec_eq_staggered, neumannLaplacian1D_mulVec_eq_staggered,
    neumannLaplacian2DApply_apply, staggeredDiv_apply]
  rfl

/-- `NumericalAnalysis.neumannLaplacian2DMatrix M h` is symmetric. -/
theorem neumannLaplacian2DMatrix_isSymm (M : ℕ) (h : ℝ) :
    (neumannLaplacian2DMatrix M h).IsSymm := by
  rw [neumannLaplacian2DMatrix_def]
  exact ((Matrix.isSymm_neumannLaplacian1D M).smul (-(1 / h ^ 2))).kroneckerSum
    ((Matrix.isSymm_neumannLaplacian1D M).smul (-(1 / h ^ 2)))

/-- Every row of `NumericalAnalysis.neumannLaplacian2DMatrix M h` sums to `0`. -/
theorem neumannLaplacian2DMatrix_row_sum (M : ℕ) (h : ℝ) (p : Fin M × Fin M) :
    ∑ q : Fin M × Fin M, neumannLaplacian2DMatrix M h p q = 0 := by
  have h1 : (∑ q : Fin M × Fin M, neumannLaplacian2DMatrix M h p q) =
      (neumannLaplacian2DMatrix M h *ᵥ fun _ ↦ 1) p := by simp [Matrix.mulVec, dotProduct]
  rw [h1, neumannLaplacian2DMatrix_mulVec_eq, neumannLaplacian2DApply_const, Pi.zero_apply]

/-- Every diagonal entry of `NumericalAnalysis.neumannLaplacian2DMatrix M h` is nonpositive. -/
theorem neumannLaplacian2DMatrix_diag_nonpos (M : ℕ) (h : ℝ) (p : Fin M × Fin M) :
    neumannLaplacian2DMatrix M h p p ≤ 0 := by
  have h1d : ∀ i : Fin M, -(1 / h ^ 2) * Matrix.neumannLaplacian1D M i i ≤ 0 := fun i ↦ by
    simp only [Matrix.neumannLaplacian1D_apply, ite_true]
    have hh : 0 ≤ 1 / h ^ 2 := by positivity
    split_ifs <;> nlinarith
  rw [neumannLaplacian2DMatrix_apply]; simp only [ite_true]
  exact add_nonpos (h1d p.1) (h1d p.2)

/-- Every diagonal entry of `NumericalAnalysis.neumannLaplacian2DMatrix M h` satisfies
`-4 / h ^ 2 ≤ neumannLaplacian2DMatrix M h p p`. -/
theorem neumannLaplacian2DMatrix_diag_ge (M : ℕ) (h : ℝ) (p : Fin M × Fin M) :
    -4 / h ^ 2 ≤ neumannLaplacian2DMatrix M h p p := by
  have h1d : ∀ i : Fin M, -2 / h ^ 2 ≤ -(1 / h ^ 2) * Matrix.neumannLaplacian1D M i i := fun i ↦ by
    simp only [Matrix.neumannLaplacian1D_apply, ite_true]
    have hh : 0 ≤ 1 / h ^ 2 := by positivity
    have hle : (if M ≤ 1 then (0 : ℝ) else if i.val = 0 ∨ i.val + 1 = M then 1 else 2) ≤ 2 := by
      split_ifs <;> norm_num
    nlinarith [show -2 / h ^ 2 = -(1 / h ^ 2) * 2 by ring]
  rw [neumannLaplacian2DMatrix_apply]; simp only [ite_true]
  linarith [h1d p.1, h1d p.2, show -4 / h ^ 2 = -2 / h ^ 2 + -2 / h ^ 2 by ring]

/-- Every off-diagonal entry of `NumericalAnalysis.neumannLaplacian2DMatrix M h` is nonnegative. -/
theorem neumannLaplacian2DMatrix_offDiag_nonneg (M : ℕ) (h : ℝ) {p q : Fin M × Fin M}
    (hpq : p ≠ q) : 0 ≤ neumannLaplacian2DMatrix M h p q := by
  have h1d : ∀ i j : Fin M, i ≠ j → 0 ≤ -(1 / h ^ 2) * Matrix.neumannLaplacian1D M i j := by
    intro i j hij
    simp only [Matrix.neumannLaplacian1D_apply, Fin.val_eq_val, hij, ite_false]
    have hh : 0 ≤ 1 / h ^ 2 := by positivity
    split_ifs <;> nlinarith
  rw [neumannLaplacian2DMatrix_apply]
  refine add_nonneg ?_ ?_
  · split_ifs with h2
    · exact h1d p.1 q.1 fun h1 ↦ hpq (Prod.ext h1 h2)
    · exact le_rfl
  · split_ifs with h1
    · exact h1d p.2 q.2 fun h2 ↦ hpq (Prod.ext h1 h2)
    · exact le_rfl

end GridAndOperators

/-! ### 2. Discrete Inner Products, Norms, and Summation by Parts -/

section InnerProductsAndNorms

/-- Cell-centered discrete $L^2_h$ inner product `h^2 * ∑ p, U p * V p` on `Fin M × Fin M`. -/
@[expose]
def cellInner (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Fin M × Fin M, U p * V p

theorem cellInner_def (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h U V = h ^ 2 * ∑ p : Fin M × Fin M, U p * V p := rfl

@[simp, grind =] theorem cellInner_apply (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h U V = h ^ 2 * ∑ p : Fin M × Fin M, U p * V p := rfl

theorem cellInner_comm (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h U V = cellInner M h V U := by simp only [cellInner_apply, mul_comm]

theorem cellInner_add_left (M : ℕ) (h : ℝ) (U V W : Fin M × Fin M → ℝ) :
    cellInner M h (U + V) W = cellInner M h U W + cellInner M h V W := by
  simp only [cellInner_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem cellInner_add_right (M : ℕ) (h : ℝ) (U V W : Fin M × Fin M → ℝ) :
    cellInner M h U (V + W) = cellInner M h U V + cellInner M h U W := by
  simp only [cellInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cellInner_sub_left (M : ℕ) (h : ℝ) (U V W : Fin M × Fin M → ℝ) :
    cellInner M h (U - V) W = cellInner M h U W - cellInner M h V W := by
  simp only [cellInner_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem cellInner_sub_right (M : ℕ) (h : ℝ) (U V W : Fin M × Fin M → ℝ) :
    cellInner M h U (V - W) = cellInner M h U V - cellInner M h U W := by
  simp only [cellInner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cellInner_smul_left (M : ℕ) (h c : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h (c • U) V = c * cellInner M h U V := by
  simp only [cellInner_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem cellInner_smul_right (M : ℕ) (h c : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h U (c • V) = c * cellInner M h U V := by
  rw [cellInner_comm, cellInner_smul_left, cellInner_comm]

theorem cellInner_zero_left (M : ℕ) (h : ℝ) (V : Fin M × Fin M → ℝ) :
    cellInner M h 0 V = 0 := by simp [cellInner_apply]

theorem cellInner_zero_right (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellInner M h U 0 = 0 := by simp [cellInner_apply]

/-- Homogeneous Neumann cell-to-edge averaging operator in `x`. -/
@[expose]
noncomputable def edgeAvgX (M : ℕ) (U : Fin M × Fin M → ℝ) : Fin (M + 1) × Fin M → ℝ :=
  fun p ↦ if _h0 : p.1.val = 0 then U (⟨0, Nat.zero_lt_of_lt p.2.isLt⟩, p.2)
    else if hM : p.1.val < M then (U (⟨p.1.val, hM⟩, p.2) + U (⟨p.1.val - 1, by omega⟩, p.2)) / 2
    else U (⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2.isLt) zero_lt_one⟩, p.2)

theorem edgeAvgX_def (M : ℕ) (U : Fin M × Fin M → ℝ) :
    edgeAvgX M U = fun p ↦ if _h0 : p.1.val = 0 then U (⟨0, Nat.zero_lt_of_lt p.2.isLt⟩, p.2)
      else if hM : p.1.val < M then (U (⟨p.1.val, hM⟩, p.2) + U (⟨p.1.val - 1, by omega⟩, p.2)) / 2
      else U (⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2.isLt) zero_lt_one⟩, p.2) := rfl

@[simp, grind =] theorem edgeAvgX_apply (M : ℕ) (U : Fin M × Fin M → ℝ)
    (p : Fin (M + 1) × Fin M) :
    edgeAvgX M U p = if _h0 : p.1.val = 0 then U (⟨0, Nat.zero_lt_of_lt p.2.isLt⟩, p.2)
      else if hM : p.1.val < M then (U (⟨p.1.val, hM⟩, p.2) + U (⟨p.1.val - 1, by omega⟩, p.2)) / 2
      else U (⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2.isLt) zero_lt_one⟩, p.2) := rfl

@[simp] theorem edgeAvgX_add (M : ℕ) (U V : Fin M × Fin M → ℝ) :
    edgeAvgX M (U + V) = edgeAvgX M U + edgeAvgX M V := by
  ext p; simp only [edgeAvgX_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem edgeAvgX_sub (M : ℕ) (U V : Fin M × Fin M → ℝ) :
    edgeAvgX M (U - V) = edgeAvgX M U - edgeAvgX M V := by
  ext p; simp only [edgeAvgX_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem edgeAvgX_smul (M : ℕ) (c : ℝ) (U : Fin M × Fin M → ℝ) :
    edgeAvgX M (c • U) = c • edgeAvgX M U := by
  ext p; simp only [edgeAvgX_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem edgeAvgX_const (M : ℕ) (c : ℝ) : edgeAvgX M (fun _ ↦ c) = fun _ ↦ c := by
  ext p; simp only [edgeAvgX_apply]; split_ifs <;> ring

/-- Homogeneous Neumann cell-to-edge averaging operator in `y`. -/
@[expose]
noncomputable def edgeAvgY (M : ℕ) (U : Fin M × Fin M → ℝ) : Fin M × Fin (M + 1) → ℝ :=
  fun p ↦ if _h0 : p.2.val = 0 then U (p.1, ⟨0, Nat.zero_lt_of_lt p.1.isLt⟩)
    else if hM : p.2.val < M then (U (p.1, ⟨p.2.val, hM⟩) + U (p.1, ⟨p.2.val - 1, by omega⟩)) / 2
    else U (p.1, ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.1.isLt) zero_lt_one⟩)

theorem edgeAvgY_def (M : ℕ) (U : Fin M × Fin M → ℝ) :
    edgeAvgY M U = fun p ↦ if _h0 : p.2.val = 0 then U (p.1, ⟨0, Nat.zero_lt_of_lt p.1.isLt⟩)
      else if hM : p.2.val < M then (U (p.1, ⟨p.2.val, hM⟩) + U (p.1, ⟨p.2.val - 1, by omega⟩)) / 2
      else U (p.1, ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.1.isLt) zero_lt_one⟩) := rfl

@[simp, grind =] theorem edgeAvgY_apply (M : ℕ) (U : Fin M × Fin M → ℝ)
    (p : Fin M × Fin (M + 1)) :
    edgeAvgY M U p = if _h0 : p.2.val = 0 then U (p.1, ⟨0, Nat.zero_lt_of_lt p.1.isLt⟩)
      else if hM : p.2.val < M then (U (p.1, ⟨p.2.val, hM⟩) + U (p.1, ⟨p.2.val - 1, by omega⟩)) / 2
      else U (p.1, ⟨M - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.1.isLt) zero_lt_one⟩) := rfl

@[simp] theorem edgeAvgY_add (M : ℕ) (U V : Fin M × Fin M → ℝ) :
    edgeAvgY M (U + V) = edgeAvgY M U + edgeAvgY M V := by
  ext p; simp only [edgeAvgY_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem edgeAvgY_sub (M : ℕ) (U V : Fin M × Fin M → ℝ) :
    edgeAvgY M (U - V) = edgeAvgY M U - edgeAvgY M V := by
  ext p; simp only [edgeAvgY_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem edgeAvgY_smul (M : ℕ) (c : ℝ) (U : Fin M × Fin M → ℝ) :
    edgeAvgY M (c • U) = c • edgeAvgY M U := by
  ext p; simp only [edgeAvgY_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem edgeAvgY_const (M : ℕ) (c : ℝ) : edgeAvgY M (fun _ ↦ c) = fun _ ↦ c := by
  ext p; simp only [edgeAvgY_apply]; split_ifs <;> ring

/-- Quadrature-weighted discrete $L^2_h$ inner product on `x`-edges `Fin (M + 1) × Fin M`. -/
@[expose]
noncomputable def edgeInnerX (M : ℕ) (h : ℝ) (Ux Vx : Fin (M + 1) × Fin M → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Fin (M + 1) × Fin M,
    (if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) * (Ux p * Vx p)

theorem edgeInnerX_def (M : ℕ) (h : ℝ) (Ux Vx : Fin (M + 1) × Fin M → ℝ) :
    edgeInnerX M h Ux Vx = h ^ 2 * ∑ p : Fin (M + 1) × Fin M,
      (if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) * (Ux p * Vx p) := rfl

@[simp, grind =] theorem edgeInnerX_apply (M : ℕ) (h : ℝ) (Ux Vx : Fin (M + 1) × Fin M → ℝ) :
    edgeInnerX M h Ux Vx = h ^ 2 * ∑ p : Fin (M + 1) × Fin M,
      (if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) * (Ux p * Vx p) := rfl

/-- Quadrature-weighted discrete $L^2_h$ inner product on `y`-edges `Fin M × Fin (M + 1)`. -/
@[expose]
noncomputable def edgeInnerY (M : ℕ) (h : ℝ) (Uy Vy : Fin M × Fin (M + 1) → ℝ) : ℝ :=
  h ^ 2 * ∑ p : Fin M × Fin (M + 1),
    (if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) * (Uy p * Vy p)

theorem edgeInnerY_def (M : ℕ) (h : ℝ) (Uy Vy : Fin M × Fin (M + 1) → ℝ) :
    edgeInnerY M h Uy Vy = h ^ 2 * ∑ p : Fin M × Fin (M + 1),
      (if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) * (Uy p * Vy p) := rfl

@[simp, grind =] theorem edgeInnerY_apply (M : ℕ) (h : ℝ) (Uy Vy : Fin M × Fin (M + 1) → ℝ) :
    edgeInnerY M h Uy Vy = h ^ 2 * ∑ p : Fin M × Fin (M + 1),
      (if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) * (Uy p * Vy p) := rfl

/-- Combined staggered vector-field inner product
`edgeInnerX M h F.1 G.1 + edgeInnerY M h F.2 G.2`. -/
@[expose]
noncomputable def gradInner (M : ℕ) (h : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) : ℝ :=
  edgeInnerX M h F.1 G.1 + edgeInnerY M h F.2 G.2

theorem gradInner_def (M : ℕ) (h : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F G = edgeInnerX M h F.1 G.1 + edgeInnerY M h F.2 G.2 := rfl

@[simp, grind =] theorem gradInner_apply (M : ℕ) (h : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F G = edgeInnerX M h F.1 G.1 + edgeInnerY M h F.2 G.2 := rfl

theorem gradInner_comm (M : ℕ) (h : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F G = gradInner M h G F := by
  simp only [gradInner_apply, edgeInnerX_apply, edgeInnerY_apply,
    mul_comm (F.1 _), mul_comm (F.2 _)]

theorem gradInner_add_left (M : ℕ) (h : ℝ)
    (F₁ F₂ G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h (F₁ + F₂) G = gradInner M h F₁ G + gradInner M h F₂ G := by
  simp only [gradInner_apply, edgeInnerX_apply, edgeInnerY_apply, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

theorem gradInner_add_right (M : ℕ) (h : ℝ)
    (F G₁ G₂ : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F (G₁ + G₂) = gradInner M h F G₁ + gradInner M h F G₂ := by
  rw [gradInner_comm, gradInner_add_left, gradInner_comm M h G₁ F, gradInner_comm M h G₂ F]

theorem gradInner_sub_left (M : ℕ) (h : ℝ)
    (F₁ F₂ G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h (F₁ - F₂) G = gradInner M h F₁ G - gradInner M h F₂ G := by
  simp only [gradInner_apply, edgeInnerX_apply, edgeInnerY_apply, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring

theorem gradInner_sub_right (M : ℕ) (h : ℝ)
    (F G₁ G₂ : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F (G₁ - G₂) = gradInner M h F G₁ - gradInner M h F G₂ := by
  rw [gradInner_comm, gradInner_sub_left, gradInner_comm M h G₁ F, gradInner_comm M h G₂ F]

theorem gradInner_smul_left (M : ℕ) (h c : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h (c • F) G = c * gradInner M h F G := by
  simp only [gradInner_apply, edgeInnerX_apply, edgeInnerY_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul]
  have hx : ∀ p : Fin (M + 1) × Fin M,
      (if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) * (c * F.1 p * G.1 p) =
        c * ((if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) * (F.1 p * G.1 p)) :=
    fun _ ↦ by ring
  have hy : ∀ p : Fin M × Fin (M + 1),
      (if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) * (c * F.2 p * G.2 p) =
        c * ((if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) * (F.2 p * G.2 p)) :=
    fun _ ↦ by ring
  simp_rw [hx, hy, ← Finset.mul_sum]; ring

theorem gradInner_smul_right (M : ℕ) (h c : ℝ)
    (F G : (Fin (M + 1) × Fin M → ℝ) × (Fin M × Fin (M + 1) → ℝ)) :
    gradInner M h F (c • G) = c * gradInner M h F G := by
  rw [gradInner_comm, gradInner_smul_left, gradInner_comm]

/-- Squared discrete $L^2_h$ norm `cellInner M h U U` of a cell-centered grid function. -/
@[expose]
def cellNormSq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) : ℝ := cellInner M h U U

theorem cellNormSq_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellNormSq M h U = cellInner M h U U := rfl

@[simp, grind =] theorem cellNormSq_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellNormSq M h U = h ^ 2 * ∑ p : Fin M × Fin M, U p ^ 2 := by
  rw [cellNormSq_def, cellInner_apply]; simp only [sq]

theorem cellNormSq_nonneg (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) : 0 ≤ cellNormSq M h U := by
  rw [cellNormSq_apply]
  exact mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ sq_nonneg (U p))

theorem cellNormSq_smul (M : ℕ) (h c : ℝ) (U : Fin M × Fin M → ℝ) :
    cellNormSq M h (c • U) = c ^ 2 * cellNormSq M h U := by
  rw [cellNormSq_def, cellInner_smul_left, cellInner_smul_right, ← cellNormSq_def]; ring

/-- Squared discrete gradient seminorm `gradInner M h (∇_h U) (∇_h U)`. -/
@[expose]
noncomputable def gradNormSq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) : ℝ :=
  gradInner M h (staggeredGradX M h U, staggeredGradY M h U)
    (staggeredGradX M h U, staggeredGradY M h U)

theorem gradNormSq_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    gradNormSq M h U =
      gradInner M h (staggeredGradX M h U, staggeredGradY M h U)
        (staggeredGradX M h U, staggeredGradY M h U) := rfl

@[simp, grind =] theorem gradNormSq_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    gradNormSq M h U =
      h ^ 2 * ∑ p : Fin (M + 1) × Fin M, staggeredGradX M h U p ^ 2 +
        h ^ 2 * ∑ p : Fin M × Fin (M + 1), staggeredGradY M h U p ^ 2 := by
  rw [gradNormSq_def, gradInner_apply, edgeInnerX_apply, edgeInnerY_apply]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only
    by_cases hp : p.1.val = 0 ∨ p.1.val = M
    · have hnot : ¬ (0 < p.1.val ∧ p.1.val < M) := by omega
      rw [staggeredGradX_apply, dite_eq_right hnot, mul_zero, mul_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right hp, one_mul, sq]
  · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only
    by_cases hp : p.2.val = 0 ∨ p.2.val = M
    · have hnot : ¬ (0 < p.2.val ∧ p.2.val < M) := by omega
      rw [staggeredGradY_apply, dite_eq_right hnot, mul_zero, mul_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right hp, one_mul, sq]

theorem gradNormSq_nonneg (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) : 0 ≤ gradNormSq M h U := by
  rw [gradNormSq_apply]
  exact add_nonneg
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _))
    (mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ sq_nonneg _))

theorem gradNormSq_smul (M : ℕ) (h c : ℝ) (U : Fin M × Fin M → ℝ) :
    gradNormSq M h (c • U) = c ^ 2 * gradNormSq M h U := by
  rw [gradNormSq_def, staggeredGradX_smul, staggeredGradY_smul]
  change gradInner M h (c • (staggeredGradX M h U, staggeredGradY M h U))
    (c • (staggeredGradX M h U, staggeredGradY M h U)) = c ^ 2 * gradNormSq M h U
  rw [gradInner_smul_left, gradInner_smul_right, ← gradNormSq_def]; ring

theorem gradNormSq_const (M : ℕ) (h c : ℝ) : gradNormSq M h (fun _ ↦ c) = 0 := by
  simp [gradNormSq_apply]

/-- Squared discrete $H^1_h$ norm `cellNormSq M h U + gradNormSq M h U`. -/
@[expose]
noncomputable def discreteH1NormSq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) : ℝ :=
  cellNormSq M h U + gradNormSq M h U

theorem discreteH1NormSq_def (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteH1NormSq M h U = cellNormSq M h U + gradNormSq M h U := rfl

@[simp, grind =] theorem discreteH1NormSq_apply (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    discreteH1NormSq M h U = cellNormSq M h U + gradNormSq M h U := rfl

theorem discreteH1NormSq_nonneg (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    0 ≤ discreteH1NormSq M h U := add_nonneg (cellNormSq_nonneg M h U) (gradNormSq_nonneg M h U)

theorem cellNormSq_le_discreteH1NormSq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellNormSq M h U ≤ discreteH1NormSq M h U := le_add_of_nonneg_right (gradNormSq_nonneg M h U)

theorem gradNormSq_le_discreteH1NormSq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    gradNormSq M h U ≤ discreteH1NormSq M h U := le_add_of_nonneg_left (cellNormSq_nonneg M h U)

/-- Discrete $\ell^\infty$ grid norm `max_i |u i|` defined via `Finset.univ.sup fun i ↦ ‖u i‖₊`. -/
@[expose]
noncomputable def gridLinftyNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ ‖u i‖₊ : ℝ≥0) : ℝ)

theorem gridLinftyNorm_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    gridLinftyNorm u = ((Finset.univ.sup fun i : ι ↦ ‖u i‖₊ : ℝ≥0) : ℝ) := rfl

theorem gridLinftyNorm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ gridLinftyNorm u :=
  NNReal.coe_nonneg _

theorem abs_apply_le_gridLinftyNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) (i : ι) :
    |u i| ≤ gridLinftyNorm u := by
  rw [gridLinftyNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : ι ↦ ‖u j‖₊) (Finset.mem_univ i))

theorem gridLinftyNorm_le_iff {ι : Type*} [Fintype ι] {u : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    gridLinftyNorm u ≤ c ↔ ∀ i : ι, |u i| ≤ c := by
  constructor
  · exact fun h i ↦ (abs_apply_le_gridLinftyNorm u i).trans h
  · intro h
    rw [gridLinftyNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro i _; rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact h i

theorem gridLinftyNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    gridLinftyNorm (u + v) ≤ gridLinftyNorm u + gridLinftyNorm v := by
  rw [gridLinftyNorm_le_iff (add_nonneg (gridLinftyNorm_nonneg u) (gridLinftyNorm_nonneg v))]
  intro i
  exact (abs_add_le (u i) (v i)).trans
    (add_le_add (abs_apply_le_gridLinftyNorm u i) (abs_apply_le_gridLinftyNorm v i))

theorem gridLinftyNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    gridLinftyNorm (u - v) ≤ gridLinftyNorm u + gridLinftyNorm v := by
  rw [gridLinftyNorm_le_iff (add_nonneg (gridLinftyNorm_nonneg u) (gridLinftyNorm_nonneg v))]
  intro i
  exact (abs_sub (u i) (v i)).trans
    (add_le_add (abs_apply_le_gridLinftyNorm u i) (abs_apply_le_gridLinftyNorm v i))

theorem gridLinftyNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    gridLinftyNorm (c • u) = |c| * gridLinftyNorm u := by
  refine le_antisymm ?_ ?_
  · rw [gridLinftyNorm_le_iff (mul_nonneg (abs_nonneg c) (gridLinftyNorm_nonneg u))]
    intro i; rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_gridLinftyNorm u i) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [gridLinftyNorm_nonneg]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos, div_eq_inv_mul,
        gridLinftyNorm_le_iff (mul_nonneg (inv_nonneg.mpr hc_pos.le) (gridLinftyNorm_nonneg _))]
      intro i
      rw [show |u i| = |c|⁻¹ * |(c • u) i| by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, inv_mul_cancel_left₀ hc_pos.ne']]
      exact mul_le_mul_of_nonneg_left (abs_apply_le_gridLinftyNorm (c • u) i)
        (inv_nonneg.mpr hc_pos.le)

@[simp] theorem gridLinftyNorm_zero {ι : Type*} [Fintype ι] :
    gridLinftyNorm (0 : ι → ℝ) = 0 := by
  refine le_antisymm ?_ (gridLinftyNorm_nonneg _); rw [gridLinftyNorm_le_iff le_rfl]; simp

theorem gridLinftyNorm_eq_zero_iff {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    gridLinftyNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h; ext i; exact abs_nonpos_iff.mp (h ▸ abs_apply_le_gridLinftyNorm u i)
  · rintro rfl; exact gridLinftyNorm_zero

theorem exists_abs_eq_gridLinftyNorm {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    ∃ i : ι, gridLinftyNorm u = |u i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j : ι ↦ ‖u j‖₊
  exact ⟨i, by rw [gridLinftyNorm_def, hi, coe_nnNorm, Real.norm_eq_abs]⟩

/-- $L^2_h$ norm squared is bounded by domain area times $\ell^\infty$ norm squared. -/
theorem cellNormSq_le_area_mul_gridLinftyNorm_sq (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellNormSq M h U ≤ ((M : ℝ) * h) ^ 2 * gridLinftyNorm U ^ 2 := by
  rw [cellNormSq_apply]
  have hsum : (∑ p : Fin M × Fin M, U p ^ 2) ≤ (M : ℝ) ^ 2 * gridLinftyNorm U ^ 2 := by
    calc (∑ p : Fin M × Fin M, U p ^ 2)
        ≤ ∑ _ : Fin M × Fin M, gridLinftyNorm U ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [← sq_abs (U p)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_gridLinftyNorm U p) 2
      _ = (M : ℝ) ^ 2 * gridLinftyNorm U ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
  calc h ^ 2 * ∑ p : Fin M × Fin M, U p ^ 2
      ≤ h ^ 2 * ((M : ℝ) ^ 2 * gridLinftyNorm U ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    _ = ((M : ℝ) * h) ^ 2 * gridLinftyNorm U ^ 2 := by ring

/-- Discrete Cauchy–Schwarz inequality for `NumericalAnalysis.cellInner`. -/
theorem cellInner_cauchy_schwarz (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h U V ^ 2 ≤ cellNormSq M h U * cellNormSq M h V := by
  rw [cellInner_apply, cellNormSq_apply, cellNormSq_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin M)) U V
  calc (h ^ 2 * ∑ p : Fin M × Fin M, U p * V p) ^ 2
      = (h ^ 2) ^ 2 * (∑ p : Fin M × Fin M, U p * V p) ^ 2 := by ring
    _ ≤ (h ^ 2) ^ 2 * ((∑ p : Fin M × Fin M, U p ^ 2) * ∑ p : Fin M × Fin M, V p ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg (h ^ 2))
    _ = (h ^ 2 * ∑ p : Fin M × Fin M, U p ^ 2) * (h ^ 2 * ∑ p : Fin M × Fin M, V p ^ 2) := by
        ring

/-- $L^2_h$-stability of homogeneous Neumann cell-to-edge averaging. -/
theorem edgeInnerX_edgeAvgX_self_le (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    edgeInnerX M h (edgeAvgX M U) (edgeAvgX M U) ≤ cellNormSq M h U := by
  rw [edgeInnerX_apply, cellNormSq_apply]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let u : Fin M → ℝ := fun i ↦ U (i, j)
  let t1 : Fin (M + 1) → ℝ := fun i ↦ if hi : i.val < M then (1 / 2 : ℝ) * u ⟨i.val, hi⟩ ^ 2 else 0
  let t2 : Fin (M + 1) → ℝ := fun i ↦
    if hi : 0 < i.val then (1 / 2 : ℝ) * u ⟨i.val - 1, by omega⟩ ^ 2 else 0
  have ht1 : (∑ i : Fin (M + 1), t1 i) = (1 / 2 : ℝ) * ∑ i : Fin M, u i ^ 2 := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum,
      show t1 (Fin.last M) = 0 from dite_eq_right (lt_irrefl M), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
  have ht2 : (∑ i : Fin (M + 1), t2 i) = (1 / 2 : ℝ) * ∑ i : Fin M, u i ^ 2 := by
    rw [Fin.sum_univ_succ, Finset.mul_sum,
      show t2 0 = 0 from dite_eq_right (lt_irrefl 0), zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left (Nat.succ_pos i.val)
  have hpt : ∀ i : Fin (M + 1),
      (if i.val = 0 ∨ i.val = M then (1 / 2 : ℝ) else 1) *
          (edgeAvgX M U (i, j) * edgeAvgX M U (i, j)) ≤ t1 i + t2 i := fun i ↦ by
    have hM_pos : 0 < M := Nat.zero_lt_of_lt j.isLt
    simp only [edgeAvgX_apply]
    by_cases h0 : i.val = 0
    · have hlt : i.val < M := h0 ▸ hM_pos
      rw [ite_eq_left (Or.inl h0), dite_eq_left h0]
      dsimp only [t1, t2]
      rw [dite_eq_left hlt, dite_eq_right (by omega : ¬ (0 < i.val)), add_zero,
        show (⟨0, hM_pos⟩ : Fin M) = ⟨i.val, hlt⟩ from Fin.ext h0.symm]
      linarith [sq_nonneg (u ⟨i.val, hlt⟩)]
    · by_cases hiM : i.val < M
      · rw [ite_eq_right (by omega : ¬ (i.val = 0 ∨ i.val = M)), one_mul,
          dite_eq_right h0, dite_eq_left hiM]
        dsimp only [t1, t2]; rw [dite_eq_left hiM, dite_eq_left (Nat.pos_of_ne_zero h0)]
        linarith [sq_nonneg (u ⟨i.val, hiM⟩ - u ⟨i.val - 1, by omega⟩)]
      · have hi_eq : i.val = M := by omega
        rw [ite_eq_left (Or.inr hi_eq), dite_eq_right h0, dite_eq_right hiM]
        dsimp only [t1, t2]
        rw [dite_eq_right hiM, dite_eq_left (by omega : 0 < i.val), zero_add,
          show (⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩ : Fin M) =
            ⟨i.val - 1, by omega⟩ from Fin.ext (by simp [hi_eq])]
        linarith [sq_nonneg (u ⟨i.val - 1, by omega⟩)]
  calc _ ≤ ∑ i : Fin (M + 1), (t1 i + t2 i) := Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i : Fin (M + 1), t1 i) + ∑ i : Fin (M + 1), t2 i := Finset.sum_add_distrib
    _ = ∑ i : Fin M, u i ^ 2 := by rw [ht1, ht2]; ring

private lemma sum_staggered_ibp_1d {M : ℕ} (h : ℝ) (hh : h ≠ 0) (u v : Fin M → ℝ) :
    -(h ^ 2 * ∑ i : Fin M,
        (((if hi : 0 < (i.succ : ℕ) ∧ (i.succ : ℕ) < M then
            (u ⟨i.succ, hi.2⟩ - u ⟨(i.succ : ℕ) - 1, by omega⟩) / h else 0) -
          (if hi : 0 < (i.castSucc : ℕ) ∧ (i.castSucc : ℕ) < M then
            (u ⟨i.castSucc, hi.2⟩ - u ⟨(i.castSucc : ℕ) - 1, by omega⟩) / h else 0)) / h) *
          v i) =
      h ^ 2 * ∑ k : Fin (M + 1),
        (if k.val = 0 ∨ k.val = M then (1 / 2 : ℝ) else 1) *
          ((if hk : 0 < k.val ∧ k.val < M then
              (u ⟨k.val, hk.2⟩ - u ⟨k.val - 1, by omega⟩) / h else 0) *
           (if hk : 0 < k.val ∧ k.val < M then
              (v ⟨k.val, hk.2⟩ - v ⟨k.val - 1, by omega⟩) / h else 0)) := by
  let a : Fin (M + 1) → ℝ := fun k ↦
    if hk : 0 < k.val ∧ k.val < M then (u ⟨k.val, hk.2⟩ - u ⟨k.val - 1, by omega⟩) / h else 0
  let t2 : Fin (M + 1) → ℝ := fun k ↦ if hk : 0 < k.val then a k * v ⟨k.val - 1, by omega⟩ else 0
  let t1 : Fin (M + 1) → ℝ := fun k ↦ if hk : k.val < M then a k * v ⟨k.val, hk⟩ else 0
  have ht2 : (∑ k : Fin (M + 1), t2 k) = ∑ i : Fin M, a i.succ * v i := by
    rw [Fin.sum_univ_succ, show t2 0 = 0 from dite_eq_right (lt_irrefl 0), zero_add]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left (Nat.succ_pos i.val)
  have ht1 : (∑ k : Fin (M + 1), t1 k) = ∑ i : Fin M, a i.castSucc * v i := by
    rw [Fin.sum_univ_castSucc, show t1 (Fin.last M) = 0 from dite_eq_right (lt_irrefl M), add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
  have hibp : (∑ i : Fin M, (a i.succ - a i.castSucc) * v i) =
      -∑ k : Fin (M + 1),
        if hk : 0 < k.val ∧
            k.val < M then a k * (v ⟨k.val, hk.2⟩ - v ⟨k.val - 1, by omega⟩) else 0 := by
    rw [show (∑ i : Fin M, (a i.succ - a i.castSucc) * v i) =
        ∑ k : Fin (M + 1), (t2 k - t1 k) by simp_rw [sub_mul, Finset.sum_sub_distrib, ht2, ht1],
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [t2, t1]
    by_cases hk : 0 < k.val ∧ k.val < M
    · rw [dite_eq_left hk, dite_eq_left hk.1, dite_eq_left hk.2]; ring
    · rcases (by omega : k.val = 0 ∨ k.val = M) with hk0 | hkM
      · have hk_eq : k = 0 := Fin.ext hk0
        subst hk_eq; simp [a]
      · have hk_eq : k = Fin.last M := Fin.ext hkM
        subst hk_eq; simp [a]
  have hdiv : (∑ i : Fin M, ((a i.succ - a i.castSucc) / h) * v i) =
      (1 / h) * ∑ i : Fin M, (a i.succ - a i.castSucc) * v i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  change -(h ^ 2 * ∑ i : Fin M, ((a i.succ - a i.castSucc) / h) * v i) = _
  rw [hdiv, hibp]
  have h1 : -(h ^ 2 * ((1 / h) * -∑ k : Fin (M + 1),
        if hk : 0 < k.val ∧
            k.val < M then a k * (v ⟨k.val, hk.2⟩ - v ⟨k.val - 1, by omega⟩) else 0)) =
      h * ∑ k : Fin (M + 1),
        if hk : 0 < k.val ∧
            k.val < M then a k * (v ⟨k.val, hk.2⟩ - v ⟨k.val - 1, by omega⟩) else 0 := by
    field_simp
  rw [h1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : 0 < k.val ∧ k.val < M
  · have hor : ¬ (k.val = 0 ∨ k.val = M) := by omega
    have ha_k : a k = (u ⟨k.val, hk.2⟩ - u ⟨k.val - 1, by omega⟩) / h := dite_eq_left hk
    have hu_k : (if hk' : 0 < k.val ∧ k.val < M then
        (u ⟨k.val, hk'.2⟩ - u ⟨k.val - 1, by omega⟩) / h else 0) =
        (u ⟨k.val, hk.2⟩ - u ⟨k.val - 1, by omega⟩) / h := dite_eq_left hk
    have hv_k : (if hk' : 0 < k.val ∧ k.val < M then
        (v ⟨k.val, hk'.2⟩ - v ⟨k.val - 1, by omega⟩) / h else 0) =
        (v ⟨k.val, hk.2⟩ - v ⟨k.val - 1, by omega⟩) / h := dite_eq_left hk
    rw [dite_eq_left hk, ite_eq_right hor, one_mul, ha_k, hu_k, hv_k]
    field_simp
  · have hu_k : (if hk' : 0 < k.val ∧ k.val < M then
        (u ⟨k.val, hk'.2⟩ - u ⟨k.val - 1, by omega⟩) / h else 0) = 0 := dite_eq_right hk
    have hv_k : (if hk' : 0 < k.val ∧ k.val < M then
        (v ⟨k.val, hk'.2⟩ - v ⟨k.val - 1, by omega⟩) / h else 0) = 0 := dite_eq_right hk
    rw [dite_eq_right hk, hu_k, hv_k]; simp

/-- **Discrete integration by parts** for the 2D cell-centered staggered Neumann Laplacian. -/
theorem cellInner_neg_neumannLaplacian2DApply_eq_gradInner
    (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    -cellInner M h (neumannLaplacian2DApply M h U) V =
      gradInner M h (staggeredGradX M h U, staggeredGradY M h U)
        (staggeredGradX M h V, staggeredGradY M h V) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [cellInner_apply, gradInner_apply, edgeInnerX_apply, edgeInnerY_apply]
  · rw [cellInner_apply, gradInner_apply, edgeInnerX_apply, edgeInnerY_apply]
    have hsplit : (∑ p : Fin M × Fin M, neumannLaplacian2DApply M h U p * V p) =
        (∑ j : Fin M, ∑ i : Fin M, ((staggeredGradX M h U (i.succ, j) -
            staggeredGradX M h U (i.castSucc, j)) / h) * V (i, j)) +
        (∑ i : Fin M, ∑ j : Fin M, ((staggeredGradY M h U (i, j.succ) -
            staggeredGradY M h U (i, j.castSucc)) / h) * V (i, j)) := by
      simp only [neumannLaplacian2DApply_apply, staggeredDiv_apply, add_mul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Fintype.sum_prod_type_right _) (Fintype.sum_prod_type _)
    have hx : -(h ^ 2 * ∑ j : Fin M, ∑ i : Fin M, ((staggeredGradX M h U (i.succ, j) -
          staggeredGradX M h U (i.castSucc, j)) / h) * V (i, j)) =
        h ^ 2 * ∑ p : Fin (M + 1) × Fin M,
          (if p.1.val = 0 ∨ p.1.val = M then (1 / 2 : ℝ) else 1) *
            (staggeredGradX M h U p * staggeredGradX M h V p) := by
      rw [Fintype.sum_prod_type_right, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        sum_staggered_ibp_1d h hh (fun i ↦ U (i, j)) (fun i ↦ V (i, j))
    have hy : -(h ^ 2 * ∑ i : Fin M, ∑ j : Fin M, ((staggeredGradY M h U (i, j.succ) -
          staggeredGradY M h U (i, j.castSucc)) / h) * V (i, j)) =
        h ^ 2 * ∑ p : Fin M × Fin (M + 1),
          (if p.2.val = 0 ∨ p.2.val = M then (1 / 2 : ℝ) else 1) *
            (staggeredGradY M h U p * staggeredGradY M h V p) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦
        sum_staggered_ibp_1d h hh (fun j ↦ U (i, j)) (fun j ↦ V (i, j))
    rw [hsplit, mul_add, neg_add, hx, hy]

/-- Self-inner product identity
`cellInner M h (neumannLaplacian2DApply M h U) U = -gradNormSq M h U`. -/
theorem cellInner_neumannLaplacian2DApply_self (M : ℕ) (h : ℝ) (U : Fin M × Fin M → ℝ) :
    cellInner M h (neumannLaplacian2DApply M h U) U = -gradNormSq M h U := by
  have h1 := cellInner_neg_neumannLaplacian2DApply_eq_gradInner M h U U
  rw [← gradNormSq_def] at h1; linarith

/-- Symmetry of `neumannLaplacian2DApply` under `cellInner`. -/
theorem cellInner_neumannLaplacian2DApply_comm (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h (neumannLaplacian2DApply M h U) V =
      cellInner M h U (neumannLaplacian2DApply M h V) := by
  have h1 := cellInner_neg_neumannLaplacian2DApply_eq_gradInner M h U V
  have h2 := cellInner_neg_neumannLaplacian2DApply_eq_gradInner M h V U
  rw [gradInner_comm] at h1
  rw [cellInner_comm M h (neumannLaplacian2DApply M h V) U] at h2
  linarith

/-- Difference coercivity identity:
`cellInner M h (neumannLaplacian2DApply M h (U - V)) (U - V) = -gradNormSq M h (U - V)`. -/
theorem cellInner_neumannLaplacian2DApply_sub_eq (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h (neumannLaplacian2DApply M h (U - V)) (U - V) = -gradNormSq M h (U - V) :=
  cellInner_neumannLaplacian2DApply_self M h (U - V)

/-- Discrete polarization identity for `neumannLaplacian2DApply` tested against `U - V`. -/
theorem cellInner_neumannLaplacian2DApply_self_sub_eq
    (M : ℕ) (h : ℝ) (U V : Fin M × Fin M → ℝ) :
    cellInner M h (neumannLaplacian2DApply M h U) (U - V) =
      -(1 / 2 : ℝ) * (gradNormSq M h U - gradNormSq M h V + gradNormSq M h (U - V)) := by
  have hsub := cellInner_neumannLaplacian2DApply_sub_eq M h U V
  rw [neumannLaplacian2DApply_sub, cellInner_sub_left, cellInner_sub_right, cellInner_sub_right,
    cellInner_neumannLaplacian2DApply_self, cellInner_neumannLaplacian2DApply_self,
    cellInner_neumannLaplacian2DApply_comm M h V U,
    cellInner_comm M h V (neumannLaplacian2DApply M h U)] at hsub
  rw [cellInner_sub_right, cellInner_neumannLaplacian2DApply_self]; linarith

end InnerProductsAndNorms

/-! ### 3. Diagonally Dominant M-Matrix Coercivity and Discrete Grönwall Inequalities -/

section MMatrixAndGronwall

/-- **Diagonally dominant M-matrix $\ell^\infty$ coercivity**. -/
theorem linfty_norm_le_of_sub_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hdiag : ∀ i : ι, B i i ≤ 0)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ |B i i|)
    {a : ℝ} (ha : 0 < a) (u : ι → ℝ) :
    a * gridLinftyNorm u ≤ gridLinftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ u) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := exists_abs_eq_gridLinftyNorm u
    have hrow : ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ u) i₀ =
        (a - B i₀ i₀) * u i₀ - ∑ j ∈ Finset.univ.erase i₀, B i₀ j * u j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : (∑ j ∈ Finset.univ.erase i₀,
            ((a * (if i₀ = j then (1 : ℝ) else 0)) - B i₀ j) * u j) =
          -∑ j ∈ Finset.univ.erase i₀, B i₀ j * u j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [ite_eq_left rfl, mul_one, hrest]; ring
    have hmain : |(a - B i₀ i₀) * u i₀| = (a + |B i₀ i₀|) * gridLinftyNorm u := by
      rw [abs_mul, abs_of_pos (by linarith [hdiag i₀]), ← hi₀, abs_of_nonpos (hdiag i₀)]; ring
    have hoff : |∑ j ∈ Finset.univ.erase i₀, B i₀ j * u j| ≤ |B i₀ i₀| * gridLinftyNorm u := by
      calc |∑ j ∈ Finset.univ.erase i₀, B i₀ j * u j|
          ≤ ∑ j ∈ Finset.univ.erase i₀, |B i₀ j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, |B i₀ j| * |u j| := by simp_rw [abs_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |B i₀ j| * gridLinftyNorm u :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (abs_apply_le_gridLinftyNorm u j) (abs_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i₀, |B i₀ j|) * gridLinftyNorm u :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ |B i₀ i₀| * gridLinftyNorm u :=
            mul_le_mul_of_nonneg_right (hdom i₀) (gridLinftyNorm_nonneg u)
    have hrev : |(a - B i₀ i₀) * u i₀| - |∑ j ∈ Finset.univ.erase i₀, B i₀ j * u j| ≤
        |((a • (1 : Matrix ι ι ℝ) - B) *ᵥ u) i₀| := by
      rw [hrow]; exact abs_sub_abs_le_abs_sub _ _
    linarith [abs_apply_le_gridLinftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ u) i₀]
  · rw [not_nonempty_iff] at hne
    have h1 : gridLinftyNorm u = 0 := by
      rw [gridLinftyNorm_eq_zero_iff]; ext i; exact (IsEmpty.false i).elim
    have h2 : gridLinftyNorm ((a • (1 : Matrix ι ι ℝ) - B) *ᵥ u) = 0 := by
      rw [gridLinftyNorm_eq_zero_iff]; ext i; exact (IsEmpty.false i).elim
    rw [h1, h2, mul_zero]

/-- **Invertibility of diagonally dominant M-matrices**. -/
theorem isUnit_sub_of_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hdiag : ∀ i : ι, B i i ≤ 0)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |B i j| ≤ |B i i|)
    {a : ℝ} (ha : 0 < a) :
    IsUnit (a • (1 : Matrix ι ι ℝ) - B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : (a • (1 : Matrix ι ι ℝ) - B) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hle := linfty_norm_le_of_sub_diagDom hdiag hdom ha (u - v)
  rw [hzero, gridLinftyNorm_zero] at hle
  have huv0 : gridLinftyNorm (u - v) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle ha) (gridLinftyNorm_nonneg _)
  exact sub_eq_zero.mp ((gridLinftyNorm_eq_zero_iff (u - v)).mp huv0)

/-- Diagonal dominance of `neumannLaplacian2DMatrix M h`. -/
theorem neumannLaplacian2DMatrix_diagDom (M : ℕ) (h : ℝ) (p : Fin M × Fin M) :
    ∑ q ∈ Finset.univ.erase p, |neumannLaplacian2DMatrix M h p q| ≤
      |neumannLaplacian2DMatrix M h p p| := by
  have hoff : (∑ q ∈ Finset.univ.erase p, |neumannLaplacian2DMatrix M h p q|) =
      ∑ q ∈ Finset.univ.erase p, neumannLaplacian2DMatrix M h p q :=
    Finset.sum_congr rfl fun q hq ↦
      abs_of_nonneg (neumannLaplacian2DMatrix_offDiag_nonneg M h (Finset.mem_erase.mp hq).1.symm)
  have hsum := Finset.add_sum_erase Finset.univ (neumannLaplacian2DMatrix M h p)
    (Finset.mem_univ p)
  rw [neumannLaplacian2DMatrix_row_sum] at hsum
  linarith [abs_of_nonpos (neumannLaplacian2DMatrix_diag_nonpos M h p)]

/-- $\ell^\infty$ coercivity of `a • 1 - neumannLaplacian2DMatrix M h` for any `a > 0`. -/
theorem linfty_norm_le_of_sub_neumannLaplacian2DMatrix (M : ℕ) (h : ℝ) {a : ℝ} (ha : 0 < a)
    (U : Fin M × Fin M → ℝ) :
    a * gridLinftyNorm U ≤ gridLinftyNorm ((a • 1 - neumannLaplacian2DMatrix M h) *ᵥ U) :=
  linfty_norm_le_of_sub_diagDom (neumannLaplacian2DMatrix_diag_nonpos M h)
    (neumannLaplacian2DMatrix_diagDom M h) ha U

/-- Invertibility of `a • 1 - neumannLaplacian2DMatrix M h` for any `a > 0`. -/
theorem isUnit_sub_neumannLaplacian2DMatrix (M : ℕ) (h : ℝ) {a : ℝ} (ha : 0 < a) :
    IsUnit (a • (1 : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ) - neumannLaplacian2DMatrix M h) :=
  isUnit_sub_of_diagDom (neumannLaplacian2DMatrix_diag_nonpos M h)
    (neumannLaplacian2DMatrix_diagDom M h) ha

/-- **Sum-form discrete Grönwall inequality**. -/
theorem discrete_gronwall_sum_le {u c : ℕ → ℝ} {A : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hc : ∀ i < N, 0 ≤ c i)
    (hu : ∀ n ≤ N, u n ≤ A + ∑ i ∈ Finset.range n, c i * u i) :
    u N ≤ A * Real.exp (∑ i ∈ Finset.range N, c i) :=
  discrete_gronwall_exp_sum hA hc hu

/-- **Constant-weight sum-form discrete Grönwall inequality**. -/
theorem discrete_gronwall_const_sum_le {u : ℕ → ℝ} {A B : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ n ≤ N, u n ≤ A + B * ∑ i ∈ Finset.range n, u i) :
    u N ≤ A * Real.exp (B * (N : ℝ)) := by
  have h := discrete_gronwall_sum_le (u := u) (c := fun _ ↦ B) hA (fun _ _ ↦ hB) fun n hn ↦ by
    rw [← Finset.mul_sum]; exact hu n hn
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm (N : ℝ) B] using h

/-- **One-step discrete Grönwall inequality**. -/
theorem discrete_gronwall_step_le {u a b : ℕ → ℝ} {N : ℕ}
    (hu0 : 0 ≤ u 0) (ha : ∀ k < N, 0 ≤ a k) (hb : ∀ k < N, 0 ≤ b k)
    (hstep : ∀ k < N, u (k + 1) ≤ (1 + a k) * u k + b k) :
    u N ≤ (u 0 + ∑ k ∈ Finset.range N, b k) * Real.exp (∑ k ∈ Finset.range N, a k) := by
  let a' : ℕ → ℝ := fun k ↦ if k < N then a k else 0
  let b' : ℕ → ℝ := fun k ↦ if k < N then b k else 0
  let u' : ℕ → ℝ := fun k ↦ if k ≤ N then u k else u N
  have ha' : ∀ k ≥ 0, 0 ≤ a' k := fun k _ ↦ by
    dsimp [a']
    split_ifs with hk
    · exact ha k hk
    · exact le_rfl
  have hb' : ∀ k ≥ 0, 0 ≤ b' k := fun k _ ↦ by
    dsimp [b']
    split_ifs with hk
    · exact hb k hk
    · exact le_rfl
  have hstep' : ∀ k ≥ 0, u' (k + 1) ≤ (1 + a' k) * u' k + b' k := fun k _ ↦ by
    dsimp [u', a', b']
    by_cases hk : k < N
    · have hk1 : k + 1 ≤ N := hk
      rw [ite_eq_left hk1, ite_eq_left hk, ite_eq_left hk.le, ite_eq_left hk]
      exact hstep k hk
    · have hnk1 : ¬ (k + 1 ≤ N) := by omega
      rw [ite_eq_right hnk1, ite_eq_right hk, ite_eq_right hk]
      simp only [add_zero, one_mul]
      split_ifs with hle
      · have hk_eq : k = N := by omega
        subst hk_eq; exact le_rfl
      · exact le_rfl
  have hgr := discrete_gronwall (show 0 ≤ u' 0 by simpa [u'] using hu0) hstep' ha' hb'
    (Nat.zero_le N)
  rw [show u' N = u N from ite_eq_left (le_refl N),
    show u' 0 = u 0 from ite_eq_left (Nat.zero_le N)] at hgr
  have ha_sum : ∑ k ∈ Finset.Ico 0 N, a' k = ∑ k ∈ Finset.range N, a k := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
  have hb_sum : ∑ k ∈ Finset.Ico 0 N, b' k = ∑ k ∈ Finset.range N, b k := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
  rwa [ha_sum, hb_sum] at hgr

/-- **Constant-coefficient one-step discrete Grönwall inequality**. -/
theorem discrete_gronwall_const_step_le {u : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (hu0 : 0 ≤ u 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ k < N, u (k + 1) ≤ (1 + a) * u k + b) :
    u N ≤ (u 0 + (N : ℝ) * b) * Real.exp ((N : ℝ) * a) := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    discrete_gronwall_step_le (u := u) (a := fun _ ↦ a) (b := fun _ ↦ b)
      hu0 (fun _ _ ↦ ha) (fun _ _ ↦ hb) hstep

end MMatrixAndGronwall

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `2 × 2` staggered Neumann grid coordinates on `[0, 1]^2` (`M = 2`, `h = 1 / 2`). -/
theorem neumannCoord_two_witness :
    neumannCellCoord (1 / 2 : ℝ) (0 : Fin 2) = 1 / 4 ∧
      neumannCellCoord (1 / 2 : ℝ) (1 : Fin 2) = 3 / 4 ∧
      neumannEdgeCoord (1 / 2 : ℝ) (0 : Fin 3) = 0 ∧
      neumannEdgeCoord (1 / 2 : ℝ) (1 : Fin 3) = 1 / 2 ∧
      neumannEdgeCoord (1 / 2 : ℝ) (2 : Fin 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [neumannCellCoord_apply, neumannEdgeCoord_apply] <;> norm_num

/-- Concrete `2 × 2` staggered Neumann Laplacian witness on `[0, 1]^2` (`M = 2`, `h = 1 / 2`). -/
theorem neumannLaplacian2DApply_two_unitImpulse :
    let e₀₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0;
    neumannLaplacian2DApply 2 (1 / 2) e₀₀ (0, 0) = -8 ∧
      neumannLaplacian2DApply 2 (1 / 2) e₀₀ (1, 0) = 4 ∧
      neumannLaplacian2DApply 2 (1 / 2) e₀₀ (0, 1) = 4 ∧
      neumannLaplacian2DApply 2 (1 / 2) e₀₀ (1, 1) = 0 ∧
      neumannLaplacian2DMatrix 2 (1 / 2) *ᵥ e₀₀ = neumannLaplacian2DApply 2 (1 / 2) e₀₀ := by
  intro e₀₀
  refine ⟨?_, ?_, ?_, ?_, neumannLaplacian2DMatrix_mulVec_eq 2 (1 / 2) e₀₀⟩
  · simp [neumannLaplacian2DApply_apply, staggeredDiv_apply, staggeredGradX_apply,
      staggeredGradY_apply, e₀₀]; norm_num
  · simp [neumannLaplacian2DApply_apply, staggeredDiv_apply, staggeredGradX_apply,
      staggeredGradY_apply, e₀₀]; norm_num
  · simp [neumannLaplacian2DApply_apply, staggeredDiv_apply, staggeredGradX_apply,
      staggeredGradY_apply, e₀₀]; norm_num
  · simp [neumannLaplacian2DApply_apply, staggeredDiv_apply, staggeredGradX_apply,
      staggeredGradY_apply, e₀₀]

/-- Concrete `2 × 2` discrete integration-by-parts witness on `[0, 1]^2`. -/
theorem discrete_ibp_two_witness :
    let U : Fin 2 × Fin 2 → ℝ := fun p ↦ (p.1.val : ℝ);
    -cellInner 2 (1 / 2) (neumannLaplacian2DApply 2 (1 / 2) U) U = 2 ∧
      gradNormSq 2 (1 / 2) U = 2 ∧
      cellNormSq 2 (1 / 2) (fun _ ↦ 1) = 1 := by
  intro U
  have h1 : -cellInner 2 (1 / 2) (neumannLaplacian2DApply 2 (1 / 2) U) U = 2 := by
    simp [cellInner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, neumannLaplacian2DApply_apply,
      staggeredDiv_apply, staggeredGradX_apply, staggeredGradY_apply, U]; norm_num
  have h2 : gradNormSq 2 (1 / 2) U = 2 := by
    have hibp := cellInner_neg_neumannLaplacian2DApply_eq_gradInner 2 (1 / 2) U U
    rw [← gradNormSq_def] at hibp; linarith
  have h3 : cellNormSq 2 (1 / 2) (fun _ ↦ 1) = 1 := by
    simp [cellNormSq_apply]; norm_num
  exact ⟨h1, h2, h3⟩

/-- Positive and sharpness witnesses for diagonally dominant M-matrix coercivity and
invertibility. -/
theorem diagDom_mmatrix_witnesses :
    let B := neumannLaplacian2DMatrix 2 (1 / 2);
    let U : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1;
    let B_bad : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 2;
    IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) ∧
      gridLinftyNorm U = 1 ∧
      gridLinftyNorm
        (((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) *ᵥ U) = 9 ∧
      ¬ IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B_bad) ∧
      ¬ IsUnit ((0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) := by
  intro B U B_bad
  have hunit_pos : IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) :=
    isUnit_sub_neumannLaplacian2DMatrix 2 (1 / 2) zero_lt_one
  have hnorm_U : gridLinftyNorm U = 1 := by
    refine le_antisymm ?_ ?_
    · rw [gridLinftyNorm_le_iff zero_le_one]
      intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [U]
    · simpa [U] using abs_apply_le_gridLinftyNorm U (0, 0)
  have hnorm_MU : gridLinftyNorm
      (((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) *ᵥ U) = 9 := by
    have hmul : ∀ p : Fin 2 × Fin 2,
        (((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) *ᵥ U) p =
          if p.1 = 0 then 9 else -9 := by
      intro ⟨i, j⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        neumannLaplacian2DMatrix_mulVec_eq]
      fin_cases i <;> fin_cases j <;> (simp [U]; norm_num)
    refine le_antisymm ?_ ?_
    · rw [gridLinftyNorm_le_iff (by norm_num)]; intro p; rw [hmul p]; split_ifs <;> norm_num
    · have h0 := abs_apply_le_gridLinftyNorm
        (((1 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) *ᵥ U) (0, 0)
      rw [hmul (0, 0)] at h0; simpa using h0
  have hnot_bad : ¬ IsUnit ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B_bad) := by
    intro hu
    have hmul :
        ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B_bad) *ᵥ (![1, 1] : Fin 2 → ℝ) = 0 := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, B_bad] <;> norm_num
    have hzero : (![1, 1] : Fin 2 → ℝ) = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hmul.trans (Matrix.mulVec_zero _).symm)
    have h0 := congrFun hzero 0; norm_num at h0
  have hnot_zero :
      ¬ IsUnit ((0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) := by
    intro hu
    have hmul : ((0 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - B) *ᵥ
        (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) = 0 := by
      rw [Matrix.sub_mulVec, zero_smul, Matrix.zero_mulVec, zero_sub,
        neumannLaplacian2DMatrix_mulVec_eq, neumannLaplacian2DApply_const, neg_zero]
    have hzero : (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) = 0 :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hmul.trans (Matrix.mulVec_zero _).symm)
    have h0 := congrFun hzero (0, 0); norm_num at h0
  exact ⟨hunit_pos, hnorm_U, hnorm_MU, hnot_bad, hnot_zero⟩

end Witnesses

end NumericalAnalysis
