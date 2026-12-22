module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Upwind Finite-Difference Advection-Diffusion Matrices and Symmetrization

General theory of 1D and 2D upwind finite-difference discretizations of steady advection-diffusion
equations $-\nu \Delta u + a \cdot \nabla u = f$ with mixed homogeneous Dirichlet (inflow/left/
bottom) and Neumann (outflow/right/top) boundary conditions:

1. **1D upwind advection-diffusion operator**: `Matrix.advDiff1D` on `Fin N` with spacing `h = 1/N`,
   viscosity `ν > 0`, and advection speed `a : ℝ`, supporting both `a ≥ 0` (backward upwind) and
   `a < 0` (forward upwind), together with strict row diagonal dominance (Levy–Desplanques /
   Taussky invertibility), nonvanishing diagonal entries, and exact Jacobi contraction/spectral
   radius bounds.
2. **Real-spectrum symmetrization for constant-sign 1D upwind matrices**: explicit positive
   diagonal similarity transform `Matrix.advDiff1DSymWeight` reducing `advDiff1D` (for `a ≥ 0`)
   and its Jacobi matrix `B_J` to real symmetric tridiagonal matrices, proving that all complex
   eigenvalues of `B_J` are strictly real and lie in `(-1, 1)` (in contrast to pseudospectra).
3. **2D tensor-product upwind advection-diffusion operator**: `Matrix.advDiff2D` constructed
   via the Kronecker sum `kroneckerSum (advDiff1D Nx ν ax) (advDiff1D Ny ν ay)`, proving exact
   pentadiagonal / Kronecker-sum entry formulas, nonsingularity, Taussky weak diagonal dominance,
   real-spectrum symmetrization via `D_x ⊗ₖ D_y`, and exact 2D Jacobi spectral inclusion.

## Main declarations

- `Matrix.advDiff1D`, `Matrix.advDiff1D_def`, `Matrix.advDiff1D_apply`,
  `Matrix.diag_advDiff1D_pos`, `Matrix.diag_advDiff1D_ne_zero`, `Matrix.offDiagRowSum_advDiff1D`,
  `Matrix.isRowDiagDominant_advDiff1D`, `Matrix.offDiagRowSum_lt_diag_advDiff1D_zero`,
  `Matrix.isUnit_advDiff1D`.
- `Matrix.advDiff1DPeclet`, `Matrix.advDiff1DSymWeight`, `Matrix.advDiff1DJacobiWeight`,
  `Matrix.advDiff1DSymMatrix`, `Matrix.isSymm_advDiff1DSymMatrix`,
  `Matrix.jacobiMatrix_advDiff1D_conj_symm`,
  `Matrix.spectrum_jacobiMatrix_advDiff1D_real_and_lt_one`.
- `Matrix.advDiff2D`, `Matrix.advDiff2D_def`, `Matrix.diag_advDiff2D_pos`,
  `Matrix.advDiff2D_apply_interior`, `Matrix.isRowDiagDominant_advDiff2D`,
  `Matrix.isUnit_advDiff2D`, `Matrix.spectrum_jacobiMatrix_advDiff2D_real_and_lt_one`.
- `Matrix.advDiff1D_two_witness`, `Matrix.advDiff2D_two_by_two_witness`.

## References

* Mohammad Shafaet Islam, Qiqi Wang, *Scheduled Relaxation Jacobi schemes for non-elliptic
  partial differential equations*, arXiv:2112.06854 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Kronecker

namespace Matrix

/-! ### 1. 1D Upwind Finite-Difference Advection-Diffusion Operator -/

section AdvDiff1D

/-- 1D upwind finite-difference discretization of `-ν u'' + a u'` on `N` grid points (`Fin N`)
with uniform mesh spacing `h`, homogeneous Dirichlet condition on the left (`x = 0`), and
homogeneous Neumann condition on the right (`x = 1`, ghost-value reflection `u_N = u_{N-1}`):
- for `a ≥ 0` (left/backward upwinding), subdiagonal `-(ν / h² + a / h)`, superdiagonal
  `-ν / h²`, diagonal `2 ν / h² + a / h` at interior rows `i + 1 < N` and `ν / h² + a / h` at
  the right boundary row `i + 1 = N`;
- for `a < 0` (right/forward upwinding), subdiagonal `-ν / h²`, superdiagonal `-(ν / h² - a / h)`,
  diagonal `2 ν / h² - a / h` at interior rows and `ν / h²` at the right boundary row `i + 1 = N`
  (where `u_N = u_{N-1}` cancels the forward upwind difference).
Here `h` is positive when used in discretizations (for example `h = 1 / (N : ℝ)`). -/
noncomputable def advDiff1D (N : ℕ) (ν a h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let diff := ν / h ^ 2
  let adv := |a| / h
  Matrix.of fun i j ↦
    if i.val = j.val then
      if i.val + 1 = N then (if 0 ≤ a then diff + adv else diff) else 2 * diff + adv
    else if i.val = j.val + 1 then
      if 0 ≤ a then -(diff + adv) else -diff
    else if i.val + 1 = j.val then
      if 0 ≤ a then -diff else -(diff + adv)
    else 0

/-- Definitional expansion of `Matrix.advDiff1D`. -/
theorem advDiff1D_def (N : ℕ) (ν a h : ℝ) :
    advDiff1D N ν a h =
      Matrix.of fun i j ↦
        if i.val = j.val then
          if i.val + 1 = N then (if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2)
          else 2 * (ν / h ^ 2) + |a| / h
        else if i.val = j.val + 1 then
          if 0 ≤ a then -(ν / h ^ 2 + |a| / h) else -(ν / h ^ 2)
        else if i.val + 1 = j.val then
          if 0 ≤ a then -(ν / h ^ 2) else -(ν / h ^ 2 + |a| / h)
        else 0 := by rfl

@[simp, grind =]
theorem advDiff1D_apply (N : ℕ) (ν a h : ℝ) (i j : Fin N) :
    advDiff1D N ν a h i j =
      if i.val = j.val then
        if i.val + 1 = N then (if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2)
        else 2 * (ν / h ^ 2) + |a| / h
      else if i.val = j.val + 1 then
        if 0 ≤ a then -(ν / h ^ 2 + |a| / h) else -(ν / h ^ 2)
      else if i.val + 1 = j.val then
        if 0 ≤ a then -(ν / h ^ 2) else -(ν / h ^ 2 + |a| / h)
      else 0 := by rfl

/-- When `ν > 0` and `h > 0`, every diagonal entry of `advDiff1D N ν a h` is strictly positive. -/
theorem diag_advDiff1D_pos (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) (i : Fin N) :
    0 < advDiff1D N ν a h i i := by
  rw [advDiff1D_apply]
  simp only [↓reduceIte]
  split_ifs <;> positivity

/-- When `ν > 0` and `h > 0`, every diagonal entry of `advDiff1D N ν a h` is nonzero. -/
theorem diag_advDiff1D_ne_zero (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) (i : Fin N) :
    advDiff1D N ν a h i i ≠ 0 :=
  (diag_advDiff1D_pos N hν hh i).ne'

/-- Explicit off-diagonal row sum of `advDiff1D N ν a h` for `ν ≥ 0`, `h > 0`. -/
theorem offDiagRowSum_advDiff1D (N : ℕ) {ν a h : ℝ} (hν : 0 ≤ ν) (hh : 0 < h) (i : Fin N) :
    (advDiff1D N ν a h).offDiagRowSum i =
      (if i.val = 0 then 0 else if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2) +
      (if i.val + 1 = N then 0 else if 0 ≤ a then ν / h ^ 2 else ν / h ^ 2 + |a| / h) := by
  rw [offDiagRowSum_def]
  have hd_nn : 0 ≤ ν / h ^ 2 := div_nonneg hν (sq_nonneg h)
  have ha_nn : 0 ≤ |a| / h := div_nonneg (abs_nonneg a) hh.le
  have hsub : ∀ j ∈ Finset.univ.erase i,
      ‖advDiff1D N ν a h i j‖ =
        (if j.val + 1 = i.val then if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2 else 0) +
        (if i.val + 1 = j.val then if 0 ≤ a then ν / h ^ 2 else ν / h ^ 2 + |a| / h else 0) := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne_val : i.val ≠ j.val := Fin.val_ne_iff.mpr hne.symm
    rw [advDiff1D_apply]
    simp only [hne_val, ↓reduceIte]
    by_cases h1 : i.val = j.val + 1
    · have h2 : ¬ (j.val + 1 + 1 = j.val) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]
      split_ifs
      · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (add_nonneg hd_nn ha_nn)]
      · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hd_nn]
    · by_cases h2 : i.val + 1 = j.val
      · have h1' : ¬ (j.val + 1 = i.val) := by omega
        simp only [h1, h2, h1', ↓reduceIte, zero_add]
        split_ifs
        · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hd_nn]
        · rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (add_nonneg hd_nn ha_nn)]
      · have h1' : ¬ (j.val + 1 = i.val) := fun h ↦ h1 h.symm
        simp only [h1, h2, h1', ↓reduceIte, norm_zero, zero_add]
  rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
  have hi_zero :
      (∑ j ∈ Finset.univ.erase i,
        if j.val + 1 = i.val then if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2 else 0) =
      if i.val = 0 then 0 else if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2 := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_ne : ¬ (j.val + 1 = 0) := by omega
      simp only [hj_ne, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      let j₀ : Fin N := ⟨i.val - 1, by omega⟩
      have hj₀_mem : j₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [j₀]; omega), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj₀_mem]
      have hother : ∑ j ∈ (Finset.univ.erase i).erase j₀,
          (if j.val + 1 = i.val then if 0 ≤ a then ν / h ^ 2 + |a| / h else ν / h ^ 2 else 0) =
              0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hnot : ¬ (j.val + 1 = i.val) := fun heq ↦ hj_ne (Fin.ext (by dsimp [j₀]; omega))
        simp only [hnot, ↓reduceIte]
      have hj₀_eq : j₀.val + 1 = i.val := by dsimp [j₀]; omega
      rw [hother, add_zero]
      simp only [hj₀_eq, ↓reduceIte]
  have hi_last :
      (∑ j ∈ Finset.univ.erase i,
        if i.val + 1 = j.val then if 0 ≤ a then ν / h ^ 2 else ν / h ^ 2 + |a| / h else 0) =
      if i.val + 1 = N then 0 else if 0 ≤ a then ν / h ^ 2 else ν / h ^ 2 + |a| / h := by
    by_cases hN : i.val + 1 = N
    · simp only [hN, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_ne : ¬ (N = j.val) := by omega
      simp only [hj_ne, ↓reduceIte]
    · simp only [hN, ↓reduceIte]
      let j₁ : Fin N := ⟨i.val + 1, by omega⟩
      have hj₁_mem : j₁ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [j₁]; omega), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj₁_mem]
      have hother : ∑ j ∈ (Finset.univ.erase i).erase j₁,
          (if i.val + 1 = j.val then if 0 ≤ a then ν / h ^ 2 else ν / h ^ 2 + |a| / h else 0) =
              0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_ne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
        have hnot : ¬ (i.val + 1 = j.val) := fun heq ↦ hj_ne (Fin.ext (by dsimp [j₁]; omega))
        simp only [hnot, ↓reduceIte]
      have hj₁_eq : i.val + 1 = j₁.val := rfl
      rw [hother, add_zero]
      simp only [hj₁_eq, ↓reduceIte]
  rw [hi_zero, hi_last]

/-- Every `advDiff1D N ν a h` with `ν ≥ 0, h > 0` is weakly row diagonally dominant, with strict
dominance at `i = 0` whenever `ν > 0`. -/
theorem isRowDiagDominant_advDiff1D (N : ℕ) {ν a h : ℝ} (hν : 0 ≤ ν) (hh : 0 < h) :
    (advDiff1D N ν a h).IsRowDiagDominant := by
  intro i
  rw [offDiagRowSum_advDiff1D N hν hh i, advDiff1D_apply]
  simp only [↓reduceIte]
  rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
  split_ifs <;> linarith [div_nonneg hν (sq_nonneg h), div_nonneg (abs_nonneg a) hh.le]

/-- At the Dirichlet left boundary row `i = 0`, `advDiff1D N ν a h` is strictly row diagonally
dominant whenever `ν > 0, h > 0`. -/
theorem offDiagRowSum_lt_diag_advDiff1D_zero {N : ℕ} [NeZero N] {ν a h : ℝ}
    (hν : 0 < ν) (hh : 0 < h) :
    (advDiff1D N ν a h).offDiagRowSum 0 < ‖advDiff1D N ν a h 0 0‖ := by
  rw [offDiagRowSum_advDiff1D N hν.le hh 0, advDiff1D_apply]
  simp only [Fin.val_zero, ↓reduceIte, zero_add]
  rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
  split_ifs <;> linarith [div_pos hν (sq_pos_of_pos hh), div_nonneg (abs_nonneg a) hh.le]

private lemma advDiff1D_subdiag_ne_zero {N : ℕ} {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h)
    {i j : Fin N} (hij : i.val = j.val + 1) :
    advDiff1D N ν a h i j ≠ 0 := by
  have hne : j.val + 1 ≠ j.val := by omega
  rw [advDiff1D_apply]
  simp only [hij, hne, ↓reduceIte]
  have hd_pos : 0 < ν / h ^ 2 := div_pos hν (sq_pos_of_pos hh)
  have ha_nn : 0 ≤ |a| / h := div_nonneg (abs_nonneg a) hh.le
  split_ifs <;> linarith

/-- **Taussky invertibility of `advDiff1D`**: for every `N : ℕ`, `ν > 0`, `h > 0`, and arbitrary
advection `a : ℝ`, `advDiff1D N ν a h` is nonsingular (`IsUnit`). -/
theorem isUnit_advDiff1D (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) :
    IsUnit (advDiff1D N ν a h) := by
  refine isUnit_of_isRowDiagDominant_of_reachable (isRowDiagDominant_advDiff1D N hν.le hh) ?_
  intro i
  cases N with
  | zero => exact i.elim0
  | succ m =>
    have hstep : ∀ k : ℕ, (hk : k < m + 1) →
        Relation.ReflTransGen (advDiff1D (m + 1) ν a h).OffDiagAdj ⟨k, hk⟩ 0 := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine Relation.ReflTransGen.head ?_ (ih (by omega))
        exact ⟨Fin.ne_of_val_ne (by simp), advDiff1D_subdiag_ne_zero hν hh rfl⟩
    exact ⟨0, hstep i.val i.isLt, offDiagRowSum_lt_diag_advDiff1D_zero hν hh⟩

end AdvDiff1D

/-! ### 2. Diagonal Similarity Symmetrization and Real Spectrum -/

section Symmetrization1D

/-- Mesh Péclet number `|a| * h / ν` associated with 1D advection-diffusion spacing `h` and
viscosity `ν`. -/
noncomputable def advDiff1DPeclet (ν a h : ℝ) : ℝ := |a| * h / ν

theorem advDiff1DPeclet_def (ν a h : ℝ) : advDiff1DPeclet ν a h = |a| * h / ν := by rfl

/-- Symmetrizing weight for `A = advDiff1D N ν a h`: geometric power `(1 + P) ^ (i / 2)` when
`a ≥ 0`, and `(1 + P) ^ (-i / 2)` when `a < 0`, where `P = |a| h / ν`. -/
noncomputable def advDiff1DSymWeight (ν a h : ℝ) (i : ℕ) : ℝ :=
  if 0 ≤ a then Real.sqrt (1 + advDiff1DPeclet ν a h) ^ i
  else (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ ^ i

theorem advDiff1DSymWeight_def (ν a h : ℝ) (i : ℕ) :
    advDiff1DSymWeight ν a h i =
      if 0 ≤ a then Real.sqrt (1 + advDiff1DPeclet ν a h) ^ i
      else (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ ^ i := by rfl

theorem advDiff1DSymWeight_pos {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) (i : ℕ) :
    0 < advDiff1DSymWeight ν a h i := by
  have hr : 0 < Real.sqrt (1 + advDiff1DPeclet ν a h) := by
    refine Real.sqrt_pos.mpr ?_
    rw [advDiff1DPeclet]
    have hnn : 0 ≤ |a| * h / ν := div_nonneg (mul_nonneg (abs_nonneg a) hh.le) hν.le
    linarith
  rw [advDiff1DSymWeight]
  split_ifs <;> positivity

/-- Diagonally symmetrized Jacobi scaling weight `w_i = √(A i i)⁻¹ * advDiff1DSymWeight ν a h i`
so that `D_J⁻¹ * B_J * D_J = 1 - S_J` is real symmetric. -/
noncomputable def advDiff1DJacobiWeight (N : ℕ) (ν a h : ℝ) (i : Fin N) : ℝ :=
  (Real.sqrt (advDiff1D N ν a h i i))⁻¹ * advDiff1DSymWeight ν a h i.val

theorem advDiff1DJacobiWeight_def (N : ℕ) (ν a h : ℝ) (i : Fin N) :
    advDiff1DJacobiWeight N ν a h i =
      (Real.sqrt (advDiff1D N ν a h i i))⁻¹ * advDiff1DSymWeight ν a h i.val := by rfl

theorem advDiff1DJacobiWeight_pos (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) (i : Fin N) :
    0 < advDiff1DJacobiWeight N ν a h i :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (diag_advDiff1D_pos N hν hh i)))
    (advDiff1DSymWeight_pos hν hh i.val)

/-- Symmetric tridiagonal matrix obtained by conjugating `advDiff1D N ν a h` by
`diagonal (advDiff1DSymWeight ν a h ·)`. -/
noncomputable def advDiff1DSymMatrix (N : ℕ) (ν a h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (diagonal fun i : Fin N ↦ (advDiff1DSymWeight ν a h i.val)⁻¹) *
    advDiff1D N ν a h * diagonal (fun i : Fin N ↦ advDiff1DSymWeight ν a h i.val)

theorem advDiff1DSymMatrix_def (N : ℕ) (ν a h : ℝ) :
    advDiff1DSymMatrix N ν a h =
      (diagonal fun i : Fin N ↦ (advDiff1DSymWeight ν a h i.val)⁻¹) *
        advDiff1D N ν a h * diagonal (fun i : Fin N ↦ advDiff1DSymWeight ν a h i.val) := by rfl

private lemma advDiff1D_offdiag_ratio {N : ℕ} {ν h : ℝ} (a : ℝ) (hν : 0 < ν) (hh : 0 < h)
    {i j : Fin N} (hij : i.val + 1 = j.val) :
    (advDiff1DSymWeight ν a h i.val)⁻¹ * advDiff1D N ν a h i j * advDiff1DSymWeight ν a h j.val =
      (advDiff1DSymWeight ν a h j.val)⁻¹ * advDiff1D N ν a h j i *
        advDiff1DSymWeight ν a h i.val := by
  have hr_nn : 0 ≤ 1 + advDiff1DPeclet ν a h := by rw [advDiff1DPeclet]; positivity
  have hr_pos : 0 < Real.sqrt (1 + advDiff1DPeclet ν a h) := by
    refine Real.sqrt_pos.mpr ?_; rw [advDiff1DPeclet]; positivity
  have hsq : Real.sqrt (1 + advDiff1DPeclet ν a h) ^ 2 = 1 + advDiff1DPeclet ν a h :=
    Real.sq_sqrt hr_nn
  have hratio : ν / h ^ 2 + |a| / h = (ν / h ^ 2) * (1 + advDiff1DPeclet ν a h) := by
    rw [advDiff1DPeclet]
    field_simp [hν.ne', hh.ne']
  have h1 : advDiff1D N ν a h i j = if 0 ≤ a then -(ν / h ^ 2) else -(ν / h ^ 2 + |a| / h) := by
    have hne1 : i.val ≠ j.val := by omega
    have hnot1 : ¬ (i.val = j.val + 1) := by omega
    rw [advDiff1D_apply]
    simp only [hne1, hnot1, hij, ↓reduceIte]
  have h2 : advDiff1D N ν a h j i = if 0 ≤ a then -(ν / h ^ 2 + |a| / h) else -(ν / h ^ 2) := by
    have hne2 : j.val ≠ i.val := by omega
    have heq2 : j.val = i.val + 1 := hij.symm
    rw [advDiff1D_apply]
    simp only [hne2, ↓reduceIte]
    simp only [heq2, ↓reduceIte]
  rw [h1, h2]
  simp only [advDiff1DSymWeight]
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]
    have hpow : Real.sqrt (1 + advDiff1DPeclet ν a h) ^ j.val =
        Real.sqrt (1 + advDiff1DPeclet ν a h) ^ i.val * Real.sqrt (1 + advDiff1DPeclet ν a h) := by
      rw [← hij, pow_succ]
    rw [hpow, hratio]
    field_simp [pow_ne_zero i.val hr_pos.ne', hr_pos.ne']
    rw [hsq]
  · simp only [ha, ↓reduceIte]
    have hpow : (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ ^ j.val =
        (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ ^ i.val *
          (Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹ := by
      rw [← hij, pow_succ]
    have hr_inv_ne : ((Real.sqrt (1 + advDiff1DPeclet ν a h))⁻¹) ^ i.val ≠ 0 :=
      pow_ne_zero i.val (inv_ne_zero hr_pos.ne')
    rw [hpow, hratio]
    field_simp [hr_inv_ne, hr_pos.ne']
    rw [hsq]

/-- `Matrix.advDiff1DSymMatrix N ν a h` is real symmetric for every `ν > 0, h > 0, a : ℝ`. -/
theorem isSymm_advDiff1DSymMatrix (N : ℕ) {ν a h : ℝ} (hν : 0 < ν) (hh : 0 < h) :
    (advDiff1DSymMatrix N ν a h).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  have hentry : ∀ u v : Fin N,
      advDiff1DSymMatrix N ν a h u v =
        (advDiff1DSymWeight ν a h u.val)⁻¹ * advDiff1D N ν a h u v *
          advDiff1DSymWeight ν a h v.val := fun u v ↦ by
    simp only [advDiff1DSymMatrix, diagonal_mul, mul_diagonal, mul_assoc]
  rw [hentry, hentry]
  rcases lt_trichotomy i.val j.val with hij | heq | hji
  · by_cases hadj : i.val + 1 = j.val
    · exact (advDiff1D_offdiag_ratio a hν hh hadj).symm
    · have h1 : i.val ≠ j.val := by omega
      have h2 : ¬ (i.val = j.val + 1) := by omega
      have h3 : j.val ≠ i.val := by omega
      have h4 : ¬ (j.val = i.val + 1) := by omega
      have h5 : ¬ (j.val + 1 = i.val) := by omega
      have h01 : advDiff1D N ν a h i j = 0 := by
        rw [advDiff1D_apply]; simp only [h1, h2, hadj, ↓reduceIte]
      have h02 : advDiff1D N ν a h j i = 0 := by
        rw [advDiff1D_apply]; simp only [h3, h4, h5, ↓reduceIte]
      rw [h01, h02]; ring
  · obtain rfl : i = j := Fin.ext heq; rfl
  · by_cases hadj : j.val + 1 = i.val
    · exact advDiff1D_offdiag_ratio a hν hh hadj
    · have h1 : i.val ≠ j.val := by omega
      have h2 : ¬ (i.val = j.val + 1) := by omega
      have h3 : ¬ (i.val + 1 = j.val) := by omega
      have h4 : j.val ≠ i.val := by omega
      have h5 : ¬ (j.val = i.val + 1) := by omega
      have h01 : advDiff1D N ν a h i j = 0 := by
        rw [advDiff1D_apply]; simp only [h1, h2, h3, ↓reduceIte]
      have h02 : advDiff1D N ν a h j i = 0 := by
        rw [advDiff1D_apply]; simp only [h4, h5, hadj, ↓reduceIte]
      rw [h01, h02]; ring

/-- Exact symmetric conjugate of `(advDiff1D N ν a h).jacobiMatrix` via
`diagonal (advDiff1DJacobiWeight N ν a h)`:
`D_J⁻¹ * B_J * D_J = 1 - D⁻¹/² * advDiff1DSymMatrix N ν a h * D⁻¹/²`. -/
theorem jacobiMatrix_advDiff1D_conj_symm (N : ℕ) {ν h : ℝ} (a : ℝ) (hν : 0 < ν) (hh : 0 < h) :
    let DJ := diagonal (advDiff1DJacobiWeight N ν a h)
    let DinvSqrt := diagonal (fun i : Fin N ↦ (Real.sqrt (advDiff1D N ν a h i i))⁻¹)
    let SJ := (1 : Matrix (Fin N) (Fin N) ℝ) - DinvSqrt * advDiff1DSymMatrix N ν a h * DinvSqrt
    DJ⁻¹ * (advDiff1D N ν a h).jacobiMatrix * DJ = SJ ∧ SJ.IsSymm := by
  dsimp only
  let w := advDiff1DJacobiWeight N ν a h
  let s : Fin N → ℝ := fun i ↦ advDiff1DSymWeight ν a h i.val
  let q : Fin N → ℝ := fun i ↦ (Real.sqrt (advDiff1D N ν a h i i))⁻¹
  have hw_pos : ∀ i : Fin N, 0 < w i := advDiff1DJacobiWeight_pos N hν hh
  have hq_pos : ∀ i : Fin N, 0 < q i :=
    fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (diag_advDiff1D_pos N hν hh i))
  have hDJ_inv : (diagonal w)⁻¹ = diagonal (fun i ↦ (w i)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(hw_pos i).ne']
    · simp [hij])
  have hdiag_inv : (advDiff1D N ν a h).diagPart⁻¹ =
      diagonal (fun i : Fin N ↦ (advDiff1D N ν a h i i)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, one_apply_eq]
      exact mul_inv_cancel₀ (diag_advDiff1D_ne_zero N hν hh i)
    · simp [hij])
  have hBJ : (advDiff1D N ν a h).jacobiMatrix =
      1 - (advDiff1D N ν a h).diagPart⁻¹ * advDiff1D N ν a h := by
    rw [jacobiMatrix_def, Matrix.mul_sub,
      nonsing_inv_mul _ ((advDiff1D N ν a h).diagPart.isUnit_iff_isUnit_det.mp
        (isUnit_diagPart_iff.mpr (diag_advDiff1D_ne_zero N hν hh)))]
  have hsym_S : ((1 : Matrix (Fin N) (Fin N) ℝ) -
      diagonal q * advDiff1DSymMatrix N ν a h * diagonal q).IsSymm := by
    rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul, diagonal_transpose,
      (isSymm_advDiff1DSymMatrix N hν hh).eq, ← Matrix.mul_assoc]
  refine ⟨?_, hsym_S⟩
  rw [hDJ_inv, hBJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    diagonal_mul_diagonal]
  have h1 : (diagonal fun i ↦ (w i)⁻¹ * w i) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hw_pos i).ne']
    · simp [hij]
  rw [h1]
  congr 1
  rw [hdiag_inv]
  ext i j
  have hlhs : (diagonal (fun k ↦ (w k)⁻¹) *
      (diagonal (fun k ↦ (advDiff1D N ν a h k k)⁻¹) * advDiff1D N ν a h) * diagonal w) i j =
      (q i * s i)⁻¹ * ((advDiff1D N ν a h i i)⁻¹ * advDiff1D N ν a h i j) * (q j * s j) := by
    simp only [diagonal_mul, mul_diagonal, w, advDiff1DJacobiWeight, q, s]
  have hrhs : (diagonal q * advDiff1DSymMatrix N ν a h * diagonal q) i j =
      q i * ((s i)⁻¹ * advDiff1D N ν a h i j * s j) * q j := by
    simp only [advDiff1DSymMatrix, diagonal_mul, mul_diagonal, q, s]
  rw [hlhs, hrhs]
  have hq2 : q i * q i = (advDiff1D N ν a h i i)⁻¹ := by
    dsimp only [q]
    rw [← mul_inv, Real.mul_self_sqrt (diag_advDiff1D_pos N hν hh i).le]
  have hqi_inv : (q i)⁻¹ = Real.sqrt (advDiff1D N ν a h i i) := by
    dsimp only [q]; rw [inv_inv]
  have hq_sq : (q i)⁻¹ * (advDiff1D N ν a h i i)⁻¹ = q i := by
    rw [← hq2]
    field_simp [(hq_pos i).ne']
  rw [mul_inv (q i) (s i)]
  calc
    (q i)⁻¹ * (s i)⁻¹ * ((advDiff1D N ν a h i i)⁻¹ * advDiff1D N ν a h i j) * (q j * s j)
      = ((q i)⁻¹ * (advDiff1D N ν a h i i)⁻¹) * ((s i)⁻¹ * advDiff1D N ν a h i j * s j) * q j := by
          ring
    _ = q i * ((s i)⁻¹ * advDiff1D N ν a h i j * s j) * q j := by rw [hq_sq]

private lemma spectrum_ofReal_isSymm_real {I : Type*} [Fintype I] [DecidableEq I]
    {S : Matrix I I ℝ} (hS : S.IsSymm) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (S.map Complex.ofReal)) :
    μ.im = 0 := by
  have hH : (S.map Complex.ofReal).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, ← hS.apply i j]
  rw [hH.spectrum_eq_image_range] at hμ
  rcases hμ with ⟨r, _, rfl⟩
  simp

private lemma spectrum_diag_conj_eq {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (B : Matrix I I ℝ) :
    spectrum ℂ (((diagonal w)⁻¹ * B * diagonal w).map Complex.ofReal) =
      spectrum ℂ (B.map Complex.ofReal) := by
  let u : Units (Matrix I I ℂ) :=
    { val := diagonal (fun i ↦ (w i : ℂ))
      inv := diagonal (fun i ↦ ((w i)⁻¹ : ℂ))
      val_inv := by
        rw [diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, one_apply_eq]
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')
        · simp [hij]
      inv_val := by
        rw [diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, one_apply_eq]
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hw i).ne')
        · simp [hij] }
  have hDinv : (diagonal w)⁻¹ = diagonal (fun i ↦ (w i)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(hw i).ne']
    · simp [hij])
  have hconj : ((diagonal w)⁻¹ * B * diagonal w).map Complex.ofReal =
      (u⁻¹ : Units (Matrix I I ℂ)).val * B.map Complex.ofReal * u.val := by
    rw [hDinv]
    ext i j
    simp [u, diagonal_mul, mul_diagonal]
  rw [hconj, spectrum.units_conjugate']

private lemma norm_lt_one_of_mem_spectrum_jacobiMatrix_of_reachable {I : Type*} [Fintype I]
    [DecidableEq I] {M : Matrix I I ℝ} (hdiag : ∀ i : I, 0 < M i i)
    (hdom : M.IsRowDiagDominant) {k₀ : I} (hk₀ : M.offDiagRowSum k₀ < ‖M k₀ k₀‖)
    (hreach : ∀ i : I, Relation.ReflTransGen M.OffDiagAdj i k₀)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.jacobiMatrix.map Complex.ofReal)) : ‖μ‖ < 1 := by
  have hdiag_ne : ∀ i : I, M i i ≠ 0 := fun i ↦ (hdiag i).ne'
  have hD : M.diagPart⁻¹ = diagonal (fun k ↦ (M k k)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext k l; by_cases hkl : k = l
    · subst hkl; simp [hdiag_ne k]
    · simp [hkl])
  have hB_diag : ∀ i : I, M.jacobiMatrix i i = 0 := fun i ↦ by
    rw [jacobiMatrix_def, hD]; simp [diagPart_def]
  have hB_row : ∀ u v : I, v ≠ u → M.jacobiMatrix u v = -(M u u)⁻¹ * M u v := fun u v hvu ↦ by
    rw [jacobiMatrix_def, hD, diagonal_mul, Matrix.sub_apply, diagPart_def,
      diagonal_apply_ne _ hvu.symm]
    ring
  by_contra! hge
  let T := μ • (1 : Matrix I I ℂ) - M.jacobiMatrix.map Complex.ofReal
  have hT_off : ∀ i : I, T.offDiagRowSum i = (M i i)⁻¹ * M.offDiagRowSum i := fun i ↦ by
    rw [offDiagRowSum_def, offDiagRowSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [show T i j = -((M.jacobiMatrix i j : ℂ)) by simp [T, one_apply_ne hji.symm], norm_neg,
      Complex.norm_real, Real.norm_eq_abs, ← Real.norm_eq_abs, hB_row i j hji, norm_mul,
      norm_neg, norm_inv, Real.norm_of_nonneg (hdiag i).le]
  have hT_diag : ∀ i : I, ‖T i i‖ = ‖μ‖ := fun i ↦ by simp [T, hB_diag i]
  have hT_dom : T.IsRowDiagDominant := fun i ↦ by
    rw [hT_off, hT_diag]
    have hle1 : (M i i)⁻¹ * M.offDiagRowSum i ≤ 1 := by
      rw [inv_mul_le_one₀ (hdiag i)]
      simpa [Real.norm_of_nonneg (hdiag i).le] using hdom i
    exact hle1.trans hge
  have hT_reach : ∀ i : I, ∃ k : I,
      Relation.ReflTransGen T.OffDiagAdj i k ∧ T.offDiagRowSum k < ‖T k k‖ := by
    intro i
    refine ⟨k₀, ?_, ?_⟩
    · have haux : ∀ u v : I, Relation.ReflTransGen M.OffDiagAdj u v →
          Relation.ReflTransGen T.OffDiagAdj u v := by
        intro u v huv
        induction huv with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          refine Relation.ReflTransGen.tail ih ⟨hbc.1, ?_⟩
          rw [show T b c = -((M.jacobiMatrix b c : ℂ)) by simp [T, one_apply_ne hbc.1],
            neg_ne_zero, Complex.ofReal_ne_zero, hB_row b c hbc.1.symm]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hdiag_ne b))) hbc.2
      exact haux i k₀ (hreach i)
    · rw [hT_off, hT_diag]
      have hlt1 : (M k₀ k₀)⁻¹ * M.offDiagRowSum k₀ < 1 := by
        rw [inv_mul_lt_one₀ (hdiag k₀)]
        simpa [Real.norm_of_nonneg (hdiag k₀).le] using hk₀
      exact hlt1.trans_le hge
  have hunit : IsUnit T := isUnit_of_isRowDiagDominant_of_reachable hT_dom hT_reach
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ hunit

/-- **Every complex eigenvalue of `(advDiff1D N ν a h).jacobiMatrix` is strictly real and lies
strictly inside `(-1, 1)`** for all `N ≥ 1`, `ν > 0`, `h > 0`, and arbitrary `a : ℝ`. -/
theorem spectrum_jacobiMatrix_advDiff1D_real_and_lt_one (N : ℕ) {ν a h : ℝ}
    (hν : 0 < ν) (hh : 0 < h) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((advDiff1D N ν a h).jacobiMatrix.map Complex.ofReal)) :
    μ.im = 0 ∧ ‖μ‖ < 1 := by
  let DJ := diagonal (advDiff1DJacobiWeight N ν a h)
  let DinvSqrt := diagonal (fun i : Fin N ↦ (Real.sqrt (advDiff1D N ν a h i i))⁻¹)
  let SJ := (1 : Matrix (Fin N) (Fin N) ℝ) - DinvSqrt * advDiff1DSymMatrix N ν a h * DinvSqrt
  have hsym := jacobiMatrix_advDiff1D_conj_symm N a hν hh
  have hSJ_eq : SJ = DJ⁻¹ * (advDiff1D N ν a h).jacobiMatrix * DJ := hsym.1.symm
  have hspec_eq : spectrum ℂ (SJ.map Complex.ofReal) =
      spectrum ℂ ((advDiff1D N ν a h).jacobiMatrix.map Complex.ofReal) := by
    rw [hSJ_eq]
    exact spectrum_diag_conj_eq (advDiff1DJacobiWeight N ν a h)
      (advDiff1DJacobiWeight_pos N hν hh) (advDiff1D N ν a h).jacobiMatrix
  have him : μ.im = 0 := by
    rw [← hspec_eq] at hμ
    exact spectrum_ofReal_isSymm_real hsym.2 hμ
  refine ⟨him, ?_⟩
  cases N with
  | zero =>
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    exact (hμ (isUnit_of_subsingleton _)).elim
  | succ m =>
    have hreach : ∀ i : Fin (m + 1),
        Relation.ReflTransGen (advDiff1D (m + 1) ν a h).OffDiagAdj i 0 := by
      intro i
      have hstep : ∀ k : ℕ, (hk : k < m + 1) →
          Relation.ReflTransGen (advDiff1D (m + 1) ν a h).OffDiagAdj ⟨k, hk⟩ 0 := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          refine Relation.ReflTransGen.head ?_ (ih (by omega))
          exact ⟨Fin.ne_of_val_ne (by simp), advDiff1D_subdiag_ne_zero hν hh rfl⟩
      exact hstep i.val i.isLt
    exact norm_lt_one_of_mem_spectrum_jacobiMatrix_of_reachable (diag_advDiff1D_pos (m + 1) hν hh)
      (isRowDiagDominant_advDiff1D (m + 1) hν.le hh) (offDiagRowSum_lt_diag_advDiff1D_zero hν hh)
      hreach hμ

end Symmetrization1D

/-! ### 3. 2D Tensor-Product Upwind Advection-Diffusion Operator -/

section AdvDiff2D

/-- 2D upwind finite-difference discretization of `-ν Δ u + ax ∂_x u + ay ∂_y u` on an
`Nx × Ny` tensor-product grid (`Fin Nx × Fin Ny`) with homogeneous Dirichlet BCs at bottom/left
and homogeneous Neumann BCs at top/right:
`advDiff2D Nx Ny ν ax ay hx hy = kroneckerSum (advDiff1D Nx ν ax hx) (advDiff1D Ny ν ay hy)`. -/
noncomputable def advDiff2D (Nx Ny : ℕ) (ν ax ay hx hy : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  kroneckerSum (advDiff1D Nx ν ax hx) (advDiff1D Ny ν ay hy)

/-- Definitional expansion of `Matrix.advDiff2D`. -/
theorem advDiff2D_def (Nx Ny : ℕ) (ν ax ay hx hy : ℝ) :
    advDiff2D Nx Ny ν ax ay hx hy =
      kroneckerSum (advDiff1D Nx ν ax hx) (advDiff1D Ny ν ay hy) := by rfl

/-- When `ν > 0`, `hx > 0`, `hy > 0`, every diagonal entry of `advDiff2D` is strictly positive. -/
theorem diag_advDiff2D_pos (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν)
    (hhx : 0 < hx) (hhy : 0 < hy) (ij : Fin Nx × Fin Ny) :
    0 < advDiff2D Nx Ny ν ax ay hx hy ij ij := by
  have hd : advDiff2D Nx Ny ν ax ay hx hy ij ij =
      advDiff1D Nx ν ax hx ij.1 ij.1 + advDiff1D Ny ν ay hy ij.2 ij.2 := by
    rw [advDiff2D_def, kroneckerSum_apply]
    simp only [↓reduceIte]
  rw [hd]
  exact add_pos (diag_advDiff1D_pos Nx hν hhx ij.1) (diag_advDiff1D_pos Ny hν hhy ij.2)

theorem diag_advDiff2D_ne_zero (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν)
    (hhx : 0 < hx) (hhy : 0 < hy) (ij : Fin Nx × Fin Ny) :
    advDiff2D Nx Ny ν ax ay hx hy ij ij ≠ 0 :=
  (diag_advDiff2D_pos Nx Ny hν hhx hhy ij).ne'

/-- Explicit entry formula for `advDiff2D`: interior diagonal is
`2 ν / hx² + 2 ν / hy² + |ax| / hx + |ay| / hy`, horizontal coupling uses `hx`, and vertical
coupling uses `hy`. -/
theorem advDiff2D_apply_interior {Nx Ny : ℕ} {ν ax ay hx hy : ℝ}
    {i : Fin Nx} {j : Fin Ny} (_hi0 : 0 < i.val) (hiN : i.val + 1 < Nx)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < Ny) :
    advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, j) =
      2 * (ν / hx ^ 2) + 2 * (ν / hy ^ 2) + |ax| / hx + |ay| / hy ∧
    (0 ≤ ay →
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val + 1, hjN⟩) = -(ν / hy ^ 2) ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val - 1, by omega⟩) = -(ν / hy ^ 2 + |ay| / hy)) ∧
    (ay < 0 →
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val + 1, hjN⟩) = -(ν / hy ^ 2 + |ay| / hy) ∧
      advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val - 1, by omega⟩) = -(ν / hy ^ 2)) := by
  refine ⟨?_, fun hay ↦ ⟨?_, ?_⟩, fun hay ↦ ⟨?_, ?_⟩⟩
  · have hd : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, j) =
        advDiff1D Nx ν ax hx i i + advDiff1D Ny ν ay hy j j := by
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [↓reduceIte]
    rw [hd, advDiff1D_apply, advDiff1D_apply]
    simp only [hiN.ne, hjN.ne, ↓reduceIte]
    ring
  · have hne1 : j ≠ ⟨j.val + 1, hjN⟩ := Fin.ne_of_val_ne (by simp)
    have hne2 : j.val ≠ j.val + 1 := by omega
    have hnot : ¬ (j.val = j.val + 1 + 1) := by omega
    have hstep : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val + 1, hjN⟩) =
        advDiff1D Ny ν ay hy j ⟨j.val + 1, hjN⟩ := by
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne1, ↓reduceIte, zero_add]
    rw [hstep, advDiff1D_apply]
    simp only [hne2, hnot, hay, ↓reduceIte]
  · have hne1 : j ≠ ⟨j.val - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hne2 : j.val ≠ j.val - 1 := by omega
    have heq : j.val = (j.val - 1) + 1 := by omega
    have hstep : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val - 1, by omega⟩) =
        advDiff1D Ny ν ay hy j ⟨j.val - 1, by omega⟩ := by
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne1, ↓reduceIte, zero_add]
    rw [hstep, advDiff1D_apply]
    dsimp only
    simp only [hne2, hay, ↓reduceIte]
    split_ifs; rfl
  · have hne1 : j ≠ ⟨j.val + 1, hjN⟩ := Fin.ne_of_val_ne (by simp)
    have hne2 : j.val ≠ j.val + 1 := by omega
    have hnot : ¬ (j.val = j.val + 1 + 1) := by omega
    have hnot_ay : ¬ (0 ≤ ay) := not_le_of_gt hay
    have hstep : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val + 1, hjN⟩) =
        advDiff1D Ny ν ay hy j ⟨j.val + 1, hjN⟩ := by
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne1, ↓reduceIte, zero_add]
    rw [hstep, advDiff1D_apply]
    simp only [hne2, hnot, hnot_ay, ↓reduceIte]
  · have hne1 : j ≠ ⟨j.val - 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hne2 : j.val ≠ j.val - 1 := by omega
    have heq : j.val = (j.val - 1) + 1 := by omega
    have hnot_ay : ¬ (0 ≤ ay) := not_le_of_gt hay
    have hstep : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, ⟨j.val - 1, by omega⟩) =
        advDiff1D Ny ν ay hy j ⟨j.val - 1, by omega⟩ := by
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne1, ↓reduceIte, zero_add]
    rw [hstep, advDiff1D_apply]
    dsimp only
    simp only [hne2, hnot_ay, ↓reduceIte]
    split_ifs; rfl

private lemma offDiagRowSum_advDiff2D_eq (Nx Ny : ℕ) (ν ax ay hx hy : ℝ) (ij : Fin Nx × Fin Ny) :
    (advDiff2D Nx Ny ν ax ay hx hy).offDiagRowSum ij =
      (advDiff1D Nx ν ax hx).offDiagRowSum ij.1 + (advDiff1D Ny ν ay hy).offDiagRowSum ij.2 := by
  rcases ij with ⟨i, j⟩
  rw [offDiagRowSum_def]
  have hpt : ∀ kl ∈ Finset.univ.erase (i, j),
      ‖advDiff2D Nx Ny ν ax ay hx hy (i, j) kl‖ =
        (if kl.2 = j ∧ kl.1 ≠ i then ‖advDiff1D Nx ν ax hx i kl.1‖ else 0) +
        (if kl.1 = i ∧ kl.2 ≠ j then ‖advDiff1D Ny ν ay hy j kl.2‖ else 0) := by
    intro ⟨k, l⟩ hkl
    have hne : (k, l) ≠ (i, j) := (Finset.mem_erase.mp hkl).1
    rw [advDiff2D_def, kroneckerSum_apply]
    by_cases hl : l = j
    · have hk : k ≠ i := fun h ↦ hne (Prod.ext h hl)
      simp only [hl, hk, hk.symm, true_and, ne_eq, not_false_eq_true, not_true_eq_false,
        and_false, ↓reduceIte, add_zero]
    · by_cases hk : k = i
      · simp only [hl, Ne.symm hl, hk, true_and, false_and, ne_eq, not_false_eq_true,
          ↓reduceIte, zero_add]
      · simp only [hl, Ne.symm hl, hk, Ne.symm hk, false_and, ↓reduceIte, add_zero, norm_zero]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  have hx_sum : (∑ kl ∈ Finset.univ.erase (i, j),
      if kl.2 = j ∧ kl.1 ≠ i then ‖advDiff1D Nx ν ax hx i kl.1‖ else 0) =
      (advDiff1D Nx ν ax hx).offDiagRowSum i := by
    let fx : Fin Nx × Fin Ny → ℝ := fun kl ↦
      if kl.2 = j ∧ kl.1 ≠ i then ‖advDiff1D Nx ν ax hx i kl.1‖ else 0
    have hfx0 : fx (i, j) = 0 := by simp [fx]
    have htot := Finset.add_sum_erase Finset.univ fx (Finset.mem_univ (i, j))
    rw [hfx0, zero_add] at htot
    change ∑ kl ∈ Finset.univ.erase (i, j), fx kl = _
    rw [htot, Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ l : Fin Ny, (∑ k : Fin Nx, fx (k, l)) =
        if l = j then (advDiff1D Nx ν ax hx).offDiagRowSum i else 0 := fun l ↦ by
      split_ifs with hl
      · subst hl
        rw [offDiagRowSum_def]
        have h0 : fx (i, l) = 0 := by simp [fx]
        have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ fx (k, l)) (Finset.mem_univ i)
        rw [h0, zero_add] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [fx, true_and, hki, ne_eq, not_false_eq_true, ↓reduceIte]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [fx, hl, false_and, ↓reduceIte]
    simp_rw [hcol]
    simp
  have hy_sum : (∑ kl ∈ Finset.univ.erase (i, j),
      if kl.1 = i ∧ kl.2 ≠ j then ‖advDiff1D Ny ν ay hy j kl.2‖ else 0) =
      (advDiff1D Ny ν ay hy).offDiagRowSum j := by
    let fy : Fin Nx × Fin Ny → ℝ := fun kl ↦
      if kl.1 = i ∧ kl.2 ≠ j then ‖advDiff1D Ny ν ay hy j kl.2‖ else 0
    have hfy0 : fy (i, j) = 0 := by simp [fy]
    have htot := Finset.add_sum_erase Finset.univ fy (Finset.mem_univ (i, j))
    rw [hfy0, zero_add] at htot
    change ∑ kl ∈ Finset.univ.erase (i, j), fy kl = _
    rw [htot, Fintype.sum_prod_type]
    have hrow : ∀ k : Fin Nx, (∑ l : Fin Ny, fy (k, l)) =
        if k = i then (advDiff1D Ny ν ay hy).offDiagRowSum j else 0 := fun k ↦ by
      split_ifs with hk
      · subst hk
        rw [offDiagRowSum_def]
        have h0 : fy (k, j) = 0 := by simp [fy]
        have h1 := Finset.add_sum_erase Finset.univ (fun l ↦ fy (k, l)) (Finset.mem_univ j)
        rw [h0, zero_add] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        simp only [fy, true_and, hlj, ne_eq, not_false_eq_true, ↓reduceIte]
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp only [fy, hk, false_and, ↓reduceIte]
    simp_rw [hrow]
    simp
  rw [hx_sum, hy_sum]

/-- Weak row diagonal dominance of `advDiff2D`. -/
theorem isRowDiagDominant_advDiff2D (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 ≤ ν)
    (hhx : 0 < hx) (hhy : 0 < hy) :
    (advDiff2D Nx Ny ν ax ay hx hy).IsRowDiagDominant := by
  intro ⟨i, j⟩
  have hdiag_nn_x : 0 ≤ advDiff1D Nx ν ax hx i i := by
    rw [advDiff1D_apply]; simp only [↓reduceIte]; split_ifs <;> positivity
  have hdiag_nn_y : 0 ≤ advDiff1D Ny ν ay hy j j := by
    rw [advDiff1D_apply]; simp only [↓reduceIte]; split_ifs <;> positivity
  have hd : advDiff2D Nx Ny ν ax ay hx hy (i, j) (i, j) =
      advDiff1D Nx ν ax hx i i + advDiff1D Ny ν ay hy j j := by
    rw [advDiff2D_def, kroneckerSum_apply]; simp only [↓reduceIte]
  rw [offDiagRowSum_advDiff2D_eq, hd,
    Real.norm_of_nonneg (add_nonneg hdiag_nn_x hdiag_nn_y),
    ← Real.norm_of_nonneg hdiag_nn_x, ← Real.norm_of_nonneg hdiag_nn_y]
  exact add_le_add (isRowDiagDominant_advDiff1D Nx hν hhx i)
    (isRowDiagDominant_advDiff1D Ny hν hhy j)

private lemma offDiagRowSum_lt_diag_advDiff2D_zero (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {ν ax ay hx hy : ℝ} (hν : 0 < ν) (hhx : 0 < hx) (hhy : 0 < hy) :
    (advDiff2D Nx Ny ν ax ay hx hy).offDiagRowSum (0, 0) <
      ‖advDiff2D Nx Ny ν ax ay hx hy (0, 0) (0, 0)‖ := by
  have hd : advDiff2D Nx Ny ν ax ay hx hy (0, 0) (0, 0) =
      advDiff1D Nx ν ax hx 0 0 + advDiff1D Ny ν ay hy 0 0 := by
    rw [advDiff2D_def, kroneckerSum_apply]; simp only [↓reduceIte]
  rw [offDiagRowSum_advDiff2D_eq, hd,
    Real.norm_of_nonneg (add_pos (diag_advDiff1D_pos Nx hν hhx 0)
      (diag_advDiff1D_pos Ny hν hhy 0)).le,
    ← Real.norm_of_nonneg (diag_advDiff1D_pos Nx hν hhx 0).le,
    ← Real.norm_of_nonneg (diag_advDiff1D_pos Ny hν hhy 0).le]
  exact add_lt_add (offDiagRowSum_lt_diag_advDiff1D_zero hν hhx)
    (offDiagRowSum_lt_diag_advDiff1D_zero hν hhy)

private lemma reach_advDiff2D_zero (mx my : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν)
    (hhx : 0 < hx) (hhy : 0 < hy) (ij : Fin (mx + 1) × Fin (my + 1)) :
    Relation.ReflTransGen (advDiff2D (mx + 1) (my + 1) ν ax ay hx hy).OffDiagAdj ij (0, 0) := by
  rcases ij with ⟨i, j⟩
  have hstep_x : ∀ k : ℕ, (hk : k < mx + 1) →
      Relation.ReflTransGen (advDiff2D (mx + 1) (my + 1) ν ax ay hx hy).OffDiagAdj
        (⟨k, hk⟩, j) (0, j) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine Relation.ReflTransGen.head ?_ (ih (by omega))
      refine ⟨by simp [Prod.ext_iff, Fin.ext_iff], ?_⟩
      have hne_x : (⟨k + 1, hk⟩ : Fin (mx + 1)) ≠ ⟨k, by omega⟩ := Fin.ne_of_val_ne (by simp)
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne_x, ↓reduceIte, add_zero]
      exact advDiff1D_subdiag_ne_zero hν hhx rfl
  have hstep_y : ∀ l : ℕ, (hl : l < my + 1) →
      Relation.ReflTransGen (advDiff2D (mx + 1) (my + 1) ν ax ay hx hy).OffDiagAdj
        (0, ⟨l, hl⟩) (0, 0) := by
    intro l
    induction l with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ l ih =>
      intro hl
      refine Relation.ReflTransGen.head ?_ (ih (by omega))
      refine ⟨by simp [Prod.ext_iff, Fin.ext_iff], ?_⟩
      have hne_y : (⟨l + 1, hl⟩ : Fin (my + 1)) ≠ ⟨l, by omega⟩ := Fin.ne_of_val_ne (by simp)
      rw [advDiff2D_def, kroneckerSum_apply]
      simp only [hne_y, ↓reduceIte, zero_add]
      exact advDiff1D_subdiag_ne_zero hν hhy rfl
  exact (hstep_x i.val i.isLt).trans (hstep_y j.val j.isLt)

/-- **Taussky invertibility of `advDiff2D`**: for all `Nx, Ny ≥ 1`, `ν > 0`, `hx, hy > 0`, and
`ax, ay : ℝ`, `advDiff2D` is nonsingular (`IsUnit`). -/
theorem isUnit_advDiff2D (Nx Ny : ℕ) {ν ax ay hx hy : ℝ} (hν : 0 < ν)
    (hhx : 0 < hx) (hhy : 0 < hy) :
    IsUnit (advDiff2D Nx Ny ν ax ay hx hy) := by
  cases Nx with
  | zero => exact isUnit_of_subsingleton _
  | succ mx =>
    cases Ny with
    | zero => exact isUnit_of_subsingleton _
    | succ my =>
      refine isUnit_of_isRowDiagDominant_of_reachable
        (isRowDiagDominant_advDiff2D (mx + 1) (my + 1) hν.le hhx hhy) fun ij ↦
        ⟨(0, 0), reach_advDiff2D_zero mx my hν hhx hhy ij,
          offDiagRowSum_lt_diag_advDiff2D_zero (mx + 1) (my + 1) hν hhx hhy⟩

/-- Exact real symmetric similarity of `advDiff2D` and its Jacobi matrix `(advDiff2D).jacobiMatrix`:
all complex eigenvalues of `B_J` are strictly real (`μ.im = 0`) and satisfy `‖μ‖ < 1`. -/
theorem spectrum_jacobiMatrix_advDiff2D_real_and_lt_one (Nx Ny : ℕ) {ν ax ay hx hy : ℝ}
    (hν : 0 < ν) (hhx : 0 < hx) (hhy : 0 < hy) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix.map Complex.ofReal)) :
    μ.im = 0 ∧ ‖μ‖ < 1 := by
  let s2 : Fin Nx × Fin Ny → ℝ := fun ij ↦
    advDiff1DSymWeight ν ax hx ij.1.val * advDiff1DSymWeight ν ay hy ij.2.val
  let q2 : Fin Nx × Fin Ny → ℝ := fun ij ↦
    (Real.sqrt (advDiff2D Nx Ny ν ax ay hx hy ij ij))⁻¹
  let w2 : Fin Nx × Fin Ny → ℝ := fun ij ↦ q2 ij * s2 ij
  have hs2_pos : ∀ ij, 0 < s2 ij := fun ij ↦
    mul_pos (advDiff1DSymWeight_pos hν hhx ij.1.val) (advDiff1DSymWeight_pos hν hhy ij.2.val)
  have hq2_pos : ∀ ij, 0 < q2 ij := fun ij ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (diag_advDiff2D_pos Nx Ny hν hhx hhy ij))
  have hw2_pos : ∀ ij, 0 < w2 ij := fun ij ↦ mul_pos (hq2_pos ij) (hs2_pos ij)
  let SA := (diagonal fun ij ↦ (s2 ij)⁻¹) * advDiff2D Nx Ny ν ax ay hx hy * diagonal s2
  have hSA_eq : SA =
      kroneckerSum (advDiff1DSymMatrix Nx ν ax hx) (advDiff1DSymMatrix Ny ν ay hy) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hlhs : SA (i₁, j₁) (i₂, j₂) =
        (s2 (i₁, j₁))⁻¹ * advDiff2D Nx Ny ν ax ay hx hy (i₁, j₁) (i₂, j₂) * s2 (i₂, j₂) := by
      simp only [SA, diagonal_mul, mul_diagonal, mul_assoc]
    have hx_entry : advDiff1DSymMatrix Nx ν ax hx i₁ i₂ =
        (advDiff1DSymWeight ν ax hx i₁.val)⁻¹ * advDiff1D Nx ν ax hx i₁ i₂ *
          advDiff1DSymWeight ν ax hx i₂.val := by
      simp only [advDiff1DSymMatrix, diagonal_mul, mul_diagonal, mul_assoc]
    have hy_entry : advDiff1DSymMatrix Ny ν ay hy j₁ j₂ =
        (advDiff1DSymWeight ν ay hy j₁.val)⁻¹ * advDiff1D Ny ν ay hy j₁ j₂ *
          advDiff1DSymWeight ν ay hy j₂.val := by
      simp only [advDiff1DSymMatrix, diagonal_mul, mul_diagonal, mul_assoc]
    rw [hlhs, kroneckerSum_apply, advDiff2D_def, kroneckerSum_apply]
    have hs1x : advDiff1DSymWeight ν ax hx i₁.val ≠ 0 := (advDiff1DSymWeight_pos hν hhx i₁.val).ne'
    have hs1y : advDiff1DSymWeight ν ay hy j₁.val ≠ 0 := (advDiff1DSymWeight_pos hν hhy j₁.val).ne'
    dsimp only [s2]
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, hx_entry, hy_entry, mul_inv]
        field_simp [hs1x, hs1y]
      · simp only [hi, ↓reduceIte, add_zero, hx_entry, mul_inv]
        field_simp [hs1x, hs1y]
    · by_cases hi : i₁ = i₂
      · subst hi
        simp only [hj, ↓reduceIte, zero_add, hy_entry, mul_inv]
        field_simp [hs1x, hs1y]
      · simp only [hj, hi, ↓reduceIte, add_zero, mul_zero, zero_mul]
  have hSA_symm : SA.IsSymm := by
    rw [hSA_eq]
    exact (isSymm_advDiff1DSymMatrix Nx hν hhx).kroneckerSum (isSymm_advDiff1DSymMatrix Ny hν hhy)
  let DJ := diagonal w2
  let SJ := (1 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ) -
      diagonal q2 * SA * diagonal q2
  have hSJ_symm : SJ.IsSymm := by
    dsimp only [SJ]
    rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_mul, diagonal_transpose,
      hSA_symm.eq, ← Matrix.mul_assoc]
  have hDJ_inv : DJ⁻¹ = diagonal (fun ij ↦ (w2 ij)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagonal_mul_diagonal]; ext ij kl; by_cases heq : ij = kl
    · subst heq; simp [(hw2_pos ij).ne']
    · simp [heq])
  have hdiag_inv : (advDiff2D Nx Ny ν ax ay hx hy).diagPart⁻¹ =
      diagonal (fun ij ↦ (advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diagPart_def, diagonal_mul_diagonal]; ext ij kl; by_cases heq : ij = kl
    · subst heq
      simp only [diagonal_apply_eq, one_apply_eq]
      exact mul_inv_cancel₀ (diag_advDiff2D_ne_zero Nx Ny hν hhx hhy ij)
    · simp [heq])
  have hBJ : (advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix =
      1 - (advDiff2D Nx Ny ν ax ay hx hy).diagPart⁻¹ * advDiff2D Nx Ny ν ax ay hx hy := by
    rw [jacobiMatrix_def, Matrix.mul_sub,
      nonsing_inv_mul _ ((advDiff2D Nx Ny ν ax ay hx hy).diagPart.isUnit_iff_isUnit_det.mp
        (isUnit_diagPart_iff.mpr (diag_advDiff2D_ne_zero Nx Ny hν hhx hhy)))]
  have hconj_SJ : SJ = DJ⁻¹ * (advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix * DJ := by
    dsimp only [SJ]
    rw [hDJ_inv, hBJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, diagonal_mul_diagonal]
    have h1 : (diagonal fun ij ↦ (w2 ij)⁻¹ * w2 ij) = 1 := by
      ext ij kl; by_cases heq : ij = kl
      · subst heq; simp [(hw2_pos ij).ne']
      · simp [heq]
    rw [h1]
    congr 1
    rw [hdiag_inv]
    ext ij kl
    have hlhs : (diagonal q2 * SA * diagonal q2) ij kl =
        q2 ij * ((s2 ij)⁻¹ * advDiff2D Nx Ny ν ax ay hx hy ij kl * s2 kl) * q2 kl := by
      simp only [SA, diagonal_mul, mul_diagonal]
    have hrhs : (diagonal (fun u ↦ (w2 u)⁻¹) *
        (diagonal (fun u ↦ (advDiff2D Nx Ny ν ax ay hx hy u u)⁻¹) *
          advDiff2D Nx Ny ν ax ay hx hy) * DJ) ij kl =
        (q2 ij * s2 ij)⁻¹ *
          ((advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹ * advDiff2D Nx Ny ν ax ay hx hy ij kl) *
          (q2 kl * s2 kl) := by
      simp only [DJ, diagonal_mul, mul_diagonal, w2]
    rw [hlhs, hrhs, mul_inv (q2 ij) (s2 ij)]
    have hq2_sq : q2 ij * q2 ij = (advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹ := by
      dsimp only [q2]
      rw [← mul_inv, Real.mul_self_sqrt (diag_advDiff2D_pos Nx Ny hν hhx hhy ij).le]
    have hq_rel : (q2 ij)⁻¹ * (advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹ = q2 ij := by
      rw [← hq2_sq]
      field_simp [(hq2_pos ij).ne']
    calc
      q2 ij * ((s2 ij)⁻¹ * advDiff2D Nx Ny ν ax ay hx hy ij kl * s2 kl) * q2 kl
        = ((q2 ij)⁻¹ * (advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹) *
            ((s2 ij)⁻¹ * advDiff2D Nx Ny ν ax ay hx hy ij kl * s2 kl) * q2 kl := by
            rw [hq_rel]
      _ = (q2 ij)⁻¹ * (s2 ij)⁻¹ *
            ((advDiff2D Nx Ny ν ax ay hx hy ij ij)⁻¹ * advDiff2D Nx Ny ν ax ay hx hy ij kl) *
            (q2 kl * s2 kl) := by ring
  have hspec_eq : spectrum ℂ (SJ.map Complex.ofReal) =
      spectrum ℂ ((advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix.map Complex.ofReal) := by
    rw [hconj_SJ]
    exact spectrum_diag_conj_eq w2 hw2_pos (advDiff2D Nx Ny ν ax ay hx hy).jacobiMatrix
  have him : μ.im = 0 := by
    rw [← hspec_eq] at hμ
    exact spectrum_ofReal_isSymm_real hSJ_symm hμ
  refine ⟨him, ?_⟩
  cases Nx with
  | zero =>
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
    exact (hμ (isUnit_of_subsingleton _)).elim
  | succ mx =>
    cases Ny with
    | zero =>
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      exact (hμ (isUnit_of_subsingleton _)).elim
    | succ my =>
      exact norm_lt_one_of_mem_spectrum_jacobiMatrix_of_reachable
        (diag_advDiff2D_pos (mx + 1) (my + 1) hν hhx hhy)
        (isRowDiagDominant_advDiff2D (mx + 1) (my + 1) hν.le hhx hhy)
        (offDiagRowSum_lt_diag_advDiff2D_zero (mx + 1) (my + 1) hν hhx hhy)
        (reach_advDiff2D_zero mx my hν hhx hhy) hμ

end AdvDiff2D

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` upwind advection-diffusion witness (`ν = 1, a = 2, h = 1`): `A` is strictly
nonsymmetric (`A 1 0 = -3 ≠ -1 = A 0 1`) and invertible, yet all complex eigenvalues of its Jacobi
matrix are strictly real with `‖μ‖ < 1`. -/
theorem advDiff1D_two_witness :
    let A := advDiff1D 2 1 2 1
    A 1 0 = -3 ∧ A 0 1 = -1 ∧ IsUnit A ∧
      ∀ μ ∈ spectrum ℂ (A.jacobiMatrix.map Complex.ofReal), μ.im = 0 ∧ ‖μ‖ < 1 := by
  dsimp only
  refine ⟨?_, ?_, isUnit_advDiff1D 2 zero_lt_one zero_lt_one,
    fun μ hμ ↦ spectrum_jacobiMatrix_advDiff1D_real_and_lt_one 2 zero_lt_one zero_lt_one hμ⟩
  · simp [advDiff1D_apply]; norm_num
  · simp [advDiff1D_apply]

/-- Concrete `2 × 2` tensor-product upwind witness with distinct spacings `hx = 1, hy = 2` and
negative `ay = -4` (verifying `hy` rather than `hx` enters the `y`-coupling, and that every
eigenvalue of `B_J` is strictly real in `(-1, 1)`). -/
theorem advDiff2D_two_by_two_witness :
    let A := advDiff2D 2 2 1 2 (-4) 1 2
    A (0, 0) (0, 1) = -(1 / 4 + 2) ∧ IsUnit A ∧
      ∀ μ ∈ spectrum ℂ (A.jacobiMatrix.map Complex.ofReal), μ.im = 0 ∧ ‖μ‖ < 1 := by
  dsimp only
  refine ⟨?_, isUnit_advDiff2D 2 2 zero_lt_one zero_lt_one two_pos,
    fun μ hμ ↦ spectrum_jacobiMatrix_advDiff2D_real_and_lt_one 2 2 zero_lt_one zero_lt_one two_pos
      hμ⟩
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  rw [advDiff2D_def, kroneckerSum_apply]
  simp only [hne01, ↓reduceIte, zero_add, advDiff1D_apply]
  norm_num

end Witnesses

end Matrix

end
