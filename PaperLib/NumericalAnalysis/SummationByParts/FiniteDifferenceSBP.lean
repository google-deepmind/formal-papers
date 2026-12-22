module

public import PaperLib.NumericalAnalysis.SummationByParts.Operator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Uniform-Grid Finite-Difference SBP Operators, Discrete Lifting, and SAT Regularization

Explicit arbitrary-$N$ uniform-grid finite-difference summation-by-parts (SBP) infrastructure,
discrete Dirac boundary lifting, and Simultaneous Approximation Term (SAT) initial-value
regularization on canonical Mathlib carriers (`Matrix (Fin N) (Fin N) ℝ`, `Fin N → ℝ`,
`Submodule ℝ (ℝ → ℝ)`):

1. **Equidistant closed grids** (
 ): `uniformStep`, `uniformGrid`, endpoint identities,
   `strictMono_uniformGrid`, `isClosedGrid_uniformGrid`, and `gridSpacing_uniformGrid`.
2. **Discrete Dirac delta and boundary lifting** (
 ): Nordström's lifting vector `discreteDirac`, diagonal and
   inverse-diagonal matrix-vector identities, exact quadrature point reproduction in
   `weightedInner`, and endpoint transpose formulas `transpose_mulVec_single_zero_eq` and
   `transpose_mulVec_single_last_eq`.
3. **Nordström's SAT initial-value operator and saddle-point invertibility**
: `satInitialMatrix`,
   `satInitialDiff`, `hasFDerivAt_satInitialDiff`, adjoint SBP identity
   `transpose_satInitialMatrix_mul_diagonal`, universal energy-based invertibility
   (`mulVec_satInitialMatrix_eq_zero_iff`, `bijective_satInitialMatrix_mulVec`,
   `isUnit_det_satInitialMatrix`), and first-row non-degeneracy
   (`exists_ne_zero_row_zero_of_isFSBPOperator`,
   `eq_zero_of_smul_single_zero_add_transpose_mulVec_single_zero`).
4. **Classical second-order operator `SBP21` ($N \ge 2$)** (
 ): `sbp21Weights`, `sbp21Stiffness`, `sbp21Diff`,
   `isFSBPOperator_sbp21`, interior quadratic exactness `sbp21Diff_mulVec_sq_interior`, and exact
   constant kernel `sbp21Diff_mulVec_eq_zero_iff`.
5. **Strand's fourth-order diagonal-norm operator `SBP42` ($N \ge 8$)** (
 ): `sbp42UnitWeight`, `sbp42Weights`, `sbp42Upper`, `sbp42Stiffness`,
   `sbp42Diff`, `isFSBPOperator_sbp42`, interior exactness on $t^3$ and $t^4$, exact constant
   kernel `sbp42Diff_mulVec_eq_zero_iff`, and boundary-accuracy sharpness witnesses on $N = 8$.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `uniformStep`, `uniformGrid`, `uniformStep_pos`,
  `uniformGrid_zero`, `uniformGrid_last`, `uniformGrid_succ_sub`, `strictMono_uniformGrid`,
  `isClosedGrid_uniformGrid`, `gridSpacing_uniformGrid`, `discreteDirac`,
  `diagonal_mulVec_discreteDirac`, `diagonal_inv_mulVec_single`, `inv_diagonal_mulVec_single`,
  `dotProduct_diagonal_mulVec_discreteDirac`, `weightedInner_discreteDirac_right`,
  `weightedInner_discreteDirac_left`, `transpose_mulVec_single_zero_eq`,
  `transpose_mulVec_single_last_eq`, `satInitialMatrix`, `satInitialDiff`,
  `satInitialDiff_eq_add_discreteDirac`, `satInitialDiff_eq_mulVec_of_init`,
  `satInitialDiff_sub_eq_satInitialMatrix_mulVec`, `satInitialMatrix_mulVec_one`,
  `hasFDerivAt_satInitialDiff`, `transpose_satInitialMatrix_mul_diagonal`,
  `transpose_satInitialMatrix_mulVec_diagonal`, `mulVec_satInitialMatrix_eq_zero_iff`,
  `bijective_satInitialMatrix_mulVec`, `isUnit_det_satInitialMatrix`,
  `exists_ne_zero_row_zero_of_isFSBPOperator`,
  `eq_zero_of_smul_single_zero_add_transpose_mulVec_single_zero`, `sbp21Weights`, `sbp21Stiffness`,
  `sbp21Diff`, `sbp21Weights_pos`, `stiffnessMatrix_sbp21`, `sbp21Stiffness_add_transpose`,
  `isFSBPOperator_sbp21`, `sbp21Diff_mulVec_sq_interior`, `sbp21Diff_mulVec_eq_zero_iff`,
  `sbp42UnitWeight`, `sbp42Weights`, `sbp42Upper`, `sbp42Stiffness`, `sbp42Diff`,
  `sbp42UnitWeight_pos`, `sbp42Weights_pos`, `stiffnessMatrix_sbp42`,
  `sbp42Stiffness_add_transpose`, `isFSBPOperator_sbp42`, `sbp42Diff_mulVec_cube_interior`,
  `sbp42Diff_mulVec_pow_four_interior`, `sbp42Diff_mulVec_eq_zero_iff`,
  `sbp21Diff_eight_mulVec_sq_zero_ne_zero`, `sbp42Diff_eight_mulVec_sq_zero`.

## References

* Alexander Rothkopf, Jan Nordström, *The crucial role of Lagrange multipliers in a space-time
  symmetry preserving discretization scheme for IVPs*, arXiv:2312.09772 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix NNReal

/-! ### Equidistant Closed Grids -/

section UniformGrid

/-- Uniform mesh step $\Delta x = (b - a) / (N - 1)$ for an $N$-node equidistant grid on $[a, b]$
(totalized to $0$ when $N \le 1$). -/
noncomputable def uniformStep (N : ℕ) (a b : ℝ) : ℝ := (b - a) / ((N - 1 : ℕ) : ℝ)

theorem uniformStep_def (N : ℕ) (a b : ℝ) : uniformStep N a b = (b - a) / ((N - 1 : ℕ) : ℝ) := rfl

/-- Equidistant $N$-node grid $x_i = a + i\,\Delta x$ on $[a, b]$. -/
noncomputable def uniformGrid (N : ℕ) (a b : ℝ) : Fin N → ℝ :=
  fun i ↦ a + (i.val : ℝ) * uniformStep N a b

theorem uniformGrid_def (N : ℕ) (a b : ℝ) :
    uniformGrid N a b = fun i ↦ a + (i.val : ℝ) * uniformStep N a b := rfl

@[simp, grind =]
theorem uniformGrid_apply (N : ℕ) (a b : ℝ) (i : Fin N) :
    uniformGrid N a b i = a + (i.val : ℝ) * uniformStep N a b := rfl

/-- For $N \ge 2$ and $a < b$, the uniform mesh step is strictly positive. -/
theorem uniformStep_pos {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    0 < uniformStep N a b :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))

/-- The first node of `uniformGrid N a b` equals $a$ whenever $N > 0$. -/
theorem uniformGrid_zero {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    uniformGrid N a b ⟨0, hN⟩ = a := by simp

/-- The last node of `uniformGrid N a b` equals $b$ whenever $N \ge 2$. -/
theorem uniformGrid_last {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    uniformGrid N a b ⟨N - 1, by omega⟩ = b := by
  have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformGrid_apply, uniformStep_def]
  dsimp only
  rw [mul_div_cancel₀ _ hne]; ring

/-- Consecutive nodes of `uniformGrid N a b` are separated by `uniformStep N a b`. -/
theorem uniformGrid_succ_sub {N : ℕ} (a b : ℝ) (i : Fin (N - 1)) :
    uniformGrid N a b ⟨i.val + 1, by omega⟩ - uniformGrid N a b ⟨i.val, by omega⟩ =
      uniformStep N a b := by
  simp only [uniformGrid_apply, Nat.cast_add, Nat.cast_one]; ring

/-- For $N \ge 2$ and $a < b$, `uniformGrid N a b` is strictly increasing. -/
theorem strictMono_uniformGrid {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    StrictMono (uniformGrid N a b) := fun i j hij ↦ by
  simp only [uniformGrid_apply]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (uniformStep_pos hN hab)]

/-- For $N \ge 2$ and $a < b$, `uniformGrid N a b` is a closed grid on $[a, b]$. -/
theorem isClosedGrid_uniformGrid {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    IsClosedGrid a b (uniformGrid N a b) := by
  rw [isClosedGrid_iff]
  exact ⟨hN, strictMono_uniformGrid hN hab, uniformGrid_zero (by omega) a b,
    uniformGrid_last hN a b⟩

/-- For $N \ge 2$ and $a < b$, the maximum grid spacing of `uniformGrid N a b` equals
`uniformStep N a b`. -/
theorem gridSpacing_uniformGrid {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    gridSpacing (uniformGrid N a b) = uniformStep N a b := by
  have hpos := uniformStep_pos hN hab
  refine le_antisymm ?_ ?_
  · rw [gridSpacing_def, ← NNReal.coe_mk (uniformStep N a b) hpos.le, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    change |uniformGrid N a b ⟨i.val + 1, _⟩ - uniformGrid N a b ⟨i.val, _⟩| ≤ uniformStep N a b
    rw [uniformGrid_succ_sub, abs_of_pos hpos]
  · have hle := abs_sub_succ_le_gridSpacing (uniformGrid N a b) ⟨0, by omega⟩
    rwa [uniformGrid_succ_sub, abs_of_pos hpos] at hle

end UniformGrid

/-! ### Discrete Dirac Delta and Boundary Lifting Vectors -/

section DiscreteDirac

/-- Nordström's discrete Dirac delta (quadrature lifting vector) $\tilde{e}_k = p_k^{-1} e_k$ at
node $k \in \mathrm{Fin}\;N$ associated with weights $p : \mathrm{Fin}\;N \to \mathbb{R}$. -/
noncomputable def discreteDirac {N : ℕ} (p : Fin N → ℝ) (k : Fin N) : Fin N → ℝ :=
  (p k)⁻¹ • Pi.single k 1

theorem discreteDirac_def {N : ℕ} (p : Fin N → ℝ) (k : Fin N) :
    discreteDirac p k = (p k)⁻¹ • Pi.single k 1 := rfl

@[simp, grind =]
theorem discreteDirac_apply {N : ℕ} (p : Fin N → ℝ) (k i : Fin N) :
    discreteDirac p k i = if i = k then (p k)⁻¹ else 0 := by
  rw [discreteDirac_def, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Evaluating `discreteDirac p k` at node $k$ yields $(p_k)^{-1}$. -/
theorem discreteDirac_apply_self {N : ℕ} (p : Fin N → ℝ) (k : Fin N) :
    discreteDirac p k k = (p k)⁻¹ := by simp

/-- Evaluating `discreteDirac p k` at any node $i \neq k$ yields $0$. -/
theorem discreteDirac_apply_of_ne {N : ℕ} (p : Fin N → ℝ) {k i : Fin N} (h : i ≠ k) :
    discreteDirac p k i = 0 := by simp [h]

/-- Multiplying `discreteDirac p k` by $\mathrm{diag}(p)$ recovers $e_k$ whenever $p_k \neq 0$. -/
theorem diagonal_mulVec_discreteDirac {N : ℕ} {p : Fin N → ℝ} {k : Fin N} (hpk : p k ≠ 0) :
    Matrix.diagonal p *ᵥ discreteDirac p k = Pi.single k 1 := by
  ext i
  rw [Matrix.mulVec_diagonal, discreteDirac_apply, Pi.single_apply]
  by_cases hik : i = k
  · subst hik; simp [mul_inv_cancel₀ hpk]
  · simp [hik]

/-- Multiplying $e_k$ by $\mathrm{diag}(p_0^{-1}, \dots, p_{N - 1}^{-1})$ gives
`discreteDirac p k`. -/
theorem diagonal_inv_mulVec_single {N : ℕ} (p : Fin N → ℝ) (k : Fin N) :
    Matrix.diagonal (fun i ↦ (p i)⁻¹) *ᵥ Pi.single k 1 = discreteDirac p k := by
  ext i
  rw [Matrix.mulVec_diagonal, Pi.single_apply, discreteDirac_apply]
  split_ifs with hik <;> [subst hik; skip] <;> simp

/-- When every weight $p_i$ is non-zero, $P = \mathrm{diag}(p)$ is invertible and
$P^{-1} e_k = \tilde{e}_k(p)$. -/
theorem inv_diagonal_mulVec_single {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, p i ≠ 0) (k : Fin N) :
    (Matrix.diagonal p)⁻¹ *ᵥ Pi.single k 1 = discreteDirac p k := by
  have hinv : (Matrix.diagonal p)⁻¹ = Matrix.diagonal (fun i ↦ (p i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i; exact mul_inv_cancel₀ (hp i)
  rw [hinv, diagonal_inv_mulVec_single]

/-- Exact quadrature point reproduction: $f^T (\mathrm{diag}(p)\,\tilde{e}_k) = f_k$ whenever
$p_k \neq 0$. -/
theorem dotProduct_diagonal_mulVec_discreteDirac {N : ℕ} {p : Fin N → ℝ} {k : Fin N}
    (hpk : p k ≠ 0) (f : Fin N → ℝ) :
    f ⬝ᵥ (Matrix.diagonal p *ᵥ discreteDirac p k) = f k := by
  rw [diagonal_mulVec_discreteDirac hpk, dotProduct_single, mul_one]

/-- Exact quadrature reproduction in the right slot of `weightedInner` whenever $p_k \neq 0$. -/
theorem weightedInner_discreteDirac_right {N : ℕ} {p : Fin N → ℝ} {k : Fin N} (hpk : p k ≠ 0)
    (f : Fin N → ℝ) : weightedInner p f (discreteDirac p k) = f k := by
  rw [weightedInner_eq_dotProduct, dotProduct_diagonal_mulVec_discreteDirac hpk]

/-- Exact quadrature reproduction in the left slot of `weightedInner` whenever $p_k \neq 0$. -/
theorem weightedInner_discreteDirac_left {N : ℕ} {p : Fin N → ℝ} {k : Fin N} (hpk : p k ≠ 0)
    (f : Fin N → ℝ) : weightedInner p (discreteDirac p k) f = f k := by
  rw [weightedInner_symm, weightedInner_discreteDirac_right hpk]

private theorem transpose_mulVec_single_of_sbp {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (k : Fin N)
    {s : ℝ} (hE : sbpBoundaryOp N *ᵥ discreteDirac p k = s • Pi.single k 1) :
    Dᵀ *ᵥ Pi.single k 1 = s • Pi.single k 1 - Matrix.diagonal p *ᵥ (D *ᵥ discreteDirac p k) := by
  have hsbp := congr_arg (fun M ↦ M *ᵥ discreteDirac p k) hF.sbp_eq
  have hQT : (stiffnessMatrix p D)ᵀ *ᵥ discreteDirac p k = Dᵀ *ᵥ Pi.single k 1 := by
    rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← Matrix.mulVec_mulVec, diagonal_mulVec_discreteDirac (hF.weight_pos k).ne']
  have hQ : stiffnessMatrix p D *ᵥ discreteDirac p k =
      Matrix.diagonal p *ᵥ (D *ᵥ discreteDirac p k) := by
    rw [stiffnessMatrix_def, ← Matrix.mulVec_mulVec]
  rw [Matrix.add_mulVec, hQ, hQT, hE] at hsbp
  exact eq_sub_of_add_eq' hsbp

/-- Left-endpoint transpose identity for an FSBP operator on $N \ge 2$ nodes:
$D^T e_0 = -p_0^{-1} e_0 - P D \tilde{e}_0$. -/
theorem transpose_mulVec_single_zero_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (hN : 2 ≤ N) :
    Dᵀ *ᵥ Pi.single ⟨0, by omega⟩ 1 =
      -(p ⟨0, by omega⟩)⁻¹ • Pi.single ⟨0, by omega⟩ 1 -
        Matrix.diagonal p *ᵥ (D *ᵥ discreteDirac p ⟨0, by omega⟩) := by
  refine transpose_mulVec_single_of_sbp hF ⟨0, by omega⟩ ?_
  rw [sbpBoundaryOp_eq_diagonal hN]
  ext i
  rw [Matrix.mulVec_diagonal, discreteDirac_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = ⟨0, by omega⟩ <;> [subst hi; skip] <;> simp [*]

/-- Right-endpoint transpose identity for an FSBP operator on $N \ge 2$ nodes:
$D^T e_{N - 1} = p_{N - 1}^{-1} e_{N - 1} - P D \tilde{e}_{N - 1}$. -/
theorem transpose_mulVec_single_last_eq {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (hN : 2 ≤ N) :
    Dᵀ *ᵥ Pi.single ⟨N - 1, by omega⟩ 1 =
      (p ⟨N - 1, by omega⟩)⁻¹ • Pi.single ⟨N - 1, by omega⟩ 1 -
        Matrix.diagonal p *ᵥ (D *ᵥ discreteDirac p ⟨N - 1, by omega⟩) := by
  refine transpose_mulVec_single_of_sbp hF ⟨N - 1, by omega⟩ ?_
  rw [sbpBoundaryOp_eq_diagonal hN]
  ext i
  rw [Matrix.mulVec_diagonal, discreteDirac_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hi : i = ⟨N - 1, by omega⟩
  · subst hi
    have hne : N - 1 ≠ 0 := by omega
    simp [hne]
  · simp [hi]

end DiscreteDirac

/-! ### Nordström's SAT-Regularized Initial-Value Operator and Saddle-Point Invertibility -/

section SATInitial

/-- Homogeneous SAT initial-value matrix $\bar{D} = D + p_0^{-1} e_0 e_0^T$ adding $(p_0)^{-1}$ at
entry $(0, 0)$. -/
noncomputable def satInitialMatrix {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  D + Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (p i)⁻¹ else 0

theorem satInitialMatrix_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    satInitialMatrix p D = D + Matrix.of fun i j ↦ if i.val = 0 ∧
        j.val = 0 then (p i)⁻¹ else 0 := rfl

@[simp, grind =]
theorem satInitialMatrix_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    satInitialMatrix p D i j = D i j + if i.val = 0 ∧ j.val = 0 then (p i)⁻¹ else 0 := rfl

/-- Affine SAT initial-value derivative $\bar{\mathcal{D}}(u) = D u +
p_0^{-1}(u_0 - u_{\mathrm{init}}) e_0$ weakly enforcing $u_0 = u_{\mathrm{init}}$. -/
noncomputable def satInitialDiff {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uInit : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  D *ᵥ u + fun i ↦ if i.val = 0 then (p i)⁻¹ * (u i - uInit) else 0

theorem satInitialDiff_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uInit : ℝ) (u : Fin N → ℝ) :
    satInitialDiff p D uInit u =
      D *ᵥ u + fun i ↦ if i.val = 0 then (p i)⁻¹ * (u i - uInit) else 0 := rfl

@[simp, grind =]
theorem satInitialDiff_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uInit : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    satInitialDiff p D uInit u i =
      (D *ᵥ u) i + if i.val = 0 then (p i)⁻¹ * (u i - uInit) else 0 := rfl

private theorem satInitialMatrix_mulVec_apply {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (satInitialMatrix p D *ᵥ v) i = (D *ᵥ v) i + if i.val = 0 then (p i)⁻¹ * v i else 0 := by
  rw [satInitialMatrix_def, Matrix.add_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj0 : j.val ≠ 0 := fun hj ↦ hji (Fin.ext (hj.trans hi.symm))
      simp [hj0]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · simp [hi]

/-- Representation of `satInitialDiff` via `discreteDirac` at node $0$ when $N > 0$. -/
theorem satInitialDiff_eq_add_discreteDirac {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uInit : ℝ) (u : Fin N → ℝ) :
    satInitialDiff p D uInit u = D *ᵥ u + (u ⟨0, hN⟩ - uInit) • discreteDirac p ⟨0, hN⟩ := by
  ext i
  rw [satInitialDiff_apply, Pi.add_apply, Pi.smul_apply, discreteDirac_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    subst hi0; simp [mul_comm]
  · simp [hi, show i ≠ ⟨0, hN⟩ from fun h ↦ hi (congr_arg Fin.val h)]

/-- When $u_0 = u_{\mathrm{init}}$, `satInitialDiff` reduces to $D u$. -/
theorem satInitialDiff_eq_mulVec_of_init {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uInit : ℝ) {u : Fin N → ℝ} (hu : u ⟨0, hN⟩ = uInit) :
    satInitialDiff p D uInit u = D *ᵥ u := by
  rw [satInitialDiff_eq_add_discreteDirac hN, hu, sub_self, zero_smul, add_zero]

/-- Affine difference identity: $\bar{\mathcal{D}}(u) - \bar{\mathcal{D}}(v) = \bar{D}(u - v)$. -/
theorem satInitialDiff_sub_eq_satInitialMatrix_mulVec {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uInit : ℝ) (u v : Fin N → ℝ) :
    satInitialDiff p D uInit u - satInitialDiff p D uInit v = satInitialMatrix p D *ᵥ (u - v) := by
  ext i
  rw [Pi.sub_apply, satInitialDiff_apply, satInitialDiff_apply, satInitialMatrix_mulVec_apply,
    Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
  split_ifs <;> ring

/-- Action of `satInitialMatrix` on $\mathbf{1}$ for an FSBP operator with $1 \in \mathcal{F}$ and
$N > 0$: $\bar{D} \mathbf{1} = \tilde{e}_0(p)$. -/
theorem satInitialMatrix_mulVec_one {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D)
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ F) (hN : 0 < N) :
    satInitialMatrix p D *ᵥ (fun _ ↦ 1) = discreteDirac p ⟨0, hN⟩ := by
  ext i
  rw [satInitialMatrix_mulVec_apply, hF.mulVec_one_eq_zero h1, Pi.zero_apply, zero_add,
    discreteDirac_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    subst hi0; simp
  · simp [hi, show i ≠ ⟨0, hN⟩ from fun h ↦ hi (congr_arg Fin.val h)]

/-- Fréchet differentiability of `satInitialDiff`: its derivative at every $u \in \mathbb{R}^N$ is
the continuous linear map induced by `satInitialMatrix p D`. -/
theorem hasFDerivAt_satInitialDiff {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (uInit : ℝ) (u : Fin N → ℝ) :
    HasFDerivAt (satInitialDiff p D uInit)
      (Matrix.toLin' (satInitialMatrix p D)).toContinuousLinearMap u := by
  let L := (Matrix.toLin' (satInitialMatrix p D)).toContinuousLinearMap
  let c : Fin N → ℝ := fun i ↦ if i.val = 0 then (p i)⁻¹ * uInit else 0
  have heq : satInitialDiff p D uInit = fun v ↦ L v - c := by
    ext v i
    change satInitialDiff p D uInit v i = (satInitialMatrix p D *ᵥ v) i - c i
    rw [satInitialDiff_apply, satInitialMatrix_mulVec_apply]
    dsimp only [c]; split_ifs <;> ring
  rw [heq]
  exact L.hasFDerivAt.sub_const c

/-- Adjoint SBP identity for Nordström's SAT initial matrix when $N \ge 2$:
$\bar{D}^T P = E^{\mathrm{R}}_N - P D$, leaving only $+1$ at $(N - 1, N - 1)$. -/
theorem transpose_satInitialMatrix_mul_diagonal {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D)
    (hN : 2 ≤ N) :
    (satInitialMatrix p D)ᵀ * Matrix.diagonal p =
      Matrix.of (fun i j ↦ if i.val = N - 1 ∧ j.val = N - 1 then 1 else 0) -
        Matrix.diagonal p * D := by
  have h0N : 0 ≠ N - 1 := by omega
  have hN0 : N - 1 ≠ 0 := by omega
  ext i j
  have hij := congr_fun (congr_fun hF.sbp_eq i) j
  rw [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply, stiffnessMatrix_apply,
    sbpBoundaryOp_apply_of_two_le hN] at hij
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, satInitialMatrix_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.diagonal_mul]
  by_cases heq : i = j
  · subst heq
    by_cases hi0 : i.val = 0
    · have hp_cancel : (p i)⁻¹ * p i = 1 := inv_mul_cancel₀ (hF.weight_pos i).ne'
      simp only [↓reduceIte, hi0, h0N, and_self] at hij ⊢
      rw [add_mul, hp_cancel]; linarith
    · by_cases hiN : i.val = N - 1
      · simp only [↓reduceIte, hiN, hN0, and_self] at hij ⊢; linarith
      · simp only [↓reduceIte, hi0, hiN, and_self] at hij ⊢; linarith
  · have hval : i.val ≠ j.val := fun h ↦ heq (Fin.ext h)
    have hnot0 : ¬(j.val = 0 ∧ i.val = 0) := by omega
    have hnotN : ¬(i.val = N - 1 ∧ j.val = N - 1) := by omega
    simp only [heq, ↓reduceIte, hnot0, hnotN] at hij ⊢; linarith

/-- Vector form of the adjoint SBP identity when $N \ge 2$:
$\bar{D}^T (P w) = w_{N - 1} e_{N - 1} - P (D w)$. -/
theorem transpose_satInitialMatrix_mulVec_diagonal {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D)
    (hN : 2 ≤ N) (w : Fin N → ℝ) :
    (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ w) =
      w ⟨N - 1, by omega⟩ • Pi.single ⟨N - 1, by omega⟩ 1 - Matrix.diagonal p *ᵥ (D *ᵥ w) := by
  rw [Matrix.mulVec_mulVec, transpose_satInitialMatrix_mul_diagonal hF hN, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec]
  congr 1; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul]
  let kN : Fin N := ⟨N - 1, by omega⟩
  by_cases hi : i = kN
  · subst hi
    rw [Finset.sum_eq_single kN]
    · simp [kN]
    · intro j _ hj; simp [kN, show j.val ≠ N - 1 from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ kN) h
  · have hiN : i.val ≠ N - 1 := fun h ↦ hi (Fin.ext h)
    simp [kN, hi, hiN]

/-- Universal energy-based kernel triviality of Nordström's SAT initial matrix: for any FSBP
operator on $N \ge 2$ nodes whose differentiation kernel contains only constants,
$\bar{D} v = 0 \iff v = 0$. -/
theorem mulVec_satInitialMatrix_eq_zero_iff {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (hN : 2 ≤ N)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ c, u = fun _ ↦ c) (v : Fin N → ℝ) :
    satInitialMatrix p D *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  let k0 : Fin N := ⟨0, by omega⟩
  let kN : Fin N := ⟨N - 1, by omega⟩
  have hibp := hF.discrete_ibp_endpoints (by omega) v v
  have hsymm : v ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v)) = v ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsymm] at hibp
  have henergy :
      v ⬝ᵥ (Matrix.diagonal p *ᵥ (satInitialMatrix p D *ᵥ v)) =
        v ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + v k0 * v k0 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsum : ∑ i : Fin N, v i * (p i * (satInitialMatrix p D *ᵥ v) i) =
        ∑ i : Fin N, (v i * (p i * (D *ᵥ v) i) + if i = k0 then v k0 * v k0 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [satInitialMatrix_mulVec_apply, mul_add, mul_add]
      congr 1
      by_cases hi : i = k0
      · subst hi; simp [k0, mul_inv_cancel_left₀ (hF.weight_pos k0).ne']
      · simp [hi, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k0]; simp
  rw [hv, Matrix.mulVec_zero, dotProduct_zero] at henergy
  change _ = v kN * v kN - v k0 * v k0 at hibp
  have hv0 : v k0 = 0 := mul_self_eq_zero.mp (by
    nlinarith [mul_self_nonneg (v kN), mul_self_nonneg (v k0)])
  have hDv : D *ᵥ v = 0 := by
    ext i
    have hi := congr_fun hv i
    rw [satInitialMatrix_mulVec_apply, Pi.zero_apply] at hi
    by_cases hi0 : i.val = 0
    · have hik0 : i = k0 := Fin.ext hi0
      subst hik0; simpa [k0, hv0] using hi
    · simpa [hi0] using hi
  obtain ⟨c, rfl⟩ := hker v hDv
  ext; exact hv0

/-- Universal bijectivity of matrix-vector multiplication by `satInitialMatrix p D` when $N \ge 2$
and $\ker D$ contains only constants. -/
theorem bijective_satInitialMatrix_mulVec {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (hN : 2 ≤ N)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ c, u = fun _ ↦ c) :
    Function.Bijective (satInitialMatrix p D).mulVec := by
  let L := Matrix.toLin' (satInitialMatrix p D)
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr
    fun v hv ↦ (mulVec_satInitialMatrix_eq_zero_iff hF hN hker v).mp hv
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Universal non-vanishing determinant (`IsUnit`) of `satInitialMatrix p D` when $N \ge 2$ and
$\ker D$ contains only constants. -/
theorem isUnit_det_satInitialMatrix {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (hF : IsFSBPOperator F x p D) (hN : 2 ≤ N)
    (hker : ∀ u, D *ᵥ u = 0 → ∃ c, u = fun _ ↦ c) :
    IsUnit (satInitialMatrix p D).det := by
  choose g hg using fun j : Fin N ↦ (bijective_satInitialMatrix_mulVec hF hN hker).2 (Pi.single j 1)
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j ↦ g j k
  have hmul : satInitialMatrix p D * B = 1 := by
    ext i j
    simpa only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congr_fun (hg j) i
  exact IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- First-row off-diagonal non-degeneracy: for any FSBP operator on a closed grid $x$ with
$\{1, \mathrm{id}\} \subseteq \mathcal{F}$, row $0$ of $D$ has a non-zero off-diagonal entry. -/
theorem exists_ne_zero_row_zero_of_isFSBPOperator {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {xL xR : ℝ} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFSBPOperator F x p D) (hG : IsClosedGrid xL xR x)
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ F) (hid : (fun t ↦ t) ∈ F) :
    ∃ j : Fin N, j ≠ ⟨0, hG.pos⟩ ∧ D ⟨0, hG.pos⟩ j ≠ 0 := by
  let k0 : Fin N := ⟨0, hG.pos⟩
  by_contra h
  push Not at h
  have h1_0 : ∑ j : Fin N, D k0 j * 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (hF.mulVec_one_eq_zero h1) k0
  have hid_0 : ∑ j : Fin N, D k0 j * x j = 1 := by
    have := congr_fun (hF.exact hid) k0
    rw [nodalDeriv_id] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have hdiff : ∑ j : Fin N, D k0 j * (x j - x k0) = 1 := by
    calc ∑ j : Fin N, D k0 j * (x j - x k0)
      _ = (∑ j : Fin N, D k0 j * x j) - x k0 * (∑ j : Fin N, D k0 j * 1) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := by rw [hid_0, h1_0, mul_zero, sub_zero]
  have hzero : ∑ j : Fin N, D k0 j * (x j - x k0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j = k0
    · subst hj; ring
    · rw [h j hj, zero_mul]
  linarith

/-- Linear independence of $e_0$ and $D^T e_0$ for any FSBP operator on a closed grid with
$\{1, \mathrm{id}\} \subseteq \mathcal{F}$. -/
theorem eq_zero_of_smul_single_zero_add_transpose_mulVec_single_zero {N : ℕ}
    {F : Submodule ℝ (ℝ → ℝ)} {xL xR : ℝ} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFSBPOperator F x p D) (hG : IsClosedGrid xL xR x)
    (h1 : (fun _ ↦ (1 : ℝ)) ∈ F) (hid : (fun t ↦ t) ∈ F) {a b : ℝ}
    (hlin : a • Pi.single ⟨0, hG.pos⟩ 1 + b • (Dᵀ *ᵥ Pi.single ⟨0, hG.pos⟩ 1) = 0) :
    a = 0 ∧ b = 0 := by
  let k0 : Fin N := ⟨0, hG.pos⟩
  obtain ⟨j, hj0, hDj⟩ := exists_ne_zero_row_zero_of_isFSBPOperator hF hG h1 hid
  have hj_eq := congr_fun hlin j
  have hcol : (Dᵀ *ᵥ Pi.single k0 1) j = D k0 j := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Pi.single_eq_of_ne hj0, mul_zero, zero_add] at hj_eq
  rw [hcol] at hj_eq
  have hb : b = 0 := (mul_eq_zero.mp hj_eq).resolve_right hDj
  subst hb
  exact ⟨by simpa [k0] using congr_fun hlin k0, rfl⟩

end SATInitial

/-! ### Shared Polynomial-Span and Stencil Helpers -/

section Helpers

private theorem mulVec_nodalEval_eq_nodalDeriv_of_mem_span {N : ℕ}
    {S : Set (ℝ → ℝ)} {x : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hS : ∀ g ∈ S, Differentiable ℝ g ∧ D *ᵥ nodalEval x g = nodalDeriv x g)
    {u : ℝ → ℝ} (hu : u ∈ Submodule.span ℝ S) :
    D *ᵥ nodalEval x u = nodalDeriv x u := by
  suffices Differentiable ℝ u ∧ D *ᵥ nodalEval x u = nodalDeriv x u from this.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · exact hS
  · refine ⟨differentiable_const (0 : ℝ), ?_⟩
    rw [nodalEval_zero, Matrix.mulVec_zero]
    ext i
    change (0 : ℝ) = deriv (fun _ : ℝ ↦ (0 : ℝ)) (x i)
    simp
  · intro v w _ _ hv hw
    refine ⟨hv.1.add hw.1, ?_⟩
    rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
    ext i; exact (deriv_add (hv.1 (x i)) (hw.1 (x i))).symm
  · intro c v _ hv
    refine ⟨hv.1.const_smul c, ?_⟩
    rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
    ext i; exact (deriv_const_mul c (hv.1 (x i))).symm

private theorem mulVec_apply_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (i : Fin N) (s : Finset (Fin N)) (hs : ∀ j : Fin N, j ∉ s → M i j = 0) :
    (M *ᵥ v) i = ∑ j ∈ s, M i j * v j := by
  simpa only [Matrix.mulVec, dotProduct] using
    (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by rw [hs j hj, zero_mul]).symm

private theorem deriv_pow_apply (n : ℕ) (t : ℝ) :
    deriv (fun s : ℝ ↦ s ^ n) t = (n : ℝ) * t ^ (n - 1) :=
  (hasDerivAt_pow n t).deriv

private theorem nat_cast_sub_of_le {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub h

end Helpers

/-! ### Classical Second-Order Diagonal-Norm Operator `SBP21` ($N \ge 2$) -/

section SBP21

/-- Composite trapezoidal quadrature weights $p^{(2, 1)}_i = \Delta x \cdot (1/2, 1, \dots, 1, 1/2)$
for the classical second-order SBP operator on $[a, b]$. -/
noncomputable def sbp21Weights (N : ℕ) (a b : ℝ) : Fin N → ℝ :=
  fun i ↦ uniformStep N a b * if i.val = 0 ∨ i.val = N - 1 then 2⁻¹ else 1

theorem sbp21Weights_def (N : ℕ) (a b : ℝ) :
    sbp21Weights N a b =
      fun i ↦ uniformStep N a b * if i.val = 0 ∨ i.val = N - 1 then 2⁻¹ else 1 := rfl

@[simp, grind =]
theorem sbp21Weights_apply (N : ℕ) (a b : ℝ) (i : Fin N) :
    sbp21Weights N a b i = uniformStep N a b * if i.val = 0 ∨ i.val = N - 1 then 2⁻¹ else 1 := rfl

/-- Stiffness matrix $Q^{(2, 1)}_N$ of the classical second-order SBP operator. -/
noncomputable def sbp21Stiffness (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i.val + 1 = j.val then (2⁻¹ : ℝ) else 0) -
      (if j.val + 1 = i.val then (2⁻¹ : ℝ) else 0) +
      if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0

theorem sbp21Stiffness_def (N : ℕ) :
    sbp21Stiffness N = Matrix.of fun i j ↦
      (if i.val + 1 = j.val then (2⁻¹ : ℝ) else 0) -
        (if j.val + 1 = i.val then (2⁻¹ : ℝ) else 0) +
        if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0 := rfl

@[simp, grind =]
theorem sbp21Stiffness_apply (N : ℕ) (i j : Fin N) :
    sbp21Stiffness N i j =
      (if i.val + 1 = j.val then (2⁻¹ : ℝ) else 0) -
        (if j.val + 1 = i.val then (2⁻¹ : ℝ) else 0) +
        if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0 := rfl

/-- Differentiation matrix $D^{(2, 1)}_{N, a, b} = P^{-1} Q^{(2, 1)}_N$ of the classical
second-order SBP operator on $[a, b]$. -/
noncomputable def sbp21Diff (N : ℕ) (a b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ (sbp21Weights N a b i)⁻¹) * sbp21Stiffness N

theorem sbp21Diff_def (N : ℕ) (a b : ℝ) :
    sbp21Diff N a b = Matrix.diagonal (fun i ↦ (sbp21Weights N a b i)⁻¹) * sbp21Stiffness N := rfl

@[simp, grind =]
theorem sbp21Diff_apply (N : ℕ) (a b : ℝ) (i j : Fin N) :
    sbp21Diff N a b i j = (sbp21Weights N a b i)⁻¹ * sbp21Stiffness N i j := by
  rw [sbp21Diff_def, Matrix.diagonal_mul]

/-- Positivity of `sbp21Weights` for $N \ge 2$ and $a < b$. -/
theorem sbp21Weights_pos {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) (i : Fin N) :
    0 < sbp21Weights N a b i :=
  mul_pos (uniformStep_pos hN hab) (by split_ifs <;> norm_num)

/-- Recovery of `sbp21Stiffness` as the `stiffnessMatrix` of `(sbp21Weights, sbp21Diff)`. -/
theorem stiffnessMatrix_sbp21 {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    stiffnessMatrix (sbp21Weights N a b) (sbp21Diff N a b) = sbp21Stiffness N := by
  ext i j
  rw [stiffnessMatrix_apply, sbp21Diff_apply,
    mul_inv_cancel_left₀ (sbp21Weights_pos hN hab i).ne']

/-- Summation-by-parts identity $Q^{(2, 1)}_N + (Q^{(2, 1)}_N)^T = E_N$ for $N \ge 2$. -/
theorem sbp21Stiffness_add_transpose {N : ℕ} (hN : 2 ≤ N) :
    sbp21Stiffness N + (sbp21Stiffness N)ᵀ = sbpBoundaryOp N := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, sbp21Stiffness_apply, sbp21Stiffness_apply,
    sbpBoundaryOp_apply_of_two_le hN]
  by_cases hij : i = j
  · subst hij; split_ifs <;> norm_num
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

private theorem sbp21Stiffness_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    (sbp21Stiffness N *ᵥ v) ⟨0, by omega⟩ = 2⁻¹ * (v ⟨1, by omega⟩ - v ⟨0, by omega⟩) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  rw [mulVec_apply_eq_sum (sbp21Stiffness N) v i0 {i0, i1}, Finset.sum_pair (by simp [i0, i1])]
  · simp only [sbp21Stiffness_apply, i0, i1, Fin.ext_iff]; norm_num; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, i0, i1] at hj
    rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff, i0]
    split_ifs <;> first | contradiction | omega | norm_num

private theorem sbp21Stiffness_mulVec_interior {N : ℕ} (v : Fin N → ℝ) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    (sbp21Stiffness N *ᵥ v) i = 2⁻¹ * (v ⟨i.val + 1, by omega⟩ - v ⟨i.val - 1, by omega⟩) := by
  let im : Fin N := ⟨i.val - 1, by omega⟩
  let ip : Fin N := ⟨i.val + 1, by omega⟩
  have hmp : im ≠ ip := by intro h; simp only [im, ip, Fin.ext_iff] at h; omega
  rw [mulVec_apply_eq_sum (sbp21Stiffness N) v i {im, ip}, Finset.sum_pair hmp]
  · have e1 : sbp21Stiffness N i im = -2⁻¹ := by
      rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff, im]; split_ifs <;> first | omega | norm_num
    have e2 : sbp21Stiffness N i ip = 2⁻¹ := by
      rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff, ip]; split_ifs <;> first | omega | norm_num
    rw [e1, e2]; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, im, ip] at hj
    rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

private theorem sbp21Stiffness_mulVec_last {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℝ) :
    (sbp21Stiffness N *ᵥ v) ⟨N - 1, by omega⟩ =
      2⁻¹ * (v ⟨N - 1, by omega⟩ - v ⟨N - 2, by omega⟩) := by
  let im : Fin N := ⟨N - 2, by omega⟩
  let iN : Fin N := ⟨N - 1, by omega⟩
  have hmN : im ≠ iN := by intro h; simp only [im, iN, Fin.ext_iff] at h; omega
  rw [mulVec_apply_eq_sum (sbp21Stiffness N) v iN {im, iN}, Finset.sum_pair hmN]
  · have e1 : sbp21Stiffness N iN im = -2⁻¹ := by
      rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff, im, iN]
      split_ifs <;> first | omega | norm_num
    have e2 : sbp21Stiffness N iN iN = 2⁻¹ := by
      rw [sbp21Stiffness_apply]; simp only [iN]
      split_ifs <;> first | omega | norm_num
    rw [e1, e2]; ring
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, im, iN] at hj
    rw [sbp21Stiffness_apply]; simp only [Fin.ext_iff, iN]
    split_ifs <;> first | omega | norm_num

private theorem sbp21Diff_mulVec_apply_of_stiffness {N : ℕ} {a b : ℝ} {v w : Fin N → ℝ}
    {i : Fin N} (hN : 2 ≤ N) (hab : a < b)
    (hQ : (sbp21Stiffness N *ᵥ v) i = sbp21Weights N a b i * w i) :
    (sbp21Diff N a b *ᵥ v) i = w i := by
  rw [sbp21Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hQ,
    inv_mul_cancel_left₀ (sbp21Weights_pos hN hab i).ne']

/-- For $N \ge 2$ and $a < b$, `(sbp21Weights N a b, sbp21Diff N a b)` is a diagonal-norm
$\mathcal{P}_1$-exact FSBP operator on `uniformGrid N a b`. -/
theorem isFSBPOperator_sbp21 {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) :
    IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      (uniformGrid N a b) (sbp21Weights N a b) (sbp21Diff N a b) := by
  rw [isFSBPOperator_iff]
  refine ⟨fun u hu ↦ mulVec_nodalEval_eq_nodalDeriv_of_mem_span ?_ hu,
    sbp21Weights_pos hN hab, by rw [stiffnessMatrix_sbp21 hN hab, sbp21Stiffness_add_transpose hN]⟩
  intro g hg
  have h0_pos : 0 < N := by omega
  have hN1_lt : N - 1 < N := by omega
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · refine ⟨differentiable_const (1 : ℝ), ?_⟩
    ext i; refine sbp21Diff_mulVec_apply_of_stiffness hN hab ?_
    rw [nodalDeriv_const, Pi.zero_apply, mul_zero]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, h0_pos⟩ from Fin.ext hi0, sbp21Stiffness_mulVec_zero hN]; simp
    · by_cases hiN : i.val = N - 1
      · rw [show i = ⟨N - 1, hN1_lt⟩ from Fin.ext hiN, sbp21Stiffness_mulVec_last hN]; simp
      · rw [sbp21Stiffness_mulVec_interior _ (by omega) (by omega)]; simp
  · rcases Set.mem_singleton_iff.mp hg' with rfl
    refine ⟨differentiable_id, ?_⟩
    ext i; refine sbp21Diff_mulVec_apply_of_stiffness hN hab ?_
    rw [nodalDeriv_id, mul_one]
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, h0_pos⟩ from Fin.ext hi0, sbp21Stiffness_mulVec_zero hN,
        sbp21Weights_apply]; simp; ring
    · by_cases hiN : i.val = N - 1
      · rw [show i = ⟨N - 1, hN1_lt⟩ from Fin.ext hiN]
        have hsub : ((N - 2 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - 1 := by
          rw [show N - 2 = (N - 1) - 1 by omega, nat_cast_sub_of_le (by omega)]; simp
        rw [sbp21Stiffness_mulVec_last hN, sbp21Weights_apply]; simp [hsub]; ring
      · rw [sbp21Stiffness_mulVec_interior _ (by omega) (by omega), sbp21Weights_apply]
        simp [hi0, hiN, nat_cast_sub_of_le (show 1 ≤ i.val by omega)]; ring

/-- Interior quadratic exactness of `sbp21Diff`: at $0 < i < N - 1$, `sbp21Diff` differentiates
$t \mapsto t^2$ to $2 x_i$. -/
theorem sbp21Diff_mulVec_sq_interior {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    (sbp21Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 2)) i =
      2 * uniformGrid N a b i := by
  refine sbp21Diff_mulVec_apply_of_stiffness (w := fun k ↦ 2 * uniformGrid N a b k) hN hab ?_
  rw [sbp21Stiffness_mulVec_interior _ hi0 hiN, sbp21Weights_apply]
  simp [hi0.ne', hiN.ne, nat_cast_sub_of_le (show 1 ≤ i.val by omega)]; ring

/-- Exact one-dimensional constant kernel of `sbp21Diff` for $N \ge 2$ and $a < b$. -/
theorem sbp21Diff_mulVec_eq_zero_iff {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (hab : a < b)
    (u : Fin N → ℝ) : sbp21Diff N a b *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  constructor
  · intro hu
    have hQu : sbp21Stiffness N *ᵥ u = 0 := by
      ext i
      have hi := congr_fun hu i
      rw [sbp21Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (sbp21Weights_pos hN hab i).ne')
    refine ⟨u ⟨0, by omega⟩, ?_⟩
    have hall : ∀ k : ℕ, ∀ hk : k < N, u ⟨k, hk⟩ = u ⟨0, by omega⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rcases k with _ | _ | m
        · rfl
        · have h0 := congr_fun hQu ⟨0, by omega⟩
          rw [sbp21Stiffness_mulVec_zero hN, Pi.zero_apply] at h0; linarith
        · have hm := congr_fun hQu ⟨m + 1, by omega⟩
          rw [sbp21Stiffness_mulVec_interior u (by dsimp; omega) (by dsimp; omega),
            Pi.zero_apply, show (⟨(⟨m + 1, _⟩ : Fin N).val - 1, _⟩ : Fin N) = ⟨m, by omega⟩ from
              Fin.ext (Nat.add_sub_cancel m 1)] at hm
          have heq : u ⟨m + 1 + 1, hk⟩ = u ⟨m, by omega⟩ := by linarith
          rw [heq, ih m (by omega) (by omega)]
    ext i; exact hall i.val i.isLt
  · rintro ⟨c, rfl⟩
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
        Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t} :=
      Submodule.subset_span (Set.mem_insert _ _)
    rw [show (fun _ : Fin N ↦ c) = c • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
      Matrix.mulVec_smul, (isFSBPOperator_sbp21 hN hab).mulVec_one_eq_zero h1, smul_zero]

end SBP21

/-! ### Strand's Fourth-Order Diagonal-Norm Operator `SBP42` ($N \ge 8$) -/

section SBP42

/-- Strand's dimensionless quadrature weight $w^{(4, 2)}_{N, i}$ for the fourth-order diagonal-norm
SBP operator: boundary weights $17/48$, $59/48$, $43/48$, $49/48$ and interior weight $1$. -/
noncomputable def sbp42UnitWeight (N : ℕ) (i : Fin N) : ℝ :=
  if i.val = 0 ∨ i.val = N - 1 then 17 / 48
  else if i.val = 1 ∨ i.val = N - 2 then 59 / 48
  else if i.val = 2 ∨ i.val = N - 3 then 43 / 48
  else if i.val = 3 ∨ i.val = N - 4 then 49 / 48
  else 1

theorem sbp42UnitWeight_def (N : ℕ) (i : Fin N) :
    sbp42UnitWeight N i =
      if i.val = 0 ∨ i.val = N - 1 then 17 / 48
      else if i.val = 1 ∨ i.val = N - 2 then 59 / 48
      else if i.val = 2 ∨ i.val = N - 3 then 43 / 48
      else if i.val = 3 ∨ i.val = N - 4 then 49 / 48
      else 1 := rfl

/-- Scaled quadrature weights $p^{(4, 2)}_i = \Delta x\,w^{(4, 2)}_{N, i}$ for Strand's fourth-order
diagonal-norm SBP operator on $[a, b]$. -/
noncomputable def sbp42Weights (N : ℕ) (a b : ℝ) : Fin N → ℝ :=
  fun i ↦ uniformStep N a b * sbp42UnitWeight N i

theorem sbp42Weights_def (N : ℕ) (a b : ℝ) :
    sbp42Weights N a b = fun i ↦ uniformStep N a b * sbp42UnitWeight N i := rfl

@[simp, grind =]
theorem sbp42Weights_apply (N : ℕ) (a b : ℝ) (i : Fin N) :
    sbp42Weights N a b i = uniformStep N a b * sbp42UnitWeight N i := rfl

/-- Strictly upper-triangular stencil entries $U^{(4, 2)}_{N, i, j}$ of Strand's fourth-order
stiffness matrix. -/
noncomputable def sbp42Upper (N : ℕ) (i j : Fin N) : ℝ :=
  if i.val + 1 = j.val then
    (if i.val ≤ 2 ∨ N - 4 ≤ i.val then 59 / 96 else 2 / 3)
  else if i.val + 2 = j.val then
    (if i.val = 1 ∨ i.val = N - 4 then 0 else -(1 / 12))
  else if i.val + 3 = j.val then
    (if i.val = 0 ∨ i.val = N - 4 then -(1 / 32) else 0)
  else 0

theorem sbp42Upper_def (N : ℕ) (i j : Fin N) :
    sbp42Upper N i j =
      if i.val + 1 = j.val then
        (if i.val ≤ 2 ∨ N - 4 ≤ i.val then 59 / 96 else 2 / 3)
      else if i.val + 2 = j.val then
        (if i.val = 1 ∨ i.val = N - 4 then 0 else -(1 / 12))
      else if i.val + 3 = j.val then
        (if i.val = 0 ∨ i.val = N - 4 then -(1 / 32) else 0)
      else 0 := rfl

/-- Strand's fourth-order SBP stiffness matrix $Q^{(4, 2)}_N$. -/
noncomputable def sbp42Stiffness (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    sbp42Upper N i j - sbp42Upper N j i +
      if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0

theorem sbp42Stiffness_def (N : ℕ) :
    sbp42Stiffness N = Matrix.of fun i j ↦
      sbp42Upper N i j - sbp42Upper N j i +
        if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0 := rfl

@[simp, grind =]
theorem sbp42Stiffness_apply (N : ℕ) (i j : Fin N) :
    sbp42Stiffness N i j =
      sbp42Upper N i j - sbp42Upper N j i +
        if i = j then (if i.val = 0 then -2⁻¹ else if i.val = N - 1 then 2⁻¹ else 0) else 0 := rfl

/-- Strand's fourth-order diagonal-norm differentiation matrix
$D^{(4, 2)}_{N, a, b} = P^{-1} Q^{(4, 2)}_N$ on $[a, b]$. -/
noncomputable def sbp42Diff (N : ℕ) (a b : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ (sbp42Weights N a b i)⁻¹) * sbp42Stiffness N

theorem sbp42Diff_def (N : ℕ) (a b : ℝ) :
    sbp42Diff N a b = Matrix.diagonal (fun i ↦ (sbp42Weights N a b i)⁻¹) * sbp42Stiffness N := rfl

@[simp, grind =]
theorem sbp42Diff_apply (N : ℕ) (a b : ℝ) (i j : Fin N) :
    sbp42Diff N a b i j = (sbp42Weights N a b i)⁻¹ * sbp42Stiffness N i j := by
  rw [sbp42Diff_def, Matrix.diagonal_mul]

/-- Every dimensionless weight `sbp42UnitWeight N i` is strictly positive. -/
theorem sbp42UnitWeight_pos (N : ℕ) (i : Fin N) : 0 < sbp42UnitWeight N i := by
  rw [sbp42UnitWeight_def]; split_ifs <;> norm_num

/-- Positivity of `sbp42Weights` for $N \ge 8$ and $a < b$. -/
theorem sbp42Weights_pos {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b) (i : Fin N) :
    0 < sbp42Weights N a b i :=
  mul_pos (uniformStep_pos (by omega) hab) (sbp42UnitWeight_pos N i)

/-- Recovery of `sbp42Stiffness` as the `stiffnessMatrix` of `(sbp42Weights, sbp42Diff)`. -/
theorem stiffnessMatrix_sbp42 {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b) :
    stiffnessMatrix (sbp42Weights N a b) (sbp42Diff N a b) = sbp42Stiffness N := by
  ext i j
  rw [stiffnessMatrix_apply, sbp42Diff_apply,
    mul_inv_cancel_left₀ (sbp42Weights_pos hN hab i).ne']

/-- Summation-by-parts identity $Q^{(4, 2)}_N + (Q^{(4, 2)}_N)^T = E_N$ for $N \ge 8$. -/
theorem sbp42Stiffness_add_transpose {N : ℕ} (hN : 8 ≤ N) :
    sbp42Stiffness N + (sbp42Stiffness N)ᵀ = sbpBoundaryOp N := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, sbp42Stiffness_apply, sbp42Stiffness_apply,
    sbpBoundaryOp_apply_of_two_le (by omega)]
  by_cases hij : i = j
  · subst hij; split_ifs <;> norm_num
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

private theorem sbp42Weights_rev {N : ℕ} (hN : 8 ≤ N) (a b : ℝ) (i : Fin N) :
    sbp42Weights N a b i.rev = sbp42Weights N a b i := by
  have := i.isLt
  rw [sbp42Weights_apply, sbp42Weights_apply, sbp42UnitWeight_def, sbp42UnitWeight_def]
  congr 1; simp only [Fin.val_rev]; split_ifs <;> first | rfl | omega

private theorem sbp42Upper_rev {N : ℕ} (hN : 8 ≤ N) (i j : Fin N) :
    sbp42Upper N i.rev j.rev = sbp42Upper N j i := by
  have := i.isLt; have := j.isLt
  rw [sbp42Upper_def, sbp42Upper_def]; simp only [Fin.val_rev]
  split_ifs <;> first | rfl | omega

private theorem sbp42Stiffness_rev {N : ℕ} (hN : 8 ≤ N) (i j : Fin N) :
    sbp42Stiffness N i.rev j.rev = -sbp42Stiffness N i j := by
  have := i.isLt
  rw [sbp42Stiffness_apply, sbp42Stiffness_apply, sbp42Upper_rev hN, sbp42Upper_rev hN]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, Fin.val_rev]; split_ifs <;> first | omega | linarith
  · simp [hij, show i.rev ≠ j.rev from fun h ↦ hij (Fin.rev_inj.mp h)]

private theorem sbp42Stiffness_mulVec_rev {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    (sbp42Stiffness N *ᵥ v) i.rev = -(sbp42Stiffness N *ᵥ fun j ↦ v j.rev) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp Fin.revPerm (fun j ↦ sbp42Stiffness N i.rev j * v j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change sbp42Stiffness N i.rev j.rev * v j.rev = -(sbp42Stiffness N i j * v j.rev)
  rw [sbp42Stiffness_rev hN]; ring

private theorem sbp42Diff_mulVec_rev {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (v : Fin N → ℝ) (i : Fin N) :
    (sbp42Diff N a b *ᵥ v) i.rev = -(sbp42Diff N a b *ᵥ fun j ↦ v j.rev) i := by
  rw [sbp42Diff_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, sbp42Weights_rev hN, sbp42Stiffness_mulVec_rev hN]; ring

private def emb6 {N : ℕ} (hN : 8 ≤ N) : Fin 6 ↪ Fin N :=
  ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩

private theorem sbp42Stiffness_mulVec_left_boundary {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ)
    {i : Fin N} (hi : i.val ≤ 3) :
    (sbp42Stiffness N *ᵥ v) i =
      ∑ r : Fin 6, sbp42Stiffness N i ⟨r.val, by omega⟩ * v ⟨r.val, by omega⟩ := by
  rw [mulVec_apply_eq_sum (sbp42Stiffness N) v i (Finset.univ.map (emb6 hN)), Finset.sum_map]
  · rfl
  · intro j hj
    have hj6 : 6 ≤ j.val := by
      by_contra hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hUij : sbp42Upper N i j = 0 := by
      rw [sbp42Upper_def]; split_ifs <;> first | omega | rfl
    have hUji : sbp42Upper N j i = 0 := by
      rw [sbp42Upper_def]; split_ifs <;> first | omega | rfl
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [sbp42Stiffness_apply, hUij, hUji, hne]

private theorem sbp42Stiffness_mulVec_row0 {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ) :
    (sbp42Stiffness N *ᵥ v) ⟨0, by omega⟩ =
      -(2⁻¹ : ℝ) * v ⟨0, by omega⟩ + (59 / 96 : ℝ) * v ⟨1, by omega⟩ -
        (1 / 12 : ℝ) * v ⟨2, by omega⟩ - (1 / 32 : ℝ) * v ⟨3, by omega⟩ := by
  rw [sbp42Stiffness_mulVec_left_boundary hN v (by simp), Fin.sum_univ_six]
  simp only [sbp42Stiffness_apply, sbp42Upper_def, Fin.ext_iff, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hN4 : 0 ≠ N - 4 := by omega
  simp only [hN4]; norm_num; ring

private theorem sbp42Stiffness_mulVec_row1 {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ) :
    (sbp42Stiffness N *ᵥ v) ⟨1, by omega⟩ =
      -(59 / 96 : ℝ) * v ⟨0, by omega⟩ + (59 / 96 : ℝ) * v ⟨2, by omega⟩ := by
  rw [sbp42Stiffness_mulVec_left_boundary hN v (by simp), Fin.sum_univ_six]
  simp only [sbp42Stiffness_apply, sbp42Upper_def, Fin.ext_iff, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hN1 : 1 ≠ N - 1 := by omega
  have hN4_1 : 1 ≠ N - 4 := by omega
  have hN4_le0 : ¬(N - 4 ≤ 0) := by omega
  simp only [hN1, hN4_1, hN4_le0]; norm_num

private theorem sbp42Stiffness_mulVec_row2 {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ) :
    (sbp42Stiffness N *ᵥ v) ⟨2, by omega⟩ =
      (1 / 12 : ℝ) * v ⟨0, by omega⟩ - (59 / 96 : ℝ) * v ⟨1, by omega⟩ +
        (59 / 96 : ℝ) * v ⟨3, by omega⟩ - (1 / 12 : ℝ) * v ⟨4, by omega⟩ := by
  rw [sbp42Stiffness_mulVec_left_boundary hN v (by simp), Fin.sum_univ_six]
  simp only [sbp42Stiffness_apply, sbp42Upper_def, Fin.ext_iff, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hN1 : 2 ≠ N - 1 := by omega
  have hN4_0 : 0 ≠ N - 4 := by omega
  have hN4_2 : 2 ≠ N - 4 := by omega
  have hN4_le1 : ¬(N - 4 ≤ 1) := by omega
  simp only [hN1, hN4_0, hN4_2, hN4_le1]; norm_num; ring

private theorem sbp42Stiffness_mulVec_row3 {N : ℕ} (hN : 8 ≤ N) (v : Fin N → ℝ) :
    (sbp42Stiffness N *ᵥ v) ⟨3, by omega⟩ =
      (1 / 32 : ℝ) * v ⟨0, by omega⟩ - (59 / 96 : ℝ) * v ⟨2, by omega⟩ +
        (2 / 3 : ℝ) * v ⟨4, by omega⟩ - (1 / 12 : ℝ) * v ⟨5, by omega⟩ := by
  rw [sbp42Stiffness_mulVec_left_boundary hN v (by simp), Fin.sum_univ_six]
  simp only [sbp42Stiffness_apply, sbp42Upper_def, Fin.ext_iff, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ]
  have hN1 : 3 ≠ N - 1 := by omega
  have hN4_0 : 0 ≠ N - 4 := by omega
  have hN4_le2 : ¬(N - 4 ≤ 2) := by omega
  have hN4_le : ¬(N - 4 ≤ 3) := by omega
  have hN4_3 : 3 ≠ N - 4 := by omega
  simp only [hN1, hN4_0, hN4_le2, hN4_le, hN4_3]; norm_num; ring

private def embInt {N : ℕ} {i : Fin N} (hi1 : 4 ≤ i.val) (hi2 : i.val + 5 ≤ N) : Fin 5 ↪ Fin N :=
  ⟨fun r ↦ ⟨i.val - 2 +
      r.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩

private theorem sbp42Stiffness_mulVec_interior {N : ℕ} (v : Fin N → ℝ) {i : Fin N}
    (hi1 : 4 ≤ i.val) (hi2 : i.val + 5 ≤ N) :
    (sbp42Stiffness N *ᵥ v) i =
      (1 / 12 : ℝ) * v ⟨i.val - 2, by omega⟩ - (2 / 3 : ℝ) * v ⟨i.val - 1, by omega⟩ +
        (2 / 3 : ℝ) * v ⟨i.val + 1, by omega⟩ - (1 / 12 : ℝ) * v ⟨i.val + 2, by omega⟩ := by
  rw [mulVec_apply_eq_sum (sbp42Stiffness N) v i (Finset.univ.map (embInt hi1 hi2)),
    Finset.sum_map, Fin.sum_univ_five]
  · dsimp only [embInt]
    have idx0 : (⟨i.val - 2 + 0, by omega⟩ : Fin N) = ⟨i.val - 2, by omega⟩ := rfl
    have idx1 : (⟨i.val - 2 + 1, by omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ := by ext; dsimp; omega
    have idx2 : (⟨i.val - 2 + 2, by omega⟩ : Fin N) = i := by ext; dsimp; omega
    have idx3 : (⟨i.val - 2 + 3, by omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ := by ext; dsimp; omega
    have idx4 : (⟨i.val - 2 + 4, by omega⟩ : Fin N) = ⟨i.val + 2, by omega⟩ := by ext; dsimp; omega
    change sbp42Stiffness N i ⟨i.val - 2 + 0, _⟩ * v ⟨i.val - 2 + 0, _⟩ +
        sbp42Stiffness N i ⟨i.val - 2 + 1, _⟩ * v ⟨i.val - 2 + 1, _⟩ +
        sbp42Stiffness N i ⟨i.val - 2 + 2, _⟩ * v ⟨i.val - 2 + 2, _⟩ +
        sbp42Stiffness N i ⟨i.val - 2 + 3, _⟩ * v ⟨i.val - 2 + 3, _⟩ +
        sbp42Stiffness N i ⟨i.val - 2 + 4, _⟩ * v ⟨i.val - 2 + 4, _⟩ = _
    rw [idx0, idx1, idx2, idx3, idx4]
    have e0 : sbp42Stiffness N i ⟨i.val - 2, by omega⟩ = 1 / 12 := by
      have u1 : sbp42Upper N i ⟨i.val - 2, by omega⟩ = 0 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have u2 : sbp42Upper N ⟨i.val - 2, by omega⟩ i = -(1 / 12) := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have hne : i ≠ ⟨i.val - 2, by omega⟩ :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp only [sbp42Stiffness_apply, u1, u2, hne, ↓reduceIte]; norm_num
    have e1 : sbp42Stiffness N i ⟨i.val - 1, by omega⟩ = -(2 / 3) := by
      have u1 : sbp42Upper N i ⟨i.val - 1, by omega⟩ = 0 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have u2 : sbp42Upper N ⟨i.val - 1, by omega⟩ i = 2 / 3 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have hne : i ≠ ⟨i.val - 1, by omega⟩ :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp only [sbp42Stiffness_apply, u1, u2, hne, ↓reduceIte]; norm_num
    have e2 : sbp42Stiffness N i i = 0 := by
      rw [sbp42Stiffness_apply]
      have h0 : i.val ≠ 0 := by omega
      have hN1 : i.val ≠ N - 1 := by omega
      simp [h0, hN1]
    have e3 : sbp42Stiffness N i ⟨i.val + 1, by omega⟩ = 2 / 3 := by
      have u1 : sbp42Upper N i ⟨i.val + 1, by omega⟩ = 2 / 3 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have u2 : sbp42Upper N ⟨i.val + 1, by omega⟩ i = 0 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have hne : i ≠ ⟨i.val + 1, by omega⟩ :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp only [sbp42Stiffness_apply, u1, u2, hne, ↓reduceIte]; norm_num
    have e4 : sbp42Stiffness N i ⟨i.val + 2, by omega⟩ = -(1 / 12) := by
      have u1 : sbp42Upper N i ⟨i.val + 2, by omega⟩ = -(1 / 12) := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have u2 : sbp42Upper N ⟨i.val + 2, by omega⟩ i = 0 := by
        rw [sbp42Upper_def]; dsimp; split_ifs <;> first | omega | rfl
      have hne : i ≠ ⟨i.val + 2, by omega⟩ :=
        fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp only [sbp42Stiffness_apply, u1, u2, hne, ↓reduceIte]; norm_num
    rw [e0, e1, e2, e3, e4]; ring
  · intro j hj
    have hout : j.val + 3 ≤ i.val ∨ i.val + 3 ≤ j.val := by
      by_contra hmid; push Not at hmid
      refine hj (Finset.mem_map.mpr ⟨⟨j.val - (i.val - 2), by omega⟩, Finset.mem_univ _, ?_⟩)
      ext; change i.val - 2 + (j.val - (i.val - 2)) = j.val; omega
    have u1 : sbp42Upper N i j = 0 := by
      rw [sbp42Upper_def]; split_ifs <;> first | omega | rfl
    have u2 : sbp42Upper N j i = 0 := by
      rw [sbp42Upper_def]; split_ifs <;> first | omega | rfl
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [sbp42Stiffness_apply, u1, u2, hne]

private theorem uniformGrid_rev {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) (j : Fin N) :
    uniformGrid N a b j.rev = a + b - uniformGrid N a b j := by
  have := j.isLt
  have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((N - (j.val + 1) : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) - (j.val : ℝ) := by
    rw [show N - (j.val + 1) = (N - 1) - j.val by omega, nat_cast_sub_of_le (by omega)]
  rw [uniformGrid_apply, uniformGrid_apply, Fin.val_rev, hsub, sub_mul, uniformStep_def,
    mul_div_cancel₀ _ hne]; ring

private theorem sbp42Diff_mulVec_pow_interior {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b)
    {m : ℕ} (hm : m ≤ 4) {i : Fin N} (hi1 : 4 ≤ i.val) (hi2 : i.val + 5 ≤ N) :
    (sbp42Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ m)) i =
      nodalDeriv (uniformGrid N a b) (fun t ↦ t ^ m) i := by
  have hunit : sbp42UnitWeight N i = 1 := by
    rw [sbp42UnitWeight_def]; split_ifs <;> first | rfl | omega
  have hQ : (sbp42Stiffness N *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ m)) i =
      sbp42Weights N a b i * ((m : ℝ) * (uniformGrid N a b i) ^ (m - 1)) := by
    rw [sbp42Stiffness_mulVec_interior _ hi1 hi2, sbp42Weights_apply, hunit, mul_one]
    simp only [nodalEval_apply, uniformGrid_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      nat_cast_sub_of_le (show 1 ≤ i.val by omega), nat_cast_sub_of_le (show 2 ≤ i.val by omega)]
    interval_cases m <;> norm_num <;> ring
  rw [sbp42Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hQ,
    inv_mul_cancel_left₀ (sbp42Weights_pos hN hab i).ne', nodalDeriv_apply, deriv_pow_apply]

private theorem sbp42_exact_left_and_interior {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b)
    {m : ℕ} (hm : m ≤ 2) {i : Fin N} (hi : i.val + 5 ≤ N ∨ i.val ≤ 3) :
    (sbp42Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ m)) i =
      nodalDeriv (uniformGrid N a b) (fun t ↦ t ^ m) i := by
  by_cases hi3 : i.val ≤ 3
  · suffices (sbp42Stiffness N *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ m)) i =
        sbp42Weights N a b i * ((m : ℝ) * (uniformGrid N a b i) ^ (m - 1)) by
      rw [sbp42Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, this,
        inv_mul_cancel_left₀ (sbp42Weights_pos hN hab i).ne', nodalDeriv_apply, deriv_pow_apply]
    interval_cases i_val : i.val
    · rw [show i = ⟨0, by omega⟩ from Fin.ext i_val, sbp42Stiffness_mulVec_row0 hN,
        sbp42Weights_apply, sbp42UnitWeight_def]
      simp only [nodalEval_apply, uniformGrid_apply, true_or, ↓reduceIte]
      interval_cases m <;> norm_num <;> ring
    · have h0 : ¬(1 = 0 ∨ 1 = N - 1) := by omega
      rw [show i = ⟨1, by omega⟩ from Fin.ext i_val, sbp42Stiffness_mulVec_row1 hN,
        sbp42Weights_apply, sbp42UnitWeight_def]
      simp only [nodalEval_apply, uniformGrid_apply, h0, true_or, ↓reduceIte]
      interval_cases m <;> norm_num <;> ring
    · have h0 : ¬(2 = 0 ∨ 2 = N - 1) := by omega
      have h1 : ¬(2 = 1 ∨ 2 = N - 2) := by omega
      rw [show i = ⟨2, by omega⟩ from Fin.ext i_val, sbp42Stiffness_mulVec_row2 hN,
        sbp42Weights_apply, sbp42UnitWeight_def]
      simp only [nodalEval_apply, uniformGrid_apply, h0, h1, true_or, ↓reduceIte]
      interval_cases m <;> norm_num <;> ring
    · have h0 : ¬(3 = 0 ∨ 3 = N - 1) := by omega
      have h1 : ¬(3 = 1 ∨ 3 = N - 2) := by omega
      have h2 : ¬(3 = 2 ∨ 3 = N - 3) := by omega
      rw [show i = ⟨3, by omega⟩ from Fin.ext i_val, sbp42Stiffness_mulVec_row3 hN,
        sbp42Weights_apply, sbp42UnitWeight_def]
      simp only [nodalEval_apply, uniformGrid_apply, h0, h1, h2, true_or, ↓reduceIte]
      interval_cases m <;> norm_num <;> ring
  · exact sbp42Diff_mulVec_pow_interior hN hab (by omega) (by omega) (hi.resolve_right hi3)

/-- For $N \ge 8$ and $a < b$, `(sbp42Weights N a b, sbp42Diff N a b)` is a diagonal-norm
$\mathcal{P}_2$-exact FSBP operator on `uniformGrid N a b` for
$\mathcal{P}_2 = \mathrm{span}_{\mathbb{R}}\{1, t, t^2\}$. -/
theorem isFSBPOperator_sbp42 {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b) :
    IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t, fun t : ℝ ↦ t ^ 2})
      (uniformGrid N a b) (sbp42Weights N a b) (sbp42Diff N a b) := by
  have h2N : 2 ≤ N := by omega
  have hpow : ∀ m : ℕ, m ≤ 2 →
      sbp42Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ m) =
        nodalDeriv (uniformGrid N a b) (fun t ↦ t ^ m) := by
    intro m hm; ext i
    by_cases hi : i.val + 5 ≤ N
    · exact sbp42_exact_left_and_interior hN hab hm (Or.inl hi)
    · have hirev : i.rev.val ≤ 3 := by simp only [Fin.val_rev]; omega
      have h0 := sbp42_exact_left_and_interior hN hab (m := 0) (by omega) (Or.inr hirev)
      have h1 := sbp42_exact_left_and_interior hN hab (m := 1) (by omega) (Or.inr hirev)
      have h2 := sbp42_exact_left_and_interior hN hab (m := 2) (by omega) (Or.inr hirev)
      rw [← Fin.rev_rev i, sbp42Diff_mulVec_rev hN, Fin.rev_rev]
      simp only [nodalDeriv_apply, deriv_pow_apply] at h0 h1 h2 ⊢
      interval_cases m
      · rw [show (fun j : Fin N ↦ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 0) j.rev) =
            nodalEval (uniformGrid N a b) (fun t ↦ t ^ 0) by ext; simp, h0]; simp
      · have hrefl : (fun j : Fin N ↦ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 1) j.rev) =
            (a + b) • nodalEval (uniformGrid N a b) (fun t ↦ t ^ 0) -
              nodalEval (uniformGrid N a b) (fun t ↦ t ^ 1) := by
          ext j
          simp only [nodalEval_apply, pow_one, pow_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [uniformGrid_rev h2N a b j]; ring
        rw [hrefl, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          h0, h1]; norm_num
      · have hrefl : (fun j : Fin N ↦ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 2) j.rev) =
            (a + b) ^ 2 • nodalEval (uniformGrid N a b) (fun t ↦ t ^ 0) -
              (2 * (a + b)) • nodalEval (uniformGrid N a b) (fun t ↦ t ^ 1) +
              nodalEval (uniformGrid N a b) (fun t ↦ t ^ 2) := by
          ext j
          simp only [nodalEval_apply, pow_zero, pow_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [uniformGrid_rev h2N a b j]; ring
        rw [hrefl, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          h0, h1, h2, uniformGrid_rev h2N a b i]
        norm_num; ring
  rw [isFSBPOperator_iff]
  refine ⟨fun u hu ↦ mulVec_nodalEval_eq_nodalDeriv_of_mem_span ?_ hu,
    sbp42Weights_pos hN hab, by rw [stiffnessMatrix_sbp42 hN hab, sbp42Stiffness_add_transpose hN]⟩
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg1
  · exact ⟨differentiable_const 1, by simpa using hpow 0 (by omega)⟩
  · rcases Set.mem_insert_iff.mp hg1 with rfl | hg2
    · exact ⟨differentiable_id, by simpa using hpow 1 (by omega)⟩
    · rcases Set.mem_singleton_iff.mp hg2 with rfl
      exact ⟨differentiable_id.pow 2, hpow 2 (by omega)⟩

/-- Interior fourth-order cubic exactness of `sbp42Diff`: at $4 \le i \le N - 5$, `sbp42Diff`
differentiates $t \mapsto t^3$ to $3 x_i^2$. -/
theorem sbp42Diff_mulVec_cube_interior {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b) {i : Fin N}
    (hi1 : 4 ≤ i.val) (hi2 : i.val + 5 ≤ N) :
    (sbp42Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 3)) i =
      3 * uniformGrid N a b i ^ 2 := by
  simpa [nodalDeriv_apply, deriv_pow_apply] using
    sbp42Diff_mulVec_pow_interior hN hab (m := 3) (by omega) hi1 hi2

/-- Interior fourth-order quartic exactness of `sbp42Diff`: at $4 \le i \le N - 5$, `sbp42Diff`
differentiates $t \mapsto t^4$ to $4 x_i^3$. -/
theorem sbp42Diff_mulVec_pow_four_interior {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b)
    {i : Fin N} (hi1 : 4 ≤ i.val) (hi2 : i.val + 5 ≤ N) :
    (sbp42Diff N a b *ᵥ nodalEval (uniformGrid N a b) (fun t ↦ t ^ 4)) i =
      4 * uniformGrid N a b i ^ 3 := by
  simpa [nodalDeriv_apply, deriv_pow_apply] using
    sbp42Diff_mulVec_pow_interior hN hab (m := 4) (by omega) hi1 hi2

private theorem sbp42Stiffness_eq_zero_of_mulVec_eq_zero {N : ℕ} (hN : 8 ≤ N) {v : Fin N → ℝ}
    (hQv : sbp42Stiffness N *ᵥ v = 0) (hv0 : v ⟨0, by omega⟩ = 0) : v = 0 := by
  have hr_idx (k : ℕ) (hk : k < N) : (⟨k, hk⟩ : Fin N).rev = ⟨N - 1 - k, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hvN1 : v ⟨N - 1, by omega⟩ = 0 := by
    have hsbp := congr_arg (fun M ↦ v ⬝ᵥ (M *ᵥ v)) (sbp42Stiffness_add_transpose hN)
    rw [Matrix.add_mulVec, dotProduct_add, hQv, dotProduct_zero, zero_add,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hQv, zero_dotProduct,
      sbpBoundaryOp_dotProduct_mulVec, boundary_bilinear_eq (by omega), hv0] at hsbp
    exact mul_self_eq_zero.mp (by linarith)
  have hv2 : v ⟨2, by omega⟩ = 0 := by
    have h1 := congr_fun hQv ⟨1, by omega⟩
    rw [sbp42Stiffness_mulVec_row1 hN, hv0, Pi.zero_apply] at h1; linarith
  have hvN3 : v ⟨N - 3, by omega⟩ = 0 := by
    have hN2 := congr_fun hQv (⟨1, by omega⟩ : Fin N).rev
    rw [sbp42Stiffness_mulVec_rev hN, sbp42Stiffness_mulVec_row1 hN, Pi.zero_apply,
      hr_idx 0 (by omega), hr_idx 2 (by omega)] at hN2
    simp only [Nat.sub_zero, show N - 1 - 2 = N - 3 by omega, hvN1] at hN2; linarith
  have hv1 : v ⟨1, by omega⟩ = 0 := by
    by_contra hv1_ne
    let s : Fin N → ℝ := (v ⟨1, by omega⟩)⁻¹ • v
    have hQs : sbp42Stiffness N *ᵥ s = 0 := by rw [Matrix.mulVec_smul, hQv, smul_zero]
    have hs0 : s ⟨0, by omega⟩ = 0 := by simp [s, hv0]
    have hs1 : s ⟨1, by omega⟩ = 1 := inv_mul_cancel₀ hv1_ne
    have hs2 : s ⟨2, by omega⟩ = 0 := by simp [s, hv2]
    have hsN3 : s ⟨N - 3, by omega⟩ = 0 := by simp [s, hvN3]
    have hs3 : s ⟨3, by omega⟩ = 59 / 3 := by
      have hr := congr_fun hQs ⟨0, by omega⟩
      rw [sbp42Stiffness_mulVec_row0 hN, hs0, hs1, hs2, Pi.zero_apply] at hr; linarith
    have hs4 : s ⟨4, by omega⟩ = 413 / 3 := by
      have hr := congr_fun hQs ⟨2, by omega⟩
      rw [sbp42Stiffness_mulVec_row2 hN, hs0, hs1, hs3, Pi.zero_apply] at hr; linarith
    have hs5 : s ⟨5, by omega⟩ = 3304 / 3 := by
      have hr := congr_fun hQs ⟨3, by omega⟩
      rw [sbp42Stiffness_mulVec_row3 hN, hs0, hs2, hs4, Pi.zero_apply] at hr; linarith
    have hgrow : ∀ k : ℕ, 3 ≤ k → ∀ hk : k ≤ N - 3,
        0 < s ⟨k, by omega⟩ ∧ 7 * s ⟨k - 1, by omega⟩ ≤ s ⟨k, by omega⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk3 hkN
        by_cases hk5 : k ≤ 5
        · interval_cases k <;> simp only [Nat.reduceSub, hs2, hs3, hs4, hs5] <;>
            constructor <;> norm_num
        · have ih1 := ih (k - 1) (by omega) (by omega) (by omega)
          have ih2 := ih (k - 2) (by omega) (by omega) (by omega)
          have hs_k4 : 0 ≤ s ⟨k - 4, by omega⟩ := by
            by_cases hk6 : k = 6
            · subst hk6; simp [hs2]
            · exact (ih (k - 4) (by omega) (by omega) (by omega)).1.le
          have hr := congr_fun hQs ⟨k - 2, by omega⟩
          rw [sbp42Stiffness_mulVec_interior s (by dsimp; omega) (by dsimp; omega), Pi.zero_apply,
            show (⟨(⟨k - 2, _⟩ : Fin N).val - 2, _⟩ : Fin N) =
                ⟨k - 4, by omega⟩ by ext; dsimp; omega,
            show (⟨(⟨k - 2, _⟩ : Fin N).val - 1, _⟩ : Fin N) =
                ⟨k - 3, by omega⟩ by ext; dsimp; omega,
            show (⟨(⟨k - 2, _⟩ : Fin N).val + 1, _⟩ : Fin N) =
                ⟨k - 1, by omega⟩ by ext; dsimp; omega,
            show (⟨(⟨k - 2, _⟩ : Fin N).val + 2, _⟩ : Fin N) = ⟨k, by omega⟩ by ext; dsimp; omega]
            at hr
          have ih2' : 7 * s ⟨k - 3, by omega⟩ ≤ s ⟨k - 2, by omega⟩ := by
            simpa [show k - 2 - 1 = k - 3 by omega] using ih2.2
          have ih1' : 7 * s ⟨k - 2, by omega⟩ ≤ s ⟨k - 1, by omega⟩ := by
            simpa [show k - 1 - 1 = k - 2 by omega] using ih1.2
          constructor <;> linarith [ih1.1, ih2.1]
    exact (hgrow (N - 3) (by omega) le_rfl).1.ne' hsN3
  have hv_le : ∀ k : ℕ, ∀ hk : k ≤ N - 3, v ⟨k, by omega⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk5 : k ≤ 5
      · interval_cases k
        · exact hv0
        · exact hv1
        · exact hv2
        · have hr := congr_fun hQv ⟨0, by omega⟩
          rw [sbp42Stiffness_mulVec_row0 hN, hv0, hv1, hv2, Pi.zero_apply] at hr; linarith
        · have hr := congr_fun hQv ⟨2, by omega⟩
          rw [sbp42Stiffness_mulVec_row2 hN, hv0, hv1, ih 3 (by omega) (by omega),
            Pi.zero_apply] at hr; linarith
        · have hr := congr_fun hQv ⟨3, by omega⟩
          rw [sbp42Stiffness_mulVec_row3 hN, hv0, hv2, ih 4 (by omega) (by omega),
            Pi.zero_apply] at hr; linarith
      · have hr := congr_fun hQv ⟨k - 2, by omega⟩
        rw [sbp42Stiffness_mulVec_interior v (by dsimp; omega) (by dsimp; omega), Pi.zero_apply,
          show (⟨(⟨k - 2, _⟩ : Fin N).val - 2, _⟩ : Fin N) = ⟨k - 4, by omega⟩ by ext; dsimp; omega,
          show (⟨(⟨k - 2, _⟩ : Fin N).val - 1, _⟩ : Fin N) = ⟨k - 3, by omega⟩ by ext; dsimp; omega,
          show (⟨(⟨k - 2, _⟩ : Fin N).val + 1, _⟩ : Fin N) = ⟨k - 1, by omega⟩ by ext; dsimp; omega,
          show (⟨(⟨k - 2, _⟩ : Fin N).val + 2, _⟩ : Fin N) = ⟨k, by omega⟩ by ext; dsimp; omega,
          ih (k - 4) (by omega) (by omega), ih (k - 3) (by omega) (by omega),
          ih (k - 1) (by omega) (by omega)] at hr
        linarith
  have hvN2 : v ⟨N - 2, by omega⟩ = 0 := by
    have hr := congr_fun hQv (⟨0, by omega⟩ : Fin N).rev
    rw [sbp42Stiffness_mulVec_rev hN, sbp42Stiffness_mulVec_row0 hN, Pi.zero_apply,
      hr_idx 0 (by omega), hr_idx 1 (by omega), hr_idx 2 (by omega), hr_idx 3 (by omega)] at hr
    simp only [Nat.sub_zero, show N - 1 - 1 = N - 2 by omega, show N - 1 - 2 = N - 3 by omega,
      show N - 1 - 3 = N - 4 by omega, hvN1, hvN3, hv_le (N - 4) (by omega)] at hr
    linarith
  ext i
  have hi_lt := i.isLt
  by_cases hi1 : i.val ≤ N - 3
  · exact hv_le i.val hi1
  · by_cases hi2 : i.val = N - 2
    · rw [show i = ⟨N - 2, by omega⟩ from Fin.ext hi2, hvN2]; rfl
    · have hi3 : i.val = N - 1 := by omega
      rw [show i = ⟨N - 1, by omega⟩ from Fin.ext hi3, hvN1]; rfl

/-- Exact one-dimensional constant kernel of Strand's fourth-order operator `sbp42Diff` for
$N \ge 8$ and $a < b$: `sbp42Diff N a b *ᵥ u = 0` if and only if $u$ is constant. -/
theorem sbp42Diff_mulVec_eq_zero_iff {N : ℕ} {a b : ℝ} (hN : 8 ≤ N) (hab : a < b)
    (u : Fin N → ℝ) : sbp42Diff N a b *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈
      Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t, fun t : ℝ ↦ t ^ 2} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hD1 := (isFSBPOperator_sbp42 hN hab).mulVec_one_eq_zero h1
  constructor
  · intro hu
    let v : Fin N → ℝ := u - u ⟨0, by omega⟩ • (fun _ ↦ 1)
    have hDv : sbp42Diff N a b *ᵥ v = 0 := by
      rw [Matrix.mulVec_sub, hu, Matrix.mulVec_smul, hD1, smul_zero, sub_zero]
    have hQv : sbp42Stiffness N *ᵥ v = 0 := by
      ext i
      have hi := congr_fun hDv i
      rw [sbp42Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (sbp42Weights_pos hN hab i).ne')
    have hv_zero := sbp42Stiffness_eq_zero_of_mulVec_eq_zero hN hQv (by simp [v])
    refine ⟨u ⟨0, by omega⟩, ?_⟩
    ext i
    have hi := congr_fun hv_zero i
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at hi
    linarith
  · rintro ⟨c, rfl⟩
    rw [show (fun _ : Fin N ↦ c) = c • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
      Matrix.mulVec_smul, hD1, smul_zero]

/-- Sharpness witness: on the $8$-node grid on $[0, 1]$, `sbp21Diff` has a non-zero boundary
differentiation residual on $t \mapsto t^2$ at node $0$ (where the exact derivative is $0$). -/
theorem sbp21Diff_eight_mulVec_sq_zero_ne_zero :
    (sbp21Diff 8 0 1 *ᵥ nodalEval (uniformGrid 8 0 1) (fun t ↦ t ^ 2)) ⟨0, by omega⟩ ≠ 0 := by
  have hval :
      (sbp21Diff 8 0 1 *ᵥ nodalEval (uniformGrid 8 0 1) (fun t ↦ t ^ 2)) ⟨0, by omega⟩ = 1 / 7 := by
    rw [sbp21Diff_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      sbp21Stiffness_mulVec_zero (by omega), sbp21Weights_apply]
    simp only [nodalEval_apply, uniformGrid_apply, uniformStep_def]; norm_num
  rw [hval]; norm_num

/-- Positive boundary-exactness benchmark: on the $8$-node grid on $[0, 1]$, Strand's `sbp42Diff`
differentiates $t \mapsto t^2$ to $0$ at node $0$. -/
theorem sbp42Diff_eight_mulVec_sq_zero :
    (sbp42Diff 8 0 1 *ᵥ nodalEval (uniformGrid 8 0 1) (fun t ↦ t ^ 2)) ⟨0, by omega⟩ = 0 := by
  have hmem : (fun t : ℝ ↦ t ^ 2) ∈
      Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t, fun t : ℝ ↦ t ^ 2} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hex := congr_fun ((isFSBPOperator_sbp42 (N := 8) (by omega) zero_lt_one).exact hmem)
    ⟨0, by omega⟩
  rw [hex, nodalDeriv_apply, deriv_pow_apply, uniformGrid_zero (by omega)]; norm_num

end SBP42

end NumericalAnalysis.SummationByParts
