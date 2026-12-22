module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Function-Space Summation-by-Parts Operators

Reusable 1D summation-by-parts (SBP) and function-space summation-by-parts (FSBP) infrastructure
directly on canonical Mathlib carriers (`Matrix (Fin N) (Fin N) ℝ`, `Fin N → ℝ`,
`Submodule ℝ (ℝ → ℝ)`):

1. **Boundary restriction and boundary operators**:
   the endpoint restriction matrix `boundaryRestriction`, diagonal boundary metric
   `boundaryMatrix`, lifted boundary matrix `sbpBoundaryOp`, explicit diagonal characterization for
   $N \ge 2$, and exact endpoint bilinear identity `boundary_bilinear_eq`.
2. **Nodal evaluation, closed grids, and grid spacing**:
   nodal evaluation `nodalEval`, nodal derivative `nodalDeriv`, closed strictly increasing grid
   predicate `IsClosedGrid` with endpoint/interval bounds, and maximum mesh spacing `gridSpacing`
   with positivity and length comparisons (`gridSpacing_pos_of_isClosedGrid`,
   `length_le_mul_gridSpacing_of_isClosedGrid`).
3. **Diagonal-norm $\mathcal{F}$-exact FSBP operators** (

  ):
   stiffness matrix `stiffnessMatrix`, predicate `IsFSBPOperator`, recovery $D = P^{-1} Q$,
   discrete integration by parts (`IsFSBPOperator.discrete_ibp`), exact differentiation of
   constants (`IsFSBPOperator.mulVec_one_eq_zero`), skew-symmetry and diagonal structure of $Q$,
   exactness of the induced quadrature on $(uv)'$ (`IsFSBPOperator.quadrature_exact_deriv_mul`),
   and total weight identity $\sum_i p_i = x_R - x_L$ (`IsFSBPOperator.sum_weights_eq_length`).
4. **Discrete $P$-inner product, $P$-norm, and discrete $L^2$ transfer**
:
   `weightedInner`, `weightedNormSq`, `weightedNorm`, single-element nodewise-to-$P$-norm bounds
   (`weightedNormSq_le_sum_mul_sq`, `weightedNorm_le_sqrt_sum_mul`), and multi-element global
   discrete $L^2$ error bounds (`global_weightedNormSq_le`, `global_weightedNorm_le`).
5. **Matrix $\ell^\infty$ operator norm helper**:
   `matrixLinftyNorm`, exact bridge `matrixLinftyNorm_eq_linfty_opNorm` to Mathlib's
   `Matrix.linftyOpNormedAddCommGroup`, row-sum characterization `matrixLinftyNorm_le_iff`, and
   componentwise action bound `abs_mulVec_le_matrixLinftyNorm`.
6. **Non-vacuity and non-tautology witnesses**:
   explicit 2-node trapezoidal SBP operator on $[0, 1]$ (`trapezoidalGrid`, `trapezoidalWeights`,
   `trapezoidalDiff`), positive witnesses `isClosedGrid_trapezoidalGrid` and
   `isFSBPOperator_trapezoidal`, and negative witnesses `not_isFSBPOperator_zero_trapezoidal` and
   `not_isClosedGrid_const`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `boundaryRestriction`, `boundaryMatrix`, `sbpBoundaryOp`,
  `sbpBoundaryOp_apply_of_two_le`, `sbpBoundaryOp_eq_diagonal`, `sbpBoundaryOp_apply_zero_zero`,
  `sbpBoundaryOp_apply_last_last`, `sbpBoundaryOp_apply_of_ne`, `sbpBoundaryOp_apply_interior`,
  `boundaryRestriction_mulVec_zero`, `boundaryRestriction_mulVec_one`, `boundary_bilinear_eq`,
  `sbpBoundaryOp_dotProduct_mulVec`, `nodalEval`, `nodalDeriv`, `IsClosedGrid`, `gridSpacing`,
  `gridSpacing_nonneg`, `abs_sub_succ_le_gridSpacing`, `gridSpacing_pos_of_isClosedGrid`,
  `gridSpacing_le_length_of_isClosedGrid`, `length_le_mul_gridSpacing_of_isClosedGrid`,
  `stiffnessMatrix`, `IsFSBPOperator`, `IsFSBPOperator.eq_inv_diagonal_mul_stiffness`,
  `IsFSBPOperator.discrete_ibp`, `IsFSBPOperator.discrete_ibp_endpoints`,
  `IsFSBPOperator.mulVec_one_eq_zero`, `IsFSBPOperator.row_sum_eq_zero`,
  `IsFSBPOperator.stiffness_mulVec_one_eq_zero`, `IsFSBPOperator.stiffness_row_sum_eq_zero`,
  `IsFSBPOperator.stiffness_skew_of_ne`, `IsFSBPOperator.stiffness_diag_interior`,
  `IsFSBPOperator.stiffness_diag_zero`, `IsFSBPOperator.stiffness_diag_last`,
  `IsFSBPOperator.quadrature_exact_deriv_mul`, `IsFSBPOperator.sum_weights_eq_length`,
  `IsFSBPOperator.mono`, `weightedInner`, `weightedNormSq`, `weightedNorm`,
  `weightedNormSq_le_sum_mul_sq`, `weightedNorm_le_sqrt_sum_mul`, `global_weightedNormSq_le`,
  `global_weightedNorm_le`, `matrixLinftyNorm`, `matrixLinftyNorm_eq_linfty_opNorm`,
  `matrixLinftyNorm_nonneg`, `sum_abs_row_le_matrixLinftyNorm`, `matrixLinftyNorm_le_iff`,
  `abs_mulVec_le_matrixLinftyNorm`, `trapezoidalGrid`, `trapezoidalWeights`, `trapezoidalDiff`,
  `isClosedGrid_trapezoidalGrid`, `isFSBPOperator_trapezoidal`,
  `not_isFSBPOperator_zero_trapezoidal`, `not_isClosedGrid_const`.
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix NNReal

/-! ### Boundary Restriction and Boundary Operators -/

section BoundaryOperators

/-- Endpoint restriction matrix $R \in \mathbb{R}^{2 \times N}$ selecting the first ($j = 0$) and
last ($j = N - 1$) nodal values of a length-$N$ grid vector. -/
def boundaryRestriction (N : ℕ) : Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j.val = 0 then 1 else 0) else (if j.val = N - 1 then 1 else 0)

theorem boundaryRestriction_def (N : ℕ) :
    boundaryRestriction N = Matrix.of fun i j ↦
      if i = 0 then (if j.val = 0 then 1 else 0) else (if j.val = N - 1 then 1 else 0) := rfl

@[simp, grind =]
theorem boundaryRestriction_apply (N : ℕ) (i : Fin 2) (j : Fin N) :
    boundaryRestriction N i j =
      if i = 0 then (if j.val = 0 then 1 else 0) else (if j.val = N - 1 then 1 else 0) := rfl

/-- Boundary normal matrix $B = \mathrm{diag}(-1, 1) \in \mathbb{R}^{2 \times 2}$ encoding the
outward unit normals at the left and right endpoints of a one-dimensional interval. -/
def boundaryMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, 1]

theorem boundaryMatrix_def : boundaryMatrix = Matrix.diagonal ![-1, 1] := rfl

@[simp, grind =]
theorem boundaryMatrix_zero_zero : boundaryMatrix 0 0 = -1 := by
  simp [boundaryMatrix]

@[simp, grind =]
theorem boundaryMatrix_one_one : boundaryMatrix 1 1 = 1 := by
  simp [boundaryMatrix]

@[simp, grind =]
theorem boundaryMatrix_zero_one : boundaryMatrix 0 1 = 0 := by
  simp [boundaryMatrix]

@[simp, grind =]
theorem boundaryMatrix_one_zero : boundaryMatrix 1 0 = 0 := by
  simp [boundaryMatrix]

/-- Lifted SBP boundary matrix $R^T B R \in \mathbb{R}^{N \times N}$ on an $N$-node closed grid. -/
def sbpBoundaryOp (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (boundaryRestriction N)ᵀ * boundaryMatrix * boundaryRestriction N

theorem sbpBoundaryOp_def (N : ℕ) :
    sbpBoundaryOp N = (boundaryRestriction N)ᵀ * boundaryMatrix * boundaryRestriction N := rfl

/-- Explicit entrywise formula for the lifted SBP boundary matrix $R^T B R$ when $N \ge 2$:
it is diagonal with $-1$ at $(0, 0)$, $+1$ at $(N - 1, N - 1)$, and $0$ elsewhere. -/
theorem sbpBoundaryOp_apply_of_two_le {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    sbpBoundaryOp N i j =
      if i = j then (if i.val = 0 then -1 else if i.val = N - 1 then 1 else 0) else 0 := by
  rw [sbpBoundaryOp_def]
  have hN1 : N - 1 ≠ 0 := by omega
  have h0N : 0 ≠ N - 1 := by omega
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    boundaryMatrix_zero_zero, boundaryMatrix_zero_one, boundaryMatrix_one_zero,
    boundaryMatrix_one_one, boundaryRestriction_apply, Fin.isValue]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp [hi0, h0N]
    · by_cases hiN : i.val = N - 1
      · simp [hiN, hN1]
      · simp [hi0, hiN]
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    by_cases hi0 : i.val = 0
    · have hj0 : j.val ≠ 0 := by omega
      by_cases hjN : j.val = N - 1 <;> simp [hij, hi0, hj0, hjN, hN1, h0N]
    · by_cases hiN : i.val = N - 1
      · have hjN : j.val ≠ N - 1 := by omega
        by_cases hj0 : j.val = 0 <;> simp [hij, hiN, hj0, hjN, hN1, h0N]
      · simp [hij, hi0, hiN]

/-- For $N \ge 2$, the lifted SBP boundary matrix equals
$\mathrm{diag}(-1, 0, \dots, 0, 1) \in \mathbb{R}^{N \times N}$. -/
theorem sbpBoundaryOp_eq_diagonal {N : ℕ} (hN : 2 ≤ N) :
    sbpBoundaryOp N =
      Matrix.diagonal (fun i : Fin N ↦ if i.val = 0 then -1 else if i.val =
        N - 1 then 1 else 0) := by
  ext i j
  rw [sbpBoundaryOp_apply_of_two_le hN, Matrix.diagonal_apply]

/-- The $(0, 0)$ entry of `sbpBoundaryOp N` is $-1$ for $N \ge 2$. -/
theorem sbpBoundaryOp_apply_zero_zero {N : ℕ} (hN : 2 ≤ N) :
    sbpBoundaryOp N ⟨0, by omega⟩ ⟨0, by omega⟩ = -1 := by
  rw [sbpBoundaryOp_apply_of_two_le hN]
  simp

/-- The $(N - 1, N - 1)$ entry of `sbpBoundaryOp N` is $1$ for $N \ge 2$. -/
theorem sbpBoundaryOp_apply_last_last {N : ℕ} (hN : 2 ≤ N) :
    sbpBoundaryOp N ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 1 := by
  rw [sbpBoundaryOp_apply_of_two_le hN]
  have hne : N - 1 ≠ 0 := by omega
  simp [hne]

/-- Off-diagonal entries of `sbpBoundaryOp N` vanish for $N \ge 2$. -/
theorem sbpBoundaryOp_apply_of_ne {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    sbpBoundaryOp N i j = 0 := by
  rw [sbpBoundaryOp_apply_of_two_le hN]
  simp [hij]

/-- Interior diagonal entries of `sbpBoundaryOp N` vanish for $N \ge 2$. -/
theorem sbpBoundaryOp_apply_interior {N : ℕ} (hN : 2 ≤ N) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val < N - 1) : sbpBoundaryOp N i i = 0 := by
  rw [sbpBoundaryOp_apply_of_two_le hN]
  simp [hi0.ne', hiN.ne]

/-- Applying `boundaryRestriction N` extracts the first component $u_0$ in slot $0$ when $N > 0$. -/
theorem boundaryRestriction_mulVec_zero {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    (boundaryRestriction N *ᵥ u) 0 = u ⟨0, hN⟩ := by
  simp only [Matrix.mulVec, dotProduct, boundaryRestriction_apply, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨0, hN⟩]
  · simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Applying `boundaryRestriction N` extracts the last component $u_{N - 1}$ in slot $1$ when
$N > 0$. -/
theorem boundaryRestriction_mulVec_one {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    (boundaryRestriction N *ᵥ u) 1 = u ⟨N - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, boundaryRestriction_apply, one_ne_zero, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
  · simp
  · intro j _ hj
    have hjN : j.val ≠ N - 1 := fun h ↦ hj (Fin.ext h)
    simp [hjN]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact endpoint evaluation of the boundary bilinear form
$(R u)^T B (R v) = u_{N - 1} v_{N - 1} - u_0 v_0$ for $N > 0$. -/
theorem boundary_bilinear_eq {N : ℕ} (hN : 0 < N) (u v : Fin N → ℝ) :
    (boundaryRestriction N *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (boundaryRestriction N *ᵥ v)) =
      u ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ - u ⟨0, hN⟩ * v ⟨0, hN⟩ := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, boundaryMatrix_zero_zero,
    boundaryMatrix_zero_one, boundaryMatrix_one_zero, boundaryMatrix_one_one, Fin.isValue]
  have hu0 : ∑ x : Fin N, boundaryRestriction N 0 x * u x = u ⟨0, hN⟩ :=
    boundaryRestriction_mulVec_zero hN u
  have hu1 : ∑ x : Fin N, boundaryRestriction N 1 x * u x = u ⟨N - 1, by omega⟩ :=
    boundaryRestriction_mulVec_one hN u
  have hv0 : ∑ x : Fin N, boundaryRestriction N 0 x * v x = v ⟨0, hN⟩ :=
    boundaryRestriction_mulVec_zero hN v
  have hv1 : ∑ x : Fin N, boundaryRestriction N 1 x * v x = v ⟨N - 1, by omega⟩ :=
    boundaryRestriction_mulVec_one hN v
  rw [hu0, hu1, hv0, hv1]
  ring

/-- Quadratic-form identity $u^T (R^T B R) v = (R u)^T B (R v)$ for arbitrary $N \in \mathbb{N}$. -/
theorem sbpBoundaryOp_dotProduct_mulVec (N : ℕ) (u v : Fin N → ℝ) :
    u ⬝ᵥ (sbpBoundaryOp N *ᵥ v) =
      (boundaryRestriction N *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (boundaryRestriction N *ᵥ v)) := by
  rw [sbpBoundaryOp_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end BoundaryOperators

/-! ### Nodal Evaluation, Closed Grids, and Grid Spacing -/

section GridsAndNodalEval

/-- Nodal evaluation $\mathbf{u} = [u(x_0), \dots, u(x_{N-1})]^T$ of a scalar function
$u : \mathbb{R} \to \mathbb{R}$ on a grid $x : \mathrm{Fin}\;N \to \mathbb{R}$. -/
def nodalEval {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) : Fin N → ℝ :=
  fun i ↦ u (x i)

theorem nodalEval_def {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) :
    nodalEval x u = fun i ↦ u (x i) := rfl

@[simp, grind =]
theorem nodalEval_apply {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) (i : Fin N) :
    nodalEval x u i = u (x i) := rfl

@[simp, grind =]
theorem nodalEval_add {N : ℕ} (x : Fin N → ℝ) (u v : ℝ → ℝ) :
    nodalEval x (u + v) = nodalEval x u + nodalEval x v := rfl

@[simp, grind =]
theorem nodalEval_sub {N : ℕ} (x : Fin N → ℝ) (u v : ℝ → ℝ) :
    nodalEval x (u - v) = nodalEval x u - nodalEval x v := rfl

@[simp, grind =]
theorem nodalEval_smul {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    nodalEval x (c • u) = c • nodalEval x u := rfl

@[simp]
theorem nodalEval_const {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    nodalEval x (fun _ ↦ c) = fun _ ↦ c := rfl

@[simp, grind =]
theorem nodalEval_one {N : ℕ} (x : Fin N → ℝ) :
    nodalEval x 1 = 1 := rfl

@[simp, grind =]
theorem nodalEval_zero {N : ℕ} (x : Fin N → ℝ) :
    nodalEval x 0 = 0 := rfl

/-- Nodal derivative $\mathbf{u}' = [u'(x_0), \dots, u'(x_{N-1})]^T$ of a scalar function
$u : \mathbb{R} \to \mathbb{R}$ on a grid $x : \mathrm{Fin}\;N \to \mathbb{R}$. -/
noncomputable def nodalDeriv {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) : Fin N → ℝ :=
  fun i ↦ deriv u (x i)

theorem nodalDeriv_def {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) :
    nodalDeriv x u = fun i ↦ deriv u (x i) := rfl

@[simp, grind =]
theorem nodalDeriv_apply {N : ℕ} (x : Fin N → ℝ) (u : ℝ → ℝ) (i : Fin N) :
    nodalDeriv x u i = deriv u (x i) := rfl

@[simp]
theorem nodalDeriv_const {N : ℕ} (x : Fin N → ℝ) (c : ℝ) :
    nodalDeriv x (fun _ ↦ c) = 0 := by
  ext i
  simp [nodalDeriv]

@[simp, grind =]
theorem nodalDeriv_one {N : ℕ} (x : Fin N → ℝ) :
    nodalDeriv x 1 = 0 := by
  ext i
  change deriv (fun _ : ℝ ↦ (1 : ℝ)) (x i) = 0
  exact deriv_const (x i) (1 : ℝ)

@[simp, grind =]
theorem nodalDeriv_id {N : ℕ} (x : Fin N → ℝ) :
    nodalDeriv x (fun t ↦ t) = fun _ ↦ 1 := by
  ext i
  simp [nodalDeriv]

/-- Predicate asserting that $x : \mathrm{Fin}\;N \to \mathbb{R}$ is a closed one-dimensional grid
on $[x_L, x_R]$, meaning $N \ge 2$, $x_0 < x_1 < \dots < x_{N - 1}$, $x_0 = x_L$, and
$x_{N - 1} = x_R$. -/
def IsClosedGrid {N : ℕ} (xL xR : ℝ) (x : Fin N → ℝ) : Prop :=
  ∃ hN : 2 ≤ N, StrictMono x ∧ x ⟨0, by omega⟩ = xL ∧ x ⟨N - 1, by omega⟩ = xR

theorem isClosedGrid_def {N : ℕ} (xL xR : ℝ) (x : Fin N → ℝ) :
    IsClosedGrid xL xR x =
      ∃ hN : 2 ≤ N, StrictMono x ∧ x ⟨0, by omega⟩ = xL ∧ x ⟨N - 1, by omega⟩ = xR := rfl

@[simp, grind =]
theorem isClosedGrid_iff {N : ℕ} (xL xR : ℝ) (x : Fin N → ℝ) :
    IsClosedGrid xL xR x ↔
      ∃ hN : 2 ≤ N, StrictMono x ∧ x ⟨0, by omega⟩ = xL ∧ x ⟨N - 1, by omega⟩ = xR := Iff.rfl

namespace IsClosedGrid

variable {N : ℕ} {xL xR : ℝ} {x : Fin N → ℝ}

/-- A closed grid has at least two nodes. -/
theorem two_le (h : IsClosedGrid xL xR x) : 2 ≤ N := h.1

/-- A closed grid has strictly positive node count. -/
theorem pos (h : IsClosedGrid xL xR x) : 0 < N := by
  have := h.two_le; omega

/-- Nodes of a closed grid are strictly increasing. -/
theorem strictMono (h : IsClosedGrid xL xR x) : StrictMono x := h.2.1

/-- The first node of a closed grid equals the left endpoint $x_L$. -/
theorem left_eq (h : IsClosedGrid xL xR x) : x ⟨0, h.pos⟩ = xL := h.2.2.1

/-- The last node of a closed grid equals the right endpoint $x_R$. -/
theorem right_eq (h : IsClosedGrid xL xR x) : x ⟨N - 1, by have := h.two_le; omega⟩ = xR :=
  h.2.2.2

/-- A closed grid spans a non-degenerate interval $x_L < x_R$. -/
theorem lt_endpoints (h : IsClosedGrid xL xR x) : xL < xR := by
  have hN := h.two_le
  have hlt : (⟨0, h.pos⟩ : Fin N) < ⟨N - 1, by omega⟩ := by
    change 0 < N - 1; omega
  simpa only [h.left_eq, h.right_eq] using h.strictMono hlt

/-- Every node of a closed grid on $[x_L, x_R]$ belongs to $[x_L, x_R]$. -/
theorem mem_Icc (h : IsClosedGrid xL xR x) (i : Fin N) : x i ∈ Set.Icc xL xR := by
  have hN := h.two_le
  have hmono := h.strictMono.monotone
  constructor
  · rw [← h.left_eq]
    exact hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  · rw [← h.right_eq]
    exact hmono (Fin.mk_le_mk.mpr (by omega))

/-- Any two nodes of a closed grid on $[x_L, x_R]$ are at distance at most $x_R - x_L$. -/
theorem abs_sub_le (h : IsClosedGrid xL xR x) (i j : Fin N) : |x i - x j| ≤ xR - xL := by
  have hi := h.mem_Icc i
  have hj := h.mem_Icc j
  rw [abs_le]
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

end IsClosedGrid

/-- Maximum spacing $h = \max_{0 \le i < N - 1} |x_{i + 1} - x_i|$ between consecutive nodes of
$x : \mathrm{Fin}\;N \to \mathbb{R}$ (equal to $0$ when $N \le 1$). -/
noncomputable def gridSpacing {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin (N - 1))).sup
    (fun i ↦ ‖x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩‖₊) : ℝ≥0) : ℝ)

theorem gridSpacing_def {N : ℕ} (x : Fin N → ℝ) :
    gridSpacing x = (((Finset.univ : Finset (Fin (N - 1))).sup
      (fun i ↦ ‖x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩‖₊) : ℝ≥0) : ℝ) := rfl

/-- Grid spacing is always non-negative. -/
theorem gridSpacing_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ gridSpacing x :=
  NNReal.coe_nonneg _

/-- Every consecutive node gap $|x_{i + 1} - x_i|$ is bounded above by `gridSpacing x`. -/
theorem abs_sub_succ_le_gridSpacing {N : ℕ} (x : Fin N → ℝ) (i : Fin (N - 1)) :
    |x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩| ≤ gridSpacing x := by
  have hle : ‖x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩‖₊ ≤
      (Finset.univ : Finset (Fin (N - 1))).sup
        (fun j ↦ ‖x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩‖₊) :=
    Finset.le_sup (f := fun j : Fin (N - 1) ↦ ‖x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩‖₊)
      (Finset.mem_univ i)
  have hcoe : ((‖x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩‖₊ : ℝ≥0) : ℝ) ≤ gridSpacing x :=
    NNReal.coe_le_coe.mpr hle
  simpa [Real.norm_eq_abs] using hcoe

/-- A closed grid has strictly positive grid spacing. -/
theorem gridSpacing_pos_of_isClosedGrid {N : ℕ} {xL xR : ℝ} {x : Fin N → ℝ}
    (h : IsClosedGrid xL xR x) : 0 < gridSpacing x := by
  have hN := h.two_le
  have h0lt : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by
    change 0 < 1; omega
  have hgap : 0 < x ⟨1, by omega⟩ - x ⟨0, by omega⟩ := sub_pos.mpr (h.strictMono h0lt)
  have hle := abs_sub_succ_le_gridSpacing x ⟨0, by omega⟩
  rw [abs_of_pos hgap] at hle
  exact hgap.trans_le hle

/-- On a closed grid spanning $[x_L, x_R]$, the grid spacing is at most the interval length
$x_R - x_L$. -/
theorem gridSpacing_le_length_of_isClosedGrid {N : ℕ} {xL xR : ℝ} {x : Fin N → ℝ}
    (h : IsClosedGrid xL xR x) : gridSpacing x ≤ xR - xL := by
  rw [gridSpacing_def]
  have hlen : 0 ≤ xR - xL := sub_nonneg.mpr h.lt_endpoints.le
  rw [← NNReal.coe_mk (xR - xL) hlen, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe]
  simpa [Real.norm_eq_abs] using h.abs_sub_le ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩

private theorem sum_succ_sub_fin_succ (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      x ⟨m, by omega⟩ - x ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j : Fin (m + 1) ↦ x ⟨j.val, by omega⟩)
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    linarith

/-- On a closed $N$-node grid spanning $[x_L, x_R]$, the interval length is bounded by
$(N - 1)$ times the maximum grid spacing: $x_R - x_L \le (N - 1) h$. -/
theorem length_le_mul_gridSpacing_of_isClosedGrid {N : ℕ} {xL xR : ℝ} {x : Fin N → ℝ}
    (h : IsClosedGrid xL xR x) : xR - xL ≤ ((N - 1 : ℕ) : ℝ) * gridSpacing x := by
  have hN := h.two_le
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have htele : ∑ i : Fin m, (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) = xR - xL := by
    rw [sum_succ_sub_fin_succ m x]
    have hR : x ⟨m, by omega⟩ = xR := by simpa using h.right_eq
    have hL : x ⟨0, by omega⟩ = xL := h.left_eq
    rw [hR, hL]
  rw [Nat.add_sub_cancel, ← htele]
  calc
    ∑ i : Fin m, (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩)
      ≤ ∑ _i : Fin m, gridSpacing x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := abs_sub_succ_le_gridSpacing x (⟨i.val, by omega⟩ : Fin (m + 1 - 1))
        exact (le_abs_self _).trans hle
    _ = (m : ℝ) * gridSpacing x := by
        simp [Finset.sum_const, nsmul_eq_mul]

end GridsAndNodalEval

/-! ### Diagonal-Norm $\mathcal{F}$-Exact FSBP Operators -/

section FSBPOperator

/-- Stiffness matrix $Q = P D$ associated with diagonal quadrature weights $p : \mathrm{Fin}\;N
\to \mathbb{R}$ and differentiation matrix $D \in \mathbb{R}^{N \times N}$. -/
def stiffnessMatrix {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal p * D

theorem stiffnessMatrix_def {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) :
    stiffnessMatrix p D = Matrix.diagonal p * D := rfl

@[simp, grind =]
theorem stiffnessMatrix_apply {N : ℕ} (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : stiffnessMatrix p D i j = p i * D i j := by
  rw [stiffnessMatrix_def, Matrix.diagonal_mul]

/-- Predicate asserting that $(p, D)$ is a diagonal-norm $\mathcal{F}$-exact function-space
summation-by-parts (FSBP) operator on grid $x : \mathrm{Fin}\;N \to \mathbb{R}$:
(i) $D \mathbf{u} = \mathbf{u}'$ for all $u \in \mathcal{F}$,
(ii) $p_i > 0$ for all $i$, and
(iii) $Q + Q^T = R^T B R$ where $Q = \mathrm{diag}(p)\,D$. -/
def IsFSBPOperator {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
    (∀ i, 0 < p i) ∧
    stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N

theorem isFSBPOperator_def {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsFSBPOperator F x p D =
      ((∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N) := rfl

@[simp, grind =]
theorem isFSBPOperator_iff {N : ℕ} (F : Submodule ℝ (ℝ → ℝ)) (x : Fin N → ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    IsFSBPOperator F x p D ↔
      (∀ u ∈ F, D *ᵥ nodalEval x u = nodalDeriv x u) ∧
        (∀ i, 0 < p i) ∧
        stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N := Iff.rfl

namespace IsFSBPOperator

variable {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}

/-- Exact differentiation on the function space $\mathcal{F}$. -/
theorem exact (h : IsFSBPOperator F x p D) {u : ℝ → ℝ} (hu : u ∈ F) :
    D *ᵥ nodalEval x u = nodalDeriv x u := h.1 u hu

/-- Strict positivity of every diagonal quadrature weight $p_i > 0$. -/
theorem weight_pos (h : IsFSBPOperator F x p D) (i : Fin N) : 0 < p i := h.2.1 i

/-- Summation-by-parts matrix identity $Q + Q^T = R^T B R$. -/
theorem sbp_eq (h : IsFSBPOperator F x p D) :
    stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp N := h.2.2

/-- Recovery of the differentiation matrix from the stiffness matrix via $D = P^{-1} Q$. -/
theorem eq_inv_diagonal_mul_stiffness (h : IsFSBPOperator F x p D) :
    D = Matrix.diagonal (fun i ↦ (p i)⁻¹) * stiffnessMatrix p D := by
  ext i j
  rw [Matrix.diagonal_mul, stiffnessMatrix_apply, inv_mul_cancel_left₀ (h.weight_pos i).ne']

/-- Discrete integration by parts:
$u^T P D v + u^T D^T P v = (R u)^T B (R v)$ for all $u, v \in \mathbb{R}^N$. -/
theorem discrete_ibp (h : IsFSBPOperator F x p D) (u v : Fin N → ℝ) :
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v)) =
      (boundaryRestriction N *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (boundaryRestriction N *ᵥ v)) := by
  have hQT : (stiffnessMatrix p D)ᵀ = Dᵀ * Matrix.diagonal p := by
    rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  calc
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v))
      = u ⬝ᵥ (stiffnessMatrix p D *ᵥ v) + u ⬝ᵥ ((stiffnessMatrix p D)ᵀ *ᵥ v) := by
          rw [hQT, stiffnessMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ) *ᵥ v) := by
          rw [Matrix.add_mulVec, dotProduct_add]
    _ = u ⬝ᵥ (sbpBoundaryOp N *ᵥ v) := by
          rw [h.sbp_eq]
    _ = (boundaryRestriction N *ᵥ u) ⬝ᵥ (boundaryMatrix *ᵥ (boundaryRestriction N *ᵥ v)) :=
          sbpBoundaryOp_dotProduct_mulVec N u v

/-- Endpoint form of discrete integration by parts for $N > 0$:
$u^T P D v + u^T D^T P v = u_{N - 1} v_{N - 1} - u_0 v_0$. -/
theorem discrete_ibp_endpoints (h : IsFSBPOperator F x p D) (hN : 0 < N) (u v : Fin N → ℝ) :
    u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ v)) + u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ v)) =
      u ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ - u ⟨0, hN⟩ * v ⟨0, hN⟩ := by
  rw [h.discrete_ibp, boundary_bilinear_eq hN]

/-- Differentiation of constants: if $1 \in \mathcal{F}$, then $D \mathbf{1} = 0$. -/
theorem mulVec_one_eq_zero (h : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) :
    D *ᵥ (fun _ ↦ 1) = 0 := by
  simpa [nodalEval_const, nodalDeriv_const] using h.exact h1

/-- Every row sum of $D$ vanishes when $1 \in \mathcal{F}$. -/
theorem row_sum_eq_zero (h : IsFSBPOperator F x p D) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (i : Fin N) :
    ∑ j : Fin N, D i j = 0 := by
  have hi := congr_fun (h.mulVec_one_eq_zero h1) i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- The stiffness matrix annihilates the all-ones vector when $1 \in \mathcal{F}$:
$Q \mathbf{1} = 0$. -/
theorem stiffness_mulVec_one_eq_zero (h : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) : stiffnessMatrix p D *ᵥ (fun _ ↦ 1) = 0 := by
  rw [stiffnessMatrix_def, ← Matrix.mulVec_mulVec, h.mulVec_one_eq_zero h1, Matrix.mulVec_zero]

/-- Every row sum of the stiffness matrix $Q$ vanishes when $1 \in \mathcal{F}$. -/
theorem stiffness_row_sum_eq_zero (h : IsFSBPOperator F x p D)
    (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F) (i : Fin N) :
    ∑ j : Fin N, stiffnessMatrix p D i j = 0 := by
  have hi := congr_fun (h.stiffness_mulVec_one_eq_zero h1) i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Off-diagonal entries of the stiffness matrix $Q$ are skew-symmetric for $N \ge 2$:
$Q_{j i} = -Q_{i j}$ whenever $i \neq j$. -/
theorem stiffness_skew_of_ne (h : IsFSBPOperator F x p D) (hN : 2 ≤ N)
    {i j : Fin N} (hij : i ≠ j) :
    stiffnessMatrix p D j i = -stiffnessMatrix p D i j := by
  have hij_eq := congr_fun (congr_fun h.sbp_eq i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, sbpBoundaryOp_apply_of_ne hN hij] at hij_eq
  linarith

/-- Interior diagonal entries of the stiffness matrix $Q$ vanish for $N \ge 2$. -/
theorem stiffness_diag_interior (h : IsFSBPOperator F x p D) (hN : 2 ≤ N)
    {i : Fin N} (hi0 : 0 < i.val) (hiN : i.val < N - 1) :
    stiffnessMatrix p D i i = 0 := by
  have hii_eq := congr_fun (congr_fun h.sbp_eq i) i
  simp only [Matrix.add_apply, Matrix.transpose_apply,
    sbpBoundaryOp_apply_interior hN hi0 hiN] at hii_eq
  linarith

/-- The $(0, 0)$ entry of the stiffness matrix $Q$ is $-1/2$ for $N \ge 2$. -/
theorem stiffness_diag_zero (h : IsFSBPOperator F x p D) (hN : 2 ≤ N) :
    stiffnessMatrix p D ⟨0, by omega⟩ ⟨0, by omega⟩ = -2⁻¹ := by
  have h00 := congr_fun (congr_fun h.sbp_eq ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.add_apply, Matrix.transpose_apply,
    sbpBoundaryOp_apply_zero_zero hN] at h00
  linarith

/-- The $(N - 1, N - 1)$ entry of the stiffness matrix $Q$ is $1/2$ for $N \ge 2$. -/
theorem stiffness_diag_last (h : IsFSBPOperator F x p D) (hN : 2 ≤ N) :
    stiffnessMatrix p D ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ = 2⁻¹ := by
  have hNN := congr_fun (congr_fun h.sbp_eq ⟨N - 1, by omega⟩) ⟨N - 1, by omega⟩
  simp only [Matrix.add_apply, Matrix.transpose_apply,
    sbpBoundaryOp_apply_last_last hN] at hNN
  linarith

/-- Exactness of the $P$-quadrature on product derivatives $(u v)' = u v' + u' v$ for all
$u, v \in \mathcal{F}$ on a closed grid $x$ spanning $[x_L, x_R]$. -/
theorem quadrature_exact_deriv_mul (h : IsFSBPOperator F x p D) {xL xR : ℝ}
    (hG : IsClosedGrid xL xR x) {u v : ℝ → ℝ} (hu : u ∈ F) (hv : v ∈ F) :
    ∑ i : Fin N, p i * (u (x i) * deriv v (x i) + deriv u (x i) * v (x i)) =
      u xR * v xR - u xL * v xL := by
  have hibp := h.discrete_ibp_endpoints hG.pos (nodalEval x u) (nodalEval x v)
  have hleft1 :
      nodalEval x u ⬝ᵥ (Matrix.diagonal p *ᵥ (D *ᵥ nodalEval x v)) =
        ∑ i : Fin N, p i * (u (x i) * deriv v (x i)) := by
    rw [h.exact hv]
    simp only [dotProduct, Matrix.mulVec_diagonal, nodalEval_apply, nodalDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hleft2 :
      nodalEval x u ⬝ᵥ (Dᵀ *ᵥ (Matrix.diagonal p *ᵥ nodalEval x v)) =
        ∑ i : Fin N, p i * (deriv u (x i) * v (x i)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h.exact hu]
    simp only [dotProduct, Matrix.mulVec_diagonal, nodalEval_apply, nodalDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hleft1, hleft2, ← Finset.sum_add_distrib] at hibp
  have hsum :
      ∑ i : Fin N, (p i * (u (x i) * deriv v (x i)) + p i * (deriv u (x i) * v (x i))) =
        ∑ i : Fin N, p i * (u (x i) * deriv v (x i) + deriv u (x i) * v (x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum] at hibp
  simpa only [nodalEval_apply, hG.left_eq, hG.right_eq] using hibp

/-- Exactness of the total quadrature weight: if $1, \mathrm{id} \in \mathcal{F}$ on a closed grid
spanning $[x_L, x_R]$, then $\sum_i p_i = x_R - x_L$. -/
theorem sum_weights_eq_length (h : IsFSBPOperator F x p D) {xL xR : ℝ}
    (hG : IsClosedGrid xL xR x) (h1 : (fun _ : ℝ ↦ (1 : ℝ)) ∈ F)
    (hid : (fun t : ℝ ↦ t) ∈ F) :
    ∑ i : Fin N, p i = xR - xL := by
  have hq := h.quadrature_exact_deriv_mul hG h1 hid
  simpa [deriv_const, deriv_id''] using hq

/-- Monotonicity of `IsFSBPOperator` with respect to shrinking the exactness space
$\mathcal{F}' \le \mathcal{F}$. -/
theorem mono (h : IsFSBPOperator F x p D) {F' : Submodule ℝ (ℝ → ℝ)} (hF' : F' ≤ F) :
    IsFSBPOperator F' x p D :=
  ⟨fun u hu ↦ h.1 u (hF' hu), h.weight_pos, h.sbp_eq⟩

end IsFSBPOperator

end FSBPOperator

/-! ### Discrete $P$-Inner Product, $P$-Norm, and Discrete $L^2$ Error Transfer -/

section DiscreteWeightedNorm

/-- Discrete $P$-weighted inner product $\langle u, v \rangle_P = \sum_i p_i u_i v_i$. -/
def weightedInner {N : ℕ} (p u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * (u i * v i)

theorem weightedInner_def {N : ℕ} (p u v : Fin N → ℝ) :
    weightedInner p u v = ∑ i : Fin N, p i * (u i * v i) := rfl

/-- Symmetry of the discrete $P$-weighted inner product. -/
theorem weightedInner_symm {N : ℕ} (p u v : Fin N → ℝ) :
    weightedInner p u v = weightedInner p v u := by
  simp only [weightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix-vector representation $\langle u, v \rangle_P = u^T (\mathrm{diag}(p)\,v)$. -/
theorem weightedInner_eq_dotProduct {N : ℕ} (p u v : Fin N → ℝ) :
    weightedInner p u v = u ⬝ᵥ (Matrix.diagonal p *ᵥ v) := by
  simp only [weightedInner_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp, grind =]
theorem weightedInner_zero_left {N : ℕ} (p v : Fin N → ℝ) :
    weightedInner p 0 v = 0 := by
  simp [weightedInner]

@[simp, grind =]
theorem weightedInner_zero_right {N : ℕ} (p u : Fin N → ℝ) :
    weightedInner p u 0 = 0 := by
  simp [weightedInner]

/-- Squared discrete $P$-norm $\|u\|_P^2 = \langle u, u \rangle_P = \sum_i p_i u_i^2$. -/
def weightedNormSq {N : ℕ} (p u : Fin N → ℝ) : ℝ :=
  weightedInner p u u

theorem weightedNormSq_def {N : ℕ} (p u : Fin N → ℝ) :
    weightedNormSq p u = weightedInner p u u := rfl

/-- Non-negativity of $\|u\|_P^2$ when all weights satisfy $p_i \ge 0$. -/
theorem weightedNormSq_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (u : Fin N → ℝ) :
    0 ≤ weightedNormSq p u := by
  rw [weightedNormSq_def, weightedInner_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (mul_self_nonneg (u i))

/-- Positive-definiteness of $\|u\|_P^2$ when all weights satisfy $p_i > 0$. -/
theorem weightedNormSq_eq_zero_iff {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 < p i) (u : Fin N → ℝ) :
    weightedNormSq p u = 0 ↔ u = 0 := by
  rw [weightedNormSq_def, weightedInner_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hp i).le (mul_self_nonneg (u i)))]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hpi | hui
    · exact absurd hpi (hp i).ne'
    · exact mul_self_eq_zero.mp hui
  · intro h i _
    simp [h]

/-- Discrete $P$-norm $\|u\|_P = \sqrt{\|u\|_P^2}$. -/
noncomputable def weightedNorm {N : ℕ} (p u : Fin N → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq p u)

theorem weightedNorm_def {N : ℕ} (p u : Fin N → ℝ) :
    weightedNorm p u = Real.sqrt (weightedNormSq p u) := rfl

/-- Non-negativity of the discrete $P$-norm. -/
theorem weightedNorm_nonneg {N : ℕ} (p u : Fin N → ℝ) : 0 ≤ weightedNorm p u :=
  Real.sqrt_nonneg _

/-- Squaring the discrete $P$-norm recovers `weightedNormSq` for non-negative weights. -/
theorem weightedNorm_sq {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (u : Fin N → ℝ) :
    weightedNorm p u ^ 2 = weightedNormSq p u :=
  Real.sq_sqrt (weightedNormSq_nonneg hp u)

/-- Nodewise-to-squared-$P$-norm bound on a single element:
if $p_i \ge 0$ and $|e_i| \le M$ with $M \ge 0$, then $\|e\|_P^2 \le (\sum_i p_i)\,M^2$. -/
theorem weightedNormSq_le_sum_mul_sq {N : ℕ} {p e : Fin N → ℝ} {M : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (he : ∀ i, |e i| ≤ M) :
    weightedNormSq p e ≤ (∑ i : Fin N, p i) * M ^ 2 := by
  rw [weightedNormSq_def, weightedInner_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsq : e i * e i ≤ M ^ 2 := by
    have h1 : |e i| * |e i| ≤ M * M := mul_le_mul (he i) (he i) (abs_nonneg _) hM
    simpa [abs_mul_abs_self, sq] using h1
  exact mul_le_mul_of_nonneg_left hsq (hp i)

/-- Nodewise-to-$P$-norm bound on a single element:
if $p_i \ge 0$ and $|e_i| \le M$ with $M \ge 0$, then $\|e\|_P \le \sqrt{\sum_i p_i}\,M$. -/
theorem weightedNorm_le_sqrt_sum_mul {N : ℕ} {p e : Fin N → ℝ} {M : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hM : 0 ≤ M) (he : ∀ i, |e i| ≤ M) :
    weightedNorm p e ≤ Real.sqrt (∑ i : Fin N, p i) * M := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, p i := Finset.sum_nonneg fun i _ ↦ hp i
  calc
    weightedNorm p e
      = Real.sqrt (weightedNormSq p e) := rfl
    _ ≤ Real.sqrt ((∑ i : Fin N, p i) * M ^ 2) :=
        Real.sqrt_le_sqrt (weightedNormSq_le_sum_mul_sq hp hM he)
    _ = Real.sqrt (∑ i : Fin N, p i) * Real.sqrt (M ^ 2) :=
        Real.sqrt_mul hsum_nonneg (M ^ 2)
    _ = Real.sqrt (∑ i : Fin N, p i) * M := by
        rw [Real.sqrt_sq hM]

/-- Global multi-element squared discrete $L^2$ error bound:
if each element $k$ has non-negative weights summing to $h_k$ with $\sum_k h_k = L$, and
$|e_{k, i}| \le M$ uniformly with $M \ge 0$, then $\sum_k \|e_k\|_{P_k}^2 \le L M^2$. -/
theorem global_weightedNormSq_le {K : ℕ} {N : Fin K → ℕ}
    {p e : ∀ k : Fin K, Fin (N k) → ℝ} {h : Fin K → ℝ} {L M : ℝ}
    (hp : ∀ k i, 0 ≤ p k i) (hsum : ∀ k, ∑ i : Fin (N k), p k i = h k)
    (hL : ∑ k : Fin K, h k = L) (hM : 0 ≤ M) (he : ∀ k i, |e k i| ≤ M) :
    ∑ k : Fin K, weightedNormSq (p k) (e k) ≤ L * M ^ 2 := by
  calc
    ∑ k : Fin K, weightedNormSq (p k) (e k)
      ≤ ∑ k : Fin K, (∑ i : Fin (N k), p k i) * M ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ weightedNormSq_le_sum_mul_sq (hp k) hM (he k)
    _ = (∑ k : Fin K, h k) * M ^ 2 := by
        simp_rw [hsum, ← Finset.sum_mul]
    _ = L * M ^ 2 := by rw [hL]

/-- Global multi-element discrete $L^2$ error bound:
under the hypotheses of `global_weightedNormSq_le`,
$\bigl(\sum_k \|e_k\|_{P_k}^2\bigr)^{1/2} \le \sqrt{L}\,M$. -/
theorem global_weightedNorm_le {K : ℕ} {N : Fin K → ℕ}
    {p e : ∀ k : Fin K, Fin (N k) → ℝ} {h : Fin K → ℝ} {L M : ℝ}
    (hp : ∀ k i, 0 ≤ p k i) (hsum : ∀ k, ∑ i : Fin (N k), p k i = h k)
    (hL : ∑ k : Fin K, h k = L) (hM : 0 ≤ M) (he : ∀ k i, |e k i| ≤ M) :
    Real.sqrt (∑ k : Fin K, weightedNormSq (p k) (e k)) ≤ Real.sqrt L * M := by
  have hL_nonneg : 0 ≤ L := by
    rw [← hL]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [← hsum k]
    exact Finset.sum_nonneg fun i _ ↦ hp k i
  calc
    Real.sqrt (∑ k : Fin K, weightedNormSq (p k) (e k))
      ≤ Real.sqrt (L * M ^ 2) :=
        Real.sqrt_le_sqrt (global_weightedNormSq_le hp hsum hL hM he)
    _ = Real.sqrt L * Real.sqrt (M ^ 2) := Real.sqrt_mul hL_nonneg (M ^ 2)
    _ = Real.sqrt L * M := by rw [Real.sqrt_sq hM]

end DiscreteWeightedNorm

/-! ### Matrix $\ell^\infty$ Operator Norm Helper -/

section MatrixLinftyNorm

/-- Induced $\ell^\infty$ matrix norm $\|A\|_\infty = \max_i \sum_j |A_{ij}|$ on
`Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def matrixLinftyNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin N)).sup fun i ↦ ∑ j : Fin N, ‖A i j‖₊ : ℝ≥0) : ℝ)

theorem matrixLinftyNorm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixLinftyNorm A =
      (((Finset.univ : Finset (Fin N)).sup fun i ↦ ∑ j : Fin N, ‖A i j‖₊ : ℝ≥0) : ℝ) := rfl

/-- Bridge showing `matrixLinftyNorm A` coincides with Mathlib's $\ell^\infty$ operator norm
`Matrix.linftyOpNormedAddCommGroup`. -/
theorem matrixLinftyNorm_eq_linfty_opNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixLinftyNorm A =
      @norm (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm A := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℝ)
  exact (Matrix.linfty_opNorm_def A).symm

/-- Non-negativity of `matrixLinftyNorm`. -/
theorem matrixLinftyNorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixLinftyNorm A :=
  NNReal.coe_nonneg _

/-- Every absolute row sum of $A$ is bounded above by `matrixLinftyNorm A`. -/
theorem sum_abs_row_le_matrixLinftyNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, |A i j| ≤ matrixLinftyNorm A := by
  have hle : (∑ j : Fin N, ‖A i j‖₊) ≤
      (Finset.univ : Finset (Fin N)).sup fun k ↦ ∑ j : Fin N, ‖A k j‖₊ :=
    Finset.le_sup (f := fun k : Fin N ↦ ∑ j : Fin N, ‖A k j‖₊) (Finset.mem_univ i)
  have hcoe : ((∑ j : Fin N, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ matrixLinftyNorm A :=
    NNReal.coe_le_coe.mpr hle
  simpa [NNReal.coe_sum, Real.norm_eq_abs] using hcoe

/-- Row-sum characterization of `matrixLinftyNorm`: for $C \ge 0$,
$\|A\|_\infty \le C$ if and only if $\sum_j |A_{ij}| \le C$ for every row $i$. -/
theorem matrixLinftyNorm_le_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {C : ℝ} (hC : 0 ≤ C) :
    matrixLinftyNorm A ≤ C ↔ ∀ i : Fin N, ∑ j : Fin N, |A i j| ≤ C := by
  constructor
  · intro hA i
    exact (sum_abs_row_le_matrixLinftyNorm A i).trans hA
  · intro hrows
    rw [matrixLinftyNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hrows i

/-- Componentwise $\ell^\infty$ action bound:
if $|v_j| \le M$ for all $j$ with $M \ge 0$, then $|(A v)_i| \le \|A\|_\infty\,M$. -/
theorem abs_mulVec_le_matrixLinftyNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {v : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j : Fin N, |v j| ≤ M) (i : Fin N) :
    |(A *ᵥ v) i| ≤ matrixLinftyNorm A * M := by
  calc
    |(A *ᵥ v) i|
      = |∑ j : Fin N, A i j * v j| := rfl
    _ ≤ ∑ j : Fin N, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |A i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin N, |A i j| * M :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin N, |A i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixLinftyNorm A * M :=
        mul_le_mul_of_nonneg_right (sum_abs_row_le_matrixLinftyNorm A i) hM

end MatrixLinftyNorm

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Two-node trapezoidal grid $[0, 1]^T$ on the unit interval $[0, 1]$. -/
def trapezoidalGrid : Fin 2 → ℝ := ![0, 1]

/-- Trapezoidal quadrature weights $[1/2, 1/2]^T$ on the unit interval $[0, 1]$. -/
noncomputable def trapezoidalWeights : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]

/-- Two-node first-order SBP differentiation matrix
$\begin{pmatrix} -1 & 1 \\ -1 & 1 \end{pmatrix}$ on $[0, 1]$. -/
def trapezoidalDiff : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j : Fin 2 ↦ if j = 0 then -1 else 1

theorem trapezoidalGrid_def : trapezoidalGrid = ![0, 1] := rfl

theorem trapezoidalWeights_def : trapezoidalWeights = ![2⁻¹, 2⁻¹] := rfl

theorem trapezoidalDiff_def :
    trapezoidalDiff = Matrix.of fun _ j : Fin 2 ↦ if j = 0 then -1 else 1 := rfl

/-- Non-vacuity witness: `trapezoidalGrid` is a closed grid on $[0, 1]$. -/
theorem isClosedGrid_trapezoidalGrid : IsClosedGrid 0 1 trapezoidalGrid := by
  refine ⟨le_rfl, ?_, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [trapezoidalGrid]

/-- Non-vacuity witness: the two-node trapezoidal rule on $[0, 1]$ is a diagonal-norm
$\mathcal{P}_1$-exact FSBP operator on $\mathrm{span}\{1, t\}$. -/
theorem isFSBPOperator_trapezoidal :
    IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      trapezoidalGrid trapezoidalWeights trapezoidalDiff := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hboth :
        Differentiable ℝ u ∧
          trapezoidalDiff *ᵥ nodalEval trapezoidalGrid u = nodalDeriv trapezoidalGrid u := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · refine ⟨differentiable_const (1 : ℝ), ?_⟩
          ext i
          fin_cases i <;>
            simp [trapezoidalDiff, trapezoidalGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · rcases Set.mem_singleton_iff.mp hv' with rfl
          refine ⟨differentiable_id, ?_⟩
          ext i
          fin_cases i <;>
            simp [trapezoidalDiff, trapezoidalGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · refine ⟨differentiable_const (0 : ℝ), ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct]
      · intro v w _ _ hv hw
        refine ⟨hv.1.add hw.1, ?_⟩
        rw [nodalEval_add, Matrix.mulVec_add, hv.2, hw.2]
        ext i
        simp only [Pi.add_apply, nodalDeriv_apply]
        exact (deriv_add (hv.1 (trapezoidalGrid i)) (hw.1 (trapezoidalGrid i))).symm
      · intro c v _ hv
        refine ⟨hv.1.const_smul c, ?_⟩
        rw [nodalEval_smul, Matrix.mulVec_smul, hv.2]
        ext i
        simp only [Pi.smul_apply, nodalDeriv_apply, smul_eq_mul]
        exact (deriv_const_mul c (hv.1 (trapezoidalGrid i))).symm
    exact hboth.2
  · intro i
    fin_cases i <;> simp [trapezoidalWeights]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [stiffnessMatrix_apply, trapezoidalDiff, trapezoidalWeights,
        sbpBoundaryOp_apply_of_two_le (N := 2) le_rfl] <;> norm_num

/-- Non-tautology witness: replacing `trapezoidalDiff` by the zero matrix fails
`IsFSBPOperator` on the same grid, positive weights, and function space. -/
theorem not_isFSBPOperator_zero_trapezoidal :
    ¬ IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
      trapezoidalGrid trapezoidalWeights 0 := by
  intro h
  have h00 := congr_fun (congr_fun h.sbp_eq 0) 0
  have hsbp : sbpBoundaryOp 2 0 0 = -1 := sbpBoundaryOp_apply_zero_zero (N := 2) le_rfl
  simp [stiffnessMatrix_apply, hsbp] at h00

/-- Non-tautology witness: a constant grid function is never a closed grid on any interval. -/
theorem not_isClosedGrid_const {N : ℕ} (xL xR c : ℝ) :
    ¬ IsClosedGrid xL xR (fun _ : Fin N ↦ c) := by
  intro h
  have hN := h.two_le
  have h01 : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := by
    change 0 < 1; omega
  exact lt_irrefl c (h.strictMono h01)

end Witnesses

end NumericalAnalysis.SummationByParts
