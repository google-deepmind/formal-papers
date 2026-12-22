module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Richardson–Lucy Multiplicative Iteration and Csiszár Divergence Convergence

This module develops finite-dimensional Richardson–Lucy (Expectation–Maximization) multiplicative
deconvolution and Csiszár $I$-divergence convergence theory for nonnegative linear inverse problems
$g = T f$ with $T : \mathrm{Matrix}\,m\,n\,\mathbb{R}$:

1. **Column sums, amplification factor, multiplicative step, and iteration**:
   `Matrix.colMass`, `Matrix.richardsonLucyAmp`, `Matrix.richardsonLucyStep`, and
   `Matrix.richardsonLucyIter`, together with bridges to `Matrix.colStochastic`, cone
   nonnegativity, strict positivity preservation, active observation positivity, boundary
   zero-pinning, scaling homogeneities, and weighted mass conservation.
2. **Exact solutions, fixed points, and null-space persistence**:
   fixed-point stationarity of exact consistent solutions and persistence of arbitrary kernel
   perturbations $F + w$ ($T w = 0$) across all iterations.
3. **Csiszár $I$-divergence Lyapunov descent and global convergence**:
   finite-vector Csiszár $I$-divergence `Matrix.csiszarDiv` (nonnegativity, definiteness, and
   coordinatewise convergence criterion), support-positivity invariance for consistent nonnegative
   data $g = T F$, the Csiszár–Tusnády Lyapunov descent inequality, unconditional forward-image
   convergence $T f^{(k)} \to T F$, solution-set cluster convergence, and global exact restoration
   $f^{(k)} \to F$ under nonnegative fiber uniqueness.
4. **Singular value mode sensitivity**:
   Fréchet directional derivative of `Matrix.richardsonLucyAmp` and exact singular-mode sensitivity
   along columns of `Matrix.CompactSVD` and `Matrix.FullSVD`, including first-order insensitivity to
   zero singular values and right null-space singular vectors.
5. **Rank-deficient `Fin 3` witnesses**:
   a singular $3 \times 3$ column-stochastic matrix with one-dimensional kernel exhibiting both
   global exact restoration of a boundary-pinned target $(1, 0, 0)$ and distinct strictly positive
   fixed-point persistence for an interior target $(1/3, 1/3, 1/3)$.

## Main declarations

- **Column sums and Richardson–Lucy operators**: `Matrix.colMass`, `Matrix.colMass_smul`,
  `Matrix.colMass_nonneg`, `Matrix.colMass_pos_iff`, `Matrix.colMass_eq_one_of_mem_colStochastic`,
  `Matrix.sum_colMass_mul_eq_sum_mulVec`, `Matrix.richardsonLucyAmp`, `Matrix.richardsonLucyStep`,
  `Matrix.richardsonLucyIter`, `Matrix.richardsonLucyAmp_nonneg`,
  `Matrix.richardsonLucyStep_nonneg`, `Matrix.richardsonLucyIter_nonneg`,
  `Matrix.richardsonLucyStep_pos`, `Matrix.richardsonLucyIter_pos`,
  `Matrix.mulVec_richardsonLucyIter_pos_of_ne_zero`, `Matrix.richardsonLucyStep_eq_zero_of_eq_zero`,
  `Matrix.richardsonLucyIter_eq_zero_of_eq_zero`, `Matrix.richardsonLucyAmp_smul_left`,
  `Matrix.richardsonLucyAmp_smul_right`, `Matrix.richardsonLucyStep_smul_left`,
  `Matrix.richardsonLucyStep_smul_right`, `Matrix.richardsonLucyIter_smul`,
  `Matrix.smul_richardsonLucyStep`, `Matrix.sum_colMass_mul_richardsonLucyStep`,
  `Matrix.sum_richardsonLucyStep_of_mem_colStochastic`,
  `Matrix.sum_richardsonLucyIter_succ_of_mem_colStochastic`.
- **Exact solutions and null-space persistence**: `Matrix.richardsonLucyAmp_eq_one_of_mulVec_eq`,
  `Matrix.richardsonLucyStep_eq_self_of_mulVec_eq`,
  `Matrix.richardsonLucyIter_eq_self_of_mulVec_eq`,
  `Matrix.richardsonLucyIter_add_of_mulVec_eq_zero`.
- **Csiszár $I$-divergence and convergence**: `Matrix.csiszarDiv`, `Matrix.csiszarDiv_nonneg`,
  `Matrix.csiszarDiv_eq_zero_iff`, `Matrix.tendsto_of_tendsto_csiszarDiv_zero`,
  `Matrix.csiszarDiv_mulVec_le_sub_richardsonLucyStep`,
  `Matrix.antitone_csiszarDiv_richardsonLucyIter`,
  `Matrix.sum_range_csiszarDiv_mulVec_richardsonLucyIter_le`,
  `Matrix.tendsto_csiszarDiv_mulVec_richardsonLucyIter`,
  `Matrix.tendsto_mulVec_richardsonLucyIter`, `Matrix.tendsto_mulVec_richardsonLucyIter_of_pos`,
  `Matrix.tendsto_nhdsSet_richardsonLucyIter`,
  `Matrix.tendsto_richardsonLucyIter_of_unique_nonneg_mulVec`,
  `Matrix.tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos`.
- **SVD mode sensitivity**: `Matrix.hasDerivAt_richardsonLucyAmp`,
  `Matrix.CompactSVD.IsCompactSVD.hasDerivAt_richardsonLucyAmp_col_V`,
  `Matrix.CompactSVD.IsCompactSVD.hasDerivAt_richardsonLucyAmp_col_V_of_eq_zero`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_of_eq_zero`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_of_ge`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_sq`,
  `Matrix.FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_sq_of_eq_zero`.
- **Rank-deficient `Fin 3` witnesses**: `Matrix.richardsonLucy_fin_three_boundary_restoration`,
  `Matrix.richardsonLucy_fin_three_interior_nonuniqueness`.

## References

* Sinethemba Neliswa Mamba, Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit
  Noise*, arXiv:2407.03458 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Matrix

/-! ### 1. Column Sums, Multiplicative Richardson–Lucy Operators, and Basic Invariants -/

section ColMass

/-- Column-sum vector of a real matrix `T : Matrix m n ℝ`, sending `i` to `∑ j, T j i`. -/
def colMass {m n : Type*} [Fintype m] (T : Matrix m n ℝ) (i : n) : ℝ :=
  ∑ j, T j i

/-- Definitional expansion of `Matrix.colMass`. -/
theorem colMass_def {m n : Type*} [Fintype m] (T : Matrix m n ℝ) :
    T.colMass = fun i ↦ ∑ j, T j i :=
  rfl

@[simp, grind =]
theorem colMass_apply {m n : Type*} [Fintype m] (T : Matrix m n ℝ) (i : n) :
    T.colMass i = ∑ j, T j i :=
  rfl

/-- Scalar multiplication commutes with `Matrix.colMass`. -/
theorem colMass_smul {m n : Type*} [Fintype m] (c : ℝ) (T : Matrix m n ℝ) :
    (c • T).colMass = c • T.colMass := by
  ext i; simp [Finset.mul_sum]

/-- Every column sum of a nonnegative real matrix is nonnegative. -/
theorem colMass_nonneg {m n : Type*} [Fintype m] {T : Matrix m n ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (i : n) : 0 ≤ T.colMass i :=
  Finset.sum_nonneg fun j _ ↦ hT j i

/-- For a nonnegative real matrix `T`, the `i`-th column sum is strictly positive if and only if
column `i` contains at least one strictly positive entry. -/
theorem colMass_pos_iff {m n : Type*} [Fintype m] {T : Matrix m n ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (i : n) :
    0 < T.colMass i ↔ ∃ j, 0 < T j i := by
  rw [colMass_apply]
  refine ⟨fun hpos ↦ ?_, fun ⟨j₀, hj₀⟩ ↦
    lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ hT j i) (Finset.mem_univ j₀))⟩
  by_contra! hle
  linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (hle j) (hT j i)]

/-- Every column sum of a column-stochastic real matrix equals `1`. -/
theorem colMass_eq_one_of_mem_colStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (hT : T ∈ colStochastic ℝ n) (i : n) :
    T.colMass i = 1 :=
  sum_col_of_mem_colStochastic hT i

/-- Fubini/transpose identity pairing `T.colMass` against `f` with the total sum of `T *ᵥ f`. -/
theorem sum_colMass_mul_eq_sum_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℝ) (f : n → ℝ) :
    ∑ i, T.colMass i * f i = ∑ j, (T *ᵥ f) j := by
  simp_rw [colMass_apply, Finset.sum_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_comm

end ColMass

section MulVecHelpers

private lemma mulVec_nonneg_of_nonneg {m n : Type*} [Fintype n] {T : Matrix m n ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hf : ∀ i, 0 ≤ f i) (j : m) :
    0 ≤ (T *ᵥ f) j :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT j i) (hf i)

private lemma mulVec_pos_of_exists_pos {m n : Type*} [Fintype n] {T : Matrix m n ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hf : ∀ i, 0 ≤ f i) {j : m}
    (hex : ∃ i, 0 < T j i ∧ 0 < f i) :
    0 < (T *ᵥ f) j := by
  rcases hex with ⟨i₀, hTi₀, hfi₀⟩
  exact lt_of_lt_of_le (mul_pos hTi₀ hfi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hT j i) (hf i)) (Finset.mem_univ i₀))

end MulVecHelpers

section OperatorsAndInvariants

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Richardson–Lucy multiplicative amplification factor
`A_T(g, f)_i = (T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j)`. -/
noncomputable def richardsonLucyAmp (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) (i : n) : ℝ :=
  (T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j)

/-- Definitional expansion of `Matrix.richardsonLucyAmp`. -/
theorem richardsonLucyAmp_def (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) :
    T.richardsonLucyAmp g f = fun i ↦ (T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j) :=
  rfl

@[simp, grind =]
theorem richardsonLucyAmp_apply (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) (i : n) :
    T.richardsonLucyAmp g f i = (T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j) :=
  rfl

/-- Single multiplicative Richardson–Lucy (EM) update step
`Φ_{T, g}(f)_i = T.richardsonLucyAmp g f i * f i`. -/
noncomputable def richardsonLucyStep (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) (i : n) : ℝ :=
  T.richardsonLucyAmp g f i * f i

/-- Definitional expansion of `Matrix.richardsonLucyStep`. -/
theorem richardsonLucyStep_def (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) :
    T.richardsonLucyStep g f = fun i ↦ T.richardsonLucyAmp g f i * f i :=
  rfl

@[simp, grind =]
theorem richardsonLucyStep_apply (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) (i : n) :
    T.richardsonLucyStep g f i = T.richardsonLucyAmp g f i * f i :=
  rfl

/-- Iterated Richardson–Lucy sequence initialized at `f₀`, defined recursively by
`f^{(0)} = f₀` and `f^{(k + 1)} = T.richardsonLucyStep g f^{(k)}`. -/
noncomputable def richardsonLucyIter (T : Matrix m n ℝ) (g : m → ℝ) (f₀ : n → ℝ) : ℕ → n → ℝ
  | 0 => f₀
  | k + 1 => T.richardsonLucyStep g (T.richardsonLucyIter g f₀ k)

@[simp, grind =]
theorem richardsonLucyIter_zero (T : Matrix m n ℝ) (g : m → ℝ) (f₀ : n → ℝ) :
    T.richardsonLucyIter g f₀ 0 = f₀ :=
  rfl

@[simp, grind =]
theorem richardsonLucyIter_succ (T : Matrix m n ℝ) (g : m → ℝ) (f₀ : n → ℝ) (k : ℕ) :
    T.richardsonLucyIter g f₀ (k + 1) = T.richardsonLucyStep g (T.richardsonLucyIter g f₀ k) :=
  rfl

/-- Identification of `Matrix.richardsonLucyIter` with `Function.iterate` of
`T.richardsonLucyStep g`. -/
theorem richardsonLucyIter_def (T : Matrix m n ℝ) (g : m → ℝ) (f₀ : n → ℝ) (k : ℕ) :
    T.richardsonLucyIter g f₀ k = (T.richardsonLucyStep g)^[k] f₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [richardsonLucyIter_succ, ih, Function.iterate_succ_apply']

/-- For a column-stochastic matrix `T`, the column-sum prefactor in `richardsonLucyAmp` is `1`. -/
theorem richardsonLucyAmp_of_mem_colStochastic [DecidableEq n] {T : Matrix n n ℝ}
    (hT : T ∈ colStochastic ℝ n) (g f : n → ℝ) (i : n) :
    T.richardsonLucyAmp g f i = ∑ j, T j i * (g j / (T *ᵥ f) j) := by
  rw [richardsonLucyAmp_apply, colMass_eq_one_of_mem_colStochastic hT i, inv_one, one_mul]

/-- Nonnegativity of the amplification factor `T.richardsonLucyAmp g f` for nonnegative `T`, `g`,
and `f`. -/
theorem richardsonLucyAmp_nonneg {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j) (hf : ∀ i, 0 ≤ f i) (i : n) :
    0 ≤ T.richardsonLucyAmp g f i := by
  rw [richardsonLucyAmp_apply]
  refine mul_nonneg (inv_nonneg.mpr (colMass_nonneg hT i)) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hT j i) (div_nonneg (hg j) (mulVec_nonneg_of_nonneg hT hf j))

/-- Nonnegativity preservation of a single Richardson–Lucy step. -/
theorem richardsonLucyStep_nonneg {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j) (hf : ∀ i, 0 ≤ f i) (i : n) :
    0 ≤ T.richardsonLucyStep g f i :=
  mul_nonneg (richardsonLucyAmp_nonneg hT hg hf i) (hf i)

/-- Nonnegativity preservation of `T.richardsonLucyIter` across all iterations `k : ℕ`. -/
theorem richardsonLucyIter_nonneg {T : Matrix m n ℝ} {g : m → ℝ} {f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j) (hf₀ : ∀ i, 0 ≤ f₀ i) (k : ℕ) (i : n) :
    0 ≤ T.richardsonLucyIter g f₀ k i := by
  induction k generalizing i with
  | zero => exact hf₀ i
  | succ k ih => exact richardsonLucyStep_nonneg hT hg ih i

/-- Strict positivity of `T.richardsonLucyAmp g f i` when `T ≥ 0`, `g ≥ 0`, `f > 0`, and column `i`
couples positively to at least one positive observation entry `g j > 0`. -/
theorem richardsonLucyAmp_pos {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j) (hf : ∀ i, 0 < f i)
    {i : n} (hsupp : ∃ j, 0 < T j i ∧ 0 < g j) :
    0 < T.richardsonLucyAmp g f i := by
  rcases hsupp with ⟨j₀, hTj₀, hgj₀⟩
  have hcol_pos : 0 < T.colMass i := (colMass_pos_iff hT i).mpr ⟨j₀, hTj₀⟩
  have hTf_pos : 0 < (T *ᵥ f) j₀ :=
    mulVec_pos_of_exists_pos hT (fun l ↦ (hf l).le) ⟨i, hTj₀, hf i⟩
  rw [richardsonLucyAmp_apply]
  refine mul_pos (inv_pos.mpr hcol_pos) (lt_of_lt_of_le (mul_pos hTj₀ (div_pos hgj₀ hTf_pos)) ?_)
  exact Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hT j i) (div_nonneg (hg j)
      (mulVec_nonneg_of_nonneg hT (fun l ↦ (hf l).le) j)))
    (Finset.mem_univ j₀)

/-- Strict positivity preservation of `T.richardsonLucyStep g f` when every column `i` couples
positively to at least one positive observation `g j > 0`. -/
theorem richardsonLucyStep_pos {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j)
    (hsupp : ∀ i, ∃ j, 0 < T j i ∧ 0 < g j) (hf : ∀ i, 0 < f i) (i : n) :
    0 < T.richardsonLucyStep g f i :=
  mul_pos (richardsonLucyAmp_pos hT hg hf (hsupp i)) (hf i)

/-- Strict positivity preservation of `T.richardsonLucyIter g f₀ k` for all `k : ℕ`. -/
theorem richardsonLucyIter_pos {T : Matrix m n ℝ} {g : m → ℝ} {f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j)
    (hsupp : ∀ i, ∃ j, 0 < T j i ∧ 0 < g j) (hf₀ : ∀ i, 0 < f₀ i) (k : ℕ) (i : n) :
    0 < T.richardsonLucyIter g f₀ k i := by
  induction k generalizing i with
  | zero => exact hf₀ i
  | succ k ih => exact richardsonLucyStep_pos hT hg hsupp ih i

/-- Active observation positivity along `T.richardsonLucyIter`: whenever every active observation
bin `j` (`g j ≠ 0`) has at least one positive row entry `0 < T j i`, `(T *ᵥ f^{(k)}) j > 0` holds
for all `k : ℕ`. -/
theorem mulVec_richardsonLucyIter_pos_of_ne_zero {T : Matrix m n ℝ} {g : m → ℝ} {f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j)
    (hsupp : ∀ i, ∃ j, 0 < T j i ∧ 0 < g j)
    (hrow : ∀ j, g j ≠ 0 → ∃ i, 0 < T j i)
    (hf₀ : ∀ i, 0 < f₀ i) (k : ℕ) {j : m} (hgj : g j ≠ 0) :
    0 < (T *ᵥ T.richardsonLucyIter g f₀ k) j := by
  rcases hrow j hgj with ⟨i₀, hTi₀⟩
  have hfk := richardsonLucyIter_pos hT hg hsupp hf₀ k
  exact mulVec_pos_of_exists_pos hT (fun i ↦ (hfk i).le) ⟨i₀, hTi₀, hfk i₀⟩

/-- Boundary zero-pinning: any coordinate with `f i = 0` remains `0` after `richardsonLucyStep`. -/
theorem richardsonLucyStep_eq_zero_of_eq_zero {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    {i : n} (hf : f i = 0) :
    T.richardsonLucyStep g f i = 0 := by
  rw [richardsonLucyStep_apply, hf, mul_zero]

/-- Boundary zero-pinning across all iterations: if `f₀ i = 0`, then
`T.richardsonLucyIter g f₀ k i = 0` for every `k : ℕ`. -/
theorem richardsonLucyIter_eq_zero_of_eq_zero {T : Matrix m n ℝ} {g : m → ℝ} {f₀ : n → ℝ}
    {i : n} (hf₀ : f₀ i = 0) (k : ℕ) :
    T.richardsonLucyIter g f₀ k i = 0 := by
  induction k with
  | zero => exact hf₀
  | succ k ih => exact richardsonLucyStep_eq_zero_of_eq_zero ih

/-- Linear homogeneity of `richardsonLucyAmp` in the observation vector `g`. -/
theorem richardsonLucyAmp_smul_left (T : Matrix m n ℝ) (c : ℝ) (g : m → ℝ) (f : n → ℝ) :
    T.richardsonLucyAmp (c • g) f = c • T.richardsonLucyAmp g f := by
  ext i
  simp only [richardsonLucyAmp_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (T.colMass i)⁻¹ * ∑ j, T j i * (c * g j / (T *ᵥ f) j)
        = (T.colMass i)⁻¹ * (c * ∑ j, T j i * (g j / (T *ᵥ f) j)) := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * ((T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j)) := by ring

/-- Inverse-scaling homogeneity of `richardsonLucyAmp` in the current iterate `f`. -/
theorem richardsonLucyAmp_smul_right (T : Matrix m n ℝ) (g : m → ℝ) (d : ℝ) (f : n → ℝ) :
    T.richardsonLucyAmp g (d • f) = d⁻¹ • T.richardsonLucyAmp g f := by
  ext i
  simp only [richardsonLucyAmp_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc
    (T.colMass i)⁻¹ * ∑ j, T j i * (g j / (d * (T *ᵥ f) j))
        = (T.colMass i)⁻¹ * (d⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j)) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_mul_eq_div_mul_one_div]; ring
    _ = d⁻¹ * ((T.colMass i)⁻¹ * ∑ j, T j i * (g j / (T *ᵥ f) j)) := by ring

/-- Positive/nonzero linear scaling of `richardsonLucyStep` in the observation vector `g`. -/
theorem richardsonLucyStep_smul_left (T : Matrix m n ℝ) (c : ℝ) (g : m → ℝ) (f : n → ℝ) :
    T.richardsonLucyStep (c • g) f = c • T.richardsonLucyStep g f := by
  ext i
  simp only [richardsonLucyStep_apply, richardsonLucyAmp_smul_left, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- Scale-forgetting invariance of `richardsonLucyStep` in the current iterate `f` for `d ≠ 0`. -/
theorem richardsonLucyStep_smul_right (T : Matrix m n ℝ) (g : m → ℝ) {d : ℝ} (hd : d ≠ 0)
    (f : n → ℝ) :
    T.richardsonLucyStep g (d • f) = T.richardsonLucyStep g f := by
  ext i
  simp only [richardsonLucyStep_apply, richardsonLucyAmp_smul_right, Pi.smul_apply, smul_eq_mul]
  calc
    d⁻¹ * T.richardsonLucyAmp g f i * (d * f i) =
        (d⁻¹ * d) * (T.richardsonLucyAmp g f i * f i) := by ring
    _ = T.richardsonLucyAmp g f i * f i := by rw [inv_mul_cancel₀ hd, one_mul]

/-- Joint scaling covariance of `richardsonLucyIter` when `g` and `f₀` are scaled by `c ≠ 0`. -/
theorem richardsonLucyIter_smul (T : Matrix m n ℝ) {c : ℝ} (hc : c ≠ 0)
    (g : m → ℝ) (f₀ : n → ℝ) (k : ℕ) :
    T.richardsonLucyIter (c • g) (c • f₀) k = c • T.richardsonLucyIter g f₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [richardsonLucyIter_succ, ih, richardsonLucyStep_smul_left,
      richardsonLucyStep_smul_right T g hc, richardsonLucyIter_succ]

/-- Operator-scaling covariance of `richardsonLucyStep` under `(c • T)` for `c ≠ 0`. -/
theorem smul_richardsonLucyStep {T : Matrix m n ℝ} {c : ℝ} (hc : c ≠ 0)
    (g : m → ℝ) (f : n → ℝ) :
    (c • T).richardsonLucyStep g f = c⁻¹ • T.richardsonLucyStep g f := by
  ext i
  rw [richardsonLucyStep_apply, richardsonLucyAmp_apply, colMass_smul]
  simp only [Matrix.smul_mulVec, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_inv]
  have hsum : ∑ j, c * T j i * (g j / (c * (T *ᵥ f) j)) =
      ∑ j, T j i * (g j / (T *ᵥ f) j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_eq_div_mul_one_div]
    calc
      c * T j i * (g j / c * (1 / (T *ᵥ f) j)) =
          (c * c⁻¹) * (T j i * (g j / (T *ᵥ f) j)) := by ring
      _ = T j i * (g j / (T *ᵥ f) j) := by rw [mul_inv_cancel₀ hc, one_mul]
  rw [hsum, richardsonLucyStep_apply, richardsonLucyAmp_apply]; ring

/-- **Weighted mass conservation**: if every column sum `T.colMass i` is nonzero and every active
observation `g j ≠ 0` has `(T *ᵥ f) j ≠ 0`, then the `T.colMass`-weighted sum of
`T.richardsonLucyStep g f` equals the total observation mass `∑ j, g j`. -/
theorem sum_colMass_mul_richardsonLucyStep {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hcol : ∀ i, T.colMass i ≠ 0) (hobs : ∀ j, g j ≠ 0 → (T *ᵥ f) j ≠ 0) :
    ∑ i, T.colMass i * T.richardsonLucyStep g f i = ∑ j, g j := by
  calc
    ∑ i, T.colMass i * T.richardsonLucyStep g f i
        = ∑ i, T.colMass i * ((T.colMass i)⁻¹ * (∑ j, T j i * (g j / (T *ᵥ f) j)) * f i) := rfl
    _ = ∑ i, (∑ j, T j i * (g j / (T *ᵥ f) j)) * f i :=
        Finset.sum_congr rfl fun i _ ↦ by have hi := hcol i; field_simp [hi]
    _ = ∑ j, (g j / (T *ᵥ f) j) * ∑ i, T j i * f i := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j, g j := Finset.sum_congr rfl fun j _ ↦ by
        change (g j / (T *ᵥ f) j) * (T *ᵥ f) j = g j
        by_cases hgj : g j = 0
        · simp [hgj]
        · exact div_mul_cancel₀ (g j) (hobs j hgj)

/-- Unweighted mass conservation of `richardsonLucyStep` for a column-stochastic matrix `T`. -/
theorem sum_richardsonLucyStep_of_mem_colStochastic [DecidableEq n] {T : Matrix n n ℝ}
    {g f : n → ℝ} (hT : T ∈ colStochastic ℝ n) (hobs : ∀ j, g j ≠ 0 → (T *ᵥ f) j ≠ 0) :
    ∑ i, T.richardsonLucyStep g f i = ∑ j, g j := by
  have hcol1 : ∀ i, T.colMass i = 1 := colMass_eq_one_of_mem_colStochastic hT
  have hmass := sum_colMass_mul_richardsonLucyStep (fun i ↦ by rw [hcol1 i]; exact one_ne_zero) hobs
  simpa only [hcol1, one_mul] using hmass

/-- Weighted mass conservation along `richardsonLucyIter` at step `k + 1` under positivity of `f₀`
and active row/column coupling. -/
theorem sum_colMass_mul_richardsonLucyIter_succ {T : Matrix m n ℝ} {g : m → ℝ} {f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hg : ∀ j, 0 ≤ g j)
    (hsupp : ∀ i, ∃ j, 0 < T j i ∧ 0 < g j)
    (hrow : ∀ j, g j ≠ 0 → ∃ i, 0 < T j i)
    (hf₀ : ∀ i, 0 < f₀ i) (k : ℕ) :
    ∑ i, T.colMass i * T.richardsonLucyIter g f₀ (k + 1) i = ∑ j, g j := by
  rw [richardsonLucyIter_succ]
  refine sum_colMass_mul_richardsonLucyStep
    (fun i ↦ ((colMass_pos_iff hT i).mpr (let ⟨j, hj, _⟩ := hsupp i; ⟨j, hj⟩)).ne')
    (fun j hgj ↦ (mulVec_richardsonLucyIter_pos_of_ne_zero hT hg hsupp hrow hf₀ k hgj).ne')

/-- Unweighted mass conservation along `richardsonLucyIter` at step `k + 1` for a column-stochastic
matrix `T`. -/
theorem sum_richardsonLucyIter_succ_of_mem_colStochastic [DecidableEq n] {T : Matrix n n ℝ}
    {g f₀ : n → ℝ} {k : ℕ} (hT : T ∈ colStochastic ℝ n)
    (hobs : ∀ j, g j ≠ 0 → (T *ᵥ T.richardsonLucyIter g f₀ k) j ≠ 0) :
    ∑ i, T.richardsonLucyIter g f₀ (k + 1) i = ∑ j, g j := by
  rw [richardsonLucyIter_succ]
  exact sum_richardsonLucyStep_of_mem_colStochastic hT hobs

end OperatorsAndInvariants

/-! ### 2. Exact Solutions, Fixed Points, and Null-Space Persistence -/

section FixedPointsAndKernel

variable {m n : Type*} [Fintype m] [Fintype n]

/-- At any exact solution `T *ᵥ f = g` whose nonzero matrix entries lie in active observation rows
(`T j i ≠ 0 → g j ≠ 0`), the amplification vector equals the all-ones vector `fun _ ↦ 1`. -/
theorem richardsonLucyAmp_eq_one_of_mulVec_eq {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hsol : T *ᵥ f = g) (hcol : ∀ i, T.colMass i ≠ 0)
    (hact : ∀ j i, T j i ≠ 0 → g j ≠ 0) :
    T.richardsonLucyAmp g f = fun _ ↦ 1 := by
  ext i
  rw [richardsonLucyAmp_apply, hsol]
  have hsum : ∑ j, T j i * (g j / g j) = T.colMass i := by
    rw [colMass_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hTji : T j i = 0
    · simp [hTji]
    · rw [div_self (hact j i hTji), mul_one]
  rw [hsum, inv_mul_cancel₀ (hcol i)]

/-- Every exact solution `T *ᵥ f = g` satisfying `∀ i, T.colMass i ≠ 0` and
`∀ j i, T j i ≠ 0 → g j ≠ 0` is a fixed point of `T.richardsonLucyStep g`. -/
theorem richardsonLucyStep_eq_self_of_mulVec_eq {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hsol : T *ᵥ f = g) (hcol : ∀ i, T.colMass i ≠ 0)
    (hact : ∀ j i, T j i ≠ 0 → g j ≠ 0) :
    T.richardsonLucyStep g f = f := by
  ext i
  rw [richardsonLucyStep_apply, richardsonLucyAmp_eq_one_of_mulVec_eq hsol hcol hact, one_mul]

/-- Every exact solution `T *ᵥ f = g` satisfying `∀ i, T.colMass i ≠ 0` and
`∀ j i, T j i ≠ 0 → g j ≠ 0` remains stationary across all iterations `k : ℕ`. -/
theorem richardsonLucyIter_eq_self_of_mulVec_eq {T : Matrix m n ℝ} {g : m → ℝ} {f : n → ℝ}
    (hsol : T *ᵥ f = g) (hcol : ∀ i, T.colMass i ≠ 0)
    (hact : ∀ j i, T j i ≠ 0 → g j ≠ 0) (k : ℕ) :
    T.richardsonLucyIter g f k = f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [richardsonLucyIter_succ, ih, richardsonLucyStep_eq_self_of_mulVec_eq hsol hcol hact]

/-- **Null-space persistence**: if `T *ᵥ F = g`, `∀ i, T.colMass i ≠ 0`, `∀ j, g j ≠ 0`, and
`T *ᵥ w = 0`, then `T.richardsonLucyIter g (F + w) k = F + w` for all `k : ℕ`. -/
theorem richardsonLucyIter_add_of_mulVec_eq_zero {T : Matrix m n ℝ} {g : m → ℝ} {F w : n → ℝ}
    (hF : T *ᵥ F = g) (hcol : ∀ i, T.colMass i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hw : T *ᵥ w = 0) (k : ℕ) :
    T.richardsonLucyIter g (F + w) k = F + w := by
  have hsol : T *ᵥ (F + w) = g := by rw [Matrix.mulVec_add, hF, hw, add_zero]
  exact richardsonLucyIter_eq_self_of_mulVec_eq hsol hcol (fun j _ _ ↦ hg j) k

end FixedPointsAndKernel

/-! ### 3. Csiszár $I$-Divergence Descent and Global Convergence Theory -/

section CsiszarDiv

/-- Coordinatewise Csiszár $I$-divergence summand
`(if 0 < a then a * log (a / b) - a else 0) + b`. -/
private noncomputable def csiszarTerm (a b : ℝ) : ℝ :=
  (if 0 < a then a * Real.log (a / b) - a else 0) + b

private lemma csiszarTerm_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    csiszarTerm a b = a * Real.log (a / b) - a + b := by
  simp [csiszarTerm, ha]

private lemma csiszarTerm_eq_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    csiszarTerm a b = a * Real.log (a / b) - a + b := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp [csiszarTerm]
  · exact csiszarTerm_of_pos hpos b

private lemma csiszarTerm_eq_mul_klFun {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    csiszarTerm a b = b * InformationTheory.klFun (a / b) := by
  rw [csiszarTerm_eq_of_nonneg ha b, InformationTheory.klFun_apply]
  have hb0 : b ≠ 0 := hb.ne'
  field_simp [hb0]; ring

private lemma csiszarTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    0 ≤ csiszarTerm a b := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simpa [csiszarTerm] using hb
  · rw [csiszarTerm_eq_mul_klFun ha (hab hpos)]
    exact mul_nonneg hb (InformationTheory.klFun_nonneg (div_nonneg ha hb))

private lemma csiszarTerm_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) :
    csiszarTerm a b = 0 ↔ a = b := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp [csiszarTerm, eq_comm]
  · have hb_pos : 0 < b := hab hpos
    rw [csiszarTerm_eq_mul_klFun ha hb_pos, mul_eq_zero, or_iff_right hb_pos.ne',
      InformationTheory.klFun_eq_zero_iff (div_nonneg ha hb), div_eq_one_iff_eq hb_pos.ne']

private lemma tendsto_one_of_sub_one_sub_log_tendsto_zero {r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k)
    (hlim : Tendsto (fun k ↦ r k - 1 - Real.log (r k)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 1) := by
  let ψ : ℝ → ℝ := fun t ↦ t - 1 - Real.log t
  have hconv : ConvexOn ℝ (Set.Ioi 0) ψ := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
    simp only [ψ, smul_eq_mul] at hlog ⊢
    linarith
  have hψ_nonneg : ∀ {t : ℝ}, 0 < t → 0 ≤ ψ t := fun {t} ht ↦ by
    have hlog := Real.log_le_sub_one_of_pos ht; dsimp [ψ]; linarith
  have hψ_pos : ∀ {t : ℝ}, 0 < t → t ≠ 1 → 0 < ψ t := fun {t} ht hne ↦ by
    have hkl : ψ t = t * InformationTheory.klFun (1 / t) := by
      rw [InformationTheory.klFun_apply, one_div, Real.log_inv]
      have ht0 : t ≠ 0 := ht.ne'; dsimp [ψ]; field_simp [ht0]; ring
    rw [hkl]
    refine mul_pos ht (lt_of_le_of_ne (InformationTheory.klFun_nonneg (by positivity)) fun h0 ↦ ?_)
    have h1 := (InformationTheory.klFun_eq_zero_iff (by positivity)).mp h0.symm
    exact hne ((div_eq_one_iff_eq ht.ne').mp h1).symm
  have hψ_one : ψ 1 = 0 := by simp [ψ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let η : ℝ := min (ψ (1 - δ)) (ψ (1 + δ))
  have hη_pos : 0 < η :=
    lt_min (hψ_pos (by linarith) (by linarith)) (hψ_pos (by linarith) (by linarith))
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim η hη_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_lt : ψ (r k) < η := by
    have hdist := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hψ_nonneg (hr k))] at hdist
  rw [Real.dist_eq]
  suffices habs : |r k - 1| < δ from lt_of_lt_of_le habs (min_le_left _ _)
  by_contra! hge
  rcases le_or_gt (1 + δ) (r k) with hhi | hhi
  · set θ : ℝ := δ / (r k - 1)
    have hrk1 : 0 < r k - 1 := by linarith
    have hθ1 : θ ≤ 1 := (div_le_one hrk1).mpr (by linarith)
    have hcomb : (1 - θ) * 1 + θ * r k = 1 + δ := by dsimp [θ]; field_simp [hrk1.ne']; ring
    have hjensen := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (hr k)
      (sub_nonneg.mpr hθ1) (div_nonneg hδ_pos.le hrk1.le) (by ring)
    simp only [smul_eq_mul, hψ_one, mul_zero, zero_add] at hjensen
    rw [hcomb] at hjensen
    exact not_lt_of_ge ((min_le_right _ _).trans
      (hjensen.trans (mul_le_of_le_one_left (hψ_nonneg (hr k)) hθ1))) hk_lt
  · have hlo : r k ≤ 1 - δ := by
      rcases le_or_gt (r k - 1) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg] at hge; linarith
      · rw [abs_of_pos hpos] at hge; linarith
    set θ : ℝ := δ / (1 - r k)
    have h1rk : 0 < 1 - r k := by linarith
    have hθ1 : θ ≤ 1 := (div_le_one h1rk).mpr (by linarith)
    have hcomb : (1 - θ) * 1 + θ * r k = 1 - δ := by dsimp [θ]; field_simp [h1rk.ne']; ring
    have hjensen := hconv.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (hr k)
      (sub_nonneg.mpr hθ1) (div_nonneg hδ_pos.le h1rk.le) (by ring)
    simp only [smul_eq_mul, hψ_one, mul_zero, zero_add] at hjensen
    rw [hcomb] at hjensen
    exact not_lt_of_ge ((min_le_left _ _).trans
      (hjensen.trans (mul_le_of_le_one_left (hψ_nonneg (hr k)) hθ1))) hk_lt

private lemma tendsto_of_tendsto_csiszarTerm_zero {a : ℝ} {b : ℕ → ℝ}
    (ha : 0 ≤ a) (hab : ∀ k, 0 < a → 0 < b k)
    (hlim : Tendsto (fun k ↦ csiszarTerm a (b k)) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [csiszarTerm] using hlim
  · have hb_pos : ∀ k, 0 < b k := fun k ↦ hab k ha_pos
    let r : ℕ → ℝ := fun k ↦ b k / a
    have hterm_eq : ∀ k, csiszarTerm a (b k) = a * (r k - 1 - Real.log (r k)) := fun k ↦ by
      rw [csiszarTerm_of_pos ha_pos, show a / b k = (r k)⁻¹ by dsimp [r]; rw [inv_div],
        Real.log_inv]
      dsimp [r]; have ha0 : a ≠ 0 := ha_pos.ne'; field_simp [ha0]; ring
    have hr_lim : Tendsto (fun k ↦ r k - 1 - Real.log (r k)) atTop (𝓝 0) := by
      have hmul := hlim.const_mul a⁻¹
      simp only [hterm_eq, mul_zero] at hmul
      exact hmul.congr fun k ↦ by rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
    have hr1 := tendsto_one_of_sub_one_sub_log_tendsto_zero
      (fun k ↦ div_pos (hb_pos k) ha_pos) hr_lim
    have hmul_a : Tendsto (fun k ↦ a * r k) atTop (𝓝 a) := by
      simpa only [mul_one] using hr1.const_mul a
    exact hmul_a.congr fun k ↦ mul_div_cancel₀ (b k) ha_pos.ne'

/-- Finite-dimensional Csiszár $I$-divergence (generalized Kullback–Leibler divergence)
`∑ i, ((if 0 < u i then u i * Real.log (u i / v i) - u i else 0) + v i)`. -/
noncomputable def csiszarDiv {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, ((if 0 < u i then u i * Real.log (u i / v i) - u i else 0) + v i)

/-- Definitional expansion of `Matrix.csiszarDiv`. -/
theorem csiszarDiv_def {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    csiszarDiv u v = ∑ i, ((if 0 < u i then u i * Real.log (u i / v i) - u i else 0) + v i) :=
  rfl

/-- At `u = 0`, `csiszarDiv 0 v` reduces unconditionally to the coordinate sum `∑ i, v i`. -/
@[simp, grind =]
theorem csiszarDiv_zero_left {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    csiszarDiv 0 v = ∑ i, v i := by
  simp [csiszarDiv_def]

/-- Self-divergence vanishes on every nonnegative vector `u ≥ 0`. -/
theorem csiszarDiv_self {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    csiszarDiv u u = 0 := by
  rw [csiszarDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hu i) with h0 | hpos
  · simp [← h0]
  · simp [hpos, div_self hpos.ne']

/-- Nonnegativity of `Matrix.csiszarDiv u v` for nonnegative `u, v` with `0 < u i → 0 < v i`. -/
theorem csiszarDiv_nonneg {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (huv : ∀ i, 0 < u i → 0 < v i) :
    0 ≤ csiszarDiv u v :=
  Finset.sum_nonneg fun i _ ↦ csiszarTerm_nonneg (hu i) (hv i) (huv i)

/-- Definiteness of `Matrix.csiszarDiv`: under `u ≥ 0`, `v ≥ 0`, and `0 < u i → 0 < v i`,
`csiszarDiv u v = 0 ↔ u = v`. -/
theorem csiszarDiv_eq_zero_iff {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (huv : ∀ i, 0 < u i → 0 < v i) :
    csiszarDiv u v = 0 ↔ u = v := by
  change (∑ i, csiszarTerm (u i) (v i)) = 0 ↔ u = v
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ csiszarTerm_nonneg (hu i) (hv i) (huv i)),
    funext_iff]
  exact forall_congr' fun i ↦ by
    simpa only [Finset.mem_univ, forall_true_left] using
      csiszarTerm_eq_zero_iff (hu i) (hv i) (huv i)

/-- Sequential convergence criterion for `Matrix.csiszarDiv`: if `u ≥ 0`, `v k ≥ 0`,
`0 < u i → 0 < v k i`, and `csiszarDiv u (v k) → 0`, then `v k → u` coordinatewise. -/
theorem tendsto_of_tendsto_csiszarDiv_zero {ι : Type*} [Fintype ι] {u : ι → ℝ} {v : ℕ → ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ k i, 0 ≤ v k i) (huv : ∀ k i, 0 < u i → 0 < v k i)
    (hconv : Tendsto (fun k ↦ csiszarDiv u (v k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 u) := by
  rw [tendsto_pi_nhds]
  intro i
  have hterm_lim : Tendsto (fun k ↦ csiszarTerm (u i) (v k i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun k ↦ csiszarTerm_nonneg (hu i) (hv k i) (huv k i))
      (fun k ↦ Finset.single_le_sum (fun l _ ↦ csiszarTerm_nonneg (hu l) (hv k l) (huv k l))
        (Finset.mem_univ i))
  exact tendsto_of_tendsto_csiszarTerm_zero (hu i) (fun k ↦ huv k i) hterm_lim

end CsiszarDiv

/-- Support-positivity forward transfer: for `T ≥ 0`, `F ≥ 0`, `f ≥ 0`, and
`∀ i, 0 < F i → 0 < f i`, every bin `j` with `0 < (T *ᵥ F) j` also has `0 < (T *ᵥ f) j`. -/
theorem mulVec_pos_of_mulVec_pos_of_supp {m n : Type*} [Fintype n] {T : Matrix m n ℝ} {F f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hF : ∀ i, 0 ≤ F i) (hf_nn : ∀ i, 0 ≤ f i)
    (hf_supp : ∀ i, 0 < F i → 0 < f i) {j : m} (hTFj : 0 < (T *ᵥ F) j) :
    0 < (T *ᵥ f) j := by
  have hex : ∃ i, 0 < T j i ∧ 0 < F i := by
    by_contra! hall
    have hzero : (T *ᵥ F) j = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases eq_or_lt_of_le (hT j i) with h0 | hTi
      · simp [← h0]
      · simp [le_antisymm (hall i hTi) (hF i)]
    linarith
  rcases hex with ⟨i₀, hTi₀, hFi₀⟩
  exact mulVec_pos_of_exists_pos hT hf_nn ⟨i₀, hTi₀, hf_supp i₀ hFi₀⟩

section CsiszarDescentAndConvergence

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Support-positivity invariance of `richardsonLucyStep` for consistent nonnegative data
`g = T *ᵥ F`: if `0 < F i`, then `0 < T.richardsonLucyStep (T *ᵥ F) f i`. -/
theorem richardsonLucyStep_pos_of_pos_target {T : Matrix m n ℝ} {F f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_supp : ∀ i, 0 < F i → 0 < f i) {i : n} (hFi : 0 < F i) :
    0 < T.richardsonLucyStep (T *ᵥ F) f i := by
  obtain ⟨j₀, hTj₀⟩ := (colMass_pos_iff hT i).mp (hcol i)
  have hg_nn : ∀ j, 0 ≤ (T *ᵥ F) j := mulVec_nonneg_of_nonneg hT hF
  have hg_pos : 0 < (T *ᵥ F) j₀ := mulVec_pos_of_exists_pos hT hF ⟨i, hTj₀, hFi⟩
  have hTf_pos : 0 < (T *ᵥ f) j₀ := mulVec_pos_of_mulVec_pos_of_supp hT hF hf_nn hf_supp hg_pos
  have hamp_pos : 0 < T.richardsonLucyAmp (T *ᵥ F) f i := by
    rw [richardsonLucyAmp_apply]
    refine mul_pos (inv_pos.mpr (hcol i))
      (lt_of_lt_of_le (mul_pos hTj₀ (div_pos hg_pos hTf_pos)) ?_)
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hT j i) (div_nonneg (hg_nn j) (mulVec_nonneg_of_nonneg hT hf_nn j)))
      (Finset.mem_univ j₀)
  exact mul_pos hamp_pos (hf_supp i hFi)

/-- Support-positivity invariance of `richardsonLucyIter (T *ᵥ F) f₀ k` across all `k : ℕ`:
every coordinate with `0 < F i` stays strictly positive for all iterations, even when boundary
coordinates outside `supp(F)` vanish. -/
theorem richardsonLucyIter_pos_of_pos_target {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i)
    (k : ℕ) {i : n} (hFi : 0 < F i) :
    0 < T.richardsonLucyIter (T *ᵥ F) f₀ k i := by
  induction k generalizing i with
  | zero => exact hf₀_supp i hFi
  | succ k ih =>
    exact richardsonLucyStep_pos_of_pos_target hT hcol hF
      (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k)
      (fun l hFl ↦ ih hFl) hFi

/-- Weighted mass conservation along `richardsonLucyIter (T *ᵥ F) f₀ (k + 1)` under the
support-positivity invariant `(∀ i, 0 ≤ f₀ i) ∧ (∀ i, 0 < F i → 0 < f₀ i)`. -/
theorem sum_colMass_mul_richardsonLucyIter_succ_of_consistent {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) (k : ℕ) :
    ∑ i, T.colMass i * T.richardsonLucyIter (T *ᵥ F) f₀ (k + 1) i = ∑ j, (T *ᵥ F) j := by
  rw [richardsonLucyIter_succ]
  have hfk_nn := richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k
  have hfk_supp : ∀ i, 0 < F i → 0 < T.richardsonLucyIter (T *ᵥ F) f₀ k i :=
    fun _ hFi ↦ richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp k hFi
  refine sum_colMass_mul_richardsonLucyStep (fun i ↦ (hcol i).ne') fun j hgj ↦ ?_
  have hg_pos : 0 < (T *ᵥ F) j :=
    lt_of_le_of_ne (mulVec_nonneg_of_nonneg hT hF j) (Ne.symm hgj)
  exact (mulVec_pos_of_mulVec_pos_of_supp hT hF hfk_nn hfk_supp hg_pos).ne'

/-- **Csiszár–Tusnády Lyapunov Descent Inequality**: for any nonnegative matrix `T` with strictly
positive column sums, any target `F ≥ 0`, and any iterate `f ≥ 0` positive on `{i | 0 < F i}`,
one step of Richardson–Lucy decreases the `T.colMass`-weighted Csiszár divergence to `F` by at least
the forward-image divergence `csiszarDiv (T *ᵥ F) (T *ᵥ f)`. -/
theorem csiszarDiv_mulVec_le_sub_richardsonLucyStep {T : Matrix m n ℝ} {F f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_supp : ∀ i, 0 < F i → 0 < f i) :
    csiszarDiv (T *ᵥ F) (T *ᵥ f) ≤
      csiszarDiv (fun i ↦ T.colMass i * F i) (fun i ↦ T.colMass i * f i) -
        csiszarDiv (fun i ↦ T.colMass i * F i)
          (fun i ↦ T.colMass i * T.richardsonLucyStep (T *ᵥ F) f i) := by
  classical
  set g : m → ℝ := T *ᵥ F
  set q : n → ℝ := T.colMass
  set amp : n → ℝ := T.richardsonLucyAmp g f
  set f' : n → ℝ := T.richardsonLucyStep g f
  have hg_nn : ∀ j, 0 ≤ g j := mulVec_nonneg_of_nonneg hT hF
  have hobs_pos : ∀ {j : m}, 0 < g j → 0 < (T *ᵥ f) j :=
    fun hj ↦ mulVec_pos_of_mulVec_pos_of_supp hT hF hf_nn hf_supp hj
  have hmass_f' : ∑ i, q i * f' i = ∑ j, g j :=
    sum_colMass_mul_richardsonLucyStep (fun i ↦ (hcol i).ne') fun j hgj ↦
      (hobs_pos (lt_of_le_of_ne (hg_nn j) (Ne.symm hgj))).ne'
  have hmass_f : ∑ i, q i * f i = ∑ j, (T *ᵥ f) j := sum_colMass_mul_eq_sum_mulVec T f
  have hterm_diff : ∀ i : n,
      csiszarTerm (q i * F i) (q i * f i) - csiszarTerm (q i * F i) (q i * f' i) =
        q i * F i * Real.log (amp i) + q i * f i - q i * f' i := by
    intro i
    rcases eq_or_lt_of_le (hF i) with hFi0 | hFi_pos
    · simp [← hFi0, csiszarTerm]
    · have hqFi_pos : 0 < q i * F i := mul_pos (hcol i) hFi_pos
      have hfi_pos : 0 < f i := hf_supp i hFi_pos
      have hf'i_pos : 0 < f' i :=
        richardsonLucyStep_pos_of_pos_target hT hcol hF hf_nn hf_supp hFi_pos
      have hamp_pos : 0 < amp i := pos_of_mul_pos_left hf'i_pos hfi_pos.le
      rw [csiszarTerm_of_pos hqFi_pos, csiszarTerm_of_pos hqFi_pos,
        mul_div_mul_left (F i) (f i) (hcol i).ne', mul_div_mul_left (F i) (f' i) (hcol i).ne']
      have hlog : Real.log (F i / f i) - Real.log (F i / (amp i * f i)) = Real.log (amp i) := by
        rw [Real.log_div hFi_pos.ne' hfi_pos.ne',
          Real.log_div hFi_pos.ne' (mul_pos hamp_pos hfi_pos).ne',
          Real.log_mul hamp_pos.ne' hfi_pos.ne']; ring
      change q i * F i * Real.log (F i / f i) - q i * F i + q i * f i -
          (q i * F i * Real.log (F i / (amp i * f i)) - q i * F i + q i * f' i) = _
      linear_combination q i * F i * hlog
  have hjensen_coord : ∀ i : n,
      ∑ j, T j i * F i * Real.log (g j / (T *ᵥ f) j) ≤ q i * F i * Real.log (amp i) := by
    intro i
    rcases eq_or_lt_of_le (hF i) with hFi0 | hFi_pos
    · simp [← hFi0]
    · let S : Finset m := Finset.univ.filter fun j : m ↦ 0 < T j i
      have hT_zero_off : ∀ j ∉ S, T j i = 0 := fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact le_antisymm hj (hT j i)
      have hw_nonneg : ∀ j ∈ S, 0 ≤ T j i / q i := fun j _ ↦ div_nonneg (hT j i) (hcol i).le
      have hw_sum : ∑ j ∈ S, T j i / q i = 1 := by
        rw [← Finset.sum_div, show ∑ j ∈ S, T j i = q i by
          rw [show q i = ∑ j, T j i from rfl]
          exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hT_zero_off j hj,
          div_self (hcol i).ne']
      have hz_pos : ∀ j ∈ S, g j / (T *ᵥ f) j ∈ Set.Ioi 0 := fun j hj ↦ by
        have hgj_pos := mulVec_pos_of_exists_pos hT hF ⟨i, (Finset.mem_filter.mp hj).2, hFi_pos⟩
        exact div_pos hgj_pos (hobs_pos hgj_pos)
      have hamp_eq : ∑ j ∈ S, (T j i / q i) • (g j / (T *ᵥ f) j) = amp i := by
        have hfull : ∑ j ∈ S, (T j i / q i) * (g j / (T *ᵥ f) j) =
            ∑ j, (T j i / q i) * (g j / (T *ᵥ f) j) :=
          Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hT_zero_off j hj]
        simp only [smul_eq_mul, hfull, amp, richardsonLucyAmp_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [q]; ring
      have hjen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nonneg hw_sum hz_pos
      rw [hamp_eq] at hjen
      simp only [smul_eq_mul] at hjen
      rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hT_zero_off j hj]] at hjen
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hjen (mul_pos (hcol i) hFi_pos).le)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by have hqi0 : q i ≠ 0 := (hcol i).ne'; field_simp [hqi0]
  have hsum_jensen :
      ∑ j, g j * Real.log (g j / (T *ᵥ f) j) ≤ ∑ i, q i * F i * Real.log (amp i) := by
    calc
      ∑ j, g j * Real.log (g j / (T *ᵥ f) j)
          = ∑ i, ∑ j, T j i * F i * Real.log (g j / (T *ᵥ f) j) := by
              change ∑ j, (∑ i, T j i * F i) * Real.log (g j / (T *ᵥ f) j) = _
              simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ i, q i * F i * Real.log (amp i) := Finset.sum_le_sum fun i _ ↦ hjensen_coord i
  have hdiv_g : csiszarDiv g (T *ᵥ f) =
      (∑ j, g j * Real.log (g j / (T *ᵥ f) j)) - (∑ j, g j) + ∑ j, (T *ᵥ f) j := by
    change (∑ j, csiszarTerm (g j) ((T *ᵥ f) j)) = _
    simp_rw [fun j ↦ csiszarTerm_eq_of_nonneg (hg_nn j) ((T *ᵥ f) j), Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  have hdiv_diff :
      csiszarDiv (fun i ↦ q i * F i) (fun i ↦ q i * f i) -
          csiszarDiv (fun i ↦ q i * F i) (fun i ↦ q i * f' i) =
        (∑ i, q i * F i * Real.log (amp i)) + (∑ j, (T *ᵥ f) j) - ∑ j, g j := by
    change (∑ i, csiszarTerm (q i * F i) (q i * f i)) -
        (∑ i, csiszarTerm (q i * F i) (q i * f' i)) = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm_diff, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmass_f, hmass_f']
  linarith

/-- One Richardson–Lucy step for consistent data `g = T *ᵥ F` monotonically decreases the
`T.colMass`-weighted Csiszár divergence to `F`. -/
theorem csiszarDiv_richardsonLucyStep_le {T : Matrix m n ℝ} {F f : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf_nn : ∀ i, 0 ≤ f i) (hf_supp : ∀ i, 0 < F i → 0 < f i) :
    csiszarDiv (fun i ↦ T.colMass i * F i)
        (fun i ↦ T.colMass i * T.richardsonLucyStep (T *ᵥ F) f i) ≤
      csiszarDiv (fun i ↦ T.colMass i * F i) (fun i ↦ T.colMass i * f i) := by
  have hdesc := csiszarDiv_mulVec_le_sub_richardsonLucyStep hT hcol hF hf_nn hf_supp
  have hnn : 0 ≤ csiszarDiv (T *ᵥ F) (T *ᵥ f) :=
    csiszarDiv_nonneg (mulVec_nonneg_of_nonneg hT hF) (mulVec_nonneg_of_nonneg hT hf_nn)
      fun _ hj ↦ mulVec_pos_of_mulVec_pos_of_supp hT hF hf_nn hf_supp hj
  linarith

/-- Monotone nonincrease of the `T.colMass`-weighted Csiszár Lyapunov functional along
`richardsonLucyIter (T *ᵥ F) f₀`. -/
theorem antitone_csiszarDiv_richardsonLucyIter {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) :
    Antitone (fun k ↦ csiszarDiv (fun i ↦ T.colMass i * F i)
      (fun i ↦ T.colMass i * T.richardsonLucyIter (T *ᵥ F) f₀ k i)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [richardsonLucyIter_succ]
  exact csiszarDiv_richardsonLucyStep_le hT hcol hF
    (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k)
    (fun _ hFi ↦ richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp k hFi)

/-- Telescoping finite-sum bound on cumulative forward-image Csiszár divergences along
`richardsonLucyIter (T *ᵥ F) f₀`. -/
theorem sum_range_csiszarDiv_mulVec_richardsonLucyIter_le {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) (N : ℕ) :
    ∑ k ∈ Finset.range N, csiszarDiv (T *ᵥ F) (T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k) ≤
      csiszarDiv (fun i ↦ T.colMass i * F i) (fun i ↦ T.colMass i * f₀ i) := by
  let L : ℕ → ℝ := fun k ↦ csiszarDiv (fun i ↦ T.colMass i * F i)
    (fun i ↦ T.colMass i * T.richardsonLucyIter (T *ᵥ F) f₀ k i)
  have htele : ∑ k ∈ Finset.range N,
      csiszarDiv (T *ᵥ F) (T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k) ≤ L 0 - L N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep : csiszarDiv (T *ᵥ F) (T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ N) ≤
          L N - L (N + 1) := by
        simpa only [L, richardsonLucyIter_succ] using
          csiszarDiv_mulVec_le_sub_richardsonLucyStep hT hcol hF
            (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn N)
            (fun _ hFi ↦ richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp N hFi)
      linarith
  have hLN_nn : 0 ≤ L N := by
    refine csiszarDiv_nonneg (fun i ↦ mul_nonneg (hcol i).le (hF i))
      (fun i ↦ mul_nonneg (hcol i).le
        (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn N i))
      fun i hqFi ↦ mul_pos (hcol i) (richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp
        N (pos_of_mul_pos_right hqFi (hcol i).le))
  have hL0 : L 0 = csiszarDiv (fun i ↦ T.colMass i * F i) (fun i ↦ T.colMass i * f₀ i) := rfl
  linarith

/-- Decay of the forward-image Csiszár divergence `csiszarDiv (T *ᵥ F) (T *ᵥ f^{(k)}) → 0` as
`k → ∞`. -/
theorem tendsto_csiszarDiv_mulVec_richardsonLucyIter {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) :
    Tendsto (fun k ↦ csiszarDiv (T *ᵥ F) (T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k))
      atTop (𝓝 0) := by
  have hd_nn : ∀ k, 0 ≤ csiszarDiv (T *ᵥ F) (T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k) := fun k ↦
    csiszarDiv_nonneg (mulVec_nonneg_of_nonneg hT hF)
      (mulVec_nonneg_of_nonneg hT
        (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k))
      fun _ hj ↦ mulVec_pos_of_mulVec_pos_of_supp hT hF
        (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k)
        (fun _ hFi ↦ richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp k hFi) hj
  have hsum := summable_of_sum_range_le hd_nn
    (sum_range_csiszarDiv_mulVec_richardsonLucyIter_le hT hcol hF hf₀_nn hf₀_supp)
  exact hsum.tendsto_atTop_zero

/-- **Forward-image convergence of Richardson–Lucy**: for any `T ≥ 0` with `∀ i, 0 < T.colMass i`,
any `F ≥ 0`, and any `f₀ ≥ 0` positive on `{i | 0 < F i}`, the forward images
`T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k` converge to `T *ᵥ F`. -/
theorem tendsto_mulVec_richardsonLucyIter {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) :
    Tendsto (fun k ↦ T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k) atTop (𝓝 (T *ᵥ F)) :=
  tendsto_of_tendsto_csiszarDiv_zero (mulVec_nonneg_of_nonneg hT hF)
    (fun k ↦ mulVec_nonneg_of_nonneg hT
      (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k))
    (fun k _ hj ↦ mulVec_pos_of_mulVec_pos_of_supp hT hF
      (richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn k)
      (fun _ hFi ↦ richardsonLucyIter_pos_of_pos_target hT hcol hF hf₀_nn hf₀_supp k hFi) hj)
    (tendsto_csiszarDiv_mulVec_richardsonLucyIter hT hcol hF hf₀_nn hf₀_supp)

/-- Forward-image convergence of Richardson–Lucy from any strictly positive initialization
`∀ i, 0 < f₀ i`. -/
theorem tendsto_mulVec_richardsonLucyIter_of_pos {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀ : ∀ i, 0 < f₀ i) :
    Tendsto (fun k ↦ T *ᵥ T.richardsonLucyIter (T *ᵥ F) f₀ k) atTop (𝓝 (T *ᵥ F)) :=
  tendsto_mulVec_richardsonLucyIter hT hcol hF (fun i ↦ (hf₀ i).le) (fun i _ ↦ hf₀ i)

/-- **Solution-set cluster convergence of Richardson–Lucy**: without uniqueness assumptions, the
iterates `T.richardsonLucyIter (T *ᵥ F) f₀ k` are precompact and converge to the nonnegative fiber
`{f : n → ℝ | (∀ i, 0 ≤ f i) ∧ T *ᵥ f = T *ᵥ F}` in the neighborhood-set filter `𝓝ˢ`. -/
theorem tendsto_nhdsSet_richardsonLucyIter {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i) :
    Tendsto (T.richardsonLucyIter (T *ᵥ F) f₀) atTop
      (𝓝ˢ {f : n → ℝ | (∀ i, 0 ≤ f i) ∧ T *ᵥ f = T *ᵥ F}) := by
  let M : ℝ := ∑ j, (T *ᵥ F) j
  let K : Set (n → ℝ) := Set.pi Set.univ fun i : n ↦ Set.Icc 0 (M / T.colMass i)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ᶠ k in atTop, T.richardsonLucyIter (T *ᵥ F) f₀ k ∈ K := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    intro i _
    have hnn := richardsonLucyIter_nonneg hT (mulVec_nonneg_of_nonneg hT hF) hf₀_nn (m₀ + 1)
    refine ⟨hnn i, ?_⟩
    rw [le_div_iff₀ (hcol i), mul_comm]
    dsimp only [M]
    rw [← sum_colMass_mul_richardsonLucyIter_succ_of_consistent hT hcol hF hf₀_nn hf₀_supp m₀]
    exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (hcol l).le (hnn l)) (Finset.mem_univ i)
  refine hK.tendsto_nhdsSet_of_mapClusterPt hmem fun x hx hcl ↦ ?_
  have hcont : Continuous (fun v : n → ℝ ↦ T *ᵥ v) := by
    rw [continuous_pi_iff]; intro j; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hcl_img := hcl.continuousAt_comp hcont.continuousAt
  have hlim_img := tendsto_mulVec_richardsonLucyIter hT hcol hF hf₀_nn hf₀_supp
  exact ⟨fun i ↦ (hx i trivial).1, eq_of_nhds_neBot (hcl_img.clusterPt.mono hlim_img)⟩

/-- **Global exact restoration under nonnegative fiber uniqueness**: if `F` is the unique
nonnegative vector satisfying `T *ᵥ f = T *ᵥ F`, then `T.richardsonLucyIter (T *ᵥ F) f₀` converges
to `F` from any `f₀ ≥ 0` positive on `{i | 0 < F i}`. -/
theorem tendsto_richardsonLucyIter_of_unique_nonneg_mulVec {T : Matrix m n ℝ} {F f₀ : n → ℝ}
    (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀_nn : ∀ i, 0 ≤ f₀ i) (hf₀_supp : ∀ i, 0 < F i → 0 < f₀ i)
    (huniq : ∀ f : n → ℝ, (∀ i, 0 ≤ f i) → T *ᵥ f = T *ᵥ F → f = F) :
    Tendsto (T.richardsonLucyIter (T *ᵥ F) f₀) atTop (𝓝 F) := by
  have hset : {f : n → ℝ | (∀ i, 0 ≤ f i) ∧ T *ᵥ f = T *ᵥ F} = {F} := by
    ext f
    constructor
    · rintro ⟨hf, hTf⟩; exact huniq f hf hTf
    · rintro rfl; exact ⟨hF, rfl⟩
  have hnhds := tendsto_nhdsSet_richardsonLucyIter hT hcol hF hf₀_nn hf₀_supp
  rwa [hset, nhdsSet_singleton] at hnhds

/-- Global exact restoration under nonnegative fiber uniqueness from any strictly positive
initialization `∀ i, 0 < f₀ i`. -/
theorem tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos {T : Matrix m n ℝ}
    {F f₀ : n → ℝ} (hT : ∀ j i, 0 ≤ T j i) (hcol : ∀ i, 0 < T.colMass i) (hF : ∀ i, 0 ≤ F i)
    (hf₀ : ∀ i, 0 < f₀ i)
    (huniq : ∀ f : n → ℝ, (∀ i, 0 ≤ f i) → T *ᵥ f = T *ᵥ F → f = F) :
    Tendsto (T.richardsonLucyIter (T *ᵥ F) f₀) atTop (𝓝 F) :=
  tendsto_richardsonLucyIter_of_unique_nonneg_mulVec hT hcol hF (fun i ↦ (hf₀ i).le)
    (fun i _ ↦ hf₀ i) huniq

end CsiszarDescentAndConvergence

/-! ### 4. Singular Value Mode Sensitivity of the Amplification Factor -/

section SVDSensitivity

/-- Directional derivative of `t ↦ T.richardsonLucyAmp g (f₀ + t • v) i` at `t = 0` along an
arbitrary perturbation `v : n → ℝ` whenever `(T *ᵥ f₀) j ≠ 0` on the support of `g`. -/
theorem hasDerivAt_richardsonLucyAmp {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℝ) (g : m → ℝ) {f₀ : n → ℝ} (v : n → ℝ)
    (hf₀ : ∀ j, g j ≠ 0 → (T *ᵥ f₀) j ≠ 0) (i : n) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • v) i)
      (-(T.colMass i)⁻¹ * ∑ j, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * (T *ᵥ v) j) 0 := by
  have hlin : ∀ t : ℝ, T.richardsonLucyAmp g (f₀ + t • v) i =
      (T.colMass i)⁻¹ * ∑ j, T j i * (g j / ((T *ᵥ f₀) j + t * (T *ᵥ v) j)) := fun t ↦ by
    rw [richardsonLucyAmp_apply]; simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp_rw [hlin]
  have hterm : ∀ j : m,
      HasDerivAt (fun t : ℝ ↦ T j i * (g j / ((T *ᵥ f₀) j + t * (T *ᵥ v) j)))
        (-(T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * (T *ᵥ v) j)) 0 := by
    intro j
    by_cases hgj : g j = 0
    · simp only [hgj, zero_div, zero_mul, mul_zero, neg_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hden0 : (T *ᵥ f₀) j + 0 * (T *ᵥ v) j ≠ 0 := by simpa using hf₀ j hgj
      have hden_deriv : HasDerivAt (fun t : ℝ ↦ (T *ᵥ f₀) j + t * (T *ᵥ v) j) ((T *ᵥ v) j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((T *ᵥ v) j)).const_add ((T *ᵥ f₀) j)
      have hfun : (fun t : ℝ ↦ T j i * (g j / ((T *ᵥ f₀) j + t * (T *ᵥ v) j))) =
          fun t ↦ T j i * (g j * ((T *ᵥ f₀) j + t * (T *ᵥ v) j)⁻¹) :=
        funext fun _ ↦ by rw [div_eq_mul_inv]
      rw [hfun]
      convert ((hden_deriv.inv hden0).const_mul (g j)).const_mul (T j i) using 1
      simp only [zero_mul, add_zero]
      ring
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  convert hsum.const_mul (T.colMass i)⁻¹ using 1
  rw [Finset.sum_neg_distrib]; ring

/-- **Compact-SVD mode sensitivity of `richardsonLucyAmp`**: along the `α`-th right singular vector
`fun l ↦ D.V l α` of `D : CompactSVD p q r` (`D.IsCompactSVD T`), the derivative of
`t ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ D.V l α)) i` at `t = 0` scales linearly with the
singular value `D.s α`. -/
theorem CompactSVD.IsCompactSVD.hasDerivAt_richardsonLucyAmp_col_V {p q r : ℕ}
    {D : CompactSVD p q r} {T : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsCompactSVD T)
    (g : Fin p → ℝ) {f₀ : Fin q → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) (α : Fin r) (i : Fin q) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ D.V l α)) i)
      (-(D.s α / T.colMass i) * ∑ j, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * D.U j α) 0 := by
  have hd := hasDerivAt_richardsonLucyAmp T g (fun l ↦ D.V l α) (fun j _ ↦ hf₀ j) i
  convert hd using 1
  rw [hD.mulVec_col_V α]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hfactor : ∑ j : Fin p, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * (D.s α * D.U j α) =
      D.s α * ∑ j : Fin p, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * D.U j α := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor]
  ring

/-- Vanishing first-order amplification sensitivity along any compact-SVD mode with zero singular
value `D.s α = 0`. -/
theorem CompactSVD.IsCompactSVD.hasDerivAt_richardsonLucyAmp_col_V_of_eq_zero {p q r : ℕ}
    {D : CompactSVD p q r} {T : Matrix (Fin p) (Fin q) ℝ} (hD : D.IsCompactSVD T)
    (g : Fin p → ℝ) {f₀ : Fin q → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) {α : Fin r}
    (hs : D.s α = 0) (i : Fin q) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ D.V l α)) i) 0 0 := by
  simpa [hs] using hD.hasDerivAt_richardsonLucyAmp_col_V g hf₀ α i

/-- **Full-SVD mode sensitivity of `richardsonLucyAmp`** along the leading `min p q` singular modes
of `S : FullSVD p q` (`S.IsFullSVD T`). -/
theorem FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V {p q : ℕ}
    {S : FullSVD p q} {T : Matrix (Fin p) (Fin q) ℝ} (hS : S.IsFullSVD T)
    (g : Fin p → ℝ) {f₀ : Fin q → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0)
    (α : Fin (min p q)) (i : Fin q) :
    HasDerivAt
      (fun t : ℝ ↦
        T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l (Fin.castLE (min_le_right p q) α))) i)
      (-(S.s α / T.colMass i) *
        ∑ j, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * S.U j (Fin.castLE (min_le_left p q) α)) 0 := by
  simpa [FullSVD.toThin_U, FullSVD.toThin_s, FullSVD.toThin_V] using
    hS.toOrderedThinSVD.1.hasDerivAt_richardsonLucyAmp_col_V g hf₀ α i

/-- Vanishing first-order amplification sensitivity along any leading `FullSVD` mode with
`S.s α = 0`. -/
theorem FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_of_eq_zero {p q : ℕ}
    {S : FullSVD p q} {T : Matrix (Fin p) (Fin q) ℝ} (hS : S.IsFullSVD T)
    (g : Fin p → ℝ) {f₀ : Fin q → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0)
    {α : Fin (min p q)} (hs : S.s α = 0) (i : Fin q) :
    HasDerivAt
      (fun t : ℝ ↦
        T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l (Fin.castLE (min_le_right p q) α))) i)
      0 0 := by
  simpa [hs] using hS.hasDerivAt_richardsonLucyAmp_col_V g hf₀ α i

/-- Right null-space columns `α : Fin q` with `p ≤ α.1` in a wide `FullSVD p q` satisfy
`T *ᵥ (fun l ↦ S.V l α) = 0` and therefore induce zero derivative in `richardsonLucyAmp`. -/
theorem FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_of_ge {p q : ℕ}
    {S : FullSVD p q} {T : Matrix (Fin p) (Fin q) ℝ} (hS : S.IsFullSVD T)
    (g : Fin p → ℝ) (f₀ : Fin q → ℝ) {α : Fin q} (hα : p ≤ α.val) (i : Fin q) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i) 0 0 := by
  have hV_ortho : S.Vᵀ * S.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin q) ℝ).mp hS.2.1
  have hV_mul : S.Vᵀ *ᵥ (fun l ↦ S.V l α) = Pi.single α 1 := by
    ext β
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hV_ortho β) α
  have hsig_mul : S.sigmaMatrix *ᵥ Pi.single α (1 : ℝ) = 0 := by
    ext j
    simp [Matrix.mulVec_single, FullSVD.sigmaMatrix_apply, Nat.ne_of_lt (lt_of_lt_of_le j.isLt hα)]
  have hT_zero : T *ᵥ (fun l ↦ S.V l α) = 0 := by
    rw [hS.2.2.2.2, FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hV_mul,
      hsig_mul, Matrix.mulVec_zero]
  rw [show (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i) =
    fun _ ↦ T.richardsonLucyAmp g f₀ i from funext fun t ↦ by
      simp [richardsonLucyAmp_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hT_zero]]
  exact hasDerivAt_const 0 _

/-- **Square Full-SVD mode sensitivity of `richardsonLucyAmp`**: for `S : FullSVD p p` with
`S.IsFullSVD T` and any mode `α : Fin p`, the derivative of
`t ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i` at `t = 0` scales linearly with
`S.s (Fin.cast (min_self p).symm α)`. -/
theorem FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_sq {p : ℕ}
    {S : FullSVD p p} {T : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsFullSVD T)
    (g : Fin p → ℝ) {f₀ : Fin p → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) (α : Fin p) (i : Fin p) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i)
      (-(S.s (Fin.cast (min_self p).symm α) / T.colMass i) *
        ∑ j, T j i * (g j / ((T *ᵥ f₀) j) ^ 2) * S.U j α) 0 := by
  let α' : Fin (min p p) := Fin.cast (min_self p).symm α
  have hcastR : Fin.castLE (min_le_right p p) α' = α := Fin.ext rfl
  have hcastL : Fin.castLE (min_le_left p p) α' = α := Fin.ext rfl
  simpa only [α', hcastR, hcastL] using hS.hasDerivAt_richardsonLucyAmp_col_V g hf₀ α' i

/-- Vanishing first-order amplification sensitivity for a square `FullSVD` mode with zero singular
value `S.s (Fin.cast (min_self p).symm α) = 0`. -/
theorem FullSVD.IsFullSVD.hasDerivAt_richardsonLucyAmp_col_V_sq_of_eq_zero {p : ℕ}
    {S : FullSVD p p} {T : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsFullSVD T)
    (g : Fin p → ℝ) {f₀ : Fin p → ℝ} (hf₀ : ∀ j, (T *ᵥ f₀) j ≠ 0) {α : Fin p}
    (hs : S.s (Fin.cast (min_self p).symm α) = 0) (i : Fin p) :
    HasDerivAt (fun t : ℝ ↦ T.richardsonLucyAmp g (f₀ + t • (fun l ↦ S.V l α)) i) 0 0 := by
  simpa [hs] using hS.hasDerivAt_richardsonLucyAmp_col_V_sq g hf₀ α i

end SVDSensitivity

/-! ### 5. Concrete Rank-Deficient `Fin 3` Restoration and Non-Uniqueness Witnesses -/

section Witnesses

/-- Concrete rank-2 `3 × 3` column-stochastic witness
`M = !![1/2, 0, 1/4; 1/2, 1/2, 1/2; 0, 1/2, 1/4]` with nontrivial kernel vector `![1, 1, -2]`:
for the boundary-pinned target `![1, 0, 0]`, the nonnegative fiber over `M *ᵥ ![1, 0, 0]` is a
singleton, so Richardson–Lucy initialized at `![1/3, 1/3, 1/3]` converges globally to `![1, 0, 0]`
despite `M` being singular and `(M *ᵥ ![1, 0, 0]) 2 = 0`. -/
theorem richardsonLucy_fin_three_boundary_restoration :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), 0, 1 / 4], ![1 / 2, 1 / 2, 1 / 2], ![0, 1 / 2, 1 / 4]]
    let w : Fin 3 → ℝ := ![1, 1, -2]
    let F : Fin 3 → ℝ := ![1, 0, 0]
    let f₀ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    M ∈ colStochastic ℝ (Fin 3) ∧ w ≠ 0 ∧ M *ᵥ w = 0 ∧ (M *ᵥ F) 2 = 0 ∧
      Tendsto (M.richardsonLucyIter (M *ᵥ F) f₀) atTop (𝓝 F) := by
  intro M w F f₀
  have hM_nn : ∀ j i, 0 ≤ M j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [M]
  have hM_col : ∀ i, ∑ j, M j i = 1 := fun i ↦ by fin_cases i <;> norm_num [M, Fin.sum_univ_three]
  have hM_stoch : M ∈ colStochastic ℝ (Fin 3) := mem_colStochastic_iff_sum.mpr ⟨hM_nn, hM_col⟩
  have hw_ne : w ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [w] at h0
  have hw_ker : M *ᵥ w = 0 := by
    ext j; fin_cases j <;> norm_num [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMF2 : (M *ᵥ F) 2 = 0 := by simp [M, F, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol_pos : ∀ i, 0 < M.colMass i := fun i ↦ by
    rw [colMass_eq_one_of_mem_colStochastic hM_stoch i]; exact zero_lt_one
  have hF_nn : ∀ i, 0 ≤ F i := fun i ↦ by fin_cases i <;> simp [F]
  have hf₀_pos : ∀ i, 0 < f₀ i := fun i ↦ by fin_cases i <;> norm_num [f₀]
  have huniq : ∀ f : Fin 3 → ℝ, (∀ i, 0 ≤ f i) → M *ᵥ f = M *ᵥ F → f = F := by
    intro f hf hMf
    have h0 := congrFun hMf 0
    have h2 := congrFun hMf 2
    simp only [M, F, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h2
    have hf0_nn := hf 0; have hf1_nn := hf 1; have hf2_nn := hf 2
    have hf2 : f 2 = 0 := by linarith
    have hf1 : f 1 = 0 := by linarith
    have hf0 : f 0 = 1 := by linarith
    ext i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  exact ⟨hM_stoch, hw_ne, hw_ker, hMF2,
    tendsto_richardsonLucyIter_of_unique_nonneg_mulVec_of_pos hM_nn hcol_pos hF_nn hf₀_pos huniq⟩

/-- Sharpness of nonnegative fiber uniqueness on the same rank-2 `3 × 3` column-stochastic matrix
`M`: for the strictly positive interior target `F = ![1/3, 1/3, 1/3]`, the kernel-perturbed vector
`F' = F + (1/12) • ![1, 1, -2]` is a distinct strictly positive probability vector (`∑ i, F' i = 1`)
that is an exact fixed point of `M.richardsonLucyIter (M *ᵥ F)` for all `k : ℕ`, so the iteration
initialized at `F'` converges to `F' ≠ F`. -/
theorem richardsonLucy_fin_three_interior_nonuniqueness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 / 2 : ℝ), 0, 1 / 4], ![1 / 2, 1 / 2, 1 / 2], ![0, 1 / 2, 1 / 4]]
    let w : Fin 3 → ℝ := ![1, 1, -2]
    let F : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let F' : Fin 3 → ℝ := F + (1 / 12 : ℝ) • w
    M ∈ colStochastic ℝ (Fin 3) ∧ (∀ i, 0 < F' i) ∧ ∑ i, F' i = 1 ∧ F' ≠ F ∧
      M *ᵥ F' = M *ᵥ F ∧ (∀ k, M.richardsonLucyIter (M *ᵥ F) F' k = F') ∧
      ¬ Tendsto (M.richardsonLucyIter (M *ᵥ F) F') atTop (𝓝 F) := by
  intro M w F F'
  have hM_nn : ∀ j i, 0 ≤ M j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [M]
  have hM_col : ∀ i, ∑ j, M j i = 1 := fun i ↦ by fin_cases i <;> norm_num [M, Fin.sum_univ_three]
  have hM_stoch : M ∈ colStochastic ℝ (Fin 3) := mem_colStochastic_iff_sum.mpr ⟨hM_nn, hM_col⟩
  have hF'_pos : ∀ i, 0 < F' i := fun i ↦ by fin_cases i <;> norm_num [F', F, w]
  have hF'_sum : ∑ i, F' i = 1 := by norm_num [F', F, w, Fin.sum_univ_three]
  have hF'_ne : F' ≠ F := fun h ↦ by
    have h0 := congrFun h 0; norm_num [F', F, w] at h0
  have hw_ker : M *ᵥ ((1 / 12 : ℝ) • w) = 0 := by
    rw [Matrix.mulVec_smul]
    have hw0 : M *ᵥ w = 0 := by
      ext j; fin_cases j <;> norm_num [M, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hw0, smul_zero]
  have hMF' : M *ᵥ F' = M *ᵥ F := by dsimp [F']; rw [Matrix.mulVec_add, hw_ker, add_zero]
  have hcol_ne : ∀ i, M.colMass i ≠ 0 := fun i ↦ by
    rw [colMass_eq_one_of_mem_colStochastic hM_stoch i]; exact one_ne_zero
  have hg_ne : ∀ j, (M *ᵥ F) j ≠ 0 := fun j ↦ by
    fin_cases j <;> norm_num [M, F, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hfixed : ∀ k, M.richardsonLucyIter (M *ᵥ F) F' k = F' :=
    richardsonLucyIter_add_of_mulVec_eq_zero rfl hcol_ne hg_ne hw_ker
  have hnot_tendsto : ¬ Tendsto (M.richardsonLucyIter (M *ᵥ F) F') atTop (𝓝 F) := fun hlim ↦ by
    have hconst : Tendsto (M.richardsonLucyIter (M *ᵥ F) F') atTop (𝓝 F') := by
      simpa only [funext hfixed] using (tendsto_const_nhds (x := F'))
    exact hF'_ne (tendsto_nhds_unique hconst hlim)
  exact ⟨hM_stoch, hF'_pos, hF'_sum, hF'_ne, hMF', hfixed, hnot_tendsto⟩

end Witnesses

end Matrix
