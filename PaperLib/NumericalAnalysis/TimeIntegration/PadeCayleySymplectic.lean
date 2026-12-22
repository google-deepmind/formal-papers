module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Diagonal Padé Approximations, Cayley Transforms, and Symplectic Integration

This module formalizes diagonal Padé rational matrix approximations, the real matrix Cayley
transform, generalized Euler formulas for matrices whose square is a negative scalar multiple of the
identity, symplecticity of diagonal Padé integrators for linear Hamiltonian systems, and the
Padé–Cayley reduction identity.

## Main declarations

* `Matrix.padeEta`, `Matrix.padeNumer`, `Matrix.padeDenom`, `Matrix.diagPadePoly`,
  `Matrix.diagPadeCoeff`: the rational Padé product factor
  $\eta^\ell_r = (\ell - r) / ((2\ell - r)(r + 1))$, the $(\ell, m)$ Padé numerator and
  denominator polynomials, and the diagonal Padé polynomial $P_\ell(x)$ over any
  $\mathbb{R}$-algebra, together with `Matrix.diagPadePoly_eq_one_add_sum_prod` and explicit
  low-order expansions `Matrix.diagPadePoly_one` through `Matrix.diagPadePoly_four`.
* `Matrix.cayleyRat`, `Matrix.matCayley`, `Matrix.diagPadeMat`: the scalar and matrix Cayley
  transforms $\phi(x) = (1 + x)(1 - x)^{-1}$ and the diagonal Padé matrix rational function
  $g_\ell(A) = P_\ell(A) P_\ell(-A)^{-1}$.
* `Matrix.J_mul_diagPadePoly`, `Matrix.diagPadeMat_mem_symplecticGroup`,
  `Matrix.infinitesimalSymplecticOfJInvMulSymm`, `Matrix.padeSymplecticSchemeStep`:
  infinitesimal symplecticity of $F = J^{-1} C$ for symmetric $C$ and symplecticity of
  $g_\ell(\tau F) \in \mathrm{Sp}_{2m}(\mathbb{R})$.
* `Matrix.sqNegOnePowEven`, `Matrix.generalizedEulerFormula`, `Matrix.cayleyEulerAngle`,
  `Matrix.cayleyEulerFormula`, `Matrix.rudinCayleyEq`: the generalized Euler formula
  $\exp(y M) = \cos(y\gamma) I + \sin(y\gamma) \hat{M}$ when $M^2 = -\gamma^2 I$ ($\gamma > 0$,
  $\hat{M} = \gamma^{-1} M$), the Cayley–Euler identity
  $\phi(y M) = \exp(\delta(y,\gamma)\hat{M}) \in O(n)$ for skew-symmetric $M$ with
  $\delta(y,\gamma) = 2\arctan(y\gamma)$, and equivalence with Rudin's complex Cayley transform.
* `Matrix.padeOddCoeff`, `Matrix.padeEvenCoeff`, `Matrix.padeOddPoly`, `Matrix.padeEvenPoly`,
  `Matrix.padeCayleyBeta`, `Matrix.sumRangeEvenAddOdd`, `Matrix.diagPadePolyEqEvenAddMulOdd`,
  `Matrix.isUnitDetOneSubSmulOfSqEqNeg`, `Matrix.padeCayleyFormula`,
  `Matrix.padeCayleyFormula_of_nonneg`: even-odd decomposition of $P_\ell(x)$ and the
  Padé–Cayley identity $g_\ell(X) = \phi(\beta(\ell, c) X)$ whenever $X^2 = -c I$.
* `Matrix.witness_padeSymplecticSchemeStep_fin1`, `Matrix.witness_cayleyEuler_unhatted_ne`:
  non-degenerate positive and negative witnesses in dimension $2$.

## References

* Hong-Yan Zhang, Fei Liu, Yu Zhou, Man Liang, *Even Order Explicit Symplectic Geometric
  Algorithms for Solving Quaternions in Guidance Navigation and Control via Diagonal Pad\'{e}
  Approximation and Cayley Transform*, arXiv:2212.06414 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### Padé Approximation Coefficients and Polynomials -/

section PadeDefs

/-- The rational Padé product factor $\eta^\ell_r = \frac{\ell - r}{(2\ell - r)(r + 1)}$
for order parameter $\ell$ and index $r$. -/
noncomputable def padeEta (l r : ℕ) : ℝ :=
  ((l : ℝ) - (r : ℝ)) / ((2 * (l : ℝ) - (r : ℝ)) * ((r : ℝ) + 1))

/-- Definitional unfolding of `Matrix.padeEta`. -/
lemma padeEta_def (l r : ℕ) :
    padeEta l r = ((l : ℝ) - (r : ℝ)) / ((2 * (l : ℝ) - (r : ℝ)) * ((r : ℝ) + 1)) := by rfl

/-- Strict positivity of `Matrix.padeEta l r` whenever $r < \ell$. -/
lemma padeEta_pos {l r : ℕ} (hr : r < l) : 0 < padeEta l r := by
  rw [padeEta_def]
  have hrl : (r : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hr
  have hnum : 0 < (l : ℝ) - (r : ℝ) := sub_pos.mpr hrl
  have hden1 : 0 < 2 * (l : ℝ) - (r : ℝ) := by linarith
  have hden2 : 0 < (r : ℝ) + 1 := by positivity
  exact div_pos hnum (mul_pos hden1 hden2)

/-- The $(\ell, m)$ Padé numerator polynomial $N_{\ell m}(x)$ evaluated in any
$\mathbb{R}$-algebra. -/
noncomputable def padeNumer {A : Type*} [Ring A] [Algebra ℝ A] (l m : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (m + 1),
    (((Nat.factorial (l + m - k) * Nat.factorial m : ℕ) : ℝ) /
      ((Nat.factorial (l + m) * Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ)) • x ^ k

/-- Definitional unfolding of `Matrix.padeNumer`. -/
lemma padeNumer_def {A : Type*} [Ring A] [Algebra ℝ A] (l m : ℕ) (x : A) :
    padeNumer l m x =
      ∑ k ∈ Finset.range (m + 1),
        (((Nat.factorial (l + m - k) * Nat.factorial m : ℕ) : ℝ) /
          ((Nat.factorial (l + m) * Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ)) •
          x ^ k := by rfl

/-- The $(\ell, m)$ Padé denominator polynomial $D_{\ell m}(x)$ evaluated in any
$\mathbb{R}$-algebra. -/
noncomputable def padeDenom {A : Type*} [Ring A] [Algebra ℝ A] (l m : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (l + 1),
    (((Nat.factorial (l + m - k) * Nat.factorial l : ℕ) : ℝ) /
      ((Nat.factorial (l + m) * Nat.factorial k * Nat.factorial (l - k) : ℕ) : ℝ)) • (-x) ^ k

/-- Definitional unfolding of `Matrix.padeDenom`. -/
lemma padeDenom_def {A : Type*} [Ring A] [Algebra ℝ A] (l m : ℕ) (x : A) :
    padeDenom l m x =
      ∑ k ∈ Finset.range (l + 1),
        (((Nat.factorial (l + m - k) * Nat.factorial l : ℕ) : ℝ) /
          ((Nat.factorial (l + m) * Nat.factorial k * Nat.factorial (l - k) : ℕ) : ℝ)) •
          (-x) ^ k := by rfl

/-- The diagonal Padé polynomial
$P_\ell(x) = \sum_{k=0}^\ell \frac{(2\ell - k)!}{(2\ell)!} \frac{\ell!}{(\ell - k)! k!} x^k$
evaluated in any $\mathbb{R}$-algebra. -/
noncomputable def diagPadePoly {A : Type*} [Ring A] [Algebra ℝ A] (l : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range (l + 1),
    (((Nat.factorial (2 * l - k) * Nat.factorial l : ℕ) : ℝ) /
      ((Nat.factorial (2 * l) * Nat.factorial (l - k) * Nat.factorial k : ℕ) : ℝ)) • x ^ k

/-- Definitional unfolding of `Matrix.diagPadePoly`. -/
lemma diagPadePoly_def {A : Type*} [Ring A] [Algebra ℝ A] (l : ℕ) (x : A) :
    diagPadePoly l x =
      ∑ k ∈ Finset.range (l + 1),
        (((Nat.factorial (2 * l - k) * Nat.factorial l : ℕ) : ℝ) /
          ((Nat.factorial (2 * l) * Nat.factorial (l - k) * Nat.factorial k : ℕ) : ℝ)) •
          x ^ k := by rfl

/-- For $\ell = m$, `Matrix.padeNumer l l x` coincides with `Matrix.diagPadePoly l x`. -/
lemma padeNumer_diag {A : Type*} [Ring A] [Algebra ℝ A] (l : ℕ) (x : A) :
    padeNumer l l x = diagPadePoly l x := by
  simp only [padeNumer_def, diagPadePoly_def, two_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ring_nf

/-- For $\ell = m$, `Matrix.padeDenom l l x` coincides with `Matrix.diagPadePoly l (-x)`. -/
lemma padeDenom_diag {A : Type*} [Ring A] [Algebra ℝ A] (l : ℕ) (x : A) :
    padeDenom l l x = diagPadePoly l (-x) := by
  simp only [padeDenom_def, diagPadePoly_def, two_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ring_nf

/-- Scalar coefficient of $x^k$ in the diagonal Padé polynomial $P_\ell(x)$. -/
noncomputable def diagPadeCoeff (l k : ℕ) : ℝ :=
  ((Nat.factorial (2 * l - k) * Nat.factorial l : ℕ) : ℝ) /
    ((Nat.factorial (2 * l) * Nat.factorial (l - k) * Nat.factorial k : ℕ) : ℝ)

/-- Definitional unfolding of `Matrix.diagPadeCoeff`. -/
lemma diagPadeCoeff_def (l k : ℕ) :
    diagPadeCoeff l k =
      ((Nat.factorial (2 * l - k) * Nat.factorial l : ℕ) : ℝ) /
        ((Nat.factorial (2 * l) * Nat.factorial (l - k) * Nat.factorial k : ℕ) : ℝ) := by rfl

/-- The constant coefficient of the diagonal Padé polynomial $P_\ell(x)$ equals $1$. -/
@[simp]
lemma diagPadeCoeff_zero (l : ℕ) : diagPadeCoeff l 0 = 1 := by
  simp only [diagPadeCoeff_def, Nat.sub_zero, Nat.factorial_zero, mul_one]
  have h1 : (Nat.factorial (2 * l) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (Nat.factorial l : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp [h1, h2]

/-- Recurrence relation $c^\ell_{k+1} = c^\ell_k \eta^\ell_k$ for diagonal Padé coefficients
when $k < \ell$. -/
lemma diagPadeCoeff_succ {l k : ℕ} (hk : k < l) :
    diagPadeCoeff l (k + 1) = diagPadeCoeff l k * padeEta l k := by
  simp only [diagPadeCoeff_def, padeEta_def]
  have h2lk : 2 * l - k = (2 * l - (k + 1)) + 1 := by omega
  have hlk : l - k = (l - (k + 1)) + 1 := by omega
  have hf1 : (Nat.factorial (2 * l - (k + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : (Nat.factorial (l - (k + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hf3 : (Nat.factorial k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hf4 : (Nat.factorial (2 * l) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hf5 : (Nat.factorial l : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hlk_ne : (l : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hne1 : 2 * (l : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hne2 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [h2lk, hlk, Nat.factorial_succ (2 * l - (k + 1)), Nat.factorial_succ (l - (k + 1)),
    Nat.factorial_succ k]
  have hc1 : ((2 * l - (k + 1) : ℕ) : ℝ) + 1 = 2 * (l : ℝ) - (k : ℝ) := by
    have hnat : (2 * l - (k + 1) + 1 : ℕ) = 2 * l - k := by omega
    have hcast : ((2 * l - (k + 1) + 1 : ℕ) : ℝ) = ((2 * l - k : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    rw [hcast, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hc2 : ((l - (k + 1) : ℕ) : ℝ) + 1 = (l : ℝ) - (k : ℝ) := by
    have hnat : (l - (k + 1) + 1 : ℕ) = l - k := by omega
    have hcast : ((l - (k + 1) + 1 : ℕ) : ℝ) = ((l - k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [hcast, Nat.cast_sub (by omega)]
  push_cast
  rw [hc1, hc2]
  field_simp [hf1, hf2, hf3, hf4, hf5, hlk_ne, hne1, hne2]

/-- Product representation $c^\ell_k = \prod_{r=0}^{k-1} \eta^\ell_r$ for diagonal Padé
coefficients when $k \le \ell$. -/
lemma diagPadeCoeff_eq_prod {l k : ℕ} (hk : k ≤ l) :
    diagPadeCoeff l k = ∏ r ∈ Finset.range k, padeEta l r := by
  induction k with
  | zero => simp [diagPadeCoeff_zero]
  | succ k ih =>
    rw [diagPadeCoeff_succ (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk),
      Finset.prod_range_succ]

/-- Product-factor representation of the diagonal Padé polynomial:
$P_\ell(x) = 1 + \sum_{k=0}^{\ell - 1} \left(\prod_{r=0}^k \eta^\ell_r\right) x^{k+1}$. -/
theorem diagPadePoly_eq_one_add_sum_prod {A : Type*} [Ring A] [Algebra ℝ A] (l : ℕ) (x : A) :
    diagPadePoly l x =
      1 + ∑ k ∈ Finset.range l, (∏ r ∈ Finset.range (k + 1), padeEta l r) • x ^ (k + 1) := by
  change ∑ k ∈ Finset.range (l + 1), diagPadeCoeff l k • x ^ k = _
  rw [Finset.sum_range_succ', pow_zero, diagPadeCoeff_zero, one_smul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k + 1 ≤ l := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  rw [diagPadeCoeff_eq_prod hkl]

/-- Explicit formula for $P_1(x) = 1 + \frac{1}{2} x$. -/
theorem diagPadePoly_one {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    diagPadePoly 1 x = 1 + (1 / 2 : ℝ) • x := by
  rw [diagPadePoly_eq_one_add_sum_prod]
  simp [padeEta_def]

/-- Explicit formula for $P_2(x) = 1 + \frac{1}{2} x + \frac{1}{12} x^2$. -/
theorem diagPadePoly_two {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    diagPadePoly 2 x = 1 + (1 / 2 : ℝ) • x + (1 / 12 : ℝ) • x ^ 2 := by
  rw [diagPadePoly_eq_one_add_sum_prod]
  simp [Finset.sum_range_succ, Finset.prod_range_succ, padeEta_def, add_assoc]
  norm_num

/-- Explicit formula for $P_3(x) = 1 + \frac{1}{2} x + \frac{1}{10} x^2 + \frac{1}{120} x^3$. -/
theorem diagPadePoly_three {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    diagPadePoly 3 x =
      1 + (1 / 2 : ℝ) • x + (1 / 10 : ℝ) • x ^ 2 + (1 / 120 : ℝ) • x ^ 3 := by
  rw [diagPadePoly_eq_one_add_sum_prod]
  simp [Finset.sum_range_succ, Finset.prod_range_succ, padeEta_def, add_assoc]
  norm_num

/-- Explicit formula for
$P_4(x) = 1 + \frac{1}{2} x + \frac{3}{28} x^2 + \frac{1}{84} x^3 + \frac{1}{1680} x^4$. -/
theorem diagPadePoly_four {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    diagPadePoly 4 x =
      1 + (1 / 2 : ℝ) • x + (3 / 28 : ℝ) • x ^ 2 + (1 / 84 : ℝ) • x ^ 3 +
        (1 / 1680 : ℝ) • x ^ 4 := by
  rw [diagPadePoly_eq_one_add_sum_prod]
  simp [Finset.sum_range_succ, Finset.prod_range_succ, padeEta_def, add_assoc]
  norm_num

end PadeDefs

/-! ### Cayley Transform and Symplecticity of Diagonal Padé Schemes -/

section CayleySymplectic

/-- The real scalar Cayley transform $\phi(\lambda) = \frac{1 + \lambda}{1 - \lambda}$. -/
noncomputable def cayleyRat (lam : ℝ) : ℝ :=
  (1 + lam) / (1 - lam)

/-- Definitional unfolding of `Matrix.cayleyRat`. -/
lemma cayleyRat_def (lam : ℝ) : cayleyRat lam = (1 + lam) / (1 - lam) := by rfl

/-- The real matrix Cayley transform $\phi(A) = (I + A)(I - A)^{-1}$ on $n \times n$ real
matrices. -/
noncomputable def matCayley {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 + A) * (1 - A)⁻¹

/-- Definitional unfolding of `Matrix.matCayley`. -/
lemma matCayley_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    matCayley A = (1 + A) * (1 - A)⁻¹ := by rfl

/-- The diagonal Padé matrix rational approximation $g_\ell(A) = P_\ell(A) P_\ell(-A)^{-1}$
for a square real matrix $A$. -/
noncomputable def diagPadeMat {n : Type*} [Fintype n] [DecidableEq n] (l : ℕ) (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  diagPadePoly l A * (diagPadePoly l (-A))⁻¹

/-- Definitional unfolding of `Matrix.diagPadeMat`. -/
lemma diagPadeMat_def {n : Type*} [Fintype n] [DecidableEq n] (l : ℕ) (A : Matrix n n ℝ) :
    diagPadeMat l A = diagPadePoly l A * (diagPadePoly l (-A))⁻¹ := by rfl

/-- Intertwining identity $J P_\ell(\tau F) = P_\ell(-\tau F)^T J$ for any infinitesimally
symplectic matrix $F$ satisfying $J F + F^T J = 0$. -/
lemma J_mul_diagPadePoly {m : Type*} [Fintype m] [DecidableEq m]
    {F : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hF : J m ℝ * F + Fᵀ * J m ℝ = 0) (l : ℕ) (τ : ℝ) :
    J m ℝ * diagPadePoly l (τ • F) = (diagPadePoly l (-(τ • F)))ᵀ * J m ℝ := by
  have h1 : J m ℝ * (τ • F) = (-(τ • F))ᵀ * J m ℝ := by
    have hJF : J m ℝ * F = -(Fᵀ * J m ℝ) := eq_neg_of_add_eq_zero_left hF
    rw [Matrix.mul_smul, hJF, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.neg_mul, Matrix.smul_mul, smul_neg]
  have hpow : ∀ k : ℕ, J m ℝ * (τ • F) ^ k = ((-(τ • F)) ^ k)ᵀ * J m ℝ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
        ← Matrix.transpose_mul, ← pow_succ']
  simp only [diagPadePoly_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_sum,
    Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow k]

/-- Symplecticity of diagonal Padé transition matrices: if $F$ is infinitesimally symplectic
($J F + F^T J = 0$) and $P_\ell(-\tau F)$ is invertible, then
$g_\ell(\tau F) = P_\ell(\tau F) P_\ell(-\tau F)^{-1}$ belongs to `Matrix.symplecticGroup m ℝ`. -/
theorem diagPadeMat_mem_symplecticGroup {m : Type*} [Fintype m] [DecidableEq m]
    {F : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hF : J m ℝ * F + Fᵀ * J m ℝ = 0) (l : ℕ) (τ : ℝ)
    (hunit : IsUnit (diagPadePoly l (-(τ • F))).det) :
    diagPadeMat l (τ • F) ∈ symplecticGroup m ℝ := by
  rw [SymplecticGroup.mem_iff', diagPadeMat_def]
  set P := diagPadePoly l (τ • F)
  set Q := diagPadePoly l (-(τ • F))
  have hcomm : Commute P Q := by
    dsimp [P, Q]
    rw [diagPadePoly_def, diagPadePoly_def]
    refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
    have hpowneg : (-(τ • F)) ^ j = (-1 : ℝ) ^ j • (τ • F) ^ j := by
      rw [← neg_one_smul ℝ (τ • F), smul_pow]
    rw [hpowneg, smul_smul]
    exact (((Commute.refl (τ • F)).pow_pow i j).smul_left _).smul_right _
  have hJP : J m ℝ * P = Qᵀ * J m ℝ := J_mul_diagPadePoly hF l τ
  have hPTJ : Pᵀ * J m ℝ = J m ℝ * Q := by
    have h1 := congrArg Matrix.transpose hJP
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      J_transpose, Matrix.mul_neg, Matrix.neg_mul] at h1
    exact neg_inj.mp h1
  calc
    (P * Q⁻¹)ᵀ * J m ℝ * (P * Q⁻¹)
        = (Qᵀ)⁻¹ * (Pᵀ * J m ℝ) * P * Q⁻¹ := by
            rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
            simp only [Matrix.mul_assoc]
    _ = (Qᵀ)⁻¹ * J m ℝ * (Q * P) * Q⁻¹ := by
            rw [hPTJ]
            simp only [Matrix.mul_assoc]
    _ = (Qᵀ)⁻¹ * J m ℝ * (P * Q) * Q⁻¹ := by
            rw [← hcomm.eq]
    _ = (Qᵀ)⁻¹ * J m ℝ * P * (Q * Q⁻¹) := by
            simp only [Matrix.mul_assoc]
    _ = (Qᵀ)⁻¹ * (J m ℝ * P) := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, Matrix.mul_assoc]
    _ = (Qᵀ)⁻¹ * Qᵀ * J m ℝ := by
            rw [hJP, Matrix.mul_assoc]
    _ = J m ℝ := by
            rw [Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.one_mul]

/-- For any symmetric matrix $C \in \mathbb{R}^{2m \times 2m}$ ($C^T = C$), the linear
Hamiltonian coefficient matrix $F = J^{-1} C$ is infinitesimally symplectic:
$J F + F^T J = 0$. -/
theorem infinitesimalSymplecticOfJInvMulSymm {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hC : Cᵀ = C) :
    J m ℝ * ((J m ℝ)⁻¹ * C) + ((J m ℝ)⁻¹ * C)ᵀ * J m ℝ = 0 := by
  rw [J_inv, Matrix.transpose_mul, Matrix.transpose_neg, J_transpose, neg_neg, hC,
    Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg,
    Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]

/-- Symplectic step for linear Hamiltonian systems: for any symmetric matrix
$C \in \mathbb{R}^{2m \times 2m}$ ($C^T = C$), Hamiltonian generator $F = J^{-1} C$, order
$\ell \in \mathbb{N}$, and step size $\tau \in \mathbb{R}$ such that $P_\ell(-\tau F)$ is
invertible, the single-step transition matrix $g_\ell(\tau F) = P_\ell(\tau F) P_\ell(-\tau F)^{-1}$
belongs to `Matrix.symplecticGroup m ℝ`. -/
theorem padeSymplecticSchemeStep {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hC : Cᵀ = C) (l : ℕ) (τ : ℝ)
    (hunit : IsUnit (diagPadePoly l (-(τ • ((J m ℝ)⁻¹ * C)))).det) :
    diagPadeMat l (τ • ((J m ℝ)⁻¹ * C)) ∈ symplecticGroup m ℝ :=
  diagPadeMat_mem_symplecticGroup (infinitesimalSymplecticOfJInvMulSymm hC) l τ hunit

end CayleySymplectic

/-! ### Generalized Euler Formula and Cayley–Euler Formula -/

section EulerCayley

/-- Even powers of a matrix satisfying $\hat{M}^2 = -I$ follow the periodic rule
$\hat{M}^{2k} = (-1)^k I$. -/
lemma sqNegOnePowEven {n : Type*} [Fintype n] [DecidableEq n]
    {Mhat : Matrix n n ℝ} (hM : Mhat ^ 2 = -1) (k : ℕ) :
    Mhat ^ (2 * k) = (-1 : ℝ) ^ k • (1 : Matrix n n ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih, hM, pow_succ]
    simp [mul_comm]

private lemma sqNegOnePowOdd {n : Type*} [Fintype n] [DecidableEq n]
    {Mhat : Matrix n n ℝ} (hM : Mhat ^ 2 = -1) (k : ℕ) :
    Mhat ^ (2 * k + 1) = (-1 : ℝ) ^ k • Mhat := by
  rw [pow_succ, sqNegOnePowEven hM k, smul_mul_assoc, one_mul]

/-- Generalized Euler's formula: if $M \in \mathbb{R}^{n \times n}$ satisfies $M^2 = -\gamma^2 I$
for $\gamma > 0$, then for $\hat{M} = \gamma^{-1} M$ ($\hat{M}^2 = -I$) and every
$y \in \mathbb{R}$, $\exp(y M) = \cos(y\gamma) I + \sin(y\gamma) \hat{M}$. -/
theorem generalizedEulerFormula {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hMsq : M ^ 2 = -(γ ^ 2) • (1 : Matrix n n ℝ)) (y : ℝ) :
    let Mhat : Matrix n n ℝ := γ⁻¹ • M
    Mhat ^ 2 = -1 ∧
      NormedSpace.exp (y • M) =
        Real.cos (y * γ) • (1 : Matrix n n ℝ) + Real.sin (y * γ) • Mhat := by
  intro Mhat
  have hMhat_sq : Mhat ^ 2 = -1 := by
    dsimp [Mhat]
    rw [smul_pow, hMsq, smul_smul, mul_neg, ← mul_pow, inv_mul_cancel₀ hγ.ne', one_pow,
      neg_one_smul]
  refine ⟨hMhat_sq, ?_⟩
  have hyM : y • M = (y * γ) • Mhat := by
    dsimp [Mhat]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hγ.ne', mul_one]
  rw [hyM, NormedSpace.exp_eq_tsum ℚ]
  have heven_term :
      (fun k : ℕ ↦ (((Nat.factorial (2 * k)) : ℝ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k)) =
      fun k : ℕ ↦
        (((-1 : ℝ) ^ k * (y * γ) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) •
          (1 : Matrix n n ℝ) := by
    ext k
    rw [smul_pow, sqNegOnePowEven hMhat_sq k, smul_smul, smul_smul]
    field_simp
  have hodd_term :
      (fun k : ℕ ↦
        (((Nat.factorial (2 * k + 1)) : ℝ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k + 1)) =
      fun k : ℕ ↦
        (((-1 : ℝ) ^ k * (y * γ) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))) • Mhat := by
    ext k
    rw [smul_pow, sqNegOnePowOdd hMhat_sq k, smul_smul, smul_smul]
    field_simp
  have heven :
      HasSum (fun k : ℕ ↦ (((Nat.factorial (2 * k)) : ℝ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k))
        (Real.cos (y * γ) • (1 : Matrix n n ℝ)) := by
    rw [heven_term]
    exact (Real.hasSum_cos (y * γ)).smul_const (1 : Matrix n n ℝ)
  have hodd :
      HasSum (fun k : ℕ ↦
        (((Nat.factorial (2 * k + 1)) : ℝ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k + 1))
        (Real.sin (y * γ) • Mhat) := by
    rw [hodd_term]
    exact (Real.hasSum_sin (y * γ)).smul_const Mhat
  have hevenQ :
      HasSum (fun k : ℕ ↦ ((Nat.factorial (2 * k) : ℚ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k))
        (Real.cos (y * γ) • (1 : Matrix n n ℝ)) :=
    heven.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ by
      ext i j
      simp [Matrix.smul_apply, Rat.smul_def]
  have hoddQ :
      HasSum (fun k : ℕ ↦
        ((Nat.factorial (2 * k + 1) : ℚ)⁻¹) • ((y * γ) • Mhat) ^ (2 * k + 1))
        (Real.sin (y * γ) • Mhat) :=
    hodd.congr fun s ↦ Finset.sum_congr rfl fun k _ ↦ by
      ext i j
      simp [Matrix.smul_apply, Rat.smul_def]
  dsimp only
  exact (hevenQ.even_add_odd hoddQ).tsum_eq

/-- The Cayley–Euler rotation angle $\delta(y, \gamma) = 2 \arctan(y\gamma)$. -/
noncomputable def cayleyEulerAngle (y γ : ℝ) : ℝ :=
  2 * Real.arctan (y * γ)

/-- Definitional unfolding of `Matrix.cayleyEulerAngle`. -/
lemma cayleyEulerAngle_def (y γ : ℝ) :
    cayleyEulerAngle y γ = 2 * Real.arctan (y * γ) := by rfl

/-- Cayley–Euler formula: for skew-symmetric $M \in \mathbb{R}^{n \times n}$ satisfying
$M^2 = -\gamma^2 I$ ($\gamma > 0$, $\hat{M} = \gamma^{-1} M$), and any $y \in \mathbb{R}$ with
$\alpha = y^2\gamma^2$ and $\delta = 2\arctan(y\gamma)$,
$$\phi(y M) = \frac{1}{1+\alpha}[(1-\alpha) I + 2y M]
  = \cos\delta \cdot I + \sin\delta \cdot \hat{M} = \exp(\delta \hat{M}),$$
and $\phi(y M)$ belongs to `Matrix.orthogonalGroup n ℝ`. -/
theorem cayleyEulerFormula {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hskew : Mᵀ = -M) {γ : ℝ} (hγ : 0 < γ)
    (hMsq : M ^ 2 = -(γ ^ 2) • (1 : Matrix n n ℝ)) (y : ℝ) :
    let Mhat : Matrix n n ℝ := γ⁻¹ • M
    let α : ℝ := y ^ 2 * γ ^ 2
    let δ : ℝ := cayleyEulerAngle y γ
    matCayley (y • M) = (1 + α)⁻¹ • ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M) ∧
      matCayley (y • M) = Real.cos δ • (1 : Matrix n n ℝ) + Real.sin δ • Mhat ∧
      matCayley (y • M) = NormedSpace.exp (δ • Mhat) ∧
      matCayley (y • M) ∈ orthogonalGroup n ℝ := by
  intro Mhat α δ
  have hα_nonneg : 0 ≤ α := by positivity
  have h1α_pos : 0 < 1 + α := by linarith
  have h1α_ne : 1 + α ≠ 0 := h1α_pos.ne'
  set R : Matrix n n ℝ := (1 + α)⁻¹ • ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M)
  have hprod_right : (1 - y • M) * R = 1 + y • M := by
    have hcoeff1 : (1 + α)⁻¹ * (1 - α + 2 * y ^ 2 * γ ^ 2) = 1 := by
      dsimp [α]
      field_simp [h1α_ne]
      ring
    have hcoeff2 : (1 + α)⁻¹ * (2 * y - y * (1 - α)) = y := by
      dsimp [α]
      field_simp [h1α_ne]
      ring
    calc
      (1 - y • M) * R
          = (1 + α)⁻¹ • ((1 - y • M) * ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M)) := by
              dsimp [R]; rw [Matrix.mul_smul]
      _ = (1 + α)⁻¹ • ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M -
            (y * (1 - α)) • M - (y * (2 * y)) • M ^ 2) := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, sq]
              module
      _ = ((1 + α)⁻¹ * (1 - α + 2 * y ^ 2 * γ ^ 2)) • (1 : Matrix n n ℝ) +
            ((1 + α)⁻¹ * (2 * y - y * (1 - α))) • M := by
              rw [hMsq]
              module
      _ = 1 + y • M := by
              rw [hcoeff1, hcoeff2, one_smul]
  have hprod_left : R * (1 - y • M) = 1 + y • M := by
    have hcoeff1 : (1 + α)⁻¹ * (1 - α + 2 * y ^ 2 * γ ^ 2) = 1 := by
      dsimp [α]
      field_simp [h1α_ne]
      ring
    have hcoeff2 : (1 + α)⁻¹ * (2 * y - (1 - α) * y) = y := by
      dsimp [α]
      field_simp [h1α_ne]
      ring
    calc
      R * (1 - y • M)
          = (1 + α)⁻¹ • (((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M) * (1 - y • M)) := by
              dsimp [R]; rw [Matrix.smul_mul]
      _ = (1 + α)⁻¹ • ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M -
            ((1 - α) * y) • M - ((2 * y) * y) • M ^ 2) := by
              simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, sq]
              module
      _ = ((1 + α)⁻¹ * (1 - α + 2 * y ^ 2 * γ ^ 2)) • (1 : Matrix n n ℝ) +
            ((1 + α)⁻¹ * (2 * y - (1 - α) * y)) • M := by
              rw [hMsq]
              module
      _ = 1 + y • M := by
              rw [hcoeff1, hcoeff2, one_smul]
  have hR_orth : Rᵀ * R = 1 := by
    have hdiag : ((1 + α)⁻¹ * (1 + α)⁻¹) *
        ((1 - α) * (1 - α) + (2 * y) * (2 * y) * γ ^ 2) = 1 := by
      dsimp [α]
      field_simp [h1α_ne]
      ring
    have hRT : Rᵀ = (1 + α)⁻¹ • ((1 - α) • (1 : Matrix n n ℝ) - (2 * y) • M) := by
      dsimp [R]
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, hskew]
      module
    calc
      Rᵀ * R
          = ((1 + α)⁻¹ * (1 + α)⁻¹) •
              (((1 - α) • (1 : Matrix n n ℝ) - (2 * y) • M) *
                ((1 - α) • (1 : Matrix n n ℝ) + (2 * y) • M)) := by
              rw [hRT]
              dsimp [R]
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((1 + α)⁻¹ * (1 + α)⁻¹) •
            (((1 - α) * (1 - α)) • (1 : Matrix n n ℝ) +
              ((1 - α) * (2 * y) - (2 * y) * (1 - α)) • M -
              ((2 * y) * (2 * y)) • M ^ 2) := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, sq]
              module
      _ = (((1 + α)⁻¹ * (1 + α)⁻¹) *
            ((1 - α) * (1 - α) + (2 * y) * (2 * y) * γ ^ 2)) • (1 : Matrix n n ℝ) := by
              rw [hMsq]
              module
      _ = 1 := by
              rw [hdiag, one_smul]
  have hdet_sub : IsUnit (1 - y • M).det := by
    have hmul := congrArg Matrix.det hprod_right
    rw [Matrix.det_mul] at hmul
    by_contra hnot
    have h0 : (1 - y • M).det = 0 :=
      not_not.mp ((not_iff_not.mpr isUnit_iff_ne_zero).mp hnot)
    rw [h0, zero_mul] at hmul
    have htwo : (1 - y • M) * (R + 1) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
      rw [Matrix.mul_add, Matrix.mul_one, hprod_right]
      module
    have hdet2 := congrArg Matrix.det htwo
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet2
    exact pow_ne_zero (Fintype.card n) two_ne_zero hdet2.symm
  have hcayley_eq_R : matCayley (y • M) = R := by
    rw [matCayley_def, ← hprod_left, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet_sub, Matrix.mul_one]
  have htrig_id :
      R = Real.cos δ • (1 : Matrix n n ℝ) + Real.sin δ • Mhat := by
    dsimp [R, δ, cayleyEulerAngle, Mhat, α]
    have hden : 1 + (y * γ) ^ 2 ≠ 0 := by positivity
    have hcos2 :
        Real.cos (2 * Real.arctan (y * γ)) = (1 - y ^ 2 * γ ^ 2) / (1 + y ^ 2 * γ ^ 2) := by
      rw [Real.cos_two_mul, Real.cos_sq_arctan]
      field_simp [hden]
      ring
    have hsin2 : Real.sin (2 * Real.arctan (y * γ)) = (2 * (y * γ)) / (1 + y ^ 2 * γ ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hsqrt : Real.sqrt (1 + (y * γ) ^ 2) ^ 2 = 1 + (y * γ) ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc
        2 * (y * γ / Real.sqrt (1 + (y * γ) ^ 2)) * (1 / Real.sqrt (1 + (y * γ) ^ 2))
            = (2 * (y * γ)) / (Real.sqrt (1 + (y * γ) ^ 2) ^ 2) := by ring
        _ = (2 * (y * γ)) / (1 + y ^ 2 * γ ^ 2) := by rw [hsqrt]; ring
    rw [hcos2, hsin2, smul_add, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      ring
    · congr 1
      field_simp [hγ.ne', h1α_ne]
  refine ⟨hcayley_eq_R, hcayley_eq_R.trans htrig_id, ?_, ?_⟩
  · have hMhat_sq : Mhat ^ 2 = -((1 : ℝ) ^ 2) • (1 : Matrix n n ℝ) := by
      have h1 := (generalizedEulerFormula hγ hMsq y).1
      simpa using h1
    have heul := (generalizedEulerFormula zero_lt_one hMhat_sq δ).2
    simp only [mul_one, inv_one, one_smul] at heul
    rw [hcayley_eq_R, htrig_id, ← heul]
  · rw [hcayley_eq_R, mem_orthogonalGroup_iff']
    exact hR_orth

/-- Equivalence of the sign-flipped complex Cayley transform
$\varphi(z) = \frac{1 - z}{1 + z}$ with $\phi(-z) = \frac{1 + (-z)}{1 - (-z)}$ for
$z \in \mathbb{C}$. -/
theorem rudinCayleyEq (z : ℂ) : (1 - z) / (1 + z) = (1 + (-z)) / (1 - (-z)) := by
  ring

end EulerCayley

/-! ### Padé–Cayley Reduction Lemma -/

section PadeCayleyReduction

/-- Odd-power polynomial coefficient $a^\ell_j = \prod_{r=0}^{2j} \eta^\ell_r$. -/
noncomputable def padeOddCoeff (l j : ℕ) : ℝ :=
  ∏ r ∈ Finset.range (2 * j + 1), padeEta l r

/-- Definitional unfolding of `Matrix.padeOddCoeff`. -/
lemma padeOddCoeff_def (l j : ℕ) :
    padeOddCoeff l j = ∏ r ∈ Finset.range (2 * j + 1), padeEta l r := by rfl

/-- Even-power polynomial coefficient $b^\ell_j = \prod_{r=0}^{2j-1} \eta^\ell_r$
(with $b^\ell_0 = 1$). -/
noncomputable def padeEvenCoeff (l j : ℕ) : ℝ :=
  ∏ r ∈ Finset.range (2 * j), padeEta l r

/-- Definitional unfolding of `Matrix.padeEvenCoeff`. -/
lemma padeEvenCoeff_def (l j : ℕ) :
    padeEvenCoeff l j = ∏ r ∈ Finset.range (2 * j), padeEta l r := by rfl

/-- The zeroth even-power diagonal Padé coefficient $b^\ell_0$ equals $1$. -/
@[simp]
lemma padeEvenCoeff_zero (l : ℕ) : padeEvenCoeff l 0 = 1 := by
  simp [padeEvenCoeff_def]

/-- For $\ell \ge 1$, the leading odd-power diagonal Padé coefficient $a^\ell_0 = \eta^\ell_0$
equals $1 / 2$. -/
@[simp]
lemma padeOddCoeff_zero {l : ℕ} (hl : 1 ≤ l) : padeOddCoeff l 0 = 1 / 2 := by
  simp only [padeOddCoeff_def, mul_zero, zero_add, Finset.prod_range_one, padeEta_def,
    Nat.cast_zero, sub_zero, mul_one]
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hl_ne]

/-- Odd-part polynomial $n_\ell(u) = \sum_{j=0}^{\lfloor(\ell-1)/2\rfloor} a^\ell_j u^j$. -/
noncomputable def padeOddPoly (l : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ((l + 1) / 2), padeOddCoeff l j * u ^ j

/-- Definitional unfolding of `Matrix.padeOddPoly`. -/
lemma padeOddPoly_def (l : ℕ) (u : ℝ) :
    padeOddPoly l u = ∑ j ∈ Finset.range ((l + 1) / 2), padeOddCoeff l j * u ^ j := by rfl

/-- Even-part polynomial $d_\ell(u) = \sum_{j=0}^{\lfloor\ell/2\rfloor} b^\ell_j u^j$. -/
noncomputable def padeEvenPoly (l : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l / 2 + 1), padeEvenCoeff l j * u ^ j

/-- Definitional unfolding of `Matrix.padeEvenPoly`. -/
lemma padeEvenPoly_def (l : ℕ) (u : ℝ) :
    padeEvenPoly l u = ∑ j ∈ Finset.range (l / 2 + 1), padeEvenCoeff l j * u ^ j := by rfl

/-- Auxiliary Cayley scaling parameter $\beta(\ell, c) = n_\ell(-c) / d_\ell(-c)$. -/
noncomputable def padeCayleyBeta (l : ℕ) (c : ℝ) : ℝ :=
  padeOddPoly l (-c) / padeEvenPoly l (-c)

/-- Definitional unfolding of `Matrix.padeCayleyBeta`. -/
lemma padeCayleyBeta_def (l : ℕ) (c : ℝ) :
    padeCayleyBeta l c = padeOddPoly l (-c) / padeEvenPoly l (-c) := by rfl

/-- At order $\ell = 0$, the even-part Padé polynomial evaluates to $1$. -/
@[simp]
lemma padeEvenPoly_zero (u : ℝ) : padeEvenPoly 0 u = 1 := by
  simp [padeEvenPoly_def]

/-- At order $\ell = 0$, the odd-part Padé polynomial vanishes identically. -/
@[simp]
lemma padeOddPoly_zero (u : ℝ) : padeOddPoly 0 u = 0 := by
  simp [padeOddPoly_def]

/-- At order $\ell = 0$, the Padé–Cayley scaling parameter $\beta(0, c)$ vanishes. -/
@[simp]
lemma padeCayleyBeta_zero (c : ℝ) : padeCayleyBeta 0 c = 0 := by
  simp [padeCayleyBeta_def]

/-- Splitting a finite sum over `Finset.range l` into even and odd indices. -/
lemma sumRangeEvenAddOdd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (l : ℕ) :
    ∑ k ∈ Finset.range l, f k =
      (∑ j ∈ Finset.range ((l + 1) / 2), f (2 * j)) +
        (∑ j ∈ Finset.range (l / 2), f (2 * j + 1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ]
      abel
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ, Finset.sum_range_succ]
      abel

/-- Algebraic decomposition $P_\ell(x) = d_\ell(-c) \cdot 1 + n_\ell(-c) \cdot x$ whenever
$x^2 = -c \cdot 1$ in an $\mathbb{R}$-algebra. -/
theorem diagPadePolyEqEvenAddMulOdd {A : Type*} [Ring A] [Algebra ℝ A]
    {x : A} {c : ℝ} (hx : x ^ 2 = (-c) • (1 : A)) (l : ℕ) :
    diagPadePoly l x = (padeEvenPoly l (-c)) • (1 : A) + (padeOddPoly l (-c)) • x := by
  have hx_even : ∀ j : ℕ, x ^ (2 * j) = ((-c) ^ j) • (1 : A) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, ih, hx, pow_succ]
      simp [mul_comm, smul_smul]
  have hx_odd : ∀ j : ℕ, x ^ (2 * j + 1) = ((-c) ^ j) • x := by
    intro j
    rw [pow_succ, hx_even j, smul_mul_assoc, one_mul]
  rw [diagPadePoly_eq_one_add_sum_prod, sumRangeEvenAddOdd]
  have heven_part :
      (1 : A) + ∑ j ∈ Finset.range (l / 2),
        (∏ r ∈ Finset.range (2 * j + 1 + 1), padeEta l r) • x ^ (2 * j + 1 + 1) =
      (padeEvenPoly l (-c)) • (1 : A) := by
    rw [padeEvenPoly_def, Finset.sum_range_succ', pow_zero, padeEvenCoeff_zero, mul_one,
      add_smul, one_smul, add_comm _ (1 : A)]
    congr 1
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [hidx, hx_even (j + 1), smul_smul]
    rfl
  have hodd_part :
      (∑ j ∈ Finset.range ((l + 1) / 2),
        (∏ r ∈ Finset.range (2 * j + 1), padeEta l r) • x ^ (2 * j + 1)) =
      (padeOddPoly l (-c)) • x := by
    simp only [padeOddPoly_def, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hx_odd j, smul_smul]
    rfl
  set S_even := ∑ j ∈ Finset.range (l / 2),
    (∏ r ∈ Finset.range (2 * j + 1 + 1), padeEta l r) • x ^ (2 * j + 1 + 1)
  set S_odd := ∑ j ∈ Finset.range ((l + 1) / 2),
    (∏ r ∈ Finset.range (2 * j + 1), padeEta l r) • x ^ (2 * j + 1)
  calc
    1 + (S_odd + S_even) = (1 + S_even) + S_odd := by abel
    _ = (padeEvenPoly l (-c)) • (1 : A) + (padeOddPoly l (-c)) • x := by
      rw [heven_part, hodd_part]

/-- If $X \in \mathbb{R}^{n \times n}$ satisfies $X^2 = -c I$ with $c \ge 0$, then
$I - s X$ is invertible for every $s \in \mathbb{R}$. -/
lemma isUnitDetOneSubSmulOfSqEqNeg {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : X ^ 2 = (-c) • (1 : Matrix n n ℝ))
    (s : ℝ) : IsUnit (1 - s • X).det := by
  have hpos : 0 < 1 + s ^ 2 * c := by positivity
  have hne : 1 + s ^ 2 * c ≠ 0 := hpos.ne'
  have hsq : (1 - s • X) * (1 + s • X) = (1 + s ^ 2 * c) • (1 : Matrix n n ℝ) := by
    calc
      (1 - s • X) * (1 + s • X)
          = 1 - (s ^ 2) • X ^ 2 := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, sq]
              module
      _ = 1 - (s ^ 2) • ((-c) • (1 : Matrix n n ℝ)) := by rw [hX]
      _ = (1 + s ^ 2 * c) • (1 : Matrix n n ℝ) := by
              rw [smul_smul, add_smul, one_smul]
              module
  have hsq' : (1 + s • X) * (1 - s • X) = (1 + s ^ 2 * c) • (1 : Matrix n n ℝ) := by
    calc
      (1 + s • X) * (1 - s • X)
          = 1 - (s ^ 2) • X ^ 2 := by
              simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, sq]
              module
      _ = 1 - (s ^ 2) • ((-c) • (1 : Matrix n n ℝ)) := by rw [hX]
      _ = (1 + s ^ 2 * c) • (1 : Matrix n n ℝ) := by
              rw [smul_smul, add_smul, one_smul]
              module
  let inv : Matrix n n ℝ := (1 + s ^ 2 * c)⁻¹ • (1 + s • X)
  have hmul : (1 - s • X) * inv = 1 := by
    dsimp [inv]
    rw [Matrix.mul_smul, hsq, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hmul' : inv * (1 - s • X) = 1 := by
    dsimp [inv]
    rw [Matrix.smul_mul, hsq', smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact (Matrix.isUnit_iff_isUnit_det (1 - s • X)).mp ⟨⟨1 - s • X, inv, hmul, hmul'⟩, rfl⟩

/-- Padé–Cayley reduction identity: if $X \in \mathbb{R}^{n \times n}$ satisfies $X^2 = -c I$,
$d_\ell(-c) \neq 0$, and $I - \beta(\ell, c) X$ is invertible, then
$g_\ell(X) = \phi(\beta(\ell, c) X)$. -/
theorem padeCayleyFormula {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {c : ℝ} (hX : X ^ 2 = (-c) • (1 : Matrix n n ℝ)) (l : ℕ)
    (hd : padeEvenPoly l (-c) ≠ 0)
    (hunit : IsUnit (1 - (padeCayleyBeta l c) • X).det) :
    diagPadeMat l X = matCayley ((padeCayleyBeta l c) • X) := by
  have hnegX : (-X) ^ 2 = (-c) • (1 : Matrix n n ℝ) := by
    rw [neg_sq]
    exact hX
  have hP_pos := diagPadePolyEqEvenAddMulOdd hX l
  have hP_neg := diagPadePolyEqEvenAddMulOdd hnegX l
  set d := padeEvenPoly l (-c)
  set n0 := padeOddPoly l (-c)
  set β := padeCayleyBeta l c
  have hP_pos' : diagPadePoly l X = d • (1 + β • X) := by
    rw [hP_pos, smul_add, smul_smul]
    have hdβ : d * β = n0 := mul_div_cancel₀ n0 hd
    rw [hdβ]
  have hP_neg' : diagPadePoly l (-X) = d • (1 - β • X) := by
    rw [hP_neg, smul_sub, smul_smul, smul_neg]
    have hdβ : d * β = n0 := mul_div_cancel₀ n0 hd
    rw [hdβ, sub_eq_add_neg]
  have hinv_neg : (diagPadePoly l (-X))⁻¹ = d⁻¹ • (1 - β • X)⁻¹ := by
    rw [hP_neg']
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hd, one_smul,
      Matrix.mul_nonsing_inv _ hunit]
  rw [diagPadeMat_def, matCayley_def, hP_pos', hinv_neg, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Padé–Cayley reduction for $c \ge 0$: if $X \in \mathbb{R}^{n \times n}$ satisfies
$X^2 = -c I$ with $c \ge 0$ and $d_\ell(-c) \neq 0$, then $g_\ell(X) = \phi(\beta(\ell, c) X)$
automatically without an explicit invertibility assumption. -/
theorem padeCayleyFormula_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : X ^ 2 = (-c) • (1 : Matrix n n ℝ))
    (l : ℕ) (hd : padeEvenPoly l (-c) ≠ 0) :
    diagPadeMat l X = matCayley ((padeCayleyBeta l c) • X) :=
  padeCayleyFormula hX l hd (isUnitDetOneSubSmulOfSqEqNeg hc hX _)

end PadeCayleyReduction

/-! ### Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Non-degenerate symplectic witness on `Fin 1`: the nonzero symmetric matrix
$C = \mathrm{diag}(1, 2) \in \mathbb{R}^{2\times 2}$ and step size $\tau = 1$ produce a
non-identity matrix $g_1(\tau J^{-1} C) \in \mathrm{Sp}_2(\mathbb{R})$. -/
theorem witness_padeSymplecticSchemeStep_fin1 :
    ∃ (C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (τ : ℝ),
      C ≠ 0 ∧ Cᵀ = C ∧ τ ≠ 0 ∧
        IsUnit (diagPadePoly 1 (-(τ • ((J (Fin 1) ℝ)⁻¹ * C)))).det ∧
        diagPadeMat 1 (τ • ((J (Fin 1) ℝ)⁻¹ * C)) ∈ symplecticGroup (Fin 1) ℝ ∧
        diagPadeMat 1 (τ • ((J (Fin 1) ℝ)⁻¹ * C)) ≠ 1 := by
  let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 0 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hC0 : C ≠ 0 := by
    intro h0
    have h := congrFun (congrFun h0 (Sum.inl 0)) (Sum.inl 0)
    simp [C] at h
  have hC_symm : Cᵀ = C := by
    dsimp [C]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_smul, Matrix.transpose_one]
  set F : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := (J (Fin 1) ℝ)⁻¹ * C
  have hF : F = Matrix.fromBlocks 0 ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-1) 0 := by
    dsimp [F, C]
    rw [Matrix.J_inv, Matrix.J, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
    simp
  have hFsq : F ^ 2 = (-2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    rw [sq, hF, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp [neg_smul]
  have hunit : IsUnit (diagPadePoly 1 (-((1 : ℝ) • F))).det := by
    rw [one_smul, diagPadePoly_one, smul_neg, ← sub_eq_add_neg]
    exact isUnitDetOneSubSmulOfSqEqNeg (by positivity) hFsq (1 / 2)
  refine ⟨C, (1 : ℝ), hC0, hC_symm, one_ne_zero, hunit,
    padeSymplecticSchemeStep hC_symm 1 1 hunit, ?_⟩
  rw [one_smul]
  have hP_pos : diagPadePoly 1 F = 1 + (1 / 2 : ℝ) • F := diagPadePoly_one F
  have hP_neg : diagPadePoly 1 (-F) = 1 - (1 / 2 : ℝ) • F := by
    rw [diagPadePoly_one, smul_neg, sub_eq_add_neg]
  have hprod :
      (1 - (1 / 2 : ℝ) • F) * ((2 / 3 : ℝ) • (1 + (1 / 2 : ℝ) • F)) = 1 := by
    rw [Matrix.mul_smul]
    have hdiff : (1 - (1 / 2 : ℝ) • F) * (1 + (1 / 2 : ℝ) • F) =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
      calc
        (1 - (1 / 2 : ℝ) • F) * (1 + (1 / 2 : ℝ) • F)
            = 1 - (1 / 4 : ℝ) • F ^ 2 := by
                simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, sq]
                module
        _ = 1 - (1 / 4 : ℝ) • ((-2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
                rw [hFsq]
        _ = (3 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
                rw [smul_smul]
                module
    rw [hdiff, smul_smul]
    norm_num
  have hinv : (diagPadePoly 1 (-F))⁻¹ = (2 / 3 : ℝ) • (1 + (1 / 2 : ℝ) • F) := by
    rw [hP_neg]
    exact Matrix.inv_eq_right_inv hprod
  have hmat :
      diagPadeMat 1 F =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) + (2 / 3 : ℝ) • F := by
    rw [diagPadeMat_def, hP_pos, hinv, Matrix.mul_smul]
    have hsq1 : (1 + (1 / 2 : ℝ) • F) * (1 + (1 / 2 : ℝ) • F) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) + F := by
      calc
        (1 + (1 / 2 : ℝ) • F) * (1 + (1 / 2 : ℝ) • F)
            = 1 + F + (1 / 4 : ℝ) • F ^ 2 := by
                simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
                  Matrix.smul_mul, Matrix.mul_smul, sq]
                module
        _ = 1 + F + (1 / 4 : ℝ) •
              ((-2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
                rw [hFsq]
        _ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) + F := by
                rw [smul_smul]
                module
    rw [hsq1, smul_add, smul_smul]
    norm_num
  intro h1
  have h00 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inl 0)
  rw [hmat] at h00
  have hF00 : F (Sum.inl 0) (Sum.inl 0) = 0 := by
    rw [hF]
    simp
  simp [hF00] at h00

/-- Sharpness witness showing that normalization $\hat{M} = \gamma^{-1} M$ in
`Matrix.cayleyEulerFormula` cannot be dropped: for the skew-symmetric matrix
$M = \begin{pmatrix} 0 & -2 \\ 2 & 0 \end{pmatrix}$ ($\gamma = 2$, $M^2 = -4 I_2$) at $y = 1/2$,
$\phi(y M) \neq \exp(\delta(y, \gamma) M)$. -/
theorem witness_cayleyEuler_unhatted_ne :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 0 then 2 else 0
    Mᵀ = -M ∧ M ^ 2 = -((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      matCayley ((1 / 2 : ℝ) • M) ≠ NormedSpace.exp (cayleyEulerAngle (1 / 2) 2 • M) := by
  intro M
  have hskew : Mᵀ = -M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hMsq : M ^ 2 = -((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply]
  refine ⟨hskew, hMsq, ?_⟩
  have hδ : cayleyEulerAngle (1 / 2) 2 = Real.pi / 2 := by
    rw [cayleyEulerAngle_def]
    norm_num [Real.arctan_one]
    ring
  have hce := (cayleyEulerFormula hskew (by norm_num : (0 : ℝ) < 2) hMsq (1 / 2)).2.1
  have hge := (generalizedEulerFormula (by norm_num : (0 : ℝ) < 2) hMsq (Real.pi / 2)).2
  rw [hδ, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at hce
  have hpi : Real.pi / 2 * 2 = Real.pi := by ring
  rw [hpi, Real.cos_pi, Real.sin_pi, zero_smul, add_zero] at hge
  intro heq
  rw [hce, hδ, hge] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp [M] at h00

end Witnesses

end Matrix
