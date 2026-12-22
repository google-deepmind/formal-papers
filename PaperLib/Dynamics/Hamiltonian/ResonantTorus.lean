module

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Resonant Lower-Dimensional Tori: Continuation and Linear Stability

Reusable perturbation-theoretic and spectral infrastructure for resonant lower-dimensional invariant
tori and periodic orbits in nearly integrable Hamiltonian systems: Melnikov nonresonance conditions,
$\ell^1$-twist nondegeneracy, canonical symplectic and block Hamiltonian spectral reduction,
asymptotic Banach-space Newton–Kantorovich continuation under singular linearization scaling
$\|L_0(\varepsilon)^{-1}\| \le C_2 |\varepsilon|^{-\alpha}$ ($2 \alpha < r + 1$), and order-$k$
and first-order secular orthogonality persistence obstructions along degenerate families.

## Main declarations

- `PaperLib.Dynamics.IsFirstMelnikovNonresonant`,
  `PaperLib.Dynamics.IsSecondMelnikovSumNonresonant`,
  `PaperLib.Dynamics.IsSecondMelnikovDiffNonresonant`,
  `PaperLib.Dynamics.IsSecondMelnikovNonresonant`,
  `PaperLib.Dynamics.isFirstMelnikovNonresonant_finOne_const_iff`,
  `PaperLib.Dynamics.isSecondMelnikovNonresonant_finOne_const_iff`
- `PaperLib.Dynamics.SatisfiesL1Twist`, `PaperLib.Dynamics.SatisfiesL1Twist.injective_mulVec`,
  `PaperLib.Dynamics.SatisfiesL1Twist.isUnit`, `PaperLib.Dynamics.SatisfiesL1Twist.diagonal`,
  `PaperLib.Dynamics.SatisfiesL1Twist.smul_one`
- `PaperLib.Dynamics.canonicalSymplecticMatrix`, `PaperLib.Dynamics.IsSymplecticMatrix`,
  `PaperLib.Dynamics.IsSymplecticMatrix.inv_eq`,
  `PaperLib.Dynamics.IsSymplecticMatrix.root_charpoly_spectral_symmetry`,
  `PaperLib.Dynamics.blockHamiltonianMatrix`, `PaperLib.Dynamics.blockHamiltonianMatrix_sq`,
  `PaperLib.Dynamics.det_fromBlocks_smul_one_neg_mul`,
  `PaperLib.Dynamics.isRoot_charpoly_blockHamiltonianMatrix_iff`,
  `PaperLib.Dynamics.isRoot_charpoly_blockHamiltonianMatrix_elliptic`,
  `PaperLib.Dynamics.isRoot_charpoly_blockHamiltonianMatrix_hyperbolic`
- `PaperLib.Dynamics.exists_continuation_of_asymptotic_kantorovich`
- `PaperLib.Dynamics.secular_orthogonality_order`,
  `PaperLib.Dynamics.secular_orthogonality_first_order`,
  `PaperLib.Dynamics.mulVec_deriv_eq_zero_of_family`,
  `PaperLib.Dynamics.secular_orthogonality_of_degenerate_family`
-/

public section

open Filter Matrix Polynomial Topology
open scoped Asymptotics

namespace PaperLib.Dynamics

/-! ### 1. Melnikov Nonresonance Conditions -/

section Melnikov
variable {d m : ℕ}

/-- First Melnikov nonresonance: $\sum_i k_i \omega_i + \Omega_j \neq 0$ for all $k, j$. -/
@[expose] def IsFirstMelnikovNonresonant (ω : Fin d → ℝ) (Ω : Fin m → ℝ) : Prop :=
  ∀ (k : Fin d → ℤ) (j : Fin m), ∑ i, (k i : ℝ) * ω i + Ω j ≠ 0

/-- Defining equality for `IsFirstMelnikovNonresonant`. -/
theorem isFirstMelnikovNonresonant_def (ω : Fin d → ℝ) (Ω : Fin m → ℝ) :
    IsFirstMelnikovNonresonant ω Ω =
      ∀ (k : Fin d → ℤ) (j : Fin m), ∑ i, (k i : ℝ) * ω i + Ω j ≠ 0 := rfl

/-- Second Melnikov sum nonresonance: $\sum_i k_i \omega_i + \Omega_j + \Omega_l \neq 0$ for
$k \neq 0$. -/
@[expose] def IsSecondMelnikovSumNonresonant (ω : Fin d → ℝ) (Ω : Fin m → ℝ) : Prop :=
  ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j + Ω l ≠ 0

/-- Defining equality for `IsSecondMelnikovSumNonresonant`. -/
theorem isSecondMelnikovSumNonresonant_def (ω : Fin d → ℝ) (Ω : Fin m → ℝ) :
    IsSecondMelnikovSumNonresonant ω Ω =
      ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j + Ω l ≠ 0 := rfl

/-- Second Melnikov difference nonresonance: $\sum_i k_i \omega_i + \Omega_j - \Omega_l \neq 0$
for $k \neq 0$. -/
@[expose] def IsSecondMelnikovDiffNonresonant (ω : Fin d → ℝ) (Ω : Fin m → ℝ) : Prop :=
  ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j - Ω l ≠ 0

/-- Defining equality for `IsSecondMelnikovDiffNonresonant`. -/
theorem isSecondMelnikovDiffNonresonant_def (ω : Fin d → ℝ) (Ω : Fin m → ℝ) :
    IsSecondMelnikovDiffNonresonant ω Ω =
      ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j - Ω l ≠ 0 := rfl

/-- Second Melnikov nonresonance, combining the sum and difference conditions for $k \neq 0$. -/
@[expose] def IsSecondMelnikovNonresonant (ω : Fin d → ℝ) (Ω : Fin m → ℝ) : Prop :=
  IsSecondMelnikovSumNonresonant ω Ω ∧ IsSecondMelnikovDiffNonresonant ω Ω

/-- Defining equality for `IsSecondMelnikovNonresonant`. -/
theorem isSecondMelnikovNonresonant_def (ω : Fin d → ℝ) (Ω : Fin m → ℝ) :
    IsSecondMelnikovNonresonant ω Ω =
      (IsSecondMelnikovSumNonresonant ω Ω ∧ IsSecondMelnikovDiffNonresonant ω Ω) := rfl

section MelnikovProps
variable {ω : Fin d → ℝ} {Ω : Fin m → ℝ}
@[grind =] theorem isFirstMelnikovNonresonant_iff :
    IsFirstMelnikovNonresonant ω Ω ↔
      ∀ (k : Fin d → ℤ) (j : Fin m), ∑ i, (k i : ℝ) * ω i + Ω j ≠ 0 := Iff.rfl

@[grind =] theorem isSecondMelnikovSumNonresonant_iff :
    IsSecondMelnikovSumNonresonant ω Ω ↔
      ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j + Ω l ≠ 0 := Iff.rfl

@[grind =] theorem isSecondMelnikovDiffNonresonant_iff :
    IsSecondMelnikovDiffNonresonant ω Ω ↔
      ∀ (k : Fin d → ℤ) (j l : Fin m), k ≠ 0 → ∑ i, (k i : ℝ) * ω i + Ω j - Ω l ≠ 0 := Iff.rfl

@[simp, grind =] theorem isSecondMelnikovNonresonant_iff :
    IsSecondMelnikovNonresonant ω Ω ↔
      IsSecondMelnikovSumNonresonant ω Ω ∧ IsSecondMelnikovDiffNonresonant ω Ω := Iff.rfl

/-- Under `IsFirstMelnikovNonresonant ω Ω`, every normal frequency `Ω j` is nonzero. -/
theorem IsFirstMelnikovNonresonant.normal_ne_zero (h : IsFirstMelnikovNonresonant ω Ω)
    (j : Fin m) : Ω j ≠ 0 := by simpa using h 0 j

/-- Under `IsFirstMelnikovNonresonant ω Ω`, $\sum_i k_i \omega_i - \Omega_j \neq 0$. -/
theorem IsFirstMelnikovNonresonant.sub_ne_zero (h : IsFirstMelnikovNonresonant ω Ω)
    (k : Fin d → ℤ) (j : Fin m) : ∑ i, (k i : ℝ) * ω i - Ω j ≠ 0 := by
  intro heq; apply h (-k) j
  have hsum : ∑ i, (((-k) i : ℤ) : ℝ) * ω i = -(∑ i, (k i : ℝ) * ω i) := by
    simp [Finset.sum_neg_distrib]
  linarith

/-- Under `IsSecondMelnikovSumNonresonant ω Ω`, $\sum_i k_i \omega_i - \Omega_j - \Omega_l \neq 0$
for $k \neq 0$. -/
theorem IsSecondMelnikovSumNonresonant.sub_sub_ne_zero (h : IsSecondMelnikovSumNonresonant ω Ω)
    {k : Fin d → ℤ} (hk : k ≠ 0) (j l : Fin m) : ∑ i, (k i : ℝ) * ω i - Ω j - Ω l ≠ 0 := by
  intro heq; apply h (-k) j l (neg_ne_zero.mpr hk)
  have hsum : ∑ i, (((-k) i : ℤ) : ℝ) * ω i = -(∑ i, (k i : ℝ) * ω i) := by
    simp [Finset.sum_neg_distrib]
  linarith

/-- Under `IsSecondMelnikovDiffNonresonant ω Ω`, $\sum_i k_i \omega_i - \Omega_j + \Omega_l \neq 0$
for $k \neq 0$. -/
theorem IsSecondMelnikovDiffNonresonant.sub_add_ne_zero (h : IsSecondMelnikovDiffNonresonant ω Ω)
    {k : Fin d → ℤ} (hk : k ≠ 0) (j l : Fin m) : ∑ i, (k i : ℝ) * ω i - Ω j + Ω l ≠ 0 := by
  intro heq; apply h k l j hk; linarith
end MelnikovProps

/-- Uniform single-frequency reduction of `IsFirstMelnikovNonresonant` for `d = 1`, `m > 0`. -/
theorem isFirstMelnikovNonresonant_finOne_const_iff (hm : 0 < m) (ω₀ Ω₀ : ℝ) :
    IsFirstMelnikovNonresonant (fun _ : Fin 1 ↦ ω₀) (fun _ : Fin m ↦ Ω₀) ↔
      ∀ k : ℤ, (k : ℝ) * ω₀ + Ω₀ ≠ 0 :=
  ⟨fun h k ↦ by simpa using h (fun _ ↦ k) ⟨0, hm⟩, fun h k _ ↦ by simpa using h (k 0)⟩

/-- Uniform single-frequency reduction of `IsSecondMelnikovSumNonresonant` (`d = 1`, `m > 0`). -/
theorem isSecondMelnikovSumNonresonant_finOne_const_iff (hm : 0 < m) (ω₀ Ω₀ : ℝ) :
    IsSecondMelnikovSumNonresonant (fun _ : Fin 1 ↦ ω₀) (fun _ : Fin m ↦ Ω₀) ↔
      ∀ k : ℤ, k ≠ 0 → (k : ℝ) * ω₀ + 2 * Ω₀ ≠ 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h k _ _ hk ↦ ?_⟩
  · have hk' : (fun _ : Fin 1 ↦ k) ≠ 0 := fun h0 ↦ hk (congrFun h0 0)
    simpa [two_mul, add_assoc] using h (fun _ ↦ k) ⟨0, hm⟩ ⟨0, hm⟩ hk'
  · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by fin_cases i; exact h0)
    simpa [two_mul, add_assoc] using h (k 0) hk0

/-- Uniform single-frequency reduction of `IsSecondMelnikovDiffNonresonant` (`d = 1`, `m > 0`). -/
theorem isSecondMelnikovDiffNonresonant_finOne_const_iff (hm : 0 < m) (ω₀ Ω₀ : ℝ) :
    IsSecondMelnikovDiffNonresonant (fun _ : Fin 1 ↦ ω₀) (fun _ : Fin m ↦ Ω₀) ↔ ω₀ ≠ 0 := by
  refine ⟨fun h hω ↦ ?_, fun hω k _ _ hk ↦ ?_⟩
  · have := h (fun _ ↦ 1) ⟨0, hm⟩ ⟨0, hm⟩ (fun h0 ↦ one_ne_zero (congrFun h0 0))
    simp [hω] at this
  · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (funext fun i ↦ by fin_cases i; exact h0)
    simpa using mul_ne_zero (Int.cast_ne_zero.mpr hk0) hω

/-- Uniform single-frequency reduction of `IsSecondMelnikovNonresonant` (`d = 1`, `m > 0`). -/
theorem isSecondMelnikovNonresonant_finOne_const_iff (hm : 0 < m) (ω₀ Ω₀ : ℝ) :
    IsSecondMelnikovNonresonant (fun _ : Fin 1 ↦ ω₀) (fun _ : Fin m ↦ Ω₀) ↔
      ω₀ ≠ 0 ∧ ∀ k : ℤ, k ≠ 0 → (k : ℝ) * ω₀ + 2 * Ω₀ ≠ 0 := by
  rw [isSecondMelnikovNonresonant_iff, isSecondMelnikovSumNonresonant_finOne_const_iff hm,
    isSecondMelnikovDiffNonresonant_finOne_const_iff hm, and_comm]

/-- Non-vacuity witness on `Fin 1`, `Fin 2`: `ω = 3`, `Ω = (1, 1)` satisfy both Melnikov
nonresonance conditions. -/
theorem exists_melnikovNonresonant :
    ∃ (ω : Fin 1 → ℝ) (Ω : Fin 2 → ℝ),
      IsFirstMelnikovNonresonant ω Ω ∧ IsSecondMelnikovNonresonant ω Ω := by
  refine ⟨fun _ ↦ 3, fun _ ↦ 1, ?_, ?_⟩
  · rw [isFirstMelnikovNonresonant_finOne_const_iff (by omega)]; intro k hk
    have : k * 3 + 1 = 0 := Int.cast_eq_zero.mp (by push_cast; linarith : ((k * 3 + 1 : ℤ) : ℝ) = 0)
    omega
  · rw [isSecondMelnikovNonresonant_finOne_const_iff (by omega)]
    refine ⟨by norm_num, fun k _ hk ↦ ?_⟩
    have : k * 3 + 2 = 0 := Int.cast_eq_zero.mp (by push_cast; linarith : ((k * 3 + 2 : ℤ) : ℝ) = 0)
    omega

/-- Negative witness on `Fin 1`, `Fin 2`: `ω = 1`, `Ω = (1, 1)` fail first and second-sum
Melnikov nonresonance. -/
theorem exists_not_melnikovNonresonant :
    ∃ (ω : Fin 1 → ℝ) (Ω : Fin 2 → ℝ),
      ¬ IsFirstMelnikovNonresonant ω Ω ∧ ¬ IsSecondMelnikovSumNonresonant ω Ω := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, ?_, ?_⟩
  · rw [isFirstMelnikovNonresonant_finOne_const_iff (by omega)]; push Not; exact ⟨-1, by norm_num⟩
  · rw [isSecondMelnikovSumNonresonant_finOne_const_iff (by omega)]; push Not
    exact ⟨-2, by omega, by norm_num⟩

/-- Negative witness on `Fin 1`, `Fin 2`: `ω = 0`, `Ω = (1, 1)` fail second-difference Melnikov
nonresonance. -/
theorem exists_not_isSecondMelnikovDiffNonresonant :
    ∃ (ω : Fin 1 → ℝ) (Ω : Fin 2 → ℝ), ¬ IsSecondMelnikovDiffNonresonant ω Ω :=
  ⟨fun _ ↦ 0, fun _ ↦ 1, by
    rw [isSecondMelnikovDiffNonresonant_finOne_const_iff (by omega)]; exact not_not.mpr rfl⟩
end Melnikov

/-! ### 2. The $\ell^1$-Twist Condition -/

section L1Twist
variable {ι : Type*} [Fintype ι]

/-- The $\ell^1$-twist condition on `C : Matrix ι ι ℝ` with constant `m`: $m > 0$ and
$m \sum_i |v_i| \le \sum_i |(C v)_i|$ for every $v : \iota \to \mathbb{R}$. -/
@[expose] def SatisfiesL1Twist (C : Matrix ι ι ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ∀ v : ι → ℝ, m * (∑ i, |v i|) ≤ ∑ i, |(C.mulVec v) i|

/-- Defining equality for `SatisfiesL1Twist`. -/
theorem satisfiesL1Twist_def (C : Matrix ι ι ℝ) (m : ℝ) :
    SatisfiesL1Twist C m = (0 < m ∧ ∀ v : ι → ℝ, m * (∑ i, |v i|) ≤ ∑ i, |(C.mulVec v) i|) := rfl

section L1TwistProps
variable {C : Matrix ι ι ℝ} {m : ℝ}
@[grind =] theorem satisfiesL1Twist_iff :
    SatisfiesL1Twist C m ↔ 0 < m ∧ ∀ v : ι → ℝ, m * (∑ i, |v i|) ≤ ∑ i, |(C.mulVec v) i| := Iff.rfl

/-- Positivity of the twist constant `m` under `SatisfiesL1Twist C m`. -/
theorem SatisfiesL1Twist.pos (h : SatisfiesL1Twist C m) : 0 < m := h.1

/-- The $\ell^1$ lower bound under `SatisfiesL1Twist C m`. -/
theorem SatisfiesL1Twist.bound (h : SatisfiesL1Twist C m) (v : ι → ℝ) :
    m * (∑ i, |v i|) ≤ ∑ i, |(C.mulVec v) i| := h.2 v

/-- Decreasing a positive twist constant preserves `SatisfiesL1Twist`. -/
theorem SatisfiesL1Twist.mono (h : SatisfiesL1Twist C m) {m' : ℝ} (hm' : 0 < m') (hle : m' ≤ m) :
    SatisfiesL1Twist C m' :=
  ⟨hm', fun v ↦
    (mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans (h.2 v)⟩

/-- Any matrix satisfying an $\ell^1$-twist condition acts injectively by `mulVec`. -/
theorem SatisfiesL1Twist.injective_mulVec (h : SatisfiesL1Twist C m) :
    Function.Injective C.mulVec := by
  intro v w hvw
  have hle : m * ∑ i, |(v - w) i| ≤ 0 := by simpa [Matrix.mulVec_sub, hvw] using h.2 (v - w)
  have hsum0 : ∑ i, |(v - w) i| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle h.1) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 i (Finset.mem_univ i)))

/-- Any real square matrix satisfying an $\ell^1$-twist condition is invertible (`IsUnit C`). -/
theorem SatisfiesL1Twist.isUnit [DecidableEq ι] (h : SatisfiesL1Twist C m) : IsUnit C :=
  Matrix.mulVec_injective_iff_isUnit.mp h.injective_mulVec

/-- Any real square matrix satisfying an $\ell^1$-twist condition has nonzero determinant. -/
theorem SatisfiesL1Twist.det_ne_zero [DecidableEq ι] (h : SatisfiesL1Twist C m) : C.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp h.isUnit)
end L1TwistProps

/-- A diagonal matrix with $|d_i| \ge m > 0$ satisfies `SatisfiesL1Twist` with constant $m$. -/
theorem SatisfiesL1Twist.diagonal [DecidableEq ι] {d : ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hd : ∀ i, m ≤ |d i|) : SatisfiesL1Twist (Matrix.diagonal d) m := by
  refine ⟨hm, fun v ↦ ?_⟩; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [Matrix.mulVec_diagonal, abs_mul]; exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)

/-- Every nonzero scalar matrix `c • 1` satisfies `SatisfiesL1Twist` with constant `|c|`. -/
theorem SatisfiesL1Twist.smul_one [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    SatisfiesL1Twist (c • (1 : Matrix ι ι ℝ)) |c| := by
  rw [show c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ c) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact SatisfiesL1Twist.diagonal (abs_pos.mpr hc) (fun _ ↦ le_rfl)

/-- Negative witness: on any nonempty finite index type, `0` fails `SatisfiesL1Twist`. -/
theorem not_satisfiesL1Twist_zero [Nonempty ι] (m : ℝ) :
    ¬ SatisfiesL1Twist (0 : Matrix ι ι ℝ) m := by
  rintro ⟨hm, hbound⟩
  have hle := hbound (fun _ ↦ 1)
  have hpos : 0 < m * (Fintype.card ι : ℝ) := mul_pos hm (Nat.cast_pos.mpr Fintype.card_pos)
  simp only [Matrix.zero_mulVec, Pi.zero_apply, abs_zero, Finset.sum_const_zero, abs_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hle
  linarith
end L1Twist

/-- Non-vacuity witness: the identity matrix satisfies `SatisfiesL1Twist` with constant `1`. -/
theorem exists_satisfiesL1Twist (ι : Type*) [Fintype ι] :
    ∃ (C : Matrix ι ι ℝ) (m : ℝ), SatisfiesL1Twist C m := by
  classical
  have h := SatisfiesL1Twist.smul_one (ι := ι) one_ne_zero
  simp only [one_smul, abs_one] at h
  exact ⟨1, 1, h⟩

/-! ### 3. Canonical Symplectic Linearization and Block Hamiltonian Spectra -/

section SymplecticAndBlockHamiltonian

/-- The canonical $2n \times 2n$ real symplectic matrix
$J_n = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$. -/
@[expose] def canonicalSymplecticMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Defining formula of `canonicalSymplecticMatrix`. -/
theorem canonicalSymplecticMatrix_def (n : ℕ) :
    canonicalSymplecticMatrix n = Matrix.fromBlocks 0 1 (-1) 0 := rfl

/-- Relation to Mathlib's `Matrix.J`: `canonicalSymplecticMatrix n = -Matrix.J (Fin n) ℝ`. -/
theorem canonicalSymplecticMatrix_eq_neg_J (n : ℕ) :
    canonicalSymplecticMatrix n = -Matrix.J (Fin n) ℝ := by
  rw [canonicalSymplecticMatrix_def, Matrix.J, Matrix.fromBlocks_neg]; simp

/-- Skew-symmetry $J_n^{\mathsf{T}} = -J_n$. -/
@[simp, grind =] theorem canonicalSymplecticMatrix_transpose (n : ℕ) :
    (canonicalSymplecticMatrix n)ᵀ = -canonicalSymplecticMatrix n := by
  rw [canonicalSymplecticMatrix_eq_neg_J, Matrix.transpose_neg, Matrix.J_transpose]

/-- Square identity $J_n^2 = -I_{2n}$. -/
@[simp, grind =] theorem canonicalSymplecticMatrix_mul_self (n : ℕ) :
    canonicalSymplecticMatrix n * canonicalSymplecticMatrix n = -1 := by
  rw [canonicalSymplecticMatrix_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.J_squared]

/-- Determinant identity $\det J_n = 1$. -/
@[simp, grind =] theorem canonicalSymplecticMatrix_det (n : ℕ) :
    (canonicalSymplecticMatrix n).det = 1 := by
  rw [canonicalSymplecticMatrix_eq_neg_J]
  exact SymplecticGroup.det_eq_one (SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ))

/-- Invertibility of `canonicalSymplecticMatrix n`. -/
theorem canonicalSymplecticMatrix_isUnit (n : ℕ) : IsUnit (canonicalSymplecticMatrix n) := by
  rw [Matrix.isUnit_iff_isUnit_det, canonicalSymplecticMatrix_det]; exact isUnit_one

/-- Inverse identity $J_n^{-1} = -J_n$. -/
@[simp, grind =] theorem canonicalSymplecticMatrix_inv (n : ℕ) :
    (canonicalSymplecticMatrix n)⁻¹ = -canonicalSymplecticMatrix n :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, canonicalSymplecticMatrix_mul_self, neg_neg])

/-- Predicate asserting that `M` is a real symplectic matrix: $M^{\mathsf{T}} J_n M = J_n$. -/
@[expose] def IsSymplecticMatrix {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Mᵀ * canonicalSymplecticMatrix n * M = canonicalSymplecticMatrix n

/-- Defining equality for `IsSymplecticMatrix`. -/
theorem isSymplecticMatrix_def {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticMatrix M = (Mᵀ * canonicalSymplecticMatrix n * M = canonicalSymplecticMatrix n) :=
  rfl

private lemma eval_charpoly_eq_det_smul_sub {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (M : Matrix α α R) (t : R) : M.charpoly.eval t = (t • (1 : Matrix α α R) - M).det := by
  rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]

/-- Conjugate spectral symmetry: roots of the complexified characteristic polynomial of any real
square matrix come in complex-conjugate pairs. -/
theorem root_charpoly_conj_of_real {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    {μ : ℂ} (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) := by
  rw [Polynomial.IsRoot, Matrix.charpoly_map] at hμ ⊢
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext r; simp
  rw [Polynomial.eval_map, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, hμ, map_zero]

section SymplecticProps
variable {n : ℕ} {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
@[simp, grind =] theorem isSymplecticMatrix_iff :
    IsSymplecticMatrix M ↔ Mᵀ * canonicalSymplecticMatrix n * M = canonicalSymplecticMatrix n :=
  Iff.rfl

/-- Equivalence with Mathlib's `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem isSymplecticMatrix_iff_mem_symplecticGroup :
    IsSymplecticMatrix M ↔ M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rw [isSymplecticMatrix_iff, SymplecticGroup.mem_iff', canonicalSymplecticMatrix_eq_neg_J]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- The identity matrix is symplectic. -/
theorem isSymplecticMatrix_one (n : ℕ) :
    IsSymplecticMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  simp [isSymplecticMatrix_iff]

/-- The canonical symplectic matrix `canonicalSymplecticMatrix n` is symplectic. -/
theorem isSymplecticMatrix_canonicalSymplecticMatrix (n : ℕ) :
    IsSymplecticMatrix (canonicalSymplecticMatrix n) := by
  rw [isSymplecticMatrix_iff_mem_symplecticGroup, canonicalSymplecticMatrix_eq_neg_J]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ)

/-- Negative witness: for `n > 0`, the zero matrix is not symplectic. -/
theorem not_isSymplecticMatrix_zero (hn : 0 < n) :
    ¬ IsSymplecticMatrix (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  intro h
  rw [isSymplecticMatrix_iff, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul] at h
  have hentry := congrArg (fun A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦
    A (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)) h
  simp [canonicalSymplecticMatrix_def] at hentry

/-- Every real symplectic matrix has determinant `1`. -/
theorem IsSymplecticMatrix.det_eq_one (hM : IsSymplecticMatrix M) : M.det = 1 :=
  SymplecticGroup.det_eq_one (isSymplecticMatrix_iff_mem_symplecticGroup.mp hM)

/-- Every real symplectic matrix is invertible (`IsUnit M`). -/
theorem IsSymplecticMatrix.isUnit (hM : IsSymplecticMatrix M) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, hM.det_eq_one]; exact isUnit_one

/-- Symplectic inverse formula $M^{-1} = -J_n M^{\mathsf{T}} J_n$. -/
theorem IsSymplecticMatrix.inv_eq (hM : IsSymplecticMatrix M) :
    M⁻¹ = -canonicalSymplecticMatrix n * Mᵀ * canonicalSymplecticMatrix n :=
  Matrix.inv_eq_left_inv <| by
    calc -canonicalSymplecticMatrix n * Mᵀ * canonicalSymplecticMatrix n * M
        = -canonicalSymplecticMatrix n * (Mᵀ * canonicalSymplecticMatrix n * M) := by
          simp [Matrix.mul_assoc]
      _ = -canonicalSymplecticMatrix n * canonicalSymplecticMatrix n := by rw [hM]
      _ = 1 := by rw [Matrix.neg_mul, canonicalSymplecticMatrix_mul_self, neg_neg]

/-- Every complex eigenvalue of a real symplectic matrix is nonzero. -/
theorem IsSymplecticMatrix.root_charpoly_ne_zero (hM : IsSymplecticMatrix M) {μ : ℂ}
    (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) : μ ≠ 0 := by
  intro h0; subst h0
  have hdet : (-(M.map (algebraMap ℝ ℂ))).det = 0 := by
    simpa [Polynomial.IsRoot, eval_charpoly_eq_det_smul_sub] using hμ
  rw [Matrix.det_neg, Fintype.card_sum, (Even.add_self (Fintype.card (Fin n))).neg_one_pow,
    one_mul] at hdet
  have hmap : (M.map (algebraMap ℝ ℂ)).det = 1 := by
    change ((algebraMap ℝ ℂ).mapMatrix M).det = 1; rw [← RingHom.map_det, hM.det_eq_one, map_one]
  exact one_ne_zero (hmap ▸ hdet)

/-- Reciprocal spectral symmetry: if $\mu \in \mathbb{C}$ is an eigenvalue of a real symplectic
matrix $M$, then $\mu^{-1}$ is also an eigenvalue. -/
theorem IsSymplecticMatrix.root_charpoly_inv (hM : IsSymplecticMatrix M) {μ : ℂ}
    (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ⁻¹ := by
  have hμ0 : μ ≠ 0 := hM.root_charpoly_ne_zero hμ
  set f : ℝ →+* ℂ := algebraMap ℝ ℂ; set MC := f.mapMatrix M
  set JC := f.mapMatrix (canonicalSymplecticMatrix n); change MC.charpoly.IsRoot μ at hμ
  have hMC_det0 : (μ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - MC).det = 0 := by
    simpa [Polynomial.IsRoot, eval_charpoly_eq_det_smul_sub] using hμ
  have hJC_sq : JC * JC = -1 := by
    rw [← map_mul, canonicalSymplecticMatrix_mul_self, map_neg, map_one]
  have hMC_mul_inv : MC * (-JC * MCᵀ * JC) = 1 := by
    have hmul : M * (-canonicalSymplecticMatrix n * Mᵀ * canonicalSymplecticMatrix n) = 1 := by
      rw [← hM.inv_eq]
      exact Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
    simpa [MC, JC, map_mul, map_neg, map_one, Matrix.transpose_map] using congrArg f.mapMatrix hmul
  have hdet_inv : (μ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - (-JC * MCᵀ * JC)).det =
      0 := by
    have hconj : μ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - (-JC * MCᵀ * JC) =
        (-JC) * (μ • 1 - MCᵀ) * JC := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        show (-JC) * JC = 1 by rw [Matrix.neg_mul, hJC_sq, neg_neg]]
    have hT : (μ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - MCᵀ).det = 0 := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.transpose_transpose]; exact hMC_det0
    rw [hconj, Matrix.det_mul, Matrix.det_mul, hT, mul_zero, zero_mul]
  have hfactor : μ⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - MC =
      ((-μ⁻¹) • MC) * (μ • 1 - (-JC * MCᵀ * JC)) := by
    rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      Matrix.smul_mul, hMC_mul_inv]
    simp [hμ0, sub_eq_add_neg, add_comm]
  change MC.charpoly.IsRoot μ⁻¹
  rw [Polynomial.IsRoot, eval_charpoly_eq_det_smul_sub, hfactor, Matrix.det_mul, hdet_inv, mul_zero]

/-- Combined reciprocal and conjugate spectral symmetry for real symplectic matrices. -/
theorem IsSymplecticMatrix.root_charpoly_spectral_symmetry (hM : IsSymplecticMatrix M) {μ : ℂ}
    (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    μ ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ⁻¹ ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (starRingEnd ℂ μ) :=
  ⟨hM.root_charpoly_ne_zero hμ, hM.root_charpoly_inv hμ, root_charpoly_conj_of_real hμ⟩
end SymplecticProps

section BlockHam
variable {n : ℕ}
/-- The *block Hamiltonian matrix*
$H(A, B) = \begin{pmatrix} 0 & A \\ -B & 0 \end{pmatrix}$ for $A, B \in M_n(\mathbb{R})$. -/
@[expose] def blockHamiltonianMatrix (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 A (-B) 0

/-- Defining formula of `blockHamiltonianMatrix`. -/
theorem blockHamiltonianMatrix_def (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockHamiltonianMatrix A B = Matrix.fromBlocks 0 A (-B) 0 := rfl

/-- The square of `blockHamiltonianMatrix A B` is block-diagonal with blocks `-(A * B)` and
`-(B * A)`. -/
theorem blockHamiltonianMatrix_sq (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockHamiltonianMatrix A B ^ 2 = Matrix.fromBlocks (-(A * B)) 0 0 (-(B * A)) := by
  rw [sq, blockHamiltonianMatrix_def, Matrix.fromBlocks_multiply]; simp

/-- Unconditional block determinant identity over any field `K`:
$\det \begin{pmatrix} \mu I_n & -A \\ B & \mu I_n \end{pmatrix} = \det(\mu^2 I_n + A B)$. -/
theorem det_fromBlocks_smul_one_neg_mul {K : Type*} [Field K]
    (A B : Matrix (Fin n) (Fin n) K) (μ : K) :
    (Matrix.fromBlocks (μ • (1 : Matrix (Fin n) (Fin n) K)) (-A) B (μ • 1)).det =
      (μ ^ 2 • (1 : Matrix (Fin n) (Fin n) K) + A * B).det := by
  by_cases hμ : μ = 0
  · subst hμ; simp only [zero_smul, sq, mul_zero, zero_add]
    let JK : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) K) (-1) 0
    have hJdet : JK.det = 1 := by
      rw [show JK = -Matrix.J (Fin n) K by dsimp [JK]; rw [Matrix.J, Matrix.fromBlocks_neg]; simp]
      exact SymplecticGroup.det_eq_one (SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) K))
    have hmul : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) K) (-A) B 0 * JK =
        Matrix.fromBlocks A 0 0 B := by dsimp [JK]; rw [Matrix.fromBlocks_multiply]; simp
    calc (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) K) (-A) B 0).det
        = (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) K) (-A) B 0 * JK).det := by
          rw [Matrix.det_mul, hJdet, mul_one]
      _ = (Matrix.fromBlocks A 0 0 B).det := by rw [hmul]
      _ = (A * B).det := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul]
  · have hlinv : (μ⁻¹ • (1 : Matrix (Fin n) (Fin n) K)) * (μ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul, Matrix.mul_one]
    let : Invertible (μ • (1 : Matrix (Fin n) (Fin n) K)) := invertibleOfLeftInverse _ _ hlinv
    rw [Matrix.det_fromBlocks₂₂, ← Matrix.det_mul, invOf_eq_left_inv hlinv]; congr 1
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul, sq]

/-- Exact characteristic polynomial evaluation identity for `blockHamiltonianMatrix A B`. -/
theorem eval_charpoly_blockHamiltonianMatrix (A B : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    ((blockHamiltonianMatrix A B).map (algebraMap ℝ ℂ)).charpoly.eval μ =
      ((-(A * B)).map (algebraMap ℝ ℂ)).charpoly.eval (μ ^ 2) := by
  set AC := A.map (algebraMap ℝ ℂ); set BC := B.map (algebraMap ℝ ℂ)
  rw [eval_charpoly_eq_det_smul_sub, eval_charpoly_eq_det_smul_sub]
  have h1 : μ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) -
      (blockHamiltonianMatrix A B).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (μ • 1) (-AC) BC (μ • 1) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [blockHamiltonianMatrix_def, AC, BC, hij]
  rw [h1, Matrix.map_neg _ (map_neg _), Matrix.map_mul, sub_neg_eq_add]
  exact det_fromBlocks_smul_one_neg_mul AC BC μ

/-- **Block Hamiltonian spectral reduction**: $\mu \in \mathbb{C}$ is an eigenvalue of
`blockHamiltonianMatrix A B` if and only if $\mu^2$ is an eigenvalue of $-(A B)$. -/
theorem isRoot_charpoly_blockHamiltonianMatrix_iff (A B : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    ((blockHamiltonianMatrix A B).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      ((-(A * B)).map (algebraMap ℝ ℂ)).charpoly.IsRoot (μ ^ 2) := by
  simp only [Polynomial.IsRoot, eval_charpoly_blockHamiltonianMatrix]

/-- Spectral reduction for scalar kinetic block `A = c • 1` (`c ≠ 0`): $\mu \in \mathbb{C}$ is an
eigenvalue of `blockHamiltonianMatrix (c • 1) B` iff $-\mu^2 / c$ is an eigenvalue of `B`. -/
theorem isRoot_charpoly_blockHamiltonianMatrix_smul_one_iff {c : ℝ} (hc : c ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ ↔
      (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-(μ ^ 2 / (c : ℂ))) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [isRoot_charpoly_blockHamiltonianMatrix_iff, Polynomial.IsRoot, Polynomial.IsRoot,
    eval_charpoly_eq_det_smul_sub, eval_charpoly_eq_det_smul_sub]
  have hmat : μ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (-(c • (1 : Matrix (Fin n) (Fin n) ℝ) * B)).map (algebraMap ℝ ℂ) =
      (-(c : ℂ)) • ((-(μ ^ 2 / (c : ℂ))) • 1 - B.map (algebraMap ℝ ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.neg_apply, Matrix.smul_mul, Matrix.one_mul, Complex.coe_algebraMap]
      field_simp [hcC]; push_cast; ring
    · simp [hij]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  exact mul_eq_zero_iff_left (pow_ne_zero n (neg_ne_zero.mpr hcC))

/-- If $\beta \in \mathbb{R}$ is an eigenvalue of $B$ and $\mu^2 = -c \beta$ ($c \neq 0$), then
$\mu$ is an eigenvalue of `blockHamiltonianMatrix (c • 1) B`. -/
theorem isRoot_charpoly_blockHamiltonianMatrix_smul_one_of_sq_eq {c β : ℝ} (hc : c ≠ 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hβ : B.charpoly.IsRoot β) {μ : ℂ}
    (hμ : μ ^ 2 = -((c : ℂ) * (β : ℂ))) :
    ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  rw [isRoot_charpoly_blockHamiltonianMatrix_smul_one_iff hc]
  have heq : -(μ ^ 2 / (c : ℂ)) = algebraMap ℝ ℂ β := by
    rw [hμ, neg_div, neg_neg, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc)]; rfl
  rw [heq, Polynomial.IsRoot, Matrix.charpoly_map, Polynomial.eval_map_apply,
    Polynomial.IsRoot.eq_zero hβ, map_zero]

/-- **Elliptic pair**: when $c \beta > 0$ and $\beta$ is a real eigenvalue of $B$,
$\pm i\sqrt{c\beta}$ are purely imaginary nonzero eigenvalues of
`blockHamiltonianMatrix (c • 1) B`. -/
theorem isRoot_charpoly_blockHamiltonianMatrix_elliptic {c β : ℝ} (hcβ : 0 < c * β)
    {B : Matrix (Fin n) (Fin n) ℝ} (hβ : B.charpoly.IsRoot β) :
    let μ₀ : ℂ := Complex.I * (Real.sqrt (c * β) : ℂ)
    μ₀.re = 0 ∧ μ₀.im ≠ 0 ∧
      ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ₀ ∧
      ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot (-μ₀) := by
  have hc : c ≠ 0 := fun h0 ↦ by simp [h0] at hcβ
  have hsq : (Complex.I * (Real.sqrt (c * β) : ℂ)) ^ 2 = -((c : ℂ) * (β : ℂ)) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hcβ.le, Complex.ofReal_mul]; ring
  refine ⟨by simp, by simpa using (Real.sqrt_pos.mpr hcβ).ne',
    isRoot_charpoly_blockHamiltonianMatrix_smul_one_of_sq_eq hc hβ hsq,
    isRoot_charpoly_blockHamiltonianMatrix_smul_one_of_sq_eq hc hβ (by rw [neg_sq]; exact hsq)⟩

/-- **Hyperbolic pair**: when $c \beta < 0$ and $\beta$ is a real eigenvalue of $B$,
$\pm \sqrt{-c\beta}$ are real nonzero eigenvalues of `blockHamiltonianMatrix (c • 1) B`. -/
theorem isRoot_charpoly_blockHamiltonianMatrix_hyperbolic {c β : ℝ} (hcβ : c * β < 0)
    {B : Matrix (Fin n) (Fin n) ℝ} (hβ : B.charpoly.IsRoot β) :
    let μ₀ : ℂ := (Real.sqrt (-(c * β)) : ℂ)
    μ₀.im = 0 ∧ μ₀.re ≠ 0 ∧
      ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot μ₀ ∧
      ((blockHamiltonianMatrix (c • 1) B).map (algebraMap ℝ ℂ)).charpoly.IsRoot (-μ₀) := by
  have hc : c ≠ 0 := fun h0 ↦ by simp [h0] at hcβ
  have hpos : 0 < -(c * β) := neg_pos.mpr hcβ
  have hsq : ((Real.sqrt (-(c * β)) : ℂ)) ^ 2 = -((c : ℂ) * (β : ℂ)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, Complex.ofReal_neg, Complex.ofReal_mul]
  refine ⟨by simp, by simpa using (Real.sqrt_pos.mpr hpos).ne',
    isRoot_charpoly_blockHamiltonianMatrix_smul_one_of_sq_eq hc hβ hsq,
    isRoot_charpoly_blockHamiltonianMatrix_smul_one_of_sq_eq hc hβ (by rw [neg_sq]; exact hsq)⟩
end BlockHam
end SymplecticAndBlockHamiltonian

/-! ### 4. Asymptotic Quantitative Newton–Kantorovich Continuation -/

section AsymptoticContinuation

/-- **Asymptotic quantitative Newton–Kantorovich continuation**: for a parameter-dependent Banach
space map $f(\varepsilon, \cdot) : E \to E$ whose residual at $x^*(\varepsilon)$ scales as
$O(|\varepsilon|^{r+1})$, whose linearization inverse scales as $O(|\varepsilon|^{-\alpha})$ with
$2 \alpha < r + 1$, and whose Fréchet derivative is uniformly $C_3$-Lipschitz on
$\overline{B}(x^*(\varepsilon), \rho)$, there exists $\varepsilon^* \in (0, \varepsilon_0]$ such
that for every $0 < |\varepsilon| < \varepsilon^*$ there is a zero
$x_{\mathrm{po}}(\varepsilon) \in \overline{B}(x^*(\varepsilon), \rho)$ with
$\|x_{\mathrm{po}}(\varepsilon) - x^*(\varepsilon)\| \le 2 C_2 C_1 |\varepsilon|^{r + 1 - \alpha}$,
unique in that closed ball. -/
theorem exists_continuation_of_asymptotic_kantorovich
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (xStar : ℝ → E) (L₀ : ℝ → E ≃L[ℝ] E)
    (r : ℕ) (α ε₀ ρ C₁ C₂ C₃ : ℝ) (hα : 2 * α < (r : ℝ) + 1)
    (hε₀ : 0 < ε₀) (hρ : 0 < ρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hdiff : ∀ ε, 0 < |ε| → |ε| < ε₀ →
      ∀ x ∈ Metric.closedBall (xStar ε) ρ, DifferentiableAt ℝ (f ε) x)
    (hderiv : ∀ ε, 0 < |ε| → |ε| < ε₀ → HasFDerivAt (f ε) (L₀ ε : E →L[ℝ] E) (xStar ε))
    (hres : ∀ ε, 0 < |ε| → |ε| < ε₀ → ‖f ε (xStar ε)‖ ≤ C₁ * |ε| ^ ((r : ℝ) + 1))
    (hinv : ∀ ε, 0 < |ε| → |ε| < ε₀ → ‖((L₀ ε).symm : E →L[ℝ] E)‖ ≤ C₂ * |ε| ^ (-α))
    (hlip : ∀ ε, 0 < |ε| → |ε| < ε₀ →
      ∀ x ∈ Metric.closedBall (xStar ε) ρ, ∀ y ∈ Metric.closedBall (xStar ε) ρ,
        ‖fderiv ℝ (f ε) x - fderiv ℝ (f ε) y‖ ≤ C₃ * ‖x - y‖) :
    ∃ εStar > 0, εStar ≤ ε₀ ∧ ∀ ε, 0 < |ε| → |ε| < εStar →
      ∃ x_po ∈ Metric.closedBall (xStar ε) ρ,
        f ε x_po = 0 ∧
        ‖x_po - xStar ε‖ ≤ (2 * C₂ * C₁) * |ε| ^ ((r : ℝ) + 1 - α) ∧
        ∀ y ∈ Metric.closedBall (xStar ε) (2 * C₂ * C₁ * |ε| ^ ((r : ℝ) + 1 - α)),
          f ε y = 0 → y = x_po := by
  set β : ℝ := (r : ℝ) + 1 - 2 * α; set γ : ℝ := (r : ℝ) + 1 - α
  have hβ : 0 < β := by dsimp [β]; linarith
  have hγ : 0 < γ := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; dsimp [γ]; linarith
  set M₁ : ℝ := C₂ ^ 2 * C₃ * (C₁ + 1); set M₂ : ℝ := 2 * C₂ * (C₁ + 1)
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  set δ₁ : ℝ := (1 / (4 * M₁)) ^ (1 / β); set δ₂ : ℝ := (ρ / M₂) ^ (1 / γ)
  refine ⟨min ε₀ (min δ₁ δ₂), lt_min hε₀ (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)), min_le_left _ _, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_lt₀ : |ε| < ε₀ := hε_lt.trans_le (min_le_left _ _)
  have hε_lt₁ : |ε| < δ₁ := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt₂ : |ε| < δ₂ := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set η : ℝ := C₂ * C₁ * |ε| ^ γ; set K : ℝ := C₂ * C₃ * |ε| ^ (-α)
  have hη_nonneg : 0 ≤ η := by positivity
  have hK_pos : 0 < K := by positivity
  have hKη_lt_half : K * η < 1 / 2 := by
    have hpow_β : |ε| ^ (-α) * |ε| ^ γ = |ε| ^ β := by
      rw [← Real.rpow_add hε_pos]; congr 1; dsimp [β, γ]; ring
    have hδ₁_pow : δ₁ ^ β = 1 / (4 * M₁) := by
      dsimp [δ₁]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hq : K * η < 1 / 4 := calc K * η
        = (C₂ ^ 2 * C₃ * C₁) * |ε| ^ β := by dsimp [K, η]; rw [← hpow_β]; ring
      _ ≤ M₁ * |ε| ^ β := mul_le_mul_of_nonneg_right (by dsimp [M₁]; nlinarith) (by positivity)
      _ < M₁ * (1 / (4 * M₁)) :=
          mul_lt_mul_of_pos_left (hδ₁_pow ▸ Real.rpow_lt_rpow hε_pos.le hε_lt₁ hβ) hM₁
      _ = 1 / 4 := by field_simp [hM₁.ne']
    linarith
  have h2η_lt_ρ : 2 * η < ρ := by
    have hδ₂_pow : δ₂ ^ γ = ρ / M₂ := by
      dsimp [δ₂]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    calc 2 * η = (2 * C₂ * C₁) * |ε| ^ γ := by dsimp [η]; ring
      _ ≤ M₂ * |ε| ^ γ := mul_le_mul_of_nonneg_right (by dsimp [M₂]; nlinarith) (by positivity)
      _ < M₂ * (ρ / M₂) :=
          mul_lt_mul_of_pos_left (hδ₂_pow ▸ Real.rpow_lt_rpow hε_pos.le hε_lt₂ hγ) hM₂
      _ = ρ := by field_simp [hM₂.ne']
  have hroot_le_2η :=
    PaperLib.Optimization.kantorovichSmallerRoot_le_two_mul_eta hη_nonneg hK_pos hKη_lt_half.le
  have hkant : PaperLib.Optimization.HasKantorovichConditionOn (Metric.closedBall (xStar ε) ρ)
      (xStar ε) (L₀ ε) η K (f ε) := by
    refine ⟨convex_closedBall _ _, Metric.mem_closedBall_self hρ.le, hη_nonneg, hK_pos,
      hKη_lt_half.le, Metric.closedBall_subset_closedBall (hroot_le_2η.trans h2η_lt_ρ.le),
      hdiff ε hε_pos hε_lt₀, (hderiv ε hε_pos hε_lt₀).fderiv, ?_, fun x hx y hy ↦ ?_⟩
    · calc ‖(L₀ ε).symm (f ε (xStar ε))‖
          ≤ ‖((L₀ ε).symm : E →L[ℝ] E)‖ * ‖f ε (xStar ε)‖ :=
            ((L₀ ε).symm : E →L[ℝ] E).le_opNorm _
        _ ≤ (C₂ * |ε| ^ (-α)) * (C₁ * |ε| ^ ((r : ℝ) + 1)) :=
            mul_le_mul (hinv ε hε_pos hε_lt₀) (hres ε hε_pos hε_lt₀) (norm_nonneg _) (by positivity)
        _ = η := by
            dsimp [η, γ]
            rw [show C₂ * |ε| ^ (-α) * (C₁ * |ε| ^ ((r : ℝ) + 1)) =
                C₂ * C₁ * (|ε| ^ (-α) * |ε| ^ ((r : ℝ) + 1)) by ring, ← Real.rpow_add hε_pos]
            congr 2; ring
    · calc ‖((L₀ ε).symm : E →L[ℝ] E).comp (fderiv ℝ (f ε) y - fderiv ℝ (f ε) x)‖
          ≤ ‖((L₀ ε).symm : E →L[ℝ] E)‖ * ‖fderiv ℝ (f ε) y - fderiv ℝ (f ε) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C₂ * |ε| ^ (-α)) * (C₃ * ‖y - x‖) :=
            mul_le_mul (hinv ε hε_pos hε_lt₀) (hlip ε hε_pos hε_lt₀ y hy x hx) (norm_nonneg _)
              (by positivity)
        _ = K * ‖y - x‖ := by dsimp [K]; ring
  obtain ⟨x_po, hx_ball, hfx, -, -, -, -⟩ := hkant.exists_root_and_tendsto_newtonIter
  have hdist_po : ‖x_po - xStar ε‖ ≤ 2 * η := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball; exact hx_ball.trans hroot_le_2η
  have h2η_eq : 2 * η = (2 * C₂ * C₁) * |ε| ^ ((r : ℝ) + 1 - α) := by dsimp [η, γ]; ring
  have h2η_lt_larger : 2 * η < PaperLib.Optimization.kantorovichLargerRoot η K :=
    (by rw [← one_div, lt_div_iff₀ hK_pos]; linarith : 2 * η < K⁻¹).trans_le
      (PaperLib.Optimization.inv_le_kantorovichLargerRoot hK_pos)
  refine ⟨x_po, Metric.closedBall_subset_closedBall (hroot_le_2η.trans h2η_lt_ρ.le) hx_ball, hfx,
    by rwa [← h2η_eq], fun y hy hfy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, ← h2η_eq] at hy
  exact ((hkant.existsUnique_root_in_openBall_largerRoot hKη_lt_half).unique
    ⟨Metric.closedBall_subset_closedBall (hroot_le_2η.trans h2η_lt_ρ.le) hx_ball,
      hdist_po.trans_lt h2η_lt_larger, hfx⟩
    ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy.trans h2η_lt_ρ.le,
      hy.trans_lt h2η_lt_larger, hfy⟩).symm

-- Non-vacuity witness on $\mathbb{R}$ with singular scaling $\alpha = 1$, $r = 2$:
-- $f(\varepsilon, x) = \varepsilon x + x^2 - \varepsilon^3$ around $x^*(\varepsilon) = 0$.
example :
    ∃ εStar > 0, εStar ≤ 1 ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < εStar →
      ∃ x_po ∈ Metric.closedBall (0 : ℝ) 1,
        ε * x_po + x_po ^ 2 - ε ^ 3 = 0 ∧ ‖x_po‖ ≤ 2 * |ε| ^ (2 : ℝ) := by
  let f : ℝ → ℝ → ℝ := fun ε x ↦ ε * x + x ^ 2 - ε ^ 3
  let L₀ : ℝ → ℝ ≃L[ℝ] ℝ := fun ε ↦ if hε : ε = 0 then ContinuousLinearEquiv.refl ℝ ℝ else
    { toFun := (ε * ·), invFun := (ε⁻¹ * ·), map_add' := mul_add ε
      map_smul' := fun _ _ ↦ by simp [mul_left_comm]
      left_inv := fun _ ↦ by simp [hε], right_inv := fun _ ↦ by simp [hε]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hderiv_all : ∀ ε x : ℝ,
      HasFDerivAt (f ε) ((ε + 2 * x) • ContinuousLinearMap.id ℝ ℝ) x := fun ε x ↦ by
    have h1 : HasDerivAt (f ε) (ε + 2 * x) x :=
      ((by simpa using (hasDerivAt_id x).const_mul ε : HasDerivAt (fun t ↦ ε * t) ε x).add
        (by simpa using hasDerivAt_pow 2 x)).sub_const (ε ^ 3)
    convert h1.hasFDerivAt using 1; ext; simp
  obtain ⟨εStar, hεStar_pos, hεStar_le, hcont⟩ :=
    exists_continuation_of_asymptotic_kantorovich f (fun _ ↦ 0) L₀ 2 1 1 1 1 1 2
      (by norm_num) one_pos one_pos (by norm_num) one_pos (by norm_num)
      (fun ε _ _ x _ ↦ (hderiv_all ε x).differentiableAt)
      (fun ε hε_pos _ ↦ by
        convert hderiv_all ε 0 using 1; ext; simp [L₀, abs_pos.mp hε_pos])
      (fun ε _ _ ↦ by
        simp only [f, mul_zero, zero_pow two_ne_zero, add_zero, zero_sub, norm_neg,
          Real.norm_eq_abs, abs_pow, one_mul]; norm_cast)
      (fun ε hε_pos _ ↦ by
        have hε : ε ≠ 0 := abs_pos.mp hε_pos
        have hsymm : ((L₀ ε).symm : ℝ →L[ℝ] ℝ) = ε⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
          ext; simp only [L₀, dite_eq_right, ContinuousLinearEquiv.coe_coe, smul_apply,
            ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, hε, not_false_eq_true]
          exact mul_one _
        rw [hsymm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_inv,
          one_mul, Real.rpow_neg_one])
      (fun ε _ _ x _ y _ ↦ by
        rw [(hderiv_all ε x).fderiv, (hderiv_all ε y).fderiv, ← sub_smul, norm_smul,
          ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          show ε + 2 * x - (ε + 2 * y) = 2 * (x - y) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
  refine ⟨εStar, hεStar_pos, hεStar_le, fun ε hε_pos hε_lt ↦ ?_⟩
  obtain ⟨x_po, hx_ball, hfx, hbound, -⟩ := hcont ε hε_pos hε_lt
  exact ⟨x_po, hx_ball, hfx, by simpa [show ((2 : ℕ) : ℝ) + 1 - 1 = 2 by norm_num] using hbound⟩
end AsymptoticContinuation

/-! ### 5. Secular Orthogonality and Degenerate-Family Persistence Obstructions -/

section SecularOrthogonality
section General
variable {n : ℕ} {F₀ : (Fin n → ℝ) → (Fin n → ℝ)} {A : Matrix (Fin n) (Fin n) ℝ} {P' : Fin n → ℝ}

/-- **Order-$k$ secular orthogonality**: if $A \in M_n(\mathbb{R})$ is symmetric with $A P' = 0$,
$G$ is continuous at $q_0$, $q(\varepsilon) \to q_0$, and both
$F_0(q(\varepsilon)) - A(q(\varepsilon) - q_0) = o(\varepsilon^k)$ and
$F_0(q(\varepsilon)) + \varepsilon^k G(q(\varepsilon)) = o(\varepsilon^k)$, then
$\sum_i G(q_0)_i P'_i = 0$. -/
theorem secular_orthogonality_order {k : ℕ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {q : ℝ → Fin n → ℝ}
    {q₀ : Fin n → ℝ} (hA_symm : A.IsSymm) (hA_ker : A.mulVec P' = 0)
    (hq_tend : Tendsto q (𝓝 0) (𝓝 q₀)) (hG_cont : ContinuousAt G q₀)
    (hF₀_lin : (fun ε ↦ F₀ (q ε) - A.mulVec (q ε - q₀)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ k))
    (h_eq : (fun ε ↦ F₀ (q ε) + ε ^ k • G (q ε)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ k)) :
    ∑ i, G q₀ i * P' i = 0 := by
  have hcomb : (fun ε ↦ A.mulVec (q ε - q₀) + ε ^ k • G (q ε)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ k) :=
    (h_eq.sub hF₀_lin).congr' (Eventually.of_forall fun ε ↦ by dsimp only; abel) EventuallyEq.rfl
  let φ : (Fin n → ℝ) →L[ℝ] ℝ :=
    ((LinearMap.mk₂ ℝ (fun u v : Fin n → ℝ ↦ ∑ i, u i * v i)
      (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp [Finset.mul_sum, mul_left_comm])).flip P').toContinuousLinearMap
  have hφ_apply : ∀ u : Fin n → ℝ, φ u = ∑ i, u i * P' i := fun _ ↦ rfl
  have hφ_A : ∀ v : Fin n → ℝ, φ (A.mulVec v) = 0 := fun v ↦ by
    change dotProduct (A.mulVec v) P' = 0
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.eq,
      hA_ker, zero_dotProduct]
  have hscalar : (fun ε : ℝ ↦ ε ^ k * ∑ i, G (q ε) i * P' i) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ k) := by
    have hbig : (fun ε ↦ φ (A.mulVec (q ε - q₀) + ε ^ k • G (q ε))) =O[𝓝 0]
        (fun ε ↦ A.mulVec (q ε - q₀) + ε ^ k • G (q ε)) :=
      Asymptotics.IsBigO.of_bound ‖φ‖ (Eventually.of_forall fun ε ↦ φ.le_opNorm _)
    refine (hbig.trans_isLittleO hcomb).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp only; rw [map_add, hφ_A, zero_add, map_smul, smul_eq_mul, hφ_apply]
  have htend_abs : Tendsto (fun ε ↦ |∑ i, G (q ε) i * P' i|) (𝓝[≠] (0 : ℝ))
      (𝓝 |∑ i, G q₀ i * P' i|) := by
    have ht0 : Tendsto (fun ε ↦ |φ (G (q ε))|) (𝓝 0) (𝓝 |φ (G q₀)|) :=
      (continuous_abs.continuousAt.comp (φ.continuous.continuousAt.comp hG_cont)).tendsto.comp
        hq_tend
    simpa only [hφ_apply] using ht0.mono_left nhdsWithin_le_nhds
  have hle_zero : |∑ i, G q₀ i * P' i| ≤ 0 := by
    by_contra hpos; push Not at hpos; set c : ℝ := |∑ i, G q₀ i * P' i| / 2
    have hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |∑ i, G (q ε) i * P' i| ≤ c := by
      filter_upwards [(hscalar.bound (half_pos hpos)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with ε hε hε0
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hε
      exact le_of_mul_le_mul_left (hε.trans_eq (mul_comm _ _)) (abs_pos.mpr (pow_ne_zero k hε0))
    have hlim : |∑ i, G q₀ i * P' i| ≤ c := le_of_tendsto htend_abs hbound
    dsimp [c] at hlim; linarith
  exact abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg _))

/-- **First-order secular orthogonality**: for a branch $q$ differentiable at $0$ with $q(0) = q_0$,
symmetric $A = D F_0(q_0)$ with $A P' = 0$, $F_0(q_0) = 0$, $F_1$ continuous at $q_0$, and
$F_0(q(\varepsilon)) + \varepsilon F_1(q(\varepsilon)) = o(\varepsilon)$, one has
$\sum_i F_1(q_0)_i P'_i = 0$. -/
theorem secular_orthogonality_first_order {F₁ : (Fin n → ℝ) → (Fin n → ℝ)} {q : ℝ → Fin n → ℝ}
    {q₀ : Fin n → ℝ} (hA_symm : A.IsSymm) (hA_ker : A.mulVec P' = 0)
    (hq0 : q 0 = q₀) (hq_diff : DifferentiableAt ℝ q 0) (hF₀_zero : F₀ q₀ = 0)
    (hF₀_diff : HasFDerivAt F₀ (Matrix.toLin' A).toContinuousLinearMap q₀)
    (hF₁_cont : ContinuousAt F₁ q₀)
    (h_eq : (fun ε ↦ F₀ (q ε) + ε • F₁ (q ε)) =o[𝓝 0] (fun ε : ℝ ↦ ε)) :
    ∑ i, F₁ q₀ i * P' i = 0 := by
  have hq_tend : Tendsto q (𝓝 0) (𝓝 q₀) := hq0 ▸ hq_diff.continuousAt.tendsto
  have hq_bigO : (fun ε : ℝ ↦ q ε - q₀) =O[𝓝 0] (fun ε : ℝ ↦ ε) := by
    simpa [hq0, sub_zero] using hq_diff.isBigO_sub
  have hF₀_o : (fun y ↦ F₀ y - A.mulVec (y - q₀)) =o[𝓝 q₀] (fun y ↦ y - q₀) := by
    simpa [hF₀_zero, Matrix.mulVecLin_apply] using hF₀_diff.isLittleO
  have hF₀_lin : (fun ε ↦ F₀ (q ε) - A.mulVec (q ε - q₀)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 1) :=
    ((hF₀_o.comp_tendsto hq_tend).trans_isBigO hq_bigO).congr'
      EventuallyEq.rfl (Eventually.of_forall fun ε ↦ (pow_one ε).symm)
  exact secular_orthogonality_order (k := 1) hA_symm hA_ker hq_tend hF₁_cont hF₀_lin
    (h_eq.congr' (Eventually.of_forall fun ε ↦ by simp) (Eventually.of_forall fun ε ↦ by simp))

/-- Tangent vectors to a zero family $F_0(P(t)) = 0$ lie in $\ker D F_0(P(\vartheta))$. -/
theorem mulVec_deriv_eq_zero_of_family {P : ℝ → Fin n → ℝ} {ϑ : ℝ}
    (hP_zero : ∀ᶠ t in 𝓝 ϑ, F₀ (P t) = 0) (hP_deriv : HasDerivAt P P' ϑ)
    (hF₀_diff : HasFDerivAt F₀ (Matrix.toLin' A).toContinuousLinearMap (P ϑ)) :
    A.mulVec P' = 0 := by
  have hcomp := hF₀_diff.comp_hasDerivAt ϑ hP_deriv
  have hzero := (hasDerivAt_const ϑ (0 : Fin n → ℝ)).congr_of_eventuallyEq hP_zero
  simpa [Matrix.mulVecLin_apply] using hcomp.unique hzero

/-- **Degenerate-family persistence obstruction**: along a zero family $F_0(P(t)) = 0$ near
$\vartheta$ with derivative $P'$ and symmetric $A = D F_0(P(\vartheta))$, any branch $q$
differentiable at $0$ with $q(0) = P(\vartheta)$ solving
$F_0(q(\varepsilon)) + \varepsilon F_1(q(\varepsilon)) = o(\varepsilon)$ ($F_1$ continuous at
$P(\vartheta)$) must satisfy $\sum_i F_1(P(\vartheta))_i P'_i = 0$. -/
theorem secular_orthogonality_of_degenerate_family {F₁ : (Fin n → ℝ) → (Fin n → ℝ)}
    {P : ℝ → Fin n → ℝ} {ϑ : ℝ} {q : ℝ → Fin n → ℝ}
    (hA_symm : A.IsSymm) (hP_zero : ∀ᶠ t in 𝓝 ϑ, F₀ (P t) = 0) (hP_deriv : HasDerivAt P P' ϑ)
    (hF₀_diff : HasFDerivAt F₀ (Matrix.toLin' A).toContinuousLinearMap (P ϑ))
    (hq0 : q 0 = P ϑ) (hq_diff : DifferentiableAt ℝ q 0) (hF₁_cont : ContinuousAt F₁ (P ϑ))
    (h_eq : (fun ε ↦ F₀ (q ε) + ε • F₁ (q ε)) =o[𝓝 0] (fun ε : ℝ ↦ ε)) :
    ∑ i, F₁ (P ϑ) i * P' i = 0 :=
  secular_orthogonality_first_order hA_symm
    (mulVec_deriv_eq_zero_of_family hP_zero hP_deriv hF₀_diff) hq0 hq_diff
    hP_zero.self_of_nhds hF₀_diff hF₁_cont h_eq
end General

-- Non-vacuity witness on $\mathbb{R}^2$: $P(t) = (0, t)$, $F_0(x_0, x_1) = (x_0, 0)$, and
-- $q(\varepsilon) = (-\varepsilon \vartheta, \vartheta)$ satisfy secular orthogonality.
example (ϑ : ℝ) :
    let F₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x 0 else 0
    let F₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x 1 else 0
    let P : ℝ → Fin 2 → ℝ := Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    let P' : Fin 2 → ℝ := Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) (1 : ℝ)
    let q : ℝ → Fin 2 → ℝ := fun ε i ↦ if i = 0 then -(ε * ϑ) else ϑ
    (∀ t, F₀ (P t) = 0) ∧ q 0 = P ϑ ∧ (∀ ε, F₀ (q ε) + ε • F₁ (q ε) = 0) ∧
      ∑ i, F₁ (P ϑ) i * P' i = 0 :=
  ⟨fun _ ↦ by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp,
    fun _ ↦ by ext i; fin_cases i <;> simp, by simp [Pi.single_apply]⟩

/-- Persistence obstruction witness on $\mathbb{R}^2$: $F_1(x) = (0, 1)$ violates secular
orthogonality along $P(t) = (0, t)$ for $F_0(x_0, x_1) = (x_0, 0)$, so no differentiable branch
emanating from $P(\vartheta)$ can solve
$F_0(q(\varepsilon)) + \varepsilon F_1(q(\varepsilon)) = o(\varepsilon)$. -/
theorem not_exists_branch_of_secular_obstruction (ϑ : ℝ) :
    let F₀ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ if i = 0 then x 0 else 0
    let F₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ i ↦ if i = 0 then 0 else 1
    let P : ℝ → Fin 2 → ℝ := Pi.single (M := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
    ¬ ∃ q : ℝ → Fin 2 → ℝ, q 0 = P ϑ ∧ DifferentiableAt ℝ q 0 ∧
        (fun ε ↦ F₀ (q ε) + ε • F₁ (q ε)) =o[𝓝 0] (fun ε : ℝ ↦ ε) := by
  intro F₀ F₁ P; rintro ⟨q, hq0, hq_diff, h_eq⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i ↦ if i = 0 then 1 else 0)
  have hF₀_eq : F₀ = (Matrix.toLin' A).toContinuousLinearMap := by
    ext x i; fin_cases i <;> simp [F₀, A, Matrix.mulVec_diagonal]
  have hF₀_diff : HasFDerivAt F₀ (Matrix.toLin' A).toContinuousLinearMap (P ϑ) := by
    rw [hF₀_eq]; exact (Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt
  have hP_zero : ∀ᶠ t in 𝓝 ϑ, F₀ (P t) = 0 :=
    Eventually.of_forall fun _ ↦ by ext i; fin_cases i <;> simp [F₀, P]
  have horth := secular_orthogonality_of_degenerate_family (Matrix.isSymm_diagonal _) hP_zero
    (hasDerivAt_single (1 : Fin 2) ϑ) hF₀_diff hq0 hq_diff continuousAt_const h_eq
  simp [Pi.single_apply] at horth
end SecularOrthogonality

end PaperLib.Dynamics
