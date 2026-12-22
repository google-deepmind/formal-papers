module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Truncated Bosonic Ladder Operators, Transmon Hamiltonians, and Single-Qubit Gates

This module formalizes finite-dimensional Fock-space truncations of bosonic creation and
annihilation operators on `Matrix (Fin N) (Fin N) ℂ`, their number and self-Kerr operators, the
truncated canonical commutation relation (CCR) defect, bosonic dipole coupling and its $N = 2$
Pauli-$Y$ identification, transmon Hamiltonians with Kerr anharmonicity, and unitary single-qubit
Hadamard and Pauli matrix gates.

## Main declarations

- `QuantumInformation.bosonAnnihilate`, `QuantumInformation.bosonCreate`,
  `QuantumInformation.bosonNumber`, `QuantumInformation.bosonSelfKerr`:
  truncated $N$-level bosonic annihilation, creation, number, and self-Kerr matrices.
- `QuantumInformation.bosonNumber_eq_diagonal`, `QuantumInformation.bosonNumber_isHermitian`,
  `QuantumInformation.bosonSelfKerr_eq_diagonal`, `QuantumInformation.bosonSelfKerr_eq_sq_sub`,
  `QuantumInformation.bosonSelfKerr_isHermitian`, `QuantumInformation.bosonSelfKerr_two_eq_zero`:
  diagonal normal forms, Hermiticity, unconditional Kerr identity $\hat{K}_N = \hat{n}_N^2 -
  \hat{n}_N$, and two-level Kerr vanishing.
- `QuantumInformation.bosonAnnihilate_mul_bosonCreate_eq_diagonal`,
  `QuantumInformation.bosonAnnihilate_mul_bosonCreate_sub_bosonNumber`,
  `QuantumInformation.bosonNumber_ne_annihilate_mul_create_sub_one`,
  `QuantumInformation.bosonCreate_mul_annihilate_mul_create_sub_one_eq`,
  `QuantumInformation.bosonCreate_mul_commutator_ne_bosonSelfKerr_three`:
  truncated CCR diagonal formula, commutator defect at the top level $N - 1$, failure of
  $a_N^\dagger a_N = a_N a_N^\dagger - I_N$ for all $N \ge 1$, exact boundary cancellation in
  $a_N^\dagger (a_N a_N^\dagger - I_N) a_N = \hat{K}_N$, and $N = 3, 4$ Kerr defect witnesses.
- `QuantumInformation.bosonDipoleHermitian`, `QuantumInformation.bosonDipoleHermitian_isHermitian`,
  `QuantumInformation.conjTranspose_bosonAnnihilate_sub_bosonCreate`,
  `QuantumInformation.bosonDipoleHermitian_two_eq_neg_pauliYMat`,
  `QuantumInformation.bosonAnnihilate_sub_bosonCreate_two_eq`:
  skew-Hermitian dipole generator $a_N - a_N^\dagger$, Hermitian coupling $i(a_N - a_N^\dagger)$,
  and exact $N = 2$ Pauli-$Y$ reduction.
- `QuantumInformation.transmonHamiltonian`, `QuantumInformation.transmonHamiltonian_eq_diagonal`,
  `QuantumInformation.transmonHamiltonian_isHermitian`,
  `QuantumInformation.transmonHamiltonian_two_eq_diagonal`,
  `QuantumInformation.transmonHamiltonian_three_eq_diagonal`:
  diagonal transmon Hamiltonian $\omega \hat{n}_N - \frac{\xi}{2}\hat{K}_N$, Hermiticity, and
  two-level harmonic vs three-level anharmonic spectra.
- `QuantumInformation.hadamardMat`, `QuantumInformation.hadamardMat_isHermitian`,
  `QuantumInformation.hadamardMat_mul_self`, `QuantumInformation.hadamardMat_sq`,
  `QuantumInformation.hadamardMat_mem_unitaryGroup`,
  `QuantumInformation.pauliXMat_map_mem_unitaryGroup`,
  `QuantumInformation.pauliZMat_map_mem_unitaryGroup`,
  `QuantumInformation.pauliYMat_mem_unitaryGroup`:
  single-qubit Hadamard and complexified Pauli unitary gates, together with `[Nontrivial]`
  Hermitian, unitary, and anharmonicity separation witnesses.

## References

* Ryan H. Vogt, N. Anders Petersson, *Binary Optimal Control Of Single-Flux-Quantum Pulse
  Sequences*, arXiv:2106.10329 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace QuantumInformation

section BosonicLadder

private lemma sqrt_natCast_mul_self (n : ℕ) :
    (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The truncated $N$-level bosonic annihilation matrix
$a_N \in \mathrm{Mat}_{N \times N}(\mathbb{C})$ with entries
$(a_N)_{i,j} = \sqrt{j}\,\delta_{i+1,j}$. -/
noncomputable def bosonAnnihilate (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j : Fin N ↦
    if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt ((j : ℕ) : ℝ) : ℂ) else 0

/-- Definitional matrix representation of `bosonAnnihilate`. -/
lemma bosonAnnihilate_def (N : ℕ) :
    bosonAnnihilate N =
      Matrix.of fun i j : Fin N ↦
        if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt ((j : ℕ) : ℝ) : ℂ) else 0 :=
  rfl

/-- Entrywise evaluation of `bosonAnnihilate`. -/
@[simp, grind =]
lemma bosonAnnihilate_apply (N : ℕ) (i j : Fin N) :
    bosonAnnihilate N i j =
      if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt ((j : ℕ) : ℝ) : ℂ) else 0 :=
  rfl

/-- The truncated $N$-level bosonic creation matrix
$a_N^\dagger \in \mathrm{Mat}_{N \times N}(\mathbb{C})$, defined as the conjugate transpose of
`bosonAnnihilate N`. -/
noncomputable def bosonCreate (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (bosonAnnihilate N)ᴴ

/-- Definitional expansion of `bosonCreate` as $(a_N)^\dagger$. -/
lemma bosonCreate_def (N : ℕ) : bosonCreate N = (bosonAnnihilate N)ᴴ :=
  rfl

/-- Entrywise evaluation of `bosonCreate`: $(a_N^\dagger)_{i,j} = \sqrt{i}\,\delta_{j+1, i}$. -/
@[simp, grind =]
lemma bosonCreate_apply (N : ℕ) (i j : Fin N) :
    bosonCreate N i j =
      if (j : ℕ) + 1 = (i : ℕ) then (Real.sqrt ((i : ℕ) : ℝ) : ℂ) else 0 := by
  rw [bosonCreate_def, Matrix.conjTranspose_apply, bosonAnnihilate_apply]
  split_ifs <;> simp

/-- The conjugate transpose of `bosonAnnihilate N` is `bosonCreate N`. -/
@[simp]
lemma conjTranspose_bosonAnnihilate (N : ℕ) : (bosonAnnihilate N)ᴴ = bosonCreate N :=
  rfl

/-- The conjugate transpose of `bosonCreate N` is `bosonAnnihilate N`. -/
@[simp]
lemma conjTranspose_bosonCreate (N : ℕ) : (bosonCreate N)ᴴ = bosonAnnihilate N := by
  rw [bosonCreate_def, Matrix.conjTranspose_conjTranspose]

/-- The truncated $N$-level bosonic number matrix $\hat{n}_N = a_N^\dagger a_N$. -/
noncomputable def bosonNumber (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  bosonCreate N * bosonAnnihilate N

/-- Definitional expansion of `bosonNumber` as $a_N^\dagger a_N$. -/
lemma bosonNumber_def (N : ℕ) : bosonNumber N = bosonCreate N * bosonAnnihilate N :=
  rfl

/-- Diagonal normal form of `bosonNumber N`: $\hat{n}_N = \mathrm{diag}(0, 1, \dots, N - 1)$. -/
theorem bosonNumber_eq_diagonal (N : ℕ) :
    bosonNumber N = Matrix.diagonal fun i : Fin N ↦ ((i : ℕ) : ℂ) := by
  ext i j
  rw [bosonNumber_def, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    cases hi : (i : ℕ) with
    | zero =>
      simp [hi]
    | succ m =>
      have hm : m < N := by omega
      let k₀ : Fin N := ⟨m, hm⟩
      have huniq : ∀ k : Fin N,
          bosonCreate N i k * bosonAnnihilate N k i = if k = k₀ then ((i : ℕ) : ℂ) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have hki : (k₀ : ℕ) + 1 = (i : ℕ) := by simp [k₀, hi]
          simp [hki, sqrt_natCast_mul_self]
        · have hne : (k : ℕ) + 1 ≠ (i : ℕ) := fun heq ↦ hk (Fin.ext (by simp [k₀]; omega))
          simp [hk, hne]
      simp_rw [huniq]
      simp [hi]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [bosonCreate_apply, bosonAnnihilate_apply]
      split_ifs <;> first | exact absurd (Fin.ext (by omega)) hij | simp

/-- Entrywise evaluation of `bosonNumber`. -/
@[simp, grind =]
lemma bosonNumber_apply (N : ℕ) (i j : Fin N) :
    bosonNumber N i j = if i = j then ((i : ℕ) : ℂ) else 0 := by
  rw [bosonNumber_eq_diagonal, Matrix.diagonal_apply]

/-- For every $N \in \mathbb{N}$, `bosonNumber N` is Hermitian. -/
theorem bosonNumber_isHermitian (N : ℕ) : (bosonNumber N).IsHermitian := by
  rw [bosonNumber_def, ← conjTranspose_bosonAnnihilate]
  exact Matrix.isHermitian_conjTranspose_mul_self (bosonAnnihilate N)

/-- The truncated $N$-level bosonic self-Kerr matrix
$\hat{K}_N = a_N^\dagger a_N^\dagger a_N a_N$. -/
noncomputable def bosonSelfKerr (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  bosonCreate N * bosonCreate N * bosonAnnihilate N * bosonAnnihilate N

/-- Definitional expansion of `bosonSelfKerr` as $a_N^\dagger a_N^\dagger a_N a_N$. -/
lemma bosonSelfKerr_def (N : ℕ) :
    bosonSelfKerr N = bosonCreate N * bosonCreate N * bosonAnnihilate N * bosonAnnihilate N :=
  rfl

/-- Diagonal normal form of `bosonSelfKerr N`: $\hat{K}_N = \mathrm{diag}(i(i-1))_{i=0}^{N-1}$. -/
theorem bosonSelfKerr_eq_diagonal (N : ℕ) :
    bosonSelfKerr N =
      Matrix.diagonal fun i : Fin N ↦ ((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1) := by
  have hmid :
      bosonSelfKerr N = bosonCreate N * bosonNumber N * bosonAnnihilate N := by
    rw [bosonSelfKerr_def, bosonNumber_def, Matrix.mul_assoc (bosonCreate N) (bosonCreate N),
      Matrix.mul_assoc]
  rw [hmid, bosonNumber_eq_diagonal]
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∀ k : Fin N,
      (Matrix.diagonal (fun m : Fin N ↦ ((m : ℕ) : ℂ)) * bosonAnnihilate N) k j =
        ((k : ℕ) : ℂ) * bosonAnnihilate N k j := fun k ↦ by
    rw [Matrix.diagonal_mul]
  simp_rw [hrow]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    cases hi : (i : ℕ) with
    | zero =>
      simp [hi]
    | succ m =>
      have hm : m < N := by omega
      let k₀ : Fin N := ⟨m, hm⟩
      have huniq : ∀ k : Fin N,
          bosonCreate N i k * (((k : ℕ) : ℂ) * bosonAnnihilate N k i) =
            if k = k₀ then ((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1) else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have hki : (k₀ : ℕ) + 1 = (i : ℕ) := by simp [k₀, hi]
          have hkc : ((k₀ : ℕ) : ℂ) = ((i : ℕ) : ℂ) - 1 := by simp [k₀, hi]
          simp only [↓reduceIte, bosonCreate_apply, hki, bosonAnnihilate_apply]
          calc
            (Real.sqrt ((i : ℕ) : ℝ) : ℂ) * (((k₀ : ℕ) : ℂ) * (Real.sqrt ((i : ℕ) : ℝ) : ℂ))
                = ((Real.sqrt ((i : ℕ) : ℝ) : ℂ) * (Real.sqrt ((i : ℕ) : ℝ) : ℂ)) *
                    ((k₀ : ℕ) : ℂ) := by ring
            _ = ((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1) := by
              rw [sqrt_natCast_mul_self, hkc]
        · have hne : (k : ℕ) + 1 ≠ (i : ℕ) := fun heq ↦ hk (Fin.ext (by simp [k₀]; omega))
          simp [hk, hne]
      simp_rw [huniq]
      simp [hi]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [bosonCreate_apply, bosonAnnihilate_apply]
      split_ifs <;> first | exact absurd (Fin.ext (by omega)) hij | simp

/-- Entrywise evaluation of `bosonSelfKerr`. -/
@[simp, grind =]
lemma bosonSelfKerr_apply (N : ℕ) (i j : Fin N) :
    bosonSelfKerr N i j =
      if i = j then ((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1) else 0 := by
  rw [bosonSelfKerr_eq_diagonal, Matrix.diagonal_apply]

/-- Unconditional Kerr identity for every finite truncation $N \in \mathbb{N}$:
$\hat{K}_N = \hat{n}_N^2 - \hat{n}_N$. -/
theorem bosonSelfKerr_eq_sq_sub (N : ℕ) :
    bosonSelfKerr N = bosonNumber N ^ 2 - bosonNumber N := by
  rw [bosonSelfKerr_eq_diagonal, bosonNumber_eq_diagonal, sq, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij]; ring

/-- For every $N \in \mathbb{N}$, `bosonSelfKerr N` is Hermitian. -/
theorem bosonSelfKerr_isHermitian (N : ℕ) : (bosonSelfKerr N).IsHermitian := by
  rw [bosonSelfKerr_eq_sq_sub]
  exact ((bosonNumber_isHermitian N).pow 2).sub (bosonNumber_isHermitian N)

/-- On the two-level qubit truncation $N = 2$, the self-Kerr operator vanishes: $\hat{K}_2 = 0$. -/
theorem bosonSelfKerr_two_eq_zero : bosonSelfKerr 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Diagonal normal form of $a_N a_N^\dagger$: entry $i$ equals $i + 1$ when $i + 1 < N$ and $0$ at
the top boundary $i = N - 1$. -/
theorem bosonAnnihilate_mul_bosonCreate_eq_diagonal (N : ℕ) :
    bosonAnnihilate N * bosonCreate N =
      Matrix.diagonal fun i : Fin N ↦
        if (i : ℕ) + 1 < N then ((i : ℕ) : ℂ) + 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    by_cases hlt : (i : ℕ) + 1 < N
    · let k₀ : Fin N := ⟨(i : ℕ) + 1, hlt⟩
      have huniq : ∀ k : Fin N,
          bosonAnnihilate N i k * bosonCreate N k i =
            if k = k₀ then ((i : ℕ) : ℂ) + 1 else 0 := by
        intro k
        by_cases hk : k = k₀
        · subst hk
          have hik : (i : ℕ) + 1 = (k₀ : ℕ) := rfl
          rw [bosonAnnihilate_apply, bosonCreate_apply]
          simp only [hik, ↓reduceIte, sqrt_natCast_mul_self]
          simp [k₀]
        · have hne : (i : ℕ) + 1 ≠ (k : ℕ) := fun heq ↦ hk (Fin.ext (by simp [k₀, heq]))
          simp [hk, hne]
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlt]
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (i : ℕ) + 1 ≠ (k : ℕ) := by omega
      simp [hne]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [bosonAnnihilate_apply, bosonCreate_apply]
      split_ifs <;> first | exact absurd (Fin.ext (by omega)) hij | simp

/-- Exact truncated CCR commutator $[a_N, a_N^\dagger] = a_N a_N^\dagger - \hat{n}_N$:
diagonal with $+1$ on levels $0 \le i < N - 1$ and $-(N - 1)$ at the boundary $i = N - 1$. -/
theorem bosonAnnihilate_mul_bosonCreate_sub_bosonNumber (N : ℕ) :
    bosonAnnihilate N * bosonCreate N - bosonNumber N =
      Matrix.diagonal fun i : Fin N ↦
        if (i : ℕ) + 1 < N then 1 else -((i : ℕ) : ℂ) := by
  rw [bosonAnnihilate_mul_bosonCreate_eq_diagonal, bosonNumber_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
    by_cases hlt : (i : ℕ) + 1 < N <;> simp [hlt]
  · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ hij, sub_zero]

/-- On every nonempty finite truncation ($N \ge 1$), the infinite-dimensional CCR rearrangement
$a_N^\dagger a_N = a_N a_N^\dagger - I_N$ is false. -/
theorem bosonNumber_ne_annihilate_mul_create_sub_one {N : ℕ} (hN : 0 < N) :
    bosonNumber N ≠ bosonAnnihilate N * bosonCreate N - 1 := by
  intro heq
  let iTop : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hval := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M iTop iTop) heq
  have hnotlt : ¬ (iTop : ℕ) + 1 < N := by simp [iTop]; omega
  rw [bosonNumber_apply, Matrix.sub_apply, bosonAnnihilate_mul_bosonCreate_eq_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply] at hval
  simp only [↓reduceIte, hnotlt] at hval
  have hre := congrArg Complex.re hval
  simp only [Complex.natCast_re, zero_sub, Complex.one_re, Complex.neg_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) (iTop : ℕ)]

/-- Sharpness witness for `bosonNumber_ne_annihilate_mul_create_sub_one`: at $N = 0$, the identity
holds vacuously on the subsingleton matrix algebra. -/
lemma bosonNumber_zero_eq_annihilate_mul_create_sub_one :
    bosonNumber 0 = bosonAnnihilate 0 * bosonCreate 0 - 1 := by
  ext i
  exact Fin.elim0 i

/-- Despite the boundary defect in $a_N a_N^\dagger - I_N \ne \hat{n}_N$, conjugating by
$a_N^\dagger (\cdot) a_N$ annihilates the boundary entry $N - 1$ and unconditionally recovers
$\hat{K}_N$ for every $N \in \mathbb{N}$. -/
theorem bosonCreate_mul_annihilate_mul_create_sub_one_eq (N : ℕ) :
    bosonCreate N * (bosonAnnihilate N * bosonCreate N - 1) * bosonAnnihilate N =
      bosonSelfKerr N := by
  rw [mul_sub, mul_one, sub_mul, ← mul_assoc (bosonCreate N) (bosonAnnihilate N) (bosonCreate N),
    mul_assoc (bosonCreate N * bosonAnnihilate N) (bosonCreate N) (bosonAnnihilate N),
    ← bosonNumber_def, ← sq, ← bosonSelfKerr_eq_sq_sub]

/-- At $N = 3$, inserting the actual truncated commutator $[a_3, a_3^\dagger] = a_3 a_3^\dagger -
\hat{n}_3$ between $a_3^\dagger$ and $a_3$ does not yield `bosonSelfKerr 3`. -/
theorem bosonCreate_mul_commutator_ne_bosonSelfKerr_three :
    bosonCreate 3 * (bosonAnnihilate 3 * bosonCreate 3 - bosonNumber 3) * bosonAnnihilate 3 ≠
      bosonSelfKerr 3 := by
  intro heq
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) heq
  simp [Matrix.mul_apply, bosonAnnihilate_mul_bosonCreate_sub_bosonNumber] at h11

/-- At $N = 3$, substituting $a_3 a_3^\dagger - I_3$ for one factor of $\hat{n}_3$ in
$\hat{n}_3^2 - \hat{n}_3$ breaks the Kerr relation at the top level $i = 2$. -/
theorem bosonNumber_mul_annihilate_mul_create_sub_one_sub_ne_bosonSelfKerr_three :
    bosonNumber 3 * (bosonAnnihilate 3 * bosonCreate 3 - 1) - bosonNumber 3 ≠
      bosonSelfKerr 3 := by
  intro heq
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) heq
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, bosonSelfKerr_apply] at h22
  simp [bosonAnnihilate_mul_bosonCreate_eq_diagonal] at h22
  norm_num at h22

/-- At $N = 4$, substituting $a_4 a_4^\dagger - I_4$ for both occurrences of $\hat{n}_4$ in
$\hat{n}_4^2 - \hat{n}_4$ fails at the top level $i = 3$ (yielding $2$ instead of $6$). -/
theorem annihilate_mul_create_sub_one_sq_sub_ne_bosonSelfKerr_four :
    (bosonAnnihilate 4 * bosonCreate 4 - 1) ^ 2 - (bosonAnnihilate 4 * bosonCreate 4 - 1) ≠
      bosonSelfKerr 4 := by
  intro heq
  have h33 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 3 3) heq
  rw [Matrix.sub_apply, sq, Matrix.mul_apply, Fin.sum_univ_four, bosonSelfKerr_apply] at h33
  simp [bosonAnnihilate_mul_bosonCreate_eq_diagonal] at h33
  norm_num at h33

end BosonicLadder

section DipoleTransmonGates

/-- The Hermitian bosonic dipole coupling matrix $i(a_N - a_N^\dagger)$. -/
noncomputable def bosonDipoleHermitian (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • (bosonAnnihilate N - bosonCreate N)

/-- Definitional expansion of `bosonDipoleHermitian`. -/
lemma bosonDipoleHermitian_def (N : ℕ) :
    bosonDipoleHermitian N = Complex.I • (bosonAnnihilate N - bosonCreate N) :=
  rfl

/-- Entrywise evaluation of `bosonDipoleHermitian`. -/
@[simp, grind =]
lemma bosonDipoleHermitian_apply (N : ℕ) (i j : Fin N) :
    bosonDipoleHermitian N i j =
      if (i : ℕ) + 1 = (j : ℕ) then Complex.I * (Real.sqrt ((j : ℕ) : ℝ) : ℂ)
      else if (j : ℕ) + 1 = (i : ℕ) then -(Complex.I * (Real.sqrt ((i : ℕ) : ℝ) : ℂ))
      else 0 := by
  rw [bosonDipoleHermitian_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    bosonAnnihilate_apply, bosonCreate_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · have hji : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
    simp [hij, hji]
  · by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · simp [hij, hji]
    · simp [hij, hji]

/-- The dipole difference $a_N - a_N^\dagger$ is skew-Hermitian:
$(a_N - a_N^\dagger)^\dagger = -(a_N - a_N^\dagger)$. -/
theorem conjTranspose_bosonAnnihilate_sub_bosonCreate (N : ℕ) :
    (bosonAnnihilate N - bosonCreate N)ᴴ = -(bosonAnnihilate N - bosonCreate N) := by
  rw [Matrix.conjTranspose_sub, conjTranspose_bosonAnnihilate, conjTranspose_bosonCreate, neg_sub]

/-- For every $N \in \mathbb{N}$, `bosonDipoleHermitian N` is Hermitian. -/
theorem bosonDipoleHermitian_isHermitian (N : ℕ) : (bosonDipoleHermitian N).IsHermitian := by
  rw [Matrix.IsHermitian, bosonDipoleHermitian_def, Matrix.conjTranspose_smul,
    conjTranspose_bosonAnnihilate_sub_bosonCreate, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

/-- On the two-level qubit truncation $N = 2$, the Hermitian dipole coupling equals $-Y$. -/
theorem bosonDipoleHermitian_two_eq_neg_pauliYMat :
    bosonDipoleHermitian 2 = -pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- On the two-level qubit truncation $N = 2$, $a_2 - a_2^\dagger = i Y$. -/
theorem bosonAnnihilate_sub_bosonCreate_two_eq :
    bosonAnnihilate 2 - bosonCreate 2 = Complex.I • pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The truncated $N$-level transmon Hamiltonian
$H_{\mathrm{tr}}(N; \omega, \xi) = \omega \hat{n}_N - \frac{\xi}{2} \hat{K}_N$. -/
noncomputable def transmonHamiltonian (N : ℕ) (ω ξ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (ω : ℂ) • bosonNumber N - ((ξ / 2 : ℝ) : ℂ) • bosonSelfKerr N

/-- Definitional expansion of `transmonHamiltonian`. -/
lemma transmonHamiltonian_def (N : ℕ) (ω ξ : ℝ) :
    transmonHamiltonian N ω ξ =
      (ω : ℂ) • bosonNumber N - ((ξ / 2 : ℝ) : ℂ) • bosonSelfKerr N :=
  rfl

/-- Diagonal normal form of `transmonHamiltonian N ω ξ`. -/
theorem transmonHamiltonian_eq_diagonal (N : ℕ) (ω ξ : ℝ) :
    transmonHamiltonian N ω ξ =
      Matrix.diagonal fun i : Fin N ↦
        (ω : ℂ) * ((i : ℕ) : ℂ) -
          ((ξ / 2 : ℝ) : ℂ) * (((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1)) := by
  ext i j
  by_cases hij : i = j <;>
    simp [transmonHamiltonian_def, bosonNumber_apply, bosonSelfKerr_apply, hij]

/-- Entrywise evaluation of `transmonHamiltonian`. -/
@[simp, grind =]
lemma transmonHamiltonian_apply (N : ℕ) (ω ξ : ℝ) (i j : Fin N) :
    transmonHamiltonian N ω ξ i j =
      if i = j then
        (ω : ℂ) * ((i : ℕ) : ℂ) -
          ((ξ : ℂ) / 2) * (((i : ℕ) : ℂ) * (((i : ℕ) : ℂ) - 1))
      else 0 := by
  rw [transmonHamiltonian_eq_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

/-- For every $N \in \mathbb{N}$ and real parameters $\omega, \xi \in \mathbb{R}$,
`transmonHamiltonian N ω ξ` is Hermitian. -/
theorem transmonHamiltonian_isHermitian (N : ℕ) (ω ξ : ℝ) :
    (transmonHamiltonian N ω ξ).IsHermitian := by
  rw [transmonHamiltonian_def]
  exact ((bosonNumber_isHermitian N).smul (Complex.conj_ofReal ω)).sub
    ((bosonSelfKerr_isHermitian N).smul (Complex.conj_ofReal (ξ / 2)))

/-- At $N = 2$, the Kerr term vanishes, reducing `transmonHamiltonian 2 ω ξ` to
$\omega \hat{n}_2$. -/
theorem transmonHamiltonian_two_eq (ω ξ : ℝ) :
    transmonHamiltonian 2 ω ξ = (ω : ℂ) • bosonNumber 2 := by
  rw [transmonHamiltonian_def, bosonSelfKerr_two_eq_zero, smul_zero, sub_zero]

/-- Concrete diagonal characterization of `transmonHamiltonian 2 ω ξ`: $\mathrm{diag}(0, \omega)$.
-/
theorem transmonHamiltonian_two_eq_diagonal (ω ξ : ℝ) :
    transmonHamiltonian 2 ω ξ =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 0 else (ω : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete diagonal characterization of `transmonHamiltonian 3 ω ξ`:
$\mathrm{diag}(0, \omega, 2\omega - \xi)$. -/
theorem transmonHamiltonian_three_eq_diagonal (ω ξ : ℝ) :
    transmonHamiltonian 3 ω ξ =
      Matrix.diagonal fun i : Fin 3 ↦
        match i with
        | 0 => 0
        | 1 => (ω : ℂ)
        | 2 => 2 * (ω : ℂ) - (ξ : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; ring

/-- On the three-level transmon truncation, the $|1\rangle \to |2\rangle$ transition energy
equals $\omega - \xi$. -/
theorem transmonHamiltonian_three_gap_sub (ω ξ : ℝ) :
    transmonHamiltonian 3 ω ξ 2 2 - transmonHamiltonian 3 ω ξ 1 1 = (ω : ℂ) - (ξ : ℂ) := by
  simp
  ring

/-- The single-qubit Hadamard matrix
$H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional expansion of `hadamardMat`. -/
lemma hadamardMat_def :
    hadamardMat =
      ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -1 else 1 :=
  rfl

/-- Entrywise evaluation of `hadamardMat`. -/
@[simp, grind =]
lemma hadamardMat_apply (i j : Fin 2) :
    hadamardMat i j =
      if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [hadamardMat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases h : i = 1 ∧ j = 1 <;> simp [h]

/-- The single-qubit Hadamard matrix is symmetric ($H^{\mathsf{T}} = H$). -/
lemma hadamardMat_isSymm : hadamardMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit Hadamard matrix is Hermitian ($H^\dagger = H$). -/
theorem hadamardMat_isHermitian : hadamardMat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

/-- The single-qubit Hadamard matrix is an involution: $H \cdot H = I_2$. -/
@[simp]
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self]

/-- The square of the single-qubit Hadamard matrix equals the identity: $H^2 = I_2$. -/
theorem hadamardMat_sq : hadamardMat ^ 2 = 1 := by
  rw [sq, hadamardMat_mul_self]

/-- The single-qubit Hadamard matrix belongs to the $2 \times 2$ unitary group $\mathrm{U}(2)$. -/
theorem hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardMat_isHermitian.eq,
    hadamardMat_mul_self]

/-- The trace of the single-qubit Hadamard matrix vanishes: $\mathrm{tr}(H) = 0$. -/
@[simp]
lemma hadamardMat_trace : hadamardMat.trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- The determinant of the single-qubit Hadamard matrix equals $-1$: $\det(H) = -1$. -/
@[simp]
lemma hadamardMat_det : hadamardMat.det = -1 := by
  norm_num [Matrix.det_fin_two, inv_sqrt_two_mul_self]

/-- Conjugating the complexified Pauli-$X$ matrix by `hadamardMat` yields the complexified
Pauli-$Z$ matrix: $H X_{\mathbb{C}} H = Z_{\mathbb{C}}$. -/
theorem hadamardMat_mul_pauliXMat_mul_hadamardMat :
    hadamardMat * pauliXMat.map Complex.ofReal * hadamardMat = pauliZMat.map Complex.ofReal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self]

/-- Conjugating the complexified Pauli-$Z$ matrix by `hadamardMat` yields the complexified
Pauli-$X$ matrix: $H Z_{\mathbb{C}} H = X_{\mathbb{C}}$. -/
theorem hadamardMat_mul_pauliZMat_mul_hadamardMat :
    hadamardMat * pauliZMat.map Complex.ofReal * hadamardMat = pauliXMat.map Complex.ofReal := by
  calc
    hadamardMat * pauliZMat.map Complex.ofReal * hadamardMat
        = hadamardMat * (hadamardMat * pauliXMat.map Complex.ofReal * hadamardMat) *
            hadamardMat := by rw [hadamardMat_mul_pauliXMat_mul_hadamardMat]
    _ = (hadamardMat * hadamardMat) * pauliXMat.map Complex.ofReal *
          (hadamardMat * hadamardMat) := by simp only [Matrix.mul_assoc]
    _ = pauliXMat.map Complex.ofReal := by rw [hadamardMat_mul_self, one_mul, mul_one]

/-- The complexified Pauli-$X$ matrix belongs to $\mathrm{U}(2)$. -/
theorem pauliXMat_map_mem_unitaryGroup :
    pauliXMat.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The complexified Pauli-$Z$ matrix belongs to $\mathrm{U}(2)$. -/
theorem pauliZMat_map_mem_unitaryGroup :
    pauliZMat.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit Pauli-$Y$ matrix belongs to $\mathrm{U}(2)$. -/
theorem pauliYMat_mem_unitaryGroup : pauliYMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliYMat_conjTranspose,
    pauliYMat_mul_self]

end DipoleTransmonGates

section Witnesses

/-- Concrete `[Nontrivial]` positive Hermiticity witness on `Matrix (Fin 2) (Fin 2) ℂ`:
`bosonNumber 2` is Hermitian. -/
theorem bosonNumber_two_isHermitian : (bosonNumber 2).IsHermitian :=
  bosonNumber_isHermitian 2

/-- Negative Hermiticity witness for $N \ge 2$: `bosonAnnihilate N` is not Hermitian. -/
theorem not_isHermitian_bosonAnnihilate {N : ℕ} (hN : 2 ≤ N) :
    ¬ (bosonAnnihilate N).IsHermitian := by
  intro h
  have h10 := h.apply ⟨1, by omega⟩ ⟨0, by omega⟩
  simp at h10

/-- Concrete `[Nontrivial]` negative Hermiticity witness on `Matrix (Fin 2) (Fin 2) ℂ`:
`bosonAnnihilate 2` is not Hermitian (contrasting with `bosonNumber_two_isHermitian`). -/
theorem not_isHermitian_bosonAnnihilate_two : ¬ (bosonAnnihilate 2).IsHermitian :=
  not_isHermitian_bosonAnnihilate le_rfl

/-- Negative unitary-group witness for $N \ge 1$: `bosonAnnihilate N` is not unitary. -/
theorem bosonAnnihilate_not_mem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    bosonAnnihilate N ∉ Matrix.unitaryGroup (Fin N) ℂ := by
  intro hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  let iTop : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have htop := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M iTop iTop) hU
  have hne : ∀ k : Fin N, (iTop : ℕ) + 1 ≠ (k : ℕ) := fun k ↦ by simp [iTop]; omega
  simp [Matrix.mul_apply, hne] at htop

/-- Concrete `[Nontrivial]` negative unitary-group witness on `Matrix (Fin 2) (Fin 2) ℂ`:
`bosonAnnihilate 2` is not in `Matrix.unitaryGroup (Fin 2) ℂ` (contrasting with
`hadamardMat_mem_unitaryGroup`). -/
theorem bosonAnnihilate_two_not_mem_unitaryGroup :
    bosonAnnihilate 2 ∉ Matrix.unitaryGroup (Fin 2) ℂ :=
  bosonAnnihilate_not_mem_unitaryGroup (by decide)

/-- Nonzero anharmonicity guard witness at $N = 3$, $\omega = 5$, $\xi = 0.25$:
`transmonHamiltonian 3 5 0.25` differs from the harmonic Hamiltonian
`transmonHamiltonian 3 5 0` at the $|2\rangle$ energy level. -/
theorem transmonHamiltonian_three_witness_ne :
    transmonHamiltonian 3 5 0.25 ≠ transmonHamiltonian 3 5 0 := by
  intro heq
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) heq
  simp at h22
  norm_num at h22

/-- Concrete three-level anharmonicity gap witness at $\omega = 5$, $\xi = 0.25$: the
$|1\rangle \to |2\rangle$ transition energy differs from the $|0\rangle \to |1\rangle$ energy. -/
theorem transmonHamiltonian_three_gap_witness :
    transmonHamiltonian 3 5 0.25 2 2 - transmonHamiltonian 3 5 0.25 1 1 ≠
      transmonHamiltonian 3 5 0.25 1 1 - transmonHamiltonian 3 5 0.25 0 0 := by
  simp
  norm_num

/-- Contrast witness at $N = 2$: `transmonHamiltonian 2 5 0.25` agrees identically with the
harmonic Hamiltonian `transmonHamiltonian 2 5 0`. -/
theorem transmonHamiltonian_two_witness_eq :
    transmonHamiltonian 2 5 0.25 = transmonHamiltonian 2 5 0 := by
  rw [transmonHamiltonian_two_eq, transmonHamiltonian_two_eq]

end Witnesses

end QuantumInformation
