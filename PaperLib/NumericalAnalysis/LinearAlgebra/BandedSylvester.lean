module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Dist

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Banded Truncation, Periodic Corner Wrap-Around, and Woodbury-Decoupled Sylvester Solvers

Reusable direct-solver infrastructure for banded and nearly banded real Sylvester equations
`A * X + X * B = C`:

1. **Banded truncation & diagonal-scaling closure**: bridge `Matrix.isBanded_self_iff_natDist`
   for `Matrix.IsBanded` (`DiagonalSparsity.Diagonals`), symmetric `k`-band truncation
   `Matrix.bandedPart`, diagonal scaling and `λ • 1` shift closure, symmetry preservation, and
   `Fin 3` witnesses.
2. **Periodic wrap-around**: rank-2 splitting `A = bandedPart k A + U * Vᵀ` (`Matrix.periodicWrapU`,
   `Matrix.periodicWrapV`), vanishing when `A.IsBanded k k`, trailing-index support localization,
   and `Fin 4` non-vacuity witness.
3. **Spectral Sylvester decoupling**: orthogonal diagonalization of symmetric `B`, column
   decoupling `(A + λ_j • 1) *ᵥ y_j = c̃_j`, explicit `Matrix.sylvesterDiagSolve`, and uniqueness.
4. **Similarity-PSD shifts & Woodbury solver**: invertibility of `c • (M⁻¹ * K) + μ • 1`,
   eigenvalue nonnegativity of `M⁻¹ * K`, `Matrix.woodburyColSolve`, and
   `Matrix.sylvesterWoodburySolve` with capacitance invertibility and uniqueness.

## Main declarations

* `Matrix.isBanded_self_iff_natDist`, `Matrix.bandedPart`, `Matrix.isBanded_bandedPart`,
  `Matrix.bandedPart_eq_self_of_isBanded`, `Matrix.IsBanded.diagonal`,
  `Matrix.IsBanded.diagonal_mul`, `Matrix.IsBanded.mul_diagonal`, `Matrix.IsBanded.add_smul_one`,
  `Matrix.bandedPart_diagonal_mul`, `Matrix.isSymm_bandedPart`,
  `Matrix.exists_isBanded_and_not_fin_three`.
* `Matrix.periodicWrapU`, `Matrix.periodicWrapV`, `Matrix.eq_bandedPart_add_periodicWrap`,
  `Matrix.periodicWrapU_zero_of_isBanded`, `Matrix.periodicWrapV_zero_of_isBanded`,
  `Matrix.periodicWrapU_mul_transpose_periodicWrapV_eq_zero_of_isBanded`,
  `Matrix.periodicWrapU_apply_one_eq_zero_of_lt_sub`,
  `Matrix.periodicWrapV_apply_zero_eq_zero_of_lt_sub`,
  `Matrix.exists_periodicWrap_decomp_fin_four`.
* `Matrix.transpose_eigenvectorUnitary_mul_self`, `Matrix.eigenvectorUnitary_mul_transpose_self`,
  `Matrix.isSymm_spectral_eq_mul_diagonal_mul_transpose`,
  `Matrix.isSymm_mul_eigenvectorUnitary_eq_mul_diagonal`, `Matrix.sylvester_eq_iff_diagonalized`,
  `Matrix.sylvester_eq_iff_decoupled_cols`, `Matrix.sylvesterDiagSolve`,
  `Matrix.sylvesterDiagSolve_spec`, `Matrix.eq_sylvesterDiagSolve_of_sylvester`,
  `Matrix.existsUnique_sylvester_of_isSymm_isUnit_shift`.
* `Matrix.isUnit_smul_inv_mul_add_smul_one`, `Matrix.nonneg_of_inv_mul_posSemidef_mulVec_eq_smul`,
  `Matrix.isUnit_capacitance_of_isUnit_add_mul_transpose`,
  `Matrix.woodbury_inv_add_mul_transpose_of_isUnit`, `Matrix.woodburyColSolve`,
  `Matrix.woodburyColSolve_eq_inv_mulVec`, `Matrix.add_mul_transpose_mulVec_woodburyColSolve`,
  `Matrix.sylvesterWoodburySolve`, `Matrix.isUnit_shifted_woodbury_of_posDef`,
  `Matrix.sylvesterWoodburySolve_eq_sylvesterDiagSolve`, `Matrix.sylvesterWoodburySolve_spec`,
  `Matrix.eq_sylvesterWoodburySolve_of_posDef`, `Matrix.existsUnique_sylvester_woodbury_of_posDef`.

## References

* Joy Saha, Jun Yang, Peimeng Yin, *Low-cost non-iterative Sylvester solvers for dynamical
  low-rank approximation of reaction-diffusion equations*, arXiv:2610.18419 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Symmetric half-bandwidth bridge and banded-part truncation on `Fin m` -/

section BandedZero

variable {m : ℕ} {R : Type*} [Zero R]

/-- Symmetric `(k, k)`-bandedness `A.IsBanded k k` is equivalent to vanishing whenever
`k < Nat.dist i.val j.val`. -/
theorem isBanded_self_iff_natDist (A : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    A.IsBanded k k ↔ ∀ i j : Fin m, k < Nat.dist i.val j.val → A i j = 0 := by
  rw [isBanded_def]
  refine ⟨fun h i j hd ↦ h i j ?_, fun h i j hd ↦ h i j ?_⟩ <;>
    (simp only [Nat.dist_eq_max_sub_min] at hd ⊢; omega)

/-- Truncation of `A : Matrix (Fin m) (Fin m) R` to the `k`-band around the main diagonal. -/
def bandedPart (k : ℕ) (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if Nat.dist i.val j.val ≤ k then A i j else 0

/-- Definitional expansion of `Matrix.bandedPart`. -/
theorem bandedPart_def (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    bandedPart k A = Matrix.of fun i j ↦ if Nat.dist i.val j.val ≤ k then A i j else 0 := rfl

@[simp, grind =] theorem bandedPart_apply (k : ℕ) (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    bandedPart k A i j = if Nat.dist i.val j.val ≤ k then A i j else 0 := rfl

/-- The `k`-banded truncation `bandedPart k A` is `(k, k)`-banded. -/
theorem isBanded_bandedPart (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    (bandedPart k A).IsBanded k k :=
  (isBanded_self_iff_natDist _ k).mpr fun _ _ hij ↦ by simp [not_le.mpr hij]

/-- A `(k, k)`-banded matrix equals its own `k`-banded truncation. -/
theorem bandedPart_eq_self_of_isBanded {k : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsBanded k k) : bandedPart k A = A := by
  have hA' := (isBanded_self_iff_natDist A k).mp hA
  ext i j; rw [bandedPart_apply]; split_ifs with h
  · rfl
  · exact (hA' i j (not_le.mp h)).symm

/-- Every diagonal matrix is `(l, u)`-banded for all `l, u`. -/
theorem IsBanded.diagonal (l u : ℕ) (d : Fin m → R) : (Matrix.diagonal d).IsBanded l u :=
  fun _ _ hgt ↦ diagonal_apply_ne d fun h ↦ by subst h; omega

/-- Banded truncation preserves symmetry. -/
theorem isSymm_bandedPart {k : ℕ} {A : Matrix (Fin m) (Fin m) R} (hA : A.IsSymm) :
    (bandedPart k A).IsSymm := by
  ext i j; simp only [transpose_apply, bandedPart_apply, Nat.dist_comm j.val i.val, hA.apply i j]

end BandedZero

section BandedAlgebra

variable {m : ℕ} {R : Type*}

/-- Left multiplication by a diagonal matrix preserves `(l, u)`-bandedness. -/
theorem IsBanded.diagonal_mul [NonAssocSemiring R] {l u : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsBanded l u) (d : Fin m → R) : (Matrix.diagonal d * A).IsBanded l u :=
  fun i j hgt ↦ by rw [Matrix.diagonal_mul, hA i j hgt, mul_zero]

/-- Right multiplication by a diagonal matrix preserves `(l, u)`-bandedness. -/
theorem IsBanded.mul_diagonal [NonAssocSemiring R] {l u : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsBanded l u) (d : Fin m → R) : (A * Matrix.diagonal d).IsBanded l u :=
  fun i j hgt ↦ by rw [Matrix.mul_diagonal, hA i j hgt, zero_mul]

/-- Adding a scalar multiple of `1` preserves `(l, u)`-bandedness. -/
theorem IsBanded.add_smul_one [AddZeroClass R] [One R] {S : Type*} [SMulZeroClass S R] {l u : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsBanded l u) (c : S) :
    (A + c • (1 : Matrix (Fin m) (Fin m) R)).IsBanded l u :=
  hA.add ((IsBanded.one m l u).smul c)

/-- Left diagonal scaling commutes with `k`-banded truncation. -/
theorem bandedPart_diagonal_mul [NonAssocSemiring R] (k : ℕ) (d : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R) :
    bandedPart k (Matrix.diagonal d * A) = Matrix.diagonal d * bandedPart k A := by
  ext i j; simp only [bandedPart_apply, diagonal_mul]; split_ifs <;> simp

end BandedAlgebra

section BandedWitness

/-- Concrete positive and negative witnesses for `Matrix.IsBanded 1 1` on
`Matrix (Fin 3) (Fin 3) ℝ`: a tridiagonal matrix with nonzero off-diagonal entries satisfies
`IsBanded 1 1`, whereas a matrix with a nonzero `(0, 2)` corner entry does not. -/
theorem exists_isBanded_and_not_fin_three :
    Nontrivial (Matrix (Fin 3) (Fin 3) ℝ) ∧
      (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsBanded 1 1 ∧ A 0 1 ≠ 0) ∧
      (∃ B : Matrix (Fin 3) (Fin 3) ℝ, ¬ B.IsBanded 1 1) := by
  have hnt : Nontrivial (Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 3) (0 : Fin 3))⟩⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if Nat.dist i.val j.val ≤ 1 then 1 else 0
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  refine ⟨hnt, ⟨A, (isBanded_self_iff_natDist A 1).mpr fun _ _ hij ↦ by simp [A, not_le.mpr hij],
    ?_⟩, ⟨B, ?_⟩⟩
  · have hd : Nat.dist (0 : ℕ) 1 ≤ 1 := by decide
    simp [A, hd]
  · intro hB
    have h02 : B (0 : Fin 3) (2 : Fin 3) = 0 :=
      (isBanded_self_iff_natDist B 1).mp hB 0 2 (by decide)
    simp [B] at h02

end BandedWitness

/-! ### 2. Rank-2 corner wrap-around Woodbury decomposition -/

section PeriodicWrap

variable {m : ℕ} {R : Type*}

/-- Left factor `U : Matrix (Fin m) (Fin 2) R` of the rank-2 periodic corner wrap-around splitting:
column `0` is `e₀ = Pi.single ⟨0, hm⟩ 1`, and column `1` holds `A i ⟨0, hm⟩` for `k < i.val`. -/
def periodicWrapU [Zero R] [One R] (hm : 0 < m) (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin 2) R :=
  Matrix.of fun i c ↦
    if c = 0 then Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 i
    else if k < i.val then A i ⟨0, hm⟩ else 0

/-- Definitional expansion of `Matrix.periodicWrapU`. -/
theorem periodicWrapU_def [Zero R] [One R] (hm : 0 < m) (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    periodicWrapU hm k A =
      Matrix.of fun i c ↦
        if c = 0 then Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 i
        else if k < i.val then A i ⟨0, hm⟩ else 0 := rfl

@[simp, grind =] theorem periodicWrapU_apply_zero [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    periodicWrapU hm k A i 0 = Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 i := rfl

@[simp, grind =] theorem periodicWrapU_apply_one [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    periodicWrapU hm k A i 1 = if k < i.val then A i ⟨0, hm⟩ else 0 := rfl

/-- Right factor `V : Matrix (Fin m) (Fin 2) R` of the rank-2 periodic corner wrap-around splitting:
column `0` holds `A ⟨0, hm⟩ j` for `k < j.val`, and column `1` is `e₀ = Pi.single ⟨0, hm⟩ 1`. -/
def periodicWrapV [Zero R] [One R] (hm : 0 < m) (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin 2) R :=
  Matrix.of fun j c ↦
    if c = 0 then (if k < j.val then A ⟨0, hm⟩ j else 0)
    else Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 j

/-- Definitional expansion of `Matrix.periodicWrapV`. -/
theorem periodicWrapV_def [Zero R] [One R] (hm : 0 < m) (k : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    periodicWrapV hm k A =
      Matrix.of fun j c ↦
        if c = 0 then (if k < j.val then A ⟨0, hm⟩ j else 0)
        else Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 j := rfl

@[simp, grind =] theorem periodicWrapV_apply_zero [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    periodicWrapV hm k A j 0 = if k < j.val then A ⟨0, hm⟩ j else 0 := rfl

@[simp, grind =] theorem periodicWrapV_apply_one [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    periodicWrapV hm k A j 1 = Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 j := rfl

/-- Entrywise expansion `(U * Vᵀ) i j = e₀ i * u j + v i * e₀ j` for the periodic wrap-around
factors. -/
theorem periodicWrapU_mul_transpose_periodicWrapV_apply [Semiring R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (periodicWrapU hm k A * (periodicWrapV hm k A)ᵀ) i j =
      Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 i *
        (if k < j.val then A ⟨0, hm⟩ j else 0) +
      (if k < i.val then A i ⟨0, hm⟩ else 0) *
        Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Rank-2 corner wrap-around Woodbury decomposition**: if every nonzero entry of `A` outside the
`k`-band lies in row `0` or column `0` (i.e., `A i j = 0` whenever `k < Nat.dist i.val j.val`,
`i.val ≠ 0`, and `j.val ≠ 0`), then
`A = bandedPart k A + periodicWrapU hm k A * (periodicWrapV hm k A)ᵀ`. -/
theorem eq_bandedPart_add_periodicWrap [Semiring R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R)
    (hwrap : ∀ i j : Fin m, k < Nat.dist i.val j.val → i.val ≠ 0 → j.val ≠ 0 → A i j = 0) :
    A = bandedPart k A + periodicWrapU hm k A * (periodicWrapV hm k A)ᵀ := by
  ext i j
  rw [Matrix.add_apply, bandedPart_apply, periodicWrapU_mul_transpose_periodicWrapV_apply]
  by_cases hband : Nat.dist i.val j.val ≤ k
  · have hterm1 : Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 i *
        (if k < j.val then A ⟨0, hm⟩ j else 0) = 0 := by
      by_cases hi : i = ⟨0, hm⟩
      · have hnj : ¬ k < j.val := by
          have hd : Nat.dist i.val j.val = j.val := by simp [hi, Nat.dist_zero_left]
          omega
        simp [hi, hnj]
      · simp [Pi.single_eq_of_ne hi]
    have hterm2 : (if k < i.val then A i ⟨0, hm⟩ else 0) *
        Pi.single (M := fun _ : Fin m ↦ R) ⟨0, hm⟩ 1 j = 0 := by
      by_cases hj : j = ⟨0, hm⟩
      · have hni : ¬ k < i.val := by
          have hd : Nat.dist i.val j.val = i.val := by simp [hj, Nat.dist_zero_right]
          omega
        simp [hj, hni]
      · simp [Pi.single_eq_of_ne hj]
    simp [hband, hterm1, hterm2]
  · simp only [hband, ↓reduceIte, zero_add]
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      have hkj : k < j.val := by simpa [hi, Nat.dist_zero_left] using not_le.mp hband
      have hjne : j ≠ ⟨0, hm⟩ := fun hj ↦ by rw [hj] at hkj; simp at hkj
      simp [hi, hkj, Pi.single_eq_of_ne hjne]
    · by_cases hj0 : j.val = 0
      · have hj : j = ⟨0, hm⟩ := Fin.ext hj0
        have hki : k < i.val := by simpa [hj, Nat.dist_zero_right] using not_le.mp hband
        have hine : i ≠ ⟨0, hm⟩ := fun hi ↦ by rw [hi] at hki; simp at hki
        simp [hj, hki, Pi.single_eq_of_ne hine]
      · have hine : i ≠ ⟨0, hm⟩ := fun hi ↦ hi0 (by simp [hi])
        have hjne : j ≠ ⟨0, hm⟩ := fun hj ↦ hj0 (by simp [hj])
        rw [hwrap i j (not_le.mp hband) hi0 hj0]
        simp [Pi.single_eq_of_ne hine, Pi.single_eq_of_ne hjne]

/-- When `A` has lower bandwidth at most `k`, column `1` of `Matrix.periodicWrapU` vanishes
identically. -/
theorem periodicWrapU_zero_of_isBanded [Zero R] [One R] (hm : 0 < m) {k u : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsBanded k u) (i : Fin m) :
    periodicWrapU hm k A i 1 = 0 := by
  rw [periodicWrapU_apply_one]; split_ifs with hi
  · exact hA i ⟨0, hm⟩ (Or.inl (by simp; omega))
  · rfl

/-- When `A` has upper bandwidth at most `k`, column `0` of `Matrix.periodicWrapV` vanishes
identically. -/
theorem periodicWrapV_zero_of_isBanded [Zero R] [One R] (hm : 0 < m) {l k : ℕ}
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsBanded l k) (j : Fin m) :
    periodicWrapV hm k A j 0 = 0 := by
  rw [periodicWrapV_apply_zero]; split_ifs with hj
  · exact hA ⟨0, hm⟩ j (Or.inr (by simp; omega))
  · rfl

/-- When `A` is `(k, k)`-banded, the rank-2 wrap-around correction `U * Vᵀ` vanishes identically. -/
theorem periodicWrapU_mul_transpose_periodicWrapV_eq_zero_of_isBanded [Semiring R] (hm : 0 < m)
    {k : ℕ} {A : Matrix (Fin m) (Fin m) R} (hA : A.IsBanded k k) :
    periodicWrapU hm k A * (periodicWrapV hm k A)ᵀ = 0 := by
  ext i j
  rw [periodicWrapU_mul_transpose_periodicWrapV_apply, Matrix.zero_apply]
  have h1 : (if k < j.val then A ⟨0, hm⟩ j else 0) = 0 := periodicWrapV_zero_of_isBanded hm hA j
  have h2 : (if k < i.val then A i ⟨0, hm⟩ else 0) = 0 := periodicWrapU_zero_of_isBanded hm hA i
  simp [h1, h2]

/-- Trailing-coordinate support localization for column `1` of `Matrix.periodicWrapU`: if column `0`
of `A` vanishes for `k < i.val < m - k`, then `periodicWrapU hm k A i 1 = 0` for all `i.val < m - k`
(restricting its support to the last `k` coordinates `{m - k, ..., m - 1}`). -/
theorem periodicWrapU_apply_one_eq_zero_of_lt_sub [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R)
    (hcol : ∀ i : Fin m, k < i.val → i.val < m - k → A i ⟨0, hm⟩ = 0)
    {i : Fin m} (hi : i.val < m - k) : periodicWrapU hm k A i 1 = 0 := by
  rw [periodicWrapU_apply_one]; split_ifs with hki
  · exact hcol i hki hi
  · rfl

/-- Trailing-coordinate support localization for column `0` of `Matrix.periodicWrapV`: if row `0`
of `A` vanishes for `k < j.val < m - k`, then `periodicWrapV hm k A j 0 = 0` for all `j.val < m - k`
(restricting its support to the last `k` coordinates `{m - k, ..., m - 1}`). -/
theorem periodicWrapV_apply_zero_eq_zero_of_lt_sub [Zero R] [One R] (hm : 0 < m) (k : ℕ)
    (A : Matrix (Fin m) (Fin m) R)
    (hrow : ∀ j : Fin m, k < j.val → j.val < m - k → A ⟨0, hm⟩ j = 0)
    {j : Fin m} (hj : j.val < m - k) : periodicWrapV hm k A j 0 = 0 := by
  rw [periodicWrapV_apply_zero]; split_ifs with hkj
  · exact hrow j hkj hj
  · rfl

/-- Concrete `4 × 4` (`m = 4 ≥ k + 3` for `k = 1`) non-vacuity witness for
`Matrix.eq_bandedPart_add_periodicWrap`: a periodic-Laplacian-shaped matrix with nonzero corner
wrap-around entries `A 0 3 = -1` and `A 3 0 = -1`, zero off-band interior entry `A 1 3 = 0`,
`¬ A.IsBanded 1 1`, and exact rank-2 wrap-around decomposition. -/
theorem exists_periodicWrap_decomp_fin_four :
    Nontrivial (Matrix (Fin 4) (Fin 4) ℝ) ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        A 0 3 ≠ 0 ∧ A 3 0 ≠ 0 ∧ A 1 3 = 0 ∧ ¬ A.IsBanded 1 1 ∧
        A = bandedPart 1 A +
          periodicWrapU (by decide) 1 A * (periodicWrapV (by decide) 1 A)ᵀ := by
  have hnt : Nontrivial (Matrix (Fin 4) (Fin 4) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 4) (0 : Fin 4))⟩⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = j then 2
    else if Nat.dist i.val j.val = 1 ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -1
    else 0
  have h03 : A 0 3 ≠ 0 := by
    have hd : ¬ ((0 : Fin 4) = 3) := by decide
    simp [A, hd]
  refine ⟨hnt, A, h03, ?_, ?_, ?_, eq_bandedPart_add_periodicWrap (by decide) 1 A ?_⟩
  · have hd : ¬ ((3 : Fin 4) = 0) := by decide
    simp [A, hd]
  · have hd1 : ¬ ((1 : Fin 4) = 3) := by decide
    have hd2 : Nat.dist (1 : ℕ) 3 ≠ 1 := by decide
    simp [A, hd1, hd2]
  · exact fun hB ↦ h03 ((isBanded_self_iff_natDist A 1).mp hB 0 3 (by decide))
  · intro i j hdist hi0 hj0
    fin_cases i <;> fin_cases j <;> simp_all [A, Nat.dist_eq_max_sub_min]

end PeriodicWrap

/-! ### 3. Spectral diagonalization and decoupling of real Sylvester equations -/

section SpectralDecoupling

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- Orthogonality `Qᵀ * Q = 1` for the eigenvector matrix `Q` of a real symmetric matrix `B`. -/
theorem transpose_eigenvectorUnitary_mul_self {B : Matrix r r ℝ} (hB : B.IsSymm) :
    ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)ᵀ *
      ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self (isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary

/-- Orthogonality `Q * Qᵀ = 1` for the eigenvector matrix `Q` of a real symmetric matrix `B`. -/
theorem eigenvectorUnitary_mul_transpose_self {B : Matrix r r ℝ} (hB : B.IsSymm) :
    ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) *
      ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self (isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary

/-- Real spectral decomposition `B = Q * diagonal λ * Qᵀ` for a real symmetric matrix `B`. -/
theorem isSymm_spectral_eq_mul_diagonal_mul_transpose {B : Matrix r r ℝ} (hB : B.IsSymm) :
    B = ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) *
        diagonal (isHermitian_iff_isSymm.mpr hB).eigenvalues *
        ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using
    (isHermitian_iff_isSymm.mpr hB).spectral_theorem

/-- Eigenvector matrix relation `B * Q = Q * diagonal λ` for a real symmetric matrix `B`. -/
theorem isSymm_mul_eigenvectorUnitary_eq_mul_diagonal {B : Matrix r r ℝ} (hB : B.IsSymm) :
    B * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) =
      ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) *
        diagonal (isHermitian_iff_isSymm.mpr hB).eigenvalues := by
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  calc
    B * Q = (Q * diagonal lam * Qᵀ) * Q :=
      congrArg (· * Q) (isSymm_spectral_eq_mul_diagonal_mul_transpose hB)
    _ = Q * diagonal lam * (Qᵀ * Q) := Matrix.mul_assoc _ Qᵀ Q
    _ = Q * diagonal lam := by rw [transpose_eigenvectorUnitary_mul_self hB, Matrix.mul_one]

/-- **Spectral diagonalization equivalence**: for real symmetric `B` with orthogonal eigenvector
matrix `Q` and eigenvalues `λ`, `A * X + X * B = C ↔ A * (X * Q) + (X * Q) * diagonal λ = C * Q`. -/
theorem sylvester_eq_iff_diagonalized (A : Matrix m m ℝ) {B : Matrix r r ℝ} (hB : B.IsSymm)
    (X C : Matrix m r ℝ) :
    A * X + X * B = C ↔
      A * (X * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) +
        (X * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) *
          diagonal (isHermitian_iff_isSymm.mpr hB).eigenvalues =
        C * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ) := by
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  have hQQT : Q * Qᵀ = 1 := eigenvectorUnitary_mul_transpose_self hB
  have hconj : (A * X + X * B) * Q = A * (X * Q) + (X * Q) * diagonal lam := by
    rw [Matrix.add_mul, Matrix.mul_assoc A X Q, Matrix.mul_assoc X B Q,
      isSymm_mul_eigenvectorUnitary_eq_mul_diagonal hB, Matrix.mul_assoc X Q]
  refine ⟨fun h ↦ by rw [← hconj, h], fun h ↦ ?_⟩
  calc A * X + X * B = ((A * X + X * B) * Q) * Qᵀ := by rw [Matrix.mul_assoc, hQQT, Matrix.mul_one]
    _ = (C * Q) * Qᵀ := by rw [hconj, h]
    _ = C := by rw [Matrix.mul_assoc, hQQT, Matrix.mul_one]

/-- **Column-decoupling equivalence**: for real symmetric `B` with orthogonal eigenvector matrix `Q`
and eigenvalues `λ`, `A * X + X * B = C` holds iff every column `j` of `Y = X * Q` satisfies
`(A + λ_j • 1) *ᵥ Y_j = (C * Q)_j`. -/
theorem sylvester_eq_iff_decoupled_cols [DecidableEq m] (A : Matrix m m ℝ) {B : Matrix r r ℝ}
    (hB : B.IsSymm) (X C : Matrix m r ℝ) :
    A * X + X * B = C ↔
      ∀ j : r,
        (A + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)) *ᵥ
          (fun i ↦ (X * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) i j) =
          fun i ↦
            (C * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) i j := by
  rw [sylvester_eq_iff_diagonalized A hB X C]
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  have hentry (i : m) (j : r) : (A * (X * Q) + (X * Q) * diagonal lam) i j =
      ((A + lam j • (1 : Matrix m m ℝ)) *ᵥ fun l ↦ (X * Q) l j) i := by
    rw [Matrix.add_apply, mul_diagonal, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm ((X * Q) i j) (lam j)]; rfl
  exact ⟨fun h j ↦ funext fun i ↦ (hentry i j).symm.trans (congr_fun₂ h i j),
    fun h ↦ Matrix.ext fun i j ↦ (hentry i j).trans (congr_fun (h j) i)⟩

/-- Explicit spectral-decoupling solver for `A * X + X * B = C` with symmetric `B`: solves each
column `(A + λ_j • 1)⁻¹ *ᵥ (C * Q)_j` and right-multiplies by `Qᵀ`. -/
noncomputable def sylvesterDiagSolve [DecidableEq m] (A : Matrix m m ℝ) {B : Matrix r r ℝ}
    (hB : B.IsSymm) (C : Matrix m r ℝ) : Matrix m r ℝ :=
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  (Matrix.of fun i j ↦ ((A + lam j • (1 : Matrix m m ℝ))⁻¹ *ᵥ fun l ↦ (C * Q) l j) i) * Qᵀ

/-- Definitional expansion of `Matrix.sylvesterDiagSolve`. -/
theorem sylvesterDiagSolve_def [DecidableEq m] (A : Matrix m m ℝ) {B : Matrix r r ℝ}
    (hB : B.IsSymm) (C : Matrix m r ℝ) :
    sylvesterDiagSolve A hB C =
      (Matrix.of fun i j ↦
        ((A + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ))⁻¹ *ᵥ
          fun l ↦
            (C * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) l j) i) *
        ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)ᵀ := rfl

/-- Correctness of `Matrix.sylvesterDiagSolve` when every shifted matrix `A + λ_j • 1` is a unit. -/
theorem sylvesterDiagSolve_spec [DecidableEq m] {A : Matrix m m ℝ} {B : Matrix r r ℝ}
    (hB : B.IsSymm)
    (hunit : ∀ j : r,
      IsUnit (A + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)))
    (C : Matrix m r ℝ) : A * sylvesterDiagSolve A hB C + sylvesterDiagSolve A hB C * B = C := by
  rw [sylvester_eq_iff_decoupled_cols A hB _ C]
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  have hXQ : sylvesterDiagSolve A hB C * Q =
      Matrix.of fun i j ↦ ((A + lam j • (1 : Matrix m m ℝ))⁻¹ *ᵥ fun l ↦ (C * Q) l j) i := by
    rw [sylvesterDiagSolve_def, Matrix.mul_assoc, transpose_eigenvectorUnitary_mul_self hB,
      Matrix.mul_one]
  intro j
  have hcol : (fun i ↦ (sylvesterDiagSolve A hB C * Q) i j) =
      (A + lam j • (1 : Matrix m m ℝ))⁻¹ *ᵥ fun l ↦ (C * Q) l j :=
    funext fun i ↦ congr_fun₂ hXQ i j
  rw [hcol, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hunit j)), one_mulVec]

/-- Uniqueness for `Matrix.sylvesterDiagSolve`: every solution of `A * X + X * B = C` equals
`sylvesterDiagSolve A hB C` when each `A + λ_j • 1` is a unit. -/
theorem eq_sylvesterDiagSolve_of_sylvester [DecidableEq m] {A : Matrix m m ℝ} {B : Matrix r r ℝ}
    (hB : B.IsSymm)
    (hunit : ∀ j : r,
      IsUnit (A + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)))
    {X C : Matrix m r ℝ} (hX : A * X + X * B = C) : X = sylvesterDiagSolve A hB C := by
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  have hcols := (sylvester_eq_iff_decoupled_cols A hB X C).mp hX
  have hXQ : X * Q =
      Matrix.of fun i j ↦ ((A + lam j • (1 : Matrix m m ℝ))⁻¹ *ᵥ fun l ↦ (C * Q) l j) i := by
    ext i j
    have hj := congrArg ((A + lam j • (1 : Matrix m m ℝ))⁻¹ *ᵥ ·) (hcols j)
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hunit j)), one_mulVec] at hj
    exact congr_fun hj i
  calc X = (X * Q) * Qᵀ := by
        rw [Matrix.mul_assoc, eigenvectorUnitary_mul_transpose_self hB, Matrix.mul_one]
    _ = sylvesterDiagSolve A hB C := by rw [hXQ, sylvesterDiagSolve_def]

/-- Unique solvability of `A * X + X * B = C` for symmetric `B` when each `A + λ_j • 1` is a
unit. -/
theorem existsUnique_sylvester_of_isSymm_isUnit_shift [DecidableEq m] {A : Matrix m m ℝ}
    {B : Matrix r r ℝ} (hB : B.IsSymm)
    (hunit : ∀ j : r,
      IsUnit (A + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)))
    (C : Matrix m r ℝ) : ∃! X : Matrix m r ℝ, A * X + X * B = C :=
  ⟨sylvesterDiagSolve A hB C, sylvesterDiagSolve_spec hB hunit C,
    fun _ hX ↦ eq_sylvesterDiagSolve_of_sylvester hB hunit hX⟩

end SpectralDecoupling

/-! ### 4. Shifted similarity-PSD invertibility and Woodbury-corrected Sylvester solver -/

section SimilarityPSD

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Shifted similarity-PSD invertibility**: if `M.PosDef`, `K.PosSemidef`, `0 ≤ c`, and `0 < μ`,
then `c • (M⁻¹ * K) + μ • 1` is a unit. -/
theorem isUnit_smul_inv_mul_add_smul_one {M K : Matrix m m ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) : IsUnit (c • (M⁻¹ * K) + μ • (1 : Matrix m m ℝ)) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  set z : m → ℝ := x - y
  have hMmul : M *ᵥ ((c • (M⁻¹ * K) + μ • (1 : Matrix m m ℝ)) *ᵥ z) = 0 := by
    rw [mulVec_sub, hxy, sub_self, mulVec_zero]
  rw [add_mulVec, mulVec_add, smul_mulVec, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul,
    mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mul] at hMmul
  have hquad : c * (z ⬝ᵥ K *ᵥ z) + μ * (z ⬝ᵥ M *ᵥ z) = 0 := by
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using congrArg (z ⬝ᵥ ·) hMmul
  have hz : z = 0 := by
    by_contra hz0
    have h1 : 0 ≤ c * (z ⬝ᵥ K *ᵥ z) := mul_nonneg hc (by simpa using hK.dotProduct_mulVec_nonneg z)
    have h2 : 0 < μ * (z ⬝ᵥ M *ᵥ z) := mul_pos hμ (by simpa using hM.dotProduct_mulVec_pos hz0)
    linarith
  exact sub_eq_zero.mp hz

/-- Every real eigenvalue of `M⁻¹ * K` (for `M.PosDef` and `K.PosSemidef`) is nonnegative. -/
theorem nonneg_of_inv_mul_posSemidef_mulVec_eq_smul {M K : Matrix m m ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) {v : m → ℝ} (hv : v ≠ 0) {lam : ℝ} (heig : (M⁻¹ * K) *ᵥ v = lam • v) :
    0 ≤ lam := by
  have hMmul : M *ᵥ ((M⁻¹ * K) *ᵥ v) = M *ᵥ (lam • v) := congrArg (M *ᵥ ·) heig
  rw [mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mul,
    mulVec_smul] at hMmul
  have hdot : v ⬝ᵥ K *ᵥ v = lam * (v ⬝ᵥ M *ᵥ v) := by
    simpa [dotProduct_smul, smul_eq_mul] using congrArg (v ⬝ᵥ ·) hMmul
  have hKv : 0 ≤ v ⬝ᵥ K *ᵥ v := by simpa using hK.dotProduct_mulVec_nonneg v
  have hMv : 0 < v ⬝ᵥ M *ᵥ v := by simpa using hM.dotProduct_mulVec_pos hv
  nlinarith

end SimilarityPSD

section WoodburyColumnSolve

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- Capacitance invertibility: if `Ahat` and `Ahat + U * Vᵀ` are units, then the capacitance matrix
`1 + Vᵀ * Ahat⁻¹ * U` is a unit. -/
theorem isUnit_capacitance_of_isUnit_add_mul_transpose {Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    (hAhat : IsUnit Ahat) (hA : IsUnit (Ahat + U * Vᵀ)) :
    IsUnit ((1 : Matrix p p ℝ) + Vᵀ * Ahat⁻¹ * U) :=
  (isUnit_add_mul_iff U Vᵀ hAhat).mp hA

/-- Woodbury inverse formula for `Ahat + U * Vᵀ` when both `Ahat` and `Ahat + U * Vᵀ` are units. -/
theorem woodbury_inv_add_mul_transpose_of_isUnit {Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    (hAhat : IsUnit Ahat) (hA : IsUnit (Ahat + U * Vᵀ)) :
    (Ahat + U * Vᵀ)⁻¹ =
      Ahat⁻¹ - Ahat⁻¹ * U * ((1 : Matrix p p ℝ) + Vᵀ * Ahat⁻¹ * U)⁻¹ * Vᵀ * Ahat⁻¹ :=
  woodbury_inv_add_mul_of_isUnit hAhat hA

/-- Woodbury column solver for `(Ahat + U * Vᵀ) *ᵥ y = b`: sets `y_hat = Ahat⁻¹ *ᵥ b`,
`Z = Ahat⁻¹ * U`, `R = 1 + Vᵀ * Z`, `g = R⁻¹ *ᵥ (Vᵀ *ᵥ y_hat)`, and returns `y_hat - Z *ᵥ g`. -/
noncomputable def woodburyColSolve (Ahat : Matrix m m ℝ) (U V : Matrix m p ℝ) (b : m → ℝ) :
    m → ℝ :=
  let y_hat : m → ℝ := Ahat⁻¹ *ᵥ b
  let Z : Matrix m p ℝ := Ahat⁻¹ * U
  let R : Matrix p p ℝ := (1 : Matrix p p ℝ) + Vᵀ * Z
  y_hat - Z *ᵥ (R⁻¹ *ᵥ (Vᵀ *ᵥ y_hat))

/-- Definitional expansion of `Matrix.woodburyColSolve`. -/
theorem woodburyColSolve_def (Ahat : Matrix m m ℝ) (U V : Matrix m p ℝ) (b : m → ℝ) :
    woodburyColSolve Ahat U V b =
      Ahat⁻¹ *ᵥ b - (Ahat⁻¹ * U) *ᵥ
        (((1 : Matrix p p ℝ) + Vᵀ * (Ahat⁻¹ * U))⁻¹ *ᵥ (Vᵀ *ᵥ (Ahat⁻¹ *ᵥ b))) := rfl

/-- `Matrix.woodburyColSolve` equals `(Ahat + U * Vᵀ)⁻¹ *ᵥ b` when `Ahat` and `Ahat + U * Vᵀ`
are units. -/
theorem woodburyColSolve_eq_inv_mulVec {Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    (hAhat : IsUnit Ahat) (hA : IsUnit (Ahat + U * Vᵀ)) (b : m → ℝ) :
    woodburyColSolve Ahat U V b = (Ahat + U * Vᵀ)⁻¹ *ᵥ b := by
  rw [woodburyColSolve_def, woodbury_inv_add_mul_transpose_of_isUnit hAhat hA, sub_mulVec]
  congr 1; simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Residual identity `(Ahat + U * Vᵀ) *ᵥ woodburyColSolve Ahat U V b = b` when `Ahat` and
`Ahat + U * Vᵀ` are units. -/
theorem add_mul_transpose_mulVec_woodburyColSolve {Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    (hAhat : IsUnit Ahat) (hA : IsUnit (Ahat + U * Vᵀ)) (b : m → ℝ) :
    (Ahat + U * Vᵀ) *ᵥ woodburyColSolve Ahat U V b = b := by
  rw [woodburyColSolve_eq_inv_mulVec hAhat hA b, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), one_mulVec]

end WoodburyColumnSolve

section SylvesterWoodburySolve

variable {m r p : Type*} [Fintype m] [Fintype r] [Fintype p] [DecidableEq m]

section DecidableRP

variable [DecidableEq r] [DecidableEq p]

/-- Combined Woodbury-decoupled Sylvester solver for `(Ahat + U * Vᵀ) * X + X * B = C` with
symmetric `B`, solving each shifted column via `Matrix.woodburyColSolve`. -/
noncomputable def sylvesterWoodburySolve (Ahat : Matrix m m ℝ) (U V : Matrix m p ℝ)
    {B : Matrix r r ℝ} (hB : B.IsSymm) (C : Matrix m r ℝ) : Matrix m r ℝ :=
  let Q : Matrix r r ℝ := ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)
  let lam : r → ℝ := (isHermitian_iff_isSymm.mpr hB).eigenvalues
  (Matrix.of fun i j ↦
    woodburyColSolve (Ahat + lam j • (1 : Matrix m m ℝ)) U V (fun l ↦ (C * Q) l j) i) * Qᵀ

/-- Definitional expansion of `Matrix.sylvesterWoodburySolve`. -/
theorem sylvesterWoodburySolve_def (Ahat : Matrix m m ℝ) (U V : Matrix m p ℝ)
    {B : Matrix r r ℝ} (hB : B.IsSymm) (C : Matrix m r ℝ) :
    sylvesterWoodburySolve Ahat U V hB C =
      (Matrix.of fun i j ↦
        woodburyColSolve
          (Ahat + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)) U V
          (fun l ↦
            (C * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) l j) i) *
        ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)ᵀ := rfl

/-- Positivity of eigenvalues `λ_j` and invertibility of `Ahat + λ_j • 1`, `A + λ_j • 1`, and the
shifted capacitance `1 + Vᵀ * (Ahat + λ_j • 1)⁻¹ * U` under `M.PosDef`, `K_hat.PosSemidef`,
`K.PosSemidef`, `B.PosDef`, and `0 ≤ c`. -/
theorem isUnit_shifted_woodbury_of_posDef {M K_hat K Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    {B : Matrix r r ℝ} {c : ℝ} (hM : M.PosDef) (hK_hat : K_hat.PosSemidef) (hK : K.PosSemidef)
    (hB : B.PosDef) (hc : 0 ≤ c) (hAhat : Ahat = c • (M⁻¹ * K_hat))
    (hA : Ahat + U * Vᵀ = c • (M⁻¹ * K)) (j : r) :
    0 < hB.isHermitian.eigenvalues j ∧
      IsUnit (Ahat + hB.isHermitian.eigenvalues j • (1 : Matrix m m ℝ)) ∧
      IsUnit ((Ahat + U * Vᵀ) + hB.isHermitian.eigenvalues j • (1 : Matrix m m ℝ)) ∧
      IsUnit ((1 : Matrix p p ℝ) +
        Vᵀ * (Ahat + hB.isHermitian.eigenvalues j • (1 : Matrix m m ℝ))⁻¹ * U) := by
  have hlam : 0 < hB.isHermitian.eigenvalues j := hB.eigenvalues_pos j
  have hu_hat : IsUnit (Ahat + hB.isHermitian.eigenvalues j • (1 : Matrix m m ℝ)) :=
    hAhat ▸ isUnit_smul_inv_mul_add_smul_one hM hK_hat hc hlam
  have hu_A : IsUnit ((Ahat + U * Vᵀ) + hB.isHermitian.eigenvalues j • (1 : Matrix m m ℝ)) :=
    hA ▸ isUnit_smul_inv_mul_add_smul_one hM hK hc hlam
  exact ⟨hlam, hu_hat, hu_A, isUnit_capacitance_of_isUnit_add_mul_transpose hu_hat
    (by simpa only [add_right_comm] using hu_A)⟩

/-- Agreement `sylvesterWoodburySolve Ahat U V hB C = sylvesterDiagSolve (Ahat + U * Vᵀ) hB C`
whenever every shifted base matrix and shifted full matrix is a unit. -/
theorem sylvesterWoodburySolve_eq_sylvesterDiagSolve {Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    {B : Matrix r r ℝ} (hB : B.IsSymm)
    (hhat : ∀ j : r,
      IsUnit (Ahat + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)))
    (hfull : ∀ j : r,
      IsUnit ((Ahat + U * Vᵀ) +
        (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ)))
    (C : Matrix m r ℝ) :
    sylvesterWoodburySolve Ahat U V hB C = sylvesterDiagSolve (Ahat + U * Vᵀ) hB C := by
  rw [sylvesterWoodburySolve_def, sylvesterDiagSolve_def]; congr 1; ext i j
  have hfull' : IsUnit ((Ahat + (isHermitian_iff_isSymm.mpr hB).eigenvalues j • (1 : Matrix m m ℝ))
      + U * Vᵀ) := by simpa only [add_right_comm] using hfull j
  have hcol := woodburyColSolve_eq_inv_mulVec (hhat j) hfull'
    (fun l ↦ (C * ((isHermitian_iff_isSymm.mpr hB).eigenvectorUnitary : Matrix r r ℝ)) l j)
  rw [add_right_comm Ahat _ (U * Vᵀ)] at hcol
  exact congr_fun hcol i

/-- `sylvesterWoodburySolve` solves `(Ahat + U * Vᵀ) * X + X * B = C` when
`Ahat = c • (M⁻¹ * K_hat)`, `Ahat + U * Vᵀ = c • (M⁻¹ * K)`, `M.PosDef`, `K_hat.PosSemidef`,
`K.PosSemidef`, `B.PosDef`, and `0 ≤ c`. -/
theorem sylvesterWoodburySolve_spec {M K_hat K Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    {B : Matrix r r ℝ} {c : ℝ} (hM : M.PosDef) (hK_hat : K_hat.PosSemidef) (hK : K.PosSemidef)
    (hB : B.PosDef) (hc : 0 ≤ c) (hAhat : Ahat = c • (M⁻¹ * K_hat))
    (hA : Ahat + U * Vᵀ = c • (M⁻¹ * K)) (C : Matrix m r ℝ) :
    (Ahat + U * Vᵀ) * sylvesterWoodburySolve Ahat U V hB.isHermitian.isSymm C +
      sylvesterWoodburySolve Ahat U V hB.isHermitian.isSymm C * B = C := by
  have hshift := isUnit_shifted_woodbury_of_posDef hM hK_hat hK hB hc hAhat hA
  rw [sylvesterWoodburySolve_eq_sylvesterDiagSolve hB.isHermitian.isSymm
    (fun j ↦ (hshift j).2.1) (fun j ↦ (hshift j).2.2.1) C]
  exact sylvesterDiagSolve_spec hB.isHermitian.isSymm (fun j ↦ (hshift j).2.2.1) C

/-- Uniqueness of `sylvesterWoodburySolve` under `M.PosDef`, `K_hat.PosSemidef`, `K.PosSemidef`,
`B.PosDef`, and `0 ≤ c`. -/
theorem eq_sylvesterWoodburySolve_of_posDef {M K_hat K Ahat : Matrix m m ℝ} {U V : Matrix m p ℝ}
    {B : Matrix r r ℝ} {c : ℝ} (hM : M.PosDef) (hK_hat : K_hat.PosSemidef) (hK : K.PosSemidef)
    (hB : B.PosDef) (hc : 0 ≤ c) (hAhat : Ahat = c • (M⁻¹ * K_hat))
    (hA : Ahat + U * Vᵀ = c • (M⁻¹ * K)) {X C : Matrix m r ℝ}
    (hX : (Ahat + U * Vᵀ) * X + X * B = C) :
    X = sylvesterWoodburySolve Ahat U V hB.isHermitian.isSymm C := by
  have hshift := isUnit_shifted_woodbury_of_posDef hM hK_hat hK hB hc hAhat hA
  rw [sylvesterWoodburySolve_eq_sylvesterDiagSolve hB.isHermitian.isSymm
    (fun j ↦ (hshift j).2.1) (fun j ↦ (hshift j).2.2.1) C]
  exact eq_sylvesterDiagSolve_of_sylvester hB.isHermitian.isSymm (fun j ↦ (hshift j).2.2.1) hX

end DecidableRP

/-- Unique solvability of `(Ahat + U * Vᵀ) * X + X * B = C` under similarity-PSD structure on
`Ahat` and `Ahat + U * Vᵀ` with `M.PosDef`, `K_hat.PosSemidef`, `K.PosSemidef`, `B.PosDef`,
and `0 ≤ c`. -/
theorem existsUnique_sylvester_woodbury_of_posDef {M K_hat K Ahat : Matrix m m ℝ}
    {U V : Matrix m p ℝ} {B : Matrix r r ℝ} {c : ℝ} (hM : M.PosDef) (hK_hat : K_hat.PosSemidef)
    (hK : K.PosSemidef) (hB : B.PosDef) (hc : 0 ≤ c) (hAhat : Ahat = c • (M⁻¹ * K_hat))
    (hA : Ahat + U * Vᵀ = c • (M⁻¹ * K)) (C : Matrix m r ℝ) :
    ∃! X : Matrix m r ℝ, (Ahat + U * Vᵀ) * X + X * B = C := by
  classical
  exact ⟨sylvesterWoodburySolve Ahat U V hB.isHermitian.isSymm C,
    sylvesterWoodburySolve_spec hM hK_hat hK hB hc hAhat hA C,
    fun _ hX ↦ eq_sylvesterWoodburySolve_of_posDef hM hK_hat hK hB hc hAhat hA hX⟩

end SylvesterWoodburySolve

end Matrix
