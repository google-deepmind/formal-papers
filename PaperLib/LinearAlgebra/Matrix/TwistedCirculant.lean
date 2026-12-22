module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Twisted Circulant Matrices, Radial DFT Diagonalization, and Diagonal Dominance

Algebraic and analytic theory of subdiagonal nilpotent shifts, `ε`-twisted cyclic shifts
(`α`-circulants in the Bini–Latouche–Meini sense), lower-triangular Toeplitz and twisted circulant
polynomials, radial diagonal scalings, positive-phase unitary DFT, block-diagonal Kronecker
pencils, and the diagonal-dominance bridge for twisted eigenvalues.

## Main declarations

- `subdiagShift`, `twistedShift`, `lowerToeplitzPoly`, `twistedCirculantPoly`, `posDFTMatrix`,
  `twistedScaleDiagReal`, `twistedScaleDiag`, `twistedEigenvalues`, `blockDiagLeft`.
- `twistedShift_pow_apply_of_lt`, `twistedShift_pow_self`,
  `twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_sum`,
  `l2_opNorm_twistedCirculantPoly_sub_lowerToeplitzPoly_le`, `continuous_twistedCirculantPoly`,
  `l2CondNumber_twistedScaleDiagReal`, `tendsto_l2CondNumber_twistedScaleDiagReal_atTop`.
- `twistedShift_diagonalization`, `twistedCirculantPoly_diagonalization`,
  `twistedEigenvalues_eq_sqrt_mul_posDFTMatrix_mulVec`,
  `twistedCirculantPoly_kronecker_pencil_diagonalization`,
  `l2CondNumber_posDFTMatrix_mul_twistedScaleDiag_kronecker_one`.
- `isRowDiagDominant_lowerToeplitzPoly_iff`, `isColDiagDominant_lowerToeplitzPoly_iff`,
  `re_twistedEigenvalues_ge_of_mem_Icc`, `re_twistedEigenvalues_ge_of_mem_Ioc`,
  `re_twistedEigenvalues_nonneg_of_isRowDiagDominant`.
-/

public section

open scoped Matrix Kronecker
namespace Matrix

/-! ### Section 1: Subdiagonal nilpotent shift and twisted cyclic shift -/

section ShiftDefs
variable {R : Type*} [Zero R] [One R]

/-- The `N × N` subdiagonal nilpotent shift matrix (`1` at `(i : ℕ) = j + 1`, `0` elsewhere). -/
def subdiagShift (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun (i j : Fin N) ↦ if (i : ℕ) = j + 1 then 1 else 0

theorem subdiagShift_def (N : ℕ) : (subdiagShift N : Matrix (Fin N) (Fin N) R) =
    Matrix.of fun (i j : Fin N) ↦ if (i : ℕ) = j + 1 then 1 else 0 := by rfl

@[simp, grind =] theorem subdiagShift_apply (N : ℕ) (i j : Fin N) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R) i j = if (i : ℕ) = j + 1 then 1 else 0 := by rfl

theorem subdiagShift_eq_transpose_superdiagonalShift (N : ℕ) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R) = (TauCeti.superdiagonalShift N)ᵀ := by
  ext i j; rw [subdiagShift_apply, transpose_apply, TauCeti.superdiagonalShift_apply]

@[simp, grind =] theorem transpose_subdiagShift (N : ℕ) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R)ᵀ = TauCeti.superdiagonalShift N := by
  rw [subdiagShift_eq_transpose_superdiagonalShift, transpose_transpose]

/-- The `N × N` twisted cyclic shift `S_ε`: `1` on the first subdiagonal, `ε` at `(0, N - 1)`,
and `0` elsewhere (`S_ε = [ε]` when `N = 1`). -/
def twistedShift (N : ℕ) (ε : R) : Matrix (Fin N) (Fin N) R := Matrix.of fun (i j : Fin N) ↦
  if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then ε else 0

theorem twistedShift_def (N : ℕ) (ε : R) : twistedShift N ε = Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then ε else 0 := by rfl

@[simp, grind =] theorem twistedShift_apply (N : ℕ) (ε : R) (i j : Fin N) : twistedShift N ε i j =
    if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then ε else 0 := by rfl

@[simp, grind =] theorem twistedShift_zero (N : ℕ) : twistedShift N (0 : R) = subdiagShift N := by
  ext i j; simp only [twistedShift_apply, subdiagShift_apply, ite_self]
end ShiftDefs

section ShiftPowers
variable {R : Type*} [Semiring R]

theorem map_subdiagShift {S : Type*} [Semiring S] (f : R →+* S) (N : ℕ) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R).map f = subdiagShift N := by
  ext i j; simp only [map_apply, subdiagShift_apply]; split_ifs <;> simp [map_one, map_zero]

theorem map_twistedShift {S : Type*} [Semiring S] (f : R →+* S) (N : ℕ) (ε : R) :
    (twistedShift N ε).map f = twistedShift N (f ε) := by
  ext i j; simp only [map_apply, twistedShift_apply]; split_ifs <;> simp [map_one, map_zero]

/-- Entrywise formula for `(Matrix.subdiagShift N) ^ m` over any semiring. -/
@[simp, grind =] theorem subdiagShift_pow_apply (N m : ℕ) (i j : Fin N) :
    ((subdiagShift N : Matrix (Fin N) (Fin N) R) ^ m) i j = if (i : ℕ) = j + m then 1 else 0 := by
  induction m generalizing i with
  | zero => by_cases hij : i = j; · subst hij; simp
            · simp [hij, Fin.val_ne_of_ne hij]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hij : (i : ℕ) = j + (m + 1)
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hij h, Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · rw [subdiagShift_apply, ih]; dsimp; split_ifs <;> first | omega | exact one_mul 1
      · intro k _ hk; rw [subdiagShift_apply]
        simp only [show (i : ℕ) ≠ (k : ℕ) + 1 from fun h ↦ hk (Fin.ext (by dsimp; omega)),
          ↓reduceIte, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hij]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [subdiagShift_apply, ih]; split_ifs <;> first | omega | simp

theorem subdiagShift_pow_eq_zero_of_le {N m : ℕ} (hm : N ≤ m) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R) ^ m = 0 := by
  ext i j; rw [subdiagShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h; have := i.isLt; omega

@[simp] theorem subdiagShift_pow_self_eq_zero (N : ℕ) :
    (subdiagShift N : Matrix (Fin N) (Fin N) R) ^ N = 0 := subdiagShift_pow_eq_zero_of_le le_rfl

theorem isNilpotent_subdiagShift (N : ℕ) :
    IsNilpotent (subdiagShift N : Matrix (Fin N) (Fin N) R) := ⟨N, subdiagShift_pow_self_eq_zero N⟩

private lemma twistedShift_mul_apply {N : ℕ} [NeZero N] (ε : R)
    (A : Matrix (Fin N) (Fin N) R) (i j : Fin N) :
    (twistedShift N ε * A) i j = if (i : ℕ) = 0 then
      ε * A ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ j else A ⟨(i : ℕ) - 1, by omega⟩ j := by
  rw [Matrix.mul_apply]; have hN : 1 ≤ N := NeZero.pos N
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩]
    · rw [twistedShift_apply]; dsimp; split_ifs <;> first | omega | rfl
    · intro k _ hk; rw [twistedShift_apply]
      have : (k : ℕ) + 1 ≠ N := fun h ↦ hk (Fin.ext (by dsimp; omega))
      split_ifs <;> first | omega | exact zero_mul _
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · rw [twistedShift_apply]; dsimp; split_ifs <;> first | omega | exact one_mul _
    · intro k _ hk; rw [twistedShift_apply]
      have hk' : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
      split_ifs <;> first | exact absurd ‹_› hk' | omega | exact zero_mul _
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Entrywise formula for `(Matrix.twistedShift N ε) ^ m` when `m < N` over any semiring. -/
theorem twistedShift_pow_apply_of_lt {N m : ℕ} (hm : m < N) (ε : R) (i j : Fin N) :
    ((twistedShift N ε) ^ m) i j =
      if (i : ℕ) = j + m then 1 else if (i : ℕ) + N = j + m then ε else 0 := by
  have : NeZero N := ⟨by omega⟩
  induction m generalizing i with
  | zero => have hj := j.isLt; by_cases hij : i = j
            · subst hij; simp
            · simp [hij, Fin.val_ne_of_ne hij, show (i : ℕ) + N ≠ j by omega]
  | succ m ih =>
    rw [pow_succ', twistedShift_mul_apply]; have hih := ih (by omega); have hj := j.isLt
    by_cases hi : (i : ℕ) = 0 <;>
      (simp only [hi, ↓reduceIte, hih]; split_ifs <;> first | contradiction | omega | simp)

/-- Periodicity of `Matrix.twistedShift`: `(twistedShift N ε) ^ N = ε • 1` for all `N ≠ 0`. -/
@[simp] theorem twistedShift_pow_self {N : ℕ} [NeZero N] (ε : R) :
    (twistedShift N ε) ^ N = ε • (1 : Matrix (Fin N) (Fin N) R) := by
  have hN : 1 ≤ N := NeZero.pos N
  rw [show (twistedShift N ε) ^ N = twistedShift N ε * (twistedShift N ε) ^ (N - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hN]]
  ext i j; rw [twistedShift_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hlt : N - 1 < N := by omega
  have := i.isLt; have := j.isLt
  by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) = 0 <;>
      (simp only [hi, ↓reduceIte, twistedShift_pow_apply_of_lt hlt]
       split_ifs <;> first | omega | simp)
  · have := Fin.val_ne_of_ne hij; by_cases hi : (i : ℕ) = 0 <;>
      (simp only [hi, hij, ↓reduceIte, twistedShift_pow_apply_of_lt hlt]
       split_ifs <;> first | omega | simp)

theorem twistedShift_pow_mul_add {S : Type*} [CommSemiring S] {N : ℕ} [NeZero N]
    (ε : S) (q r : ℕ) : (twistedShift N ε) ^ (q * N + r) = ε ^ q • (twistedShift N ε) ^ r := by
  rw [pow_add, mul_comm q N, pow_mul, twistedShift_pow_self, smul_pow, one_pow, smul_mul_assoc,
    Matrix.one_mul]

theorem twistedShift_pow_sub_subdiagShift_pow {S : Type*} [Ring S] {N m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m < N) (ε : S) :
    (twistedShift N ε) ^ m - (subdiagShift N : Matrix (Fin N) (Fin N) S) ^ m =
      ε • (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) S) ^ (N - m) := by
  ext i j; rw [Matrix.sub_apply, twistedShift_pow_apply_of_lt hmN, subdiagShift_pow_apply,
    Matrix.smul_apply, PaperLib.Matrix.superdiagonalShift_pow_apply, smul_eq_mul]
  split_ifs <;> first | omega | simp

/-! ### Section 2: Lower-triangular Toeplitz and twisted circulant polynomials -/

/-- The lower-triangular banded Toeplitz polynomial `∑ m ≤ p, r m • (subdiagShift N) ^ m`. -/
def lowerToeplitzPoly (N p : ℕ) (r : ℕ → R) : Matrix (Fin N) (Fin N) R :=
  ∑ m ∈ Finset.range (p + 1), r m • (subdiagShift N : Matrix (Fin N) (Fin N) R) ^ m

theorem lowerToeplitzPoly_def (N p : ℕ) (r : ℕ → R) : lowerToeplitzPoly N p r =
    ∑ m ∈ Finset.range (p + 1), r m • (subdiagShift N : Matrix (Fin N) (Fin N) R) ^ m := by rfl

@[simp, grind =] theorem lowerToeplitzPoly_apply (N p : ℕ) (r : ℕ → R) (i j : Fin N) :
    lowerToeplitzPoly N p r i j = if (j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ p then r ((i : ℕ) - j) else 0 := by
  rw [lowerToeplitzPoly_def]; simp only [Matrix.sum_apply, Matrix.smul_apply,
    subdiagShift_pow_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ((i : ℕ) - j)]
    · rw [ite_eq_left_iff.2 fun hne ↦ absurd (by omega) hne]
    · intro m _ hm; exact ite_eq_right_iff.2 fun heq ↦ absurd (by omega) hm
    · exact fun hm ↦ absurd (Finset.mem_range.2 (by omega)) hm
  · exact Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.2 fun heq ↦ by
      rw [Finset.mem_range] at hm; exact absurd ⟨by omega, by omega⟩ h

theorem lowerToeplitzPoly_apply_diag (N p : ℕ) (r : ℕ → R) (i : Fin N) :
    lowerToeplitzPoly N p r i i = r 0 := by simp

theorem lowerToeplitzPoly_apply_of_lt (N p : ℕ) (r : ℕ → R) {i j : Fin N} (hij : i < j) :
    lowerToeplitzPoly N p r i j = 0 := by
  have hlt : (i : ℕ) < j := hij; rw [lowerToeplitzPoly_apply, ite_eq_right_iff.2 fun h ↦ by omega]

/-- The twisted circulant polynomial `∑ m ≤ p, r m • (twistedShift N ε) ^ m`. -/
def twistedCirculantPoly (N p : ℕ) (r : ℕ → R) (ε : R) : Matrix (Fin N) (Fin N) R :=
  ∑ m ∈ Finset.range (p + 1), r m • (twistedShift N ε) ^ m

theorem twistedCirculantPoly_def (N p : ℕ) (r : ℕ → R) (ε : R) : twistedCirculantPoly N p r ε =
    ∑ m ∈ Finset.range (p + 1), r m • (twistedShift N ε) ^ m := by rfl

@[simp, grind =] theorem twistedCirculantPoly_zero (N p : ℕ) (r : ℕ → R) :
    twistedCirculantPoly N p r 0 = lowerToeplitzPoly N p r := by
  simp [twistedCirculantPoly_def, lowerToeplitzPoly_def]

/-- Entrywise formula for `Matrix.twistedCirculantPoly N p r ε` when `p < N`. -/
theorem twistedCirculantPoly_apply_of_lt {N p : ℕ} (hp : p < N) (r : ℕ → R) (ε : R) (i j : Fin N) :
    twistedCirculantPoly N p r ε i j =
      if (j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ p then r ((i : ℕ) - j)
      else if (i : ℕ) < j ∧ (i : ℕ) + N - j ≤ p then r ((i : ℕ) + N - j) * ε else 0 := by
  rw [twistedCirculantPoly_def]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm (m : ℕ) (hm : m ∈ Finset.range (p + 1)) : r m * ((twistedShift N ε) ^ m) i j =
      if (i : ℕ) = j + m then r m else if (i : ℕ) + N = j + m then r m * ε else 0 := by
    rw [Finset.mem_range] at hm; rw [twistedShift_pow_apply_of_lt (by omega)]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]; split_ifs with h1 h2
  · rw [Finset.sum_eq_single ((i : ℕ) - j)]
    · rw [ite_eq_left_iff.2 fun h ↦ absurd (by omega) h]
    · intro m hm hne; rw [Finset.mem_range] at hm; split_ifs <;> first | omega | rfl
    · exact fun hm ↦ absurd (Finset.mem_range.2 (by omega)) hm
  · rw [Finset.sum_eq_single ((i : ℕ) + N - j)]
    · split_ifs <;> first | omega | rfl
    · intro m hm hne; rw [Finset.mem_range] at hm; split_ifs <;> first | omega | rfl
    · exact fun hm ↦ absurd (Finset.mem_range.2 (by omega)) hm
  · exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm; split_ifs <;> first | omega | rfl

theorem map_twistedCirculantPoly {S : Type*} [Semiring S] (f : R →+* S) (N p : ℕ) (r : ℕ → R)
    (ε : R) : (twistedCirculantPoly N p r ε).map f = twistedCirculantPoly N p (f ∘ r) (f ε) := by
  rw [twistedCirculantPoly_def, twistedCirculantPoly_def]; ext i j
  simp only [map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (f (r m) * ·) ?_
  have hpow : ((twistedShift N ε) ^ m).map f = (twistedShift N (f ε)) ^ m := by
    simpa only [RingHom.mapMatrix_apply, map_twistedShift] using
      map_pow (RingHom.mapMatrix f) (twistedShift N ε) m
  exact congrFun (congrFun hpow i) j
end ShiftPowers

/-- For `p < N` over a commutative ring, `R_ε - R_0` is linear in `ε` via superdiagonal shifts. -/
theorem twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_sum {R : Type*} [CommRing R]
    {N p : ℕ} (hp : p < N) (r : ℕ → R) (ε : R) :
    twistedCirculantPoly N p r ε - lowerToeplitzPoly N p r = ε • ∑ m ∈ Finset.Icc 1 p,
      r m • (TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) R) ^ (N - m) := by
  rw [twistedCirculantPoly_def, lowerToeplitzPoly_def, ← Finset.sum_sub_distrib,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
  simp only [pow_zero, sub_self, zero_add]
  rw [Finset.smul_sum, show Finset.Ico 1 (p + 1) = Finset.Icc 1 p by ext m; simp]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [← smul_sub, twistedShift_pow_sub_subdiagShift_pow hm.1 (by omega) ε, smul_comm]

theorem twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_one {R : Type*} [CommRing R]
    {N p : ℕ} (hp : p < N) (r : ℕ → R) (ε : R) :
    twistedCirculantPoly N p r ε - lowerToeplitzPoly N p r =
      ε • (twistedCirculantPoly N p r 1 - lowerToeplitzPoly N p r) := by
  rw [twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_sum hp r ε,
    twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_sum hp r 1, one_smul]

section PerturbationNorms
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_superdiagonalShift_pow_le_one {𝕜 : Type*} [RCLike 𝕜] (N k : ℕ) :
    ‖(TauCeti.superdiagonalShift N : Matrix (Fin N) (Fin N) 𝕜) ^ k‖ ≤ 1 := by
  set T : Matrix (Fin N) (Fin N) 𝕜 := (TauCeti.superdiagonalShift N) ^ k
  have hTT : Tᴴ * T = diagonal fun j : Fin N ↦ if k ≤ (j : ℕ) then (1 : 𝕜) else 0 := by
    ext a b; rw [Matrix.mul_apply, diagonal_apply]
    simp only [T, conjTranspose_apply, PaperLib.Matrix.superdiagonalShift_pow_apply]
    by_cases h : a = b ∧ k ≤ (a : ℕ)
    · rcases h with ⟨rfl, hka⟩; simp only [hka, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(a : ℕ) - k, by omega⟩]
      · simp [Nat.sub_add_cancel hka]
      · intro i _ hi; split_ifs <;> first | exact absurd (Fin.ext (by dsimp; omega)) hi | simp
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h1 h2; · exfalso; exact h ⟨Fin.ext (by omega), by omega⟩
        all_goals simp]; split_ifs <;> tauto
  have hsq : ‖T‖ * ‖T‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hTT, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by split_ifs <;> simp
  nlinarith [norm_nonneg T]

/-- Quantitative `ℓ₂` operator-norm bound for `R_ε - R_0` when `p < N` over `[RCLike 𝕜]`. -/
theorem l2_opNorm_twistedCirculantPoly_sub_lowerToeplitzPoly_le {𝕜 : Type*} [RCLike 𝕜]
    {N p : ℕ} (hp : p < N) (r : ℕ → 𝕜) (ε : 𝕜) :
    ‖twistedCirculantPoly N p r ε - lowerToeplitzPoly N p r‖ ≤
      ‖ε‖ * ∑ m ∈ Finset.Icc 1 p, ‖r m‖ := by
  rw [twistedCirculantPoly_sub_lowerToeplitzPoly_eq_smul_sum hp r ε, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
    (norm_nonneg ε)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_superdiagonalShift_pow_le_one N (N - m))

/-- Continuity of `ε ↦ twistedCirculantPoly N p r ε` for all `N` and `p` over `[RCLike 𝕜]`. -/
theorem continuous_twistedCirculantPoly {𝕜 : Type*} [RCLike 𝕜] (N p : ℕ) (r : ℕ → 𝕜) :
    Continuous (fun ε : 𝕜 ↦ twistedCirculantPoly N p r ε) := by
  let E : Matrix (Fin N) (Fin N) 𝕜 :=
    Matrix.of fun (i j : Fin N) ↦ if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = N then 1 else 0
  have hshift : Continuous (fun ε : 𝕜 ↦ twistedShift N ε) := by
    rw [show (fun ε : 𝕜 ↦ twistedShift N ε) = fun ε ↦ subdiagShift N + ε • E from funext fun ε ↦ by
      ext i j; simp only [twistedShift_apply, Matrix.add_apply, subdiagShift_apply,
        Matrix.smul_apply, smul_eq_mul, E, of_apply]; split_ifs <;> first | omega | simp]
    exact continuous_const.add (continuous_id.smul continuous_const)
  induction p with
  | zero => simpa only [twistedCirculantPoly_def, Nat.zero_add, Finset.sum_range_one, pow_zero]
              using (continuous_const : Continuous fun _ : 𝕜 ↦ r 0 • (1 : Matrix (Fin N) (Fin N) 𝕜))
  | succ p ih =>
    rw [show (fun ε : 𝕜 ↦ twistedCirculantPoly N (p + 1) r ε) =
        fun ε ↦ twistedCirculantPoly N p r ε + r (p + 1) • (twistedShift N ε) ^ (p + 1) from
      funext fun ε ↦ by simp only [twistedCirculantPoly_def, Finset.sum_range_succ]]
    exact ih.add ((hshift.pow (p + 1)).const_smul (r (p + 1)))
end PerturbationNorms

/-! ### Section 3: Positive-phase unitary DFT and radial diagonal scaling -/

/-- The positive-phase unitary DFT matrix `F_N = (dftMatrix N)ᴴ`. -/
noncomputable def posDFTMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (dftMatrix N)ᴴ

theorem posDFTMatrix_def (N : ℕ) : posDFTMatrix N = (dftMatrix N)ᴴ := by rfl

@[simp, grind =] theorem posDFTMatrix_apply (N : ℕ) (i j : Fin N) :
    posDFTMatrix N i j = ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * (i : ℂ) * (j : ℂ) / (N : ℂ)) := by
  rw [posDFTMatrix_def, Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def, map_mul,
    map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]; ring

@[simp] theorem transpose_posDFTMatrix (N : ℕ) : (posDFTMatrix N)ᵀ = posDFTMatrix N := by
  ext i j; rw [transpose_apply, posDFTMatrix_apply, posDFTMatrix_apply]; congr 2; ring

@[simp] theorem conjTranspose_posDFTMatrix (N : ℕ) : (posDFTMatrix N)ᴴ = dftMatrix N := by
  rw [posDFTMatrix_def, conjTranspose_conjTranspose]

theorem posDFTMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    posDFTMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  Unitary.star_mem (dftMatrix_mem_unitaryGroup N)

theorem posDFTMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (posDFTMatrix N)ᴴ * posDFTMatrix N = 1 :=
  Unitary.star_mul_self_of_mem (posDFTMatrix_mem_unitaryGroup N)

theorem posDFTMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    posDFTMatrix N * (posDFTMatrix N)ᴴ = 1 := by
  rw [posDFTMatrix_def, conjTranspose_conjTranspose]; exact dftMatrix_conjTranspose_mul_self N

private lemma conj_exp_two_pi_I_fin {N : ℕ} [NeZero N] (k : Fin N) (m : ℕ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((-k : Fin N) : ℂ) * (m : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← Complex.exp_conj, show starRingEnd ℂ (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) /
      (N : ℂ)) = -2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ) by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]; ring]
  by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk; simp
  · rw [show (((-k : Fin N) : ℕ) : ℂ) = (N : ℂ) - (k : ℂ) by
        rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega), Nat.cast_sub k.isLt.le],
      show 2 * Real.pi * Complex.I * ((N : ℂ) - (k : ℂ)) * (m : ℂ) / (N : ℂ) =
        -2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ) +
          (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Conjugate-index symmetry of `Matrix.posDFTMatrix` in `Fin N` (and `N - k` form). -/
theorem star_posDFTMatrix_apply (N : ℕ) [NeZero N] (k j : Fin N) :
    star (posDFTMatrix N k j) = posDFTMatrix N (-k) j := by
  rw [posDFTMatrix_apply, posDFTMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, conj_exp_two_pi_I_fin k j]

theorem star_posDFTMatrix_apply_sub {N : ℕ} (k j : Fin N) (hk : 1 ≤ (k : ℕ)) :
    star (posDFTMatrix N k j) = posDFTMatrix N ⟨N - k, by omega⟩ j := by
  have : NeZero N := ⟨by have := k.isLt; omega⟩; rw [star_posDFTMatrix_apply]
  congr 1; exact Fin.ext (by rw [Fin.val_neg' k]; exact Nat.mod_eq_of_lt (by omega))

/-- Real radial diagonal scaling matrix `D_ε = diag(ε ^ (k / N))_{k=0}^{N-1}`. -/
noncomputable def twistedScaleDiagReal (N : ℕ) (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  diagonal fun k : Fin N ↦ ε ^ ((k : ℝ) / (N : ℝ))

theorem twistedScaleDiagReal_def (N : ℕ) (ε : ℝ) :
    twistedScaleDiagReal N ε = diagonal fun k : Fin N ↦ ε ^ ((k : ℝ) / (N : ℝ)) := by rfl

@[simp, grind =] theorem twistedScaleDiagReal_apply (N : ℕ) (ε : ℝ) (i j : Fin N) :
    twistedScaleDiagReal N ε i j = if i = j then ε ^ ((i : ℝ) / (N : ℝ)) else 0 := by
  rw [twistedScaleDiagReal_def, diagonal_apply]

@[simp] theorem twistedScaleDiagReal_one (N : ℕ) : twistedScaleDiagReal N 1 = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Complex radial diagonal scaling matrix `(twistedScaleDiagReal N ε).map Complex.ofReal`. -/
noncomputable def twistedScaleDiag (N : ℕ) (ε : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (twistedScaleDiagReal N ε).map Complex.ofReal

theorem twistedScaleDiag_def (N : ℕ) (ε : ℝ) :
    twistedScaleDiag N ε = (twistedScaleDiagReal N ε).map Complex.ofReal := by rfl

theorem twistedScaleDiag_eq_diagonal (N : ℕ) (ε : ℝ) :
    twistedScaleDiag N ε = diagonal fun k : Fin N ↦ Complex.ofReal (ε ^ ((k : ℝ) / (N : ℝ))) := by
  ext i j; rw [twistedScaleDiag_def, map_apply, twistedScaleDiagReal_apply, diagonal_apply]
  split_ifs <;> simp

@[simp, grind =] theorem twistedScaleDiag_apply (N : ℕ) (ε : ℝ) (i j : Fin N) :
    twistedScaleDiag N ε i j = if i = j then Complex.ofReal (ε ^ ((i : ℝ) / (N : ℝ))) else 0 := by
  rw [twistedScaleDiag_eq_diagonal, diagonal_apply]

@[simp] theorem twistedScaleDiag_one (N : ℕ) : twistedScaleDiag N 1 = 1 := by
  ext i j; simp [Matrix.one_apply]

theorem isUnit_twistedScaleDiagReal {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsUnit (twistedScaleDiagReal N ε) := by
  rw [isUnit_iff_isUnit_det, twistedScaleDiagReal_def, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (Real.rpow_pos_of_pos hε _).ne'

theorem inv_twistedScaleDiagReal {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (twistedScaleDiagReal N ε)⁻¹ = diagonal fun k : Fin N ↦ ε ^ (-((k : ℝ) / (N : ℝ))) :=
  Matrix.inv_eq_right_inv <| by
    rw [twistedScaleDiagReal_def, diagonal_mul_diagonal]; ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    split_ifs <;> first | rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero] | rfl

theorem isUnit_twistedScaleDiag {N : ℕ} {ε : ℝ} (hε : 0 < ε) : IsUnit (twistedScaleDiag N ε) :=
  (isUnit_twistedScaleDiagReal hε).map (RingHom.mapMatrix Complex.ofRealHom)

theorem inv_twistedScaleDiag {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (twistedScaleDiag N ε)⁻¹ =
      diagonal fun k : Fin N ↦ Complex.ofReal (ε ^ (-((k : ℝ) / (N : ℝ)))) :=
  Matrix.inv_eq_right_inv <| by
    rw [twistedScaleDiag_eq_diagonal, diagonal_mul_diagonal]; ext i j
    simp only [diagonal_apply, Matrix.one_apply]
    split_ifs <;> first
      | rw [← Complex.ofReal_mul, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero,
          Complex.ofReal_one]
      | rfl

private lemma neg_sub_one_div_eq {N : ℕ} [NeZero N] :
    -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) = 1 / (N : ℝ) - 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]; field_simp [hNne]; ring

theorem inv_twistedScaleDiagReal_last {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    (twistedScaleDiagReal N ε)⁻¹ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ = ε ^ (1 / (N : ℝ) - 1) := by
  rw [inv_twistedScaleDiagReal hε, diagonal_apply_eq]; exact congrArg (ε ^ ·) neg_sub_one_div_eq

section ScaleNorms
open scoped Matrix.Norms.L2Operator

private lemma pi_norm_rpow_eq_one {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) [NeZero N] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖fun k : Fin N ↦ (RCLike.ofReal (K := 𝕜) (ε ^ ((k : ℝ) / (N : ℝ))))‖ = 1 :=
  le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
    rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hε.le _)]
    exact Real.rpow_le_one hε.le hε1 (by positivity))
    (by simpa using norm_le_pi_norm (fun k : Fin N ↦ RCLike.ofReal (K := 𝕜)
      (ε ^ ((k : ℝ) / (N : ℝ)))) ⟨0, NeZero.pos N⟩)

private lemma pi_norm_neg_rpow_eq {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) [NeZero N] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖fun k : Fin N ↦ RCLike.ofReal (K := 𝕜) (ε ^ (-((k : ℝ) / (N : ℝ))))‖ =
      ε ^ (1 / (N : ℝ) - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hε.le _)).mpr fun k ↦ ?_) ?_
  · rw [RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hε.le _), ← neg_sub_one_div_eq]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (neg_le_neg (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_sub_one_of_lt k.isLt) hNpos.le))
  · simpa [neg_sub_one_div_eq, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg hε.le _)] using
      norm_le_pi_norm (fun k : Fin N ↦ RCLike.ofReal (K := 𝕜) (ε ^ (-((k : ℝ) / (N : ℝ)))))
        ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

theorem l2_opNorm_twistedScaleDiagReal {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖twistedScaleDiagReal N ε‖ = 1 := by
  rw [twistedScaleDiagReal_def, l2_opNorm_diagonal]; exact pi_norm_rpow_eq_one (𝕜 := ℝ) N hε hε1

theorem l2_opNorm_inv_twistedScaleDiagReal {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖(twistedScaleDiagReal N ε)⁻¹‖ = ε ^ (1 / (N : ℝ) - 1) := by
  rw [inv_twistedScaleDiagReal hε, l2_opNorm_diagonal]
  exact pi_norm_neg_rpow_eq (𝕜 := ℝ) N hε hε1

theorem l2CondNumber_twistedScaleDiagReal {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (twistedScaleDiagReal N ε).l2CondNumber = ε ^ (1 / (N : ℝ) - 1) := by
  rw [l2CondNumber_def, l2_opNorm_twistedScaleDiagReal hε hε1,
    l2_opNorm_inv_twistedScaleDiagReal hε hε1, one_mul]

theorem l2_opNorm_twistedScaleDiag {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖twistedScaleDiag N ε‖ = 1 := by
  rw [twistedScaleDiag_eq_diagonal, l2_opNorm_diagonal]; exact pi_norm_rpow_eq_one (𝕜 := ℂ) N hε hε1

theorem l2_opNorm_inv_twistedScaleDiag {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖(twistedScaleDiag N ε)⁻¹‖ = ε ^ (1 / (N : ℝ) - 1) := by
  rw [inv_twistedScaleDiag hε, l2_opNorm_diagonal]; exact pi_norm_neg_rpow_eq (𝕜 := ℂ) N hε hε1

theorem l2CondNumber_twistedScaleDiag {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (twistedScaleDiag N ε).l2CondNumber = ε ^ (1 / (N : ℝ) - 1) := by
  rw [l2CondNumber_def, l2_opNorm_twistedScaleDiag hε hε1,
    l2_opNorm_inv_twistedScaleDiag hε hε1, one_mul]

/-- Conditioning blow-up: for `2 ≤ N`, `ε ^ (1 / N - 1) → +∞` as `ε → 0⁺`. -/
theorem tendsto_rpow_inv_sub_one_nhdsGT_zero {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun ε : ℝ ↦ ε ^ (1 / (N : ℝ) - 1)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact tendsto_rpow_neg_nhdsGT_zero
    (by linarith [(div_lt_one (by linarith)).mpr (by linarith : (1 : ℝ) < N)])

theorem tendsto_l2CondNumber_twistedScaleDiagReal_atTop {N : ℕ} (hN : 2 ≤ N) :
    Filter.Tendsto (fun ε : ℝ ↦ (twistedScaleDiagReal N ε).l2CondNumber)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have : NeZero N := ⟨by omega⟩
  refine (tendsto_rpow_inv_sub_one_nhdsGT_zero hN).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
  exact (l2CondNumber_twistedScaleDiagReal hε.1 hε.2).symm
end ScaleNorms

/-! ### Section 4: Bini–Latouche–Meini diagonalization and Kronecker block diagonalization -/

/-- The `k`-th eigenvalue of `twistedCirculantPoly N p r ε`. -/
noncomputable def twistedEigenvalues (N p : ℕ) (r : ℕ → ℝ) (ε : ℝ) (k : Fin N) : ℂ :=
  ∑ j ∈ Finset.range (p + 1), (r j : ℂ) * Complex.ofReal (ε ^ ((j : ℝ) / (N : ℝ))) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))

theorem twistedEigenvalues_def (N p : ℕ) (r : ℕ → ℝ) (ε : ℝ) (k : Fin N) :
    twistedEigenvalues N p r ε k = ∑ j ∈ Finset.range (p + 1), (r j : ℂ) *
      Complex.ofReal (ε ^ ((j : ℝ) / (N : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by rfl

@[simp, grind =] theorem twistedEigenvalues_zero_deg (N : ℕ) (r : ℕ → ℝ) (ε : ℝ) (k : Fin N) :
    twistedEigenvalues N 0 r ε k = (r 0 : ℂ) := by simp [twistedEigenvalues_def]

@[simp, grind =] theorem twistedEigenvalues_zero_eps (N p : ℕ) (r : ℕ → ℝ) (k : Fin N) :
    twistedEigenvalues N p r 0 k = (r 0 : ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  rw [twistedEigenvalues_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [Real.zero_rpow (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hNpos).ne',
      Complex.ofReal_zero, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_range.2 (Nat.succ_pos p)) h

/-- Conjugate symmetry of `twistedEigenvalues`: `star (λ_k) = λ_{-k}` for real coefficients. -/
theorem star_twistedEigenvalues (N p : ℕ) [NeZero N] (r : ℕ → ℝ) (ε : ℝ) (k : Fin N) :
    star (twistedEigenvalues N p r ε k) = twistedEigenvalues N p r ε (-k) := by
  rw [twistedEigenvalues_def, twistedEigenvalues_def, RCLike.star_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_exp_two_pi_I_fin k j]

theorem star_twistedEigenvalues_sub {N p : ℕ} (r : ℕ → ℝ) (ε : ℝ) (k : Fin N)
    (hk : 1 ≤ (k : ℕ)) :
    star (twistedEigenvalues N p r ε k) = twistedEigenvalues N p r ε ⟨N - k, by omega⟩ := by
  have : NeZero N := ⟨by have := k.isLt; omega⟩; rw [star_twistedEigenvalues]
  congr 1; exact Fin.ext (by rw [Fin.val_neg' k]; exact Nat.mod_eq_of_lt (by omega))

private lemma posDFTMatrix_mul_twistedScaleDiag_mul_twistedShift {N : ℕ} [NeZero N] {ε : ℝ}
    (hε : 0 < ε) :
    posDFTMatrix N * twistedScaleDiag N ε * (twistedShift N ε).map Complex.ofReal =
      diagonal (fun k : Fin N ↦ Complex.ofReal (ε ^ (1 / (N : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) *
      (posDFTMatrix N * twistedScaleDiag N ε) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNneR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext k j; rw [Matrix.mul_apply, Matrix.diagonal_mul, twistedScaleDiag_eq_diagonal]
  simp only [Matrix.mul_diagonal, map_apply, twistedShift_apply]
  by_cases hj : (j : ℕ) + 1 < N
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp only [↓reduceIte, Complex.ofReal_one, mul_one, posDFTMatrix_apply]
      rw [show Complex.ofReal (ε ^ ((((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) =
          Complex.ofReal (ε ^ (1 / (N : ℝ))) * Complex.ofReal (ε ^ ((j : ℝ) / (N : ℝ))) by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hε, Nat.cast_add, Nat.cast_one]; congr 2; ring,
        show Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    · intro r _ hr; simp only [show (r : ℕ) ≠ (j : ℕ) + 1 from fun h ↦ hr (Fin.ext h),
        show ¬ ((r : ℕ) = 0 ∧ (j : ℕ) + 1 = N) from fun h ↦ by omega,
        ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hjN : (j : ℕ) + 1 = N := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨0, NeZero.pos N⟩]
    · simp only [hjN, (NeZero.ne N).symm, ↓reduceIte, posDFTMatrix_apply, true_and, Nat.cast_zero,
        mul_zero, zero_div, Complex.exp_zero, mul_one, Real.rpow_zero, Complex.ofReal_one]
      have hpow : Complex.ofReal (ε ^ (1 / (N : ℝ))) * Complex.ofReal (ε ^ ((j : ℝ) / (N : ℝ))) =
          Complex.ofReal ε := by
        have : (j : ℝ) + 1 = N := by exact_mod_cast hjN
        rw [← Complex.ofReal_mul, ← Real.rpow_add hε,
          show 1 / (N : ℝ) + (j : ℝ) / (N : ℝ) = 1 by field_simp [hNneR]; linarith, Real.rpow_one]
      have hjC : (j : ℂ) + 1 = (N : ℂ) := by exact_mod_cast hjN
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) = 1 := by
        rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by
          field_simp [hNne]; linear_combination (k : ℂ) * hjC, Complex.exp_nat_mul_two_pi_mul_I]
      rw [← hpow]; linear_combination (Real.sqrt N : ℂ)⁻¹ *
        Complex.ofReal (ε ^ (1 / (N : ℝ))) * Complex.ofReal (ε ^ ((j : ℝ) / (N : ℝ))) * hexp.symm
    · intro r _ hr; simp only [show (r : ℕ) ≠ (j : ℕ) + 1 by have := r.isLt; omega,
        show ¬ ((r : ℕ) = 0 ∧ (j : ℕ) + 1 = N) from fun h ↦ hr (Fin.ext h.1),
        ↓reduceIte, Complex.ofReal_zero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma scale_conj_left_inv {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    ((twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ) * (posDFTMatrix N * twistedScaleDiag N ε) =
      1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDFTMatrix N)ᴴ, posDFTMatrix_conjTranspose_mul_self,
    Matrix.one_mul, nonsing_inv_mul _ ((twistedScaleDiag N ε).isUnit_iff_isUnit_det.mp
      (isUnit_twistedScaleDiag hε))]

private lemma scale_conj_right_inv {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    (posDFTMatrix N * twistedScaleDiag N ε) * ((twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ) =
      1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (twistedScaleDiag N ε), mul_nonsing_inv _
    ((twistedScaleDiag N ε).isUnit_iff_isUnit_det.mp (isUnit_twistedScaleDiag hε)),
    Matrix.one_mul, posDFTMatrix_mul_conjTranspose_self]

/-- **Bini–Latouche–Meini shift diagonalization** for `0 < ε` and `N ≠ 0`. -/
theorem twistedShift_diagonalization {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    (twistedShift N ε).map Complex.ofReal = (twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ *
      diagonal (fun k : Fin N ↦ Complex.ofReal (ε ^ (1 / (N : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))) *
      posDFTMatrix N * twistedScaleDiag N ε := by
  have h := congrArg (((twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ) * ·)
    (posDFTMatrix_mul_twistedScaleDiag_mul_twistedShift (N := N) hε)
  rw [← Matrix.mul_assoc, scale_conj_left_inv hε, Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc] using h

/-- **Bini–Latouche–Meini polynomial diagonalization** for `0 < ε`, `N ≠ 0`, and any degree `p`. -/
theorem twistedCirculantPoly_diagonalization {N : ℕ} [NeZero N] (p : ℕ) (r : ℕ → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (twistedCirculantPoly N p r ε).map Complex.ofReal =
      (twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ *
        diagonal (twistedEigenvalues N p r ε) * posDFTMatrix N * twistedScaleDiag N ε := by
  let P := posDFTMatrix N * twistedScaleDiag N ε
  let Q := (twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ
  let d : Fin N → ℂ := fun k ↦
    Complex.ofReal (ε ^ (1 / (N : ℝ))) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))
  have hS' : twistedShift N (ε : ℂ) = Q * diagonal d * P := by
    have hmap : (twistedShift N ε).map Complex.ofReal = twistedShift N (ε : ℂ) :=
      map_twistedShift Complex.ofRealHom N ε
    rw [← hmap]; simpa only [P, Q, Matrix.mul_assoc] using twistedShift_diagonalization (N := N) hε
  have hSpow (m : ℕ) : (twistedShift N (ε : ℂ)) ^ m = Q * diagonal (fun k ↦ d k ^ m) * P := by
    induction m with
    | zero =>
      rw [pow_zero]; change 1 = Q * diagonal (fun _ ↦ 1) * P
      rw [diagonal_one, Matrix.mul_one]; exact (scale_conj_left_inv hε).symm
    | succ m ih =>
      rw [pow_succ', ih, hS']; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, scale_conj_right_inv hε, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
      simp only [← pow_succ']
  have hdpow (m : ℕ) (k : Fin N) : d k ^ m = Complex.ofReal (ε ^ ((m : ℝ) / (N : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) := by
    simp only [d, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (ε ^ (1 / (N : ℝ))),
      ← Real.rpow_mul hε.le, ← Complex.exp_natCast_mul]; congr 2; · congr 1; ring
    · ring
  have hmap : (twistedCirculantPoly N p r ε).map Complex.ofReal =
      ∑ m ∈ Finset.range (p + 1), (r m : ℂ) • (twistedShift N (ε : ℂ)) ^ m :=
    (map_twistedCirculantPoly Complex.ofRealHom N p r ε).trans (by
      rw [twistedCirculantPoly_def]; rfl)
  rw [hmap, show ∑ m ∈ Finset.range (p + 1), (r m : ℂ) • (twistedShift N (ε : ℂ)) ^ m =
      Q * (∑ m ∈ Finset.range (p + 1), (r m : ℂ) • diagonal (fun k ↦ d k ^ m)) * P by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hSpow m, Matrix.mul_smul, Matrix.smul_mul]]
  have hdiag : (∑ m ∈ Finset.range (p + 1), (r m : ℂ) • diagonal (fun k ↦ d k ^ m)) =
      diagonal (twistedEigenvalues N p r ε) := by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
    split_ifs with hij
    · subst hij; rw [twistedEigenvalues_def]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hdpow m i]; ring
    · simp
  rw [hdiag]; simp only [P, Q, Matrix.mul_assoc]

/-- FFT evaluation formula for `p < N`: `λ_k = √N * (F_N D_ε pad(r))_k`. -/
theorem twistedEigenvalues_eq_sqrt_mul_posDFTMatrix_mulVec {N p : ℕ} (hp : p < N) (r : ℕ → ℝ)
    (ε : ℝ) (k : Fin N) :
    twistedEigenvalues N p r ε k = (Real.sqrt N : ℂ) * (posDFTMatrix N *ᵥ (twistedScaleDiag N ε *ᵥ
        fun j : Fin N ↦ if (j : ℕ) ≤ p then (r j : ℂ) else 0)) k := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  let term : ℕ → ℂ := fun m ↦ (r m : ℂ) * Complex.ofReal (ε ^ ((m : ℝ) / (N : ℝ))) *
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))
  rw [twistedEigenvalues_def, mulVec, dotProduct, Finset.mul_sum]
  simp_rw [show ∀ j : Fin N, (Real.sqrt N : ℂ) * (posDFTMatrix N k j * (twistedScaleDiag N ε *ᵥ
      fun l : Fin N ↦ if (l : ℕ) ≤ p then (r l : ℂ) else 0) j) =
      if (j : ℕ) ≤ p then term j else 0 from fun j ↦ by
    rw [twistedScaleDiag_eq_diagonal, mulVec_diagonal, posDFTMatrix_apply]
    split_ifs with hjp; · linear_combination term j * mul_inv_cancel₀ hsqrt
    · simp]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ p then term m else 0) N]
  symm; refine (Finset.sum_subset (Finset.range_mono (by omega : p + 1 ≤ N)) ?_).symm.trans ?_
  · intro j _ hj; rw [Finset.mem_range] at hj; exact ite_eq_right_iff.2 fun h ↦ by omega
  · exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj; exact ite_eq_left_iff.2 fun h ↦ absurd (by omega) h

/-- Left-indexed block-diagonal matrix on `ι × J` assembling blocks `B i : Matrix J J R`. -/
def blockDiagLeft {ι J R : Type*} [DecidableEq ι] [Zero R] (B : ι → Matrix J J R) :
    Matrix (ι × J) (ι × J) R :=
  Matrix.of fun (p q : ι × J) ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem blockDiagLeft_def {ι J R : Type*} [DecidableEq ι] [Zero R] (B : ι → Matrix J J R) :
    blockDiagLeft B =
      Matrix.of fun (p q : ι × J) ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by rfl

@[simp, grind =] theorem blockDiagLeft_apply {ι J R : Type*} [DecidableEq ι] [Zero R]
    (B : ι → Matrix J J R) (p q : ι × J) :
    blockDiagLeft B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by rfl

@[simp] theorem blockDiagLeft_zero {ι J R : Type*} [DecidableEq ι] [Zero R] :
    blockDiagLeft (fun _ : ι ↦ (0 : Matrix J J R)) = 0 := by ext p q; simp

@[simp] theorem blockDiagLeft_one {ι J R : Type*} [DecidableEq ι] [DecidableEq J] [Zero R]
    [One R] : blockDiagLeft (fun _ : ι ↦ (1 : Matrix J J R)) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩; simp only [blockDiagLeft_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

theorem blockDiagLeft_add {ι J R : Type*} [DecidableEq ι] [AddZeroClass R]
    (B C : ι → Matrix J J R) :
    blockDiagLeft (fun i ↦ B i + C i) = blockDiagLeft B + blockDiagLeft C := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

theorem blockDiagLeft_smul {ι J S R : Type*} [DecidableEq ι] [Zero R] [SMulZeroClass S R]
    (c : S) (B : ι → Matrix J J R) : blockDiagLeft (fun i ↦ c • B i) = c • blockDiagLeft B := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [h]

@[simp] theorem blockDiagLeft_mul {ι J R : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    [Semiring R] (B C : ι → Matrix J J R) :
    blockDiagLeft B * blockDiagLeft C = blockDiagLeft (fun i ↦ B i * C i) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product, blockDiagLeft_apply]
  dsimp; rw [Finset.sum_eq_single i]
  · split_ifs with hi; · subst hi; simp [Matrix.mul_apply]
    · simp [hi]
  · intro k _ hk; simp [Ne.symm hk]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

theorem diagonal_kronecker_eq_blockDiagLeft {ι J R : Type*} [DecidableEq ι] [Semiring R]
    (d : ι → R) (A : Matrix J J R) : diagonal d ⊗ₖ A = blockDiagLeft (fun i ↦ d i • A) := by
  ext ⟨i, j⟩ ⟨i', j'⟩; simp only [kroneckerMap_apply, diagonal_apply, blockDiagLeft_apply,
    Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem one_kronecker_eq_blockDiagLeft {ι J R : Type*} [DecidableEq ι] [Semiring R]
    (A : Matrix J J R) : (1 : Matrix ι ι R) ⊗ₖ A = blockDiagLeft (fun _ : ι ↦ A) := by
  simpa only [diagonal_one, one_smul] using
    diagonal_kronecker_eq_blockDiagLeft (fun _ : ι ↦ (1 : R)) A

/-- Over any semiring, `blockDiagLeft B` is a unit iff every diagonal block `B i` is a unit. -/
theorem isUnit_blockDiagLeft_iff {ι J R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [Semiring R] (B : ι → Matrix J J R) :
    IsUnit (blockDiagLeft B) ↔ ∀ i : ι, IsUnit (B i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun h ↦ ?_⟩
  · let C : Matrix J J R := Matrix.of fun j j' ↦ (↑u⁻¹ : Matrix (ι × J) (ι × J) R) (i, j) (i, j')
    refine ⟨⟨B i, C, ?_, ?_⟩, rfl⟩ <;> ext j j'
    · have h1 := congrFun (congrFun (hu ▸ u.mul_inv) (i, j)) (i, j')
      rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product,
        Finset.sum_eq_single i] at h1
      · simpa [C, Matrix.mul_apply, Matrix.one_apply] using h1
      · intro k _ hk; simp [Ne.symm hk]
      · exact fun hm ↦ absurd (Finset.mem_univ i) hm
    · have h1 := congrFun (congrFun (hu ▸ u.inv_mul) (i, j)) (i, j')
      rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product,
        Finset.sum_eq_single i] at h1
      · simpa [C, Matrix.mul_apply, Matrix.one_apply] using h1
      · intro k _ hk; simp [hk]
      · exact fun hm ↦ absurd (Finset.mem_univ i) hm
  · choose u hu using h
    refine ⟨⟨blockDiagLeft B, blockDiagLeft (fun i ↦ (↑(u i)⁻¹ : Matrix J J R)), ?_, ?_⟩, rfl⟩
    · rw [blockDiagLeft_mul]; simpa only [← blockDiagLeft_one] using congrArg blockDiagLeft
        (funext fun i ↦ by rw [← hu i]; exact (u i).mul_inv)
    · rw [blockDiagLeft_mul]; simpa only [← blockDiagLeft_one] using congrArg blockDiagLeft
        (funext fun i ↦ by rw [← hu i]; exact (u i).inv_mul)

theorem inv_blockDiagLeft {ι J R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq J]
    [Fintype J] [CommRing R] {B : ι → Matrix J J R} (hB : ∀ i : ι, IsUnit (B i)) :
    (blockDiagLeft B)⁻¹ = blockDiagLeft (fun i ↦ (B i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [blockDiagLeft_mul, show (fun i ↦ B i * (B i)⁻¹) = fun _ ↦ 1 from funext fun i ↦
      mul_nonsing_inv (B i) ((B i).isUnit_iff_isUnit_det.mp (hB i)), blockDiagLeft_one]

/-- **Kronecker pencil block diagonalization**: `R_ε ⊗ M + τ (I_N ⊗ K)` decouples into
`J × J` blocks `λ_k M + τ K` for `0 < ε` and `N ≠ 0`. -/
theorem twistedCirculantPoly_kronecker_pencil_diagonalization {N : ℕ} [NeZero N] {J : Type*}
    [Fintype J] [DecidableEq J] (p : ℕ) (r : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ)
    (M K : Matrix J J ℝ) :
    ((twistedCirculantPoly N p r ε) ⊗ₖ M +
      τ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ K)).map Complex.ofReal =
      (((twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ)) *
        blockDiagLeft (fun k ↦
          twistedEigenvalues N p r ε k • M.map Complex.ofReal + (τ : ℂ) • K.map Complex.ofReal) *
        ((posDFTMatrix N * twistedScaleDiag N ε) ⊗ₖ (1 : Matrix J J ℂ)) := by
  have hLHS : ((twistedCirculantPoly N p r ε) ⊗ₖ M +
      τ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ K)).map Complex.ofReal =
      (twistedCirculantPoly N p r ε).map Complex.ofReal ⊗ₖ M.map Complex.ofReal +
        (τ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ K.map Complex.ofReal) := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp only [map_apply, Matrix.add_apply, Matrix.smul_apply,
      kroneckerMap_apply, smul_eq_mul, Matrix.one_apply]
    push_cast; by_cases hi : i = i' <;> simp [hi]
  rw [hLHS, blockDiagLeft_add, ← diagonal_kronecker_eq_blockDiagLeft, blockDiagLeft_smul,
    ← one_kronecker_eq_blockDiagLeft, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      twistedCirculantPoly_diagonalization p r hε]; simp only [Matrix.mul_assoc]
  · congr 1; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, scale_conj_left_inv hε]

open scoped Matrix.Norms.L2Operator in
/-- Exact Euclidean condition number of `(posDFTMatrix N * twistedScaleDiag N ε) ⊗ I_J`. -/
theorem l2CondNumber_posDFTMatrix_mul_twistedScaleDiag_kronecker_one {N : ℕ} [NeZero N]
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((posDFTMatrix N * twistedScaleDiag N ε) ⊗ₖ (1 : Matrix J J ℂ)).l2CondNumber =
      ε ^ (1 / (N : ℝ) - 1) := by
  have hU := posDFTMatrix_mem_unitaryGroup N
  have hP : ‖posDFTMatrix N * twistedScaleDiag N ε‖ = 1 := by
    change ‖((⟨posDFTMatrix N, hU⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
      Matrix (Fin N) (Fin N) ℂ) * twistedScaleDiag N ε‖ = 1
    rw [CStarRing.norm_coe_unitary_mul, l2_opNorm_twistedScaleDiag hε hε1]
  have hQ : ‖(twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ‖ = ε ^ (1 / (N : ℝ) - 1) := by
    change ‖(twistedScaleDiag N ε)⁻¹ * ((⟨(posDFTMatrix N)ᴴ, Unitary.star_mem hU⟩ :
      unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ)‖ = _
    rw [CStarRing.norm_mul_coe_unitary, l2_opNorm_inv_twistedScaleDiag hε hε1]
  have hinv : ((posDFTMatrix N * twistedScaleDiag N ε) ⊗ₖ (1 : Matrix J J ℂ))⁻¹ =
      ((twistedScaleDiag N ε)⁻¹ * (posDFTMatrix N)ᴴ) ⊗ₖ (1 : Matrix J J ℂ) :=
    Matrix.inv_eq_right_inv <| by
      rw [← mul_kronecker_mul, scale_conj_right_inv hε, Matrix.mul_one, one_kronecker_one]
  rw [l2CondNumber_def, hinv, l2_opNorm_kronecker, l2_opNorm_kronecker, hP, hQ,
    show ‖(1 : Matrix J J ℂ)‖ = 1 by rw [← diagonal_one, l2_opNorm_diagonal]; simp]; simp

/-! ### Section 5: Diagonal dominance bridge and real-part eigenvalue lower bound -/

/-- Exact off-diagonal row sum of `lowerToeplitzPoly N p r` at row `i : Fin N`. -/
theorem offDiagRowSum_lowerToeplitzPoly (N p : ℕ) (r : ℕ → ℝ) (i : Fin N) :
    (lowerToeplitzPoly N p r).offDiagRowSum i = ∑ m ∈ Finset.Icc 1 (min (i : ℕ) p), |r m| := by
  rw [offDiagRowSum_def, show (∑ j ∈ Finset.univ.erase i, ‖lowerToeplitzPoly N p r i j‖) =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin N ↦ (j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ p),
        |r ((i : ℕ) - j)| from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [lowerToeplitzPoly_apply]; split_ifs <;> simp]
  refine Finset.sum_bij (fun j _ ↦ (i : ℕ) - (j : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro j hj; rw [Finset.mem_filter, Finset.mem_erase] at hj
    have := Fin.val_ne_of_ne hj.1.1; rw [Finset.mem_Icc]; omega
  · intro a ha b hb hab; rw [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
  · intro m hm; rw [Finset.mem_Icc] at hm
    have := hm.2.trans (min_le_left _ _); have := hm.2.trans (min_le_right _ _)
    refine ⟨⟨(i : ℕ) - m, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩,
      by dsimp; omega, by dsimp; omega⟩

/-- Exact off-diagonal column sum of `lowerToeplitzPoly N p r` at column `j : Fin N`. -/
theorem offDiagColSum_lowerToeplitzPoly (N p : ℕ) (r : ℕ → ℝ) (j : Fin N) :
    (lowerToeplitzPoly N p r).offDiagColSum j =
      ∑ m ∈ Finset.Icc 1 (min (N - 1 - (j : ℕ)) p), |r m| := by
  rw [offDiagColSum_def, show (∑ i ∈ Finset.univ.erase j, ‖lowerToeplitzPoly N p r i j‖) =
      ∑ i ∈ (Finset.univ.erase j).filter (fun i : Fin N ↦ (j : ℕ) ≤ i ∧ (i : ℕ) - j ≤ p),
        |r ((i : ℕ) - j)| from by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [lowerToeplitzPoly_apply]; split_ifs <;> simp]
  refine Finset.sum_bij (fun i _ ↦ (i : ℕ) - (j : ℕ)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i hi; rw [Finset.mem_filter, Finset.mem_erase] at hi
    have := Fin.val_ne_of_ne hi.1.1; have := i.isLt; rw [Finset.mem_Icc]; omega
  · intro a ha b hb hab; rw [Finset.mem_filter] at ha hb; exact Fin.ext (by omega)
  · intro m hm; rw [Finset.mem_Icc] at hm
    have := hm.2.trans (min_le_left _ _); have := hm.2.trans (min_le_right _ _); have := j.isLt
    refine ⟨⟨(j : ℕ) + m, by omega⟩, ?_, by dsimp; omega⟩
    rw [Finset.mem_filter, Finset.mem_erase]
    exact ⟨⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩,
      by dsimp; omega, by dsimp; omega⟩

/-- General row/column diagonal-dominance equivalences for `lowerToeplitzPoly N p r` (`N ≠ 0`). -/
theorem isRowDiagDominant_lowerToeplitzPoly_iff_min {N p : ℕ} [NeZero N] (r : ℕ → ℝ) :
    (lowerToeplitzPoly N p r).IsRowDiagDominant ↔
      ∑ m ∈ Finset.Icc 1 (min (N - 1) p), |r m| ≤ |r 0| := by
  rw [isRowDiagDominant_iff]; refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · simpa [offDiagRowSum_lowerToeplitzPoly, Real.norm_eq_abs] using
      h (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N)
  · rw [offDiagRowSum_lowerToeplitzPoly, lowerToeplitzPoly_apply_diag, Real.norm_eq_abs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_min_right p
      (Nat.le_sub_one_of_lt i.isLt))) fun _ _ _ ↦ abs_nonneg _).trans h

theorem isColDiagDominant_lowerToeplitzPoly_iff_min {N p : ℕ} [NeZero N] (r : ℕ → ℝ) :
    (lowerToeplitzPoly N p r).IsColDiagDominant ↔
      ∑ m ∈ Finset.Icc 1 (min (N - 1) p), |r m| ≤ |r 0| := by
  rw [isColDiagDominant_iff]; refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · simpa [offDiagColSum_lowerToeplitzPoly, Real.norm_eq_abs] using h (⟨0, NeZero.pos N⟩ : Fin N)
  · rw [offDiagColSum_lowerToeplitzPoly, lowerToeplitzPoly_apply_diag, Real.norm_eq_abs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_min_right p
      (Nat.sub_le _ _))) fun _ _ _ ↦ abs_nonneg _).trans h

theorem isRowDiagDominant_lowerToeplitzPoly_iff {N p : ℕ} (hp : p < N) (r : ℕ → ℝ) :
    (lowerToeplitzPoly N p r).IsRowDiagDominant ↔ ∑ m ∈ Finset.Icc 1 p, |r m| ≤ |r 0| := by
  have : NeZero N := ⟨by omega⟩
  rw [isRowDiagDominant_lowerToeplitzPoly_iff_min, min_eq_right (by omega)]

theorem isColDiagDominant_lowerToeplitzPoly_iff {N p : ℕ} (hp : p < N) (r : ℕ → ℝ) :
    (lowerToeplitzPoly N p r).IsColDiagDominant ↔ ∑ m ∈ Finset.Icc 1 p, |r m| ≤ |r 0| := by
  have : NeZero N := ⟨by omega⟩
  rw [isColDiagDominant_lowerToeplitzPoly_iff_min, min_eq_right (by omega)]

theorem isColDiagDominant_lowerToeplitzPoly_iff_isRowDiagDominant (N p : ℕ) (r : ℕ → ℝ) :
    (lowerToeplitzPoly N p r).IsColDiagDominant ↔ (lowerToeplitzPoly N p r).IsRowDiagDominant := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [isColDiagDominant_iff, isRowDiagDominant_iff]
  · have : NeZero N := ⟨hN.ne'⟩
    rw [isColDiagDominant_lowerToeplitzPoly_iff_min, isRowDiagDominant_lowerToeplitzPoly_iff_min]

/-- Lower bound on `(twistedEigenvalues N p r ε k).re` for any `ε ∈ [0, 1]` and arbitrary `p`. -/
theorem re_twistedEigenvalues_ge_of_mem_Icc {N p : ℕ} {r : ℕ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (k : Fin N) :
    r 0 - ∑ m ∈ Finset.Icc 1 p, |r m| ≤ (twistedEigenvalues N p r ε k).re := by
  rw [twistedEigenvalues_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p), Complex.add_re,
    Complex.re_sum, show ((r 0 : ℂ) * Complex.ofReal (ε ^ (((0 : ℕ) : ℝ) / (N : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℕ) : ℂ) / (N : ℂ))).re = r 0 by simp,
    show Finset.Ico 1 (p + 1) = Finset.Icc 1 p by ext m; simp]
  have hsum : -(∑ m ∈ Finset.Icc 1 p, |r m|) ≤ ∑ m ∈ Finset.Icc 1 p,
      ((r m : ℂ) * Complex.ofReal (ε ^ ((m : ℝ) / (N : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))).re := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    set z : ℂ := (r m : ℂ) * Complex.ofReal (ε ^ ((m : ℝ) / (N : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))
    have hnorm : ‖z‖ ≤ |r m| := by
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ))‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ) =
          Complex.ofReal (2 * Real.pi * (k : ℝ) * (m : ℝ) / (N : ℝ)) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [show z = _ from rfl, norm_mul, norm_mul, hexp, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hε.1 _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one hε.1 hε.2 (by positivity))
    linarith [(neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hnorm)]
  linarith

theorem re_twistedEigenvalues_ge_of_mem_Ioc {N p : ℕ} {r : ℕ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (k : Fin N) :
    r 0 - ∑ m ∈ Finset.Icc 1 p, |r m| ≤ (twistedEigenvalues N p r ε k).re :=
  re_twistedEigenvalues_ge_of_mem_Icc ⟨hε.1.le, hε.2⟩ k

theorem re_twistedEigenvalues_nonneg_of_sum_le {N p : ℕ} {r : ℕ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ m ∈ Finset.Icc 1 p, |r m| ≤ r 0) (k : Fin N) :
    0 ≤ (twistedEigenvalues N p r ε k).re := by
  linarith [re_twistedEigenvalues_ge_of_mem_Icc (N := N) (p := p) (r := r) hε k]

theorem re_twistedEigenvalues_pos_of_sum_lt {N p : ℕ} {r : ℕ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ m ∈ Finset.Icc 1 p, |r m| < r 0) (k : Fin N) :
    0 < (twistedEigenvalues N p r ε k).re := by
  linarith [re_twistedEigenvalues_ge_of_mem_Icc (N := N) (p := p) (r := r) hε k]

theorem re_twistedEigenvalues_nonneg_of_isRowDiagDominant {N p : ℕ} (hp : p < N) {r : ℕ → ℝ}
    (hr0 : 0 ≤ r 0) (hdom : (lowerToeplitzPoly N p r).IsRowDiagDominant) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (k : Fin N) : 0 ≤ (twistedEigenvalues N p r ε k).re := by
  have hsum := (isRowDiagDominant_lowerToeplitzPoly_iff hp r).mp hdom
  rw [abs_of_nonneg hr0] at hsum; exact re_twistedEigenvalues_nonneg_of_sum_le hε hsum k

/-! ### Section 6: Nontrivial positive and negative witnesses -/

theorem subdiagShift_fin_three_sq_ne_zero {R : Type*} [Semiring R] [Nontrivial R] :
    (subdiagShift 3 : Matrix (Fin 3) (Fin 3) R) ^ 2 ≠ 0 := by
  intro h; have h20 := congrFun (congrFun h 2) 0
  rw [subdiagShift_pow_apply, Matrix.zero_apply] at h20; simp at h20

theorem twistedShift_fin_two_ne_subdiagShift {R : Type*} [Semiring R] [Nontrivial R] :
    twistedShift 2 (1 : R) ≠ subdiagShift 2 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  rw [twistedShift_apply, subdiagShift_apply] at h01; simp at h01

open scoped Matrix.Norms.L2Operator in
/-- Positive `Fin 2` BDF1 witness (`r = [1, -1]`, `ε = 1 / 4`): diagonal dominance,
exact eigenvalues `1 / 2` and `3 / 2`, diagonalization, and condition number `2`. -/
theorem twistedCirculant_fin_two_bdf1_witness :
    let r : ℕ → ℝ := fun | 0 => 1 | 1 => -1 | _ => 0
    (lowerToeplitzPoly 2 1 r).IsRowDiagDominant ∧ (lowerToeplitzPoly 2 1 r).IsColDiagDominant ∧
      twistedEigenvalues 2 1 r (1 / 4) 0 = (1 / 2 : ℂ) ∧
      twistedEigenvalues 2 1 r (1 / 4) 1 = (3 / 2 : ℂ) ∧
      (twistedCirculantPoly 2 1 r (1 / 4)).map Complex.ofReal =
        (twistedScaleDiag 2 (1 / 4))⁻¹ * (posDFTMatrix 2)ᴴ *
          diagonal (twistedEigenvalues 2 1 r (1 / 4)) * posDFTMatrix 2 *
          twistedScaleDiag 2 (1 / 4) ∧
      (twistedScaleDiagReal 2 (1 / 4)).l2CondNumber = 2 := by
  dsimp only; set r : ℕ → ℝ := fun | 0 => 1 | 1 => -1 | _ => 0
  have hεpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hsqrt : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrow : (lowerToeplitzPoly 2 1 r).IsRowDiagDominant :=
    (isRowDiagDominant_lowerToeplitzPoly_iff (by decide) r).mpr (by simp [r])
  have hlam (k : Fin 2) : twistedEigenvalues 2 1 r (1 / 4) k =
      1 - (1 / 2 : ℂ) * Complex.exp ((k : ℂ) * Real.pi * Complex.I) := by
    rw [twistedEigenvalues_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [r, Nat.cast_zero, zero_div, Real.rpow_zero, mul_zero, Complex.exp_zero, mul_one,
      Nat.cast_one, Complex.ofReal_one, Complex.ofReal_neg]
    rw [show ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num, hsqrt,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((2 : ℕ) : ℂ) =
        (k : ℂ) * Real.pi * Complex.I by push_cast; ring]; push_cast; ring
  refine ⟨hrow, (isColDiagDominant_lowerToeplitzPoly_iff_isRowDiagDominant 2 1 r).mpr hrow,
    by rw [hlam]; norm_num, by rw [hlam]; simp [Complex.exp_pi_mul_I]; norm_num,
    twistedCirculantPoly_diagonalization 1 r hεpos, ?_⟩
  rw [l2CondNumber_twistedScaleDiagReal hεpos (by norm_num),
    show (1 : ℝ) / ((2 : ℕ) : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hεpos.le, hsqrt]
  norm_num

/-- Negative `Fin 2` sharpness witness (`N = 2, p = 2`): `lowerToeplitzPoly 2 2 r` is blind to
`r 2` since `(subdiagShift 2) ^ 2 = 0`, showing sharpness of `p < N`. -/
theorem lowerToeplitzPoly_fin_two_deg_two_blind_witness :
    let r : ℕ → ℝ := fun | 0 => 1 | 2 => -10 | _ => 0
    lowerToeplitzPoly 2 2 r = 1 ∧ (lowerToeplitzPoly 2 2 r).IsRowDiagDominant ∧
      |r 0| < ∑ m ∈ Finset.Icc 1 2, |r m| ∧ (twistedEigenvalues 2 2 r 1 0).re < 0 := by
  dsimp only; set r : ℕ → ℝ := fun | 0 => 1 | 2 => -10 | _ => 0
  have hL : lowerToeplitzPoly 2 2 r = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [r]
  refine ⟨hL, by rw [hL, ← diagonal_one]; exact isRowDiagDominant_diagonal _, ?_, ?_⟩
  · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]; norm_num [r]
  · rw [twistedEigenvalues_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [r]

end Matrix
