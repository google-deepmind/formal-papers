/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Data.Nat.Dist
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Leading Spectral Regularity and Deift's Generic Regularity Theorem

This module develops leading spectral regularity for Hermitian matrices over `[RCLike 𝕜]` and
Deift's genericity theorem for real symmetric and banded real symmetric matrices:

1. **Leading principal submatrices and strict interlacing**: Hermiticity and single-step Cauchy
   interlacing of consecutive leading principal submatrices `A.leadingPrincipalSubmatrix`, together
   with `Matrix.StepInterlaces.strictMono_of_disjoint` showing that single-step interlacing plus
   spectral disjointness forces strict eigenvalue monotonicity on both matrices.
2. **Leading spectral regularity (`Matrix.IsLeadingRegular`)**: simple spectra on every leading
   principal minor and pairwise disjoint spectra between consecutive leading minors. We prove
   `Matrix.isLeadingRegular_iff_disjoint` (consecutive spectral disjointness alone implies simple
   spectra at every level), and full algebraic equivalences with characteristic-polynomial
   separability, coprimality, discriminants, and resultants
   (`Matrix.isLeadingRegular_iff_resultant_ne_zero`, `Matrix.leadingResultantProd`).
3. **Jacobi and tridiagonal regularity**: every real symmetric tridiagonal matrix
   `Matrix.symTridiag N a b` with nonzero off-diagonal weights `∀ i, b i ≠ 0` (and in particular
   `Matrix.symTridiag N 0 (fun _ ↦ 1)`) is `IsLeadingRegular`, proved via the three-term
   characteristic-polynomial recurrence and Bézout coprimality.
4. **Banded symmetric subspaces and Deift's theorem**: the subspace `Matrix.bandedSymmSubmodule N d`
   of `(2 d + 1)`-diagonal real symmetric matrices, real-analyticity of `leadingResultantProd`,
   openness, density, and additive-Haar nullity of the irregular locus (via
   `AnalyticOnNhd.interior_setOf_eq_zero_eq_empty` and `AnalyticOnNhd.measure_setOf_eq_zero`) in
   arbitrary regular-inhabited subspaces, in `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`
   (for all additive Haar measures, Frobenius `volume`, and `TauCeti.symmetricLebesgue N`), and in
   `bandedSymmSubmodule N d` when `1 ≤ d ∨ N ≤ 1`.
5. **Non-vacuity and sharpness witnesses**: a `3 × 3` diagonal matrix whose minors each have
   simple spectrum yet fail regularity, a `3 × 3` regular tridiagonal witness, and sharpness of
   `1 ≤ d ∨ N ≤ 1` in `bandedSymmSubmodule 2 0`.

## Main declarations

* `Matrix.IsHermitian.leadingPrincipalSubmatrix`,
  `Matrix.IsHermitian.stepInterlaces_leadingPrincipalSubmatrix`
* `Matrix.StepInterlaces.strictMono_left_of_disjoint`,
  `Matrix.StepInterlaces.strictMono_right_of_disjoint`,
  `Matrix.StepInterlaces.strictMono_of_disjoint`
* `Matrix.IsLeadingRegular`, `Matrix.isLeadingRegular_iff_disjoint`,
  `Matrix.isLeadingRegular_iff_isCoprime_charpoly`,
  `Matrix.isLeadingRegular_iff_discr_and_resultant_ne_zero`,
  `Matrix.isLeadingRegular_iff_resultant_ne_zero`, `Matrix.leadingResultantProd`,
  `Matrix.isLeadingRegular_iff_leadingResultantProd_ne_zero`
* `Matrix.isLeadingRegular_symTridiag_of_ne_zero`, `Matrix.isLeadingRegular_symTridiag_zero_one`
* `Matrix.bandedSymmSubmodule`, `Matrix.isOpen_isLeadingRegular_submodule`,
  `Matrix.dense_isLeadingRegular_submodule`,
  `Matrix.addHaar_not_isLeadingRegular_submodule_eq_zero`
* `Matrix.isOpen_isLeadingRegular`, `Matrix.dense_isLeadingRegular`,
  `Matrix.addHaar_not_isLeadingRegular_eq_zero`, `Matrix.volume_not_isLeadingRegular_eq_zero`,
  `Matrix.symmetricLebesgue_not_isLeadingRegular_eq_zero`
* `Matrix.isOpen_isLeadingRegular_bandedSymmSubmodule`,
  `Matrix.dense_isLeadingRegular_bandedSymmSubmodule`,
  `Matrix.addHaar_not_isLeadingRegular_bandedSymmSubmodule_eq_zero`

## Formalization notes

None.

## References

* Tomasz Maciążek, Uzy Smilansky, *Can one hear a matrix? Recovering a real symmetric matrix
  from its spectral data*, arXiv:2106.01819 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Polynomial Set Topology

namespace Matrix

/-! ### 1. Leading Principal Submatrices and Single-Step Cauchy Interlacing -/

section LeadingSubmatrixCast

/-- Restricting the `(n + 1) × (n + 1)` leading principal submatrix along `Fin.castSucc` recovers
the `n × n` leading principal submatrix. -/
theorem leadingPrincipalSubmatrix_castSucc {N n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin N) (Fin N) 𝕜) (hn : n + 1 ≤ N) :
    A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) =
      (A.leadingPrincipalSubmatrix hn).submatrix Fin.castSucc Fin.castSucc := rfl

end LeadingSubmatrixCast

section LeadingSubmatrix

variable {N n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Every leading principal submatrix of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.leadingPrincipalSubmatrix {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : A.IsHermitian) (hn : n ≤ N) : (A.leadingPrincipalSubmatrix hn).IsHermitian :=
  hA.submatrix (Fin.castLE hn)

/-- Consecutive leading principal submatrices of a Hermitian matrix satisfy single-step Cauchy
interlacing. -/
theorem IsHermitian.stepInterlaces_leadingPrincipalSubmatrix {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    StepInterlaces (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))
      (hA.leadingPrincipalSubmatrix hn) := by
  rw [stepInterlaces_iff_card_succ_eq_and_interlaces]
  refine ⟨by simp, ?_⟩
  let f : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hsub := Interlaces.submatrix (hA.leadingPrincipalSubmatrix hn) f
  have heq : (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc =
      ((hA.leadingPrincipalSubmatrix hn).submatrix f).eigenvaluesInc :=
    IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_castSucc A hn) _ _
  refine ⟨by simp, fun i ↦ ?_⟩
  have hi := hsub.2 i
  rw [← heq] at hi
  exact hi

/-- The range of the ascending eigenvalue enumeration `eigenvaluesInc` equals the range of
`eigenvalues`. -/
theorem IsHermitian.range_eigenvaluesInc_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    Set.range hA.eigenvaluesInc = Set.range hA.eigenvalues := by
  ext x
  simp only [Set.mem_range, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)) i.rev, by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm j).rev, by simp⟩

/-- Ascending eigenvalues of a Hermitian matrix are strictly increasing if and only if the
enumeration `eigenvaluesInc` is injective. -/
theorem IsHermitian.strictMono_eigenvaluesInc_iff_injective {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    StrictMono hA.eigenvaluesInc ↔ Function.Injective hA.eigenvaluesInc :=
  ⟨fun h ↦ h.injective, fun h _ _ hij ↦
    lt_of_le_of_ne (hA.eigenvaluesInc_mono hij.le) (fun heq ↦ hij.ne (h heq))⟩

/-- The unique ascending eigenvalue of a `1 × 1` Hermitian matrix is the real part of its entry. -/
theorem IsHermitian.eigenvaluesInc_fin_one {A : Matrix (Fin 1) (Fin 1) 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin 1))) :
    hA.eigenvaluesInc i = RCLike.re (A 0 0) := by
  have hmem : (hA.eigenvaluesInc i : 𝕜) ∈ A.charpoly.roots := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    exact ⟨i.rev, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hchar : A.charpoly = X - C (A 0 0) := by
    rw [charpoly, det_fin_one]
    simp [charmatrix]
  rw [hchar, roots_X_sub_C, Multiset.mem_singleton] at hmem
  simpa only [RCLike.ofReal_re] using congrArg RCLike.re hmem

end LeadingSubmatrix

/-! ### 2. Strict Interlacing from Disjoint Spectra -/

section StrictInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {B : Matrix m m 𝕜} {A : Matrix n n 𝕜} {hB : B.IsHermitian} {hA : A.IsHermitian}

/-- When `StepInterlaces hB hA` holds with disjoint spectra, each lower interlacing inequality is
strict. -/
theorem StepInterlaces.lt_eigenvaluesInc_of_disjoint (hinter : StepInterlaces hB hA)
    (hdisj : Disjoint (Set.range hB.eigenvaluesInc) (Set.range hA.eigenvaluesInc))
    (i : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.cast hinter.card_succ_eq i.castSucc) < hB.eigenvaluesInc i :=
  lt_of_le_of_ne (hinter.2 i).1 fun hEq ↦ (Set.disjoint_left.mp hdisj ⟨i, rfl⟩) ⟨_, hEq⟩

/-- When `StepInterlaces hB hA` holds with disjoint spectra, each upper interlacing inequality is
strict. -/
theorem StepInterlaces.eigenvaluesInc_lt_of_disjoint (hinter : StepInterlaces hB hA)
    (hdisj : Disjoint (Set.range hB.eigenvaluesInc) (Set.range hA.eigenvaluesInc))
    (i : Fin (Fintype.card m)) :
    hB.eigenvaluesInc i < hA.eigenvaluesInc (Fin.cast hinter.card_succ_eq i.succ) :=
  lt_of_le_of_ne (hinter.2 i).2 fun hEq ↦ (Set.disjoint_left.mp hdisj ⟨i, rfl⟩) ⟨_, hEq.symm⟩

/-- Single-step interlacing with disjoint spectra forces the smaller matrix to have strictly
increasing (simple) eigenvalues. -/
theorem StepInterlaces.strictMono_left_of_disjoint (hinter : StepInterlaces hB hA)
    (hdisj : Disjoint (Set.range hB.eigenvaluesInc) (Set.range hA.eigenvaluesInc)) :
    StrictMono hB.eigenvaluesInc := by
  intro i j hij
  have hle : Fin.cast hinter.card_succ_eq i.succ ≤ Fin.cast hinter.card_succ_eq j.castSucc := by
    simp only [Fin.le_def, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
    exact hij
  exact (hinter.eigenvaluesInc_lt_of_disjoint hdisj i).trans
    ((hA.eigenvaluesInc_mono hle).trans_lt (hinter.lt_eigenvaluesInc_of_disjoint hdisj j))

/-- Single-step interlacing with disjoint spectra forces the larger matrix to have strictly
increasing (simple) eigenvalues. -/
theorem StepInterlaces.strictMono_right_of_disjoint (hinter : StepInterlaces hB hA)
    (hdisj : Disjoint (Set.range hB.eigenvaluesInc) (Set.range hA.eigenvaluesInc)) :
    StrictMono hA.eigenvaluesInc := by
  intro a b hab
  have ha : a.val < Fintype.card m := by have := hinter.card_succ_eq; omega
  let i : Fin (Fintype.card m) := ⟨a.val, ha⟩
  have hle : Fin.cast hinter.card_succ_eq i.succ ≤ b := by
    simp only [Fin.le_def, Fin.val_cast, Fin.val_succ]
    exact hab
  exact ((hinter.lt_eigenvaluesInc_of_disjoint hdisj i).trans
    (hinter.eigenvaluesInc_lt_of_disjoint hdisj i)).trans_le (hA.eigenvaluesInc_mono hle)

/-- Single-step interlacing with disjoint spectra forces both matrices to have simple
eigenvalues. -/
theorem StepInterlaces.strictMono_of_disjoint (hinter : StepInterlaces hB hA)
    (hdisj : Disjoint (Set.range hB.eigenvaluesInc) (Set.range hA.eigenvaluesInc)) :
    StrictMono hB.eigenvaluesInc ∧ StrictMono hA.eigenvaluesInc :=
  ⟨hinter.strictMono_left_of_disjoint hdisj, hinter.strictMono_right_of_disjoint hdisj⟩

end StrictInterlacing

/-! ### 3. Leading Spectral Regularity and Algebraic Equivalences -/

section IsLeadingRegular

/-- A square matrix `A : Matrix (Fin N) (Fin N) 𝕜` over `[RCLike 𝕜]` is **leading regular** if it
is Hermitian, every leading principal submatrix `A^{(n)}` (`n ≤ N`) has simple eigenvalues, and
consecutive leading principal submatrices `A^{(n)}` and `A^{(n+1)}` (`n + 1 ≤ N`) have disjoint
spectra. -/
def IsLeadingRegular {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∃ hA : A.IsHermitian,
    (∀ (n : ℕ) (hn : n ≤ N), StrictMono (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
    (∀ (n : ℕ) (hn : n + 1 ≤ N),
      Disjoint (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
        (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc))

theorem isLeadingRegular_def {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin N) (Fin N) 𝕜) :
    A.IsLeadingRegular =
      (∃ hA : A.IsHermitian,
        (∀ (n : ℕ) (hn : n ≤ N), StrictMono (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
        (∀ (n : ℕ) (hn : n + 1 ≤ N),
          Disjoint
            (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
            (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc))) := rfl

@[grind =]
theorem isLeadingRegular_iff {N : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin N) (Fin N) 𝕜} :
    A.IsLeadingRegular ↔
      ∃ hA : A.IsHermitian,
        (∀ (n : ℕ) (hn : n ≤ N), StrictMono (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
        (∀ (n : ℕ) (hn : n + 1 ≤ N),
          Disjoint
            (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
            (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc)) :=
  Iff.rfl

/-- A leading regular matrix is Hermitian. -/
theorem IsLeadingRegular.isHermitian {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hreg : A.IsLeadingRegular) : A.IsHermitian :=
  hreg.1

/-- Every leading principal submatrix of a leading regular matrix has strictly increasing (simple)
eigenvalues. -/
theorem IsLeadingRegular.strictMono_eigenvaluesInc {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hreg : A.IsLeadingRegular) (hA : A.IsHermitian)
    {n : ℕ} (hn : n ≤ N) :
    StrictMono (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc :=
  hreg.2.1 n hn

/-- Consecutive leading principal submatrices of a leading regular matrix have disjoint spectra. -/
theorem IsLeadingRegular.disjoint_eigenvaluesInc {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hreg : A.IsLeadingRegular) (hA : A.IsHermitian)
    {n : ℕ} (hn : n + 1 ≤ N) :
    Disjoint (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
      (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) :=
  hreg.2.2 n hn

/-- Any two eigenvalues of consecutive leading principal submatrices of a leading regular matrix are
distinct. -/
theorem IsLeadingRegular.ne_eigenvaluesInc {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hreg : A.IsLeadingRegular) (hA : A.IsHermitian)
    {n : ℕ} (hn : n + 1 ≤ N) (i : Fin (Fintype.card (Fin n)))
    (j : Fin (Fintype.card (Fin (n + 1)))) :
    (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc i ≠
      (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc j :=
  Set.disjoint_left.mp (hreg.disjoint_eigenvaluesInc hA hn) ⟨i, rfl⟩ ∘ fun h ↦ ⟨j, h.symm⟩

private lemma leadingPrincipalSubmatrix_leadingPrincipalSubmatrix {N M n : ℕ} {𝕜 : Type*}
    (A : Matrix (Fin N) (Fin N) 𝕜) (hM : M ≤ N) (hn : n ≤ M) :
    (A.leadingPrincipalSubmatrix hM).leadingPrincipalSubmatrix hn =
      A.leadingPrincipalSubmatrix (hn.trans hM) := rfl

/-- Leading spectral regularity passes to every leading principal submatrix. -/
theorem IsLeadingRegular.leadingPrincipalSubmatrix {N M : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hreg : A.IsLeadingRegular) (hM : M ≤ N) :
    (A.leadingPrincipalSubmatrix hM).IsLeadingRegular := by
  have hA := hreg.isHermitian
  refine ⟨hA.leadingPrincipalSubmatrix hM, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · simpa only [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix] using
      hreg.strictMono_eigenvaluesInc hA (hn.trans hM)
  · simpa only [leadingPrincipalSubmatrix_leadingPrincipalSubmatrix] using
      hreg.disjoint_eigenvaluesInc hA (hn.trans hM)

/-- Every `0 × 0` matrix over `[RCLike 𝕜]` is leading regular. -/
@[simp]
theorem isLeadingRegular_zero {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 0) (Fin 0) 𝕜) :
    A.IsLeadingRegular :=
  ⟨IsHermitian.ext fun i _ ↦ Fin.elim0 i, fun n hn ↦ by
      have hn0 : n = 0 := Nat.le_zero.mp hn
      subst hn0
      exact fun i _ _ ↦ Fin.elim0 i,
    fun n hn ↦ by omega⟩

/-- A `1 × 1` matrix over `[RCLike 𝕜]` is leading regular if and only if it is Hermitian. -/
@[simp]
theorem isLeadingRegular_one_iff {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 1) (Fin 1) 𝕜) :
    A.IsLeadingRegular ↔ A.IsHermitian := by
  refine ⟨fun h ↦ h.isHermitian, fun hA ↦ ⟨hA, fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
  · intro i j hij
    have hn_cases : n = 0 ∨ n = 1 := by omega
    rcases hn_cases with rfl | rfl
    · exact Fin.elim0 i
    · have hi : i.val < 1 := by simpa using i.isLt
      have hj : j.val < 1 := by simpa using j.isLt
      have : i = j := Fin.ext (by omega)
      subst this
      exact absurd hij (lt_irrefl _)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [Set.disjoint_left]
    rintro x ⟨i, -⟩
    exact Fin.elim0 i

/-- **Interlacing characterization of leading regularity**: for a Hermitian matrix `A`, disjointness
of consecutive leading principal spectra already forces every leading principal submatrix to have
simple eigenvalues. -/
theorem isLeadingRegular_iff_disjoint {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      ∀ (n : ℕ) (hn : n + 1 ≤ N),
        Disjoint (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
          (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) := by
  refine ⟨fun hreg n hn ↦ hreg.disjoint_eigenvaluesInc hA hn,
    fun hdisj ↦ ⟨hA, fun n hn ↦ ?_, hdisj⟩⟩
  cases n with
  | zero => exact fun i _ _ ↦ Fin.elim0 i
  | succ k =>
    exact (hA.stepInterlaces_leadingPrincipalSubmatrix hn).strictMono_right_of_disjoint
      (hdisj k hn)

/-- Positive-index variant of `Matrix.isLeadingRegular_iff_disjoint`, quantifying only over
`1 ≤ n` and `n + 1 ≤ N`. -/
theorem isLeadingRegular_iff_disjoint_pos {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ (hn : n + 1 ≤ N),
        Disjoint (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
          (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc) := by
  rw [isLeadingRegular_iff_disjoint hA]
  refine ⟨fun h n _ hn ↦ h n hn, fun h n hn ↦ ?_⟩
  cases n with
  | zero =>
    rw [Set.disjoint_left]
    rintro _ ⟨i, -⟩
    exact Fin.elim0 i
  | succ k => exact h (k + 1) (Nat.succ_pos k) hn

end IsLeadingRegular

section CharpolyEquiv

private lemma isCoprime_iff_disjoint_isRoot_of_splits {K : Type*} [Field K] {f g : K[X]}
    (hf0 : f ≠ 0) (hf : f.Splits) :
    IsCoprime f g ↔ ∀ x : K, ¬ (f.IsRoot x ∧ g.IsRoot x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩ x ⟨hx1, hx2⟩
    have hev := congrArg (eval x) hab
    simp only [eval_add, eval_mul, hx1.eq_zero, hx2.eq_zero, mul_zero, add_zero, eval_one] at hev
    exact zero_ne_one hev
  · intro hno
    classical
    by_contra hnc
    let d : K[X] := EuclideanDomain.gcd f g
    have hd_nunit : ¬ IsUnit d := by
      intro hunit
      obtain ⟨u, hu⟩ := hunit
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
      refine hnc ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA f g,
        (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB f g, ?_⟩
      calc (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA f g * f +
            (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB f g * g
          = (u⁻¹ : K[X]ˣ) * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by
            ring
        _ = (u⁻¹ : K[X]ˣ) * d := by rw [← hbez]
        _ = 1 := by rw [← hu]; simp
    have hd_ne : d ≠ 0 := fun hd0 ↦ hf0 (zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_left f g))
    have hd_pos : 0 < d.degree := Polynomial.degree_pos_of_ne_zero_of_nonunit hd_ne hd_nunit
    have hd_split : d.Splits := Splits.of_dvd hf hf0 (EuclideanDomain.gcd_dvd_left f g)
    obtain ⟨x, hx⟩ := Splits.exists_eval_eq_zero hd_split hd_pos.ne'
    have hx_root : d.IsRoot x := hx
    exact hno x ⟨hx_root.dvd (EuclideanDomain.gcd_dvd_left f g),
      hx_root.dvd (EuclideanDomain.gcd_dvd_right f g)⟩

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A Hermitian matrix has separable characteristic polynomial if and only if its ascending
eigenvalues are strictly increasing. -/
theorem IsHermitian.separable_charpoly_iff_strictMono_eigenvaluesInc {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) :
    A.charpoly.Separable ↔ StrictMono hA.eigenvaluesInc := by
  rw [← nodup_roots_iff_of_splits A.charpoly_monic.ne_zero hA.splits_charpoly,
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.nodup_map_iff_inj_on (Finset.univ.nodup)]
  simp only [Finset.mem_val, Finset.mem_univ, true_implies]
  rw [hA.strictMono_eigenvaluesInc_iff_injective]
  refine ⟨fun hinj i j hij ↦ ?_, fun hinj i j hij ↦ ?_⟩
  · have hrev : i.rev = j.rev := hinj i.rev j.rev (by
      simp only [Function.comp_apply]
      exact congrArg RCLike.ofReal (by simpa only [IsHermitian.eigenvaluesInc_def] using hij))
    exact Fin.rev_injective hrev
  · have hrev : i.rev = j.rev := hinj (by
      simp only [Function.comp_apply] at hij
      simpa only [IsHermitian.eigenvaluesInc_def, Fin.rev_rev] using RCLike.ofReal_injective hij)
    exact Fin.rev_injective hrev

/-- A Hermitian matrix has nonzero characteristic-polynomial discriminant if and only if its
ascending eigenvalues are strictly increasing. -/
theorem IsHermitian.discr_charpoly_ne_zero_iff_strictMono_eigenvaluesInc {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) :
    A.charpoly.discr ≠ 0 ↔ StrictMono hA.eigenvaluesInc := by
  rw [A.charpoly_monic.discr_ne_zero_iff, hA.separable_charpoly_iff_strictMono_eigenvaluesInc]

/-- Two Hermitian matrices have coprime characteristic polynomials if and only if their spectra are
disjoint. -/
theorem IsHermitian.isCoprime_charpoly_iff_disjoint_eigenvaluesInc
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsCoprime A.charpoly B.charpoly ↔
      Disjoint (Set.range hA.eigenvaluesInc) (Set.range hB.eigenvaluesInc) := by
  rw [isCoprime_iff_disjoint_isRoot_of_splits A.charpoly_monic.ne_zero hA.splits_charpoly,
    Set.disjoint_range_iff]
  have hrootA : ∀ x : 𝕜, A.charpoly.IsRoot x ↔
      ∃ i : Fin (Fintype.card m), (hA.eigenvaluesInc i : 𝕜) = x := by
    intro x
    rw [← mem_roots A.charpoly_monic.ne_zero, hA.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i.rev, by simpa [IsHermitian.eigenvaluesInc_def] using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.rev, Finset.mem_val.mpr (Finset.mem_univ _),
        by simpa [IsHermitian.eigenvaluesInc_def] using hi⟩⟩
  have hrootB : ∀ x : 𝕜, B.charpoly.IsRoot x ↔
      ∃ j : Fin (Fintype.card n), (hB.eigenvaluesInc j : 𝕜) = x := by
    intro x
    rw [← mem_roots B.charpoly_monic.ne_zero, hB.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨j.rev, by simpa [IsHermitian.eigenvaluesInc_def] using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨j.rev, Finset.mem_val.mpr (Finset.mem_univ _),
        by simpa [IsHermitian.eigenvaluesInc_def] using hj⟩⟩
  constructor
  · intro hno i j hij
    exact hno (hA.eigenvaluesInc i : 𝕜)
      ⟨(hrootA _).mpr ⟨i, rfl⟩, (hrootB _).mpr ⟨j, congrArg RCLike.ofReal hij.symm⟩⟩
  · rintro hne x ⟨hxA, hxB⟩
    obtain ⟨i, rfl⟩ := (hrootA x).mp hxA
    obtain ⟨j, hj⟩ := (hrootB _).mp hxB
    exact hne i j (RCLike.ofReal_injective hj.symm)

private lemma resultant_charpoly_ne_zero_iff_isCoprime
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} :
    A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) ≠ 0 ↔
      IsCoprime A.charpoly B.charpoly := by
  rw [← A.charpoly_natDegree_eq_dim, ← B.charpoly_natDegree_eq_dim, ← isUnit_iff_ne_zero,
    isUnit_resultant_iff_isCoprime A.charpoly_monic]

/-- The Sylvester resultant of the characteristic polynomials of two Hermitian matrices (with
degree bounds equal to the matrix sizes) is nonzero if and only if their spectra are disjoint. -/
theorem IsHermitian.resultant_charpoly_ne_zero_iff_disjoint_eigenvaluesInc
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.charpoly.resultant B.charpoly (Fintype.card m) (Fintype.card n) ≠ 0 ↔
      Disjoint (Set.range hA.eigenvaluesInc) (Set.range hB.eigenvaluesInc) :=
  resultant_charpoly_ne_zero_iff_isCoprime.trans
    (hA.isCoprime_charpoly_iff_disjoint_eigenvaluesInc hB)

/-- Leading spectral regularity of a Hermitian matrix `A` is equivalent to separability of all
leading characteristic polynomials together with coprimality of consecutive ones. -/
theorem isLeadingRegular_iff_separable_and_isCoprime_charpoly {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      (∀ (n : ℕ) (hn : n ≤ N), (A.leadingPrincipalSubmatrix hn).charpoly.Separable) ∧
      (∀ (n : ℕ) (hn : n + 1 ≤ N),
        IsCoprime (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly
          (A.leadingPrincipalSubmatrix hn).charpoly) := by
  refine ⟨fun hreg ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩, fun ⟨_, hcop⟩ ↦ ?_⟩
  · exact (hA.leadingPrincipalSubmatrix hn).separable_charpoly_iff_strictMono_eigenvaluesInc.mpr
      (hreg.strictMono_eigenvaluesInc hA hn)
  · exact ((hA.leadingPrincipalSubmatrix
        (Nat.le_of_succ_le hn)).isCoprime_charpoly_iff_disjoint_eigenvaluesInc
      (hA.leadingPrincipalSubmatrix hn)).mpr (hreg.disjoint_eigenvaluesInc hA hn)
  · refine (isLeadingRegular_iff_disjoint hA).mpr fun n hn ↦ ?_
    exact ((hA.leadingPrincipalSubmatrix
        (Nat.le_of_succ_le hn)).isCoprime_charpoly_iff_disjoint_eigenvaluesInc
      (hA.leadingPrincipalSubmatrix hn)).mp (hcop n hn)

/-- Leading spectral regularity of a Hermitian matrix `A` is equivalent to pairwise coprimality of
consecutive leading characteristic polynomials. -/
theorem isLeadingRegular_iff_isCoprime_charpoly {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      ∀ (n : ℕ) (hn : n + 1 ≤ N),
        IsCoprime (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly
          (A.leadingPrincipalSubmatrix hn).charpoly := by
  rw [isLeadingRegular_iff_disjoint hA]
  refine forall₂_congr fun n hn ↦ ?_
  exact ((hA.leadingPrincipalSubmatrix
      (Nat.le_of_succ_le hn)).isCoprime_charpoly_iff_disjoint_eigenvaluesInc
    (hA.leadingPrincipalSubmatrix hn)).symm

/-- Leading spectral regularity of a Hermitian matrix `A` is equivalent to nonvanishing of all
leading characteristic-polynomial discriminants and consecutive Sylvester resultants. -/
theorem isLeadingRegular_iff_discr_and_resultant_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      (∀ (n : ℕ) (hn : n ≤ N), (A.leadingPrincipalSubmatrix hn).charpoly.discr ≠ 0) ∧
      (∀ (n : ℕ) (hn : n + 1 ≤ N),
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly.resultant
          (A.leadingPrincipalSubmatrix hn).charpoly n (n + 1) ≠ 0) := by
  rw [isLeadingRegular_iff_separable_and_isCoprime_charpoly hA]
  refine and_congr (forall₂_congr fun n hn ↦ ?_) (forall₂_congr fun n hn ↦ ?_)
  · exact (A.leadingPrincipalSubmatrix hn).charpoly_monic.discr_ne_zero_iff.symm
  · simpa only [Fintype.card_fin] using
      (resultant_charpoly_ne_zero_iff_isCoprime (A := A.leadingPrincipalSubmatrix _)
        (B := A.leadingPrincipalSubmatrix hn)).symm

/-- Leading spectral regularity of a Hermitian matrix `A` is equivalent to nonvanishing of all
consecutive Sylvester resultants `Res_{n, n+1}(χ_{A^{(n)}}, χ_{A^{(n+1)}})`. -/
theorem isLeadingRegular_iff_resultant_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      ∀ (n : ℕ) (hn : n + 1 ≤ N),
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly.resultant
          (A.leadingPrincipalSubmatrix hn).charpoly n (n + 1) ≠ 0 := by
  rw [isLeadingRegular_iff_isCoprime_charpoly hA]
  refine forall₂_congr fun n hn ↦ ?_
  simpa only [Fintype.card_fin] using
    (resultant_charpoly_ne_zero_iff_isCoprime (A := A.leadingPrincipalSubmatrix _)
      (B := A.leadingPrincipalSubmatrix hn)).symm

end CharpolyEquiv

section ResultantProd

/-- Product of the consecutive leading characteristic-polynomial Sylvester resultants of a real
`N × N` matrix `A`. For symmetric matrices, nonvanishing of `leadingResultantProd N A` is
equivalent to `A.IsLeadingRegular`. -/
noncomputable def leadingResultantProd (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∏ k : Fin N,
    (A.leadingPrincipalSubmatrix (Nat.le_of_lt k.isLt)).charpoly.resultant
      (A.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.isLt)).charpoly k.val (k.val + 1)

theorem leadingResultantProd_def (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) :
    leadingResultantProd N A =
      ∏ k : Fin N,
        (A.leadingPrincipalSubmatrix (Nat.le_of_lt k.isLt)).charpoly.resultant
          (A.leadingPrincipalSubmatrix (Nat.succ_le_of_lt k.isLt)).charpoly k.val (k.val + 1) := rfl

/-- A real symmetric (`IsHermitian`) matrix `A` is leading regular if and only if
`leadingResultantProd N A ≠ 0`. -/
theorem isLeadingRegular_iff_leadingResultantProd_ne_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔ leadingResultantProd N A ≠ 0 := by
  rw [isLeadingRegular_iff_resultant_ne_zero hA, leadingResultantProd_def,
    Finset.prod_ne_zero_iff]
  refine ⟨fun h k _ ↦ h k.val k.isLt, fun h n hn ↦ h ⟨n, hn⟩ (Finset.mem_univ _)⟩

end ResultantProd

/-! ### 4. Jacobi and Tridiagonal Regularity Witness -/

section JacobiWitness

/-- Every leading principal submatrix of `symTridiag N a b` is again a `symTridiag` matrix. -/
theorem leadingPrincipalSubmatrix_symTridiag {N n : ℕ} (hn : n ≤ N)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).leadingPrincipalSubmatrix hn =
      symTridiag n (fun i ↦ a (Fin.castLE hn i)) (fun i ↦ b ⟨i.val, by omega⟩) := by
  ext i j
  simp only [leadingPrincipalSubmatrix_apply, symTridiag_def, Matrix.of_apply, Fin.val_castLE]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : Fin.castLE hn i ≠ Fin.castLE hn j := fun h ↦ hij (Fin.castLE_injective hn h)
    simp only [hij, hij', ↓reduceIte]

private lemma charmatrix_leadingPrincipalSubmatrix_symTridiag {N n : ℕ} (hn : n ≤ N)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    ((symTridiag N a b).leadingPrincipalSubmatrix hn).charmatrix =
      tridiagonalMatrix
        (fun j ↦ -C (if hj : j < N - 1 then b ⟨j, hj⟩ else 0))
        (fun j ↦ X - C (if hj : j < N then a ⟨j, hj⟩ else 0))
        (fun j ↦ -C (if hj : j < N - 1 then b ⟨j, hj⟩ else 0)) n := by
  rw [leadingPrincipalSubmatrix_symTridiag hn]
  ext i j
  rw [tridiagonalMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hiN : i.val < N := lt_of_lt_of_le i.isLt hn
    simp only [charmatrix_apply_eq, symTridiag_apply_self, ↓reduceIte]
    rw [dite_eq_left hiN]
    rfl
  · have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rw [charmatrix_apply_ne _ _ _ hij, symTridiag_def, Matrix.of_apply]
    simp only [hij, ↓reduceIte, hne_val]
    by_cases h1 : i.val + 1 = j.val
    · have hiN1 : i.val < N - 1 := by have := j.isLt; omega
      simp [h1, hiN1]
    · by_cases h2 : j.val + 1 = i.val
      · have hjN1 : j.val < N - 1 := by have := i.isLt; omega
        have h1' : ¬ (i.val + 1 = j.val) := by omega
        simp [h1', h2, hjN1]
      · have h2' : ¬ (i.val = j.val + 1) := by omega
        simp [h1, h2, h2']

/-- Three-term characteristic-polynomial recurrence for the leading principal submatrices of
`symTridiag N a b`. -/
theorem charpoly_symTridiag_add_two {N k : ℕ} (hk : k + 2 ≤ N)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    ((symTridiag N a b).leadingPrincipalSubmatrix hk).charpoly =
      (X - C (a ⟨k + 1, by omega⟩)) *
          ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly -
        C (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) *
          ((symTridiag N a b).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly := by
  let a' : ℕ → ℝ := fun j ↦ if hj : j < N then a ⟨j, hj⟩ else 0
  let b' : ℕ → ℝ := fun j ↦ if hj : j < N - 1 then b ⟨j, hj⟩ else 0
  have hp : ∀ (m : ℕ) (hm : m ≤ N),
      ((symTridiag N a b).leadingPrincipalSubmatrix hm).charpoly =
        (tridiagonalMatrix (fun j ↦ -C (b' j)) (fun j ↦ X - C (a' j)) (fun j ↦ -C (b' j))
          m).det := fun m hm ↦ by
    rw [Matrix.charpoly, charmatrix_leadingPrincipalSubmatrix_symTridiag hm]
  rw [hp (k + 2) hk, hp (k + 1) (Nat.le_of_succ_le hk), hp k (by omega),
    det_tridiagonalMatrix_add_two]
  have ha' : a' (k + 1) = a ⟨k + 1, by omega⟩ := dite_eq_left (by omega)
  have hb' : b' k = b ⟨k, by omega⟩ := dite_eq_left (by omega)
  rw [ha', hb', neg_mul_neg, ← C_mul]

/-- **Jacobi regularity theorem**: every real symmetric tridiagonal matrix `Matrix.symTridiag N a b`
with all off-diagonal entries nonzero (`∀ i, b i ≠ 0`) is leading regular. -/
theorem isLeadingRegular_symTridiag_of_ne_zero {N : ℕ} (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ)
    (hb : ∀ i : Fin (N - 1), b i ≠ 0) :
    (symTridiag N a b).IsLeadingRegular := by
  rw [isLeadingRegular_iff_isCoprime_charpoly (isHermitian_symTridiag N a b)]
  intro n hn
  induction n with
  | zero =>
    have h0 : ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1 :=
      charpoly_isEmpty
    rw [h0]
    exact isCoprime_one_left
  | succ k ih =>
    obtain ⟨u, v, huv⟩ := ih (Nat.le_of_succ_le hn)
    have hrec := charpoly_symTridiag_add_two hn a b
    have hbk_ne : b ⟨k, by omega⟩ ≠ 0 := hb ⟨k, by omega⟩
    let c : ℝ := (b ⟨k, by omega⟩ * b ⟨k, by omega⟩)⁻¹
    have hc : c * (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hbk_ne hbk_ne)
    refine ⟨v + C c * u * (X - C (a ⟨k + 1, by omega⟩)), -(C c * u), ?_⟩
    rw [hrec]
    calc (v + C c * u * (X - C (a ⟨k + 1, by omega⟩))) *
          ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly +
        -(C c * u) *
          ((X - C (a ⟨k + 1, by omega⟩)) *
              ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly -
            C (b ⟨k, by omega⟩ * b ⟨k, by omega⟩) *
              ((symTridiag N a b).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly)
        = (C c * C (b ⟨k, by omega⟩ * b ⟨k, by omega⟩)) *
            (u * ((symTridiag N a b).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly) +
          v * ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly := by
          ring
      _ = u * ((symTridiag N a b).leadingPrincipalSubmatrix (by omega : k ≤ N)).charpoly +
          v * ((symTridiag N a b).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly := by
          rw [← C_mul, hc, C_1, one_mul]
      _ = 1 := huv

/-- **Canonical regular witness**: the unit-off-diagonal tridiagonal matrix
`Matrix.symTridiag N 0 (fun _ ↦ 1)` is leading regular for every `N : ℕ`. -/
theorem isLeadingRegular_symTridiag_zero_one (N : ℕ) :
    (symTridiag N 0 (fun _ ↦ 1)).IsLeadingRegular :=
  isLeadingRegular_symTridiag_of_ne_zero 0 (fun _ ↦ 1) (fun _ ↦ one_ne_zero)

end JacobiWitness

/-! ### 5. Banded Symmetric Matrix Submodules -/

section BandedSubmodule

/-- The real linear subspace `Matrix.bandedSymmSubmodule N d` of `(d, d)`-banded
(`(2d + 1)`-diagonal) real `N × N` symmetric matrices inside
`selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`. -/
def bandedSymmSubmodule (N d : ℕ) :
    Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) where
  carrier := {A | (A : Matrix (Fin N) (Fin N) ℝ).IsBanded d d}
  add_mem' ha hb := by simpa only [Set.mem_ofPred_eq, Submodule.coe_add] using ha.add hb
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero] using IsBanded.zero (R := ℝ) N d d
  smul_mem' c A ha := by simpa only [Set.mem_ofPred_eq, SetLike.val_smul] using ha.smul c

theorem bandedSymmSubmodule_def (N d : ℕ) :
    (bandedSymmSubmodule N d : Set (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ))) =
      {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
        (A : Matrix (Fin N) (Fin N) ℝ).IsBanded d d} := rfl

@[simp, grind =]
theorem mem_bandedSymmSubmodule_iff {N d : ℕ}
    {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ bandedSymmSubmodule N d ↔ (A : Matrix (Fin N) (Fin N) ℝ).IsBanded d d := Iff.rfl

/-- Membership in `Matrix.bandedSymmSubmodule N d` expressed via `Nat.dist i.1 j.1 > d`. -/
theorem mem_bandedSymmSubmodule_iff_natDist {N d : ℕ}
    {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)} :
    A ∈ bandedSymmSubmodule N d ↔
      ∀ i j : Fin N, d < Nat.dist i.val j.val → (A : Matrix (Fin N) (Fin N) ℝ) i j = 0 :=
  isBanded_self_iff_natDist (A : Matrix (Fin N) (Fin N) ℝ) d

/-- `Matrix.bandedSymmSubmodule N` is monotone in the half-bandwidth `d`. -/
theorem bandedSymmSubmodule_mono {N d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    bandedSymmSubmodule N d₁ ≤ bandedSymmSubmodule N d₂ :=
  fun _ hA ↦ hA.mono hd hd

/-- When `N - 1 ≤ d`, every `N × N` real symmetric matrix is `(d, d)`-banded. -/
theorem bandedSymmSubmodule_eq_top_of_sub_le {N d : ℕ} (hd : N - 1 ≤ d) :
    bandedSymmSubmodule N d = ⊤ := by
  ext A
  simp only [mem_bandedSymmSubmodule_iff_natDist, Submodule.mem_top, iff_true]
  intro i j hdist
  have hle : Nat.dist i.val j.val ≤ N - 1 := by
    simp only [Nat.dist_eq_max_sub_min]
    omega
  omega

/-- Every symmetric tridiagonal matrix `symTridiag N a b` is `(d, d)`-banded for `1 ≤ d`. -/
theorem symTridiag_isBanded {N d : ℕ} (hd : 1 ≤ d) (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (symTridiag N a b).IsBanded d d := by
  rw [isBanded_self_iff_natDist]
  intro i j hdist
  apply symTridiag_eq_zero_of_dist_gt_one a b <;>
    · simp only [Nat.dist_eq_max_sub_min] at hdist
      omega

/-- Every symmetric tridiagonal matrix `symTridiag N a b` defines an element of
`Matrix.bandedSymmSubmodule N d` whenever `1 ≤ d`. -/
theorem symTridiag_mem_bandedSymmSubmodule {N d : ℕ} (hd : 1 ≤ d)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    (⟨symTridiag N a b, Matrix.isHermitian_iff_isSelfAdjoint.mp
      (isHermitian_symTridiag N a b)⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) ∈ bandedSymmSubmodule N d :=
  symTridiag_isBanded hd a b

/-- Whenever `1 ≤ d ∨ N ≤ 1`, the banded symmetric subspace `Matrix.bandedSymmSubmodule N d`
contains at least one leading regular matrix. -/
theorem exists_isLeadingRegular_mem_bandedSymmSubmodule {N d : ℕ} (h : 1 ≤ d ∨ N ≤ 1) :
    ∃ A ∈ bandedSymmSubmodule N d, (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular := by
  rcases h with hd | hN
  · refine ⟨⟨symTridiag N 0 (fun _ ↦ 1),
        Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_symTridiag N 0 (fun _ ↦ 1))⟩,
      symTridiag_mem_bandedSymmSubmodule hd 0 (fun _ ↦ 1),
      isLeadingRegular_symTridiag_zero_one N⟩
  · refine ⟨0, (bandedSymmSubmodule N d).zero_mem, ?_⟩
    have hN_cases : N = 0 ∨ N = 1 := by omega
    rcases hN_cases with rfl | rfl
    · exact isLeadingRegular_zero _
    · exact (isLeadingRegular_one_iff _).mpr isHermitian_zero

end BandedSubmodule

/-! ### 6. Real-Analyticity of `leadingResultantProd` and Deift's Theorem -/

section Analyticity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma analyticOnNhd_coeff_const {s : Set E} (p : ℝ[X]) (k : ℕ) :
    AnalyticOnNhd ℝ (fun _ : E ↦ p.coeff k) s :=
  analyticOnNhd_const

private lemma analyticOnNhd_coeff_add {Q₁ Q₂ : E → ℝ[X]} {s : Set E} {k : ℕ}
    (h₁ : AnalyticOnNhd ℝ (fun x ↦ (Q₁ x).coeff k) s)
    (h₂ : AnalyticOnNhd ℝ (fun x ↦ (Q₂ x).coeff k) s) :
    AnalyticOnNhd ℝ (fun x ↦ (Q₁ x + Q₂ x).coeff k) s := by
  simp_rw [Polynomial.coeff_add]
  exact h₁.fun_add h₂

private lemma analyticOnNhd_coeff_mul {Q₁ Q₂ : E → ℝ[X]} {s : Set E}
    (h₁ : ∀ k, AnalyticOnNhd ℝ (fun x ↦ (Q₁ x).coeff k) s)
    (h₂ : ∀ k, AnalyticOnNhd ℝ (fun x ↦ (Q₂ x).coeff k) s) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ (Q₁ x * Q₂ x).coeff k) s := by
  simp_rw [Polynomial.coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun ab _ ↦ (h₁ ab.1).mul (h₂ ab.2)

private lemma analyticOnNhd_coeff_finset_sum {α : Type*} (t : Finset α)
    {Q : α → E → ℝ[X]} {s : Set E}
    (hQ : ∀ a ∈ t, ∀ k, AnalyticOnNhd ℝ (fun x ↦ (Q a x).coeff k) s) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ (∑ a ∈ t, Q a x).coeff k) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Polynomial.coeff_zero] using analyticOnNhd_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact analyticOnNhd_coeff_add (hQ a (Finset.mem_insert_self a t) k)
      (ih fun b hb ↦ hQ b (Finset.mem_insert_of_mem hb))

private lemma analyticOnNhd_coeff_finset_prod {α : Type*} (t : Finset α)
    {Q : α → E → ℝ[X]} {s : Set E}
    (hQ : ∀ a ∈ t, ∀ k, AnalyticOnNhd ℝ (fun x ↦ (Q a x).coeff k) s) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ (∏ a ∈ t, Q a x).coeff k) s := by
  classical
  induction t using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using analyticOnNhd_coeff_const (1 : ℝ[X]) k
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact analyticOnNhd_coeff_mul (hQ a (Finset.mem_insert_self a t))
      (fun m ↦ ih (fun b hb ↦ hQ b (Finset.mem_insert_of_mem hb)) m) k

private lemma analyticOnNhd_coeff_charmatrix {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℝ} {s : Set E}
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun x ↦ M x i j) s) (i j : Fin m) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ ((M x).charmatrix i j).coeff k) s := by
  by_cases hij : i = j
  · subst hij
    have hX : AnalyticOnNhd ℝ (fun _ : E ↦ (X : ℝ[X]).coeff k) s := analyticOnNhd_const
    have hC : AnalyticOnNhd ℝ (fun x : E ↦ (C (M x i i)).coeff k) s := by
      simp_rw [Polynomial.coeff_C]
      split_ifs
      · exact hM i i
      · exact analyticOnNhd_const
    simpa only [Matrix.charmatrix_apply_eq, Polynomial.coeff_sub] using hX.fun_sub hC
  · simp_rw [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.coeff_neg, Polynomial.coeff_C]
    split_ifs
    · exact (hM i j).fun_neg
    · exact analyticOnNhd_const

private lemma analyticOnNhd_coeff_charpoly {m : ℕ} {M : E → Matrix (Fin m) (Fin m) ℝ} {s : Set E}
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun x ↦ M x i j) s) (k : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ (M x).charpoly.coeff k) s := by
  simp_rw [Matrix.charpoly, Matrix.det_apply]
  refine analyticOnNhd_coeff_finset_sum Finset.univ (fun σ _ r ↦ ?_) k
  have hprod : ∀ r, AnalyticOnNhd ℝ (fun x ↦ (∏ i : Fin m, (M x).charmatrix (σ i) i).coeff r) s :=
    analyticOnNhd_coeff_finset_prod Finset.univ fun i _ m' ↦
      analyticOnNhd_coeff_charmatrix hM (σ i) i m'
  simp_rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  exact analyticOnNhd_const.mul (hprod r)

private lemma analyticOnNhd_resultant {P₁ P₂ : E → ℝ[X]} {s : Set E}
    (h₁ : ∀ k, AnalyticOnNhd ℝ (fun x ↦ (P₁ x).coeff k) s)
    (h₂ : ∀ k, AnalyticOnNhd ℝ (fun x ↦ (P₂ x).coeff k) s) (m₁ m₂ : ℕ) :
    AnalyticOnNhd ℝ (fun x ↦ (P₁ x).resultant (P₂ x) m₁ m₂) s := by
  simp_rw [Polynomial.resultant, Matrix.det_apply]
  refine Finset.analyticOnNhd_fun_sum _ fun σ _ ↦ ?_
  have hentry : ∀ i j : Fin (m₁ + m₂),
      AnalyticOnNhd ℝ (fun x ↦ (P₁ x).sylvester (P₂ x) m₁ m₂ i j) s := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact h₂ _
      · exact analyticOnNhd_const
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact h₁ _
      · exact analyticOnNhd_const
  have hprod : AnalyticOnNhd ℝ
      (fun x ↦ ∏ i : Fin (m₁ + m₂), (P₁ x).sylvester (P₂ x) m₁ m₂ (σ i) i) s :=
    Finset.analyticOnNhd_fun_prod _ fun i _ ↦ hentry (σ i) i
  simp_rw [Units.smul_def, zsmul_eq_mul]
  exact analyticOnNhd_const.mul hprod

/-- If a matrix-valued map `M : E → Matrix (Fin N) (Fin N) ℝ` has entrywise real-analytic
coordinates on `s`, then `fun x ↦ leadingResultantProd N (M x)` is real-analytic on `s`. -/
theorem analyticOnNhd_leadingResultantProd {N : ℕ} {M : E → Matrix (Fin N) (Fin N) ℝ} {s : Set E}
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun x ↦ M x i j) s) :
    AnalyticOnNhd ℝ (fun x ↦ leadingResultantProd N (M x)) s := by
  simp_rw [leadingResultantProd_def]
  refine Finset.analyticOnNhd_fun_prod _ fun k _ ↦ ?_
  refine analyticOnNhd_resultant (analyticOnNhd_coeff_charpoly ?_)
    (analyticOnNhd_coeff_charpoly ?_) k.val (k.val + 1)
  · exact fun i j ↦ hM (Fin.castLE (Nat.le_of_lt k.isLt) i) (Fin.castLE (Nat.le_of_lt k.isLt) j)
  · exact fun i j ↦
      hM (Fin.castLE (Nat.succ_le_of_lt k.isLt) i) (Fin.castLE (Nat.succ_le_of_lt k.isLt) j)

/-- For any continuous linear map `L : E →L[ℝ] Matrix (Fin N) (Fin N) ℝ`, the resultant product
`fun x ↦ leadingResultantProd N (L x)` is real-analytic everywhere on `E`. -/
theorem analyticOnNhd_leadingResultantProd_comp (N : ℕ)
    (L : E →L[ℝ] Matrix (Fin N) (Fin N) ℝ) :
    AnalyticOnNhd ℝ (fun x ↦ leadingResultantProd N (L x)) Set.univ := by
  refine analyticOnNhd_leadingResultantProd fun i j ↦ ?_
  let proj : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact (proj.comp L).analyticOnNhd Set.univ

end Analyticity

section Deift

private lemma isOpen_isLeadingRegular_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (L : E →L[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : ∀ x, (L x).IsHermitian) :
    IsOpen {x : E | (L x).IsLeadingRegular} := by
  have heq : {x : E | (L x).IsLeadingRegular} = {x : E | leadingResultantProd N (L x) ≠ 0} := by
    ext x
    exact isLeadingRegular_iff_leadingResultantProd_ne_zero (hL x)
  rw [heq]
  have hcont : Continuous (fun x : E ↦ leadingResultantProd N (L x)) :=
    continuousOn_univ.mp (analyticOnNhd_leadingResultantProd_comp N L).continuousOn
  exact isOpen_ne.preimage hcont

private lemma dense_isLeadingRegular_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (L : E →L[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : ∀ x, (L x).IsHermitian)
    (hne : ∃ x₀ : E, (L x₀).IsLeadingRegular) :
    Dense {x : E | (L x).IsLeadingRegular} := by
  obtain ⟨x₀, hx₀⟩ := hne
  have heq : {x : E | (L x).IsLeadingRegular}ᶜ =
      {x ∈ (Set.univ : Set E) | leadingResultantProd N (L x) = 0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [isLeadingRegular_iff_leadingResultantProd_ne_zero (hL x), not_not]
  rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, heq,
    (analyticOnNhd_leadingResultantProd_comp N L).interior_setOf_eq_zero_eq_empty
      isPreconnected_univ ⟨x₀, Set.mem_univ _,
        (isLeadingRegular_iff_leadingResultantProd_ne_zero (hL x₀)).mp hx₀⟩,
    compl_empty]

private lemma addHaar_not_isLeadingRegular_of_clm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {N : ℕ}
    (L : E →L[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : ∀ x, (L x).IsHermitian)
    (hne : ∃ x₀ : E, (L x₀).IsLeadingRegular) :
    μ {x : E | ¬ (L x).IsLeadingRegular} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have heq : {x : E | ¬ (L x).IsLeadingRegular} =
      {x ∈ (Set.univ : Set E) | leadingResultantProd N (L x) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [isLeadingRegular_iff_leadingResultantProd_ne_zero (hL x), not_not]
  rw [heq]
  exact (analyticOnNhd_leadingResultantProd_comp N L).measure_setOf_eq_zero
    isPreconnected_univ ⟨x₀, Set.mem_univ _,
      (isLeadingRegular_iff_leadingResultantProd_ne_zero (hL x₀)).mp hx₀⟩

private noncomputable def symmSubspaceToMatrixCLM (N : ℕ)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ))) :
    W →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := fun w ↦ ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_subtypeVal.comp continuous_subtypeVal }

private noncomputable def symmToMatrixCLM (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := Subtype.val
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_subtypeVal }

private lemma symm_has_regular_witness (N : ℕ) :
    ∃ A₀ : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ),
      (A₀ : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular :=
  ⟨⟨symTridiag N 0 (fun _ ↦ 1),
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_symTridiag N 0 (fun _ ↦ 1))⟩,
    isLeadingRegular_symTridiag_zero_one N⟩

/-- **Deift's theorem (openness on any symmetric subspace)**: for every real linear subspace
`W ⊆ selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`, the set of leading regular matrices in
`W` is open in `W`. -/
theorem isOpen_isLeadingRegular_submodule {N : ℕ}
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ))) :
    IsOpen {w : W | ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  isOpen_isLeadingRegular_of_clm (symmSubspaceToMatrixCLM N W)
    fun w ↦ selfAdjoint.isHermitian_coe w.val

/-- **Deift's theorem (density on any regular-inhabited symmetric subspace)**: if a real linear
subspace `W ⊆ selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)` contains at least one leading
regular matrix, then the leading regular matrices are dense in `W`. -/
theorem dense_isLeadingRegular_submodule {N : ℕ}
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
    (hne : ∃ A₀ ∈ W, (A₀ : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular) :
    Dense {w : W | ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  dense_isLeadingRegular_of_clm (symmSubspaceToMatrixCLM N W)
    (fun w ↦ selfAdjoint.isHermitian_coe w.val)
    (let ⟨A₀, hA₀W, hA₀reg⟩ := hne; ⟨⟨A₀, hA₀W⟩, hA₀reg⟩)

/-- **Deift's theorem (additive Haar nullity on any regular-inhabited symmetric subspace)**: if a
real linear subspace `W ⊆ selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)` contains at least one
leading regular matrix, then the set of non-regular matrices in `W` has `μ`-measure zero for every
additive Haar measure `μ` on `W`. -/
theorem addHaar_not_isLeadingRegular_submodule_eq_zero {N : ℕ}
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
    (μ : Measure W) [μ.IsAddHaarMeasure]
    (hne : ∃ A₀ ∈ W, (A₀ : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular) :
    μ {w : W | ¬ ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  addHaar_not_isLeadingRegular_of_clm_eq_zero μ (symmSubspaceToMatrixCLM N W)
    (fun w ↦ selfAdjoint.isHermitian_coe w.val)
    (let ⟨A₀, hA₀W, hA₀reg⟩ := hne; ⟨⟨A₀, hA₀W⟩, hA₀reg⟩)

/-- Almost every matrix in a regular-inhabited symmetric subspace is leading regular with respect
to any additive Haar measure. -/
theorem ae_isLeadingRegular_submodule {N : ℕ}
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
    (μ : Measure W) [μ.IsAddHaarMeasure]
    (hne : ∃ A₀ ∈ W, (A₀ : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular) :
    ∀ᵐ (w : W) ∂μ, ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular :=
  ae_iff.mpr (addHaar_not_isLeadingRegular_submodule_eq_zero W μ hne)

/-- **Deift's theorem (openness in `Sym_N(ℝ)`)**: the set of leading regular real symmetric
matrices is open in `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`. -/
theorem isOpen_isLeadingRegular (N : ℕ) :
    IsOpen {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
      (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  isOpen_isLeadingRegular_of_clm (symmToMatrixCLM N) fun A ↦ selfAdjoint.isHermitian_coe A

/-- **Deift's theorem (density in `Sym_N(ℝ)`)**: the set of leading regular real symmetric
matrices is dense in `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`. -/
theorem dense_isLeadingRegular (N : ℕ) :
    Dense {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
      (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  dense_isLeadingRegular_of_clm (symmToMatrixCLM N) (fun A ↦ selfAdjoint.isHermitian_coe A)
    (symm_has_regular_witness N)

/-- **Deift's theorem (additive Haar nullity in `Sym_N(ℝ)`)**: for every additive Haar measure `ν`
on `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`, the non-regular symmetric matrices have
`ν`-measure zero. -/
theorem addHaar_not_isLeadingRegular_eq_zero {N : ℕ}
    (ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
    [ν.IsAddHaarMeasure] :
    ν {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
      ¬ (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  addHaar_not_isLeadingRegular_of_clm_eq_zero ν (symmToMatrixCLM N)
    (fun A ↦ selfAdjoint.isHermitian_coe A) (symm_has_regular_witness N)

/-- For the Frobenius `volume` on `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)`, the
non-regular symmetric matrices have measure zero. -/
theorem volume_not_isLeadingRegular_eq_zero (N : ℕ) :
    volume {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
      ¬ (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  addHaar_not_isLeadingRegular_eq_zero volume

/-- Almost every real symmetric matrix is leading regular with respect to any additive Haar
measure. -/
theorem ae_isLeadingRegular_of_addHaar {N : ℕ}
    (ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
    [ν.IsAddHaarMeasure] :
    ∀ᵐ (A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) ∂ν,
      (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular :=
  ae_iff.mpr (addHaar_not_isLeadingRegular_eq_zero ν)

/-- **Deift's theorem (openness in banded symmetric matrices)**: the leading regular locus is open
in `Matrix.bandedSymmSubmodule N d` for every `N` and `d`. -/
theorem isOpen_isLeadingRegular_bandedSymmSubmodule (N d : ℕ) :
    IsOpen {A : bandedSymmSubmodule N d |
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  isOpen_isLeadingRegular_submodule (bandedSymmSubmodule N d)

/-- **Deift's theorem (density in banded symmetric matrices)**: whenever `1 ≤ d ∨ N ≤ 1`, the
leading regular locus is dense in `Matrix.bandedSymmSubmodule N d`. -/
theorem dense_isLeadingRegular_bandedSymmSubmodule {N d : ℕ} (h : 1 ≤ d ∨ N ≤ 1) :
    Dense {A : bandedSymmSubmodule N d |
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} :=
  dense_isLeadingRegular_submodule (bandedSymmSubmodule N d)
    (exists_isLeadingRegular_mem_bandedSymmSubmodule h)

/-- **Deift's theorem (additive Haar nullity in banded symmetric matrices)**: whenever
`1 ≤ d ∨ N ≤ 1`, the non-regular locus in `Matrix.bandedSymmSubmodule N d` has `μ`-measure zero for
every additive Haar measure `μ` on `Matrix.bandedSymmSubmodule N d`. -/
theorem addHaar_not_isLeadingRegular_bandedSymmSubmodule_eq_zero {N d : ℕ} (h : 1 ≤ d ∨ N ≤ 1)
    (μ : Measure (bandedSymmSubmodule N d)) [μ.IsAddHaarMeasure] :
    μ {A : bandedSymmSubmodule N d |
      ¬ ((A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  addHaar_not_isLeadingRegular_submodule_eq_zero (bandedSymmSubmodule N d) μ
    (exists_isLeadingRegular_mem_bandedSymmSubmodule h)

/-- Almost every matrix in `Matrix.bandedSymmSubmodule N d` (`1 ≤ d ∨ N ≤ 1`) is leading regular
with respect to any additive Haar measure. -/
theorem ae_isLeadingRegular_bandedSymmSubmodule {N d : ℕ} (h : 1 ≤ d ∨ N ≤ 1)
    (μ : Measure (bandedSymmSubmodule N d)) [μ.IsAddHaarMeasure] :
    ∀ᵐ (A : bandedSymmSubmodule N d) ∂μ,
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular :=
  ae_iff.mpr (addHaar_not_isLeadingRegular_bandedSymmSubmodule_eq_zero h μ)

/-- **Deift's theorem for `TauCeti.symmetricLebesgue`**: the non-regular real symmetric matrices
have `TauCeti.symmetricLebesgue N`-measure zero. -/
theorem symmetricLebesgue_not_isLeadingRegular_eq_zero (N : ℕ) :
    TauCeti.symmetricLebesgue N {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
      ¬ (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  Matrix.addHaar_not_isLeadingRegular_eq_zero (TauCeti.symmetricLebesgue N)

end Deift

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Condition (2) sharpness witness**: `diagonal ![1, 2, 3]` is real symmetric and every leading
principal submatrix `A^{(n)}` (`n ≤ 3`) has strictly increasing (simple) eigenvalues, yet it is
not leading regular because `1 ∈ σ(A^{(1)}) ∩ σ(A^{(2)})`. -/
theorem fin_three_diagonal_simple_spectrum_not_isLeadingRegular_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]
    ∃ hD : D.IsHermitian,
      (∀ (n : ℕ) (hn : n ≤ 3), StrictMono (hD.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
      ¬ D.IsLeadingRegular := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  refine ⟨hD, fun n hn ↦ ?_, fun hreg ↦ ?_⟩
  · let d : Fin n → ℝ := fun i ↦ ![1, 2, 3] (Fin.castLE hn i)
    have hsub : D.leadingPrincipalSubmatrix hn = diagonal d :=
      leadingPrincipalSubmatrix_diagonal (![1, 2, 3] : Fin 3 → ℝ) hn
    have hval : ∀ k : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) k = (k.val : ℝ) + 1 := by
      intro k
      fin_cases k <;> norm_num
    have hstrict : StrictMono d := by
      intro i j hij
      simp only [d, hval, Fin.val_castLE]
      linarith [Nat.cast_lt (α := ℝ).mpr hij]
    have hmono : Monotone d := hstrict.monotone
    have hd_herm : (diagonal d).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint d (by ext i; simp)
    intro a b hab
    have heq : (hD.leadingPrincipalSubmatrix hn).eigenvaluesInc = hd_herm.eigenvaluesInc :=
      IsHermitian.eigenvaluesInc_congr hsub _ _
    rw [heq, IsHermitian.eigenvaluesInc_diagonal hmono, IsHermitian.eigenvaluesInc_diagonal hmono]
    exact hstrict hab
  · have h12 := hreg.disjoint_eigenvaluesInc hD (n := 1) (by decide)
    have hmem1 : (1 : ℝ) ∈ Set.range
        (hD.leadingPrincipalSubmatrix (by decide : 1 ≤ 3)).eigenvaluesInc := by
      refine ⟨0, ?_⟩
      rw [IsHermitian.eigenvaluesInc_fin_one]
      simp [D]
    have hmem2 : (1 : ℝ) ∈ Set.range
        (hD.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)).eigenvaluesInc := by
      let d2 : Fin 2 → ℝ := ![1, 2]
      have hd2_mono : Monotone d2 := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [d2]
      have hd2_herm : (diagonal d2).IsHermitian :=
        isHermitian_diagonal_of_self_adjoint d2 (by ext i; simp)
      have hsub2 : D.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) = diagonal d2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [D, d2]
      refine ⟨0, ?_⟩
      have heq : (hD.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)).eigenvaluesInc =
          hd2_herm.eigenvaluesInc :=
        IsHermitian.eigenvaluesInc_congr hsub2 _ _
      rw [heq, IsHermitian.eigenvaluesInc_diagonal hd2_mono]
      simp [d2]
    exact Set.disjoint_left.mp h12 hmem1 hmem2

/-- **Positive `Fin 3` tridiagonal witness**: `symTridiag 3 0 (fun _ ↦ 1)` belongs to
`bandedSymmSubmodule 3 1` and is leading regular. -/
theorem fin_three_symTridiag_regular_witness :
    let J : selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
      ⟨symTridiag 3 0 (fun _ ↦ 1),
        Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_symTridiag 3 0 (fun _ ↦ 1))⟩
    J ∈ bandedSymmSubmodule 3 1 ∧ (J : Matrix (Fin 3) (Fin 3) ℝ).IsLeadingRegular :=
  ⟨symTridiag_mem_bandedSymmSubmodule le_rfl 0 (fun _ ↦ 1), isLeadingRegular_symTridiag_zero_one 3⟩

/-- **Banded sharpness witness (`d = 0, N = 2`)**: no `2 × 2` real diagonal matrix is leading
regular, so the regular locus inside `bandedSymmSubmodule 2 0` is empty, while
`bandedSymmSubmodule 2 0` is nonempty and its irregular locus has nonzero Haar measure. -/
theorem bandedSymmSubmodule_fin_two_zero_not_isLeadingRegular_witness
    (μ : Measure (bandedSymmSubmodule 2 0)) [μ.IsAddHaarMeasure] :
    {A : bandedSymmSubmodule 2 0 |
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).IsLeadingRegular} = ∅ ∧
    μ {A : bandedSymmSubmodule 2 0 |
      ¬ ((A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).IsLeadingRegular} ≠ 0 := by
  have hempty : {A : bandedSymmSubmodule 2 0 |
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).IsLeadingRegular} = ∅ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hreg
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      ((A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    have hM01 : M 0 1 = 0 :=
      (mem_bandedSymmSubmodule_iff_natDist.mp A.property) 0 1 (by decide)
    have hM10 : M 1 0 = 0 :=
      (mem_bandedSymmSubmodule_iff_natDist.mp A.property) 1 0 (by decide)
    have hchar1 : (M.leadingPrincipalSubmatrix (by decide : 1 ≤ 2)).charpoly = X - C (M 0 0) := by
      rw [charpoly, det_fin_one]
      simp [charmatrix]
    have hchar2 : (M.leadingPrincipalSubmatrix (by decide : 2 ≤ 2)).charpoly =
        (X - C (M 0 0)) * (X - C (M 1 1)) := by
      have hdiag : M.leadingPrincipalSubmatrix (by decide : 2 ≤ 2) = diagonal ![M 0 0, M 1 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, hM01, hM10]
      rw [hdiag, charpoly_diagonal, Fin.prod_univ_two]
      rfl
    have hcop := ((isLeadingRegular_iff_isCoprime_charpoly hreg.isHermitian).mp hreg) 1 (by decide)
    rw [hchar1, hchar2] at hcop
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (eval (M 0 0)) huv
    simp at hev
  refine ⟨hempty, ?_⟩
  have huniv :
      {A : bandedSymmSubmodule 2 0 |
        ¬ ((A : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :
          Matrix (Fin 2) (Fin 2) ℝ).IsLeadingRegular} = Set.univ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro h
    have hmem : A ∈ (∅ : Set (bandedSymmSubmodule 2 0)) := hempty ▸ h
    exact hmem
  rw [huniv]
  exact (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'

end Witnesses

end Matrix
