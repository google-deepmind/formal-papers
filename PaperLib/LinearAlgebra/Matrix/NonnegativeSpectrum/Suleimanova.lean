/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.ConstRowSum

import PaperLib.LinearAlgebra.Matrix.NonnegativeSpectrum.RadoPerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex Suleimanova Realizability and Diagonal Assignment

This module establishes the complex Suleimanova theorem in the closed left-quadrant sector
`Matrix.suleimanovaSector = {z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ |z.re|}`, together with its sharp
diagonal realizability characterization via the Soto–Julio–Collao (SJC) lemma, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.suleimanovaSector`: the closed planar cone `{z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ |z.re|}`.
* `Matrix.suleimanovaRotBlock`: the `2 × 2` real rotation-scaling block `[[a, -b], [b, a]]`.
* `Matrix.suleimanovaBaseMatrix`: zero-row-sum block-lower-triangular base matrix `M₀`.
* `Matrix.suleimanovaShiftVec`: balancing column weight vector `q` negating the diagonal of `M₀`.
* `Matrix.suleimanovaZeroDiagMatrix`: explicit rank-one realization `M₀ + 1 qᵀ`.

## Main results

* `Matrix.norm_le_sqrt_two_mul_neg_re_of_mem_suleimanovaSector`,
  `Matrix.norm_le_neg_sum_re_of_mem_suleimanovaSector`: modulus domination inside the sector.
* `Matrix.suleimanovaZeroDiagMatrix_diag`, `Matrix.suleimanovaZeroDiagMatrix_nonneg`,
  `Matrix.isConstRowSum_suleimanovaBaseMatrix`, `Matrix.isConstRowSum_suleimanovaZeroDiagMatrix`:
  structural properties of the explicit realization matrices.
* `Matrix.exists_zeroDiag_constRowSum_of_suleimanova`: explicit zero-diagonal constant-row-sum
  realization of any conjugate-symmetric multiset in `Matrix.suleimanovaSector`.
* `Matrix.isNonnegSpectrum_suleimanova_iff`: trace criterion for complex Suleimanova spectra.
* `Matrix.exists_nonneg_diag_and_col_ge_of_suleimanova`,
  `Matrix.isRealizableWithDiag_suleimanova_iff`: sharp diagonal assignment characterization.
* `Matrix.suleimanova_fin_three_witness`, `Matrix.suleimanova_fin_four_witness`,
  `Matrix.suleimanova_sharpness_trace_counterexample`,
  `Matrix.suleimanova_sharpness_sector_counterexample`: concrete `Fin 3`/`Fin 4` realizations and
  hypothesis sharpness counterexamples.

## References

* H. R. Suleimanova, *Stochastic matrices with real characteristic numbers*,
  Dokl. Akad. Nauk SSSR **66** (1949), 343–345.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  SIAM, 1994, `doi:10.1137/1.9781611971262`.
* P. Paparella, *Realizing Suleimanova-type spectra via permutative matrices*,
  Electron. J. Linear Algebra **31** (2016), 306–312, `doi:10.13001/1081-3810.3101`.
* R. L. Soto, A. I. Julio, and M. Collao, *Brauer's theorem and nonnegative matrices with
  prescribed diagonal entries*, Electron. J. Linear Algebra **35** (2019), 524–534,
  `doi:10.13001/1081-3810.3886`.
* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix

namespace Matrix

section Helpers

private lemma charpoly_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
  charpoly_map M Complex.ofRealHom

private lemma neg_sum_re_eq_sum_neg_re (S : Multiset ℂ) :
    -S.sum.re = (S.map (fun w : ℂ ↦ -w.re)).sum := by
  have hre : S.sum.re = (S.map (fun w : ℂ ↦ w.re)).sum :=
    Complex.reAddGroupHom.map_multiset_sum S
  rw [hre, ← Multiset.sum_map_neg]

private lemma exists_erase_star_pair {S : Multiset ℂ} (hstar : S.map star = S)
    {z : ℂ} (hz : z ∈ S) (him : z.im ≠ 0) :
    ∃ S' : Multiset ℂ, S = z ::ₘ star z ::ₘ S' ∧ ∀ w ∈ S', w ∈ S := by
  have hstar_mem : star z ∈ S := hstar ▸ Multiset.mem_map_of_mem star hz
  have hne : star z ≠ z := fun heq ↦ him (by
    have him_eq := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him_eq
    linarith)
  have hstar_erase : star z ∈ S.erase z := (Multiset.mem_erase_of_ne hne).mpr hstar_mem
  refine ⟨(S.erase z).erase (star z), ?_, fun w hw ↦
    Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hw)⟩
  rw [Multiset.cons_erase hstar_erase, Multiset.cons_erase hz]

end Helpers

/-! ### Complex Suleimanova Realizability -/

section Suleimanova

/-- The Suleimanova left-quadrant sector `{z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ |z.re|}`. -/
@[expose]
def suleimanovaSector : Set ℂ := {z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ |z.re|}

/-- Definitional expansion of `Matrix.suleimanovaSector`. -/
theorem suleimanovaSector_def :
    suleimanovaSector = {z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ |z.re|} := rfl

/-- Membership characterization for `Matrix.suleimanovaSector`. -/
@[simp, grind =]
theorem mem_suleimanovaSector_iff (z : ℂ) :
    z ∈ suleimanovaSector ↔ z.re ≤ 0 ∧ |z.im| ≤ |z.re| := Iff.rfl

/-- Every element `z` in `suleimanovaSector` satisfies `‖z‖ ≤ √2 * (-z.re)`. -/
theorem norm_le_sqrt_two_mul_neg_re_of_mem_suleimanovaSector {z : ℂ}
    (hz : z ∈ suleimanovaSector) : ‖z‖ ≤ Real.sqrt 2 * (-z.re) := by
  rw [mem_suleimanovaSector_iff] at hz
  have hzre : 0 ≤ -z.re := neg_nonneg.mpr hz.1
  have hsq_im : z.im ^ 2 ≤ z.re ^ 2 := by
    have h1 : |z.im| ≤ -z.re := by simpa [abs_of_nonpos hz.1] using hz.2
    nlinarith [abs_nonneg z.im, neg_abs_le z.im, le_abs_self z.im]
  have hnorm_sq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * (-z.re)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

/-- **Sector domination bound**: for any conjugate-symmetric multiset `S` in `suleimanovaSector`,
every `z ∈ S` satisfies `‖z‖ ≤ -S.sum.re`. -/
theorem norm_le_neg_sum_re_of_mem_suleimanovaSector {S : Multiset ℂ}
    (hstar : S.map star = S) (hsec : ∀ z ∈ S, z ∈ suleimanovaSector)
    {z : ℂ} (hz : z ∈ S) : ‖z‖ ≤ -S.sum.re := by
  have hmem_nonneg : ∀ w ∈ S, 0 ≤ -w.re := fun w hw ↦ neg_nonneg.mpr (hsec w hw).1
  rw [neg_sum_re_eq_sum_neg_re]
  by_cases him : z.im = 0
  · have hnorm : ‖z‖ = -z.re := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
      conv_lhs => rw [hz_eq]
      rw [Complex.norm_real, Real.norm_of_nonpos (hsec z hz).1]
    rw [hnorm, ← Multiset.cons_erase hz, Multiset.map_cons, Multiset.sum_cons]
    exact le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
      exact hmem_nonneg w (Multiset.mem_of_mem_erase hw))
  · obtain ⟨S', hS_eq, hS'_sub⟩ := exists_erase_star_pair hstar hz him
    have h2 : 2 * (-z.re) ≤ (S.map (fun w : ℂ ↦ -w.re)).sum := by
      rw [hS_eq, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      have hS'_nn : 0 ≤ (S'.map (fun w : ℂ ↦ -w.re)).sum :=
        Multiset.sum_nonneg fun x hx ↦ by
          obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
          exact hmem_nonneg w (hS'_sub w hw)
      simp only [Complex.star_def, Complex.conj_re]
      linarith
    have hrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have h1 := norm_le_sqrt_two_mul_neg_re_of_mem_suleimanovaSector (hsec z hz)
    exact h1.trans ((mul_le_mul_of_nonneg_right hrt (neg_nonneg.mpr (hsec z hz).1)).trans h2)

/-- The `2 × 2` real rotation-scaling block `[[a, -b], [b, a]]` associated with `p = (a, b)`. -/
@[expose]
def suleimanovaRotBlock (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ match i, j with | 0, 0 => p.1 | 0, 1 => -p.2 | 1, 0 => p.2 | 1, 1 => p.1

/-- Zero-row-sum block-lower-triangular base matrix `M₀` for Suleimanova's realization of real
eigenvalues `r : Fin k → ℝ` and conjugate pairs `(a_j ± i b_j)` (`p : Fin m → ℝ × ℝ`). -/
@[expose]
def suleimanovaBaseMatrix {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    Matrix (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) ℝ :=
  let col0 : Matrix (Fin k ⊕ (Fin 2 × Fin m)) Unit ℝ :=
    of fun x _ ↦
      match x with
      | Sum.inl i => -(r i)
      | Sum.inr (0, j) => (p j).2 - (p j).1
      | Sum.inr (1, j) => -(p j).1 - (p j).2
  let Bdiag : Matrix (Fin k ⊕ (Fin 2 × Fin m)) (Fin k ⊕ (Fin 2 × Fin m)) ℝ :=
    fromBlocks (diagonal r) 0 0 (blockDiagonal fun j ↦ suleimanovaRotBlock (p j))
  fromBlocks 0 0 col0 Bdiag

/-- Balancing column weight vector `q` whose entries negate the diagonal of
`suleimanovaBaseMatrix r p`. -/
@[expose]
def suleimanovaShiftVec {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) → ℝ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl i) => -(r i)
  | Sum.inr (Sum.inr (_, j)) => -(p j).1

/-- Explicit zero-diagonal constant-row-sum matrix `M₀ + 1 qᵀ` realizing the Suleimanova
spectrum with real eigenvalues `r` and conjugate pairs `p`. -/
@[expose]
def suleimanovaZeroDiagMatrix {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    Matrix (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) ℝ :=
  suleimanovaBaseMatrix r p + vecMulVec 1 (suleimanovaShiftVec r p)

/-- Definitional expansion of `Matrix.suleimanovaZeroDiagMatrix`. -/
theorem suleimanovaZeroDiagMatrix_def {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    suleimanovaZeroDiagMatrix r p =
      suleimanovaBaseMatrix r p + vecMulVec 1 (suleimanovaShiftVec r p) :=
  rfl

/-- Every diagonal entry of `suleimanovaZeroDiagMatrix r p` is `0`. -/
@[simp]
theorem suleimanovaZeroDiagMatrix_diag {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ)
    (x : Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) :
    suleimanovaZeroDiagMatrix r p x x = 0 := by
  rcases x with ⟨⟩ | (i | ⟨a, j⟩)
  · simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec]
  · simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec]
  · fin_cases a <;>
      simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec,
        suleimanovaRotBlock]

/-- When all `r i ≤ 0` and `(p j).1 ≤ 0`, `|(p j).2| ≤ |(p j).1|`, every entry of
`suleimanovaZeroDiagMatrix r p` is nonnegative. -/
theorem suleimanovaZeroDiagMatrix_nonneg {k m : ℕ} {r : Fin k → ℝ} {p : Fin m → ℝ × ℝ}
    (hr : ∀ i, r i ≤ 0) (hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1|)
    (x y : Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) :
    0 ≤ suleimanovaZeroDiagMatrix r p x y := by
  have hq : ∀ z, 0 ≤ suleimanovaShiftVec r p z := by
    rintro (⟨⟩ | (i | ⟨_, j⟩))
    · simp [suleimanovaShiftVec]
    · exact neg_nonneg.mpr (hr i)
    · exact neg_nonneg.mpr (hp j).1
  have hpi : ∀ j, 0 ≤ (p j).2 - (p j).1 ∧ 0 ≤ -(p j).1 - (p j).2 := fun j ↦ by
    have h2 : |(p j).2| ≤ -(p j).1 := by simpa [abs_of_nonpos (hp j).1] using (hp j).2
    have h3 := abs_le.mp h2
    exact ⟨by linarith, by linarith⟩
  rcases x with ⟨⟩ | (i | ⟨a, j⟩) <;> rcases y with ⟨⟩ | (i' | ⟨b, j'⟩)
  · simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec]
  · simpa [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix] using hq _
  · simpa [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix] using hq _
  · simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec, hr i]
  · by_cases hii' : i = i'
    · subst hii'; simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec]
    · simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec, hii',
        neg_nonneg.mpr (hr i')]
  · simpa [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix] using hq _
  · fin_cases a <;> simp [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec,
      (hpi j).1, (hpi j).2]
  · simpa [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix] using hq _
  · by_cases hjj' : j = j'
    · subst hjj'; fin_cases a <;> fin_cases b <;>
        simp only [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, suleimanovaShiftVec,
          suleimanovaRotBlock, Matrix.add_apply, fromBlocks_apply₂₂, blockDiagonal_apply_eq,
          vecMulVec_apply, Pi.one_apply, one_mul, of_apply] <;>
        linarith [(hpi j).1, (hpi j).2]
    · simpa [suleimanovaZeroDiagMatrix, suleimanovaBaseMatrix, blockDiagonal_apply_ne _ _ _ hjj']
        using hq _

/-- `suleimanovaBaseMatrix r p` has constant row sum `0`. -/
theorem isConstRowSum_suleimanovaBaseMatrix {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    IsConstRowSum (suleimanovaBaseMatrix r p) 0 := by
  rintro (⟨⟩ | (i | ⟨a, j⟩))
  · simp [suleimanovaBaseMatrix]
  · simp [suleimanovaBaseMatrix, Fintype.sum_sum_type, diagonal_apply]
  · simp only [suleimanovaBaseMatrix, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      of_apply, Matrix.zero_apply, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
    have h1 : ∀ x : Fin 2, (∑ l : Fin m,
        (blockDiagonal fun j₁ ↦ suleimanovaRotBlock (p j₁)) (a, j) (x, l)) =
        suleimanovaRotBlock (p j) a x := fun x ↦ by simp [blockDiagonal_apply]
    simp_rw [h1, Fin.sum_univ_two]
    fin_cases a <;> simp [suleimanovaRotBlock] <;> ring

/-- `suleimanovaZeroDiagMatrix r p` has constant row sum `-(∑ i, r i) - 2 * ∑ j, (p j).1`. -/
theorem isConstRowSum_suleimanovaZeroDiagMatrix {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    IsConstRowSum (suleimanovaZeroDiagMatrix r p) (-(∑ i, r i) - 2 * ∑ j, (p j).1) := by
  intro x
  have h1 := isConstRowSum_suleimanovaBaseMatrix r p x
  have hsum_q : ∑ y : Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m)), suleimanovaShiftVec r p y =
      -(∑ i, r i) - 2 * ∑ j, (p j).1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      suleimanovaShiftVec, Finset.sum_neg_distrib, Fintype.sum_unique]
    ring
  simp only [suleimanovaZeroDiagMatrix, Matrix.add_apply, Finset.sum_add_distrib, h1, zero_add,
    vecMulVec_apply, Pi.one_apply, one_mul, hsum_q]

private lemma charpoly_blockDiagonal {o n R : Type*} [Fintype o] [DecidableEq o] [Fintype n]
    [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (blockDiagonal M).charpoly = ∏ j : o, (M j).charpoly := by
  have hcm : (blockDiagonal M).charmatrix = blockDiagonal fun j ↦ (M j).charmatrix := by
    ext ⟨a, j⟩ ⟨b, k⟩
    by_cases hjk : j = k
    · subst hjk; by_cases hab : a = b <;> simp [charmatrix, diagonal, blockDiagonal_apply, hab]
    · simp [charmatrix, diagonal, blockDiagonal_apply, hjk]
  rw [charpoly, hcm, det_blockDiagonal]; rfl

private lemma charpoly_suleimanovaRotBlock_map_ofReal (p : ℝ × ℝ) :
    ((suleimanovaRotBlock p).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        (Polynomial.X - Polynomial.C ((p.1 : ℂ) - (p.2 : ℂ) * Complex.I)) := by
  rw [charpoly_fin_two]
  have htr : ((suleimanovaRotBlock p).map Complex.ofReal).trace = 2 * (p.1 : ℂ) := by
    simp [suleimanovaRotBlock, trace, Fin.sum_univ_two]; ring
  have hdet : ((suleimanovaRotBlock p).map Complex.ofReal).det =
      (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
    simp [suleimanovaRotBlock, det_fin_two]; ring
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [htr, hdet, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_pow,
    map_ofNat, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
  calc Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
        (Polynomial.C (p.1 : ℂ) ^ 2 + Polynomial.C (p.2 : ℂ) ^ 2)
      = Polynomial.X ^ 2 - 2 * Polynomial.C (p.1 : ℂ) * Polynomial.X +
          (Polynomial.C (p.1 : ℂ) ^ 2 - Polynomial.C (p.2 : ℂ) ^ 2 * (-1)) := by ring
    _ = _ := by rw [← hI2]; ring

private lemma multiset_sum_fin_get {α β : Type*} (L : List α) (f : α → Multiset β) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  simp [List.get_eq_getElem]

private lemma list_map_multiset_sum_eq_flatMap {α β : Type*} (L : List α) (g : α → List β) :
    (L.map fun a ↦ (g a : Multiset β)).sum = (L.flatMap g : Multiset β) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, ih, Multiset.coe_add]

private lemma exists_suleimanova_decomp (S : Multiset ℂ) (hstar : S.map star = S)
    (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) :
    ∃ (Lreal : List ℝ) (Lcplx : List (ℝ × ℝ)),
      (∀ r ∈ Lreal, r ≤ 0) ∧ (∀ p ∈ Lcplx, p.1 ≤ 0 ∧ |p.2| ≤ |p.1|) ∧
      S = (Lreal.map Complex.ofReal : Multiset ℂ) +
        (Lcplx.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    by_cases hS0 : S = 0
    · exact ⟨[], [], by simp, by simp, by simp [hS0]⟩
    · obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hS0
      by_cases him : z.im = 0
      · have hstar_z : star z = z := Complex.ext (by simp) (by simp [him])
        let S' := S.erase z
        have hS_eq : S = z ::ₘ S' := (Multiset.cons_erase hz).symm
        have hS'star : S'.map star = S' := (Multiset.cons_inj_right z).mp (by
          calc z ::ₘ S'.map star = star z ::ₘ S'.map star := by rw [hstar_z]
            _ = (z ::ₘ S').map star := (Multiset.map_cons star z S').symm
            _ = z ::ₘ S' := by rw [← hS_eq, hstar, hS_eq])
        obtain ⟨Lreal, Lcplx, hLr, hLp, hdecomp⟩ := ih S'.card
          (hn ▸ Multiset.card_erase_lt_of_mem hz) S' hS'star
          (fun w hw ↦ hsec w (Multiset.mem_of_mem_erase hw)) rfl
        refine ⟨z.re :: Lreal, Lcplx, fun r hr ↦ (List.mem_cons.mp hr).elim
          (fun h ↦ h ▸ (hsec z hz).1) (hLr r), hLp, ?_⟩
        have hz_ofReal : (z.re : ℂ) = z := Complex.ext rfl him.symm
        rw [List.map_cons, show ((z.re : ℂ) :: Lreal.map Complex.ofReal : Multiset ℂ) =
          (z.re : ℂ) ::ₘ (Lreal.map Complex.ofReal : Multiset ℂ) from rfl,
          hz_ofReal, Multiset.cons_add, ← hdecomp, ← hS_eq]
      · obtain ⟨S', hS_eq, hS'_sub⟩ := exists_erase_star_pair hstar hz him
        have hS'star : S'.map star = S' :=
          (Multiset.cons_inj_right (star z)).mp ((Multiset.cons_inj_right z).mp (by
            have hsw := Multiset.cons_swap z (star z) (S'.map star)
            calc z ::ₘ star z ::ₘ S'.map star = star z ::ₘ z ::ₘ S'.map star := hsw
              _ = star z ::ₘ star (star z) ::ₘ S'.map star := by rw [star_star]
              _ = (z ::ₘ star z ::ₘ S').map star := by simp only [Multiset.map_cons]
              _ = z ::ₘ star z ::ₘ S' := by rw [← hS_eq, hstar, hS_eq]))
        have hcard' : S'.card < m := by
          have h1 : S.card = S'.card + 2 := by rw [hS_eq]; simp
          omega
        obtain ⟨Lreal, Lcplx, hLr, hLp, hdecomp⟩ :=
          ih S'.card hcard' S' hS'star (fun w hw ↦ hsec w (hS'_sub w hw)) rfl
        refine ⟨Lreal, (z.re, z.im) :: Lcplx, hLr, fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ h ▸ hsec z hz) (hLp p), ?_⟩
        have hz_eq : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
        have hstar_eq : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z :=
          Complex.ext (by simp) (by simp)
        have hpair : (([z, star z] : List ℂ) : Multiset ℂ) = z ::ₘ star z ::ₘ 0 := rfl
        rw [List.flatMap_cons, ← Multiset.coe_add, hz_eq, hstar_eq, hS_eq, hdecomp, hpair]
        simp only [← Multiset.singleton_add]
        abel

private lemma multiset_bind_eq_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    s.val.bind f = ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.cons_bind,
      Finset.sum_insert ha, ih]

private lemma charpoly_roots_suleimanovaBaseMatrix {k m : ℕ} (r : Fin k → ℝ) (p : Fin m → ℝ × ℝ) :
    ((suleimanovaBaseMatrix r p).map Complex.ofReal).charpoly.roots =
      (0 : ℂ) ::ₘ ((∑ i : Fin k, ({(r i : ℂ)} : Multiset ℂ)) +
        ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
          ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ)) := by
  have hchar : (suleimanovaBaseMatrix r p).charpoly =
      Polynomial.X * ((diagonal r).charpoly *
        (blockDiagonal fun j ↦ suleimanovaRotBlock (p j)).charpoly) := by
    dsimp only [suleimanovaBaseMatrix]
    rw [charpoly_fromBlocks_zero₁₂, charpoly_fromBlocks_zero₁₂]; simp [charpoly_zero]
  have hcharC : ((suleimanovaBaseMatrix r p).map Complex.ofReal).charpoly =
      Polynomial.X * ((∏ i : Fin k, (Polynomial.X - Polynomial.C (r i : ℂ))) *
        (∏ j : Fin m, ((suleimanovaRotBlock (p j)).map Complex.ofReal).charpoly)) := by
    rw [charpoly_map_ofReal, hchar]
    simp only [Polynomial.map_mul, Polynomial.map_X, charpoly_diagonal, charpoly_blockDiagonal,
      Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_C, Complex.ofRealHom_eq_coe]
    congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← charpoly_map_ofReal]
  have hp1 : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hp2 : (∏ j : Fin m, ((suleimanovaRotBlock (p j)).map Complex.ofReal).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (charpoly_monic _).ne_zero
  rw [hcharC, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hp1 hp2)),
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X, Multiset.singleton_add,
    Polynomial.roots_prod _ _ hp1, Polynomial.roots_prod _ _ hp2,
    multiset_bind_eq_finset_sum, multiset_bind_eq_finset_sum]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ Polynomial.roots_X_sub_C _
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [charpoly_suleimanovaRotBlock_map_ofReal, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [Multiset.insert_eq_cons]

private lemma multiset_sum_fin_re {k : ℕ} (f : Fin k → Multiset ℂ) :
    (∑ i : Fin k, f i).sum.re = ∑ i : Fin k, (f i).sum.re := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih]

private lemma sum_fin_get_singleton (L : List ℝ) :
    (∑ i : Fin L.length, ({(L.get i : ℂ)} : Multiset ℂ)) =
      (L.map Complex.ofReal : Multiset ℂ) := by
  rw [multiset_sum_fin_get L (fun x : ℝ ↦ ({(x : ℂ)} : Multiset ℂ))]
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons]
    exact (Multiset.singleton_add (a : ℂ) (t.map Complex.ofReal : Multiset ℂ)).symm.trans rfl

/-- **Explicit zero-diagonal constant-row-sum realization of Suleimanova spectra**: for any
conjugate-symmetric multiset `S` in `suleimanovaSector` with `S.card + 1 = n`, there exists an
entrywise nonnegative `n × n` matrix `B` with zero diagonal, constant row sum `-S.sum.re`, and
complex spectrum `((-S.sum.re : ℂ)) ::ₘ S`. -/
theorem exists_zeroDiag_constRowSum_of_suleimanova {n : ℕ} {S : Multiset ℂ}
    (hcard : S.card + 1 = n) (hstar : S.map star = S)
    (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, B i i = 0) ∧ IsConstRowSum B (-S.sum.re) ∧
        (B.map Complex.ofReal).charpoly.roots = (-S.sum.re : ℂ) ::ₘ S := by
  -- Step 1: Decompose `S` into nonpositive reals `r` and conjugate pairs `p` in the sector.
  obtain ⟨Lreal, Lcplx, hLr, hLp, hdecomp⟩ := exists_suleimanova_decomp S hstar hsec
  let k := Lreal.length; let m := Lcplx.length
  let r : Fin k → ℝ := Lreal.get; let p : Fin m → ℝ × ℝ := Lcplx.get
  have hr : ∀ i, r i ≤ 0 := fun i ↦ hLr _ (List.get_mem Lreal i)
  have hp : ∀ j, (p j).1 ≤ 0 ∧ |(p j).2| ≤ |(p j).1| := fun j ↦ hLp _ (List.get_mem Lcplx j)
  have hS_parts : S = (∑ i : Fin k, ({(r i : ℂ)} : Multiset ℂ)) +
      ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ) := by
    rw [hdecomp]; congr 1
    · exact (sum_fin_get_singleton Lreal).symm
    · rw [multiset_sum_fin_get Lcplx (fun x ↦ ({(x.1 : ℂ) + (x.2 : ℂ) * Complex.I,
        (x.1 : ℂ) - (x.2 : ℂ) * Complex.I} : Multiset ℂ)),
        ← list_map_multiset_sum_eq_flatMap]
      rfl
  have hS_re : -S.sum.re = -(∑ i, r i) - 2 * ∑ j, (p j).1 := by
    have h1 := congrArg (fun M : Multiset ℂ ↦ -M.sum.re) hS_parts
    simp only [Multiset.sum_add, Complex.add_re, multiset_sum_fin_re] at h1
    have hsum1 : ∑ i : Fin k, ({(r i : ℂ)} : Multiset ℂ).sum.re = ∑ i, r i := by simp
    have hsum2 : ∑ j : Fin m, ({((p j).1 : ℂ) + ((p j).2 : ℂ) * Complex.I,
        ((p j).1 : ℂ) - ((p j).2 : ℂ) * Complex.I} : Multiset ℂ).sum.re = 2 * ∑ j, (p j).1 := by
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, Complex.ofReal_im, zero_mul, sub_self, sub_zero, add_zero]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum1, hsum2] at h1; linarith
  -- Step 2: Identify the spectrum of the zero-row-sum base matrix `M₀`.
  let M₀ := suleimanovaBaseMatrix r p; let q := suleimanovaShiftVec r p
  let Z := suleimanovaZeroDiagMatrix r p
  have hM₀_roots : (M₀.map Complex.ofReal).charpoly.roots = (0 : ℂ) ::ₘ S := by
    rw [charpoly_roots_suleimanovaBaseMatrix, hS_parts]
  -- Step 3: Shift the eigenvalue `0` to `-S.sum.re` via Brauer's rank-one theorem.
  let v : Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m)) → ℝ := 1
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Sum.inl ()))
  have hM₀v : M₀ *ᵥ v = (0 : ℝ) • v := by
    simpa [v] using (isConstRowSum_suleimanovaBaseMatrix r p).mulVec_one
  have hZ_roots : (Z.map Complex.ofReal).charpoly.roots = (-S.sum.re : ℂ) ::ₘ S := by
    have hbr := brauer_charpoly_roots_map_ofReal_eq_cons M₀ v 0 q hv_ne hM₀v hM₀_roots
    have hdot_real : (0 : ℝ) + v ⬝ᵥ q = -S.sum.re := by
      rw [zero_add, hS_re]
      simp only [v, q, dotProduct, Pi.one_apply, one_mul, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two, suleimanovaShiftVec, Finset.sum_neg_distrib,
        Fintype.sum_unique]
      ring
    have hdot : ((0 + v ⬝ᵥ q : ℝ) : ℂ) = (-S.sum.re : ℂ) := by
      simpa [Complex.ofReal_neg] using congrArg Complex.ofReal hdot_real
    rw [← Complex.ofReal_add, hdot] at hbr; exact hbr
  -- Step 4: Reindex `Z` from `Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))` onto `Fin n`.
  have hcard_idx : Fintype.card (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) = n := by
    have hflat : (Lcplx.flatMap fun p : ℝ × ℝ ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]).length = 2 * Lcplx.length := by
      clear * -; induction Lcplx with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    have hScard : S.card = k + 2 * m := by
      rw [hdecomp, Multiset.card_add, Multiset.coe_card, List.length_map, Multiset.coe_card, hflat]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]; omega
  let e : (Unit ⊕ (Fin k ⊕ (Fin 2 × Fin m))) ≃ Fin n := Fintype.equivFinOfCardEq hcard_idx
  refine ⟨Z.reindex e e, fun i j ↦ suleimanovaZeroDiagMatrix_nonneg hr hp _ _,
    fun i ↦ suleimanovaZeroDiagMatrix_diag r p (e.symm i), ?_, ?_⟩
  · have hZrow : IsConstRowSum Z (-S.sum.re) := by
      rw [hS_re]; exact isConstRowSum_suleimanovaZeroDiagMatrix r p
    exact (isConstRowSum_reindex_iff e Z (-S.sum.re)).mpr hZrow
  · have hmap : (Z.reindex e e).map Complex.ofReal = (Z.map Complex.ofReal).reindex e e := by
      ext i j; simp
    rw [hmap, charpoly_reindex, hZ_roots]

private lemma suleimanova_spec_and_dom {n : ℕ} {S : Multiset ℂ} (hcard : S.card + 1 = n)
    (hstar : S.map star = S) (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) :
    IsNonnegSpectrum (n := n) ((-S.sum.re : ℂ) ::ₘ S) ∧ ∀ z ∈ S, ‖z‖ ≤ -S.sum.re := by
  obtain ⟨B₀, hB₀nn, -, -, hB₀roots⟩ :=
    exists_zeroDiag_constRowSum_of_suleimanova hcard hstar hsec
  exact ⟨⟨B₀, hB₀nn, hB₀roots⟩, fun z hz ↦
    norm_le_neg_sum_re_of_mem_suleimanovaSector hstar hsec hz⟩

/-- **Complex Suleimanova realizability criterion**: for a conjugate-symmetric multiset `S` in
`suleimanovaSector` with `S.card + 1 = n` and a real scalar `lam₁`, `(lam₁ : ℂ) ::ₘ S` is a
nonnegative spectrum of order `n` if and only if `0 ≤ lam₁ + S.sum.re`. -/
theorem isNonnegSpectrum_suleimanova_iff {n : ℕ} {S : Multiset ℂ}
    (hcard : S.card + 1 = n) (hstar : S.map star = S)
    (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) (lam₁ : ℝ) :
    IsNonnegSpectrum (n := n) ((lam₁ : ℂ) ::ₘ S) ↔ 0 ≤ lam₁ + S.sum.re := by
  constructor
  · intro h; simpa using h.sum_nonneg.1
  · intro htr
    obtain ⟨hS_spec, hdom⟩ := suleimanova_spec_and_dom hcard hstar hsec
    let i₀ : Fin n := ⟨0, by omega⟩
    let ω : Fin n → ℝ := Pi.single i₀ (lam₁ + S.sum.re)
    have hωnn : ∀ i, 0 ≤ ω i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [ω, htr]
      · simp [ω, hi]
    have hωsum : ∑ i, ω i = lam₁ + S.sum.re := by simp [ω]
    obtain ⟨A, hAnn, -, -, hAroots⟩ :=
      exists_nonneg_diag_and_col_ge_of_nonnegSpectrum hS_spec hdom hωnn hωsum
    exact ⟨A, hAnn, hAroots⟩

/-- **Sharp Suleimanova diagonal realization theorem**: for any conjugate-symmetric multiset `S`
in `suleimanovaSector` with `S.card + 1 = n`, any `lam₁ : ℝ`, and any nonnegative diagonal
`ω : Fin n → ℝ` with `∑ i, ω i = lam₁ + S.sum.re`, there exists an entrywise nonnegative
matrix `A` with `ω j ≤ A i j` for all `i, j`, `A i i = ω i` for all `i`, and spectrum
`(lam₁ : ℂ) ::ₘ S`. -/
theorem exists_nonneg_diag_and_col_ge_of_suleimanova {n : ℕ} {S : Multiset ℂ}
    (hcard : S.card + 1 = n) (hstar : S.map star = S)
    (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) {lam₁ : ℝ} {ω : Fin n → ℝ}
    (hω_nonneg : ∀ i, 0 ≤ ω i) (hω_sum : ∑ i, ω i = lam₁ + S.sum.re) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ω j ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S := by
  obtain ⟨hS_spec, hdom⟩ := suleimanova_spec_and_dom hcard hstar hsec
  exact exists_nonneg_diag_and_col_ge_of_nonnegSpectrum hS_spec hdom hω_nonneg hω_sum

/-- Exact diagonal realizability equivalence for Suleimanova spectra. -/
theorem isRealizableWithDiag_suleimanova_iff {n : ℕ} {S : Multiset ℂ}
    (hcard : S.card + 1 = n) (hstar : S.map star = S)
    (hsec : ∀ z ∈ S, z ∈ suleimanovaSector) {lam₁ : ℝ} {ω : Fin n → ℝ} :
    (∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
        (A.map Complex.ofReal).charpoly.roots = (lam₁ : ℂ) ::ₘ S) ↔
      (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = lam₁ + S.sum.re := by
  obtain ⟨hS_spec, hdom⟩ := suleimanova_spec_and_dom hcard hstar hsec
  exact isRealizableWithDiag_iff hS_spec hdom

end Suleimanova

/-! ### Concrete `Fin 3` and `Fin 4` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma charpoly_fin_three_eq {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) *
        ((Polynomial.X - Polynomial.C (A 1 1)) * (Polynomial.X - Polynomial.C (A 2 2)) -
          Polynomial.C (A 1 2 * A 2 1)) -
      Polynomial.C (A 0 1) *
        (Polynomial.C (A 1 0) * (Polynomial.X - Polynomial.C (A 2 2)) +
          Polynomial.C (A 1 2 * A 2 0)) -
      Polynomial.C (A 0 2) *
        (Polynomial.C (A 1 0 * A 2 1) +
          Polynomial.C (A 2 0) * (Polynomial.X - Polynomial.C (A 1 1))) := by
  rw [charpoly, det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), map_mul]
  ring

private lemma pair_map_star (a b : ℝ) :
    ({((a : ℂ) + (b : ℂ) * Complex.I), (a : ℂ) - (b : ℂ) * Complex.I} : Multiset ℂ).map star =
      {((a : ℂ) + (b : ℂ) * Complex.I), (a : ℂ) - (b : ℂ) * Complex.I} := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  have hs1 : star ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℂ) - (b : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  have hs2 : star ((a : ℂ) - (b : ℂ) * Complex.I) = (a : ℂ) + (b : ℂ) * Complex.I := by
    simp
  rw [hs1, hs2]
  exact Multiset.cons_swap _ _ 0

private lemma roots_quad_neg_one_pm_I :
    (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X + Polynomial.C 2).roots =
      {(-1 + Complex.I : ℂ), -1 - Complex.I} := by
  have hI2 : (Polynomial.C Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h2 : Polynomial.C (2 : ℂ) = 2 := map_ofNat _ 2
  have hsub : (Polynomial.X - (-1 + Polynomial.C Complex.I)) *
      (Polynomial.X - (-1 - Polynomial.C Complex.I)) =
      Polynomial.X ^ 2 + 2 * Polynomial.X + (1 - (Polynomial.C Complex.I) ^ 2) := by ring
  have hfac : Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X + Polynomial.C 2 =
      (Polynomial.X - Polynomial.C (-1 + Complex.I)) *
        (Polynomial.X - Polynomial.C (-1 - Complex.I)) := by
    rw [h2, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1, hsub, hI2]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

/-- **Concrete `Fin 3` complex Suleimanova and SJC witness**: for `S = {-1 + i, -1 - i}` in
`suleimanovaSector`, `lam₁ = 4`, and `ω = ![1, 1, 0]`, `B = [[0, 1, 1], [2, 0, 0], [0, 2, 0]]` has
`IsConstRowSum B 2` and spectrum `{2, -1 + i, -1 - i}`, and `A = B + 1 ωᵀ` satisfies
`ω j ≤ A i j`, `A i i = ω i`, and spectrum `{4, -1 + i, -1 - i}`. -/
theorem suleimanova_fin_three_witness :
    let S : Multiset ℂ := {(-1 + Complex.I : ℂ), -1 - Complex.I}
    let B : Matrix (Fin 3) (Fin 3) ℝ := of ![![0, 1, 1], ![2, 0, 0], ![0, 2, 0]]
    let ω : Fin 3 → ℝ := ![1, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := B + vecMulVec (fun _ ↦ 1) ω
    S.map star = S ∧ (∀ z ∈ S, z ∈ suleimanovaSector) ∧
      (∀ i j, 0 ≤ B i j) ∧ (∀ i, B i i = 0) ∧ IsConstRowSum B 2 ∧
      (B.map Complex.ofReal).charpoly.roots = (2 : ℂ) ::ₘ S ∧
      (∀ i j, ω j ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
      (A.map Complex.ofReal).charpoly.roots = (4 : ℂ) ::ₘ S := by
  intro S B ω A
  have hstar : S.map star = S := by simpa [S] using pair_map_star (-1) 1
  have hsec : ∀ z ∈ S, z ∈ suleimanovaSector := fun z hz ↦ by
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [mem_suleimanovaSector_iff]
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B]
  have hBdiag : ∀ i, B i i = 0 := fun i ↦ by fin_cases i <;> rfl
  have hBrow : IsConstRowSum B 2 := fun i ↦ by
    fin_cases i <;> simp [B, Fin.sum_univ_three, one_add_one_eq_two]
  have hBchar : B.charpoly =
      (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) := by
    rw [charpoly_fin_three_eq]; simp [B, map_ofNat]; ring
  have hBroots : (B.map Complex.ofReal).charpoly.roots = (2 : ℂ) ::ₘ S := by
    rw [charpoly_map_ofReal, hBchar]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofReal_ofNat]
    have hm : (Polynomial.X - Polynomial.C (2 : ℂ)) *
        (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ≠ 0 := by
      refine mul_ne_zero (Polynomial.X_sub_C_ne_zero _) fun h0 ↦ ?_
      have hdeg := congrArg Polynomial.natDegree h0
      have hd : (Polynomial.X ^ 2 + Polynomial.C (2 : ℂ) * Polynomial.X +
          Polynomial.C 2).natDegree = 2 := by compute_degree!
      simp [hd] at hdeg
    rw [Polynomial.roots_mul hm, Polynomial.roots_X_sub_C, roots_quad_neg_one_pm_I,
      Multiset.singleton_add]
  have hAroots : (A.map Complex.ofReal).charpoly.roots = (4 : ℂ) ::ₘ S := by
    have hv_ne : (fun _ : Fin 3 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hbr := brauer_charpoly_roots_map_ofReal_eq_cons B (fun _ ↦ 1) 2 ω hv_ne
      hBrow.mulVec_one hBroots
    have hdot : ((2 : ℝ) + (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ ω : ℂ) = 4 := by
      simpa using congrArg Complex.ofReal (show (2 : ℝ) + (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ ω = 4 by
        simp [ω, dotProduct, Fin.sum_univ_three]; norm_num)
    rwa [hdot] at hbr
  refine ⟨hstar, hsec, hBnn, hBdiag, hBrow, hBroots, fun i j ↦ ?_, fun i ↦ ?_, hAroots⟩
  · simpa [A, vecMulVec_apply] using add_le_add (hBnn i j) (le_refl (ω j))
  · simp [A, vecMulVec_apply, hBdiag i]

/-- **Concrete `Fin 4` mixed real-and-complex Suleimanova witness**: for
`S = {-1, -1 + i, -1 - i}` in `suleimanovaSector`, `lam₁ = 5`, and `ω = ![1, 1, 0, 0]`, there
exists a `4 × 4` nonnegative matrix `A` with `ω j ≤ A i j`, `A i i = ω i`, and exact complex
spectrum `{5, -1, -1 + i, -1 - i}`. -/
theorem suleimanova_fin_four_witness :
    let S : Multiset ℂ := {(-1 : ℂ), -1 + Complex.I, -1 - Complex.I}
    let ω : Fin 4 → ℝ := ![1, 1, 0, 0]
    S.map star = S ∧ (∀ z ∈ S, z ∈ suleimanovaSector) ∧
      (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = (5 : ℝ) + S.sum.re ∧
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ i j, 0 ≤ A i j) ∧ (∀ i j, ω j ≤ A i j) ∧ (∀ i, A i i = ω i) ∧
          (A.map Complex.ofReal).charpoly.roots = (5 : ℂ) ::ₘ S := by
  intro S ω
  have hstar : S.map star = S := by
    have h1 : S = (-1 : ℂ) ::ₘ {(-1 + Complex.I : ℂ), -1 - Complex.I} := rfl
    rw [h1, Multiset.map_cons, show star (-1 : ℂ) = -1 by simp]
    congr 1; simpa using pair_map_star (-1) 1
  have hsec : ∀ z ∈ S, z ∈ suleimanovaSector := fun z hz ↦ by
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [mem_suleimanovaSector_iff]
  have hωnn : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hωsum : ∑ i, ω i = (5 : ℝ) + S.sum.re := by
    have hSre : S.sum.re = -3 := by
      simp only [S, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Complex.add_re, Complex.neg_re, Complex.one_re, Complex.sub_re, Complex.I_re]
      norm_num
    rw [hSre, Fin.sum_univ_four]; norm_num [ω]
  exact ⟨hstar, hsec, hωnn, hωsum,
    exists_nonneg_diag_and_col_ge_of_suleimanova (by simp [S]) hstar hsec hωnn hωsum⟩

/-- **Sharpness counterexample for the trace condition in Suleimanova's theorem**: for
`S = {-1 + i, -1 - i}` in `suleimanovaSector`, taking `lam₁ = 1` violates `0 ≤ lam₁ + S.sum.re`
(`1 - 2 = -1 < 0`), and indeed `IsNonnegSpectrum (n := 3) ((1 : ℂ) ::ₘ S)` fails. -/
theorem suleimanova_sharpness_trace_counterexample :
    let S : Multiset ℂ := {(-1 + Complex.I : ℂ), -1 - Complex.I}
    S.map star = S ∧ (∀ z ∈ S, z ∈ suleimanovaSector) ∧
      (1 : ℝ) + S.sum.re < 0 ∧ ¬ IsNonnegSpectrum (n := 3) ((1 : ℂ) ::ₘ S) := by
  intro S
  have hstar : S.map star = S := by simpa [S] using pair_map_star (-1) 1
  have hsec : ∀ z ∈ S, z ∈ suleimanovaSector := fun z hz ↦ by
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [mem_suleimanovaSector_iff]
  have hneg : (1 : ℝ) + S.sum.re < 0 := by simp [S]
  refine ⟨hstar, hsec, hneg, ?_⟩
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    isNonnegSpectrum_suleimanova_iff (by simp [S]) hstar hsec 1]
  exact not_le_of_gt hneg

/-- **Sharpness counterexample for the sector bound `|z.im| ≤ |z.re|` in Suleimanova's theorem**:
for `S = {-1 + 2i, -1 - 2i}` (`z.re = -1 ≤ 0`, `|z.im| = 2 > 1`) and `lam₁ = 2`, `(2 : ℂ) ::ₘ S`
satisfies conjugate symmetry and nonnegative trace `0`, yet fails `IsNonnegSpectrum` at order `3`
because `‖-1 + 2i‖ = √5 > 2`. -/
theorem suleimanova_sharpness_sector_counterexample :
    let S : Multiset ℂ := {(-1 + 2 * Complex.I : ℂ), -1 - 2 * Complex.I}
    S.map star = S ∧ (∀ z ∈ S, z.re ≤ 0) ∧ (0 : ℝ) ≤ (2 : ℝ) + S.sum.re ∧
      ¬ IsNonnegSpectrum (n := 3) ((2 : ℂ) ::ₘ S) := by
  intro S
  have hstar : S.map star = S := by simpa [S] using pair_map_star (-1) 2
  have hre : ∀ z ∈ S, z.re ≤ 0 := fun z hz ↦ by
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  have htr : (0 : ℝ) ≤ (2 : ℝ) + S.sum.re := by simp [S]; norm_num
  refine ⟨hstar, hre, htr, fun hspec ↦ ?_⟩
  obtain ⟨ρ, -, hρmem, hρdom⟩ := hspec.exists_perron_mem (by omega)
  have hρ_eq : ρ = 2 := by
    simp only [S, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hρmem
    rcases hρmem with h | h | h
    · exact Complex.ofReal_injective h
    · exfalso; have him := congrArg Complex.im h; norm_num at him
    · exfalso; have him := congrArg Complex.im h; norm_num at him
  have hbd := hρdom (-1 + 2 * Complex.I : ℂ) (by simp [S])
  rw [hρ_eq] at hbd
  have hsq : ‖(-1 + 2 * Complex.I : ℂ)‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (-1 + 2 * Complex.I : ℂ)]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  norm_num at hsq

end Witnesses

end Matrix
