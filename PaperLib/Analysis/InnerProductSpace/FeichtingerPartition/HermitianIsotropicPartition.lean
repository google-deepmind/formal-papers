/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.MixedCharPoly
public import PaperLib.Analysis.Matrix.SpectralPartition.Basic

import PaperLib.Analysis.Matrix.SpectralPartition.BarrierBound
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Complex Isotropic Spectral Partition and Hermitian Contraction Paving

Applies the multivariate real-stability barrier method
(`MvPolynomial.IsRealAboveRoots.sub_pderiv_shift`) to complex positive-semidefinite outer-product
sums `det(∑_i z_i B_i)` (`PaperLib.Matrix.detSumPolyC`, `PaperLib.Matrix.detSumPolyRe`), proving
complex Hermitian versions of Marcus–Spielman–Srivastava (2015) Theorem 1.4 and Corollary 1.5
together with Gram-complement quadratic-form paving for Hermitian contractions `0 ≤ T ≤ 1`:

1. **Complex determinant sum pencil (`PaperLib.Matrix.detSumPolyC`,
   `PaperLib.Matrix.detSumPolyRe`, `PaperLib.Matrix.mixedCharPolyRe_eval_eq_prodOneSubPDeriv`)**:
   links `(mixedCharPolyRe B).eval b` to
   `(prodOneSubPDeriv (finRange m) (detSumPolyRe m B)).eval (fun _ ↦ b)` when `∑ i, B i = 1`,
   establishes upper half-plane stability, and computes the diagonal barrier ratio
   `((B i).trace).re / t`.
2. **Complex MSS Theorem 1.4 (`PaperLib.Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq_complex`)**:
   realizes a positive-probability selection `x` with
   `∑_i v_i(x_i) v_i(x_i)ᴴ ≤ (1 + √ε)^2 • 1`.
3. **Complex MSS Corollary 1.5
   (`PaperLib.Matrix.exists_partition_sumVecMulVec_le_of_isotropic_complex`)**: partitions any
   finite isotropic complex family `sumVecMulVec v = 1` with `‖v_i‖_2^2 ≤ α` into `r` cells each
   bounded in Loewner order by `(1 / √r + √α)^2 • 1`.
4. **Hermitian contraction quadratic-form paving
   (`PaperLib.Matrix.exists_partition_quadForm_le_of_posSemidef_le_one`)**: factors `0 ≤ T ≤ 1` as
   `T = Bᴴ * B`, completes `1 - B * Bᴴ = Kᴴ * K` via two `1 / √2`-scaled copies to an isotropic
   family of norm `≤ α` (`1 / 2 ≤ α`), and deduces coordinate-submatrix quadratic-form bounds
   `(star z ⬝ᵥ T *ᵥ z).re ≤ (1 / √r + √α)^2 * ∑_s ‖z_s‖^2`.

## Main definitions

* `PaperLib.Matrix.detSumPolyC`: complex determinant sum polynomial `det(∑_{i < m} z_i B_i)`.
* `PaperLib.Matrix.detSumPolyRe`: real-projected determinant sum polynomial.

## Main results

* `PaperLib.Matrix.detSumPolyC_def`, `PaperLib.Matrix.eval_detSumPolyRe`,
  `PaperLib.Matrix.mixedCharPolyRe_eval_eq_prodOneSubPDeriv`.
* `PaperLib.Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq_complex`,
  `PaperLib.Matrix.exists_partition_sumVecMulVec_le_of_isotropic_complex`,
  `PaperLib.Matrix.exists_bipartition_sumVecMulVec_le_of_isotropic_complex`.
* `PaperLib.Matrix.exists_partition_quadForm_le_of_posSemidef_le_one`.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) 182 (2015), no. 1, 327–350,
  DOI 10.4007/annals.2015.182.1.8.
* N. Weaver, *The Kadison–Singer problem in discrepancy theory*, Discrete Math. 278 (2004),
  no. 1–3, 227–239, DOI 10.1016/s0012-365x(03)00253-x.
* M. Bownik, P. Casazza, A. W. Marcus, D. Speegle, *Improved bounds in Weaver and Feichtinger
  conjectures*, J. Reine Angew. Math. 749 (2019), 267–293, DOI 10.1515/crelle-2016-0032.
* P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Springer, 1982,
  DOI 10.1007/978-1-4684-9330-6.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI 10.1007/978-1-4757-3828-5.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder Polynomial
open _root_.Matrix _root_.Polynomial PaperLib.Polynomial

namespace PaperLib.Matrix

/-! ### 1. Real-Part Multivariate Projection and Quadratic-Form Helpers -/

section Helpers

private noncomputable def reMvPoly {σ : Type*} (F : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ m ∈ F.support, MvPolynomial.monomial m (F.coeff m).re

private lemma coeff_reMvPoly {σ : Type*} (F : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (reMvPoly F).coeff m = (F.coeff m).re := by
  classical
  rw [reMvPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ F.support
  · simp [hm]
  · rw [Finset.sum_eq_zero fun n hn ↦ by
        split_ifs with h
        · exact False.elim (hm (h ▸ hn))
        · rfl,
      MvPolynomial.notMem_support_iff.mp hm, Complex.zero_re]

private lemma map_ofReal_reMvPoly_of_map_conj {σ : Type*} {F : MvPolynomial σ ℂ}
    (hF : MvPolynomial.map (starRingEnd ℂ) F = F) :
    (reMvPoly F).map (algebraMap ℝ ℂ) = F := by
  ext m
  have hm := congrArg (fun P : MvPolynomial σ ℂ ↦ P.coeff m) hF
  rw [MvPolynomial.coeff_map] at hm
  have him : (F.coeff m).im = 0 := Complex.conj_eq_iff_im.mp hm
  rw [MvPolynomial.coeff_map, coeff_reMvPoly]
  exact Complex.ext rfl him.symm

private lemma eval_map_ofReal_mv {σ : Type*} (P : MvPolynomial σ ℝ) (y : σ → ℝ) :
    MvPolynomial.eval (fun i ↦ (y i : ℂ)) (P.map (algebraMap ℝ ℂ)) = ((P.eval y : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_map_ofReal_poly (q : ℝ[X]) (b : ℝ) :
    (q.map (algebraMap ℝ ℂ)).eval (b : ℂ) = ((q.eval b : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial n r => simp [Polynomial.eval_monomial]

private lemma prodOneSubPDeriv_map_mv {α R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : List α) (f : MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv l (MvPolynomial.map φ f) =
      MvPolynomial.map φ (MvPolynomial.prodOneSubPDeriv l f) := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons a t ih =>
    simp only [MvPolynomial.prodOneSubPDeriv_cons, ih, MvPolynomial.pderiv_map, map_sub]

private lemma im_star_dotProduct_mulVec_complex' {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) (x : d → ℂ) :
    (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    calc star (star x ⬝ᵥ M *ᵥ x)
        = star (M *ᵥ x) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = star x ⬝ᵥ Mᴴ *ᵥ x := by rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ M *ᵥ x := by rw [hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma posSemidef_complex_iff_re {d : Type*} [Fintype d] {M : Matrix d d ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : d → ℂ, 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ (Complex.nonneg_iff.mp (h x)).1⟩,
    fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ Complex.nonneg_iff.mpr ⟨h x, ?_⟩⟩⟩
  exact (im_star_dotProduct_mulVec_complex' hM x).symm

private lemma matrix_complex_le_iff_re {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : d → ℂ, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.le_iff, posSemidef_complex_iff_re]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x

private lemma isHermitian_real_smul_one_complex {d : Type*} [DecidableEq d] (r : ℝ) :
    (r • (1 : Matrix d d ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.isHermitian_one.eq]

private lemma re_star_dotProduct_vecMulVec_star (d : Type*) [Fintype d] (u y : d → ℂ) :
    (star y ⬝ᵥ (Matrix.vecMulVec u (star u)) *ᵥ y).re = ‖star u ⬝ᵥ y‖ ^ 2 := by
  have hmul : (Matrix.vecMulVec u (star u)) *ᵥ y = (star u ⬝ᵥ y) • u := by
    ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdot : star y ⬝ᵥ u = star (star u ⬝ᵥ y) := by
    simp [dotProduct, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul, hdot, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, ← Complex.sq_norm]

private lemma re_star_dotProduct_self_eq_sum_norm_sq {S : Type*} [Fintype S] (z : S → ℂ) :
    (star z ⬝ᵥ z).re = ∑ s : S, ‖z s‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]

end Helpers

/-! ### 2. Complex Determinant Sum Pencil and Diagonal Barrier Bound -/

section DetSumBarrier

/-- Complex determinant sum polynomial `det(∑_{i < m} z_i B_i)` in `MvPolynomial (Fin m) ℂ`. -/
noncomputable def detSumPolyC {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℂ) : MvPolynomial (Fin m) ℂ :=
  (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C).det

/-- Definitional unfolding of `Matrix.detSumPolyC`. -/
theorem detSumPolyC_def {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℂ) :
    detSumPolyC m B =
      (∑ i : Fin m,
        (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C).det := by
  rfl

/-- Real-projected determinant sum polynomial `reMvPoly (detSumPolyC m B)` in
`MvPolynomial (Fin m) ℝ`. -/
noncomputable def detSumPolyRe {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℂ) : MvPolynomial (Fin m) ℝ :=
  reMvPoly (detSumPolyC m B)

/-- Definitional unfolding of `Matrix.detSumPolyRe`. -/
private lemma detSumPolyRe_def {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℂ) :
    detSumPolyRe m B = reMvPoly (detSumPolyC m B) := rfl

private lemma map_ofReal_detSumPolyRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (detSumPolyRe m B).map (algebraMap ℝ ℂ) = detSumPolyC m B := by
  refine map_ofReal_reMvPoly_of_map_conj ?_
  let H : Matrix d d (MvPolynomial (Fin m) ℂ) :=
    ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C
  change MvPolynomial.map (starRingEnd ℂ) H.det = H.det
  rw [RingHom.map_det]
  have htr : (MvPolynomial.map (starRingEnd ℂ)).mapMatrix H = Hᵀ := by
    ext a b
    have hBab (i : Fin m) : starRingEnd ℂ (B i a b) = B i b a := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hB i).eq b) a
    simp [H, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, hBab]
  rw [htr, Matrix.det_transpose]

/-- Evaluating `detSumPolyRe m B` at `y : Fin m → ℝ` for Hermitian matrices `B i` yields the real
part of `(∑ i, y i • B i).det`. -/
theorem eval_detSumPolyRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian) (y : Fin m → ℝ) :
    (detSumPolyRe m B).eval y = ((∑ i : Fin m, y i • B i).det).re := by
  have hmap : (((detSumPolyRe m B).eval y : ℝ) : ℂ) =
      MvPolynomial.eval (fun i ↦ (y i : ℂ)) ((detSumPolyRe m B).map (algebraMap ℝ ℂ)) :=
    (eval_map_ofReal_mv (detSumPolyRe m B) y).symm
  rw [map_ofReal_detSumPolyRe hB] at hmap
  let ev := MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i : Fin m ↦ (y i : ℂ))
  have hevC : MvPolynomial.eval (fun i ↦ (y i : ℂ)) (detSumPolyC m B) =
      (∑ i : Fin m, y i • B i).det := by
    rw [detSumPolyC]
    change ev _ = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp [ev, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul]
  rw [hevC] at hmap
  exact (congrArg Complex.re hmap).symm ▸ Complex.ofReal_re _

/-- Under the isotropy identity `∑ i, B i = 1` for Hermitian matrices `B i`, evaluating
`mixedCharPolyRe B` at `b : ℝ` equals evaluating `∏_{i < m} (1 - ∂_{z_i}) (detSumPolyRe m B)`
along the diagonal `fun _ ↦ b`. -/
theorem mixedCharPolyRe_eval_eq_prodOneSubPDeriv {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian)
    (hsum : ∑ i : Fin m, B i = 1) (b : ℝ) :
    (mixedCharPolyRe B).eval b =
      (MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyRe m B)).eval (fun _ ↦ b) := by
  let sh : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Option (Fin m)) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ MvPolynomial.X none + MvPolynomial.X (some i))
  have hpderiv_sh (i : Fin m) (F : MvPolynomial (Fin m) ℂ) :
      MvPolynomial.pderiv (some i) (sh F) = sh (MvPolynomial.pderiv i F) := by
    induction F using MvPolynomial.induction_on with
    | C r => simp [sh]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f k hf =>
      rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf]
      have hshX : sh (MvPolynomial.X k) = MvPolynomial.X none + MvPolynomial.X (some k) :=
        MvPolynomial.eval₂Hom_X' _ _ k
      rw [hshX]
      by_cases hki : k = i
      · subst hki
        have hne : (none : Option (Fin m)) ≠ some k := by simp
        simp [MvPolynomial.pderiv_X_of_ne hne]
      · have hne1 : (none : Option (Fin m)) ≠ some i := by simp
        have hne2 : some k ≠ some i := fun h ↦ hki (Option.some.inj h)
        simp [MvPolynomial.pderiv_X_of_ne hne1, MvPolynomial.pderiv_X_of_ne hne2,
          MvPolynomial.pderiv_X_of_ne hki]
  have hprod_sh (l : List (Fin m)) (F : MvPolynomial (Fin m) ℂ) :
      MvPolynomial.prodOneSubPDeriv (l.map some) (sh F) =
        sh (MvPolynomial.prodOneSubPDeriv l F) := by
    induction l with
    | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
    | cons i t ih =>
      simp only [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, ih, map_sub, hpderiv_sh]
  have hsh_det : sh (detSumPolyC m B) = detPencilPolyC m 0 B := by
    rw [detSumPolyC, detPencilPolyC_def, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    have hsum_ab : ∑ i : Fin m, B i a b = (1 : Matrix d d ℂ) a b := by
      rw [← hsum, Matrix.sum_apply]
    simp only [sh, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.add_apply, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    rw [← map_sum, hsum_ab, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  have hevC : (mixedCharPolyShiftC 0 B).eval (b : ℂ) =
      MvPolynomial.eval (fun _ ↦ (b : ℂ))
        (MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyC m B)) := by
    rw [mixedCharPolyShiftC_def, ← hsh_det, hprod_sh]
    let Q := MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyC m B)
    change (Polynomial.evalRingHom (b : ℂ))
        (MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) (sh Q)) =
      Q.eval (fun _ ↦ (b : ℂ))
    induction Q using MvPolynomial.induction_on with
    | C r => simp [sh]
    | add f g hf hg => rw [map_add, MvPolynomial.eval₂_add, map_add, hf, hg, map_add]
    | mul_X f i hf =>
      rw [map_mul, MvPolynomial.eval₂_mul, map_mul, hf]
      have hshX : sh (MvPolynomial.X i) = MvPolynomial.X none + MvPolynomial.X (some i) :=
        MvPolynomial.eval₂Hom_X' _ _ i
      rw [hshX, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, map_add,
        map_mul, MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some, Pi.zero_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_zero, add_zero]
  have hcast : (((mixedCharPolyRe B).eval b : ℝ) : ℂ) =
      (((MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyRe m B)).eval
        (fun _ ↦ b) : ℝ) : ℂ) := by
    have hlhs : (((mixedCharPolyRe B).eval b : ℝ) : ℂ) =
        (mixedCharPolyShiftC 0 B).eval (b : ℂ) := by
      rw [mixedCharPolyRe_def, ← eval_map_ofReal_poly,
        map_ofReal_mixedCharPolyShiftRe Matrix.isHermitian_zero hB]
    let P := MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyRe m B)
    have hrhs : ((P.eval (fun _ ↦ b) : ℝ) : ℂ) =
        MvPolynomial.eval (fun _ ↦ (b : ℂ))
          (MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyC m B)) := by
      have hPmap : P.map (algebraMap ℝ ℂ) =
          MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPolyC m B) := by
        dsimp [P]
        rw [← prodOneSubPDeriv_map_mv, map_ofReal_detSumPolyRe hB]
      rw [← hPmap, eval_map_ofReal_mv]
    exact hlhs.trans (hevC.trans hrhs.symm)
  exact Complex.ofReal_injective hcast

private lemma isHalfPlaneStable_detSumPolyC {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).PosSemidef)
    (hsum : ∑ i : Fin m, B i = 1) :
    (detSumPolyC m B).IsHalfPlaneStable := by
  rw [MvPolynomial.isHalfPlaneStable_iff_forall]
  intro z hz heval
  let M : Matrix d d ℂ := ∑ i : Fin m, z i • B i
  have hdet : M.det = 0 := by
    let ev := MvPolynomial.eval₂Hom (RingHom.id ℂ) z
    have hmap : MvPolynomial.eval z (detSumPolyC m B) = M.det := by
      rw [detSumPolyC]
      change ev _ = M.det
      rw [RingHom.map_det]
      refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
      simp [ev, M, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    rwa [hmap] at heval
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : star v ⬝ᵥ M *ᵥ v = 0 := by rw [hv_ker, dotProduct_zero]
  have him := congrArg Complex.im hq
  rw [show star v ⬝ᵥ M *ᵥ v = ∑ i : Fin m, z i * (star v ⬝ᵥ B i *ᵥ v) by
    simp only [M, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul],
    Complex.im_sum, Complex.zero_im] at him
  have hB_im (i : Fin m) := im_star_dotProduct_mulVec_complex' (hB i).isHermitian v
  have hB_re (i : Fin m) := (hB i).re_dotProduct_nonneg v
  have him_prod (i : Fin m) :
      (z i * (star v ⬝ᵥ B i *ᵥ v)).im = (z i).im * (star v ⬝ᵥ B i *ᵥ v).re := by
    rw [Complex.mul_im, hB_im i, mul_zero, zero_add]
  simp_rw [him_prod] at him
  have hsum_pos : 0 < ∑ i : Fin m, (z i).im * (star v ⬝ᵥ B i *ᵥ v).re := by
    have hsum_re : ∑ i : Fin m, (star v ⬝ᵥ B i *ᵥ v).re = (star v ⬝ᵥ v).re := by
      rw [← Complex.re_sum]
      congr 1
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
    have hvv_pos : 0 < (star v ⬝ᵥ v).re := by
      have hne : ∃ a : d, v a ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (_root_.funext h)
      obtain ⟨a₀, ha₀⟩ := hne
      have hre : (star v ⬝ᵥ v).re = ∑ a : d, Complex.normSq (v a) := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hre]
      exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
    have hex : ∃ i : Fin m, 0 < (star v ⬝ᵥ B i *ᵥ v).re := by
      by_contra! hle
      have h0 : ∑ i : Fin m, (star v ⬝ᵥ B i *ᵥ v).re = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hB_re i)
      linarith [hsum_re, hvv_pos]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hz i).le (hB_re i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hz i₀) hi₀⟩
  linarith

private lemma isRealAboveRoots_detSumPolyRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).PosSemidef)
    (hsum : ∑ i : Fin m, B i = 1) {t : ℝ} (ht : 0 < t) :
    (detSumPolyRe m B).IsRealAboveRoots (fun _ ↦ t) := by
  have hBh : ∀ i, (B i).IsHermitian := fun i ↦ (hB i).isHermitian
  have hpos_of_ge : ∀ y : Fin m → ℝ, (∀ i, t ≤ y i) → 0 < (detSumPolyRe m B).eval y := by
    intro y hy
    rw [eval_detSumPolyRe hBh]
    have hlo : t • (1 : Matrix d d ℂ) ≤ ∑ i : Fin m, y i • B i := by
      rw [Matrix.le_iff]
      have hdiff : (∑ i : Fin m, y i • B i) - t • (1 : Matrix d d ℂ) =
          ∑ i : Fin m, (y i - t) • B i := by
        rw [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (y i) t (B i)).symm
      rw [hdiff]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun i _ ↦ (hB i).smul (sub_nonneg.mpr (hy i))
    have hpd : (∑ i : Fin m, y i • B i).PosDef := by
      rw [← add_sub_cancel (t • (1 : Matrix d d ℂ)) (∑ i : Fin m, y i • B i)]
      exact (Matrix.PosDef.one.smul ht).add_posSemidef (Matrix.le_iff.mp hlo)
    have hcast_prod (f : d → ℝ) : (∏ j : d, (RCLike.ofReal (f j) : ℂ)).re = ∏ j : d, f j := by
      have hp : (∏ j : d, (RCLike.ofReal (f j) : ℂ)) = ((∏ j : d, f j : ℝ) : ℂ) := by simp
      rw [hp, Complex.ofReal_re]
    rw [hpd.isHermitian.det_eq_prod_eigenvalues, hcast_prod]
    exact Finset.prod_pos fun j _ ↦ hpd.eigenvalues_pos j
  rw [MvPolynomial.isRealAboveRoots_iff, map_ofReal_detSumPolyRe hBh]
  exact ⟨isHalfPlaneStable_detSumPolyC hB hsum, hpos_of_ge _ (fun _ ↦ le_rfl),
    fun y hy ↦ (hpos_of_ge y hy).ne'⟩

private lemma coeff_one_prod_C_add_C_mul_X_complex {d : Type*} (s : Finset d) (t : ℂ)
    (f : d → ℂ) :
    (∏ a ∈ s, (Polynomial.C t + Polynomial.C (f a) * Polynomial.X : ℂ[X])).coeff 1 =
      (∑ a ∈ s, f a) * t ^ (s.card - 1) ∧
    (∏ a ∈ s, (Polynomial.C t + Polynomial.C (f a) * Polynomial.X : ℂ[X])).coeff 0 =
      t ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ b ∈ s, (Polynomial.C t + Polynomial.C (f b) * Polynomial.X : ℂ[X])
    have hc1 : ((Polynomial.C t + Polynomial.C (f a) * Polynomial.X) * P).coeff 1 =
        (f a + ∑ b ∈ s, f b) * t ^ s.card := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih.1, ih.2]
      by_cases hs : s.card = 0
      · rw [Finset.card_eq_zero.mp hs] at ih ⊢; simp
      · have hpow : t * t ^ (s.card - 1) = t ^ s.card := by
          conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
        calc t * ((∑ b ∈ s, f b) * t ^ (s.card - 1)) + f a * t ^ s.card
            = (∑ b ∈ s, f b) * (t * t ^ (s.card - 1)) + f a * t ^ s.card := by ring
          _ = (f a + ∑ b ∈ s, f b) * t ^ s.card := by rw [hpow]; ring
    have hc0 : ((Polynomial.C t + Polynomial.C (f a) * Polynomial.X) * P).coeff 0 =
        t ^ (s.card + 1) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih.2, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, add_zero, pow_succ']
    exact ⟨hc1, hc0⟩

private lemma coeff_one_det_smul_one_add_X_smul {d : Type*} [Fintype d] [DecidableEq d]
    (t : ℂ) (A : Matrix d d ℂ) :
    (((t • (1 : Matrix d d ℂ)).map Polynomial.C +
        (Polynomial.X : ℂ[X]) • A.map Polynomial.C).det).coeff 1 =
      A.trace * t ^ (Fintype.card d - 1) := by
  let Mpoly : Matrix d d ℂ[X] :=
    (t • (1 : Matrix d d ℂ)).map Polynomial.C + (Polynomial.X : ℂ[X]) • A.map Polynomial.C
  change Mpoly.det.coeff 1 = A.trace * t ^ (Fintype.card d - 1)
  rw [Matrix.det_apply', Polynomial.finsetSum_coeff]
  have hdiag (σ : Equiv.Perm d) (hσ : σ ≠ 1) :
      (((Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ r : d, Mpoly (σ r) r).coeff 1 = 0 := by
    have hne_id : ∃ r₁ : d, σ r₁ ≠ r₁ := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨r₁, hr₁⟩ := hne_id
    have hr₁₂ : r₁ ≠ σ r₁ := hr₁.symm
    have hσ₂ : σ (σ r₁) ≠ σ r₁ := fun heq ↦ hr₁ (σ.injective heq)
    have hm1 : r₁ ∈ (Finset.univ : Finset d) := Finset.mem_univ r₁
    have hm2 : σ r₁ ∈ (Finset.univ : Finset d).erase r₁ :=
      Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ _⟩
    have hsplit : ∏ r : d, Mpoly (σ r) r =
        (Polynomial.X * Polynomial.C (A (σ r₁) r₁)) *
          (Polynomial.X * Polynomial.C (A (σ (σ r₁)) (σ r₁))) *
          ∏ r ∈ (Finset.univ.erase r₁).erase (σ r₁), Mpoly (σ r) r := by
      rw [← Finset.mul_prod_erase _ _ hm1, ← Finset.mul_prod_erase _ _ hm2]
      have h1 : Mpoly (σ r₁) r₁ = Polynomial.X * Polynomial.C (A (σ r₁) r₁) := by simp [Mpoly, hr₁]
      have h2 : Mpoly (σ (σ r₁)) (σ r₁) = Polynomial.X * Polynomial.C (A (σ (σ r₁)) (σ r₁)) := by
        simp [Mpoly, hσ₂]
      rw [h1, h2]; ring
    rw [← map_intCast (Polynomial.C : ℂ →+* ℂ[X]), Polynomial.coeff_C_mul, hsplit,
      show (Polynomial.X * Polynomial.C (A (σ r₁) r₁)) *
          (Polynomial.X * Polynomial.C (A (σ (σ r₁)) (σ r₁))) *
          ∏ r ∈ (Finset.univ.erase r₁).erase (σ r₁), Mpoly (σ r) r =
        Polynomial.X ^ 2 * (Polynomial.C (A (σ r₁) r₁ * A (σ (σ r₁)) (σ r₁)) *
          ∏ r ∈ (Finset.univ.erase r₁).erase (σ r₁), Mpoly (σ r) r) by
        rw [sq, map_mul]; ring,
      Polynomial.coeff_X_pow_mul']
    simp
  rw [Finset.sum_eq_single (1 : Equiv.Perm d) (fun σ _ hσ ↦ hdiag σ hσ)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
  have hterm : ∏ r : d, Mpoly r r =
      ∏ r : d, (Polynomial.C t + Polynomial.C (A r r) * Polynomial.X) :=
    Finset.prod_congr rfl fun r _ ↦ by simp [Mpoly]
  rw [hterm, (coeff_one_prod_C_add_C_mul_X_complex Finset.univ t (fun r ↦ A r r)).1,
    Finset.card_univ]
  rfl

private lemma barrierRatio_detSumPolyRe_diag {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian)
    (hsum : ∑ i : Fin m, B i = 1) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    MvPolynomial.barrierRatio (detSumPolyRe m B) i (fun _ ↦ t) = ((B i).trace).re / t := by
  let Mpoly : Matrix d d ℂ[X] :=
    ((t : ℂ) • (1 : Matrix d d ℂ)).map Polynomial.C + (Polynomial.X : ℂ[X]) • (B i).map Polynomial.C
  have huniv :
      (MvPolynomial.univarCoordShift (detSumPolyRe m B) (fun _ ↦ t) i).map (algebraMap ℝ ℂ) =
        Mpoly.det := by
    have hmap_aeval (F : MvPolynomial (Fin m) ℝ) :
        (MvPolynomial.univarCoordShift F (fun _ ↦ t) i).map (algebraMap ℝ ℂ) =
          MvPolynomial.eval₂Hom (Polynomial.C : ℂ →+* ℂ[X])
            (Function.update (fun _ ↦ Polynomial.C (t : ℂ)) i
              (Polynomial.C (t : ℂ) + Polynomial.X))
            (F.map (algebraMap ℝ ℂ)) := by
      rw [MvPolynomial.univarCoordShift_def]
      induction F using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p k hp =>
        rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
        congr 1
        rw [MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
        by_cases hki : k = i <;> simp [hki]
    rw [hmap_aeval, map_ofReal_detSumPolyRe hB, detSumPolyC, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    have hsum_ab : ∑ k : Fin m, B k a b = (1 : Matrix d d ℂ) a b := by
      rw [← hsum, Matrix.sum_apply]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
    have hupd (k : Fin m) :
        MvPolynomial.eval₂Hom Polynomial.C
            (Function.update (fun _ ↦ Polynomial.C (t : ℂ)) i
              (Polynomial.C (t : ℂ) + Polynomial.X))
            (((MvPolynomial.X k : MvPolynomial (Fin m) ℂ) • (B k).map MvPolynomial.C) a b) =
          Polynomial.C (t : ℂ) * Polynomial.C (B k a b) +
            (if k = i then Polynomial.X * Polynomial.C (B k a b) else 0) := by
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_C]
      by_cases hki : k = i
      · subst hki; simp; ring
      · simp [hki]
    simp_rw [hupd, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_sum, hsum_ab]
    by_cases hab : a = b <;> simp [Mpoly, hab, Matrix.add_apply, Matrix.one_apply]
  have hpderiv_eq : (MvPolynomial.pderiv i (detSumPolyRe m B)).eval (fun _ ↦ t) =
      ((B i).trace).re * t ^ (Fintype.card d - 1) := by
    have hev : (MvPolynomial.pderiv i (detSumPolyRe m B)).eval (fun _ ↦ t) =
        (MvPolynomial.univarCoordShift (detSumPolyRe m B) (fun _ ↦ t) i).derivative.eval 0 := by
      rw [← MvPolynomial.univarCoordShift_pderiv_self, MvPolynomial.eval_univarCoordShift]
      simp
    have hderiv0 (q : ℝ[X]) : q.derivative.eval 0 = q.coeff 1 := by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial n a =>
        rcases n with _ | _ | n <;> simp [Polynomial.eval_monomial, Polynomial.coeff_monomial]
    have hc_eq := congrArg (fun p : ℂ[X] ↦ (p.coeff 1).re) huniv
    rw [Polynomial.coeff_map, Complex.coe_algebraMap, Complex.ofReal_re,
      coeff_one_det_smul_one_add_X_smul (t : ℂ) (B i)] at hc_eq
    have hpow_re : ((B i).trace * (t : ℂ) ^ (Fintype.card d - 1)).re =
        ((B i).trace).re * t ^ (Fintype.card d - 1) := by
      have hp : ((t : ℂ) ^ (Fintype.card d - 1)) = ((t ^ (Fintype.card d - 1) : ℝ) : ℂ) := by
        simp
      rw [hp, mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [hev, hderiv0, hc_eq, hpow_re]
  have hev_t : (detSumPolyRe m B).eval (fun _ ↦ t) = t ^ Fintype.card d := by
    rw [eval_detSumPolyRe hB, ← Finset.smul_sum, hsum]
    have hsm : t • (1 : Matrix d d ℂ) = (t : ℂ) • (1 : Matrix d d ℂ) := by
      ext a b; simp [Complex.real_smul]
    rw [hsm, Matrix.det_smul, Matrix.det_one, mul_one]
    have hp : ((t : ℂ) ^ Fintype.card d) = ((t ^ Fintype.card d : ℝ) : ℂ) := by simp
    rw [hp, Complex.ofReal_re]
  rw [MvPolynomial.barrierRatio_def, hpderiv_eq, hev_t]
  have hd_pos : 1 ≤ Fintype.card d := Fintype.card_pos
  have hpow : t ^ Fintype.card d = t * t ^ (Fintype.card d - 1) := by
    conv_lhs => rw [show Fintype.card d = (Fintype.card d - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have ht0 : t ≠ 0 := ht.ne'
  have hp0 : t ^ (Fintype.card d - 1) ≠ 0 := pow_ne_zero _ ht0
  field_simp [ht0, hp0]

end DetSumBarrier

/-! ### 3. Complex MSS Theorem 1.4 and Corollary 1.5 -/

section IsotropicComplex

/-- **Complex Isotropic Rank-1 Sum Bound (MSS Theorem 1.4)**: if independent complex random
vectors `v i` have expected rank-1 outer-product sum `1` and expected squared Euclidean norm at
most `ε` in each coordinate, then some positive-probability realization satisfies
`∑ i, vecMulVec (v i (x i)) (star (v i (x i))) ≤ (1 + √ε) ^ 2 • 1`. -/
theorem exists_sumVecMulVec_le_one_add_sqrt_sq_complex
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℂ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hiso : ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a • Matrix.vecMulVec (v i a) (star (v i a)) = (1 : Matrix d d ℂ))
    (htr : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a * (star (v i a) ⬝ᵥ v i a).re ≤ ε) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℂ) := by
  let B : Fin m → Matrix d d ℂ :=
    fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a • Matrix.vecMulVec (v i a) (star (v i a))
  obtain ⟨x, hx_pos, hx_le⟩ :=
    exists_sumVecMulVec_le_maxRoot_mixedCharPolyRe_smul_one κ hκ v p hp_nn hp_sum
  rcases isEmpty_or_nonempty d with hd0 | hd_ne
  · refine ⟨x, hx_pos, ?_⟩
    have heq : ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) =
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℂ) := Matrix.ext fun a ↦ False.elim (hd0.false a)
    rw [heq]
  · have htr_B (i : Fin m) : ((B i).trace).re ≤ ε := by
      have hteq : ((B i).trace).re =
          ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a * (star (v i a) ⬝ᵥ v i a).re := by
        simp only [B, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.real_smul,
          Complex.re_ofReal_mul, Matrix.trace_vecMulVec, dotProduct_comm]
      exact hteq ▸ htr i
    have hε_pos : 0 < ε := by
      have hcard : (Fintype.card d : ℝ) ≤ ∑ _ : Fin m, ε := by
        calc (Fintype.card d : ℝ)
            = ((1 : Matrix d d ℂ).trace).re := by simp
          _ = ((∑ i : Fin m, B i).trace).re := by rw [← hiso]
          _ = ∑ i : Fin m, ((B i).trace).re := by rw [Matrix.trace_sum, Complex.re_sum]
          _ ≤ ∑ _ : Fin m, ε := Finset.sum_le_sum fun i _ ↦ htr_B i
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcard
      have hcard_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      by_contra! hε0
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hε0]
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    let δ : ℝ := 1 + Real.sqrt ε
    let t : ℝ := ε + Real.sqrt ε
    let φ : ℝ := Real.sqrt ε / (1 + Real.sqrt ε)
    have hδ_pos : 0 < δ := by positivity
    have ht_pos : 0 < t := by positivity
    have hφ_slack : φ + 1 / δ = 1 := by
      dsimp [φ, δ]; field_simp [hδ_pos.ne']; ring
    have hε_div_t : ε / t = φ := by
      dsimp [t, φ]
      have heq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε).symm
      calc ε / (ε + Real.sqrt ε)
          = (Real.sqrt ε * Real.sqrt ε) / (Real.sqrt ε * Real.sqrt ε + Real.sqrt ε) := by
            rw [← heq]
        _ = Real.sqrt ε / (1 + Real.sqrt ε) := by field_simp [hsq_pos.ne', hδ_pos.ne']; ring
    have htd_eq : t + δ = (1 + Real.sqrt ε) ^ 2 := by
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
      dsimp [t, δ]
      linarith [show (1 + Real.sqrt ε) ^ 2 = 1 + 2 * Real.sqrt ε + Real.sqrt ε ^ 2 by ring]
    have hB_psd (i : Fin m) : (B i).PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
        fun a _ ↦ (Matrix.posSemidef_vecMulVec_self_star (v i a)).smul (hp_nn i a)
    have hBh : ∀ i, (B i).IsHermitian := fun i ↦ (hB_psd i).isHermitian
    have hbase : (detSumPolyRe m B).IsRealAboveRoots (fun _ ↦ t) :=
      isRealAboveRoots_detSumPolyRe hB_psd hiso ht_pos
    have hbase_br (i : Fin m) : MvPolynomial.barrierRatio (detSumPolyRe m B) i (fun _ ↦ t) ≤ φ := by
      rw [barrierRatio_detSumPolyRe_diag hBh hiso ht_pos i, ← hε_div_t]
      exact div_le_div_of_nonneg_right (htr_B i) ht_pos.le
    have hind : ∀ l : List (Fin m), l.Nodup →
        let P := MvPolynomial.prodOneSubPDeriv l (detSumPolyRe m B)
        let z : Fin m → ℝ := fun k ↦ if k ∈ l then t + δ else t
        P.IsRealAboveRoots z ∧ ∀ i : Fin m, MvPolynomial.barrierRatio P i z ≤ φ := by
      intro l hl
      induction l with
      | nil => simpa using ⟨hbase, hbase_br⟩
      | cons a s ih =>
        obtain ⟨ha_not, hs_nd⟩ := List.nodup_cons.mp hl
        obtain ⟨hPs, hbrs⟩ := ih hs_nd
        let zs : Fin m → ℝ := fun k ↦ if k ∈ s then t + δ else t
        have hstep := hPs.sub_pderiv_shift a hδ_pos (by linarith [hbrs a, hφ_slack])
        have hz_eq : Function.update zs a (zs a + δ) = fun k ↦ if k ∈ a :: s then t + δ else t := by
          ext k
          by_cases hka : k = a
          · subst hka; simp [zs, ha_not]
          · simp [zs, hka]
        rw [hz_eq] at hstep
        rw [MvPolynomial.prodOneSubPDeriv_cons]
        exact ⟨hstep.1, fun i ↦ (hstep.2 i).trans (hbrs i)⟩
    have hfin := hind (List.finRange m) (List.nodup_finRange m)
    have hfin_eq : (fun k : Fin m ↦ if k ∈ List.finRange m then t + δ else t) =
        fun _ ↦ (1 + Real.sqrt ε) ^ 2 := by
      ext k; simp [List.mem_finRange, htd_eq]
    rw [hfin_eq] at hfin
    have hmix_pos : (mixedCharPolyRe B).IsPosLeadRealRooted :=
      mixedCharPolyRe_isPosLeadRealRooted hB_psd
    have hmix_deg : 1 ≤ (mixedCharPolyRe B).natDegree := by
      rw [mixedCharPolyRe_natDegree hBh]
      exact Fintype.card_pos
    have hmax_lt : (mixedCharPolyRe B).maxRoot < (1 + Real.sqrt ε) ^ 2 := by
      refine Polynomial.maxRoot_lt_of_eval_ne_zero_of_le hmix_pos hmix_deg fun b hb ↦ ?_
      rw [mixedCharPolyRe_eval_eq_prodOneSubPDeriv hBh hiso b]
      exact hfin.1.eval_ne_zero fun _ ↦ hb
    have hloew : (mixedCharPolyRe B).maxRoot • (1 : Matrix d d ℂ) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℂ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hmax_lt.le)
    exact ⟨x, hx_pos, hx_le.trans hloew⟩

private lemma isotropic_blockLift_sum_and_trace
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (r : ℕ) (hr : 1 ≤ r) (v : ι → d → ℂ)
    (hiso : Matrix.sumVecMulVec v = (1 : Matrix d d ℂ))
    {α : ℝ} (hnorm : ∀ i : ι, (star (v i) ⬝ᵥ v i).re ≤ α)
    (e : Fin (Fintype.card ι) ≃ ι) :
    let vHat : Fin (Fintype.card ι) → Fin r → (Fin r × d) → ℂ :=
      fun i a (b, x) ↦ if b = a then (Real.sqrt r : ℂ) * v (e i) x else 0
    ∑ i : Fin (Fintype.card ι), ∑ a : Fin r,
        (r : ℝ)⁻¹ • Matrix.vecMulVec (vHat i a) (star (vHat i a)) =
      (1 : Matrix (Fin r × d) (Fin r × d) ℂ) ∧
    ∀ i : Fin (Fintype.card ι),
      ∑ a : Fin r, (r : ℝ)⁻¹ * (star (vHat i a) ⬝ᵥ vHat i a).re ≤ (r : ℝ) * α := by
  intro vHat
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsq_r : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
  have hsq_rC : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by exact_mod_cast hsq_r
  have hr_neC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  refine ⟨?_, fun i ↦ ?_⟩
  · ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, Prod.mk.injEq, vHat]
    by_cases hb : b₁ = b₂
    · subst hb
      have hterm (i : Fin (Fintype.card ι)) :
          (∑ a : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
            ((if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₁ else 0) *
             star (if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₂ else 0))) =
            v (e i) x₁ * star (v (e i) x₂) := by
        rw [Finset.sum_eq_single b₁ (fun a _ ha ↦ by simp [ha.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hinv : (((r : ℝ)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by simp
        rw [hinv]
        calc (r : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * v (e i) x₁ *
                ((Real.sqrt r : ℂ) * (starRingEnd ℂ) (v (e i) x₂)))
            = (r : ℂ)⁻¹ * ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                (v (e i) x₁ * (starRingEnd ℂ) (v (e i) x₂)) := by ring
          _ = (r : ℂ)⁻¹ * (r : ℂ) * (v (e i) x₁ * (starRingEnd ℂ) (v (e i) x₂)) := by rw [hsq_rC]
          _ = v (e i) x₁ * (starRingEnd ℂ) (v (e i) x₂) := by field_simp [hr_neC]
      calc ∑ i : Fin (Fintype.card ι), ∑ a : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
              ((if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₁ else 0) *
               star (if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₂ else 0))
          = ∑ i : Fin (Fintype.card ι), v (e i) x₁ * star (v (e i) x₂) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ k : ι, v k x₁ * star (v k x₂) := e.sum_comp (fun k ↦ v k x₁ * star (v k x₂))
        _ = if b₁ = b₁ ∧ x₁ = x₂ then (1 : ℂ) else 0 := by
            have hcomp := congrFun₂ hiso x₁ x₂
            rw [Matrix.sumVecMulVec_apply] at hcomp
            rw [hcomp]
            by_cases hx : x₁ = x₂ <;> simp [Matrix.one_apply, hx]
    · have h0 (i : Fin (Fintype.card ι)) (a : Fin r) :
          (((r : ℝ)⁻¹ : ℝ) : ℂ) *
            ((if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₁ else 0) *
             star (if b₂ = a then (Real.sqrt r : ℂ) * v (e i) x₂ else 0)) = 0 := by
        by_cases h1 : b₁ = a
        · have h2 : b₂ ≠ a := fun h ↦ hb (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
      calc ∑ i : Fin (Fintype.card ι), ∑ a : Fin r, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
              ((if b₁ = a then (Real.sqrt r : ℂ) * v (e i) x₁ else 0) *
               star (if b₂ = a then (Real.sqrt r : ℂ) * v (e i) x₂ else 0))
          = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ h0 i a
        _ = if b₁ = b₂ ∧ x₁ = x₂ then (1 : ℂ) else 0 := by simp [hb]
  · have hdot (a : Fin r) : (star (vHat i a) ⬝ᵥ vHat i a).re =
        (r : ℝ) * (star (v (e i)) ⬝ᵥ v (e i)).re := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vHat]
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hpull : (∑ x : d, (Real.sqrt r : ℂ) * (starRingEnd ℂ) (v (e i) x) *
          ((Real.sqrt r : ℂ) * v (e i) x)) =
          (r : ℂ) * ∑ x : d, (starRingEnd ℂ) (v (e i) x) * v (e i) x := by
        calc (∑ x : d, (Real.sqrt r : ℂ) * (starRingEnd ℂ) (v (e i) x) *
                ((Real.sqrt r : ℂ) * v (e i) x))
            = ((Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)) *
                ∑ x : d, (starRingEnd ℂ) (v (e i) x) * v (e i) x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (r : ℂ) * ∑ x : d, (starRingEnd ℂ) (v (e i) x) * v (e i) x := by rw [hsq_rC]
      rw [hpull, show (r : ℂ) = ((r : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
    simp_rw [hdot]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (r : ℝ) * ((r : ℝ)⁻¹ * ((r : ℝ) * (star (v (e i)) ⬝ᵥ v (e i)).re))
        = (r : ℝ) * (star (v (e i)) ⬝ᵥ v (e i)).re := by field_simp [hr_pos.ne']
      _ ≤ (r : ℝ) * α := mul_le_mul_of_nonneg_left (hnorm (e i)) hr_pos.le

/-- **Complex Isotropic `r`-Way Spectral Partition (MSS Corollary 1.5)**: any finite isotropic
family `v : ι → d → ℂ` (`sumVecMulVec v = 1`) with `(star (v i) ⬝ᵥ v i).re ≤ α` admits a partition
`part : ι → Fin r` (`1 ≤ r`) whose cells each satisfy
`finsetSumVecMulVec {i | part i = a} v ≤ (1 / √r + √α) ^ 2 • 1`. -/
theorem exists_partition_sumVecMulVec_le_of_isotropic_complex
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (r : ℕ) (hr : 1 ≤ r) (v : ι → d → ℂ)
    (hiso : Matrix.sumVecMulVec v = (1 : Matrix d d ℂ))
    {α : ℝ} (hα : 0 ≤ α) (hnorm : ∀ i : ι, (star (v i) ⬝ᵥ v i).re ≤ α) :
    ∃ part : ι → Fin r, ∀ a : Fin r,
      Matrix.finsetSumVecMulVec (Finset.univ.filter fun i ↦ part i = a) v ≤
        (1 / Real.sqrt r + Real.sqrt α) ^ 2 • (1 : Matrix d d ℂ) := by
  classical
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let κ : Fin m → Type := fun _ ↦ Fin r
  let hκ : ∀ i, Fintype (κ i) := fun _ ↦ inferInstance
  let p : ∀ i : Fin m, κ i → ℝ := fun _ _ ↦ (r : ℝ)⁻¹
  let vHat : ∀ i : Fin m, κ i → (Fin r × d) → ℂ :=
    fun i a (b, x) ↦ if b = a then (Real.sqrt r : ℂ) * v (e i) x else 0
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp_nn (i : Fin m) (a : κ i) : 0 ≤ p i a := by dsimp [p]; positivity
  have hp_sum (i : Fin m) : ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1 := by
    dsimp [κ, p]; simp [hr_pos.ne']
  obtain ⟨hsum_vHat, htr_vHat⟩ := isotropic_blockLift_sum_and_trace r hr v hiso hnorm e
  obtain ⟨x, _, hx_le⟩ := exists_sumVecMulVec_le_one_add_sqrt_sq_complex κ hκ vHat p hp_nn hp_sum
    (mul_nonneg hr_pos.le hα) hsum_vHat htr_vHat
  let part : ι → Fin r := fun k ↦ x (e.symm k)
  refine ⟨part, fun a ↦ ?_⟩
  rw [matrix_complex_le_iff_re (Matrix.posSemidef_finsetSumVecMulVec _ v).isHermitian
    (isHermitian_real_smul_one_complex _)]
  intro y
  let yHat : (Fin r × d) → ℂ := fun (b, j) ↦ if b = a then y j else 0
  have hquad := (matrix_complex_le_iff_re
    (Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero
      fun i _ ↦ (Matrix.posSemidef_vecMulVec_self_star (vHat i (x i))).isHermitian)
    (isHermitian_real_smul_one_complex _)).mp hx_le yHat
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.re_ofReal_mul, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hquad
  have hyHat_norm : (star yHat ⬝ᵥ yHat).re = (star y ⬝ᵥ y).re := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, yHat]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hyHat_lhs :
      ∑ i : Fin m, (star yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (star (vHat i (x i)))) *ᵥ
          yHat).re =
        (r : ℝ) * (star y ⬝ᵥ Matrix.finsetSumVecMulVec
          (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y).re := by
    have hterm (i : Fin m) :
        (star yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (star (vHat i (x i)))) *ᵥ yHat).re =
          if x i = a then (r : ℝ) * ‖star (v (e i)) ⬝ᵥ y‖ ^ 2 else 0 := by
      rw [re_star_dotProduct_vecMulVec_star]
      have hdot : star (vHat i (x i)) ⬝ᵥ yHat =
          if x i = a then (Real.sqrt r : ℂ) * (star (v (e i)) ⬝ᵥ y) else 0 := by
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vHat, yHat]
        by_cases hxa : x i = a
        · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [hxa, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [hxa, ↓reduceIte]
          exact Finset.sum_eq_zero fun b _ ↦ by
            by_cases hba : b = a
            · subst hba; simp [Ne.symm hxa]
            · simp [hba]
      rw [hdot]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow,
          Real.sq_sqrt hr_pos.le]
      · simp
    have hfin_quad :
        (star y ⬝ᵥ Matrix.finsetSumVecMulVec
          (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y).re =
          ∑ k ∈ Finset.univ.filter (fun k ↦ part k = a), ‖star (v k) ⬝ᵥ y‖ ^ 2 := by
      rw [Matrix.finsetSumVecMulVec_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ re_star_dotProduct_vecMulVec_star d (v k) y
    calc ∑ i : Fin m, (star yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (star (vHat i (x i)))) *ᵥ
            yHat).re
        = ∑ i : Fin m, if x i = a then (r : ℝ) * ‖star (v (e i)) ⬝ᵥ y‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ∑ i : Fin m, if part (e i) = a then (r : ℝ) * ‖star (v (e i)) ⬝ᵥ y‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg (fun k : Fin r ↦ if k = a then (r : ℝ) * ‖star (v (e i)) ⬝ᵥ y‖ ^ 2 else 0)
              (show x i = part (e i) from by dsimp [part]; rw [e.symm_apply_apply])
      _ = ∑ k : ι, if part k = a then (r : ℝ) * ‖star (v k) ⬝ᵥ y‖ ^ 2 else 0 :=
          e.sum_comp (fun k ↦ if part k = a then (r : ℝ) * ‖star (v k) ⬝ᵥ y‖ ^ 2 else 0)
      _ = (r : ℝ) * ∑ k ∈ Finset.univ.filter (fun k ↦ part k = a), ‖star (v k) ⬝ᵥ y‖ ^ 2 := by
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ = (r : ℝ) * (star y ⬝ᵥ Matrix.finsetSumVecMulVec
            (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y).re := by rw [hfin_quad]
  rw [hyHat_norm, hyHat_lhs] at hquad
  have hdiv : (star y ⬝ᵥ Matrix.finsetSumVecMulVec
        (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y).re ≤
      ((1 + Real.sqrt ((r : ℝ) * α)) ^ 2 / (r : ℝ)) * (star y ⬝ᵥ y).re := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm _ (r : ℝ)]
    exact hquad
  have hconst : (1 + Real.sqrt ((r : ℝ) * α)) ^ 2 / (r : ℝ) =
      (1 / Real.sqrt r + Real.sqrt α) ^ 2 := by
    have hsqrt_r_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    rw [Real.sqrt_mul hr_pos.le]
    field_simp [hsqrt_r_ne, hr_pos.ne']
    rw [Real.sq_sqrt hr_pos.le]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.re_ofReal_mul, ← hconst]
  exact hdiv

/-- `r = 2` disjoint-bipartition specialization of
`Matrix.exists_partition_sumVecMulVec_le_of_isotropic_complex`. -/
theorem exists_bipartition_sumVecMulVec_le_of_isotropic_complex
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℂ) (hiso : Matrix.sumVecMulVec v = (1 : Matrix d d ℂ))
    {α : ℝ} (hα : 0 ≤ α) (hnorm : ∀ i : ι, (star (v i) ⬝ᵥ v i).re ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
      Matrix.finsetSumVecMulVec T₁ v ≤
        (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 • (1 : Matrix d d ℂ) ∧
      Matrix.finsetSumVecMulVec T₂ v ≤
        (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 • (1 : Matrix d d ℂ) := by
  classical
  obtain ⟨part, hpart⟩ :=
    exists_partition_sumVecMulVec_le_of_isotropic_complex 2 (by decide) v hiso hα hnorm
  let T₁ := Finset.univ.filter fun i ↦ part i = 0
  let T₂ := Finset.univ.filter fun i ↦ part i = 1
  refine ⟨T₁, T₂, Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by simp [h1] at h2,
    fun i ↦ ?_, ?_, ?_⟩
  · by_cases h0 : part i = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
  · simpa using hpart 0
  · simpa using hpart 1

end IsotropicComplex

/-! ### 4. Hermitian Contraction Quadratic-Form Paving -/

section ContractionPaving

private lemma mul_conjTranspose_le_one_of_conjTranspose_mul_le_one {S : Type*} [Fintype S]
    [DecidableEq S] {B : Matrix S S ℂ} (hle : Bᴴ * B ≤ (1 : Matrix S S ℂ)) :
    B * Bᴴ ≤ (1 : Matrix S S ℂ) := by
  rw [matrix_complex_le_iff_re (Matrix.isHermitian_mul_conjTranspose_self B) Matrix.isHermitian_one]
  intro x
  let y : S → ℂ := Bᴴ *ᵥ x
  have hlhs : (star x ⬝ᵥ (B * Bᴴ) *ᵥ x).re = ∑ s : S, ‖y s‖ ^ 2 := by
    have heq : star x ⬝ᵥ (B * Bᴴ) *ᵥ x = star y ⬝ᵥ y := by
      dsimp [y]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
        Matrix.conjTranspose_conjTranspose]
    rw [heq, re_star_dotProduct_self_eq_sum_norm_sq]
  rw [hlhs, Matrix.one_mulVec, re_star_dotProduct_self_eq_sum_norm_sq]
  set Y := ∑ s : S, ‖y s‖ ^ 2
  by_cases hY0 : Y = 0
  · rw [hY0]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY_pos : 0 < Y := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hY0)
  have hy_dot : star y ⬝ᵥ y = star x ⬝ᵥ (B *ᵥ y) := by
    conv_lhs => arg 1; dsimp [y]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.dotProduct_mulVec]
  have hBy_le : ∑ s : S, ‖(B *ᵥ y) s‖ ^ 2 ≤ Y := by
    have hq := (matrix_complex_le_iff_re (Matrix.isHermitian_conjTranspose_mul_self B)
      Matrix.isHermitian_one).mp hle y
    have hBB : star y ⬝ᵥ (Bᴴ * B) *ᵥ y = star (B *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
      symm
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rwa [hBB, Matrix.one_mulVec, re_star_dotProduct_self_eq_sum_norm_sq,
      re_star_dotProduct_self_eq_sum_norm_sq] at hq
  have hcs1 : Y ≤ ∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖ := by
    calc Y = (star y ⬝ᵥ y).re := (re_star_dotProduct_self_eq_sum_norm_sq y).symm
      _ ≤ ‖star x ⬝ᵥ (B *ᵥ y)‖ := by rw [← hy_dot]; exact Complex.re_le_norm _
      _ ≤ ∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖ := by
          simpa [dotProduct, norm_mul] using norm_sum_le Finset.univ fun s ↦ star (x s) * (B *ᵥ y) s
  have hcs2 : Y * Y ≤ Y * ∑ s : S, ‖x s‖ ^ 2 := by
    calc Y * Y = Y ^ 2 := (sq Y).symm
      _ ≤ (∑ s : S, ‖x s‖ * ‖(B *ᵥ y) s‖) ^ 2 := pow_le_pow_left₀ hY_pos.le hcs1 2
      _ ≤ (∑ s : S, ‖x s‖ ^ 2) * (∑ s : S, ‖(B *ᵥ y) s‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ (∑ s : S, ‖x s‖ ^ 2) * Y :=
          mul_le_mul_of_nonneg_left hBy_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = Y * ∑ s : S, ‖x s‖ ^ 2 := mul_comm _ _
  exact le_of_mul_le_mul_left hcs2 hY_pos

private lemma exists_isotropic_extension_of_posSemidef_le_one
    {S : Type*} [Fintype S] [DecidableEq S] {T : Matrix S S ℂ}
    (hT_psd : T.PosSemidef) (hT_le : T ≤ (1 : Matrix S S ℂ))
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hdiag : ∀ s : S, (T s s).re ≤ α) :
    ∃ (B : Matrix S S ℂ) (w : Fin 2 × S → S → ℂ),
      T = Bᴴ * B ∧
      Matrix.sumVecMulVec (Sum.elim (fun s i ↦ B i s) w) = (1 : Matrix S S ℂ) ∧
      ∀ x : S ⊕ (Fin 2 × S),
        (star (Sum.elim (fun s i ↦ B i s) w x) ⬝ᵥ Sum.elim (fun s i ↦ B i s) w x).re ≤ α := by
  obtain ⟨B, hTB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hT_psd
  let b : S → S → ℂ := fun s i ↦ B i s
  have hb_sum : Matrix.sumVecMulVec b = B * Bᴴ := by
    ext i j; simp [b, Matrix.sumVecMulVec_apply, Matrix.mul_apply]
  have hb_norm (s : S) : (star (b s) ⬝ᵥ b s).re ≤ α := by
    have hss : (Bᴴ * B) s s = T s s := by rw [hTB]
    have hdot : star (b s) ⬝ᵥ b s = (Bᴴ * B) s s := by
      simp [b, dotProduct, Matrix.mul_apply]
    rw [hdot, hss]
    exact hdiag s
  have hBBH_le : B * Bᴴ ≤ (1 : Matrix S S ℂ) :=
    mul_conjTranspose_le_one_of_conjTranspose_mul_le_one (hTB ▸ hT_le)
  let C : Matrix S S ℂ := 1 - B * Bᴴ
  have hC_psd : C.PosSemidef := Matrix.le_iff.mp hBBH_le
  obtain ⟨K, hCK⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hC_psd
  let g : S → S → ℂ := fun k i ↦ star (K k i)
  have hg_sum : Matrix.sumVecMulVec g = C := by
    ext i j
    rw [hCK, Matrix.sumVecMulVec_apply, Matrix.mul_apply]
    simp [g]
  have hg_norm (k : S) : (star (g k) ⬝ᵥ g k).re ≤ 1 := by
    have hk_le : Matrix.vecMulVec (g k) (star (g k)) ≤ (1 : Matrix S S ℂ) := by
      have h1 : Matrix.vecMulVec (g k) (star (g k)) ≤ C :=
        hg_sum ▸ Matrix.vecMulVec_le_sumVecMulVec k g
      have hC_le : C ≤ (1 : Matrix S S ℂ) := by
        rw [Matrix.le_iff]
        simpa [C] using hb_sum ▸ Matrix.posSemidef_sumVecMulVec b
      exact h1.trans hC_le
    have hpinv1 : (1 : Matrix S S ℂ).hermitianPseudoInverse = 1 := by
      rw [Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
    have hlev := Matrix.re_star_dotProduct_hermitianPseudoInverse_mulVec_le_one hk_le
    rwa [hpinv1, Matrix.one_mulVec] at hlev
  let s2 : ℝ := (Real.sqrt 2)⁻¹
  let w : Fin 2 × S → S → ℂ := fun p i ↦ (s2 : ℂ) * g p.2 i
  have hsq2 : s2 * s2 = (1 / 2 : ℝ) := by
    dsimp [s2]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2C : (s2 : ℂ) * (s2 : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    rw [← h1]
    exact_mod_cast hsq2
  have hw_eq_g : Matrix.sumVecMulVec w = Matrix.sumVecMulVec g := by
    ext i j
    rw [Matrix.sumVecMulVec_apply, Matrix.sumVecMulVec_apply, Fintype.sum_prod_type]
    simp only [w, Fin.sum_univ_two, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc (s2 : ℂ) * g k i * ((s2 : ℂ) * (starRingEnd ℂ) (g k j)) +
          (s2 : ℂ) * g k i * ((s2 : ℂ) * (starRingEnd ℂ) (g k j))
        = (2 : ℂ) * ((s2 : ℂ) * (s2 : ℂ)) * (g k i * (starRingEnd ℂ) (g k j)) := by ring
      _ = (2 : ℂ) * (2 : ℂ)⁻¹ * (g k i * (starRingEnd ℂ) (g k j)) := by rw [hsq2C]
      _ = g k i * (starRingEnd ℂ) (g k j) := by norm_num
  have hw_sum : Matrix.sumVecMulVec w = C := hw_eq_g.trans hg_sum
  refine ⟨B, w, hTB, ?_, ?_⟩
  · rw [Matrix.sumVecMulVec_def, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Matrix.sumVecMulVec_def]
    change Matrix.sumVecMulVec b + Matrix.sumVecMulVec w = 1
    rw [hb_sum, hw_sum]
    exact add_sub_cancel (B * Bᴴ) 1
  · rintro (s | p)
    · exact hb_norm s
    · simp only [Sum.elim_inr, w, dotProduct, Pi.star_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have hpull : (∑ i : S, (s2 : ℂ) * (starRingEnd ℂ) (g p.2 i) * ((s2 : ℂ) * g p.2 i)) =
          (((1 / 2 : ℝ) : ℂ)) * (star (g p.2) ⬝ᵥ g p.2) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h12 : (((1 / 2 : ℝ) : ℂ)) = (s2 : ℂ) * (s2 : ℂ) := by exact_mod_cast hsq2.symm
        rw [h12, Pi.star_apply, Complex.star_def]
        ring
      rw [hpull, Complex.re_ofReal_mul]
      linarith [hg_norm p.2]

/-- **Hermitian Contraction Quadratic-Form Paving**: for any complex positive-semidefinite matrix
`0 ≤ T ≤ 1` on a finite index type `S` with diagonal entries `(T s s).re ≤ α` (`1 / 2 ≤ α`) and any
`r ≥ 1`, there exists an `r`-coloring `part : S → Fin r` such that every vector `z : S → ℂ`
supported on a single color class satisfies
`(star z ⬝ᵥ T *ᵥ z).re ≤ (1 / √r + √α) ^ 2 * ∑ s, ‖z s‖ ^ 2`. -/
theorem exists_partition_quadForm_le_of_posSemidef_le_one
    {S : Type*} [Fintype S] [DecidableEq S] {T : Matrix S S ℂ}
    (hT_psd : T.PosSemidef) (hT_le : T ≤ (1 : Matrix S S ℂ))
    {α : ℝ} (hα_half : 1 / 2 ≤ α) (hdiag : ∀ s : S, (T s s).re ≤ α)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ part : S → Fin r, ∀ (a : Fin r) (z : S → ℂ), (∀ s : S, part s ≠ a → z s = 0) →
      (star z ⬝ᵥ T *ᵥ z).re ≤ (1 / Real.sqrt r + Real.sqrt α) ^ 2 * ∑ s : S, ‖z s‖ ^ 2 := by
  obtain ⟨B, w, hTB, hu_iso, hu_norm⟩ :=
    exists_isotropic_extension_of_posSemidef_le_one hT_psd hT_le hα_half hdiag
  let b : S → S → ℂ := fun s i ↦ B i s
  let u : S ⊕ (Fin 2 × S) → S → ℂ := Sum.elim b w
  obtain ⟨partU, hpartU⟩ := exists_partition_sumVecMulVec_le_of_isotropic_complex r hr u hu_iso
    (by linarith) hu_norm
  let part : S → Fin r := fun s ↦ partU (Sum.inl s)
  refine ⟨part, fun a z hz ↦ ?_⟩
  set γ : ℝ := (1 / Real.sqrt r + Real.sqrt α) ^ 2
  let Sa : Finset S := Finset.univ.filter fun s ↦ part s = a
  have hb_Sa_le : Matrix.finsetSumVecMulVec Sa b ≤ γ • (1 : Matrix S S ℂ) := by
    let emb : S ↪ S ⊕ (Fin 2 × S) := ⟨Sum.inl, Sum.inl_injective⟩
    have hmap_sub : Sa.map emb ⊆ Finset.univ.filter (fun x ↦ partU x = a) := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨s, hs, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    have hmap_eq : Matrix.finsetSumVecMulVec (Sa.map emb) u = Matrix.finsetSumVecMulVec Sa b := by
      rw [Matrix.finsetSumVecMulVec_def, Finset.sum_map, Matrix.finsetSumVecMulVec_def]
      rfl
    rw [← hmap_eq]
    exact (Matrix.finsetSumVecMulVec_mono hmap_sub u).trans (hpartU a)
  let y : S → ℂ := B *ᵥ z
  have hlhs : (star z ⬝ᵥ T *ᵥ z).re = ∑ i : S, ‖y i‖ ^ 2 := by
    have heq : star z ⬝ᵥ T *ᵥ z = star y ⬝ᵥ y := by
      dsimp [y]
      rw [hTB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    rw [heq, re_star_dotProduct_self_eq_sum_norm_sq]
  rw [hlhs]
  set Y := ∑ i : S, ‖y i‖ ^ 2
  by_cases hY0 : Y = 0
  · rw [hY0]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hY_pos : 0 < Y := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hY0)
  have hy_eq : star y ⬝ᵥ y = ∑ s ∈ Sa, star (z s) * (star (b s) ⬝ᵥ y) := by
    have h1 : star y ⬝ᵥ y = star z ⬝ᵥ (Bᴴ *ᵥ y) := by
      conv_lhs => arg 1; dsimp [y]; rw [Matrix.star_mulVec]
      rw [← Matrix.dotProduct_mulVec]
    have hBHy (s : S) : (Bᴴ *ᵥ y) s = star (b s) ⬝ᵥ y := by
      simp [Matrix.mulVec, dotProduct, b]
    rw [h1, dotProduct]
    simp_rw [hBHy]
    refine (Finset.sum_subset (Finset.subset_univ Sa) fun s _ hs ↦ ?_).symm
    have hne : part s ≠ a := fun hpa ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hpa⟩)
    simp [hz s hne]
  have hSa_quad : ∑ s ∈ Sa, ‖star (b s) ⬝ᵥ y‖ ^ 2 ≤ γ * Y := by
    have hq := (matrix_complex_le_iff_re (Matrix.posSemidef_finsetSumVecMulVec Sa b).isHermitian
      (isHermitian_real_smul_one_complex γ)).mp hb_Sa_le y
    have hl : (star y ⬝ᵥ Matrix.finsetSumVecMulVec Sa b *ᵥ y).re =
        ∑ s ∈ Sa, ‖star (b s) ⬝ᵥ y‖ ^ 2 := by
      rw [Matrix.finsetSumVecMulVec_def, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun s _ ↦ re_star_dotProduct_vecMulVec_star S (b s) y
    have hr' : (star y ⬝ᵥ (γ • (1 : Matrix S S ℂ)) *ᵥ y).re = γ * Y := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
        Complex.re_ofReal_mul, re_star_dotProduct_self_eq_sum_norm_sq]
    rwa [hl, hr'] at hq
  have hz_Sa : ∑ s ∈ Sa, ‖z s‖ ^ 2 ≤ ∑ s : S, ‖z s‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sa) fun _ _ _ ↦ sq_nonneg _
  have hcs1 : Y ≤ ∑ s ∈ Sa, ‖z s‖ * ‖star (b s) ⬝ᵥ y‖ := by
    calc Y = (star y ⬝ᵥ y).re := (re_star_dotProduct_self_eq_sum_norm_sq y).symm
      _ ≤ ‖∑ s ∈ Sa, star (z s) * (star (b s) ⬝ᵥ y)‖ := by
          rw [← hy_eq]; exact Complex.re_le_norm _
      _ ≤ ∑ s ∈ Sa, ‖z s‖ * ‖star (b s) ⬝ᵥ y‖ := by
          simpa [norm_mul] using norm_sum_le Sa fun s ↦ star (z s) * (star (b s) ⬝ᵥ y)
  have hcs2 : Y * Y ≤ Y * (γ * ∑ s : S, ‖z s‖ ^ 2) := by
    calc Y * Y = Y ^ 2 := (sq Y).symm
      _ ≤ (∑ s ∈ Sa, ‖z s‖ * ‖star (b s) ⬝ᵥ y‖) ^ 2 := pow_le_pow_left₀ hY_pos.le hcs1 2
      _ ≤ (∑ s ∈ Sa, ‖z s‖ ^ 2) * (∑ s ∈ Sa, ‖star (b s) ⬝ᵥ y‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Sa _ _
      _ ≤ (∑ s : S, ‖z s‖ ^ 2) * (γ * Y) :=
          mul_le_mul hz_Sa hSa_quad (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = Y * (γ * ∑ s : S, ‖z s‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hcs2 hY_pos

end ContractionPaving

/-! ### 5. Complex Isotropic Base-Case Witness -/

section Witnesses

/-- Concrete `2 × 2` complex isotropic witness: for the unitary basis `v 0 = ![1, 0]`,
`v 1 = ![0, Complex.I]` of `ℂ²` (`α = 1`), `sumVecMulVec v = 1`, `(star (v i) ⬝ᵥ v i).re = 1`, and
`exists_bipartition_sumVecMulVec_le_of_isotropic_complex` yields a disjoint bipartition with bound
`(1 / √2 + √1) ^ 2 • 1`. -/
private theorem partition_isotropic_complex_finTwo_witness :
    let v : Fin 2 → Fin 2 → ℂ := ![![(1 : ℂ), 0], ![(0 : ℂ), Complex.I]]
    sumVecMulVec v = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ i : Fin 2, (star (v i) ⬝ᵥ v i).re = 1) ∧
      ∃ T₁ T₂ : Finset (Fin 2), Disjoint T₁ T₂ ∧ (∀ i : Fin 2, i ∈ T₁ ∨ i ∈ T₂) ∧
        finsetSumVecMulVec T₁ v ≤
          (1 / Real.sqrt 2 + Real.sqrt 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        finsetSumVecMulVec T₂ v ≤
          (1 / Real.sqrt 2 + Real.sqrt 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp only
  set v : Fin 2 → Fin 2 → ℂ := ![![(1 : ℂ), 0], ![(0 : ℂ), Complex.I]]
  have hiso : sumVecMulVec v = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sumVecMulVec_apply, Fin.sum_univ_two, v]
  have hnorm (i : Fin 2) : (star (v i) ⬝ᵥ v i).re = 1 := by
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, v]
  exact ⟨hiso, hnorm, exists_bipartition_sumVecMulVec_le_of_isotropic_complex v hiso zero_le_one
    fun i ↦ (hnorm i).le⟩

end Witnesses

end PaperLib.Matrix

end
