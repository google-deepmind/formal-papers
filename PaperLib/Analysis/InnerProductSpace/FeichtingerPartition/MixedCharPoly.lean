/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.MixedCharPoly

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.PolyaSchur.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Complex Hermitian Mixed Characteristic Polynomials and Real Stability

Extends the Marcus–Spielman–Srivastava (2015, Section 4) mixed characteristic polynomial theory
from real symmetric matrices to complex Hermitian and positive-semidefinite matrices `Matrix d d ℂ`
via coefficientwise real-part projection (`PaperLib.Polynomial.rePoly`):

1. **Real-part univariate projection (`PaperLib.Polynomial.rePoly`)**: extracts a real polynomial
   `ℝ[X]` from `ℂ[X]` that inverts `algebraMap ℝ ℂ` on conjugation-invariant polynomials and sends
   the characteristic polynomial of any complex Hermitian matrix `M` to the monic real-rooted
   product `∏ j, (X - C (hM.eigenvalues j))`.
2. **Complex Hermitian determinant pencil and shifted mixed characteristic polynomial
   (`PaperLib.Matrix.detPencilPolyC`, `PaperLib.Matrix.mixedCharPolyShiftC`,
   `PaperLib.Matrix.mixedCharPolyShiftRe`, `PaperLib.Matrix.mixedCharPolyRe`)**: establishes
   conjugation self-duality via transpose invariance of the determinant, monicity of degree
   `Fintype.card d`, upper half-plane stability of `PaperLib.Matrix.detPencilPolyC`, and
   positive-leading real-rootedness (`IsPosLeadRealRooted`).
3. **Complex rank-1 expectation identity and interlacing realization**: proves the expected
   characteristic polynomial identity
   `PaperLib.Matrix.expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe` for independent complex
   rank-1 outer products `vecMulVec (v i a) (star (v i a))` and the interlacing-family selection
   theorem `PaperLib.Matrix.exists_sumVecMulVec_le_maxRoot_mixedCharPolyRe_smul_one`.

## Main definitions

* `PaperLib.Polynomial.rePoly`: coefficientwise real-part projection from `ℂ[X]` to `ℝ[X]`.
* `PaperLib.Matrix.detPencilPolyC`: complex Hermitian determinant pencil polynomial.
* `PaperLib.Matrix.mixedCharPolyShiftC`: shifted complex mixed characteristic polynomial.
* `PaperLib.Matrix.mixedCharPolyShiftRe`: real-part projection of the shifted mixed characteristic
  polynomial.
* `PaperLib.Matrix.mixedCharPolyRe`: real-part projection of the unshifted mixed characteristic
  polynomial.

## Main results

* `PaperLib.Polynomial.coeff_rePoly`, `PaperLib.Polynomial.rePoly_map_ofReal`.
* `PaperLib.Matrix.detPencilPolyC_def`, `PaperLib.Matrix.mixedCharPolyShiftC_def`,
  `PaperLib.Matrix.mixedCharPolyShiftC_zero`, `PaperLib.Matrix.mixedCharPolyShiftRe_def`,
  `PaperLib.Matrix.mixedCharPolyRe_def`, `PaperLib.Matrix.map_ofReal_mixedCharPolyShiftRe`.
* `PaperLib.Matrix.isHalfPlaneStable_detPencilPolyC`,
  `PaperLib.Matrix.mixedCharPolyShiftRe_monic`, `PaperLib.Matrix.mixedCharPolyShiftRe_natDegree`,
  `PaperLib.Matrix.mixedCharPolyShiftRe_isPosLeadRealRooted`,
  `PaperLib.Matrix.mixedCharPolyRe_monic`, `PaperLib.Matrix.mixedCharPolyRe_natDegree`,
  `PaperLib.Matrix.mixedCharPolyRe_isPosLeadRealRooted`.
* `PaperLib.Matrix.expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe`,
  `PaperLib.Matrix.exists_sumVecMulVec_le_maxRoot_mixedCharPolyRe_smul_one`.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) 182 (2015), no. 1, 327–350,
  DOI 10.4007/annals.2015.182.1.8.
* N. Weaver, *The Kadison–Singer problem in discrepancy theory*, Discrete Math. 278 (2004),
  no. 1–3, 227–239, DOI 10.1016/s0012-365x(03)00253-x.
* M. Bownik, P. Casazza, A. W. Marcus, D. Speegle, *Improved bounds in Weaver and Feichtinger
  conjectures*, J. Reine Angew. Math. 749 (2019), 267–293, DOI 10.1515/crelle-2016-0032.
* P. Casazza, G. Kutyniok, D. Speegle, J. Tremain, *A decomposition theorem for frames and the
  Feichtinger Conjecture*, Proc. Amer. Math. Soc. 136 (2008), no. 6, 2043–2053,
  DOI 10.1090/s0002-9939-08-09264-2.
* P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Springer, 1982,
  DOI 10.1007/978-1-4684-9330-6.
* S. Lang, *Real and Functional Analysis*, Springer, 1993, DOI 10.1007/978-1-4612-0897-6.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder Polynomial
open _root_.Polynomial

namespace PaperLib.Polynomial

/-- Coefficientwise real-part projection from `ℂ[X]` to `ℝ[X]`, sending `∑ c_k X^k` to
`∑ (c_k).re X^k`. -/
noncomputable def rePoly (p : ℂ[X]) : ℝ[X] :=
  p.sum fun k z ↦ Polynomial.monomial k z.re

/-- The `k`-th coefficient of `PaperLib.Polynomial.rePoly p` is `(p.coeff k).re`. -/
@[simp]
theorem coeff_rePoly (p : ℂ[X]) (k : ℕ) : (rePoly p).coeff k = (p.coeff k).re := by
  rw [rePoly, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  by_cases hk : k ∈ p.support
  · simp [hk]
  · rw [Finset.sum_eq_zero fun n hn ↦ by
        split_ifs with h
        · exact False.elim (hk (h ▸ hn))
        · rfl,
      Polynomial.notMem_support_iff.mp hk, Complex.zero_re]

/-- `PaperLib.Polynomial.rePoly` is a left inverse to `Polynomial.map (algebraMap ℝ ℂ)` on
`ℝ[X]`. -/
@[simp]
theorem rePoly_map_ofReal (q : ℝ[X]) : rePoly (q.map (algebraMap ℝ ℂ)) = q := by
  ext k
  simp [coeff_rePoly]

private lemma rePoly_C_real_mul (r : ℝ) (p : ℂ[X]) :
    rePoly (Polynomial.C (r : ℂ) * p) = Polynomial.C r * rePoly p := by
  ext k
  simp [coeff_rePoly]

private lemma rePoly_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    rePoly (∑ i ∈ s, f i) = ∑ i ∈ s, rePoly (f i) := by
  ext k
  simp [coeff_rePoly]

private lemma map_ofReal_rePoly_of_map_conj {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) :
    (rePoly p).map (algebraMap ℝ ℂ) = p := by
  ext k
  have hk := congrArg (fun q : ℂ[X] ↦ q.coeff k) hp
  rw [Polynomial.coeff_map] at hk
  have him : (p.coeff k).im = 0 := Complex.conj_eq_iff_im.mp hk
  rw [Polynomial.coeff_map, coeff_rePoly]
  exact Complex.ext rfl him.symm

end PaperLib.Polynomial

open _root_.Matrix PaperLib.Polynomial

namespace PaperLib.Matrix

/-! ### 1. Hermitian Spectral Helpers and Iterated Partial Derivatives -/

section Helpers

private lemma im_star_dotProduct_mulVec_complex {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) (x : d → ℂ) :
    (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    calc star (star x ⬝ᵥ M *ᵥ x)
        = star (M *ᵥ x) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = star x ⬝ᵥ Mᴴ *ᵥ x := by rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ M *ᵥ x := by rw [hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma rePoly_charpoly_eq_prod {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    rePoly M.charpoly = ∏ j : d, (Polynomial.X - Polynomial.C (hM.eigenvalues j)) := by
  have hmap : M.charpoly =
      (∏ j : d, (Polynomial.X - Polynomial.C (hM.eigenvalues j) : ℝ[X])).map (algebraMap ℝ ℂ) := by
    rw [hM.charpoly_eq, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  rw [hmap, rePoly_map_ofReal]

private lemma rePoly_charpoly_monic {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) : (rePoly M.charpoly).Monic := by
  rw [rePoly_charpoly_eq_prod hM]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _

private lemma rePoly_charpoly_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    (rePoly M.charpoly).natDegree = Fintype.card d := by
  rw [rePoly_charpoly_eq_prod hM,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
  simp

private lemma rePoly_charpoly_isPosLeadRealRooted {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) : (rePoly M.charpoly).IsPosLeadRealRooted := by
  refine ⟨?_, by rw [(rePoly_charpoly_monic hM).leadingCoeff]; exact zero_lt_one⟩
  rw [rePoly_charpoly_eq_prod hM]
  exact Polynomial.Splits.prod fun j _ ↦ Polynomial.Splits.X_sub_C _

private lemma le_smul_one_of_maxRoot_rePoly_charpoly_le {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) {r : ℝ} (hr : (rePoly M.charpoly).maxRoot ≤ r) :
    M ≤ r • (1 : Matrix d d ℂ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card d) with hcard0 | hcard_pos
  · have hemp := Fintype.card_eq_zero_iff.mp hcard0
    have heq : M = r • (1 : Matrix d d ℂ) := Matrix.ext fun i ↦ False.elim (hemp.false i)
    rw [heq]
  · have hdeg : 1 ≤ (rePoly M.charpoly).natDegree := by
      rwa [rePoly_charpoly_natDegree hM]
    have hpos := rePoly_charpoly_isPosLeadRealRooted hM
    have h_eig_le (j : d) : hM.eigenvalues j ≤ r := by
      have hev0 : (rePoly M.charpoly).eval (hM.eigenvalues j) = 0 := by
        rw [rePoly_charpoly_eq_prod hM, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have hmem : hM.eigenvalues j ∈ (rePoly M.charpoly).roots :=
        (Polynomial.mem_roots hpos.ne_zero).mpr hev0
      exact (Polynomial.le_maxRoot_of_mem_roots hpos hdeg hmem).trans hr
    set U : Matrix d d ℂ := (hM.eigenvectorUnitary : Matrix d d ℂ)
    have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    have heq : r • (1 : Matrix d d ℂ) - M =
        U * Matrix.diagonal (fun j ↦ ((r - hM.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
      have hspec : M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * Uᴴ := by
        have hs := hM.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hs
        exact hs
      have hr1 : r • (1 : Matrix d d ℂ) =
          U * Matrix.diagonal (fun _ : d ↦ (r : ℂ)) * Uᴴ := by
        have hdiag : Matrix.diagonal (fun _ : d ↦ (r : ℂ)) = r • (1 : Matrix d d ℂ) :=
          Matrix.ext fun i j ↦ by
            by_cases hij : i = j <;> simp [hij, Complex.real_smul]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      have hsub : (Matrix.diagonal fun _ : d ↦ (r : ℂ)) -
          Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) =
          Matrix.diagonal (fun j ↦ ((r - hM.eigenvalues j : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      conv_lhs => rhs; rw [hspec]
      rw [hr1, ← Matrix.sub_mul, ← Matrix.mul_sub, hsub]
    rw [Matrix.le_iff, heq]
    refine (Matrix.PosSemidef.diagonal fun j ↦ ?_).mul_mul_conjTranspose_same U
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (h_eig_le j), rfl⟩

private lemma prodOneSubPDeriv_add' {α R : Type*} [CommRing R] (l : List α)
    (f g : MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv l (f + g) =
      MvPolynomial.prodOneSubPDeriv l f + MvPolynomial.prodOneSubPDeriv l g := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons a t ih =>
    simp only [MvPolynomial.prodOneSubPDeriv_cons, ih, map_add]
    ring

private lemma prodOneSubPDeriv_sum' {α β R : Type*} [CommRing R] (l : List α) (s : Finset β)
    (f : β → MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv l (∑ b ∈ s, f b) =
      ∑ b ∈ s, MvPolynomial.prodOneSubPDeriv l (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [Finset.sum_empty, MvPolynomial.prodOneSubPDeriv_cons] at ih ⊢
      rw [ih, map_zero, sub_zero]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, prodOneSubPDeriv_add', ih]

private lemma prodOneSubPDeriv_C_mul' {α R : Type*} [CommRing R] (l : List α) (c : R)
    (f : MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv l (MvPolynomial.C c * f) =
      MvPolynomial.C c * MvPolynomial.prodOneSubPDeriv l f := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons a t ih =>
    simp only [MvPolynomial.prodOneSubPDeriv_cons, ih, MvPolynomial.pderiv_C_mul]
    ring

private lemma prodOneSubPDeriv_map' {α R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : List α) (f : MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv l (MvPolynomial.map φ f) =
      MvPolynomial.map φ (MvPolynomial.prodOneSubPDeriv l f) := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons a t ih =>
    simp only [MvPolynomial.prodOneSubPDeriv_cons, ih, MvPolynomial.pderiv_map, map_sub]

private lemma pderiv_prodOneSubPDeriv' {α R : Type*} [CommRing R] (a : α) (l : List α)
    (f : MvPolynomial α R) :
    MvPolynomial.pderiv a (MvPolynomial.prodOneSubPDeriv l f) =
      MvPolynomial.prodOneSubPDeriv l (MvPolynomial.pderiv a f) := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons b t ih =>
    rw [MvPolynomial.prodOneSubPDeriv_cons, map_sub, ih, MvPolynomial.prodOneSubPDeriv_cons,
      MvPolynomial.pderiv_comm a b, ih]

private lemma prodOneSubPDeriv_cons_swap' {α R : Type*} [CommRing R] (a : α) (l : List α)
    (f : MvPolynomial α R) :
    MvPolynomial.prodOneSubPDeriv (a :: l) f =
      MvPolynomial.prodOneSubPDeriv l (f - MvPolynomial.pderiv a f) := by
  simp only [MvPolynomial.prodOneSubPDeriv_cons, pderiv_prodOneSubPDeriv', prodOneSubPDeriv_add',
    show -MvPolynomial.pderiv a f = MvPolynomial.C (-1 : R) * MvPolynomial.pderiv a f by simp,
    prodOneSubPDeriv_C_mul', sub_eq_add_neg]
  simp

private lemma isHalfPlaneStable_prodOneSubPDeriv' {α : Type*} (l : List α)
    {f : MvPolynomial α ℂ} (hf : f.IsHalfPlaneStable) :
    (MvPolynomial.prodOneSubPDeriv l f).IsHalfPlaneStable := by
  induction l with
  | nil => simpa [MvPolynomial.prodOneSubPDeriv_nil] using hf
  | cons a t ih =>
    simpa [MvPolynomial.prodOneSubPDeriv_cons, sub_eq_add_neg] using
      ih.add_C_mul_pderiv a (t := (-1 : ℂ)) (by simp)

end Helpers

/-! ### 2. Complex Determinant Pencil and Shifted Mixed Characteristic Polynomial -/

section MixedCharPolyComplex

/-- Complex determinant pencil polynomial `det(x I_d - S + ∑ i < m, z_i B_i)` in variables
`Option (Fin m)`, where `none` represents `x` and `some i` represents `z_i`. -/
noncomputable def detPencilPolyC {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) :
    MvPolynomial (Option (Fin m)) ℂ :=
  (Matrix.scalar d (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℂ) -
    S.map MvPolynomial.C +
    ∑ i : Fin m, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℂ) •
      (B i).map MvPolynomial.C).det

/-- Definitional unfolding of `PaperLib.Matrix.detPencilPolyC`. -/
theorem detPencilPolyC_def {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) :
    detPencilPolyC m S B =
      (Matrix.scalar d (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℂ) -
        S.map MvPolynomial.C +
        ∑ i : Fin m, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℂ) •
          (B i).map MvPolynomial.C).det := by rfl

/-- Shifted complex mixed characteristic polynomial obtained by applying `∏_{i < m} (1 - ∂_{z_i})`
to `detPencilPolyC m S B` and specializing `z_0 = ⋯ = z_{m - 1} = 0`. -/
noncomputable def mixedCharPolyShiftC {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0)
    (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPolyC m S B))

/-- Definitional unfolding of `PaperLib.Matrix.mixedCharPolyShiftC`. -/
theorem mixedCharPolyShiftC_def {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) :
    mixedCharPolyShiftC S B =
      MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0)
        (MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPolyC m S B)) := by
  rfl

/-- Real-projected shifted mixed characteristic polynomial `rePoly (mixedCharPolyShiftC S B)` in
`ℝ[X]`. -/
noncomputable def mixedCharPolyShiftRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) : ℝ[X] :=
  rePoly (mixedCharPolyShiftC S B)

/-- Definitional unfolding of `PaperLib.Matrix.mixedCharPolyShiftRe`. -/
theorem mixedCharPolyShiftRe_def {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) :
    mixedCharPolyShiftRe S B = rePoly (mixedCharPolyShiftC S B) := by rfl

/-- Real-projected unshifted mixed characteristic polynomial `mixedCharPolyShiftRe 0 B` for complex
matrices `B : Fin m → Matrix d d ℂ`. -/
noncomputable def mixedCharPolyRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℂ) : ℝ[X] :=
  mixedCharPolyShiftRe 0 B

/-- Definitional unfolding of `PaperLib.Matrix.mixedCharPolyRe`. -/
theorem mixedCharPolyRe_def {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℂ) :
    mixedCharPolyRe B = mixedCharPolyShiftRe 0 B := by rfl

/-- For `m = 0`, `mixedCharPolyShiftC S B` equals `S.charpoly`. -/
@[simp]
theorem mixedCharPolyShiftC_zero {d : Type*} [Fintype d] [DecidableEq d]
    (S : Matrix d d ℂ) (B : Fin 0 → Matrix d d ℂ) :
    mixedCharPolyShiftC S B = S.charpoly := by
  rw [mixedCharPolyShiftC, List.finRange_zero, List.map_nil, MvPolynomial.prodOneSubPDeriv_nil,
    detPencilPolyC]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [Matrix.charpoly, Matrix.charmatrix, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
  by_cases hab : a = b <;> simp [hab]

private lemma map_conj_detPencilPolyC {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).IsHermitian) :
    MvPolynomial.map (starRingEnd ℂ) (detPencilPolyC m S B) = detPencilPolyC m S B := by
  let H : Matrix d d (MvPolynomial (Option (Fin m)) ℂ) :=
    Matrix.scalar d (MvPolynomial.X none) - S.map MvPolynomial.C +
      ∑ i : Fin m, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin m)) ℂ) •
        (B i).map MvPolynomial.C
  change MvPolynomial.map (starRingEnd ℂ) H.det = H.det
  rw [RingHom.map_det]
  have htr : (MvPolynomial.map (starRingEnd ℂ)).mapMatrix H = Hᵀ := by
    ext a b
    have hSab : starRingEnd ℂ (S a b) = S b a := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.eq b) a
    have hBab (i : Fin m) : starRingEnd ℂ (B i a b) = B i b a := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hB i).eq b) a
    simp only [H, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
      hSab, hBab]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  rw [htr, Matrix.det_transpose]

/-- When `S` and every `B i` are Hermitian, `mixedCharPolyShiftC S B` has real coefficients and
coincides with `(mixedCharPolyShiftRe S B).map (algebraMap ℝ ℂ)`. -/
theorem map_ofReal_mixedCharPolyShiftRe {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).IsHermitian) :
    (mixedCharPolyShiftRe S B).map (algebraMap ℝ ℂ) = mixedCharPolyShiftC S B := by
  refine map_ofReal_rePoly_of_map_conj ?_
  let ev : MvPolynomial (Option (Fin m)) ℂ →+* ℂ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X (0 : Fin m → ℂ[X]))
  rw [mixedCharPolyShiftC, ← MvPolynomial.coe_eval₂Hom, ← Polynomial.coe_mapRingHom]
  change ((Polynomial.mapRingHom (starRingEnd ℂ)).comp ev) _ = ev _
  have hhom :
      (Polynomial.mapRingHom (starRingEnd ℂ)).comp ev =
        ev.comp (MvPolynomial.map (starRingEnd ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp [ev]) (fun o ↦ ?_)
    cases o <;> simp [ev]
  rw [hhom, RingHom.comp_apply, ← prodOneSubPDeriv_map', map_conj_detPencilPolyC hS hB]

private lemma optionEquivLeft_pderiv_some_C {ι : Type*} (i : ι)
    (F : MvPolynomial (Option ι) ℂ) (k : ℕ) :
    (MvPolynomial.optionEquivLeft ℂ ι (MvPolynomial.pderiv (some i) F)).coeff k =
      MvPolynomial.pderiv i ((MvPolynomial.optionEquivLeft ℂ ι F).coeff k) := by
  induction F using MvPolynomial.induction_on generalizing k with
  | C r =>
    simp only [MvPolynomial.pderiv_C, map_zero, MvPolynomial.optionEquivLeft_C,
      Polynomial.coeff_zero, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p o hp =>
    cases o with
    | none =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm,
        mul_zero, add_zero, map_mul, MvPolynomial.optionEquivLeft_X_none]
      cases k with
      | zero => simp
      | succ k => simp [hp k]
    | some j =>
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
        MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      by_cases hji : j = i
      · subst hji
        simp only [MvPolynomial.pderiv_X_self, map_one, mul_one, map_mul,
          MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, MvPolynomial.pderiv_mul]
        rw [hp k, add_comm]
      · have hne : some j ≠ some i := fun h ↦ hji (Option.some.inj h)
        simp only [MvPolynomial.pderiv_X_of_ne hne, MvPolynomial.pderiv_X_of_ne hji,
          map_zero, mul_zero, add_zero, map_mul, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.coeff_mul_C, MvPolynomial.pderiv_mul, Polynomial.coeff_zero]
        rw [hp k]

private lemma optionEquivLeft_prodOneSubPDeriv_monic_C {m d : ℕ} (l : List (Fin m))
    {F : MvPolynomial (Option (Fin m)) ℂ}
    (hmon : (MvPolynomial.optionEquivLeft ℂ (Fin m) F).Monic)
    (hdeg : (MvPolynomial.optionEquivLeft ℂ (Fin m) F).natDegree = d) :
    (MvPolynomial.optionEquivLeft ℂ (Fin m)
        (MvPolynomial.prodOneSubPDeriv (l.map some) F)).Monic ∧
      (MvPolynomial.optionEquivLeft ℂ (Fin m)
        (MvPolynomial.prodOneSubPDeriv (l.map some) F)).natDegree = d := by
  induction l with
  | nil =>
    simp only [List.map_nil, MvPolynomial.prodOneSubPDeriv_nil]
    exact ⟨hmon, hdeg⟩
  | cons i t ih =>
    obtain ⟨hm, hd⟩ := ih
    set Q := MvPolynomial.optionEquivLeft ℂ (Fin m) (MvPolynomial.prodOneSubPDeriv (t.map some) F)
    set R := MvPolynomial.optionEquivLeft ℂ (Fin m)
      (MvPolynomial.pderiv (some i) (MvPolynomial.prodOneSubPDeriv (t.map some) F))
    have hcoeff_R (k : ℕ) : R.coeff k = MvPolynomial.pderiv i (Q.coeff k) :=
      optionEquivLeft_pderiv_some_C i _ k
    have hR_deg : R.natDegree < d ∨ R = 0 := by
      by_cases hR0 : R = 0
      · exact Or.inr hR0
      · left
        rw [← hd]
        refine lt_of_le_of_ne (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
          fun hEq ↦ ?_
        · rw [hcoeff_R, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
        · have hlead_R : R.coeff Q.natDegree = 0 := by
            rw [hcoeff_R, Polynomial.coeff_natDegree, hm.leadingCoeff, ← MvPolynomial.C_1,
              MvPolynomial.pderiv_C]
          have : R.coeff R.natDegree = 0 := by rwa [hEq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hR0 this
    have hsub : MvPolynomial.optionEquivLeft ℂ (Fin m)
        (MvPolynomial.prodOneSubPDeriv ((i :: t).map some) F) = Q - R := by
      simp [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, map_sub, Q, R]
    rw [hsub]
    rcases hR_deg with hlt | h0
    · have hlt_Q : R.natDegree < Q.natDegree := by omega
      have hdeg_lt : R.degree < Q.degree := by
        by_cases hR0 : R = 0
        · rw [hR0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hm.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hm.ne_zero]
          exact WithBot.coe_lt_coe.mpr hlt_Q
      exact ⟨hm.sub_of_left hdeg_lt,
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_Q, hd]⟩
    · rw [h0, sub_zero]
      exact ⟨hm, hd⟩

private lemma mixedCharPolyShiftC_monic_and_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (S : Matrix d d ℂ) (B : Fin m → Matrix d d ℂ) :
    (mixedCharPolyShiftC S B).Monic ∧ (mixedCharPolyShiftC S B).natDegree = Fintype.card d := by
  have heval : ∀ G : MvPolynomial (Option (Fin m)) ℂ,
      MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) G =
        (MvPolynomial.optionEquivLeft ℂ (Fin m) G).map (MvPolynomial.eval 0) := fun G ↦ by
    induction G using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => cases o <;> simp [hp]
  let M : Matrix d d (MvPolynomial (Fin m) ℂ) :=
    S.map MvPolynomial.C - ∑ i : Fin m,
      (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C
  have hpencil : MvPolynomial.optionEquivLeft ℂ (Fin m) (detPencilPolyC m S B) = M.charpoly := by
    let e := (MvPolynomial.optionEquivLeft ℂ (Fin m)).toRingHom
    have hnone : e (MvPolynomial.X none) = Polynomial.X := by
      change MvPolynomial.optionEquivLeft ℂ (Fin m) (MvPolynomial.X none) = Polynomial.X; simp
    have hsome (i : Fin m) : e (MvPolynomial.X (some i)) = Polynomial.C (MvPolynomial.X i) := by
      change MvPolynomial.optionEquivLeft ℂ (Fin m) (MvPolynomial.X (some i)) = _; simp
    have hC (r : ℂ) : e (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      change MvPolynomial.optionEquivLeft ℂ (Fin m) (MvPolynomial.C r) = _; simp
    change e (detPencilPolyC m S B) = M.charpoly
    rw [detPencilPolyC, Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, map_add, map_sub,
      map_sum, map_mul, hsome, hC, M]
    by_cases hab : a = b <;> simp [hab, hnone] <;> ring
  obtain ⟨hmon, hdeg⟩ :
      (MvPolynomial.optionEquivLeft ℂ (Fin m) (detPencilPolyC m S B)).Monic ∧
        (MvPolynomial.optionEquivLeft ℂ (Fin m) (detPencilPolyC m S B)).natDegree =
          Fintype.card d := by
    rw [hpencil]
    exact ⟨M.charpoly_monic, M.charpoly_natDegree_eq_dim⟩
  obtain ⟨hmon', hdeg'⟩ :=
    optionEquivLeft_prodOneSubPDeriv_monic_C (List.finRange m) hmon hdeg
  rw [mixedCharPolyShiftC, heval]
  exact ⟨hmon'.map _, by rw [hmon'.natDegree_map, hdeg']⟩

/-- `mixedCharPolyShiftRe S B` is monic whenever `S` and every `B i` are Hermitian. -/
theorem mixedCharPolyShiftRe_monic {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).IsHermitian) :
    (mixedCharPolyShiftRe S B).Monic := by
  rw [← Polynomial.monic_map_iff (f := algebraMap ℝ ℂ), map_ofReal_mixedCharPolyShiftRe hS hB]
  exact (mixedCharPolyShiftC_monic_and_natDegree S B).1

/-- `mixedCharPolyShiftRe S B` has degree `Fintype.card d` whenever `S` and every `B i` are
Hermitian. -/
theorem mixedCharPolyShiftRe_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).IsHermitian) :
    (mixedCharPolyShiftRe S B).natDegree = Fintype.card d := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, map_ofReal_mixedCharPolyShiftRe hS hB]
  exact (mixedCharPolyShiftC_monic_and_natDegree S B).2

/-- `mixedCharPolyRe B` is monic whenever every `B i` is Hermitian. -/
theorem mixedCharPolyRe_monic {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (mixedCharPolyRe B).Monic :=
  mixedCharPolyShiftRe_monic Matrix.isHermitian_zero hB

/-- `mixedCharPolyRe B` has degree `Fintype.card d` whenever every `B i` is Hermitian. -/
theorem mixedCharPolyRe_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).IsHermitian) :
    (mixedCharPolyRe B).natDegree = Fintype.card d :=
  mixedCharPolyShiftRe_natDegree Matrix.isHermitian_zero hB

/-- Upper half-plane stability of the complex Hermitian determinant pencil `detPencilPolyC m S B`
for Hermitian `S` and positive-semidefinite `B i`. -/
theorem isHalfPlaneStable_detPencilPolyC {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).PosSemidef) :
    (detPencilPolyC m S B).IsHalfPlaneStable := by
  rw [MvPolynomial.isHalfPlaneStable_iff_forall]
  intro z hz heval
  let M : Matrix d d ℂ := Matrix.scalar d (z none) - S + ∑ i : Fin m, z (some i) • B i
  have hdet : M.det = 0 := by
    let ev := MvPolynomial.eval₂Hom (RingHom.id ℂ) z
    have hmap : MvPolynomial.eval z (detPencilPolyC m S B) = M.det := by
      rw [detPencilPolyC]
      change ev _ = M.det
      rw [RingHom.map_det]
      refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
      simp only [ev, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        map_add, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
        RingHom.id_apply, M]
      by_cases hab : a = b <;> simp [hab]
    rwa [hmap] at heval
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : star v ⬝ᵥ M *ᵥ v = 0 := by rw [hv_ker, dotProduct_zero]
  have hsc : (Matrix.scalar d (z none)) *ᵥ v = z none • v := by
    ext a; simp [Matrix.mulVec, Matrix.scalar_apply]
  have hform : star v ⬝ᵥ M *ᵥ v =
      z none * (star v ⬝ᵥ v) - star v ⬝ᵥ S *ᵥ v +
        ∑ i : Fin m, z (some i) * (star v ⬝ᵥ B i *ᵥ v) := by
    simp only [M, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      hsc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have him := congrArg Complex.im (hform.symm.trans hq)
  rw [Complex.add_im, Complex.sub_im, Complex.zero_im, Complex.im_sum] at him
  have hvv_im : (star v ⬝ᵥ v).im = 0 := by
    simpa using im_star_dotProduct_mulVec_complex (Matrix.isHermitian_one (n := d) (α := ℂ)) v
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
  have hS_im := im_star_dotProduct_mulVec_complex hS v
  have hB_im (i : Fin m) := im_star_dotProduct_mulVec_complex (hB i).isHermitian v
  have hB_re (i : Fin m) := (hB i).re_dotProduct_nonneg v
  have hterm1 : 0 < (z none * (star v ⬝ᵥ v)).im := by
    rw [Complex.mul_im, hvv_im, mul_zero, zero_add]
    exact mul_pos (hz none) hvv_pos
  have hsum_nn : 0 ≤ ∑ i : Fin m, (z (some i) * (star v ⬝ᵥ B i *ᵥ v)).im :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [Complex.mul_im, hB_im i, mul_zero, zero_add]
      exact mul_nonneg (hz (some i)).le (hB_re i)
  linarith

private lemma aeval_mixedCharPolyShiftRe_eq_eval_subsetSpecialize {d : Type*} [Fintype d]
    [DecidableEq d] {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).IsHermitian) (t : ℂ) :
    let F : MvPolynomial (Option (Fin m)) ℂ :=
      MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPolyC m S B)
    let U : Finset (Option (Fin m)) := Finset.univ.image some
    Polynomial.aeval t (mixedCharPolyShiftRe S B) =
      MvPolynomial.eval (Option.elim' t fun _ ↦ Complex.I)
        (MvPolynomial.subsetSpecialize U 0 F) := by
  intro F U
  have haev : Polynomial.aeval t (mixedCharPolyShiftRe S B) = (mixedCharPolyShiftC S B).eval t := by
    rw [← Polynomial.eval_map_algebraMap, map_ofReal_mixedCharPolyShiftRe hS hB]
  have hevC : (mixedCharPolyShiftC S B).eval t =
      MvPolynomial.eval (Option.elim' t fun _ ↦ 0) F := by
    rw [mixedCharPolyShiftC, ← Polynomial.coe_evalRingHom, ← MvPolynomial.coe_eval₂Hom]
    change ((Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X 0))) F =
      MvPolynomial.eval₂Hom (RingHom.id ℂ) (Option.elim' t fun _ ↦ 0) F
    congr 1
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun o ↦ ?_)
    cases o <;> simp
  rw [haev, hevC, MvPolynomial.eval_subsetSpecialize]
  refine congrArg (fun w ↦ MvPolynomial.eval w F) (_root_.funext fun o ↦ ?_)
  cases o with
  | none => simp [U]
  | some i =>
    have hi : some i ∈ U := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp [hi]

/-- `mixedCharPolyShiftRe S B` splits over `ℝ` with positive leading coefficient `1` whenever `S`
is Hermitian and every `B i` is positive semidefinite. -/
theorem mixedCharPolyShiftRe_isPosLeadRealRooted {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {S : Matrix d d ℂ} (hS : S.IsHermitian) {B : Fin m → Matrix d d ℂ}
    (hB : ∀ i, (B i).PosSemidef) :
    (mixedCharPolyShiftRe S B).IsPosLeadRealRooted := by
  have hBh : ∀ i, (B i).IsHermitian := fun i ↦ (hB i).isHermitian
  refine ⟨?_, (mixedCharPolyShiftRe_monic hS hBh).leadingCoeff ▸ zero_lt_one⟩
  refine Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun t ht heval ↦ ?_
  let F : MvPolynomial (Option (Fin m)) ℂ :=
    MvPolynomial.prodOneSubPDeriv ((List.finRange m).map some) (detPencilPolyC m S B)
  let U : Finset (Option (Fin m)) := Finset.univ.image some
  have hF_stab : F.IsHalfPlaneStable :=
    isHalfPlaneStable_prodOneSubPDeriv' _ (isHalfPlaneStable_detPencilPolyC hS hB)
  have hsub_stab : (MvPolynomial.subsetSpecialize U 0 F).IsHalfPlaneStable := by
    have hdisj := hF_stab.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable U 0
    have hmap0 : (fun i : Option (Fin m) ↦ ((0 : Option (Fin m) → ℝ) i : ℂ)) = 0 :=
      _root_.funext fun _ ↦ by simp
    rw [hmap0] at hdisj
    refine hdisj.resolve_left fun hzero ↦ ?_
    exact (mixedCharPolyShiftRe_monic hS hBh).ne_zero (Polynomial.funext fun x ↦ by
      have hx := aeval_mixedCharPolyShiftRe_eq_eval_subsetSpecialize hS hBh (x : ℂ)
      dsimp only at hx
      rw [hzero, map_zero] at hx
      have hcomp : Polynomial.aeval (x : ℂ) (mixedCharPolyShiftRe S B) =
          Complex.ofReal ((mixedCharPolyShiftRe S B).eval x) := by
        rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact (Polynomial.hom_eval₂ (mixedCharPolyShiftRe S B) (RingHom.id ℝ)
          (algebraMap ℝ ℂ) x).symm
      simpa using Complex.ofReal_eq_zero.mp (hcomp.symm.trans hx))
  rw [aeval_mixedCharPolyShiftRe_eq_eval_subsetSpecialize hS hBh t] at heval
  exact hsub_stab.eval_ne_zero (fun o ↦ by cases o <;> simp [ht]) heval

/-- `mixedCharPolyRe B` splits over `ℝ` with positive leading coefficient `1` whenever every `B i`
is positive semidefinite. -/
theorem mixedCharPolyRe_isPosLeadRealRooted {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℂ} (hB : ∀ i, (B i).PosSemidef) :
    (mixedCharPolyRe B).IsPosLeadRealRooted :=
  mixedCharPolyShiftRe_isPosLeadRealRooted Matrix.isHermitian_zero hB

end MixedCharPolyComplex

/-! ### 3. Complex Rank-1 Expectation Identity and Interlacing Realization -/

section ExpectationAndSelection

private lemma coeff_one_det_add_X_smul_eq_sum_updateRow' {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M H : Matrix d d R) :
    (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det.coeff 1 =
      ∑ i : d, (M.updateRow i (H i)).det := by
  let D : (d → R[X]) [⋀^d]→ₗ[R[X]] R[X] := Matrix.detRowAlternating
  have hm : (fun i ↦ (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C) i) =
      (fun i ↦ (Polynomial.X : R[X]) • (fun j ↦ Polynomial.C (H i j))) +
        (fun i j ↦ Polynomial.C (M i j)) := by
    ext i j; simp [add_comm]
  have hexp :
      (M.map Polynomial.C + (Polynomial.X : R[X]) • H.map Polynomial.C).det =
        ∑ s : Finset d, (Polynomial.X : R[X]) ^ s.card *
          D (s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j))) := by
    refine (congrArg D hm).trans ((D.map_add_univ _ _).trans (Finset.sum_congr rfl fun s _ ↦ ?_))
    have hsmul :
        D (s.piecewise (fun i ↦ (Polynomial.X : R[X]) •
            (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) i)
          (s.piecewise (fun i j ↦ Polynomial.C (H i j))
            (fun i j ↦ Polynomial.C (M i j)))) =
          (∏ _i ∈ s, (Polynomial.X : R[X])) •
            D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
              (fun i j ↦ Polynomial.C (M i j))) :=
      D.map_piecewise_smul (fun _ : d ↦ (Polynomial.X : R[X]))
        (s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j))) s
    have harg :
        s.piecewise (fun i ↦ (Polynomial.X : R[X]) • fun j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j)) =
          s.piecewise (fun i ↦ (Polynomial.X : R[X]) •
            (s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j))) i)
            (s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j))) :=
      s.piecewise_congr (fun i hi ↦ by simp [hi]) (fun i hi ↦ by simp [hi])
    rw [harg, hsmul, Finset.prod_const, smul_eq_mul]
  rw [hexp, Polynomial.finsetSum_coeff]
  let pieceMat : Finset d → Matrix d d R := fun s i j ↦ if i ∈ s then H i j else M i j
  have hsum :
      (∑ s : Finset d, ((Polynomial.X : R[X]) ^ s.card *
        D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j)))).coeff 1) =
        ∑ s : Finset d, if s.card = 1 then (pieceMat s).det else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hrow : s.piecewise (fun i j ↦ Polynomial.C (H i j)) (fun i j ↦ Polynomial.C (M i j)) =
        (pieceMat s).map Polynomial.C := by
      funext i j; rw [Matrix.map_apply]; by_cases hi : i ∈ s <;> simp [pieceMat, hi]
    have hD : D (s.piecewise (fun i j ↦ Polynomial.C (H i j))
          (fun i j ↦ Polynomial.C (M i j))) = Polynomial.C (pieceMat s).det := by
      rw [hrow]
      exact (RingHom.map_det (Polynomial.C : R →+* R[X]) (pieceMat s)).symm
    rw [hD, mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
    exact if_congr eq_comm rfl rfl
  rw [hsum, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (i : d) _ ↦ {i}) (fun i _ ↦ by simp)
    (fun i _ j _ hij ↦ Finset.singleton_injective hij) ?_ ?_).symm
  · intro s hs
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _
    exact congrArg Matrix.det (Matrix.ext fun a b ↦ by
      by_cases hai : a = i <;> simp [pieceMat, hai])

private lemma weighted_sum_det_sub_vecMulVec_gen {d κ R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] (M : Matrix d d R) (s : Finset κ) (w : κ → R) (u u' : κ → d → R)
    (hw : ∑ a ∈ s, w a = 1) :
    let B : Matrix d d R := ∑ a ∈ s, w a • Matrix.vecMulVec (u a) (u' a)
    ∑ a ∈ s, w a * (M - Matrix.vecMulVec (u a) (u' a)).det =
      M.det - (M.map Polynomial.C + (Polynomial.X : R[X]) • B.map Polynomial.C).det.coeff 1 := by
  intro B
  have hdet_sub (x y : d → R) :
      (M - Matrix.vecMulVec x y).det =
        M.det - ∑ i : d, (M.updateRow i (Matrix.vecMulVec x y i)).det := by
    have haff : (M - Matrix.vecMulVec x y).det =
        M.det - ((M + Matrix.vecMulVec x y).det - M.det) := by
      rw [sub_eq_add_neg, ← neg_one_smul R (Matrix.vecMulVec x y), Matrix.det_add_smul_vecMulVec]
      ring
    have hpoly :
        (M.map Polynomial.C + (Polynomial.X : R[X]) • (Matrix.vecMulVec x y).map Polynomial.C).det =
          Polynomial.C M.det +
            Polynomial.X * Polynomial.C ((M + Matrix.vecMulVec x y).det - M.det) := by
      have hvec : (Matrix.vecMulVec x y).map Polynomial.C =
          Matrix.vecMulVec (Polynomial.C ∘ x) (Polynomial.C ∘ y) := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hvec, Matrix.det_add_smul_vecMulVec]
      have hdet0 : (M.map Polynomial.C).det = Polynomial.C M.det :=
        (RingHom.map_det (Polynomial.C : R →+* R[X]) M).symm
      have hadd : M.map Polynomial.C + Matrix.vecMulVec (Polynomial.C ∘ x) (Polynomial.C ∘ y) =
          (M + Matrix.vecMulVec x y).map Polynomial.C := by
        rw [← hvec]; ext i j; simp
      have hdet1 :
          (M.map Polynomial.C + Matrix.vecMulVec (Polynomial.C ∘ x) (Polynomial.C ∘ y)).det =
            Polynomial.C (M + Matrix.vecMulVec x y).det := by
        rw [hadd]
        exact (RingHom.map_det (Polynomial.C : R →+* R[X]) (M + Matrix.vecMulVec x y)).symm
      rw [hdet0, hdet1, ← map_sub]
    have hc := congrArg (fun p : R[X] ↦ p.coeff 1) hpoly.symm
    rw [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero one_ne_zero, zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero,
      coeff_one_det_add_X_smul_eq_sum_updateRow'] at hc
    rw [haff, hc]
  have hupd_sum (i : d) (f : κ → d → R) (u_set : Finset κ) :
      (M.updateRow i (∑ a ∈ u_set, w a • f a)).det =
        ∑ a ∈ u_set, w a * (M.updateRow i (f a)).det := by
    classical
    induction u_set using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul R (0 : d → R),
        Matrix.det_updateRow_smul, zero_mul]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
        Matrix.det_updateRow_smul, ih]
  have hstep (a : κ) : w a * (M - Matrix.vecMulVec (u a) (u' a)).det =
      w a * M.det - ∑ i : d, w a * (M.updateRow i (Matrix.vecMulVec (u a) (u' a) i)).det := by
    rw [hdet_sub, mul_sub, Finset.mul_sum]
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, Finset.sum_comm (s := s)]
  congr 1
  rw [coeff_one_det_add_X_smul_eq_sum_updateRow']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : B i = ∑ a ∈ s, w a • Matrix.vecMulVec (u a) (u' a) i := by
    ext j; simp [B, Matrix.sum_apply]
  rw [hBi, hupd_sum]

private noncomputable def dropZeroVarC {m : ℕ} :
    Option (Fin (m + 1)) → MvPolynomial (Option (Fin m)) ℂ
  | none => MvPolynomial.X none
  | some i => Fin.cases 0 (fun j ↦ MvPolynomial.X (some j)) i

private noncomputable def splitZeroVarC {m : ℕ} :
    Option (Fin (m + 1)) → (MvPolynomial (Option (Fin m)) ℂ)[X]
  | none => Polynomial.C (MvPolynomial.X none)
  | some i => Fin.cases Polynomial.X (fun j ↦ Polynomial.C (MvPolynomial.X (some j))) i

private noncomputable def dropZeroHomC (m : ℕ) :
    MvPolynomial (Option (Fin (m + 1))) ℂ →+* MvPolynomial (Option (Fin m)) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C dropZeroVarC

private noncomputable def splitZeroHomC (m : ℕ) :
    MvPolynomial (Option (Fin (m + 1))) ℂ →+* (MvPolynomial (Option (Fin m)) ℂ)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) splitZeroVarC

private lemma dropZeroHomC_eq_coeff_zero {m : ℕ} (F : MvPolynomial (Option (Fin (m + 1))) ℂ) :
    dropZeroHomC m F = (splitZeroHomC m F).coeff 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [dropZeroHomC, splitZeroHomC]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, hp]
    cases o with
    | none => simp [dropZeroHomC, splitZeroHomC, dropZeroVarC, splitZeroVarC]
    | some i =>
      cases i using Fin.cases <;>
        simp [dropZeroHomC, splitZeroHomC, dropZeroVarC, splitZeroVarC]

private lemma dropZeroHomC_pderiv_zero_eq_coeff_one {m : ℕ}
    (F : MvPolynomial (Option (Fin (m + 1))) ℂ) :
    dropZeroHomC m (MvPolynomial.pderiv (some 0) F) = (splitZeroHomC m F).coeff 1 := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp [dropZeroHomC, splitZeroHomC, Polynomial.coeff_C_of_ne_zero one_ne_zero]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p o hp =>
    rw [MvPolynomial.pderiv_mul]
    cases o with
    | none =>
      rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none 0).symm, mul_zero, add_zero, map_mul,
        hp, map_mul]
      simp [dropZeroHomC, splitZeroHomC, dropZeroVarC, splitZeroVarC, Polynomial.coeff_mul_C]
    | some i =>
      cases i using Fin.cases with
      | zero =>
        rw [MvPolynomial.pderiv_X_self, mul_one, map_add, map_mul]
        have hzero : dropZeroHomC m (MvPolynomial.X (some (0 : Fin (m + 1)))) = 0 := by
          simp [dropZeroHomC, dropZeroVarC]
        rw [hzero, mul_zero, zero_add, dropZeroHomC_eq_coeff_zero p, map_mul]
        simp [splitZeroHomC, splitZeroVarC]
      | succ j =>
        have hne : some j.succ ≠ some (0 : Fin (m + 1)) := fun h ↦
          Fin.succ_ne_zero j (Option.some.inj h)
        rw [MvPolynomial.pderiv_X_of_ne hne, mul_zero, add_zero, map_mul, hp, map_mul]
        simp [dropZeroHomC, splitZeroHomC, dropZeroVarC, splitZeroVarC, Polynomial.coeff_mul_C]

private lemma dropZeroHomC_prodOneSubPDeriv_succ {m : ℕ} (l : List (Fin m))
    (F : MvPolynomial (Option (Fin (m + 1))) ℂ) :
    dropZeroHomC m (MvPolynomial.prodOneSubPDeriv (l.map fun j ↦ some j.succ) F) =
      MvPolynomial.prodOneSubPDeriv (l.map some) (dropZeroHomC m F) := by
  have hpderiv_succ (j : Fin m) (G : MvPolynomial (Option (Fin (m + 1))) ℂ) :
      dropZeroHomC m (MvPolynomial.pderiv (some j.succ) G) =
        MvPolynomial.pderiv (some j) (dropZeroHomC m G) := by
    induction G using MvPolynomial.induction_on with
    | C r => simp [dropZeroHomC]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p o hp =>
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, MvPolynomial.pderiv_mul]
      cases o with
      | none =>
        rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j.succ).symm, map_zero, mul_zero,
          add_zero]
        simp [dropZeroHomC, dropZeroVarC, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none j).symm]
      | some i =>
        cases i using Fin.cases with
        | zero =>
          have hne : some (0 : Fin (m + 1)) ≠ some j.succ := fun h ↦
            (Fin.succ_ne_zero j).symm (Option.some.inj h)
          rw [MvPolynomial.pderiv_X_of_ne hne, map_zero, mul_zero, add_zero]
          simp [dropZeroHomC, dropZeroVarC]
        | succ k =>
          by_cases hkj : k = j
          · subst hkj
            rw [MvPolynomial.pderiv_X_self, map_one, mul_one]
            simp [dropZeroHomC, dropZeroVarC]
          · have hne1 : some k.succ ≠ some j.succ := fun h ↦
              hkj (Fin.succ_injective _ (Option.some.inj h))
            have hne2 : some k ≠ some j := fun h ↦ hkj (Option.some.inj h)
            rw [MvPolynomial.pderiv_X_of_ne hne1, map_zero, mul_zero, add_zero]
            simp [dropZeroHomC, dropZeroVarC, MvPolynomial.pderiv_X_of_ne hne2]
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons j t ih =>
    simp only [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, map_sub, ih, hpderiv_succ]

private lemma sum_mixedCharPolyShiftC_rankOne_eq_cons {d κ₀ : Type*} [Fintype d] [DecidableEq d]
    (hκ₀ : Fintype κ₀) {m : ℕ} (S : Matrix d d ℂ) (B' : Fin m → Matrix d d ℂ)
    (v₀ : κ₀ → d → ℂ) (p₀ : κ₀ → ℝ) (hp₀ : ∑ a ∈ @Finset.univ κ₀ hκ₀, p₀ a = 1) :
    let B₀ : Matrix d d ℂ :=
      ∑ a ∈ @Finset.univ κ₀ hκ₀, p₀ a • Matrix.vecMulVec (v₀ a) (star (v₀ a))
    ∑ a ∈ @Finset.univ κ₀ hκ₀, Polynomial.C (p₀ a : ℂ) *
        mixedCharPolyShiftC (S + Matrix.vecMulVec (v₀ a) (star (v₀ a))) B' =
      mixedCharPolyShiftC S (Fin.cons B₀ B') := by
  intro B₀
  let M₀ : Matrix d d (MvPolynomial (Option (Fin m)) ℂ) :=
    Matrix.scalar d (MvPolynomial.X none) - S.map MvPolynomial.C +
      ∑ j : Fin m, (MvPolynomial.X (some j) : MvPolynomial (Option (Fin m)) ℂ) •
        (B' j).map MvPolynomial.C
  let F : MvPolynomial (Option (Fin (m + 1))) ℂ := detPencilPolyC (m + 1) S (Fin.cons B₀ B')
  have hsplit_F : splitZeroHomC m F =
      (M₀.map Polynomial.C +
        (Polynomial.X : (MvPolynomial (Option (Fin m)) ℂ)[X]) •
          (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℂ)).map
            Polynomial.C).det := by
    dsimp [F, detPencilPolyC]
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [M₀, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply,
      Matrix.sub_apply, Matrix.scalar_apply, Matrix.sum_apply, Matrix.map_apply,
      RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j <;>
      simp [hij, splitZeroHomC, splitZeroVarC] <;>
      ring
  have hcoeff0 :
      (M₀.map Polynomial.C +
        (Polynomial.X : (MvPolynomial (Option (Fin m)) ℂ)[X]) •
          (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℂ)).map
            Polynomial.C).det.coeff 0 = M₀.det := by
    have hev :
        (M₀.map Polynomial.C +
          (Polynomial.X : (MvPolynomial (Option (Fin m)) ℂ)[X]) •
            (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℂ)).map
              Polynomial.C).det.eval 0 = M₀.det := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using hev
  have hdrop_sub :
      dropZeroHomC m (F - MvPolynomial.pderiv (some 0) F) =
        ∑ a ∈ @Finset.univ κ₀ hκ₀, MvPolynomial.C (p₀ a : ℂ) *
          detPencilPolyC m (S + Matrix.vecMulVec (v₀ a) (star (v₀ a))) B' := by
    rw [map_sub, dropZeroHomC_eq_coeff_zero, dropZeroHomC_pderiv_zero_eq_coeff_one, hsplit_F,
      hcoeff0]
    have hp₀_mv : ∑ a ∈ @Finset.univ κ₀ hκ₀,
        (MvPolynomial.C (p₀ a : ℂ) : MvPolynomial (Option (Fin m)) ℂ) = 1 := by
      rw [← map_sum MvPolynomial.C]
      have hpC : ∑ a ∈ @Finset.univ κ₀ hκ₀, (p₀ a : ℂ) = 1 := by exact_mod_cast hp₀
      rw [hpC, map_one]
    have hB₀_mv :
        (B₀.map MvPolynomial.C : Matrix d d (MvPolynomial (Option (Fin m)) ℂ)) =
          ∑ a ∈ @Finset.univ κ₀ hκ₀,
            (MvPolynomial.C (p₀ a : ℂ) : MvPolynomial (Option (Fin m)) ℂ) •
              Matrix.vecMulVec (fun k ↦ MvPolynomial.C (v₀ a k))
                (fun k ↦ MvPolynomial.C (star (v₀ a k))) := by
      ext i j
      simp only [B₀, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, map_sum, map_mul]
    have haff := weighted_sum_det_sub_vecMulVec_gen M₀ (@Finset.univ κ₀ hκ₀)
      (fun a ↦ MvPolynomial.C (p₀ a : ℂ)) (fun a k ↦ MvPolynomial.C (v₀ a k))
      (fun a k ↦ MvPolynomial.C (star (v₀ a k))) hp₀_mv
    dsimp only at haff
    rw [← hB₀_mv] at haff
    rw [← haff]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [detPencilPolyC]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [M₀, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, map_add, map_mul]
    ring
  have heval_drop (G : MvPolynomial (Option (Fin (m + 1))) ℂ) :
      MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) (dropZeroHomC m G) =
        MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0) G := by
    let evm : MvPolynomial (Option (Fin m)) ℂ →+* ℂ[X] :=
      MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X (0 : Fin m → ℂ[X]))
    let evs : MvPolynomial (Option (Fin (m + 1))) ℂ →+* ℂ[X] :=
      MvPolynomial.eval₂Hom Polynomial.C (Option.elim' Polynomial.X (0 : Fin (m + 1) → ℂ[X]))
    change evm (dropZeroHomC m G) = evs G
    induction G using MvPolynomial.induction_on with
    | C r => simp [evm, evs, dropZeroHomC]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p o hp =>
      rw [map_mul, map_mul, hp]
      cases o with
      | none => simp [evm, evs, dropZeroHomC, dropZeroVarC]
      | some i => cases i using Fin.cases <;> simp [evm, evs, dropZeroHomC, dropZeroVarC]
  have hfin_succ : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ :=
    List.ext_getElem (by simp) fun k _ _ ↦ by cases k <;> simp
  rw [mixedCharPolyShiftC, hfin_succ, List.map_cons, prodOneSubPDeriv_cons_swap',
    ← heval_drop,
    show ((List.finRange m).map Fin.succ).map some = (List.finRange m).map (fun j ↦ some j.succ) by
      simp [List.map_map, Function.comp_def],
    dropZeroHomC_prodOneSubPDeriv_succ, hdrop_sub, prodOneSubPDeriv_sum',
    ← MvPolynomial.coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [prodOneSubPDeriv_C_mul', map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.coe_eval₂Hom,
    mixedCharPolyShiftC]

private lemma expectedPoly_succ_aux {m : ℕ} (κ : Fin (m + 1) → Type*) (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin (m + 1), κ i) → ℝ[X]) (p : ∀ i : Fin (m + 1), κ i → ℝ) :
    Polynomial.expectedPoly κ hκ f p =
      ∑ a ∈ @Finset.univ (κ 0) (hκ 0), Polynomial.C (p 0 a) *
        Polynomial.expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
          (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ) := by
  let eqv : (∀ i : Fin (m + 1), κ i) ≃ κ 0 × ∀ j : Fin m, κ j.succ :=
    { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
      invFun := fun z ↦ Fin.cases z.1 z.2
      left_inv := fun x ↦ _root_.funext fun i ↦
        Fin.cases (motive := fun i ↦ Fin.cases (x 0) (fun j ↦ x j.succ) i = x i)
          rfl (fun _ ↦ rfl) i
      right_inv := fun _ ↦ Prod.ext rfl rfl }
  have hbij :
      ∑ x ∈ @Finset.univ (∀ i : Fin (m + 1), κ i) (@Pi.instFintype _ _ _ _ hκ),
          Polynomial.C (∏ i : Fin (m + 1), p i (x i)) * f x =
        ∑ z ∈ @Finset.univ (κ 0) (hκ 0) ×ˢ
            @Finset.univ (∀ j : Fin m, κ j.succ)
              (@Pi.instFintype (Fin m) (fun j ↦ κ j.succ) _ _ fun j ↦ hκ j.succ),
          Polynomial.C (∏ i : Fin (m + 1), p i (eqv.symm z i)) * f (eqv.symm z) :=
    Finset.sum_bij (fun x _ ↦ eqv x) (fun _ _ ↦ Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ eqv.injective h)
      (fun z _ ↦ ⟨eqv.symm z, Finset.mem_univ _, eqv.apply_symm_apply z⟩)
      (fun _ _ ↦ by simp only [Equiv.symm_apply_apply])
  rw [Polynomial.expectedPoly_def, hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Polynomial.expectedPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [eqv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Polynomial.C_mul, mul_assoc]

/-- **Complex Rank-1 Expectation Identity (MSS Theorem 4.1)**: for independent complex rank-1
random outer products `v i (x i) (v i (x i))ᴴ` with coordinate weights summing to `1`, the
expected real-projected characteristic polynomial equals `mixedCharPolyShiftRe S B`. -/
theorem expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe
    {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {m : ℕ} (S : Matrix d d ℂ) (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
      (v : ∀ i : Fin m, κ i → d → ℂ) (p : ∀ i : Fin m, κ i → ℝ),
      (∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) →
      Polynomial.expectedPoly κ hκ
        (fun x ↦ rePoly (S + ∑ i : Fin m,
          Matrix.vecMulVec (v i (x i)) (star (v i (x i))) : Matrix d d ℂ).charpoly) p =
        mixedCharPolyShiftRe S
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (star (v i a)))
  | 0, S, κ, hκ, _, p, _ => by
    rw [Polynomial.expectedPoly_zero, mixedCharPolyShiftRe, mixedCharPolyShiftC_zero]
    simp
  | m + 1, S, κ, hκ, v, p, hp_sum => by
    rw [expectedPoly_succ_aux]
    have hinner (a : κ 0) :
        Polynomial.expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
            (fun y ↦ rePoly (S + ∑ i : Fin (m + 1),
              Matrix.vecMulVec (v i (Fin.cases a y i))
                (star (v i (Fin.cases a y i))) : Matrix d d ℂ).charpoly)
            (fun j ↦ p j.succ) =
          mixedCharPolyShiftRe (S + Matrix.vecMulVec (v 0 a) (star (v 0 a)))
            (fun j : Fin m ↦ ∑ b ∈ @Finset.univ (κ j.succ) (hκ j.succ),
              p j.succ b • Matrix.vecMulVec (v j.succ b) (star (v j.succ b))) := by
      have heq :
          (fun y : ∀ j : Fin m, κ j.succ ↦
            rePoly (S + ∑ i : Fin (m + 1),
              Matrix.vecMulVec (v i (Fin.cases a y i))
                (star (v i (Fin.cases a y i))) : Matrix d d ℂ).charpoly) =
          (fun y : ∀ j : Fin m, κ j.succ ↦
            rePoly ((S + Matrix.vecMulVec (v 0 a) (star (v 0 a))) + ∑ j : Fin m,
              Matrix.vecMulVec (v j.succ (y j)) (star (v j.succ (y j))) : Matrix d d ℂ).charpoly) :=
        _root_.funext fun y ↦ by
          congr 2
          rw [Fin.sum_univ_succ, add_assoc]
          simp only [Fin.cases_zero, Fin.cases_succ]
      rw [heq]
      exact expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe
        (S + Matrix.vecMulVec (v 0 a) (star (v 0 a)))
        (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ) (fun j ↦ v j.succ) (fun j ↦ p j.succ)
        (fun j ↦ hp_sum j.succ)
    simp_rw [hinner]
    have hcons :
        (fun i : Fin (m + 1) ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
          p i a • Matrix.vecMulVec (v i a) (star (v i a))) =
        Fin.cons (∑ a ∈ @Finset.univ (κ 0) (hκ 0),
            p 0 a • Matrix.vecMulVec (v 0 a) (star (v 0 a)))
          (fun j : Fin m ↦ ∑ b ∈ @Finset.univ (κ j.succ) (hκ j.succ),
            p j.succ b • Matrix.vecMulVec (v j.succ b) (star (v j.succ b))) := by
      ext i a b
      cases i using Fin.cases <;> rfl
    rw [hcons, mixedCharPolyShiftRe, ← sum_mixedCharPolyShiftC_rankOne_eq_cons (hκ 0) S _ (v 0)
      (p 0) (hp_sum 0), rePoly_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (rePoly_C_real_mul (p 0 a) _).symm

/-- **Complex Interlacing-Family Realization (MSS Theorem 4.4)**: for independent complex rank-1
random vectors `v i` with probability weights `p i`, there exists a positive-probability selection
`x` whose outer-product sum is bounded in the Loewner order by `(mixedCharPolyRe B).maxRoot • 1`. -/
theorem exists_sumVecMulVec_le_maxRoot_mixedCharPolyRe_smul_one
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℂ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) ≤
        (mixedCharPolyRe
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (star (v i a)))).maxRoot • (1 : Matrix d d ℂ) := by
  classical
  have hM_herm (x : ∀ i : Fin m, κ i) :
      (∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i)))).IsHermitian :=
    Finset.sum_induction _ Matrix.IsHermitian (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isHermitian_zero
      fun i _ ↦ (Matrix.posSemidef_vecMulVec_self_star (v i (x i))).isHermitian
  let f : (∀ i : Fin m, κ i) → ℝ[X] :=
    fun x ↦ rePoly (∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i)))).charpoly
  rcases Nat.eq_zero_or_pos (Fintype.card d) with hcard0 | hcard_pos
  · have hex (i : Fin m) : ∃ a : κ i, 0 < p i a := by
      by_contra! hle
      have hzero : ∀ a ∈ @Finset.univ (κ i) (hκ i), p i a = 0 :=
        fun a _ ↦ le_antisymm (hle a) (hp_nn i a)
      exact zero_ne_one ((Finset.sum_eq_zero hzero).symm.trans (hp_sum i))
    choose x hx using hex
    have hemp := Fintype.card_eq_zero_iff.mp hcard0
    refine ⟨x, hx, ?_⟩
    have heq : ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i))) =
        (mixedCharPolyRe
          (fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
            p i a • Matrix.vecMulVec (v i a) (star (v i a)))).maxRoot • (1 : Matrix d d ℂ) :=
      Matrix.ext fun a ↦ False.elim (hemp.false a)
    rw [heq]
  · have hf_pos (x : ∀ i : Fin m, κ i) : (f x).IsPosLeadRealRooted :=
      rePoly_charpoly_isPosLeadRealRooted (hM_herm x)
    have hdeg (x : ∀ i : Fin m, κ i) : (f x).natDegree = Fintype.card d :=
      rePoly_charpoly_natDegree (hM_herm x)
    have hp_pos (i : Fin m) : 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a := by
      rw [hp_sum i]; exact zero_lt_one
    have hsplits (w : ∀ i : Fin m, κ i → ℝ) (hw_nn : ∀ i a, 0 ≤ w i a) :
        (Polynomial.expectedPoly κ hκ f w).Splits := by
      by_cases hw_pos : ∀ i : Fin m, 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), w i a
      · let s : Fin m → ℝ := fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), w i a
        let q : ∀ i : Fin m, κ i → ℝ := fun i a ↦ w i a / s i
        have hq_nn (i : Fin m) (a : κ i) : 0 ≤ q i a := div_nonneg (hw_nn i a) (hw_pos i).le
        have hq_sum (i : Fin m) : ∑ a ∈ @Finset.univ (κ i) (hκ i), q i a = 1 := by
          simp only [q, ← Finset.sum_div]; exact div_self (hw_pos i).ne'
        have hexp_eq : Polynomial.expectedPoly κ hκ f w =
            Polynomial.C (∏ i : Fin m, s i) * Polynomial.expectedPoly κ hκ f q := by
          rw [Polynomial.expectedPoly_def, Polynomial.expectedPoly_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc, ← Polynomial.C_mul, ← Finset.prod_mul_distrib]
          congr 2
          exact Finset.prod_congr rfl fun i _ ↦ (mul_div_cancel₀ (w i (x i)) (hw_pos i).ne').symm
        have hf_zero : f = fun x ↦ rePoly ((0 : Matrix d d ℂ) +
            ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (star (v i (x i)))).charpoly := by
          ext x; simp [f]
        rw [hexp_eq, hf_zero, expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe 0 κ hκ v q hq_sum]
        have hB_psd (i : Fin m) :
            (∑ a ∈ @Finset.univ (κ i) (hκ i),
              q i a • Matrix.vecMulVec (v i a) (star (v i a))).PosSemidef :=
          Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
            Matrix.PosSemidef.zero
            fun a _ ↦ (Matrix.posSemidef_vecMulVec_self_star (v i a)).smul (hq_nn i a)
        exact (mixedCharPolyShiftRe_isPosLeadRealRooted Matrix.isHermitian_zero hB_psd).splits.C_mul
          _
      · push Not at hw_pos
        obtain ⟨i₀, hi₀⟩ := hw_pos
        have hi₀_sum0 : ∑ a ∈ @Finset.univ (κ i₀) (hκ i₀), w i₀ a = 0 :=
          le_antisymm hi₀ (Finset.sum_nonneg fun a _ ↦ hw_nn i₀ a)
        have hi₀_zero : ∀ a ∈ @Finset.univ (κ i₀) (hκ i₀), w i₀ a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw_nn i₀ a).mp hi₀_sum0
        have hexp0 : Polynomial.expectedPoly κ hκ f w = 0 := by
          rw [Polynomial.expectedPoly_def]
          exact Finset.sum_eq_zero fun x _ ↦ by
            rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀_zero (x i₀) (Finset.mem_univ _))]
            simp
        rw [hexp0]
        exact Polynomial.Splits.zero
    obtain ⟨_, _, x, hx_pos, hx_le⟩ :=
      Polynomial.exists_choice_maxRoot_le_expectedPoly_of_weighted_splits
        κ hκ f p hcard_pos hf_pos hdeg hp_nn hp_pos hsplits
    have hf_zero : f = fun y ↦ rePoly ((0 : Matrix d d ℂ) +
        ∑ i : Fin m, Matrix.vecMulVec (v i (y i)) (star (v i (y i)))).charpoly := by
      ext y; simp [f]
    rw [hf_zero, expectation_rePoly_charpoly_eq_mixedCharPolyShiftRe 0 κ hκ v p hp_sum] at hx_le
    have hx_le' : (f x).maxRoot ≤
        (mixedCharPolyRe fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i),
          p i a • Matrix.vecMulVec (v i a) (star (v i a))).maxRoot := by
      simpa [f, mixedCharPolyRe] using hx_le
    exact ⟨x, hx_pos, le_smul_one_of_maxRoot_rePoly_charpoly_le (hM_herm x) hx_le'⟩

end ExpectationAndSelection

/-! ### 4. Concrete Complex Base-Case Witness -/

section Witnesses

/-- Concrete `2 × 2` complex diagonal witness: for the orthogonal Hermitian projections
`E₀₀ = diag(1, 0)` and `E₁₁ = diag(0, 1)` in `Matrix (Fin 2) (Fin 2) ℂ`,
`mixedCharPolyRe ![E₀₀, E₁₁] = (X - C 1) ^ 2` with maximum root `1`. -/
private theorem mixedCharPolyRe_diag_complex_witness :
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![Matrix.diagonal ![(1 : ℂ), 0], Matrix.diagonal ![(0 : ℂ), 1]]
    mixedCharPolyRe B = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 ∧
      (mixedCharPolyRe B).maxRoot = 1 := by
  dsimp only
  set B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.diagonal ![(1 : ℂ), 0], Matrix.diagonal ![(0 : ℂ), 1]]
  have hdet : detPencilPolyC 2 (0 : Matrix (Fin 2) (Fin 2) ℂ) B =
      (MvPolynomial.X none + MvPolynomial.X (some 0)) *
        (MvPolynomial.X none + MvPolynomial.X (some 1)) := by
    rw [detPencilPolyC_def, Matrix.det_fin_two]
    simp [B, Fin.sum_univ_two, Matrix.scalar_apply]
  have hmixC : mixedCharPolyShiftC (0 : Matrix (Fin 2) (Fin 2) ℂ) B =
      ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2).map (algebraMap ℝ ℂ) := by
    rw [mixedCharPolyShiftC_def, hdet]
    have hpd : MvPolynomial.prodOneSubPDeriv ((List.finRange 2).map some)
        (((MvPolynomial.X none : MvPolynomial (Option (Fin 2)) ℂ) + MvPolynomial.X (some 0)) *
          (MvPolynomial.X none + MvPolynomial.X (some 1))) =
        (MvPolynomial.X none + MvPolynomial.X (some 0) - 1) *
          (MvPolynomial.X none + MvPolynomial.X (some 1) - 1) := by
      have hlist : (List.finRange 2).map some = [some (0 : Fin 2), some 1] := by decide
      rw [hlist]
      have h01 : (some (0 : Fin 2) : Option (Fin 2)) ≠ some 1 := by decide
      have h10 : (some (1 : Fin 2) : Option (Fin 2)) ≠ some 0 := by decide
      have hn0 : (none : Option (Fin 2)) ≠ some 0 := by simp
      have hn1 : (none : Option (Fin 2)) ≠ some 1 := by simp
      simp [h01, h10, hn0, hn1]
      ring
    rw [hpd, ← MvPolynomial.coe_eval₂Hom]
    simp [sq]
  have hmix : mixedCharPolyRe B = (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 := by
    rw [mixedCharPolyRe_def, mixedCharPolyShiftRe_def, hmixC, rePoly_map_ofReal]
  have hmax : (mixedCharPolyRe B).maxRoot = 1 := by
    rw [hmix]
    have hpos : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2).IsPosLeadRealRooted := by
      refine ⟨(Polynomial.Splits.X_sub_C (1 : ℝ)).pow 2, ?_⟩
      rw [Polynomial.leadingCoeff_pow, (Polynomial.monic_X_sub_C (1 : ℝ)).leadingCoeff, one_pow]
      exact zero_lt_one
    refine le_antisymm ?_ ?_
    · rw [Polynomial.maxRoot_le_iff_forall_mem_roots hpos (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; decide)]
      intro r hr
      rw [Polynomial.roots_pow, Multiset.mem_nsmul, Polynomial.roots_X_sub_C,
        Multiset.mem_singleton] at hr
      linarith [hr.2]
    · refine Polynomial.le_maxRoot_of_mem_roots hpos (by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; decide) ?_
      rw [Polynomial.roots_pow, Multiset.mem_nsmul, Polynomial.roots_X_sub_C,
        Multiset.mem_singleton]
      exact ⟨by decide, rfl⟩
  exact ⟨hmix, hmax⟩

end Witnesses

end PaperLib.Matrix

end
