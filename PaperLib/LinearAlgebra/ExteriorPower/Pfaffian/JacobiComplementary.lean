/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Jacobi's Complementary Minor Identity for Pfaffians

Let `R` be a commutative ring and let `G` be a `2(k + m) × 2(k + m)` alternating matrix
(`Gᵀ = -G` and `∀ i, G i i = 0`). This module establishes the characteristic-free Pfaffian
analogue of Jacobi's complementary minor identity together with its congruence and jet-projection
forms:

* **Inversion preserves the alternating property**: for any alternating `2m × 2m` matrix `G` with
  `IsUnit G.det`, `G.pfaffian` is a unit (`Matrix.isUnit_pfaffian_of_isUnit_det`), `(G⁻¹)ᵀ = -G⁻¹`
  (`Matrix.transpose_inv_of_isAlt`), and `∀ i, G⁻¹ i i = 0` (`Matrix.diag_inv_of_isAlt`, proved
  characteristic-freely via `Matrix.pfaffianAdjugate`).
* **Universal adjugate and inverse Jacobi identities**: partitioning `Fin (2 * (k + m))` into its
  initial block `e₁ : Fin (2 * k) → Fin (2 * (k + m))` and trailing block
  `e₂ : Fin (2 * m) → Fin (2 * (k + m))`, every alternating matrix `G` over any commutative ring
  satisfies
  `(-(pfaffianAdjugate G).submatrix e₂ e₂).pfaffian * G.pfaffian =
    G.pfaffian ^ m * (G.submatrix e₁ e₁).pfaffian`
  (`Matrix.pfaffian_neg_submatrix_pfaffianAdjugate_mul`), and whenever `IsUnit G.det`,
  `(-(G⁻¹.submatrix e₂ e₂)).pfaffian * G.pfaffian = (G.submatrix e₁ e₁).pfaffian`
  (`Matrix.pfaffian_neg_submatrix_inv_mul_pfaffian`), with field division forms
  `Matrix.pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv` and
  `Matrix.pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv_of_pfaffian_ne_zero`, plus the
  permutation-indexed complementary subset form
  `Matrix.pfaffian_neg_submatrix_inv_perm_mul_pfaffian`.
* **General congruence and complementary jet form**: if `G' = Pᵀ * G * P` with `IsUnit P.det` and
  `J : Matrix (Fin (2 * m)) (Fin (2 * (k + m))) R` satisfies `J * P = [0 | H]`, then
  `P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian * G.pfaffian = H.det * (G'.submatrix e₁ e₁).pfaffian`
  (`Matrix.pfaffian_neg_mul_inv_mul_transpose_of_congr`), yielding
  `H.det * (G'.submatrix e₁ e₁).pfaffian / G.pfaffian = P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian`
  over any field (`Matrix.det_mul_pfaffian_submatrix_congr_div_pfaffian`, and its unimodular
  specialization `Matrix.det_mul_pfaffian_submatrix_congr_div_pfaffian_of_det_eq_one`).
* **Non-vacuity and sign-sharpness witnesses**: an explicit non-block-diagonal `4 × 4` alternating
  matrix `Matrix.jacobiWitnessFour` over `ℚ` verifying that both sides of the identity equal
  `-1 / 3 ≠ 0`, and proving that omitting the minus sign on `-(G⁻¹.submatrix e₂ e₂)` fails for odd
  `m = 1`.

## Main declarations

* `Matrix.isUnit_pfaffian_of_isUnit_det`, `Matrix.pfaffian_ne_zero_iff_det_ne_zero`,
  `Matrix.transpose_inv_of_isAlt`, `Matrix.diag_inv_of_isAlt`, `Matrix.isAlternating_inv`
* `Matrix.pfaffian_neg_submatrix_pfaffianAdjugate_mul`,
  `Matrix.pfaffian_neg_submatrix_inv_mul_pfaffian`,
  `Matrix.pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv`,
  `Matrix.pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv_of_pfaffian_ne_zero`,
  `Matrix.pfaffian_neg_submatrix_inv_perm_mul_pfaffian`
* `Matrix.pfaffian_neg_mul_inv_mul_transpose_of_congr`,
  `Matrix.det_mul_pfaffian_submatrix_congr_div_pfaffian`,
  `Matrix.det_mul_pfaffian_submatrix_congr_div_pfaffian_of_det_eq_one`
* `Matrix.jacobiWitnessFour`, `Matrix.jacobiWitnessFour_def`,
  `Matrix.transpose_jacobiWitnessFour`, `Matrix.diag_jacobiWitnessFour`,
  `Matrix.pfaffian_jacobiWitnessFour`,
  `Matrix.pfaffian_submatrix_div_pfaffian_jacobiWitnessFour`,
  `Matrix.pfaffian_submatrix_div_pfaffian_ne_pfaffian_inv_jacobiWitnessFour`

## References

* E. M. Rains, *Correlation functions for symmetrized increasing subsequences* (2000).
* M. Ishikawa and M. Wakayama, *Applications of minor summation formula III: Plücker relations,
  lattice paths and Pfaffian identities*, J. Combin. Theory Ser. A 113 (2006), 113–155.
* A. Borodin and E. M. Rains, *Eynard–Mehta theorem, Schur process, and their Pfaffian analogs*,
  J. Stat. Phys. 121 (2005), 291–317.
* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Alternating Property of the Inverse Matrix -/

section InverseAlternating

variable {R : Type*} [CommRing R]

/-- If an alternating `2m × 2m` matrix `G` has unit determinant over a commutative ring `R`, then
its Pfaffian `G.pfaffian` is a unit in `R` (by Cayley's identity `G.pfaffian ^ 2 = G.det`). -/
theorem isUnit_pfaffian_of_isUnit_det {m : ℕ} {G : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hu : IsUnit G.det) :
    IsUnit G.pfaffian := by
  rw [← pfaffian_sq_eq_det hG hd, sq] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Over an integral domain `R`, an alternating `2m × 2m` matrix `G` has nonzero Pfaffian if and
only if it has nonzero determinant. -/
theorem pfaffian_ne_zero_iff_det_ne_zero [IsDomain R] {m : ℕ}
    {G : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) :
    G.pfaffian ≠ 0 ↔ G.det ≠ 0 := by
  rw [← pfaffian_sq_eq_det hG hd]
  exact (pow_ne_zero_iff two_ne_zero).symm

/-- The nonsingular inverse of a skew-symmetric matrix (`Gᵀ = -G` with `IsUnit G.det`) over any
commutative ring is skew-symmetric: `(G⁻¹)ᵀ = -G⁻¹`. -/
theorem transpose_inv_of_isAlt {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n R} (hG : Gᵀ = -G) (hu : IsUnit G.det) :
    (G⁻¹)ᵀ = -G⁻¹ := by
  have hmul : (G⁻¹)ᵀ * (-G) = 1 := by
    have h := congrArg Matrix.transpose (mul_nonsing_inv G hu)
    rwa [transpose_mul, hG, transpose_one] at h
  have hneg : (-(G⁻¹)ᵀ) * G = 1 := by
    simpa only [Matrix.neg_mul, Matrix.mul_neg] using hmul
  calc (G⁻¹)ᵀ
      = -(-(G⁻¹)ᵀ) := (neg_neg _).symm
    _ = -((-(G⁻¹)ᵀ) * (G * G⁻¹)) := by rw [mul_nonsing_inv G hu, Matrix.mul_one]
    _ = -(((-(G⁻¹)ᵀ) * G) * G⁻¹) := by rw [Matrix.mul_assoc]
    _ = -G⁻¹ := by rw [hneg, Matrix.one_mul]

/-- The nonsingular inverse of an alternating `2m × 2m` matrix over any commutative ring (of
arbitrary characteristic, including characteristic `2`) has zero diagonal. -/
theorem diag_inv_of_isAlt {m : ℕ} {G : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hu : IsUnit G.det) (i : Fin (2 * m)) :
    G⁻¹ i i = 0 := by
  have hpf : IsUnit G.pfaffian := isUnit_pfaffian_of_isUnit_det hG hd hu
  have hadj := pfaffianAdjugate_eq_pfaffian_smul_inv (isAlternating_iff.mpr ⟨hG, hd⟩) hu
  have h0 : G.pfaffian * G⁻¹ i i = 0 := by
    have hi := congrFun (congrFun hadj.symm i) i
    simpa only [Matrix.smul_apply, smul_eq_mul, pfaffianAdjugate_apply_diag] using hi
  exact hpf.mul_right_eq_zero.mp h0

/-- The nonsingular inverse of an alternating `2m × 2m` matrix over any commutative ring is
alternating. -/
theorem isAlternating_inv {m : ℕ} {G : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hG : G.IsAlternating) (hu : IsUnit G.det) :
    G⁻¹.IsAlternating :=
  isAlternating_iff.mpr
    ⟨transpose_inv_of_isAlt hG.transpose_eq_neg hu,
      diag_inv_of_isAlt hG.transpose_eq_neg hG.diag_eq_zero hu⟩

end InverseAlternating

/-! ### 2. Jacobi's Block Complementary Minor Identity for Pfaffians -/

section BlockComplementary

private theorem pfaffian_neg_submatrix_inv_mul_pfaffian_of_isDomain
    {R : Type*} [CommRing R] [IsDomain R] {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hu : IsUnit G.det) :
    (-(G⁻¹.submatrix
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))).pfaffian *
      G.pfaffian =
      (G.submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian := by
  let e : Fin (2 * k) ⊕ Fin (2 * m) ≃ Fin (2 * (k + m)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 k m).symm)
  let A : Matrix (Fin (2 * k)) (Fin (2 * k)) R := G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let B : Matrix (Fin (2 * k)) (Fin (2 * m)) R := G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let C : Matrix (Fin (2 * m)) (Fin (2 * k)) R := G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) R := G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  let P : Matrix (Fin (2 * k)) (Fin (2 * k)) R := G⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let Q : Matrix (Fin (2 * k)) (Fin (2 * m)) R := G⁻¹.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let R' : Matrix (Fin (2 * m)) (Fin (2 * k)) R := G⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let S : Matrix (Fin (2 * m)) (Fin (2 * m)) R := G⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hGinv_tr : (G⁻¹)ᵀ = -G⁻¹ := transpose_inv_of_isAlt hG hu
  have hGinv_diag : ∀ i, G⁻¹ i i = 0 := diag_inv_of_isAlt hG hd hu
  have hA_tr : Aᵀ = -A := by
    ext i j
    simpa only [A, transpose_apply, submatrix_apply, Function.comp_apply, Matrix.neg_apply] using
      congrFun (congrFun hG (e (.inl i))) (e (.inl j))
  have hA_diag : ∀ i, A i i = 0 := fun i ↦ hd (e (.inl i))
  have hC_eq : C = -Bᵀ := by
    ext i j
    simpa only [C, B, transpose_apply, submatrix_apply, Function.comp_apply, Matrix.neg_apply] using
      congrFun (congrFun hG (e (.inl j))) (e (.inr i))
  have hS_tr : Sᵀ = -S := by
    ext i j
    simpa only [S, transpose_apply, submatrix_apply, Function.comp_apply, Matrix.neg_apply] using
      congrFun (congrFun hGinv_tr (e (.inr i))) (e (.inr j))
  have hS_diag : ∀ i, S i i = 0 := fun i ↦ hGinv_diag (e (.inr i))
  have hG_blocks : G.submatrix e e = fromBlocks A B C D := by
    ext u v; rcases u with u | u <;> rcases v with v | v <;> rfl
  have hGinv_blocks : G⁻¹.submatrix e e = fromBlocks P Q R' S := by
    ext u v; rcases u with u | u <;> rcases v with v | v <;> rfl
  have hmul_blocks : fromBlocks A B C D * fromBlocks P Q R' S = 1 := by
    rw [← hG_blocks, ← hGinv_blocks, Matrix.submatrix_mul_equiv G G⁻¹ _ e _,
      mul_nonsing_inv G hu, Matrix.submatrix_one_equiv]
  rw [fromBlocks_multiply, ← fromBlocks_one] at hmul_blocks
  have hAQBS : A * Q + B * S = 0 := by
    ext i j
    have h := congrFun (congrFun hmul_blocks (.inl i)) (.inr j)
    simpa only [fromBlocks_apply₁₂] using h
  have hCQDS : C * Q + D * S = 1 := by
    ext i j
    have h := congrFun (congrFun hmul_blocks (.inr i)) (.inr j)
    simpa only [fromBlocks_apply₂₂] using h
  let X : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R :=
    (fromBlocks (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) R) Q 0 S).submatrix e.symm e.symm
  have hX_blocks : X.submatrix e e = fromBlocks 1 Q 0 S := by
    ext u v; simp [X]
  have hXGX_blocks : (Xᵀ * G * X).submatrix e e = fromBlocks A 0 0 (-S) := by
    have hsub1 : (Xᵀ * G * X).submatrix e e =
        (X.submatrix e e)ᵀ * ((G.submatrix e e) * (X.submatrix e e)) := by
      rw [Matrix.mul_assoc Xᵀ G X, ← Matrix.submatrix_mul_equiv Xᵀ (G * X) _ e _,
        ← Matrix.submatrix_mul_equiv G X _ e _, ← Matrix.transpose_submatrix X e e]
    rw [hsub1, hX_blocks, hG_blocks, fromBlocks_transpose, transpose_one, transpose_zero, hS_tr,
      fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_zero,
      add_zero, add_zero, hAQBS, hCQDS, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
    have h21 : Qᵀ * A + -S * C = 0 := by
      have htr := congrArg Matrix.transpose hAQBS
      rw [transpose_add, transpose_mul, transpose_mul, transpose_zero, hA_tr, hS_tr] at htr
      calc Qᵀ * A + -S * C
          = Qᵀ * A + -S * (-Bᵀ) := by rw [hC_eq]
        _ = -(Qᵀ * (-A) + (-S) * Bᵀ) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_add, neg_neg]
        _ = -0 := by rw [htr]
        _ = 0 := neg_zero
    rw [h21]
  have hXGX_eq : Xᵀ * G * X =
      (blockDiagFin A (-S)).submatrix (finCongr (Nat.mul_add 2 k m))
        (finCongr (Nat.mul_add 2 k m)) := by
    ext i j
    have hij := congrFun (congrFun hXGX_blocks (e.symm i)) (e.symm j)
    simp only [submatrix_apply, Equiv.apply_symm_apply] at hij
    rw [hij, blockDiagFin_def, submatrix_apply, submatrix_apply]
    rfl
  have hnegS_tr : (-S)ᵀ = -(-S) := by rw [transpose_neg, hS_tr]
  have hnegS_diag : ∀ i, (-S) i i = 0 := fun i ↦ by rw [Matrix.neg_apply, hS_diag i, neg_zero]
  have hdet_negS : (-S).det = S.det := by
    rw [← neg_one_smul R S, det_smul, Fintype.card_fin, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]
  have hX_det : X.det = (-S).pfaffian ^ 2 := by
    have h1 : X.det = (X.submatrix e e).det := (det_submatrix_equiv_self e X).symm
    rw [h1, hX_blocks, det_fromBlocks_zero₂₁, det_one, one_mul, ← hdet_negS,
      pfaffian_sq_eq_det hnegS_tr hnegS_diag]
  have hpf_eq : (-S).pfaffian ^ 2 * G.pfaffian = A.pfaffian * (-S).pfaffian := by
    have h1 := pfaffian_transpose_mul_mul hG hd X
    rw [hXGX_eq, pfaffian_blockDiagFin, hX_det] at h1
    exact h1.symm
  change (-S).pfaffian * G.pfaffian = A.pfaffian
  by_cases hSpf : (-S).pfaffian = 0
  · have hSdet : S.det = 0 := by
      rw [← hdet_negS, ← pfaffian_sq_eq_det hnegS_tr hnegS_diag, hSpf, zero_pow two_ne_zero]
    have hAdet : A.det = 0 := by
      let σ : Equiv.Perm (Fin (2 * (k + m))) := 1
      have hjac := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv
        G hu ((Equiv.sumComm (Fin (2 * m)) (Fin (2 * k))).trans e) σ σ
      have hA_eq : G.submatrix (⇑σ ∘ ⇑((Equiv.sumComm _ _).trans e) ∘ Sum.inr)
          (⇑σ ∘ ⇑((Equiv.sumComm _ _).trans e) ∘ Sum.inr) = A := rfl
      have hS_eq : G⁻¹.submatrix (⇑σ ∘ ⇑((Equiv.sumComm _ _).trans e) ∘ Sum.inl)
          (⇑σ ∘ ⇑((Equiv.sumComm _ _).trans e) ∘ Sum.inl) = S := rfl
      rw [hA_eq, hS_eq, hSdet, mul_zero] at hjac
      exact hjac
    have hApf : A.pfaffian = 0 := by
      have hsq : A.pfaffian ^ 2 = 0 := by rw [pfaffian_sq_eq_det hA_tr hA_diag, hAdet]
      exact eq_zero_of_pow_eq_zero hsq
    rw [hSpf, zero_mul, hApf]
  · refine mul_right_cancel₀ hSpf ?_
    calc ((-S).pfaffian * G.pfaffian) * (-S).pfaffian
        = (-S).pfaffian ^ 2 * G.pfaffian := by ring
      _ = A.pfaffian * (-S).pfaffian := hpf_eq

private theorem map_ofStrictUpper_eval₂Hom_jacobi {n : ℕ} {S : Type*} [CommRing S]
    (f : ℤ →+* S) (B : Matrix (Fin n) (Fin n) S) (hB : Bᵀ = -B) (hd : ∀ i, B i i = 0) :
    (ofStrictUpper
      (MvPolynomial.X : StrictUpperIdx n → MvPolynomial (StrictUpperIdx n) ℤ)).map
      (MvPolynomial.eval₂Hom f (fun p : StrictUpperIdx n ↦ B p.val.1 p.val.2)) = B := by
  have htr :
      (ofStrictUpper
        (MvPolynomial.X : StrictUpperIdx n → MvPolynomial (StrictUpperIdx n) ℤ))ᵀ =
        -ofStrictUpper MvPolynomial.X :=
    transpose_ofStrictUpper MvPolynomial.X
  refine ext_of_lt_of_transpose_eq_neg
    (transpose_map_of_transpose_eq_neg _ htr) hB
    (fun i ↦ by rw [Matrix.map_apply, ofStrictUpper_apply_diag, map_zero]) hd fun i j hij ↦ ?_
  rw [Matrix.map_apply, ofStrictUpper_apply_of_lt MvPolynomial.X ⟨(i, j), hij⟩]
  exact MvPolynomial.eval₂Hom_X' f (fun p : StrictUpperIdx n ↦ B p.val.1 p.val.2) ⟨(i, j), hij⟩

section CommRing

variable {R : Type*} [CommRing R]

/-- **Universal polynomial Jacobi complementary minor identity for the Pfaffian adjugate.** Over
*every* commutative ring `R` (without requiring `G` to be invertible or `R` to be an integral
domain), every alternating `2(k + m) × 2(k + m)` matrix `G` satisfies
`(-(pfaffianAdjugate G).submatrix e₂ e₂).pfaffian * G.pfaffian =
  G.pfaffian ^ m * (G.submatrix e₁ e₁).pfaffian`,
where `e₁` and `e₂` embed the initial `2k` and trailing `2m` indices into `Fin (2 * (k + m))`. -/
theorem pfaffian_neg_submatrix_pfaffianAdjugate_mul {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) :
    (-((pfaffianAdjugate G).submatrix
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))).pfaffian *
      G.pfaffian =
      G.pfaffian ^ m *
        (G.submatrix
          (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
          (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian := by
  let e₁ : Fin (2 * k) → Fin (2 * (k + m)) :=
    fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i)
  let e₂ : Fin (2 * m) → Fin (2 * (k + m)) :=
    fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)
  set U : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m)))
      (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ) :=
    ofStrictUpper MvPolynomial.X
  have hU_tr : Uᵀ = -U := transpose_ofStrictUpper MvPolynomial.X
  have hU_diag : ∀ i, U i i = 0 := ofStrictUpper_apply_diag MvPolynomial.X
  have hU_det_ne : U.det ≠ 0 := by
    intro h0
    set ψ : MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ →+* ℤ :=
      MvPolynomial.eval₂Hom (RingHom.id ℤ)
        (fun p : StrictUpperIdx (2 * (k + m)) ↦ altSymplectic ℤ (k + m) p.val.1 p.val.2)
    have hU_psi : U.map ψ = altSymplectic ℤ (k + m) :=
      map_ofStrictUpper_eval₂Hom_jacobi (RingHom.id ℤ) (altSymplectic ℤ (k + m))
        (transpose_altSymplectic ℤ (k + m)) (altSymplectic_apply_self ℤ (k + m))
    have hdet1 : ψ U.det = 1 := by
      rw [ψ.map_det, RingHom.mapMatrix_apply, hU_psi, det_altSymplectic]
    rw [h0, map_zero] at hdet1
    exact zero_ne_one hdet1
  set ι : MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ →+*
      FractionRing (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ) :=
    algebraMap (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ)
      (FractionRing (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ))
  have hinj : Function.Injective ι :=
    IsFractionRing.injective (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ)
      (FractionRing (MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ))
  have hUF_tr : (U.map ι)ᵀ = -(U.map ι) := transpose_map_of_transpose_eq_neg ι hU_tr
  have hUF_diag : ∀ i, (U.map ι) i i = 0 := fun i ↦ by rw [Matrix.map_apply, hU_diag, map_zero]
  have hUF_det_unit : IsUnit (U.map ι).det := by
    refine IsUnit.mk0 _ ?_
    have hdet_map : ι U.det = (U.map ι).det := by rw [ι.map_det, RingHom.mapMatrix_apply]
    rw [← hdet_map]
    exact fun h ↦ hU_det_ne (hinj (h.trans (map_zero ι).symm))
  have hUF_inv := pfaffian_neg_submatrix_inv_mul_pfaffian_of_isDomain hUF_tr hUF_diag hUF_det_unit
  have hUF_adj : pfaffianAdjugate (U.map ι) = (U.map ι).pfaffian • (U.map ι)⁻¹ :=
    pfaffianAdjugate_eq_pfaffian_smul_inv (isAlternating_iff.mpr ⟨hUF_tr, hUF_diag⟩) hUF_det_unit
  have hUF_eq :
      (-((pfaffianAdjugate (U.map ι)).submatrix e₂ e₂)).pfaffian * (U.map ι).pfaffian =
        (U.map ι).pfaffian ^ m * ((U.map ι).submatrix e₁ e₁).pfaffian := by
    have hsub : -((pfaffianAdjugate (U.map ι)).submatrix e₂ e₂) =
        (U.map ι).pfaffian • (-((U.map ι)⁻¹.submatrix e₂ e₂)) := by
      ext i j; simp [hUF_adj]
    rw [hsub, pfaffian_smul, mul_assoc, hUF_inv]
  have hU_eq :
      (-((pfaffianAdjugate U).submatrix e₂ e₂)).pfaffian * U.pfaffian =
        U.pfaffian ^ m * (U.submatrix e₁ e₁).pfaffian := by
    apply hinj
    rw [map_mul, map_mul, map_pow, ι.map_pfaffian, ι.map_pfaffian, ι.map_pfaffian]
    have hmap2 : (-((pfaffianAdjugate U).submatrix e₂ e₂)).map ι =
        -((pfaffianAdjugate (U.map ι)).submatrix e₂ e₂) := by
      ext i j
      rw [Matrix.map_apply, Matrix.neg_apply, submatrix_apply, map_neg, Matrix.neg_apply,
        submatrix_apply]
      have h := congrFun (congrFun (ι.map_pfaffianAdjugate U) (e₂ i)) (e₂ j)
      rw [Matrix.map_apply] at h
      rw [h]
    have hmap1 : (U.submatrix e₁ e₁).map ι = (U.map ι).submatrix e₁ e₁ := rfl
    rw [hmap2, hmap1]
    exact hUF_eq
  set φ : MvPolynomial (StrictUpperIdx (2 * (k + m))) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : StrictUpperIdx (2 * (k +
        m)) ↦ G p.val.1 p.val.2)
  have hU_phi : U.map φ = G := map_ofStrictUpper_eval₂Hom_jacobi (Int.castRingHom R) G hG hd
  have hphi := congrArg φ hU_eq
  rw [map_mul, map_mul, map_pow, φ.map_pfaffian, φ.map_pfaffian, φ.map_pfaffian, hU_phi] at hphi
  have hmap2 : (-((pfaffianAdjugate U).submatrix e₂ e₂)).map φ =
      -((pfaffianAdjugate G).submatrix e₂ e₂) := by
    ext i j
    rw [Matrix.map_apply, Matrix.neg_apply, submatrix_apply, map_neg, Matrix.neg_apply,
      submatrix_apply]
    have h := congrFun (congrFun (φ.map_pfaffianAdjugate U) (e₂ i)) (e₂ j)
    rw [Matrix.map_apply, hU_phi] at h
    rw [h]
  have hmap1 : (U.submatrix e₁ e₁).map φ = G.submatrix e₁ e₁ := by
    ext i j
    rw [Matrix.map_apply, submatrix_apply, submatrix_apply, ← hU_phi, Matrix.map_apply]
  rw [hmap2, hmap1] at hphi
  exact hphi

/-- **Jacobi's complementary minor identity for Pfaffians.** Over any commutative ring `R`, for
every alternating `2(k + m) × 2(k + m)` matrix `G` with `IsUnit G.det`,
`(-(G⁻¹.submatrix e₂ e₂)).pfaffian * G.pfaffian = (G.submatrix e₁ e₁).pfaffian`,
where `e₁` and `e₂` embed the initial `2k` and trailing `2m` indices into `Fin (2 * (k + m))`. -/
theorem pfaffian_neg_submatrix_inv_mul_pfaffian {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hu : IsUnit G.det) :
    (-(G⁻¹.submatrix
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))).pfaffian *
      G.pfaffian =
      (G.submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian := by
  have hpf_unit : IsUnit (G.pfaffian ^ m) := (isUnit_pfaffian_of_isUnit_det hG hd hu).pow m
  have hadj := pfaffianAdjugate_eq_pfaffian_smul_inv (isAlternating_iff.mpr ⟨hG, hd⟩) hu
  have hmain := pfaffian_neg_submatrix_pfaffianAdjugate_mul (k := k) (m := m) hG hd
  have hsub :
      -((pfaffianAdjugate G).submatrix
          (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
          (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))) =
        G.pfaffian • (-(G⁻¹.submatrix
          (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
          (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))) := by
    ext i j; simp [hadj]
  rw [hsub, pfaffian_smul, mul_assoc] at hmain
  exact hpf_unit.mul_left_cancel hmain

/-- **Permutation-indexed Jacobi complementary minor identity for Pfaffians.** For any permutation
`σ : Equiv.Perm (Fin (2 * (k + m)))` and any alternating matrix `G` with `IsUnit G.det`, the
principal sub-Pfaffian on `σ ∘ e₁` equals `sign σ * G.pfaffian` times the complementary
sub-Pfaffian of `-G⁻¹` on `σ ∘ e₂`. -/
theorem pfaffian_neg_submatrix_inv_perm_mul_pfaffian {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hu : IsUnit G.det)
    (σ : Equiv.Perm (Fin (2 * (k + m)))) :
    (-(G⁻¹.submatrix
        (fun j ↦ σ (Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))
        (fun j ↦ σ (Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))))).pfaffian *
      (((Equiv.Perm.sign σ : ℤ) : R) * G.pfaffian) =
      (G.submatrix
        (fun i ↦ σ (Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i)))
        (fun i ↦ σ (Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i)))).pfaffian := by
  let Gσ : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R := G.submatrix σ σ
  have hGσ_tr : Gσᵀ = -Gσ := by
    ext i j
    simpa only [Gσ, transpose_apply, submatrix_apply, Matrix.neg_apply] using
      congrFun (congrFun hG (σ i)) (σ j)
  have hGσ_diag : ∀ i, Gσ i i = 0 := fun i ↦ hd (σ i)
  have hGσ_det : IsUnit Gσ.det := by
    simpa only [Gσ, det_submatrix_equiv_self] using hu
  have hGσ_inv : Gσ⁻¹ = G⁻¹.submatrix σ σ := by
    refine inv_eq_right_inv ?_
    rw [Matrix.submatrix_mul_equiv G G⁻¹ _ σ _, mul_nonsing_inv G hu,
      Matrix.submatrix_one_equiv]
  have hkey := pfaffian_neg_submatrix_inv_mul_pfaffian (k := k) (m := m) hGσ_tr hGσ_diag hGσ_det
  rw [pfaffian_submatrix_perm_of_isAlt hG hd σ, hGσ_inv] at hkey
  exact hkey

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Field division form of Jacobi's complementary minor identity for Pfaffians.** Over a field
`K`, for every alternating `2(k + m) × 2(k + m)` matrix `G` with `G.det ≠ 0`,
`(G.submatrix e₁ e₁).pfaffian / G.pfaffian = (-(G⁻¹.submatrix e₂ e₂)).pfaffian`. -/
theorem pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) K}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hGdet : G.det ≠ 0) :
    (G.submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian /
      G.pfaffian =
      (-(G⁻¹.submatrix
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))).pfaffian := by
  have hpf : G.pfaffian ≠ 0 := (pfaffian_ne_zero_iff_det_ne_zero hG hd).mpr hGdet
  rw [div_eq_iff hpf]
  exact (pfaffian_neg_submatrix_inv_mul_pfaffian (k := k) (m := m) hG hd hGdet.isUnit).symm

/-- **Field division form of Jacobi's complementary minor identity (from `G.pfaffian ≠ 0`).** -/
theorem pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv_of_pfaffian_ne_zero {k m : ℕ}
    {G : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) K}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hGpf : G.pfaffian ≠ 0) :
    (G.submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian /
      G.pfaffian =
      (-(G⁻¹.submatrix
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j))
        (fun j ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)))).pfaffian :=
  pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv hG hd
    ((pfaffian_ne_zero_iff_det_ne_zero hG hd).mp hGpf)

end Field

end BlockComplementary

/-! ### 3. General Congruence and Complementary Jet Form -/

section CongruenceJet

section CommRing

variable {R : Type*} [CommRing R]

/-- **General congruence and complementary jet identity for Pfaffians (ring form).** Let `G` be an
alternating `2(k + m) × 2(k + m)` matrix with `IsUnit G.det`, let `P` be a change-of-basis matrix
with `IsUnit P.det` and `G' = Pᵀ * G * P`, and let `J : Matrix (Fin (2 * m)) (Fin (2 * (k + m))) R`
and `H : Matrix (Fin (2 * m)) (Fin (2 * m)) R` satisfy `J * P = [0 | H]` (vanishing on the first
`2k` columns of `P` and equaling `H` on the last `2m` columns of `P`). Then
`P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian * G.pfaffian = H.det * (G'.submatrix e₁ e₁).pfaffian`. -/
theorem pfaffian_neg_mul_inv_mul_transpose_of_congr {k m : ℕ}
    {G P : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (huG : IsUnit G.det) (huP : IsUnit P.det)
    (J : Matrix (Fin (2 * m)) (Fin (2 * (k + m))) R)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (hJ₁ : ∀ (i : Fin (2 * m)) (j : Fin (2 * k)),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) j)) = 0)
    (hJ₂ : ∀ i j : Fin (2 * m),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)) = H i j) :
    P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian * G.pfaffian =
      H.det * ((Pᵀ * G * P).submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian := by
  let e : Fin (2 * k) ⊕ Fin (2 * m) ≃ Fin (2 * (k + m)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 2 k m).symm)
  have he_inl (r : Fin (2 * k)) :
      e (.inl r) = Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) r) := rfl
  have he_inr (r : Fin (2 * m)) :
      e (.inr r) = Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) r) := rfl
  let G' : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) R := Pᵀ * G * P
  have hG'_tr : G'ᵀ = -G' := transpose_transpose_mul_mul_of_isAlt hG P
  have hG'_diag : ∀ i, G' i i = 0 := diag_transpose_mul_mul_of_isAlt hG hd P
  have huG' : IsUnit G'.det := by
    rw [det_mul, det_mul, det_transpose]
    exact (huP.mul huG).mul huP
  have hG'_inv : G'⁻¹ = P⁻¹ * G⁻¹ * (P⁻¹)ᵀ := by
    refine inv_eq_right_inv ?_
    have hPT_inv : Pᵀ * (P⁻¹)ᵀ = 1 := by
      rw [← transpose_mul, nonsing_inv_mul P huP, transpose_one]
    calc G' * (P⁻¹ * G⁻¹ * (P⁻¹)ᵀ)
        = Pᵀ * G * (P * P⁻¹) * G⁻¹ * (P⁻¹)ᵀ := by simp only [G', Matrix.mul_assoc]
      _ = Pᵀ * (G * G⁻¹) * (P⁻¹)ᵀ := by
          rw [mul_nonsing_inv P huP, Matrix.mul_one, Matrix.mul_assoc Pᵀ G G⁻¹]
      _ = Pᵀ * (P⁻¹)ᵀ := by rw [mul_nonsing_inv G huG, Matrix.mul_one]
      _ = 1 := hPT_inv
  have hJP_inv : J * G⁻¹ * Jᵀ = (J * P) * G'⁻¹ * (J * P)ᵀ := by
    rw [hG'_inv, transpose_mul]
    calc J * G⁻¹ * Jᵀ
        = (J * (P * P⁻¹)) * G⁻¹ * ((P * P⁻¹)ᵀ * Jᵀ) := by
            rw [mul_nonsing_inv P huP, Matrix.mul_one, transpose_one, Matrix.one_mul]
      _ = (J * P) * (P⁻¹ * G⁻¹ * (P⁻¹)ᵀ) * (Pᵀ * Jᵀ) := by
            rw [transpose_mul]
            simp only [Matrix.mul_assoc]
  have hJGJ_eq : J * G⁻¹ * Jᵀ =
      (Hᵀ)ᵀ * (G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) * Hᵀ := by
    rw [hJP_inv, transpose_transpose]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsum1 (x : Fin (2 * (k + m))) :
        ((J * P) * G'⁻¹) a x = ∑ r : Fin (2 * m), H a r * G'⁻¹ (e (.inr r)) x := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hleft : ∑ r : Fin (2 * k), (J * P) a (e (.inl r)) * G'⁻¹ (e (.inl r)) x = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [he_inl r, hJ₁ a r, zero_mul]
      rw [hleft, zero_add]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [he_inr r, hJ₂ a r]
    simp_rw [hsum1, transpose_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hleft2 : ∑ x : Fin (2 * k),
        (∑ r : Fin (2 * m), H a r * G'⁻¹ (e (.inr r)) (e (.inl x))) * (J * P) b (e (.inl x)) =
        0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [he_inl x, hJ₁ b x, mul_zero]
    rw [hleft2, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [he_inr x, hJ₂ b x, Matrix.mul_apply]
    rfl
  have hS'_tr : (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)))ᵀ =
      -(-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))) := by
    rw [transpose_neg]
    ext i j
    have h := congrFun (congrFun (transpose_inv_of_isAlt hG'_tr huG') (e (.inr i))) (e (.inr j))
    simpa only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.neg_apply] using
      congrArg Neg.neg h
  have hS'_diag : ∀ i, (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))) i i = 0 := fun i ↦ by
    rw [Matrix.neg_apply, submatrix_apply, diag_inv_of_isAlt hG'_tr hG'_diag huG', neg_zero]
  have hpf_J : (-(J * G⁻¹ * Jᵀ)).pfaffian =
      H.det * (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))).pfaffian := by
    have hneg_eq : -(J * G⁻¹ * Jᵀ) =
        (Hᵀ)ᵀ * (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))) * Hᵀ := by
      rw [hJGJ_eq, Matrix.mul_neg, Matrix.neg_mul]
    rw [hneg_eq, pfaffian_transpose_mul_mul hS'_tr hS'_diag Hᵀ, det_transpose]
  have hjac : (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))).pfaffian * G'.pfaffian =
      (G'.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).pfaffian :=
    pfaffian_neg_submatrix_inv_mul_pfaffian (k := k) (m := m) hG'_tr hG'_diag huG'
  have hG'_pf : G'.pfaffian = P.det * G.pfaffian := pfaffian_transpose_mul_mul hG hd P
  calc P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian * G.pfaffian
      = (-(J * G⁻¹ * Jᵀ)).pfaffian * (P.det * G.pfaffian) := by ring
    _ = (H.det * (-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))).pfaffian) * G'.pfaffian := by
        rw [hpf_J, ← hG'_pf]
    _ = H.det * ((-(G'⁻¹.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))).pfaffian * G'.pfaffian) := by
        ring
    _ = H.det * (G'.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).pfaffian := by rw [hjac]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **General congruence and complementary jet identity for Pfaffians (field division form).**
Given an alternating `2(k + m) × 2(k + m)` matrix `G` with `G.det ≠ 0`, an invertible
change-of-basis matrix `P` (`P.det ≠ 0`) with `G' = Pᵀ * G * P`, and matrices `J`, `H` satisfying
`J * P = [0 | H]`,
`H.det * (G'.submatrix e₁ e₁).pfaffian / G.pfaffian = P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian`. -/
theorem det_mul_pfaffian_submatrix_congr_div_pfaffian {k m : ℕ}
    {G P : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) K}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hGdet : G.det ≠ 0) (hPdet : P.det ≠ 0)
    (J : Matrix (Fin (2 * m)) (Fin (2 * (k + m))) K)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ₁ : ∀ (i : Fin (2 * m)) (j : Fin (2 * k)),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) j)) = 0)
    (hJ₂ : ∀ i j : Fin (2 * m),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)) = H i j) :
    H.det * ((Pᵀ * G * P).submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian /
        G.pfaffian =
      P.det * (-(J * G⁻¹ * Jᵀ)).pfaffian := by
  have hpf : G.pfaffian ≠ 0 := (pfaffian_ne_zero_iff_det_ne_zero hG hd).mpr hGdet
  rw [div_eq_iff hpf]
  exact (pfaffian_neg_mul_inv_mul_transpose_of_congr
    hG hd hGdet.isUnit hPdet.isUnit J H hJ₁ hJ₂).symm

/-- **Unimodular specialization (`P.det = 1`) of the congruence and complementary jet identity.** -/
theorem det_mul_pfaffian_submatrix_congr_div_pfaffian_of_det_eq_one {k m : ℕ}
    {G P : Matrix (Fin (2 * (k + m))) (Fin (2 * (k + m))) K}
    (hG : Gᵀ = -G) (hd : ∀ i, G i i = 0) (hGdet : G.det ≠ 0) (hPdet : P.det = 1)
    (J : Matrix (Fin (2 * m)) (Fin (2 * (k + m))) K)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ₁ : ∀ (i : Fin (2 * m)) (j : Fin (2 * k)),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) j)) = 0)
    (hJ₂ : ∀ i j : Fin (2 * m),
      (J * P) i (Fin.cast (Nat.mul_add 2 k m).symm (Fin.natAdd (2 * k) j)) = H i j) :
    H.det * ((Pᵀ * G * P).submatrix
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))
        (fun i ↦ Fin.cast (Nat.mul_add 2 k m).symm (Fin.castAdd (2 * m) i))).pfaffian /
        G.pfaffian =
      (-(J * G⁻¹ * Jᵀ)).pfaffian := by
  have h := det_mul_pfaffian_submatrix_congr_div_pfaffian hG hd hGdet
    (by rw [hPdet]; exact one_ne_zero) J H hJ₁ hJ₂
  rwa [hPdet, one_mul] at h

end Field

end CongruenceJet

/-! ### 4. Non-Vacuity and Sign-Sharpness Witnesses -/

section Witnesses

/-- A non-block-diagonal alternating `4 × 4` matrix over `ℚ` with strictly upper-triangular entries
`G 0 1 = 1`, `G 0 2 = 2`, `G 0 3 = 1`, `G 1 2 = 1`, `G 1 3 = 3`, `G 2 3 = 2`, having Pfaffian `-3`
and determinant `9`. -/
def jacobiWitnessFour : Matrix (Fin (2 * (1 + 1))) (Fin (2 * (1 + 1))) ℚ :=
  ofStrictUpper fun (p : StrictUpperIdx (2 * (1 + 1))) ↦
    if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 1 then (1 : ℚ)
    else if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 2 then 2
    else if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 3 then 1
    else if (p.val.1 : ℕ) = 1 ∧ (p.val.2 : ℕ) = 2 then 1
    else if (p.val.1 : ℕ) = 1 ∧ (p.val.2 : ℕ) = 3 then 3
    else if (p.val.1 : ℕ) = 2 ∧ (p.val.2 : ℕ) = 3 then 2
    else 0

/-- Definitional unfolding of `Matrix.jacobiWitnessFour`. -/
theorem jacobiWitnessFour_def :
    jacobiWitnessFour =
      ofStrictUpper fun (p : StrictUpperIdx (2 * (1 + 1))) ↦
        if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 1 then (1 : ℚ)
        else if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 2 then 2
        else if (p.val.1 : ℕ) = 0 ∧ (p.val.2 : ℕ) = 3 then 1
        else if (p.val.1 : ℕ) = 1 ∧ (p.val.2 : ℕ) = 2 then 1
        else if (p.val.1 : ℕ) = 1 ∧ (p.val.2 : ℕ) = 3 then 3
        else if (p.val.1 : ℕ) = 2 ∧ (p.val.2 : ℕ) = 3 then 2
        else 0 := by
  rw [jacobiWitnessFour]

/-- `Matrix.jacobiWitnessFour` is skew-symmetric. -/
theorem transpose_jacobiWitnessFour : jacobiWitnessFourᵀ = -jacobiWitnessFour := by
  rw [jacobiWitnessFour_def]
  exact transpose_ofStrictUpper _

/-- `Matrix.jacobiWitnessFour` has zero diagonal. -/
theorem diag_jacobiWitnessFour (i : Fin (2 * (1 + 1))) : jacobiWitnessFour i i = 0 := by
  rw [jacobiWitnessFour_def]
  exact ofStrictUpper_apply_diag _ i

/-- The Pfaffian of `Matrix.jacobiWitnessFour` is `-3`. -/
theorem pfaffian_jacobiWitnessFour : jacobiWitnessFour.pfaffian = -3 := by
  rw [pfaffian_fin_four, jacobiWitnessFour_def]
  simp only [ofStrictUpper_apply]
  norm_num

/-- **Non-vacuity witness (`k = 1, m = 1`)**: for `G = Matrix.jacobiWitnessFour` over `ℚ`, both
sides of Jacobi's complementary minor identity equal the nonzero rational number `-1 / 3`. -/
theorem pfaffian_submatrix_div_pfaffian_jacobiWitnessFour :
    let e₁ : Fin (2 * 1) → Fin (2 * (1 + 1)) :=
      fun i ↦ Fin.cast (Nat.mul_add 2 1 1).symm (Fin.castAdd (2 * 1) i)
    let e₂ : Fin (2 * 1) → Fin (2 * (1 + 1)) :=
      fun j ↦ Fin.cast (Nat.mul_add 2 1 1).symm (Fin.natAdd (2 * 1) j)
    (jacobiWitnessFour.submatrix e₁ e₁).pfaffian / jacobiWitnessFour.pfaffian = -1 / 3 ∧
      (-(jacobiWitnessFour⁻¹.submatrix e₂ e₂)).pfaffian = -1 / 3 ∧
      (-1 / 3 : ℚ) ≠ 0 := by
  intro e₁ e₂
  have hGdet : jacobiWitnessFour.det ≠ 0 := by
    rw [← pfaffian_sq_eq_det transpose_jacobiWitnessFour diag_jacobiWitnessFour,
      pfaffian_jacobiWitnessFour]
    norm_num
  have hsub1 : (jacobiWitnessFour.submatrix e₁ e₁).pfaffian = 1 := by
    rw [pfaffian_fin_two, submatrix_apply, jacobiWitnessFour_def, ofStrictUpper_apply]
    decide
  have hlhs :
      (jacobiWitnessFour.submatrix e₁ e₁).pfaffian / jacobiWitnessFour.pfaffian = -1 / 3 := by
    rw [hsub1, pfaffian_jacobiWitnessFour]
    norm_num
  have hrhs : (-(jacobiWitnessFour⁻¹.submatrix e₂ e₂)).pfaffian = -1 / 3 := by
    rw [← pfaffian_submatrix_div_pfaffian_eq_pfaffian_neg_inv
      transpose_jacobiWitnessFour diag_jacobiWitnessFour hGdet]
    exact hlhs
  exact ⟨hlhs, hrhs, by norm_num⟩

/-- **Sign-sharpness witness (`m = 1`)**: omitting the minus sign in `-(G⁻¹.submatrix e₂ e₂)`
makes Jacobi's complementary minor identity fail for odd `m = 1`, since
`(G.submatrix e₁ e₁).pfaffian / G.pfaffian = -1 / 3` whereas
`(G⁻¹.submatrix e₂ e₂).pfaffian = 1 / 3`. -/
theorem pfaffian_submatrix_div_pfaffian_ne_pfaffian_inv_jacobiWitnessFour :
    let e₁ : Fin (2 * 1) → Fin (2 * (1 + 1)) :=
      fun i ↦ Fin.cast (Nat.mul_add 2 1 1).symm (Fin.castAdd (2 * 1) i)
    let e₂ : Fin (2 * 1) → Fin (2 * (1 + 1)) :=
      fun j ↦ Fin.cast (Nat.mul_add 2 1 1).symm (Fin.natAdd (2 * 1) j)
    (jacobiWitnessFour.submatrix e₁ e₁).pfaffian / jacobiWitnessFour.pfaffian ≠
      (jacobiWitnessFour⁻¹.submatrix e₂ e₂).pfaffian := by
  intro e₁ e₂
  obtain ⟨hlhs, hrhs, _⟩ := pfaffian_submatrix_div_pfaffian_jacobiWitnessFour
  have hneg : (-(jacobiWitnessFour⁻¹.submatrix e₂ e₂)).pfaffian =
      -(jacobiWitnessFour⁻¹.submatrix e₂ e₂).pfaffian := by
    rw [← neg_one_smul ℚ (jacobiWitnessFour⁻¹.submatrix e₂ e₂), pfaffian_smul, pow_one, neg_one_mul]
  rw [hlhs]
  rw [hneg] at hrhs
  have hpos : (jacobiWitnessFour⁻¹.submatrix e₂ e₂).pfaffian = 1 / 3 := by linarith
  rw [hpos]
  norm_num

end Witnesses

end Matrix
