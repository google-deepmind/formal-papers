/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.Coninvolutory

import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Ballantine's Four-Coninvolution Factorization Theorem

This module proves **Ballantine's Four-Coninvolution Theorem** (Ballantine 1979, Theorem 5): a
complex matrix `A : Matrix (Fin n) (Fin n) ℂ` satisfies `‖A.det‖ = 1` if and only if `A` is a
product of four coninvolutory matrices (`A.IsProdConinvolutory 4`).

The proof follows Sourour's unit-circle triangular factorization method (Sourour 1986): every
non-scalar matrix `A : Matrix (Fin n) (Fin n) ℂ` (`2 ≤ n`) with `‖A.det‖ = 1` is similar over `ℂ`
to a product `L * U` of a lower-triangular matrix `L` and an upper-triangular matrix `U` whose
diagonal entries lie on the unit circle, are pairwise distinct, and avoid any prescribed finite
forbidden sets. Because a triangular matrix with distinct unit-circle diagonal entries is
diagonalizable with eigenvalues on the unit circle, both `L` and `U` are products of two
coninvolutions, whence `A` is a product of four coninvolutions. Scalar matrices of unit-modulus
determinant are directly diagonal with unit-circle entries and hence already coninvolutory. All
theorems are proved unconditionally under standard Lean axioms.

## Main results

- **Diagonal and triangular unit-circle factorizations (`Matrix`)**:
  `isConinvolutory_diagonal_of_norm_eq_one`,
  `isProdConinvolutory_two_of_isUpperTriangular_unit_circle`,
  `isProdConinvolutory_two_of_isLowerTriangular_unit_circle`.
- **Sourour unit-circle LU similarity (`Matrix`)**:
  `exists_isConj_lower_mul_upper_unit_circle`.
- **Ballantine's four-coninvolution theorem and witness (`Matrix`)**:
  `isProdConinvolutory_four_of_norm_det_eq_one`,
  `isProdConinvolutory_four_iff_norm_det_eq_one`,
  `isProdConinvolutory_four_witness_fin_two`.

## References

- C. S. Ballantine, *Products of complic cosquares and pseudo-involutory matrices*, Linear and
  Multilinear Algebra **8**(1) (1979), 73–78.
- A. R. Sourour, *A factorization theorem for matrices*, Linear and Multilinear Algebra **19**
  (1986), 141–147, doi:10.1080/03081088608817711.
- Y. Hong and R. A. Horn, *A canonical form for matrices under consimilarity*, Linear Algebra
  Appl. **102** (1988), 143–168, doi:10.1016/0024-3795(88)90324-2.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* Sandipan Dutta, Krishnendu Gongopadhyay, Rahul Mondal, *On the Product of Coninvolutory Affine
  Transformations*, arXiv:2603.10719 (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Diagonal and triangular unit-circle coninvolution factorizations -/

section TriangularUnitCircle

private lemma ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

private lemma isUnit_of_basis_cols {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    IsUnit (Matrix.of fun i j ↦ b j i) := by
  let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ b j i
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := (Pi.basisFun ℂ (Fin n)).equiv b (Equiv.refl _)
  have he_eq : e.toLinearMap = Matrix.toLin' Qmat := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun j ↦ ?_
    change e (Pi.basisFun ℂ (Fin n) j) = Qmat *ᵥ Pi.basisFun ℂ (Fin n) j
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, Pi.basisFun_apply]
    ext i
    simp [Qmat, Matrix.mulVec_single]
  let Qinv : Matrix (Fin n) (Fin n) ℂ := Matrix.toLinAlgEquiv'.symm e.symm.toLinearMap
  have hQinv : Matrix.toLin' Qinv = e.symm.toLinearMap :=
    Matrix.toLinAlgEquiv'.apply_symm_apply e.symm.toLinearMap
  refine ⟨⟨Qmat, Qinv, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_one]
    change Matrix.toLin' Qmat ∘ₗ Matrix.toLin' Qinv = LinearMap.id
    rw [← he_eq, hQinv]
    exact LinearMap.ext fun x ↦ e.apply_symm_apply x
  · apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_one]
    change Matrix.toLin' Qinv ∘ₗ Matrix.toLin' Qmat = LinearMap.id
    rw [← he_eq, hQinv]
    exact LinearMap.ext fun x ↦ e.symm_apply_apply x

/-- A diagonal complex matrix whose diagonal entries all lie on the unit circle is
coninvolutory. -/
theorem isConinvolutory_diagonal_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    (Matrix.diagonal d).IsConinvolutory := by
  rw [isConinvolutory_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_map (star_zero ℂ)]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hsq : d i * star (d i) = ((‖d i‖ : ℂ) ^ 2) := by
        simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (d i)
      rw [hsq, hd i]
      norm_num
    · simp [hij]
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma charpoly_conj_eq {n : Type*} [Fintype n] [DecidableEq n]
    (P : GeneralLinearGroup n ℂ) (A : Matrix n n ℂ) :
    (P⁻¹.val * A * P.val).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.one_mul]

private lemma isConinvolutory_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℂ} (hT : T.IsConinvolutory) : Tᵀ.IsConinvolutory := by
  rw [isConinvolutory_iff]
  have hmap : Tᵀ.map star = (T.map star)ᵀ := rfl
  rw [hmap, ← Matrix.transpose_mul, hT.map_star_mul, Matrix.transpose_one]

/-- An upper-triangular complex matrix with pairwise distinct diagonal entries on the unit circle
is a product of two coninvolutory matrices. -/
theorem isProdConinvolutory_two_of_isUpperTriangular_unit_circle {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.IsUpperTriangular)
    (hnorm : ∀ i, ‖U i i‖ = 1) (hinj : Function.Injective fun i ↦ U i i) :
    U.IsProdConinvolutory 2 := by
  rcases n with _ | m
  · exact (isConinvolutory_fin_zero U).isProdConinvolutory_one.le (by omega)
  have heig : ∀ i : Fin (m + 1), ∃ v : Fin (m + 1) → ℂ, v ≠ 0 ∧ U *ᵥ v = U i i • v := by
    intro i
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U - U i i • 1
    have hM_tri : M.IsUpperTriangular := fun a b hab ↦ by
      have hne : a ≠ b := ne_of_gt hab
      simp [M, hU hab, hne]
    have hM_det : M.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular hM_tri]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M])
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM_det
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
    exact hMv
  choose v hv0 hv_eig using heig
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' U) (fun i ↦ U i i) hinj v fun i ↦
      ⟨Module.End.mem_eigenspace_iff.mpr (hv_eig i), hv0 i⟩
  let b : Module.Basis (Fin (m + 1)) ℂ (Fin (m + 1) → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let Q : GeneralLinearGroup (Fin (m + 1)) ℂ := (isUnit_of_basis_cols b).unit
  have hb_eq : ∀ c : Fin (m + 1), b c = v c := fun c ↦ by simp [b]
  have hUQ : U * Q.val = Q.val * Matrix.diagonal (fun i ↦ U i i) := by
    ext a c
    have h1 : (U * Q.val) a c = (U *ᵥ v c) a := by
      simp [Q, hb_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h2 : (Q.val * Matrix.diagonal (fun i ↦ U i i)) a c = U c c * v c a := by
      simp [Q, hb_eq, Matrix.mul_diagonal, mul_comm]
    rw [h1, hv_eig c, Pi.smul_apply, smul_eq_mul, h2]
  have hconj_diag : Q⁻¹.val * U * Q.val = Matrix.diagonal (fun i ↦ U i i) := by
    calc Q⁻¹.val * U * Q.val = Q⁻¹.val * (U * Q.val) := by rw [Matrix.mul_assoc]
      _ = Q⁻¹.val * (Q.val * Matrix.diagonal (fun i ↦ U i i)) := by rw [hUQ]
      _ = (Q⁻¹.val * Q.val) * Matrix.diagonal (fun i ↦ U i i) := by rw [← Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ U i i) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hdiag_two : (Matrix.diagonal (fun i ↦ U i i)).IsProdConinvolutory 2 :=
    (isConinvolutory_diagonal_of_norm_eq_one hnorm).isProdConinvolutory_one.le (by omega)
  have hconj_two : (Q⁻¹.val * U * Q.val).IsProdConinvolutory 2 := by
    rwa [hconj_diag]
  simpa [inv_inv] using (isProdConinvolutory_two_conj_iff Q⁻¹ U).mp hconj_two

/-- A lower-triangular complex matrix (characterized by `Lᵀ.IsUpperTriangular`) with pairwise
distinct diagonal entries on the unit circle is a product of two coninvolutory matrices. -/
theorem isProdConinvolutory_two_of_isLowerTriangular_unit_circle {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : Lᵀ.IsUpperTriangular)
    (hnorm : ∀ i, ‖L i i‖ = 1) (hinj : Function.Injective fun i ↦ L i i) :
    L.IsProdConinvolutory 2 := by
  have hLt : Lᵀ.IsProdConinvolutory 2 :=
    isProdConinvolutory_two_of_isUpperTriangular_unit_circle hL hnorm hinj
  rcases hLt with ⟨l, hlen, hl, hprod⟩
  rcases l with _ | ⟨T₁, _ | ⟨T₂, _ | ⟨T₃, l'⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  refine ⟨[T₂ᵀ, T₁ᵀ], rfl, ?_, ?_⟩
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact isConinvolutory_transpose (hl T₂ (by simp))
    · exact isConinvolutory_transpose (hl T₁ (by simp))
  · simp only [List.prod_cons, List.prod_nil, Matrix.mul_one] at hprod ⊢
    rw [← Matrix.transpose_mul, hprod, Matrix.transpose_transpose]

end TriangularUnitCircle

/-! ### 2. Unit-circle avoidance and non-scalar cyclic vectors -/

section Helpers

private lemma exp_I_mul_div_injective (m : ℕ) :
    Function.Injective fun k : Fin (m + 1) ↦
      Complex.exp (Complex.I * ((k.val : ℂ) / (m + 1 : ℂ))) := by
  intro k₁ k₂ h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨q, hq⟩
  have hre := congrArg Complex.im hq
  have hk₁ : (k₁.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast k₁.isLt
  have hk₂ : (k₂.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast k₂.isLt
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2pi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have him : (k₁.val : ℝ) / ((m : ℝ) + 1) =
      (k₂.val : ℝ) / ((m : ℝ) + 1) + (q : ℝ) * (2 * Real.pi) := by
    have hre' : ((k₁.val : ℂ) / ((m : ℂ) + 1)).re =
        ((k₂.val : ℂ) / ((m : ℂ) + 1)).re + (q : ℝ) * (2 * Real.pi) := by
      simpa [mul_comm] using hre
    have hdiv : ∀ r : ℕ, ((r : ℂ) / ((m : ℂ) + 1)).re = (r : ℝ) / ((m : ℝ) + 1) := fun r ↦ by
      have hcast : ((r : ℂ) / ((m : ℂ) + 1)) = (((r : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    rw [hdiv k₁.val, hdiv k₂.val] at hre'
    linarith
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
    · have hq_le : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hq_neg
      have h1 : (k₁.val : ℝ) / ((m : ℝ) + 1) < 0 := by
        have : (k₂.val : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hpos).mpr hk₂
        nlinarith
      have h0 : (0 : ℝ) ≤ (k₁.val : ℝ) / ((m : ℝ) + 1) := by positivity
      linarith
    · have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hq_pos
      have h1 : (1 : ℝ) < (k₁.val : ℝ) / ((m : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (k₂.val : ℝ) / ((m : ℝ) + 1) := by positivity
        nlinarith
      have hlt : (k₁.val : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hpos).mpr hk₁
      linarith
  subst hq0
  simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hpos.ne').mp him))

private lemma exists_unit_circle_not_mem (F : Finset ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ∉ F := by
  let f : Fin (F.card + 1) → ℂ :=
    fun k ↦ Complex.exp (Complex.I * ((k.val : ℂ) / (F.card + 1 : ℂ)))
  have hcard : F.card < (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ (exp_I_mul_div_injective F.card), Finset.card_fin]
    exact Nat.lt_succ_self F.card
  obtain ⟨z, hz_img, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_image] at hz_img
  rcases hz_img with ⟨k, _, rfl⟩
  refine ⟨f k, ?_, hz_not⟩
  have hcast : Complex.I * ((k.val : ℂ) / (F.card + 1 : ℂ)) =
      (((k.val : ℝ) / ((F.card : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [show f k = Complex.exp ((((k.val : ℝ) / ((F.card : ℝ) + 1) : ℝ) : ℂ) * Complex.I) from by
    simp [f, hcast]]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exists_mulVec_not_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hns : ∀ c : ℂ, A ≠ c • 1) :
    ∃ v : Fin n → ℂ, ∀ c : ℂ, A *ᵥ v ≠ c • v := by
  by_contra h
  push Not at h
  rcases n with _ | m
  · exact hns 0 (Subsingleton.elim _ _)
  choose d hd using fun j : Fin (m + 1) ↦ h (Pi.single j 1)
  have hA_entry : ∀ i j : Fin (m + 1), A i j = if i = j then d j else 0 := by
    intro i j
    have hij := congrFun (hd j) i
    simpa [Matrix.mulVec_single, Pi.single_apply] using hij
  have hd_eq : ∀ j : Fin (m + 1), d j = d 0 := by
    intro j
    by_cases hj : j = 0
    · rw [hj]
    · obtain ⟨c, hc⟩ := h (Pi.single j 1 + Pi.single 0 1)
      have hsum : A *ᵥ (Pi.single j 1 + Pi.single 0 1) =
          d j • Pi.single j 1 + d 0 • Pi.single 0 1 := by
        rw [Matrix.mulVec_add, hd j, hd 0]
      have hc' : d j • Pi.single j 1 + d 0 • Pi.single 0 1 =
          c • (Pi.single j 1 + Pi.single 0 1) := hsum.symm.trans hc
      have hj_eq : d j = c := by
        have := congrFun hc' j
        simpa [Pi.single_apply, hj] using this
      have h0_eq : d 0 = c := by
        have := congrFun hc' 0
        simpa [Pi.single_apply, Ne.symm hj] using this
      exact hj_eq.trans h0_eq.symm
  refine hns (d 0) ?_
  ext i j
  rw [hA_entry i j, hd_eq j]
  simp [Matrix.smul_apply, Matrix.one_apply]

private lemma exists_linearIndependent_vec_mulVec_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hns : ∀ c : ℂ, A ≠ c • 1) (c₀ : ℂ) :
    ∃ v : Fin n → ℂ, LinearIndependent ℂ ![v, A *ᵥ v - c₀ • v] := by
  obtain ⟨v, hv⟩ := exists_mulVec_not_smul hns
  refine ⟨v, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    refine hv (c₀ - (g 1)⁻¹ * g 0) ?_
    have hmul : g 1 • (A *ᵥ v - c₀ • v) = -(g 0 • v) := eq_neg_of_add_eq_zero_right hg
    have hsub : A *ᵥ v - c₀ • v = -((g 1)⁻¹ * g 0) • v := by
      calc A *ᵥ v - c₀ • v = (g 1)⁻¹ • (g 1 • (A *ᵥ v - c₀ • v)) := by rw [inv_smul_smul₀ h1]
        _ = (g 1)⁻¹ • (-(g 0 • v)) := by rw [hmul]
        _ = (-((g 1)⁻¹ * g 0)) • v := by rw [smul_neg, smul_smul, neg_smul]
    calc A *ᵥ v = (A *ᵥ v - c₀ • v) + c₀ • v := (sub_add_cancel _ _).symm
      _ = (-((g 1)⁻¹ * g 0)) • v + c₀ • v := by rw [hsub]
      _ = (c₀ - (g 1)⁻¹ * g 0) • v := by rw [← add_smul]; ring_nf
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hv 0 (by simp)
    exact (smul_eq_zero.mp hg).resolve_right hv0
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

private lemma exists_basis_first_two {n : ℕ} {u₀ u₁ : Fin (n + 2) → ℂ}
    (hli : LinearIndependent ℂ ![u₀, u₁]) :
    ∃ b : Module.Basis (Fin (n + 2)) ℂ (Fin (n + 2) → ℂ),
      b 0 = u₀ ∧ b ⟨1, by omega⟩ = u₁ := by
  classical
  let b₀ := Module.Basis.sumExtend hli
  have hfin : Finite (Fin 2 ⊕ Module.Basis.sumExtendIndex hli) :=
    Module.Finite.finite_basis b₀
  have hfin_ext : Finite (Module.Basis.sumExtendIndex hli) :=
    Finite.of_injective
      (Sum.inr : Module.Basis.sumExtendIndex hli → Fin 2 ⊕ Module.Basis.sumExtendIndex hli)
      Sum.inr_injective
  let : Fintype (Module.Basis.sumExtendIndex hli) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 2 ⊕ Module.Basis.sumExtendIndex hli) = n + 2 := by
    rw [← Module.finrank_eq_card_basis b₀, Module.finrank_fin_fun]
  have hcard_ext : Fintype.card (Module.Basis.sumExtendIndex hli) = n := by
    rw [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  let e_ext : Module.Basis.sumExtendIndex hli ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard_ext
  let e_fin : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  let e : Fin 2 ⊕ Module.Basis.sumExtendIndex hli ≃ Fin (n + 2) :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) e_ext).trans e_fin
  let b : Module.Basis (Fin (n + 2)) ℂ (Fin (n + 2) → ℂ) := b₀.reindex e
  have hb_inl : ∀ k : Fin 2, b₀ (Sum.inl k) = ![u₀, u₁] k := by
    intro k
    simp only [b₀, Module.Basis.sumExtend, Module.Basis.reindex_apply,
      Module.Basis.extend_apply_self]
    rfl
  refine ⟨b, ?_, ?_⟩
  · have h0 : e (Sum.inl (0 : Fin 2)) = 0 := by
      ext
      simp [e, e_fin]
    calc b 0 = b (e (Sum.inl (0 : Fin 2))) := by rw [h0]
      _ = b₀ (Sum.inl (0 : Fin 2)) := by simp [b]
      _ = u₀ := by simpa using hb_inl 0
  · have h1 : e (Sum.inl (1 : Fin 2)) = ⟨1, by omega⟩ := by
      ext
      simp [e, e_fin]
    calc b ⟨1, by omega⟩ = b (e (Sum.inl (1 : Fin 2))) := by rw [h1]
      _ = b₀ (Sum.inl (1 : Fin 2)) := by simp [b]
      _ = u₁ := by simpa using hb_inl 1

private lemma exists_gl_col_zero_eq {n : ℕ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}
    (hns : ∀ c : ℂ, A ≠ c • 1) (c₀ : ℂ) :
    ∃ Q : GeneralLinearGroup (Fin (n + 2)) ℂ,
      ∀ i : Fin (n + 2), (Q⁻¹.val * A * Q.val) i 0 =
        if i = 0 then c₀ else if i = ⟨1, by omega⟩ then 1 else 0 := by
  obtain ⟨v, hli⟩ := exists_linearIndependent_vec_mulVec_sub hns c₀
  obtain ⟨b, hb0, hb1⟩ := exists_basis_first_two hli
  let Qmat : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.of fun i j ↦ b j i
  have hQ_mulVec : ∀ j : Fin (n + 2), Qmat *ᵥ Pi.single j 1 = b j := fun j ↦ by
    ext i
    simp [Qmat, Matrix.mulVec_single]
  let Q : GeneralLinearGroup (Fin (n + 2)) ℂ := (isUnit_of_basis_cols b).unit
  refine ⟨Q, ?_⟩
  let idx1 : Fin (n + 2) := ⟨1, by omega⟩
  have hcol : (Q⁻¹.val * A * Q.val) *ᵥ Pi.single 0 1 =
      c₀ • Pi.single 0 1 + Pi.single idx1 1 := by
    have hAQ : A *ᵥ (Q.val *ᵥ Pi.single 0 1) =
        Q.val *ᵥ (c₀ • Pi.single 0 1 + Pi.single idx1 1) := by
      change A *ᵥ (Qmat *ᵥ Pi.single 0 1) =
        Qmat *ᵥ (c₀ • Pi.single 0 1 + Pi.single idx1 1)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQ_mulVec, hQ_mulVec, hb0, hb1]
      abel
    calc (Q⁻¹.val * A * Q.val) *ᵥ Pi.single 0 1
        = Q⁻¹.val *ᵥ (A *ᵥ (Q.val *ᵥ Pi.single 0 1)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Q⁻¹.val *ᵥ (Q.val *ᵥ (c₀ • Pi.single 0 1 + Pi.single idx1 1)) := by rw [hAQ]
      _ = (Q⁻¹.val * Q.val) *ᵥ (c₀ • Pi.single 0 1 + Pi.single idx1 1) := by
            rw [Matrix.mulVec_mulVec]
      _ = c₀ • Pi.single 0 1 + Pi.single idx1 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  intro i
  have hi := congrFun hcol i
  rw [Matrix.mulVec_single] at hi
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hi
  by_cases h0 : i = 0
  · subst h0
    have hne : (0 : Fin (n + 2)) ≠ idx1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [idx1] at this
    simpa [idx1, hne] using hi
  · by_cases h1 : i = idx1
    · subst h1
      simpa [idx1, h0] using hi
    · simpa [idx1, h0, h1] using hi

private def blockOneMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma blockOneMatrix_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    blockOneMatrix M * blockOneMatrix N = blockOneMatrix (M * N) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOneMatrix]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOneMatrix]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOneMatrix]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [blockOneMatrix, Matrix.mul_apply]

private lemma blockOneMatrix_one {n : ℕ} :
    blockOneMatrix (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockOneMatrix, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

end Helpers

/-! ### 3. Sourour unit-circle LU similarity induction -/

section SourourInduction

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma exists_isConj_lower_mul_upper_unit_circle_two
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : ‖A.det‖ = 1) (hns : ∀ c : ℂ, A ≠ c • 1)
    (Fa Fb : Finset ℂ) :
    ∃ (P : GeneralLinearGroup (Fin 2) ℂ) (L U : Matrix (Fin 2) (Fin 2) ℂ),
      P.val * A * P⁻¹.val = L * U ∧
      Lᵀ.IsUpperTriangular ∧ (∀ i, ‖L i i‖ = 1) ∧ (∀ i, L i i ∉ Fa) ∧
        Function.Injective (fun i ↦ L i i) ∧
      U.IsUpperTriangular ∧ (∀ i, ‖U i i‖ = 1) ∧ (∀ i, U i i ∉ Fb) ∧
        Function.Injective (fun i ↦ U i i) := by
  obtain ⟨a₀, ha₀_norm, ha₀_not⟩ := exists_unit_circle_not_mem Fa
  obtain ⟨a₁, ha₁_norm, ha₁_not⟩ := exists_unit_circle_not_mem (insert a₀ Fa)
  obtain ⟨ha₁_ne, ha₁_notFa⟩ := not_or.mp (Finset.mem_insert.not.mp ha₁_not)
  have ha₀_ne0 : a₀ ≠ 0 := ne_zero_of_norm_eq_one ha₀_norm
  have ha₁_ne0 : a₁ ≠ 0 := ne_zero_of_norm_eq_one ha₁_norm
  let w : ℂ := A.det / (a₀ * a₁)
  have hw_norm : ‖w‖ = 1 := by simp [w, hdet, ha₀_norm, ha₁_norm]
  let Fsq : Finset ℂ := (X ^ 2 - C w : Polynomial ℂ).roots.toFinset
  let Fb' : Finset ℂ := Fb ∪ Fb.image (fun z ↦ w / z) ∪ Fsq
  obtain ⟨b₀, hb₀_norm, hb₀_not⟩ := exists_unit_circle_not_mem Fb'
  have hb₀_notFb : b₀ ∉ Fb := fun h ↦ hb₀_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hb₀_notImg : b₀ ∉ Fb.image (fun z ↦ w / z) := fun h ↦
    hb₀_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hb₀_notSq : b₀ ∉ Fsq := fun h ↦ hb₀_not (Finset.mem_union_right _ h)
  have hb₀_ne0 : b₀ ≠ 0 := ne_zero_of_norm_eq_one hb₀_norm
  let b₁ : ℂ := w / b₀
  have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁, hw_norm, hb₀_norm]
  have hb₁_notFb : b₁ ∉ Fb := by
    intro h
    refine hb₀_notImg (Finset.mem_image.mpr ⟨b₁, h, ?_⟩)
    have hw_ne0 : w ≠ 0 := ne_zero_of_norm_eq_one hw_norm
    dsimp [b₁]
    field_simp [hb₀_ne0, hw_ne0]
  have hb₀_ne_b₁ : b₀ ≠ b₁ := by
    intro h
    have hsq : b₀ ^ 2 = w := by
      calc b₀ ^ 2 = b₀ * b₀ := sq b₀
        _ = b₀ * b₁ := by rw [← h]
        _ = b₀ * (w / b₀) := rfl
        _ = w := mul_div_cancel₀ w hb₀_ne0
    have hpoly_ne : (X ^ 2 - C w : Polynomial ℂ) ≠ 0 := by
      intro hp
      have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) hp
      simp [coeff_X_pow] at hcoeff
    refine hb₀_notSq ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp [hsq]
  have hprod_det : a₀ * a₁ * b₀ * b₁ = A.det := by
    dsimp [b₁, w]
    field_simp [ha₀_ne0, ha₁_ne0, hb₀_ne0]
  have hA_notScalar : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨c, hc⟩
    refine hns c ?_
    rw [← hc]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  obtain ⟨Qmat, hQdet, hAQ⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hA_notScalar
  have hQunit : IsUnit Qmat :=
    (Matrix.isUnit_iff_isUnit_det Qmat).mpr (isUnit_iff_ne_zero.mpr hQdet)
  let Q : GeneralLinearGroup (Fin 2) ℂ := hQunit.unit
  have hQval : Q.val = Qmat := rfl
  have hQconj : Q⁻¹.val * A * Q.val = TauCeti.companionFinTwo A.trace A.det := by
    calc Q⁻¹.val * A * Q.val = Q⁻¹.val * (A * Q.val) := by rw [Matrix.mul_assoc]
      _ = Q⁻¹.val * (Q.val * TauCeti.companionFinTwo A.trace A.det) := by rw [hQval, hAQ]
      _ = (Q⁻¹.val * Q.val) * TauCeti.companionFinTwo A.trace A.det := by rw [← Matrix.mul_assoc]
      _ = TauCeti.companionFinTwo A.trace A.det := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  let u₀₁ : ℂ := b₀ * (A.trace - a₀ * b₀ - a₁ * b₁)
  let L : Matrix (Fin 2) (Fin 2) ℂ := mat2 a₀ 0 b₀⁻¹ a₁
  let U : Matrix (Fin 2) (Fin 2) ℂ := mat2 b₀ u₀₁ 0 b₁
  let Rmat : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 (a₀ * b₀) 0 1
  let Rinv : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 (-(a₀ * b₀)) 0 1
  have hRR : Rmat * Rinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmat, Rinv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hRR' : Rinv * Rmat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rmat, Rinv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  let R : GeneralLinearGroup (Fin 2) ℂ := ⟨Rmat, Rinv, hRR, hRR'⟩
  have hcomp_eq : R⁻¹.val * (L * U) * R.val = TauCeti.companionFinTwo A.trace A.det := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (Rinv * (L * U) * Rmat) 0 0 = TauCeti.companionFinTwo A.trace A.det 0 0
      simp [Rinv, Rmat, L, U, mat2, TauCeti.companionFinTwo_def, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hb₀_ne0]
      ring
    · change (Rinv * (L * U) * Rmat) 0 1 = TauCeti.companionFinTwo A.trace A.det 0 1
      simp [Rinv, Rmat, L, U, u₀₁, mat2, TauCeti.companionFinTwo_def, Matrix.mul_apply,
        Fin.sum_univ_two]
      field_simp [hb₀_ne0]
      linear_combination -hprod_det
    · change (Rinv * (L * U) * Rmat) 1 0 = TauCeti.companionFinTwo A.trace A.det 1 0
      simp [Rinv, Rmat, L, U, mat2, TauCeti.companionFinTwo_def, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hb₀_ne0]
    · change (Rinv * (L * U) * Rmat) 1 1 = TauCeti.companionFinTwo A.trace A.det 1 1
      simp [Rinv, Rmat, L, U, u₀₁, mat2, TauCeti.companionFinTwo_def, Matrix.mul_apply,
        Fin.sum_univ_two]
      field_simp [hb₀_ne0]
      ring
  let P : GeneralLinearGroup (Fin 2) ℂ := R * Q⁻¹
  refine ⟨P, L, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hLU : R.val * TauCeti.companionFinTwo A.trace A.det * R⁻¹.val = L * U := by
      rw [← hcomp_eq]
      calc R.val * (R⁻¹.val * (L * U) * R.val) * R⁻¹.val
          = (R.val * R⁻¹.val) * (L * U) * (R.val * R⁻¹.val) := by simp only [Matrix.mul_assoc]
        _ = L * U := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
    have hPinv : (P⁻¹ : GeneralLinearGroup (Fin 2) ℂ).val = Q.val * R⁻¹.val := by simp [P]
    rw [show P.val = R.val * Q⁻¹.val from rfl, hPinv]
    calc (R.val * Q⁻¹.val) * A * (Q.val * R⁻¹.val)
        = R.val * (Q⁻¹.val * A * Q.val) * R⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = R.val * TauCeti.companionFinTwo A.trace A.det * R⁻¹.val := by rw [hQconj]
      _ = L * U := hLU
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [L, mat2]
  · intro i
    fin_cases i
    · simpa [L, mat2] using ha₀_norm
    · simpa [L, mat2] using ha₁_norm
  · intro i
    fin_cases i
    · simpa [L, mat2] using ha₀_not
    · simpa [L, mat2] using ha₁_notFa
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm ha₁_ne
    · exact absurd hij ha₁_ne
    · rfl
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [U, mat2]
  · intro i
    fin_cases i
    · simpa [U, mat2] using hb₀_norm
    · simpa [U, mat2] using hb₁_norm
  · intro i
    fin_cases i
    · simpa [U, mat2] using hb₀_notFb
    · simpa [U, mat2] using hb₁_notFb
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hb₀_ne_b₁
    · exact absurd hij.symm hb₀_ne_b₁
    · rfl

private lemma det_schur_first_col {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c₀ : ℂ) (hc₀ : c₀ ≠ 0) (v : Fin n → ℂ)
    (hcol0 : M 0 0 = c₀) (hcol : ∀ i : Fin n, M i.succ 0 = v i) :
    M.det = c₀ * (Matrix.of fun i j : Fin n ↦ M i.succ j.succ - c₀⁻¹ * v i * M 0 j.succ).det := by
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      if i = j then 1
      else if j = 0 then -(c₀⁻¹ * M i 0)
      else 0
  have hE_lower : Eᵀ.IsUpperTriangular := by
    intro i j hij
    simp only [Matrix.transpose_apply, E, Matrix.of_apply]
    have hji : j ≠ i := ne_of_lt hij
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_zero hij
    simp [hji, hi0]
  have hE_det : E.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hE_lower]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [E]
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := E * M
  have hS_0 : ∀ j : Fin (n + 1), S 0 j = M 0 j := by
    intro j
    change (E * M) 0 j = M 0 j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [E]
    · intro k _ hk
      simp [E, hk.symm, hk]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  have hS_succ : ∀ (i : Fin n) (j : Fin (n + 1)),
      S i.succ j = M i.succ j - c₀⁻¹ * v i * M 0 j := by
    intro i j
    change (E * M) i.succ j = M i.succ j - c₀⁻¹ * v i * M 0 j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hterm0 : E i.succ 0 * M 0 j = -(c₀⁻¹ * v i) * M 0 j := by
      simp [E, Fin.succ_ne_zero i, hcol i]
    have hrest : ∑ k : Fin n, E i.succ k.succ * M k.succ j = M i.succ j := by
      rw [Finset.sum_eq_single i]
      · simp [E]
      · intro k _ hki
        have hne : i.succ ≠ k.succ := fun h ↦ hki (Fin.succ_inj.mp h).symm
        simp [E, hne, Fin.succ_ne_zero k]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    rw [hterm0, hrest]
    ring
  have hS_col0 : ∀ i : Fin n, S i.succ 0 = 0 := by
    intro i
    rw [hS_succ, hcol0, hcol i]
    field_simp [hc₀]
    ring
  let B : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ M i.succ j.succ - c₀⁻¹ * v i * M 0 j.succ
  let r : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j ↦ M 0 j.succ
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have he_inl : ∀ i : Fin 1, e (Sum.inl i) = 0 := fun i ↦ by
    fin_cases i
    ext
    simp [e]
  have he_inr : ∀ i : Fin n, e (Sum.inr i) = i.succ := fun i ↦ by
    ext
    simp [e]
  have hS_block : S.reindex e.symm e.symm =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ c₀) r 0 B := by
    ext (i | i) (j | j) <;>
      simp [Matrix.reindex_apply, he_inl, he_inr, hS_0, hcol0, hS_col0, hS_succ, r, B]
  have hS_det : S.det = c₀ * B.det := by
    have hre : (S.reindex e.symm e.symm).det = S.det := Matrix.det_reindex_self e.symm S
    rw [← hre, hS_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
    rfl
  calc M.det = E.det * M.det := by rw [hE_det, one_mul]
    _ = S.det := (Matrix.det_mul E M).symm
    _ = c₀ * B.det := hS_det

private lemma exists_isConj_lower_mul_upper_unit_circle_step {n : ℕ} (hn : 2 ≤ n)
    (ih : ∀ (B : Matrix (Fin n) (Fin n) ℂ), ‖B.det‖ = 1 → (∀ c : ℂ, B ≠ c • 1) →
      ∀ (Fa Fb : Finset ℂ),
        ∃ (P : GeneralLinearGroup (Fin n) ℂ) (L U : Matrix (Fin n) (Fin n) ℂ),
          P.val * B * P⁻¹.val = L * U ∧
          Lᵀ.IsUpperTriangular ∧ (∀ i, ‖L i i‖ = 1) ∧ (∀ i, L i i ∉ Fa) ∧
            Function.Injective (fun i ↦ L i i) ∧
          U.IsUpperTriangular ∧ (∀ i, ‖U i i‖ = 1) ∧ (∀ i, U i i ∉ Fb) ∧
            Function.Injective (fun i ↦ U i i))
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hdet : ‖A.det‖ = 1)
    (hns : ∀ c : ℂ, A ≠ c • 1) (Fa Fb : Finset ℂ) :
    ∃ (P : GeneralLinearGroup (Fin (n + 1)) ℂ) (L U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      P.val * A * P⁻¹.val = L * U ∧
      Lᵀ.IsUpperTriangular ∧ (∀ i, ‖L i i‖ = 1) ∧ (∀ i, L i i ∉ Fa) ∧
        Function.Injective (fun i ↦ L i i) ∧
      U.IsUpperTriangular ∧ (∀ i, ‖U i i‖ = 1) ∧ (∀ i, U i i ∉ Fb) ∧
        Function.Injective (fun i ↦ U i i) := by
  -- Step 1: Select unit-circle entries `a₀`, `b₀` avoiding `Fa`, `Fb`, and `Fc`.
  let RA : Finset ℂ := A.charpoly.roots.toFinset
  let Fc : Finset ℂ := RA.image (fun lam ↦ A.det / lam ^ n)
  obtain ⟨a₀, ha₀_norm, ha₀_notFa⟩ := exists_unit_circle_not_mem Fa
  have ha₀_ne0 : a₀ ≠ 0 := ne_zero_of_norm_eq_one ha₀_norm
  obtain ⟨b₀, hb₀_norm, hb₀_not⟩ :=
    exists_unit_circle_not_mem (Fb ∪ Fc.image (fun c ↦ c / a₀))
  have hb₀_notFb : b₀ ∉ Fb := fun h ↦ hb₀_not (Finset.mem_union_left _ h)
  have hb₀_notFc : b₀ ∉ Fc.image (fun c ↦ c / a₀) := fun h ↦ hb₀_not (Finset.mem_union_right _ h)
  have hb₀_ne0 : b₀ ≠ 0 := ne_zero_of_norm_eq_one hb₀_norm
  let c₀ : ℂ := a₀ * b₀
  have hc₀_norm : ‖c₀‖ = 1 := by simp [c₀, ha₀_norm, hb₀_norm]
  have hc₀_ne0 : c₀ ≠ 0 := mul_ne_zero ha₀_ne0 hb₀_ne0
  have hc₀_notFc : c₀ ∉ Fc := by
    intro h
    refine hb₀_notFc (Finset.mem_image.mpr ⟨c₀, h, ?_⟩)
    simp [c₀, mul_div_cancel_left₀ b₀ ha₀_ne0]
  -- Step 2: Conjugate `A` to have first col `(c₀, 1, 0, ...)ᵀ` and form Schur complement `B`.
  have hQ_ex : ∃ Q : GeneralLinearGroup (Fin (n + 1)) ℂ,
      ∀ i : Fin (n + 1), (Q⁻¹.val * A * Q.val) i 0 =
        if i = 0 then c₀ else if i = ⟨1, by omega⟩ then 1 else 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact exists_gl_col_zero_eq hns c₀
  obtain ⟨Q, hQcol⟩ := hQ_ex
  let Atilde : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q⁻¹.val * A * Q.val
  have hAtilde_det : Atilde.det = A.det := by
    calc Atilde.det = (Q⁻¹.val * A * Q.val).det := rfl
      _ = Q⁻¹.val.det * A.det * Q.val.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Q⁻¹.val.det * Q.val.det) * A.det := by ring
      _ = (Q⁻¹.val * Q.val).det * A.det := by rw [Matrix.det_mul]
      _ = A.det := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  have hAtilde_char : Atilde.charpoly = A.charpoly := charpoly_conj_eq Q A
  let e₀' : Fin n → ℂ := fun i ↦ if i = ⟨0, by omega⟩ then 1 else 0
  let r : Fin n → ℂ := fun j ↦ Atilde 0 j.succ
  have hAtilde_00 : Atilde 0 0 = c₀ := by simpa [Atilde] using hQcol 0
  have hAtilde_succ0 : ∀ i : Fin n, Atilde i.succ 0 = e₀' i := by
    intro i
    change (Q⁻¹.val * A * Q.val) i.succ 0 = e₀' i
    rw [hQcol i.succ, ite_eq_right (Fin.succ_ne_zero i)]
    by_cases h0 : i = ⟨0, by omega⟩
    · subst h0
      have heq : (⟨0, by omega⟩ : Fin n).succ = ⟨1, by omega⟩ := rfl
      simp [heq, e₀']
    · have hne : i.succ ≠ ⟨1, by omega⟩ := fun h ↦ h0 (Fin.ext (by
        have := congrArg Fin.val h
        simpa using this))
      simp [hne, h0, e₀']
  let B : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ Atilde i.succ j.succ - c₀⁻¹ * e₀' i * r j
  have hB_det_eq : Atilde.det = c₀ * B.det :=
    det_schur_first_col Atilde c₀ hc₀_ne0 e₀' hAtilde_00 hAtilde_succ0
  have hB_norm : ‖B.det‖ = 1 := by
    have h1 : ‖Atilde.det‖ = ‖c₀‖ * ‖B.det‖ := by rw [hB_det_eq, norm_mul]
    rw [hAtilde_det, hdet, hc₀_norm, one_mul] at h1
    exact h1.symm
  -- Step 3: Verify `B` is non-scalar (otherwise `c₀ ∈ Fc`).
  have hB_ns : ∀ lam : ℂ, B ≠ lam • 1 := by
    intro lam hBlam
    have hBdet : B.det = lam ^ n := by
      rw [hBlam, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hdet_lam : c₀ * lam ^ n = A.det := by
      rw [← hBdet, ← hB_det_eq, hAtilde_det]
    have hlam_ne0 : lam ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), mul_zero] at hdet_lam
      rw [← hdet_lam, norm_zero] at hdet
      norm_num at hdet
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₁_ne0 : i₁ ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp [i₁] at this
    have hrow : ∀ j : Fin (n + 1),
        (Matrix.scalar (Fin (n + 1)) lam - Atilde) i₁.succ j = 0 := by
      intro j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          ite_eq_right (Fin.succ_ne_zero i₁), hAtilde_succ0 i₁]
        simp [e₀', hi₁_ne0]
      · have hB_entry := congrFun (congrFun hBlam i₁) k
        simp only [B, Matrix.of_apply, e₀', ite_eq_right hi₁_ne0, mul_zero, zero_mul, sub_zero,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hB_entry
        rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hB_entry]
        by_cases hk : i₁ = k
        · subst hk
          simp
        · have hne : i₁.succ ≠ k.succ := fun h ↦ hk (Fin.succ_inj.mp h)
          rw [ite_eq_right hne, ite_eq_right hk, sub_zero]
    have heval0 : A.charpoly.eval lam = 0 := by
      rw [← hAtilde_char, Matrix.eval_charpoly]
      exact Matrix.det_eq_zero_of_row_eq_zero i₁.succ hrow
    have hlam_RA : lam ∈ RA := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero,
        Polynomial.IsRoot.def]
      exact heval0
    refine hc₀_notFc (Finset.mem_image.mpr ⟨lam, hlam_RA, ?_⟩)
    rw [← hdet_lam, mul_div_cancel_right₀ c₀ (pow_ne_zero n hlam_ne0)]
  -- Step 4: Apply the induction hypothesis to `B` and lift `P₁, L₁, U₁` to `Fin (n + 1)`.
  obtain ⟨P₁, L₁, U₁, hP₁B, hL₁_tri, hL₁_norm, hL₁_notFa, hL₁_inj,
    hU₁_tri, hU₁_norm, hU₁_notFb, hU₁_inj⟩ := ih B hB_norm hB_ns (insert a₀ Fa) (insert b₀ Fb)
  let Phat_val : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := blockOneMatrix P₁.val
  let Phat_inv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := blockOneMatrix P₁⁻¹.val
  have hPhat_mul_inv : Phat_val * Phat_inv = 1 := by
    rw [blockOneMatrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockOneMatrix_one]
  have hPhat_inv_mul : Phat_inv * Phat_val = 1 := by
    rw [blockOneMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockOneMatrix_one]
  let Phat : GeneralLinearGroup (Fin (n + 1)) ℂ :=
    ⟨Phat_val, Phat_inv, hPhat_mul_inv, hPhat_inv_mul⟩
  let colL : Fin n → ℂ := b₀⁻¹ • (P₁.val *ᵥ e₀')
  let rowU : Fin n → ℂ := a₀⁻¹ • (P₁⁻¹.valᵀ *ᵥ r)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases a₀ (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (colL i') (fun j' ↦ L₁ i' j') j) i
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases b₀ rowU j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U₁ i' j') j) i
  let P : GeneralLinearGroup (Fin (n + 1)) ℂ := Phat * Q⁻¹
  refine ⟨P, L, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hPinv : (P⁻¹ : GeneralLinearGroup (Fin (n + 1)) ℂ).val = Q.val * Phat⁻¹.val := by simp [P]
    have hPhat_val_eq : Phat.val = Phat_val := rfl
    have hPhat_inv_eq : Phat⁻¹.val = Phat_inv := rfl
    rw [show P.val = Phat.val * Q⁻¹.val from rfl, hPinv, hPhat_val_eq, hPhat_inv_eq]
    have hconj_eq : Phat_val * Q⁻¹.val * A * (Q.val * Phat_inv) = Phat_val * Atilde * Phat_inv := by
      simp only [Atilde, Matrix.mul_assoc]
    rw [hconj_eq]
    have hPinv00 : Phat_inv 0 0 = 1 := rfl
    have hPinv0s : ∀ k : Fin n, Phat_inv 0 k.succ = 0 := fun _ ↦ rfl
    have hPinvs0 : ∀ k : Fin n, Phat_inv k.succ 0 = 0 := fun _ ↦ rfl
    have hPinvss : ∀ a b : Fin n, Phat_inv a.succ b.succ = P₁⁻¹.val a b := fun _ _ ↦ rfl
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Phat_val, Phat_inv, blockOneMatrix, L, U, Matrix.mul_apply, Fin.sum_univ_succ,
        hAtilde_00, c₀]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hPinv0s, hPinvss, L, U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        zero_mul, Finset.sum_const_zero, add_zero, mul_zero, zero_add]
      have hlhs : ∑ k : Fin n, (Phat_val * Atilde) 0 k.succ * P₁⁻¹.val k j' =
          ∑ k : Fin n, r k * P₁⁻¹.val k j' := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [Phat_val, blockOneMatrix, r]
      have hrhs : a₀ * rowU j' = ∑ k : Fin n, r k * P₁⁻¹.val k j' := by
        simp only [rowU, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha₀_ne0,
          one_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hlhs, hrhs]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hPinv00, hPinvs0, L, U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      have hlhs : (Phat_val * Atilde) i'.succ 0 = (P₁.val *ᵥ e₀') i' := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [Phat_val, blockOneMatrix, hAtilde_succ0, Matrix.mulVec, dotProduct]
      have hrhs : colL i' * b₀ = (P₁.val *ᵥ e₀') i' := by
        simp [colL, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hb₀_ne0]
      rw [hlhs, hrhs]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [hPinv0s, hPinvss, L, U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_add]
      have hlhs : ∑ k : Fin n, (Phat_val * Atilde) i'.succ k.succ * P₁⁻¹.val k j' =
          (P₁.val * (Matrix.of fun (a b : Fin n) ↦ Atilde a.succ b.succ) * P₁⁻¹.val) i' j' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [Phat_val, blockOneMatrix]
      have hB_decomp : (Matrix.of fun (a b : Fin n) ↦ Atilde a.succ b.succ) =
          B + Matrix.of fun a b ↦ c₀⁻¹ * e₀' a * r b := by
        ext a b
        simp [B]
      have hrank1 : (P₁.val * (Matrix.of fun a b ↦ c₀⁻¹ * e₀' a * r b) * P₁⁻¹.val) i' j' =
          colL i' * rowU j' := by
        simp only [Matrix.mul_apply, Matrix.of_apply, colL, rowU, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ k : Fin n, (∑ l : Fin n, P₁.val i' l * (c₀⁻¹ * e₀' l * r k)) * P₁⁻¹.val k j'
            = ∑ k : Fin n, ∑ l : Fin n,
                (b₀⁻¹ * (P₁.val i' l * e₀' l)) * (a₀⁻¹ * (P₁⁻¹.val k j' * r k)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              dsimp [c₀]
              rw [mul_inv]
              ring
          _ = (∑ l : Fin n, b₀⁻¹ * (P₁.val i' l * e₀' l)) *
                (∑ k : Fin n, a₀⁻¹ * (P₁⁻¹.val k j' * r k)) := by
              rw [Finset.sum_mul_sum, Finset.sum_comm]
          _ = (b₀⁻¹ * ∑ l : Fin n, P₁.val i' l * e₀' l) *
                (a₀⁻¹ * ∑ k : Fin n, P₁⁻¹.val k j' * r k) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hLU1 : ∑ k : Fin n, L₁ i' k * U₁ k j' = (P₁.val * B * P₁⁻¹.val) i' j' := by
        rw [hP₁B, Matrix.mul_apply]
      rw [hlhs, hB_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hrank1, hLU1]
      ring
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact (not_lt_zero hij).elim
    · exact (not_lt_zero hij).elim
    · simp [L]
    · exact hL₁_tri (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [L] using ha₀_norm
    · simpa [L] using hL₁_norm i'
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [L] using ha₀_notFa
    · simpa [L] using (not_or.mp (Finset.mem_insert.not.mp (hL₁_notFa i'))).2
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · have hnot := (not_or.mp (Finset.mem_insert.not.mp (hL₁_notFa j'))).1
      simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hij
      exact absurd hij.symm hnot
    · have hnot := (not_or.mp (Finset.mem_insert.not.mp (hL₁_notFa i'))).1
      simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hij
      exact absurd hij hnot
    · simp only [L, Matrix.of_apply, Fin.cases_succ] at hij
      exact congrArg Fin.succ (hL₁_inj hij)
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact (not_lt_zero hij).elim
    · exact (not_lt_zero hij).elim
    · simp [U]
    · exact hU₁_tri (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [U] using hb₀_norm
    · simpa [U] using hU₁_norm i'
  · intro i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simpa [U] using hb₀_notFb
    · simpa [U] using (not_or.mp (Finset.mem_insert.not.mp (hU₁_notFb i'))).2
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · have hnot := (not_or.mp (Finset.mem_insert.not.mp (hU₁_notFb j'))).1
      simp only [U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hij
      exact absurd hij.symm hnot
    · have hnot := (not_or.mp (Finset.mem_insert.not.mp (hU₁_notFb i'))).1
      simp only [U, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hij
      exact absurd hij hnot
    · simp only [U, Matrix.of_apply, Fin.cases_succ] at hij
      exact congrArg Fin.succ (hU₁_inj hij)

/-- **Sourour unit-circle triangular factorization**: every non-scalar matrix
`A : Matrix (Fin n) (Fin n) ℂ` (`2 ≤ n`) with `‖A.det‖ = 1` is similar in `GL_n(ℂ)` to a product
`L * U` of a lower-triangular matrix `L` and an upper-triangular matrix `U` whose diagonal entries
lie on the unit circle, are pairwise distinct, and avoid any prescribed finite forbidden sets
`Fa, Fb : Finset ℂ`. -/
theorem exists_isConj_lower_mul_upper_unit_circle {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : ‖A.det‖ = 1) (hns : ∀ c : ℂ, A ≠ c • 1)
    (Fa Fb : Finset ℂ) :
    ∃ (P : GeneralLinearGroup (Fin n) ℂ) (L U : Matrix (Fin n) (Fin n) ℂ),
      P.val * A * P⁻¹.val = L * U ∧
      Lᵀ.IsUpperTriangular ∧ (∀ i, ‖L i i‖ = 1) ∧ (∀ i, L i i ∉ Fa) ∧
        Function.Injective (fun i ↦ L i i) ∧
      U.IsUpperTriangular ∧ (∀ i, ‖U i i‖ = 1) ∧ (∀ i, U i i ∉ Fb) ∧
        Function.Injective (fun i ↦ U i i) := by
  induction n, hn using Nat.le_induction generalizing Fa Fb with
  | base =>
    exact exists_isConj_lower_mul_upper_unit_circle_two hdet hns Fa Fb
  | succ k hk ih =>
    exact exists_isConj_lower_mul_upper_unit_circle_step hk
      (fun B hBdet hBns Fa' Fb' ↦ ih hBdet hBns Fa' Fb') hdet hns Fa Fb

end SourourInduction

/-! ### 4. Ballantine's four-coninvolution theorem and concrete witness -/

section Ballantine

/-- **Ballantine's Four-Coninvolution Theorem** (sufficient direction): every complex matrix
`A : Matrix (Fin n) (Fin n) ℂ` with `‖A.det‖ = 1` is a product of four coninvolutory matrices. -/
theorem isProdConinvolutory_four_of_norm_det_eq_one {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : ‖A.det‖ = 1) :
    A.IsProdConinvolutory 4 := by
  by_cases hsc : ∃ c : ℂ, A = c • 1
  · rcases hsc with ⟨c, rfl⟩
    rcases n with _ | m
    · exact (isConinvolutory_fin_zero _).isProdConinvolutory_one.le (by omega)
    · have hc_norm : ‖c‖ = 1 := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow] at hdet
        have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg c
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ‖c‖ ^ (m + 1) < 1 := by
            simpa using pow_lt_pow_left₀ hlt hc_nonneg (Nat.succ_ne_zero m)
          linarith
        · have : 1 < ‖c‖ ^ (m + 1) := by
            simpa using pow_lt_pow_left₀ hgt zero_le_one (Nat.succ_ne_zero m)
          linarith
      have hdiag : (c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) =
          Matrix.diagonal (fun _ ↦ c) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag]
      exact (isConinvolutory_diagonal_of_norm_eq_one (fun _ ↦ hc_norm)).isProdConinvolutory_one.le
        (by omega)
  · push Not at hsc
    have hn : 2 ≤ n := by
      by_contra hlt
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl
      · exact hsc 0 (Subsingleton.elim _ _)
      · refine hsc (A 0 0) ?_
        ext i j
        fin_cases i
        fin_cases j
        simp
    obtain ⟨P, L, U, hPA, hLtri, hLnorm, _, hLinj, hUtri, hUnorm, _, hUinj⟩ :=
      exists_isConj_lower_mul_upper_unit_circle hn hdet hsc ∅ ∅
    have hL2 : L.IsProdConinvolutory 2 :=
      isProdConinvolutory_two_of_isLowerTriangular_unit_circle hLtri hLnorm hLinj
    have hU2 : U.IsProdConinvolutory 2 :=
      isProdConinvolutory_two_of_isUpperTriangular_unit_circle hUtri hUnorm hUinj
    have hLU4 : (L * U).IsProdConinvolutory 4 := hL2.mul hU2
    rw [← hPA] at hLU4
    exact (isProdConinvolutory_four_conj_iff P A).mp hLU4

/-- **Ballantine's Four-Coninvolution Theorem** (Ballantine 1979, Theorem 5): a complex matrix
`A : Matrix (Fin n) (Fin n) ℂ` is a product of four coninvolutory matrices if and only if
`‖A.det‖ = 1`. -/
theorem isProdConinvolutory_four_iff_norm_det_eq_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    A.IsProdConinvolutory 4 ↔ ‖A.det‖ = 1 :=
  ⟨IsProdConinvolutory.norm_det, isProdConinvolutory_four_of_norm_det_eq_one⟩

/-- Concrete non-trivial witness for Ballantine's four-coninvolution theorem: the non-diagonal
shear-scaling matrix `[[2, 1], [0, 1 / 2]]` in `M_2(ℂ)` has determinant `1` (modulus `1`) and is
a product of four coninvolutory matrices. -/
theorem isProdConinvolutory_four_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else (2 : ℂ)⁻¹)
    ‖W.det‖ = 1 ∧ W.IsProdConinvolutory 4 := by
  intro W
  have hdet : ‖W.det‖ = 1 := by
    have hW : W.det = 1 := by
      rw [Matrix.det_fin_two]
      simp [W]
    rw [hW, norm_one]
  exact ⟨hdet, isProdConinvolutory_four_of_norm_det_eq_one hdet⟩

end Ballantine

end Matrix
