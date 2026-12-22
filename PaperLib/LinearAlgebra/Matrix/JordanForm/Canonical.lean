/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.JordanForm.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# The Jordan Canonical Form Theorem, Uniqueness, and Real Specialization

This module proves the Jordan Canonical Form Theorem, block-permutation uniqueness, real similarity
specialization under real spectrum, and concrete `2 × 2` sharpness witnesses:
1. **Existence for split characteristic polynomials over arbitrary fields**:
   `Matrix.exists_jordanBlockMatrix_of_splits`, proved by strong induction on `n` via generalized
   eigenspace/eigenrange splitting `ES ⊕ ER`, reversed `Module.End.JordanChainBasis` chains on
   `ES`, and characteristic-polynomial divisibility on `ER`.
2. **Unconditional existence over algebraically closed fields and over `ℂ`**:
   `Matrix.exists_jordanBlockMatrix_of_isAlgClosed` and `Matrix.exists_jordanBlockMatrix_complex`.
3. **Uniqueness up to block permutation**: `Matrix.jordanBlockMatrix_blocks_unique`, proved over any
   field from second-order finite differences of shifted-power kernel dimensions.
4. **Real similarity under real complex spectrum**:
   `Matrix.splits_charpoly_real_of_forall_complex_charpoly_isRoot_im_eq_zero`,
   `Matrix.splits_charpoly_real_of_forall_complex_eigenvalue_im_eq_zero`,
   `Matrix.exists_jordanBlockMatrix_real_of_real_eigenvalues`, and
   `Matrix.exists_jordanBlockMatrix_real_of_forall_complex_charpoly_isRoot_im_eq_zero`.
5. **Combined complex theorem and sharpness witnesses**:
   `Matrix.jordanBlockMatrix_canonical_form_complex`, non-diagonalizability of
   `Matrix.elemJordanBlock 2 (0 : ℚ)`, and non-upper-triangularizability (hence
   non-Jordan-similarity) over `ℝ` of `Matrix.rotationNinetyMatrix`.

## Main declarations

- `Matrix.exists_jordanBlockMatrix_of_splits`, `Matrix.exists_jordanBlockMatrix_of_isAlgClosed`,
  `Matrix.exists_jordanBlockMatrix_complex`: existence of Jordan canonical form.
- `Matrix.jordanBlockMatrix_blocks_unique`: uniqueness of `(sizes, eigs)` up to block permutation.
- `Matrix.splits_charpoly_real_of_forall_complex_charpoly_isRoot_im_eq_zero`,
  `Matrix.splits_charpoly_real_of_forall_complex_eigenvalue_im_eq_zero`,
  `Matrix.exists_jordanBlockMatrix_real_of_real_eigenvalues`,
  `Matrix.exists_jordanBlockMatrix_real_of_forall_complex_charpoly_isRoot_im_eq_zero`: real Jordan
  canonical form when all complex eigenvalues (or complex characteristic roots) have zero imaginary
  part.
- `Matrix.jordanBlockMatrix_canonical_form_complex`: combined complex Jordan Canonical Form
  Theorem.
- `Matrix.not_exists_diagonal_conj_elemJordanBlock_two_zero_rat`,
  `Matrix.rotationNinetyMatrix`, `Matrix.rotationNinetyMatrix_def`,
  `Matrix.hasEigenvalue_complex_I_rotationNinetyMatrix`,
  `Matrix.not_exists_isUpperTriangular_conj_rotationNinetyMatrix`,
  `Matrix.not_exists_jordanBlockMatrix_conj_rotationNinetyMatrix`: concrete `2 × 2` witnesses over
  `ℚ` and `ℝ`.

## References

* Pingzhi Yuan, Lihua You, *On the similarity of Tensors*, arXiv:1309.5189 (2013) (source
  licensed under CC BY 3.0).
-/

public section

open Finset Module Polynomial

namespace Matrix

/-! ### Reversed Jordan-chain basis on a nilpotent generalized eigenspace -/

section NilpotentBlockBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given an endomorphism `f : End K V` such that `f - μ₀ • 1` is nilpotent on a `d`-dimensional
`K`-vector space `V`, reversing a `Module.End.JordanChainBasis` of `f - μ₀ • 1` produces a basis
`bV : Basis (Fin d) K V` in which `LinearMap.toMatrix bV bV f` is literally
`jordanBlockMatrix sizes (fun _ ↦ μ₀) hsum` with positive block sizes. -/
private theorem exists_basis_toMatrix_eq_jordanBlockMatrix_of_isNilpotent_sub
    [FiniteDimensional K V] (f : Module.End K V) (μ₀ : K) {d : ℕ}
    (hd : Module.finrank K V = d)
    (hnil : IsNilpotent (f - algebraMap K (Module.End K V) μ₀)) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = d) (bV : Basis (Fin d) K V),
      (∀ b, 0 < sizes b) ∧
      LinearMap.toMatrix bV bV f = jordanBlockMatrix sizes (fun _ ↦ μ₀) hsum := by
  classical
  set g := f - algebraMap K (Module.End K V) μ₀
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis (f := g) hnil
  let k : ℕ := @Fintype.card ι hfin
  let eι : ι ≃ Fin k := @Fintype.equivFin ι hfin
  let sizes : Fin k → ℕ := fun b ↦ c.len (eι.symm b)
  have hpos : ∀ b : Fin k, 0 < sizes b := fun b ↦ c.len_pos (eι.symm b)
  have hsum : ∑ b : Fin k, sizes b = d := by
    have h1 : Module.finrank K V = @Finset.sum ι ℕ _ (@Finset.univ ι hfin) c.len :=
      @Module.End.JordanChainBasis.finrank_eq_sum_len K V _ _ _ g ι _ hfin c
    have h2 : ∑ b : Fin k, sizes b = @Finset.sum ι ℕ _ (@Finset.univ ι hfin) c.len := by
      simpa [sizes] using (Equiv.sum_comp eι.symm c.len)
    omega
  let eIdx := jordanBlockIndexEquiv sizes hsum
  let revSigmaSymm : (Σ b : Fin k, Fin (sizes b)) ≃ (Σ i : ι, Fin (c.len i)) :=
    Equiv.sigmaCongr eι.symm fun _ ↦ Fin.revPerm
  let bV : Basis (Fin d) K V := c.basis.reindex (revSigmaSymm.symm.trans eIdx)
  have hbV_apply (b : Fin k) (r : Fin (sizes b)) :
      bV (eIdx ⟨b, r⟩) = c.basis ⟨eι.symm b, r.rev⟩ := by
    simp only [bV, Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.symm_symm]
    rfl
  have hg_apply (b : Fin k) (r : Fin (sizes b)) :
      g (bV (eIdx ⟨b, r⟩)) =
        if hr0 : (r : ℕ) = 0 then 0
        else bV (eIdx ⟨b, ⟨(r : ℕ) - 1, by omega⟩⟩) := by
    rw [hbV_apply, c.apply_basis]
    have hr_lt : (r : ℕ) < sizes b := r.isLt
    have hlen_eq : c.len (eι.symm b) = sizes b := rfl
    have hrev_val : ((r.rev : Fin (c.len (eι.symm b))) : ℕ) = sizes b - ((r : ℕ) + 1) :=
      Fin.val_rev r
    split_ifs with hstep hr0 hr0
    · omega
    · rw [hbV_apply]
      congr 1
      have hfin_eq : (⟨(r.rev : ℕ) + 1, hstep⟩ : Fin (c.len (eι.symm b))) =
          (⟨(r : ℕ) - 1, by omega⟩ : Fin (sizes b)).rev := by
        apply Fin.ext
        have hrev2 :
            (((⟨(r : ℕ) - 1, by omega⟩ : Fin (sizes b)).rev : Fin (c.len (eι.symm b))) : ℕ) =
              sizes b - (((r : ℕ) - 1) + 1) :=
          Fin.val_rev ⟨(r : ℕ) - 1, by omega⟩
        dsimp only at hrev2 ⊢
        omega
      exact congrArg (Sigma.mk (eι.symm b)) hfin_eq
    · rfl
    · omega
  refine ⟨k, sizes, hsum, bV, hpos, ?_⟩
  have hf_eq : f = algebraMap K (Module.End K V) μ₀ + g := by
    simp [g]
  rw [hf_eq, map_add, LinearMap.toMatrix_algebraMap]
  ext i j
  obtain ⟨⟨b₁, r₁⟩, rfl⟩ := eIdx.surjective i
  obtain ⟨⟨b₂, r₂⟩, rfl⟩ := eIdx.surjective j
  rw [Matrix.add_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have heIdx_eq : eIdx ⟨b₁, r₁⟩ = eIdx ⟨b₂, r₂⟩ ↔ (⟨b₁, r₁⟩ : Σ b, Fin (sizes b)) = ⟨b₂, r₂⟩ :=
    eIdx.apply_eq_iff_eq
  rw [LinearMap.toMatrix_apply, hg_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    rw [jordanBlockMatrix_apply_block_eq, elemJordanBlock_apply]
    have hsigma_eq : (⟨b₁, r₁⟩ : Σ b, Fin (sizes b)) = ⟨b₁, r₂⟩ ↔ r₁ = r₂ := by simp
    simp only [heIdx_eq, hsigma_eq]
    congr 1
    split_ifs with hr0 hsup hsup
    · omega
    · simp
    · have hmatch : (⟨(r₂ : ℕ) - 1, by omega⟩ : Fin (sizes b₁)) = r₁ := by
        ext; dsimp; omega
      rw [hmatch, Basis.repr_self, Finsupp.single_eq_same]
    · have hne : eIdx ⟨b₁, ⟨(r₂ : ℕ) - 1, by omega⟩⟩ ≠ eIdx ⟨b₁, r₁⟩ := by
        intro heq
        have h1 := eIdx.injective heq
        have h2 : (r₂ : ℕ) - 1 = (r₁ : ℕ) :=
          congrArg (fun p : Σ b, Fin (sizes b) ↦ (p.2 : ℕ)) h1
        omega
      rw [Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  · rw [jordanBlockMatrix_apply_block_ne sizes (fun _ ↦ μ₀) hsum hb]
    have hsigma_ne : (⟨b₁, r₁⟩ : Σ b, Fin (sizes b)) ≠ ⟨b₂, r₂⟩ :=
      fun h ↦ hb (congrArg Sigma.fst h)
    have hite0 :
        (if eIdx ⟨b₁, r₁⟩ = eIdx ⟨b₂, r₂⟩ then μ₀ else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd (eIdx.injective h) hsigma_ne
    rw [hite0, zero_add]
    split_ifs with hr0
    · simp
    · have hne : eIdx ⟨b₂, ⟨(r₂ : ℕ) - 1, by omega⟩⟩ ≠ eIdx ⟨b₁, r₁⟩ :=
        fun heq ↦ hb (congrArg Sigma.fst (eIdx.injective heq)).symm
      rw [Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]

end NilpotentBlockBasis

/-! ### Existence of Jordan canonical form -/

section Existence

private theorem submatrix_finCongr_jordanBlockMatrix {R : Type*} [Zero R] [One R] [Add R]
    {k n₁ n₂ : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R)
    (hsum₁ : ∑ b, sizes b = n₁) (h : n₁ = n₂) :
    (jordanBlockMatrix sizes eigs hsum₁).submatrix (finCongr h).symm (finCongr h).symm =
      jordanBlockMatrix sizes eigs (hsum₁.trans h) := by
  subst h
  rfl

/-- **Existence of Jordan canonical form for split characteristic polynomials**: over any field
`K`, if `A : Matrix (Fin n) (Fin n) K` has `A.charpoly.Splits`, then `A` is similar via a unit
`S : Matrix (Fin n) (Fin n) K` to `jordanBlockMatrix sizes eigs hsum` with positive block
sizes. -/
theorem exists_jordanBlockMatrix_of_splits {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hsplit : A.charpoly.Splits) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → K)
      (S : Matrix (Fin n) (Fin n) K),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧ A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · refine ⟨0, Fin.elim0, by simp, Fin.elim0, 1, fun b ↦ b.elim0, isUnit_one, ?_⟩
      ext i j
      exact i.elim0
    · have hdeg_nat : A.charpoly.natDegree = m + 1 := by
        simp
      have hdeg_ne : A.charpoly.degree ≠ 0 :=
        Polynomial.degree_ne_of_natDegree_ne (by rw [hdeg_nat]; exact Nat.succ_ne_zero m)
      obtain ⟨μ₀, hμ₀_eval⟩ := hsplit.exists_eval_eq_zero hdeg_ne
      set f : Module.End K (Fin (m + 1) → K) := Matrix.toLin' A
      have hμ₀_eig : f.HasEigenvalue μ₀ := by
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
          show f.charpoly = A.charpoly from Matrix.charpoly_mulVecLin A]
        exact hμ₀_eval
      let ES := f.genEigenspace μ₀ ((m + 1 : ℕ) : ℕ∞)
      let ER := f.genEigenrange μ₀ ((m + 1 : ℕ) : ℕ∞)
      have h_f_ES : ∀ x ∈ ES, f x ∈ ES :=
        fun x hx ↦ f.mapsTo_genEigenspace_of_comm rfl μ₀ ((m + 1 : ℕ) : ℕ∞) hx
      have h_f_ER : ∀ x ∈ ER, f x ∈ ER :=
        fun x hx ↦ Module.End.map_genEigenrange_le (Submodule.mem_map_of_mem hx)
      let fS : Module.End K ES := f.restrict h_f_ES
      let fR : Module.End K ER := f.restrict h_f_ER
      have h_dim_V : Module.finrank K (Fin (m + 1) → K) = m + 1 := Module.finrank_fin_fun K
      have h_dim_ES_pos : 0 < Module.finrank K ES := by
        have hpos :=
          Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hμ₀_eig (Nat.zero_lt_succ m)
        simpa [ES, h_dim_V] using hpos
      have h_dim_add : Module.finrank K ER + Module.finrank K ES = m + 1 := by
        dsimp +instances only [ER, ES]
        rw [Module.End.genEigenspace_nat, Module.End.genEigenrange_nat]
        exact (LinearMap.finrank_range_add_finrank_ker _).trans h_dim_V
      set dS := Module.finrank K ES
      set dR := Module.finrank K ER
      have hdR_lt : dR < m + 1 := by omega
      have h_disj : Disjoint ER ES := by
        have hd := Module.End.generalized_eigenvec_disjoint_range_ker f μ₀
        rwa [h_dim_V] at hd
      have h_sup : ES ⊔ ER = ⊤ := by
        rw [sup_comm]
        exact Submodule.eq_top_of_disjoint ER ES (by rw [h_dim_V]; omega) h_disj
      have h_compl : IsCompl ES ER := ⟨h_disj.symm, codisjoint_iff.mpr h_sup⟩
      have h_nil_S : IsNilpotent (fS - algebraMap K (Module.End K ES) μ₀) := by
        refine ⟨m + 1, ?_⟩
        refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
        have hx' : ((f - μ₀ • (1 : Module.End K (Fin (m + 1) → K))) ^ (m + 1)) x = 0 := by
          exact (Module.End.mem_genEigenspace_nat.mp hx)
        have hsub_eq : fS - algebraMap K (Module.End K ES) μ₀ =
            (f - μ₀ • (1 : Module.End K (Fin (m + 1) → K))).restrict
              (fun y hy ↦ Submodule.sub_mem _ (h_f_ES y hy) (ES.smul_mem μ₀ hy)) := by
          ext ⟨y, hy⟩
          simp [fS, Algebra.algebraMap_eq_smul_one]
        rw [hsub_eq, LinearMap.zero_apply, ZeroMemClass.coe_zero,
          Module.End.pow_restrict, LinearMap.restrict_apply]
        exact hx'
      obtain ⟨k₀, sizes₀, hsum₀, bS, hpos₀, hmatS⟩ :=
        exists_basis_toMatrix_eq_jordanBlockMatrix_of_isNilpotent_sub fS μ₀
          (rfl : Module.finrank K ES = dS) h_nil_S
      let bR : Basis (Fin dR) K ER := Module.finBasisOfFinrankEq K ER rfl
      set AR : Matrix (Fin dR) (Fin dR) K := LinearMap.toMatrix bR bR fR
      let eCompl : (ES × ER) ≃ₗ[K] (Fin (m + 1) → K) :=
        Submodule.prodEquivOfIsCompl ES ER h_compl
      have hdSR : dS + dR = m + 1 := by omega
      let eFinSum : (Fin dS ⊕ Fin dR) ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr hdSR)
      let bProd : Basis (Fin dS ⊕ Fin dR) K (ES × ER) := bS.prod bR
      let bV : Basis (Fin (m + 1)) K (Fin (m + 1) → K) := (bProd.map eCompl).reindex eFinSum
      have hf_conj : eCompl.symm.conj f = fS.prodMap fR := by
        apply bProd.ext
        rintro (i | j)
        · rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
          simp [bProd, eCompl, fS, Submodule.coe_prodEquivOfIsCompl']
        · rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq]
          simp [bProd, eCompl, fR, Submodule.coe_prodEquivOfIsCompl']
      have htoMat_bV :
          LinearMap.toMatrix bV bV f =
            (Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0 AR).submatrix
              eFinSum.symm eFinSum.symm := by
        have h1 : LinearMap.toMatrix (bProd.map eCompl) (bProd.map eCompl) f =
            LinearMap.toMatrix bProd bProd (eCompl.symm.conj f) := by
          ext p q
          simp [LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
        have h2 : LinearMap.toMatrix bV bV f =
            (LinearMap.toMatrix (bProd.map eCompl) (bProd.map eCompl) f).submatrix
              eFinSum.symm eFinSum.symm := by
          ext p q
          simp [bV, LinearMap.toMatrix_apply]
        rw [h2, h1, hf_conj, LinearMap.toMatrix_prodMap, hmatS]
      let bStd : Basis (Fin (m + 1)) K (Fin (m + 1) → K) := Pi.basisFun K (Fin (m + 1))
      set P : Matrix (Fin (m + 1)) (Fin (m + 1)) K := bStd.toMatrix bV
      have hP_inv_mul : P * bV.toMatrix bStd = 1 := bStd.toMatrix_mul_toMatrix_flip bV
      have hP_mul_inv : bV.toMatrix bStd * P = 1 := bV.toMatrix_mul_toMatrix_flip bStd
      have hP_unit : IsUnit P := .of_mul_eq_one (bV.toMatrix bStd) hP_inv_mul
      have hP_inv_eq : P⁻¹ = bV.toMatrix bStd := Matrix.inv_eq_right_inv hP_inv_mul
      have hA_conj : A = P * LinearMap.toMatrix bV bV f * P⁻¹ := by
        have hStd : LinearMap.toMatrix bStd bStd f = A := by
          simp [bStd, f]
        rw [← hStd, hP_inv_eq]
        symm
        exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bStd bV bStd bV f
      have hchar_eq : A.charpoly =
          (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀).charpoly * AR.charpoly := by
        have hc1 : f.charpoly = A.charpoly := Matrix.charpoly_mulVecLin A
        have hc2 : (LinearMap.toMatrix bV bV f).charpoly = f.charpoly :=
          LinearMap.charpoly_toMatrix f bV
        rw [← hc1, ← hc2, htoMat_bV]
        change (Matrix.reindex eFinSum eFinSum
            (Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀)
              0 0 AR)).charpoly = _
        rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
      have hsplit_AR : AR.charpoly.Splits := by
        have hA_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
        exact hsplit.of_dvd hA_ne ⟨(jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀).charpoly,
          by rw [hchar_eq, mul_comm]⟩
      obtain ⟨kR, sizesR, hsumR, eigsR, SR, hposR, hSR_unit, hAR_eq⟩ :=
        ih dR hdR_lt AR hsplit_AR
      have hSR_det : IsUnit SR.det := (Matrix.isUnit_iff_isUnit_det SR).mp hSR_unit
      let k := k₀ + kR
      let sizes : Fin k → ℕ := Fin.append sizes₀ sizesR
      let eigs : Fin k → K := Fin.append (fun _ ↦ μ₀) eigsR
      have hsum_append : ∑ b, Fin.append sizes₀ sizesR b = dS + dR := by
        rw [Fin.sum_univ_add]
        have h1 : ∑ i : Fin k₀, Fin.append sizes₀ sizesR (Fin.castAdd kR i) = dS := by
          simpa using hsum₀
        have h2 : ∑ i : Fin kR, Fin.append sizes₀ sizesR (Fin.natAdd k₀ i) = dR := by
          simpa using hsumR
        rw [h1, h2]
      have hsum : ∑ b : Fin k, sizes b = m + 1 := hsum_append.trans hdSR
      have hpos : ∀ b : Fin k, 0 < sizes b := by
        refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_)
        · simpa [sizes] using hpos₀ b
        · simpa [sizes] using hposR b
      let D : Matrix (Fin dS ⊕ Fin dR) (Fin dS ⊕ Fin dR) K := Matrix.fromBlocks 1 0 0 SR
      let Dinv : Matrix (Fin dS ⊕ Fin dR) (Fin dS ⊕ Fin dR) K := Matrix.fromBlocks 1 0 0 SR⁻¹
      have hD_mul : D * Dinv = 1 := by
        rw [← Matrix.fromBlocks_one]
        simp [D, Dinv, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv SR hSR_det]
      let T : Matrix (Fin (m + 1)) (Fin (m + 1)) K := D.submatrix eFinSum.symm eFinSum.symm
      let Tinv : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Dinv.submatrix eFinSum.symm eFinSum.symm
      have hT_mul : T * Tinv = 1 := by
        dsimp only [T, Tinv]
        rw [Matrix.submatrix_mul_equiv D Dinv eFinSum.symm eFinSum.symm eFinSum.symm, hD_mul,
          Matrix.submatrix_one_equiv]
      have hT_unit : IsUnit T := .of_mul_eq_one Tinv hT_mul
      let S : Matrix (Fin (m + 1)) (Fin (m + 1)) K := P * T
      have hS_unit : IsUnit S := hP_unit.mul hT_unit
      have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
      have hS_inv : S⁻¹ = Tinv * P⁻¹ := by
        apply Matrix.inv_eq_right_inv
        calc
          (P * T) * (Tinv * P⁻¹) = P * (T * Tinv) * P⁻¹ := by simp [Matrix.mul_assoc]
          _ = P * P⁻¹ := by rw [hT_mul, Matrix.mul_one]
          _ = 1 := Matrix.mul_nonsing_inv P hP_det
      refine ⟨k, sizes, hsum, eigs, S, hpos, hS_unit, ?_⟩
      have hBlocks_conj :
          D * Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0
              (jordanBlockMatrix sizesR eigsR hsumR) * Dinv =
            Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0 AR := by
        simp [D, Dinv, Matrix.fromBlocks_multiply, ← hAR_eq]
      have hJ_sub :
          (Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0
              (jordanBlockMatrix sizesR eigsR hsumR)).submatrix
            eFinSum.symm eFinSum.symm =
            jordanBlockMatrix sizes eigs hsum := by
        have happ := jordanBlockMatrix_append sizes₀ (fun _ ↦ μ₀) hsum₀
          sizesR eigsR hsumR hsum_append
        have hsub2 :
            (Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0
                (jordanBlockMatrix sizesR eigsR hsumR)).submatrix
              eFinSum.symm eFinSum.symm =
              ((Matrix.fromBlocks (jordanBlockMatrix sizes₀ (fun _ ↦ μ₀) hsum₀) 0 0
                  (jordanBlockMatrix sizesR eigsR hsumR)).submatrix
                finSumFinEquiv.symm finSumFinEquiv.symm).submatrix
              (finCongr hdSR).symm (finCongr hdSR).symm := by
          ext p q
          rfl
        rw [hsub2, happ]
        exact submatrix_finCongr_jordanBlockMatrix sizes eigs hsum_append hdSR
      have hT_conj :
          T * jordanBlockMatrix sizes eigs hsum * Tinv = LinearMap.toMatrix bV bV f := by
        rw [← hJ_sub, htoMat_bV]
        dsimp only [T, Tinv]
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hBlocks_conj]
      calc
        A = P * LinearMap.toMatrix bV bV f * P⁻¹ := hA_conj
        _ = P * (T * jordanBlockMatrix sizes eigs hsum * Tinv) * P⁻¹ := by rw [hT_conj]
        _ = (P * T) * jordanBlockMatrix sizes eigs hsum * (Tinv * P⁻¹) := by
          simp [Matrix.mul_assoc]
        _ = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ := by rw [← hS_inv]

/-- **Unconditional existence of Jordan canonical form over algebraically closed fields**: every
square matrix `A : Matrix (Fin n) (Fin n) K` over an algebraically closed field `K` is similar to
a block-diagonal Jordan matrix with positive block sizes. -/
theorem exists_jordanBlockMatrix_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → K)
      (S : Matrix (Fin n) (Fin n) K),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧ A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ :=
  exists_jordanBlockMatrix_of_splits A (IsAlgClosed.splits A.charpoly)

/-- **Unconditional existence of Jordan canonical form over `ℂ`**: every complex square matrix
`A : Matrix (Fin n) (Fin n) ℂ` is similar to a complex Jordan matrix with positive block sizes. -/
theorem exists_jordanBlockMatrix_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℂ)
      (S : Matrix (Fin n) (Fin n) ℂ),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧ A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ :=
  exists_jordanBlockMatrix_of_isAlgClosed A

end Existence

/-! ### Uniqueness of Jordan blocks up to block permutation -/

section Uniqueness

private theorem card_blocks_eq_succ_of_sum_min {K : Type*} [DecidableEq K] {k : ℕ}
    (sizes : Fin k → ℕ) (eigs : Fin k → K) (μ : K) (m : ℕ) :
    #{b : Fin k | sizes b = m + 1 ∧ eigs b = μ} =
      ((∑ b : Fin k, if eigs b = μ then min (m + 1) (sizes b) else 0) -
        (∑ b : Fin k, if eigs b = μ then min m (sizes b) else 0)) -
      ((∑ b : Fin k, if eigs b = μ then min (m + 2) (sizes b) else 0) -
        (∑ b : Fin k, if eigs b = μ then min (m + 1) (sizes b) else 0)) := by
  have hstep (d : ℕ) :
      (∑ b : Fin k, if eigs b = μ then min (d + 1) (sizes b) else 0) =
        (∑ b : Fin k, if eigs b = μ then min d (sizes b) else 0) +
          #{b : Fin k | d < sizes b ∧ eigs b = μ} := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases he : eigs b = μ
    · by_cases hd : d < sizes b <;> simp [he, hd] <;> omega
    · simp [he]
  have hsplit :
      #{b : Fin k | m < sizes b ∧ eigs b = μ} =
        #{b : Fin k | sizes b = m + 1 ∧ eigs b = μ} +
          #{b : Fin k | m + 1 < sizes b ∧ eigs b = μ} := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases he : eigs b = μ
    · rcases lt_trichotomy (sizes b) (m + 1) with hlt | heq | hgt
      · have h1 : ¬ m < sizes b := by omega
        have h2 : sizes b ≠ m + 1 := by omega
        have h3 : ¬ m + 1 < sizes b := by omega
        simp [he, h1, h2, h3]
      · simp [he, heq]
      · have h1 : m < sizes b := by omega
        have h2 : sizes b ≠ m + 1 := by omega
        simp [he, h1, h2, hgt]
    · simp [he]
  rw [hstep (m + 1), hstep m, hsplit]
  omega

/-- **Uniqueness of Jordan canonical form up to block permutation**: over any field `K`, if two
Jordan matrices with positive block sizes are conjugate to the same matrix via invertible matrices
`S₁` and `S₂`, then their tuples of `(sizes, eigs)` agree up to a permutation `π : Fin k₁ ≃ Fin k₂`
of the blocks. -/
theorem jordanBlockMatrix_blocks_unique {K : Type*} [Field K] {n k₁ k₂ : ℕ}
    {sizes₁ : Fin k₁ → ℕ} {eigs₁ : Fin k₁ → K} {hsum₁ : ∑ b, sizes₁ b = n}
    {sizes₂ : Fin k₂ → ℕ} {eigs₂ : Fin k₂ → K} {hsum₂ : ∑ b, sizes₂ b = n}
    {S₁ S₂ : Matrix (Fin n) (Fin n) K}
    (hpos₁ : ∀ b, 0 < sizes₁ b) (hpos₂ : ∀ b, 0 < sizes₂ b)
    (hS₁ : IsUnit S₁) (hS₂ : IsUnit S₂)
    (heq : S₁ * jordanBlockMatrix sizes₁ eigs₁ hsum₁ * S₁⁻¹ =
      S₂ * jordanBlockMatrix sizes₂ eigs₂ hsum₂ * S₂⁻¹) :
    ∃ π : Fin k₁ ≃ Fin k₂, sizes₁ = sizes₂ ∘ π ∧ eigs₁ = eigs₂ ∘ π := by
  classical
  set J₁ := jordanBlockMatrix sizes₁ eigs₁ hsum₁
  set J₂ := jordanBlockMatrix sizes₂ eigs₂ hsum₂
  have hdet₁ : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁
  have hdet₂ : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂
  set Q : Matrix (Fin n) (Fin n) K := S₁⁻¹ * S₂
  set Qinv : Matrix (Fin n) (Fin n) K := S₂⁻¹ * S₁
  have hQ_mul : Q * Qinv = 1 := by
    calc
      (S₁⁻¹ * S₂) * (S₂⁻¹ * S₁) = S₁⁻¹ * (S₂ * S₂⁻¹) * S₁ := by simp [Matrix.mul_assoc]
      _ = S₁⁻¹ * S₁ := by rw [Matrix.mul_nonsing_inv S₂ hdet₂, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul S₁ hdet₁
  have hQinv_mul : Qinv * Q = 1 := by
    calc
      (S₂⁻¹ * S₁) * (S₁⁻¹ * S₂) = S₂⁻¹ * (S₁ * S₁⁻¹) * S₂ := by simp [Matrix.mul_assoc]
      _ = S₂⁻¹ * S₂ := by rw [Matrix.mul_nonsing_inv S₁ hdet₁, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul S₂ hdet₂
  have hJ₁_conj : Q * J₂ * Qinv = J₁ := by
    calc
      (S₁⁻¹ * S₂) * J₂ * (S₂⁻¹ * S₁) = S₁⁻¹ * (S₂ * J₂ * S₂⁻¹) * S₁ := by simp [Matrix.mul_assoc]
      _ = S₁⁻¹ * (S₁ * J₁ * S₁⁻¹) * S₁ := by rw [← heq]
      _ = (S₁⁻¹ * S₁) * J₁ * (S₁⁻¹ * S₁) := by simp [Matrix.mul_assoc]
      _ = J₁ := by simp [Matrix.nonsing_inv_mul S₁ hdet₁]
  let eQ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' Q) (Matrix.toLin' Qinv)
      (LinearMap.ext fun v ↦ by simp [← Matrix.mulVecLin_mul, hQ_mul])
      (LinearMap.ext fun v ↦ by simp [← Matrix.mulVecLin_mul, hQinv_mul])
  have heQ_conj_J₂ : eQ.conj (Matrix.toLin' J₂) = Matrix.toLin' J₁ := by
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearEquiv.conj_apply_apply]
    simp only [eQ, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap, toLin'_apply',
      Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Q * J₂) S₂⁻¹ S₁, hJ₁_conj]
  have hnu (μ : K) (d : ℕ) :
      (∑ b : Fin k₁, if eigs₁ b = μ then min d (sizes₁ b) else 0) =
        (∑ b : Fin k₂, if eigs₂ b = μ then min d (sizes₂ b) else 0) := by
    rw [← finrank_ker_toLin'_jordanBlockMatrix_sub_pow sizes₁ eigs₁ hsum₁ μ d,
      ← finrank_ker_toLin'_jordanBlockMatrix_sub_pow sizes₂ eigs₂ hsum₂ μ d]
    have hshift_conj :
        eQ.conj ((Matrix.toLin' J₂ - algebraMap K (Module.End K (Fin n → K)) μ) ^ d) =
          (Matrix.toLin' J₁ - algebraMap K (Module.End K (Fin n → K)) μ) ^ d := by
      have halg := map_pow (eQ.conjAlgEquiv K)
        (Matrix.toLin' J₂ - algebraMap K (Module.End K (Fin n → K)) μ) d
      have hsub : eQ.conjAlgEquiv K
          (Matrix.toLin' J₂ - algebraMap K (Module.End K (Fin n → K)) μ) =
          Matrix.toLin' J₁ - algebraMap K (Module.End K (Fin n → K)) μ := by
        rw [map_sub, AlgEquiv.commutes]
        change eQ.conj (Matrix.toLin' J₂) - _ = _
        rw [heQ_conj_J₂]
      rw [hsub] at halg
      exact halg
    rw [← hshift_conj, LinearEquiv.ker_conj, LinearEquiv.finrank_map_eq]
  let f₁ : Fin k₁ → ℕ × K := fun b ↦ (sizes₁ b, eigs₁ b)
  let f₂ : Fin k₂ → ℕ × K := fun b ↦ (sizes₂ b, eigs₂ b)
  have hcard_fiber (p : ℕ × K) :
      Fintype.card {b : Fin k₁ // f₁ b = p} = Fintype.card {b : Fin k₂ // f₂ b = p} := by
    rcases p with ⟨m, μ⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [f₁, f₂, Prod.mk.injEq]
    rcases m with _ | m
    · simp [(hpos₁ _).ne', (hpos₂ _).ne']
    · rw [card_blocks_eq_succ_of_sum_min sizes₁ eigs₁ μ m,
        card_blocks_eq_succ_of_sum_min sizes₂ eigs₂ μ m,
        hnu μ m, hnu μ (m + 1), hnu μ (m + 2)]
  let π : Fin k₁ ≃ Fin k₂ :=
    Equiv.ofFiberEquiv fun p ↦ Fintype.equivOfCardEq (hcard_fiber p)
  have hmap : ∀ b : Fin k₁, f₂ (π b) = f₁ b :=
    Equiv.ofFiberEquiv_map fun p ↦ Fintype.equivOfCardEq (hcard_fiber p)
  refine ⟨π, funext fun b ↦ ?_, funext fun b ↦ ?_⟩
  · exact (congrArg Prod.fst (hmap b)).symm
  · exact (congrArg Prod.snd (hmap b)).symm

end Uniqueness

/-! ### Real Jordan canonical form under real complex spectrum -/

section RealSpectrum

/-- If every complex root `z : ℂ` of the complexified characteristic polynomial
`(A.map (algebraMap ℝ ℂ)).charpoly` has `z.im = 0`, then `A.charpoly` splits into linear factors in
`ℝ[X]`. -/
theorem splits_charpoly_real_of_forall_complex_charpoly_isRoot_im_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → z.im = 0) :
    A.charpoly.Splits := by
  have hmap_char : (A.map (algebraMap ℝ ℂ)).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hsplitC : (A.charpoly.map (algebraMap ℝ ℂ)).Splits :=
    IsAlgClosed.splits (A.charpoly.map (algebraMap ℝ ℂ))
  refine Polynomial.Splits.of_splits_map (algebraMap ℝ ℂ) hsplitC fun z hz ↦ ?_
  have hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z := by
    rw [hmap_char]
    exact Polynomial.isRoot_of_mem_roots hz
  have him : z.im = 0 := hreal z hroot
  refine ⟨z.re, Complex.ext rfl ?_⟩
  simpa using him.symm

/-- If every complex eigenvalue `z : ℂ` of `Matrix.toLin' (A.map (algebraMap ℝ ℂ))` has
`z.im = 0`, then `A.charpoly` splits into linear factors in `ℝ[X]`. -/
theorem splits_charpoly_real_of_forall_complex_eigenvalue_im_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ z : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z → z.im = 0) :
    A.charpoly.Splits := by
  refine splits_charpoly_real_of_forall_complex_charpoly_isRoot_im_eq_zero A fun z hz ↦ hreal z ?_
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.toLin'_apply',
    Matrix.charpoly_mulVecLin]
  exact hz

/-- **Real Jordan canonical form under real eigenvalues**: if every complex eigenvalue `z : ℂ` of
`Matrix.toLin' (A.map (algebraMap ℝ ℂ))` has zero imaginary part, then `A` is similar over `ℝ` via
a real nonsingular matrix `S` to a real Jordan matrix `jordanBlockMatrix sizes eigs hsum` with
positive block sizes. -/
theorem exists_jordanBlockMatrix_real_of_real_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ z : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z → z.im = 0) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧ A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ :=
  exists_jordanBlockMatrix_of_splits A
    (splits_charpoly_real_of_forall_complex_eigenvalue_im_eq_zero A hreal)

/-- **Real Jordan canonical form under real characteristic roots**: if every complex root `z : ℂ`
of `(A.map (algebraMap ℝ ℂ)).charpoly` has zero imaginary part, then `A` is similar over `ℝ` via a
real nonsingular matrix `S` to a real Jordan matrix `jordanBlockMatrix sizes eigs hsum` with
positive block sizes. -/
theorem exists_jordanBlockMatrix_real_of_forall_complex_charpoly_isRoot_im_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ z : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot z → z.im = 0) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧ A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ :=
  exists_jordanBlockMatrix_of_splits A
    (splits_charpoly_real_of_forall_complex_charpoly_isRoot_im_eq_zero A hreal)

end RealSpectrum

/-! ### Combined Complex Jordan Canonical Form Theorem & Sharpness Witnesses -/

section ComplexCanonicalAndWitnesses

/-- **The Complex Jordan Canonical Form Theorem**: every complex square matrix
`A : Matrix (Fin n) (Fin n) ℂ` is conjugate via a nonsingular matrix `S` to an upper-triangular
block-diagonal Jordan matrix `jordanBlockMatrix sizes eigs hsum` with positive block sizes, and any
two such decompositions of `A` have identical block sizes and eigenvalues up to a block
permutation. -/
theorem jordanBlockMatrix_canonical_form_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℂ)
      (S : Matrix (Fin n) (Fin n) ℂ),
      (∀ b, 0 < sizes b) ∧
      (jordanBlockMatrix sizes eigs hsum).IsUpperTriangular ∧
      IsUnit S ∧
      A = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ ∧
      ∀ (k' : ℕ) (sizes' : Fin k' → ℕ) (hsum' : ∑ b, sizes' b = n) (eigs' : Fin k' → ℂ)
        (S' : Matrix (Fin n) (Fin n) ℂ),
        (∀ b, 0 < sizes' b) → IsUnit S' →
        A = S' * jordanBlockMatrix sizes' eigs' hsum' * S'⁻¹ →
        ∃ π : Fin k ≃ Fin k', sizes = sizes' ∘ π ∧ eigs = eigs' ∘ π := by
  obtain ⟨k, sizes, hsum, eigs, S, hpos, hS, hA⟩ := exists_jordanBlockMatrix_complex A
  refine ⟨k, sizes, hsum, eigs, S, hpos, isUpperTriangular_jordanBlockMatrix sizes eigs hsum,
    hS, hA, fun k' sizes' hsum' eigs' S' hpos' hS' hA' ↦ ?_⟩
  exact jordanBlockMatrix_blocks_unique hpos hpos' hS hS' (hA.symm.trans hA')

/-- Concrete `2 × 2` rational witness: `elemJordanBlock 2 (0 : ℚ)` has split characteristic
polynomial `X ^ 2` yet is not similar over `ℚ` to any diagonal matrix. -/
theorem not_exists_diagonal_conj_elemJordanBlock_two_zero_rat :
    ¬ ∃ (S : Matrix (Fin 2) (Fin 2) ℚ) (d : Fin 2 → ℚ),
      IsUnit S ∧ elemJordanBlock 2 (0 : ℚ) = S * Matrix.diagonal d * S⁻¹ := by
  rintro ⟨S, d, hS, heq⟩
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  set J := elemJordanBlock 2 (0 : ℚ)
  have hJ01 : J 0 1 = 1 := elemJordanBlock_apply_superdiag (0 : ℚ) rfl
  have hJ_sq : J ^ 2 = 0 := by
    have htri : J.IsUpperTriangular := isUpperTriangular_elemJordanBlock 2 (0 : ℚ)
    have hdiag : ∀ i : Fin 2, J i i = 0 := fun i ↦ elemJordanBlock_apply_diag 2 (0 : ℚ) i
    simpa using Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero htri hdiag
  have hD_eq : S⁻¹ * J * S = Matrix.diagonal d := by
    calc
      S⁻¹ * J * S = S⁻¹ * (S * Matrix.diagonal d * S⁻¹) * S := by rw [heq]
      _ = (S⁻¹ * S) * Matrix.diagonal d * (S⁻¹ * S) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by simp [Matrix.nonsing_inv_mul S hdet]
  have hD_sq : Matrix.diagonal d ^ 2 = 0 := by
    calc
      Matrix.diagonal d ^ 2 = (S⁻¹ * J * S) * (S⁻¹ * J * S) := by rw [← hD_eq, sq]
      _ = S⁻¹ * (J * (S * S⁻¹) * J) * S := by simp [Matrix.mul_assoc]
      _ = S⁻¹ * (J ^ 2) * S := by rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one, sq]
      _ = 0 := by simp [hJ_sq]
  have hd0 : d = 0 := by
    funext i
    have hi := congrFun (congrFun hD_sq i) i
    rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply,
      sq_eq_zero_iff] at hi
    exact hi
  have hdiag0 : Matrix.diagonal d = 0 := by
    rw [hd0]
    exact Matrix.diagonal_zero
  rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul] at heq
  have h01 := congrFun (congrFun heq 0) 1
  rw [hJ01, Matrix.zero_apply] at h01
  exact one_ne_zero h01

/-- The `2 × 2` real quarter-turn rotation matrix `[[0, -1], [1, 0]]`, whose characteristic
polynomial `X ^ 2 + 1` is irreducible over `ℝ`. -/
def rotationNinetyMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Explicit unfolding of `Matrix.rotationNinetyMatrix`. -/
theorem rotationNinetyMatrix_def :
    rotationNinetyMatrix = Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
  rw [rotationNinetyMatrix]

/-- The complexified `90°` rotation matrix `rotationNinetyMatrix.map (algebraMap ℝ ℂ)` has the
non-real eigenvalue `Complex.I` (`Complex.I.im = 1 ≠ 0`). -/
theorem hasEigenvalue_complex_I_rotationNinetyMatrix :
    Module.End.HasEigenvalue (Matrix.toLin' (rotationNinetyMatrix.map (algebraMap ℝ ℂ)))
      Complex.I ∧ Complex.I.im ≠ 0 := by
  refine ⟨?_, by simp⟩
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hv_mem : v ∈ Module.End.eigenspace
      (Matrix.toLin' (rotationNinetyMatrix.map (algebraMap ℝ ℂ))) Complex.I := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    fin_cases i
    · simp [v, rotationNinetyMatrix, Matrix.mulVec, dotProduct]
    · simp [v, rotationNinetyMatrix, Matrix.mulVec, dotProduct]
  rw [hbot, Submodule.mem_bot] at hv_mem
  have hv0 : (1 : ℂ) = 0 := congrFun hv_mem 0
  exact one_ne_zero hv0

/-- `rotationNinetyMatrix` is not similar over `ℝ` to any real upper-triangular `2 × 2` matrix. -/
theorem not_exists_isUpperTriangular_conj_rotationNinetyMatrix :
    ¬ ∃ (S T : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit S ∧ T.IsUpperTriangular ∧ rotationNinetyMatrix = S * T * S⁻¹ := by
  rintro ⟨S, T, hS, hT, heq⟩
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hR_sq : rotationNinetyMatrix ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, rotationNinetyMatrix]
  have hT_eq : S⁻¹ * rotationNinetyMatrix * S = T := by
    calc
      S⁻¹ * rotationNinetyMatrix * S = S⁻¹ * (S * T * S⁻¹) * S := by rw [heq]
      _ = (S⁻¹ * S) * T * (S⁻¹ * S) := by simp [Matrix.mul_assoc]
      _ = T := by simp [Matrix.nonsing_inv_mul S hdet]
  have hT_sq : T ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    calc
      T ^ 2 = (S⁻¹ * rotationNinetyMatrix * S) * (S⁻¹ * rotationNinetyMatrix * S) := by
        rw [← hT_eq, sq]
      _ = S⁻¹ * (rotationNinetyMatrix * (S * S⁻¹) * rotationNinetyMatrix) * S := by
        simp [Matrix.mul_assoc]
      _ = S⁻¹ * (rotationNinetyMatrix ^ 2) * S := by
        rw [Matrix.mul_nonsing_inv S hdet, Matrix.mul_one, sq]
      _ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hR_sq]
        simp [Matrix.nonsing_inv_mul S hdet]
  have h00 := congrFun (congrFun hT_sq 0) 0
  rw [Matrix.pow_apply_diag_of_isUpperTriangular hT 2 0, Matrix.neg_apply, Matrix.one_apply_eq]
    at h00
  nlinarith [sq_nonneg (T 0 0)]

/-- Sharpness of the real-spectrum hypothesis in
`exists_jordanBlockMatrix_real_of_real_eigenvalues`: `rotationNinetyMatrix` is not similar over
`ℝ` to any real Jordan matrix. -/
theorem not_exists_jordanBlockMatrix_conj_rotationNinetyMatrix :
    ¬ ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = 2) (eigs : Fin k → ℝ)
      (S : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit S ∧ rotationNinetyMatrix = S * jordanBlockMatrix sizes eigs hsum * S⁻¹ := by
  rintro ⟨k, sizes, hsum, eigs, S, hS, heq⟩
  exact not_exists_isUpperTriangular_conj_rotationNinetyMatrix
    ⟨S, jordanBlockMatrix sizes eigs hsum, hS,
      isUpperTriangular_jordanBlockMatrix sizes eigs hsum, heq⟩

end ComplexCanonicalAndWitnesses

end Matrix
