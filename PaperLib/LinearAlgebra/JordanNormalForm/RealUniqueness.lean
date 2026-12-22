/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.LinearAlgebra.JordanNormalForm.Real
public import Mathlib.Analysis.Complex.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Uniqueness of the Real Jordan Normal Form and Complex Descent

This module establishes the uniqueness theory for real Jordan normal matrices and the descent of
similarity from `ℂ` to `ℝ`:

1. **Imaginary-part sign flip**: over any ring `R`, `Matrix.complexRealJordanBlock r α β` is
   similar to `Matrix.complexRealJordanBlock r α (-β)`.
2. **Complexification and characteristic polynomials**:
   - `Matrix.charpoly_complexRealJordanBlock`: over any commutative ring, the characteristic
     polynomial of `Matrix.complexRealJordanBlock r α β` is `((X - C α) ^ 2 + C (β ^ 2)) ^ r`.
   - `Matrix.charpoly_realJordanNormalMatrix`: characteristic polynomial factorization of
     `Matrix.realJordanNormalMatrix`.
   - `Matrix.isSimilar_complexRealJordanBlock_map_complex` and
     `Matrix.isSimilar_realJordanNormalMatrix_map_complex`: similarity over `ℂ` to explicit
     complex `Matrix.jordanNormalMatrix` forms.
3. **Complex-to-real similarity descent and real Jordan normal form uniqueness**:
   - `Matrix.isSimilar_of_isSimilar_map_ofReal`: two real matrices similar over `ℂ` are similar
     over `ℝ`, via the real determinant polynomial `det (X + t • Y)`.
   - `Matrix.isSimilar_realJordanNormalMatrix_iff_exists_equiv`: two real Jordan normal matrices
     with positive block sizes and strictly positive `β` are similar over `ℝ` if and only if
     there exist independent block-index bijections preserving real and complex-pair blocks.
4. **Separation examples**:
   - `Matrix.realJordanNormalMatrix_non_similar_witness_fin_two`: separating
     `Matrix.complexRealRotationBlock 0 1` from `Matrix.upperJordanBlock 2 0`.
   - `Matrix.realJordanNormalMatrix_non_similar_witness_fin_four`: two non-similar `4 × 4`
     real Jordan normal matrices with identical characteristic polynomial `(X ^ 2 + 1) ^ 2`.

## Main declarations

* `Matrix.isSimilar_complexRealJordanBlock_neg_imag`
* `Matrix.isSimilar_complexRealJordanBlock_map_complex`
* `Matrix.charpoly_complexRealJordanBlock`
* `Matrix.isSimilar_realJordanNormalMatrix_map_complex`
* `Matrix.charpoly_realJordanNormalMatrix`
* `Matrix.isSimilar_of_isSimilar_map_ofReal`
* `Matrix.isSimilar_realJordanNormalMatrix_iff_exists_equiv`

## References

* Fernando De Terán, Froilán M. Dopico, *Generic real Jordan canonical forms*, arXiv:2601.15033
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

namespace Matrix

/-! ### 1. Sign-flip similarity and characteristic polynomials -/

section SignFlipAndCharpoly

/-- Over any ring `R`, negating the imaginary-part parameter `β` in
`Matrix.complexRealJordanBlock r α β` yields a similar matrix over `R`. -/
theorem isSimilar_complexRealJordanBlock_neg_imag {R : Type*} [Ring R] (r : ℕ) (α β : R) :
    IsSimilar (complexRealJordanBlock r α β) (complexRealJordanBlock r α (-β)) := by
  let d : Fin (2 * r) → R := fun i ↦ if (i : ℕ) % 2 = 0 then 1 else -1
  let S : Matrix (Fin (2 * r)) (Fin (2 * r)) R := Matrix.diagonal d
  have hd_sq (i : Fin (2 * r)) : d i * d i = 1 := by
    dsimp only [d]
    split_ifs <;> simp
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_sq i]
    · simp [hij]
  refine ⟨⟨S, S, hSS, hSS⟩, ?_⟩
  ext i j
  change (S * complexRealJordanBlock r α β * S) i j = complexRealJordanBlock r α (-β) i j
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hmod_cases : ((i : ℕ) % 2 = 0 ∨ (i : ℕ) % 2 = 1) ∧
      ((j : ℕ) % 2 = 0 ∨ (j : ℕ) % 2 = 1) := ⟨Nat.mod_two_eq_zero_or_one _,
    Nat.mod_two_eq_zero_or_one _⟩
  by_cases hdiag : (j : ℕ) / 2 = (i : ℕ) / 2
  · rw [complexRealJordanBlock_apply_diag_block r α β hdiag,
      complexRealJordanBlock_apply_diag_block r α (-β) hdiag]
    rcases hmod_cases with ⟨hi | hi, hj | hj⟩ <;>
      simp [d, hi, hj, complexRealRotationBlock_apply]
  · by_cases hsup : (j : ℕ) / 2 = (i : ℕ) / 2 + 1 ∧ (j : ℕ) % 2 = (i : ℕ) % 2
    · rw [complexRealJordanBlock_apply_superdiag_block r α β hsup.1 hsup.2,
        complexRealJordanBlock_apply_superdiag_block r α (-β) hsup.1 hsup.2]
      rw [one_mul, show d j = d i by simp [d, hsup.2], hd_sq i]
    · rw [complexRealJordanBlock_apply_of_ne r α β hdiag hsup,
        complexRealJordanBlock_apply_of_ne r α (-β) hdiag hsup, zero_mul, mul_zero]

private lemma charpoly_complexRealRotationBlock {R : Type*} [CommRing R] (α β : R) :
    (complexRealRotationBlock α β).charpoly =
      (Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply,
    complexRealRotationBlock_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    map_neg, map_pow, sub_neg_eq_add]
  ring

private lemma charpoly_sigmaBlockDiag {p n : ℕ} {R : Type*} [CommRing R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (sigmaBlockDiag r hsum B).charpoly = ∏ i, (B i).charpoly := by
  let eσ := finSigmaFinEquiv.trans (finCongr hsum)
  rw [sigmaBlockDiag_def, Matrix.charpoly_reindex eσ]
  have htri : (Matrix.blockDiagonal' B).BlockTriangular Sigma.fst :=
    Matrix.blockTriangular_blockDiagonal' B
  rw [htri.charpoly_eq]
  have himg : (Finset.univ : Finset (Σ i : Fin p, Fin (r i))).image Sigma.fst =
      Finset.univ.filter (fun i : Fin p ↦ 0 < r i) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, a⟩, rfl⟩
      exact Fin.pos a
    · intro hr
      exact ⟨⟨i, ⟨0, hr⟩⟩, rfl⟩
  rw [himg]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin p ↦ 0 < r i)
    (fun i ↦ (B i).charpoly)]
  have h0 : ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ (0 < r i)), (B i).charpoly = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hr0 : r i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
    have : IsEmpty (Fin (r i)) := ⟨fun x ↦ by have := x.isLt; omega⟩
    rw [Matrix.charpoly]
    exact Matrix.det_isEmpty
  rw [h0, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e_i : Fin (r i) ≃ {a : Σ j : Fin p, Fin (r j) // a.1 = i} :=
    { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
      invFun := fun a ↦ Fin.cast (congrArg r a.property) a.val.2
      left_inv := fun a ↦ by simp
      right_inv := fun ⟨⟨j, b⟩, hj⟩ ↦ by
        dsimp at hj
        subst hj
        rfl }
  have hsub : ((Matrix.blockDiagonal' B).toSquareBlock Sigma.fst i).reindex e_i.symm e_i.symm =
      B i := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change Matrix.blockDiagonal' B ⟨i, a⟩ ⟨i, b⟩ = B i a b
    simp
  rw [← Matrix.charpoly_reindex e_i.symm, hsub]

/-- Over any commutative ring `R`, the characteristic polynomial of
`Matrix.complexRealJordanBlock r α β` is `((X - C α) ^ 2 + C (β ^ 2)) ^ r`. -/
theorem charpoly_complexRealJordanBlock {R : Type*} [CommRing R] (r : ℕ) (α β : R) :
    (complexRealJordanBlock r α β).charpoly =
      ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) ^ r := by
  cases r with
  | zero =>
    simp [Matrix.charpoly]
  | succ m =>
    let r' := m + 1
    let idx : Fin (2 * r') → Fin r' := fun i ↦ ⟨(i : ℕ) / 2, by omega⟩
    have htri : (complexRealJordanBlock r' α β).BlockTriangular idx := by
      intro i j hij
      have hlt : (j : ℕ) / 2 < (i : ℕ) / 2 := hij
      exact complexRealJordanBlock_apply_of_ne r' α β (by omega) (by intro h; omega)
    have himg : Finset.univ.image idx = Finset.univ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨2 * k.val, by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩
    rw [htri.charpoly_eq, himg]
    have hblk (k : Fin r') :
        ((complexRealJordanBlock r' α β).toSquareBlock idx k).charpoly =
          (Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2) := by
      have hfib : ∀ a : {a : Fin (2 * r') // idx a = k},
          2 * k.val ≤ a.val.val ∧ a.val.val < 2 * k.val + 2 := by
        intro a
        have ha : (a.val : ℕ) / 2 = k.val := congrArg Fin.val a.property
        omega
      let e : Fin 2 ≃ {a : Fin (2 * r') // idx a = k} :=
        { toFun := fun u ↦ ⟨⟨2 * k.val + u.val, by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩
          invFun := fun a ↦ ⟨a.val.val - 2 * k.val, by have := (hfib a).2; omega⟩
          left_inv := fun u ↦ by ext; dsimp; omega
          right_inv := fun a ↦ by ext; dsimp; have := (hfib a).1; omega }
      have hsub :
          ((complexRealJordanBlock r' α β).toSquareBlock idx k).reindex e.symm e.symm =
            complexRealRotationBlock α β := by
        ext u v
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        change complexRealJordanBlock r' α β ⟨2 * k.val + u.val, by omega⟩
          ⟨2 * k.val + v.val, by omega⟩ = complexRealRotationBlock α β u v
        have hd : (2 * k.val + v.val) / 2 = (2 * k.val + u.val) / 2 := by omega
        rw [complexRealJordanBlock_apply_diag_block r' α β hd]
        congr 1 <;> ext <;> dsimp <;> omega
      rw [← Matrix.charpoly_reindex e.symm, hsub, charpoly_complexRealRotationBlock]
    rw [Finset.prod_congr rfl fun k _ ↦ hblk k, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Over any commutative ring `R`, the characteristic polynomial of
`Matrix.realJordanNormalMatrix r lam s α β hsum` factors into the product of the real block
factors `(X - C (lam i)) ^ r i` and the complex-pair block factors
`((X - C (α j)) ^ 2 + C (β j ^ 2)) ^ s j`. -/
theorem charpoly_realJordanNormalMatrix {R : Type*} [CommRing R] {p_r p_c n : ℕ}
    (r : Fin p_r → ℕ) (lam : Fin p_r → R) (s : Fin p_c → ℕ) (α β : Fin p_c → R)
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) :
    (realJordanNormalMatrix r lam s α β hsum).charpoly =
      (∏ i : Fin p_r, (Polynomial.X - Polynomial.C (lam i)) ^ r i) *
        (∏ j : Fin p_c,
          ((Polynomial.X - Polynomial.C (α j)) ^ 2 + Polynomial.C (β j ^ 2)) ^ s j) := by
  rw [realJordanNormalMatrix_def]
  dsimp only
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, jordanNormalMatrix_def,
    charpoly_sigmaBlockDiag, charpoly_sigmaBlockDiag]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.charpoly_of_isUpperTriangular _ (upperJordanBlock_isUpperTriangular (r i) (lam i))]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · refine Finset.prod_congr rfl fun j _ ↦ charpoly_complexRealJordanBlock (s j) (α j) (β j)

end SignFlipAndCharpoly

/-! ### 2. Complexification of real Jordan blocks and real Jordan normal matrices -/

section Complexification

/-- Over `ℂ`, `(complexRealJordanBlock r α β).map (algebraMap ℝ ℂ)` is similar to the two-block
complex Jordan normal matrix `jordanNormalMatrix ![r, r] ![↑α + ↑β * I, ↑α - ↑β * I] _`. -/
theorem isSimilar_complexRealJordanBlock_map_complex (r : ℕ) (α β : ℝ) :
    IsSimilar ((complexRealJordanBlock r α β).map (algebraMap ℝ ℂ))
      (jordanNormalMatrix ![r, r]
        ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I]
        (by simp [two_mul])) := by
  let hsum : ∑ i : Fin 2, ![r, r] i = 2 * r := by simp [two_mul]
  let eσ : (Σ c : Fin 2, Fin (![r, r] c)) ≃ Fin (2 * r) :=
    finSigmaFinEquiv.trans (finCongr hsum)
  let A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    (complexRealJordanBlock r α β).map (algebraMap ℝ ℂ)
  let J : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    jordanNormalMatrix ![r, r]
      ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] hsum
  let Pval : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun i j ↦
      let p := eσ.symm j
      if (i : ℕ) / 2 = (p.2 : ℕ) then
        if (i : ℕ) % 2 = 0 then 1
        else if p.1 = 0 then -Complex.I else Complex.I
      else 0
  let Pinv : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.of fun i j ↦
      let p := eσ.symm i
      if (j : ℕ) / 2 = (p.2 : ℕ) then
        if (j : ℕ) % 2 = 0 then (1 / 2 : ℂ)
        else if p.1 = 0 then Complex.I / 2 else -Complex.I / 2
      else 0
  have hvi : Pval * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← eσ.sum_comp, Fintype.sum_sigma]
    by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
    · have hklt : (j : ℕ) / 2 < r := by omega
      let k0 : Fin r := ⟨(j : ℕ) / 2, hklt⟩
      have heq_sum :
          (∑ c : Fin 2, ∑ k : Fin (![r, r] c),
              Pval i (eσ ⟨c, k⟩) * Pinv (eσ ⟨c, k⟩) j) =
            ∑ c : Fin 2,
              (if (i : ℕ) % 2 = 0 then (1 : ℂ) else if c = 0 then -Complex.I else Complex.I) *
                (if (j : ℕ) % 2 = 0 then (1 / 2 : ℂ)
                 else if c = 0 then Complex.I / 2 else -Complex.I / 2) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        let kc : Fin (![r, r] c) := finCongr (by fin_cases c <;> rfl) k0
        rw [Finset.sum_eq_single kc]
        · have hsym_kc : eσ.symm (eσ ⟨c, kc⟩) = ⟨c, kc⟩ := eσ.symm_apply_apply _
          have hval : (kc : ℕ) = (j : ℕ) / 2 := by fin_cases c <;> simp [kc, k0]
          dsimp only [Pval, Pinv, Matrix.of_apply]
          rw [hsym_kc]
          simp [hval, hdiv]
        · intro k _ hkne
          have hne_val : (k : ℕ) ≠ (j : ℕ) / 2 := fun heq ↦ hkne (Fin.ext (by
            fin_cases c <;> simpa [kc, k0] using heq))
          have hne_i : (i : ℕ) / 2 ≠ (k : ℕ) := by rw [hdiv]; exact hne_val.symm
          have hsym_k : eσ.symm (eσ ⟨c, k⟩) = ⟨c, k⟩ := eσ.symm_apply_apply _
          dsimp only [Pval, Pinv, Matrix.of_apply]
          rw [hsym_k]
          simp [hne_i]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ kc))
      rw [heq_sum, Fin.sum_univ_two]
      have hmi := Nat.mod_two_eq_zero_or_one (i : ℕ)
      have hmj := Nat.mod_two_eq_zero_or_one (j : ℕ)
      rcases hmi with hi0 | hi1 <;> rcases hmj with hj0 | hj1
      · have hij : i = j := Fin.ext (by omega)
        simp only [hj0, ↓reduceIte, hij]
        ring
      · have hij : i ≠ j := fun h ↦ by subst h; omega
        simp only [hi0, hj1, one_ne_zero, ↓reduceIte, hij]
        ring
      · have hij : i ≠ j := fun h ↦ by subst h; omega
        simp only [hi1, hj0, one_ne_zero, ↓reduceIte, hij]
        ring
      · have hij : i = j := Fin.ext (by omega)
        simp only [hj1, one_ne_zero, ↓reduceIte, hij, Fin.isValue]
        linear_combination -(1 : ℂ) * Complex.I_sq
    · have hij : i ≠ j := fun h ↦ hdiv (by subst h; rfl)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hpk : ((eσ.symm (eσ ⟨c, k⟩)).2 : ℕ) = (k : ℕ) := by rw [eσ.symm_apply_apply]
      by_cases hi : (i : ℕ) / 2 = (k : ℕ)
      · have hj : (j : ℕ) / 2 ≠ (k : ℕ) := fun h ↦ hdiv (hi.trans h.symm)
        simp only [Pval, Pinv, Matrix.of_apply, hpk, hj, ↓reduceIte, mul_zero]
      · simp only [Pval, Pinv, Matrix.of_apply, hpk, hi, ↓reduceIte, zero_mul]
  have hiv : Pinv * Pval = 1 := by
    ext i j
    obtain ⟨p₁, rfl⟩ := eσ.surjective i
    obtain ⟨p₂, rfl⟩ := eσ.surjective j
    rcases p₁ with ⟨c₁, k₁⟩
    rcases p₂ with ⟨c₂, k₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hk₁_lt : (k₁ : ℕ) < r := by fin_cases c₁ <;> exact k₁.isLt
    have hk₂_lt : (k₂ : ℕ) < r := by fin_cases c₂ <;> exact k₂.isLt
    by_cases hkeq : (k₁ : ℕ) = (k₂ : ℕ)
    · let m0 : Fin (2 * r) := ⟨2 * (k₁ : ℕ), by omega⟩
      let m1 : Fin (2 * r) := ⟨2 * (k₁ : ℕ) + 1, by omega⟩
      have hm01 : m0 ≠ m1 := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [m0, m1] at this
        omega
      have hsum_m :
          (∑ x : Fin (2 * r), Pinv (eσ ⟨c₁, k₁⟩) x * Pval x (eσ ⟨c₂, k₂⟩)) =
            Pinv (eσ ⟨c₁, k₁⟩) m0 * Pval m0 (eσ ⟨c₂, k₂⟩) +
              Pinv (eσ ⟨c₁, k₁⟩) m1 * Pval m1 (eσ ⟨c₂, k₂⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 * r) ↦
          x = m0 ∨ x = m1)]
        have hother :
            ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * r) ↦ ¬ (x = m0 ∨ x = m1)),
              Pinv (eσ ⟨c₁, k₁⟩) x * Pval x (eσ ⟨c₂, k₂⟩) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hnot := (Finset.mem_filter.mp hx).2
          have hx_ne : (x : ℕ) / 2 ≠ (k₁ : ℕ) := fun hd ↦ by
            apply hnot
            rcases Nat.mod_two_eq_zero_or_one (x : ℕ) with hm | hm
            · exact Or.inl (Fin.ext (by dsimp [m0]; omega))
            · exact Or.inr (Fin.ext (by dsimp [m1]; omega))
          have hp1 : ((eσ.symm (eσ ⟨c₁, k₁⟩)).2 : ℕ) = (k₁ : ℕ) := by rw [eσ.symm_apply_apply]
          simp only [Pinv, Matrix.of_apply, hp1, hx_ne, ↓reduceIte, zero_mul]
        rw [hother, add_zero]
        have hflt : Finset.univ.filter (fun x : Fin (2 * r) ↦ x = m0 ∨ x = m1) = {m0, m1} := by
          ext x
          simp
        rw [hflt, Finset.sum_pair hm01]
      rw [hsum_m]
      have hm0_div : (m0 : ℕ) / 2 = (k₁ : ℕ) := by dsimp [m0]; omega
      have hm0_mod : (m0 : ℕ) % 2 = 0 := by dsimp [m0]; omega
      have hm1_div : (m1 : ℕ) / 2 = (k₁ : ℕ) := by dsimp [m1]; omega
      have hm1_mod : (m1 : ℕ) % 2 = 1 := by dsimp [m1]; omega
      have hsym1 : eσ.symm (eσ ⟨c₁, k₁⟩) = ⟨c₁, k₁⟩ := eσ.symm_apply_apply _
      have hsym2 : eσ.symm (eσ ⟨c₂, k₂⟩) = ⟨c₂, k₂⟩ := eσ.symm_apply_apply _
      have hc₁ : c₁ = 0 ∨ c₁ = 1 := by fin_cases c₁ <;> simp
      have hc₂ : c₂ = 0 ∨ c₂ = 1 := by fin_cases c₂ <;> simp
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · have hke : k₁ = k₂ := Fin.ext hkeq
        subst hke
        dsimp only [Pinv, Pval, Matrix.of_apply]
        rw [hsym1]
        simp only [hm0_div, hm0_mod, hm1_div, hm1_mod, ↓reduceIte, one_ne_zero]
        apply Complex.ext <;> simp
        norm_num
      · have hne : eσ ⟨0, k₁⟩ ≠ eσ ⟨1, k₂⟩ := fun h ↦ by
          have := congrArg Sigma.fst (eσ.injective h)
          simp at this
        dsimp only [Pinv, Pval, Matrix.of_apply]
        rw [hsym1, hsym2]
        simp only [hm0_div, hm0_mod, hm1_div, hm1_mod, hkeq, hne, ↓reduceIte, one_ne_zero]
        apply Complex.ext <;> simp
      · have hne : eσ ⟨1, k₁⟩ ≠ eσ ⟨0, k₂⟩ := fun h ↦ by
          have := congrArg Sigma.fst (eσ.injective h)
          simp at this
        dsimp only [Pinv, Pval, Matrix.of_apply]
        rw [hsym1, hsym2]
        simp only [hm0_div, hm0_mod, hm1_div, hm1_mod, hkeq, hne, ↓reduceIte, one_ne_zero]
        apply Complex.ext <;> simp
        norm_num
      · have hke : k₁ = k₂ := Fin.ext hkeq
        subst hke
        dsimp only [Pinv, Pval, Matrix.of_apply]
        rw [hsym1]
        simp only [hm0_div, hm0_mod, hm1_div, hm1_mod, ↓reduceIte, one_ne_zero]
        apply Complex.ext <;> simp
        norm_num
    · have hne : eσ ⟨c₁, k₁⟩ ≠ eσ ⟨c₂, k₂⟩ := fun h ↦ by
        have hsig := eσ.injective h
        have hc : c₁ = c₂ := congrArg Sigma.fst hsig
        subst hc
        exact hkeq (congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hsig).2))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hp1 : ((eσ.symm (eσ ⟨c₁, k₁⟩)).2 : ℕ) = (k₁ : ℕ) := by rw [eσ.symm_apply_apply]
      have hp2 : ((eσ.symm (eσ ⟨c₂, k₂⟩)).2 : ℕ) = (k₂ : ℕ) := by rw [eσ.symm_apply_apply]
      by_cases hx1 : (x : ℕ) / 2 = (k₁ : ℕ)
      · have hx2 : (x : ℕ) / 2 ≠ (k₂ : ℕ) := fun h ↦ hkeq (hx1.symm.trans h)
        simp only [Pinv, Pval, Matrix.of_apply, hp2, hx2, ↓reduceIte, mul_zero]
      · simp only [Pinv, Pval, Matrix.of_apply, hp1, hx1, ↓reduceIte, zero_mul]
  have hmul : A * Pval = Pval * J := by
    ext i j
    obtain ⟨⟨c, k⟩, rfl⟩ := eσ.surjective j
    have hklt : (k : ℕ) < r := by fin_cases c <;> exact k.isLt
    let l0 : Fin (2 * r) := ⟨2 * (k : ℕ), by omega⟩
    let l1 : Fin (2 * r) := ⟨2 * (k : ℕ) + 1, by omega⟩
    have hl01 : l0 ≠ l1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp [l0, l1] at this; omega
    have hL : (A * Pval) i (eσ ⟨c, k⟩) =
        A i l0 * Pval l0 (eσ ⟨c, k⟩) + A i l1 * Pval l1 (eσ ⟨c, k⟩) := by
      rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun l : Fin (2 * r) ↦ l = l0 ∨ l = l1)]
      have hother :
          ∑ l ∈ Finset.univ.filter (fun l : Fin (2 * r) ↦ ¬ (l = l0 ∨ l = l1)),
            A i l * Pval l (eσ ⟨c, k⟩) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hnot := (Finset.mem_filter.mp hl).2
        have hl_ne : (l : ℕ) / 2 ≠ (k : ℕ) := fun hd ↦ by
          apply hnot
          rcases Nat.mod_two_eq_zero_or_one (l : ℕ) with hm | hm
          · exact Or.inl (Fin.ext (by dsimp [l0]; omega))
          · exact Or.inr (Fin.ext (by dsimp [l1]; omega))
        have hpk : ((eσ.symm (eσ ⟨c, k⟩)).2 : ℕ) = (k : ℕ) := by rw [eσ.symm_apply_apply]
        simp only [Pval, Matrix.of_apply, hpk, hl_ne, ↓reduceIte, mul_zero]
      rw [hother, add_zero]
      have hflt : Finset.univ.filter (fun l : Fin (2 * r) ↦ l = l0 ∨ l = l1) = {l0, l1} := by
        ext l; simp
      rw [hflt, Finset.sum_pair hl01]
    have hl0_div : (l0 : ℕ) / 2 = (k : ℕ) := by dsimp [l0]; omega
    have hl0_mod : (l0 : ℕ) % 2 = 0 := by dsimp [l0]; omega
    have hl1_div : (l1 : ℕ) / 2 = (k : ℕ) := by dsimp [l1]; omega
    have hl1_mod : (l1 : ℕ) % 2 = 1 := by dsimp [l1]; omega
    have hsym : eσ.symm (eσ ⟨c, k⟩) = ⟨c, k⟩ := eσ.symm_apply_apply _
    have hP0 : Pval l0 (eσ ⟨c, k⟩) = 1 := by
      dsimp only [Pval, Matrix.of_apply]
      rw [hsym]
      simp [hl0_div, hl0_mod]
    have hP1 : Pval l1 (eσ ⟨c, k⟩) = if c = 0 then -Complex.I else Complex.I := by
      dsimp only [Pval, Matrix.of_apply]
      rw [hsym]
      simp [hl1_div, hl1_mod]
    have hR : (Pval * J) i (eσ ⟨c, k⟩) =
        ∑ k' : Fin (![r, r] c), Pval i (eσ ⟨c, k'⟩) *
          upperJordanBlock (![r, r] c)
            (![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] c) k' k := by
      rw [Matrix.mul_apply, ← eσ.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun k' _ ↦ ?_
        congr 1
        change jordanNormalMatrix ![r, r]
            ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] hsum
            (Fin.cast hsum (finSigmaFinEquiv ⟨c, k'⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨c, k⟩)) = _
        rw [jordanNormalMatrix_apply_same]
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hJ0 : J (eσ ⟨c', k'⟩) (eσ ⟨c, k⟩) = 0 := by
          change jordanNormalMatrix ![r, r]
              ![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] hsum
              (Fin.cast hsum (finSigmaFinEquiv ⟨c', k'⟩))
              (Fin.cast hsum (finSigmaFinEquiv ⟨c, k⟩)) = 0
          exact jordanNormalMatrix_apply_ne _ _ hsum hc' k' k
        rw [hJ0, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ c))
    rw [hL, hR, hP0, hP1, mul_one]
    have hki : (i : ℕ) / 2 < r := by omega
    let m : Fin r := ⟨(i : ℕ) / 2, hki⟩
    let mc : Fin (![r, r] c) := finCongr (by fin_cases c <;> rfl) m
    have hR_m :
        (∑ k' : Fin (![r, r] c), Pval i (eσ ⟨c, k'⟩) *
            upperJordanBlock (![r, r] c)
              (![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] c) k' k) =
          Pval i (eσ ⟨c, mc⟩) *
            upperJordanBlock (![r, r] c)
              (![(α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I] c) mc k := by
      rw [Finset.sum_eq_single mc]
      · intro k' _ hkne
        have hpk' : ((eσ.symm (eσ ⟨c, k'⟩)).2 : ℕ) = (k' : ℕ) := by rw [eσ.symm_apply_apply]
        have hne_div : (i : ℕ) / 2 ≠ (k' : ℕ) := fun hd ↦ hkne (Fin.ext (by
          fin_cases c <;> simpa [mc, m] using hd.symm))
        simp only [Pval, Matrix.of_apply, hpk', hne_div, ↓reduceIte, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ mc))
    rw [hR_m]
    have hsym_mc : eσ.symm (eσ ⟨c, mc⟩) = ⟨c, mc⟩ := eσ.symm_apply_apply _
    have hpmc_val : (mc : ℕ) = (i : ℕ) / 2 := by fin_cases c <;> simp [mc, m]
    have hPval_mc : Pval i (eσ ⟨c, mc⟩) =
        if (i : ℕ) % 2 = 0 then 1 else if c = 0 then -Complex.I else Complex.I := by
      dsimp only [Pval, Matrix.of_apply]
      rw [hsym_mc]
      simp [hpmc_val]
    rw [hPval_mc]
    by_cases hdiv : (i : ℕ) / 2 = (k : ℕ)
    · have hmc_eq : mc = k := Fin.ext (hpmc_val.trans hdiv)
      have hl0_diag : (l0 : ℕ) / 2 = (i : ℕ) / 2 := by rw [hl0_div, hdiv]
      have hl1_diag : (l1 : ℕ) / 2 = (i : ℕ) / 2 := by rw [hl1_div, hdiv]
      have hA0 : A i l0 = if (i : ℕ) % 2 = 0 then (α : ℂ) else (β : ℂ) := by
        simp only [A, Matrix.map_apply, complexRealJordanBlock_apply_diag_block r α β hl0_diag]
        have hmod : (⟨(l0 : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hl0_mod
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi0 | hi1
        · have hi0' : (⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hi0
          rw [hi0']
          simp [hi0, complexRealRotationBlock_apply]
        · have hi1' : (⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hi1
          rw [hi1']
          simp [hi1, complexRealRotationBlock_apply]
      have hA1 : A i l1 = if (i : ℕ) % 2 = 0 then -(β : ℂ) else (α : ℂ) := by
        simp only [A, Matrix.map_apply, complexRealJordanBlock_apply_diag_block r α β hl1_diag]
        have hmod : (⟨(l1 : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hl1_mod
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi0 | hi1
        · have hi0' : (⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hi0
          rw [hi0']
          simp [hi0, complexRealRotationBlock_apply]
        · have hi1' : (⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hi1
          rw [hi1']
          simp [hi1, complexRealRotationBlock_apply]
      rw [hA0, hA1, hmc_eq, upperJordanBlock_apply_diag]
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi0 | hi1
      · rcases hc with rfl | rfl <;> simp [hi0, sub_eq_add_neg]
      · have hi0' : (i : ℕ) % 2 ≠ 0 := by omega
        rcases hc with rfl | rfl <;> (simp [hi0']; ring_nf; rw [Complex.I_sq]; ring)
    · by_cases hsup : (k : ℕ) = (i : ℕ) / 2 + 1
      · have hne_mc : mc ≠ k := fun h ↦ hdiv (by rw [← hpmc_val, h])
        have hsup_val : (k : ℕ) = (mc : ℕ) + 1 := by omega
        have hl0_div' : (l0 : ℕ) / 2 = (i : ℕ) / 2 + 1 := by rw [hl0_div, hsup]
        have hl1_div' : (l1 : ℕ) / 2 = (i : ℕ) / 2 + 1 := by rw [hl1_div, hsup]
        rw [upperJordanBlock_apply_superdiag _ _ hsup_val, mul_one]
        rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi0 | hi1
        · have hA0 : A i l0 = 1 := by
            simp only [A, Matrix.map_apply, complexRealJordanBlock_apply_superdiag_block r α β
              hl0_div' (by rw [hl0_mod, hi0]), map_one]
          have hA1 : A i l1 = 0 := by
            have h0 : complexRealJordanBlock r α β i l1 = 0 :=
              complexRealJordanBlock_apply_of_ne r α β (i := i) (j := l1)
                (by omega) (by intro h; omega)
            dsimp only [A]
            rw [Matrix.map_apply, h0, map_zero]
          rw [hA0, hA1, hi0]
          simp
        · have hA0 : A i l0 = 0 := by
            have h0 : complexRealJordanBlock r α β i l0 = 0 :=
              complexRealJordanBlock_apply_of_ne r α β (i := i) (j := l0)
                (by omega) (by intro h; omega)
            dsimp only [A]
            rw [Matrix.map_apply, h0, map_zero]
          have hA1 : A i l1 = 1 := by
            simp only [A, Matrix.map_apply, complexRealJordanBlock_apply_superdiag_block r α β
              hl1_div' (by rw [hl1_mod, hi1]), map_one]
          rw [hA0, hA1, hi1]
          simp
      · have hne_mc : mc ≠ k := fun h ↦ hdiv (by rw [← hpmc_val, h])
        have hne_sup : (k : ℕ) ≠ (mc : ℕ) + 1 := by omega
        have hA0 : A i l0 = 0 := by
          have h0 : complexRealJordanBlock r α β i l0 = 0 :=
            complexRealJordanBlock_apply_of_ne r α β (i := i) (j := l0)
              (by omega) (by intro h; omega)
          dsimp only [A]
          rw [Matrix.map_apply, h0, map_zero]
        have hA1 : A i l1 = 0 := by
          have h0 : complexRealJordanBlock r α β i l1 = 0 :=
            complexRealJordanBlock_apply_of_ne r α β (i := i) (j := l1)
              (by omega) (by intro h; omega)
          dsimp only [A]
          rw [Matrix.map_apply, h0, map_zero]
        rw [hA0, hA1, upperJordanBlock_apply_of_ne _ _ hne_mc hne_sup]
        simp
  refine ⟨⟨Pinv, Pval, hiv, hvi⟩, ?_⟩
  change Pinv * A * Pval = J
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, hiv, Matrix.one_mul]

/-- Over `ℂ`, `(realJordanNormalMatrix r lam s α β hsum).map (algebraMap ℝ ℂ)` is similar to the
complex `Matrix.jordanNormalMatrix` having blocks `(r i, ↑(lam i))` for `i : Fin p_r` and two
conjugate blocks `(s j, ↑(α j) ± ↑(β j) * I)` for each `j : Fin p_c`. -/
theorem isSimilar_realJordanNormalMatrix_map_complex {p_r p_c n : ℕ}
    (r : Fin p_r → ℕ) (lam : Fin p_r → ℝ) (s : Fin p_c → ℕ) (α β : Fin p_c → ℝ)
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n) :
    let eC : Fin p_r ⊕ (Fin p_c ⊕ Fin p_c) ≃ Fin (p_r + (p_c + p_c)) :=
      (Equiv.sumCongr (Equiv.refl (Fin p_r)) finSumFinEquiv).trans finSumFinEquiv
    let rC : Fin (p_r + (p_c + p_c)) → ℕ := Sum.elim r (Sum.elim s s) ∘ eC.symm
    let μC : Fin (p_r + (p_c + p_c)) → ℂ :=
      Sum.elim (fun i ↦ (lam i : ℂ))
        (Sum.elim (fun j ↦ (α j : ℂ) + (β j : ℂ) * Complex.I)
          (fun j ↦ (α j : ℂ) - (β j : ℂ) * Complex.I)) ∘ eC.symm
    IsSimilar ((realJordanNormalMatrix r lam s α β hsum).map (algebraMap ℝ ℂ))
      (jordanNormalMatrix rC μC (by
        change ∑ k, (Sum.elim r (Sum.elim s s)) (eC.symm k) = n
        rw [Equiv.sum_comp eC.symm (Sum.elim r (Sum.elim s s))]
        simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, two_mul,
          Finset.sum_add_distrib] using hsum)) := by
  intro eC rC μC
  let hsumC : ∑ k, rC k = n := by
    change ∑ k, (Sum.elim r (Sum.elim s s)) (eC.symm k) = n
    rw [Equiv.sum_comp eC.symm (Sum.elim r (Sum.elim s s))]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, two_mul,
      Finset.sum_add_distrib] using hsum
  let nr : ℕ := ∑ i, r i
  let nc : ℕ := ∑ j, 2 * s j
  let JrC : Matrix (Fin nr) (Fin nr) ℂ := jordanNormalMatrix r (fun i ↦ (lam i : ℂ)) rfl
  let Jc0 : Matrix (Fin nc) (Fin nc) ℂ :=
    sigmaBlockDiag (fun j ↦ 2 * s j) rfl
      (fun j ↦ (complexRealJordanBlock (s j) (α j) (β j)).map (algebraMap ℝ ℂ))
  let htwo_mul (k : ℕ) : ∑ c : Fin 2, ![k, k] c = 2 * k := by simp [two_mul]
  let Jc1 : Matrix (Fin nc) (Fin nc) ℂ :=
    sigmaBlockDiag (fun j ↦ 2 * s j) rfl
      (fun j ↦ jordanNormalMatrix ![s j, s j]
        ![(α j : ℂ) + (β j : ℂ) * Complex.I, (α j : ℂ) - (β j : ℂ) * Complex.I]
        (htwo_mul (s j)))
  let σ : Fin nr ⊕ Fin nc ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
  have hmap_eq :
      (realJordanNormalMatrix r lam s α β hsum).map (algebraMap ℝ ℂ) =
        (Matrix.fromBlocks JrC 0 0 Jc0).reindex σ σ := by
    ext x y
    obtain ⟨u, rfl⟩ := σ.surjective x
    obtain ⟨v, rfl⟩ := σ.surjective y
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rcases u with a | a <;> rcases v with b | b
    · have ha : σ (Sum.inl a) = finCongr hsum (finSumFinEquiv (Sum.inl a)) := rfl
      have hb : σ (Sum.inl b) = finCongr hsum (finSumFinEquiv (Sum.inl b)) := rfl
      rw [ha, hb, realJordanNormalMatrix_apply_real, Matrix.fromBlocks_apply₁₁]
      obtain ⟨⟨i₁, k₁⟩, rfl⟩ := (finSigmaFinEquiv : (Σ i, Fin (r i)) ≃ Fin nr).surjective a
      obtain ⟨⟨i₂, k₂⟩, rfl⟩ := (finSigmaFinEquiv : (Σ i, Fin (r i)) ≃ Fin nr).surjective b
      by_cases hi : i₁ = i₂
      · subst hi
        change (algebraMap ℝ ℂ) (jordanNormalMatrix r lam rfl
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₂⟩))) =
          JrC (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₁⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₂⟩))
        rw [jordanNormalMatrix_apply_same]
        dsimp only [JrC]
        rw [jordanNormalMatrix_apply_same]
        simp only [upperJordanBlock_apply]
        split_ifs <;> simp
      · change (algebraMap ℝ ℂ) (jordanNormalMatrix r lam rfl
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨i₂, k₂⟩))) =
          JrC (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, k₁⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨i₂, k₂⟩))
        rw [jordanNormalMatrix_apply_ne _ _ rfl hi]
        dsimp only [JrC]
        rw [jordanNormalMatrix_apply_ne _ _ rfl hi, map_zero]
    · have ha : σ (Sum.inl a) = finCongr hsum (finSumFinEquiv (Sum.inl a)) := rfl
      have hb : σ (Sum.inr b) = finCongr hsum (finSumFinEquiv (Sum.inr b)) := rfl
      rw [ha, hb, realJordanNormalMatrix_apply_real_complex, map_zero,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · have ha : σ (Sum.inr a) = finCongr hsum (finSumFinEquiv (Sum.inr a)) := rfl
      have hb : σ (Sum.inl b) = finCongr hsum (finSumFinEquiv (Sum.inl b)) := rfl
      rw [ha, hb, realJordanNormalMatrix_apply_complex_real, map_zero,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have ha : σ (Sum.inr a) = finCongr hsum (finSumFinEquiv (Sum.inr a)) := rfl
      have hb : σ (Sum.inr b) = finCongr hsum (finSumFinEquiv (Sum.inr b)) := rfl
      rw [ha, hb, realJordanNormalMatrix_apply_complex, Matrix.fromBlocks_apply₂₂]
      obtain ⟨⟨j₁, k₁⟩, rfl⟩ :=
        (finSigmaFinEquiv : (Σ j, Fin (2 * s j)) ≃ Fin nc).surjective a
      obtain ⟨⟨j₂, k₂⟩, rfl⟩ :=
        (finSigmaFinEquiv : (Σ j, Fin (2 * s j)) ≃ Fin nc).surjective b
      by_cases hj : j₁ = j₂
      · subst hj
        change (algebraMap ℝ ℂ) (sigmaBlockDiag (fun j ↦ 2 * s j) rfl
          (fun j ↦ complexRealJordanBlock (s j) (α j) (β j))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₂⟩))) =
          Jc0 (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₁⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₂⟩))
        rw [sigmaBlockDiag_apply_same]
        dsimp only [Jc0]
        rw [sigmaBlockDiag_apply_same]
        rfl
      · change (algebraMap ℝ ℂ) (sigmaBlockDiag (fun j ↦ 2 * s j) rfl
          (fun j ↦ complexRealJordanBlock (s j) (α j) (β j))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₁⟩))
          (Fin.cast rfl (finSigmaFinEquiv ⟨j₂, k₂⟩))) =
          Jc0 (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, k₁⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨j₂, k₂⟩))
        rw [sigmaBlockDiag_apply_ne _ _ _ hj]
        dsimp only [Jc0]
        rw [sigmaBlockDiag_apply_ne _ _ _ hj, map_zero]
  have hJc_sim : IsSimilar Jc0 Jc1 :=
    isSimilar_sigmaBlockDiag (fun j ↦ 2 * s j) rfl
      (fun j ↦ isSimilar_complexRealJordanBlock_map_complex (s j) (α j) (β j))
  obtain ⟨Pc, hPc⟩ := hJc_sim
  have hmid_sim :
      IsSimilar ((Matrix.fromBlocks JrC 0 0 Jc0).reindex σ σ)
        ((Matrix.fromBlocks JrC 0 0 Jc1).reindex σ σ) := by
    let Qval : Matrix (Fin n) (Fin n) ℂ := (Matrix.fromBlocks 1 0 0 Pc.val).reindex σ σ
    let Qinv : Matrix (Fin n) (Fin n) ℂ := (Matrix.fromBlocks 1 0 0 Pc.inv).reindex σ σ
    have hvi : Qval * Qinv = 1 := by
      change (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.val) *
        (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.inv) = 1
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    have hiv : Qinv * Qval = 1 := by
      change (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.inv) *
        (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.val) = 1
      rw [← map_mul, Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    refine ⟨⟨Qval, Qinv, hvi, hiv⟩, ?_⟩
    change (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.val) *
      (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks JrC 0 0 Jc0) *
      (Matrix.reindexRingEquiv ℂ σ) (Matrix.fromBlocks 1 0 0 Pc.inv) = _
    rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one]
    have hPc' : Pc.val * Jc0 * Pc.inv = Jc1 := hPc
    change (Matrix.fromBlocks JrC 0 0 (Pc.val * Jc0 * Pc.inv)).reindex σ σ = _
    rw [hPc']
  let A_mid := (Matrix.fromBlocks JrC 0 0 Jc1).reindex σ σ
  let B_tgt := jordanNormalMatrix rC μC hsumC
  let L_idx := (Σ i : Fin p_r, Fin (r i)) ⊕ (Σ j : Fin p_c, Σ c : Fin 2, Fin (![s j, s j] c))
  let R_idx := Σ k : Fin (p_r + (p_c + p_c)), Fin (rC k)
  let eL' : L_idx ≃ Fin n :=
    let e2 (j : Fin p_c) : (Σ c : Fin 2, Fin (![s j, s j] c)) ≃ Fin (2 * s j) :=
      finSigmaFinEquiv.trans (finCongr (htwo_mul (s j)))
    let e_c : (Σ j : Fin p_c, Σ c : Fin 2, Fin (![s j, s j] c)) ≃ Fin nc :=
      (Equiv.sigmaCongrRight e2).trans finSigmaFinEquiv
    (Equiv.sumCongr finSigmaFinEquiv e_c).trans σ
  have heL_inl (i : Fin p_r) (a : Fin (r i)) :
      eL' (Sum.inl ⟨i, a⟩) = σ (Sum.inl (finSigmaFinEquiv ⟨i, a⟩)) := rfl
  have heL_inr (j : Fin p_c) (c : Fin 2) (a : Fin (![s j, s j] c)) :
      eL' (Sum.inr ⟨j, ⟨c, a⟩⟩) =
        σ (Sum.inr (finSigmaFinEquiv ⟨j, finCongr (htwo_mul (s j)) (finSigmaFinEquiv ⟨c, a⟩)⟩)) :=
    rfl
  let eR : R_idx ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsumC)
  let inv0 : (u : Fin p_r ⊕ (Fin p_c ⊕ Fin p_c)) → Fin (Sum.elim r (Sum.elim s s) u) → L_idx
    | Sum.inl i, a => Sum.inl ⟨i, a⟩
    | Sum.inr (Sum.inl j), a => Sum.inr ⟨j, ⟨0, a⟩⟩
    | Sum.inr (Sum.inr j), a => Sum.inr ⟨j, ⟨1, a⟩⟩
  have hinv0_eq : ∀ {u₁ u₂ : Fin p_r ⊕ (Fin p_c ⊕ Fin p_c)} (_ : u₁ = u₂)
      (a : Fin (Sum.elim r (Sum.elim s s) u₁)) (b : Fin (Sum.elim r (Sum.elim s s) u₂)),
      (a : ℕ) = (b : ℕ) → inv0 u₁ a = inv0 u₂ b := by
    rintro u₁ u₂ rfl a b hab
    rw [Fin.ext hab]
  let eLR : L_idx ≃ R_idx :=
    { toFun := fun x ↦ match x with
        | Sum.inl ⟨i, a⟩ =>
          ⟨eC (Sum.inl i), finCongr (by simp [rC]) a⟩
        | Sum.inr ⟨j, ⟨c, a⟩⟩ =>
          match c with
          | 0 => ⟨eC (Sum.inr (Sum.inl j)), finCongr (by simp [rC]) a⟩
          | 1 => ⟨eC (Sum.inr (Sum.inr j)), finCongr (by simp [rC]) a⟩
      invFun := fun ⟨k, a⟩ ↦ inv0 (eC.symm k) a
      left_inv := fun x ↦ by
        rcases x with ⟨i, a⟩ | ⟨j, ⟨c, a⟩⟩
        · exact hinv0_eq (eC.symm_apply_apply (Sum.inl i)) _ a (finCongr_apply_coe _ _)
        · have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
          rcases hc with rfl | rfl
          · exact hinv0_eq (eC.symm_apply_apply (Sum.inr (Sum.inl j))) _ a (finCongr_apply_coe _ _)
          · exact hinv0_eq (eC.symm_apply_apply (Sum.inr (Sum.inr j))) _ a (finCongr_apply_coe _ _)
      right_inv := fun ⟨k, a⟩ ↦ by
        obtain ⟨u, rfl⟩ := eC.surjective k
        have hu : eC.symm (eC u) = u := eC.symm_apply_apply u
        rcases u with i | (j | j)
        · have h1 : inv0 (eC.symm (eC (Sum.inl i))) a = Sum.inl ⟨i, finCongr (by simp [rC]) a⟩ :=
            hinv0_eq hu a _ rfl
          dsimp only
          rw [h1]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        · have h1 : inv0 (eC.symm (eC (Sum.inr (Sum.inl j)))) a =
              Sum.inr ⟨j, ⟨0, finCongr (by simp [rC]) a⟩⟩ :=
            hinv0_eq hu a _ rfl
          dsimp only
          rw [h1]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        · have h1 : inv0 (eC.symm (eC (Sum.inr (Sum.inr j)))) a =
              Sum.inr ⟨j, ⟨1, finCongr (by simp [rC]) a⟩⟩ :=
            hinv0_eq hu a _ rfl
          dsimp only
          rw [h1]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl)) }
  let π : Fin n ≃ Fin n := eL'.symm.trans (eLR.trans eR)
  have hre : A_mid.reindex π π = B_tgt := by
    ext x y
    obtain ⟨u, rfl⟩ := eR.surjective x
    obtain ⟨v, rfl⟩ := eR.surjective y
    obtain ⟨lu, rfl⟩ := eLR.surjective u
    obtain ⟨lv, rfl⟩ := eLR.surjective v
    have hπu : π.symm (eR (eLR lu)) = eL' lu := by simp [π]
    have hπv : π.symm (eR (eLR lv)) = eL' lv := by simp [π]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπu, hπv]
    rcases lu with ⟨i₁, a₁⟩ | ⟨j₁, ⟨c₁, a₁⟩⟩ <;> rcases lv with ⟨i₂, a₂⟩ | ⟨j₂, ⟨c₂, a₂⟩⟩
    · have hL_val : A_mid (eL' (Sum.inl ⟨i₁, a₁⟩)) (eL' (Sum.inl ⟨i₂, a₂⟩)) =
          JrC (Fin.cast rfl (finSigmaFinEquiv ⟨i₁, a₁⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨i₂, a₂⟩)) := by
        rw [heL_inl, heL_inl]
        dsimp only [A_mid]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply, σ.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁]
        rfl
      have hR_val : B_tgt (eR (eLR (Sum.inl ⟨i₁, a₁⟩))) (eR (eLR (Sum.inl ⟨i₂, a₂⟩))) =
          jordanNormalMatrix rC μC hsumC
            (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inl i₁), finCongr (by simp [rC]) a₁⟩))
            (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inl i₂), finCongr (by simp [rC]) a₂⟩)) :=
        rfl
      rw [hL_val, hR_val]
      by_cases hi : i₁ = i₂
      · subst hi
        dsimp only [JrC]
        rw [jordanNormalMatrix_apply_same, jordanNormalMatrix_apply_same]
        simp [μC, upperJordanBlock_apply]
      · have hei : eC (Sum.inl i₁) ≠ eC (Sum.inl i₂) := fun h ↦
          hi (Sum.inl.inj (eC.injective h))
        dsimp only [JrC]
        rw [jordanNormalMatrix_apply_ne _ _ rfl hi, jordanNormalMatrix_apply_ne _ _ hsumC hei]
    · have hL_val : A_mid (eL' (Sum.inl ⟨i₁, a₁⟩)) (eL' (Sum.inr ⟨j₂, ⟨c₂, a₂⟩⟩)) = 0 := by
        rw [heL_inl, heL_inr]
        dsimp only [A_mid]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply, σ.symm_apply_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : (eLR (Sum.inl ⟨i₁, a₁⟩)).1 ≠ (eLR (Sum.inr ⟨j₂, ⟨c₂, a₂⟩⟩)).1 := by
        fin_cases c₂ <;> intro h <;> have h' := eC.injective h <;> cases h'
      have hR_val : B_tgt (eR (eLR (Sum.inl ⟨i₁, a₁⟩)))
          (eR (eLR (Sum.inr ⟨j₂, ⟨c₂, a₂⟩⟩))) = 0 := by
        change jordanNormalMatrix rC μC hsumC (Fin.cast hsumC (finSigmaFinEquiv _))
          (Fin.cast hsumC (finSigmaFinEquiv _)) = 0
        exact jordanNormalMatrix_apply_ne _ _ hsumC hne _ _
      rw [hL_val, hR_val]
    · have hL_val : A_mid (eL' (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)) (eL' (Sum.inl ⟨i₂, a₂⟩)) = 0 := by
        rw [heL_inr, heL_inl]
        dsimp only [A_mid]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply, σ.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : (eLR (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)).1 ≠ (eLR (Sum.inl ⟨i₂, a₂⟩)).1 := by
        fin_cases c₁ <;> intro h <;> have h' := eC.injective h <;> cases h'
      have hR_val : B_tgt (eR (eLR (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)))
          (eR (eLR (Sum.inl ⟨i₂, a₂⟩))) = 0 := by
        change jordanNormalMatrix rC μC hsumC (Fin.cast hsumC (finSigmaFinEquiv _))
          (Fin.cast hsumC (finSigmaFinEquiv _)) = 0
        exact jordanNormalMatrix_apply_ne _ _ hsumC hne _ _
      rw [hL_val, hR_val]
    · have hL_val : A_mid (eL' (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)) (eL' (Sum.inr ⟨j₂, ⟨c₂, a₂⟩⟩)) =
          Jc1 (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, Fin.cast (htwo_mul (s j₁))
            (finSigmaFinEquiv ⟨c₁, a₁⟩)⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨j₂, Fin.cast (htwo_mul (s j₂))
              (finSigmaFinEquiv ⟨c₂, a₂⟩)⟩)) := by
        rw [heL_inr, heL_inr]
        dsimp only [A_mid]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, σ.symm_apply_apply, σ.symm_apply_apply,
          Matrix.fromBlocks_apply₂₂]
        rfl
      rw [hL_val]
      by_cases hj : j₁ = j₂
      · subst hj
        dsimp only [Jc1]
        rw [sigmaBlockDiag_apply_same (fun j ↦ 2 * s j) rfl _ j₁]
        change jordanNormalMatrix ![s j₁, s j₁]
            ![(α j₁ : ℂ) + (β j₁ : ℂ) * Complex.I, (α j₁ : ℂ) - (β j₁ : ℂ) * Complex.I]
            (htwo_mul (s j₁))
            (Fin.cast (htwo_mul (s j₁)) (finSigmaFinEquiv ⟨c₁, a₁⟩))
            (Fin.cast (htwo_mul (s j₁)) (finSigmaFinEquiv ⟨c₂, a₂⟩)) = _
        by_cases hc : c₁ = c₂
        · subst hc
          rw [jordanNormalMatrix_apply_same]
          have hc₁ : c₁ = 0 ∨ c₁ = 1 := by fin_cases c₁ <;> simp
          rcases hc₁ with rfl | rfl
          · change upperJordanBlock (![s j₁, s j₁] 0)
                ((α j₁ : ℂ) + (β j₁ : ℂ) * Complex.I) a₁ a₂ =
              jordanNormalMatrix rC μC hsumC
                (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inr (Sum.inl j₁)), _⟩))
                (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inr (Sum.inl j₁)), _⟩))
            rw [jordanNormalMatrix_apply_same, upperJordanBlock_apply, upperJordanBlock_apply]
            simp only [Fin.ext_iff, μC, Function.comp_apply,
              Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl]
            rfl
          · change upperJordanBlock (![s j₁, s j₁] 1)
                ((α j₁ : ℂ) - (β j₁ : ℂ) * Complex.I) a₁ a₂ =
              jordanNormalMatrix rC μC hsumC
                (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inr (Sum.inr j₁)), _⟩))
                (Fin.cast hsumC (finSigmaFinEquiv ⟨eC (Sum.inr (Sum.inr j₁)), _⟩))
            rw [jordanNormalMatrix_apply_same, upperJordanBlock_apply, upperJordanBlock_apply]
            simp only [Fin.ext_iff, finCongr_apply_coe, μC, Function.comp_apply,
              Equiv.symm_apply_apply, Sum.elim_inr]
            rfl
        · rw [jordanNormalMatrix_apply_ne _ _ (htwo_mul (s j₁)) hc]
          have hne : (eLR (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)).1 ≠
              (eLR (Sum.inr ⟨j₁, ⟨c₂, a₂⟩⟩)).1 := by
            fin_cases c₁ <;> fin_cases c₂ <;> try contradiction
            · intro h; have h' := eC.injective h; cases h'
            · intro h; have h' := eC.injective h; cases h'
          change (0 : ℂ) = jordanNormalMatrix rC μC hsumC
            (Fin.cast hsumC (finSigmaFinEquiv _)) (Fin.cast hsumC (finSigmaFinEquiv _))
          exact (jordanNormalMatrix_apply_ne _ _ hsumC hne _ _).symm
      · change Jc1 (Fin.cast rfl (finSigmaFinEquiv ⟨j₁, Fin.cast (htwo_mul (s j₁))
            (finSigmaFinEquiv ⟨c₁, a₁⟩)⟩))
            (Fin.cast rfl (finSigmaFinEquiv ⟨j₂, Fin.cast (htwo_mul (s j₂))
              (finSigmaFinEquiv ⟨c₂, a₂⟩)⟩)) = _
        dsimp only [Jc1]
        rw [sigmaBlockDiag_apply_ne (fun j ↦ 2 * s j) rfl _ hj]
        have hne : (eLR (Sum.inr ⟨j₁, ⟨c₁, a₁⟩⟩)).1 ≠ (eLR (Sum.inr ⟨j₂, ⟨c₂, a₂⟩⟩)).1 := by
          fin_cases c₁ <;> fin_cases c₂ <;> intro h <;> have h' := eC.injective h <;>
            simp_all
        change (0 : ℂ) = jordanNormalMatrix rC μC hsumC
          (Fin.cast hsumC (finSigmaFinEquiv _)) (Fin.cast hsumC (finSigmaFinEquiv _))
        exact (jordanNormalMatrix_apply_ne _ _ hsumC hne _ _).symm
  rw [hmap_eq]
  have hsim_re : IsSimilar A_mid B_tgt := by
    rw [← hre]
    exact IsSimilar.reindex π A_mid
  exact hmid_sim.trans hsim_re

end Complexification

/-! ### 3. Complex-to-real similarity descent and real Jordan normal form uniqueness -/

section DescentAndUniqueness

/-- **Complex-to-real similarity descent**: two real square matrices `A` and `B` that are similar
over `ℂ` are already similar over `ℝ`. -/
theorem isSimilar_of_isSimilar_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}
    (h : IsSimilar (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ))) :
    IsSimilar A B := by
  obtain ⟨P, hP⟩ := h
  have hPA_C : P.val * A.map (algebraMap ℝ ℂ) = B.map (algebraMap ℝ ℂ) * P.val := by
    calc P.val * A.map (algebraMap ℝ ℂ)
        = (P.val * A.map (algebraMap ℝ ℂ) * P.inv) * P.val := by
            simp only [Matrix.mul_assoc, P.inv_val, Matrix.mul_one]
      _ = B.map (algebraMap ℝ ℂ) * P.val := by rw [hP]
  let X : Matrix ι ι ℝ := P.val.map Complex.re
  let Y : Matrix ι ι ℝ := P.val.map Complex.im
  have hXA : X * A = B * X := by
    ext i j
    have hre := congrArg Complex.re (congrFun (congrFun hPA_C i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul] at hre
    exact hre
  have hYA : Y * A = B * Y := by
    ext i j
    have him := congrArg Complex.im (congrFun (congrFun hPA_C i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Complex.coe_algebraMap, Complex.im_sum,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, add_zero,
      zero_mul] at him
    exact him
  let M_poly : Matrix ι ι ℝ[X] :=
    Matrix.of fun i j ↦ Polynomial.C (X i j) + Polynomial.X * Polynomial.C (Y i j)
  let q : ℝ[X] := M_poly.det
  let evC : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℝ ℂ) Complex.I
  have hevC_M : evC.mapMatrix M_poly = P.val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply, evC,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Complex.coe_algebraMap, X, Y]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (P.val i j)
  have hqC : evC q = P.val.det := by
    dsimp only [q]
    rw [RingHom.map_det, hevC_M]
  have hPdet : P.val.det ≠ 0 := by
    have hunit : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
    exact hunit.ne_zero
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hqC
    exact hPdet hqC.symm
  obtain ⟨t₀, -, ht₀_nmem⟩ := Set.infinite_univ.exists_notMem_finset q.roots.toFinset
  have ht₀ : q.eval t₀ ≠ 0 := by
    intro hev
    apply ht₀_nmem
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hev)
  let V : Matrix ι ι ℝ := X + t₀ • Y
  let evR : ℝ[X] →+* ℝ := Polynomial.evalRingHom t₀
  have hevR_M : evR.mapMatrix M_poly = V := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply, evR,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm t₀]
  have hV_det : V.det ≠ 0 := by
    have heq : V.det = q.eval t₀ := by
      dsimp only [q]
      change V.det = evR M_poly.det
      rw [RingHom.map_det, hevR_M]
    rw [heq]
    exact ht₀
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV_det)
  obtain ⟨Pu, hPu⟩ := hV_unit
  have hVA : Pu.val * A = B * Pu.val := by
    rw [hPu]
    calc (X + t₀ • Y) * A = X * A + t₀ • (Y * A) := by
            rw [Matrix.add_mul, Matrix.smul_mul]
      _ = B * X + t₀ • (B * Y) := by rw [hXA, hYA]
      _ = B * (X + t₀ • Y) := by rw [Matrix.mul_add, Matrix.mul_smul]
  refine ⟨Pu, ?_⟩
  change Pu.val * A * Pu.inv = B
  rw [hVA, Matrix.mul_assoc, Pu.val_inv, Matrix.mul_one]

/-- **Uniqueness of the real Jordan normal form up to block permutations.** Two real Jordan
normal matrices with positive block sizes and strictly positive imaginary-part parameters `β` are
similar over `ℝ` if and only if there exist bijections of their real blocks and complex-pair blocks
preserving block sizes and parameters. -/
theorem isSimilar_realJordanNormalMatrix_iff_exists_equiv {p_r₁ p_r₂ p_c₁ p_c₂ n : ℕ}
    {r₁ : Fin p_r₁ → ℕ} {r₂ : Fin p_r₂ → ℕ} {lam₁ : Fin p_r₁ → ℝ} {lam₂ : Fin p_r₂ → ℝ}
    {s₁ : Fin p_c₁ → ℕ} {s₂ : Fin p_c₂ → ℕ} {α₁ : Fin p_c₁ → ℝ} {α₂ : Fin p_c₂ → ℝ}
    {β₁ : Fin p_c₁ → ℝ} {β₂ : Fin p_c₂ → ℝ}
    (hsum₁ : (∑ i, r₁ i) + (∑ j, 2 * s₁ j) = n)
    (hsum₂ : (∑ i, r₂ i) + (∑ j, 2 * s₂ j) = n)
    (hr₁ : ∀ i, 0 < r₁ i) (hr₂ : ∀ i, 0 < r₂ i)
    (hs₁ : ∀ j, 0 < s₁ j) (hs₂ : ∀ j, 0 < s₂ j)
    (hβ₁ : ∀ j, 0 < β₁ j) (hβ₂ : ∀ j, 0 < β₂ j) :
    IsSimilar (realJordanNormalMatrix r₁ lam₁ s₁ α₁ β₁ hsum₁)
        (realJordanNormalMatrix r₂ lam₂ s₂ α₂ β₂ hsum₂) ↔
      (∃ e_r : Fin p_r₁ ≃ Fin p_r₂, ∀ i, r₂ (e_r i) = r₁ i ∧ lam₂ (e_r i) = lam₁ i) ∧
      (∃ e_c : Fin p_c₁ ≃ Fin p_c₂,
        ∀ j, s₂ (e_c j) = s₁ j ∧ α₂ (e_c j) = α₁ j ∧ β₂ (e_c j) = β₁ j) := by
  constructor
  · intro hsim
    have hsimC :
        IsSimilar ((realJordanNormalMatrix r₁ lam₁ s₁ α₁ β₁ hsum₁).map (algebraMap ℝ ℂ))
          ((realJordanNormalMatrix r₂ lam₂ s₂ α₂ β₂ hsum₂).map (algebraMap ℝ ℂ)) := by
      obtain ⟨P, hP⟩ := hsim
      let Pc_val := P.val.map (algebraMap ℝ ℂ)
      let Pc_inv := P.inv.map (algebraMap ℝ ℂ)
      have hvi : Pc_val * Pc_inv = 1 := by
        rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), P.val_inv]
        exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
      have hiv : Pc_inv * Pc_val = 1 := by
        rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), P.inv_val]
        exact Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
      refine ⟨⟨Pc_val, Pc_inv, hvi, hiv⟩, ?_⟩
      change Pc_val * (realJordanNormalMatrix r₁ lam₁ s₁ α₁ β₁ hsum₁).map (algebraMap ℝ ℂ) *
        Pc_inv = _
      rw [← Matrix.map_mul (f := algebraMap ℝ ℂ), ← Matrix.map_mul (f := algebraMap ℝ ℂ), hP]
    let eC₁ : Fin p_r₁ ⊕ (Fin p_c₁ ⊕ Fin p_c₁) ≃ Fin (p_r₁ + (p_c₁ + p_c₁)) :=
      (Equiv.sumCongr (Equiv.refl (Fin p_r₁)) finSumFinEquiv).trans finSumFinEquiv
    let rC₁ : Fin (p_r₁ + (p_c₁ + p_c₁)) → ℕ := Sum.elim r₁ (Sum.elim s₁ s₁) ∘ eC₁.symm
    let μC₁ : Fin (p_r₁ + (p_c₁ + p_c₁)) → ℂ :=
      Sum.elim (fun i ↦ (lam₁ i : ℂ))
        (Sum.elim (fun j ↦ (α₁ j : ℂ) + (β₁ j : ℂ) * Complex.I)
          (fun j ↦ (α₁ j : ℂ) - (β₁ j : ℂ) * Complex.I)) ∘ eC₁.symm
    let eC₂ : Fin p_r₂ ⊕ (Fin p_c₂ ⊕ Fin p_c₂) ≃ Fin (p_r₂ + (p_c₂ + p_c₂)) :=
      (Equiv.sumCongr (Equiv.refl (Fin p_r₂)) finSumFinEquiv).trans finSumFinEquiv
    let rC₂ : Fin (p_r₂ + (p_c₂ + p_c₂)) → ℕ := Sum.elim r₂ (Sum.elim s₂ s₂) ∘ eC₂.symm
    let μC₂ : Fin (p_r₂ + (p_c₂ + p_c₂)) → ℂ :=
      Sum.elim (fun i ↦ (lam₂ i : ℂ))
        (Sum.elim (fun j ↦ (α₂ j : ℂ) + (β₂ j : ℂ) * Complex.I)
          (fun j ↦ (α₂ j : ℂ) - (β₂ j : ℂ) * Complex.I)) ∘ eC₂.symm
    have hJ₁ := isSimilar_realJordanNormalMatrix_map_complex r₁ lam₁ s₁ α₁ β₁ hsum₁
    have hJ₂ := isSimilar_realJordanNormalMatrix_map_complex r₂ lam₂ s₂ α₂ β₂ hsum₂
    have hJ_sim :
        IsSimilar (jordanNormalMatrix rC₁ μC₁ _) (jordanNormalMatrix rC₂ μC₂ _) :=
      hJ₁.symm.trans (hsimC.trans hJ₂)
    have hrC₁ : ∀ k, 0 < rC₁ k := fun k ↦ by
      rcases hx : eC₁.symm k with i | (j | j)
      · simpa [rC₁, hx] using hr₁ i
      · simpa [rC₁, hx] using hs₁ j
      · simpa [rC₁, hx] using hs₁ j
    have hrC₂ : ∀ k, 0 < rC₂ k := fun k ↦ by
      rcases hx : eC₂.symm k with i | (j | j)
      · simpa [rC₂, hx] using hr₂ i
      · simpa [rC₂, hx] using hs₂ j
      · simpa [rC₂, hx] using hs₂ j
    obtain ⟨e, he⟩ := (isSimilar_jordanNormalMatrix_iff_exists_equiv _ _ hrC₁ hrC₂).mp hJ_sim
    let e' : Fin p_r₁ ⊕ (Fin p_c₁ ⊕ Fin p_c₁) ≃ Fin p_r₂ ⊕ (Fin p_c₂ ⊕ Fin p_c₂) :=
      eC₁.trans (e.trans eC₂.symm)
    have he'_im0 (i : Fin p_r₁) : ∃ i' : Fin p_r₂, e' (Sum.inl i) = Sum.inl i' := by
      have him : (μC₂ (e (eC₁ (Sum.inl i)))).im = 0 := by
        rw [(he (eC₁ (Sum.inl i))).2]
        simp [μC₁]
      rcases hx : e' (Sum.inl i) with i' | (j' | j')
      · exact ⟨i', rfl⟩
      · have hpos := hβ₂ j'
        have him' : (μC₂ (e (eC₁ (Sum.inl i)))).im = β₂ j' := by
          have : e (eC₁ (Sum.inl i)) = eC₂ (Sum.inr (Sum.inl j')) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₂]
        linarith
      · have hpos := hβ₂ j'
        have him' : (μC₂ (e (eC₁ (Sum.inl i)))).im = -β₂ j' := by
          have : e (eC₁ (Sum.inl i)) = eC₂ (Sum.inr (Sum.inr j')) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₂]
        linarith
    have he'_symm_im0 (i' : Fin p_r₂) : ∃ i : Fin p_r₁, e'.symm (Sum.inl i') = Sum.inl i := by
      have him : (μC₁ (e.symm (eC₂ (Sum.inl i')))).im = 0 := by
        have h := (he (e.symm (eC₂ (Sum.inl i')))).2
        rw [e.apply_symm_apply] at h
        rw [← h]
        simp [μC₂]
      rcases hx : e'.symm (Sum.inl i') with i | (j | j)
      · exact ⟨i, rfl⟩
      · have hpos := hβ₁ j
        have him' : (μC₁ (e.symm (eC₂ (Sum.inl i')))).im = β₁ j := by
          have : e.symm (eC₂ (Sum.inl i')) = eC₁ (Sum.inr (Sum.inl j)) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₁]
        linarith
      · have hpos := hβ₁ j
        have him' : (μC₁ (e.symm (eC₂ (Sum.inl i')))).im = -β₁ j := by
          have : e.symm (eC₂ (Sum.inl i')) = eC₁ (Sum.inr (Sum.inr j)) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₁]
        linarith
    have he'_im_pos (j : Fin p_c₁) :
        ∃ j' : Fin p_c₂, e' (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl j') := by
      have him : (μC₂ (e (eC₁ (Sum.inr (Sum.inl j))))).im = β₁ j := by
        rw [(he (eC₁ (Sum.inr (Sum.inl j)))).2]
        simp [μC₁]
      have hpos1 := hβ₁ j
      rcases hx : e' (Sum.inr (Sum.inl j)) with i' | (j' | j')
      · have him' : (μC₂ (e (eC₁ (Sum.inr (Sum.inl j))))).im = 0 := by
          have : e (eC₁ (Sum.inr (Sum.inl j))) = eC₂ (Sum.inl i') := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₂]
        linarith
      · exact ⟨j', rfl⟩
      · have hpos2 := hβ₂ j'
        have him' : (μC₂ (e (eC₁ (Sum.inr (Sum.inl j))))).im = -β₂ j' := by
          have : e (eC₁ (Sum.inr (Sum.inl j))) = eC₂ (Sum.inr (Sum.inr j')) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₂]
        linarith
    have he'_symm_im_pos (j' : Fin p_c₂) :
        ∃ j : Fin p_c₁, e'.symm (Sum.inr (Sum.inl j')) = Sum.inr (Sum.inl j) := by
      have him : (μC₁ (e.symm (eC₂ (Sum.inr (Sum.inl j'))))).im = β₂ j' := by
        have h := (he (e.symm (eC₂ (Sum.inr (Sum.inl j'))))).2
        rw [e.apply_symm_apply] at h
        rw [← h]
        simp [μC₂]
      have hpos2 := hβ₂ j'
      rcases hx : e'.symm (Sum.inr (Sum.inl j')) with i | (j | j)
      · have him' : (μC₁ (e.symm (eC₂ (Sum.inr (Sum.inl j'))))).im = 0 := by
          have : e.symm (eC₂ (Sum.inr (Sum.inl j'))) = eC₁ (Sum.inl i) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₁]
        linarith
      · exact ⟨j, rfl⟩
      · have hpos1 := hβ₁ j
        have him' : (μC₁ (e.symm (eC₂ (Sum.inr (Sum.inl j'))))).im = -β₁ j := by
          have : e.symm (eC₂ (Sum.inr (Sum.inl j'))) = eC₁ (Sum.inr (Sum.inr j)) := by
            rw [← hx]; simp [e']
          rw [this]; simp [μC₁]
        linarith
    let e_r : Fin p_r₁ ≃ Fin p_r₂ :=
      { toFun := fun i ↦ (he'_im0 i).choose
        invFun := fun i' ↦ (he'_symm_im0 i').choose
        left_inv := fun i ↦ by
          refine @Sum.inl.inj (Fin p_r₁) (Fin p_c₁ ⊕ Fin p_c₁) _ _ (e'.injective ?_)
          have h1 := (he'_symm_im0 (he'_im0 i).choose).choose_spec
          have h2 := (he'_im0 i).choose_spec
          calc e' (Sum.inl (he'_symm_im0 (he'_im0 i).choose).choose)
              = e' (e'.symm (Sum.inl (he'_im0 i).choose)) := congrArg e' h1.symm
            _ = Sum.inl (he'_im0 i).choose := e'.apply_symm_apply _
            _ = e' (Sum.inl i) := h2.symm
        right_inv := fun i' ↦ by
          refine @Sum.inl.inj (Fin p_r₂) (Fin p_c₂ ⊕ Fin p_c₂) _ _ ?_
          have h1 := (he'_im0 (he'_symm_im0 i').choose).choose_spec
          have h2 := (he'_symm_im0 i').choose_spec
          calc Sum.inl (he'_im0 (he'_symm_im0 i').choose).choose
              = e' (Sum.inl (he'_symm_im0 i').choose) := h1.symm
            _ = e' (e'.symm (Sum.inl i')) := congrArg e' h2.symm
            _ = Sum.inl i' := e'.apply_symm_apply _ }
    let e_c : Fin p_c₁ ≃ Fin p_c₂ :=
      { toFun := fun j ↦ (he'_im_pos j).choose
        invFun := fun j' ↦ (he'_symm_im_pos j').choose
        left_inv := fun j ↦ by
          refine @Sum.inl.inj (Fin p_c₁) (Fin p_c₁) _ _
            (@Sum.inr.inj (Fin p_r₁) (Fin p_c₁ ⊕ Fin p_c₁) _ _ (e'.injective ?_))
          have h1 := (he'_symm_im_pos (he'_im_pos j).choose).choose_spec
          have h2 := (he'_im_pos j).choose_spec
          calc e' (Sum.inr (Sum.inl (he'_symm_im_pos (he'_im_pos j).choose).choose))
              = e' (e'.symm (Sum.inr (Sum.inl (he'_im_pos j).choose))) := congrArg e' h1.symm
            _ = Sum.inr (Sum.inl (he'_im_pos j).choose) := e'.apply_symm_apply _
            _ = e' (Sum.inr (Sum.inl j)) := h2.symm
        right_inv := fun j' ↦ by
          refine @Sum.inl.inj (Fin p_c₂) (Fin p_c₂) _ _
            (@Sum.inr.inj (Fin p_r₂) (Fin p_c₂ ⊕ Fin p_c₂) _ _ ?_)
          have h1 := (he'_im_pos (he'_symm_im_pos j').choose).choose_spec
          have h2 := (he'_symm_im_pos j').choose_spec
          calc Sum.inr (Sum.inl (he'_im_pos (he'_symm_im_pos j').choose).choose)
              = e' (Sum.inr (Sum.inl (he'_symm_im_pos j').choose)) := h1.symm
            _ = e' (e'.symm (Sum.inr (Sum.inl j'))) := congrArg e' h2.symm
            _ = Sum.inr (Sum.inl j') := e'.apply_symm_apply _ }
    refine ⟨⟨e_r, fun i ↦ ?_⟩, ⟨e_c, fun j ↦ ?_⟩⟩
    · have hei : e (eC₁ (Sum.inl i)) = eC₂ (Sum.inl (e_r i)) := by
        have hspec := (he'_im0 i).choose_spec
        change e' (Sum.inl i) = Sum.inl (e_r i) at hspec
        simpa [e'] using congrArg eC₂ hspec
      obtain ⟨hr_eq, hμ_eq⟩ := he (eC₁ (Sum.inl i))
      rw [hei] at hr_eq hμ_eq
      simp only [rC₁, rC₂, μC₁, μC₂, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl] at hr_eq hμ_eq
      exact ⟨hr_eq, Complex.ofReal_inj.mp hμ_eq⟩
    · have hej : e (eC₁ (Sum.inr (Sum.inl j))) = eC₂ (Sum.inr (Sum.inl (e_c j))) := by
        have hspec := (he'_im_pos j).choose_spec
        change e' (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl (e_c j)) at hspec
        simpa [e'] using congrArg eC₂ hspec
      obtain ⟨hs_eq, hμ_eq⟩ := he (eC₁ (Sum.inr (Sum.inl j)))
      rw [hej] at hs_eq hμ_eq
      simp only [rC₁, rC₂, μC₁, μC₂, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inr, Sum.elim_inl] at hs_eq hμ_eq
      have hre := congrArg Complex.re hμ_eq
      have him := congrArg Complex.im hμ_eq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.I_im, Complex.ofReal_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add] at hre him
      exact ⟨hs_eq, hre, him⟩
  · rintro ⟨⟨e_r, her⟩, ⟨e_c, hec⟩⟩
    exact isSimilar_realJordanNormalMatrix_equiv hsum₁ hsum₂ e_r
      (fun i ↦ (her i).1) (fun i ↦ (her i).2) e_c
      (fun j ↦ (hec j).1) (fun j ↦ (hec j).2.1) (fun j ↦ (hec j).2.2)

end DescentAndUniqueness

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity `2 × 2` witness: `Matrix.complexRealRotationBlock 0 1` (`p_r = 0, p_c = 1`) is
not similar over `ℝ` to `Matrix.upperJordanBlock 2 0` (`p_r = 1, p_c = 0`). -/
private theorem realJordanNormalMatrix_non_similar_witness_fin_two :
    ¬ IsSimilar (complexRealRotationBlock (0 : ℝ) 1) (upperJordanBlock 2 (0 : ℝ)) := by
  intro hsim
  have hdet := hsim.det_eq
  rw [det_complexRealRotationBlock, Matrix.det_of_isUpperTriangular
    (upperJordanBlock_isUpperTriangular 2 0)] at hdet
  simp at hdet

/-- Sharpness `4 × 4` witness: `J₁ = complexRealJordanBlock 2 0 1` (`1` block of size `2`) and
`J₂ = realJordanNormalMatrix Fin.elim0 Fin.elim0 ![1, 1] ![0, 0] ![1, 1] rfl` (`2` blocks of
size `1`) share the exact same characteristic polynomial `(X ^ 2 + 1) ^ 2`, yet are not similar
over `ℝ`. -/
private theorem realJordanNormalMatrix_non_similar_witness_fin_four :
    let J₁ : Matrix (Fin 4) (Fin 4) ℝ := complexRealJordanBlock 2 (0 : ℝ) 1
    let J₂ : Matrix (Fin 4) (Fin 4) ℝ :=
      realJordanNormalMatrix (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 ![1, 1] ![0, 0] ![1, 1] rfl
    J₁.charpoly = J₂.charpoly ∧ ¬ IsSimilar J₁ J₂ := by
  dsimp only
  have hsum₂ : (∑ i : Fin 0, Fin.elim0 i) + (∑ j : Fin 2, 2 * ![1, 1] j) = 4 := rfl
  have hsum₁ : (∑ i : Fin 0, Fin.elim0 i) + (∑ j : Fin 1, 2 * ![2] j) = 4 := rfl
  let J₁ : Matrix (Fin 4) (Fin 4) ℝ := complexRealJordanBlock 2 (0 : ℝ) 1
  let J₂ : Matrix (Fin 4) (Fin 4) ℝ :=
    realJordanNormalMatrix (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 ![1, 1] ![0, 0] ![1, 1] hsum₂
  have hchar₁ : J₁.charpoly = (Polynomial.X ^ 2 + 1) ^ 2 := by
    dsimp only [J₁]
    rw [charpoly_complexRealJordanBlock]
    simp
  have hchar₂ : J₂.charpoly = (Polynomial.X ^ 2 + 1) ^ 2 := by
    dsimp only [J₂]
    rw [charpoly_realJordanNormalMatrix]
    simp [Fin.prod_univ_two]
    ring
  refine ⟨hchar₁.trans hchar₂.symm, ?_⟩
  intro hsim
  let J₁' : Matrix (Fin 4) (Fin 4) ℝ :=
    realJordanNormalMatrix (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 ![2] ![0] ![1] hsum₁
  have hJ₁_eq : J₁' = J₁ := by
    dsimp only [J₁', J₁]
    rw [realJordanNormalMatrix_p_r_zero_p_c_one (r := Fin.elim0) (lam := Fin.elim0)
      (s := ![2]) (α := ![0]) (β := ![1]) hsum₁]
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, complexRealJordanBlock_apply,
      complexRealJordanBlock_apply]
    rfl
  have hsim' : IsSimilar J₁' J₂ := by
    rw [hJ₁_eq]
    exact hsim
  have hiff := (isSimilar_realJordanNormalMatrix_iff_exists_equiv hsum₁ hsum₂
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (fun j ↦ by fin_cases j; decide) (fun j ↦ by fin_cases j <;> decide)
    (fun j ↦ by fin_cases j; exact zero_lt_one)
    (fun j ↦ by fin_cases j <;> exact zero_lt_one)).mp hsim'
  obtain ⟨_, e_c, _⟩ := hiff
  have hcard := Fintype.card_congr e_c
  simp at hcard

end Witnesses

end Matrix
