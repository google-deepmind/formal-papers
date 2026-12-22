module

public import PaperLib.LinearAlgebra.NonnegativeTensor.CharacteristicPoly
public import PaperLib.LinearAlgebra.Multilinear.Hyperdeterminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectrum and Characteristic Polynomial of the All-Ones Hypermatrix

Develops the hyperdeterminant–resultant determinant bridge, base-case characteristic polynomials,
sharpness witnesses, Cooper–Dutle all-ones characteristic polynomial formula, and multinomial
root-multiplicity identity for the order-`k` all-ones hypermatrix `allOnesTensor k V` over `ℂ` under
standard Lean axioms:

1. **Unconditional determinant bridge and base cases (under standard Lean axioms)**:
   - `Hypermatrix.resultantDet_fin_eq_hyperdet` and `Hypermatrix.resultantDet_eq_hyperdet`:
     coordinate identification between `Hypermatrix.resultantDet` and `Hypermatrix.hyperdet`.
   - `Hypermatrix.charPoly_allOnesTensor_two`: at order `k = 2` over any commutative ring `R` and
     nonempty finite vertex type `V`,
     `(allOnesTensor 2 V).charPoly = X ^ (|V| - 1) * (X - C |V|)`.
   - `Hypermatrix.charPoly_allOnesTensor_fin_two`: at dimension `n = 2` for every order `k ≥ 2`,
     `(allOnesTensor k (Fin 2)).charPoly =`
     `X ^ (k - 1) * ∏ j : Fin (k - 1), (X - C ((1 + ζ^j)^(k-1)))`
     where `ζ = exp (2 π i / (k - 1))`, proved directly via Sylvester resultant identities.
   - Sharpness witnesses `Hypermatrix.charPoly_allOnesTensor_fin_one`,
     `Hypermatrix.not_isRoot_zero_charPoly_allOnesTensor_fin_one`, and
     `Hypermatrix.charPoly_unitTensor_fin_two_ne_charPoly_allOnesTensor`.
2. **Cooper–Dutle all-ones characteristic polynomial theorem (under standard Lean axioms)**:
   - `Hypermatrix.charPoly_allOnesTensor` (Cooper & Dutle 2015, *Linear Multilinear Algebra*
     63(5):956–970, Theorem 3.3): complete factorization of `(allOnesTensor k V).charPoly` for
     `2 ≤ Fintype.card V` and `2 ≤ k` over `ℂ`, proved unconditionally via multivariate Macaulay
     resultant elimination with auxiliary diagonal parameters `s_0, ..., s_{n-1}`.
3. **Multinomial factorization**:
   - `Hypermatrix.pow_charPoly_allOnesTensor_eq_prod_multinomial`: grouping the `(k - 1)`-th power
     of `(allOnesTensor k V).charPoly` by root-of-unity frequency vectors in
     `Finset.piAntidiag Finset.univ (Fintype.card V)` with exact multinomial exponents.

## Main declarations

* `Hypermatrix.resultantDet_fin_eq_hyperdet`, `Hypermatrix.resultantDet_eq_hyperdet`.
* `Hypermatrix.charPoly_allOnesTensor_two`, `Hypermatrix.charPoly_allOnesTensor_fin_two`.
* `Hypermatrix.charPoly_allOnesTensor_fin_one`,
  `Hypermatrix.not_isRoot_zero_charPoly_allOnesTensor_fin_one`,
  `Hypermatrix.charPoly_unitTensor_fin_two_ne_charPoly_allOnesTensor`.
* `Hypermatrix.charPoly_allOnesTensor`.
* `Hypermatrix.pow_charPoly_allOnesTensor_eq_prod_multinomial`.

## References

* Joshua Cooper, Zhibin Du, *Note on the Spectra of Steiner Distance Hypermatrices*,
  arXiv:2403.02287 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Hypermatrix

/-! ### 1. Private auxiliary lemmas -/

section PrivateHelpers

private lemma contractPoly_refl_eq_contractionPoly {k n : ℕ} {R : Type*} [CommRing R]
    (hk : 1 ≤ k) (A : Hypermatrix k (Fin n) R) (i : Fin n) :
    contractPoly (Equiv.refl (Fin n)) A i = A.contractionPoly i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [contractPoly_apply_succ, contractionPoly_apply_succ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rfl

private lemma charmatrix_allOnes_det {n : ℕ} {R : Type*} [CommRing R] [NeZero n] :
    (Matrix.charmatrix (Matrix.of fun _ _ : Fin n ↦ (1 : R))).det =
      Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (n : R)) := by
  let J : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ ↦ 1
  let M : Matrix (Fin n) (Fin n) (Polynomial R) := Matrix.charmatrix J
  let L : Matrix (Fin n) (Fin n) (Polynomial R) :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let U : Matrix (Fin n) (Fin n) (Polynomial R) :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then 1 else 0
  let T : Matrix (Fin n) (Fin n) (Polynomial R) :=
    Matrix.of fun i j ↦
      if i = 0 then if j = 0 then Polynomial.X - Polynomial.C (n : R) else -1
      else if i = j then Polynomial.X else 0
  have hM_apply : ∀ i j : Fin n,
      M i j = if i = j then Polynomial.X - 1 else -1 := fun i j ↦ by
    simp only [M, J, Matrix.charmatrix_apply, Matrix.of_apply, Matrix.diagonal_apply, map_one]
    split_ifs <;> simp
  have hL_lower : L.IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := Fin.ne_of_lt hij
    have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [L, hne, hj0]
  have hU_lower : U.IsLowerTriangular := fun i j hij ↦ by
    have hne : i ≠ j := Fin.ne_of_lt hij
    have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [U, hne, hj0]
  have hT_upper : T.IsUpperTriangular := fun i j hij ↦ by
    have hne : i ≠ j := Fin.ne_of_gt hij
    have hi0 : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
    simp [T, hne, hi0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lower]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  have hT_det : T.det = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C (n : R)) := by
    rw [Matrix.det_of_isUpperTriangular hT_upper,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have h0 : T 0 0 = Polynomial.X - Polynomial.C (n : R) := by simp [T]
    have hrest :
        (∏ i ∈ Finset.univ.erase (0 : Fin n), T i i) = Polynomial.X ^ (n - 1) := by
      have hcongr : (∏ i ∈ Finset.univ.erase (0 : Fin n), T i i) =
          ∏ _i ∈ Finset.univ.erase (0 : Fin n), (Polynomial.X : Polynomial R) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [T, hi0]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, mul_comm]
  have hLM_apply : ∀ i k : Fin n,
      (L * M) i k =
        if i = 0 then M 0 k
        else if k = 0 then -Polynomial.X
        else if k = i then Polynomial.X
        else 0 := fun i k ↦ by
    rw [Matrix.mul_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single 0]
      · simp [L]
      · intro l _ hl0; have h0l : (0 : Fin n) ≠ l := hl0.symm; simp [L, hl0, h0l]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · have hsum : (∑ l : Fin n, L i l * M l k) = L i 0 * M 0 k + L i i * M i k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
        have hzero :
            (∑ l ∈ (Finset.univ.erase (0 : Fin n)).erase i, L i l * M l k) = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hl
          simp [L, hl.1.symm, hl.2.1]
        rw [hzero, add_zero]
      rw [hsum]
      have hL0 : L i 0 = -1 := by simp [L, hi0]
      have hLi : L i i = 1 := by simp [L]
      rw [hL0, hLi, neg_one_mul, one_mul]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [hi0, ↓reduceIte]
        rw [hM_apply i 0, hM_apply 0 0]
        simp only [hi0, ↓reduceIte]
        ring
      · by_cases hki : k = i
        · subst hki
          simp only [hi0, ↓reduceIte]
          rw [hM_apply k k, hM_apply 0 k]
          simp only [Ne.symm hi0, ↓reduceIte]
          ring
        · simp only [hi0, hk0, hki, ↓reduceIte]
          rw [hM_apply i k, hM_apply 0 k]
          simp only [Ne.symm hki, Ne.symm hk0, ↓reduceIte]
          ring
  have hLMU : L * M * U = T := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    by_cases hj0 : j = 0
    · subst hj0
      have hU0 : ∀ k : Fin n, U k 0 = 1 := fun k ↦ by
        by_cases hk0 : k = 0 <;> simp [U, hk0]
      simp_rw [hU0, mul_one]
      by_cases hi0 : i = 0
      · subst hi0
        have hLM0 : ∀ k : Fin n, (L * M) 0 k = M 0 k := fun k ↦ by
          rw [hLM_apply 0 k]; simp only [↓reduceIte]
        simp_rw [hLM0]
        have hM0 : (∑ k : Fin n, M 0 k) =
            M 0 0 + ∑ k ∈ Finset.univ.erase (0 : Fin n), M 0 k :=
          (Finset.add_sum_erase Finset.univ (fun k ↦ M 0 k) (Finset.mem_univ (0 : Fin n))).symm
        rw [hM0, hM_apply 0 0]
        simp only [↓reduceIte]
        have htail : (∑ k ∈ Finset.univ.erase (0 : Fin n), M 0 k) =
            -((n - 1 : ℕ) : Polynomial R) := by
          have hc : (∑ k ∈ Finset.univ.erase (0 : Fin n), M 0 k) =
              ∑ _k ∈ Finset.univ.erase (0 : Fin n), (-1 : Polynomial R) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hM_apply 0 k]
            simp only [Ne.symm (Finset.mem_erase.mp hk).1, ↓reduceIte]
          rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
        rw [htail]
        have hn_pos : 1 ≤ n := NeZero.pos n
        have hcast : (1 : Polynomial R) + ((n - 1 : ℕ) : Polynomial R) =
            Polynomial.C (n : R) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hn_pos,
            Polynomial.C_eq_natCast]
        simp only [T, Matrix.of_apply, ↓reduceIte]
        linear_combination -hcast
      · have hsum : (∑ k : Fin n, (L * M) i k) = (L * M) i 0 + (L * M) i i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)]
          have hzero : (∑ k ∈ (Finset.univ.erase (0 : Fin n)).erase i, (L * M) i k) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            simp only [hLM_apply, hi0, hk.2.1, hk.1, ↓reduceIte]
          rw [hzero, add_zero]
        rw [hsum]
        simp only [hLM_apply, hi0, ↓reduceIte, T, Matrix.of_apply]
        ring
    · rw [Finset.sum_eq_single j]
      · have hUjj : U j j = 1 := by simp [U]
        rw [hUjj, mul_one, hLM_apply i j]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, hM_apply 0 j, Ne.symm hj0, T, Matrix.of_apply, hj0]
        · by_cases hji : j = i
          · subst hji; simp only [hi0, ↓reduceIte, T, Matrix.of_apply]
          · simp only [hi0, hj0, hji, ↓reduceIte, T, Matrix.of_apply, Ne.symm hji]
      · intro k _ hkj; simp [U, hkj, hj0]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  have hdet := congrArg Matrix.det hLMU
  rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one] at hdet
  exact hdet.trans hT_det

private lemma X_pow_sub_one_eq_prod_fin {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.X ^ r - 1 : Polynomial ℂ) =
      ∏ j : Fin r,
        (Polynomial.X - Polynomial.C
          (Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ (j : ℕ))) := by
  have : NeZero r := ⟨by omega⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  rw [Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < r) hζ]
  symm
  refine Finset.prod_bij (fun j _ ↦ ζ ^ (j : ℕ)) (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_)
    (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < r), ← pow_mul, mul_comm (j : ℕ) r,
      pow_mul, hζ.pow_eq_one, one_pow]
  · exact Fin.ext (hζ.pow_inj j₁.isLt j₂.isLt heq)
  · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < r)] at hz
    obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

private lemma dehom_charPoly_allOnes_fin_two {r : ℕ} (μ : ℂ) (i : Fin 2) :
    MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then (1 : Polynomial ℂ)
        else Polynomial.X)
      ((μ • (unitTensor (r + 1) (Fin 2) : Hypermatrix (r + 1) (Fin 2) ℂ) -
        allOnesTensor (r + 1) (Fin 2)).contractionPoly i) =
      (if i = 0 then Polynomial.C μ else Polynomial.C μ * Polynomial.X ^ r) -
        (Polynomial.X + 1) ^ r := by
  let g : Fin 2 → Polynomial ℂ := fun j ↦ if j = 0 then 1 else Polynomial.X
  let A : Hypermatrix (r + 1) (Fin 2) ℂ :=
    μ • (unitTensor (r + 1) (Fin 2) : Hypermatrix (r + 1) (Fin 2) ℂ) -
      allOnesTensor (r + 1) (Fin 2)
  change MvPolynomial.eval₂ Polynomial.C g (A.contractionPoly i) = _
  rw [contractionPoly_apply_succ, MvPolynomial.eval₂_sum]
  have hterm : ∀ m : Fin r → Fin 2,
      MvPolynomial.eval₂ Polynomial.C g
          (MvPolynomial.C (A (consIdx i m)) * ∏ j : Fin r, MvPolynomial.X (m j)) =
        Polynomial.C μ * Polynomial.C ((unitTensor (r + 1) (Fin 2) :
            Hypermatrix (r + 1) (Fin 2) ℂ) (consIdx i m)) * (∏ j : Fin r, g (m j)) -
          ∏ j : Fin r, g (m j) := fun m ↦ by
    simp only [A, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, allOnesTensor_apply, map_sub,
      map_mul, map_one, sub_mul, one_mul, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (fun _ : Fin r ↦ i)]
    · have hconst : consIdx i (fun _ : Fin r ↦ i) = fun _ ↦ i :=
        funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      rw [hconst, unitTensor_def, diagonalTensor_const (Nat.succ_pos r), map_one, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      fin_cases i <;> simp [g]
    · intro m _ hne
      have hnot : ¬ ∀ j : Fin (r + 1), consIdx i m j = consIdx i m ⟨0, Nat.succ_pos r⟩ := by
        have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 := rfl
        rw [h0, forall_consIdx_eq_iff]
        exact fun hall ↦ hne (funext hall)
      rw [unitTensor_apply_of_pos (Nat.succ_pos r), ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        map_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hprod : (∏ _a : Fin r, ∑ b : Fin 2, g b) = (Polynomial.X + 1) ^ r := by
      simp only [Fin.sum_univ_two, g, ↓reduceIte, Fin.isValue, Fin.reduceEq, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [add_comm]
    rw [← hprod, Fintype.prod_sum]

private def finProdArrowEquiv {m n : ℕ} [NeZero m] (hn : 2 ≤ n) :
    Fin m × (Fin (n - 1) → Fin m) ≃ (Fin n → Fin m) :=
  let h_n : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  { toFun := fun p ↦ (Fin.cons p.1 (fun a ↦ p.1 + p.2 a)) ∘ finCongr h_n.symm
    invFun := fun f ↦ (f (finCongr h_n 0), fun a ↦ f (finCongr h_n a.succ) - f (finCongr h_n 0))
    left_inv := fun ⟨c, g⟩ ↦ by
      have h0 : finCongr h_n.symm (finCongr h_n 0) = 0 :=
        (finCongr h_n).symm_apply_apply 0
      have hs : ∀ a : Fin (n - 1), finCongr h_n.symm (finCongr h_n a.succ) = a.succ :=
        fun a ↦ (finCongr h_n).symm_apply_apply a.succ
      refine Prod.ext ?_ (funext fun a ↦ ?_)
      · simp only [Function.comp_apply, h0, Fin.cons_zero]
      · simp only [Function.comp_apply, h0, hs, Fin.cons_zero, Fin.cons_succ]
        exact add_sub_cancel_left c (g a)
    right_inv := fun f ↦ by
      funext i
      let j := finCongr h_n.symm i
      have hi : i = finCongr h_n j := ((finCongr h_n).apply_symm_apply i).symm
      have hinv : finCongr h_n.symm (finCongr h_n j) = j :=
        (finCongr h_n).symm_apply_apply j
      rw [hi]
      dsimp only [Function.comp_apply]
      rw [hinv]
      refine Fin.cases ?_ (fun a ↦ ?_) j
      · simp
      · simp only [Fin.cons_succ]
        exact add_sub_cancel (f (finCongr h_n 0)) (f (finCongr h_n a.succ)) }

private lemma card_filter_hist_eq_multinomial {m n : ℕ}
    (r : Fin m → ℕ) (hr : r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) n) :
    (Finset.univ.filter fun f : Fin n → Fin m ↦
        (fun j ↦ (Finset.univ.filter fun i ↦ f i = j).card) = r).card =
      Nat.multinomial Finset.univ r := by
  let hist (f : Fin n → Fin m) (j : Fin m) : ℕ := (Finset.univ.filter fun i ↦ f i = j).card
  let P : MvPolynomial (Fin m) ℕ := (∑ j : Fin m, MvPolynomial.X j) ^ n
  let s_r : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm r
  have h1 : P.coeff s_r =
      (Finset.univ.filter fun f : Fin n → Fin m ↦ hist f = r).card := by
    have hP : P = ∑ f : Fin n → Fin m,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (hist f)) 1 := by
      calc P = ∏ _i : Fin n, ∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℕ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ f : Fin n → Fin m, ∏ i : Fin n, MvPolynomial.X (f i) := Fintype.prod_sum _
        _ = ∑ f : Fin n → Fin m,
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (hist f)) 1 := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            simp_rw [MvPolynomial.X]
            rw [← MvPolynomial.monomial_sum_one]
            refine congrArg (fun s ↦ MvPolynomial.monomial s 1) (Finsupp.ext fun j ↦ ?_)
            simp only [FunLike.coe_sum, Finset.sum_apply,
              Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.single_apply, hist,
              Finset.card_filter, eq_comm]
    rw [hP, MvPolynomial.coeff_sum]
    dsimp only [s_r]
    simp_rw [MvPolynomial.coeff_monomial, Finsupp.equivFunOnFinite.symm.injective.eq_iff,
      eq_comm (a := r)]
    rw [← Finset.card_filter]
  have h2 : P.coeff s_r = Nat.multinomial Finset.univ r := by
    have hP : P = ∑ q ∈ Finset.piAntidiag Finset.univ n,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm q)
          (Nat.multinomial Finset.univ q) := by
      dsimp only [P]
      rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ
        (fun j : Fin m ↦ (MvPolynomial.X j : MvPolynomial (Fin m) ℕ)) n]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← MvPolynomial.C_eq_natCast, MvPolynomial.prod_X_pow, MvPolynomial.C_mul_monomial,
        mul_one, Nat.cast_id]
      have hind :
          Finsupp.indicator Finset.univ (fun i _ ↦ q i) = Finsupp.equivFunOnFinite.symm q := by
        ext j; simp
      rw [hind]
    rw [hP, MvPolynomial.coeff_sum]
    dsimp only [s_r]
    simp_rw [MvPolynomial.coeff_monomial, Finsupp.equivFunOnFinite.symm.injective.eq_iff]
    rw [Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
  exact h1.symm.trans h2

end PrivateHelpers

/-! ### 2. Unconditional determinant bridges, base cases, and sharpness witnesses -/

section BaseCasesAndWitnesses

/-- Coordinate identification between `Hypermatrix.resultantDet` and `Hypermatrix.hyperdet` on
`Fin n` (`1 ≤ n`, `2 ≤ k`). -/
theorem resultantDet_fin_eq_hyperdet {k n : ℕ} {R : Type*} [CommRing R] [NeZero n]
    (hk : 2 ≤ k) (A : Hypermatrix k (Fin n) R) :
    A.resultantDet hk = A.hyperdet := by
  have hn : 1 ≤ n := NeZero.pos n
  rw [resultantDet_eq_multivariateResultant hn hk (Equiv.refl (Fin n)),
    hyperdet_eq_multivariateResultant hn hk]
  congr 1
  funext i
  exact contractPoly_refl_eq_contractionPoly (by omega) A i

/-- Identification between `Hypermatrix.resultantDet` on any nonempty finite index type `V` and
`Hypermatrix.hyperdet` on `Fin (Fintype.card V)` along `Fintype.equivFin V`. -/
theorem resultantDet_eq_hyperdet {k : ℕ} {V R : Type*} [Fintype V] [Nonempty V] [CommRing R]
    (hk : 2 ≤ k) (A : Hypermatrix k V R) :
    A.resultantDet hk =
      Hypermatrix.hyperdet fun m : Fin k → Fin (Fintype.card V) ↦
        A ((Fintype.equivFin V).symm ∘ m) := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  rw [← resultantDet_pushforward hk (Fintype.equivFin V) A, resultantDet_fin_eq_hyperdet hk]
  congr 1
  funext m
  rw [pushforward_apply]

/-- At order `k = 2`, the characteristic polynomial of `allOnesTensor 2 V` over any commutative
ring `R` equals `X ^ (|V| - 1) * (X - C |V|)`. -/
theorem charPoly_allOnesTensor_two {V R : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [CommRing R] :
    (allOnesTensor 2 V : Hypermatrix 2 V R).charPoly (by decide) =
      Polynomial.X ^ (Fintype.card V - 1) *
        (Polynomial.X - Polynomial.C (Fintype.card V : R)) := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin V
  rw [← charPoly_pushforward (by decide) e (allOnesTensor 2 V)]
  have hpush :
      (allOnesTensor 2 V : Hypermatrix 2 V R).pushforward e =
        ofMatrix (Matrix.of fun _ _ : Fin (Fintype.card V) ↦ (1 : R)) := by
    funext m
    rw [pushforward_apply, allOnesTensor_apply, ofMatrix_apply, Matrix.of_apply]
  rw [hpush, charPoly_ofMatrix, Matrix.charpoly]
  exact charmatrix_allOnes_det

/-- At dimension `n = 2` for every order `k ≥ 2`, the complex characteristic polynomial of
`allOnesTensor k (Fin 2)` factors explicitly over `(k - 1)`-th roots of unity under standard Lean
axioms. -/
theorem charPoly_allOnesTensor_fin_two {k : ℕ} (hk : 2 ≤ k) :
    (allOnesTensor k (Fin 2) : Hypermatrix k (Fin 2) ℂ).charPoly hk =
      Polynomial.X ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1))) := by
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k - 1 by omega)
  have hk_eq : k = r + 1 + 1 := by omega
  subst hk_eq
  simp only [Nat.add_sub_cancel]
  apply Polynomial.funext
  intro μ
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hμ : μ = 0
  · subst hμ
    rw [eval_charPoly, zero_smul, zero_sub, zero_pow (by omega), zero_mul]
    rw [resultantDet_eq_zero_iff_exists_nonzero_contract_eq_zero]
    refine ⟨![1, -1], fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
    rw [show (-allOnesTensor (r + 1 + 1) (Fin 2) : Hypermatrix (r + 1 + 1) (Fin 2) ℂ) =
      (-1 : ℂ) • allOnesTensor (r + 1 + 1) (Fin 2) by funext m; simp]
    rw [contract_smul_left, Pi.smul_apply, smul_eq_mul, contract_allOnesTensor_apply (by omega)]
    simp [Fin.sum_univ_two]
  · rw [eval_charPoly, resultantDet_fin_eq_hyperdet hk, hyperdet_fin_two hk,
      dehom_charPoly_allOnes_fin_two (r := r + 1),
      dehom_charPoly_allOnes_fin_two (r := r + 1)]
    simp only [Fin.isValue, one_ne_zero, ↓dreduceIte, Nat.add_sub_cancel]
    let f₀ : Polynomial ℂ := Polynomial.C μ - (Polynomial.X + 1) ^ (r + 1)
    let f₁ : Polynomial ℂ :=
      Polynomial.C μ * Polynomial.X ^ (r + 1) - (Polynomial.X + 1) ^ (r + 1)
    change Polynomial.resultant f₁ f₀ (r + 1) (r + 1) = _
    have hf₀_deg : f₀.natDegree ≤ r + 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      have hdeg : (Polynomial.X + (1 : Polynomial ℂ)).natDegree ≤ 1 := by compute_degree!
      exact Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left (r + 1) hdeg).trans_eq (mul_one _))
    have hsub : f₁ = (f₁ - f₀) + f₀ * Polynomial.C 1 := by simp
    rw [hsub, Polynomial.resultant_add_mul_left (f := f₁ - f₀) (g := f₀) (p := Polynomial.C 1)
      (m := r + 1) (n := r + 1) (by simp) hf₀_deg]
    have hdiff : f₁ - f₀ = Polynomial.C μ * (Polynomial.X ^ (r + 1) - 1) := by
      simp only [f₁, f₀]; ring
    rw [hdiff, X_pow_sub_one_eq_prod_fin (by omega : 1 ≤ r + 1), Polynomial.resultant_C_mul_left]
    congr 1
    let u : Fin (r + 1) → Polynomial ℂ := fun j ↦
      Polynomial.X - Polynomial.C
        (Complex.exp (2 * Real.pi * Complex.I / ((r + 1 : ℕ) : ℂ)) ^ (j : ℕ))
    have hlead : (∏ j : Fin (r + 1), (u j).leadingCoeff) ≠ 0 := by
      have h1 : ∀ j : Fin (r + 1), (u j).leadingCoeff = 1 :=
        fun j ↦ Polynomial.monic_X_sub_C _
      simp [h1]
    have hdeg_prod : (∏ j : Fin (r + 1), u j).natDegree = r + 1 := by
      rw [← X_pow_sub_one_eq_prod_fin (by omega : 1 ≤ r + 1), ← Polynomial.C_1]
      exact Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
    have hprod_res := Polynomial.resultant_prod_left Finset.univ u f₀ (r + 1) hlead hf₀_deg
    rw [hdeg_prod] at hprod_res
    rw [hprod_res]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have huj_deg : (u j).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    dsimp only [u]
    rw [huj_deg, Polynomial.resultant_X_sub_C_left f₀ (r + 1) _ hf₀_deg]
    simp only [f₀, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    rw [add_comm 1 _]

/-- Sharpness witness at dimension `n = 1` (`2 ≤ k`): the characteristic polynomial of
`allOnesTensor k (Fin 1)` equals `X - 1`. -/
theorem charPoly_allOnesTensor_fin_one {k : ℕ} (hk : 2 ≤ k) :
    (allOnesTensor k (Fin 1) : Hypermatrix k (Fin 1) ℂ).charPoly hk = Polynomial.X - 1 := by
  rw [charPoly_def, resultantDet_fin_eq_hyperdet hk, hyperdet_one_dim hk]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, allOnesTensor_apply, map_one]
  rw [unitTensor_def, diagonalTensor_const (by omega : 0 < k), mul_one]

/-- Sharpness witness showing `2 ≤ n` is necessary for `0` to be an eigenvalue of
`allOnesTensor k (Fin n)`. -/
theorem not_isRoot_zero_charPoly_allOnesTensor_fin_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ ((allOnesTensor k (Fin 1) : Hypermatrix k (Fin 1) ℂ).charPoly hk).IsRoot 0 := by
  rw [charPoly_allOnesTensor_fin_one hk, Polynomial.IsRoot, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-- Sharpness witness separating the characteristic polynomial of `allOnesTensor 3 (Fin 2)` from
that of `unitTensor 3 (Fin 2)`. -/
theorem charPoly_unitTensor_fin_two_ne_charPoly_allOnesTensor :
    (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℂ).charPoly (by decide) ≠
      (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℂ).charPoly (by decide) := by
  intro heq
  have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) heq
  rw [eval_charPoly, zero_smul, zero_sub] at h0
  rw [show (-unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℂ) =
    (-1 : ℂ) • unitTensor 3 (Fin 2) by
      funext m
      rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul],
    resultantDet_smul (by decide), resultantDet_unitTensor (by decide)] at h0
  rw [charPoly_allOnesTensor_fin_two (by decide)] at h0
  norm_num at h0

end BaseCasesAndWitnesses

/-! ### 3. Unconditional Cooper–Dutle characteristic polynomial proof -/

section CooperDutleProof

private lemma contractPoly_allOnesTensor {k n : ℕ} {R : Type*} [CommRing R] (hk : 1 ≤ k)
    (i : Fin n) :
    contractPoly (Equiv.refl (Fin n))
        (allOnesTensor k (Fin n) : Hypermatrix k (Fin n) R) i =
      (∑ j : Fin n, MvPolynomial.X j) ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, contractPoly_apply_succ]
  simp only [allOnesTensor_apply, map_one, one_mul, Equiv.refl_apply]
  simpa [Fintype.piFinset_univ] using
    (Fintype.prod_sum fun (_ : Fin r) (j : Fin n) ↦
      (MvPolynomial.X j : MvPolynomial (Fin n) R)).symm

private noncomputable def allOnesParamForm (m r : ℕ) (i : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℂ) :=
  MvPolynomial.C (MvPolynomial.X i ^ r) * MvPolynomial.X i ^ r -
    (∑ j : Fin (m + 1), MvPolynomial.X j) ^ r

private lemma isHomogeneous_allOnesParamForm (m r : ℕ) (i : Fin (m + 1)) :
    (allOnesParamForm m r i).IsHomogeneous r := by
  let S := MvPolynomial (Fin (m + 1)) ℂ
  have hX : ∀ j : Fin (m + 1),
      (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) S).IsHomogeneous 1 :=
    fun j ↦ MvPolynomial.isHomogeneous_X S j
  have h1 :
      (MvPolynomial.C (MvPolynomial.X i ^ r : S) *
        (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) S) ^ r).IsHomogeneous r := by
    simpa [smul_eq_mul] using ((hX i).pow r).C_mul (MvPolynomial.X i ^ r : S)
  have h2 :
      ((∑ j : Fin (m + 1),
        (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) S)) ^ r).IsHomogeneous r := by
    simpa [one_mul] using (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ hX j).pow r
  exact h1.sub h2

private noncomputable def allOnesParamRes (m r : ℕ) (hr : 1 ≤ r) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r) (fun _ ↦ hr)
    (allOnesParamForm m r)

private noncomputable def allOnesParamProd (m r : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  ∏ g : Fin (m + 1) → Fin r,
    ((∏ i : Fin (m + 1), MvPolynomial.X i) -
      ∑ j : Fin (m + 1),
        MvPolynomial.C (ζ ^ (g j : ℕ)) * ∏ i ∈ Finset.univ.erase j, MvPolynomial.X i)

private noncomputable def qLead (m r : ℕ) (g : Fin (m + 1) → Fin r) : MvPolynomial (Fin m) ℂ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  (∏ a : Fin m, MvPolynomial.X a) -
    ∑ a₀ : Fin m,
      MvPolynomial.C (ζ ^ (g a₀.succ : ℕ)) * ∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a

private noncomputable def qConst (m r : ℕ) (g : Fin (m + 1) → Fin r) : MvPolynomial (Fin m) ℂ :=
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  MvPolynomial.C (ζ ^ (g 0 : ℕ)) * ∏ a : Fin m, MvPolynomial.X a

private lemma finSuccEquiv_allOnesParamProd (m r : ℕ) :
    MvPolynomial.finSuccEquiv ℂ m (allOnesParamProd m r) =
      ∏ g : Fin (m + 1) → Fin r,
        (Polynomial.C (qLead m r g) * Polynomial.X - Polynomial.C (qConst m r g)) := by
  let e₀ := MvPolynomial.finSuccEquiv ℂ m
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have he₀_C : ∀ c : ℂ,
      e₀ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
  change e₀ (allOnesParamProd m r) = _
  dsimp only [allOnesParamProd]
  rw [map_prod]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  rw [map_sub, map_prod, Fin.prod_univ_succ]
  dsimp only [e₀]
  simp_rw [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  have hhead : (∏ a : Fin m, Polynomial.C (MvPolynomial.X a : MvPolynomial (Fin m) ℂ)) =
      Polynomial.C (∏ a : Fin m, MvPolynomial.X a) := (map_prod Polynomial.C _ _).symm
  rw [hhead, map_sum, Fin.sum_univ_succ]
  have herase0 :
      (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
        (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ)) =
        ∏ a : Fin m, MvPolynomial.X a.succ := by
    symm
    exact Finset.prod_bij (fun a _ ↦ a.succ)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero a, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
      (fun i hi ↦ let ⟨a, ha⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hi).1
        ⟨a, Finset.mem_univ _, ha⟩)
      (fun _ _ ↦ rfl)
  have herase_succ : ∀ a₀ : Fin m,
      (∏ i ∈ Finset.univ.erase a₀.succ,
        (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ)) =
        MvPolynomial.X 0 * ∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a.succ := fun a₀ ↦ by
    have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase a₀.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero a₀).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0mem]
    congr 1
    symm
    refine Finset.prod_bij (fun a _ ↦ a.succ) (fun a ha ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase, Finset.mem_erase]
      exact ⟨Fin.succ_ne_zero a, Fin.succ_inj.ne.mpr (Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩
    · rw [Finset.mem_erase, Finset.mem_erase] at hi
      obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hi.1
      exact ⟨a, Finset.mem_erase.mpr ⟨fun h0 ↦ hi.2.1 (by rw [← ha, h0]), Finset.mem_univ _⟩, ha⟩
  have hterm0 :
      e₀ (MvPolynomial.C (ζ ^ (g 0 : ℕ)) *
          ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), MvPolynomial.X i) =
        Polynomial.C (qConst m r g) := by
    rw [herase0, map_mul, he₀_C, map_prod]
    dsimp only [e₀]
    simp_rw [MvPolynomial.finSuccEquiv_X_succ]
    rw [← map_prod Polynomial.C, ← map_mul]
    rfl
  have htermsucc : ∀ a₀ : Fin m,
      MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C (ζ ^ (g a₀.succ : ℕ)) *
          ∏ i ∈ Finset.univ.erase a₀.succ, MvPolynomial.X i) =
        Polynomial.C (MvPolynomial.C (ζ ^ (g a₀.succ : ℕ)) *
          ∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a) * Polynomial.X := fun a₀ ↦ by
    change e₀ _ = _
    rw [herase_succ a₀, map_mul, map_mul, he₀_C]
    dsimp only [e₀]
    rw [MvPolynomial.finSuccEquiv_X_zero, map_prod]
    simp_rw [MvPolynomial.finSuccEquiv_X_succ]
    rw [← map_prod Polynomial.C, mul_comm Polynomial.X, ← mul_assoc, ← map_mul]
  rw [hterm0, Finset.sum_congr rfl fun a₀ _ ↦ htermsucc a₀, ← Finset.sum_mul,
    ← map_sum Polynomial.C]
  dsimp only [qLead]
  rw [map_sub Polynomial.C]
  ring

private noncomputable def multilinMon (m : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

private noncomputable def multilinErase (m : ℕ) (a₀ : Fin m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a ↦ if a = a₀ then 0 else 1)

private lemma multilinMon_ne_multilinErase (m : ℕ) (a₀ : Fin m) :
    multilinMon m ≠ multilinErase m a₀ := by
  intro h
  have := congrArg (fun f : Fin m →₀ ℕ ↦ f a₀) h
  simp [multilinMon, multilinErase] at this

private lemma multilinErase_inj (m : ℕ) : Function.Injective (multilinErase m) := by
  intro a b h
  by_contra hne
  have := congrArg (fun f : Fin m →₀ ℕ ↦ f a) h
  simp [multilinErase, hne] at this

private lemma prod_X_eq_monomial (m : ℕ) :
    (∏ a : Fin m, (MvPolynomial.X a : MvPolynomial (Fin m) ℂ)) =
      MvPolynomial.monomial (multilinMon m) 1 := by
  simp_rw [MvPolynomial.X]
  rw [← MvPolynomial.monomial_sum_one]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℂ)) (Finsupp.ext fun a ↦ ?_)
  simp [multilinMon]

private lemma prod_erase_X_eq_monomial (m : ℕ) (a₀ : Fin m) :
    (∏ a ∈ Finset.univ.erase a₀, (MvPolynomial.X a : MvPolynomial (Fin m) ℂ)) =
      MvPolynomial.monomial (multilinErase m a₀) 1 := by
  simp_rw [MvPolynomial.X]
  rw [← MvPolynomial.monomial_sum_one]
  refine congrArg (fun s ↦ MvPolynomial.monomial s (1 : ℂ)) (Finsupp.ext fun a ↦ ?_)
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [Finsupp.single_apply, multilinErase, Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases ha : a = a₀
  · subst ha
    simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hx).1
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa.symm]
    · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) hmem

private lemma coeff_multilinMon_qLead (m r : ℕ) (g : Fin (m + 1) → Fin r) :
    (qLead m r g).coeff (multilinMon m) = 1 := by
  dsimp only [qLead]
  rw [AddMonoidAlgebra.coeff_sub_apply, prod_X_eq_monomial, MvPolynomial.coeff_monomial]
  simp only [↓reduceIte, MvPolynomial.coeff_sum]
  have hz :
      (∑ a₀ : Fin m,
        (MvPolynomial.C (Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ (g a₀.succ : ℕ)) *
          ∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a).coeff (multilinMon m)) = 0 := by
    refine Finset.sum_eq_zero fun a₀ _ ↦ ?_
    rw [prod_erase_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h (multilinMon_ne_multilinErase m a₀), mul_zero]
  rw [hz, sub_zero]

private lemma coeff_multilinErase_qLead (m r : ℕ) (g : Fin (m + 1) → Fin r) (a₀ : Fin m) :
    (qLead m r g).coeff (multilinErase m a₀) =
      -(Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ (g a₀.succ : ℕ)) := by
  dsimp only [qLead]
  rw [AddMonoidAlgebra.coeff_sub_apply, prod_X_eq_monomial, MvPolynomial.coeff_monomial,
    ite_eq_right_iff.mpr fun h ↦ absurd h (multilinMon_ne_multilinErase m a₀).symm, zero_sub,
    MvPolynomial.coeff_sum]
  congr 1
  rw [Finset.sum_eq_single a₀]
  · rw [prod_erase_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    simp
  · intro b _ hba
    rw [prod_erase_X_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd (multilinErase_inj m h.symm) hba, mul_zero]
  · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀

private lemma qLead_ne_zero (m r : ℕ) (g : Fin (m + 1) → Fin r) : qLead m r g ≠ 0 := by
  intro h0
  have h1 := coeff_multilinMon_qLead m r g
  rw [h0, AddMonoidAlgebra.coeff_zero] at h1
  exact zero_ne_one h1

private lemma qConst_ne_zero (m r : ℕ) (g : Fin (m + 1) → Fin r) : qConst m r g ≠ 0 := by
  dsimp only [qConst]
  rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  exact MvPolynomial.monomial_eq_zero.not.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))

private lemma qConst_qLead_inj (m r : ℕ) (hr : 1 ≤ r) :
    ∀ g h : Fin (m + 1) → Fin r,
      qConst m r g * qLead m r h = qConst m r h * qLead m r g → g = h := by
  intro g h heq
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r (by omega)
  let P : MvPolynomial (Fin m) ℂ := ∏ a : Fin m, MvPolynomial.X a
  have hP_ne : P ≠ 0 := by
    rw [show P = MvPolynomial.monomial (multilinMon m) 1 from prod_X_eq_monomial m]
    exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hmul :
      MvPolynomial.C (ζ ^ (g 0 : ℕ)) * qLead m r h * P =
        MvPolynomial.C (ζ ^ (h 0 : ℕ)) * qLead m r g * P := by
    calc MvPolynomial.C (ζ ^ (g 0 : ℕ)) * qLead m r h * P
        = qConst m r g * qLead m r h := by dsimp only [qConst, P]; ring
      _ = qConst m r h * qLead m r g := heq
      _ = MvPolynomial.C (ζ ^ (h 0 : ℕ)) * qLead m r g * P := by
          dsimp only [qConst, P]; ring
  have hcancel := mul_right_cancel₀ hP_ne hmul
  have h0_pow : ζ ^ (g 0 : ℕ) = ζ ^ (h 0 : ℕ) := by
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℂ ↦ p.coeff (multilinMon m)) hcancel
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_multilinMon_qLead,
      coeff_multilinMon_qLead, mul_one, mul_one] at hc
    exact hc
  have hg0 : g 0 = h 0 := Fin.ext (hζ.pow_inj (g 0).isLt (h 0).isLt h0_pow)
  rw [hg0] at hcancel
  have hC_ne : MvPolynomial.C (ζ ^ (h 0 : ℕ)) ≠ (0 : MvPolynomial (Fin m) ℂ) :=
    MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hqLead : qLead m r h = qLead m r g := mul_left_cancel₀ hC_ne hcancel
  funext i
  refine Fin.cases hg0 (fun a₀ ↦ ?_) i
  have hc := congrArg (fun p : MvPolynomial (Fin m) ℂ ↦ p.coeff (multilinErase m a₀)) hqLead
  rw [coeff_multilinErase_qLead, coeff_multilinErase_qLead, neg_inj] at hc
  exact Fin.ext (hζ.pow_inj (h a₀.succ).isLt (g a₀.succ).isLt hc).symm

private lemma natDegree_finSuccEquiv_allOnesParamRes (m r : ℕ) (hr : 1 ≤ r) :
    (MvPolynomial.finSuccEquiv ℂ m (allOnesParamRes m r hr)).natDegree ≤ r ^ (m + 1) := by
  let S := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let e₀ : S ≃ₐ[ℂ] Polynomial B := MvPolynomial.finSuccEquiv ℂ m
  let P_Z := PaperLib.MvPolynomial.univResultant (Nat.succ_pos m) (d := fun _ : Fin (m + 1) ↦ r)
    (fun _ ↦ hr)
  let F := allOnesParamForm m r
  let ψ :
      MvPolynomial (PaperLib.MvPolynomial.ResultantVar (m + 1) (fun _ ↦ r)) ℤ →+* Polynomial B :=
    e₀.toRingHom.comp
      ((PaperLib.MvPolynomial.evalResultantCoeffs (d := fun _ ↦ r) F).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom S)))
  have hres_eq : e₀ (allOnesParamRes m r hr) = ψ P_Z := by
    dsimp only [allOnesParamRes, PaperLib.MvPolynomial.multivariateResultant_def]; rfl
  rw [hres_eq]
  conv_lhs => rw [P_Z.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  have h_coeff : (ψ (MvPolynomial.C (P_Z.coeff s))).natDegree = 0 := by
    have heq : ψ (MvPolynomial.C (P_Z.coeff s)) = Polynomial.C ((P_Z.coeff s : ℤ) : B) := by
      simp [ψ]
    rw [heq, Polynomial.natDegree_C]
  have h_var (v : PaperLib.MvPolynomial.ResultantVar (m + 1) (fun _ ↦ r)) :
      (ψ (MvPolynomial.X v)).natDegree ≤ r * PaperLib.MvPolynomial.resultantRowWeight 0 v := by
    have hψv : ψ (MvPolynomial.X v) = e₀ ((F v.1).coeff v.2.val) := by simp [ψ]
    rw [hψv]
    have hsum_map :
        (∑ j : Fin (m + 1), (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) S)) ^ r =
          MvPolynomial.map MvPolynomial.C
            ((∑ j : Fin (m + 1), (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) ℂ)) ^ r) := by
      simp only [map_pow, map_sum, MvPolynomial.map_X]
    have hcoeff_F :
        (F v.1).coeff v.2.val =
          (if v.2.val = Finsupp.single v.1 r then MvPolynomial.X v.1 ^ r else 0) -
            MvPolynomial.C
              (((∑ j : Fin (m + 1),
                (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) ℂ)) ^ r).coeff v.2.val) := by
      simp only [F, allOnesParamForm, AddMonoidAlgebra.coeff_sub_apply, hsum_map,
        MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      split_ifs <;> simp
    have hdeg1 :
        (e₀ (if v.2.val = Finsupp.single v.1 r then MvPolynomial.X v.1 ^ r else 0)).natDegree ≤
          r * PaperLib.MvPolynomial.resultantRowWeight 0 v := by
      rw [PaperLib.MvPolynomial.resultantRowWeight_def]
      split_ifs with hsing hv0
      · rw [hv0, mul_one, map_pow, MvPolynomial.finSuccEquiv_X_zero, Polynomial.natDegree_X_pow]
      · obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr hv0
        rw [mul_zero, ← ha, map_pow, MvPolynomial.finSuccEquiv_X_succ, ← map_pow,
          Polynomial.natDegree_C]
      · simp
      · simp
    have hdeg2 :
        (e₀ (MvPolynomial.C
          (((∑ j : Fin (m + 1),
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) ℂ)) ^ r).coeff v.2.val))).natDegree =
          0 := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq, Polynomial.natDegree_C]
    rw [hcoeff_F, map_sub]
    exact (Polynomial.natDegree_sub_le _ _).trans (by rw [hdeg2]; simpa using hdeg1)
  have hmon : ψ (MvPolynomial.monomial s (P_Z.coeff s)) =
      ψ (MvPolynomial.C (P_Z.coeff s)) * ∏ v ∈ s.support, (ψ (MvPolynomial.X v)) ^ s v := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ ↦ map_pow _ _ _
  rw [hmon]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [h_coeff, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ v ∈ s.support, ((ψ (MvPolynomial.X v)) ^ s v).natDegree
      ≤ ∑ v ∈ s.support, s v * (ψ (MvPolynomial.X v)).natDegree :=
        Finset.sum_le_sum fun v _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ v ∈ s.support, s v * (r * PaperLib.MvPolynomial.resultantRowWeight 0 v) :=
        Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left _ (h_var v)
    _ = r * ∑ v ∈ s.support, s v * PaperLib.MvPolynomial.resultantRowWeight 0 v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = r * ∏ _j ∈ Finset.univ.erase (0 : Fin (m + 1)), r := by
        congr 1
        have hw := PaperLib.MvPolynomial.isWeightedHomogeneous_row_univResultant (Nat.succ_pos m)
          (d := fun _ ↦ r) (fun _ ↦ hr) 0 (MvPolynomial.mem_support_iff.mp hs)
        simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    _ = r ^ (m + 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, ← pow_succ']

private lemma isRoot_finSuccEquiv_allOnesParamRes (m r : ℕ) (hr : 1 ≤ r)
    (g : Fin (m + 1) → Fin r) :
    let ι := algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
    ((MvPolynomial.finSuccEquiv ℂ m (allOnesParamRes m r hr)).map ι).IsRoot
      (ι (qConst m r g) / ι (qLead m r g)) := by
  let B := MvPolynomial (Fin m) ℂ
  let L := FractionRing B
  let K := AlgebraicClosure L
  let ι : B →+* L := algebraMap B L
  let κ : L →+* K := algebraMap L K
  let e₀ := MvPolynomial.finSuccEquiv ℂ m
  let α : L := ι (qConst m r g) / ι (qLead m r g)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ : ζ ^ r = 1 := (Complex.isPrimitiveRoot_exp r (by omega)).pow_eq_one
  have hι_inj : Function.Injective ι := IsFractionRing.injective B L
  have hκ_inj : Function.Injective κ := RingHom.injective κ
  have hqL_ne : ι (qLead m r g) ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (qLead_ne_zero m r g)
  have hqC_ne : ι (qConst m r g) ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (qConst_ne_zero m r g)
  have hα_ne : α ≠ 0 := div_ne_zero hqC_ne hqL_ne
  rw [Polynomial.IsRoot, ← hκ_inj.eq_iff, map_zero]
  let ev_g : Polynomial B →+* L := (Polynomial.evalRingHom α).comp (Polynomial.mapRingHom ι)
  let φ_g : MvPolynomial (Fin (m + 1)) ℂ →+* K := κ.comp (ev_g.comp e₀.toRingHom)
  change φ_g (allOnesParamRes m r hr) = 0
  dsimp only [allOnesParamRes]
  rw [PaperLib.MvPolynomial.map_multivariateResultant,
    PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff (Nat.succ_pos m) (fun _ ↦ hr)
      (fun i ↦ (isHomogeneous_allOnesParamForm m r i).map φ_g)]
  let s_g : Fin (m + 1) → K := Fin.cases (κ α) (fun a ↦ κ (ι (MvPolynomial.X a)))
  have hφ_X : ∀ i : Fin (m + 1), φ_g (MvPolynomial.X i) = s_g i := fun i ↦ by
    refine Fin.cases ?_ (fun a ↦ ?_) i <;>
      simp [φ_g, ev_g, e₀, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ, s_g]
  have hs_ne : ∀ i : Fin (m + 1), s_g i ≠ 0 := fun i ↦ by
    refine Fin.cases (hκ_inj.ne_iff' (map_zero κ) |>.mpr hα_ne) (fun a ↦ ?_) i
    exact hκ_inj.ne_iff' (map_zero κ) |>.mpr
      (hι_inj.ne_iff' (map_zero ι) |>.mpr (MvPolynomial.X_ne_zero a))
  let ψℂ : ℂ →+* K := κ.comp (ι.comp MvPolynomial.C)
  let x : Fin (m + 1) → K := fun i ↦ ψℂ (ζ ^ (g i : ℕ)) / s_g i
  refine ⟨x, fun hx0 ↦ ?_, fun i ↦ ?_⟩
  · have hnum : ψℂ (ζ ^ (g 0 : ℕ)) ≠ 0 :=
      hκ_inj.ne_iff' (map_zero κ) |>.mpr (hι_inj.ne_iff' (map_zero ι) |>.mpr
        (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))))
    exact div_ne_zero hnum (hs_ne 0) (congrFun hx0 0)
  · have hsum_L :
        ι (MvPolynomial.C (ζ ^ (g 0 : ℕ))) / α +
          ∑ a₀ : Fin m, ι (MvPolynomial.C (ζ ^ (g a₀.succ : ℕ))) / ι (MvPolynomial.X a₀) = 1 := by
      let Pprod : B := ∏ a : Fin m, MvPolynomial.X a
      have hP_ne : ι Pprod ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (by
        rw [show Pprod = MvPolynomial.monomial (multilinMon m) 1 from prod_X_eq_monomial m]
        exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero)
      have hdiv_lead :
          ι (qLead m r g) / ι Pprod =
            1 - ∑ a₀ : Fin m,
              ι (MvPolynomial.C (ζ ^ (g a₀.succ : ℕ))) / ι (MvPolynomial.X a₀) := by
        dsimp only [qLead]
        rw [map_sub, sub_div, div_self hP_ne, map_sum, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
        have hXa₀ : ι (MvPolynomial.X a₀) ≠ 0 :=
          hι_inj.ne_iff' (map_zero ι) |>.mpr (MvPolynomial.X_ne_zero a₀)
        have hP_split : Pprod = MvPolynomial.X a₀ * ∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)).symm
        have hιP : ι Pprod = ι (MvPolynomial.X a₀) *
            ι (∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a) := by
          rw [← map_mul, ← hP_split]
        have h_er_ne : ι (∏ a ∈ Finset.univ.erase a₀, MvPolynomial.X a) ≠ 0 := fun h0 ↦
          hP_ne (by rw [hιP, h0, mul_zero])
        dsimp only [ζ]
        rw [map_mul, hιP]
        field_simp [hXa₀, h_er_ne]
      have h_head : ι (MvPolynomial.C (ζ ^ (g 0 : ℕ))) / α = ι (qLead m r g) / ι Pprod := by
        have hC0 : ι (MvPolynomial.C (ζ ^ (g 0 : ℕ))) ≠ 0 :=
          hι_inj.ne_iff' (map_zero ι) |>.mpr
            (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _)))
        have hqC : ι (qConst m r g) = ι (MvPolynomial.C (ζ ^ (g 0 : ℕ))) * ι Pprod := by
          dsimp only [qConst, Pprod, ζ]; rw [map_mul]
        dsimp only [α]
        rw [hqC]
        field_simp [hC0, hP_ne, hqL_ne]
      rw [h_head, hdiv_lead, sub_add_cancel]
    have hsum_x : (∑ j : Fin (m + 1), x j) = 1 := by
      have hκ_sum := congrArg κ hsum_L
      rw [map_add, map_sum, map_one] at hκ_sum
      simp_rw [map_div₀] at hκ_sum
      rw [Fin.sum_univ_succ]
      simpa [x, ψℂ, s_g] using hκ_sum
    dsimp only [allOnesParamForm]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, map_sum, hφ_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hsum_x, one_pow, ← mul_pow, show s_g i * x i = ψℂ (ζ ^ (g i : ℕ)) by
      dsimp only [x]; exact mul_div_cancel₀ _ (hs_ne i), ← map_pow, ← pow_mul, mul_comm (g i : ℕ),
      pow_mul, hζ, one_pow, map_one, sub_self]

private lemma coeff_zero_finSuccEquiv_eq (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℂ) :
    (MvPolynomial.finSuccEquiv ℂ m p).coeff 0 =
      MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X) p := by
  let B := MvPolynomial (Fin m) ℂ
  let e₀ := MvPolynomial.finSuccEquiv ℂ m
  let ev₀ : MvPolynomial (Fin (m + 1)) ℂ →+* B :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
  have hev : (Polynomial.evalRingHom (0 : B)).comp e₀.toRingHom = ev₀ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have he₀C : e₀ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
          MvPolynomial.algebraMap_eq]
      simp [e₀, ev₀, he₀C]
    · intro i
      refine Fin.cases ?_ (fun a ↦ ?_) i <;>
        simp [e₀, ev₀, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  exact (Polynomial.coeff_zero_eq_eval_zero (e₀ p)).trans (RingHom.congr_fun hev p)

private lemma coeff_zero_finSuccEquiv_allOnesParamProd (m r : ℕ) (hr : 1 ≤ r) :
    (MvPolynomial.finSuccEquiv ℂ m (allOnesParamProd m r)).coeff 0 =
      (-1 : MvPolynomial (Fin m) ℂ) ^ (r ^ m) *
        (∏ a : Fin m, MvPolynomial.X a) ^ (r ^ (m + 1)) := by
  let B := MvPolynomial (Fin m) ℂ
  let ev₀ : MvPolynomial (Fin (m + 1)) ℂ →+* B :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
  rw [coeff_zero_finSuccEquiv_eq]
  change ev₀ (allOnesParamProd m r) = _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hprod_eval :
      ev₀ (allOnesParamProd m r) =
        ∏ g : Fin (m + 1) → Fin r,
          (MvPolynomial.C (-(ζ ^ (g 0 : ℕ))) * ∏ a : Fin m, MvPolynomial.X a) := by
    dsimp only [allOnesParamProd]
    rw [map_prod]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [map_sub, map_prod, Fin.prod_univ_succ]
    have h0 : ev₀ (MvPolynomial.X 0) = 0 := by simp [ev₀]
    rw [h0, zero_mul, zero_sub, map_sum, Fin.sum_univ_succ]
    have htail0 :
        (∑ a₀ : Fin m,
          ev₀ (MvPolynomial.C (ζ ^ (g a₀.succ : ℕ)) *
            ∏ i ∈ Finset.univ.erase a₀.succ, MvPolynomial.X i)) = 0 :=
      Finset.sum_eq_zero fun a₀ _ ↦ by
        have h0mem : (0 : Fin (m + 1)) ∈ Finset.univ.erase a₀.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero a₀).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0mem, map_mul, map_mul, h0, zero_mul, mul_zero]
    rw [htail0, add_zero, map_mul, show ev₀ (MvPolynomial.C (ζ ^ (g 0 : ℕ))) =
      MvPolynomial.C (ζ ^ (g 0 : ℕ)) by simp [ev₀]]
    have herase0 :
        ev₀ (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), MvPolynomial.X i) =
          ∏ a : Fin m, MvPolynomial.X a := by
      rw [map_prod]
      symm
      exact Finset.prod_bij (fun a _ ↦ a.succ)
        (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero a, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)
        (fun i hi ↦ let ⟨a, ha⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hi).1
          ⟨a, Finset.mem_univ _, ha⟩)
        (fun a _ ↦ by simp [ev₀])
    rw [herase0, map_neg, neg_mul]
  rw [hprod_eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  congr 1
  let splitEquiv : Fin r × (Fin m → Fin r) ≃ (Fin (m + 1) → Fin r) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun g ↦ (g 0, fun a ↦ g a.succ)
      left_inv := fun _ ↦ Prod.ext rfl rfl
      right_inv := fun g ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  rw [← Fintype.prod_equiv splitEquiv (fun p ↦ MvPolynomial.C (-(ζ ^ (p.1 : ℕ))))
    (fun g ↦ MvPolynomial.C (-(ζ ^ (g 0 : ℕ)))) (fun _ ↦ rfl), Fintype.prod_prod_type]
  have hinner : (∏ c : Fin r, (MvPolynomial.C (-(ζ ^ (c : ℕ))) : B)) = -1 := by
    rw [← map_prod, ← map_one (MvPolynomial.C : ℂ →+* B), ← map_neg]
    congr 1
    have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) (X_pow_sub_one_eq_prod_fin hr)
    simpa [Polynomial.eval_prod, zero_pow (by omega : r ≠ 0)] using h0.symm
  rw [Finset.prod_comm]
  simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma coeff_zero_finSuccEquiv_allOnesParamRes (m r : ℕ) (hr : 1 ≤ r) :
    (MvPolynomial.finSuccEquiv ℂ m (allOnesParamRes m r hr)).coeff 0 =
      (-1 : MvPolynomial (Fin m) ℂ) ^ (r ^ m) *
        (∏ a : Fin m, MvPolynomial.X a) ^ (r ^ (m + 1)) := by
  let B := MvPolynomial (Fin m) ℂ
  let ev₀ : MvPolynomial (Fin (m + 1)) ℂ →+* B :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 0 MvPolynomial.X)
  rw [coeff_zero_finSuccEquiv_eq]
  change ev₀ (allOnesParamRes m r hr) = _
  dsimp only [allOnesParamRes]
  rw [PaperLib.MvPolynomial.map_multivariateResultant]
  let Ssum : MvPolynomial (Fin (m + 1)) B := (∑ j : Fin (m + 1), MvPolynomial.X j) ^ r
  let F₁ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) B :=
    fun i ↦ MvPolynomial.map ev₀ (allOnesParamForm m r i)
  have hF₁_0 : F₁ 0 = MvPolynomial.C (-1 : B) * Ssum := by
    simp [F₁, allOnesParamForm, ev₀, Ssum, zero_pow (by omega : r ≠ 0)]
  have hF₁_succ : ∀ a : Fin m,
      F₁ a.succ = MvPolynomial.C (MvPolynomial.X a ^ r) * MvPolynomial.X a.succ ^ r - Ssum :=
    fun a ↦ by simp [F₁, allOnesParamForm, ev₀, Ssum]
  let F₂ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) B := Function.update F₁ 0 Ssum
  have h_row0 :
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r)
          (fun _ ↦ hr) F₁ =
        (-1 : B) ^ (r ^ m) *
          PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r)
            (fun _ ↦ hr) F₂ := by
    have hupd : Function.update F₂ 0 (MvPolynomial.C (-1 : B) * F₂ 0) = F₁ := by
      ext i; by_cases hi : i = 0 <;> simp [F₂, hi, hF₁_0]
    rw [← hupd, PaperLib.MvPolynomial.multivariateResultant_smul_single]
    congr 1
    simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (m + 1)))]
  have h_elim : ∀ s : Finset (Fin m),
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r) (fun _ ↦ hr)
          (fun i ↦ if h : i = 0 then Ssum else
            if i.pred h ∈ s then
              MvPolynomial.C (MvPolynomial.X (i.pred h) ^ r) * MvPolynomial.X i ^ r
            else F₁ i) =
        PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r)
          (fun _ ↦ hr) F₂ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      congr 1; funext i; by_cases hi : i = 0 <;> simp [F₂, hi]
    | insert a t ha ih =>
      let G : Fin (m + 1) → MvPolynomial (Fin (m + 1)) B := fun i ↦
        if h : i = 0 then Ssum else
          if i.pred h ∈ t then MvPolynomial.C (MvPolynomial.X (i.pred h) ^ r) * MvPolynomial.X i ^ r
          else F₁ i
      have hupd : Function.update G a.succ (G a.succ + MvPolynomial.C 1 * G 0) =
          (fun i ↦ if h : i = 0 then Ssum else
            if i.pred h ∈ insert a t then
              MvPolynomial.C (MvPolynomial.X (i.pred h) ^ r) * MvPolynomial.X i ^ r
            else F₁ i) := by
        funext i
        by_cases hi : i = a.succ
        · subst hi
          simp only [Function.update_self, G, Fin.succ_ne_zero a, ↓reduceDIte, Fin.pred_succ, ha,
            ↓reduceIte, Finset.mem_insert_self, map_one, one_mul, hF₁_succ a, sub_add_cancel]
        · rw [Function.update_of_ne hi]
          by_cases h0 : i = 0
          · simp [G, h0]
          · have hpred : i.pred h0 ≠ a := fun h ↦ hi (by rw [← h, Fin.succ_pred])
            simp [G, h0, hpred]
      rw [← hupd, PaperLib.MvPolynomial.multivariateResultant_rowAdd (Nat.succ_pos m) (fun _ ↦ hr) G
        (Fin.succ_ne_zero a) rfl 1]
      exact ih
  let F_diag : Fin (m + 1) → MvPolynomial (Fin (m + 1)) B :=
    Fin.cases Ssum (fun a ↦ MvPolynomial.X a.succ ^ r)
  let c : Fin (m + 1) → B := Fin.cases 1 (fun a ↦ MvPolynomial.X a ^ r)
  have h_all :
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r)
          (fun _ ↦ hr) F₂ =
        (∏ a : Fin m, MvPolynomial.X a) ^ (r ^ (m + 1)) *
          PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r) (fun _ ↦ hr)
            F_diag := by
    have hsc : (fun i ↦ MvPolynomial.C (c i) * F_diag i) =
        (fun i ↦ if h : i = 0 then Ssum else
          if i.pred h ∈ (Finset.univ : Finset (Fin m)) then
            MvPolynomial.C (MvPolynomial.X (i.pred h) ^ r) * MvPolynomial.X i ^ r
          else F₁ i) := by
      funext i
      refine Fin.cases (by simp [c, F_diag]) (fun a ↦ by simp [c, F_diag, Fin.succ_ne_zero a]) i
    rw [← h_elim Finset.univ, ← hsc, PaperLib.MvPolynomial.multivariateResultant_smul]
    congr 1
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.succ_sub_one]
    rw [Fin.prod_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, one_pow, one_mul, Finset.prod_pow, ← pow_mul]
    congr 1
    exact (pow_succ' r m).symm
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) B :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if i = j then 1 else 0)
  have hM_det : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij ↦ by
      have hi0 : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
      have hne : i ≠ j := Fin.ne_of_gt hij
      simp [M, hi0, hne]]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = 0 <;> simp [M, hi]
  have haeval_M :
      (fun i ↦ MvPolynomial.linearSubst M (F_diag i)) =
        fun i : Fin (m + 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) B) ^ r := by
    have hl0 : MvPolynomial.linearSubst M (MvPolynomial.X 0) =
        MvPolynomial.X 0 - ∑ a : Fin m, MvPolynomial.X a.succ := by
      rw [MvPolynomial.linearSubst_X, Fin.sum_univ_succ]
      simp [M, Fin.succ_ne_zero, sub_eq_add_neg, Finset.sum_neg_distrib]
    have hla (a : Fin m) :
        MvPolynomial.linearSubst M (MvPolynomial.X a.succ) = MvPolynomial.X a.succ := by
      rw [MvPolynomial.linearSubst_X, Finset.sum_eq_single a.succ]
      · simp [M, Fin.succ_ne_zero a]
      · intro j _ hja; simp [M, Fin.succ_ne_zero a, hja.symm]
      · intro ha'; exact absurd (Finset.mem_univ _) ha'
    have h0 : MvPolynomial.linearSubst M (F_diag 0) =
        (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) B) ^ r := by
      dsimp only [F_diag, Fin.cases_zero, Ssum]
      rw [map_pow, map_sum, Fin.sum_univ_succ]
      simp only [hl0, hla, sub_add_cancel]
    have ha (a : Fin m) :
        MvPolynomial.linearSubst M (F_diag a.succ) =
          (MvPolynomial.X a.succ : MvPolynomial (Fin (m + 1)) B) ^ r := by
      change MvPolynomial.linearSubst M (MvPolynomial.X a.succ ^ r) = _
      rw [map_pow, hla]
    funext i
    exact Fin.cases h0 ha i
  have h_diag :
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r) (fun _ ↦ hr)
        F_diag = 1 := by
    have hlin := PaperLib.MvPolynomial.multivariateResultant_linearSubst (Nat.succ_pos m)
      (d := fun _ ↦ r) (fun _ ↦ hr) M F_diag
    rw [haeval_M, PaperLib.MvPolynomial.multivariateResultant_X_pow, hM_det, one_pow,
      one_mul] at hlin
    exact hlin.symm
  rw [h_row0, h_all, h_diag, mul_one]

private lemma allOnesParamRes_eq_prod (m r : ℕ) (hr : 1 ≤ r) :
    allOnesParamRes m r hr = allOnesParamProd m r := by
  let B := MvPolynomial (Fin m) ℂ
  let L := FractionRing B
  let ι : B →+* L := algebraMap B L
  let e₀ := MvPolynomial.finSuccEquiv ℂ m
  have hι_inj : Function.Injective ι := IsFractionRing.injective B L
  let pR : Polynomial B := e₀ (allOnesParamRes m r hr)
  let pQ : Polynomial B := e₀ (allOnesParamProd m r)
  let pR_L : Polynomial L := pR.map ι
  let pQ_L : Polynomial L := pQ.map ι
  let α : (Fin (m + 1) → Fin r) → L := fun g ↦ ι (qConst m r g) / ι (qLead m r g)
  have hα_inj : Function.Injective α := fun g h heq ↦ by
    have hqLg : ι (qLead m r g) ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (qLead_ne_zero m r g)
    have hqLh : ι (qLead m r h) ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (qLead_ne_zero m r h)
    exact qConst_qLead_inj m r hr g h (hι_inj (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff hqLg hqLh).mp heq))
  let divProd : Polynomial L := ∏ g : Fin (m + 1) → Fin r, (Polynomial.X - Polynomial.C (α g))
  have hdvd : divProd ∣ pR_L := Finset.prod_dvd_of_coprime
    (fun g _ h _ hne ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (hα_inj.ne hne)).isUnit)
    (fun g _ ↦ Polynomial.dvd_iff_isRoot.mpr (isRoot_finSuccEquiv_allOnesParamRes m r hr g))
  obtain ⟨w, hw⟩ := hdvd
  have hdeg_divProd : divProd.natDegree = r ^ (m + 1) := by
    rw [Polynomial.natDegree_prod _ _ fun g _ ↦ Polynomial.X_sub_C_ne_zero _]
    simp [Finset.card_univ, Fintype.card_fin]
  have hpR_L_c0 : pR_L.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map, coeff_zero_finSuccEquiv_allOnesParamRes m r hr]
    refine hι_inj.ne_iff' (map_zero ι) |>.mpr
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ ?_))
    rw [show (∏ a : Fin m, (MvPolynomial.X a : B)) =
      MvPolynomial.monomial (multilinMon m) 1 from prod_X_eq_monomial m]
    exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
  have hw_ne : w ≠ 0 := fun hw0 ↦ hpR_L_c0 (by rw [hw, hw0, mul_zero, Polynomial.coeff_zero])
  have hdivProd_ne : divProd ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun g _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hdeg_w : w.natDegree = 0 := by
    have hle : pR_L.natDegree ≤ r ^ (m + 1) :=
      (Polynomial.natDegree_map_le).trans (natDegree_finSuccEquiv_allOnesParamRes m r hr)
    have hmul := congrArg Polynomial.natDegree hw
    rw [Polynomial.natDegree_mul hdivProd_ne hw_ne, hdeg_divProd] at hmul
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg_w
  rw [← hc] at hw
  let L_Q : B := ∏ g : Fin (m + 1) → Fin r, qLead m r g
  have hL_Q_ne : ι L_Q ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr
    (Finset.prod_ne_zero_iff.mpr fun g _ ↦ qLead_ne_zero m r g)
  have hpQ_L : pQ_L = Polynomial.C (ι L_Q) * divProd := by
    dsimp only [pQ_L, pQ, L_Q, divProd]
    rw [finSuccEquiv_allOnesParamProd, Polynomial.map_prod, map_prod ι, map_prod Polynomial.C,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    have hqLg : ι (qLead m r g) ≠ 0 := hι_inj.ne_iff' (map_zero ι) |>.mpr (qLead_ne_zero m r g)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ hqLg]
  have hmul_eq : Polynomial.C (ι L_Q) * pR_L = Polynomial.C c * pQ_L := by rw [hw, hpQ_L]; ring
  have hc0_eq : pR_L.coeff 0 = pQ_L.coeff 0 := by
    rw [Polynomial.coeff_map, Polynomial.coeff_map,
      coeff_zero_finSuccEquiv_allOnesParamRes m r hr,
      coeff_zero_finSuccEquiv_allOnesParamProd m r hr]
  have hc_val : ι L_Q = c := by
    have h0 := congrArg (fun p : Polynomial L ↦ p.coeff 0) hmul_eq
    simp only [Polynomial.coeff_C_mul] at h0
    rw [hc0_eq] at h0
    exact mul_right_cancel₀ (by rwa [← hc0_eq]) h0
  rw [← hc_val] at hmul_eq
  exact e₀.injective (Polynomial.map_injective ι hι_inj
    (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hL_Q_ne) hmul_eq))

private lemma prod_sub_root_mul_eq_pow_sub_pow {r : ℕ} (hr : 1 ≤ r) (ν w : ℂ) :
    (∏ c : Fin r, (ν - Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ (c : ℕ) * w)) =
      ν ^ r - w ^ r := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  by_cases hw : w = 0
  · subst hw; simp [zero_pow (by omega : r ≠ 0)]
  · have hfac : (∏ c : Fin r, (ν - ζ ^ (c : ℕ) * w)) =
        w ^ r * ∏ c : Fin r, (ν / w - ζ ^ (c : ℕ)) := by
      have hterm : ∀ c : Fin r, ν - ζ ^ (c : ℕ) * w = w * (ν / w - ζ ^ (c : ℕ)) := fun c ↦ by
        field_simp [hw]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval (ν / w)) (X_pow_sub_one_eq_prod_fin hr)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    rw [hfac, ← hev, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero r hw)]

private theorem charPoly_allOnesTensor_fin {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (allOnesTensor (r + 1) (Fin (m + 1)) : Hypermatrix (r + 1) (Fin (m + 1)) ℂ).charPoly
        (by omega) =
      Polynomial.X ^ (m * r ^ m) *
        ∏ g : Fin m → Fin r,
          (Polynomial.X - Polynomial.C
            ((1 + ∑ a : Fin m,
              Complex.exp (2 * Real.pi * Complex.I / (r : ℂ)) ^ (g a : ℕ)) ^ r)) := by
  apply Polynomial.funext
  intro μ
  rw [eval_charPoly, resultantDet_eq_multivariateResultant (Nat.succ_pos m) (by omega)
    (Equiv.refl (Fin (m + 1)))]
  have hcontract :
      contractPoly (Equiv.refl (Fin (m + 1)))
          (μ • (unitTensor (r + 1) (Fin (m + 1)) : Hypermatrix (r + 1) (Fin (m + 1)) ℂ) -
            allOnesTensor (r + 1) (Fin (m + 1))) =
        fun i ↦ MvPolynomial.C μ * MvPolynomial.X i ^ r -
          (∑ j : Fin (m + 1), MvPolynomial.X j) ^ r := by
    funext i
    rw [contractPoly_sub, contractPoly_smul, contractPoly_unitTensor (by omega),
      contractPoly_allOnesTensor (by omega), Nat.add_sub_cancel]
  rw [hcontract]; obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ (by omega : 0 < r)
  let ev_ν : MvPolynomial (Fin (m + 1)) ℂ →+* ℂ := MvPolynomial.eval fun _ ↦ ν
  have heq := congrArg ev_ν (allOnesParamRes_eq_prod m r hr)
  have hLHS : ev_ν (allOnesParamRes m r hr) =
      PaperLib.MvPolynomial.multivariateResultant (Nat.succ_pos m) (d := fun _ ↦ r) (fun _ ↦ hr)
        (fun i ↦ MvPolynomial.C μ * MvPolynomial.X i ^ r -
          (∑ j : Fin (m + 1), MvPolynomial.X j) ^ r) := by
    dsimp only [allOnesParamRes]
    rw [PaperLib.MvPolynomial.map_multivariateResultant]
    congr 1; funext i
    simp only [allOnesParamForm, map_sub, map_mul, map_pow, MvPolynomial.map_C,
      MvPolynomial.map_X, map_sum]
    congr 2; rw [← map_pow, show (ev_ν (MvPolynomial.X i)) ^ r = μ by simpa [ev_ν] using hν]
  rw [← hLHS, heq]; dsimp only [allOnesParamProd]
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ_pow : ζ ^ r = 1 := (Complex.isPrimitiveRoot_exp r (by omega)).pow_eq_one
  have hζ_mod : ∀ t : ℕ, ζ ^ (t % r) = ζ ^ t := fun t ↦ by
    conv_rhs => rw [← Nat.div_add_mod t r, pow_add, pow_mul, hζ_pow, one_pow, one_mul]
  rw [map_prod]
  have hfactor : ∀ g : Fin (m + 1) → Fin r,
      ev_ν ((∏ i : Fin (m + 1), MvPolynomial.X i) -
        ∑ j : Fin (m + 1),
          MvPolynomial.C (ζ ^ (g j : ℕ)) * ∏ i ∈ Finset.univ.erase j, MvPolynomial.X i) =
        ν ^ m * (ν - ∑ j : Fin (m + 1), ζ ^ (g j : ℕ)) := fun g ↦ by
    rw [map_sub, map_prod]
    simp_rw [show ∀ x : Fin (m + 1), ev_ν (MvPolynomial.X x) = ν by simp [ev_ν]]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_sum]
    have hterm : ∀ j : Fin (m + 1),
        ev_ν (MvPolynomial.C (ζ ^ (g j : ℕ)) *
          ∏ i ∈ Finset.univ.erase j, MvPolynomial.X i) = ζ ^ (g j : ℕ) * ν ^ m := fun j ↦ by
      rw [map_mul, show ev_ν (MvPolynomial.C (ζ ^ (g j : ℕ))) = ζ ^ (g j : ℕ) by simp [ev_ν],
        map_prod]
      dsimp only [ev_ν]; simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp_rw [hterm, ← Finset.sum_mul, pow_succ']; ring
  refine (Finset.prod_congr rfl fun g _ ↦ hfactor g).trans ?_; have : NeZero r := ⟨by omega⟩
  let he : Fin r × (Fin m → Fin r) ≃ (Fin (m + 1) → Fin r) :=
    finProdArrowEquiv (m := r) (n := m + 1) (by omega)
  rw [← Fintype.prod_equiv he (fun p ↦ ν ^ m * (ν - ∑ j : Fin (m + 1), ζ ^ (he p j : ℕ))) _
    (fun _ ↦ rfl), Fintype.prod_prod_type, Finset.prod_comm]
  have hinner : ∀ g : Fin m → Fin r,
      (∏ c : Fin r, ν ^ m * (ν - ∑ j : Fin (m + 1), ζ ^ (he (c, g) j : ℕ))) =
        μ ^ m * (μ - (1 + ∑ a : Fin m, ζ ^ (g a : ℕ)) ^ r) := fun g ↦ by
    have hsum_he : ∀ c : Fin r,
        (∑ j : Fin (m + 1), ζ ^ (he (c, g) j : ℕ)) =
          ζ ^ (c : ℕ) * (1 + ∑ a : Fin m, ζ ^ (g a : ℕ)) := fun c ↦ by
      have h_n : (m + 1) - 1 + 1 = m + 1 := Nat.sub_add_cancel (by omega)
      rw [← Equiv.sum_comp (finCongr h_n)]
      have hcomp : ∀ x : Fin ((m + 1) - 1 + 1),
          he (c, g) (finCongr h_n x) =
            (Fin.cons c (fun a ↦ c + g a) : Fin ((m + 1) - 1 + 1) → Fin r) x := fun x ↦ by
        dsimp only [he, finProdArrowEquiv, Equiv.coe_fn_mk, Function.comp_apply]
        exact congrArg (Fin.cons c fun a ↦ c + g a) (Fin.ext rfl)
      simp_rw [hcomp]; rw [Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Fin.val_add, hζ_mod, pow_add]
    simp_rw [hsum_he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm m r, pow_mul, hν]
    congr 1; exact (prod_sub_root_mul_eq_pow_sub_pow hr ν _).trans (by rw [hν])
  simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ← pow_mul]
  simp only [ζ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

end CooperDutleProof

/-- **Cooper–Dutle characteristic polynomial of the all-ones hypermatrix** (Cooper & Dutle 2015,
*Linear Multilinear Algebra* 63(5):956–970, Theorem 3.3): for order `k ≥ 2` and a finite vertex
set `V` of cardinality `n ≥ 2`, the characteristic polynomial of `allOnesTensor k V` over `ℂ`
equals `X ^ ((n - 1) * (k - 1) ^ (n - 1)) * ∏ g, (X - C ((1 + ∑ a, ζ ^ g a) ^ (k - 1)))`
where `g : Fin (n - 1) → Fin (k - 1)` and `ζ = exp (2 * π * I / (k - 1))`, proved unconditionally
under standard Lean axioms. -/
theorem charPoly_allOnesTensor {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ k) :
    (allOnesTensor k V : Hypermatrix k V ℂ).charPoly hk =
      Polynomial.X ^ ((Fintype.card V - 1) * (k - 1) ^ (Fintype.card V - 1)) *
        ∏ g : Fin (Fintype.card V - 1) → Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + ∑ a : Fin (Fintype.card V - 1),
              Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (g a : ℕ)) ^
                (k - 1))) := by
  generalize hm_def : Fintype.card V - 1 = m
  generalize hr_def : k - 1 = r
  have hcard : Fintype.card V = m + 1 := by omega
  have hk_eq : k = r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  let e : V ≃ Fin (m + 1) := (Fintype.equivFin V).trans (Fin.castOrderIso hcard).toEquiv
  rw [← charPoly_pushforward hk e]
  have hpush :
      (allOnesTensor k V : Hypermatrix k V ℂ).pushforward e =
        allOnesTensor k (Fin (m + 1)) := by
    funext idx; simp [pushforward_apply, allOnesTensor_apply]
  rw [hpush]
  subst hk_eq
  exact charPoly_allOnesTensor_fin (by omega) hr1

/-! ### 4. Multinomial root-multiplicity factorization -/

section Corollaries

/-- Raising `(allOnesTensor k V).charPoly` to the `(k - 1)`-th power and grouping roots by
frequency vectors `r ∈ Finset.piAntidiag Finset.univ (Fintype.card V)` yields exact multinomial
multiplicities `Nat.multinomial Finset.univ r`. -/
theorem pow_charPoly_allOnesTensor_eq_prod_multinomial {k : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [DecidableEq V] (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ k) :
    ((allOnesTensor k V : Hypermatrix k V ℂ).charPoly hk) ^ (k - 1) =
      Polynomial.X ^ ((k - 1) * (Fintype.card V - 1) * (k - 1) ^ (Fintype.card V - 1)) *
        ∏ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k - 1))) (Fintype.card V),
          (Polynomial.X - Polynomial.C
            ((∑ j : Fin (k - 1), (r j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
                (k - 1))) ^ Nat.multinomial Finset.univ r := by
  let n := Fintype.card V
  let m := k - 1
  have hm_pos : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : ζ ^ m = 1 := (Complex.isPrimitiveRoot_exp m (by omega)).pow_eq_one
  have hζ_mod : ∀ t : ℕ, ζ ^ (t % m) = ζ ^ t := fun t ↦ by
    conv_rhs => rw [← Nat.div_add_mod t m, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [charPoly_allOnesTensor hn hk, mul_pow, ← pow_mul]
  congr 1
  · congr 1; ring
  · have hpow_prod :
        (∏ g : Fin (n - 1) → Fin m,
          (Polynomial.X - Polynomial.C
            ((1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m))) ^ m =
          ∏ c : Fin m, ∏ g : Fin (n - 1) → Fin m,
            (Polynomial.X - Polynomial.C
              ((ζ ^ (c : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((c + g a : Fin m) : ℕ)) ^ m)) := by
      have hcard :
          (∏ g : Fin (n - 1) → Fin m,
            (Polynomial.X - Polynomial.C
              ((1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m))) ^ m =
            ∏ _c : Fin m, ∏ g : Fin (n - 1) → Fin m,
              (Polynomial.X - Polynomial.C
                ((1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun g _ ↦ ?_
      have hroot : (ζ ^ (c : ℕ)) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
      have hbase :
          (1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m =
            (ζ ^ (c : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((c + g a : Fin m) : ℕ)) ^ m := by
        calc (1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m
            = (ζ ^ (c : ℕ)) ^ m * (1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ)) ^ m := by
              rw [hroot, one_mul]
          _ = (ζ ^ (c : ℕ) * (1 + ∑ a : Fin (n - 1), ζ ^ (g a : ℕ))) ^ m := (mul_pow _ _ m).symm
          _ = (ζ ^ (c : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((c + g a : Fin m) : ℕ)) ^ m := by
              congr 1
              rw [mul_add, mul_one, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Fin.val_add, hζ_mod, pow_add]
      rw [hbase]
    rw [hpow_prod, ← Fintype.prod_prod_type (f := fun p : Fin m × (Fin (n - 1) → Fin m) ↦
      Polynomial.X - Polynomial.C
        ((ζ ^ (p.1 : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((p.1 + p.2 a : Fin m) : ℕ)) ^ m))]
    let e := finProdArrowEquiv (m := m) (n := n) hn
    have hreidx :
        (∏ p : Fin m × (Fin (n - 1) → Fin m),
          (Polynomial.X - Polynomial.C
            ((ζ ^ (p.1 : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((p.1 + p.2 a : Fin m) : ℕ)) ^ m))) =
          ∏ f : Fin n → Fin m,
            (Polynomial.X - Polynomial.C ((∑ i : Fin n, ζ ^ (f i : ℕ)) ^ m)) := by
      refine Fintype.prod_equiv e _ _ fun ⟨c, g⟩ ↦ ?_
      congr 3
      have h_n : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      have hsum :
          (∑ i : Fin n, ζ ^ (e (c, g) i : ℕ)) =
            ζ ^ (c : ℕ) + ∑ a : Fin (n - 1), ζ ^ ((c + g a : Fin m) : ℕ) := by
        rw [← Equiv.sum_comp (finCongr h_n)]
        have hcomp : ∀ x : Fin (n - 1 + 1), e (c, g) (finCongr h_n x) =
            (Fin.cons c (fun a ↦ c + g a) : Fin (n - 1 + 1) → Fin m) x := fun x ↦ by
          dsimp only [e, finProdArrowEquiv, Equiv.coe_fn_mk, Function.comp_apply]
          have hinv : finCongr h_n.symm (finCongr h_n x) = x :=
            (finCongr h_n).symm_apply_apply x
          rw [hinv]
        simp_rw [hcomp]
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum]
    rw [hreidx]
    let hist (f : Fin n → Fin m) (j : Fin m) : ℕ := (Finset.univ.filter fun i ↦ f i = j).card
    have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin n → Fin m)),
        hist f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) n := fun f _ ↦ by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
      simp only [hist, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    have hhist_sum : ∀ f : Fin n → Fin m,
        (∑ i : Fin n, ζ ^ (f i : ℕ)) = ∑ j : Fin m, (hist f j : ℂ) * ζ ^ (j : ℕ) := fun f ↦ by
      rw [← Finset.sum_fiberwise Finset.univ f (fun i ↦ ζ ^ (f i : ℕ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc :
          (∑ i ∈ Finset.univ.filter (fun i ↦ f i = j), ζ ^ (f i : ℕ)) =
            ∑ _i ∈ Finset.univ.filter (fun i ↦ f i = j), ζ ^ (j : ℕ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hfib :
        (∏ f : Fin n → Fin m,
          (Polynomial.X - Polynomial.C ((∑ i : Fin n, ζ ^ (f i : ℕ)) ^ m))) =
          ∏ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) n,
            ∏ _f ∈ Finset.univ.filter (fun f : Fin n → Fin m ↦ hist f = r),
              (Polynomial.X - Polynomial.C ((∑ j : Fin m, (r j : ℂ) * ζ ^ (j : ℕ)) ^ m)) := by
      rw [← Finset.prod_fiberwise_of_maps_to hmaps]
      refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun f hf ↦ ?_
      rw [hhist_sum f, (Finset.mem_filter.mp hf).2]
    rw [hfib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.prod_const, card_filter_hist_eq_multinomial r hr]

end Corollaries

end Hypermatrix
