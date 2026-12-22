module

public import PaperLib.LinearAlgebra.Matrix.PowerSum.Richman

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Richman's Five-Power Decomposition for Prime Exponents

This module proves Richman's strengthened theorem for prime exponents `p ≤ n`
(`Matrix.exists_fin_five_pow_sum_of_prime_mem_wittGhostSubring`,
`Matrix.tfae_mem_powerSumAddSubmonoid_richman_prime`, and
`Matrix.mem_powerSumAddSubmonoid_iff_mem_wittGhostSubring_of_prime`):

For any commutative ring `R`, prime `p ≤ n`, and matrix `M : Matrix (Fin n) (Fin n) R`,
the following are equivalent:
1. `M` is a sum of `p`-th powers of matrices in `Matrix (Fin n) (Fin n) R`.
2. `M` is a sum of at most **five** `p`-th powers in `Matrix (Fin n) (Fin n) R`.
3. `M.trace` belongs to Richman's Witt ghost subring `Ring.wittGhostSubring p 1 R`, i.e.
   `M.trace = x₀ ^ p + p * x₁` for some `x₀, x₁ : R`.

Given a unimodular integer matrix `A₀ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ` whose `p`-th power
has first `n - 2` rows shifted basis vectors `e_{i + 1}ᵀ`, we decompose `M - C₀ ^ p = A + B`
into two upper-Hessenberg matrices `A` and `Bᵀ` of trace `t₀ = (A₀ ^ p)_{n-2, n-2} + 1`, each
of which is a sum of two `p`-th powers via bordering `A₀` and adding a rank-1 idempotent.

## Main declarations

* `Matrix.exists_prime_pow_upperHessenberg_int`: for every integer `m ≥ 1` and prime `p`, there
  exists a unimodular matrix `A₀ : Matrix (Fin m) (Fin m) ℤ` (`IsUnit A₀.det`) such that `A₀ ^ p`
  has first `m - 1` rows equal to `(0, ..., 0, 1, 0, ...)` at column `i + 1`.
* `Matrix.exists_fin_five_pow_sum_of_prime_mem_wittGhostSubring`: explicit five-power
  decomposition for prime `p ≤ n` whenever `M.trace ∈ Ring.wittGhostSubring p 1 R`.
* `Matrix.tfae_mem_powerSumAddSubmonoid_richman_prime`,
  `Matrix.mem_powerSumAddSubmonoid_iff_mem_wittGhostSubring_of_prime`: Richman's theorem for prime
  exponents `p ≤ n`.

## References

* Rakesh Barai, Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of
  sixth and eighth powers of matrices*, arXiv:2012.13855 (2020) (source licensed under CC BY
  4.0).
-/

public section

open PaperLib PaperLib.Matrix
open BigOperators Finset Matrix Polynomial

section PrimeBase

private lemma exists_nat_mul_mod_eq_one_of_coprime {p m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime p m) :
    ∃ d : ℕ, (p * d) % m = 1 := by
  have hm_pos : (0 : ℤ) < m := by omega
  have hbez : (p : ℤ) * Int.gcdA p m + (m : ℤ) * Int.gcdB p m = 1 := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) (m : ℤ)
    have hg : Int.gcd (p : ℤ) (m : ℤ) = 1 := hcop
    simpa [hg] using h.symm
  let dZ : ℤ := Int.gcdA p m % (m : ℤ)
  have hdZ_nonneg : 0 ≤ dZ := Int.emod_nonneg _ (by omega)
  have hd_eq : ((dZ.toNat : ℤ)) = dZ := Int.toNat_of_nonneg hdZ_nonneg
  refine ⟨dZ.toNat, ?_⟩
  have hmodZ : ((p * dZ.toNat : ℕ) : ℤ) % (m : ℤ) = 1 := by
    push_cast
    rw [hd_eq]
    have h1 : (p : ℤ) * (Int.gcdA p m % (m : ℤ)) % (m : ℤ) =
        ((p : ℤ) * Int.gcdA p m) % (m : ℤ) := by
      simp [Int.mul_emod]
    have h2 : ((p : ℤ) * Int.gcdA p m) = 1 + (m : ℤ) * (-Int.gcdB p m) := by linarith
    rw [h1, h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have hm0 : 0 < m := by omega
  exact_mod_cast hmodZ

private lemma exists_prime_pow_upperHessenberg_coprime {m p : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime p m) :
    ∃ A₀ : Matrix (Fin m) (Fin m) ℤ, IsUnit A₀.det ∧
      ∀ i j : Fin m, (i : ℕ) + 1 < m →
        (A₀ ^ p) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  let f : ℤ[X] := X ^ (k + 1) - 1
  have hf_monic : f.Monic := by
    dsimp [f]
    exact Polynomial.monic_X_pow_sub_C 1 (by omega : k + 1 ≠ 0)
  have hf_deg : f.degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    dsimp [f]
    exact Polynomial.degree_X_pow_sub_C (by omega : 0 < k + 1) 1
  have hf_coeff0 : f.coeff 0 = -1 := by
    rw [show f = X ^ (k + 1) - 1 from rfl, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : (0 : ℕ) ≠ k + 1), AddMonoidAlgebra.coeff_one_zero, zero_sub]
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := (Matrix.companion (k + 1) f)ᵀ
  have hC_det : IsUnit C.det := by
    rw [Matrix.det_transpose, Matrix.det_companion, hf_coeff0]
    exact (isUnit_one.neg.pow (k + 1)).mul isUnit_one.neg
  have hC_pow_m : C ^ (k + 1) = 1 := by
    have hcomp : Matrix.companion (k + 1) f ^ (k + 1) = 1 := by
      rw [Matrix.companion_pow_eq_one_iff_dvd hf_monic hf_deg]
    rw [← Matrix.transpose_pow, hcomp, Matrix.transpose_one]
  obtain ⟨d, hd⟩ := exists_nat_mul_mod_eq_one_of_coprime hm hcop
  refine ⟨C ^ d, ?_, ?_⟩
  · rw [Matrix.det_pow]
    exact hC_det.pow d
  · intro i j hi
    have hpow_eq : (C ^ d) ^ p = C := by
      rw [← pow_mul, mul_comm d p]
      have hdiv : p * d = (k + 1) * (p * d / (k + 1)) + 1 := by
        have hdm := Nat.div_add_mod (p * d) (k + 1)
        rw [hd] at hdm
        exact hdm.symm
      rw [hdiv, pow_add, pow_mul, hC_pow_m, one_pow, one_mul, pow_one]
    rw [hpow_eq]
    change Matrix.companion (k + 1) f j i = _
    rw [Matrix.companion_apply]
    simp only [hi, ↓reduceIte]

private lemma exists_prime_pow_upperHessenberg_dvd {m p : ℕ} (hm : 2 ≤ m) (hp : Nat.Prime p)
    (hpm : p ∣ m) :
    ∃ A₀ : Matrix (Fin m) (Fin m) ℤ, IsUnit A₀.det ∧
      ∀ i j : Fin m, (i : ℕ) + 1 < m →
        (A₀ ^ p) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨q, hq⟩ := hpm
  let f : ℤ[X] := X ^ (k + 1) - X - 1
  have hf_sub : X ^ (k + 1) - (X + 1 : ℤ[X]) = f := by dsimp [f]; ring
  have hX1_deg : (X + 1 : ℤ[X]).degree < (X ^ (k + 1) : ℤ[X]).degree := by
    have hdeg1 : (X + 1 : ℤ[X]).degree ≤ 1 :=
      le_trans (Polynomial.degree_add_le _ _)
        (max_le Polynomial.degree_X_le (Polynomial.degree_one_le.trans (by decide)))
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt hdeg1 (WithBot.coe_lt_coe.mpr (by omega : 1 < k + 1))
  have hf_monic : f.Monic := by
    rw [← hf_sub]
    exact Polynomial.monic_X_pow_sub (by
      have := hX1_deg
      rwa [Polynomial.degree_X_pow] at this)
  have hf_deg : f.degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    rw [← hf_sub, Polynomial.degree_sub_eq_left_of_degree_lt hX1_deg, Polynomial.degree_X_pow]
  have hf_coeff0 : f.coeff 0 = -1 := by
    rw [show f = X ^ (k + 1) - X - 1 from rfl, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, ite_eq_right (by omega : (0 : ℕ) ≠ k + 1), Polynomial.coeff_X_zero,
      AddMonoidAlgebra.coeff_one_zero]
    ring
  let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.companion (k + 1) f
  have hD_det : IsUnit D.det := by
    dsimp [D]
    rw [Matrix.det_companion, hf_coeff0]
    exact (isUnit_one.neg.pow (k + 1)).mul isUnit_one.neg
  have hD_eval : Polynomial.aeval D f = 0 :=
    (Matrix.aeval_companion_eq_zero_iff_dvd (d := k) (p := f) hf_monic hf_deg f).mpr dvd_rfl
  let Dp : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := D ^ p
  have hD_eq : D = Polynomial.aeval Dp ((X ^ q - 1 : ℤ[X])) := by
    have hDm : D ^ (k + 1) - D - 1 = 0 := by
      simpa [f, map_sub, map_pow, Polynomial.aeval_X, map_one] using hD_eval
    have hDp : Dp ^ q = D ^ (k + 1) := by
      dsimp [Dp]
      rw [← pow_mul, ← hq]
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hDp]
    calc
      D = D + (D ^ (k + 1) - D - 1) := by rw [hDm, add_zero]
      _ = D ^ (k + 1) - 1 := by abel
  let e₀ : Fin (k + 1) := ⟨0, by omega⟩
  let W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j ↦ ((Dp ^ (j : ℕ)) *ᵥ Pi.single e₀ 1) i
  let cp : ℤ[X] := Dp.charpoly
  have hcp_monic : cp.Monic := Matrix.charpoly_monic Dp
  have hcp_deg : cp.degree = ((k + 1 : ℕ) : WithBot ℕ) := by
    dsimp [cp]
    rw [Polynomial.degree_eq_natDegree hcp_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let g : Fin (k + 1) → ℤ[X] := fun r ↦ ((X ^ q - 1 : ℤ[X]) ^ (r : ℕ)) %ₘ cp
  let V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun j r ↦ (g r).coeff (j : ℕ)
  have hW_mulVec : ∀ r : Fin (k + 1),
      W *ᵥ Pi.single r 1 = (Dp ^ (r : ℕ)) *ᵥ Pi.single e₀ 1 := by
    intro r
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
    · simp [W]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  have hWV_mulVec : ∀ r : Fin (k + 1), (W * V) *ᵥ Pi.single r 1 = Pi.single r 1 := by
    intro r
    have hV_col : V *ᵥ Pi.single r 1 = fun j : Fin (k + 1) ↦ (g r).coeff (j : ℕ) := by
      ext j
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
      · simp [V]
      · intro s _ hs
        simp [Pi.single_eq_of_ne hs]
      · intro hmem
        exact absurd (Finset.mem_univ r) hmem
    have hg_deg : (g r).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [← hcp_deg]
      exact Polynomial.degree_modByMonic_lt _ hcp_monic
    have hg_sum : g r =
        ∑ j : Fin (k + 1), Polynomial.C ((g r).coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      ext n
      rw [Matrix.coeff_sum_fin_C_mul_X_pow]
      split_ifs with hn
      · rfl
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hg_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hn)))
    have hDp_aeval : Polynomial.aeval Dp (g r) = D ^ (r : ℕ) := by
      have hmod := Polynomial.modByMonic_add_div ((X ^ q - 1 : ℤ[X]) ^ (r : ℕ)) cp
      have hch := congrArg (Polynomial.aeval Dp) hmod
      have hcp_zero : Polynomial.aeval Dp cp = 0 := Matrix.aeval_self_charpoly Dp
      rw [map_add, map_mul, hcp_zero, zero_mul, add_zero] at hch
      rw [hch, map_pow, ← hD_eq]
    have hW_lin : W *ᵥ (fun j : Fin (k + 1) ↦ (g r).coeff (j : ℕ)) =
        (Polynomial.aeval Dp (g r)) *ᵥ Pi.single e₀ 1 := by
      have hmat : Polynomial.aeval Dp (g r) =
          ∑ j : Fin (k + 1), (g r).coeff (j : ℕ) • Dp ^ (j : ℕ) := by
        conv_lhs => rw [hg_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      ext i
      rw [hmat, Matrix.mulVec, dotProduct]
      simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (∑ j : Fin (k + 1), W i j * (g r).coeff (j : ℕ)) =
        ∑ j : Fin (k + 1), (g r).coeff (j : ℕ) * ((Dp ^ (j : ℕ)) *ᵥ Pi.single e₀ 1) i
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [W]
      rw [mul_comm]
    rw [← Matrix.mulVec_mulVec, hV_col, hW_lin, hDp_aeval]
    exact Matrix.companion_pow_mulVec_single_zero k f r.isLt
  have hWV : W * V = 1 := by
    ext i j
    have h := congrFun (hWV_mulVec j) i
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Finset.sum_eq_single j] at h
    · simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  have hW_det : IsUnit W.det := by
    have hdet : W.det * V.det = 1 := by
      rw [← Matrix.det_mul, hWV, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨V.det, hdet⟩
  have hVW : V * W = 1 := by
    have hW_inv : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW_det
    have hV_eq : V = W⁻¹ := by
      calc
        V = 1 * V := (Matrix.one_mul V).symm
        _ = (W⁻¹ * W) * V := by rw [hW_inv]
        _ = W⁻¹ * (W * V) := by rw [Matrix.mul_assoc]
        _ = W⁻¹ * 1 := by rw [hWV]
        _ = W⁻¹ := Matrix.mul_one _
    rw [hV_eq, hW_inv]
  have hV_det : IsUnit V.det := by
    have hdet : V.det * W.det = 1 := by
      rw [← Matrix.det_mul, hVW, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨W.det, hdet⟩
  refine ⟨(V * D * W)ᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul]
    exact (hV_det.mul hD_det).mul hW_det
  · intro i j hi
    have hpow_conj : (V * D * W) ^ p = V * Dp * W := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
      have hconj : ∀ m : ℕ, (V * D * W) ^ (m + 1) = V * D ^ (m + 1) * W := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          calc
            V * D ^ (m + 1) * W * (V * D * W)
              = V * D ^ (m + 1) * (W * V) * D * W := by simp only [Matrix.mul_assoc]
            _ = V * (D ^ (m + 1) * D) * W := by
              rw [hWV, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      rw [ht, hconj, ← ht]
    rw [← Matrix.transpose_pow, hpow_conj]
    change (V * Dp * W) j i = _
    have hcol : (V * Dp * W) *ᵥ Pi.single i 1 = Pi.single ⟨(i : ℕ) + 1, hi⟩ 1 := by
      rw [← Matrix.mulVec_mulVec, hW_mulVec i, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← pow_succ', ← Matrix.mulVec_mulVec, ← hW_mulVec ⟨(i : ℕ) + 1, hi⟩,
        Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
    have h := congrFun hcol j
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [Pi.single_apply, Fin.ext_iff, eq_comm] using h
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

namespace Matrix

/-- For any integer `m ≥ 1` and prime `p`, there exists a unimodular integer matrix
`A₀ : Matrix (Fin m) (Fin m) ℤ` (`IsUnit A₀.det`) such that `A₀ ^ p` has its first `m - 1` rows
equal to the shifted standard basis rows `e_{i + 1}ᵀ` (i.e. `1` at `(i, i + 1)` and `0` elsewhere
in row `i` for `i + 1 < m`). -/
theorem exists_prime_pow_upperHessenberg_int {m : ℕ} (hm : 1 ≤ m) {p : ℕ} (hp : Nat.Prime p) :
    ∃ A₀ : Matrix (Fin m) (Fin m) ℤ, IsUnit A₀.det ∧
      ∀ i j : Fin m, (i : ℕ) + 1 < m →
        (A₀ ^ p) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, by simp, ?_⟩
    intro i j hi
    omega
  · by_cases hcop : Nat.Coprime p m
    · exact exists_prime_pow_upperHessenberg_coprime hm2 hcop
    · have hpm : p ∣ m := hp.dvd_iff_not_coprime.mpr hcop
      exact exists_prime_pow_upperHessenberg_dvd hm2 hp hpm

end Matrix

end PrimeBase

section FivePowerDecomp

private lemma conj_pow_eq_of_mul_eq_one' {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (U V A : Matrix n n R) (hVU : V * U = 1) {k : ℕ} (hk : 1 ≤ k) :
    (U * A * V) ^ k = U * A ^ k * V := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      U * A ^ (j + 1) * V * (U * A * V)
        = U * A ^ (j + 1) * (V * U) * A * V := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ (j + 1) * A) * V := by
        rw [hVU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

private lemma upperHessenberg_pow_entry' {R : Type*} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0)
    (r : ℕ) :
    (∀ i j : Fin n, (i : ℕ) + r < (j : ℕ) → (H ^ r) i j = 0) ∧
      (∀ i j : Fin n, (j : ℕ) = (i : ℕ) + r → (H ^ r) i j = 1) := by
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [pow_zero, Matrix.one_apply, ite_eq_right]
      intro hEq
      subst hEq
      omega
    · intro i j hij
      rw [pow_zero, Matrix.one_apply, ite_eq_left]
      exact Fin.ext (by omega)
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases le_or_gt (l : ℕ) ((i : ℕ) + r) with hl | hl
      · rw [hupper l j (by omega), mul_zero]
      · rw [ih0 i l hl, zero_mul]
    · intro i j hij
      have hl_lt : (i : ℕ) + r < n := by omega
      let l₀ : Fin n := ⟨(i : ℕ) + r, hl_lt⟩
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single l₀]
      · have hi1 : (H ^ r) i l₀ = 1 := ih1 i l₀ rfl
        have hj_eq : j = ⟨((i : ℕ) + r) + 1, by omega⟩ := Fin.ext (by omega)
        rw [hi1, one_mul, hj_eq]
        exact hsuper ((i : ℕ) + r) (by omega)
      · intro l _ hl_ne
        rcases lt_trichotomy (l : ℕ) ((i : ℕ) + r) with hlt | heq | hgt
        · rw [hupper l j (by omega), mul_zero]
        · exact absurd (Fin.ext heq) hl_ne
        · rw [ih0 i l hgt, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ l₀) hmem

private lemma exists_lowerUnitriangular_conj_upperHessenberg' {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0) :
    ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q.det ∧
      (∀ i j : Fin n, (i : ℕ) + 1 < n →
        (Q * H * Q⁻¹) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
      (Q * H * Q⁻¹) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = H.trace := by
  let e₀ : Fin n := ⟨0, by omega⟩
  let Q : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (H ^ (i : ℕ)) e₀ j
  have hQ_tri : Q.IsLowerTriangular := by
    intro i j hij
    have hlt : (e₀ : ℕ) + (i : ℕ) < (j : ℕ) := by simpa [e₀] using hij
    exact (upperHessenberg_pow_entry' H hsuper hupper (i : ℕ)).1 e₀ j hlt
  have hQ_diag : ∀ i : Fin n, Q i i = 1 := by
    intro i
    exact (upperHessenberg_pow_entry' H hsuper hupper (i : ℕ)).2 e₀ i (by simp [e₀])
  have hQ_det : IsUnit Q.det := by
    rw [Matrix.det_of_isLowerTriangular Q hQ_tri]
    have hprod : (∏ i : Fin n, Q i i) = 1 := by
      simp_rw [hQ_diag, Finset.prod_const_one]
    rw [hprod]
    exact isUnit_one
  refine ⟨Q, hQ_det, ?_, ?_⟩
  · intro i j hi
    have hQH : ∀ l : Fin n, (Q * H) i l = Q ⟨(i : ℕ) + 1, hi⟩ l := by
      intro l
      rw [Matrix.mul_apply]
      calc
        (∑ m : Fin n, Q i m * H m l)
          = ∑ m : Fin n, (H ^ (i : ℕ)) e₀ m * H m l := rfl
        _ = (H ^ ((i : ℕ) + 1)) e₀ l := by rw [← Matrix.mul_apply, ← pow_succ]
        _ = Q ⟨(i : ℕ) + 1, hi⟩ l := rfl
    calc
      (Q * H * Q⁻¹) i j = ∑ l : Fin n, (Q * H) i l * Q⁻¹ l j := by rw [Matrix.mul_apply]
      _ = ∑ l : Fin n, Q ⟨(i : ℕ) + 1, hi⟩ l * Q⁻¹ l j := by simp_rw [hQH]
      _ = (Q * Q⁻¹) ⟨(i : ℕ) + 1, hi⟩ j := by rw [Matrix.mul_apply]
      _ = (1 : Matrix (Fin n) (Fin n) R) ⟨(i : ℕ) + 1, hi⟩ j := by
        rw [Matrix.mul_nonsing_inv Q hQ_det]
      _ = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
        rw [Matrix.one_apply]
        by_cases hj : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left (Fin.ext (by dsimp only; omega)), ite_eq_left hj]
        · rw [ite_eq_right (fun h ↦ hj (congrArg Fin.val h).symm), ite_eq_right hj]
  · have htr_eq : (Q * H * Q⁻¹).trace = H.trace := by
      rw [Matrix.trace_mul_comm (Q * H) Q⁻¹, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_mul]
    rw [← htr_eq, Matrix.trace]
    let last : Fin n := ⟨n - 1, by omega⟩
    change _ = ∑ i : Fin n, Matrix.diag (Q * H * Q⁻¹) i
    rw [Finset.sum_eq_single last]
    · rfl
    · intro i _ hne
      have hi : (i : ℕ) + 1 < n := by
        have hlt := i.isLt
        by_contra hnot
        have hval : (i : ℕ) = n - 1 := by omega
        exact hne (Fin.ext hval)
      change (Q * H * Q⁻¹) i i = 0
      have hQH : ∀ l : Fin n, (Q * H) i l = Q ⟨(i : ℕ) + 1, hi⟩ l := by
        intro l
        rw [Matrix.mul_apply]
        calc
          (∑ m : Fin n, Q i m * H m l)
            = ∑ m : Fin n, (H ^ (i : ℕ)) e₀ m * H m l := rfl
          _ = (H ^ ((i : ℕ) + 1)) e₀ l := by rw [← Matrix.mul_apply, ← pow_succ]
          _ = Q ⟨(i : ℕ) + 1, hi⟩ l := rfl
      calc
        (Q * H * Q⁻¹) i i = ∑ l : Fin n, (Q * H) i l * Q⁻¹ l i := by rw [Matrix.mul_apply]
        _ = ∑ l : Fin n, Q ⟨(i : ℕ) + 1, hi⟩ l * Q⁻¹ l i := by simp_rw [hQH]
        _ = (Q * Q⁻¹) ⟨(i : ℕ) + 1, hi⟩ i := by rw [Matrix.mul_apply]
        _ = (1 : Matrix (Fin n) (Fin n) R) ⟨(i : ℕ) + 1, hi⟩ i := by
          rw [Matrix.mul_nonsing_inv Q hQ_det]
        _ = 0 := by
          rw [Matrix.one_apply, ite_eq_right]
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
    · intro hmem
      exact absurd (Finset.mem_univ last) hmem

private lemma upperHessenberg_border_pow_eq {R : Type*} [CommRing R] {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) R) (v : Fin m → R) :
    ∀ k : ℕ, 1 ≤ k →
      (Matrix.of fun i j : Fin (m + 1) ↦
        if hi : (i : ℕ) < m then
          if hj : (j : ℕ) < m then A₀ ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else if hj : (j : ℕ) < m then v ⟨j, hj⟩ else 0) ^ k =
      Matrix.of fun i j : Fin (m + 1) ↦
        if hi : (i : ℕ) < m then
          if hj : (j : ℕ) < m then (A₀ ^ k) ⟨i, hi⟩ ⟨j, hj⟩ else 0
        else if hj : (j : ℕ) < m then (v ᵥ* (A₀ ^ (k - 1))) ⟨j, hj⟩ else 0 := by
  intro k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j : Fin (m + 1) ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then A₀ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : (j : ℕ) < m then v ⟨j, hj⟩ else 0
  change X ^ (r + 1) = _
  induction r with
  | zero =>
    ext i j
    simp only [zero_add, pow_one, X, Matrix.of_apply, Nat.sub_self, pow_zero, Matrix.vecMul_one]
  | succ r ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [Nat.add_one_sub_one]
    by_cases hi : (i : ℕ) < m
    · by_cases hj : (j : ℕ) < m
      · simp only [hi, hj, ↓reduceDIte]
        have hterm : ∀ l : Fin (m + 1),
            Matrix.of (fun a b : Fin (m + 1) ↦
              if ha : (a : ℕ) < m then
                if hb : (b : ℕ) < m then (A₀ ^ (r + 1)) ⟨a, ha⟩ ⟨b, hb⟩ else 0
              else if hb : (b : ℕ) < m then (v ᵥ* A₀ ^ r) ⟨b, hb⟩ else 0) i l * X l j =
            if hl : (l : ℕ) < m then
              (A₀ ^ (r + 1)) ⟨i, hi⟩ ⟨l, hl⟩ * A₀ ⟨l, hl⟩ ⟨j, hj⟩
            else 0 := by
          intro l
          rw [Matrix.of_apply]
          by_cases hl : (l : ℕ) < m
          · simp [X, hi, hl, hj]
          · simp [X, hi, hl]
        simp_rw [hterm]
        have hsub : (∑ x : Fin (m + 1), if hl : (x : ℕ) < m then
              (A₀ ^ (r + 1)) ⟨i, hi⟩ ⟨x, hl⟩ * A₀ ⟨x, hl⟩ ⟨j, hj⟩ else 0) =
            ∑ l : Fin m, (A₀ ^ (r + 1)) ⟨i, hi⟩ l * A₀ l ⟨j, hj⟩ := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (if hl : ((Fin.last m : Fin (m + 1)) : ℕ) < m then
              (A₀ ^ (r + 1)) ⟨i, hi⟩ ⟨Fin.last m, hl⟩ * A₀ ⟨Fin.last m, hl⟩ ⟨j, hj⟩
              else 0) = 0 := by
            split_ifs with hl
            · simp at hl
            · rfl
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hl
          · rfl
          · exact absurd l.isLt hl
        rw [hsub]
        change (∑ l : Fin m, (A₀ ^ (r + 1)) ⟨i, hi⟩ l * A₀ l ⟨j, hj⟩) = _
        rw [← Matrix.mul_apply, ← pow_succ]
      · simp only [hi, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hX0 : X l j = 0 := by
          change (if hl : (l : ℕ) < m then
            if hj' : (j : ℕ) < m then A₀ ⟨l, hl⟩ ⟨j, hj'⟩ else 0
            else if hj' : (j : ℕ) < m then v ⟨j, hj'⟩ else 0) = 0
          by_cases hl : (l : ℕ) < m
          · rw [dite_eq_left hl, dite_eq_right hj]
          · rw [dite_eq_right hl, dite_eq_right hj]
        rw [hX0, mul_zero]
    · by_cases hj : (j : ℕ) < m
      · simp only [hi, hj, ↓reduceDIte]
        have hterm : ∀ l : Fin (m + 1),
            Matrix.of (fun a b : Fin (m + 1) ↦
              if ha : (a : ℕ) < m then
                if hb : (b : ℕ) < m then (A₀ ^ (r + 1)) ⟨a, ha⟩ ⟨b, hb⟩ else 0
              else if hb : (b : ℕ) < m then (v ᵥ* A₀ ^ r) ⟨b, hb⟩ else 0) i l * X l j =
            if hl : (l : ℕ) < m then (v ᵥ* A₀ ^ r) ⟨l, hl⟩ * A₀ ⟨l, hl⟩ ⟨j, hj⟩ else 0 := by
          intro l
          rw [Matrix.of_apply]
          by_cases hl : (l : ℕ) < m
          · simp [X, hi, hl, hj]
          · simp [X, hi, hl]
        simp_rw [hterm]
        have hsub : (∑ x : Fin (m + 1), if hl : (x : ℕ) < m then
              (v ᵥ* A₀ ^ r) ⟨x, hl⟩ * A₀ ⟨x, hl⟩ ⟨j, hj⟩ else 0) =
            ∑ l : Fin m, (v ᵥ* A₀ ^ r) l * A₀ l ⟨j, hj⟩ := by
          rw [Fin.sum_univ_castSucc]
          have hlast : (if hl : ((Fin.last m : Fin (m + 1)) : ℕ) < m then
              (v ᵥ* A₀ ^ r) ⟨Fin.last m, hl⟩ * A₀ ⟨Fin.last m, hl⟩ ⟨j, hj⟩ else 0) = 0 := by
            split_ifs with hl
            · simp at hl
            · rfl
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs with hl
          · rfl
          · exact absurd l.isLt hl
        rw [hsub]
        change (∑ l : Fin m, (v ᵥ* A₀ ^ r) l * A₀ l ⟨j, hj⟩) = _
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        rfl
      · simp only [hi, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hX0 : X l j = 0 := by
          change (if hl : (l : ℕ) < m then
            if hj' : (j : ℕ) < m then A₀ ⟨l, hl⟩ ⟨j, hj'⟩ else 0
            else if hj' : (j : ℕ) < m then v ⟨j, hj'⟩ else 0) = 0
          by_cases hl : (l : ℕ) < m
          · rw [dite_eq_left hl, dite_eq_right hj]
          · rw [dite_eq_right hl, dite_eq_right hj]
        rw [hX0, mul_zero]

private lemma upperHessenberg_trace_add_two_pow_sum_of_prime {R : Type*} [CommRing R] {n p : ℕ}
    (hn : 2 ≤ n) (hp : Nat.Prime p) (H : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0)
    (A₀ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ) (hA₀_det : IsUnit A₀.det)
    (hA₀_rows : ∀ i j : Fin (n - 1), (i : ℕ) + 1 < n - 1 →
      (A₀ ^ p) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    (htr : H.trace = (((A₀ ^ p) ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ : ℤ) : R) + 1) :
    ∃ X₁ X₂ : Matrix (Fin n) (Fin n) R, H = X₁ ^ p + X₂ ^ p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  have hm : 1 ≤ m := by omega
  change ∀ (i : ℕ) (hi : i + 1 < m + 1), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 at hsuper
  obtain ⟨Q_H, hQH_det, hQH_rows, hQH_last⟩ :=
    exists_lowerUnitriangular_conj_upperHessenberg' (by omega : 1 ≤ m + 1) H hsuper hupper
  let C_H : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Q_H * H * Q_H⁻¹
  let A₀R : Matrix (Fin m) (Fin m) R := A₀.map (Int.castRingHom R)
  have hA₀R_det : IsUnit A₀R.det := by
    change IsUnit ((Int.castRingHom R).mapMatrix A₀).det
    rw [← RingHom.map_det]
    exact hA₀_det.map _
  have hA₀R_pow : A₀R ^ p = (A₀ ^ p).map (Int.castRingHom R) := by
    change ((Int.castRingHom R).mapMatrix A₀) ^ p = (Int.castRingHom R).mapMatrix (A₀ ^ p)
    rw [map_pow]
  have hA₀R_rows : ∀ i j : Fin m, (i : ℕ) + 1 < m →
      (A₀R ^ p) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
    intro i j hi
    rw [hA₀R_pow, Matrix.map_apply, hA₀_rows i j hi]
    split_ifs <;> simp
  let mLast : Fin m := ⟨m - 1, by omega⟩
  let a : Fin m → R := fun j ↦ (A₀R ^ p) mLast j
  let t₀ : R := a mLast + 1
  have hhtr : H.trace = t₀ := by
    rw [htr]
    dsimp [t₀, a, mLast]
    rw [hA₀R_pow, Matrix.map_apply]
    simp
  have hCH_last : C_H ⟨m, by omega⟩ ⟨m, by omega⟩ = t₀ := by
    change (Q_H * H * Q_H⁻¹) ⟨(m + 1) - 1, by omega⟩ ⟨(m + 1) - 1, by omega⟩ = t₀
    rw [hQH_last, hhtr]
  let w : Fin m → R := fun j ↦
    if hj : (j : ℕ) = 0 then C_H ⟨m, by omega⟩ ⟨0, by omega⟩
    else C_H ⟨m, by omega⟩ (Fin.castSucc j) - a ⟨(j : ℕ) - 1, by omega⟩
  let v : Fin m → R := w ᵥ* ((A₀R⁻¹) ^ (p - 1))
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j : Fin (m + 1) ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then A₀R ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : (j : ℕ) < m then v ⟨j, hj⟩ else 0
  have hv_mul : v ᵥ* A₀R ^ (p - 1) = w := by
    dsimp [v]
    have hinv : A₀R⁻¹ ^ (p - 1) * A₀R ^ (p - 1) = 1 := by
      have hcomm : Commute A₀R⁻¹ A₀R := by
        rw [Commute, SemiconjBy, Matrix.nonsing_inv_mul A₀R hA₀R_det,
          Matrix.mul_nonsing_inv A₀R hA₀R_det]
      rw [← hcomm.mul_pow, Matrix.nonsing_inv_mul A₀R hA₀R_det, one_pow]
    rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  have hXp : X ^ p = Matrix.of fun i j : Fin (m + 1) ↦
      if hi : (i : ℕ) < m then
        if hj : (j : ℕ) < m then (A₀R ^ p) ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if hj : (j : ℕ) < m then w ⟨j, hj⟩ else 0 := by
    simpa [X, hv_mul] using upperHessenberg_border_pow_eq A₀R v p hp.one_le
  let e_last : Fin (m + 1) := ⟨m, by omega⟩
  let e_prev : Fin (m + 1) := ⟨m - 1, by omega⟩
  let Y : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.single e_prev e_prev 1 + Matrix.single e_prev e_last 1
  have hYY : Y * Y = Y := by
    have hne : e_last ≠ e_prev := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [e_last, e_prev] at hv
      omega
    ext i j
    simp only [Y, Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single e_prev]
    · by_cases hi : i = e_prev
      · subst hi
        simp [hne]
      · simp [hi, eq_comm]
    · intro l _ hl
      by_cases hle : l = e_prev
      · exact absurd hle hl
      · simp [hle, eq_comm]
    · intro hmem
      exact absurd (Finset.mem_univ e_prev) hmem
  have hYp : Y ^ p = Y := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
    rw [ht]
    clear ht
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ih, hYY]
  let q_row : Fin (m + 1) → R := fun j ↦
    if hj : (j : ℕ) + 1 < m then a ⟨j, by omega⟩
    else if (j : ℕ) = m - 1 then t₀
    else 1
  have hq_last : q_row e_last = 1 := by
    have h1 : ¬ ((e_last : ℕ) + 1 < m) := by dsimp [e_last]; omega
    have h2 : (e_last : ℕ) ≠ m - 1 := by dsimp [e_last]; omega
    simp [q_row, h1, h2]
  let Q₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
    if (i : ℕ) < m then if i = j then 1 else 0
    else q_row j
  let Q₁_inv : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Matrix.of fun i j ↦
    if (i : ℕ) < m then if i = j then 1 else 0
    else if (j : ℕ) < m then -q_row j else 1
  have hQ₁_inv_mul : Q₁_inv * Q₁ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < m
    · rw [Finset.sum_eq_single i]
      · simp [Q₁_inv, Q₁, hi]
      · intro l _ hl
        simp [Q₁_inv, Matrix.of_apply, hi, hl.symm]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · have him : i = e_last := Fin.ext (by dsimp [e_last]; omega)
      rw [Fin.sum_univ_castSucc]
      change (∑ l : Fin m, Q₁_inv i (Fin.castSucc l) * Q₁ (Fin.castSucc l) j) +
          Q₁_inv i e_last * Q₁ e_last j = _
      have hrow_last : Q₁_inv i e_last = 1 := by
        simp [Q₁_inv, e_last, hi]
      have hrow_cast : ∀ l : Fin m, Q₁_inv i (Fin.castSucc l) = -q_row (Fin.castSucc l) := by
        intro l
        simp [Q₁_inv, hi, l.isLt]
      have hcol_cast : ∀ l : Fin m,
          Q₁ (Fin.castSucc l) j = if Fin.castSucc l = j then 1 else 0 := by
        intro l
        simp [Q₁, l.isLt]
      by_cases hj : (j : ℕ) < m
      · let j0 : Fin m := ⟨j, hj⟩
        have hj_eq : Fin.castSucc j0 = j := Fin.ext rfl
        have hsum_cast :
            (∑ l : Fin m, Q₁_inv i (Fin.castSucc l) * Q₁ (Fin.castSucc l) j) = -q_row j := by
          rw [Finset.sum_eq_single j0]
          · rw [hrow_cast j0, hcol_cast j0, hj_eq, ite_eq_left rfl, mul_one]
          · intro l _ hl
            have hne : Fin.castSucc l ≠ j := fun h ↦ hl (Fin.ext (by
              have hv := congrArg Fin.val h
              simpa [j0] using hv))
            rw [hcol_cast l, ite_eq_right hne, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ j0) hmem
        have hQ₁_ej : Q₁ e_last j = q_row j := by
          simp [Q₁, e_last]
        have hij_ne : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [hsum_cast, hrow_last, hQ₁_ej, one_mul, neg_add_cancel, ite_eq_right hij_ne]
      · have hjm : j = e_last := Fin.ext (by dsimp [e_last]; omega)
        have hsum_cast : (∑ l : Fin m, Q₁_inv i (Fin.castSucc l) * Q₁ (Fin.castSucc l) j) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : Fin.castSucc l ≠ j := fun h ↦ hj (h ▸ l.isLt)
          rw [hcol_cast l, ite_eq_right hne, mul_zero]
        have hQ₁_ej : Q₁ e_last j = 1 := by
          rw [hjm]
          simp [Q₁, e_last, hq_last]
        rw [hsum_cast, hrow_last, hQ₁_ej, mul_one, zero_add, ite_eq_left (him.trans hjm.symm)]
  have hQ₁_mul_inv : Q₁ * Q₁_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < m
    · rw [Finset.sum_eq_single i]
      · simp [Q₁, Q₁_inv, hi]
      · intro l _ hl
        simp [Q₁, Matrix.of_apply, hi, hl.symm]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    · have him : i = e_last := Fin.ext (by dsimp [e_last]; omega)
      rw [Fin.sum_univ_castSucc]
      change (∑ l : Fin m, Q₁ i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) +
          Q₁ i e_last * Q₁_inv e_last j = _
      have hQ₁_last : Q₁ i e_last = 1 := by
        simp [Q₁, him, hq_last]
      have hQ₁_cast : ∀ l : Fin m, Q₁ i (Fin.castSucc l) = q_row (Fin.castSucc l) := by
        intro l
        simp [Q₁, hi]
      have hinv_cast : ∀ l : Fin m,
          Q₁_inv (Fin.castSucc l) j = if Fin.castSucc l = j then 1 else 0 := by
        intro l
        simp [Q₁_inv, l.isLt]
      by_cases hj : (j : ℕ) < m
      · let j0 : Fin m := ⟨j, hj⟩
        have hj_eq : Fin.castSucc j0 = j := Fin.ext rfl
        have hsum_cast :
            (∑ l : Fin m, Q₁ i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = q_row j := by
          rw [Finset.sum_eq_single j0]
          · rw [hQ₁_cast j0, hinv_cast j0, hj_eq, ite_eq_left rfl, mul_one]
          · intro l _ hl
            have hne : Fin.castSucc l ≠ j := fun h ↦ hl (Fin.ext (by
              have hv := congrArg Fin.val h
              simpa [j0] using hv))
            rw [hinv_cast l, ite_eq_right hne, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ j0) hmem
        have hinv_ej : Q₁_inv e_last j = -q_row j := by
          simp [Q₁_inv, e_last, hj]
        have hij_ne : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [hsum_cast, hQ₁_last, hinv_ej, one_mul, add_neg_cancel, ite_eq_right hij_ne]
      · have hjm : j = e_last := Fin.ext (by dsimp [e_last]; omega)
        have hsum_cast : (∑ l : Fin m, Q₁ i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hne : Fin.castSucc l ≠ j := fun h ↦ hj (h ▸ l.isLt)
          rw [hinv_cast l, ite_eq_right hne, mul_zero]
        have hinv_ej : Q₁_inv e_last j = 1 := by
          rw [hjm]
          simp [Q₁_inv, e_last]
        rw [hsum_cast, hQ₁_last, hinv_ej, mul_one, zero_add, ite_eq_left (him.trans hjm.symm)]
  let S := X ^ p + Y
  have hS_eq : Q₁ * S * Q₁_inv = C_H := by
    have hS_entry : ∀ i j : Fin (m + 1),
        S i j =
          (if hi : (i : ℕ) < m then
            if hj : (j : ℕ) < m then (A₀R ^ p) ⟨i, hi⟩ ⟨j, hj⟩ else 0
          else if hj : (j : ℕ) < m then w ⟨j, hj⟩ else 0) +
          (if i = e_prev ∧ j = e_prev then 1 else 0) +
          (if i = e_prev ∧ j = e_last then 1 else 0) := by
      intro i j
      simp only [S, Matrix.add_apply, hXp, Y, Matrix.of_apply, Matrix.single_apply,
        eq_comm (a := e_prev), eq_comm (a := e_last)]
      rw [add_assoc]
    have hSQ : ∀ i j : Fin (m + 1),
        (S * Q₁_inv) i j =
          if hi : (i : ℕ) < m then if (j : ℕ) = (i : ℕ) + 1 then 1 else 0
          else if hj : (j : ℕ) < m then w ⟨j, hj⟩ else 0 := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      change (∑ l : Fin m, S i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) +
          S i e_last * Q₁_inv e_last j = _
      have hS_last_col : ∀ r : Fin (m + 1), S r e_last = if r = e_prev then 1 else 0 := by
        intro r
        rw [hS_entry r e_last]
        have hr_prev : ¬ (r = e_prev ∧ e_last = e_prev) := by
          intro h
          have hv := congrArg Fin.val h.2
          dsimp [e_last, e_prev] at hv
          omega
        by_cases hrm : (r : ℕ) < m <;> simp [e_last, hr_prev, hrm]
      by_cases hi1 : (i : ℕ) + 1 < m
      · have hi_m : (i : ℕ) < m := by omega
        have hi_ne_prev : i ≠ e_prev := fun h ↦ by
          have hv := congrArg Fin.val h
          dsimp [e_prev] at hv
          omega
        have hS_e : S i e_last = 0 := by rw [hS_last_col i, ite_eq_right hi_ne_prev]
        rw [hS_e, zero_mul, add_zero]
        by_cases hj : (j : ℕ) < m
        · let j0 : Fin m := ⟨j, hj⟩
          have hj0_eq : Fin.castSucc j0 = j := Fin.ext rfl
          rw [Finset.sum_eq_single j0]
          · have hQ1 : Q₁_inv (Fin.castSucc j0) j = 1 := by
              dsimp [Q₁_inv]
              rw [ite_eq_left j0.isLt, ite_eq_left hj0_eq]
            rw [hQ1, mul_one, hj0_eq, hS_entry i j]
            have he1 : ¬ (i = e_prev ∧ j = e_prev) := fun h ↦ hi_ne_prev h.1
            have he2 : ¬ (i = e_prev ∧ j = e_last) := fun h ↦ hi_ne_prev h.1
            simp only [hi_m, hj, ↓reduceDIte, he1, he2, ↓reduceIte, add_zero]
            exact hA₀R_rows ⟨i, hi_m⟩ j0 hi1
          · intro l _ hl
            have hne : Fin.castSucc l ≠ j := fun h ↦ hl (Fin.ext (by
              have hv := congrArg Fin.val h
              simpa [j0] using hv))
            have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
            rw [hQ0, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ j0) hmem
        · have hzero : (∑ l : Fin m, S i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = 0 := by
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have hne : Fin.castSucc l ≠ j := fun h ↦ hj (h ▸ l.isLt)
            have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
            rw [hQ0, mul_zero]
          have hj_ne : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
          simp [hi_m, hzero, hj_ne]
      · by_cases hi' : (i : ℕ) = m - 1
        · have hi_m : (i : ℕ) < m := by omega
          have hi_eq_prev : i = e_prev := Fin.ext hi'
          have hS_e : S i e_last = 1 := by rw [hS_last_col i, ite_eq_left hi_eq_prev]
          by_cases hj : (j : ℕ) < m
          · let j0 : Fin m := ⟨j, hj⟩
            have hj0_eq : Fin.castSucc j0 = j := Fin.ext rfl
            have hsum_j :
                (∑ l : Fin m, S i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = S i j := by
              rw [Finset.sum_eq_single j0]
              · have hQ1 : Q₁_inv (Fin.castSucc j0) j = 1 := by
                  dsimp [Q₁_inv]
                  rw [ite_eq_left j0.isLt, ite_eq_left hj0_eq]
                rw [hQ1, mul_one, hj0_eq]
              · intro l _ hl
                have hne : Fin.castSucc l ≠ j := fun h ↦ hl (Fin.ext (by
                  have hv := congrArg Fin.val h
                  simpa [j0] using hv))
                have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
                rw [hQ0, mul_zero]
              · intro hmem
                exact absurd (Finset.mem_univ j0) hmem
            have hQinv_ej : Q₁_inv e_last j = -q_row j := by
              simp [Q₁_inv, e_last, hj]
            rw [hsum_j, hS_e, one_mul, hQinv_ej]
            have hij_eq : (⟨i, hi_m⟩ : Fin m) = mLast := Fin.ext hi'
            have hje : j ≠ e_last := fun h ↦ (by
              have hv := congrArg Fin.val h
              dsimp [e_last] at hv
              omega : False)
            have he2 : ¬ (i = e_prev ∧ j = e_last) := fun h ↦ hje h.2
            have hj_ne : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
            simp only [hi_m, ↓reduceDIte, hj_ne, ↓reduceIte]
            by_cases hj_prev : (j : ℕ) = m - 1
            · have hj_eq_prev : j = e_prev := Fin.ext hj_prev
              have hj0_last : j0 = mLast := Fin.ext hj_prev
              have hq_val : q_row j = t₀ := by
                have h1 : ¬ ((j : ℕ) + 1 < m) := by omega
                change (if hj' : (j : ℕ) + 1 < m then a ⟨j, by omega⟩
                  else if (j : ℕ) = m - 1 then t₀ else 1) = t₀
                rw [dite_eq_right h1, ite_eq_left hj_prev]
              have hS_val : S i j = a mLast + 1 := by
                rw [hS_entry i j, dite_eq_left hi_m, dite_eq_left hj,
                  ite_eq_left ⟨hi_eq_prev, hj_eq_prev⟩, ite_eq_right he2, add_zero]
                change (A₀R ^ p) ⟨i, hi_m⟩ j0 + 1 = a mLast + 1
                rw [hij_eq, hj0_last]
              rw [hS_val, hq_val]
              dsimp [t₀]
              ring
            · have hj_lt1 : (j : ℕ) < m - 1 := by omega
              have hne_prev : j ≠ e_prev := fun h ↦ hj_prev (congrArg Fin.val h)
              have hq_val : q_row j = a j0 := by
                have h1 : (j : ℕ) + 1 < m := by omega
                change (if hj' : (j : ℕ) + 1 < m then a ⟨j, by omega⟩
                  else if (j : ℕ) = m - 1 then t₀ else 1) = a j0
                rw [dite_eq_left h1]
              have he1 : ¬ (i = e_prev ∧ j = e_prev) := fun h ↦ hne_prev h.2
              have hS_val : S i j = a j0 := by
                rw [hS_entry i j, dite_eq_left hi_m, dite_eq_left hj,
                  ite_eq_right he1, ite_eq_right he2, add_zero, add_zero]
                change (A₀R ^ p) ⟨i, hi_m⟩ j0 = a j0
                rw [hij_eq]
              rw [hS_val, hq_val]
              ring
          · have hjm : j = e_last := Fin.ext (by dsimp [e_last]; omega)
            have hsum0 :
                (∑ l : Fin m, S i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = 0 := by
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have hne : Fin.castSucc l ≠ j := fun h ↦ hj (h ▸ l.isLt)
              have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
              rw [hQ0, mul_zero]
            have hQinv_ee : Q₁_inv e_last j = 1 := by
              rw [hjm]
              simp [Q₁_inv, e_last]
            have hj_eq : (j : ℕ) = (i : ℕ) + 1 := by omega
            rw [hsum0, zero_add, hS_e, hQinv_ee, mul_one]
            simp [hi_m, hj_eq]
        · have him : i = e_last := Fin.ext (by dsimp [e_last]; omega)
          have him_m : ¬ (i : ℕ) < m := by dsimp [e_last] at him; rw [him]; omega
          have hi_ne_prev : i ≠ e_prev := fun h ↦ hi' (congrArg Fin.val h)
          have hS_e : S i e_last = 0 := by rw [hS_last_col i, ite_eq_right hi_ne_prev]
          rw [hS_e, zero_mul, add_zero]
          by_cases hj : (j : ℕ) < m
          · let j0 : Fin m := ⟨j, hj⟩
            have hj0_eq : Fin.castSucc j0 = j := Fin.ext rfl
            rw [Finset.sum_eq_single j0]
            · have hQ1 : Q₁_inv (Fin.castSucc j0) j = 1 := by
                dsimp [Q₁_inv]
                rw [ite_eq_left j0.isLt, ite_eq_left hj0_eq]
              rw [hQ1, mul_one, hj0_eq, hS_entry i j]
              have h1 : ¬ (i = e_prev ∧ j = e_prev) := fun h ↦ hi_ne_prev h.1
              have h2 : ¬ (i = e_prev ∧ j = e_last) := fun h ↦ hi_ne_prev h.1
              rw [dite_eq_right him_m, dite_eq_left hj, ite_eq_right h1, ite_eq_right h2,
                add_zero, add_zero, dite_eq_right him_m]
            · intro l _ hl
              have hne : Fin.castSucc l ≠ j := fun h ↦ hl (Fin.ext (by
                have hv := congrArg Fin.val h
                simpa [j0] using hv))
              have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
              rw [hQ0, mul_zero]
            · intro hmem
              exact absurd (Finset.mem_univ j0) hmem
          · have hsum0 :
                (∑ l : Fin m, S i (Fin.castSucc l) * Q₁_inv (Fin.castSucc l) j) = 0 := by
              refine Finset.sum_eq_zero fun l _ ↦ ?_
              have hne : Fin.castSucc l ≠ j := fun h ↦ hj (h ▸ l.isLt)
              have hQ0 : Q₁_inv (Fin.castSucc l) j = 0 := by simp [Q₁_inv, l.isLt, hne]
              rw [hQ0, mul_zero]
            simp [him_m, hj, hsum0]
    ext i j
    rw [Matrix.mul_assoc]
    by_cases hi : (i : ℕ) < m
    · have hi_lt : (i : ℕ) + 1 < m + 1 := by omega
      have hQ1_row_lt : (Q₁ * (S * Q₁_inv)) i j = (S * Q₁_inv) i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp [Q₁, hi]
        · intro l _ hl
          simp [Q₁, hi, hl.symm]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      rw [hQ1_row_lt, hSQ i j, dite_eq_left hi]
      exact (hQH_rows i j hi_lt).symm
    · have him : i = e_last := Fin.ext (by dsimp [e_last]; omega)
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      change (∑ l : Fin m, Q₁ i (Fin.castSucc l) * (S * Q₁_inv) (Fin.castSucc l) j) +
          Q₁ i e_last * (S * Q₁_inv) e_last j = C_H i j
      have hQ1_last : Q₁ i e_last = 1 := by
        simp [Q₁, him, hq_last]
      have hrow_term : ∀ l : Fin m,
          Q₁ i (Fin.castSucc l) * (S * Q₁_inv) (Fin.castSucc l) j =
            if (l : ℕ) + 1 = (j : ℕ) then q_row (Fin.castSucc l) else 0 := by
        intro l
        rw [hSQ (Fin.castSucc l) j]
        simp only [Q₁, Matrix.of_apply, hi, ↓reduceIte, Fin.val_castSucc]
        rw [dite_eq_left l.isLt]
        by_cases hj : (j : ℕ) = (l : ℕ) + 1
        · rw [ite_eq_left hj, ite_eq_left hj.symm, mul_one]
        · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj h.symm), mul_zero]
      simp_rw [hrow_term]
      by_cases hj : (j : ℕ) < m
      · by_cases hj0 : (j : ℕ) = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hsum0 :
              (∑ l : Fin m, if (l : ℕ) + 1 = (j : ℕ) then q_row (Fin.castSucc l) else 0) = 0 := by
            refine Finset.sum_eq_zero fun l _ ↦ ite_eq_right (by omega)
          have hSQ_e : (S * Q₁_inv) e_last j = w ⟨j, hj⟩ := by
            rw [hSQ e_last j]
            simp [e_last, hj]
          have hw_val : w ⟨j, hj⟩ = C_H i j := by
            have h0 : (⟨(j : ℕ), hj⟩ : Fin m).val = 0 := hj0
            change (if hj' : (⟨(j : ℕ), hj⟩ : Fin m).val = 0 then C_H ⟨m, by omega⟩ ⟨0, by omega⟩
              else _) = C_H i j
            rw [dite_eq_left h0]
            exact congrArg₂ C_H him.symm hj_eq.symm
          rw [hsum0, zero_add, hQ1_last, one_mul, hSQ_e, hw_val]
        · let l0 : Fin m := ⟨(j : ℕ) - 1, by omega⟩
          have hsum_l0 :
              (∑ l : Fin m, if (l : ℕ) + 1 = (j : ℕ) then q_row (Fin.castSucc l) else 0) =
                q_row (Fin.castSucc l0) := by
            rw [Finset.sum_eq_single l0]
            · rw [ite_eq_left (by dsimp [l0]; omega)]
            · intro l _ hl
              refine ite_eq_right fun h ↦ hl (Fin.ext ?_)
              dsimp [l0]
              omega
            · intro hmem
              exact absurd (Finset.mem_univ l0) hmem
          have hq_l0 : q_row (Fin.castSucc l0) = a l0 := by
            dsimp [q_row]
            split_ifs with hlt heq
            · exact congrArg a (Fin.ext rfl)
            · exfalso; dsimp [l0] at hlt; omega
            · exfalso; dsimp [l0] at hlt; omega
          have hSQ_e : (S * Q₁_inv) e_last j = w ⟨j, hj⟩ := by
            rw [hSQ e_last j]
            simp [e_last, hj]
          have hw_val : w ⟨j, hj⟩ = C_H ⟨m, by omega⟩ j - a l0 := by
            have hje : (Fin.castSucc ⟨j, hj⟩ : Fin (m + 1)) = j := Fin.ext rfl
            dsimp [w, l0]
            change (if hj' : (j : ℕ) = 0 then C_H ⟨m, by omega⟩ ⟨0, by omega⟩
              else C_H ⟨m, by omega⟩ (Fin.castSucc ⟨j, hj⟩) - a ⟨(j : ℕ) - 1, by omega⟩) =
              C_H ⟨m, by omega⟩ j - a ⟨(j : ℕ) - 1, by omega⟩
            rw [dite_eq_right hj0, hje]
          rw [hsum_l0, hq_l0, hQ1_last, one_mul, hSQ_e, hw_val, him]
          change a l0 + (C_H ⟨m, by omega⟩ j - a l0) = C_H e_last j
          ring
      · have hjm : j = e_last := Fin.ext (by dsimp [e_last]; omega)
        let l_prev : Fin m := mLast
        have hsum_prev :
            (∑ l : Fin m, if (l : ℕ) + 1 = (j : ℕ) then q_row (Fin.castSucc l) else 0) =
              q_row (Fin.castSucc l_prev) := by
          rw [Finset.sum_eq_single l_prev]
          · simp [l_prev, mLast, hjm, e_last, hm]
          · intro l _ hl
            refine ite_eq_right fun h ↦ hl (Fin.ext ?_)
            dsimp [l_prev, mLast, e_last] at h ⊢
            rw [hjm] at h
            dsimp [e_last] at h
            omega
          · intro hmem
            exact absurd (Finset.mem_univ l_prev) hmem
        have hq_prev : q_row (Fin.castSucc l_prev) = t₀ := by
          dsimp [q_row]
          split_ifs with h1 h2
          · exfalso; dsimp [l_prev, mLast] at h1; omega
          · rfl
          · exfalso; apply h2; dsimp [l_prev, mLast]
        have hSQ_e : (S * Q₁_inv) e_last j = 0 := by
          rw [hSQ e_last j]
          simp [e_last, hj]
        rw [hsum_prev, hq_prev, hQ1_last, one_mul, hSQ_e, add_zero, him, hjm]
        exact hCH_last.symm
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Q_H⁻¹ * Q₁
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) R := Q₁_inv * Q_H
  have hVU : V * U = 1 := by
    calc
      V * U = Q₁_inv * (Q_H * Q_H⁻¹) * Q₁ := by simp only [V, U, Matrix.mul_assoc]
      _ = Q₁_inv * 1 * Q₁ := by rw [Matrix.mul_nonsing_inv Q_H hQH_det]
      _ = 1 := by rw [Matrix.mul_one, hQ₁_inv_mul]
  refine ⟨U * X * V, U * Y * V, ?_⟩
  rw [conj_pow_eq_of_mul_eq_one' U V X hVU hp.one_le,
    conj_pow_eq_of_mul_eq_one' U V Y hVU hp.one_le, hYp]
  have hadd : U * X ^ p * V + U * Y * V = U * S * V := by
    dsimp [S]
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hadd]
  have hUSV : U * S * V = Q_H⁻¹ * (Q₁ * S * Q₁_inv) * Q_H := by
    dsimp [U, V]
    simp only [Matrix.mul_assoc]
  rw [hUSV, hS_eq]
  dsimp [C_H]
  calc
    H = (Q_H⁻¹ * Q_H) * H * (Q_H⁻¹ * Q_H) := by
      rw [Matrix.nonsing_inv_mul Q_H hQH_det, Matrix.one_mul, Matrix.mul_one]
    _ = Q_H⁻¹ * (Q_H * H * Q_H⁻¹) * Q_H := by simp only [Matrix.mul_assoc]

namespace Matrix

/-- **Richman's five-power decomposition for prime exponents**: for any commutative ring `R`,
prime `p ≤ n`, and matrix `M : Matrix (Fin n) (Fin n) R` with
`M.trace ∈ Ring.wittGhostSubring p 1 R` (equivalently `M.trace = x₀ ^ p + p * x₁`), `M` is a sum
of **five** `p`-th powers in `Matrix (Fin n) (Fin n) R`. -/
theorem exists_fin_five_pow_sum_of_prime_mem_wittGhostSubring {R : Type*} [CommRing R] {n p : ℕ}
    (hpn : p ≤ n) (hp : Nat.Prime p) (M : Matrix (Fin n) (Fin n) R)
    (hc : have : Fact p.Prime := ⟨hp⟩
      M.trace ∈ Ring.wittGhostSubring p 1 R) :
    ∃ A : Fin 5 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 5, A i ^ p := by
  have hn : 2 ≤ n := le_trans hp.two_le hpn
  have hm : 1 ≤ n - 1 := by omega
  obtain ⟨A₀, hA₀_det, hA₀_rows⟩ := exists_prime_pow_upperHessenberg_int hm hp
  let t₀Z : ℤ := (A₀ ^ p) ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ + 1
  let t₀ : R := (t₀Z : R)
  have hc_sub : ∀ q : ℕ, (hq : Nat.Prime q) → q ∣ p →
      have : Fact q.Prime := ⟨hq⟩
      M.trace - 2 * t₀ ∈ Ring.wittGhostSubring q (p.factorization q) R := by
    intro q hq hqp
    obtain rfl : p = q := ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
    let _ : Fact p.Prime := ⟨hp⟩
    have hfact : p.factorization p = 1 := hp.factorization_self
    rw [hfact]
    refine sub_mem hc ?_
    have hcast : 2 * t₀ = ((2 * t₀Z : ℤ) : R) := by
      dsimp [t₀]
      push_cast
      rfl
    rw [hcast]
    exact Ring.intCast_mem_wittGhostSubring p 1 (2 * t₀Z)
  obtain ⟨CF, hCF⟩ := exists_companion_trace_pow_eq_of_mem_wittGhostSubring hp.two_le
    (M.trace - 2 * t₀) hc_sub
  let C₀ : Matrix (Fin n) (Fin n) R := embedBlock hpn CF
  let M' : Matrix (Fin n) (Fin n) R := M - C₀ ^ p
  have hM'_tr : M'.trace = 2 * t₀ := by
    rw [Matrix.trace_sub]
    dsimp [C₀]
    rw [embedBlock_pow hpn CF hp.one_le, embedBlock_trace, hCF]
    ring
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    if (i : ℕ) + 1 < (j : ℕ) then 0
    else if (j : ℕ) = (i : ℕ) + 1 then 1
    else if i = j then if (i : ℕ) + 1 = n then t₀ else 0
    else if (i : ℕ) = (j : ℕ) + 1 then M' i j - 1
    else M' i j
  let B : Matrix (Fin n) (Fin n) R := M' - A
  have hA_super : ∀ (i : ℕ) (hi : i + 1 < n), A ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 := by
    intro i hi
    simp [A]
  have hA_upper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = 0 := by
    intro i j hij
    simp [A, hij]
  have hA_tr : A.trace = t₀ := by
    rw [Matrix.trace]
    let last : Fin n := ⟨n - 1, by omega⟩
    change (∑ i : Fin n, A i i) = t₀
    rw [Finset.sum_eq_single last]
    · dsimp [A, last]
      have h1 : ¬ ((n - 1) + 1 < n - 1) := by omega
      have h2 : n - 1 ≠ (n - 1) + 1 := by omega
      have h3 : (n - 1) + 1 = n := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_left h3]
    · intro i _ hne
      have hi_ne : (i : ℕ) + 1 ≠ n := by
        intro h
        exact hne (Fin.ext (by dsimp [last]; omega))
      dsimp [A]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right hi_ne]
    · intro hmem
      exact absurd (Finset.mem_univ last) hmem
  have hB_super : ∀ (i : ℕ) (hi : i + 1 < n), Bᵀ ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 := by
    intro i hi
    change M' ⟨i + 1, hi⟩ ⟨i, by omega⟩ - A ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 1
    dsimp only [A, Matrix.of_apply]
    have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne, ite_eq_left rfl]
    ring
  have hB_upper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → Bᵀ i j = 0 := by
    intro i j hij
    change M' j i - A j i = 0
    dsimp only [A, Matrix.of_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun h ↦ by subst h; omega), ite_eq_right (by omega), sub_self]
  have hB_tr : Bᵀ.trace = t₀ := by
    rw [Matrix.trace_transpose]
    dsimp [B]
    rw [Matrix.trace_sub, hM'_tr, hA_tr]
    ring
  have ht₀_eq : t₀ = (((A₀ ^ p) ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩ : ℤ) : R) + 1 := by
    dsimp [t₀, t₀Z]
    push_cast
    rfl
  obtain ⟨X₁, X₂, hX⟩ :=
    upperHessenberg_trace_add_two_pow_sum_of_prime hn hp A hA_super hA_upper A₀ hA₀_det hA₀_rows
      (hA_tr.trans ht₀_eq)
  obtain ⟨Y₁, Y₂, hY⟩ :=
    upperHessenberg_trace_add_two_pow_sum_of_prime hn hp Bᵀ hB_super hB_upper A₀ hA₀_det hA₀_rows
      (hB_tr.trans ht₀_eq)
  refine ⟨![C₀, X₁, X₂, Y₁ᵀ, Y₂ᵀ], ?_⟩
  have hB_eq : B = Y₁ᵀ ^ p + Y₂ᵀ ^ p := by
    have hT := congrArg Matrix.transpose hY
    rw [Matrix.transpose_transpose, Matrix.transpose_add] at hT
    simpa [Matrix.transpose_pow] using hT
  have hM_sum : M = C₀ ^ p + (A + B) := by
    dsimp [B, M']
    abel
  rw [hM_sum, hX, hB_eq]
  simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  abel

/-- **Richman's theorem (prime exponent)**: for any commutative ring `R`, prime `p ≤ n`, and
matrix `M : Matrix (Fin n) (Fin n) R`, the following are equivalent:
1. `M` is a sum of `p`-th powers in `Matrix (Fin n) (Fin n) R`.
2. `M` is a sum of **five** `p`-th powers in `Matrix (Fin n) (Fin n) R`.
3. `M.trace ∈ Ring.wittGhostSubring p 1 R` (i.e., `M.trace = x₀ ^ p + p * x₁`). -/
theorem tfae_mem_powerSumAddSubmonoid_richman_prime {R : Type*} [CommRing R] {n p : ℕ}
    (hpn : p ≤ n) (hp : Nat.Prime p) (M : Matrix (Fin n) (Fin n) R) :
    [M ∈ powerSumAddSubmonoid (Fin n) R p,
     ∃ A : Fin 5 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 5, A i ^ p,
     have : Fact p.Prime := ⟨hp⟩
     M.trace ∈ Ring.wittGhostSubring p 1 R].TFAE := by
  tfae_have 2 → 1 := by
    rintro ⟨A, rfl⟩
    exact AddSubmonoid.sum_mem _ fun i _ ↦ pow_mem_powerSumAddSubmonoid p (A i)
  tfae_have 3 → 2 := fun hc ↦ exists_fin_five_pow_sum_of_prime_mem_wittGhostSubring hpn hp M hc
  tfae_have 1 → 3 := by
    intro hM
    let _ : Fact p.Prime := ⟨hp⟩
    have htr := (mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring hpn hp.two_le M).mp
      hM p hp dvd_rfl
    rwa [hp.factorization_self] at htr
  tfae_finish

/-- For any commutative ring `R`, prime `p ≤ n`, and matrix `M : Matrix (Fin n) (Fin n) R`,
`M` is a sum of `p`-th powers if and only if `M.trace ∈ Ring.wittGhostSubring p 1 R`. -/
theorem mem_powerSumAddSubmonoid_iff_mem_wittGhostSubring_of_prime {R : Type*} [CommRing R]
    {n p : ℕ} (hpn : p ≤ n) (hp : Nat.Prime p) (M : Matrix (Fin n) (Fin n) R) :
    M ∈ powerSumAddSubmonoid (Fin n) R p ↔
      have : Fact p.Prime := ⟨hp⟩
      M.trace ∈ Ring.wittGhostSubring p 1 R :=
  (tfae_mem_powerSumAddSubmonoid_richman_prime hpn hp M).out 1 3

end Matrix

end FivePowerDecomp

