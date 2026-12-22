module

public import PaperLib.LinearAlgebra.Determinant.LowerHessenberg
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# Colleague Matrices and Chebyshev Polynomial Linearizations

This module develops lower Hessenberg transpose/adjoint characterizations, finite Chebyshev
polynomial expansions of the first kind, Good's symmetric Chebyshev–Jacobi operator
`colleagueJacobi`, rank-one colleague matrices `colleagueMatrix`, and Good's linearization theorem
(Good, *Q. J. Math.* 12 (1961), 61–68; Trefethen, *Approximation Theory and Approximation
Practice*, SIAM, 2013, Chapter 18).

## Main declarations

- **Lower Hessenberg**: `Matrix.isLowerHessenberg_fin_iff`,
  `Matrix.isLowerHessenberg_transpose`, `Matrix.isUpperHessenberg_transpose_iff`,
  `Matrix.isLowerHessenberg_conjTranspose`.
- **Chebyshev expansions**: `Polynomial.Chebyshev.chebyshevCombo`,
  `Polynomial.Chebyshev.monicChebyshevCombo`, `Polynomial.Chebyshev.eval_T_half_add_inv`,
  `Polynomial.Chebyshev.abs_le_one_of_eval_T_eq_zero`,
  `Polynomial.Chebyshev.existsUnique_monicChebyshevCombo`.
- **Colleague linearization**: `Matrix.colleagueJacobi`, `Matrix.colleagueVec`,
  `Matrix.colleagueMatrix`, `Matrix.colleagueChebyshevVec`,
  `Matrix.sub_colleagueMatrix_mulVec_colleagueChebyshevVec`, `Matrix.det_sub_colleagueMatrix`,
  `Matrix.charpoly_colleagueMatrix`, `Matrix.adjugate_sub_colleagueJacobi_mulVec_last`,
  `Matrix.abs_eigenvalues_colleagueJacobi_le_one`.

## References

* Kirill Serkh, Vladimir Rokhlin, *A Provably Componentwise Backward Stable $O(n^2)$ QR
  Algorithm for the Diagonalization of Colleague Matrices*, arXiv:2102.12186 (2021) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### 1. Lower Hessenberg Matrices -/

namespace Matrix

section LowerHessenberg
variable {R : Type*} {n : ℕ}

section Zero
variable [Zero R]

/-- Characterization of `Matrix.IsLowerHessenberg` on `Fin n`. -/
theorem isLowerHessenberg_fin_iff {M : Matrix (Fin n) (Fin n) R} :
    M.IsLowerHessenberg ↔ ∀ i j : Fin n, (i : ℕ) + 1 < j → M i j = 0 :=
  isLowerHessenberg_iff

/-- The transpose of `M` is lower Hessenberg if and only if `M` is upper Hessenberg. -/
@[simp, grind =] theorem isLowerHessenberg_transpose {M : Matrix (Fin n) (Fin n) R} :
    Mᵀ.IsLowerHessenberg ↔ M.IsUpperHessenberg := by
  simpa only [transpose_transpose] using isLowerHessenberg_iff_transpose_isUpperHessenberg Mᵀ

/-- The transpose of `M` is upper Hessenberg if and only if `M` is lower Hessenberg. -/
theorem isUpperHessenberg_transpose_iff {M : Matrix (Fin n) (Fin n) R} :
    Mᵀ.IsUpperHessenberg ↔ M.IsLowerHessenberg :=
  (isLowerHessenberg_iff_transpose_isUpperHessenberg M).symm

end Zero

/-- The conjugate transpose of `M` is lower Hessenberg if and only if `M` is upper Hessenberg. -/
@[simp, grind =] theorem isLowerHessenberg_conjTranspose [AddMonoid R] [StarAddMonoid R]
    {M : Matrix (Fin n) (Fin n) R} : Mᴴ.IsLowerHessenberg ↔ M.IsUpperHessenberg := by
  simp only [isLowerHessenberg_iff, isUpperHessenberg_iff, Fin.orderSucc_lt_iff,
    conjTranspose_apply, star_eq_zero]
  exact ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

end LowerHessenberg
end Matrix

/-! ### 2. Chebyshev Polynomial Combinations, Joukowski Identity, and Root Confinement -/

namespace Polynomial.Chebyshev

section CommRing
variable {R : Type*} [CommRing R]

/-- Finite Chebyshev series `∑_{j = 0}^n a_j T_j` of degree at most `n`. -/
noncomputable def chebyshevCombo {n : ℕ} (a : Fin (n + 1) → R) : Polynomial R :=
  ∑ j : Fin (n + 1), Polynomial.C (a j) * T R j

theorem chebyshevCombo_def {n : ℕ} (a : Fin (n + 1) → R) :
    chebyshevCombo a = ∑ j : Fin (n + 1), Polynomial.C (a j) * T R j := by rfl

@[simp, grind =] theorem eval_chebyshevCombo {n : ℕ} (a : Fin (n + 1) → R) (x : R) :
    (chebyshevCombo a).eval x = ∑ j : Fin (n + 1), a j * (T R j).eval x := by
  rw [chebyshevCombo_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

/-- Normalized Chebyshev combination `T_n + ∑_{j = 0}^{n - 1} c_j T_j`. -/
noncomputable def monicChebyshevCombo {n : ℕ} (c : Fin n → R) : Polynomial R :=
  T R n + ∑ j : Fin n, Polynomial.C (c j) * T R j

theorem monicChebyshevCombo_def {n : ℕ} (c : Fin n → R) :
    monicChebyshevCombo c = T R n + ∑ j : Fin n, Polynomial.C (c j) * T R j := by rfl

@[simp, grind =] theorem eval_monicChebyshevCombo {n : ℕ} (c : Fin n → R) (x : R) :
    (monicChebyshevCombo c).eval x = (T R n).eval x + ∑ j : Fin n, c j * (T R j).eval x := by
  rw [monicChebyshevCombo_def, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]; simp

@[simp, grind =] theorem monicChebyshevCombo_zero (n : ℕ) :
    monicChebyshevCombo (0 : Fin n → R) = T R n := by simp [monicChebyshevCombo_def]

end CommRing

/-- Over a field `K`, a Chebyshev series `chebyshevCombo a` with `a (Fin.last n) ≠ 0` factors as
`C (a (Fin.last n)) * monicChebyshevCombo (fun j ↦ a j.castSucc / a (Fin.last n))`. -/
theorem chebyshevCombo_eq_smul_monicChebyshevCombo {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n + 1) → K) (ha : a (Fin.last n) ≠ 0) :
    chebyshevCombo a = Polynomial.C (a (Fin.last n)) *
      monicChebyshevCombo (fun j : Fin n ↦ a j.castSucc / a (Fin.last n)) := by
  rw [chebyshevCombo_def, Fin.sum_univ_castSucc, Fin.val_last, monicChebyshevCombo_def, mul_add,
    Finset.mul_sum, add_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.val_castSucc, ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ _ ha]

/-- **Joukowski evaluation identity**: over any field `K` with `2 ≠ 0`, evaluating `T K k` at
`(w + w⁻¹) / 2` for `w ≠ 0` gives `(w ^ k + (w⁻¹) ^ k) / 2`. -/
theorem eval_T_half_add_inv {K : Type*} [Field K] [NeZero (2 : K)] {w : K} (hw : w ≠ 0) (k : ℕ) :
    (T K k).eval ((w + w⁻¹) / 2) = (w ^ k + (w⁻¹) ^ k) / 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, pow_zero]
    rw [← two_mul, mul_div_cancel_left₀ _ h2]
  | one => simp
  | more m ih0 ih1 =>
    rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by omega, T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega, ih1, ih0]
    have hw1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw; have hw2 : w⁻¹ * w = 1 := inv_mul_cancel₀ hw
    calc
      2 * ((w + w⁻¹) / 2) * ((w ^ (m + 1) + (w⁻¹) ^ (m + 1)) / 2) - (w ^ m + (w⁻¹) ^ m) / 2
        = ((w + w⁻¹) * (w ^ (m + 1) + (w⁻¹) ^ (m + 1)) - (w ^ m + (w⁻¹) ^ m)) / 2 := by field_simp
      _ = (w ^ (m + 2) + (w⁻¹) ^ (m + 2)) / 2 := by
            congr 1; simp only [pow_succ']; linear_combination (w⁻¹) ^ m * hw1 + w ^ m * hw2

/-- Every real root of `T ℝ k` for `1 ≤ k` lies in `[-1, 1]`. -/
theorem abs_le_one_of_eval_T_eq_zero {x : ℝ} {k : ℕ} (hk : 1 ≤ k) (h0 : (T ℝ k).eval x = 0) :
    |x| ≤ 1 :=
  (abs_eval_T_real_le_one_iff (n := (k : ℤ)) (by omega) x).mpr
    (by rw [h0, abs_zero]; exact zero_le_one)

private lemma chebyshevTBasis_repr_of_sum {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (c : Fin m → K) (j : Fin m) :
    (@chebyshevTBasis K _ _ (invertibleOfNonzero two_ne_zero)).repr
      (∑ i : Fin m, Polynomial.C (c i) * T K i) j = c j := by
  let b : Module.Basis ℕ K K[X] := @chebyshevTBasis K _ _ (invertibleOfNonzero two_ne_zero)
  have hb : ∀ k : ℕ, b k = T K k := @chebyshevTBasis_apply K _ _ (invertibleOfNonzero two_ne_zero)
  have hsum : (∑ i : Fin m, Polynomial.C (c i) * T K i) = ∑ i : Fin m, c i • b i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hb, Polynomial.smul_eq_C_mul]
  change FunLike.evalLinearMap K (ℕ →₀ K) (j : ℕ) (b.repr _) = c j
  rw [hsum, map_sum, map_sum]
  simp only [FunLike.evalLinearMap_apply, map_smul, b.repr_self, smul_eq_mul, Finsupp.single_apply,
    Fin.val_eq_val]
  simp

private lemma exists_sum_T_of_degree_lt {K : Type*} [Field K] [CharZero K] :
    ∀ {m : ℕ} {p : Polynomial K}, p.degree < (m : WithBot ℕ) →
      ∃ c : Fin m → K, p = ∑ j : Fin m, Polynomial.C (c j) * T K j
  | 0, p, hp => ⟨Fin.elim0, by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hp; ext k; simpa using hp k (Nat.zero_le k)⟩
  | m + 1, p, hp => by
      have hpow : (2 : K) ^ (m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      let am : K := p.coeff m / (2 : K) ^ (m - 1)
      let p' : Polynomial K := p - Polynomial.C am * T K m
      have hp' : p'.degree < (m : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro k hmk
        simp only [p', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hmk with rfl | hlt
        · have h1 : (T K m).coeff (T K m).natDegree = (T K m).leadingCoeff :=
            Polynomial.coeff_natDegree
          have hlc : (T K m).coeff m = (2 : K) ^ (m - 1) := by
            simpa [natDegree_T, leadingCoeff_T] using h1
          rw [hlc, div_mul_cancel₀ _ hpow, sub_self]
        · rw [(Polynomial.degree_lt_iff_coeff_zero _ _).mp hp k (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_T] using hlt),
            mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := exists_sum_T_of_degree_lt hp'
      refine ⟨Fin.snoc c am, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      dsimp only [p'] at hc; exact sub_eq_iff_eq_add.mp hc

/-- Every polynomial `q` over a characteristic-zero field `K` with `(q - T K n).degree < n` admits
a unique representation `q = monicChebyshevCombo c` via `chebyshevTBasis`. -/
theorem existsUnique_monicChebyshevCombo_of_degree_sub_lt {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {q : Polynomial K} (hq : (q - T K n).degree < n) :
    ∃! c : Fin n → K, q = monicChebyshevCombo c := by
  obtain ⟨c, hc⟩ := exists_sum_T_of_degree_lt hq
  refine ⟨c, by dsimp only; rw [monicChebyshevCombo_def, ← hc, add_sub_cancel], fun c' hc' ↦ ?_⟩
  ext j
  have heq : (∑ i : Fin n, Polynomial.C (c' i) * T K i) =
      ∑ i : Fin n, Polynomial.C (c i) * T K i := by
    rw [← hc, hc', monicChebyshevCombo_def, add_sub_cancel_left]
  rw [← chebyshevTBasis_repr_of_sum c' j, heq, chebyshevTBasis_repr_of_sum]

/-- Every polynomial `q` of degree `n` and leading coefficient `2 ^ (n - 1)` over a
characteristic-zero field `K` admits a unique representation `q = monicChebyshevCombo c`. -/
theorem existsUnique_monicChebyshevCombo {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : Polynomial K} (hq_deg : q.natDegree = n)
    (hq_lead : q.leadingCoeff = (2 : K) ^ (n - 1)) :
    ∃! c : Fin n → K, q = monicChebyshevCombo c := by
  have hq_ne : q ≠ 0 := fun h0 ↦
    pow_ne_zero (n - 1) (two_ne_zero (α := K)) (by simpa [h0] using hq_lead.symm)
  have hdeg_eq : q.degree = (T K n).degree := by
    rw [Polynomial.degree_eq_natDegree hq_ne, hq_deg, degree_T, Int.natAbs_natCast]
  have hlc_eq : q.leadingCoeff = (T K n).leadingCoeff := by
    rw [hq_lead, leadingCoeff_T, Int.natAbs_natCast]
  exact existsUnique_monicChebyshevCombo_of_degree_sub_lt
    (by simpa [Polynomial.degree_eq_natDegree hq_ne, hq_deg] using
      Polynomial.degree_sub_lt_left hdeg_eq hq_ne hlc_eq)

end Polynomial.Chebyshev

/-! ### 3. Colleague Jacobi Matrix, Colleague Vector, and Colleague Matrix -/

namespace Matrix

section ColleagueDefs
variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- The `n × n` symmetric tridiagonal Chebyshev–Jacobi operator `colleagueJacobi 𝕜 n` with entries
`1 / √2` at `(0, 1)` and `(1, 0)` and `1 / 2` along the remaining adjacent off-diagonals. -/
noncomputable def colleagueJacobi (n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun (i j : Fin n) ↦
    if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then (1 : 𝕜) / (Real.sqrt 2 : 𝕜)
    else if ((i : ℕ) + 1 = (j : ℕ) ∧ 1 ≤ (i : ℕ)) ∨ ((j : ℕ) + 1 = (i : ℕ) ∧ 1 ≤ (j : ℕ)) then
      (1 : 𝕜) / 2
    else 0

variable (𝕜) in
theorem colleagueJacobi_def (n : ℕ) :
    colleagueJacobi 𝕜 n = Matrix.of fun (i j : Fin n) ↦
      if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) then
        (1 : 𝕜) / (Real.sqrt 2 : 𝕜)
      else if ((i : ℕ) + 1 = (j : ℕ) ∧ 1 ≤ (i : ℕ)) ∨ ((j : ℕ) + 1 = (i : ℕ) ∧ 1 ≤ (j : ℕ)) then
        (1 : 𝕜) / 2
      else 0 := by rfl

variable (𝕜) in
private noncomputable def colleagueSuperWeight (k : ℕ) : 𝕜 :=
  if k = 0 then (1 : 𝕜) / (Real.sqrt 2 : 𝕜) else (1 : 𝕜) / 2

private lemma colleagueJacobi_apply_eq_bands {n : ℕ} (i j : Fin n) :
    colleagueJacobi 𝕜 n i j =
      (if (i : ℕ) + 1 = (j : ℕ) then colleagueSuperWeight 𝕜 i else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then colleagueSuperWeight 𝕜 j else 0) := by
  rw [colleagueJacobi_def, of_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_right (by omega : ¬((j : ℕ) + 1 = (i : ℕ))), add_zero]
    by_cases hi0 : (i : ℕ) = 0
    · rw [ite_eq_left (Or.inl ⟨hi0, by omega⟩), colleagueSuperWeight, ite_eq_left hi0]
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl ⟨hij, by omega⟩), colleagueSuperWeight,
        ite_eq_right hi0]
  · rw [ite_eq_right hij, zero_add]; by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · rw [ite_eq_left hji]; by_cases hj0 : (j : ℕ) = 0
      · rw [ite_eq_left (Or.inr ⟨by omega, hj0⟩), colleagueSuperWeight, ite_eq_left hj0]
      · rw [ite_eq_right (by omega), ite_eq_left (Or.inr ⟨hji, by omega⟩), colleagueSuperWeight,
          ite_eq_right hj0]
    · rw [ite_eq_right hji, ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp, grind =]
theorem colleagueJacobi_apply_diag {n : ℕ} (i : Fin n) : colleagueJacobi 𝕜 n i i = 0 := by
  simp [colleagueJacobi_apply_eq_bands]

variable (𝕜) in
/-- The Chebyshev–Jacobi matrix `colleagueJacobi 𝕜 n` is Hermitian. -/
theorem isHermitian_colleagueJacobi (n : ℕ) : (colleagueJacobi 𝕜 n).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, colleagueJacobi_apply_eq_bands, colleagueJacobi_apply_eq_bands,
    star_add, add_comm]
  have hstar (k : ℕ) : star (colleagueSuperWeight 𝕜 k) = colleagueSuperWeight 𝕜 k := by
    simp only [colleagueSuperWeight]; split_ifs <;> simp [RCLike.star_def]
  congr 1 <;> { split_ifs <;> simp [hstar] }

variable (𝕜) in
/-- The Chebyshev–Jacobi matrix `colleagueJacobi 𝕜 n` is lower Hessenberg. -/
theorem isLowerHessenberg_colleagueJacobi (n : ℕ) : (colleagueJacobi 𝕜 n).IsLowerHessenberg := by
  rw [isLowerHessenberg_fin_iff]; intro i j hij
  rw [colleagueJacobi_apply_eq_bands, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

private lemma sum_ite_val_eq {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) (k : ℕ) :
    (∑ j : Fin n, if (j : ℕ) = k then f j else 0) = if hk : k < n then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · have heq (j : Fin n) : ((j : ℕ) = k) ↔ j = ⟨k, hk⟩ :=
      ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
    simp_rw [heq]; simp
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)

private lemma norm_sq_colleagueSuperWeight (k : ℕ) :
    ‖colleagueSuperWeight 𝕜 k‖ ^ 2 = if k = 0 then (1 : ℝ) / 2 else (1 : ℝ) / 4 := by
  simp only [colleagueSuperWeight]; split_ifs
  · rw [norm_div, norm_one, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg 2), div_pow,
      one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
  · rw [norm_div, norm_one, RCLike.norm_ofNat, div_pow]; norm_num

open scoped Matrix.Norms.Frobenius in
/-- For `2 ≤ n`, the squared Frobenius norm of `colleagueJacobi 𝕜 n` equals `n / 2`. -/
theorem frobenius_norm_sq_colleagueJacobi {n : ℕ} (hn : 2 ≤ n) :
    ‖colleagueJacobi 𝕜 n‖ ^ 2 = (n : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]
  have hpoint (i j : Fin (m + 2)) : ‖colleagueJacobi 𝕜 (m + 2) i j‖ ^ 2 =
      (if (i : ℕ) + 1 = (j : ℕ) then ‖colleagueSuperWeight 𝕜 i‖ ^ 2 else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then ‖colleagueSuperWeight 𝕜 j‖ ^ 2 else 0) := by
    rw [colleagueJacobi_apply_eq_bands]
    by_cases hij : (i : ℕ) + 1 = (j : ℕ)
    · have hji : ¬((j : ℕ) + 1 = (i : ℕ)) := by omega
      rw [ite_eq_left hij, ite_eq_left hij, ite_eq_right hji, ite_eq_right hji, add_zero, add_zero]
    · rw [ite_eq_right hij, ite_eq_right hij, zero_add, zero_add]
      by_cases hji : (j : ℕ) + 1 = (i : ℕ)
      · rw [ite_eq_left hji, ite_eq_left hji]
      · rw [ite_eq_right hji, ite_eq_right hji, norm_zero, sq, zero_mul]
  have hinner (i : Fin (m + 2)) :
      (∑ j : Fin (m + 2), if (i : ℕ) + 1 = (j : ℕ) then ‖colleagueSuperWeight 𝕜 i‖ ^ 2 else 0) =
        if hk : (i : ℕ) + 1 < m + 2 then ‖colleagueSuperWeight 𝕜 i‖ ^ 2 else 0 := by
    simp_rw [@eq_comm ℕ ((i : ℕ) + 1)]
    exact sum_ite_val_eq (fun _ : Fin (m + 2) ↦ ‖colleagueSuperWeight 𝕜 i‖ ^ 2) ((i : ℕ) + 1)
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin (m + 2) ↦
    if (j : ℕ) + 1 = (i : ℕ) then ‖colleagueSuperWeight 𝕜 j‖ ^ 2 else 0), ← two_mul]
  simp_rw [hinner]; rw [Fin.sum_univ_castSucc, dite_eq_right (by simp), add_zero]
  have hcast (k : Fin (m + 1)) :
      (if hk : (k.castSucc : ℕ) + 1 < m + 2 then ‖colleagueSuperWeight 𝕜 k.castSucc‖ ^ 2 else 0) =
        ‖colleagueSuperWeight 𝕜 k‖ ^ 2 := by
    rw [Fin.val_castSucc, dite_eq_left (Nat.succ_lt_succ k.isLt)]
  simp_rw [hcast, norm_sq_colleagueSuperWeight]; rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

open scoped Matrix.Norms.Frobenius in
/-- For every dimension `n`, `‖colleagueJacobi 𝕜 n‖ ≤ √n` in Frobenius norm. -/
theorem frobenius_norm_colleagueJacobi_le (n : ℕ) : ‖colleagueJacobi 𝕜 n‖ ≤ Real.sqrt n := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [Subsingleton.elim (colleagueJacobi 𝕜 0) 0]
    · have h1 : colleagueJacobi 𝕜 1 = 0 := by
        ext i j; fin_cases i; fin_cases j; exact colleagueJacobi_apply_diag 0
      simp [h1]
  · rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_colleagueJacobi hn]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The colleague perturbation vector associated to Chebyshev coefficients `c : Fin n → 𝕜`. -/
noncomputable def colleagueVec {n : ℕ} (c : Fin n → 𝕜) : Fin n → 𝕜 :=
  fun (j : Fin n) ↦ if (j : ℕ) = 0 then -(star (c j)) / (Real.sqrt 2 : 𝕜) else -(star (c j)) / 2

theorem colleagueVec_def {n : ℕ} (c : Fin n → 𝕜) : colleagueVec c = fun (j : Fin n) ↦
    if (j : ℕ) = 0 then -(star (c j)) / (Real.sqrt 2 : 𝕜) else -(star (c j)) / 2 := by rfl

@[simp, grind =] theorem colleagueVec_apply_zero {n : ℕ} [NeZero n] (c : Fin n → 𝕜) :
    colleagueVec c 0 = -(star (c 0)) / (Real.sqrt 2 : 𝕜) := by simp [colleagueVec]

@[simp, grind =] theorem colleagueVec_apply_succ {n : ℕ} (c : Fin (n + 1) → 𝕜) (j : Fin n) :
    colleagueVec c j.succ = -(star (c j.succ)) / 2 := by simp [colleagueVec]

private lemma norm_colleagueVec_sq_bounds {n : ℕ} (c : Fin n → 𝕜) (j : Fin n) :
    (1 / 2 : ℝ) ^ 2 * ‖c j‖ ^ 2 ≤ ‖colleagueVec c j‖ ^ 2 ∧
      ‖colleagueVec c j‖ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 * ‖c j‖ ^ 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  simp only [colleagueVec]; split_ifs
  · rw [norm_div, norm_neg, norm_star, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg 2),
      div_pow, div_pow, hs2]
    exact ⟨by nlinarith [sq_nonneg ‖c j‖], by nlinarith [sq_nonneg ‖c j‖]⟩
  · rw [norm_div, norm_neg, norm_star, RCLike.norm_ofNat, div_pow (Real.sqrt 2) 2, hs2]
    exact ⟨by nlinarith [sq_nonneg ‖c j‖], by nlinarith [sq_nonneg ‖c j‖]⟩

/-- Upper Euclidean `ℓ²` norm bound `‖colleagueVec c‖₂ ≤ (√2 / 2) ‖c‖₂`. -/
theorem norm_toLp_colleagueVec_le {n : ℕ} (c : Fin n → 𝕜) :
    ‖WithLp.toLp 2 (colleagueVec c)‖ ≤ (Real.sqrt 2 / 2) * ‖WithLp.toLp 2 c‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (norm_colleagueVec_sq_bounds c j).2

/-- Lower Euclidean `ℓ²` norm bound `(1 / 2) ‖c‖₂ ≤ ‖colleagueVec c‖₂`. -/
theorem le_norm_toLp_colleagueVec {n : ℕ} (c : Fin n → 𝕜) :
    (1 / 2) * ‖WithLp.toLp 2 c‖ ≤ ‖WithLp.toLp 2 (colleagueVec c)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2,
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (norm_colleagueVec_sq_bounds c j).1

/-- Good's `n × n` lower Hessenberg colleague matrix associated to `c : Fin n → 𝕜`. -/
noncomputable def colleagueMatrix {n : ℕ} (c : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun (i j : Fin n) ↦
    colleagueJacobi 𝕜 n i j + (if (i : ℕ) + 1 = n then 1 else 0) * star (colleagueVec c j)

theorem colleagueMatrix_def {n : ℕ} (c : Fin n → 𝕜) :
    colleagueMatrix c = Matrix.of fun (i j : Fin n) ↦
      colleagueJacobi 𝕜 n i j + (if (i : ℕ) + 1 = n then 1 else 0) * star (colleagueVec c j) := by
  rfl

@[simp, grind =] theorem colleagueMatrix_zero (n : ℕ) :
    colleagueMatrix (0 : Fin n → 𝕜) = colleagueJacobi 𝕜 n := by
  ext i j; simp [colleagueMatrix, colleagueVec]

private lemma fin_add_one_eq_iff {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((i : ℕ) + 1 = n) ↔ i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  ⟨fun h ↦ Fin.ext (by dsimp; omega),
    fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩

/-- Rank-one decomposition `colleagueMatrix c = colleagueJacobi 𝕜 n + e_{n - 1} (colleagueVec c)ᴴ`
for `0 < n`. -/
theorem colleagueMatrix_eq_add_vecMulVec {n : ℕ} (hn : 0 < n) (c : Fin n → 𝕜) :
    colleagueMatrix c = colleagueJacobi 𝕜 n +
      vecMulVec (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1) (star (colleagueVec c)) := by
  ext i j
  rw [colleagueMatrix_def, of_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    Pi.single_apply]
  congr 2; by_cases h : (i : ℕ) + 1 = n
  · rw [ite_eq_left h, ite_eq_left ((fin_add_one_eq_iff hn i).mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt (fin_add_one_eq_iff hn i).mpr h)]

/-- Every colleague matrix `colleagueMatrix c` is lower Hessenberg. -/
theorem isLowerHessenberg_colleagueMatrix {n : ℕ} (c : Fin n → 𝕜) :
    (colleagueMatrix c).IsLowerHessenberg := by
  rw [isLowerHessenberg_fin_iff]; intro i j hij
  have hj := j.isLt; have hlast : ¬((i : ℕ) + 1 = n) := by omega
  simp [colleagueMatrix,
    (isLowerHessenberg_fin_iff.mp (isLowerHessenberg_colleagueJacobi 𝕜 n)) i j hij, hlast]

end ColleagueDefs

/-! ### 4. Good's Linearization, Characteristic Polynomial, Adjugate, and Spectrum -/

section GoodLinearization
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The scaled Chebyshev evaluation vector `(1, √2 T_1(z), ..., √2 T_{n - 1}(z))`. -/
noncomputable def colleagueChebyshevVec (n : ℕ) (z : 𝕜) : Fin n → 𝕜 := fun (j : Fin n) ↦
  if (j : ℕ) = 0 then 1 else (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.T 𝕜 j).eval z

theorem colleagueChebyshevVec_def (n : ℕ) (z : 𝕜) : colleagueChebyshevVec n z = fun (j : Fin n) ↦
    if (j : ℕ) = 0 then 1 else (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.T 𝕜 j).eval z := by rfl

@[simp, grind =] theorem colleagueChebyshevVec_apply_zero {n : ℕ} [NeZero n] (z : 𝕜) :
    colleagueChebyshevVec n z 0 = 1 := by simp [colleagueChebyshevVec]

@[simp, grind =] theorem colleagueChebyshevVec_apply_succ {n : ℕ} (z : 𝕜) (j : Fin n) :
    colleagueChebyshevVec (n + 1) z j.succ =
      (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.T 𝕜 j.succ).eval z := by
  simp [colleagueChebyshevVec]

private lemma sqrt2_sq_cast : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = 2 := by
  rw [← RCLike.ofReal_mul, ← sq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), RCLike.ofReal_ofNat]

private lemma sqrt2_cast_ne_zero : (Real.sqrt 2 : 𝕜) ≠ 0 :=
  RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))

private lemma colleagueSuperWeight_mul_chebyshevVec {n : ℕ} (z : 𝕜) (j : Fin n) :
    colleagueSuperWeight 𝕜 j * colleagueChebyshevVec n z j =
      (1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.T 𝕜 j).eval z := by
  have hs2 := sqrt2_sq_cast (𝕜 := 𝕜); have hne := sqrt2_cast_ne_zero (𝕜 := 𝕜)
  simp only [colleagueSuperWeight, colleagueChebyshevVec]
  by_cases hj : (j : ℕ) = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte]; field_simp
    linear_combination (Polynomial.Chebyshev.T 𝕜 j).eval z * hs2

private lemma star_colleagueVec_mul_colleagueChebyshevVec {n : ℕ} (c : Fin n → 𝕜) (z : 𝕜)
    (j : Fin n) : star (colleagueVec c j) * colleagueChebyshevVec n z j =
      -(1 / (Real.sqrt 2 : 𝕜)) * (c j * (Polynomial.Chebyshev.T 𝕜 j).eval z) := by
  have hs2 := sqrt2_sq_cast (𝕜 := 𝕜); have hne := sqrt2_cast_ne_zero (𝕜 := 𝕜)
  simp only [colleagueVec, colleagueChebyshevVec]
  by_cases hj : (j : ℕ) = 0
  · rw [ite_eq_left hj, ite_eq_left hj, star_div₀, star_neg, star_star, RCLike.star_def,
      RCLike.conj_ofReal, hj]
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]; field_simp
  · rw [ite_eq_right hj, ite_eq_right hj, star_div₀, star_neg, star_star, star_ofNat]
    field_simp; linear_combination -(c j * (Polynomial.Chebyshev.T 𝕜 j).eval z) * hs2

private lemma colleagueJacobi_mulVec_colleagueChebyshevVec {n : ℕ} (hn : 2 ≤ n) (z : 𝕜)
    (i : Fin n) : (colleagueJacobi 𝕜 n *ᵥ colleagueChebyshevVec n z) i =
      if (i : ℕ) + 1 = n then z * colleagueChebyshevVec n z i -
        (1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.T 𝕜 n).eval z
      else z * colleagueChebyshevVec n z i := by
  have hs2 := sqrt2_sq_cast (𝕜 := 𝕜); have hne := sqrt2_cast_ne_zero (𝕜 := 𝕜); have hi_lt := i.isLt
  rw [mulVec, dotProduct]; simp_rw [colleagueJacobi_apply_eq_bands, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then colleagueSuperWeight 𝕜 i else 0) *
      colleagueChebyshevVec n z j) =
      if hk : (i : ℕ) + 1 < n then colleagueSuperWeight 𝕜 i * colleagueChebyshevVec n z ⟨_, hk⟩
      else 0 := by
    simp_rw [ite_mul, zero_mul, @eq_comm ℕ ((i : ℕ) + 1)]
    exact sum_ite_val_eq (fun j ↦ colleagueSuperWeight 𝕜 i * colleagueChebyshevVec n z j) _
  have h2 : (∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then colleagueSuperWeight 𝕜 j else 0) *
      colleagueChebyshevVec n z j) = if 1 ≤ (i : ℕ) then
        (1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.T 𝕜 ((i : ℕ) - 1 : ℕ)).eval z else 0 := by
    by_cases hpos : 1 ≤ (i : ℕ)
    · have heq (j : Fin n) : ((j : ℕ) + 1 = (i : ℕ)) ↔ (j : ℕ) = (i : ℕ) - 1 := by omega
      simp_rw [ite_mul, zero_mul, heq,
        sum_ite_val_eq (fun j ↦ colleagueSuperWeight 𝕜 j * colleagueChebyshevVec n z j)]
      rw [dite_eq_left (by omega : (i : ℕ) - 1 < n), ite_eq_left hpos]
      exact colleagueSuperWeight_mul_chebyshevVec z ⟨(i : ℕ) - 1, by omega⟩
    · rw [ite_eq_right hpos]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (by omega), zero_mul]
  rw [h1, h2]; rcases Nat.eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hpos
  · have hi0' : (i : ℕ) = 0 := hi0.symm
    rw [dite_eq_left (by omega : (i : ℕ) + 1 < n), ite_eq_right (by omega : ¬(1 ≤ (i : ℕ))),
      ite_eq_right (by omega : ¬((i : ℕ) + 1 = n))]
    simp only [colleagueSuperWeight, hi0', ↓reduceIte, colleagueChebyshevVec, Nat.zero_add,
      one_ne_zero, Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, add_zero, mul_one]
    field_simp
  · have hpos1 : 1 ≤ (i : ℕ) := hpos; have hi0 : (i : ℕ) ≠ 0 := by omega
    have hrec := congr_arg (Polynomial.eval z)
      (Polynomial.Chebyshev.T_add_two 𝕜 (((i : ℕ) - 1 : ℕ) : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec
    rw [show (((i : ℕ) - 1 : ℕ) : ℤ) + 2 = (((i : ℕ) + 1 : ℕ) : ℤ) by omega,
      show (((i : ℕ) - 1 : ℕ) : ℤ) + 1 = ((i : ℕ) : ℤ) by omega] at hrec
    have hv_i : z * colleagueChebyshevVec n z i =
        (1 / (Real.sqrt 2 : 𝕜)) * (2 * z * (Polynomial.Chebyshev.T 𝕜 i).eval z) := by
      simp only [colleagueChebyshevVec, hi0, ↓reduceIte]
      field_simp; linear_combination z * (Polynomial.Chebyshev.T 𝕜 i).eval z * hs2
    rw [ite_eq_left hpos1, hv_i]; by_cases hlast : (i : ℕ) + 1 = n
    · rw [dite_eq_right (by omega : ¬((i : ℕ) + 1 < n)), ite_eq_left hlast, zero_add]
      rw [hlast] at hrec; linear_combination (1 / (Real.sqrt 2 : 𝕜)) * hrec
    · have hlt : (i : ℕ) + 1 < n := by omega
      rw [dite_eq_left hlt, ite_eq_right hlast]
      have hsup_val : colleagueSuperWeight 𝕜 i * colleagueChebyshevVec n z ⟨(i : ℕ) + 1, hlt⟩ =
          (1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.T 𝕜 ((i : ℕ) + 1 : ℕ)).eval z := by
        simpa [colleagueSuperWeight, hi0] using
          colleagueSuperWeight_mul_chebyshevVec (𝕜 := 𝕜) z (⟨(i : ℕ) + 1, hlt⟩ : Fin n)
      rw [hsup_val]; linear_combination (1 / (Real.sqrt 2 : 𝕜)) * hrec

/-- **Good's Recurrence Identity**: for `2 ≤ n`, `(z • 1 - colleagueMatrix c)` maps
`colleagueChebyshevVec n z` to `(1 / √2) * (monicChebyshevCombo c).eval z • e_{n - 1}`. -/
theorem sub_colleagueMatrix_mulVec_colleagueChebyshevVec {n : ℕ} (hn : 2 ≤ n) (c : Fin n → 𝕜)
    (z : 𝕜) :
    (z • (1 : Matrix (Fin n) (Fin n) 𝕜) - colleagueMatrix c) *ᵥ colleagueChebyshevVec n z =
      ((1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z) •
        Pi.single ⟨n - 1, by omega⟩ 1 := by
  ext i; rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcol : (colleagueMatrix c *ᵥ colleagueChebyshevVec n z) i =
      (colleagueJacobi 𝕜 n *ᵥ colleagueChebyshevVec n z) i + (if (i : ℕ) + 1 = n then 1 else 0) *
        ∑ j : Fin n, star (colleagueVec c j) * colleagueChebyshevVec n z j := by
    simp only [colleagueMatrix, mulVec, dotProduct, of_apply, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hcol, colleagueJacobi_mulVec_colleagueChebyshevVec hn z i]
  simp_rw [star_colleagueVec_mul_colleagueChebyshevVec, ← Finset.mul_sum]
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Polynomial.Chebyshev.eval_monicChebyshevCombo]
  have hiff := fin_add_one_eq_iff (by omega : 0 < n) i
  by_cases hlast : (i : ℕ) + 1 = n
  · rw [ite_eq_left hlast, ite_eq_left hlast, ite_eq_left (hiff.mp hlast)]; ring
  · rw [ite_eq_right hlast, ite_eq_right hlast, ite_eq_right (mt hiff.mpr hlast)]; ring

/-- **Good's Determinant Formula**: for `2 ≤ n`, `c : Fin n → 𝕜`, and `z : 𝕜`,
`det (z • 1 - colleagueMatrix c) = (1 / 2 ^ (n - 1)) * (monicChebyshevCombo c).eval z`. -/
theorem det_sub_colleagueMatrix {n : ℕ} (hn : 2 ≤ n) (c : Fin n → 𝕜) (z : 𝕜) :
    (z • (1 : Matrix (Fin n) (Fin n) 𝕜) - colleagueMatrix c).det =
      (1 / (2 : 𝕜) ^ (n - 1)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := z • 1 - colleagueMatrix c
  let v : Fin (m + 2) → 𝕜 := colleagueChebyshevVec (m + 2) z
  let V : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 :=
    Matrix.of fun (i j : Fin (m + 2)) ↦ if j = 0 then v i else if i = j then 1 else 0
  have hV_tri : V.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    simp [V, show j ≠ 0 from fun h0 ↦ (Fin.not_lt_zero i) (h0 ▸ hlt), hlt.ne]
  have hV_det : V.det = 1 := by
    rw [det_of_isLowerTriangular V hV_tri]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi0 : i = 0 <;> simp [V, hi0, v]
  have hMV_col0 (i : Fin (m + 2)) : (M * V) i 0 =
      ((1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z) *
        (if i = Fin.last (m + 1) then 1 else 0) := by
    have hmul : (M * V) i 0 = (M *ᵥ v) i := by simp [Matrix.mul_apply, mulVec, dotProduct, V]
    rw [hmul, sub_colleagueMatrix_mulVec_colleagueChebyshevVec (by omega) c z]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]; rfl
  have hMV_col_pos (i j : Fin (m + 2)) (hj : j ≠ 0) : (M * V) i j = M i j := by
    simp [Matrix.mul_apply, V, hj]
  have hM_hess : M.IsLowerHessenberg := isLowerHessenberg_fin_iff.mpr fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [M, hne, isLowerHessenberg_fin_iff.mp (isLowerHessenberg_colleagueMatrix c) i j hij]
  let L : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜 := (M * V).submatrix id (finRotate (m + 2))
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := OrderDual.toDual_lt_toDual.mp hij
    simp only [L, submatrix_apply, id_eq]; obtain rfl | hj_lt := Fin.eq_or_lt_of_le j.le_last
    · rw [finRotate_last, hMV_col0, ite_eq_right (fun h ↦ lt_irrefl _ (h ▸ hlt)), mul_zero]
    · have hj' : (j : ℕ) < m + 1 := hj_lt
      rw [finRotate_of_lt hj', hMV_col_pos _ _ (Fin.ne_of_val_ne (Nat.succ_ne_zero _))]
      exact isLowerHessenberg_fin_iff.mp hM_hess i _ (by dsimp; omega)
  have hL_diag0 : L 0 0 = -(1 / (Real.sqrt 2 : 𝕜)) := by
    simp only [L, submatrix_apply, id_eq, finRotate_apply_zero]
    rw [hMV_col_pos 0 1 (by simp)]; simp [M, colleagueMatrix, colleagueJacobi]
  have hL_diag_mid (k : Fin m) : L k.castSucc.succ k.castSucc.succ = -(1 / 2 : 𝕜) := by
    have hrot : finRotate (m + 2) k.castSucc.succ = k.succ.succ :=
      finRotate_of_lt (Nat.succ_lt_succ k.isLt)
    simp only [L, submatrix_apply, id_eq, hrot]; rw [hMV_col_pos _ _ (Fin.succ_ne_zero _)]
    have hneq : k.castSucc.succ ≠ k.succ.succ := by simp [Fin.ext_iff]
    have hnotlast : ¬((k.castSucc.succ : ℕ) + 1 = m + 2) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    have hJ : colleagueJacobi 𝕜 (m + 2) k.castSucc.succ k.succ.succ = 1 / 2 := by
      rw [colleagueJacobi_apply_eq_bands,
        ite_eq_left (by simp only [Fin.val_succ, Fin.val_castSucc]),
        ite_eq_right (by simp only [Fin.val_succ, Fin.val_castSucc]; omega), add_zero,
        colleagueSuperWeight, ite_eq_right (by simp only [Fin.val_succ]; omega)]
    dsimp only [M]; rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right hneq,
      smul_zero, zero_sub, colleagueMatrix_def, of_apply, ite_eq_right hnotlast, zero_mul,
      add_zero, hJ]
  have hL_diag_last : L (Fin.last (m + 1)) (Fin.last (m + 1)) =
      (1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z := by
    simp only [L, submatrix_apply, id_eq, finRotate_last, hMV_col0, ↓reduceIte, mul_one]
  have hL_det1 : L.det = (-1 : 𝕜) ^ (m + 1) * M.det := by
    have hp : L.det = (Equiv.Perm.sign (finRotate (m + 2)) : 𝕜) * (M * V).det := by
      simpa [L] using det_permute' (finRotate (m + 2)) (M * V)
    rw [hp, sign_finRotate, show m + 2 - 1 = m + 1 by omega, det_mul, hV_det, mul_one]
    push_cast; rfl
  have hL_det2 : L.det = (-1 : 𝕜) ^ (m + 1) *
      ((1 / (2 : 𝕜) ^ (m + 1)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z) := by
    rw [det_of_isLowerTriangular L hL_tri, Fin.prod_univ_succ, Fin.prod_univ_castSucc,
      Fin.succ_last m, hL_diag0, hL_diag_last]
    simp_rw [hL_diag_mid, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hhalf : (-(1 / (Real.sqrt 2 : 𝕜))) * (1 / (Real.sqrt 2 : 𝕜)) = -(1 / 2 : 𝕜) := by
      rw [neg_mul, div_mul_div_comm, one_mul, sqrt2_sq_cast]
    calc
      -(1 / (Real.sqrt 2 : 𝕜)) * ((-(1 / 2 : 𝕜)) ^ m *
          (1 / (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z))
        = ((-(1 / (Real.sqrt 2 : 𝕜))) * (1 / (Real.sqrt 2 : 𝕜))) * (-(1 / 2 : 𝕜)) ^ m *
            (Polynomial.Chebyshev.monicChebyshevCombo c).eval z := by ring
      _ = (-1 : 𝕜) ^ (m + 1) *
            ((1 / (2 : 𝕜) ^ (m + 1)) * (Polynomial.Chebyshev.monicChebyshevCombo c).eval z) := by
            rw [hhalf, ← pow_succ', show (-(1 / 2 : 𝕜)) = (-1 : 𝕜) * (2 : 𝕜)⁻¹ by ring, mul_pow,
              inv_pow, ← one_div, mul_assoc]
  have hsign_ne : (-1 : 𝕜) ^ (m + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simpa [M] using mul_left_cancel₀ hsign_ne (hL_det1.symm.trans hL_det2)

/-- Determinant of `z • 1 - colleagueJacobi 𝕜 n` for `2 ≤ n`. -/
theorem det_sub_colleagueJacobi {n : ℕ} (hn : 2 ≤ n) (z : 𝕜) :
    (z • (1 : Matrix (Fin n) (Fin n) 𝕜) - colleagueJacobi 𝕜 n).det =
      (1 / (2 : 𝕜) ^ (n - 1)) * (Polynomial.Chebyshev.T 𝕜 n).eval z := by
  simpa using det_sub_colleagueMatrix hn (0 : Fin n → 𝕜) z

/-- **Good's Linearization Theorem**: for `2 ≤ n`, the characteristic polynomial of
`colleagueMatrix c` equals `(1 / 2 ^ (n - 1)) • monicChebyshevCombo c`. -/
theorem charpoly_colleagueMatrix {n : ℕ} (hn : 2 ≤ n) (c : Fin n → 𝕜) :
    (colleagueMatrix c).charpoly =
      ((1 : 𝕜) / (2 : 𝕜) ^ (n - 1)) • Polynomial.Chebyshev.monicChebyshevCombo c := by
  apply Polynomial.eq_of_infinite_eval_eq; refine Set.infinite_univ.mono fun z _ ↦ ?_
  simp only [Set.mem_ofPred_eq, eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Polynomial.eval_smul, smul_eq_mul]
  exact det_sub_colleagueMatrix hn c z

/-- Characteristic polynomial of `colleagueJacobi 𝕜 n` for `2 ≤ n`. -/
theorem charpoly_colleagueJacobi {n : ℕ} (hn : 2 ≤ n) :
    (colleagueJacobi 𝕜 n).charpoly =
      ((1 : 𝕜) / (2 : 𝕜) ^ (n - 1)) • Polynomial.Chebyshev.T 𝕜 n := by
  simpa using charpoly_colleagueMatrix hn (0 : Fin n → 𝕜)

/-- Equivalence between roots of `monicChebyshevCombo c` and `(colleagueMatrix c).charpoly`. -/
theorem isRoot_monicChebyshevCombo_iff_isRoot_charpoly_colleagueMatrix {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → 𝕜) (z : 𝕜) :
    (Polynomial.Chebyshev.monicChebyshevCombo c).IsRoot z ↔
      (colleagueMatrix c).charpoly.IsRoot z := by
  have hscale : (1 : 𝕜) / (2 : 𝕜) ^ (n - 1) ≠ 0 := one_div_ne_zero (pow_ne_zero _ two_ne_zero)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, charpoly_colleagueMatrix hn c,
    Polynomial.eval_smul, smul_eq_mul, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left hscale⟩

/-- **Resolvent Adjugate Last-Column Identity**: for `2 ≤ n` and every `z : 𝕜`,
`(2 ^ (n - 1)) • ((z • 1 - colleagueJacobi 𝕜 n).adjugate *ᵥ e_{n - 1}) =`
`√2 • colleagueChebyshevVec n z`. -/
theorem adjugate_sub_colleagueJacobi_mulVec_last {n : ℕ} (hn : 2 ≤ n) (z : 𝕜) :
    ((2 : 𝕜) ^ (n - 1)) •
        ((z • (1 : Matrix (Fin n) (Fin n) 𝕜) - colleagueJacobi 𝕜 n).adjugate *ᵥ
          Pi.single ⟨n - 1, by omega⟩ 1) =
      (Real.sqrt 2 : 𝕜) • colleagueChebyshevVec n z := by
  let A : Matrix (Fin n) (Fin n) 𝕜 := colleagueJacobi 𝕜 n; let last : Fin n := ⟨n - 1, by omega⟩
  have hcharmat (w : 𝕜) : (Polynomial.evalRingHom w).mapMatrix A.charmatrix = w • 1 - A := by
    ext j k; obtain rfl | hjk := eq_or_ne j k <;> simp [charmatrix, *]
  have hreal (m : ℕ) : ((2 : 𝕜) ^ (n - 1)) •
      ((((m + 2 : ℕ) : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - A).adjugate *ᵥ Pi.single last 1) =
      (Real.sqrt 2 : 𝕜) • colleagueChebyshevVec n ((m + 2 : ℕ) : 𝕜) := by
    let r : ℝ := (m : ℝ) + 2; let w : 𝕜 := (r : 𝕜)
    rw [show ((m + 2 : ℕ) : 𝕜) = w by push_cast [w, r]; rfl]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hTr_pos : 1 < (Polynomial.Chebyshev.T ℝ n).eval r :=
      Polynomial.Chebyshev.one_lt_eval_T_real (by omega) (by dsimp [r]; linarith)
    have hTw_ne : (Polynomial.Chebyshev.T 𝕜 n).eval w ≠ 0 := by
      rw [← Polynomial.Chebyshev.algebraMap_eval_T r n]
      exact RCLike.ofReal_ne_zero.mpr (by linarith)
    have hrec : (w • (1 : Matrix (Fin n) (Fin n) 𝕜) - A) *ᵥ colleagueChebyshevVec n w =
        ((1 / (Real.sqrt 2 : 𝕜)) * (Polynomial.Chebyshev.T 𝕜 n).eval w) • Pi.single last 1 := by
      simpa [A, last] using sub_colleagueMatrix_mulVec_colleagueChebyshevVec hn (0 : Fin n → 𝕜) w
    have hadj := congr_arg ((w • (1 : Matrix (Fin n) (Fin n) 𝕜) - A).adjugate *ᵥ ·) hrec
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul,
      det_sub_colleagueJacobi hn w] at hadj
    ext i; have hi := congr_fun hadj i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    apply mul_left_cancel₀ (mul_ne_zero (one_div_ne_zero (sqrt2_cast_ne_zero (𝕜 := 𝕜))) hTw_ne)
    calc
      (1 / (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.T 𝕜 n).eval w) *
          ((2 : 𝕜) ^ (n - 1) * ((w • 1 - A).adjugate *ᵥ Pi.single last 1) i)
        = (2 : 𝕜) ^ (n - 1) * (1 / (2 : 𝕜) ^ (n - 1) * (Polynomial.Chebyshev.T 𝕜 n).eval w *
            colleagueChebyshevVec n w i) := by linear_combination -(2 : 𝕜) ^ (n - 1) * hi
      _ = (1 / (Real.sqrt 2 : 𝕜) * (Polynomial.Chebyshev.T 𝕜 n).eval w) *
            ((Real.sqrt 2 : 𝕜) * colleagueChebyshevVec n w i) := by field_simp
  ext i
  let P : Polynomial 𝕜 := Polynomial.C ((2 : 𝕜) ^ (n - 1)) * A.charmatrix.adjugate i last
  let Q : Polynomial 𝕜 := Polynomial.C (Real.sqrt 2 : 𝕜) *
    (if (i : ℕ) = 0 then 1 else Polynomial.C (Real.sqrt 2 : 𝕜) * Polynomial.Chebyshev.T 𝕜 i)
  have hP_eval (w : 𝕜) : P.eval w = ((2 : 𝕜) ^ (n - 1)) *
      ((w • (1 : Matrix (Fin n) (Fin n) 𝕜) - A).adjugate *ᵥ Pi.single last 1) i := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, mulVec, dotProduct, Pi.single_apply,
      mul_boole, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; have hmap := RingHom.map_adjugate (Polynomial.evalRingHom w) A.charmatrix
    rw [hcharmat w] at hmap; simpa [RingHom.mapMatrix_apply] using congr_fun (congr_fun hmap i) last
  have hQ_eval (w : 𝕜) : Q.eval w = (Real.sqrt 2 : 𝕜) * colleagueChebyshevVec n w i := by
    by_cases hi0 : (i : ℕ) = 0 <;> simp [Q, colleagueChebyshevVec, hi0]
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun m : ℕ ↦ ((m + 2 : ℕ) : 𝕜)) := fun a b hab ↦ by
      have hab' : a + 2 = b + 2 := Nat.cast_injective hab; omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨m, rfl⟩; simp only [Set.mem_ofPred_eq, hP_eval, hQ_eval]
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun (hreal m) i
  have heval := congr_arg (Polynomial.eval z) hPQ; rw [hP_eval, hQ_eval] at heval
  simpa only [Pi.smul_apply, smul_eq_mul] using heval

/-- Every eigenvalue of `colleagueJacobi 𝕜 n` (`2 ≤ n`) lies in `[-1, 1]`. -/
theorem abs_eigenvalues_colleagueJacobi_le_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    |(isHermitian_colleagueJacobi 𝕜 n).eigenvalues i| ≤ 1 := by
  let hJ := isHermitian_colleagueJacobi 𝕜 n; let μ : ℝ := hJ.eigenvalues i
  have hroot_char : (colleagueJacobi 𝕜 n).charpoly.eval (μ : 𝕜) = 0 := by
    rw [hJ.charpoly_eq, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])
  rw [charpoly_colleagueJacobi hn, Polynomial.eval_smul, smul_eq_mul] at hroot_char
  have hscale : (1 : 𝕜) / (2 : 𝕜) ^ (n - 1) ≠ 0 := one_div_ne_zero (pow_ne_zero _ two_ne_zero)
  have hT_zero_K : (Polynomial.Chebyshev.T 𝕜 n).eval (μ : 𝕜) = 0 :=
    (mul_eq_zero.mp hroot_char).resolve_left hscale
  have hT_zero_R : (Polynomial.Chebyshev.T ℝ n).eval μ = 0 :=
    RCLike.ofReal_eq_zero.mp ((Polynomial.Chebyshev.algebraMap_eval_T μ n).trans hT_zero_K)
  exact Polynomial.Chebyshev.abs_le_one_of_eval_T_eq_zero (by omega) hT_zero_R

end GoodLinearization
end Matrix

end
