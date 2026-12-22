module

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Generalized Hermite Polynomials

Algebraic, hypergeometric, Dunkl-operator, and real weighted `L²` orthogonality theory of the
generalized Hermite polynomials $H_n^\mu(X)$ (Szegő, Chihara, Dunkl) and their orthonormal
sequence $\widetilde{H}_n^\mu(X)$ over `ℝ` for $\mu > -1/2$.

## Main declarations

* Core & parity: `Polynomial.genHermite`, `Polynomial.coeff_genHermite`,
  `Polynomial.degree_genHermite`, `Polynomial.natDegree_genHermite`,
  `Polynomial.genHermite_ne_zero`, `Polynomial.map_genHermite`,
  `Polynomial.isEven_genHermite_two_mul`, `Polynomial.isOdd_genHermite_two_mul_add_one`,
  `Polynomial.genHermite_comp_neg_X`.
* Bridges: `Polynomial.genHermite_two_mul_eq_genLaguerre`,
  `Polynomial.genHermite_two_mul_add_one_eq_genLaguerre`,
  `Polynomial.eval_genHermite_two_mul_eq_kummerM`,
  `Polynomial.eval_genHermite_two_mul_add_one_eq_kummerM`, `Polynomial.genHermite_zero_param`.
* Dunkl & Szegő: `Polynomial.dunklOp_genHermite_succ`,
  `Polynomial.X_mul_genHermite`, `Polynomial.dunklOp_sq_sub_two_X_mul_dunklOp_genHermite`,
  `Polynomial.genHermite_szego_ode`.
* Orthogonality & orthonormal system: `Polynomial.genHermiteWeight`, `Polynomial.genHermiteNormSq`,
  `Polynomial.integrable_poly_mul_genHermiteWeight`, `Polynomial.integral_genHermite_mul`,
  `Polynomial.orthonormalGenHermite`, `Polynomial.genHermiteRecA`,
  `Polynomial.integral_orthonormalGenHermite_mul`, `Polynomial.X_mul_orthonormalGenHermite`,
  `Polynomial.dunklOp_sq_sub_two_X_mul_dunklOp_orthonormalGenHermite`.
* Witnesses: `Polynomial.genHermite_rat_one_two_witness`,
  `Polynomial.genHermite_rat_zero_two_witness`, `Polynomial.dunklOp_genHermite_pole_sharpness`.
-/

public section

open PaperLib.Polynomial
noncomputable section
open Finset MeasureTheory Polynomial
open scoped Nat
namespace Polynomial

/-! ### Section 1: Private Algebraic Helpers -/

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {a : K} {m : ℕ}
    (ha : ∀ k < m, a + (k : K) ≠ 0) : (ascPochhammer K m).eval a ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hka⟩
  exact ha k hk (by linear_combination hka)

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (m : ℕ) (a : R) :
    (ascPochhammer R (m + 1)).eval a = a * (ascPochhammer R m).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma mul_div_ascPochhammer_succ {K : Type*} [Field K] {a : K} {m : ℕ}
    (ha : a + (m : K) ≠ 0) (c : K) :
    (a + (m : K)) * (c / (ascPochhammer K (m + 1)).eval a) = c / (ascPochhammer K m).eval a := by
  rw [ascPochhammer_succ_eval, ← mul_div_assoc, mul_comm ((ascPochhammer K m).eval a),
    mul_div_mul_left _ _ ha]

private lemma ring_choose_eq_ascPochhammer_div {K : Type*} [Field K] [CharZero K]
    (a : K) {m k : ℕ} (hk : k ≤ m) (ha : ∀ r < m, a + (r : K) ≠ 0) :
    Ring.choose (a - 1 + (m : K)) (m - k) / (ascPochhammer K m).eval a =
      1 / (((m - k)! : K) * (ascPochhammer K k).eval a) := by
  have hfc : (((m - k)! : K) * Ring.choose (a - 1 + (m : K)) (m - k)) =
      (ascPochhammer K (m - k)).eval (a + (k : K)) := by
    have h1 : (((m - k)! : K) * Ring.multichoose (a + (k : K)) (m - k)) =
        (ascPochhammer ℕ (m - k)).smeval (a + (k : K)) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (a + k) (m - k)
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show a + (k : K) + ((m - k : ℕ) : K) - 1 = a - 1 + (m : K) by rw [Nat.cast_sub hk]; ring]
      at h1
  have hsplit := congrArg (eval a) (ascPochhammer_mul K k (m - k))
  rw [Nat.add_sub_of_le hk, eval_mul,
    show (X + (k : K[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ K) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast] at hsplit
  rw [div_eq_div_iff (ascPochhammer_eval_ne_zero ha)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero)
      (ascPochhammer_eval_ne_zero fun r hr ↦ ha r (lt_of_lt_of_le hr hk))),
    one_mul, ← hsplit, ← hfc]; ring

private lemma ascPochhammer_eval_neg_nat {K : Type*} [Field K] [CharZero K] (m k : ℕ) :
    (ascPochhammer K k).eval (-(m : K)) =
      if k ≤ m then (-1 : K) ^ k * (m ! : K) / ((m - k)! : K) else 0 := by
  induction k with
  | zero =>
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp [div_self hm_ne]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih]
    by_cases hk : k + 1 ≤ m
    · rw [ite_eq_left (Nat.le_of_succ_le hk), ite_eq_left hk]
      have hfac1 : ((m - (k + 1))! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - (k + 1)).factorial_ne_zero
      have hsub_ne : ((m - (k + 1) : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (m - (k + 1))
      rw [show m - k = (m - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show -(m : K) + (k : K) = -(((m - (k + 1) : ℕ) : K) + 1) by
          rw [Nat.cast_sub hk]; push_cast; ring, pow_succ]
      push_cast; field_simp [hfac1, hsub_ne]
    · rw [ite_eq_right hk]; by_cases hk' : k ≤ m
      · obtain rfl : k = m := by omega
        simp
      · simp [ite_eq_right hk']

private lemma half_add_nat_ne_zero {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (0 : K) + 2⁻¹ + (k : K) ≠ 0 := fun h ↦
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * k))
    (show ((2 * k + 1 : ℕ) : K) = 0 by push_cast; linear_combination 2 * h)

private lemma real_half_add_nat_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    μ + 2⁻¹ + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma neg_one_pow_mul_neg_one_pow_sub {K : Type*} [CommRing K] {m j : ℕ} (hj : j ≤ m) :
    (-1 : K) ^ m * (-1 : K) ^ (m - j) = (-1 : K) ^ j := by
  rw [← pow_add, show m + (m - j) = 2 * (m - j) + j by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma genLaguerre_dunkl_shift (K : Type*) [Field K] [CharZero K] (α : K) (m : ℕ) :
    C (α + 1) * genLaguerre K (α + 1) m + X * (genLaguerre K (α + 1) m).derivative =
      C ((m : K) + α + 1) * genLaguerre K α m := by
  cases m with
  | zero => simp
  | succ r =>
    rw [X_mul_derivative_genLaguerre_succ K (α + 1) r, genLaguerre_succ_eq_sub K α r]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1]; ring

private lemma X_mul_genLaguerre_succ_param (K : Type*) [Field K] [CharZero K] (α : K) (m : ℕ) :
    X * genLaguerre K (α + 1) m =
      C ((m : K) + α + 1) * genLaguerre K α m - C ((m : K) + 1) * genLaguerre K α (m + 1) := by
  linear_combination genLaguerre_dunkl_shift K α m - X_mul_derivative_genLaguerre_add_mul K α m

private lemma X_mul_dunklOp_of_isOdd {K : Type*} [CommRing K] (μ : K) {p : K[X]} (hp : p.IsOdd) :
    X * dunklOp μ p = X * p.derivative + C (2 * μ) * p := by
  rw [dunklOp_def, mul_add, ← mul_assoc, mul_comm X (C μ), mul_assoc,
    X_mul_divX_sub_comp_neg_X, hp.comp_neg_X, sub_neg_eq_add, ← two_mul,
    ← C_ofNat 2, ← mul_assoc, ← C_mul, mul_comm μ 2]

/-! ### Section 2: Definition, Coefficients, Degree, Functoriality, and Parity -/

section FieldBasic
variable (K : Type*) [Field K]

/-- The `n`-th generalized Hermite polynomial $H_n^\mu(X) \in K[X]$ over a field `K` with
parameter `μ : K`, valid away from the poles `μ ∈ -1/2 - ℕ`. -/
def genHermite (μ : K) (n : ℕ) : K[X] :=
  ∑ j ∈ range (n / 2 + 1),
    C ((-1 : K) ^ j * (n ! : K) /
      ((j ! : K) * ((n / 2 - j)! : K) *
        (ascPochhammer K (n / 2 - j + n % 2)).eval (μ + 2⁻¹))) * X ^ (n - 2 * j)

/-- Definitional expansion of `Polynomial.genHermite`. -/
theorem genHermite_def (μ : K) (n : ℕ) :
    genHermite K μ n =
      ∑ j ∈ range (n / 2 + 1),
        C ((-1 : K) ^ j * (n ! : K) /
          ((j ! : K) * ((n / 2 - j)! : K) *
            (ascPochhammer K (n / 2 - j + n % 2)).eval (μ + 2⁻¹))) * X ^ (n - 2 * j) := by rfl

/-- The degree-`0` generalized Hermite polynomial is `1`. -/
@[simp, grind =] theorem genHermite_zero (μ : K) : genHermite K μ 0 = 1 := by
  rw [genHermite_def]; simp

/-- The degree-`1` generalized Hermite polynomial is `C (μ + 2⁻¹)⁻¹ * X`. -/
theorem genHermite_one (μ : K) : genHermite K μ 1 = C (μ + 2⁻¹)⁻¹ * X := by
  rw [genHermite_def]; simp

/-- The degree-`2` generalized Hermite polynomial is `C (2 / (μ + 2⁻¹)) * X ^ 2 - 2`. -/
theorem genHermite_two (μ : K) : genHermite K μ 2 = C (2 / (μ + 2⁻¹)) * X ^ 2 - 2 := by
  rw [genHermite_def, show (2 : ℕ) / 2 + 1 = 2 by decide, sum_range_succ, sum_range_one]
  simp only [show (2 : ℕ) / 2 = 1 by decide, show (2 : ℕ) % 2 = 0 by decide,
    Nat.sub_zero, Nat.sub_self, Nat.add_zero, pow_zero, pow_one, mul_zero, mul_one, one_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, div_one, neg_one_mul, map_neg,
    map_ofNat]; ring

/-- Closed-form `k`-th coefficient of `genHermite K μ n`. -/
@[simp, grind =] theorem coeff_genHermite (μ : K) (n k : ℕ) :
    (genHermite K μ n).coeff k =
      if k ≤ n ∧ Even (n + k) then
        (-1 : K) ^ ((n - k) / 2) * (n ! : K) /
          ((((n - k) / 2)! : K) * ((k / 2)! : K) *
            (ascPochhammer K ((k + 1) / 2)).eval (μ + 2⁻¹))
      else 0 := by
  rw [genHermite_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases h : k ≤ n ∧ Even (n + k)
  · rcases h with ⟨hkn, hev⟩
    rw [ite_eq_left ⟨hkn, hev⟩, sum_eq_single ((n - k) / 2)]
    · have h2j : 2 * ((n - k) / 2) = n - k := by
        obtain ⟨t, ht⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev); omega
      rw [ite_eq_left (by omega : k = n - 2 * ((n - k) / 2)),
        show n / 2 - (n - k) / 2 = k / 2 by omega, show k / 2 + n % 2 = (k + 1) / 2 by omega]
    · intro j hj hne; rw [mem_range] at hj; exact ite_eq_right fun hk ↦ hne (by omega)
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j hj ↦ by
      have := mem_range.mp hj
      exact ite_eq_right fun hk ↦ h ⟨by omega, ⟨n - j, by omega⟩⟩

/-- The natural degree of `genHermite K μ n` is at most `n`. -/
theorem natDegree_genHermite_le (μ : K) (n : ℕ) : (genHermite K μ n).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_genHermite, ite_eq_right fun h ↦ absurd h.1 (not_le.mpr hk)]

/-- The `n`-th coefficient of `genHermite K μ n`. -/
theorem coeff_genHermite_self (μ : K) (n : ℕ) :
    (genHermite K μ n).coeff n =
      (n ! : K) / (((n / 2)! : K) * (ascPochhammer K ((n + 1) / 2)).eval (μ + 2⁻¹)) := by
  rw [coeff_genHermite, ite_eq_left ⟨le_rfl, ⟨n, rfl⟩⟩]; simp

/-- Every even-index generalized Hermite polynomial `genHermite K μ (2 * m)` is even. -/
theorem isEven_genHermite_two_mul (μ : K) (m : ℕ) : (genHermite K μ (2 * m)).IsEven :=
  fun k hk ↦ by
    rw [coeff_genHermite, ite_eq_right]
    rintro ⟨_, hev⟩; exact Nat.not_even_iff_odd.mpr ((even_two_mul m).add_odd hk) hev

/-- Every odd-index generalized Hermite polynomial `genHermite K μ (2 * m + 1)` is odd. -/
theorem isOdd_genHermite_two_mul_add_one (μ : K) (m : ℕ) :
    (genHermite K μ (2 * m + 1)).IsOdd := fun k hk ↦ by
  rw [coeff_genHermite, ite_eq_right]
  rintro ⟨_, hev⟩; exact Nat.not_even_iff_odd.mpr ((odd_two_mul_add_one m).add_even hk) hev

/-- Parity identity for `genHermite`: `H_n^μ(-X) = (-1)^n * H_n^μ(X)`. -/
theorem genHermite_comp_neg_X (μ : K) (n : ℕ) :
    (genHermite K μ n).comp (-X) = C ((-1 : K) ^ n) * genHermite K μ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, (isEven_genHermite_two_mul K μ m).comp_neg_X,
      (even_two_mul m).neg_one_pow, C_1, one_mul]
  · rw [(isOdd_genHermite_two_mul_add_one K μ m).comp_neg_X,
      (odd_two_mul_add_one m).neg_one_pow, map_neg, C_1, neg_one_mul]

/-- Evaluation parity for `genHermite`: `H_n^μ(-x) = (-1)^n * H_n^μ(x)`. -/
theorem eval_neg_genHermite (μ : K) (n : ℕ) (x : K) :
    (genHermite K μ n).eval (-x) = (-1 : K) ^ n * (genHermite K μ n).eval x := by
  simpa only [eval_comp, eval_neg, eval_X, eval_mul, eval_C] using
    congrArg (eval x) (genHermite_comp_neg_X K μ n)

end FieldBasic

section CharZeroDegree
variable (K : Type*) [Field K] [CharZero K]
/-- Away from the poles `μ + 2⁻¹ + k = 0` (`k < (n + 1) / 2`), `genHermite K μ n` has degree `n`. -/
theorem degree_genHermite {μ : K} {n : ℕ} (hμ : ∀ k < (n + 1) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    (genHermite K μ n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]; intro k hk; norm_cast at hk
    rw [coeff_genHermite, ite_eq_right fun h ↦ absurd h.1 (not_le.mpr hk)]
  · rw [coeff_genHermite_self]
    exact div_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      (mul_ne_zero (Nat.cast_ne_zero.mpr (n / 2).factorial_ne_zero) (ascPochhammer_eval_ne_zero hμ))

/-- Away from the poles `μ + 2⁻¹ + k = 0` (`k < (n + 1) / 2`), `natDegree` equals `n`. -/
theorem natDegree_genHermite {μ : K} {n : ℕ} (hμ : ∀ k < (n + 1) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    (genHermite K μ n).natDegree = n := natDegree_eq_of_degree_eq_some (degree_genHermite K hμ)

/-- Away from the poles `μ + 2⁻¹ + k = 0` (`k < (n + 1) / 2`), `genHermite K μ n ≠ 0`. -/
theorem genHermite_ne_zero {μ : K} {n : ℕ} (hμ : ∀ k < (n + 1) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    genHermite K μ n ≠ 0 :=
  (genHermite K μ n).degree_ne_bot.mp (by rw [degree_genHermite K hμ]; exact WithBot.coe_ne_bot)
end CharZeroDegree

/-- Functoriality of `genHermite` under ring homomorphisms between fields. -/
@[simp] theorem map_genHermite {K L : Type*} [Field K] [Field L] (f : K →+* L) (μ : K) (n : ℕ) :
    (genHermite K μ n).map f = genHermite L (f μ) n := by
  ext k; rw [coeff_map, coeff_genHermite, coeff_genHermite]
  split_ifs with h
  · have hmap : (ascPochhammer K ((k + 1) / 2)).map f = ascPochhammer L ((k + 1) / 2) := by
      rw [← ascPochhammer_map (algebraMap ℕ K), ← ascPochhammer_map (algebraMap ℕ L),
        Polynomial.map_map]; congr 1; ext; simp
    have hpoch : f ((ascPochhammer K ((k + 1) / 2)).eval (μ + 2⁻¹)) =
        (ascPochhammer L ((k + 1) / 2)).eval (f μ + 2⁻¹) := by
      rw [← eval_map_apply, hmap, map_add, map_inv₀, map_ofNat]
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, hpoch]
  · rw [map_zero]

/-! ### Section 3: Bridges to Generalized Laguerre and Kummer `₁F₁` -/

private lemma coeff_comp_X_sq {K : Type*} [Field K] (q : K[X]) (k : ℕ) :
    (q.comp (X ^ 2)).coeff k = if Even k then q.coeff (k / 2) else 0 := by
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]; simp_rw [← pow_mul, coeff_C_mul_X_pow]
  by_cases hk : Even k
  · rw [ite_eq_left hk]
    by_cases hmem : k / 2 ∈ q.support
    · rw [sum_eq_single (k / 2) (fun i _ h ↦ ite_eq_right fun e ↦ h (by omega))
        (fun h ↦ absurd hmem h)]
      obtain ⟨t, rfl⟩ := hk; simp [← two_mul]
    · rw [notMem_support_iff.mp hmem]
      exact sum_eq_zero fun i hi ↦ ite_eq_right fun e ↦ by
        have : i = k / 2 := by omega
        exact hmem (this ▸ hi)
  · rw [ite_eq_right hk]; exact sum_eq_zero fun i _ ↦ ite_eq_right fun e ↦ hk ⟨i, by omega⟩

private lemma laguerre_bridge_coeff {K : Type*} [Field K] [CharZero K]
    (a : K) {m t : ℕ} (htm : t ≤ m) (ha : ∀ r < m, a + (r : K) ≠ 0) (N s : K) :
    (-1 : K) ^ (m - t) * N / (((m - t)! : K) * (t ! : K) * (s * (ascPochhammer K t).eval a)) =
      ((-1 : K) ^ m * N / (s * (ascPochhammer K m).eval a)) *
        ((-1 : K) ^ t * Ring.choose (a - 1 + (m : K)) (m - t) / (t ! : K)) := by
  have hsign : (-1 : K) ^ m * (-1 : K) ^ t = (-1 : K) ^ (m - t) := by
    simpa [Nat.sub_sub_self htm] using
      neg_one_pow_mul_neg_one_pow_sub (K := K) (m := m) (j := m - t) (by omega)
  calc (-1 : K) ^ (m - t) * N / (((m - t)! : K) * (t ! : K) * (s * (ascPochhammer K t).eval a))
      = ((-1 : K) ^ m * (-1 : K) ^ t * N / ((t ! : K) * s)) *
          (1 / (((m - t)! : K) * (ascPochhammer K t).eval a)) := by
        rw [hsign, div_mul_div_comm, mul_one]; congr 1; ring
    _ = ((-1 : K) ^ m * (-1 : K) ^ t * N / ((t ! : K) * s)) *
          (Ring.choose (a - 1 + (m : K)) (m - t) / (ascPochhammer K m).eval a) := by
        rw [← ring_choose_eq_ascPochhammer_div a htm ha]
    _ = _ := by rw [div_mul_div_comm, div_mul_div_comm]; congr 1 <;> ring

section LaguerreBridge
variable (K : Type*) [Field K] [CharZero K]
/-- **Laguerre bridge (even index)**: for `∀ k < m, μ + 2⁻¹ + k ≠ 0`,
`H_{2m}^μ(X) = (-1)^m * (2m)! / (μ + 2⁻¹)_m * L_m^{(μ - 2⁻¹)}(X ^ 2)`. -/
theorem genHermite_two_mul_eq_genLaguerre {μ : K} {m : ℕ}
    (hμ : ∀ k < m, μ + 2⁻¹ + (k : K) ≠ 0) :
    genHermite K μ (2 * m) =
      C ((-1 : K) ^ m * ((2 * m)! : K) / (ascPochhammer K m).eval (μ + 2⁻¹)) *
        (genLaguerre K (μ - 2⁻¹) m).comp (X ^ 2) := by
  ext k; rw [coeff_genHermite, coeff_C_mul, coeff_comp_X_sq]
  by_cases h : k ≤ 2 * m ∧ Even (2 * m + k)
  · rcases h with ⟨hkm, hev⟩; obtain ⟨t, rfl⟩ := (Nat.even_add.mp hev).mp (even_two_mul m)
    rw [← two_mul] at hkm hev ⊢
    rw [ite_eq_left ⟨hkm, hev⟩, ite_eq_left (even_two_mul t), coeff_genLaguerre,
      show (2 * t) / 2 = t by omega, ite_eq_left (by omega : t ≤ m),
      show (2 * m - 2 * t) / 2 = m - t by omega, show (2 * t + 1) / 2 = t by omega,
      show μ - 2⁻¹ + (m : K) = (μ + 2⁻¹) - 1 + (m : K) by
        have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp; ring]
    simpa only [one_mul] using
      laguerre_bridge_coeff (μ + 2⁻¹) (by omega : t ≤ m) hμ ((2 * m)! : K) 1
  · rw [ite_eq_right h]; by_cases hk : Even k
    · rw [ite_eq_left hk, coeff_genLaguerre, ite_eq_right (fun hle ↦
        h ⟨by obtain ⟨t, rfl⟩ := hk; omega, (even_two_mul m).add hk⟩), mul_zero]
    · rw [ite_eq_right hk, mul_zero]

/-- **Laguerre bridge (odd index)**: for `∀ k < m + 1, μ + 2⁻¹ + k ≠ 0`,
`H_{2m+1}^μ(X) = (-1)^m * (2m+1)! / (μ + 2⁻¹)_{m+1} * X * L_m^{(μ + 2⁻¹)}(X ^ 2)`. -/
theorem genHermite_two_mul_add_one_eq_genLaguerre {μ : K} {m : ℕ}
    (hμ : ∀ k < m + 1, μ + 2⁻¹ + (k : K) ≠ 0) :
    genHermite K μ (2 * m + 1) =
      C ((-1 : K) ^ m * ((2 * m + 1)! : K) / (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) *
        X * (genLaguerre K (μ + 2⁻¹) m).comp (X ^ 2) := by
  ext k; rw [mul_assoc, coeff_genHermite, coeff_C_mul]
  cases k with
  | zero => rw [coeff_X_mul_zero, mul_zero, ite_eq_right]; rintro ⟨_, hev⟩; simp at hev
  | succ r =>
    rw [coeff_X_mul, coeff_comp_X_sq]
    by_cases h : r + 1 ≤ 2 * m + 1 ∧ Even (2 * m + 1 + (r + 1))
    · rcases h with ⟨hrm, hev⟩
      obtain ⟨t, rfl⟩ :=
        (Nat.even_add.mp (by convert hev using 1; omega : Even (2 * (m + 1) + r))).mp
          (even_two_mul (m + 1))
      rw [← two_mul] at hrm hev ⊢
      rw [ite_eq_left ⟨hrm, hev⟩, ite_eq_left (even_two_mul t), coeff_genLaguerre,
        show (2 * t) / 2 = t by omega, ite_eq_left (by omega : t ≤ m),
        show (2 * m + 1 - (2 * t + 1)) / 2 = m - t by omega,
        show (2 * t + 1) / 2 = t by omega, show (2 * t + 1 + 1) / 2 = t + 1 by omega,
        eval_ascPochhammer_succ_left m, eval_ascPochhammer_succ_left t]
      simpa only [add_sub_cancel_right] using laguerre_bridge_coeff (μ + 2⁻¹ + 1)
        (by omega : t ≤ m)
        (fun j hj hz ↦ hμ (j + 1) (Nat.succ_lt_succ hj) (by push_cast; linear_combination hz))
        ((2 * m + 1)! : K) (μ + 2⁻¹)
    · rw [ite_eq_right h]; by_cases hr : Even r
      · rw [ite_eq_left hr, coeff_genLaguerre, ite_eq_right (fun hle ↦ by
          obtain ⟨t, rfl⟩ := hr; exact h ⟨by omega, ⟨m + 1 + t, by omega⟩⟩), mul_zero]
      · rw [ite_eq_right hr, mul_zero]
end LaguerreBridge

private lemma kummerM_neg_nat (b z : ℂ) (m : ℕ) :
    Complex.kummerM (-(m : ℂ)) b z =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ (m - j) * (m ! : ℂ) /
          ((j ! : ℂ) * ((m - j)! : ℂ) * (ascPochhammer ℂ (m - j)).eval b) * z ^ (m - j) := by
  rw [Complex.kummerM_def, tsum_eq_sum (s := range (m + 1))]
  · rw [← sum_range_reflect _ (m + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, ascPochhammer_eval_neg_nat,
      ite_eq_left (Nat.sub_le m j), show m - (m - j) = j by omega, div_div]; congr 2; ring
  · intro k hk; rw [mem_range, not_lt] at hk
    rw [ascPochhammer_eval_neg_nat, ite_eq_right (by omega), zero_div, zero_mul]

private lemma kummerM_term_cancel {m j : ℕ} (hjm : j ≤ m) (N s D : ℂ) :
    (-1 : ℂ) ^ j * N / (D * s) =
      ((-1 : ℂ) ^ m * (N / ((m ! : ℂ) * s))) * ((-1 : ℂ) ^ (m - j) * (m ! : ℂ) / D) := by
  have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← neg_one_pow_mul_neg_one_pow_sub hjm, ← mul_div_assoc ((-1 : ℂ) ^ m), div_mul_div_comm,
    show (-1 : ℂ) ^ m * N * ((-1 : ℂ) ^ (m - j) * (m ! : ℂ)) =
      (m ! : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - j) * N) by ring,
    show (m ! : ℂ) * s * D = (m ! : ℂ) * (D * s) by ring, mul_div_mul_left _ _ hm_ne]

/-- **Kummer `₁F₁` representation (even index)** over `ℂ`:
`H_{2m}^μ(x) = (-1)^m * ((2m)! / m!) * ₁F₁(-m; μ + 1/2; x^2)`. -/
theorem eval_genHermite_two_mul_eq_kummerM (μ x : ℂ) (m : ℕ) :
    (genHermite ℂ μ (2 * m)).eval x =
      (-1 : ℂ) ^ m * (((2 * m)! : ℂ) / (m ! : ℂ)) *
        Complex.kummerM (-(m : ℂ)) (μ + 1 / 2) (x ^ 2) := by
  rw [kummerM_neg_nat, genHermite_def, eval_finsetSum, mul_sum]
  simp only [show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega, Nat.add_zero,
    eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul, one_div, ← mul_assoc]
  congr 1; simpa only [mul_one] using kummerM_term_cancel hjm ((2 * m)! : ℂ) 1
    ((j ! : ℂ) * ((m - j)! : ℂ) * (ascPochhammer ℂ (m - j)).eval (μ + 2⁻¹))

/-- **Kummer `₁F₁` representation (odd index)** over `ℂ`:
`H_{2m+1}^μ(x) = (-1)^m * ((2m+1)! / (m! * (μ + 1/2))) * x * ₁F₁(-m; μ + 3/2; x^2)`. -/
theorem eval_genHermite_two_mul_add_one_eq_kummerM (μ x : ℂ) (m : ℕ) :
    (genHermite ℂ μ (2 * m + 1)).eval x =
      (-1 : ℂ) ^ m * (((2 * m + 1)! : ℂ) / ((m ! : ℂ) * (μ + 1 / 2))) * x *
        Complex.kummerM (-(m : ℂ)) (μ + 3 / 2) (x ^ 2) := by
  rw [kummerM_neg_nat, genHermite_def, eval_finsetSum, mul_sum]
  simp only [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
    eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpoch : (ascPochhammer ℂ (m - j + 1)).eval (μ + 2⁻¹) =
      (μ + 2⁻¹) * (ascPochhammer ℂ (m - j)).eval (μ + 3 / 2) := by
    rw [show μ + (3 : ℂ) / 2 = μ + 2⁻¹ + 1 by ring]
    exact eval_ascPochhammer_succ_left (m - j) (μ + 2⁻¹)
  rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega, pow_succ, pow_mul, hpoch, one_div,
    show (j ! : ℂ) * ((m - j)! : ℂ) * ((μ + 2⁻¹) * (ascPochhammer ℂ (m - j)).eval (μ + 3 / 2)) =
      ((j ! : ℂ) * ((m - j)! : ℂ) * (ascPochhammer ℂ (m - j)).eval (μ + 3 / 2)) * (μ + 2⁻¹) by
      ring,
    kummerM_term_cancel hjm ((2 * m + 1)! : ℂ) (μ + 2⁻¹)]; ring
/-! ### Section 4: Eigenvalues `γ_n`, Dunkl Identities, Recurrence, and Szegő ODE -/

section DunklIdentities
variable (K : Type*) [Field K] [CharZero K]

/-- **Dunkl lowering identity**: for `∀ k < (n + 2) / 2, μ + 2⁻¹ + k ≠ 0`,
`T_μ(H_{n+1}^μ) = 2 * (n + 1) * H_n^μ`. -/
theorem dunklOp_genHermite_succ {μ : K} {n : ℕ}
    (hμ : ∀ k < (n + 2) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    dunklOp μ (genHermite K μ (n + 1)) = C (2 * ((n : K) + 1)) * genHermite K μ n := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have harg : μ - 2⁻¹ + 1 = μ + 2⁻¹ := by field_simp [h2]; ring
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hμ ⊢
    have hμm1 : ∀ k < m + 1, μ + 2⁻¹ + (k : K) ≠ 0 := fun k hk ↦ hμ k (by omega)
    rw [genHermite_two_mul_add_one_eq_genLaguerre K hμm1,
      genHermite_two_mul_eq_genLaguerre K (fun k hk ↦ hμ k (by omega)), mul_assoc, dunklOp_C_mul,
      dunklOp_X_mul_comp_X_sq]
    have hshift := congrArg (·.comp (X ^ 2)) (genLaguerre_dunkl_shift K (μ - 2⁻¹) m)
    rw [harg, add_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp, X_comp] at hshift
    rw [show C (1 + 2 * μ) * (genLaguerre K (μ + 2⁻¹) m).comp (X ^ 2) +
          2 * X ^ 2 * (genLaguerre K (μ + 2⁻¹) m).derivative.comp (X ^ 2) =
          C (2 * (μ + 2⁻¹ + (m : K))) * (genLaguerre K (μ - 2⁻¹) m).comp (X ^ 2) by
        rw [show C (1 + 2 * μ) = C (2 : K) * C (μ + 2⁻¹) by
              rw [← C_mul]; congr 1; field_simp [h2]; ring,
          show C (2 * (μ + 2⁻¹ + (m : K))) = C (2 : K) * C ((m : K) + (μ - 2⁻¹) + 1) by
            rw [← C_mul]; congr 1; field_simp [h2]; ring,
          show (2 : K[X]) = C (2 : K) by rw [C_ofNat]]
        linear_combination C (2 : K) * hshift, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2; rw [mul_comm _ (2 * _), mul_assoc,
      mul_div_ascPochhammer_succ (hμm1 m (Nat.lt_succ_self m)),
      Nat.factorial_succ (2 * m), Nat.cast_mul]; push_cast; ring
  · have hμm1 : ∀ k < m + 1, μ + 2⁻¹ + (k : K) ≠ 0 := fun k hk ↦ hμ k (by omega)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, genHermite_two_mul_eq_genLaguerre K hμm1,
      genHermite_two_mul_add_one_eq_genLaguerre K hμm1, dunklOp_C_mul, dunklOp_comp_X_sq,
      derivative_genLaguerre_succ, harg, neg_comp, show (2 : K[X]) = C (2 : K) by rw [C_ofNat]]
    have hC := congrArg C (show -((2 : K) * ((-1 : K) ^ (m + 1) * ((2 * (m + 1))! : K) /
        (ascPochhammer K (m + 1)).eval (μ + 2⁻¹))) =
        2 * (((2 * m + 1 : ℕ) : K) + 1) * ((-1 : K) ^ m * ((2 * m + 1)! : K) /
          (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
        Nat.cast_mul, pow_succ]; push_cast; ring)
    rw [map_neg, map_mul, map_mul] at hC
    linear_combination (X * (genLaguerre K (μ + 2⁻¹) m).comp (X ^ 2)) * hC

/-- **Algebraic three-term recurrence**: for `∀ k < (n + 2) / 2, μ + 2⁻¹ + k ≠ 0`,
`X * H_n^μ = (γ_{n+1} / (2 * (n + 1))) * H_{n+1}^μ + n * H_{n-1}^μ`. -/
theorem X_mul_genHermite {μ : K} {n : ℕ}
    (hμ : ∀ k < (n + 2) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    X * genHermite K μ n =
      C (dunklGamma μ (n + 1) / (2 * ((n : K) + 1))) * genHermite K μ (n + 1) +
        C (n : K) * genHermite K μ (n - 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have harg : μ - 2⁻¹ + 1 = μ + 2⁻¹ := by field_simp [h2]; ring
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at hμ ⊢
    have hμm1 : ∀ k < m + 1, μ + 2⁻¹ + (k : K) ≠ 0 := fun k hk ↦ hμ k (by omega)
    have hμm : ∀ k < m, μ + 2⁻¹ + (k : K) ≠ 0 := fun k hk ↦ hμ k (by omega)
    rw [dunklGamma_two_mul_add_one]
    cases m with
    | zero =>
      simp only [mul_zero, zero_add, genHermite_zero, genHermite_one, Nat.cast_zero, C_0, zero_mul,
        add_zero, mul_one, ← mul_assoc, ← C_mul]
      rw [show (1 + 2 * μ) / 2 * (μ + 2⁻¹)⁻¹ = 1 by
        rw [show (1 + 2 * μ) = 2 * (μ + 2⁻¹) by field_simp [h2]; ring,
          mul_div_cancel_left₀ _ h2, mul_inv_cancel₀ (by simpa using hμm1 0 Nat.one_pos)],
        C_1, one_mul]
    | succ r =>
      have h2r1 : ((2 * (r + 1) : ℕ) : K) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (2 * (r + 1))
      have hC1 := congrArg C (show (2 * ((r + 1 : ℕ) : K) + 1 + 2 * μ) /
          (2 * (((2 * (r + 1) : ℕ) : K) + 1)) * ((-1 : K) ^ (r + 1) * ((2 * (r + 1) + 1)! : K) /
            (ascPochhammer K (r + 2)).eval (μ + 2⁻¹)) =
          (-1 : K) ^ (r + 1) * ((2 * (r + 1))! : K) / (ascPochhammer K (r + 1)).eval (μ + 2⁻¹) by
        rw [show (2 * ((r + 1 : ℕ) : K) + 1 + 2 * μ) / (2 * (((2 * (r + 1) : ℕ) : K) + 1)) =
            (((2 * (r + 1) : ℕ) : K) + 1)⁻¹ * (μ + 2⁻¹ + ((r + 1 : ℕ) : K)) by
            push_cast; field_simp [h2, (by push_cast at h2r1; exact h2r1)]; ring,
          mul_assoc, mul_div_ascPochhammer_succ (hμm1 (r + 1) (Nat.lt_succ_self (r + 1))),
          Nat.factorial_succ (2 * (r + 1)), Nat.cast_mul, ← mul_div_assoc]; congr 1
        push_cast; field_simp [(by push_cast at h2r1; exact h2r1)])
      have hC2 := congrArg C (show ((2 * (r + 1) : ℕ) : K) *
          ((-1 : K) ^ r * ((2 * r + 1)! : K) / (ascPochhammer K (r + 1)).eval (μ + 2⁻¹)) =
          -((-1 : K) ^ (r + 1) * ((2 * (r + 1))! : K) / (ascPochhammer K (r + 1)).eval (μ + 2⁻¹)) by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ (2 * r + 1),
          Nat.cast_mul, pow_succ]; push_cast; ring)
      have hpas := congrArg (·.comp (X ^ 2)) (genLaguerre_succ_eq_sub K (μ - 2⁻¹) r)
      rw [harg, sub_comp] at hpas
      rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, genHermite_two_mul_eq_genLaguerre K hμm,
        genHermite_two_mul_add_one_eq_genLaguerre K hμm1,
        genHermite_two_mul_add_one_eq_genLaguerre K hμm, hpas]
      simp only [map_mul, map_neg] at hC1 hC2
      linear_combination (X * (genLaguerre K (μ + 2⁻¹) (r + 1)).comp (X ^ 2)) * (-hC1) +
        (X * (genLaguerre K (μ + 2⁻¹) r).comp (X ^ 2)) * (-hC2)
  · have hμm1 : ∀ k < m + 1, μ + 2⁻¹ + (k : K) ≠ 0 := fun k hk ↦ hμ k (by omega)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, dunklGamma_two_mul, Nat.add_sub_cancel,
      genHermite_two_mul_add_one_eq_genLaguerre K hμm1, genHermite_two_mul_eq_genLaguerre K hμm1,
      genHermite_two_mul_eq_genLaguerre K (fun k hk ↦ hμ k (by omega))]
    have hC1 := congrArg C (show (2 * ((m + 1 : ℕ) : K)) / (2 * (((2 * m + 1 : ℕ) : K) + 1)) *
        ((-1 : K) ^ (m + 1) * ((2 * (m + 1))! : K) / (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) =
        -((m : K) + 1) * ((-1 : K) ^ m * ((2 * m + 1)! : K) /
          (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) by
      rw [show (2 * ((m + 1 : ℕ) : K)) / (2 * (((2 * m + 1 : ℕ) : K) + 1)) = 2⁻¹ by
          rw [div_eq_iff (mul_ne_zero h2 (by exact_mod_cast Nat.succ_ne_zero (2 * m + 1)))]
          push_cast; field_simp [h2]; ring,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
        Nat.cast_mul, pow_succ]; push_cast; field_simp [h2]; ring)
    have hC2 := congrArg C (show ((2 * m + 1 : ℕ) : K) *
        ((-1 : K) ^ m * ((2 * m)! : K) / (ascPochhammer K m).eval (μ + 2⁻¹)) =
        ((m : K) + (μ - 2⁻¹) + 1) * ((-1 : K) ^ m * ((2 * m + 1)! : K) /
          (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)) by
      rw [show (m : K) + (μ - 2⁻¹) + 1 = μ + 2⁻¹ + (m : K) by field_simp [h2]; ring,
        mul_div_ascPochhammer_succ (hμm1 m (Nat.lt_succ_self m)),
        Nat.factorial_succ (2 * m), Nat.cast_mul]; ring)
    have hrel := congrArg (·.comp (X ^ 2)) (X_mul_genLaguerre_succ_param K (μ - 2⁻¹) m)
    rw [harg, mul_comp, X_comp, sub_comp, mul_comp, mul_comp, C_comp, C_comp] at hrel
    simp only [map_mul, map_neg] at hC1 hC2
    set c := (-1 : K) ^ m * ((2 * m + 1)! : K) / (ascPochhammer K (m + 1)).eval (μ + 2⁻¹)
    linear_combination C c * hrel - (genLaguerre K (μ - 2⁻¹) (m + 1)).comp (X ^ 2) * hC1 -
      (genLaguerre K (μ - 2⁻¹) m).comp (X ^ 2) * hC2

/-- **Bridge to physicists' Hermite polynomials**: `genHermite K 0 n` equals `physicistsHermite n`
mapped along `Int.castRingHom K`. -/
theorem genHermite_zero_param (n : ℕ) :
    genHermite K 0 n = (physicistsHermite n).map (Int.castRingHom K) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [genHermite_one, zero_add, inv_inv, physicistsHermite_one]; simp [C_ofNat]
  | more n ih1 ih2 =>
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hrec := X_mul_genHermite K (μ := (0 : K)) (n := n + 1) (fun k _ ↦ half_add_nat_ne_zero k)
    rw [Nat.add_sub_cancel, show dunklGamma (0 : K) (n + 2) / (2 * (((n + 1 : ℕ) : K) + 1)) =
        2⁻¹ by
      rw [show dunklGamma (0 : K) (n + 2) = ((n + 2 : ℕ) : K) by
            rw [dunklGamma_def]; split_ifs <;> ring,
          div_eq_iff (mul_ne_zero h2 (by exact_mod_cast Nat.succ_ne_zero (n + 1)))]
      push_cast; field_simp [h2]; ring] at hrec
    have h2r := congrArg (C (2 : K) * ·) hrec
    rw [mul_add, ← mul_assoc (C (2 : K)) (C 2⁻¹), ← C_mul, mul_inv_cancel₀ h2, C_1, one_mul,
      ← mul_assoc (C (2 : K)) (C _), ← C_mul, C_ofNat] at h2r; push_cast at h2r
    rw [show genHermite K 0 (n + 2) =
        2 * X * genHermite K 0 (n + 1) - C (2 * ((n : K) + 1)) * genHermite K 0 n by
        linear_combination -h2r, ih1, ih2, physicistsHermite_add_two, zsmul_eq_mul, ← C_eq_intCast]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, map_X,
      Polynomial.map_C, Int.coe_castRingHom]; push_cast; simp only [C_mul, C_add, C_ofNat, C_1]

/-- **Second-order Dunkl eigenvalue equation**: for `∀ k < (n + 1) / 2, μ + 2⁻¹ + k ≠ 0`,
`(T_μ^2 - 2 X T_μ) H_n^μ = -2 γ_n H_n^μ`. -/
theorem dunklOp_sq_sub_two_X_mul_dunklOp_genHermite {μ : K} {n : ℕ}
    (hμ : ∀ k < (n + 1) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    dunklOp μ (dunklOp μ (genHermite K μ n)) - 2 * X * dunklOp μ (genHermite K μ n) =
      -C (2 * dunklGamma μ n) * genHermite K μ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hμ' : ∀ k < (m + 2) / 2, μ + 2⁻¹ + (k : K) ≠ 0 := hμ
    have hd2 : dunklOp μ (genHermite K μ m) = C (2 * (m : K)) * genHermite K μ (m - 1) := by
      cases m with
      | zero => simp
      | succ r => simpa [Nat.cast_add, Nat.cast_one] using
          dunklOp_genHermite_succ K (μ := μ) (n := r) (fun k hk ↦ hμ' k (by omega))
    rw [dunklOp_genHermite_succ K hμ', dunklOp_C_mul, hd2,
      show 2 * X * (C (2 * ((m : K) + 1)) * genHermite K μ m) =
        C (4 * ((m : K) + 1)) * (X * genHermite K μ m) by
        rw [show C (4 * ((m : K) + 1)) = C (2 : K) * C (2 * ((m : K) + 1)) by
          rw [← C_mul]; congr 1; ring, C_ofNat]; ring,
      X_mul_genHermite K hμ', mul_add (C (4 * ((m : K) + 1))),
      ← mul_assoc (C (2 * ((m : K) + 1))), ← C_mul, ← mul_assoc (C (4 * ((m : K) + 1))), ← C_mul,
      ← mul_assoc (C (4 * ((m : K) + 1))), ← C_mul,
      show 4 * ((m : K) + 1) * (dunklGamma μ (m + 1) / (2 * ((m : K) + 1))) =
        2 * dunklGamma μ (m + 1) by
        field_simp [(by exact_mod_cast Nat.succ_ne_zero m : (m : K) + 1 ≠ 0)]; ring,
      show 2 * ((m : K) + 1) * (2 * (m : K)) = 4 * ((m : K) + 1) * (m : K) by ring]; ring

/-- **Szegő second-order differential equation** (cleared of `1 / x`): for
`∀ k < (n + 1) / 2, μ + 2⁻¹ + k ≠ 0`,
`X^2 (H_n^μ)'' + (2 μ X - 2 X^3) (H_n^μ)' + (2 n X^2 - 2 μ (n % 2)) H_n^μ = 0`. -/
theorem genHermite_szego_ode {μ : K} {n : ℕ}
    (hμ : ∀ k < (n + 1) / 2, μ + 2⁻¹ + (k : K) ≠ 0) :
    X ^ 2 * (genHermite K μ n).derivative.derivative +
      (C (2 * μ) * X - 2 * X ^ 3) * (genHermite K μ n).derivative +
      (C (2 * (n : K)) * X ^ 2 - C (2 * μ * ((n % 2 : ℕ) : K))) * genHermite K μ n = 0 := by
  have heig := dunklOp_sq_sub_two_X_mul_dunklOp_genHermite K hμ
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul] at heig ⊢; set p := genHermite K μ (2 * m)
    have hp : p.IsEven := isEven_genHermite_two_mul K μ m
    have hT1 : dunklOp μ p = p.derivative := dunklOp_of_isEven μ hp
    have hXT2 := X_mul_dunklOp_of_isOdd μ
      (show p.derivative.IsOdd by rw [← hT1]; exact hp.dunklOp μ)
    have hX2 := congrArg (X ^ 2 * ·) heig
    rw [hT1, dunklGamma_two_mul] at hX2
    rw [show (2 * m) % 2 = 0 by omega, Nat.cast_zero, mul_zero, C_0, sub_zero]
    push_cast; linear_combination hX2 - X * hXT2
  · set p := genHermite K μ (2 * m + 1); have hp : p.IsOdd := isOdd_genHermite_two_mul_add_one K μ m
    have hXT1 := X_mul_dunklOp_of_isOdd μ hp; have hd_XT1 := congrArg derivative hXT1
    simp only [derivative_mul, derivative_X, one_mul, derivative_add, derivative_C, zero_mul,
      zero_add] at hd_XT1
    have hX2T2 : X ^ 2 * dunklOp μ (dunklOp μ p) =
        X ^ 2 * p.derivative.derivative + C (2 * μ) * X * p.derivative - C (2 * μ) * p := by
      rw [dunklOp_of_isEven μ (hp.dunklOp μ)]; linear_combination X * hd_XT1 - hXT1
    have hX2 := congrArg (X ^ 2 * ·) heig
    rw [dunklGamma_two_mul_add_one,
      show C (2 * (2 * (m : K) + 1 + 2 * μ)) = C (2 * (2 * (m : K) + 1)) + 2 * C (2 * μ) by
        rw [← C_ofNat 2, ← C_mul, ← C_add]; congr 1; ring] at hX2
    rw [show (2 * m + 1) % 2 = 1 by omega, Nat.cast_one, mul_one]
    push_cast; linear_combination hX2 - hX2T2 + 2 * X ^ 2 * hXT1
end DunklIdentities
/-! ### Section 5: Real Orthogonality and Orthonormal System -/

/-- The generalized Hermite orthogonality weight `w_μ(x) = |x| ^ (2 * μ) * exp (-(x ^ 2))`. -/
def genHermiteWeight (μ x : ℝ) : ℝ := |x| ^ (2 * μ) * Real.exp (-(x ^ 2))

/-- Definitional expansion of `Polynomial.genHermiteWeight`. -/
theorem genHermiteWeight_def (μ x : ℝ) :
    genHermiteWeight μ x = |x| ^ (2 * μ) * Real.exp (-(x ^ 2)) := by rfl

/-- Evenness of the generalized Hermite weight: `w_μ(-x) = w_μ(x)`. -/
@[simp, grind =] theorem genHermiteWeight_neg (μ x : ℝ) :
    genHermiteWeight μ (-x) = genHermiteWeight μ x := by simp [genHermiteWeight_def]

/-- Nonnegativity of the generalized Hermite weight: `0 ≤ w_μ(x)`. -/
theorem genHermiteWeight_nonneg (μ x : ℝ) : 0 ≤ genHermiteWeight μ x := by
  rw [genHermiteWeight_def]; positivity

/-- Exact squared `L²` norm `h_n^μ` of `genHermite ℝ μ n` against `genHermiteWeight μ` on `ℝ`. -/
def genHermiteNormSq (μ : ℝ) (n : ℕ) : ℝ :=
  let m := n / 2
  if Even n then
    (n ! : ℝ) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 / ((m ! : ℝ) * Real.Gamma (m + μ + 1 / 2))
  else
    (n ! : ℝ) ^ 2 * Real.Gamma (μ + 3 / 2) ^ 2 /
      ((m ! : ℝ) * Real.Gamma (m + μ + 3 / 2) * (μ + 1 / 2) ^ 2)

/-- Definitional expansion of `Polynomial.genHermiteNormSq`. -/
theorem genHermiteNormSq_def (μ : ℝ) (n : ℕ) :
    genHermiteNormSq μ n =
      if Even n then
        (n ! : ℝ) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 /
          (((n / 2)! : ℝ) * Real.Gamma ((n / 2 : ℕ) + μ + 1 / 2))
      else
        (n ! : ℝ) ^ 2 * Real.Gamma (μ + 3 / 2) ^ 2 /
          (((n / 2)! : ℝ) * Real.Gamma ((n / 2 : ℕ) + μ + 3 / 2) * (μ + 1 / 2) ^ 2) := by rfl

/-- Even-index formula for `genHermiteNormSq`. -/
theorem genHermiteNormSq_two_mul (μ : ℝ) (m : ℕ) :
    genHermiteNormSq μ (2 * m) =
      ((2 * m)! : ℝ) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 /
        ((m ! : ℝ) * Real.Gamma (m + μ + 1 / 2)) := by
  rw [genHermiteNormSq_def, ite_eq_left (even_two_mul m), show (2 * m) / 2 = m by omega]

/-- Odd-index formula for `genHermiteNormSq`. -/
theorem genHermiteNormSq_two_mul_add_one (μ : ℝ) (m : ℕ) :
    genHermiteNormSq μ (2 * m + 1) =
      ((2 * m + 1)! : ℝ) ^ 2 * Real.Gamma (μ + 3 / 2) ^ 2 /
        ((m ! : ℝ) * Real.Gamma (m + μ + 3 / 2) * (μ + 1 / 2) ^ 2) := by
  rw [genHermiteNormSq_def, ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)),
    show (2 * m + 1) / 2 = m by omega]

private lemma genHermiteNormSq_two_mul_add_one_simp {μ : ℝ} (hμ : -1 / 2 < μ) (m : ℕ) :
    genHermiteNormSq μ (2 * m + 1) =
      ((2 * m + 1)! : ℝ) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 /
        ((m ! : ℝ) * Real.Gamma (m + μ + 3 / 2)) := by
  rw [genHermiteNormSq_two_mul_add_one]
  have hμ_ne : μ + 1 / 2 ≠ 0 := by linarith
  rw [show μ + 3 / 2 = (μ + 1 / 2) + 1 by ring, Real.Gamma_add_one hμ_ne, mul_pow,
    show ((2 * m + 1)! : ℝ) ^ 2 * ((μ + 1 / 2) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2) =
      (μ + 1 / 2) ^ 2 * (((2 * m + 1)! : ℝ) ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2) by ring,
    show (m ! : ℝ) * Real.Gamma ((m : ℝ) + μ + 3 / 2) * (μ + 1 / 2) ^ 2 =
      (μ + 1 / 2) ^ 2 * ((m ! : ℝ) * Real.Gamma ((m : ℝ) + μ + 3 / 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hμ_ne)]

/-- At `n = 0` and `-1 / 2 < μ`, `genHermiteNormSq μ 0 = Real.Gamma (μ + 1 / 2)`. -/
theorem genHermiteNormSq_zero {μ : ℝ} (hμ : -1 / 2 < μ) :
    genHermiteNormSq μ 0 = Real.Gamma (μ + 1 / 2) := by
  have hΓ : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simpa [sq, mul_div_cancel_right₀ _ hΓ] using genHermiteNormSq_two_mul μ 0

/-- Strict positivity of `genHermiteNormSq μ n` for `-1 / 2 < μ`. -/
theorem genHermiteNormSq_pos {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) : 0 < genHermiteNormSq μ n := by
  have hΓ0 := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 / 2)
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < m + μ + 1 / 2)
    have h2 : (0 : ℝ) < (2 * m)! := Nat.cast_pos.mpr (2 * m).factorial_pos
    have h3 : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    rw [← two_mul, genHermiteNormSq_two_mul]; positivity
  · have h1 := Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] : 0 < m + μ + 3 / 2)
    have h2 : (0 : ℝ) < (2 * m + 1)! := Nat.cast_pos.mpr (2 * m + 1).factorial_pos
    have h3 : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    rw [genHermiteNormSq_two_mul_add_one_simp hμ]; positivity

/-- Ratio of consecutive squared norms: `h_{n+1}^μ / h_n^μ = 2 * (n + 1)^2 / γ_{n+1}`. -/
theorem genHermiteNormSq_succ_div {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    genHermiteNormSq μ (n + 1) / genHermiteNormSq μ n =
      2 * ((n : ℝ) + 1) ^ 2 / dunklGamma μ (n + 1) := by
  rw [div_eq_div_iff (genHermiteNormSq_pos hμ n).ne' (dunklGamma_pos hμ (Nat.succ_pos n)).ne']
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hmμ : (m : ℝ) + μ + 1 / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hΓm := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      0 < (m : ℝ) + μ + 1 / 2)).ne'
    rw [← two_mul, genHermiteNormSq_two_mul_add_one_simp hμ, genHermiteNormSq_two_mul,
      dunklGamma_two_mul_add_one, show (m : ℝ) + μ + 3 / 2 = ((m : ℝ) + μ + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hmμ, Nat.factorial_succ (2 * m), Nat.cast_mul, div_mul_eq_mul_div,
      mul_div_assoc',
      div_eq_div_iff (mul_ne_zero hm_ne (mul_ne_zero hmμ hΓm)) (mul_ne_zero hm_ne hΓm)]
    push_cast; ring
  · have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hΓm := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      0 < (m : ℝ) + μ + 3 / 2)).ne'
    rw [Nat.succ_eq_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, genHermiteNormSq_two_mul,
      genHermiteNormSq_two_mul_add_one_simp hμ, dunklGamma_two_mul,
      show ((m + 1 : ℕ) : ℝ) + μ + 1 / 2 = (m : ℝ) + μ + 3 / 2 by push_cast; ring,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul, div_mul_eq_mul_div, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hm_ne)
        hΓm) (mul_ne_zero hm_ne hΓm)]
    push_cast; ring

private lemma integrable_pow_mul_genHermiteWeight {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * genHermiteWeight μ x) := by
  have hdom := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (p := 2) two_pos).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < 2 * μ + (k : ℝ))
  refine hdom.mono'
    ((measurable_id.pow_const k).mul ((continuous_abs.measurable.pow_const (2 * μ)).mul
      (Real.continuous_exp.measurable.comp (measurable_id.pow_const 2).neg))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [genHermiteWeight_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), abs_of_pos (Real.exp_pos _),
    Real.rpow_two, sq_abs]
  by_cases hx : x = 0
  · subst hx; cases k with
    | zero => simp
    | succ r => simp only [zero_pow (Nat.succ_ne_zero r), zero_mul, abs_zero]; positivity
  · rw [Real.rpow_add (abs_pos.mpr hx), Real.rpow_natCast]; exact le_of_eq (by ring)

/-- Every real polynomial is integrable on `ℝ` against `genHermiteWeight μ` for `-1 / 2 < μ`. -/
theorem integrable_poly_mul_genHermiteWeight {μ : ℝ} (hμ : -1 / 2 < μ) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * genHermiteWeight μ x) := by
  refine (integrable_finsetSum (range (p.natDegree + 1)) fun k _ ↦
    (integrable_pow_mul_genHermiteWeight hμ k).const_mul (p.coeff k)).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [eval_eq_sum_range, sum_mul]; exact sum_congr rfl fun k _ ↦ by ring

private lemma integral_genLaguerre_comp_sq_mul_rpow_exp {α : ℝ} (hα : -1 < α) (a b : ℕ) :
    ∫ x : ℝ, (genLaguerre ℝ α a).eval (x ^ 2) * (genLaguerre ℝ α b).eval (x ^ 2) *
        (|x| ^ (2 * α + 1) * Real.exp (-(x ^ 2))) =
      if a = b then Real.Gamma (α + b + 1) / (b ! : ℝ) else 0 := by
  let f : ℝ → ℝ := fun t ↦ (genLaguerre ℝ α a).eval (t ^ 2) *
    (genLaguerre ℝ α b).eval (t ^ 2) * (t ^ (2 * α + 1) * Real.exp (-(t ^ 2)))
  rw [show (fun x : ℝ ↦ (genLaguerre ℝ α a).eval (x ^ 2) * (genLaguerre ℝ α b).eval (x ^ 2) *
        (|x| ^ (2 * α + 1) * Real.exp (-(x ^ 2)))) = fun x ↦ f |x| by ext x; simp only [f, sq_abs],
    integral_comp_abs (f := f), ← integral_genLaguerre_mul hα a b,
    ← integral_comp_rpow_Ioi_of_pos (g := fun u : ℝ ↦ (genLaguerre ℝ α a).eval u *
      (genLaguerre ℝ α b).eval u * (u ^ α * Real.exp (-u))) (p := (2 : ℝ)) two_pos,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  simp only [f]; rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    ← Real.rpow_two x, ← Real.rpow_mul hx.le,
    show x ^ (2 * α + 1) = x * x ^ (2 * α) by rw [Real.rpow_add hx, Real.rpow_one, mul_comm],
    Real.rpow_two]; ring

private lemma integral_genHermite_same_parity_aux {μ α : ℝ} {a b m : ℕ} {c₁ c₂ N Γa : ℝ}
    {p q : ℝ[X]} (hμ : -1 / 2 < μ) (hα : -1 < α) (hΓa : 0 < Γa) (harg : μ + 2⁻¹ + (m : ℝ) = Γa)
    (hαarg : α + (a : ℝ) + 1 = Γa)
    (hc : a = b → c₁ = (-1 : ℝ) ^ a * N / (ascPochhammer ℝ m).eval (μ + 2⁻¹) ∧ c₂ = c₁)
    (hpq : ∀ x : ℝ, p.eval x * q.eval x * genHermiteWeight μ x = (c₁ * c₂) *
      ((genLaguerre ℝ α a).eval (x ^ 2) * (genLaguerre ℝ α b).eval (x ^ 2) *
        (|x| ^ (2 * α + 1) * Real.exp (-(x ^ 2))))) :
    ∫ x : ℝ, p.eval x * q.eval x * genHermiteWeight μ x =
      if a = b then N ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 / ((a ! : ℝ) * Real.Gamma Γa) else 0 := by
  rw [integral_congr_ae (Filter.Eventually.of_forall hpq), integral_const_mul,
    integral_genLaguerre_comp_sq_mul_rpow_exp hα a b]
  by_cases hab : a = b
  · obtain ⟨h1, h2⟩ := hc hab; subst hab
    rw [ite_eq_left rfl, ite_eq_left rfl, h2, h1, hαarg]
    have hpoch : (ascPochhammer ℝ m).eval (μ + 2⁻¹) = Real.Gamma Γa / Real.Gamma (μ + 1 / 2) := by
      rw [← harg, show μ + (2 : ℝ)⁻¹ = μ + 1 / 2 by ring]
      exact (Real.Gamma_add_nat_div_Gamma_eq (μ + 1 / 2) fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]).symm
    have hΓ := (Real.Gamma_pos_of_pos hΓa).ne'
    have ha_ne : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    rw [hpoch, div_div_eq_mul_div, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hΓ hΓ) ha_ne) (mul_ne_zero ha_ne hΓ),
      show (-1 : ℝ) ^ a * N * Real.Gamma (μ + 1 / 2) * ((-1 : ℝ) ^ a * N * Real.Gamma (μ + 1 / 2)) *
          Real.Gamma Γa * ((a ! : ℝ) * Real.Gamma Γa) = ((-1 : ℝ) ^ a) ^ 2 *
          (N ^ 2 * Real.Gamma (μ + 1 / 2) ^ 2 * (Real.Gamma Γa * Real.Gamma Γa * (a ! : ℝ))) by
        ring, ← pow_mul, mul_comm a 2, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [ite_eq_right hab, ite_eq_right hab, mul_zero]

/-- **Full real-line orthogonality and squared `L²` norm** of generalized Hermite polynomials
for `-1 / 2 < μ`. -/
theorem integral_genHermite_mul {μ : ℝ} (hμ : -1 / 2 < μ) (j n : ℕ) :
    ∫ x : ℝ, (genHermite ℝ μ j).eval x * (genHermite ℝ μ n).eval x * genHermiteWeight μ x =
      if j = n then genHermiteNormSq μ n else 0 := by
  rcases Nat.even_or_odd j with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd n with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have hL := fun m ↦ genHermite_two_mul_eq_genLaguerre ℝ (μ := μ) (m := m)
      (fun k _ ↦ real_half_add_nat_ne_zero hμ k)
    rw [← two_mul, ← two_mul, integral_genHermite_same_parity_aux hμ (α := μ - 2⁻¹) (a := a)
      (b := b) (m := a) (N := ((2 * a)! : ℝ)) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) a] : 0 < (a : ℝ) + μ + 1 / 2) (by ring) (by ring)
      (c₁ := (-1 : ℝ) ^ a * ((2 * a)! : ℝ) / (ascPochhammer ℝ a).eval (μ + 2⁻¹))
      (c₂ := (-1 : ℝ) ^ b * ((2 * b)! : ℝ) / (ascPochhammer ℝ b).eval (μ + 2⁻¹))
      (fun h ↦ ⟨rfl, by subst h; rfl⟩) fun x ↦ by
        rw [hL a, hL b, genHermiteWeight_def]
        simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X]
        rw [show 2 * (μ - 2⁻¹) + 1 = 2 * μ by ring]; ring]
    split_ifs <;> first | omega | rfl | (subst_vars; exact (genHermiteNormSq_two_mul μ _).symm)
  · rw [← two_mul, ite_eq_right (by omega)]
    refine MeasureTheory.integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [(isEven_genHermite_two_mul ℝ μ a).eval_neg x,
      (isOdd_genHermite_two_mul_add_one ℝ μ b).eval_neg x, genHermiteWeight_neg]; ring
  · rw [← two_mul, ite_eq_right (by omega)]
    refine MeasureTheory.integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [(isOdd_genHermite_two_mul_add_one ℝ μ a).eval_neg x,
      (isEven_genHermite_two_mul ℝ μ b).eval_neg x, genHermiteWeight_neg]; ring
  · have hL := fun m ↦ genHermite_two_mul_add_one_eq_genLaguerre ℝ (μ := μ) (m := m)
      (fun k _ ↦ real_half_add_nat_ne_zero hμ k)
    rw [integral_genHermite_same_parity_aux hμ (α := μ + 2⁻¹) (a := a) (b := b) (m := a + 1)
      (N := ((2 * a + 1)! : ℝ)) (by linarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) a] : 0 < (a : ℝ) + μ + 3 / 2)
      (by push_cast; ring) (by ring)
      (c₁ := (-1 : ℝ) ^ a * ((2 * a + 1)! : ℝ) / (ascPochhammer ℝ (a + 1)).eval (μ + 2⁻¹))
      (c₂ := (-1 : ℝ) ^ b * ((2 * b + 1)! : ℝ) / (ascPochhammer ℝ (b + 1)).eval (μ + 2⁻¹))
      (fun h ↦ ⟨rfl, by subst h; rfl⟩) fun x ↦ by
        rw [hL a, hL b, genHermiteWeight_def]
        simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X]
        have hxsq : x * x * |x| ^ (2 * μ) = |x| ^ (2 * (μ + 2⁻¹) + 1) := by
          by_cases hx : x = 0
          · subst hx; simp [Real.zero_rpow (by linarith : 2 * (μ + 2⁻¹) + 1 ≠ 0)]
          · rw [show 2 * (μ + 2⁻¹) + 1 = 2 + 2 * μ by ring, Real.rpow_add (abs_pos.mpr hx),
              Real.rpow_two, sq_abs, sq]
        linear_combination (((-1 : ℝ) ^ a * ((2 * a + 1)! : ℝ) /
            (ascPochhammer ℝ (a + 1)).eval (μ + 2⁻¹)) *
          ((-1 : ℝ) ^ b * ((2 * b + 1)! : ℝ) / (ascPochhammer ℝ (b + 1)).eval (μ + 2⁻¹)) *
          (genLaguerre ℝ (μ + 2⁻¹) a).eval (x ^ 2) *
          (genLaguerre ℝ (μ + 2⁻¹) b).eval (x ^ 2) * Real.exp (-(x ^ 2))) * hxsq]
    split_ifs <;> first | omega | rfl |
      (subst_vars; exact (genHermiteNormSq_two_mul_add_one_simp hμ _).symm)

/-! #### Orthonormal Generalized Hermite Sequence -/

/-- The `n`-th orthonormal generalized Hermite polynomial `\widetilde{H}_n^μ`. -/
def orthonormalGenHermite (μ : ℝ) (n : ℕ) : ℝ[X] :=
  C (1 / Real.sqrt (genHermiteNormSq μ n)) * genHermite ℝ μ n

/-- Definitional expansion of `Polynomial.orthonormalGenHermite`. -/
theorem orthonormalGenHermite_def (μ : ℝ) (n : ℕ) :
    orthonormalGenHermite μ n = C (1 / Real.sqrt (genHermiteNormSq μ n)) * genHermite ℝ μ n := by
  rfl

/-- At `n = 0` and `-1 / 2 < μ`, `orthonormalGenHermite μ 0 = C (1 / √(Γ(μ + 1/2)))`. -/
theorem orthonormalGenHermite_zero {μ : ℝ} (hμ : -1 / 2 < μ) :
    orthonormalGenHermite μ 0 = C (1 / Real.sqrt (Real.Gamma (μ + 1 / 2))) := by
  rw [orthonormalGenHermite_def, genHermiteNormSq_zero hμ, genHermite_zero, mul_one]

/-- For `-1 / 2 < μ`, `orthonormalGenHermite μ n` has natural degree `n`. -/
theorem natDegree_orthonormalGenHermite {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    (orthonormalGenHermite μ n).natDegree = n := by
  rw [orthonormalGenHermite_def,
    natDegree_C_mul (one_div_ne_zero (Real.sqrt_pos.mpr (genHermiteNormSq_pos hμ n)).ne'),
    natDegree_genHermite ℝ (fun k _ ↦ real_half_add_nat_ne_zero hμ k)]

/-- For `-1 / 2 < μ`, every `orthonormalGenHermite μ n` is nonzero. -/
theorem orthonormalGenHermite_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    orthonormalGenHermite μ n ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (genHermiteNormSq_pos hμ n)).ne'))
    (genHermite_ne_zero ℝ (fun k _ ↦ real_half_add_nat_ne_zero hμ k))

/-- Parity of `orthonormalGenHermite`: `\widetilde{H}_n^μ(-X) = (-1)^n * \widetilde{H}_n^μ(X)`. -/
theorem orthonormalGenHermite_comp_neg_X (μ : ℝ) (n : ℕ) :
    (orthonormalGenHermite μ n).comp (-X) = C ((-1 : ℝ) ^ n) * orthonormalGenHermite μ n := by
  rw [orthonormalGenHermite_def, mul_comp, C_comp, genHermite_comp_neg_X]; ring

/-- Recurrence coefficient `a_n = √(γ_n / 2)` for the orthonormal generalized Hermite sequence. -/
def genHermiteRecA (μ : ℝ) (n : ℕ) : ℝ := Real.sqrt (dunklGamma μ n / 2)

/-- Definitional expansion of `Polynomial.genHermiteRecA`. -/
theorem genHermiteRecA_def (μ : ℝ) (n : ℕ) :
    genHermiteRecA μ n = Real.sqrt (dunklGamma μ n / 2) := by rfl

/-- At `n = 0`, `genHermiteRecA μ 0 = 0`. -/
@[simp, grind =] theorem genHermiteRecA_zero (μ : ℝ) : genHermiteRecA μ 0 = 0 := by
  simp [genHermiteRecA_def]

/-- For `-1 / 2 < μ` and `1 ≤ n`, `genHermiteRecA μ n` is strictly positive. -/
theorem genHermiteRecA_pos {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} (hn : 1 ≤ n) :
    0 < genHermiteRecA μ n := Real.sqrt_pos.mpr (div_pos (dunklGamma_pos hμ hn) two_pos)

/-- For `-1 / 2 < μ`, `(genHermiteRecA μ n) ^ 2 = dunklGamma μ n / 2`. -/
theorem genHermiteRecA_sq {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    genHermiteRecA μ n ^ 2 = dunklGamma μ n / 2 :=
  Real.sq_sqrt (div_nonneg (dunklGamma_nonneg hμ n) zero_le_two)

/-- **Orthonormality of `orthonormalGenHermite`** on `ℝ` against `genHermiteWeight μ`. -/
theorem integral_orthonormalGenHermite_mul {μ : ℝ} (hμ : -1 / 2 < μ) (j n : ℕ) :
    ∫ x : ℝ, (orthonormalGenHermite μ j).eval x * (orthonormalGenHermite μ n).eval x *
        genHermiteWeight μ x = if j = n then 1 else 0 := by
  rw [show (fun x : ℝ ↦ (orthonormalGenHermite μ j).eval x *
        (orthonormalGenHermite μ n).eval x * genHermiteWeight μ x) =
        fun x : ℝ ↦ ((1 / Real.sqrt (genHermiteNormSq μ j)) *
          (1 / Real.sqrt (genHermiteNormSq μ n))) *
          ((genHermite ℝ μ j).eval x * (genHermite ℝ μ n).eval x * genHermiteWeight μ x) by
      ext x; simp only [orthonormalGenHermite_def, eval_mul, eval_C]; ring,
    integral_const_mul, integral_genHermite_mul hμ]
  split_ifs with h
  · subst h; have hpos := genHermiteNormSq_pos hμ j
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le, one_div_mul_cancel hpos.ne']
  · rw [mul_zero]

/-- **Symmetric three-term recurrence** for `orthonormalGenHermite` (`-1 / 2 < μ`):
`a_n \widetilde{H}_{n-1}^μ + a_{n+1} \widetilde{H}_{n+1}^μ = X \widetilde{H}_n^μ`. -/
theorem X_mul_orthonormalGenHermite {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    C (genHermiteRecA μ n) * orthonormalGenHermite μ (n - 1) +
      C (genHermiteRecA μ (n + 1)) * orthonormalGenHermite μ (n + 1) =
      X * orthonormalGenHermite μ n := by
  have hsn := (Real.sqrt_pos.mpr (genHermiteNormSq_pos hμ n)).ne'
  have hsq_eq : ∀ {a x y z : ℝ}, 0 ≤ a → 0 ≤ x → 0 < y → 0 ≤ z → a ^ 2 * (x / y) = z →
      a * (Real.sqrt x / Real.sqrt y) = Real.sqrt z := fun {a x y z} ha hx hy hz heq ↦ by
    rw [← Real.sqrt_div hx]
    refine (sq_eq_sq₀ (mul_nonneg ha (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg hx hy.le), Real.sq_sqrt hz, heq]
  have hc1 : dunklGamma μ (n + 1) / (2 * ((n : ℝ) + 1)) *
      (Real.sqrt (genHermiteNormSq μ (n + 1)) / Real.sqrt (genHermiteNormSq μ n)) =
      genHermiteRecA μ (n + 1) := by
    have hγ1 := dunklGamma_pos hμ (Nat.succ_pos n); rw [genHermiteRecA_def]
    refine hsq_eq (by positivity) (genHermiteNormSq_pos hμ (n + 1)).le
      (genHermiteNormSq_pos hμ n) (by positivity) ?_
    rw [genHermiteNormSq_succ_div hμ n]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0), hγ1.ne']
  have hc0 : (n : ℝ) * (Real.sqrt (genHermiteNormSq μ (n - 1)) /
      Real.sqrt (genHermiteNormSq μ n)) = genHermiteRecA μ n := by
    cases n with
    | zero => simp
    | succ m =>
      have hγ := dunklGamma_pos hμ m.succ_pos; rw [Nat.add_sub_cancel, genHermiteRecA_def]
      refine hsq_eq (by positivity) (genHermiteNormSq_pos hμ m).le
        (genHermiteNormSq_pos hμ (m + 1)) (by positivity) ?_
      rw [← inv_div, genHermiteNormSq_succ_div hμ m, inv_div]; push_cast
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  rw [show X * orthonormalGenHermite μ n =
        C (1 / Real.sqrt (genHermiteNormSq μ n)) * (X * genHermite ℝ μ n) by
        rw [orthonormalGenHermite_def]; ring,
    X_mul_genHermite ℝ (fun k _ ↦ real_half_add_nat_ne_zero hμ k), mul_add, add_comm]
  congr 1 <;> (rw [orthonormalGenHermite_def, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2)
  · rw [← hc1]; field_simp [hsn, (Real.sqrt_pos.mpr (genHermiteNormSq_pos hμ (n + 1))).ne']
  · rw [← hc0]; field_simp [hsn, (Real.sqrt_pos.mpr (genHermiteNormSq_pos hμ (n - 1))).ne']

/-- **Second-order Dunkl eigenvalue equation for `orthonormalGenHermite`** (`-1 / 2 < μ`):
`(T_μ^2 - 2 X T_μ) \widetilde{H}_n^μ = -2 γ_n \widetilde{H}_n^μ`. -/
theorem dunklOp_sq_sub_two_X_mul_dunklOp_orthonormalGenHermite {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    dunklOp μ (dunklOp μ (orthonormalGenHermite μ n)) -
      2 * X * dunklOp μ (orthonormalGenHermite μ n) =
      -C (2 * dunklGamma μ n) * orthonormalGenHermite μ n := by
  have heig := dunklOp_sq_sub_two_X_mul_dunklOp_genHermite ℝ (μ := μ) (n := n)
    (fun k _ ↦ real_half_add_nat_ne_zero hμ k)
  rw [orthonormalGenHermite_def, dunklOp_C_mul, dunklOp_C_mul]
  linear_combination C (1 / Real.sqrt (genHermiteNormSq μ n)) * heig

/-! ### Section 6: Non-Vacuity and Pole Sharpness Witnesses -/

/-- Concrete rational witness at `μ = 1, n = 2`: `H_2^1(X) = (4 / 3) X^2 - 2`. -/
theorem genHermite_rat_one_two_witness : genHermite ℚ 1 2 = C (4 / 3 : ℚ) * X ^ 2 - 2 := by
  rw [genHermite_two]; norm_num

/-- Concrete classical specialization witness at `μ = 0, n = 2`: `H_2^0(X) = 4 X^2 - 2`. -/
theorem genHermite_rat_zero_two_witness : genHermite ℚ 0 2 = 4 * X ^ 2 - 2 := by
  rw [genHermite_two]; norm_num [C_ofNat]

/-- Pole sharpness witness at `μ = -1 / 2`: `T_{-1/2}(H_1^{-1/2}) ≠ 2 H_0^{-1/2}`, showing that
the non-pole guard in `Polynomial.dunklOp_genHermite_succ` is genuinely necessary. -/
theorem dunklOp_genHermite_pole_sharpness :
    dunklOp (-2⁻¹ : ℚ) (genHermite ℚ (-2⁻¹) 1) ≠ C (2 : ℚ) * genHermite ℚ (-2⁻¹) 0 := by
  rw [genHermite_one, genHermite_zero, neg_add_cancel, inv_zero, C_0, zero_mul, dunklOp_zero,
    mul_one]
  intro h; have h0 := congrArg (eval (0 : ℚ)) h; norm_num at h0
end Polynomial
