/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generalized Vandermonde Determinants and Linear Independence

Over ordered rings and domains, this module develops Descartes-based support bounds on
polynomial sign variations, generalized Vandermonde matrices with arbitrary nonnegative integer
exponents, nonsingularity criteria via Descartes' rule of signs, and linear independence
corollaries over both the ambient ordered domain and `ℤ`:

1. **Descartes sign-variation support bounds** (`Polynomial.signVariations_le_card_support_sub_one`,
   `Polynomial.signVariations_sum_lt`, `Polynomial.sum_C_mul_X_pow_ne_zero`):
   for any nonzero polynomial `P` over a linearly ordered semiring `R`, the number of sign
   variations satisfies `P.signVariations + 1 ≤ P.support.card`. Consequently, any nonzero
   `n`-term polynomial sum `∑ j : Fin n, C (w j) * X ^ e j` satisfies `signVariations + 1 ≤ n`.
2. **Generalized Vandermonde matrices and nonsingularity** (`Matrix.genVandermonde`,
   `Matrix.det_genVandermonde_ne_zero`, `Matrix.det_genVandermonde_ne_zero_of_abs_inj`):
   for nodes `c : Fin n → R` and exponents `e : Fin n → ℕ`, `(genVandermonde c e) i j = c i ^ e j`.
   Over a linearly ordered commutative ring `R` satisfying `IsStrictOrderedRing R`:
   - if `c` is injective, `∀ i, 0 < c i`, and `e` is injective (in particular, strictly monotone),
     then `(genVandermonde c e).det ≠ 0`;
   - if `∀ i, c i ≠ 0`, `fun i ↦ |c i|` is injective, `e` is injective, and every `e j` is odd,
     then `(genVandermonde c e).det ≠ 0` via sign-factoring `c i = s i * |c i|`.
3. **Linear independence over `R` and `ℤ`** (`Matrix.linearIndependent_cols_genVandermonde`,
   `Matrix.linearIndependent_rows_genVandermonde`, `Matrix.linearIndependent_primePow_of_pos`,
   `Matrix.linearIndependent_primePow_of_abs_inj`,
   `Matrix.linearIndependent_cols_int_of_det_ne_zero`,
   `Matrix.linearIndependent_rows_int_of_det_ne_zero`, and their `genVandermonde` / `primePow`
   specializations):
   nonsingularity yields both row and column `R`-linear independence and, via characteristic zero,
   `ℤ`-linear independence, including the prime-power / exponential-exponent case `e j = p ^ j` for
   `2 ≤ p` (and odd `p` in the signed `abs_inj` regime).
4. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` and `Fin 3` integer evaluations
   confirming nonvanishing determinants for positive and signed odd-exponent configurations,
   alongside counterexamples showing sharpness of positivity, `|c ·|` injectivity, oddness of
   exponents (`p = 2` on `Fin 3`), exponent injectivity, node injectivity, and nonvanishing of
   nodes.

## Main declarations

* `Polynomial.signVariations_le_card_support_sub_one`, `Polynomial.signVariations_sum_lt`,
  `Polynomial.sum_C_mul_X_pow_ne_zero`
* `Matrix.genVandermonde`, `Matrix.genVandermonde_def`, `Matrix.genVandermonde_apply`,
  `Matrix.genVandermonde_transpose`, `Matrix.genVandermonde_submatrix`,
  `Matrix.genVandermonde_map`, `Matrix.genVandermonde_eq_vandermonde`,
  `Matrix.det_genVandermonde_transpose`
* `Matrix.det_genVandermonde_ne_zero`, `Matrix.det_genVandermonde_ne_zero_of_abs_inj`
* `Matrix.linearIndependent_cols_genVandermonde`, `Matrix.linearIndependent_rows_genVandermonde`,
  `Matrix.linearIndependent_cols_genVandermonde_of_abs_inj`,
  `Matrix.linearIndependent_rows_genVandermonde_of_abs_inj`,
  `Matrix.linearIndependent_primePow_of_pos`, `Matrix.linearIndependent_rows_primePow_of_pos`,
  `Matrix.linearIndependent_primePow_of_abs_inj`,
  `Matrix.linearIndependent_rows_primePow_of_abs_inj`
* `Matrix.linearIndependent_cols_int_of_det_ne_zero`,
  `Matrix.linearIndependent_rows_int_of_det_ne_zero`,
  `Matrix.linearIndependent_cols_int_genVandermonde`,
  `Matrix.linearIndependent_rows_int_genVandermonde`,
  `Matrix.linearIndependent_cols_int_genVandermonde_of_abs_inj`,
  `Matrix.linearIndependent_rows_int_genVandermonde_of_abs_inj`,
  `Matrix.linearIndependent_int_primePow_of_pos`,
  `Matrix.linearIndependent_int_primePow_of_abs_inj`
* `Matrix.det_genVandermonde_fin_two`, `Matrix.det_genVandermonde_witness_fin_two`,
  `Matrix.det_genVandermonde_primePow_three_witness_fin_two`,
  `Matrix.det_genVandermonde_primePow_three_abs_witness_fin_two`,
  `Matrix.det_genVandermonde_opp_nodes_counterexample_fin_two`,
  `Matrix.det_genVandermonde_primePow_two_abs_counterexample_fin_three`,
  `Matrix.det_genVandermonde_dup_exp_counterexample_fin_two`,
  `Matrix.det_genVandermonde_dup_node_counterexample_fin_two`,
  `Matrix.det_genVandermonde_zero_node_counterexample_fin_two`

## References

* Mingwang Zhao, *Analytical Factors for Describing the Control Ability of Linear Discrete-time
  Systems*, arXiv:2004.07982 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial

section SignVariationsSupport

variable {R : Type*}

/-- Any nonzero polynomial `P` over a linearly ordered semiring has at most `P.support.card - 1`
sign variations, written `P.signVariations + 1 ≤ P.support.card`. -/
theorem signVariations_le_card_support_sub_one [Semiring R] [LinearOrder R] {P : R[X]}
    (hP : P ≠ 0) : P.signVariations + 1 ≤ P.support.card := by
  classical
  let l₁ : List SignType := (P.coeffList.map SignType.sign).filter (· ≠ 0)
  have hlead_mem : P.leadingCoeff ∈ P.coeffList := by
    obtain ⟨ls, hls⟩ := P.coeffList_eq_cons_leadingCoeff hP
    simp [hls]
  have hlead_sign : SignType.sign P.leadingCoeff ≠ 0 := by
    simp [hP]
  have hl₁_ne : l₁ ≠ [] := by
    refine List.ne_nil_of_mem (a := SignType.sign P.leadingCoeff) ?_
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨P.leadingCoeff, hlead_mem, rfl⟩,
      by simp [hlead_sign]⟩
  have hdest_ne : l₁.destutter (· ≠ ·) ≠ [] := by
    simpa [List.destutter_eq_nil] using hl₁_ne
  have hdest_pos : 1 ≤ (l₁.destutter (· ≠ ·)).length :=
    List.length_pos_of_ne_nil hdest_ne
  have hsub : (l₁.destutter (· ≠ ·)).length ≤ l₁.length :=
    (List.destutter_sublist (· ≠ ·) l₁).length_le
  have hfilter_len :
      l₁.length =
        ((List.range (P.natDegree + 1)).filter
          (fun k ↦ decide (SignType.sign (P.coeff k) ≠ 0))).length := by
    have hc : P.coeffList = (List.range (P.natDegree + 1)).reverse.map P.coeff :=
      P.coeffList_of_ne_zero hP
    dsimp [l₁]
    rw [hc, List.map_map, List.filter_map, List.length_map]
    change ((List.range (P.natDegree + 1)).reverse.filter
      (fun k ↦ decide (SignType.sign (P.coeff k) ≠ 0))).length = _
    rw [List.filter_reverse, List.length_reverse]
  let l₀ : List ℕ :=
    (List.range (P.natDegree + 1)).filter (fun k ↦ decide (SignType.sign (P.coeff k) ≠ 0))
  have hl₀_nodup : l₀.Nodup := (List.nodup_range).filter _
  have hl₀_finset : l₀.toFinset = P.support := by
    ext k
    simp only [l₀, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      ne_eq, sign_eq_zero_iff, mem_support_iff]
    constructor
    · exact fun ⟨_, hk⟩ ↦ hk
    · intro hk
      exact ⟨Nat.lt_succ_of_le (le_natDegree_of_mem_supp k (mem_support_iff.mpr hk)), hk⟩
  have hcard : l₁.length = P.support.card := by
    rw [hfilter_len]
    change l₀.length = P.support.card
    rw [← List.toFinset_card_of_nodup hl₀_nodup, hl₀_finset]
  change (l₁.destutter (· ≠ ·)).length - 1 + 1 ≤ P.support.card
  omega

/-- A nonzero `n`-term polynomial linear combination `∑ j : Fin n, C (w j) * X ^ e j` has strictly
fewer than `n` sign variations, i.e., `signVariations + 1 ≤ n`. -/
theorem signVariations_sum_lt [Semiring R] [LinearOrder R] {n : ℕ} (w : Fin n → R)
    (e : Fin n → ℕ) (hP : (∑ j : Fin n, C (w j) * X ^ e j) ≠ 0) :
    (∑ j : Fin n, C (w j) * X ^ e j).signVariations + 1 ≤ n := by
  have hsupp_le := signVariations_le_card_support_sub_one hP
  have hsub : (∑ j : Fin n, C (w j) * X ^ e j).support ⊆ Finset.univ.image e := by
    intro k hk
    rw [mem_support_iff, finsetSum_coeff] at hk
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [coeff_C_mul_X_pow] at hj
    split_ifs at hj with heq
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩
    · exact absurd rfl hj
  have hcard : (∑ j : Fin n, C (w j) * X ^ e j).support.card ≤ n := by
    calc
      (∑ j : Fin n, C (w j) * X ^ e j).support.card
          ≤ (Finset.univ.image e).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  omega

/-- If `e : Fin n → ℕ` is injective and `w : Fin n → R` is nonzero, then
`∑ j : Fin n, C (w j) * X ^ e j ≠ 0`. -/
theorem sum_C_mul_X_pow_ne_zero [Semiring R] {n : ℕ} {w : Fin n → R} {e : Fin n → ℕ}
    (he : Function.Injective e) (hw : w ≠ 0) :
    (∑ j : Fin n, C (w j) * X ^ e j) ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  intro hzero
  have hcoeff := congr_arg (fun p : R[X] ↦ p.coeff (e j₀)) hzero
  rw [coeff_zero, finsetSum_coeff] at hcoeff
  have hsum : (∑ j : Fin n, (C (w j) * X ^ e j).coeff (e j₀)) = w j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [C_mul_X_pow_eq_monomial]
    · intro j _ hjne
      rw [coeff_C_mul_X_pow, ite_eq_right (he.ne hjne.symm)]
    · simp
  rw [hsum] at hcoeff
  exact hj₀ hcoeff

end SignVariationsSupport

end Polynomial

namespace Matrix

/-! ### 1. Generalized Vandermonde matrices and structural lemmas -/

section Defs

variable {R : Type*}

/-- The `n × n` generalized Vandermonde matrix associated with evaluation nodes `c : Fin n → R`
and exponent tuple `e : Fin n → ℕ`, whose `(i, j)`-entry is `c i ^ e j`. -/
def genVandermonde [Monoid R] {n : ℕ} (c : Fin n → R) (e : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ c i ^ e j

/-- Definitional unfolding of `Matrix.genVandermonde`. -/
theorem genVandermonde_def [Monoid R] {n : ℕ} (c : Fin n → R) (e : Fin n → ℕ) :
    genVandermonde c e = Matrix.of fun i j ↦ c i ^ e j := rfl

@[simp, grind =]
theorem genVandermonde_apply [Monoid R] {n : ℕ} (c : Fin n → R) (e : Fin n → ℕ) (i j : Fin n) :
    genVandermonde c e i j = c i ^ e j := rfl

/-- Transpose of a generalized Vandermonde matrix. -/
theorem genVandermonde_transpose [Monoid R] {n : ℕ} (c : Fin n → R) (e : Fin n → ℕ) :
    (genVandermonde c e)ᵀ = Matrix.of fun i j ↦ c j ^ e i := rfl

/-- Reindexing rows and columns of a generalized Vandermonde matrix. -/
theorem genVandermonde_submatrix [Monoid R] {m n : ℕ} (c : Fin n → R) (e : Fin n → ℕ)
    (f g : Fin m → Fin n) :
    (genVandermonde c e).submatrix f g = genVandermonde (c ∘ f) (e ∘ g) := rfl

/-- Ring-homomorphism naturality for `Matrix.genVandermonde`. -/
theorem genVandermonde_map {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {n : ℕ}
    (c : Fin n → R) (e : Fin n → ℕ) :
    φ.mapMatrix (genVandermonde c e) = genVandermonde (φ ∘ c) e := by
  ext i j
  simp

/-- The classical Vandermonde matrix is the special case `e j = j`. -/
theorem genVandermonde_eq_vandermonde [CommRing R] {n : ℕ} (c : Fin n → R) :
    genVandermonde c (fun j : Fin n ↦ j.val) = vandermonde c := by
  ext i j
  simp

/-- Determinant invariance under transposing the generalized Vandermonde matrix. -/
theorem det_genVandermonde_transpose [CommRing R] {n : ℕ} (c : Fin n → R) (e : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n ↦ c j ^ e i).det = (genVandermonde c e).det := by
  rw [← genVandermonde_transpose, det_transpose]

end Defs

/-! ### 2. Nonsingularity of generalized Vandermonde matrices -/

section Nonsingular

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Generalized Vandermonde nonsingularity (positive nodes)**: over a linearly ordered
commutative ring satisfying `IsStrictOrderedRing`, if `c : Fin n → R` is injective with `0 < c i`
for all `i` and `e : Fin n → ℕ` is injective (in particular, strictly monotone), then
`(genVandermonde c e).det ≠ 0`. -/
theorem det_genVandermonde_ne_zero {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) (he : Function.Injective e) :
    (genVandermonde c e).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let P : Polynomial R := ∑ j : Fin n, Polynomial.C (w j) * Polynomial.X ^ e j
  have hP_ne : P ≠ 0 := Polynomial.sum_C_mul_X_pow_ne_zero he hw_ne
  have hsign_lt : P.signVariations + 1 ≤ n := Polynomial.signVariations_sum_lt w e hP_ne
  have hroot : ∀ i : Fin n, c i ∈ P.roots := by
    intro i
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have heval : P.eval (c i) = ((genVandermonde c e) *ᵥ w) i := by
      dsimp [P, mulVec, dotProduct]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_comm (w j)]
    rw [heval, hmul, Pi.zero_apply]
  let s : Finset R := Finset.univ.image c
  have hs_le : s.val ≤ P.roots.filter (0 < ·) := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup hx]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hroot i, hc_pos i⟩)
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  have hn_le_roots : n ≤ P.roots.countP (0 < ·) := by
    have hcard_s : s.card = n := by
      rw [Finset.card_image_of_injective Finset.univ hc_inj, Finset.card_fin]
    have hcard_le : s.card ≤ (P.roots.filter (0 < ·)).card := Multiset.card_le_card hs_le
    rwa [hcard_s, ← Multiset.countP_eq_card_filter] at hcard_le
  have hdescartes := P.roots_countP_pos_le_signVariations
  omega

/-- **Generalized Vandermonde nonsingularity (signed nodes, odd exponents)**: over a linearly
ordered commutative ring satisfying `IsStrictOrderedRing`, if `c : Fin n → R` has nonzero entries
with `fun i ↦ |c i|` injective, `e : Fin n → ℕ` is injective (in particular, strictly monotone),
and `Odd (e j)` for every `j`, then `(genVandermonde c e).det ≠ 0`. -/
theorem det_genVandermonde_ne_zero_of_abs_inj {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|))
    (he : Function.Injective e) (he_odd : ∀ j, Odd (e j)) :
    (genVandermonde c e).det ≠ 0 := by
  let s : Fin n → R := fun i ↦ if 0 ≤ c i then 1 else -1
  have hs_pow : ∀ i j : Fin n, s i ^ e j = s i := by
    intro i j
    dsimp [s]
    split_ifs
    · exact one_pow _
    · exact (he_odd j).neg_one_pow
  have hfac : ∀ i : Fin n, c i = s i * |c i| := by
    intro i
    dsimp [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  have hmat : genVandermonde c e = diagonal s * genVandermonde (fun i ↦ |c i|) e := by
    ext i j
    simp only [genVandermonde_apply, diagonal_mul]
    conv_lhs => rw [hfac i, mul_pow, hs_pow i j]
  rw [hmat, det_mul, det_diagonal]
  refine mul_ne_zero ?_ (det_genVandermonde_ne_zero hc_abs (fun i ↦ abs_pos.mpr (hc_ne i)) he)
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  dsimp [s]
  split_ifs <;> simp

end Nonsingular

/-! ### 3. Linear independence corollaries over `R` and `ℤ` -/

section LinearIndependence

section Ambient

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma pow_base_injective {p n : ℕ} (hp : 2 ≤ p) :
    Function.Injective (fun j : Fin n ↦ p ^ j.val) :=
  fun _ _ h ↦ Fin.ext (Nat.pow_right_injective hp h)

/-- Column linear independence of a generalized Vandermonde matrix with positive distinct nodes
and injective exponents. -/
theorem linearIndependent_cols_genVandermonde {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) (he : Function.Injective e) :
    LinearIndependent R (genVandermonde c e).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero (det_genVandermonde_ne_zero hc_inj hc_pos he)

/-- Row linear independence of a generalized Vandermonde matrix with positive distinct nodes and
injective exponents. -/
theorem linearIndependent_rows_genVandermonde {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) (he : Function.Injective e) :
    LinearIndependent R (fun i ↦ genVandermonde c e i) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (det_genVandermonde_ne_zero hc_inj hc_pos he)

/-- Column linear independence of a generalized Vandermonde matrix with nonzero nodes of distinct
absolute values and injective odd exponents. -/
theorem linearIndependent_cols_genVandermonde_of_abs_inj {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|))
    (he : Function.Injective e) (he_odd : ∀ j, Odd (e j)) :
    LinearIndependent R (genVandermonde c e).col :=
  Matrix.linearIndependent_cols_of_det_ne_zero
    (det_genVandermonde_ne_zero_of_abs_inj hc_ne hc_abs he he_odd)

/-- Row linear independence of a generalized Vandermonde matrix with nonzero nodes of distinct
absolute values and injective odd exponents. -/
theorem linearIndependent_rows_genVandermonde_of_abs_inj {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|))
    (he : Function.Injective e) (he_odd : ∀ j, Odd (e j)) :
    LinearIndependent R (fun i ↦ genVandermonde c e i) :=
  Matrix.linearIndependent_rows_of_det_ne_zero
    (det_genVandermonde_ne_zero_of_abs_inj hc_ne hc_abs he he_odd)

/-- Column linear independence of prime-power evaluations `(fun j i ↦ c i ^ p ^ j)` for any base
`2 ≤ p` and positive distinct nodes `c`. -/
theorem linearIndependent_primePow_of_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {c : Fin n → R}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) :
    LinearIndependent R (fun j i : Fin n ↦ c i ^ p ^ j.val) :=
  linearIndependent_cols_genVandermonde hc_inj hc_pos (pow_base_injective hp)

/-- Row linear independence of prime-power evaluations `(fun i j ↦ c i ^ p ^ j)` for any base
`2 ≤ p` and positive distinct nodes `c`. -/
theorem linearIndependent_rows_primePow_of_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {c : Fin n → R}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) :
    LinearIndependent R (fun i j : Fin n ↦ c i ^ p ^ j.val) :=
  linearIndependent_rows_genVandermonde hc_inj hc_pos (pow_base_injective hp)

/-- Column linear independence of odd prime-power evaluations `(fun j i ↦ c i ^ p ^ j)` for any
odd base `2 ≤ p` (e.g., an odd prime `p ≠ 2`) and nonzero nodes `c` with `|c ·|` injective. -/
theorem linearIndependent_primePow_of_abs_inj {p : ℕ} (hp : 2 ≤ p) (hp_odd : Odd p) {n : ℕ}
    {c : Fin n → R} (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|)) :
    LinearIndependent R (fun j i : Fin n ↦ c i ^ p ^ j.val) :=
  linearIndependent_cols_genVandermonde_of_abs_inj hc_ne hc_abs (pow_base_injective hp)
    (fun _ ↦ hp_odd.pow)

/-- Row linear independence of odd prime-power evaluations `(fun i j ↦ c i ^ p ^ j)` for any
odd base `2 ≤ p` (e.g., an odd prime `p ≠ 2`) and nonzero nodes `c` with `|c ·|` injective. -/
theorem linearIndependent_rows_primePow_of_abs_inj {p : ℕ} (hp : 2 ≤ p) (hp_odd : Odd p) {n : ℕ}
    {c : Fin n → R} (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|)) :
    LinearIndependent R (fun i j : Fin n ↦ c i ^ p ^ j.val) :=
  linearIndependent_rows_genVandermonde_of_abs_inj hc_ne hc_abs (pow_base_injective hp)
    (fun _ ↦ hp_odd.pow)

end Ambient

section IntLinearIndependence

private lemma intCast_smul_one_injective {R : Type*} [Ring R] [CharZero R] :
    Function.Injective (fun z : ℤ ↦ z • (1 : R)) := by
  intro a b h
  exact Int.cast_injective (by simpa only [zsmul_one] using h)

/-- Over any characteristic-zero integral domain `R`, a square matrix with nonzero determinant has
`ℤ`-linearly independent columns. -/
theorem linearIndependent_cols_int_of_det_ne_zero {R m : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Fintype m] [DecidableEq m] {A : Matrix m m R} (hA : A.det ≠ 0) :
    LinearIndependent ℤ A.col :=
  (Matrix.linearIndependent_cols_of_det_ne_zero hA).restrict_scalars intCast_smul_one_injective

/-- Over any characteristic-zero integral domain `R`, a square matrix with nonzero determinant has
`ℤ`-linearly independent rows. -/
theorem linearIndependent_rows_int_of_det_ne_zero {R m : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Fintype m] [DecidableEq m] {A : Matrix m m R} (hA : A.det ≠ 0) :
    LinearIndependent ℤ (fun i ↦ A i) :=
  (Matrix.linearIndependent_rows_of_det_ne_zero hA).restrict_scalars intCast_smul_one_injective

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `ℤ`-linear independence of the columns of `genVandermonde c e` for positive distinct nodes `c`
and injective exponents `e`. -/
theorem linearIndependent_cols_int_genVandermonde {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) (he : Function.Injective e) :
    LinearIndependent ℤ (genVandermonde c e).col :=
  linearIndependent_cols_int_of_det_ne_zero (det_genVandermonde_ne_zero hc_inj hc_pos he)

/-- `ℤ`-linear independence of the rows of `genVandermonde c e` for positive distinct nodes `c`
and injective exponents `e`. -/
theorem linearIndependent_rows_int_genVandermonde {n : ℕ} {c : Fin n → R} {e : Fin n → ℕ}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) (he : Function.Injective e) :
    LinearIndependent ℤ (fun i ↦ genVandermonde c e i) :=
  linearIndependent_rows_int_of_det_ne_zero (det_genVandermonde_ne_zero hc_inj hc_pos he)

/-- `ℤ`-linear independence of the columns of `genVandermonde c e` for nonzero nodes with distinct
absolute values and injective odd exponents `e`. -/
theorem linearIndependent_cols_int_genVandermonde_of_abs_inj {n : ℕ} {c : Fin n → R}
    {e : Fin n → ℕ} (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|))
    (he : Function.Injective e) (he_odd : ∀ j, Odd (e j)) :
    LinearIndependent ℤ (genVandermonde c e).col :=
  linearIndependent_cols_int_of_det_ne_zero
    (det_genVandermonde_ne_zero_of_abs_inj hc_ne hc_abs he he_odd)

/-- `ℤ`-linear independence of the rows of `genVandermonde c e` for nonzero nodes with distinct
absolute values and injective odd exponents `e`. -/
theorem linearIndependent_rows_int_genVandermonde_of_abs_inj {n : ℕ} {c : Fin n → R}
    {e : Fin n → ℕ} (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|))
    (he : Function.Injective e) (he_odd : ∀ j, Odd (e j)) :
    LinearIndependent ℤ (fun i ↦ genVandermonde c e i) :=
  linearIndependent_rows_int_of_det_ne_zero
    (det_genVandermonde_ne_zero_of_abs_inj hc_ne hc_abs he he_odd)

/-- `ℤ`-linear independence of prime-power evaluations `(fun j i ↦ c i ^ p ^ j)` for any base
`2 ≤ p` and positive distinct nodes `c`. -/
theorem linearIndependent_int_primePow_of_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} {c : Fin n → R}
    (hc_inj : Function.Injective c) (hc_pos : ∀ i, 0 < c i) :
    LinearIndependent ℤ (fun j i : Fin n ↦ c i ^ p ^ j.val) :=
  (linearIndependent_primePow_of_pos hp hc_inj hc_pos).restrict_scalars intCast_smul_one_injective

/-- `ℤ`-linear independence of odd prime-power evaluations `(fun j i ↦ c i ^ p ^ j)` for any odd
base `2 ≤ p` and nonzero nodes `c` with `|c ·|` injective. -/
theorem linearIndependent_int_primePow_of_abs_inj {p : ℕ} (hp : 2 ≤ p) (hp_odd : Odd p) {n : ℕ}
    {c : Fin n → R} (hc_ne : ∀ i, c i ≠ 0) (hc_abs : Function.Injective (fun i ↦ |c i|)) :
    LinearIndependent ℤ (fun j i : Fin n ↦ c i ^ p ^ j.val) :=
  (linearIndependent_primePow_of_abs_inj hp hp_odd hc_ne hc_abs).restrict_scalars
    intCast_smul_one_injective

end IntLinearIndependence

end LinearIndependence

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Closed form for the determinant of a `2 × 2` generalized Vandermonde matrix. -/
theorem det_genVandermonde_fin_two {R : Type*} [CommRing R] (c : Fin 2 → R) (e : Fin 2 → ℕ) :
    (genVandermonde c e).det = c 0 ^ e 0 * c 1 ^ e 1 - c 0 ^ e 1 * c 1 ^ e 0 := by
  simp [Matrix.det_fin_two]

/-- Positive `Fin 2` witness over `ℤ`: `c = ![1, 2]` and `e = ![1, 3]` give determinant `6 ≠ 0`. -/
theorem det_genVandermonde_witness_fin_two :
    (genVandermonde (![1, 2] : Fin 2 → ℤ) ![1, 3]).det = 6 ∧
      (genVandermonde (![1, 2] : Fin 2 → ℤ) ![1, 3]).det ≠ 0 := by
  rw [det_genVandermonde_fin_two]
  norm_num

/-- Positive `p = 3` prime-power witness over `ℤ` for `c = ![1, 2]`: determinant is `6 ≠ 0` and
the columns are `ℤ`-linearly independent. -/
theorem det_genVandermonde_primePow_three_witness_fin_two :
    (genVandermonde (![1, 2] : Fin 2 → ℤ) (fun j ↦ 3 ^ j.val)).det = 6 ∧
      LinearIndependent ℤ (fun j i : Fin 2 ↦ (![1, 2] : Fin 2 → ℤ) i ^ 3 ^ j.val) := by
  constructor
  · rw [det_genVandermonde_fin_two]
    norm_num
  · refine linearIndependent_int_primePow_of_pos (by decide : 2 ≤ 3) ?_ ?_ <;> decide

/-- Positive `p = 3` signed prime-power witness over `ℤ` for `c = ![1, -2]`: determinant is
`-6 ≠ 0` and the columns are `ℤ`-linearly independent. -/
theorem det_genVandermonde_primePow_three_abs_witness_fin_two :
    (genVandermonde (![1, -2] : Fin 2 → ℤ) (fun j ↦ 3 ^ j.val)).det = -6 ∧
      LinearIndependent ℤ (fun j i : Fin 2 ↦ (![1, -2] : Fin 2 → ℤ) i ^ 3 ^ j.val) := by
  constructor
  · rw [det_genVandermonde_fin_two]
    norm_num
  · refine linearIndependent_int_primePow_of_abs_inj
      (by decide : 2 ≤ 3) (by decide : Odd 3) ?_ ?_ <;> decide

/-- Sharpness counterexample for positivity and `|c ·|`-injectivity: `c = ![1, -1]` is injective
with nonzero entries and `e = ![1, 3]` has odd strictly increasing exponents, yet the determinant
vanishes and the columns are not `ℤ`-linearly independent. -/
theorem det_genVandermonde_opp_nodes_counterexample_fin_two :
    Function.Injective (![1, -1] : Fin 2 → ℤ) ∧
      (∀ i : Fin 2, (![1, -1] : Fin 2 → ℤ) i ≠ 0) ∧
      StrictMono (![1, 3] : Fin 2 → ℕ) ∧
      (∀ j : Fin 2, Odd ((![1, 3] : Fin 2 → ℕ) j)) ∧
      (genVandermonde (![1, -1] : Fin 2 → ℤ) ![1, 3]).det = 0 ∧
      ¬ LinearIndependent ℤ (genVandermonde (![1, -1] : Fin 2 → ℤ) ![1, 3]).col := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [det_genVandermonde_fin_two]
    norm_num
  · intro hli
    have heq :
        (genVandermonde (![1, -1] : Fin 2 → ℤ) ![1, 3]).col 0 =
          (genVandermonde (![1, -1] : Fin 2 → ℤ) ![1, 3]).col 1 := by
      ext i
      fin_cases i <;> decide
    exact (by decide : (0 : Fin 2) ≠ 1) (hli.injective heq)

/-- Sharpness counterexample for oddness of exponents (`p = 2` on `Fin 3`): `c = ![1, 2, -3]` has
nonzero entries with `|c ·|` injective (`1, 2, 3`) and `e j = 2 ^ j` is strictly increasing, yet
the determinant vanishes and the columns are not `ℤ`-linearly independent. -/
theorem det_genVandermonde_primePow_two_abs_counterexample_fin_three :
    (∀ i : Fin 3, (![1, 2, -3] : Fin 3 → ℤ) i ≠ 0) ∧
      Function.Injective (fun i : Fin 3 ↦ |(![1, 2, -3] : Fin 3 → ℤ) i|) ∧
      StrictMono (fun j : Fin 3 ↦ 2 ^ j.val) ∧
      (genVandermonde (![1, 2, -3] : Fin 3 → ℤ) (fun j ↦ 2 ^ j.val)).det = 0 ∧
      ¬ LinearIndependent ℤ (fun j i : Fin 3 ↦ (![1, 2, -3] : Fin 3 → ℤ) i ^ 2 ^ j.val) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · simp [Matrix.det_fin_three]
  · intro hli
    have hrel :
        (6 : ℤ) • (fun i : Fin 3 ↦ (![1, 2, -3] : Fin 3 → ℤ) i ^ 2 ^ (0 : Fin 3).val) +
          (-7 : ℤ) • (fun i : Fin 3 ↦ (![1, 2, -3] : Fin 3 → ℤ) i ^ 2 ^ (1 : Fin 3).val) +
          (1 : ℤ) • (fun i : Fin 3 ↦ (![1, 2, -3] : Fin 3 → ℤ) i ^ 2 ^ (2 : Fin 3).val) = 0 := by
      ext i
      fin_cases i <;> decide
    have hsum :
        (Finsupp.single (0 : Fin 3) (6 : ℤ) + Finsupp.single 1 (-7) + Finsupp.single 2 1) = 0 := by
      apply hli
      rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hrel, map_zero]
    have h0 := congr_arg (fun f : Fin 3 →₀ ℤ ↦ f 0) hsum
    norm_num at h0

/-- Sharpness counterexample for exponent injectivity: `c = ![1, 2]` has positive distinct nodes
and `e = ![1, 1]` has odd exponents, yet the determinant vanishes. -/
theorem det_genVandermonde_dup_exp_counterexample_fin_two :
    Function.Injective (![1, 2] : Fin 2 → ℤ) ∧
      (∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℤ) i) ∧
      (∀ j : Fin 2, Odd ((![1, 1] : Fin 2 → ℕ) j)) ∧
      (genVandermonde (![1, 2] : Fin 2 → ℤ) ![1, 1]).det = 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [det_genVandermonde_fin_two]
  norm_num

/-- Sharpness counterexample for node injectivity: `c = ![2, 2]` has positive nodes and
`e = ![1, 3]` is strictly increasing and odd, yet the determinant vanishes. -/
theorem det_genVandermonde_dup_node_counterexample_fin_two :
    (∀ i : Fin 2, 0 < (![2, 2] : Fin 2 → ℤ) i) ∧
      StrictMono (![1, 3] : Fin 2 → ℕ) ∧
      (∀ j : Fin 2, Odd ((![1, 3] : Fin 2 → ℕ) j)) ∧
      (genVandermonde (![2, 2] : Fin 2 → ℤ) ![1, 3]).det = 0 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [det_genVandermonde_fin_two]
  norm_num

/-- Sharpness counterexample for node positivity / nonvanishing: `c = ![0, 1]` has `0 ≤ c i`,
`c` injective, `|c ·|` injective, and `e = ![1, 3]` strictly increasing and odd, yet the
determinant vanishes. -/
theorem det_genVandermonde_zero_node_counterexample_fin_two :
    Function.Injective (![0, 1] : Fin 2 → ℤ) ∧
      Function.Injective (fun i : Fin 2 ↦ |(![0, 1] : Fin 2 → ℤ) i|) ∧
      (∀ i : Fin 2, 0 ≤ (![0, 1] : Fin 2 → ℤ) i) ∧
      StrictMono (![1, 3] : Fin 2 → ℕ) ∧
      (∀ j : Fin 2, Odd ((![1, 3] : Fin 2 → ℕ) j)) ∧
      (genVandermonde (![0, 1] : Fin 2 → ℤ) ![1, 3]).det = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [det_genVandermonde_fin_two]
  norm_num

end Witnesses

end Matrix
