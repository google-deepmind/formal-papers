module

public import PaperLib.Combinatorics.Derangements.AnagramMajorization
public import Mathlib.Algebra.MvPolynomial.Basic

import TauCeti.Data.Nat.Choose.Vandermonde

/-!
# Bangachev Two-Variable Polynomials and Balancing Monotonicity of Deranged Anagram Weights

This module proves Bangachev's balancing theorem for deranged multiset anagrams (`Theorem 4.3`)
and the consequent Schur-antitonicity of the zero-diagonal contingency-matrix inverse-factorial
weight `Equiv.Perm.derangedMatrixWeight` (and its integer extension `derangedMatrixWeightInt`):

1. **Bangachev's two-variable weight (`twoVarWeight`)**: We define
   `twoVarWeight M N a b := (((1 + X 0) * (1 + X 1)) ^ M * (1 + X 0 * X 1) ^ N).coeff d`
   with `d = single 0 a + single 1 b` in `MvPolynomial (Fin 2) ℕ`, establish two dual binomial
   expansions (`twoVarWeight_eq_sum_choose` and `twoVarWeight_eq_sum_diag`), and deduce the step
   inequalities `b * twoVarWeight M N a b ≤ (a + 1) * twoVarWeight M N (a + 1) (b - 1)` and
   `twoVarWeight M N a b ≤ twoVarWeight M N (a + 1) (b - 1)` whenever `a < b`.
2. **Core-matrix fiber decomposition and majorization antitonicity**: Fixing two distinct indices
   `i₀ ≠ j₀` and partitioning `Equiv.Perm.zeroDiagContingencyMatrices z` over restricted
   off-`{i₀, j₀}` submatrices `Equiv.Perm.coreMatrices z i₀ j₀`, each nonempty fiber sums to
   `const(D)⁻¹ * twoVarWeight M N (z i₀) (z j₀)`. Combining this with the integer Muirhead chain
   from `PaperLib.Combinatorics.Derangements.AnagramMajorization` yields
   `derangedMatrixWeight_antitone_majorizedBy`, `card_derangedAnagrams_antitone_majorizedBy`, and
   the signed extension `derangedMatrixWeightInt_antitone_majorizedBy`, alongside concrete `Fin 3`
   witnesses.

## Main declarations

- `Equiv.Perm.twoVarWeight`, `Equiv.Perm.twoVarWeight_def`, `Equiv.Perm.twoVarWeight_comm`,
  `Equiv.Perm.twoVarWeight_eq_sum_choose`, `Equiv.Perm.twoVarWeight_eq_sum_diag`,
  `Equiv.Perm.mul_twoVarWeight_le_succ_mul_twoVarWeight_balancing`,
  `Equiv.Perm.twoVarWeight_le_twoVarWeight_balancing`: Bangachev two-variable coefficient identity
  and balancing inequalities.
- `Equiv.Perm.coreMatrices`, `Equiv.Perm.mem_coreMatrices_iff`,
  `Equiv.Perm.derangedMatrixWeight_coreFiber_eq`,
  `Equiv.Perm.derangedMatrixWeight_balancingStep_le`,
  `Equiv.Perm.card_derangedAnagrams_balancingStep_le`,
  `Equiv.Perm.derangedMatrixWeight_antitone_majorizedBy`,
  `Equiv.Perm.card_derangedAnagrams_antitone_majorizedBy`,
  `Equiv.Perm.derangedMatrixWeightInt_antitone_majorizedBy`: core-matrix fiber decomposition,
  unit-balancing monotonicity, and majorization antitonicity for `B(z)` and deranged anagrams.
- `Equiv.Perm.derangedMatrixWeight_two_one_one`,
  `Equiv.Perm.derangedMatrixWeight_two_two_zero`,
  `Equiv.Perm.zeroDiagContingencyMatrices_three_one_zero_empty`,
  `Equiv.Perm.derangedMatrixWeightInt_neg_witness`: concrete `Fin 3` non-vacuity and sharpness
  witnesses.

## References

* Felipe Gonçalves, *A component-wise inequality for permutation matches*, arXiv:2609.31979
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Nat

namespace Equiv.Perm

/-! ### Section 4: Bangachev's Two-Variable Weight Polynomial and Balancing Inequality -/

section BangachevBalancing

/-- Bangachev's two-variable weight: the `X₀ᵃ X₁ᵇ` coefficient of
`((1 + X₀)(1 + X₁))^M (1 + X₀ X₁)^N` in `ℕ[X₀, X₁]`. -/
noncomputable def twoVarWeight (M N a b : ℕ) : ℕ :=
  (((1 + MvPolynomial.X 0) * (1 + MvPolynomial.X 1)) ^ M *
    (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ N : MvPolynomial (Fin 2) ℕ).coeff
    (Finsupp.single 0 a + Finsupp.single 1 b)

/-- Definitional unfolding of `Equiv.Perm.twoVarWeight`. -/
theorem twoVarWeight_def (M N a b : ℕ) :
    twoVarWeight M N a b =
      (((1 + MvPolynomial.X 0) * (1 + MvPolynomial.X 1)) ^ M *
        (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ N : MvPolynomial (Fin 2) ℕ).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) := rfl

private lemma finsupp_single01_eq_iff (x y a b : ℕ) :
    Finsupp.single (0 : Fin 2) x + Finsupp.single 1 y =
      Finsupp.single 0 a + Finsupp.single 1 b ↔ x = a ∧ y = b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := DFunLike.congr_fun h 0
      simpa using h0
    · have h1 := DFunLike.congr_fun h 1
      simpa using h1
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma mvPoly_X0_X1_monomial (u v : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) ^ u *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ) ^ v =
      MvPolynomial.monomial (Finsupp.single 0 u + Finsupp.single 1 v) (1 : ℕ) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- First binomial expansion of `twoVarWeight M N a b`:
`∑ p ≤ min N (min a b), N.choose p * M.choose (a - p) * M.choose (b - p)`. -/
theorem twoVarWeight_eq_sum_choose (M N a b : ℕ) :
    twoVarWeight M N a b =
      ∑ p ∈ Finset.range (min N (min a b) + 1),
        N.choose p * M.choose (a - p) * M.choose (b - p) := by
  rw [twoVarWeight_def, mul_pow]
  have h0 : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) ^ M =
      ∑ u ∈ Finset.range (M + 1),
        MvPolynomial.C (M.choose u) * MvPolynomial.X 0 ^ u := by
    rw [add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  have h1 : (1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℕ) ^ M =
      ∑ v ∈ Finset.range (M + 1),
        MvPolynomial.C (M.choose v) * MvPolynomial.X 1 ^ v := by
    rw [add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  have h01 : (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℕ) ^ N =
      ∑ p ∈ Finset.range (N + 1),
        MvPolynomial.C (N.choose p) *
          (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ p) := by
    rw [add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, mul_comm, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
  rw [h0, h1, h01, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ u v p : ℕ,
      (MvPolynomial.C (M.choose u) * MvPolynomial.X (0 : Fin 2) ^ u *
        (MvPolynomial.C (M.choose v) * MvPolynomial.X 1 ^ v) *
        (MvPolynomial.C (N.choose p) *
          (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ p))).coeff
        (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) =
        if a = u + p ∧ b = v + p then
          N.choose p * M.choose u * M.choose v else 0 := by
    intro u v p
    have hpow :
        (MvPolynomial.C (M.choose u) * MvPolynomial.X (0 : Fin 2) ^ u *
          (MvPolynomial.C (M.choose v) * MvPolynomial.X 1 ^ v) *
          (MvPolynomial.C (N.choose p) *
            (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ p)) :
            MvPolynomial (Fin 2) ℕ) =
          MvPolynomial.monomial
            (Finsupp.single 0 (u + p) + Finsupp.single 1 (v + p))
            (N.choose p * M.choose u * M.choose v) := by
      calc (MvPolynomial.C (M.choose u) * MvPolynomial.X (0 : Fin 2) ^ u *
              (MvPolynomial.C (M.choose v) * MvPolynomial.X (1 : Fin 2) ^ v) *
              (MvPolynomial.C (N.choose p) *
                (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ p)) :
              MvPolynomial (Fin 2) ℕ)
          = MvPolynomial.C (N.choose p * M.choose u * M.choose v) *
              (MvPolynomial.X (0 : Fin 2) ^ (u + p) * MvPolynomial.X (1 : Fin 2) ^ (v + p)) := by
            simp only [map_mul, pow_add]; ring
        _ = MvPolynomial.monomial
              (Finsupp.single 0 (u + p) + Finsupp.single 1 (v + p))
              (N.choose p * M.choose u * M.choose v) := by
            rw [mvPoly_X0_X1_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [hpow, MvPolynomial.coeff_monomial]
    simp only [finsupp_single01_eq_iff]
  simp_rw [hterm]
  have hinner : ∀ p : ℕ,
      (∑ u ∈ Finset.range (M + 1), ∑ v ∈ Finset.range (M + 1),
        if a = u + p ∧ b = v + p then
          N.choose p * M.choose u * M.choose v else 0) =
        if p ≤ min a b then
          N.choose p * M.choose (a - p) * M.choose (b - p) else 0 := by
    intro p
    by_cases hp : p ≤ min a b
    · have hpa : p ≤ a := hp.trans (min_le_left _ _)
      have hpb : p ≤ b := hp.trans (min_le_right _ _)
      rw [ite_eq_left hp]
      have hvsum : ∀ u : ℕ,
          (∑ v ∈ Finset.range (M + 1),
            if a = u + p ∧ b = v + p then
              N.choose p * M.choose u * M.choose v else 0) =
            if u = a - p then
              N.choose p * M.choose (a - p) * M.choose (b - p) else 0 := by
        intro u
        by_cases hu : u = a - p
        · subst hu
          have hua : a - p + p = a := Nat.sub_add_cancel hpa
          by_cases hbm : b - p ∈ Finset.range (M + 1)
          · rw [ite_eq_left rfl, Finset.sum_eq_single (b - p)]
            · simp [hua, Nat.sub_add_cancel hpb]
            · intro v _ hne
              rw [ite_eq_right]
              rintro ⟨_, hvb⟩; exact hne (by omega)
            · intro hnot; exact absurd hbm hnot
          · rw [Finset.mem_range, not_lt] at hbm
            rw [ite_eq_left rfl, Nat.choose_eq_zero_of_lt hbm, mul_zero]
            exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right fun ⟨_, hvb⟩ ↦ by
              rw [Finset.mem_range] at hv; omega
        · rw [ite_eq_right hu]
          exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun ⟨hua, _⟩ ↦
            hu (by omega)
      simp_rw [hvsum]
      by_cases ham : a - p ∈ Finset.range (M + 1)
      · rw [Finset.sum_eq_single (a - p)]
        · simp
        · intro u _ hne; simp [hne]
        · intro hnot; exact absurd ham hnot
      · rw [Finset.mem_range, not_lt] at ham
        rw [Nat.choose_eq_zero_of_lt ham, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun u hu ↦ ite_eq_right fun hu' ↦ by
          rw [Finset.mem_range] at hu; omega
    · rw [ite_eq_right hp]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
        ite_eq_right fun ⟨hua, hvb⟩ ↦ hp (le_min (by omega) (by omega))
  simp_rw [hinner]
  calc ∑ x ∈ Finset.range (N + 1),
        (if x ≤ min a b then
          N.choose x * M.choose (a - x) * M.choose (b - x) else 0)
      = ∑ x ∈ (Finset.range (N + 1)).filter (· ≤ min a b),
          N.choose x * M.choose (a - x) * M.choose (b - x) := by
        rw [Finset.sum_filter]
    _ = ∑ p ∈ Finset.range (min N (min a b) + 1),
          N.choose p * M.choose (a - p) * M.choose (b - p) := by
        congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- Coordinate symmetry of `Equiv.Perm.twoVarWeight`. -/
theorem twoVarWeight_comm (M N a b : ℕ) :
    twoVarWeight M N a b = twoVarWeight M N b a := by
  rw [twoVarWeight_eq_sum_choose, twoVarWeight_eq_sum_choose, min_comm a b]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Second binomial expansion of `twoVarWeight M N a b` obtained via
`(1 + X₀)(1 + X₁) = (X₀ + X₁) + (1 + X₀ X₁)`. -/
theorem twoVarWeight_eq_sum_diag (M N a b : ℕ) :
    twoVarWeight M N a b =
      ∑ t ∈ Finset.range (min a b + 1),
        M.choose (a + b - 2 * t) * (N + M - (a + b - 2 * t)).choose t *
          (a + b - 2 * t).choose (a - t) := by
  rw [twoVarWeight_def]
  have hsplit : (1 + MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ) *
      (1 + MvPolynomial.X 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 1) +
        (1 + MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
  rw [hsplit, add_pow]
  have hexp :
      (∑ k ∈ Finset.range (M + 1),
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1) ^ k *
            (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ (M - k) *
            (M.choose k : MvPolynomial (Fin 2) ℕ)) *
        (1 + MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) ^ N =
      ∑ k ∈ Finset.range (M + 1),
        ∑ j ∈ Finset.range (k + 1),
        ∑ t ∈ Finset.range (N + M - k + 1),
          MvPolynomial.monomial
            (Finsupp.single 0 (j + t) + Finsupp.single 1 ((k - j) + t))
            (M.choose k * (N + M - k).choose t * k.choose j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp_pow :
        (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℕ) ^ (M - k) *
          (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ N =
          (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ (N + M - k) := by
      rw [← pow_add, show M - k + N = N + M - k by omega]
    have hU : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℕ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          MvPolynomial.C (k.choose j) *
            (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (k - j)) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm _ (k.choose j : MvPolynomial (Fin 2) ℕ),
        ← MvPolynomial.C_eq_natCast, Nat.cast_id]
    have hV : (1 + MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℕ) ^ (N + M - k) =
        ∑ t ∈ Finset.range (N + M - k + 1),
          MvPolynomial.C ((N + M - k).choose t) *
            (MvPolynomial.X 0 ^ t * MvPolynomial.X 1 ^ t) := by
      rw [add_comm 1, add_pow]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, mul_comm, ← MvPolynomial.C_eq_natCast, Nat.cast_id]
    calc (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 :
            MvPolynomial (Fin 2) ℕ) ^ k *
          (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ (M - k) *
          (M.choose k : MvPolynomial (Fin 2) ℕ) *
          (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ N
        = MvPolynomial.C (M.choose k) *
            ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ k *
              ((1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ (M - k) *
                (1 + MvPolynomial.X 0 * MvPolynomial.X 1) ^ N)) := by
          rw [← MvPolynomial.C_eq_natCast, Nat.cast_id]; ring
      _ = MvPolynomial.C (M.choose k) *
            ((∑ j ∈ Finset.range (k + 1),
                MvPolynomial.C (k.choose j) *
                  (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (k - j))) *
              ∑ t ∈ Finset.range (N + M - k + 1),
                MvPolynomial.C ((N + M - k).choose t) *
                  (MvPolynomial.X 0 ^ t * MvPolynomial.X 1 ^ t)) := by
          rw [hexp_pow, hU, hV]
      _ = ∑ j ∈ Finset.range (k + 1),
            ∑ t ∈ Finset.range (N + M - k + 1),
              MvPolynomial.monomial
                (Finsupp.single 0 (j + t) + Finsupp.single 1 ((k - j) + t))
                (M.choose k * (N + M - k).choose t * k.choose j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          calc MvPolynomial.C (M.choose k) *
                (MvPolynomial.C (k.choose j) *
                    (MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ (k - j)) *
                  (MvPolynomial.C ((N + M - k).choose t) *
                    (MvPolynomial.X 0 ^ t * MvPolynomial.X 1 ^ t)))
              = MvPolynomial.C (M.choose k * (N + M - k).choose t * k.choose j) *
                  (MvPolynomial.X 0 ^ (j + t) * MvPolynomial.X 1 ^ ((k - j) + t)) := by
                simp only [map_mul, pow_add]; ring
            _ = MvPolynomial.monomial
                  (Finsupp.single 0 (j + t) + Finsupp.single 1 ((k - j) + t))
                  (M.choose k * (N + M - k).choose t * k.choose j) := by
                rw [mvPoly_X0_X1_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hexp]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, finsupp_single01_eq_iff]
  have hinner : ∀ k ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (N + M - k + 1),
        if a = j + t ∧ b = (k - j) + t then
          M.choose k * (N + M - k).choose t * k.choose j else 0) =
        ∑ t ∈ Finset.range (min a b + 1),
          if t ≤ N + M - k ∧ k = a + b - 2 * t then
            M.choose k * (N + M - k).choose t * k.choose (a - t) else 0 := by
    intro k _
    rw [Finset.sum_comm]
    have hsub : ∀ t ∈ Finset.range (N + M - k + 1),
        (∑ j ∈ Finset.range (k + 1),
          if a = j + t ∧ b = (k - j) + t then
            M.choose k * (N + M - k).choose t * k.choose j else 0) =
          if t ≤ min a b ∧ k = a + b - 2 * t then
            M.choose k * (N + M - k).choose t * k.choose (a - t) else 0 := by
      intro t _
      by_cases hcond : t ≤ min a b ∧ k = a + b - 2 * t
      · obtain ⟨htmin, hk⟩ := hcond
        have hta : t ≤ a := htmin.trans (min_le_left _ _)
        have htb : t ≤ b := htmin.trans (min_le_right _ _)
        have hjk : a - t ∈ Finset.range (k + 1) := by
          rw [Finset.mem_range]; omega
        rw [ite_eq_left ⟨htmin, hk⟩, Finset.sum_eq_single (a - t)]
        · rw [ite_eq_left ⟨by omega, by omega⟩]
        · intro j hj hne
          rw [ite_eq_right]
          rintro ⟨hja, _⟩; exact hne (by omega)
        · intro hnot; exact absurd hjk hnot
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun ⟨hja, hjb⟩ ↦ ?_
        rw [Finset.mem_range] at hj
        exact hcond ⟨le_min (by omega) (by omega), by omega⟩
    rw [Finset.sum_congr rfl hsub]
    calc ∑ x ∈ Finset.range (N + M - k + 1),
          (if x ≤ min a b ∧ k = a + b - 2 * x then
            M.choose k * (N + M - k).choose x * k.choose (a - x) else 0)
        = ∑ x ∈ (Finset.range (N + M - k + 1)).filter (· ≤ min a b),
            if k = a + b - 2 * x then
              M.choose k * (N + M - k).choose x * k.choose (a - x) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ by
            by_cases h1 : t ≤ min a b <;> by_cases h2 : k = a + b - 2 * t <;> simp [h1, h2]
      _ = ∑ t ∈ (Finset.range (min a b + 1)).filter (· ≤ N + M - k),
            if k = a + b - 2 * t then
              M.choose k * (N + M - k).choose t * k.choose (a - t) else 0 := by
          congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ t ∈ Finset.range (min a b + 1),
            if t ≤ N + M - k ∧ k = a + b - 2 * t then
              M.choose k * (N + M - k).choose t * k.choose (a - t) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ by
            by_cases h1 : t ≤ N + M - k <;> by_cases h2 : k = a + b - 2 * t <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htmin : t ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  by_cases hM : a + b - 2 * t ≤ M
  · rw [Finset.sum_eq_single (a + b - 2 * t)]
    · by_cases hNM : t ≤ N + M - (a + b - 2 * t)
      · rw [ite_eq_left ⟨hNM, rfl⟩]
      · rw [ite_eq_right (fun h ↦ hNM h.1),
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hNM), mul_zero, zero_mul]
    · intro k _ hne
      exact ite_eq_right fun h ↦ hne h.2
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hM)) hnot
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hM), zero_mul, zero_mul]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right fun h ↦ by
      rw [Finset.mem_range] at hk; omega

private lemma mul_choose_le_succ_mul_choose_balancing {a b t : ℕ}
    (hab : a < b) (hta : t ≤ a) :
    b * (a + b - 2 * t).choose (a - t) ≤ (a + 1) * (a + b - 2 * t).choose (a + 1 - t) := by
  have htb : t < b := lt_of_le_of_lt hta hab
  set s := a + b - 2 * t
  set u := a - t
  have hu1 : a + 1 - t = u + 1 := by omega
  have hsu : s - u = b - t := by omega
  have hident : (u + 1) * s.choose (u + 1) = (b - t) * s.choose u := by
    rw [mul_comm (u + 1), Nat.choose_succ_right_eq, hsu, mul_comm]
  have hineq : b * (u + 1) ≤ (a + 1) * (b - t) := by
    have hu_eq : u = a - t := rfl
    have habZ : (a : ℤ) + 1 ≤ b := by omega
    rw [hu_eq]
    zify [hta, htb.le]
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos u)
  calc (u + 1) * (b * s.choose u)
      = b * (u + 1) * s.choose u := by ring
    _ ≤ (a + 1) * (b - t) * s.choose u := Nat.mul_le_mul_right _ hineq
    _ = (a + 1) * ((b - t) * s.choose u) := by ring
    _ = (a + 1) * ((u + 1) * s.choose (u + 1)) := by rw [← hident]
    _ = (u + 1) * ((a + 1) * s.choose (a + 1 - t)) := by rw [hu1]; ring

/-- Key balancing inequality for Bangachev's two-variable weight: whenever `a < b`,
`b * twoVarWeight M N a b ≤ (a + 1) * twoVarWeight M N (a + 1) (b - 1)`. -/
theorem mul_twoVarWeight_le_succ_mul_twoVarWeight_balancing {M N a b : ℕ} (hab : a < b) :
    b * twoVarWeight M N a b ≤ (a + 1) * twoVarWeight M N (a + 1) (b - 1) := by
  rw [twoVarWeight_eq_sum_diag, twoVarWeight_eq_sum_diag, Finset.mul_sum, Finset.mul_sum]
  have hsub : Finset.range (min a b + 1) ⊆ Finset.range (min (a + 1) (b - 1) + 1) := by
    intro t ht
    rw [Finset.mem_range] at ht ⊢
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have hta : t ≤ a := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans (min_le_left _ _)
  have hsum_ab : (a + 1) + (b - 1) - 2 * t = a + b - 2 * t := by omega
  rw [hsum_ab]
  have hterm := mul_choose_le_succ_mul_choose_balancing hab hta
  calc b * (M.choose (a + b - 2 * t) * (N + M - (a + b - 2 * t)).choose t *
          (a + b - 2 * t).choose (a - t))
      = M.choose (a + b - 2 * t) * (N + M - (a + b - 2 * t)).choose t *
          (b * (a + b - 2 * t).choose (a - t)) := by ring
    _ ≤ M.choose (a + b - 2 * t) * (N + M - (a + b - 2 * t)).choose t *
          ((a + 1) * (a + b - 2 * t).choose (a + 1 - t)) :=
        Nat.mul_le_mul_left _ hterm
    _ = (a + 1) * (M.choose (a + b - 2 * t) * (N + M - (a + b - 2 * t)).choose t *
          (a + b - 2 * t).choose (a + 1 - t)) := by ring

/-- Weak balancing monotonicity of Bangachev's two-variable weight: whenever `a < b`,
`twoVarWeight M N a b ≤ twoVarWeight M N (a + 1) (b - 1)`. -/
theorem twoVarWeight_le_twoVarWeight_balancing {M N a b : ℕ} (hab : a < b) :
    twoVarWeight M N a b ≤ twoVarWeight M N (a + 1) (b - 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (lt_of_le_of_lt (Nat.zero_le a) hab)
  exact (mul_twoVarWeight_le_succ_mul_twoVarWeight_balancing hab).trans
    (Nat.mul_le_mul_right _ hab)

end BangachevBalancing

/-! ### Section 5: Core-Matrix Fiber Decomposition and Majorization Antitonicity -/

section WeightMajorization

/-- Zero-diagonal off-`{i₀, j₀}` submatrices `D` of `Matrix ι ι ℕ` with row and column sums bounded
by `z` on `K := (univ.erase i₀).erase j₀`. -/
def coreMatrices {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) (i₀ j₀ : ι) :
    Finset (Matrix ι ι ℕ) :=
  let K := (Finset.univ.erase i₀).erase j₀
  (((Fintype.piFinset fun i : ι ↦ Fintype.piFinset fun _ : ι ↦
      Finset.range (if i ∈ K then z i + 1 else 1)).filter fun D : ι → ι → ℕ ↦
      (∀ i j : ι, i ∉ K ∨ j ∉ K → D i j = 0) ∧
      (∀ k ∈ K, D k k = 0) ∧
      (∀ k ∈ K, ∑ l ∈ K, D k l ≤ z k) ∧
      (∀ l ∈ K, ∑ k ∈ K, D k l ≤ z l)).map
    ⟨Matrix.of, fun _ _ h ↦ funext fun i ↦ funext fun j ↦ congr_fun₂ h i j⟩)

/-- Membership characterization of `Equiv.Perm.coreMatrices`. -/
@[simp, grind =] theorem mem_coreMatrices_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℕ} {i₀ j₀ : ι} {D : Matrix ι ι ℕ} :
    D ∈ coreMatrices z i₀ j₀ ↔
      let K := (Finset.univ.erase i₀).erase j₀
      (∀ i j : ι, i ∉ K ∨ j ∉ K → D i j = 0) ∧
      (∀ k ∈ K, D k k = 0) ∧
      (∀ k ∈ K, ∑ l ∈ K, D k l ≤ z k) ∧
      (∀ l ∈ K, ∑ k ∈ K, D k l ≤ z l) := by
  classical
  dsimp only [coreMatrices]
  simp only [Finset.mem_map, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨M, ⟨_, hsupp, hdiag, hrow, hcol⟩, rfl⟩
    exact ⟨hsupp, hdiag, hrow, hcol⟩
  · rintro ⟨hsupp, hdiag, hrow, hcol⟩
    refine ⟨fun i j ↦ D i j, ⟨fun i j ↦ ?_, hsupp, hdiag, hrow, hcol⟩, by ext i j; rfl⟩
    dsimp only
    by_cases hi : i ∈ (Finset.univ.erase i₀).erase j₀
    · rw [ite_eq_left hi]
      by_cases hj : j ∈ (Finset.univ.erase i₀).erase j₀
      · have hle : D i j ≤ ∑ l ∈ (Finset.univ.erase i₀).erase j₀, D i l :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
        exact Nat.lt_succ_of_le (hle.trans (hrow i hi))
      · rw [hsupp i j (Or.inr hj)]; exact Nat.succ_pos _
    · rw [ite_eq_right hi, hsupp i j (Or.inl hi)]; exact Nat.one_pos

private lemma coreMatrices_eq_of_eq_on_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z z' : ι → ℕ} {i₀ j₀ : ι}
    (h : ∀ k ∈ (Finset.univ.erase i₀).erase j₀, z' k = z k) :
    coreMatrices z' i₀ j₀ = coreMatrices z i₀ j₀ := by
  ext D
  simp only [mem_coreMatrices_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr (forall₂_congr fun k hk ↦ by rw [h k hk])
    (forall₂_congr fun l hl ↦ by rw [h l hl])

private lemma sum_univ_split_pair_erase {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid α] {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (f : ι → α) :
    ∑ i : ι, f i = f i₀ + f j₀ + ∑ k ∈ (Finset.univ.erase i₀).erase j₀, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩), add_assoc]

private lemma prod_univ_split_pair_erase {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid α] {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (f : ι → α) :
    ∏ i : ι, f i = f i₀ * f j₀ * ∏ k ∈ (Finset.univ.erase i₀).erase j₀, f k := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩), mul_assoc]

private lemma sum_col_slack_eq_sum_row_slack {ι : Type*}
    (K : Finset ι) (z : ι → ℕ) (D : Matrix ι ι ℕ)
    (hrow : ∀ k ∈ K, ∑ l ∈ K, D k l ≤ z k) (hcol : ∀ l ∈ K, ∑ k ∈ K, D k l ≤ z l) :
    ∑ k ∈ K, (z k - ∑ l ∈ K, D l k) = ∑ k ∈ K, (z k - ∑ l ∈ K, D k l) := by
  have h1 : ∑ k ∈ K, (z k - ∑ l ∈ K, D k l) + ∑ k ∈ K, ∑ l ∈ K, D k l = ∑ k ∈ K, z k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ Nat.sub_add_cancel (hrow k hk)
  have h2 : ∑ k ∈ K, (z k - ∑ l ∈ K, D l k) + ∑ k ∈ K, ∑ l ∈ K, D l k = ∑ k ∈ K, z k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ Nat.sub_add_cancel (hcol k hk)
  have hswap : ∑ k ∈ K, ∑ l ∈ K, D l k = ∑ k ∈ K, ∑ l ∈ K, D k l := Finset.sum_comm
  omega

private lemma prod_matrix_factorial_coreFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (C : Matrix ι ι ℕ)
    (hdiag : ∀ i : ι, C i i = 0) :
    let K := (Finset.univ.erase i₀).erase j₀
    (∏ i : ι, ∏ j : ι, (C i j)!) =
      (C i₀ j₀)! * (C j₀ i₀)! *
        (∏ k ∈ K, (C i₀ k)! * (C j₀ k)!) *
        (∏ k ∈ K, (C k j₀)! * (C k i₀)!) *
        (∏ k ∈ K, ∏ l ∈ K, (C k l)!) := by
  intro K
  rw [prod_univ_split_pair_erase hij]
  have hi₀ : (∏ j : ι, (C i₀ j)!) = (C i₀ j₀)! * ∏ k ∈ K, (C i₀ k)! := by
    rw [prod_univ_split_pair_erase hij, hdiag i₀, Nat.factorial_zero, one_mul]
  have hj₀ : (∏ j : ι, (C j₀ j)!) = (C j₀ i₀)! * ∏ k ∈ K, (C j₀ k)! := by
    rw [prod_univ_split_pair_erase hij, hdiag j₀, Nat.factorial_zero, mul_one]
  have hK : (∏ k ∈ K, ∏ j : ι, (C k j)!) =
      (∏ k ∈ K, (C k j₀)! * (C k i₀)!) * ∏ k ∈ K, ∏ l ∈ K, (C k l)! := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [prod_univ_split_pair_erase hij]
    ring
  have hIJ : (∏ k ∈ K, (C i₀ k)!) * (∏ k ∈ K, (C j₀ k)!) =
      ∏ k ∈ K, (C i₀ k)! * (C j₀ k)! :=
    (Finset.prod_mul_distrib).symm
  calc (∏ j : ι, (C i₀ j)!) * (∏ j : ι, (C j₀ j)!) * ∏ k ∈ K, ∏ j : ι, (C k j)!
      = ((C i₀ j₀)! * ∏ k ∈ K, (C i₀ k)!) * ((C j₀ i₀)! * ∏ k ∈ K, (C j₀ k)!) *
          ((∏ k ∈ K, (C k j₀)! * (C k i₀)!) * ∏ k ∈ K, ∏ l ∈ K, (C k l)!) := by
        rw [hi₀, hj₀, hK]
    _ = (C i₀ j₀)! * (C j₀ i₀)! * ((∏ k ∈ K, (C i₀ k)!) * (∏ k ∈ K, (C j₀ k)!)) *
          (∏ k ∈ K, (C k j₀)! * (C k i₀)!) * (∏ k ∈ K, ∏ l ∈ K, (C k l)!) := by ring
    _ = (C i₀ j₀)! * (C j₀ i₀)! * (∏ k ∈ K, (C i₀ k)! * (C j₀ k)!) *
          (∏ k ∈ K, (C k j₀)! * (C k i₀)!) * (∏ k ∈ K, ∏ l ∈ K, (C k l)!) := by
        rw [hIJ]

private lemma coreFiber_mem_zeroDiagContingency_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℕ} {i₀ j₀ : ι} (hij : i₀ ≠ j₀) {D : Matrix ι ι ℕ}
    (hD : D ∈ coreMatrices z i₀ j₀)
    (hM : ∑ k ∈ (Finset.univ.erase i₀).erase j₀,
      (z k - ∑ l ∈ (Finset.univ.erase i₀).erase j₀, D k l) ≤ z i₀ + z j₀)
    {p : ℕ} {u w : ι → ℕ}
    (hp : p ∈ Finset.range (min (z i₀ + z j₀ -
      ∑ k ∈ (Finset.univ.erase i₀).erase j₀,
        (z k - ∑ l ∈ (Finset.univ.erase i₀).erase j₀, D k l)) (min (z i₀) (z j₀)) + 1))
    (hu : u ∈ ((Finset.univ.erase i₀).erase j₀).piAntidiag (z i₀ - p))
    (hu_le : ∀ k ∈ (Finset.univ.erase i₀).erase j₀,
      u k ≤ z k - ∑ l ∈ (Finset.univ.erase i₀).erase j₀, D l k)
    (hw : w ∈ ((Finset.univ.erase i₀).erase j₀).piAntidiag (z j₀ - p))
    (hw_le : ∀ k ∈ (Finset.univ.erase i₀).erase j₀,
      w k ≤ z k - ∑ l ∈ (Finset.univ.erase i₀).erase j₀, D k l) :
    let K := (Finset.univ.erase i₀).erase j₀
    let α : ι → ℕ := fun k ↦ z k - ∑ l ∈ K, D k l
    let β : ι → ℕ := fun k ↦ z k - ∑ l ∈ K, D l k
    let N := z i₀ + z j₀ - ∑ k ∈ K, α k
    let C : Matrix ι ι ℕ := Matrix.of fun i j ↦
      if i = j then 0
      else if i = i₀ ∧ j = j₀ then p
      else if i = j₀ ∧ j = i₀ then N - p
      else if i = i₀ then u j
      else if i = j₀ then β j - u j
      else if j = j₀ then w i
      else if j = i₀ then α i - w i
      else D i j
    C ∈ zeroDiagContingencyMatrices z ∧ ∀ i ∈ K, ∀ j ∈ K, C i j = D i j := by
  intro K α β N C
  obtain ⟨_, hDdiag, hDrow, hDcol⟩ := mem_coreMatrices_iff.mp hD
  have hsumβ : ∑ k ∈ K, β k = ∑ k ∈ K, α k := sum_col_slack_eq_sum_row_slack K z D hDrow hDcol
  have hp_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hpN : p ≤ N := hp_le.trans (min_le_left _ _)
  have hpa : p ≤ z i₀ := hp_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpb : p ≤ z j₀ := hp_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have husum : ∑ k ∈ K, u k = z i₀ - p := (Finset.mem_piAntidiag.mp hu).1
  have hwsum : ∑ k ∈ K, w k = z j₀ - p := (Finset.mem_piAntidiag.mp hw).1
  have hi₀K : i₀ ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hj₀K : j₀ ∉ K := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hCdiag : ∀ i : ι, C i i = 0 := fun i ↦ by simp [C]
  have hCi₀j₀ : C i₀ j₀ = p := by simp [C, hij]
  have hCj₀i₀ : C j₀ i₀ = N - p := by simp [C, hij.symm]
  have hCi₀k : ∀ k ∈ K, C i₀ k = u k := fun k hk ↦ by
    have h1 : i₀ ≠ k := fun h ↦ hi₀K (h ▸ hk)
    have h2 : j₀ ≠ k := fun h ↦ hj₀K (h ▸ hk)
    simp [C, hij, h1, h2.symm]
  have hCj₀k : ∀ k ∈ K, C j₀ k = β k - u k := fun k hk ↦ by
    have h1 : i₀ ≠ k := fun h ↦ hi₀K (h ▸ hk)
    have h2 : j₀ ≠ k := fun h ↦ hj₀K (h ▸ hk)
    simp [C, hij.symm, h1.symm, h2]
  have hCkj₀ : ∀ k ∈ K, C k j₀ = w k := fun k hk ↦ by
    have h1 : k ≠ i₀ := fun h ↦ hi₀K (h ▸ hk)
    have h2 : k ≠ j₀ := fun h ↦ hj₀K (h ▸ hk)
    simp [C, h1, h2]
  have hCki₀ : ∀ k ∈ K, C k i₀ = α k - w k := fun k hk ↦ by
    have h1 : k ≠ i₀ := fun h ↦ hi₀K (h ▸ hk)
    have h2 : k ≠ j₀ := fun h ↦ hj₀K (h ▸ hk)
    simp [C, hij, h1, h2]
  have hCkl : ∀ k ∈ K, ∀ l ∈ K, C k l = D k l := fun k hk l hl ↦ by
    have hki : k ≠ i₀ := fun h ↦ hi₀K (h ▸ hk)
    have hkj : k ≠ j₀ := fun h ↦ hj₀K (h ▸ hk)
    have hli : l ≠ i₀ := fun h ↦ hi₀K (h ▸ hl)
    have hlj : l ≠ j₀ := fun h ↦ hj₀K (h ▸ hl)
    by_cases hkl : k = l
    · subst hkl; rw [hCdiag k, hDdiag k hk]
    · simp [C, hkl, hki, hkj, hli, hlj]
  refine ⟨mem_zeroDiagContingencyMatrices_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, hCdiag⟩, hCkl⟩
  · rw [sum_univ_split_pair_erase hij]
    by_cases hi : i = i₀
    · rw [hi, hCdiag i₀, hCi₀j₀, Finset.sum_congr rfl hCi₀k, husum]; omega
    · by_cases hj : i = j₀
      · rw [hj, hCdiag j₀, hCj₀i₀, Finset.sum_congr rfl hCj₀k]
        have hsub : ∑ k ∈ K, (β k - u k) + ∑ k ∈ K, u k = ∑ k ∈ K, β k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k hk ↦ Nat.sub_add_cancel (hu_le k hk)
        rw [hsumβ] at hsub
        have hM' : ∑ k ∈ K, α k ≤ z i₀ + z j₀ := hM
        have hN_add : N + ∑ k ∈ K, α k = z i₀ + z j₀ := Nat.sub_add_cancel hM'
        omega
      · have hiK : i ∈ K := Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
        rw [hCki₀ i hiK, hCkj₀ i hiK, Finset.sum_congr rfl (fun l hl ↦ hCkl i hiK l hl)]
        have hwa' : w i ≤ α i := hw_le i hiK
        have hrowi_add : ∑ l ∈ K, D i l + α i = z i := Nat.add_sub_of_le (hDrow i hiK)
        change (α i - w i) + w i + ∑ l ∈ K, D i l = z i
        omega
  · rw [sum_univ_split_pair_erase hij]
    by_cases hj : j = i₀
    · rw [hj, hCdiag i₀, hCj₀i₀, Finset.sum_congr rfl hCki₀]
      have hsub : ∑ k ∈ K, (α k - w k) + ∑ k ∈ K, w k = ∑ k ∈ K, α k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ Nat.sub_add_cancel (hw_le k hk)
      have hM' : ∑ k ∈ K, α k ≤ z i₀ + z j₀ := hM
      have hN_add : N + ∑ k ∈ K, α k = z i₀ + z j₀ := Nat.sub_add_cancel hM'
      omega
    · by_cases hj2 : j = j₀
      · rw [hj2, hCdiag j₀, hCi₀j₀, Finset.sum_congr rfl hCkj₀, hwsum]; omega
      · have hjK : j ∈ K :=
          Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        rw [hCi₀k j hjK, hCj₀k j hjK, Finset.sum_congr rfl (fun k hk ↦ hCkl k hk j hjK)]
        have hub' : u j ≤ β j := hu_le j hjK
        have hcolj_add : ∑ k ∈ K, D k j + β j = z j := Nat.add_sub_of_le (hDcol j hjK)
        omega

/-- Core-fiber evaluation of `Equiv.Perm.derangedMatrixWeight`: fixing distinct indices `i₀ ≠ j₀`
and a core submatrix `D ∈ coreMatrices z i₀ j₀`, let `α k = z k - ∑ l ∈ K, D k l`,
`β k = z k - ∑ l ∈ K, D l k`, and `M = ∑ k ∈ K, α k`. If `z i₀ + z j₀ < M`, the `D`-fiber is
empty; if `M ≤ z i₀ + z j₀`, the `D`-fiber sum of inverse matrix factorials equals
`(coreFac D * (z i₀ + z j₀ - M)! * (∏ k ∈ K, (α k)!) * (∏ k ∈ K, (β k)!))⁻¹ *
twoVarWeight M (z i₀ + z j₀ - M) (z i₀) (z j₀)`. -/
theorem derangedMatrixWeight_coreFiber_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) {i₀ j₀ : ι} (hij : i₀ ≠ j₀) {D : Matrix ι ι ℕ} (hD : D ∈ coreMatrices z i₀ j₀) :
    let K := (Finset.univ.erase i₀).erase j₀
    let α : ι → ℕ := fun k ↦ z k - ∑ l ∈ K, D k l
    let β : ι → ℕ := fun k ↦ z k - ∑ l ∈ K, D l k
    let M := ∑ k ∈ K, α k
    ∑ C ∈ (zeroDiagContingencyMatrices z).filter
        (fun C : Matrix ι ι ℕ ↦ ∀ p ∈ K ×ˢ K, C p.1 p.2 = D p.1 p.2),
        (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹ =
      if _hM : M ≤ z i₀ + z j₀ then
        (((∏ k ∈ K, ∏ l ∈ K, (D k l)!) * (z i₀ + z j₀ - M)! *
          (∏ k ∈ K, (α k)!) * (∏ k ∈ K, (β k)!) : ℕ) : ℚ)⁻¹ *
          (twoVarWeight M (z i₀ + z j₀ - M) (z i₀) (z j₀) : ℚ)
      else 0 := by
  classical
  intro K α β M
  obtain ⟨hDsupp, hDdiag, hDrow, hDcol⟩ := mem_coreMatrices_iff.mp hD
  have hsumβ : ∑ k ∈ K, β k = M := sum_col_slack_eq_sum_row_slack K z D hDrow hDcol
  have hi₀K : i₀ ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hj₀K : j₀ ∉ K := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  by_cases hM : M ≤ z i₀ + z j₀
  · rw [dite_eq_left hM]
    set N := z i₀ + z j₀ - M
    set constD : ℕ :=
      (∏ k ∈ K, ∏ l ∈ K, (D k l)!) * (N)! * (∏ k ∈ K, (α k)!) * (∏ k ∈ K, (β k)!)
    set T : Finset (Σ _ : ℕ, (ι → ℕ) × (ι → ℕ)) :=
      (Finset.range (min N (min (z i₀) (z j₀)) + 1)).sigma fun p ↦
        ((K.piAntidiag (z i₀ - p)).filter fun u ↦ ∀ k ∈ K, u k ≤ β k) ×ˢ
        ((K.piAntidiag (z j₀ - p)).filter fun w ↦ ∀ k ∈ K, w k ≤ α k)
    have hbij :
        ∑ C ∈ (zeroDiagContingencyMatrices z).filter
            (fun C : Matrix ι ι ℕ ↦ ∀ p ∈ K ×ˢ K, C p.1 p.2 = D p.1 p.2),
          (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹ =
        ∑ q ∈ T, (constD : ℚ)⁻¹ *
          ((N.choose q.1 * (∏ k ∈ K, (β k).choose (q.2.1 k)) *
            (∏ k ∈ K, (α k).choose (q.2.2 k)) : ℕ) : ℚ) := by
      refine Finset.sum_nbij'
        (fun C ↦ ⟨C i₀ j₀,
          (fun k ↦ if k ∈ K then C i₀ k else 0, fun k ↦ if k ∈ K then C k j₀ else 0)⟩)
        (fun q ↦ Matrix.of fun i j ↦
          if i = j then 0
          else if i = i₀ ∧ j = j₀ then q.1
          else if i = j₀ ∧ j = i₀ then N - q.1
          else if i = i₀ then q.2.1 j
          else if i = j₀ then β j - q.2.1 j
          else if j = j₀ then q.2.2 i
          else if j = i₀ then α i - q.2.2 i
          else D i j) ?_ ?_ ?_ ?_ ?_
      · intro C hC
        obtain ⟨hCz, hCD⟩ := Finset.mem_filter.mp hC
        obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hCz
        have hri₀ := hrow i₀
        rw [sum_univ_split_pair_erase hij, hdiag i₀, zero_add] at hri₀
        have hrj₀ := hrow j₀
        rw [sum_univ_split_pair_erase hij, hdiag j₀, add_zero] at hrj₀
        have hcj₀ := hcol j₀
        rw [sum_univ_split_pair_erase hij, hdiag j₀, add_zero] at hcj₀
        set si₀ := ∑ k ∈ K, C i₀ k
        set sj₀ := ∑ k ∈ K, C j₀ k
        set tj₀ := ∑ k ∈ K, C k j₀
        have hri₀' : C i₀ j₀ + si₀ = z i₀ := hri₀
        have hrj₀' : C j₀ i₀ + sj₀ = z j₀ := hrj₀
        have hcj₀' : C i₀ j₀ + tj₀ = z j₀ := hcj₀
        have hck : ∀ k ∈ K, C i₀ k + C j₀ k = β k := fun k hk ↦ by
          have hkcol := hcol k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (l, k) (Finset.mem_product.mpr ⟨hl, hk⟩)] at hkcol
          dsimp only at hkcol
          set sk := ∑ l ∈ K, D l k
          have hkcol' : C i₀ k + C j₀ k + sk = z k := hkcol
          have hDcolk : sk + β k = z k := Nat.add_sub_of_le (hDcol k hk)
          omega
        have hrk : ∀ k ∈ K, C k i₀ + C k j₀ = α k := fun k hk ↦ by
          have hkrow := hrow k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)] at hkrow
          dsimp only at hkrow
          set sk := ∑ l ∈ K, D k l
          have hkrow' : C k i₀ + C k j₀ + sk = z k := hkrow
          have hDrowk : sk + α k = z k := Nat.add_sub_of_le (hDrow k hk)
          omega
        have hsum_β : si₀ + sj₀ = M := by
          have h0 : ∑ k ∈ K, (C i₀ k + C j₀ k) = M := by rw [Finset.sum_congr rfl hck, hsumβ]
          rw [Finset.sum_add_distrib] at h0
          exact h0
        have hN_add : N + M = z i₀ + z j₀ := Nat.sub_add_cancel hM
        have hp_le : C i₀ j₀ ≤ min N (min (z i₀) (z j₀)) := by omega
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩⟩⟩
        · dsimp only
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk]
          change si₀ = z i₀ - C i₀ j₀
          omega
        · intro k hk; dsimp only at hk; by_contra hkK; exact hk (ite_eq_right hkK)
        · intro k hk; dsimp only; rw [ite_eq_left hk]; have := hck k hk; omega
        · dsimp only
          rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk]
          change tj₀ = z j₀ - C i₀ j₀
          omega
        · intro k hk; dsimp only at hk; by_contra hkK; exact hk (ite_eq_right hkK)
        · intro k hk; dsimp only; rw [ite_eq_left hk]; have := hrk k hk; omega
      · rintro ⟨p, u, w⟩ hq
        obtain ⟨hp, hprod⟩ := Finset.mem_sigma.mp hq
        obtain ⟨huF, hwF⟩ := Finset.mem_product.mp hprod
        obtain ⟨hu, hu_le⟩ := Finset.mem_filter.mp huF
        obtain ⟨hw, hw_le⟩ := Finset.mem_filter.mp hwF
        obtain ⟨hCz, hCD⟩ :=
          coreFiber_mem_zeroDiagContingency_iff hij hD hM hp hu hu_le hw hw_le
        refine Finset.mem_filter.mpr ⟨hCz, fun p hp' ↦ ?_⟩
        rw [Finset.mem_product] at hp'
        exact hCD p.1 hp'.1 p.2 hp'.2
      · intro C hC
        obtain ⟨hCz, hCD⟩ := Finset.mem_filter.mp hC
        obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hCz
        have hri₀ := hrow i₀
        rw [sum_univ_split_pair_erase hij, hdiag i₀, zero_add] at hri₀
        have hrj₀ := hrow j₀
        rw [sum_univ_split_pair_erase hij, hdiag j₀, add_zero] at hrj₀
        set si₀ := ∑ k ∈ K, C i₀ k
        set sj₀ := ∑ k ∈ K, C j₀ k
        have hri₀' : C i₀ j₀ + si₀ = z i₀ := hri₀
        have hrj₀' : C j₀ i₀ + sj₀ = z j₀ := hrj₀
        have hck : ∀ k ∈ K, C i₀ k + C j₀ k = β k := fun k hk ↦ by
          have hkcol := hcol k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (l, k) (Finset.mem_product.mpr ⟨hl, hk⟩)] at hkcol
          dsimp only at hkcol
          set sk := ∑ l ∈ K, D l k
          have hkcol' : C i₀ k + C j₀ k + sk = z k := hkcol
          have hDcolk : sk + β k = z k := Nat.add_sub_of_le (hDcol k hk)
          omega
        have hrk : ∀ k ∈ K, C k i₀ + C k j₀ = α k := fun k hk ↦ by
          have hkrow := hrow k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)] at hkrow
          dsimp only at hkrow
          set sk := ∑ l ∈ K, D k l
          have hkrow' : C k i₀ + C k j₀ + sk = z k := hkrow
          have hDrowk : sk + α k = z k := Nat.add_sub_of_le (hDrow k hk)
          omega
        have hN_add : N + M = z i₀ + z j₀ := Nat.sub_add_cancel hM
        have hCj₀i₀ : C j₀ i₀ = N - C i₀ j₀ := by
          have hsum_β : si₀ + sj₀ = M := by
            have h0 : ∑ k ∈ K, (C i₀ k + C j₀ k) = M := by rw [Finset.sum_congr rfl hck, hsumβ]
            rw [Finset.sum_add_distrib] at h0
            exact h0
          omega
        ext i j
        dsimp only [Matrix.of_apply]
        by_cases heq : i = j
        · rw [ite_eq_left heq, heq, hdiag j]
        · rw [ite_eq_right heq]
          by_cases hi : i = i₀ <;> by_cases hj : j = j₀
          · rw [hi, hj]; simp
          · have hj' : j ≠ i₀ := fun h ↦ heq (hi.trans h.symm)
            have hjK : j ∈ K :=
              Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩⟩
            rw [hi]; simp [hij, hj, hjK]
          · by_cases hi' : i = j₀
            · exact absurd (hi'.trans hj.symm) heq
            · have hiK : i ∈ K :=
                Finset.mem_erase.mpr ⟨hi', Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
              rw [hj]; simp [hi, hi', hiK]
          · by_cases hi' : i = j₀
            · by_cases hj' : j = i₀
              · rw [hi', hj', hCj₀i₀]; simp [hij.symm]
              · have hjK : j ∈ K :=
                  Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩⟩
                have := hck j hjK
                rw [hi']; simp [hij.symm, hj, hj', hjK]; omega
            · have hiK : i ∈ K :=
                Finset.mem_erase.mpr ⟨hi', Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩
              by_cases hj' : j = i₀
              · have := hrk i hiK
                rw [hj']; simp [hij, hi, hi', hiK]; omega
              · have hjK : j ∈ K :=
                  Finset.mem_erase.mpr ⟨hj, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩⟩
                simp [hi, hi', hj, hj', hCD (i, j) (Finset.mem_product.mpr ⟨hiK, hjK⟩)]
      · rintro ⟨p, u, w⟩ hq
        obtain ⟨_, hprod⟩ := Finset.mem_sigma.mp hq
        obtain ⟨huF, hwF⟩ := Finset.mem_product.mp hprod
        obtain ⟨hu, _⟩ := Finset.mem_filter.mp huF
        obtain ⟨hw, _⟩ := Finset.mem_filter.mp hwF
        refine Sigma.ext (by simp [hij])
          (heq_of_eq (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)))
        · by_cases hk : k ∈ K
          · have h1 : i₀ ≠ k := fun h ↦ hi₀K (h ▸ hk)
            have h2 : j₀ ≠ k := fun h ↦ hj₀K (h ▸ hk)
            simp [hk, h1, h2.symm, hij]
          · have huk : u k = 0 := by_contra fun h ↦ hk ((Finset.mem_piAntidiag.mp hu).2 k h)
            simp [huk, hk]
        · by_cases hk : k ∈ K
          · have h1 : k ≠ i₀ := fun h ↦ hi₀K (h ▸ hk)
            have h2 : k ≠ j₀ := fun h ↦ hj₀K (h ▸ hk)
            simp [hk, h1, h2, hij.symm]
          · have hwk : w k = 0 := by_contra fun h ↦ hk ((Finset.mem_piAntidiag.mp hw).2 k h)
            simp [hwk, hk]
      · intro C hC
        obtain ⟨hCz, hCD⟩ := Finset.mem_filter.mp hC
        obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hCz
        have hri₀ := hrow i₀
        rw [sum_univ_split_pair_erase hij, hdiag i₀, zero_add] at hri₀
        have hrj₀ := hrow j₀
        rw [sum_univ_split_pair_erase hij, hdiag j₀, add_zero] at hrj₀
        set si₀ := ∑ k ∈ K, C i₀ k
        set sj₀ := ∑ k ∈ K, C j₀ k
        have hri₀' : C i₀ j₀ + si₀ = z i₀ := hri₀
        have hrj₀' : C j₀ i₀ + sj₀ = z j₀ := hrj₀
        have hck : ∀ k ∈ K, C i₀ k + C j₀ k = β k := fun k hk ↦ by
          have hkcol := hcol k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (l, k) (Finset.mem_product.mpr ⟨hl, hk⟩)] at hkcol
          dsimp only at hkcol
          set sk := ∑ l ∈ K, D l k
          have hkcol' : C i₀ k + C j₀ k + sk = z k := hkcol
          have hDcolk : sk + β k = z k := Nat.add_sub_of_le (hDcol k hk)
          omega
        have hrk : ∀ k ∈ K, C k i₀ + C k j₀ = α k := fun k hk ↦ by
          have hkrow := hrow k
          rw [sum_univ_split_pair_erase hij,
            Finset.sum_congr rfl fun l hl ↦ hCD (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)] at hkrow
          dsimp only at hkrow
          set sk := ∑ l ∈ K, D k l
          have hkrow' : C k i₀ + C k j₀ + sk = z k := hkrow
          have hDrowk : sk + α k = z k := Nat.add_sub_of_le (hDrow k hk)
          omega
        have hN_add : N + M = z i₀ + z j₀ := Nat.sub_add_cancel hM
        have hsum_β : si₀ + sj₀ = M := by
          have h0 : ∑ k ∈ K, (C i₀ k + C j₀ k) = M := by rw [Finset.sum_congr rfl hck, hsumβ]
          rw [Finset.sum_add_distrib] at h0
          exact h0
        have hCj₀i₀ : C j₀ i₀ = N - C i₀ j₀ := by omega
        have hp_leN : C i₀ j₀ ≤ N := by omega
        have hprod_nat :
            (N.choose (C i₀ j₀) *
              (∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
              (∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0))) *
              (∏ i : ι, ∏ j : ι, (C i j)!) = constD := by
          rw [prod_matrix_factorial_coreFiber hij C hdiag, hCj₀i₀]
          have h1 : N.choose (C i₀ j₀) * ((C i₀ j₀)! * (N - C i₀ j₀)!) = (N)! := by
            rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hp_leN]
          have h2 : (∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
              (∏ k ∈ K, (C i₀ k)! * (C j₀ k)!) = ∏ k ∈ K, (β k)! := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkβ := hck k hk
            rw [ite_eq_left hk, show C j₀ k = β k - C i₀ k by omega, ← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial (by omega)
          have h3 : (∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0)) *
              (∏ k ∈ K, (C k j₀)! * (C k i₀)!) = ∏ k ∈ K, (α k)! := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hkα := hrk k hk
            rw [ite_eq_left hk, show C k i₀ = α k - C k j₀ by omega, ← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial (by omega)
          have h4 : (∏ k ∈ K, ∏ l ∈ K, (C k l)!) = ∏ k ∈ K, ∏ l ∈ K, (D k l)! :=
            Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr rfl fun l hl ↦ by
              rw [hCD (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)]
          dsimp only [constD]
          calc N.choose (C i₀ j₀) *
                (∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
                (∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0)) *
                ((C i₀ j₀)! * (N - C i₀ j₀)! *
                  (∏ k ∈ K, (C i₀ k)! * (C j₀ k)!) *
                  (∏ k ∈ K, (C k j₀)! * (C k i₀)!) *
                  ∏ k ∈ K, ∏ l ∈ K, (C k l)!)
              = (N.choose (C i₀ j₀) * ((C i₀ j₀)! * (N - C i₀ j₀)!)) *
                  ((∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
                    (∏ k ∈ K, (C i₀ k)! * (C j₀ k)!)) *
                  ((∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0)) *
                    (∏ k ∈ K, (C k j₀)! * (C k i₀)!)) *
                  (∏ k ∈ K, ∏ l ∈ K, (C k l)!) := by ring
            _ = (N)! * (∏ k ∈ K, (β k)!) * (∏ k ∈ K, (α k)!) *
                  (∏ k ∈ K, ∏ l ∈ K, (D k l)!) := by rw [h1, h2, h3, h4]
            _ = (∏ k ∈ K, ∏ l ∈ K, (D k l)!) * (N)! * (∏ k ∈ K, (α k)!) *
                  (∏ k ∈ K, (β k)!) := by ring
        have hprod_pos : (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ)) ≠ 0 := by positivity
        have hconst_pos : (constD : ℚ) ≠ 0 := by dsimp only [constD]; positivity
        have hq : ((N.choose (C i₀ j₀) *
              (∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
              (∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0)) : ℕ) : ℚ) *
              (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ)) = (constD : ℚ) := by
          exact_mod_cast hprod_nat
        calc (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹
            = (constD : ℚ)⁻¹ * ((constD : ℚ) * (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹) := by
              field_simp
          _ = (constD : ℚ)⁻¹ *
                ((N.choose (C i₀ j₀) *
                  (∏ k ∈ K, (β k).choose (if k ∈ K then C i₀ k else 0)) *
                  (∏ k ∈ K, (α k).choose (if k ∈ K then C k j₀ else 0)) : ℕ) : ℚ) := by
              rw [← hq]; field_simp
    rw [hbij, Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    rw [twoVarWeight_eq_sum_choose]
    congr 1
    norm_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_product]
    have hsum_u :
        (∑ u ∈ (K.piAntidiag (z i₀ - p)).filter (fun u ↦ ∀ k ∈ K, u k ≤ β k),
            ∏ k ∈ K, (β k).choose (u k)) = M.choose (z i₀ - p) := by
      have hfilt :
          (∑ u ∈ (K.piAntidiag (z i₀ - p)).filter (fun u ↦ ∀ k ∈ K, u k ≤ β k),
              ∏ k ∈ K, (β k).choose (u k)) =
            ∑ u ∈ K.piAntidiag (z i₀ - p), ∏ k ∈ K, (β k).choose (u k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : ∀ k ∈ K, u k ≤ β k
        · exact ite_eq_left hu
        · rw [ite_eq_right hu]
          push Not at hu
          obtain ⟨k₀, hk₀K, hk₀⟩ := hu
          exact (Finset.prod_eq_zero hk₀K (Nat.choose_eq_zero_of_lt hk₀)).symm
      rw [hfilt, Finset.sum_piAntidiag_prod_choose K β (z i₀ - p), hsumβ]
    have hsum_w :
        (∑ w ∈ (K.piAntidiag (z j₀ - p)).filter (fun w ↦ ∀ k ∈ K, w k ≤ α k),
            ∏ k ∈ K, (α k).choose (w k)) = M.choose (z j₀ - p) := by
      have hfilt :
          (∑ w ∈ (K.piAntidiag (z j₀ - p)).filter (fun w ↦ ∀ k ∈ K, w k ≤ α k),
              ∏ k ∈ K, (α k).choose (w k)) =
            ∑ w ∈ K.piAntidiag (z j₀ - p), ∏ k ∈ K, (α k).choose (w k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : ∀ k ∈ K, w k ≤ α k
        · exact ite_eq_left hw
        · rw [ite_eq_right hw]
          push Not at hw
          obtain ⟨k₀, hk₀K, hk₀⟩ := hw
          exact (Finset.prod_eq_zero hk₀K (Nat.choose_eq_zero_of_lt hk₀)).symm
      rw [hfilt, Finset.sum_piAntidiag_prod_choose K α (z j₀ - p)]
    calc ∑ u ∈ (K.piAntidiag (z i₀ - p)).filter (fun u ↦ ∀ k ∈ K, u k ≤ β k),
          ∑ w ∈ (K.piAntidiag (z j₀ - p)).filter (fun w ↦ ∀ k ∈ K, w k ≤ α k),
            N.choose p * (∏ k ∈ K, (β k).choose (u k)) *
              (∏ k ∈ K, (α k).choose (w k))
        = N.choose p *
            (∑ u ∈ (K.piAntidiag (z i₀ - p)).filter (fun u ↦ ∀ k ∈ K, u k ≤ β k),
              ∏ k ∈ K, (β k).choose (u k)) *
            (∑ w ∈ (K.piAntidiag (z j₀ - p)).filter (fun w ↦ ∀ k ∈ K, w k ≤ α k),
              ∏ k ∈ K, (α k).choose (w k)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
      _ = N.choose p * M.choose (z i₀ - p) * M.choose (z j₀ - p) := by
          rw [hsum_u, hsum_w]
  · rw [dite_eq_right hM]
    have hemp : (zeroDiagContingencyMatrices z).filter
        (fun C : Matrix ι ι ℕ ↦ ∀ p ∈ K ×ˢ K, C p.1 p.2 = D p.1 p.2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨hCz, hCD⟩ := Finset.mem_filter.mp hC
      obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hCz
      have hri₀ := hrow i₀
      rw [sum_univ_split_pair_erase hij, hdiag i₀, zero_add] at hri₀
      have hrj₀ := hrow j₀
      rw [sum_univ_split_pair_erase hij, hdiag j₀, add_zero] at hrj₀
      have hri₀' : C i₀ j₀ + ∑ k ∈ K, C i₀ k = z i₀ := hri₀
      have hrj₀' : C j₀ i₀ + ∑ k ∈ K, C j₀ k = z j₀ := hrj₀
      have hck : ∀ k ∈ K, C i₀ k + C j₀ k = β k := fun k hk ↦ by
        have hkcol := hcol k
        rw [sum_univ_split_pair_erase hij,
          Finset.sum_congr rfl fun l hl ↦ hCD (l, k) (Finset.mem_product.mpr ⟨hl, hk⟩)] at hkcol
        dsimp only at hkcol
        have hDcolk : ∑ l ∈ K, D l k + β k = z k := Nat.add_sub_of_le (hDcol k hk)
        omega
      have hsum_β : ∑ k ∈ K, (C i₀ k + C j₀ k) = M := by
        rw [Finset.sum_congr rfl hck, hsumβ]
      rw [Finset.sum_add_distrib] at hsum_β
      exact hM (by omega)
    rw [hemp, Finset.sum_empty]

private lemma sum_derangedMatrixWeight_eq_sum_coreFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) (i₀ j₀ : ι) :
    let K := (Finset.univ.erase i₀).erase j₀
    derangedMatrixWeight z =
      ∑ D ∈ coreMatrices z i₀ j₀,
        ∑ C ∈ (zeroDiagContingencyMatrices z).filter
            (fun C : Matrix ι ι ℕ ↦ ∀ p ∈ K ×ˢ K, C p.1 p.2 = D p.1 p.2),
          (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹ := by
  classical
  intro K
  rw [derangedMatrixWeight_def]
  let g : Matrix ι ι ℕ → Matrix ι ι ℕ :=
    fun C ↦ Matrix.of fun i j ↦ if i ∈ K ∧ j ∈ K then C i j else 0
  have hmaps : ∀ C ∈ zeroDiagContingencyMatrices z, g C ∈ coreMatrices z i₀ j₀ := by
    intro C hC
    obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hC
    refine mem_coreMatrices_iff.mpr ⟨fun i j hij' ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun l hl ↦ ?_⟩
    · simp only [g, Matrix.of_apply]; split_ifs with h
      · exact False.elim (hij'.elim (fun h1 ↦ h1 h.1) (fun h2 ↦ h2 h.2))
      · rfl
    · simp [g, hdiag k]
    · calc ∑ l ∈ K, g C k l = ∑ l ∈ K, C k l :=
            Finset.sum_congr rfl fun l hl ↦ by simp [g, show k ∈ K from hk, hl]
        _ ≤ ∑ l : ι, C k l := Finset.sum_le_sum_of_subset (Finset.subset_univ K)
        _ = z k := hrow k
    · calc ∑ k ∈ K, g C k l = ∑ k ∈ K, C k l :=
            Finset.sum_congr rfl fun k hk ↦ by simp [g, hk, show l ∈ K from hl]
        _ ≤ ∑ k : ι, C k l := Finset.sum_le_sum_of_subset (Finset.subset_univ K)
        _ = z l := hcol l
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun D hD ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  obtain ⟨hDsupp, _⟩ := mem_coreMatrices_iff.mp hD
  ext C
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun hg p hp ↦ ?_, fun hCD ↦ ?_⟩
  · have hij' := congrArg (fun M : Matrix ι ι ℕ ↦ M p.1 p.2) hg
    rw [Finset.mem_product] at hp
    simpa [g, hp.1, hp.2] using hij'
  · ext i j
    dsimp only [g, Matrix.of_apply]
    split_ifs with h
    · exact hCD (i, j) (Finset.mem_product.mpr h)
    · exact (hDsupp i j (not_and_or.mp h)).symm

/-- Unit-balancing monotonicity of `Equiv.Perm.derangedMatrixWeight`: whenever `i₀ ≠ j₀` and
`z i₀ < z j₀`, `derangedMatrixWeight z ≤ derangedMatrixWeight (balancingStep z i₀ j₀)`. -/
theorem derangedMatrixWeight_balancingStep_le {q : ℕ} (z : Fin q → ℕ) {i₀ j₀ : Fin q}
    (hij : i₀ ≠ j₀) (hlt : z i₀ < z j₀) :
    derangedMatrixWeight z ≤ derangedMatrixWeight (balancingStep z i₀ j₀) := by
  let z' := balancingStep z i₀ j₀
  have hz'k : ∀ k ∈ (Finset.univ.erase i₀).erase j₀, z' k = z k := fun k hk ↦
    balancingStep_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1
  have hz'i₀ : z' i₀ = z i₀ + 1 := balancingStep_apply_left hij
  have hz'j₀ : z' j₀ = z j₀ - 1 := balancingStep_apply_right hij
  have hsum_eq : z' i₀ + z' j₀ = z i₀ + z j₀ := by omega
  rw [sum_derangedMatrixWeight_eq_sum_coreFiber z i₀ j₀,
    sum_derangedMatrixWeight_eq_sum_coreFiber z' i₀ j₀,
    coreMatrices_eq_of_eq_on_erase hz'k]
  refine Finset.sum_le_sum fun D hD ↦ ?_
  have hD' : D ∈ coreMatrices z' i₀ j₀ := (coreMatrices_eq_of_eq_on_erase hz'k) ▸ hD
  rw [derangedMatrixWeight_coreFiber_eq z hij hD, derangedMatrixWeight_coreFiber_eq z' hij hD']
  let K := (Finset.univ.erase i₀).erase j₀
  have hα_eq : (∑ k ∈ K, (z' k - ∑ l ∈ K, D k l)) = ∑ k ∈ K, (z k - ∑ l ∈ K, D k l) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hz'k k hk]
  have hprodα : (∏ k ∈ K, (z' k - ∑ l ∈ K, D k l)!) = ∏ k ∈ K, (z k - ∑ l ∈ K, D k l)! :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hz'k k hk]
  have hprodβ : (∏ k ∈ K, (z' k - ∑ l ∈ K, D l k)!) = ∏ k ∈ K, (z k - ∑ l ∈ K, D l k)! :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hz'k k hk]
  simp only [hsum_eq]
  rw [hα_eq, hprodα, hprodβ]
  split_ifs with hM
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (by
      rw [hz'i₀, hz'j₀]
      exact twoVarWeight_le_twoVarWeight_balancing hlt)
  · exact le_rfl

/-- **Bangachev's balancing theorem for deranged anagrams**: whenever `i₀ ≠ j₀` and `z i₀ < z j₀`,
`(derangedAnagrams z).toFinset.card ≤ (derangedAnagrams (balancingStep z i₀ j₀)).toFinset.card`. -/
theorem card_derangedAnagrams_balancingStep_le {q : ℕ} (z : Fin q → ℕ) {i₀ j₀ : Fin q}
    (hij : i₀ ≠ j₀) (hlt : z i₀ < z j₀) :
    (derangedAnagrams z).toFinset.card ≤
      (derangedAnagrams (balancingStep z i₀ j₀)).toFinset.card := by
  let z' := balancingStep z i₀ j₀
  have hz'k : ∀ k ∈ (Finset.univ.erase i₀).erase j₀, z' k = z k := fun k hk ↦
    balancingStep_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1
  have hz'i₀ : z' i₀ = z i₀ + 1 := balancingStep_apply_left hij
  have hz'j₀ : z' j₀ = z j₀ - 1 := balancingStep_apply_right hij
  have hsum_eq : z' i₀ + z' j₀ = z i₀ + z j₀ := by omega
  have hfac : z j₀ * (∏ i : Fin q, (z' i)!) = (z i₀ + 1) * (∏ i : Fin q, (z i)!) := by
    rw [prod_univ_split_pair_erase hij (fun i ↦ (z' i)!),
      prod_univ_split_pair_erase hij (fun i ↦ (z i)!),
      hz'i₀, hz'j₀, Finset.prod_congr rfl fun k hk ↦ by rw [hz'k k hk]]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show z j₀ ≠ 0 by omega)
    rw [show z j₀ - 1 = m by omega, hm, Nat.factorial_succ, Nat.factorial_succ,
      Nat.succ_eq_add_one]
    ring
  have hcard1 : ((derangedAnagrams z).toFinset.card : ℚ) =
      (∏ i : Fin q, ((z i)! : ℚ)) * derangedMatrixWeight z :=
    card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight z
  have hcard2 : ((derangedAnagrams z').toFinset.card : ℚ) =
      (∏ i : Fin q, ((z' i)! : ℚ)) * derangedMatrixWeight z' :=
    card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight z'
  have hpos_b : (0 : ℚ) < (z j₀ : ℚ) := by exact_mod_cast (by omega : 0 < z j₀)
  suffices hq : ((z j₀ : ℚ) * ((derangedAnagrams z).toFinset.card : ℚ)) ≤
      (z j₀ : ℚ) * ((derangedAnagrams z').toFinset.card : ℚ) by
    exact_mod_cast le_of_mul_le_mul_left hq hpos_b
  rw [hcard1, hcard2, sum_derangedMatrixWeight_eq_sum_coreFiber z i₀ j₀,
    sum_derangedMatrixWeight_eq_sum_coreFiber z' i₀ j₀, coreMatrices_eq_of_eq_on_erase hz'k,
    ← mul_assoc (z j₀ : ℚ), ← mul_assoc (z j₀ : ℚ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD ↦ ?_
  simp_rw [mul_assoc]
  have hD' : D ∈ coreMatrices z' i₀ j₀ := (coreMatrices_eq_of_eq_on_erase hz'k) ▸ hD
  rw [derangedMatrixWeight_coreFiber_eq z hij hD, derangedMatrixWeight_coreFiber_eq z' hij hD']
  let K := (Finset.univ.erase i₀).erase j₀
  have hα_eq : (∑ k ∈ K, (z' k - ∑ l ∈ K, D k l)) = ∑ k ∈ K, (z k - ∑ l ∈ K, D k l) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hz'k k hk]
  have hprodα : (∏ k ∈ K, (z' k - ∑ l ∈ K, D k l)!) = ∏ k ∈ K, (z k - ∑ l ∈ K, D k l)! :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hz'k k hk]
  have hprodβ : (∏ k ∈ K, (z' k - ∑ l ∈ K, D l k)!) = ∏ k ∈ K, (z k - ∑ l ∈ K, D l k)! :=
    Finset.prod_congr rfl fun k hk ↦ by rw [hz'k k hk]
  simp only [hsum_eq]
  rw [hα_eq, hprodα, hprodβ]
  split_ifs with hM
  · have hfacQ : (z j₀ : ℚ) * (∏ i : Fin q, ((z' i)! : ℚ)) =
        ((z i₀ : ℚ) + 1) * (∏ i : Fin q, ((z i)! : ℚ)) := by exact_mod_cast hfac
    have htwQ :
        (z j₀ : ℚ) * (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
          (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀) (z j₀) : ℚ) ≤
        ((z i₀ : ℚ) + 1) * (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
          (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀ + 1) (z j₀ - 1) : ℚ) := by
      exact_mod_cast mul_twoVarWeight_le_succ_mul_twoVarWeight_balancing hlt
    calc (z j₀ : ℚ) * ((∏ i : Fin q, ((z i)! : ℚ)) *
            ((((∏ k ∈ K, ∏ l ∈ K, (D k l)!) *
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l))! *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D k l)!) *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D l k)!) : ℕ) : ℚ)⁻¹ *
              (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀) (z j₀) : ℚ)))
        = (∏ i : Fin q, ((z i)! : ℚ)) *
            ((((∏ k ∈ K, ∏ l ∈ K, (D k l)!) *
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l))! *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D k l)!) *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D l k)!) : ℕ) : ℚ)⁻¹) *
            ((z j₀ : ℚ) * (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
              (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀) (z j₀) : ℚ)) := by ring
      _ ≤ (∏ i : Fin q, ((z i)! : ℚ)) *
            ((((∏ k ∈ K, ∏ l ∈ K, (D k l)!) *
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l))! *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D k l)!) *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D l k)!) : ℕ) : ℚ)⁻¹) *
            (((z i₀ : ℚ) + 1) * (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
              (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀ + 1) (z j₀ - 1) : ℚ)) := by
          gcongr
      _ = ((z i₀ : ℚ) + 1) * (∏ i : Fin q, ((z i)! : ℚ)) *
            ((((∏ k ∈ K, ∏ l ∈ K, (D k l)!) *
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l))! *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D k l)!) *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D l k)!) : ℕ) : ℚ)⁻¹ *
              (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z i₀ + 1) (z j₀ - 1) : ℚ)) := by
          ring
      _ = (z j₀ : ℚ) * ((∏ i : Fin q, ((z' i)! : ℚ)) *
            ((((∏ k ∈ K, ∏ l ∈ K, (D k l)!) *
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l))! *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D k l)!) *
                (∏ k ∈ K, (z k - ∑ l ∈ K, D l k)!) : ℕ) : ℚ)⁻¹ *
              (twoVarWeight (∑ k ∈ K, (z k - ∑ l ∈ K, D k l))
                (z i₀ + z j₀ - ∑ k ∈ K, (z k - ∑ l ∈ K, D k l)) (z' i₀) (z' j₀) : ℚ))) := by
          rw [← hfacQ, hz'i₀, hz'j₀]; ring
  · simp

/-- **Schur-antitonicity of `Equiv.Perm.derangedMatrixWeight`**: whenever `x ≺ y` in `Fin q → ℕ`,
`derangedMatrixWeight y ≤ derangedMatrixWeight x`. -/
theorem derangedMatrixWeight_antitone_majorizedBy {q : ℕ} {x y : Fin q → ℕ}
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    derangedMatrixWeight y ≤ derangedMatrixWeight x :=
  (isPermInvariant_of_eq derangedMatrixWeight_comp_perm).le_of_majorizedBy_of_gap_two
    (fun v _ _ hij _ ↦ derangedMatrixWeight_balancingStep_le v hij (by omega)) hmaj

/-- **Schur-antitonicity of deranged multiset anagram counts**: whenever `x ≺ y` in `Fin q → ℕ`,
`(derangedAnagrams y).toFinset.card ≤ (derangedAnagrams x).toFinset.card`. -/
theorem card_derangedAnagrams_antitone_majorizedBy {q : ℕ} {x y : Fin q → ℕ}
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    (derangedAnagrams y).toFinset.card ≤ (derangedAnagrams x).toFinset.card := by
  have hperm : IsPermInvariant (fun z : Fin q → ℕ ↦ (derangedAnagrams z).toFinset.card) :=
    isPermInvariant_of_eq fun v σ ↦ by
      have h1 : ((derangedAnagrams (v ∘ σ)).toFinset.card : ℚ) =
          (∏ i : Fin q, ((v (σ i))! : ℚ)) * derangedMatrixWeight (v ∘ σ) :=
        card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight (v ∘ σ)
      have h2 : ((derangedAnagrams v).toFinset.card : ℚ) =
          (∏ i : Fin q, ((v i)! : ℚ)) * derangedMatrixWeight v :=
        card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight v
      rw [Equiv.prod_comp σ (fun i ↦ ((v i)! : ℚ)), derangedMatrixWeight_comp_perm, ← h2] at h1
      exact_mod_cast h1
  exact hperm.le_of_majorizedBy_of_gap_two
    (fun v _ _ hij _ ↦ card_derangedAnagrams_balancingStep_le v hij (by omega)) hmaj

/-- **Schur-antitonicity of `Equiv.Perm.derangedMatrixWeightInt`**: for arbitrary integer tuples
`x, y : Fin q → ℤ` with `x ≺ y`, `derangedMatrixWeightInt y ≤ derangedMatrixWeightInt x`. -/
theorem derangedMatrixWeightInt_antitone_majorizedBy {q : ℕ} {x y : Fin q → ℤ}
    (hmaj : TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    derangedMatrixWeightInt y ≤ derangedMatrixWeightInt x := by
  by_cases hy : ∀ i : Fin q, 0 ≤ y i
  · have hx : ∀ i : Fin q, 0 ≤ x i := fun i ↦ by
      have hmem : (x i : ℝ) ∈ Set.Ici (0 : ℝ) :=
        hmaj.mem_of_convex (convex_Ici 0) (fun j ↦ Set.mem_Ici.mpr (by exact_mod_cast hy j)) i
      exact_mod_cast Set.mem_Ici.mp hmem
    let x' : Fin q → ℕ := fun i ↦ (x i).toNat
    let y' : Fin q → ℕ := fun i ↦ (y i).toNat
    have hxEq : (fun i ↦ (x' i : ℤ)) = x := funext fun i ↦ Int.toNat_of_nonneg (hx i)
    have hyEq : (fun i ↦ (y' i : ℤ)) = y := funext fun i ↦ Int.toNat_of_nonneg (hy i)
    have hmajN : TauCeti.MajorizedBy (fun i ↦ (x' i : ℝ)) (fun i ↦ (y' i : ℝ)) := by
      have hxR : (fun i ↦ (x' i : ℝ)) = fun i ↦ (x i : ℝ) := funext fun i ↦ by
        exact_mod_cast congrFun hxEq i
      have hyR : (fun i ↦ (y' i : ℝ)) = fun i ↦ (y i : ℝ) := funext fun i ↦ by
        exact_mod_cast congrFun hyEq i
      simpa only [hxR, hyR] using hmaj
    rw [← hxEq, ← hyEq, derangedMatrixWeightInt_natCast, derangedMatrixWeightInt_natCast]
    exact derangedMatrixWeight_antitone_majorizedBy hmajN
  · push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    rw [derangedMatrixWeightInt_of_neg hi₀]
    exact derangedMatrixWeightInt_nonneg x

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Exact `Fin 3` evaluation `B(2, 1, 1) = 1`, witnessing `|(derangedAnagrams ![2, 1, 1])| = 2`. -/
theorem derangedMatrixWeight_two_one_one :
    derangedMatrixWeight ![2, 1, 1] = 1 := by
  let C₀ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![0, 1, 1], ![1, 0, 0], ![1, 0, 0]]
  have hset : zeroDiagContingencyMatrices ![2, 1, 1] = {C₀} := by
    ext C
    simp only [mem_zeroDiagContingencyMatrices_iff, Fin.sum_univ_three, Finset.mem_singleton]
    constructor
    · rintro ⟨hrow, hcol, hdiag⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
      have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
      have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2 hc0 hc1
      simp only [Matrix.cons_val] at hc2
      have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [h1, h2, Fin.mk_zero, C₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    · rintro rfl
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
        [fin_cases i; fin_cases j; fin_cases i] <;> simp [C₀]
  rw [derangedMatrixWeight_def, hset, Finset.sum_singleton, Fin.prod_univ_three]
  simp only [Fin.prod_univ_three, C₀, Matrix.of_apply]
  norm_num

/-- Exact `Fin 3` evaluation `B(2, 2, 0) = 1/4` (`![2, 1, 1] ≺ ![2, 2, 0]` with `1/4 ≤ 1`). -/
theorem derangedMatrixWeight_two_two_zero :
    derangedMatrixWeight ![2, 2, 0] = 1 / 4 := by
  let C₀ : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![0, 2, 0], ![2, 0, 0], ![0, 0, 0]]
  have hset : zeroDiagContingencyMatrices ![2, 2, 0] = {C₀} := by
    ext C
    simp only [mem_zeroDiagContingencyMatrices_iff, Fin.sum_univ_three, Finset.mem_singleton]
    constructor
    · rintro ⟨hrow, hcol, hdiag⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
      have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2
      have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr0 hr1 hr2 hc0 hc1
      simp only [Matrix.cons_val] at hc2
      have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
      have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [h1, h2, Fin.mk_zero, C₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    · rintro rfl
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
        [fin_cases i; fin_cases j; fin_cases i] <;> simp [C₀]
  rw [derangedMatrixWeight_def, hset, Finset.sum_singleton, Fin.prod_univ_three]
  simp only [Fin.prod_univ_three, C₀, Matrix.of_apply]
  norm_num

/-- Majority-failure witness on `Fin 3`: `zeroDiagContingencyMatrices ![3, 1, 0] = ∅` and
`derangedMatrixWeight ![3, 1, 0] = 0`. -/
theorem zeroDiagContingencyMatrices_three_one_zero_empty :
    zeroDiagContingencyMatrices ![3, 1, 0] = ∅ ∧ derangedMatrixWeight ![3, 1, 0] = 0 := by
  have hemp : zeroDiagContingencyMatrices ![3, 1, 0] = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨hrow, hcol, hdiag⟩ := by
      simpa [mem_zeroDiagContingencyMatrices_iff, Fin.sum_univ_three] using hC
    have hr0 := hrow 0; have hc0 := hcol 0; have hd0 := hdiag 0
    have hr1 := hrow 1; have hr2 := hrow 2
    simp at hr0 hc0 hd0 hr1 hr2
    omega
  refine ⟨hemp, ?_⟩
  rw [derangedMatrixWeight_def, hemp, Finset.sum_empty]

/-- Negative-coordinate witness for `derangedMatrixWeightInt`:
`derangedMatrixWeightInt ![2, 3, -1] = 0`. -/
theorem derangedMatrixWeightInt_neg_witness :
    derangedMatrixWeightInt ![2, 3, -1] = 0 :=
  derangedMatrixWeightInt_of_neg (i := 2) (by decide)

end WeightMajorization

end Equiv.Perm
