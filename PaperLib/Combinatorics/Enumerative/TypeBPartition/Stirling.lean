module

public import PaperLib.Combinatorics.Enumerative.TypeBPartition.Basic
public import PaperLib.Combinatorics.TypeBStirling.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Enumerative.TypeBPartition.Extension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Recurrence and Type-$B$ Falling Factorial Basis for $S^B(n, k)$

This module establishes the boundary identities and triangular recurrence for the type-$B$
Stirling numbers of the second kind $S^B(n, k)$ via the restriction-extension bijection on
`Combinatorics.TypeBPartition`, identifies `Combinatorics.TypeBPartition.stirlingB` with
`Nat.stirlingSecondB`, and reuses the canonical type-$B$ falling factorial polynomial
`_root_.descPochhammerB` and monomial basis expansion from
`PaperLib.Combinatorics.TypeBStirling.Basic` (following Dowling, Reiner, Benoumhani, Wang, and
Bagno–Garber) under standard Lean axioms.

## Main declarations

- `Combinatorics.TypeBPartition.stirlingB_zero_right`,
  `Combinatorics.TypeBPartition.stirlingB_succ_succ`,
  `Combinatorics.TypeBPartition.stirlingB_eq_stirlingSecondB`,
  `Combinatorics.TypeBPartition.stirlingB_self`,
  `Combinatorics.TypeBPartition.stirlingB_rec`: boundary evaluations, triangular recurrence
  $S^B(n + 1, k + 1) = S^B(n, k) + (2k + 3) S^B(n, k + 1)$, and equivalence with
  `Nat.stirlingSecondB`.
- `Combinatorics.TypeBPartition.descPochhammerB`,
  `Combinatorics.TypeBPartition.descFactorialB`: polynomial and scalar type-$B$ falling
  factorials (reusing `_root_.descPochhammerB`), monicity, degree, ring-homomorphism naturality,
  and shift identity $(X - 1) (X - 2)^B_k = (X)^B_{k + 1}$.
- `Combinatorics.TypeBPartition.two_pow_mul_descPochhammer_half_sub_one`,
  `Combinatorics.TypeBPartition.descPochhammer_eval_half_sub_one`: scaling relation between
  classical and type-$B$ falling factorials over fields of characteristic zero.
- `Combinatorics.TypeBPartition.X_pow_eq_sum_stirlingB_descPochhammerB`,
  `Combinatorics.TypeBPartition.pow_eq_sum_stirlingB_descFactorialB`: monomial expansion in the
  type-$B$ falling factorial basis, together with small-index evaluations.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset
open Polynomial

namespace Combinatorics

namespace TypeBPartition

/-! ### Boundary identities and triangular recurrence for $S^B(n, k)$ -/

section StirlingRecurrence

/-- Boundary evaluation $S^B(n, 0) = 1$ for every $n \in \mathbb{N}$: the unique type-$B$
partition with zero non-zero blocks places all of $[\pm n]$ into the zero block. -/
@[simp, grind =] theorem stirlingB_zero_right (n : ℕ) : stirlingB n 0 = 1 := by
  induction n with
  | zero => exact stirlingB_zero_zero
  | succ n ih =>
    rw [stirlingB_def]
    have hbij : #{P : TypeBPartition (n + 1) | P.numNonZeroBlocks = 0} =
        #{Q : TypeBPartition n | Q.numNonZeroBlocks = 0} := by
      refine Finset.card_bij (fun P _ ↦ restrictPred P) ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
        rw [extendChoice_extractChoice] at hrec
        cases h : extractChoice P <;> rw [h] at hrec <;> dsimp only at hrec <;> omega
      · intro P₁ hP₁ P₂ hP₂ hres
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
        have hc1 : extractChoice P₁ = .toZero := by
          have hrec := numNonZeroBlocks_extendChoice (restrictPred P₁) (extractChoice P₁)
          rw [extendChoice_extractChoice] at hrec
          cases h : extractChoice P₁ with
          | toZero => rfl
          | newSingleton => rw [h] at hrec; dsimp only at hrec; omega
          | toNonZero B =>
            rw [h] at hrec
            have hle : 0 < #(restrictPred P₁).nonZeroBlocks :=
              Finset.card_pos.mpr ⟨B.val, B.property⟩
            rw [card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def] at hle
            dsimp only at hrec
            omega
        have hc2 : extractChoice P₂ = .toZero := by
          have hrec := numNonZeroBlocks_extendChoice (restrictPred P₂) (extractChoice P₂)
          rw [extendChoice_extractChoice] at hrec
          cases h : extractChoice P₂ with
          | toZero => rfl
          | newSingleton => rw [h] at hrec; dsimp only at hrec; omega
          | toNonZero B =>
            rw [h] at hrec
            have hle : 0 < #(restrictPred P₂).nonZeroBlocks :=
              Finset.card_pos.mpr ⟨B.val, B.property⟩
            rw [card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def] at hle
            dsimp only at hrec
            omega
        rw [← extendChoice_extractChoice P₁, ← extendChoice_extractChoice P₂, hc1, hc2, hres]
      · intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        refine ⟨extendChoice Q .toZero, ?_, restrictPred_extendChoice Q .toZero⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, numNonZeroBlocks_extendChoice]
        exact hQ
    rw [hbij, ← stirlingB_def, ih]

/-- Triangular recurrence for type-$B$ Stirling numbers of the second kind (Dowling, Benoumhani,
Wang):
\[
  S^B(n + 1, k + 1) = S^B(n, k) + (2k + 3)\, S^B(n, k + 1)
\]
for all $n, k \in \mathbb{N}$. -/
theorem stirlingB_succ_succ (n k : ℕ) :
    stirlingB (n + 1) (k + 1) = stirlingB n k + (2 * k + 3) * stirlingB n (k + 1) := by
  classical
  rw [stirlingB_def]
  set S := Finset.univ.filter (fun P : TypeBPartition (n + 1) ↦ P.numNonZeroBlocks = k + 1)
  set S_new := S.filter (fun P ↦ extractChoice P = .newSingleton)
  set S_keep := S.filter (fun P ↦ extractChoice P ≠ .newSingleton)
  have hsplit : #S = #S_new + #S_keep :=
    (Finset.card_filter_add_card_filter_not (s := S)
      (p := fun P ↦ extractChoice P = .newSingleton)).symm
  rw [hsplit]
  have hnew : #S_new = stirlingB n k := by
    rw [stirlingB_def]
    refine Finset.card_bij (fun P _ ↦ restrictPred P) ?_ ?_ ?_
    · intro P hP
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
      rw [extendChoice_extractChoice, hP.2] at hrec
      dsimp only at hrec
      omega
    · intro P₁ hP₁ P₂ hP₂ hres
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
      rw [← extendChoice_extractChoice P₁, ← extendChoice_extractChoice P₂, hP₁.2, hP₂.2, hres]
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      refine ⟨extendChoice Q .newSingleton, ?_, restrictPred_extendChoice Q .newSingleton⟩
      simp only [S_new, S, Finset.mem_filter, Finset.mem_univ, true_and,
        numNonZeroBlocks_extendChoice, hQ, extractChoice_eq_newSingleton_iff,
        part_succ_extendChoice_newSingleton]
  have hkeep : #S_keep = (2 * k + 3) * stirlingB n (k + 1) := by
    set T := Finset.univ.filter (fun Q : TypeBPartition n ↦ Q.numNonZeroBlocks = k + 1)
    have hmaps : ∀ P ∈ S_keep, restrictPred P ∈ T := by
      intro P hP
      simp only [S_keep, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      have hrec := numNonZeroBlocks_extendChoice (restrictPred P) (extractChoice P)
      rw [extendChoice_extractChoice] at hrec
      cases h : extractChoice P with
      | newSingleton => exact absurd h hP.2
      | toZero => rw [h] at hrec; dsimp only at hrec; omega
      | toNonZero _ => rw [h] at hrec; dsimp only at hrec; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ Q ∈ T, #{P ∈ S_keep | restrictPred P = Q} = 2 * k + 3 := by
      intro Q hQ
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hcard_opt :
          Fintype.card (Option {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) =
            #{P ∈ S_keep | restrictPred P = Q} := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun o _ ↦ match o with
            | none => extendChoice Q .toZero
            | some B => extendChoice Q (.toNonZero B)) ?_ ?_ ?_
        · intro o _
          cases o with
          | none =>
            simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and,
              numNonZeroBlocks_extendChoice, hQ, restrictPred_extendChoice,
              ne_eq, extractChoice_eq_newSingleton_iff, part_succ_extendChoice_toZero, and_true]
            intro h
            have hmem : -((n : ℤ) + 1) ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
              rw [← h]; simp
            rw [Finset.mem_singleton] at hmem
            omega
          | some B =>
            simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and,
              numNonZeroBlocks_extendChoice, hQ, restrictPred_extendChoice,
              ne_eq, extractChoice_eq_newSingleton_iff, part_succ_extendChoice_toNonZero,
              and_true]
            intro h
            obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts
              ((mem_nonZeroBlocks_iff Q B.val).mp B.property).1
            have hx1 : x ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
              rw [← h]; exact Finset.mem_insert_of_mem hx
            rw [Finset.mem_singleton] at hx1
            exact succ_notMem_signedRange n
              (hx1 ▸ Q.partition.le ((mem_nonZeroBlocks_iff Q B.val).mp B.property).1 hx)
        · intro o₁ _ o₂ _ h
          cases o₁ <;> cases o₂
          · rfl
          · exfalso; have hc := extendChoice_injective Q h; cases hc
          · exfalso; have hc := extendChoice_injective Q h; cases hc
          · have hc := extendChoice_injective Q h
            cases hc
            rfl
        · intro P hP
          simp only [S_keep, S, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          obtain ⟨⟨-, hne⟩, hres⟩ := hP
          cases hres
          cases hc : extractChoice P with
          | newSingleton => exact absurd hc hne
          | toZero =>
            refine ⟨none, Finset.mem_univ _, ?_⟩
            dsimp only
            rw [← hc]
            exact extendChoice_extractChoice P
          | toNonZero B =>
            refine ⟨some B, Finset.mem_univ _, ?_⟩
            dsimp only
            rw [← hc]
            exact extendChoice_extractChoice P
      rw [← hcard_opt, Fintype.card_option, Fintype.card_coe,
        card_nonZeroBlocks_eq_two_mul_card_repBlocks, ← numNonZeroBlocks_def, hQ]
      omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, ← stirlingB_def]
  rw [hnew, hkeep]

/-- Equivalence between the combinatorial set-partition count `stirlingB n k` and the canonical
recursively defined `Nat.stirlingSecondB n k`. -/
theorem stirlingB_eq_stirlingSecondB (n k : ℕ) :
    stirlingB n k = Nat.stirlingSecondB n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [stirlingB_zero_zero, Nat.stirlingSecondB_zero_zero]
    | succ k => rw [stirlingB_zero_succ, Nat.stirlingSecondB_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [stirlingB_zero_right, Nat.stirlingSecondB_succ_zero]
    | succ k =>
      rw [stirlingB_succ_succ, Nat.stirlingSecondB_succ_succ, ih k, ih (k + 1)]
      ring

/-- Diagonal identity $S^B(n, n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =] theorem stirlingB_self (n : ℕ) : stirlingB n n = 1 := by
  rw [stirlingB_eq_stirlingSecondB, Nat.stirlingSecondB_self]

/-- Shifted-index form of the triangular recurrence: for $1 \le n$ and $1 \le k$,
$S^B(n, k) = S^B(n - 1, k - 1) + (2k + 1)\, S^B(n - 1, k)$. -/
theorem stirlingB_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    stirlingB n k = stirlingB (n - 1) (k - 1) + (2 * k + 1) * stirlingB (n - 1) k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_sub_one, show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
  exact stirlingB_succ_succ m j

/-- Small-index evaluation $S^B(2, 1) = 4$. -/
theorem stirlingB_two_one : stirlingB 2 1 = 4 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_zero_right, stirlingB_self]

/-- Small-index evaluation $S^B(3, 1) = 13$. -/
theorem stirlingB_three_one : stirlingB 3 1 = 13 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_zero_right, stirlingB_two_one]

/-- Small-index evaluation $S^B(3, 2) = 9$. -/
theorem stirlingB_three_two : stirlingB 3 2 = 9 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, stirlingB_succ_succ,
    stirlingB_two_one, stirlingB_self]

end StirlingRecurrence

/-! ### Type-$B$ falling factorials and the monomial basis expansion -/

section FallingFactorialB

/-- The type-$B$ falling factorial polynomial $(X)^B_k = \prod_{i=0}^{k-1} (X - (2i + 1))$ in
`R[X]` over any ring `R`, factored onto `_root_.descPochhammerB`. -/
@[expose] noncomputable def descPochhammerB (R : Type*) [Ring R] (k : ℕ) : R[X] :=
  _root_.descPochhammerB R k

lemma descPochhammerB_def (R : Type*) [Ring R] (k : ℕ) :
    descPochhammerB R k =
      match k with
      | 0 => 1
      | k + 1 => descPochhammerB R k * (X - C (2 * (k : R) + 1)) := by
  cases k with
  | zero => exact _root_.descPochhammerB_zero R
  | succ k =>
    dsimp only
    rw [descPochhammerB, descPochhammerB, _root_.descPochhammerB_succ_right]
    push_cast
    rfl

@[simp, grind =] lemma descPochhammerB_zero (R : Type*) [Ring R] :
    descPochhammerB R 0 = 1 :=
  _root_.descPochhammerB_zero R

lemma descPochhammerB_succ (R : Type*) [Ring R] (k : ℕ) :
    descPochhammerB R (k + 1) = descPochhammerB R k * (X - C (2 * (k : R) + 1)) := by
  rw [descPochhammerB, descPochhammerB, _root_.descPochhammerB_succ_right]
  push_cast
  rfl

@[simp, grind =] lemma descPochhammerB_one (R : Type*) [Ring R] :
    descPochhammerB R 1 = X - 1 :=
  _root_.descPochhammerB_one R

/-- Product formula $(X)^B_k = \prod_{i=0}^{k-1} (X - (2i + 1))$ over any commutative ring `R`. -/
theorem descPochhammerB_eq_prod (R : Type*) [CommRing R] (k : ℕ) :
    descPochhammerB R k = ∏ i ∈ Finset.range k, (X - C (2 * (i : R) + 1)) := by
  rw [descPochhammerB, _root_.descPochhammerB_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  push_cast
  rfl

/-- Every type-$B$ falling factorial polynomial `descPochhammerB R k` is monic over any ring
`R`. -/
theorem monic_descPochhammerB (R : Type*) [Ring R] (k : ℕ) :
    (descPochhammerB R k).Monic :=
  _root_.monic_descPochhammerB R k

/-- The degree of `descPochhammerB R k` equals `k` over any nontrivial ring `R`. -/
@[simp, grind =] theorem natDegree_descPochhammerB (R : Type*) [Ring R] [Nontrivial R]
    (k : ℕ) : (descPochhammerB R k).natDegree = k :=
  _root_.natDegree_descPochhammerB R k

/-- Shift identity $(X - 1) \cdot (X - 2)^B_k = (X)^B_{k + 1}$ over any commutative ring `R`. -/
theorem X_sub_one_mul_descPochhammerB_comp_X_sub_two (R : Type*) [CommRing R] (k : ℕ) :
    (X - 1) * (descPochhammerB R k).comp (X - C (2 : R)) = descPochhammerB R (k + 1) := by
  induction k with
  | zero => simp [descPochhammerB_succ]
  | succ k ih =>
    rw [descPochhammerB_succ R k, mul_comp, ← mul_assoc, ih,
      descPochhammerB_succ R (k + 1), sub_comp, X_comp, C_comp]
    congr 1
    rw [sub_sub, ← map_add]
    congr 2
    push_cast
    ring

/-- Ring-homomorphism naturality for `descPochhammerB`. -/
@[simp, grind =] theorem descPochhammerB_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (k : ℕ) : (descPochhammerB R k).map f = descPochhammerB S k :=
  _root_.descPochhammerB_map f k

/-- The type-$B$ falling factorial scalar $(x)^B_k = \prod_{i=0}^{k-1} (x - (2i + 1))$ in any
commutative ring `R`. -/
def descFactorialB {R : Type*} [CommRing R] (x : R) (k : ℕ) : R :=
  ∏ i ∈ Finset.range k, (x - (2 * (i : R) + 1))

lemma descFactorialB_def {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    descFactorialB x k = ∏ i ∈ Finset.range k, (x - (2 * (i : R) + 1)) := by rfl

@[simp, grind =] lemma descFactorialB_zero {R : Type*} [CommRing R] (x : R) :
    descFactorialB x 0 = 1 := by
  simp [descFactorialB_def]

lemma descFactorialB_succ {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    descFactorialB x (k + 1) = descFactorialB x k * (x - (2 * (k : R) + 1)) := by
  simp [descFactorialB_def, Finset.prod_range_succ]

@[simp, grind =] lemma descFactorialB_one {R : Type*} [CommRing R] (x : R) :
    descFactorialB x 1 = x - 1 := by
  simp [descFactorialB_succ]

/-- Evaluating `descPochhammerB R k` at `x : R` yields `descFactorialB x k`. -/
@[simp, grind =] theorem eval_descPochhammerB {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (descPochhammerB R k).eval x = descFactorialB x k := by
  rw [descPochhammerB_eq_prod, descFactorialB_def, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- Polynomial scaling relation between classical and type-$B$ falling factorials over any field
`K` of characteristic zero:
\[
  2^n \left(\frac{X - 1}{2}\right)_n = (X)^B_n.
\] -/
theorem two_pow_mul_descPochhammer_half_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    C ((2 : K) ^ n) * (descPochhammer K n).comp (C (2 : K)⁻¹ * (X - 1)) =
      descPochhammerB K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (C (2 : K) : K[X]) * C (2 : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    have hfac :
        C (2 : K) * (X - (n : K[X])).comp (C (2 : K)⁻¹ * (X - 1)) =
          X - C (2 * (n : K) + 1) := by
      rw [sub_comp, X_comp, natCast_comp, mul_sub, ← mul_assoc, h2, one_mul, ← C_eq_natCast,
        ← map_mul, map_add, map_one]
      ring
    calc
      C ((2 : K) ^ (n + 1)) * (descPochhammer K (n + 1)).comp (C (2 : K)⁻¹ * (X - 1))
          = (C ((2 : K) ^ n) * (descPochhammer K n).comp (C (2 : K)⁻¹ * (X - 1))) *
              (C (2 : K) * (X - (n : K[X])).comp (C (2 : K)⁻¹ * (X - 1))) := by
            rw [pow_succ, map_mul, descPochhammer_succ_right, mul_comp]
            ring
      _ = descPochhammerB K (n + 1) := by
            rw [ih, hfac, descPochhammerB_succ]

/-- Scalar scaling relation between classical and type-$B$ falling factorials over any field `K`
of characteristic zero:
\[
  \left(\frac{x - 1}{2}\right)_n = \frac{1}{2^n} (x)^B_n.
\] -/
theorem descPochhammer_eval_half_sub_one {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (descPochhammer K n).eval ((x - 1) / 2) = descFactorialB x n / (2 : K) ^ n := by
  have h := congrArg (Polynomial.eval x) (two_pow_mul_descPochhammer_half_sub_one (K := K) n)
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one, eval_descPochhammerB] at h
  have h2pow : (2 : K) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [eq_div_iff h2pow, mul_comm, show (x - 1) / 2 = (2 : K)⁻¹ * (x - 1) by ring]
  exact h

/-- Polynomial monomial expansion in the type-$B$ falling factorial basis over any commutative
ring `R`:
\[
  X^n = \sum_{k=0}^{n} S^B(n, k)\, (X)^B_k.
\] -/
theorem X_pow_eq_sum_stirlingB_descPochhammerB (R : Type*) [CommRing R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R[X]) * descPochhammerB R k := by
  rw [_root_.X_pow_eq_sum_stirlingSecondB_descPochhammerB R n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirlingB_eq_stirlingSecondB, smul_eq_C_mul, C_eq_natCast]
  rfl

/-- Scalar monomial expansion (Dowling, Bagno–Garber): for any commutative ring `R`, $x \in R$,
and $n \in \mathbb{N}$,
\[
  x^n = \sum_{k=0}^{n} S^B(n, k)\, (x)^B_k.
\] -/
theorem pow_eq_sum_stirlingB_descFactorialB {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), (stirlingB n k : R) * descFactorialB x k := by
  rw [_root_.pow_eq_sum_stirlingSecondB_mul_descPochhammerB_eval n x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirlingB_eq_stirlingSecondB, ← eval_descPochhammerB]
  rfl

/-- Concrete third-row evaluation and basis-expansion witness at $n = 3$:
$S^B(3, 0, 1, 2, 3) = (1, 13, 9, 1)$, $X^3 = \sum_{k=0}^{3} S^B(3, k) (X)^B_k$ in $\mathbb{Z}[X]$,
and $5^3 = \sum_{k=0}^{3} S^B(3, k) (5)^B_k = 125$. -/
private theorem stirlingB_witness_three :
    stirlingB 3 0 = 1 ∧ stirlingB 3 1 = 13 ∧ stirlingB 3 2 = 9 ∧ stirlingB 3 3 = 1 ∧
      (X : ℤ[X]) ^ 3 =
        ∑ k ∈ Finset.range 4, (stirlingB 3 k : ℤ[X]) * descPochhammerB ℤ k ∧
      (5 : ℤ) ^ 3 = ∑ k ∈ Finset.range 4, (stirlingB 3 k : ℤ) * descFactorialB (5 : ℤ) k :=
  ⟨stirlingB_zero_right 3, stirlingB_three_one, stirlingB_three_two, stirlingB_self 3,
    X_pow_eq_sum_stirlingB_descPochhammerB ℤ 3, pow_eq_sum_stirlingB_descFactorialB (5 : ℤ) 3⟩

end FallingFactorialB

end TypeBPartition

end Combinatorics
