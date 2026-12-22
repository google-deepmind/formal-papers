/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.InformationTheory.Coding.BaseFoldIOP

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Reed–Solomon Codes on Smooth Multiplicative Cosets Are Foldable Codes

Let `ω` be a primitive `(c * 2 ^ μ)`-th root of unity and `g ≠ 0` an offset in a field `F`. For
`i ≤ μ`, the level-`i` evaluation domain is the multiplicative coset
`D_i = {g ^ (2 ^ (μ - i)) * (ω ^ (2 ^ (μ - i))) ^ j | j < c * 2 ^ i}` (a smooth multiplicative
coset of size `c * 2 ^ i`), so that squaring maps the first
half of `D_{i + 1}` onto `D_i` and the second half of `D_{i + 1}` is the negation of the first.
Taking the first half of `D_{i + 1}` as the level-`i` diagonal produces a foldable code
(`PaperLib.Coding.FoldableCode`) whose level-`i` code is the Reed–Solomon code
`PaperLib.Coding.reedSolomon D_i (2 ^ i)` of dimension `2 ^ i` and block length `c * 2 ^ i`;
messages are encoded in the bit-reversed monomial basis through the recursion
`P_{i + 1}(m_L ‖ m_R)(X) = P_i(m_L)(X ^ 2) + X * P_i(m_R)(X ^ 2)`.

Consequently the BaseFold soundness theorems of `PaperLib.InformationTheory.Coding.BaseFoldIOP`
apply to Reed–Solomon codes over FFT-friendly fields: every nonzero level-`i` codeword has weight
at least `c * 2 ^ i - 2 ^ i + 1`, giving relative distance at least `1 - 1 / c`, and `(3 / 4)`
relative distance for `c ≥ 4`.

## Main definitions

* `PaperLib.Coding.rsFoldDomain`, `PaperLib.Coding.rsFoldDiag`: level-`i` smooth evaluation
  domains and folding multipliers.
* `PaperLib.Coding.foldMsgPoly`: the bit-reversed monomial message map
  `(Fin (2 ^ i) → F) →ₗ[F] F[X]`.
* `PaperLib.Coding.reedSolomonFoldableCode`: the Reed–Solomon foldable code.

## Main results

* `PaperLib.Coding.foldMsgPoly_mem_degreeLT`, `PaperLib.Coding.foldMsgPoly_injective`,
  `PaperLib.Coding.range_foldMsgPoly`: `foldMsgPoly i` is a linear isomorphism onto
  `Polynomial.degreeLT F (2 ^ i)`.
* `PaperLib.Coding.injective_rsFoldDomain`: the level-`i` domain has `c * 2 ^ i` distinct points.
* `PaperLib.Coding.two_ne_zero_of_isPrimitiveRoot_mul_two_pow`: for `1 ≤ μ` the characteristic
  hypothesis `(2 : F) ≠ 0` of the BaseFold soundness theorems is automatic.
* `PaperLib.Coding.encode_reedSolomonFoldableCode`: the level-`i` encoder evaluates
  `foldMsgPoly i m` on `D_i`.
* `PaperLib.Coding.codeSubmodule_reedSolomonFoldableCode`: the level-`i` code equals
  `PaperLib.Coding.reedSolomon (rsFoldDomain g ω c μ i) (2 ^ i)`.
* `PaperLib.Coding.le_hammingNorm_encode_reedSolomonFoldableCode`,
  `PaperLib.Coding.relDist_reedSolomonFoldableCode`,
  `PaperLib.Coding.three_fourths_reedSolomonFoldableCode`: weight and relative-distance bounds in
  the hypothesis forms used by `PaperLib.Coding.baseFold_soundness` and
  `PaperLib.Coding.baseFold_soundness_three_fourths`.
* `PaperLib.Coding.baseFold_soundness_reedSolomon`,
  `PaperLib.Coding.baseFold_soundness_reedSolomon_three_fourths`: BaseFold soundness for
  Reed–Solomon codes, with the far-from-code hypothesis stated for `PaperLib.Coding.reedSolomon`.

## Non-vacuity

Private witnesses at the end of the file instantiate the joint hypotheses of
`PaperLib.Coding.baseFold_soundness_reedSolomon_three_fourths` over `ZMod 97` with `c = 8`,
`μ = 1`, offset `1`, and root `8`, where the soundness bound `18 / 97 + 1 / 1000` is nontrivial:
an explicit `(3 / 4)`-distance foldable code over a field below the size bound of the
probabilistic construction `PaperLib.Coding.exists_good_foldableCode`.

## References

* H. Zeilberger, B. Chen, and B. Fisch, *BaseFold: Efficient Field-Agnostic Polynomial Commitment
  Schemes from Foldable Codes*, Advances in Cryptology – CRYPTO 2024, Springer.
* E. Ben-Sasson, I. Bentov, Y. Horesh, and M. Riabzev, *Fast Reed–Solomon Interactive Oracle
  Proofs of Proximity*, ICALP 2018, LIPIcs **107**, 14:1–14:17,
  `doi:10.4230/LIPIcs.ICALP.2018.14`.

## Tags

coding theory, Reed–Solomon code, foldable code, FRI, BaseFold, smooth domain
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators ENNReal

namespace PaperLib.Coding

universe u

/-- Evaluation Reed–Solomon linear code on domain `α : ι → F` of degree bound `k`. -/
def reedSolomon {F ι : Type*} [Field F] (α : ι → F) (k : ℕ) : Submodule F (ι → F) where
  carrier := {w | ∃ p : F[X], p.degree < k ∧ (fun j ↦ p.eval (α j)) = w}
  zero_mem' := ⟨0, by simp, by funext j; simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, (Polynomial.degree_add_le p q).trans_lt (max_lt hp hq), by funext j; simp⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, (Polynomial.degree_smul_le c p).trans_lt hp, by funext j; simp⟩

private lemma mem_reedSolomon {F ι : Type*} [Field F] {α : ι → F} {k : ℕ} {w : ι → F} :
    w ∈ reedSolomon α k ↔ ∃ p : F[X], p.degree < k ∧ (fun j ↦ p.eval (α j)) = w := Iff.rfl

private lemma le_hammingNorm_of_mem_reedSolomon {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {α : ι → F} {k : ℕ} {w : ι → F}
    (hinj : Function.Injective α) (hw : w ∈ reedSolomon α k) (hne : w ≠ 0) :
    Fintype.card ι - k + 1 ≤ hammingNorm w := by
  classical
  rcases mem_reedSolomon.mp hw with ⟨p, hp, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h0; subst h0; exact hne (by funext j; simp)
  have hdeg : p.natDegree < k := by
    rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp
  let Z : Finset ι := Finset.univ.filter fun j ↦ p.eval (α j) = 0
  have hZ_sub : Z.image α ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact (Finset.mem_filter.mp hj).2
  have hZ_le : Z.card ≤ p.natDegree := by
    calc Z.card = (Z.image α).card := (Finset.card_image_of_injective Z hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hZ_sub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hsum : hammingNorm (fun j ↦ p.eval (α j)) + Z.card = Fintype.card ι := by
    rw [hammingNorm, ← Finset.card_union_of_disjoint]
    · convert Finset.card_univ
      ext j; by_cases hj : p.eval (α j) = 0 <;> simp [Z, hj]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  have hpos : 0 < hammingNorm (fun j ↦ p.eval (α j)) := hammingNorm_pos_iff.mpr hne
  omega

/-! ### 1. Smooth evaluation domains and folding multipliers -/

section Domain

variable {F : Type u} [Field F]

/-- Level-`i` evaluation domain `j ↦ g ^ (2 ^ (μ - i)) * (ω ^ (2 ^ (μ - i))) ^ j` of size
`c * 2 ^ i`. -/
def rsFoldDomain (g ω : F) (c μ i : ℕ) : Fin (c * 2 ^ i) → F :=
  fun j ↦ g ^ 2 ^ (μ - i) * (ω ^ 2 ^ (μ - i)) ^ (j : ℕ)

/-- Coordinate formula for `rsFoldDomain`. -/
theorem rsFoldDomain_apply (g ω : F) (c μ i : ℕ) (j : Fin (c * 2 ^ i)) :
    rsFoldDomain g ω c μ i j = g ^ 2 ^ (μ - i) * (ω ^ 2 ^ (μ - i)) ^ (j : ℕ) := (rfl)

/-- Level-`i` folding multipliers: the first `c * 2 ^ i` points of the level-`(i + 1)` domain. -/
def rsFoldDiag (g ω : F) (c μ i : ℕ) : Fin (c * 2 ^ i) → F :=
  fun j ↦ g ^ 2 ^ (μ - (i + 1)) * (ω ^ 2 ^ (μ - (i + 1))) ^ (j : ℕ)

/-- Coordinate formula for `rsFoldDiag`. -/
theorem rsFoldDiag_apply (g ω : F) (c μ i : ℕ) (j : Fin (c * 2 ^ i)) :
    rsFoldDiag g ω c μ i j = g ^ 2 ^ (μ - (i + 1)) * (ω ^ 2 ^ (μ - (i + 1))) ^ (j : ℕ) := (rfl)

/-- For `i ≤ μ`, `ω ^ (2 ^ (μ - i))` is a primitive `(c * 2 ^ i)`-th root of unity. -/
theorem isPrimitiveRoot_pow_rsFold {c μ i : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (c * 2 ^ μ))
    (hi : i ≤ μ) : IsPrimitiveRoot (ω ^ 2 ^ (μ - i)) (c * 2 ^ i) := by
  have hcalc : c * 2 ^ μ = 2 ^ (μ - i) * (c * 2 ^ i) := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hi]
  have h := hω.pow_of_dvd (pow_ne_zero (μ - i) two_ne_zero) (Dvd.intro _ hcalc.symm)
  rwa [hcalc, Nat.mul_div_cancel_left _ (by positivity)] at h

/-- For `i ≤ μ` and `g ≠ 0`, the level-`i` domain consists of `c * 2 ^ i` distinct points. -/
theorem injective_rsFoldDomain {c μ i : ℕ} {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (hi : i ≤ μ) :
    Function.Injective (rsFoldDomain g ω c μ i) := by
  intro j₁ j₂ hEq
  have hpow := mul_left_cancel₀ (pow_ne_zero (2 ^ (μ - i)) hg) hEq
  exact Fin.ext ((isPrimitiveRoot_pow_rsFold hω hi).injOn_pow
    (Finset.mem_coe.mpr (Finset.mem_range.mpr j₁.isLt))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr j₂.isLt)) hpow)

/-- Squaring a first-half point of the level-`(i + 1)` domain gives the corresponding level-`i`
point. -/
private lemma rsFold_sq {g ω : F} {μ i : ℕ} (hi : i + 1 ≤ μ) (k : ℕ) :
    (g ^ 2 ^ (μ - (i + 1)) * (ω ^ 2 ^ (μ - (i + 1))) ^ k) ^ 2 =
      g ^ 2 ^ (μ - i) * (ω ^ 2 ^ (μ - i)) ^ k := by
  have h : 2 ^ (μ - i) = 2 ^ (μ - (i + 1)) * 2 := by
    rw [← pow_succ]; congr 1; omega
  rw [h, pow_mul, pow_mul]
  ring

/-- The second half of the level-`(i + 1)` domain is the negation of the first half. -/
private lemma rsFold_neg {c μ i : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (hc : 0 < c)
    (hi : i + 1 ≤ μ) : (ω ^ 2 ^ (μ - (i + 1))) ^ (c * 2 ^ i) = -1 := by
  apply IsPrimitiveRoot.eq_neg_one_of_two_right
  exact (isPrimitiveRoot_pow_rsFold hω hi).pow (by positivity) (by rw [pow_succ, mul_assoc])

/-- A field containing a primitive `(c * 2 ^ μ)`-th root of unity with `c ≠ 0` and `1 ≤ μ` has
characteristic different from `2`. -/
theorem two_ne_zero_of_isPrimitiveRoot_mul_two_pow {c μ : ℕ} [NeZero c] {ω : F}
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (hμ : 1 ≤ μ) : (2 : F) ≠ 0 := by
  intro h2
  exact hω.neZero'.out (by simp [h2, zero_pow (Nat.ne_of_gt hμ)])

end Domain

/-! ### 2. Bit-reversed monomial message polynomials -/

section MessagePolynomial

variable {F : Type u} [Field F]

/-- The bit-reversed monomial message map `(Fin (2 ^ i) → F) →ₗ[F] F[X]`, defined by
`P_0(m) = C (m 0)` and `P_{i + 1}(m) = P_i(m_L)(X ^ 2) + X * P_i(m_R)(X ^ 2)`, where `m_L` and
`m_R` are the halves `splitLeft m` and `splitRight m`. -/
def foldMsgPoly : (i : ℕ) → (Fin (2 ^ i) → F) →ₗ[F] F[X]
  | 0 =>
    { toFun := fun m ↦ C (m 0)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp [Polynomial.smul_eq_C_mul] }
  | i + 1 =>
    { toFun := fun m ↦ expand F 2 (foldMsgPoly i (splitLeft m)) +
        X * expand F 2 (foldMsgPoly i (splitRight m))
      map_add' := fun m₁ m₂ ↦ by
        have hL : splitLeft (m₁ + m₂) = splitLeft m₁ + splitLeft m₂ := rfl
        have hR : splitRight (m₁ + m₂) = splitRight m₁ + splitRight m₂ := rfl
        simp only [hL, hR, map_add, mul_add]
        ring
      map_smul' := fun a m ↦ by
        have hL : splitLeft (a • m) = a • splitLeft m := rfl
        have hR : splitRight (a • m) = a • splitRight m := rfl
        simp only [hL, hR, map_smul, RingHom.id_apply, smul_add, mul_smul_comm] }

/-- Level-`0` formula for `foldMsgPoly`. -/
theorem foldMsgPoly_zero_apply (m : Fin (2 ^ 0) → F) : foldMsgPoly 0 m = C (m 0) := (rfl)

/-- Recursive formula for `foldMsgPoly`. -/
theorem foldMsgPoly_succ_apply (i : ℕ) (m : Fin (2 ^ (i + 1)) → F) :
    foldMsgPoly (i + 1) m = expand F 2 (foldMsgPoly i (splitLeft m)) +
      X * expand F 2 (foldMsgPoly i (splitRight m)) := (rfl)

/-- Evaluation recursion: `P_{i + 1}(m)(x) = P_i(m_L)(x ^ 2) + x * P_i(m_R)(x ^ 2)`. -/
theorem eval_foldMsgPoly_succ (i : ℕ) (m : Fin (2 ^ (i + 1)) → F) (x : F) :
    (foldMsgPoly (i + 1) m).eval x = (foldMsgPoly i (splitLeft m)).eval (x ^ 2) +
      x * (foldMsgPoly i (splitRight m)).eval (x ^ 2) := by
  rw [foldMsgPoly_succ_apply, eval_add, eval_mul, eval_X, expand_eval, expand_eval]

/-- Coefficient recursion: even coefficients of `P_{i + 1}(m)` come from `P_i(m_L)` and odd ones
from `P_i(m_R)`. -/
theorem coeff_foldMsgPoly_succ (i : ℕ) (m : Fin (2 ^ (i + 1)) → F) (n : ℕ) :
    (foldMsgPoly (i + 1) m).coeff n =
      if 2 ∣ n then (foldMsgPoly i (splitLeft m)).coeff (n / 2)
      else (foldMsgPoly i (splitRight m)).coeff (n / 2) := by
  rw [foldMsgPoly_succ_apply, coeff_add, coeff_expand two_pos]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (dvd_mul_right 2 k), ite_eq_left (dvd_mul_right 2 k)]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, coeff_X_mul, coeff_expand two_pos,
        ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, coeff_X_mul,
      coeff_expand two_pos, ite_eq_left (dvd_mul_right 2 k)]
    congr 1
    omega

/-- `foldMsgPoly i m` has degree less than `2 ^ i`. -/
theorem foldMsgPoly_mem_degreeLT :
    ∀ (i : ℕ) (m : Fin (2 ^ i) → F), foldMsgPoly i m ∈ degreeLT F (2 ^ i)
  | 0, m => by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro n hn
    rw [foldMsgPoly_zero_apply, coeff_C, ite_eq_right (by simp only [pow_zero] at hn; omega)]
  | i + 1, m => by
    have hL := mem_degreeLT.mp (foldMsgPoly_mem_degreeLT i (splitLeft m))
    have hR := mem_degreeLT.mp (foldMsgPoly_mem_degreeLT i (splitRight m))
    rw [degree_lt_iff_coeff_zero] at hL hR
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro n hn
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [coeff_foldMsgPoly_succ]
    split_ifs
    · exact hL _ (by omega)
    · exact hR _ (by omega)

/-- `foldMsgPoly i` is injective. -/
theorem foldMsgPoly_injective : ∀ i : ℕ, Function.Injective (foldMsgPoly (F := F) i)
  | 0 => by
    rw [injective_iff_map_eq_zero]
    intro m hm
    rw [foldMsgPoly_zero_apply, C_eq_zero] at hm
    funext j
    have hj : j = 0 := Fin.ext (by have := j.isLt; simp at this ⊢)
    rw [hj, hm, Pi.zero_apply]
  | i + 1 => by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hL : foldMsgPoly i (splitLeft m) = 0 := by
      ext n
      have h := coeff_foldMsgPoly_succ i m (2 * n)
      rw [hm, ite_eq_left (dvd_mul_right 2 n), Nat.mul_div_cancel_left n two_pos] at h
      simpa using h.symm
    have hR : foldMsgPoly i (splitRight m) = 0 := by
      ext n
      have h := coeff_foldMsgPoly_succ i m (2 * n + 1)
      rw [hm, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega] at h
      simpa using h.symm
    have hL0 := (injective_iff_map_eq_zero _).mp (foldMsgPoly_injective i) _ hL
    have hR0 := (injective_iff_map_eq_zero _).mp (foldMsgPoly_injective i) _ hR
    rw [← joinHalves_split m, hL0, hR0, joinHalves_zero]

/-- `foldMsgPoly i` maps `Fin (2 ^ i) → F` onto `Polynomial.degreeLT F (2 ^ i)`. -/
theorem range_foldMsgPoly (i : ℕ) :
    LinearMap.range (foldMsgPoly (F := F) i) = degreeLT F (2 ^ i) := by
  have : FiniteDimensional F (degreeLT F (2 ^ i)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F (2 ^ i)).symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro p ⟨m, rfl⟩
    exact foldMsgPoly_mem_degreeLT i m
  · rw [LinearMap.finrank_range_of_inj (foldMsgPoly_injective i), Module.finrank_fin_fun,
      (degreeLTEquiv F (2 ^ i)).finrank_eq, Module.finrank_fin_fun]

end MessagePolynomial

/-! ### 3. The Reed–Solomon foldable code -/

section FoldableReedSolomon

variable {F : Type u} [Field F]

/-- The **Reed–Solomon foldable code** with base length `c`, depth `μ`, offset `g ≠ 0`, and
primitive `(c * 2 ^ μ)`-th root of unity `ω`: its level-`i` multipliers are
`rsFoldDiag g ω c μ i`, the first half of the level-`(i + 1)` domain. -/
def reedSolomonFoldableCode (c μ : ℕ) [NeZero c] {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) : FoldableCode F c μ where
  diag i := rsFoldDiag g ω c μ i
  diag_ne_zero i j := by
    rw [rsFoldDiag_apply]
    have hω0 := hω.ne_zero (NeZero.ne _)
    positivity

/-- The multipliers of `reedSolomonFoldableCode`. -/
@[simp]
theorem diag_reedSolomonFoldableCode (c μ : ℕ) [NeZero c] {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (i : Fin μ) :
    (reedSolomonFoldableCode c μ hg hω).diag i = rsFoldDiag g ω c μ i := (rfl)

/-- Encoder recursion for any foldable code over a field with `(2 : F) ≠ 0`, recovered from the
folding homomorphism `PaperLib.Coding.FoldableCode.foldCode_encode` at the challenges `0` and
`1`: the two halves of `encode (i + 1) m` are `E_i(m_L) ± diag i ⊙ E_i(m_R)`. -/
private lemma leftCode_rightCode_encode_succ {c μ : ℕ} (fc : FoldableCode F c μ)
    (h2 : (2 : F) ≠ 0) (i : Fin μ) (m : Fin (2 ^ (i.val + 1)) → F) (j : Fin (c * 2 ^ i.val)) :
    FoldableCode.leftCode (fc.encode (i.val + 1) i.isLt m) j =
        fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j +
          fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j ∧
      FoldableCode.rightCode (fc.encode (i.val + 1) i.isLt m) j =
        fc.encode i.val (Nat.le_of_lt i.isLt) (splitLeft m) j -
          fc.diag i j * fc.encode i.val (Nat.le_of_lt i.isLt) (splitRight m) j := by
  have h0 := congrFun (fc.foldCode_encode h2 i 0 m) j
  have h1 := congrFun (fc.foldCode_encode h2 i 1 m) j
  rw [foldMsg_zero] at h0
  rw [foldMsg_one] at h1
  simp only [FoldableCode.foldCode, FoldableCode.evenPart, FoldableCode.oddPart, sub_zero,
    sub_self, one_mul, zero_mul, add_zero, zero_add] at h0 h1
  have ht := fc.diag_ne_zero i j
  rw [← h0, ← h1]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The level-`i` encoder of `reedSolomonFoldableCode` evaluates the bit-reversed message
polynomial `foldMsgPoly i m` on the level-`i` domain `rsFoldDomain g ω c μ i`. -/
theorem encode_reedSolomonFoldableCode {c μ : ℕ} [NeZero c] {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) :
    ∀ (i : ℕ) (hi : i ≤ μ) (m : Fin (2 ^ i) → F),
      (reedSolomonFoldableCode c μ hg hω).encode i hi m =
        fun j ↦ (foldMsgPoly i m).eval (rsFoldDomain g ω c μ i j)
  | 0, _, m => by
    funext j
    rw [FoldableCode.encode_zero, foldMsgPoly_zero_apply, eval_C]
  | i + 1, hi, m => by
    have ih := encode_reedSolomonFoldableCode hg hω i (Nat.le_of_succ_le hi)
    have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_isPrimitiveRoot_mul_two_pow hω (by omega)
    funext idx
    rw [eval_foldMsgPoly_succ, rsFoldDomain_apply]
    by_cases h : (idx : ℕ) < c * 2 ^ i
    · have hLR := (leftCode_rightCode_encode_succ (reedSolomonFoldableCode c μ hg hω) h2
        ⟨i, hi⟩ m ⟨idx, h⟩).1
      simp only [FoldableCode.leftCode, Fin.eta, ih, diag_reedSolomonFoldableCode,
        rsFoldDomain_apply, rsFoldDiag_apply] at hLR
      rw [hLR, rsFold_sq hi]
    · have hlt : (idx : ℕ) - c * 2 ^ i < c * 2 ^ i := by
        have := idx.isLt
        have h' : c * 2 ^ (i + 1) = 2 * (c * 2 ^ i) := by ring
        omega
      have hLR := (leftCode_rightCode_encode_succ (reedSolomonFoldableCode c μ hg hω) h2
        ⟨i, hi⟩ m ⟨(idx : ℕ) - c * 2 ^ i, hlt⟩).2
      have hidx : (⟨c * 2 ^ i + ((idx : ℕ) - c * 2 ^ i), by omega⟩ : Fin (c * 2 ^ (i + 1))) =
          idx := Fin.ext (by simp only; omega)
      simp only [FoldableCode.rightCode, hidx, ih, diag_reedSolomonFoldableCode,
        rsFoldDomain_apply, rsFoldDiag_apply] at hLR
      have hx : g ^ 2 ^ (μ - (i + 1)) * (ω ^ 2 ^ (μ - (i + 1))) ^ (idx : ℕ) =
          -(g ^ 2 ^ (μ - (i + 1)) * (ω ^ 2 ^ (μ - (i + 1))) ^ ((idx : ℕ) - c * 2 ^ i)) := by
        have hval : (idx : ℕ) = c * 2 ^ i + ((idx : ℕ) - c * 2 ^ i) := by omega
        conv_lhs => rw [hval, pow_add, rsFold_neg hω hc hi]
        ring
      rw [hLR, hx, neg_sq, rsFold_sq hi]
      ring

/-- **Reed–Solomon codes are foldable codes**: the level-`i` code of `reedSolomonFoldableCode`
is the Reed–Solomon code of dimension `2 ^ i` on the level-`i` domain. -/
theorem codeSubmodule_reedSolomonFoldableCode {c μ : ℕ} [NeZero c] {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (i : ℕ) (hi : i ≤ μ) :
    (reedSolomonFoldableCode c μ hg hω).codeSubmodule i hi =
      reedSolomon (rsFoldDomain g ω c μ i) (2 ^ i) := by
  ext w
  rw [FoldableCode.mem_codeSubmodule_iff, mem_reedSolomon]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨foldMsgPoly i m, mem_degreeLT.mp (foldMsgPoly_mem_degreeLT i m),
      (encode_reedSolomonFoldableCode hg hω i hi m).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨m, hm⟩ : p ∈ LinearMap.range (foldMsgPoly (F := F) i) := by
      rw [range_foldMsgPoly]
      exact mem_degreeLT.mpr hp
    exact ⟨m, by rw [encode_reedSolomonFoldableCode hg hω i hi m, hm]⟩

/-- Every nonzero level-`i` codeword of `reedSolomonFoldableCode` has Hamming weight at least
`c * 2 ^ i - 2 ^ i + 1`. -/
theorem le_hammingNorm_encode_reedSolomonFoldableCode [DecidableEq F] {c μ : ℕ} [NeZero c]
    {g ω : F} (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (i : ℕ) (hi : i ≤ μ)
    {m : Fin (2 ^ i) → F} (hm : m ≠ 0) :
    c * 2 ^ i - 2 ^ i + 1 ≤ hammingNorm ((reedSolomonFoldableCode c μ hg hω).encode i hi m) := by
  classical
  have hmem : (reedSolomonFoldableCode c μ hg hω).encode i hi m ∈
      reedSolomon (rsFoldDomain g ω c μ i) (2 ^ i) := by
    rw [← codeSubmodule_reedSolomonFoldableCode hg hω i hi]
    exact (FoldableCode.mem_codeSubmodule_iff _ i hi _).mpr ⟨m, rfl⟩
  have hinj := injective_rsFoldDomain hg hω hi
  have hne : (reedSolomonFoldableCode c μ hg hω).encode i hi m ≠ 0 := by
    intro h0
    have hp0 : foldMsgPoly i m = 0 := by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hinj.injOn ?_ ?_
      · refine (mem_degreeLT.mp (foldMsgPoly_mem_degreeLT i m)).trans_le ?_
        rw [Finset.card_univ, Fintype.card_fin]
        exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne c)))
      · intro j _
        have := congrFun h0 j
        rwa [encode_reedSolomonFoldableCode hg hω i hi m] at this
    exact hm ((injective_iff_map_eq_zero _).mp (foldMsgPoly_injective i) m hp0)
  have h := le_hammingNorm_of_mem_reedSolomon hinj hmem hne
  rwa [Fintype.card_fin] at h

/-- Relative-distance hypothesis of `PaperLib.Coding.baseFold_soundness` for
`reedSolomonFoldableCode` with `δ = 1 - 1 / c`. -/
theorem relDist_reedSolomonFoldableCode [DecidableEq F] {c μ : ℕ} [NeZero c] {g ω : F}
    (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) :
    ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      (1 - 1 / (c : ℝ)) * ((c * 2 ^ j : ℕ) : ℝ) ≤
        (hammingNorm ((reedSolomonFoldableCode c μ hg hω).encode j hj m) : ℝ) := by
  intro j hj m hm
  have h := le_hammingNorm_encode_reedSolomonFoldableCode hg hω j hj hm
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hle : 2 ^ j ≤ c * 2 ^ j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne c))
  have hcast : ((c * 2 ^ j - 2 ^ j : ℕ) : ℝ) = (c : ℝ) * 2 ^ j - 2 ^ j := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hlhs : (1 - 1 / (c : ℝ)) * ((c * 2 ^ j : ℕ) : ℝ) = (c : ℝ) * 2 ^ j - 2 ^ j := by
    push_cast
    field_simp
  rw [hlhs]
  calc (c : ℝ) * 2 ^ j - 2 ^ j = ((c * 2 ^ j - 2 ^ j : ℕ) : ℝ) := hcast.symm
    _ ≤ ((c * 2 ^ j - 2 ^ j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    _ ≤ _ := by exact_mod_cast h

/-- For `c ≥ 4`, `reedSolomonFoldableCode` satisfies the `(3 / 4)`-distance hypothesis of
`PaperLib.Coding.baseFold_soundness_three_fourths`. -/
theorem three_fourths_reedSolomonFoldableCode [DecidableEq F] {c μ : ℕ} [NeZero c] (hc : 4 ≤ c)
    {g ω : F} (hg : g ≠ 0) (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) :
    ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm ((reedSolomonFoldableCode c μ hg hω).encode j hj m) := by
  intro j hj m hm
  have h := le_hammingNorm_encode_reedSolomonFoldableCode hg hω j hj hm
  have h4 : 4 * 2 ^ j ≤ c * 2 ^ j := Nat.mul_le_mul_right _ hc
  omega

end FoldableReedSolomon

/-! ### 4. BaseFold soundness for Reed–Solomon codes -/

section BaseFold

/-- **BaseFold soundness for Reed–Solomon codes**: instantiating
`PaperLib.Coding.baseFold_soundness` with `reedSolomonFoldableCode` (relative distance
`δ = 1 - 1 / c`), for any proximity parameter `γ > 0` with `4 * γ ≤ 1 - 1 / c`, if `πTop` is
`> γ`-far from the Reed–Solomon code on `rsFoldDomain g ω c μ μ` of dimension `2 ^ μ`, or is
`≤ γ`-close to the evaluation of `foldMsgPoly μ m*` with `mleEval m* z ≠ v`, then any causal
prover is accepted with probability at most `(3 * μ + ⌊γ * c * 2 ^ μ⌋₊) / |F| + exp(-q * γ)`. -/
public theorem baseFold_soundness_reedSolomon {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ : ℕ} [NeZero c] (q : ℕ) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) {γ : ℝ} (hγ : 0 < γ) (h4γ : 4 * γ ≤ 1 - 1 / (c : ℝ))
    (z : Fin μ → F) (v : F) (πTop : Fin (c * 2 ^ μ) → F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse : γ < relHammingDistSet πTop
        (reedSolomon (rsFoldDomain g ω c μ μ) (2 ^ μ) : Set _) ∨
      ∃ mStar : Fin (2 ^ μ) → F,
        finRelHammingDist πTop (fun j ↦ (foldMsgPoly μ mStar).eval (rsFoldDomain g ω c μ μ j))
          ≤ γ ∧ mleEval mStar z ≠ v) :
    (uniformPMF
      ((Fin μ → F) × ((k : Fin μ) → Fin q →
        Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (Nat.pos_of_ne_zero (NeZero.ne c)) (reedSolomonFoldableCode c μ hg hω)
          z v πTop H Pi p.1 p.2 = true} ≤
      ((3 * μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal (Real.exp (-(q : ℝ) * γ)) := by
  refine baseFold_soundness h2 q (reedSolomonFoldableCode c μ hg hω) hγ h4γ
    (relDist_reedSolomonFoldableCode hg hω) z v πTop H Pi ?_
  rw [codeSubmodule_reedSolomonFoldableCode hg hω μ le_rfl]
  rcases hfalse with h | ⟨mStar, hd, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨mStar, by rwa [encode_reedSolomonFoldableCode hg hω μ le_rfl], hv⟩

/-- **BaseFold soundness for Reed–Solomon codes with blowup `c ≥ 8`**: instantiating
`PaperLib.Coding.baseFold_soundness_three_fourths` with `reedSolomonFoldableCode`, `γ = 1 / 8`,
and `q = 64` fold checks per level, the acceptance probability is at most
`(2 * μ + c * 2 ^ μ) / |F| + 1 / 1000`. -/
public theorem baseFold_soundness_reedSolomon_three_fourths {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {c μ : ℕ} [NeZero c] (hc : 8 ≤ c) {g ω : F} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (c * 2 ^ μ)) (z : Fin μ → F) (v : F) (πTop : Fin (c * 2 ^ μ) → F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse : (1 : ℝ) / 8 < relHammingDistSet πTop
        (reedSolomon (rsFoldDomain g ω c μ μ) (2 ^ μ) : Set _) ∨
      ∃ mStar : Fin (2 ^ μ) → F,
        finRelHammingDist πTop (fun j ↦ (foldMsgPoly μ mStar).eval (rsFoldDomain g ω c μ μ j))
          ≤ (1 : ℝ) / 8 ∧ mleEval mStar z ≠ v) :
    (uniformPMF
      ((Fin μ → F) × ((k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (by omega) (reedSolomonFoldableCode c μ hg hω) z v πTop H Pi p.1 p.2
          = true} ≤
      ((2 * μ + c * 2 ^ μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal ((1 : ℝ) / 1000) := by
  refine baseFold_soundness_three_fourths h2 hc (reedSolomonFoldableCode c μ hg hω)
    (three_fourths_reedSolomonFoldableCode (by omega) hg hω) z v πTop H Pi ?_
  rw [codeSubmodule_reedSolomonFoldableCode hg hω μ le_rfl]
  rcases hfalse with h | ⟨mStar, hd, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨mStar, by rwa [encode_reedSolomonFoldableCode hg hω μ le_rfl], hv⟩

end BaseFold

/-! ### 5. Non-vacuity witness over `ZMod 97` -/

section ConcreteWitness

/-- Local primality fact for `97`, used to synthesize `Field (ZMod 97)` in the concrete witness
below without leaking a global instance. -/
local instance instFactPrimeNinetySeven : Fact (Nat.Prime 97) := ⟨by norm_num⟩

/-- `8` is a primitive `16`-th (`= 8 * 2 ^ 1`) root of unity in `ZMod 97`. -/
private theorem isPrimitiveRoot_eight_zmod_ninetySeven :
    IsPrimitiveRoot (8 : ZMod 97) (8 * 2 ^ 1) := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) ?_
  intro l hl0 hl
  interval_cases l <;> decide

/-- Non-vacuity witness (code hypotheses): the Reed–Solomon foldable code over `ZMod 97` with
`c = 8`, `μ = 1`, offset `1`, and root `8` satisfies the `(3 / 4)`-distance hypothesis of
`PaperLib.Coding.baseFold_soundness_three_fourths`, although `|ZMod 97| = 97` is below the bound
`600 * (μ + 1) ^ 2 = 2400` of `PaperLib.Coding.exists_good_foldableCode`. -/
private theorem three_fourths_reedSolomonFoldableCode_zmod_ninetySeven :
    ∀ (j : ℕ) (hj : j ≤ 1) (m : Fin (2 ^ j) → ZMod 97), m ≠ 0 →
      3 * (8 * 2 ^ j) ≤ 4 * hammingNorm
        ((reedSolomonFoldableCode 8 1 (one_ne_zero (α := ZMod 97))
          isPrimitiveRoot_eight_zmod_ninetySeven).encode j hj m) :=
  three_fourths_reedSolomonFoldableCode (by norm_num) _ _

/-- Non-vacuity witness (prover hypotheses): over `ZMod 97` with `c = 8`, `μ = 1`, offset `1`,
and root `8`, the characteristic hypothesis and the second (`mleEval`-mismatch) disjunct of the
far-or-false hypothesis of `PaperLib.Coding.baseFold_soundness_reedSolomon_three_fourths` hold
jointly: the oracle is the exact encoding of the zero message while the claimed evaluation is
`1`. There the soundness bound `(2 * μ + c * 2 ^ μ) / |F| + 1 / 1000 = 18 / 97 + 1 / 1000` is
below `1`. -/
private theorem hfalse_reedSolomon_zmod_ninetySeven :
    (2 : ZMod 97) ≠ 0 ∧ ∃ (z : Fin 1 → ZMod 97) (v : ZMod 97)
      (πTop : Fin (8 * 2 ^ 1) → ZMod 97) (mStar : Fin (2 ^ 1) → ZMod 97),
        finRelHammingDist πTop
            (fun j ↦ (foldMsgPoly 1 mStar).eval (rsFoldDomain (1 : ZMod 97) 8 8 1 1 j))
          ≤ (1 : ℝ) / 8 ∧ mleEval mStar z ≠ v := by
  refine ⟨by decide, 0, 1,
    fun j ↦ (foldMsgPoly 1 0).eval (rsFoldDomain (1 : ZMod 97) 8 8 1 1 j), 0, ?_, by simp⟩
  rw [finRelHammingDist_eq_div, hammingDist_self]
  norm_num

end ConcreteWitness

end PaperLib.Coding
