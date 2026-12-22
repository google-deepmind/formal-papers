/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Vandermonde
import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy

/-!
# Extended Primitive Binary BCH Codes

This module constructs **extended primitive binary Bose–Chaudhuri–Hocquenghem (BCH) codes**
over arbitrary finite fields of characteristic `2` and establishes their minimum distance and
dimension bounds:

1. **Odd-power syndrome and overall parity-check map**: for a finite `ZMod 2`-algebra field `K`
   and design parameter `t : ℕ`, `CodingTheory.extendedBCHCheck K t` is the `ZMod 2`-linear map
   sending each word `c : K → ZMod 2` to its overall parity `∑ x : K, c x` together with the `t`
   odd-power moments `∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j + 1)` (`0 ≤ j < t`).
2. **Extended primitive binary BCH code**: `CodingTheory.extendedBCHCode K t` is the kernel of
   `CodingTheory.extendedBCHCheck K t` inside `K → ZMod 2`. At `t = 0` it coincides with the single
   parity-check code `TauCeti.singleParityCheckCode (ZMod 2) K`; it is antitone in `t`, and every
   codeword has even Hamming weight (`CodingTheory.isEven_extendedBCHCode`).
3. **Characteristic-2 Frobenius power-sum propagation**: over any commutative ring `K` of
   characteristic `2`, if a finite subset `S : Finset K` satisfies `(S.card : K) = 0` and
   `∑ x ∈ S, x ^ (2 * j + 1) = 0` for all `j < t`, repeated Frobenius squaring propagates
   vanishing to every power sum `∑ x ∈ S, x ^ r = 0` for `0 ≤ r ≤ 2 * t`
   (`CodingTheory.sum_pow_eq_zero_of_odd_pow_eq_zero`).
4. **Vandermonde minimum weight and minimum distance bounds**: every nonzero codeword
   `c ∈ CodingTheory.extendedBCHCode K t` has Hamming weight at least `2 * (t + 1)`
   (`CodingTheory.two_mul_succ_le_hammingNorm_of_mem_extendedBCHCode`), and whenever the code is
   nonzero its minimum Hamming distance is at least `2 * (t + 1)`
   (`CodingTheory.two_mul_succ_le_hammingMinDist_extendedBCHCode`).
5. **Dimension, cardinality, and exact-dimension codes on `Fin (2 ^ m)`**: rank-nullity on
   `CodingTheory.extendedBCHCheck K t` gives
   `Fintype.card K - (1 + t * Module.finrank (ZMod 2) K) ≤ Module.finrank (ZMod 2)
   (CodingTheory.extendedBCHCode K t)` (`CodingTheory.le_finrank_extendedBCHCode`), with equality
   at `t = 1` (`CodingTheory.finrank_extendedBCHCode_one`). Instantiating `K = GaloisField 2 m`,
   reindexing along `Fin (2 ^ m) ≃ GaloisField 2 m`, and passing to a subcode of exact dimension
   yields binary linear codes of length `2 ^ m`, exact dimension `2 ^ m - 1 - m * (d - 1)`, and
   minimum distance at least `2 * d` whenever `1 + m * (d - 1) ≤ 2 ^ m`
   (`CodingTheory.exists_linearCode_fin_pow_two_extendedBCH`).
6. **Concrete examples**: explicit parameter instantiations on `GaloisField 2 3` and `Fin 8`
   (the `[8, 4, ≥ 4]_2` extended binary Hamming / BCH code) and on `GaloisField 2 2` (strict
   inclusion inside the single parity-check code at `t = 1`).

## Main definitions

* `CodingTheory.extendedBCHCheck`: overall parity and `t` odd-power syndrome `ZMod 2`-linear map.
* `CodingTheory.extendedBCHCode`: extended primitive binary BCH code, defined as
  `LinearMap.ker (CodingTheory.extendedBCHCheck K t)`.

## Main results

* **Syndrome API and basic properties**: `CodingTheory.extendedBCHCheck_def`,
  `CodingTheory.extendedBCHCheck_apply`, `CodingTheory.extendedBCHCheck_apply_fst`,
  `CodingTheory.extendedBCHCheck_apply_snd`, `CodingTheory.extendedBCHCode_def`,
  `CodingTheory.mem_extendedBCHCode_iff`, `CodingTheory.extendedBCHCode_zero`,
  `CodingTheory.extendedBCHCode_antitone`, `CodingTheory.isEven_extendedBCHCode`.
* **Frobenius power-sum propagation**: `CodingTheory.sum_pow_eq_zero_of_odd_pow_eq_zero`.
* **Minimum weight and minimum distance**:
  `CodingTheory.two_mul_succ_le_hammingNorm_of_mem_extendedBCHCode`,
  `CodingTheory.two_mul_succ_le_hammingMinDist_extendedBCHCode`.
* **Dimension, cardinality, and exact-dimension codes**: `CodingTheory.le_finrank_extendedBCHCode`,
  `CodingTheory.pow_le_natCard_extendedBCHCode`, `CodingTheory.extendedBCHCode_ne_bot`,
  `CodingTheory.surjective_extendedBCHCheck_one`, `CodingTheory.finrank_extendedBCHCode_one`,
  `CodingTheory.exists_linearCode_fin_pow_two_extendedBCH`.
* **Concrete examples**: `CodingTheory.exists_fintype_extendedBCHCode_galoisField_two_three_one`,
  `CodingTheory.exists_linearCode_fin_eight_extendedBCH`,
  `CodingTheory.exists_fintype_extendedBCHCode_galoisField_two_two_one_ne`.

## References

* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres **2** (1959), 147–156.
* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Information and Control **3** (1960), 68–79, `doi:10.1016/s0019-9958(60)90287-4`.
* R. C. Bose and D. K. Ray-Chaudhuri, *Further results on error correcting binary group codes*,
  Information and Control **3** (1960), no. 3, 279–290, `doi:10.1016/s0019-9958(60)90870-6`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, Chapter 9,
  `doi:10.1016/s0924-6509(08)x7030-8`, ISBN 0-444-85193-3, Zbl 0369.94008.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  Cambridge, 2003, ISBN 978-0-521-78280-7, Zbl 1099.94030.
* Noga Alon, *On bipartite coverings of graphs and multigraphs*, arXiv:2307.16784 (2023) (source
  licensed under CC BY 4.0).

## Tags

BCH code, extended BCH code, binary linear code, characteristic 2, Frobenius, Vandermonde,
Hamming distance
-/

public section

universe u

open scoped BigOperators

namespace CodingTheory

/-! ### 1. Extended BCH parity-check map and code -/

/-- The $\mathbb{F}_2$-linear syndrome map of an extended primitive binary BCH code over a finite
field $K$ over $\mathbb{F}_2$ with design parameter $t \in \mathbb{N}$: it sends each word
$c : K \to \mathbb{F}_2$ to its overall parity $\sum_{x \in K} c(x)$ paired with its first $t$
odd-power moments $\sum_{x \in K} c(x)\, x^{2j + 1} \in K$ ($j \in \mathrm{Fin}\, t$). -/
def extendedBCHCheck (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] (t : ℕ) :
    (K → ZMod 2) →ₗ[ZMod 2] ZMod 2 × (Fin t → K) where
  toFun c :=
    (∑ x : K, c x,
      fun j : Fin t ↦ ∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j.val + 1))
  map_add' c₁ c₂ := by
    ext
    · simp [Finset.sum_add_distrib]
    · simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext
    · simp [Finset.mul_sum]
    · simp [Algebra.smul_def, mul_assoc, Finset.mul_sum]

/-- Definitional formula for the underlying function of `CodingTheory.extendedBCHCheck`. -/
theorem extendedBCHCheck_def (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] (t : ℕ) :
    ⇑(extendedBCHCheck K t) = fun c : K → ZMod 2 ↦
      (∑ x : K, c x,
        fun j : Fin t ↦ ∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j.val + 1)) := by
  rfl

/-- Explicit pair evaluation of `CodingTheory.extendedBCHCheck`. -/
theorem extendedBCHCheck_apply {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    (c : K → ZMod 2) :
    extendedBCHCheck K t c =
      (∑ x : K, c x,
        fun j : Fin t ↦ ∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j.val + 1)) := by
  rfl

@[simp, grind =]
theorem extendedBCHCheck_apply_fst {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    (c : K → ZMod 2) :
    (extendedBCHCheck K t c).1 = ∑ x : K, c x := by
  rfl

@[simp, grind =]
theorem extendedBCHCheck_apply_snd {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    (c : K → ZMod 2) (j : Fin t) :
    (extendedBCHCheck K t c).2 j =
      ∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j.val + 1) := by
  rfl

/-- The extended primitive binary BCH code over a finite field $K$ over $\mathbb{F}_2$ with design
parameter $t \in \mathbb{N}$, defined as the kernel of `CodingTheory.extendedBCHCheck K t`. -/
def extendedBCHCode (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] (t : ℕ) :
    TauCeti.LinearCode (ZMod 2) K :=
  LinearMap.ker (extendedBCHCheck K t)

/-- Definitional characterization of `CodingTheory.extendedBCHCode` as the kernel of
`CodingTheory.extendedBCHCheck`. -/
theorem extendedBCHCode_def (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] (t : ℕ) :
    extendedBCHCode K t = LinearMap.ker (extendedBCHCheck K t) := by
  rfl

/-- Membership characterization for `CodingTheory.extendedBCHCode K t` in terms of overall parity
and the `t` odd-power syndrome equations. -/
theorem mem_extendedBCHCode_iff {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    {c : K → ZMod 2} :
    c ∈ extendedBCHCode K t ↔
      ∑ x : K, c x = 0 ∧
        ∀ j : Fin t, ∑ x : K, algebraMap (ZMod 2) K (c x) * x ^ (2 * j.val + 1) = 0 := by
  rw [extendedBCHCode_def, LinearMap.mem_ker, Prod.ext_iff, funext_iff]
  simp

/-- At $t = 0$, the extended BCH code has only the overall parity-check equation and therefore
coincides with `TauCeti.singleParityCheckCode (ZMod 2) K`. -/
@[simp]
theorem extendedBCHCode_zero (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] :
    extendedBCHCode K 0 = TauCeti.singleParityCheckCode (ZMod 2) K := by
  ext c
  simp [mem_extendedBCHCode_iff, TauCeti.mem_singleParityCheckCode]

/-- Increasing the number of odd-power syndrome constraints $t$ shrinks the extended BCH code. -/
theorem extendedBCHCode_antitone (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] :
    Antitone (extendedBCHCode K) := by
  intro t₁ t₂ ht c hc
  rw [mem_extendedBCHCode_iff] at hc ⊢
  exact ⟨hc.1, fun j ↦ hc.2 ⟨j.val, lt_of_lt_of_le j.isLt ht⟩⟩

/-- Every codeword in `CodingTheory.extendedBCHCode K t` has even Hamming weight. -/
theorem isEven_extendedBCHCode (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] (t : ℕ) :
    TauCeti.BinaryCode.IsEven (extendedBCHCode K t) := by
  rw [TauCeti.BinaryCode.isEven_iff_le_singleParityCheckCode, ← extendedBCHCode_zero]
  exact extendedBCHCode_antitone K (Nat.zero_le t)

/-! ### 2. Characteristic-2 Frobenius power-sum propagation -/

/-- In a commutative ring $K$ of characteristic $2$, if a finite subset $S \subseteq K$ has
$(|S| : K) = 0$ and vanishing odd power sums $\sum_{x \in S} x^{2j + 1} = 0$ for all $0 \le j < t$,
then $\sum_{x \in S} x^r = 0$ for every exponent $0 \le r \le 2t$. -/
theorem sum_pow_eq_zero_of_odd_pow_eq_zero {K : Type u} [CommRing K] [CharP K 2] (S : Finset K)
    {t : ℕ} (h0 : (S.card : K) = 0) (hodd : ∀ j : ℕ, j < t → ∑ x ∈ S, x ^ (2 * j + 1) = 0)
    {r : ℕ} (hr : r ≤ 2 * t) :
    ∑ x ∈ S, x ^ r = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using h0
    · rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
      · have hk_lt : k < 2 * k := by omega
        have hk_le : k ≤ 2 * t := by omega
        have hsum : ∑ x ∈ S, x ^ k = 0 := ih k hk_lt hk_le
        have hsq : (∑ x ∈ S, x ^ k) ^ 2 = ∑ x ∈ S, x ^ (2 * k) := by
          rw [sum_pow_char]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← pow_mul, mul_comm]
        rw [← hsq, hsum, zero_pow (by norm_num)]
      · exact hodd k (by omega)

/-! ### 3. Vandermonde minimum weight and minimum distance bounds -/

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

private lemma sum_support_eq_sum_algebraMap_mul {K : Type u} [CommSemiring K] [Fintype K]
    [Algebra (ZMod 2) K] (c : K → ZMod 2) (g : K → K) :
    ∑ x ∈ Finset.univ.filter (fun x : K ↦ c x ≠ 0), g x =
      ∑ x : K, algebraMap (ZMod 2) K (c x) * g x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [zmod_two_eq_one_of_ne_zero hx, map_one, one_mul]
  · push Not at hx
    simp [hx]

/-- Every nonzero codeword in `CodingTheory.extendedBCHCode K t` has Hamming weight at least
$2(t + 1)$. -/
theorem two_mul_succ_le_hammingNorm_of_mem_extendedBCHCode
    {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ} {c : K → ZMod 2}
    (hc : c ∈ extendedBCHCode K t) (hc0 : c ≠ 0) :
    2 * (t + 1) ≤ hammingNorm c := by
  classical
  have hchar : CharP K 2 :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 2) K)) 2
  have heven : Even (hammingNorm c) :=
    (TauCeti.BinaryCode.isEven_iff.mp (isEven_extendedBCHCode K t)) c hc
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  by_contra hlt
  rcases heven with ⟨w, hw⟩
  have hle : hammingNorm c ≤ 2 * t := by omega
  let S : Finset K := Finset.univ.filter (fun x : K ↦ c x ≠ 0)
  have hScard : S.card = hammingNorm c := rfl
  rw [mem_extendedBCHCode_iff] at hc
  have h0 : (S.card : K) = 0 := by
    have h1 := sum_support_eq_sum_algebraMap_mul c (fun _ ↦ (1 : K))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1, ← map_sum, hc.1, map_zero]
  have hodd : ∀ j : ℕ, j < t → ∑ x ∈ S, x ^ (2 * j + 1) = 0 := by
    intro j hj
    rw [sum_support_eq_sum_algebraMap_mul]
    exact hc.2 ⟨j, hj⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hf_inj : Function.Injective (fun j : Fin S.card ↦ (e j : K)) := by
    intro j₁ j₂ h
    exact e.injective (Subtype.ext h)
  have hpow : ∀ i : Fin S.card,
      (∑ j : Fin S.card, (1 : K) * (e j : K) ^ (i : ℕ)) = 0 := by
    intro i
    have hi : (i : ℕ) ≤ 2 * t := by omega
    have hSi : ∑ x ∈ S, x ^ (i : ℕ) = 0 :=
      sum_pow_eq_zero_of_odd_pow_eq_zero S h0 hodd hi
    simpa only [one_mul, Equiv.sum_comp e (fun x : S ↦ (x : K) ^ (i : ℕ)),
      Finset.sum_coe_sort S (fun x : K ↦ x ^ (i : ℕ))] using hSi
  have hv0 : (fun _ : Fin S.card ↦ (1 : K)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hpow
  have h10 : (1 : K) = 0 := congr_fun hv0 ⟨0, hScard ▸ hpos⟩
  exact one_ne_zero h10

/-- Whenever `CodingTheory.extendedBCHCode K t` is nonzero, its minimum Hamming distance is at
least $2(t + 1)$. -/
theorem two_mul_succ_le_hammingMinDist_extendedBCHCode
    {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    (hC : extendedBCHCode K t ≠ ⊥) :
    2 * (t + 1) ≤ (extendedBCHCode K t : Set (K → ZMod 2)).hammingMinDist := by
  have hC' : (extendedBCHCode K t).toAddSubgroup ≠ ⊥ := by
    intro hbot
    refine hC ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have hx' : x ∈ (⊥ : AddSubgroup (K → ZMod 2)) := hbot ▸ hx
    simpa using hx'
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := (extendedBCHCode K t).toAddSubgroup) hC').mpr
    fun _ hc hc0 ↦ two_mul_succ_le_hammingNorm_of_mem_extendedBCHCode hc hc0

/-! ### 4. Dimension, cardinality, and exact-dimension codes on `Fin (2 ^ m)` -/

private lemma finrank_syndrome_space (K : Type u) [Field K] [Finite K] [Algebra (ZMod 2) K]
    (t : ℕ) :
    Module.finrank (ZMod 2) (ZMod 2 × (Fin t → K)) = 1 + t * Module.finrank (ZMod 2) K := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  simp

/-- Rank-nullity lower bound on the $\mathbb{F}_2$-dimension of `CodingTheory.extendedBCHCode K t`:
at most $1 + t \dim_{\mathbb{F}_2} K$ linear constraints are imposed on $K \to \mathbb{F}_2$. -/
theorem le_finrank_extendedBCHCode (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (t : ℕ) :
    Fintype.card K - (1 + t * Module.finrank (ZMod 2) K) ≤
      Module.finrank (ZMod 2) (extendedBCHCode K t) := by
  have hker := LinearMap.finrank_range_add_finrank_ker (extendedBCHCheck K t)
  rw [← extendedBCHCode_def, Module.finrank_pi] at hker
  have hrange :
      Module.finrank (ZMod 2) (LinearMap.range (extendedBCHCheck K t)) ≤
        1 + t * Module.finrank (ZMod 2) K := by
    simpa only [finrank_syndrome_space K t] using
      Submodule.finrank_le (LinearMap.range (extendedBCHCheck K t))
  omega

/-- Lower bound $2^{|K| - (1 + t \dim_{\mathbb{F}_2} K)}$ on the cardinality of
`CodingTheory.extendedBCHCode K t`. -/
theorem pow_le_natCard_extendedBCHCode (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (t : ℕ) :
    2 ^ (Fintype.card K - (1 + t * Module.finrank (ZMod 2) K)) ≤
      Nat.card (extendedBCHCode K t) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  have hz : Nat.card (ZMod 2) = 2 := by simp
  rw [hz]
  exact Nat.pow_le_pow_right (by norm_num) (le_finrank_extendedBCHCode K t)

/-- Whenever $1 + t \dim_{\mathbb{F}_2} K < |K|$, the extended BCH code is nontrivial
($\ne \bot$). -/
theorem extendedBCHCode_ne_bot {K : Type u} [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : ℕ}
    (hlt : 1 + t * Module.finrank (ZMod 2) K < Fintype.card K) :
    extendedBCHCode K t ≠ ⊥ := by
  intro hbot
  have hdim := le_finrank_extendedBCHCode K t
  rw [hbot, finrank_bot] at hdim
  omega

/-- At $t = 1$, the syndrome map `CodingTheory.extendedBCHCheck K 1` is surjective onto
$\mathbb{F}_2 \times (\mathrm{Fin}\, 1 \to K)$ for every finite field $K$ over $\mathbb{F}_2$. -/
theorem surjective_extendedBCHCheck_one (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] :
    Function.Surjective (extendedBCHCheck K 1) := by
  classical
  rintro ⟨a, f⟩
  let y : K := f ⟨0, Nat.zero_lt_one⟩
  refine ⟨a • Pi.single (0 : K) (1 : ZMod 2) +
    (Pi.single y (1 : ZMod 2) + Pi.single (0 : K) (1 : ZMod 2)), ?_⟩
  have hsingle : ∀ x : K,
      extendedBCHCheck K 1 (Pi.single x (1 : ZMod 2)) = (1, fun _ ↦ x) := by
    intro x
    ext j
    · simp
    · fin_cases j
      simp only [extendedBCHCheck_apply_snd, Fin.zero_eta, Fin.val_zero, mul_zero, zero_add,
        pow_one]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx
        simp [hzx]
      · simp
  rw [map_add, map_smul, map_add, hsingle 0, hsingle y]
  ext j
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]
  · fin_cases j
    simp [y]

/-- At $t = 1$ (the extended binary Hamming code over $K$), `CodingTheory.extendedBCHCode K 1` has
exact $\mathbb{F}_2$-dimension $|K| - (1 + \dim_{\mathbb{F}_2} K)$. -/
theorem finrank_extendedBCHCode_one (K : Type u) [Field K] [Fintype K] [Algebra (ZMod 2) K] :
    Module.finrank (ZMod 2) (extendedBCHCode K 1) =
      Fintype.card K - (1 + Module.finrank (ZMod 2) K) := by
  have hker := LinearMap.finrank_range_add_finrank_ker (extendedBCHCheck K 1)
  rw [← extendedBCHCode_def, Module.finrank_pi,
    LinearMap.range_eq_top.mpr (surjective_extendedBCHCheck_one K), finrank_top,
    finrank_syndrome_space K 1, one_mul] at hker
  omega

private lemma hammingNorm_comp_equiv {ι κ β : Type*} [Fintype ι] [Fintype κ] [Zero β]
    [DecidableEq β] (x : ι → β) (e : κ ≃ ι) :
    hammingNorm (fun j ↦ x (e j)) = hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter]
  exact Equiv.sum_comp e (fun i ↦ if x i ≠ 0 then 1 else 0)

/-- For all integers $m \ge 1$ and $d \ge 1$ with $1 + m(d - 1) \le 2^m$, there exists a binary
linear code $C \le \mathbb{F}_2^{\mathrm{Fin}(2^m)}$ of exact dimension $2^m - 1 - m(d - 1)$,
cardinality $2^{2^m - 1 - m(d - 1)}$, minimum nonzero Hamming weight at least $2d$, and pairwise
Hamming distance at least $2d$ between distinct codewords. -/
theorem exists_linearCode_fin_pow_two_extendedBCH {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hle : 1 + m * (d - 1) ≤ 2 ^ m) :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ m)),
      Module.finrank (ZMod 2) C = 2 ^ m - 1 - m * (d - 1) ∧
      Nat.card C = 2 ^ (2 ^ m - 1 - m * (d - 1)) ∧
      (∀ c ∈ C, c ≠ 0 → 2 * d ≤ hammingNorm c) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * d ≤ hammingDist x y) := by
  have hm0 : m ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 m) := Fintype.ofFinite (GaloisField 2 m)
  have hcard : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 m) = m :=
    GaloisField.finrank 2 hm0
  let e : Fin (2 ^ m) ≃ GaloisField 2 m :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let C₀ : TauCeti.LinearCode (ZMod 2) (Fin (2 ^ m)) :=
    TauCeti.reindex (extendedBCHCode (GaloisField 2 m) (d - 1)) e
  have hdim₀ : 2 ^ m - 1 - m * (d - 1) ≤ Module.finrank (ZMod 2) C₀ := by
    have hdim_bch := le_finrank_extendedBCHCode (GaloisField 2 m) (d - 1)
    rw [hcard, hfinrank, mul_comm (d - 1) m] at hdim_bch
    rw [TauCeti.finrank_reindex]
    refine Nat.le_of_add_le_add_right (b := 1 + m * (d - 1)) ?_
    rw [Nat.sub_sub, Nat.sub_add_cancel hle]
    omega
  obtain ⟨C, hCC₀, hdimC⟩ := TauCeti.exists_subcode_finrank_eq C₀ hdim₀
  have hcardC : Nat.card C = 2 ^ (2 ^ m - 1 - m * (d - 1)) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdimC]
    simp
  have hwt : ∀ c ∈ C, c ≠ 0 → 2 * d ≤ hammingNorm c := by
    intro c hc hc0
    obtain ⟨x, hx, hxe⟩ := TauCeti.mem_reindex.mp (hCC₀ hc)
    have hcx : c = fun j ↦ x (e j) := funext fun j ↦ (hxe j).symm
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hc0 hcx
    have hwx := two_mul_succ_le_hammingNorm_of_mem_extendedBCHCode hx hx0
    rw [hcx, hammingNorm_comp_equiv]
    omega
  refine ⟨C, hdimC, hcardC, hwt, ?_⟩
  intro x hx y hy hxy
  rw [TauCeti.hammingDist_eq_hammingNorm_sub]
  exact hwt (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)

/-! ### 5. Concrete examples -/

/-- Over $\mathbb{F}_{2^3}$ (`GaloisField 2 3`) at $t = 1$, the extended primitive binary BCH code
is an $[8, 4]_2$ code that is nontrivial ($\ne \bot$) and has minimum Hamming distance at least
$4$. -/
theorem exists_fintype_extendedBCHCode_galoisField_two_three_one :
    ∃ (_ : Fintype (GaloisField 2 3)),
      Module.finrank (ZMod 2) (extendedBCHCode (GaloisField 2 3) 1) = 4 ∧
        extendedBCHCode (GaloisField 2 3) 1 ≠ ⊥ ∧
        4 ≤ (extendedBCHCode (GaloisField 2 3) 1 :
          Set (GaloisField 2 3 → ZMod 2)).hammingMinDist := by
  let inst : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  refine ⟨inst, ?_⟩
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by omega)]
    norm_num
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by omega)
  have hdim : Module.finrank (ZMod 2) (extendedBCHCode (GaloisField 2 3) 1) = 4 := by
    rw [finrank_extendedBCHCode_one, hcard, hfr]
  have hne : extendedBCHCode (GaloisField 2 3) 1 ≠ ⊥ :=
    extendedBCHCode_ne_bot (by rw [hcard, hfr]; omega)
  exact ⟨hdim, hne, two_mul_succ_le_hammingMinDist_extendedBCHCode hne⟩

/-- An $[8, 4, \ge 4]_2$ binary linear code on `Fin 8` obtained from
`CodingTheory.exists_linearCode_fin_pow_two_extendedBCH` at $m = 3, d = 2$. -/
theorem exists_linearCode_fin_eight_extendedBCH :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 8),
      Module.finrank (ZMod 2) C = 4 ∧
      Nat.card C = 16 ∧
      (∀ c ∈ C, c ≠ 0 → 4 ≤ hammingNorm c) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ hammingDist x y) := by
  simpa using exists_linearCode_fin_pow_two_extendedBCH (m := 3) (d := 2) (by omega) (by omega)
    (by omega)

/-- Over $\mathbb{F}_{2^2}$ (`GaloisField 2 2`), adding the first odd-power syndrome constraint
($t = 1$) strictly separates `extendedBCHCode (GaloisField 2 2) 1` from the single parity-check
code ($t = 0$), because the weight-$2$ indicator of $\{0, 1\}$ has even parity but nonzero first
moment. -/
theorem exists_fintype_extendedBCHCode_galoisField_two_two_one_ne :
    ∃ (_ : Fintype (GaloisField 2 2)),
      extendedBCHCode (GaloisField 2 2) 1 ≠
        TauCeti.singleParityCheckCode (ZMod 2) (GaloisField 2 2) := by
  classical
  let inst : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨inst, ?_⟩
  intro heq
  let pair : Finset (GaloisField 2 2) := {0, 1}
  let w : GaloisField 2 2 → ZMod 2 := fun x ↦ if x ∈ pair then 1 else 0
  have hsupp : Finset.univ.filter (fun x : GaloisField 2 2 ↦ w x ≠ 0) = pair := by
    ext x
    simp [w]
  have hw_spc : w ∈ TauCeti.singleParityCheckCode (ZMod 2) (GaloisField 2 2) := by
    rw [TauCeti.mem_singleParityCheckCode]
    have hsum : ∑ x : GaloisField 2 2, w x = ∑ _ ∈ pair, (1 : ZMod 2) := by
      simp [w]
    rw [hsum, Finset.sum_pair (zero_ne_one : (0 : GaloisField 2 2) ≠ 1)]
    decide
  have hw_bch : w ∈ extendedBCHCode (GaloisField 2 2) 1 := heq ▸ hw_spc
  have hsynd := (mem_extendedBCHCode_iff.mp hw_bch).2 ⟨0, Nat.zero_lt_one⟩
  rw [← sum_support_eq_sum_algebraMap_mul, hsupp,
    Finset.sum_pair (zero_ne_one : (0 : GaloisField 2 2) ≠ 1)] at hsynd
  simp at hsynd

end CodingTheory
