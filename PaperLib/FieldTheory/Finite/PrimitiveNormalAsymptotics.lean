module

public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure

import PaperLib.FieldTheory.Finite.CyclotomicFactorization
import PaperLib.FieldTheory.Finite.PrimitiveNormalSieve
import Mathlib.Tactic.IntervalCases

/-!
# Asymptotic and Cutoff Criteria for Primitive Normal Elements over Finite Fields

This module proves the quantitative asymptotic and cutoff regimes of the Lenstra--Schoof and
Cohen--Huczynska sieve arguments for simultaneous `(Nat.card E - 1)`-free (primitive) and
`(X ^ Module.finrank F E - 1)`-free (normal) elements in finite field extensions `E / F`,
completely under standard Lean axioms.

## Main declarations

* `PaperLib.FiniteField.nCut`: computable extension-degree cutoff function for base fields of size
  `q ≤ 24`.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_card_gt`: existence for all extensions with
  `10 ^ 22 < Nat.card E` via fifth-power divisor bounds.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_base_card_ge_25`: existence for
  `25 ≤ Nat.card F`, `3 ≤ Module.finrank F E`, and `Nat.card E ≤ 10 ^ 22` via the
  empty-complement polynomial sieve.
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_small_base_large_finrank`: existence for
  `Nat.card F ≤ 24`, `nCut (Nat.card F) ≤ Module.finrank F E`, and `Nat.card E ≤ 10 ^ 22` via the
  three-prime multiplicative sieve.

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField

universe u v

/-! ### 1. Extension-Degree Cutoff Function -/

section Cutoff

/-- Computable extension-degree cutoff `nCut q` above which the three-prime Cohen--Huczynska sieve
establishes the existence of a simultaneous primitive normal element over `\mathbb{F}_q`. -/
@[expose] def nCut (q : ℕ) : ℕ :=
  match q with
  | 2 => 41 | 3 => 26 | 4 => 21 | 5 => 17 | 7 => 14 | 8 => 13 | 9 => 13
  | 11 => 12 | 13 => 11 | 16 => 10 | 17 => 10 | 19 => 9 | 23 => 8 | _ => 0

/-- Definitional unfolding of `PaperLib.FiniteField.nCut`. -/
theorem nCut_def (q : ℕ) :
    nCut q =
      match q with
      | 2 => 41 | 3 => 26 | 4 => 21 | 5 => 17 | 7 => 14 | 8 => 13 | 9 => 13
      | 11 => 12 | 13 => 11 | 16 => 10 | 17 => 10 | 19 => 9 | 23 => 8 | _ => 0 := by
  rfl

@[simp] theorem nCut_two : nCut 2 = 41 := by rfl

@[simp] theorem nCut_three : nCut 3 = 26 := by rfl

@[simp] theorem nCut_four : nCut 4 = 21 := by rfl

@[simp] theorem nCut_five : nCut 5 = 17 := by rfl

@[simp] theorem nCut_seven : nCut 7 = 14 := by rfl

@[simp] theorem nCut_eight : nCut 8 = 13 := by rfl

@[simp] theorem nCut_nine : nCut 9 = 13 := by rfl

@[simp] theorem nCut_eleven : nCut 11 = 12 := by rfl

@[simp] theorem nCut_thirteen : nCut 13 = 11 := by rfl

@[simp] theorem nCut_sixteen : nCut 16 = 10 := by rfl

@[simp] theorem nCut_seventeen : nCut 17 = 10 := by rfl

@[simp] theorem nCut_nineteen : nCut 19 = 9 := by rfl

@[simp] theorem nCut_twentyThree : nCut 23 = 8 := by rfl

end Cutoff

/-! ### 2. Private Prime-List and Divisor-Bound Helpers -/

section Helpers

private def primes18 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma primes18_length : primes18.length = 18 := by decide

private lemma primes18_le_61 (i : ℕ) (hi : i < 18) :
    primes18[i]'(by rw [primes18_length]; exact hi) ≤ 61 :=
  (by decide : ∀ j : Fin 18, primes18[j.val] ≤ 61) ⟨i, hi⟩

private lemma mem_primes18_of_prime_le_61 :
    ∀ x ∈ Finset.range 62, Nat.Prime x → x ∈ primes18 := by decide

private lemma primes18_pairwise_lt : primes18.Pairwise (· < ·) := by decide

private lemma primes18_gap_not_prime (j : Fin 17) (m : ℕ)
    (hm1 : primes18[j.val]'(by rw [primes18_length]; omega) < m)
    (hm2 : m < primes18[j.val + 1]'(by rw [primes18_length]; omega)) : ¬ Nat.Prime m := by
  intro hm_pr
  have hm62 : m < 62 :=
    Nat.lt_succ_of_le (lt_of_lt_of_le hm2 (primes18_le_61 (j.val + 1) (by omega))).le
  obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem
    (mem_primes18_of_prime_le_61 m (Finset.mem_range.mpr hm62) hm_pr)
  rw [← hreq] at hm1 hm2
  have hpw := List.pairwise_iff_getElem.mp primes18_pairwise_lt
  have hjr : j.val < r := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have := hpw r j.val hr (by rw [primes18_length]; omega) hlt; omega
  have hrj1 : r < j.val + 1 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h | hlt
    · have heq : primes18[j.val + 1]'(by rw [primes18_length]; omega) = primes18[r]'hr := by congr 1
      rw [← heq] at hm2; exact Nat.lt_irrefl _ hm2
    · have := hpw (j.val + 1) r (by rw [primes18_length]; omega) hr hlt; omega
  omega

private def primes3To16 : List ℕ := (primes18.drop 3).take 14

private lemma primes3To16_length : primes3To16.length = 14 := by decide

private lemma primes3To16_pos : ∀ x ∈ primes3To16, 0 < x := by decide

private lemma primes3To16_getElem (k : ℕ) (hk : k < 14) :
    primes3To16[k]'(by rw [primes3To16_length]; exact hk) =
      primes18[3 + k]'(by rw [primes18_length]; omega) := by
  simp only [primes3To16, List.getElem_take, List.getElem_drop]

private lemma sorted_primes_ge_primes18 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hnd : L.Nodup) (hprime : ∀ p ∈ L, Nat.Prime p) (offset : ℕ) (hoff : offset < 18)
    (hlb : ∀ p ∈ L, primes18[offset]'(by rw [primes18_length]; exact hoff) ≤ p) :
    ∀ i : ℕ, ∀ hi : i < L.length, ∀ hoi : offset + i < 18,
      primes18[offset + i]'(by rw [primes18_length]; exact hoi) ≤ L[i] := by
  intro i
  induction i with
  | zero => intro hi _; exact hlb L[0] (List.getElem_mem hi)
  | succ i ih =>
    intro hi hoi
    have hi' : i < L.length := Nat.lt_of_succ_lt hi
    have hoi' : offset + i < 18 := Nat.lt_of_succ_lt hoi
    have hle := List.pairwise_iff_getElem.mp hsort i (i + 1) hi' hi (Nat.lt_succ_self i)
    have hne : L[i] ≠ L[i + 1] := fun h ↦ absurd (hnd.getElem_inj_iff.mp h) (by omega)
    have hm1 : primes18[offset + i]'(by rw [primes18_length]; exact hoi') < L[i + 1] :=
      lt_of_le_of_lt (ih hi' hoi') (lt_of_le_of_ne hle hne)
    by_contra hnot; push Not at hnot
    exact primes18_gap_not_prime ⟨offset + i, by omega⟩ L[i + 1] hm1 hnot
      (hprime L[i + 1] (List.getElem_mem hi))

private lemma list_prod_take_le_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) (k : ℕ) :
    (L.take k).prod ≤ L.prod := by
  have hsplit : L.prod = (L.take k).prod * (L.drop k).prod := by
    conv_lhs => rw [← List.take_append_drop k L]; rw [List.prod_append]
  have hdrop : 1 ≤ (L.drop k).prod := Nat.one_le_iff_ne_zero.mpr <|
    List.prod_ne_zero fun h0 ↦ (hpos 0 (List.mem_of_mem_drop h0)).ne' rfl
  rw [hsplit]
  exact Nat.le_mul_of_pos_right _ hdrop

private lemma list_prod_le_prod_of_forall {L₁ L₂ : List ℕ} (hlen : L₁.length = L₂.length)
    (hle : ∀ i : ℕ, ∀ h₁ : i < L₁.length, ∀ h₂ : i < L₂.length, L₁[i] ≤ L₂[i]) :
    L₁.prod ≤ L₂.prod := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons a l₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.prod_cons, List.prod_cons]
      exact Nat.mul_le_mul (hle 0 (by simp) (by simp))
        (ih hlen fun i h₁ h₂ ↦ hle (i + 1) (by simp [h₁]) (by simp [h₂]))

private lemma list_sum_inv_le_of_forall {L₁ L₂ : List ℕ} (hlen : L₂.length ≤ L₁.length)
    (hpos₁ : ∀ x ∈ L₁, 0 < x)
    (hle : ∀ i : ℕ, ∀ h₁ : i < L₁.length, ∀ h₂ : i < L₂.length, L₁[i] ≤ L₂[i]) :
    (L₂.map fun x : ℕ ↦ (x : ℝ)⁻¹).sum ≤ (L₁.map fun x : ℕ ↦ (x : ℝ)⁻¹).sum := by
  induction L₂ generalizing L₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun x hx ↦ by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; positivity
  | cons b l₂ ih =>
    cases L₁ with
    | nil => simp at hlen
    | cons a l₁ =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hinv : (b : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ :=
        inv_anti₀ (by exact_mod_cast hpos₁ a (by simp))
          (by exact_mod_cast hle 0 (by simp) (by simp))
      exact add_le_add hinv (ih hlen (fun x hx ↦ hpos₁ x (by simp [hx]))
        fun i h₁ h₂ ↦ hle (i + 1) (by simp [h₁]) (by simp [h₂]))

private lemma card_primeFactors_lt_of_lt_prod {N offset k : ℕ} (hN : 1 ≤ N)
    (hok : offset + k ≤ 18)
    (hlb : ∀ p ∈ N.primeFactors,
      ∀ hoff : offset < 18, primes18[offset]'(by rw [primes18_length]; exact hoff) ≤ p)
    (hprod : N < ((primes18.drop offset).take k).prod) :
    N.primeFactors.card < k := by
  by_contra hle; push Not at hle
  by_cases hk0 : k = 0
  · subst hk0; simp only [List.take_zero, List.prod_nil] at hprod; omega
  have hoff : offset < 18 := by omega
  let L := N.primeFactors.sort (· ≤ ·)
  have hL_len : L.length = N.primeFactors.card := Finset.length_sort _
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ N.primeFactors := fun p ↦ Finset.mem_sort _
  have hL_pr : ∀ p ∈ L, Nat.Prime p := fun p hp ↦ Nat.prime_of_mem_primeFactors ((hL_mem p).mp hp)
  have hL_sort : L.Pairwise (· ≤ ·) := N.primeFactors.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := N.primeFactors.sort_nodup (· ≤ ·)
  let R := (primes18.drop offset).take k
  have hR_len : R.length = k := by rw [List.length_take, List.length_drop, primes18_length]; omega
  have hprod_le : R.prod ≤ (L.take k).prod := by
    refine list_prod_le_prod_of_forall (by rw [hR_len, List.length_take]; omega) fun i h₁ h₂ ↦ ?_
    have _hi_k : i < k := by omega
    have hgetR : R[i] = primes18[offset + i]'(by rw [primes18_length]; omega) := by
      simp [R, List.getElem_take, List.getElem_drop]
    have hgetL : (L.take k)[i] = L[i]'(by omega) := List.getElem_take
    rw [hgetR, hgetL]
    exact sorted_primes_ge_primes18 hL_sort hL_nodup hL_pr offset hoff
      (fun p hp ↦ hlb p ((hL_mem p).mp hp) hoff) i (by omega) (by omega)
  have hL_prod : L.prod = ∏ p ∈ N.primeFactors, p := by
    have hto : L.toFinset = N.primeFactors := by ext p; simp [List.mem_toFinset, hL_mem]
    rw [← List.map_id L, ← List.prod_toFinset id hL_nodup, hto]; rfl
  have htake_le_N : (L.take k).prod ≤ N :=
    (list_prod_take_le_of_pos (fun p hp ↦ (hL_pr p hp).pos) k).trans
      (hL_prod ▸ Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  change N < R.prod at hprod
  omega

private lemma card_primeFactors_le_seventeen {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 22) :
    N.primeFactors.card ≤ 17 := by
  have hprod18 : 10 ^ 22 < ((primes18.drop 0).take 18).prod := by norm_num [primes18]
  have hlt := card_primeFactors_lt_of_lt_prod hN1 (by decide : 0 + 18 ≤ 18)
    (fun p hp _ ↦ (Nat.prime_of_mem_primeFactors hp).two_le) (lt_of_le_of_lt hN hprod18)
  omega

private lemma not_isPrimePow_of_primes {n p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) (hd₁ : p₁ ∣ n) (hd₂ : p₂ ∣ n) : ¬ IsPrimePow n := by
  rintro hpp; rw [isPrimePow_nat_iff] at hpp; obtain ⟨p, _, hp, _, rfl⟩ := hpp
  exact hne (((Nat.prime_dvd_prime_iff_eq hp₁ hp).mp (hp₁.dvd_of_dvd_pow hd₁)).trans
    ((Nat.prime_dvd_prime_iff_eq hp₂ hp).mp (hp₂.dvd_of_dvd_pow hd₂)).symm)

private lemma sqfreeDivCount_pow_five_le_180000 {t : ℕ} (ht : 1 ≤ t) :
    ((t.divisors.filter Squarefree).card : ℝ) ^ 5 ≤ 180000 * (t : ℝ) := by
  have h32 : ∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p ≤ 180000 := by
    have hset : Nat.primesLE 32 = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} := by decide
    rw [hset]; norm_num
  exact_mod_cast (PaperLib.Nat.sqfreeDivCount_pow_five_le ht).trans
    (mul_le_mul_of_nonneg_right h32 (Nat.cast_nonneg t))

private lemma polySqfreeDivCount_pow_five_le_262144
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hn : 1 ≤ Module.finrank F E) :
    ((@Finset.filter F[X] Squarefree (Classical.decPred _)
      (X ^ Module.finrank F E - 1 : F[X]).monicDivisors).card : ℝ) ^ 5 ≤
        262144 * (Nat.card E : ℝ) := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  have hpoly : (by classical exact
      (((X ^ Module.finrank F E - 1 : F[X]).monicDivisors.filter Squarefree).card : ℚ) ^ 5) ≤
      PaperLib.Polynomial.polyDivisorBoundFive (Nat.card F) *
        (Nat.card F : ℚ) ^ (X ^ Module.finrank F E - 1 : F[X]).natDegree :=
    PaperLib.Polynomial.polySqfreeDivCount_pow_five_le hn dvd_rfl
  have hdeg : (X ^ Module.finrank F E - 1 : F[X]).natDegree = Module.finrank F E := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)
  rw [hdeg, ← Nat.cast_pow (Nat.card F) (Module.finrank F E),
    ← Module.natCard_eq_pow_finrank (K := F) (V := E)] at hpoly
  have hq := hpoly.trans (mul_le_mul_of_nonneg_right
    (PaperLib.Polynomial.polyDivisorBoundFive_le Finite.one_lt_card) (Nat.cast_nonneg _))
  have hreal : (by classical exact
      (((X ^ Module.finrank F E - 1 : F[X]).monicDivisors.filter Squarefree).card : ℝ) ^ 5) ≤
      262144 * (Nat.card E : ℝ) := by exact_mod_cast hq
  convert hreal using 4

private lemma one_le_card_monicDivisors_filter_squarefree
    {F : Type u} [Field F] {g : F[X]} (hg : g ≠ 0) :
    1 ≤ (@Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors).card := by
  have hcard : (by classical exact (g.monicDivisors.filter Squarefree).card) =
      2 ^ (PaperLib.Polynomial.monicIrredFactors g).card :=
    PaperLib.Polynomial.card_monicDivisors_filter_squarefree hg
  have h1 : 1 ≤ 2 ^ (PaperLib.Polynomial.monicIrredFactors g).card := Nat.one_le_two_pow
  rw [← hcard] at h1
  convert h1 using 2

end Helpers

/-! ### 3. Large-Field Bound (`|E| > 10 ^ 22`) -/

section LargeCard

/-- **Large-Field Primitive Normal Existence**: for any finite field extension `E / F` with
`1 ≤ Module.finrank F E` and `10 ^ 22 < Nat.card E`, there exists an element `α : E` that is
simultaneously `(Nat.card E - 1)`-free and `(X ^ Module.finrank F E - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_card_gt
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hn : 1 ≤ Module.finrank F E) (hcard : 10 ^ 22 < Nat.card E) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  set e : ℕ := Nat.card E - 1
  set g : F[X] := X ^ Module.finrank F E - 1
  have he_pos : 1 ≤ e := by omega
  have hg0 : g ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
  have hg1 : 0 < g.natDegree := by
    have hdeg : g.natDegree = Module.finrank F E := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)
    omega
  refine exists_isMFree_and_isGFree_of_bound (e := e) dvd_rfl (g := g) dvd_rfl hg1 ?_
  set We : ℝ := ((e.divisors.filter Squarefree).card : ℝ)
  set Wg : ℝ := ((@Finset.filter F[X] Squarefree (Classical.decPred _) g.monicDivisors).card : ℝ)
  have hWe_ge1 : 1 ≤ We := by
    dsimp only [We]
    rw [← Nat.cast_one, Nat.cast_le, PaperLib.Nat.card_divisors_filter_squarefree he_pos]
    exact Nat.one_le_two_pow
  have hWg_ge1 : 1 ≤ Wg := by
    dsimp only [Wg]; exact_mod_cast one_le_card_monicDivisors_filter_squarefree hg0
  have hWe5 : We ^ 5 ≤ 180000 * (Nat.card E : ℝ) :=
    (sqfreeDivCount_pow_five_le_180000 he_pos).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (Nat.card E) 1) (by norm_num))
  have hWg5 : Wg ^ 5 ≤ 262144 * (Nat.card E : ℝ) := polySqfreeDivCount_pow_five_le_262144 F E hn
  have hE_pos : (0 : ℝ) < Nat.card E := Nat.cast_pos.mpr Nat.card_pos
  have hE_gt : (10 ^ 22 : ℝ) < (Nat.card E : ℝ) := by exact_mod_cast hcard
  have hconst : ((180000 : ℝ) * 262144) ^ 2 < (10 ^ 22 : ℝ) := by norm_num
  have hpow10 : (We * Wg) ^ 10 < (Real.sqrt (Nat.card E)) ^ 10 := by
    have hmul5 : We ^ 5 * Wg ^ 5 ≤ (180000 * 262144) * (Nat.card E : ℝ) ^ 2 := by
      calc We ^ 5 * Wg ^ 5 ≤ (180000 * (Nat.card E : ℝ)) * (262144 * (Nat.card E : ℝ)) :=
            mul_le_mul hWe5 hWg5 (by positivity) (by positivity)
        _ = (180000 * 262144) * (Nat.card E : ℝ) ^ 2 := by ring
    have h10_le : (We * Wg) ^ 10 ≤ ((180000 : ℝ) * 262144) ^ 2 * (Nat.card E : ℝ) ^ 4 := by
      rw [show (We * Wg) ^ 10 = (We ^ 5 * Wg ^ 5) ^ 2 by ring]
      calc (We ^ 5 * Wg ^ 5) ^ 2 ≤ ((180000 * 262144) * (Nat.card E : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul5 2
        _ = ((180000 : ℝ) * 262144) ^ 2 * (Nat.card E : ℝ) ^ 4 := by ring
    have hlt_pow : ((180000 : ℝ) * 262144) ^ 2 * (Nat.card E : ℝ) ^ 4 < (Nat.card E : ℝ) ^ 5 := by
      calc ((180000 : ℝ) * 262144) ^ 2 * (Nat.card E : ℝ) ^ 4
            < (10 ^ 22 : ℝ) * (Nat.card E : ℝ) ^ 4 := mul_lt_mul_of_pos_right hconst (by positivity)
        _ < (Nat.card E : ℝ) * (Nat.card E : ℝ) ^ 4 := mul_lt_mul_of_pos_right hE_gt (by positivity)
        _ = (Nat.card E : ℝ) ^ 5 := by ring
    have hsqrt10 : (Real.sqrt (Nat.card E)) ^ 10 = (Nat.card E : ℝ) ^ 5 := by
      rw [show (Real.sqrt (Nat.card E)) ^ 10 = ((Real.sqrt (Nat.card E)) ^ 2) ^ 5 by ring,
        Real.sq_sqrt hE_pos.le]
    linarith [h10_le, hlt_pow, hsqrt10]
  have hsub_le : (We - 1) * (Wg - 1) ≤ We * Wg :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact hsub_le.trans_lt (lt_of_pow_lt_pow_left₀ 10 (Real.sqrt_nonneg _) hpow10)

end LargeCard

/-! ### 4. Large-Base Regime (`25 ≤ |F|`, `3 ≤ [E : F]`, `|E| ≤ 10 ^ 22`) -/

section LargeBase

private lemma monicIrredFactors_X_pow_sub_one_bounds
    (F : Type u) [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    let G := PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])
    let q := Nat.card F
    (∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)) ≤ (n : ℝ) ∧
      1 - (n : ℝ) / (q : ℝ) ≤ 1 - ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹ := by
  classical
  intro G q
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
  have hG_cop : (G : Set F[X]).Pairwise IsCoprime := by
    intro f₁ hf₁ f₂ hf₂ hne
    have h1 := PaperLib.Polynomial.mem_monicIrredFactors.mp hf₁
    have h2 := PaperLib.Polynomial.mem_monicIrredFactors.mp hf₂
    rcases h1.2.2.1.isCoprime_or_dvd f₂ with hcop | hdvd
    · exact hcop
    · exact False.elim <| hne (Polynomial.eq_of_monic_of_associated h1.2.1 h2.2.1
        (h1.2.2.1.associated_of_dvd h2.2.2.1 hdvd))
  have hprod_dvd : ∏ h ∈ G, h ∣ X ^ n - 1 :=
    Finset.prod_dvd_of_coprime hG_cop fun h hh ↦
      (PaperLib.Polynomial.mem_monicIrredFactors.mp hh).2.2.2
  have hdeg_sum : ∑ h ∈ G, h.natDegree ≤ n := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hXn0
    have hXn_deg : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
    rwa [Polynomial.natDegree_prod_of_monic _ _ fun h hh ↦
      (PaperLib.Polynomial.mem_monicIrredFactors.mp hh).2.1, hXn_deg] at hle
  have hG_card : G.card ≤ n :=
    (calc G.card = ∑ _ ∈ G, 1 := by simp
      _ ≤ ∑ h ∈ G, h.natDegree := Finset.sum_le_sum fun h hh ↦
        (PaperLib.Polynomial.mem_monicIrredFactors.mp hh).2.2.1.natDegree_pos).trans hdeg_sum
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.card_pos (α := F))
  have hq_pos : (0 : ℝ) < q := by linarith
  have hinv_le : ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹ ≤ (n : ℝ) / (q : ℝ) := by
    calc ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹
          ≤ ∑ _ ∈ G, (q : ℝ)⁻¹ := Finset.sum_le_sum fun h hh ↦ inv_anti₀ hq_pos <| by
            simpa using pow_le_pow_right₀ hq1
              (PaperLib.Polynomial.mem_monicIrredFactors.mp hh).2.2.1.natDegree_pos
      _ = (G.card : ℝ) * (q : ℝ)⁻¹ := by simp
      _ ≤ (n : ℝ) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG_card) (inv_nonneg.mpr hq_pos.le)
      _ = (n : ℝ) / (q : ℝ) := (div_eq_mul_inv (n : ℝ) (q : ℝ)).symm
  have hSG_le : ∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹) ≤ (n : ℝ) := by
    calc ∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)
          ≤ ∑ _ ∈ G, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ sub_le_self 1 (by positivity)
      _ = (G.card : ℝ) := by simp
      _ ≤ (n : ℝ) := by exact_mod_cast hG_card
  exact ⟨hSG_le, sub_le_sub_left hinv_le 1⟩

private lemma sieve_empty_large_q_step {n nMax nMin q qMin : ℕ} {A : ℝ}
    (hn3 : 3 ≤ n) (hnMax : n ≤ nMax) (hnMin : nMin ≤ n) (hqMin : qMin ≤ q)
    (hnq : nMax < qMin) (hq25 : 25 ≤ qMin) (hA1 : 1 ≤ A) (hA5 : A ^ 5 ≤ 180000 * ((q : ℝ) ^ n))
    (hcheck : nMax ^ 10 * 180000 ^ 2 * 15625 ^ 10 * qMin ^ 10 <
      (qMin - nMax) ^ 10 * 15624 ^ 10 * (qMin ^ nMin) ^ 3) :
    (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) <
      (1 - (n : ℝ) / (q : ℝ)) * (((q : ℝ) ^ n) - 1) := by
  have hqMin_pos : (0 : ℝ) < qMin := by exact_mod_cast (by omega : 0 < qMin)
  have hqn_ge : (15625 : ℝ) ≤ (q : ℝ) ^ n := by
    have hnat : 15625 ≤ q ^ n := by
      simpa using (Nat.pow_le_pow_right (by decide : 1 ≤ 25) hn3).trans
        (Nat.pow_le_pow_left (by omega : 25 ≤ q) n)
    exact_mod_cast hnat
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by linarith
  have hdelta_ge : 1 - (nMax : ℝ) / (qMin : ℝ) ≤ 1 - (n : ℝ) / (q : ℝ) := by
    have hdiv : (n : ℝ) / (q : ℝ) ≤ (nMax : ℝ) / (qMin : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hnMax) hqMin_pos (by exact_mod_cast hqMin)
    linarith
  have hdelta_pos : 0 < 1 - (nMax : ℝ) / (qMin : ℝ) := by
    rw [sub_pos, div_lt_one hqMin_pos]; exact_mod_cast hnq
  have hcheck_real : (nMax : ℝ) ^ 10 * 180000 ^ 2 * (15625 ^ 10 * (qMin : ℝ) ^ 10) <
      ((qMin : ℝ) - (nMax : ℝ)) ^ 10 * 15624 ^ 10 * ((qMin : ℝ) ^ nMin) ^ 3 := by
    have hcast : (nMax ^ 10 * 180000 ^ 2 * 15625 ^ 10 * qMin ^ 10 : ℝ) <
        (((qMin - nMax : ℕ) : ℝ) ^ 10 * 15624 ^ 10 * ((qMin ^ nMin) ^ 3 : ℕ)) := by
      exact_mod_cast hcheck
    rw [Nat.cast_sub hnq.le] at hcast; push_cast at hcast; simpa only [mul_assoc] using hcast
  have hq_pow_ge : ((qMin : ℝ) ^ nMin) ^ 3 ≤ ((q : ℝ) ^ n) ^ 3 := by
    have h1 : qMin ^ nMin ≤ q ^ n :=
      (Nat.pow_le_pow_right (by omega : 1 ≤ qMin) hnMin).trans (Nat.pow_le_pow_left hqMin n)
    exact_mod_cast Nat.pow_le_pow_left h1 3
  have hpow10 : ((nMax : ℝ) * A * Real.sqrt ((q : ℝ) ^ n)) ^ 10 <
      ((1 - (nMax : ℝ) / (qMin : ℝ)) * ((15624 : ℝ) / 15625 * (q : ℝ) ^ n)) ^ 10 := by
    have hA10 : A ^ 10 ≤ 180000 ^ 2 * ((q : ℝ) ^ n) ^ 2 := by
      rw [show A ^ 10 = (A ^ 5) ^ 2 by ring]
      calc (A ^ 5) ^ 2 ≤ (180000 * (q : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hA5 2
        _ = 180000 ^ 2 * ((q : ℝ) ^ n) ^ 2 := by ring
    have hsqrt : (Real.sqrt ((q : ℝ) ^ n)) ^ 10 = ((q : ℝ) ^ n) ^ 5 := by
      rw [show (Real.sqrt ((q : ℝ) ^ n)) ^ 10 = ((Real.sqrt ((q : ℝ) ^ n)) ^ 2) ^ 5 by ring,
        Real.sq_sqrt hqn_pos.le]
    have hlhs_le : ((nMax : ℝ) * A * Real.sqrt ((q : ℝ) ^ n)) ^ 10 ≤
        (nMax : ℝ) ^ 10 * 180000 ^ 2 * ((q : ℝ) ^ n) ^ 7 := by
      rw [mul_pow, mul_pow, hsqrt]
      calc (nMax : ℝ) ^ 10 * A ^ 10 * ((q : ℝ) ^ n) ^ 5
            ≤ (nMax : ℝ) ^ 10 * (180000 ^ 2 * ((q : ℝ) ^ n) ^ 2) * ((q : ℝ) ^ n) ^ 5 := by gcongr
        _ = (nMax : ℝ) ^ 10 * 180000 ^ 2 * ((q : ℝ) ^ n) ^ 7 := by ring
    have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 15625 ^ 10 * (qMin : ℝ) ^ 10)).mpr
      hcheck_real
    have heq : (((qMin : ℝ) - (nMax : ℝ)) ^ 10 * 15624 ^ 10 * ((qMin : ℝ) ^ nMin) ^ 3) /
          (15625 ^ 10 * (qMin : ℝ) ^ 10) =
        (1 - (nMax : ℝ) / (qMin : ℝ)) ^ 10 * ((15624 : ℝ) / 15625) ^ 10 *
          ((qMin : ℝ) ^ nMin) ^ 3 := by field_simp [hqMin_pos.ne']
    have hstep : (nMax : ℝ) ^ 10 * 180000 ^ 2 <
        (1 - (nMax : ℝ) / (qMin : ℝ)) ^ 10 * ((15624 : ℝ) / 15625) ^ 10 * ((q : ℝ) ^ n) ^ 3 :=
      (heq ▸ hdiv).trans_le (mul_le_mul_of_nonneg_left hq_pow_ge (by positivity))
    calc ((nMax : ℝ) * A * Real.sqrt ((q : ℝ) ^ n)) ^ 10
          ≤ (nMax : ℝ) ^ 10 * 180000 ^ 2 * ((q : ℝ) ^ n) ^ 7 := hlhs_le
      _ < ((1 - (nMax : ℝ) / (qMin : ℝ)) ^ 10 * ((15624 : ℝ) / 15625) ^ 10 *
            ((q : ℝ) ^ n) ^ 3) * ((q : ℝ) ^ n) ^ 7 := mul_lt_mul_of_pos_right hstep (by positivity)
      _ = ((1 - (nMax : ℝ) / (qMin : ℝ)) * ((15624 : ℝ) / 15625 * (q : ℝ) ^ n)) ^ 10 := by ring
  have hlt1 := lt_of_pow_lt_pow_left₀ 10 (by positivity) hpow10
  have hlt2 : (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) ≤
      (nMax : ℝ) * A * Real.sqrt ((q : ℝ) ^ n) := by
    have hn_r : (n : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hnMax
    gcongr; linarith
  have hlt3 : (1 - (nMax : ℝ) / (qMin : ℝ)) * ((15624 : ℝ) / 15625 * (q : ℝ) ^ n) ≤
      (1 - (n : ℝ) / (q : ℝ)) * ((q : ℝ) ^ n - 1) :=
    mul_le_mul hdelta_ge (by linarith) (by positivity) (by linarith)
  exact (hlt2.trans_lt hlt1).trans_le hlt3

private lemma sieve_empty_small_A_step {n q qMin AMax : ℕ} {A : ℝ}
    (hqMin : qMin ≤ q) (hnq : n < qMin) (hA : A ≤ AMax)
    (hcheck : (n * AMax) ^ 2 * qMin ^ n * qMin ^ 2 < (qMin - n) ^ 2 * (qMin ^ n - 1) ^ 2) :
    (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) <
      (1 - (n : ℝ) / (q : ℝ)) * (((q : ℝ) ^ n) - 1) := by
  have hqMin_pos : (0 : ℝ) < qMin := by exact_mod_cast (by omega : 0 < qMin)
  have hqMn_pos : 1 ≤ qMin ^ n := Nat.one_le_pow n qMin (by omega)
  have hqn_le : qMin ^ n ≤ q ^ n := Nat.pow_le_pow_left hqMin n
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < q)) n
  have hqMn_real_pos : (0 : ℝ) < (qMin : ℝ) ^ n := pow_pos hqMin_pos n
  have hdelta_ge : 1 - (n : ℝ) / (qMin : ℝ) ≤ 1 - (n : ℝ) / (q : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hqMin_pos
      (by exact_mod_cast hqMin : (qMin : ℝ) ≤ (q : ℝ))
    linarith
  have hdelta_pos : 0 < 1 - (n : ℝ) / (qMin : ℝ) := by
    rw [sub_pos, div_lt_one hqMin_pos]; exact_mod_cast hnq
  have hfrac_le : ((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) * (q : ℝ) ^ n ≤ (q : ℝ) ^ n - 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (inv_anti₀ hqMn_real_pos
        (by exact_mod_cast hqn_le : (qMin : ℝ) ^ n ≤ (q : ℝ) ^ n)) 1) hqn_pos.le
    have heq1 : (1 - ((qMin : ℝ) ^ n)⁻¹) * (q : ℝ) ^ n =
        ((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) * (q : ℝ) ^ n := by field_simp [hqMn_real_pos.ne']
    have heq2 : (1 - ((q : ℝ) ^ n)⁻¹) * (q : ℝ) ^ n = (q : ℝ) ^ n - 1 := by
      field_simp [hqn_pos.ne']
    linarith [h1, heq1, heq2]
  have hcheck_real : ((n : ℝ) * (AMax : ℝ)) ^ 2 * ((qMin : ℝ) ^ n * (qMin : ℝ) ^ 2) <
      ((qMin : ℝ) - (n : ℝ)) ^ 2 * ((qMin : ℝ) ^ n - 1) ^ 2 := by
    have hcast : ((n * AMax) ^ 2 * qMin ^ n * qMin ^ 2 : ℝ) <
        (((qMin - n : ℕ) : ℝ) ^ 2 * ((qMin ^ n - 1 : ℕ) : ℝ) ^ 2) := by exact_mod_cast hcheck
    rw [Nat.cast_sub hnq.le, Nat.cast_sub hqMn_pos] at hcast
    push_cast at hcast; simpa only [mul_assoc] using hcast
  have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < (qMin : ℝ) ^ n * (qMin : ℝ) ^ 2)).mpr
    hcheck_real
  have heq : (((qMin : ℝ) - (n : ℝ)) ^ 2 * ((qMin : ℝ) ^ n - 1) ^ 2) /
        ((qMin : ℝ) ^ n * (qMin : ℝ) ^ 2) =
      (1 - (n : ℝ) / (qMin : ℝ)) ^ 2 * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n)) ^ 2 *
        (qMin : ℝ) ^ n := by field_simp [hqMin_pos.ne', hqMn_real_pos.ne']
  have hstep : ((n : ℝ) * (AMax : ℝ)) ^ 2 <
      (1 - (n : ℝ) / (qMin : ℝ)) ^ 2 * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n)) ^ 2 *
        (q : ℝ) ^ n :=
    (heq ▸ hdiv).trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hqn_le) (by positivity))
  have hpow2 : ((n : ℝ) * (AMax : ℝ) * Real.sqrt ((q : ℝ) ^ n)) ^ 2 <
      ((1 - (n : ℝ) / (qMin : ℝ)) * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) *
        (q : ℝ) ^ n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hqn_pos.le]
    calc ((n : ℝ) * (AMax : ℝ)) ^ 2 * (q : ℝ) ^ n
          < ((1 - (n : ℝ) / (qMin : ℝ)) ^ 2 * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n)) ^ 2 *
              (q : ℝ) ^ n) * (q : ℝ) ^ n := mul_lt_mul_of_pos_right hstep hqn_pos
      _ = ((1 - (n : ℝ) / (qMin : ℝ)) * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) *
            (q : ℝ) ^ n)) ^ 2 := by ring
  have hqMn_ge1 : (1 : ℝ) ≤ (qMin : ℝ) ^ n := by exact_mod_cast hqMn_pos
  have hrhs_nn : 0 ≤ (1 - (n : ℝ) / (qMin : ℝ)) *
      (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) * (q : ℝ) ^ n) :=
    mul_nonneg hdelta_pos.le (mul_nonneg (div_nonneg (by linarith) hqMn_real_pos.le) hqn_pos.le)
  have hlt1 := lt_of_pow_lt_pow_left₀ 2 hrhs_nn hpow2
  have hlt2 : (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) ≤
      (n : ℝ) * (AMax : ℝ) * Real.sqrt ((q : ℝ) ^ n) := by gcongr; linarith
  have hlt3 : (1 - (n : ℝ) / (qMin : ℝ)) * (((qMin : ℝ) ^ n - 1) / ((qMin : ℝ) ^ n) *
        (q : ℝ) ^ n) ≤ (1 - (n : ℝ) / (q : ℝ)) * (((q : ℝ) ^ n) - 1) :=
    mul_le_mul hdelta_ge hfrac_le (by positivity) (by linarith)
  exact (hlt2.trans_lt hlt1).trans_le hlt3

/-- **Large-Base Primitive Normal Existence**: for `25 ≤ Nat.card F`, `3 ≤ Module.finrank F E`,
and `Nat.card E ≤ 10 ^ 22`, there exists `α : E` simultaneously `(Nat.card E - 1)`-free and
`(X ^ Module.finrank F E - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_base_card_ge_25
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hq : 25 ≤ Nat.card F) (hn : 3 ≤ Module.finrank F E) (hcard : Nat.card E ≤ 10 ^ 22) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  have _ : Module.Finite F E := Module.Finite.of_finite
  set q : ℕ := Nat.card F
  set n : ℕ := Module.finrank F E
  set N : ℕ := Nat.card E - 1
  have hcardE : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hn15 : n ≤ 15 := by
    by_contra h16
    have hpow : 25 ^ 16 ≤ q ^ n :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 25) (by omega : 16 ≤ n)).trans
        (Nat.pow_le_pow_left hq n)
    have _hbig : (10 ^ 22 : ℕ) < 25 ^ 16 := by norm_num
    omega
  have hN_pos : 1 ≤ N := by
    have hq3 : 25 ^ 3 ≤ q ^ n :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 25) hn).trans (Nat.pow_le_pow_left hq n)
    omega
  let G : Finset F[X] := PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])
  have hG_sub : G ⊆ @Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors := fun h hh ↦ by
    dsimp only [G] at hh; rw [PaperLib.Polynomial.monicIrredFactors_def] at hh; convert hh
  have hI₀_empty : (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors) \ G = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]; intro h hh
    dsimp only [G]; rw [PaperLib.Polynomial.monicIrredFactors_def]; convert hh
  obtain ⟨hSG_le, hdelta_ge⟩ := monicIrredFactors_X_pow_sub_one_bounds F (by omega : 1 ≤ n)
  have hdelta_pos : 0 < 1 - (∑ p ∈ (∅ : Finset ℕ), (p : ℝ)⁻¹) -
      ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹ := by
    simp only [Finset.sum_empty, sub_zero]
    have h1 : (n : ℝ) / (q : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < q))]; exact_mod_cast (by omega : n < q)
    linarith [hdelta_ge, h1]
  refine exists_isMFree_and_isGFree_of_sieve_empty (F := F) (E := E)
    (P := (∅ : Finset ℕ)) (Finset.empty_subset _) (G := G) hG_sub hI₀_empty hdelta_pos ?_
  simp only [Finset.sdiff_empty, Finset.sum_empty, sub_zero]
  set A : ℝ := (2 : ℝ) ^ N.primeFactors.card
  have hA_eq : A = ((N.divisors.filter Squarefree).card : ℝ) := by
    dsimp only [A]; exact_mod_cast (PaperLib.Nat.card_divisors_filter_squarefree hN_pos).symm
  have hA1 : 1 ≤ A := by
    dsimp only [A]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ N.primeFactors.card)
  have hA5 : A ^ 5 ≤ 180000 * ((q : ℝ) ^ n) := by
    rw [hA_eq, ← Nat.cast_pow q n, ← hcardE]
    exact (sqfreeDivCount_pow_five_le_180000 hN_pos).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (Nat.card E) 1) (by norm_num))
  rw [show (Nat.card E : ℝ) = (q : ℝ) ^ n from by exact_mod_cast hcardE]
  have hreduce : (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) <
      (1 - (n : ℝ) / (q : ℝ)) * ((q : ℝ) ^ n - 1) →
      (∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) <
        (1 - ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹) * ((q : ℝ) ^ n - 1) := by
    intro hlt
    have hlhs : (∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) ≤
        (n : ℝ) * (A - 1) * Real.sqrt ((q : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSG_le (by linarith)) (Real.sqrt_nonneg _)
    have hqn_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ n := by
      exact_mod_cast Nat.one_le_pow n q (by omega)
    exact (hlhs.trans_lt hlt).trans_le (mul_le_mul_of_nonneg_right hdelta_ge (by linarith))
  apply hreduce
  have hsmall_A : ∀ {k : ℕ}, k ≤ 18 → N < ((primes18.drop 0).take k).prod →
      A ≤ (2 ^ (k - 1) : ℕ) := fun {k} hk hlt ↦ by
    have hc := card_primeFactors_lt_of_lt_prod hN_pos (by omega)
      (fun p hp _ ↦ (Nat.prime_of_mem_primeFactors hp).two_le) hlt
    dsimp only [A]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : N.primeFactors.card ≤ k - 1)
  rcases eq_or_ne n 3 with hn_val | hn3
  · rw [hn_val] at hA5 hcardE ⊢
    by_cases hq58 : 58 ≤ q
    · exact sieve_empty_large_q_step (le_refl 3) (le_refl 3) (le_refl 3) hq58 (by omega)
        (by decide) hA1 hA5 (by norm_num)
    · by_cases hq37 : 37 ≤ q
      · have hN_lt : N < ((primes18.drop 0).take 7).prod := by
          have h1 : q ^ 3 ≤ 57 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 57 ^ 3 < ((primes18.drop 0).take 7).prod := by norm_num [primes18]
          omega
        exact sieve_empty_small_A_step (AMax := 64) hq37 (by omega)
          ((hsmall_A (by decide) hN_lt).trans (by norm_num)) (by norm_num)
      · by_cases hq32 : 32 ≤ q
        · have _ : Fintype F := Fintype.ofFinite F
          have hpp : IsPrimePow q :=
            (show q = Fintype.card F from Nat.card_eq_fintype_card) ▸ FiniteField.isPrimePow_card F
          have hq_eq : q = 32 := by
            interval_cases q
            · rfl
            · exact absurd hpp (not_isPrimePow_of_primes Nat.prime_three (by decide : Nat.Prime 11)
                (by decide) (by decide) (by decide))
            · exact absurd hpp (not_isPrimePow_of_primes Nat.prime_two (by decide : Nat.Prime 17)
                (by decide) (by decide) (by decide))
            · exact absurd hpp (not_isPrimePow_of_primes Nat.prime_five (by decide : Nat.Prime 7)
                (by decide) (by decide) (by decide))
            · exact absurd hpp (not_isPrimePow_of_primes Nat.prime_two Nat.prime_three
                (by decide) (by decide) (by decide))
          have hN_eq : N = 32767 := by dsimp only [N]; rw [hcardE, hq_eq]; decide
          have hlb : ∀ p ∈ N.primeFactors,
              ∀ hoff : 1 < 18, primes18[1]'(by rw [primes18_length]; exact hoff) ≤ p := by
            intro p hp _
            have hp2 : p ≠ 2 := by
              rintro rfl
              exact absurd (hN_eq ▸ Nat.dvd_of_mem_primeFactors hp) (by decide)
            have h3le : 3 ≤ p := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
            simpa [primes18] using h3le
          have hc := card_primeFactors_lt_of_lt_prod (offset := 1) (k := 6) hN_pos (by decide) hlb
            (by rw [hN_eq]; norm_num [primes18])
          have hA32 : A ≤ (32 : ℕ) := by
            dsimp only [A]
            exact_mod_cast (Nat.pow_le_pow_right (by decide)
              (by omega : N.primeFactors.card ≤ 5)).trans (by decide : 2 ^ 5 ≤ 32)
          exact sieve_empty_small_A_step (by omega : 32 ≤ q) (by omega) hA32 (by norm_num)
        · have hN_lt : N < ((primes18.drop 0).take 6).prod := by
            have h1 : q ^ 3 ≤ 31 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have h2 : 31 ^ 3 < ((primes18.drop 0).take 6).prod := by norm_num [primes18]
            omega
          exact sieve_empty_small_A_step (AMax := 32) hq (by omega)
            ((hsmall_A (by decide) hN_lt).trans (by norm_num)) (by norm_num)
  · rcases eq_or_ne n 4 with hn_val | hn4
    · rw [hn_val] at hA5 hcardE ⊢
      by_cases hq28 : 28 ≤ q
      · exact sieve_empty_large_q_step (by omega) (le_refl 4) (le_refl 4) hq28 (by omega)
          (by decide) hA1 hA5 (by norm_num)
      · have hN_lt : N < ((primes18.drop 0).take 8).prod := by
          have h1 : q ^ 4 ≤ 27 ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have h2 : 27 ^ 4 < ((primes18.drop 0).take 8).prod := by norm_num [primes18]
          omega
        exact sieve_empty_small_A_step (AMax := 128) hq (by omega)
          ((hsmall_A (by decide) hN_lt).trans (by norm_num)) (by norm_num)
    · rcases eq_or_ne n 5 with hn_val | hn5
      · rw [hn_val] at hA5 ⊢
        exact sieve_empty_large_q_step (by omega) (le_refl 5) (le_refl 5) hq (by omega)
          (by decide) hA1 hA5 (by norm_num)
      · rcases eq_or_ne n 6 with hn_val | hn6
        · rw [hn_val] at hA5 ⊢
          exact sieve_empty_large_q_step (by omega) (le_refl 6) (le_refl 6) hq (by omega)
            (by decide) hA1 hA5 (by norm_num)
        · exact sieve_empty_large_q_step (by omega) hn15 (by omega : 7 ≤ n) hq (by omega)
            (by decide) hA1 hA5 (by norm_num)

end LargeBase

/-! ### 5. Small-Base Cutoff Regime (`|F| ≤ 24`, `nCut |F| ≤ [E : F]`, `|E| ≤ 10 ^ 22`) -/

section SmallBase

private lemma mem_smallPrimePowers_of_le_24 {q : ℕ} (hq2 : 2 ≤ q) (hq24 : q ≤ 24)
    (hpp : IsPrimePow q) :
    q ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23} : Finset ℕ) := by
  by_contra hmem
  have htwo : ∀ x ∈ Finset.Icc 2 24,
      x ∉ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23} : Finset ℕ) →
      ∃ p₁ ∈ Finset.Icc 2 24, ∃ p₂ ∈ Finset.Icc 2 24,
        p₁ < p₂ ∧ Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ∣ x ∧ p₂ ∣ x := by
    decide
  obtain ⟨p₁, _, p₂, _, hlt, hp₁, hp₂, hd₁, hd₂⟩ := htwo q (Finset.mem_Icc.mpr ⟨hq2, hq24⟩) hmem
  exact not_isPrimePow_of_primes hp₁ hp₂ hlt.ne hd₁ hd₂ hpp

private lemma small_base_three_prime_sieve_bound {N : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 10 ^ 22) :
    let L := N.primeFactors.sort (· ≤ ·)
    let S₀ := (L.take 3).toFinset
    let P := N.primeFactors \ S₀
    let A : ℝ := (2 : ℝ) ^ (N.primeFactors \ P).card
    let δ : ℝ := 1 - ∑ p ∈ P, (p : ℝ)⁻¹
    let S_P : ℝ := ∑ p ∈ P, (1 - (p : ℝ)⁻¹)
    P ⊆ N.primeFactors ∧ (1679 : ℝ) / 5000 < δ ∧
      (δ * (A - 1) + S_P * A) / δ ≤ 15 + 104 / ((1679 : ℝ) / 5000) := by
  intro L S₀ P A δ S_P
  have hN_len : L.length ≤ 17 := by
    rw [Finset.length_sort]; exact card_primeFactors_le_seventeen hN1 hN
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ N.primeFactors := fun p ↦ Finset.mem_sort _
  have hL_pr : ∀ p ∈ L, Nat.Prime p := fun p hp ↦ Nat.prime_of_mem_primeFactors ((hL_mem p).mp hp)
  have hL_sort : L.Pairwise (· ≤ ·) := N.primeFactors.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := N.primeFactors.sort_nodup (· ≤ ·)
  have hS₀_sub : S₀ ⊆ N.primeFactors := fun p hp ↦
    (hL_mem p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hS₀_card : S₀.card ≤ 3 := by
    have hnd : (L.take 3).Nodup := hL_nodup.sublist (List.take_sublist 3 L)
    rw [show S₀ = (L.take 3).toFinset from rfl, List.toFinset_card_of_nodup hnd, List.length_take]
    exact min_le_left 3 L.length
  have hA_le8 : A ≤ 8 := by
    dsimp only [A]
    exact_mod_cast (Finset.sdiff_sdiff_eq_self hS₀_sub ▸
      Nat.pow_le_pow_right (by decide) hS₀_card : 2 ^ (N.primeFactors \ P).card ≤ 2 ^ 3)
  let L₃ := L.drop 3
  have hL₃_nodup : L₃.Nodup := hL_nodup.sublist (List.drop_sublist 3 L)
  have hP_eq : P = L₃.toFinset := by
    ext p; simp only [P, S₀, Finset.mem_sdiff, List.mem_toFinset, ← hL_mem]
    have hsplit : L = L.take 3 ++ L₃ := (List.take_append_drop 3 L).symm
    have hdisj : List.Disjoint (L.take 3) L₃ :=
      List.disjoint_iff_ne.mpr (List.nodup_append.mp (hsplit ▸ hL_nodup)).2.2
    constructor
    · rintro ⟨hpL, hntake⟩; rw [hsplit, List.mem_append] at hpL; exact hpL.resolve_left hntake
    · intro hp3; exact ⟨by rw [hsplit, List.mem_append]; exact Or.inr hp3, fun h ↦ hdisj h hp3⟩
  have hP_card : P.card ≤ 14 := by
    rw [hP_eq, List.toFinset_card_of_nodup hL₃_nodup, List.length_drop]; omega
  have hsum_inv_le : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ (primes3To16.map fun x : ℕ ↦ (x : ℝ)⁻¹).sum := by
    rw [hP_eq, List.sum_toFinset _ hL₃_nodup]
    refine list_sum_inv_le_of_forall
      (by dsimp only [L₃]; rw [primes3To16_length, List.length_drop]; omega) primes3To16_pos ?_
    intro i h₁ h₂
    have hi14 : i < 14 := by rw [primes3To16_length] at h₁; exact h₁
    have hj3 : 3 + i < L.length := by simp [L₃] at h₂; omega
    calc primes3To16[i]'h₁ = primes18[3 + i]'(by rw [primes18_length]; omega) :=
          primes3To16_getElem i hi14
      _ ≤ L[3 + i]'hj3 := by
        simpa only [zero_add] using sorted_primes_ge_primes18 hL_sort hL_nodup hL_pr 0 (by decide)
          (fun p hp ↦ (hL_pr p hp).two_le) (3 + i) hj3 (by omega)
      _ = L₃[i]'h₂ := List.getElem_drop.symm
  have hq_rat : (1679 : ℚ) / 5000 < 1 - (primes3To16.map fun x : ℕ ↦ (x : ℚ)⁻¹).sum := by
    norm_num [primes3To16, primes18]
  have hq_real : (1679 : ℝ) / 5000 < 1 - (primes3To16.map fun x : ℕ ↦ (x : ℝ)⁻¹).sum := by
    have hsum_cast : ∀ l : List ℕ, ((l.map fun x : ℕ ↦ (x : ℚ)⁻¹).sum : ℝ) =
        (l.map fun x : ℕ ↦ (x : ℝ)⁻¹).sum := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [ih]
    have hcast : (((1679 : ℚ) / 5000 : ℚ) : ℝ) <
        ((1 - (primes3To16.map fun x : ℕ ↦ (x : ℚ)⁻¹).sum : ℚ) : ℝ) := Rat.cast_lt.mpr hq_rat
    rw [Rat.cast_sub, Rat.cast_one, hsum_cast primes3To16] at hcast
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast
  have hdelta_gt : (1679 : ℝ) / 5000 < δ := by linarith [hsum_inv_le, hq_real]
  have hdelta_pos : 0 < δ := by linarith
  refine ⟨Finset.sdiff_subset, hdelta_gt, ?_⟩
  by_cases hP_empty : P = ∅
  · have hSP0 : S_P = 0 := by simp [S_P, hP_empty]
    have hδ1 : δ = 1 := by simp [δ, hP_empty]
    rw [hSP0, hδ1, zero_mul, add_zero, one_mul, div_one]
    have _hnn : 0 ≤ 104 / ((1679 : ℝ) / 5000) := by norm_num
    linarith [hA_le8]
  · have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hP_empty)
    have hSP_eq : S_P = (P.card : ℝ) - (1 - δ) := by
      simp only [S_P, δ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    have hdiv_eq : (δ * (A - 1) + S_P * A) / δ = (2 * A - 1) + (((P.card : ℝ) - 1) * A) / δ := by
      rw [hSP_eq, show δ * (A - 1) + ((P.card : ℝ) - (1 - δ)) * A =
        δ * (2 * A - 1) + ((P.card : ℝ) - 1) * A by ring,
        add_div, mul_div_cancel_left₀ _ hdelta_pos.ne']
    have hP_le13 : (P.card : ℝ) - 1 ≤ 13 := by exact_mod_cast (by omega : P.card - 1 ≤ 13)
    have hnum_le : ((P.card : ℝ) - 1) * A ≤ 104 :=
      (mul_le_mul hP_le13 hA_le8 (by positivity) (by norm_num)).trans (by norm_num)
    have hdiv_le : (((P.card : ℝ) - 1) * A) / δ ≤ 104 / ((1679 : ℝ) / 5000) :=
      (div_le_div_of_nonneg_right hnum_le hdelta_pos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdelta_gt.le)
    rw [hdiv_eq]; linarith [hA_le8, hdiv_le]

private def localPolyBoundFive (q : ℕ) : ℚ :=
  (if q < 32 then ((32 : ℚ) / (q : ℚ)) ^ q else 1) *
  (if q ^ 2 < 32 then ((32 : ℚ) / (q : ℚ) ^ 2) ^ ((q ^ 2 - q) / 2) else 1) *
  (if q ^ 3 < 32 then ((32 : ℚ) / (q : ℚ) ^ 3) ^ ((q ^ 3 - q) / 3) else 1) *
  (if q ^ 4 < 32 then ((32 : ℚ) / (q : ℚ) ^ 4) ^ ((q ^ 4 - q ^ 2) / 4) else 1)

private lemma polyDivisorBoundFive_eq_local (q : ℕ) :
    PaperLib.Polynomial.polyDivisorBoundFive q = localPolyBoundFive q := by
  rfl

private lemma small_base_cut_check {q : ℕ} (hq2 : 2 ≤ q) (hq24 : q ≤ 24) (hpp : IsPrimePow q) :
    ((15 + 104 / ((1679 : ℚ) / 5000)) ^ 10) *
        (PaperLib.Polynomial.polyDivisorBoundFive q) ^ 2 <
      ((q : ℚ) ^ nCut q) ^ 3 := by
  rw [polyDivisorBoundFive_eq_local]
  have hmem := mem_smallPrimePowers_of_le_24 hq2 hq24 hpp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [localPolyBoundFive, nCut]

/-- **Small-Base Cutoff Primitive Normal Existence**: for `Nat.card F ≤ 24`,
`nCut (Nat.card F) ≤ Module.finrank F E`, and `Nat.card E ≤ 10 ^ 22`, there exists `α : E`
simultaneously `(Nat.card E - 1)`-free and `(X ^ Module.finrank F E - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_small_base_large_finrank
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F ≤ 24) (hn : nCut (Nat.card F) ≤ Module.finrank F E)
    (hcard : Nat.card E ≤ 10 ^ 22) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Module.Finite F E := Module.Finite.of_finite
  set q : ℕ := Nat.card F
  set n : ℕ := Module.finrank F E
  set N : ℕ := Nat.card E - 1
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hpp : IsPrimePow q :=
    (show q = Fintype.card F from Nat.card_eq_fintype_card) ▸ FiniteField.isPrimePow_card F
  have hn8 : 8 ≤ n := by
    have hmem := mem_smallPrimePowers_of_le_24 hq2 hq hpp
    have hcut8 : ∀ x ∈ ({2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23} : Finset ℕ),
        8 ≤ nCut x := by decide
    exact (hcut8 q hmem).trans hn
  have hn1 : 1 ≤ n := by omega
  have hcardE : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hN1 : 1 ≤ N := by
    have hq28 : 2 ^ 8 ≤ q ^ n :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn8).trans (Nat.pow_le_pow_left hq2 n)
    omega
  let S₀ := ((N.primeFactors.sort (· ≤ ·)).take 3).toFinset
  let P := N.primeFactors \ S₀
  obtain ⟨hP_sub, hdelta_gt, hK_le⟩ :=
    small_base_three_prime_sieve_bound hN1 ((Nat.sub_le (Nat.card E) 1).trans hcard)
  have hdelta_pos : 0 < 1 - (∑ p ∈ P, (p : ℝ)⁻¹) -
      ∑ h ∈ (∅ : Finset F[X]), ((q : ℝ) ^ h.natDegree)⁻¹ := by
    simp only [Finset.sum_empty, sub_zero]; linarith
  have hI₀_ne : ((@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors) \ (∅ : Finset F[X])).Nonempty := by
    refine ⟨(X - 1 : F[X]), ?_⟩
    have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn1 1
    rw [Finset.sdiff_empty, Finset.mem_filter, PaperLib.Polynomial.mem_monicDivisors hXn0]
    refine ⟨⟨by simpa using Polynomial.monic_X_sub_C (1 : F),
      ⟨Polynomial.tracePoly F n, (Polynomial.X_sub_one_mul_tracePoly F n).symm⟩⟩, ?_⟩
    simpa using Polynomial.irreducible_X_sub_C (1 : F)
  refine exists_isMFree_and_isGFree_of_sieve (F := F) (E := E) hP_sub
    (G := (∅ : Finset F[X])) (Finset.empty_subset _) hI₀_ne hdelta_pos ?_
  simp only [Finset.sdiff_empty, Finset.sum_empty, sub_zero, zero_mul, add_zero]
  set A : ℝ := (2 : ℝ) ^ (N.primeFactors \ P).card
  set B : ℝ := (2 : ℝ) ^ (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors).card
  set δ : ℝ := 1 - ∑ p ∈ P, (p : ℝ)⁻¹
  set S_P : ℝ := ∑ p ∈ P, (1 - (p : ℝ)⁻¹)
  have hdelta_pos' : 0 < δ := by linarith
  have hB_eq : B = ((@Finset.filter F[X] Squarefree (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors).card : ℝ) := by
    have hc' : (2 : ℝ) ^ (PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])).card =
        (by classical exact (((X ^ n - 1 : F[X]).monicDivisors.filter Squarefree).card : ℝ)) := by
      exact_mod_cast (PaperLib.Polynomial.card_monicDivisors_filter_squarefree
        (Polynomial.X_pow_sub_C_ne_zero hn1 (1 : F))).symm
    dsimp only [B]; convert hc' using 2; rw [PaperLib.Polynomial.monicIrredFactors_def]
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ _)
  have hB5 : B ^ 5 ≤ (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) * (Nat.card E : ℝ) := by
    have hpoly :=
      PaperLib.Polynomial.polySqfreeDivCount_pow_five_le hn1 (dvd_refl (X ^ n - 1 : F[X]))
    have hdeg : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : F)
    rw [hdeg, ← Nat.cast_pow q n, ← hcardE] at hpoly
    have hreal : (by classical exact
        (((X ^ n - 1 : F[X]).monicDivisors.filter Squarefree).card : ℝ) ^ 5) ≤
        (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) * (Nat.card E : ℝ) := by
      exact_mod_cast hpoly
    rw [hB_eq]; convert hreal using 4
  set K : ℝ := 15 + 104 / ((1679 : ℝ) / 5000)
  have hK_pos : 0 < K := by norm_num [K]
  have hE_pos : (0 : ℝ) < Nat.card E := Nat.cast_pos.mpr Nat.card_pos
  have hcut_real : K ^ 10 * (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 <
      ((q : ℝ) ^ nCut q) ^ 3 := by
    dsimp only [K]
    have hcast : ((((15 + 104 / ((1679 : ℚ) / 5000)) ^ 10 *
        (PaperLib.Polynomial.polyDivisorBoundFive q) ^ 2 : ℚ) : ℝ)) <
        ((((q : ℚ) ^ nCut q) ^ 3 : ℚ) : ℝ) := Rat.cast_lt.mpr (small_base_cut_check hq2 hq hpp)
    push_cast at hcast; exact hcast
  have hpow_le : ((q : ℝ) ^ nCut q) ^ 3 ≤ (Nat.card E : ℝ) ^ 3 := by
    rw [hcardE]; exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hn) 3
  have hpow10 : (K * B) ^ 10 < (Real.sqrt (Nat.card E)) ^ 10 := by
    have hB10 : B ^ 10 ≤
        (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 2 := by
      rw [show B ^ 10 = (B ^ 5) ^ 2 by ring]
      calc (B ^ 5) ^ 2
            ≤ ((PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) * (Nat.card E : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hB5 2
        _ = (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 2 := by
            ring
    have h1 : (K * B) ^ 10 ≤
        K ^ 10 * (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 2 := by
      rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left hB10 (by positivity)
    have h2 :
        K ^ 10 * (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 2 <
        (Nat.card E : ℝ) ^ 5 := by
      calc K ^ 10 * (PaperLib.Polynomial.polyDivisorBoundFive q : ℝ) ^ 2 * (Nat.card E : ℝ) ^ 2
            < ((Nat.card E : ℝ) ^ 3) * (Nat.card E : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right (hcut_real.trans_le hpow_le) (by positivity)
        _ = (Nat.card E : ℝ) ^ 5 := by ring
    have hsqrt10 : (Real.sqrt (Nat.card E)) ^ 10 = (Nat.card E : ℝ) ^ 5 := by
      rw [show (Real.sqrt (Nat.card E)) ^ 10 = ((Real.sqrt (Nat.card E)) ^ 2) ^ 5 by ring,
        Real.sq_sqrt hE_pos.le]
    linarith [h1, h2, hsqrt10]
  have hdiv_lt : ((δ * (A - 1) + S_P * A) / δ) * (B - 1) < Real.sqrt (Nat.card E) :=
    (mul_le_mul hK_le (by linarith) (by linarith) hK_pos.le).trans_lt
      (lt_of_pow_lt_pow_left₀ 10 (Real.sqrt_nonneg _) hpow10)
  have hmul := mul_lt_mul_of_pos_left hdiv_lt hdelta_pos'
  have heq : δ * (((δ * (A - 1) + S_P * A) / δ) * (B - 1)) =
      δ * (A - 1) * (B - 1) + S_P * A * (B - 1) := by field_simp [hdelta_pos'.ne']
  linarith [hmul, heq]

end SmallBase

end PaperLib.FiniteField
