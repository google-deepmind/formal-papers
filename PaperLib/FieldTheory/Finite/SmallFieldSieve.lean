module

public import PaperLib.FieldTheory.Finite.CyclotomicFactorization
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure

import PaperLib.FieldTheory.Finite.PrimitiveNormalSieve
import Mathlib.Data.List.Sort

/-!
# Primitive Normal Basis Sieve Verification for Small Finite Fields

This module defines the computable unfactored and factored Cohen--Huczynska sieve certificate
checkers `PaperLib.FiniteField.unfactoredSieveCert` and
`PaperLib.FiniteField.factoredSieveCert`, proves their soundness over arbitrary
universe-polymorphic finite field extensions `E / F`, and verifies all `144` unfactored and `19`
factored small-base, small-degree cases `(q, n)` below the Cohen--Huczynska asymptotic cutoff
`n < nCut(q)` (excluding `(4, 3)`, `(3, 4)`, and `(5, 4)`), completely under standard Lean axioms.

## Main declarations

* `PaperLib.FiniteField.unfactoredSieveCert`, `PaperLib.FiniteField.unfactoredSieveCert_def`,
  `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_unfactoredSieveCert`:
  computable unfactored prime-count and polynomial-degree sieve certificate and its soundness.
* `PaperLib.FiniteField.factoredSieveCert`, `PaperLib.FiniteField.factoredSieveCert_def`,
  `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_factoredSieveCert`:
  computable factored prime-list and polynomial-degree sieve certificate and its soundness (covering
  both nonempty and empty complementary irreducible sets `I₀`).
* `PaperLib.FiniteField.exists_isMFree_and_isGFree_of_small_base_small_finrank`:
  existence of a simultaneously `(|E| - 1)`-free and `(X^[E:F] - 1)`-free element for all
  `Nat.card F ≤ 24`, `3 ≤ Module.finrank F E < nCut(Nat.card F)`, excluding
  `(4, 3)`, `(3, 4)`, and `(5, 4)`.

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

/-! ### 1. Computable Unfactored and Factored Sieve Certificates -/

section Certificates

/-- Computable unfactored Cohen--Huczynska sieve certificate for base field size `q`, extension
degree `n`, retained prime count `s`, and retained lowest-degree irreducible factor count
`gKeep`. -/
def unfactoredSieveCert (q n s gKeep : ℕ) : Bool :=
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  let ceilDiv : ℕ → ℕ := fun a ↦ (10000 + a - 1) / a
  let om : ℕ :=
    ((List.range 12).find? (fun k ↦ decide (q ^ n ≤ (primes.take (k + 1)).prod))).getD 12
  let pMin : ℕ :=
    (((List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))).head?).getD q
  let n' : ℕ := PaperLib.Polynomial.stripFactor pMin n
  let rawDegs : List ℕ :=
    ((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
      let r := PaperLib.Polynomial.zmodOrder q d
      List.replicate (d.totient / r) r
  let degs : List ℕ := (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
  let kP := om - s
  let pPrimes := (primes.drop s).take kP
  let gDegs := degs.drop gKeep
  let pSum := (pPrimes.map ceilDiv).sum
  let gSum := (gDegs.map (fun d ↦ ceilDiv (q ^ d))).sum
  let delta := 10000 - pSum - gSum
  let sG := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
  let a := 2 ^ s
  let b := 2 ^ gKeep
  let lhs := delta * (a - 1) * (b - 1) + kP * 10000 * a * (b - 1) + sG * (a - 1) * b
  decide (1 ≤ q ∧ 1 ≤ n ∧ s ≤ om ∧ om < 12 ∧ q ^ n ≤ (primes.take (om + 1)).prod ∧
    1 ≤ gKeep ∧ gKeep ≤ degs.length ∧ pSum + gSum < 10000 ∧ lhs * lhs < delta * delta * (q ^ n))

/-- Definitional unfolding of `PaperLib.FiniteField.unfactoredSieveCert`. -/
theorem unfactoredSieveCert_def (q n s gKeep : ℕ) :
    unfactoredSieveCert q n s gKeep =
      (let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
       let ceilDiv : ℕ → ℕ := fun a ↦ (10000 + a - 1) / a
       let om : ℕ :=
         ((List.range 12).find? (fun k ↦ decide (q ^ n ≤ (primes.take (k + 1)).prod))).getD 12
       let pMin : ℕ :=
         (((List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))).head?).getD q
       let n' : ℕ := PaperLib.Polynomial.stripFactor pMin n
       let rawDegs : List ℕ :=
         ((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
           let r := PaperLib.Polynomial.zmodOrder q d
           List.replicate (d.totient / r) r
       let degs : List ℕ :=
         (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
       let kP := om - s
       let pPrimes := (primes.drop s).take kP
       let gDegs := degs.drop gKeep
       let pSum := (pPrimes.map ceilDiv).sum
       let gSum := (gDegs.map (fun d ↦ ceilDiv (q ^ d))).sum
       let delta := 10000 - pSum - gSum
       let sG := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
       let a := 2 ^ s
       let b := 2 ^ gKeep
       let lhs := delta * (a - 1) * (b - 1) + kP * 10000 * a * (b - 1) + sG * (a - 1) * b
       decide (1 ≤ q ∧ 1 ≤ n ∧ s ≤ om ∧ om < 12 ∧ q ^ n ≤ (primes.take (om + 1)).prod ∧
         1 ≤ gKeep ∧ gKeep ≤ degs.length ∧ pSum + gSum < 10000 ∧
         lhs * lhs < delta * delta * (q ^ n))) := by
  rfl

/-- Computable factored Cohen--Huczynska sieve certificate for base field size `q`, extension
degree `n`, retained prime count `s`, retained irreducible polynomial count `gKeep`, and explicit
strictly-increasing prime-power factorization `factors` of `q ^ n - 1`. -/
def factoredSieveCert (q n s gKeep : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  let ceilDiv : ℕ → ℕ := fun a ↦ (10000 + a - 1) / a
  let pMin : ℕ :=
    (((List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))).head?).getD q
  let n' : ℕ := PaperLib.Polynomial.stripFactor pMin n
  let rawDegs : List ℕ :=
    ((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
      let r := PaperLib.Polynomial.zmodOrder q d
      List.replicate (d.totient / r) r
  let degs : List ℕ := (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
  let primes : List ℕ := factors.map Prod.fst
  let pPrimes : List ℕ := primes.drop s
  let gDegs : List ℕ := degs.drop gKeep
  let pSum : ℕ := (pPrimes.map ceilDiv).sum
  let gSum : ℕ := (gDegs.map (fun d ↦ ceilDiv (q ^ d))).sum
  let delta : ℕ := 10000 - pSum - gSum
  let sP : ℕ := (pPrimes.map (fun p ↦ 10000 - 10000 / p)).sum
  let sG : ℕ := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
  let a : ℕ := 2 ^ s
  let b : ℕ := 2 ^ gKeep
  let m : ℕ := q ^ n
  let rhsBound : Prop :=
    if gKeep = 0 then (sG * (a - 1)) ^ 2 * m < delta ^ 2 * (m - 1) ^ 2
    else (delta * (a - 1) * (b - 1) + sP * a * (b - 1) + sG * (a - 1) * b) ^ 2 <
      delta ^ 2 * m
  decide (1 ≤ q ∧ 1 ≤ n ∧ primes.Pairwise (· < ·) ∧
    (∀ pe ∈ factors, 2 ≤ pe.1 ∧ 1 ≤ pe.2 ∧
      ∀ d ∈ List.range (if pe.1 < 400 then 20 else pe.1), 2 ≤ d → d * d ≤ pe.1 → ¬ d ∣ pe.1) ∧
    (factors.map (fun pe ↦ pe.1 ^ pe.2)).prod = m - 1 ∧
    s ≤ primes.length ∧ gKeep ≤ degs.length ∧ pSum + gSum < 10000 ∧ rhsBound)

/-- Definitional unfolding of `PaperLib.FiniteField.factoredSieveCert`. -/
theorem factoredSieveCert_def (q n s gKeep : ℕ) (factors : List (ℕ × ℕ)) :
    factoredSieveCert q n s gKeep factors =
      (let ceilDiv : ℕ → ℕ := fun a ↦ (10000 + a - 1) / a
       let pMin : ℕ :=
         (((List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))).head?).getD q
       let n' : ℕ := PaperLib.Polynomial.stripFactor pMin n
       let rawDegs : List ℕ :=
         ((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
           let r := PaperLib.Polynomial.zmodOrder q d
           List.replicate (d.totient / r) r
       let degs : List ℕ :=
         (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
       let primes : List ℕ := factors.map Prod.fst
       let pPrimes : List ℕ := primes.drop s
       let gDegs : List ℕ := degs.drop gKeep
       let pSum : ℕ := (pPrimes.map ceilDiv).sum
       let gSum : ℕ := (gDegs.map (fun d ↦ ceilDiv (q ^ d))).sum
       let delta : ℕ := 10000 - pSum - gSum
       let sP : ℕ := (pPrimes.map (fun p ↦ 10000 - 10000 / p)).sum
       let sG : ℕ := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
       let a : ℕ := 2 ^ s
       let b : ℕ := 2 ^ gKeep
       let m : ℕ := q ^ n
       let rhsBound : Prop :=
         if gKeep = 0 then (sG * (a - 1)) ^ 2 * m < delta ^ 2 * (m - 1) ^ 2
         else (delta * (a - 1) * (b - 1) + sP * a * (b - 1) + sG * (a - 1) * b) ^ 2 <
           delta ^ 2 * m
       decide (1 ≤ q ∧ 1 ≤ n ∧ primes.Pairwise (· < ·) ∧
         (∀ pe ∈ factors, 2 ≤ pe.1 ∧ 1 ≤ pe.2 ∧
           ∀ d ∈ List.range (if pe.1 < 400 then 20 else pe.1),
             2 ≤ d → d * d ≤ pe.1 → ¬ d ∣ pe.1) ∧
         (factors.map (fun pe ↦ pe.1 ^ pe.2)).prod = m - 1 ∧
         s ≤ primes.length ∧ gKeep ≤ degs.length ∧ pSum + gSum < 10000 ∧ rhsBound)) := by
  rfl

end Certificates

/-! ### 2. Internal Bounding, Sorting, and Factorization Helpers -/

section Helpers

private def smallPrimes12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private lemma smallPrimes12_pairwise : smallPrimes12.Pairwise (· < ·) := by decide

private lemma smallPrimes12_le : ∀ p ∈ smallPrimes12, p ≤ 37 := by decide

private lemma prime_mem_smallPrimes12 :
    ∀ p ∈ List.range 38, Nat.Prime p → p ∈ smallPrimes12 := by decide

private lemma pMin_eq_minFac {q : ℕ} (hq : 2 ≤ q) :
    (((List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))).head?).getD q =
      q.minFac := by
  let l := (List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q))
  have hpair_r : (List.range (q + 1)).Pairwise (· < ·) := List.pairwise_lt_range
  have hpair_l : l.Pairwise (· < ·) := hpair_r.filter _
  have hq_mem : q ∈ l := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hq, dvd_rfl⟩
  cases hcase : l with
  | nil => exact absurd (hcase ▸ hq_mem) (by simp)
  | cons p t =>
    rw [show (List.range (q + 1)).filter (fun d ↦ decide (2 ≤ d ∧ d ∣ q)) = p :: t from hcase,
      List.head?_cons, Option.getD_some]
    have hp_mem : p ∈ l := hcase ▸ by simp
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hp_mem
    have hp2 : 2 ≤ p := hp_mem.2.1
    have hp_dvd : p ∣ q := hp_mem.2.2
    have hmf_le_p : q.minFac ≤ p := Nat.minFac_le_of_dvd hp2 hp_dvd
    have hmf_mem : q.minFac ∈ l := by
      rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
      have hmf_pr : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_le_q : q.minFac ≤ q := Nat.minFac_le (by omega)
      exact ⟨by omega, hmf_pr.two_le, Nat.minFac_dvd q⟩
    rw [hcase] at hpair_l hmf_mem
    rcases List.mem_cons.mp hmf_mem with heq | hmem_t
    · exact heq.symm
    · have hp_lt : p < q.minFac := (List.pairwise_cons.mp hpair_l).1 q.minFac hmem_t
      omega

private lemma prime_of_forall_sq_not_dvd {p : ℕ} (hp2 : 2 ≤ p)
    (hdiv : ∀ d ∈ List.range (if p < 400 then 20 else p),
      2 ≤ d → d * d ≤ p → ¬ d ∣ p) : Nat.Prime p := by
  by_contra hnp
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmul : p.minFac * p.minFac ≤ p := by simpa only [sq] using hsq
  have hpr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have h2 : 2 ≤ p.minFac := hpr.two_le
  have hlim : p.minFac < if p < 400 then 20 else p := by
    split_ifs with hp400
    · by_contra hge
      have : 20 * 20 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    · nlinarith
  exact hdiv p.minFac (List.mem_range.mpr hlim) h2 hmul (Nat.minFac_dvd p)

private lemma inv_le_ceilDiv {a : ℕ} (ha : 0 < a) :
    (a : ℝ)⁻¹ ≤ (((10000 + a - 1) / a : ℕ) : ℝ) / 10000 := by
  have hlt : 10000 + a - 1 < a * ((10000 + a - 1) / a + 1) :=
    Nat.lt_mul_div_succ (10000 + a - 1) ha
  have hnat : 10000 ≤ ((10000 + a - 1) / a) * a := by
    have hmul : a * ((10000 + a - 1) / a + 1) = ((10000 + a - 1) / a) * a + a := by ring
    omega
  have hreal : (10000 : ℝ) ≤ (((10000 + a - 1) / a : ℕ) : ℝ) * (a : ℝ) := by
    exact_mod_cast hnat
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  rw [inv_eq_one_div, div_le_div_iff₀ ha_pos (by norm_num)]
  linarith

private lemma one_sub_inv_le_sub_div {a : ℕ} (ha : 1 ≤ a) :
    (1 : ℝ) - (a : ℝ)⁻¹ ≤ ((10000 - 10000 / a : ℕ) : ℝ) / 10000 := by
  have hdiv_le : 10000 / a ≤ 10000 := Nat.div_le_self 10000 a
  have hmul : (10000 / a) * a ≤ 10000 := Nat.div_mul_le_self 10000 a
  have hmul_r : ((10000 / a : ℕ) : ℝ) * (a : ℝ) ≤ 10000 := by exact_mod_cast hmul
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hinv : ((10000 / a : ℕ) : ℝ) / 10000 ≤ (a : ℝ)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) ha_pos]
    linarith
  rw [Nat.cast_sub hdiv_le]
  push_cast
  linarith

private lemma list_sum_map_le :
    ∀ {α : Type*} {l : List α} (f g : α → ℝ), (∀ x ∈ l, f x ≤ g x) →
      (l.map f).sum ≤ (l.map g).sum
  | _, [], _, _, _ => by simp
  | _, a :: t, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (list_sum_map_le f g fun x hx ↦ h x (by simp [hx]))

private lemma list_sum_map_div :
    ∀ {α : Type*} (l : List α) (f : α → ℕ),
      (l.map (fun x ↦ (f x : ℝ) / 10000)).sum = ((l.map f).sum : ℝ) / 10000
  | _, [], _ => by simp
  | _, a :: t, f => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [list_sum_map_div t f, add_div]

private lemma sum_map_le_of_prefix_le :
    ∀ {l₁ l₂ : List ℕ}, l₁.length ≤ l₂.length →
      ∀ (f g : ℕ → ℝ), (∀ a b, 0 < a → a ≤ b → f b ≤ f a) →
      (∀ a, 0 < a → f a ≤ g a) → (∀ b ∈ l₂, 0 ≤ g b) →
      (∀ a ∈ l₁, 0 < a) → (∀ b ∈ l₂, 0 < b) →
      (∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₂[i] ≤ l₁[i]) →
      (l₁.map f).sum ≤ (l₂.map g).sum
  | [], l₂, _, _, g, _, _, hg_nn, _, _, _ => by
    simp only [List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hg_nn b hb
  | _ :: _, [], hlen, _, _, _, _, _, _, _, _ => by simp at hlen
  | a :: t₁, b :: t₂, hlen, f, g, hf_anti, hf_le_g, hg_nn, hl₁_pos, hl₂_pos, hget => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    have _ha_pos : 0 < a := hl₁_pos a (by simp)
    have hb_pos : 0 < b := hl₂_pos b (by simp)
    have hba : b ≤ a := hget 0 (by simp) (by simp)
    have hhead : f a ≤ g b := (hf_anti b a hb_pos hba).trans (hf_le_g b hb_pos)
    have htail := sum_map_le_of_prefix_le hlen f g hf_anti hf_le_g
      (fun x hx ↦ hg_nn x (by simp [hx]))
      (fun x hx ↦ hl₁_pos x (by simp [hx]))
      (fun x hx ↦ hl₂_pos x (by simp [hx]))
      fun i h1 h2 ↦ by
        have hstep := hget (i + 1) (by simp [h1]) (by simp [h2])
        simpa only [List.getElem_cons_succ] using hstep
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add hhead htail

private lemma smallPrimes12_get_le_of_pairwise {qs : List ℕ}
    (hpair : qs.Pairwise (· < ·)) (hpr : ∀ p ∈ qs, Nat.Prime p) :
    ∀ i (hi1 : i < smallPrimes12.length) (hi2 : i < qs.length),
      smallPrimes12[i] ≤ qs[i] := by
  intro i
  induction i with
  | zero =>
    intro _ hi2
    exact (hpr _ (List.getElem_mem hi2)).two_le
  | succ i ih =>
    intro hi1 hi2
    have hi1' : i < smallPrimes12.length := by omega
    have hi2' : i < qs.length := by omega
    have hprev := ih hi1' hi2'
    have hqs_lt : qs[i] < qs[i + 1] :=
      (List.pairwise_iff_getElem.mp hpair) i (i + 1) hi2' hi2 (by omega)
    have hlt_next : smallPrimes12[i] < qs[i + 1] := lt_of_le_of_lt hprev hqs_lt
    by_cases h37 : qs[i + 1] ≤ 37
    · have hmem : qs[i + 1] ∈ smallPrimes12 :=
        prime_mem_smallPrimes12 _ (List.mem_range.mpr (by omega))
          (hpr _ (List.getElem_mem hi2))
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      have hki : i < k := by
        by_contra hle
        have hle' : k ≤ i := by omega
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · omega
        · have hbad : smallPrimes12[k] < smallPrimes12[i] :=
            (List.pairwise_iff_getElem.mp smallPrimes12_pairwise) k i hk hi1' hlt
          omega
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ k) with rfl | hlt
      · exact hkeq.le
      · have hle_sp : smallPrimes12[i + 1] < smallPrimes12[k] :=
          (List.pairwise_iff_getElem.mp smallPrimes12_pairwise) (i + 1) k hi1 hk hlt
        omega
    · have hsp_le : smallPrimes12[i + 1] ≤ 37 :=
        smallPrimes12_le _ (List.getElem_mem hi1)
      omega

private lemma list_prod_le_of_forall_getElem :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      (∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) →
      l₁.prod ≤ l₂.prod
  | [], [], _, _ => by simp
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: t₁, b :: t₂, hlen, hle => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hab : a ≤ b := hle 0 (by simp) (by simp)
    have ht : t₁.prod ≤ t₂.prod := list_prod_le_of_forall_getElem hlen fun i h1 h2 ↦ by
      have hstep := hle (i + 1) (by simp [h1]) (by simp [h2])
      simpa only [List.getElem_cons_succ] using hstep
    simpa only [List.prod_cons] using Nat.mul_le_mul hab ht

private lemma list_prod_take_le_prod {l : List ℕ} (k : ℕ) (hpos : ∀ a ∈ l, 1 ≤ a) :
    (l.take k).prod ≤ l.prod := by
  have hsplit : l.take k ++ l.drop k = l := List.take_append_drop k l
  have hprod : (l.take k).prod * (l.drop k).prod = l.prod := by
    rw [← List.prod_append, hsplit]
  have hdrop_pos : 1 ≤ (l.drop k).prod := by
    have hmem : ∀ a ∈ l.drop k, 1 ≤ a := fun a ha ↦ hpos a (List.mem_of_mem_drop ha)
    have haux : ∀ m : List ℕ, (∀ a ∈ m, 1 ≤ a) → 1 ≤ m.prod := fun m ↦ by
      induction m with
      | nil => intro _; simp
      | cons a t ih =>
        intro hm
        simp only [List.prod_cons]
        exact Nat.succ_le_of_lt
          (Nat.mul_pos (hm a (by simp)) (ih fun x hx ↦ hm x (by simp [hx])))
    exact haux (l.drop k) hmem
  rw [← hprod]
  exact Nat.le_mul_of_pos_right _ hdrop_pos

private lemma primeFactors_sort_spec (N : ℕ) :
    let qs := N.primeFactors.sort (· ≤ ·)
    qs.Nodup ∧ qs.Pairwise (· < ·) ∧ qs.toFinset = N.primeFactors ∧
      (∀ p ∈ qs, Nat.Prime p) ∧ qs.prod = ∏ p ∈ N.primeFactors, p := by
  intro qs
  have hnodup : qs.Nodup := Finset.sort_nodup _ _
  have hpair_le : qs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hpair_lt : qs.Pairwise (· < ·) :=
    (hpair_le.and (List.nodup_iff_pairwise_ne.mp hnodup)).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hfin : qs.toFinset = N.primeFactors := by
    ext p
    simp [qs]
  have hpr : ∀ p ∈ qs, Nat.Prime p := fun p hp ↦
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
  have hprod : qs.prod = ∏ p ∈ N.primeFactors, p := by
    have h := List.prod_toFinset (id : ℕ → ℕ) hnodup
    rw [List.map_id, hfin] at h
    exact h.symm
  exact ⟨hnodup, hpair_lt, hfin, hpr, hprod⟩

private lemma primeFactors_card_le_of_lt_prod {N om : ℕ} (hN : 0 < N)
    (hom : om < smallPrimes12.length) (hlt : N < (smallPrimes12.take (om + 1)).prod) :
    N.primeFactors.card ≤ om := by
  let qs := N.primeFactors.sort (· ≤ ·)
  obtain ⟨hnodup, hpair_lt, hfin, hpr, hprod⟩ := primeFactors_sort_spec N
  have hlen : qs.length = N.primeFactors.card := by
    rw [← hfin, List.toFinset_card_of_nodup hnodup]
  by_contra hgt
  have _hle : om + 1 ≤ qs.length := by omega
  have hlen_eq : (smallPrimes12.take (om + 1)).length = (qs.take (om + 1)).length := by
    rw [List.length_take, List.length_take]
    omega
  have htake_le : (smallPrimes12.take (om + 1)).prod ≤ (qs.take (om + 1)).prod := by
    refine list_prod_le_of_forall_getElem hlen_eq fun i h1 h2 ↦ ?_
    simp only [List.getElem_take]
    have hi1 : i < smallPrimes12.length := by
      rw [List.length_take] at h1
      omega
    have hi2 : i < qs.length := by
      rw [List.length_take] at h2
      omega
    exact smallPrimes12_get_le_of_pairwise hpair_lt hpr i hi1 hi2
  have htake_prod : (qs.take (om + 1)).prod ≤ qs.prod :=
    list_prod_take_le_prod (om + 1) fun p hp ↦ (hpr p hp).pos
  have hprod_N : qs.prod ≤ N := by
    rw [hprod]
    exact Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  omega

private lemma prime_dvd_list_prod :
    ∀ {p : ℕ} (_ : Nat.Prime p) {l : List ℕ}, p ∣ l.prod → ∃ x ∈ l, p ∣ x
  | p, hp, [], hd => absurd hd (by simpa using hp.not_dvd_one)
  | p, hp, x :: t, hd => by
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hpx | hpt
    · exact ⟨x, by simp, hpx⟩
    · obtain ⟨y, hy, hpy⟩ := prime_dvd_list_prod hp hpt
      exact ⟨y, by simp [hy], hpy⟩

private lemma split_nodup_list {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (k : ℕ) :
    (l.drop k).toFinset ⊆ l.toFinset ∧
      l.toFinset \ (l.drop k).toFinset = (l.take k).toFinset ∧
      (l.take k).toFinset.card = min k l.length := by
  have hsub : (l.drop k).toFinset ⊆ l.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hdisj : (l.take k).Disjoint (l.drop k) := List.disjoint_take_drop hl (le_refl k)
  have hsdiff : l.toFinset \ (l.drop k).toFinset = (l.take k).toFinset := by
    ext x
    simp only [Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hnd⟩
      have hsplit : x ∈ l.take k ++ l.drop k := by rwa [List.take_append_drop]
      rcases List.mem_append.mp hsplit with h | h
      · exact h
      · exact absurd h hnd
    · intro hx
      exact ⟨List.mem_of_mem_take hx, fun hd ↦ hdisj hx hd⟩
  have hcard : (l.take k).toFinset.card = min k l.length := by
    rw [List.toFinset_card_of_nodup (hl.sublist (List.take_sublist k l)), List.length_take]
  exact ⟨hsub, hsdiff, hcard⟩

private lemma count_flatMap_replicate_nodup :
    ∀ {r : List ℕ}, r.Nodup → ∀ (f : ℕ → ℕ) (x : ℕ),
      ((r.flatMap (fun d ↦ List.replicate (f d) d)).count x) = if x ∈ r then f x else 0
  | [], _, _, _ => by simp
  | a :: t, hnd, f, x => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, List.count_replicate,
      count_flatMap_replicate_nodup hnd.2 f x]
    by_cases hxa : x = a
    · subst hxa
      simp [hnd.1]
    · have hax : a ≠ x := Ne.symm hxa
      have hmem : (x ∈ a :: t) ↔ (x ∈ t) := by simp [hxa]
      simp [hax, hmem]

private lemma pairwise_flatMap_replicate_range (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).flatMap (fun d ↦ List.replicate (f d) d)).Pairwise (· ≤ ·)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.pairwise_append]
    refine ⟨pairwise_flatMap_replicate_range f m, ?_, ?_⟩
    · simp only [List.pairwise_replicate]
      exact Or.inr le_rfl
    · intro a ha b hb
      rw [List.mem_flatMap] at ha
      obtain ⟨d, hd, hda⟩ := ha
      rw [List.mem_replicate] at hda
      rw [List.mem_replicate] at hb
      have hdm : d < m := List.mem_range.mp hd
      omega

private lemma polyFactorDegrees_sorted_eq {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : 1 ≤ n) :
    let I : Finset F[X] := PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])
    let I_list : List F[X] := I.toList.mergeSort (fun f g ↦ decide (f.natDegree ≤ g.natDegree))
    let rawDegs := PaperLib.Polynomial.polyFactorDegrees (Nat.card F) n
    I_list.Nodup ∧ (by classical exact I_list.toFinset = I) ∧
      I_list.map Polynomial.natDegree =
        (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d) := by
  classical
  intro I I_list rawDegs
  have hperm : I_list.Perm I.toList := List.mergeSort_perm _ _
  have hnodup : I_list.Nodup := hperm.nodup_iff.mpr I.nodup_toList
  have htoFinset : I_list.toFinset = I := by
    rw [List.toFinset_eq_of_perm _ _ hperm]
    ext x
    simp
  have hpair_I : I_list.Pairwise (fun f g : F[X] ↦ f.natDegree ≤ g.natDegree) := by
    have hp := List.pairwise_mergeSort
      (le := fun f g : F[X] ↦ decide (f.natDegree ≤ g.natDegree))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) I.toList
    exact hp.imp fun hab ↦ by simpa only [decide_eq_true_eq] using hab
  have hpair_deg1 : (I_list.map Polynomial.natDegree).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr hpair_I
  let degs := (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
  have hpair_deg2 : degs.Pairwise (· ≤ ·) := pairwise_flatMap_replicate_range _ _
  have hmult_raw : (I_list.map Polynomial.natDegree : Multiset ℕ) = (rawDegs : Multiset ℕ) := by
    have h1 : (I_list.map Polynomial.natDegree : Multiset ℕ) =
        I.val.map Polynomial.natDegree := by
      rw [Multiset.coe_eq_coe.mpr (hperm.map _)]
      change ((I.toList : Multiset F[X]).map Polynomial.natDegree) = _
      rw [Finset.coe_toList]
    rw [h1, PaperLib.Polynomial.polyFactorDegrees_eq_map_natDegree hn]
  have hperm_raw : (I_list.map Polynomial.natDegree).Perm rawDegs :=
    Multiset.coe_eq_coe.mp hmult_raw
  have hle_n : ∀ d ∈ rawDegs, d ≤ n := fun d hd ↦ by
    have hd' : d ∈ I_list.map Polynomial.natDegree := hperm_raw.symm.mem_iff.mp hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hd'
    have hfI : f ∈ I := htoFinset ▸ List.mem_toFinset.mpr hf
    have hf_dvd : f ∣ (X ^ n - 1 : F[X]) :=
      (PaperLib.Polynomial.mem_monicIrredFactors.mp hfI).2.2.2
    have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
    have hdeg_le := natDegree_le_of_dvd hf_dvd hXn0
    have hXn_deg : (X ^ n - 1 : F[X]).natDegree = n := by
      simpa using natDegree_X_pow_sub_C (n := n) (1 : F)
    omega
  have hperm_degs : rawDegs.Perm degs := by
    rw [List.perm_iff_count]
    intro x
    rw [count_flatMap_replicate_nodup List.nodup_range]
    by_cases hxn : x < n + 1
    · simp [List.mem_range.mpr hxn]
    · have hxnot : x ∉ rawDegs := fun hx ↦ hxn (Nat.lt_succ_of_le (hle_n x hx))
      have hcnt : rawDegs.count x = 0 := List.count_eq_zero.mpr hxnot
      simp [List.mem_range, hxn, hcnt]
  have hperm_final : (I_list.map Polynomial.natDegree).Perm degs := hperm_raw.trans hperm_degs
  have _ : Std.Antisymm (α := ℕ) (· ≤ ·) := ⟨fun _ _ h1 h2 ↦ le_antisymm h1 h2⟩
  exact ⟨hnodup, htoFinset, hperm_final.eq_of_pairwise' hpair_deg1 hpair_deg2⟩

private lemma sieve_real_ineq {m a_act a b delta_num sp_num sg_num : ℕ}
    (ha_pos : 1 ≤ a_act) (ha : a_act ≤ a) (hb : 2 ≤ b) (hd_pos : 0 < delta_num)
    (hlhs : (delta_num * (a - 1) * (b - 1) + sp_num * a * (b - 1) +
        sg_num * (a - 1) * b) ^ 2 < delta_num ^ 2 * m)
    {δ sP sG : ℝ} (hδ : (delta_num : ℝ) / 10000 ≤ δ)
    (hsP : sP ≤ (sp_num : ℝ) / 10000) (hsG : sG ≤ (sg_num : ℝ) / 10000) :
    δ * ((a_act : ℝ) - 1) * ((b : ℝ) - 1) + sP * (a_act : ℝ) * ((b : ℝ) - 1) +
        sG * ((a_act : ℝ) - 1) * (b : ℝ) < δ * Real.sqrt m := by
  have ha1 : 1 ≤ a := ha_pos.trans ha
  have hb1 : 1 ≤ b := by omega
  have hlhs_r : ((delta_num * (a - 1) * (b - 1) + sp_num * a * (b - 1) +
      sg_num * (a - 1) * b : ℕ) : ℝ) ^ 2 < ((delta_num : ℝ) * Real.sqrt m) ^ 2 := by
    have hlt : ((delta_num * (a - 1) * (b - 1) + sp_num * a * (b - 1) +
        sg_num * (a - 1) * b : ℕ) : ℝ) ^ 2 < (delta_num : ℝ) ^ 2 * (m : ℝ) := by
      exact_mod_cast hlhs
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  have hsqrt_lt :
      ((delta_num : ℝ) * ((a : ℝ) - 1) * ((b : ℝ) - 1) + (sp_num : ℝ) * (a : ℝ) * ((b : ℝ) - 1) +
        (sg_num : ℝ) * ((a : ℝ) - 1) * (b : ℝ)) < (delta_num : ℝ) * Real.sqrt m := by
    have h0 : 0 ≤ (delta_num : ℝ) * Real.sqrt m :=
      mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hcast : ((delta_num * (a - 1) * (b - 1) + sp_num * a * (b - 1) +
        sg_num * (a - 1) * b : ℕ) : ℝ) =
        (delta_num : ℝ) * ((a : ℝ) - 1) * ((b : ℝ) - 1) + (sp_num : ℝ) * (a : ℝ) * ((b : ℝ) - 1) +
          (sg_num : ℝ) * ((a : ℝ) - 1) * (b : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_sub hb1, Nat.cast_one]
    rw [hcast] at hlhs_r
    exact lt_of_pow_lt_pow_left₀ 2 h0 hlhs_r
  have _hdiv10000 :
      ((delta_num : ℝ) / 10000) * ((a : ℝ) - 1) * ((b : ℝ) - 1) +
        ((sp_num : ℝ) / 10000) * (a : ℝ) * ((b : ℝ) - 1) +
        ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) * (b : ℝ) <
      ((delta_num : ℝ) / 10000) * Real.sqrt m := by
    linarith
  have hd_rpos : (0 : ℝ) < (delta_num : ℝ) / 10000 := by
    have : (0 : ℝ) < delta_num := by exact_mod_cast hd_pos
    linarith
  have hrem_pos : 0 < Real.sqrt m - ((a : ℝ) - 1) * ((b : ℝ) - 1) := by
    have hsp0 : 0 ≤ ((sp_num : ℝ) / 10000) * (a : ℝ) * ((b : ℝ) - 1) := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      positivity
    have hsg0 : 0 ≤ ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) * (b : ℝ) := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      positivity
    nlinarith
  have ha_act_le : (a_act : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_act_1 : (1 : ℝ) ≤ (a_act : ℝ) := by exact_mod_cast ha_pos
  have hb_1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have h1 : sP * (a_act : ℝ) * ((b : ℝ) - 1) ≤
      ((sp_num : ℝ) / 10000) * (a : ℝ) * ((b : ℝ) - 1) := by
    have hsp_nn : 0 ≤ (sp_num : ℝ) / 10000 := by positivity
    have hb_sub : 0 ≤ (b : ℝ) - 1 := sub_nonneg.mpr hb_1
    have hm1 : sP * (a_act : ℝ) ≤ ((sp_num : ℝ) / 10000) * (a : ℝ) :=
      mul_le_mul hsP ha_act_le (by positivity) hsp_nn
    exact mul_le_mul_of_nonneg_right hm1 hb_sub
  have h2 : sG * ((a_act : ℝ) - 1) * (b : ℝ) ≤
      ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) * (b : ℝ) := by
    have hsg_nn : 0 ≤ (sg_num : ℝ) / 10000 := by positivity
    have hm1 : sG * ((a_act : ℝ) - 1) ≤ ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) :=
      mul_le_mul hsG (by linarith) (sub_nonneg.mpr ha_act_1) hsg_nn
    exact mul_le_mul_of_nonneg_right hm1 (Nat.cast_nonneg b)
  have h3 : ((delta_num : ℝ) / 10000) * (Real.sqrt m - ((a : ℝ) - 1) * ((b : ℝ) - 1)) ≤
      δ * (Real.sqrt m - ((a_act : ℝ) - 1) * ((b : ℝ) - 1)) := by
    have hprod_le : ((a_act : ℝ) - 1) * ((b : ℝ) - 1) ≤ ((a : ℝ) - 1) * ((b : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hb_1)
    exact mul_le_mul hδ (by linarith) hrem_pos.le (hd_rpos.le.trans hδ)
  linarith

private lemma sieve_empty_real_ineq {m a_act a delta_num sg_num : ℕ}
    (hm : 2 ≤ m) (ha_pos : 1 ≤ a_act) (ha : a_act ≤ a) (hd_pos : 0 < delta_num)
    (hlhs : (sg_num * (a - 1)) ^ 2 * m < delta_num ^ 2 * (m - 1) ^ 2)
    {δ sG : ℝ} (hδ : (delta_num : ℝ) / 10000 ≤ δ) (hsG : sG ≤ (sg_num : ℝ) / 10000) :
    sG * ((a_act : ℝ) - 1) * Real.sqrt m < δ * ((m : ℝ) - 1) := by
  have ha1 : 1 ≤ a := ha_pos.trans ha
  have hm1 : 1 ≤ m := by omega
  have hlhs_r : ((sg_num : ℝ) * ((a : ℝ) - 1) * Real.sqrt m) ^ 2 <
      ((delta_num : ℝ) * ((m : ℝ) - 1)) ^ 2 := by
    have hcast : (((sg_num * (a - 1)) ^ 2 * m : ℕ) : ℝ) <
        (((delta_num ^ 2 * (m - 1) ^ 2 : ℕ)) : ℝ) := Nat.cast_lt.mpr hlhs
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub ha1, Nat.cast_one,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hm1, Nat.cast_one] at hcast
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_pow]
    linarith
  have hsqrt_lt : (sg_num : ℝ) * ((a : ℝ) - 1) * Real.sqrt m < (delta_num : ℝ) * ((m : ℝ) - 1) := by
    have h0 : 0 ≤ (delta_num : ℝ) * ((m : ℝ) - 1) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      positivity
    exact lt_of_pow_lt_pow_left₀ 2 h0 hlhs_r
  have _hdiv10000 : ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) * Real.sqrt m <
      ((delta_num : ℝ) / 10000) * ((m : ℝ) - 1) := by
    linarith
  have ha_act_le : (a_act : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_act_1 : (1 : ℝ) ≤ (a_act : ℝ) := by exact_mod_cast ha_pos
  have hleft : sG * ((a_act : ℝ) - 1) * Real.sqrt m ≤
      ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) * Real.sqrt m := by
    have hm1' : sG * ((a_act : ℝ) - 1) ≤ ((sg_num : ℝ) / 10000) * ((a : ℝ) - 1) :=
      mul_le_mul hsG (by linarith) (sub_nonneg.mpr ha_act_1) (by positivity)
    exact mul_le_mul_of_nonneg_right hm1' (Real.sqrt_nonneg m)
  have hright : ((delta_num : ℝ) / 10000) * ((m : ℝ) - 1) ≤ δ * ((m : ℝ) - 1) := by
    have hm_sub : 0 ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    exact mul_le_mul_of_nonneg_right hδ hm_sub
  linarith

private lemma exists_isMFree_and_isGFree_of_prime_split
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {P : Finset ℕ} (hP : P ⊆ (Nat.card E - 1).primeFactors)
    {s gKeep pSum gSum spNum : ℕ}
    (hAs : ((Nat.card E - 1).primeFactors \ P).card ≤ s)
    (hgKeep : gKeep ≤ ((List.range (Module.finrank F E + 1)).flatMap
      (fun d ↦ List.replicate
        ((PaperLib.Polynomial.polyFactorDegrees (Nat.card F) (Module.finrank F E)).count d)
          d)).length)
    (hpSum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤ (pSum : ℝ) / 10000)
    (hsP : ∑ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ (spNum : ℝ) / 10000)
    (hdelta_lt : pSum + gSum < 10000)
    (hgSum_eq : gSum = ((((List.range (Module.finrank F E + 1)).flatMap
      (fun d ↦ List.replicate
        ((PaperLib.Polynomial.polyFactorDegrees (Nat.card F) (Module.finrank F E)).count d)
          d)).drop gKeep).map (fun d ↦ (10000 + Nat.card F ^ d - 1) / (Nat.card F ^ d))).sum)
    (hrhs :
      let rawDegs := PaperLib.Polynomial.polyFactorDegrees (Nat.card F) (Module.finrank F E)
      let degs := (List.range (Module.finrank F E + 1)).flatMap
        (fun d ↦ List.replicate (rawDegs.count d) d)
      let gDegs := degs.drop gKeep
      let delta := 10000 - pSum - gSum
      let sG := (gDegs.map (fun d ↦ 10000 - 10000 / (Nat.card F ^ d))).sum
      let a := 2 ^ s
      let b := 2 ^ gKeep
      let m := Nat.card F ^ Module.finrank F E
      if gKeep = 0 then (sG * (a - 1)) ^ 2 * m < delta ^ 2 * (m - 1) ^ 2
      else (delta * (a - 1) * (b - 1) + spNum * a * (b - 1) + sG * (a - 1) * b) ^ 2 <
        delta ^ 2 * m) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  set q := Nat.card F
  set n := Module.finrank F E
  have hq_pos : 0 < q := Nat.card_pos
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hE_card : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hE_two : 2 ≤ Nat.card E := Finite.one_lt_card
  let I : Finset F[X] := PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])
  let I_list : List F[X] := I.toList.mergeSort (fun f g ↦ decide (f.natDegree ≤ g.natDegree))
  let degs : List ℕ := (List.range (n + 1)).flatMap
    (fun d ↦ List.replicate ((PaperLib.Polynomial.polyFactorDegrees q n).count d) d)
  obtain ⟨hI_nodup, hI_fin, hI_deg⟩ := polyFactorDegrees_sorted_eq (F := F) hn_pos
  change I_list.Nodup at hI_nodup
  change I_list.toFinset = I at hI_fin
  change I_list.map Polynomial.natDegree = degs at hI_deg
  let G_list : List F[X] := I_list.drop gKeep
  let G : Finset F[X] := G_list.toFinset
  have hG_nodup : G_list.Nodup := hI_nodup.sublist (List.drop_sublist gKeep I_list)
  obtain ⟨hG_sub, hI₀_eq, hI₀_card⟩ := split_nodup_list hI_nodup gKeep
  rw [hI_fin] at hG_sub hI₀_eq
  have hG_sub' : G ⊆ @Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors := by
    intro h hh
    have hhI : h ∈ I := hG_sub hh
    rw [PaperLib.Polynomial.mem_monicIrredFactors] at hhI
    exact Finset.mem_filter.mpr
      ⟨(PaperLib.Polynomial.mem_monicDivisors hhI.1).mpr ⟨hhI.2.1, hhI.2.2.2⟩, hhI.2.2.1⟩
  have hI₀_eq' : (@Finset.filter F[X] Irreducible (Classical.decPred _)
      (X ^ n - 1 : F[X]).monicDivisors) \ G = (I_list.take gKeep).toFinset := by
    rw [← hI₀_eq]
    congr 1
    ext h
    simp only [I, PaperLib.Polynomial.mem_monicIrredFactors, Finset.mem_filter,
      mem_monicDivisors_iff]
    tauto
  let gDegs : List ℕ := degs.drop gKeep
  have hG_map_deg : G_list.map Polynomial.natDegree = gDegs := by
    dsimp only [G_list, gDegs]
    rw [List.map_drop, hI_deg]
  have hG_sum_bound :
      ∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹ ≤ (gSum : ℝ) / 10000 := by
    rw [hgSum_eq]
    change ∑ h ∈ G_list.toFinset, ((q : ℝ) ^ h.natDegree)⁻¹ ≤ _
    rw [List.sum_toFinset _ hG_nodup]
    have hmap : (G_list.map (fun h : F[X] ↦ ((q : ℝ) ^ h.natDegree)⁻¹)).sum =
        (gDegs.map (fun d ↦ ((q : ℝ) ^ d)⁻¹)).sum := by
      rw [← hG_map_deg, List.map_map]
      rfl
    rw [hmap, ← list_sum_map_div gDegs (fun d ↦ (10000 + q ^ d - 1) / (q ^ d))]
    exact list_sum_map_le _ _ fun d _ ↦ by
      simpa only [Nat.cast_pow] using inv_le_ceilDiv (pow_pos hq_pos d)
  let sG_nat : ℕ := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
  have hSG_bound :
      ∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹) ≤ (sG_nat : ℝ) / 10000 := by
    change ∑ h ∈ G_list.toFinset, (1 - ((q : ℝ) ^ h.natDegree)⁻¹) ≤ _
    rw [List.sum_toFinset _ hG_nodup]
    have hmap : (G_list.map (fun h : F[X] ↦ (1 : ℝ) - ((q : ℝ) ^ h.natDegree)⁻¹)).sum =
        (gDegs.map (fun d ↦ (1 : ℝ) - ((q : ℝ) ^ d)⁻¹)).sum := by
      rw [← hG_map_deg, List.map_map]
      rfl
    rw [hmap, ← list_sum_map_div gDegs (fun d ↦ 10000 - 10000 / (q ^ d))]
    exact list_sum_map_le _ _ fun d _ ↦ by
      simpa only [Nat.cast_pow] using one_sub_inv_le_sub_div (Nat.one_le_pow d q hq_pos)
  let delta_nat := 10000 - pSum - gSum
  have hdelta_pos : 0 < delta_nat := by omega
  have hdelta_le : (delta_nat : ℝ) / 10000 ≤
      1 - (∑ p ∈ P, (p : ℝ)⁻¹) - (∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹) := by
    have hcast : ((delta_nat : ℝ) / 10000) =
        1 - (pSum : ℝ) / 10000 - (gSum : ℝ) / 10000 := by
      dsimp only [delta_nat]
      rw [Nat.cast_sub (by omega : gSum ≤ 10000 - pSum), Nat.cast_sub (by omega : pSum ≤ 10000)]
      push_cast
      ring
    linarith
  have hdelta_rpos : 0 < 1 - (∑ p ∈ P, (p : ℝ)⁻¹) - (∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹) := by
    have : (0 : ℝ) < (delta_nat : ℝ) / 10000 := by
      have : (0 : ℝ) < delta_nat := by exact_mod_cast hdelta_pos
      linarith
    linarith
  let a_act := 2 ^ ((Nat.card E - 1).primeFactors \ P).card
  have ha_act_pos : 1 ≤ a_act := Nat.one_le_pow _ 2 (by decide)
  have ha_act_le : a_act ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hAs
  have hA_eq : (2 : ℝ) ^ ((Nat.card E - 1).primeFactors \ P).card = (a_act : ℝ) := by
    dsimp only [a_act]
    push_cast
    rfl
  by_cases hg0 : gKeep = 0
  · have hrhs_e : (sG_nat * (2 ^ s - 1)) ^ 2 * q ^ n < delta_nat ^ 2 * (q ^ n - 1) ^ 2 := by
      simpa [hg0, q, n, degs, gDegs, delta_nat, sG_nat] using hrhs
    have hI₀_emp : (@Finset.filter F[X] Irreducible (Classical.decPred _)
        (X ^ n - 1 : F[X]).monicDivisors) \ G = ∅ := by
      rw [hI₀_eq', hg0]
      simp
    have hineq := sieve_empty_real_ineq (hE_card ▸ hE_two) ha_act_pos ha_act_le hdelta_pos hrhs_e
      hdelta_le hSG_bound
    rw [← hE_card] at hineq
    have hineq' : (∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)) *
        ((2 : ℝ) ^ ((Nat.card E - 1).primeFactors \ P).card - 1) * Real.sqrt (Nat.card E) <
        (1 - (∑ p ∈ P, (p : ℝ)⁻¹) - (∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹)) *
          ((Nat.card E : ℝ) - 1) := by
      simpa only [hA_eq] using hineq
    exact exists_isMFree_and_isGFree_of_sieve_empty hP hG_sub' hI₀_emp hdelta_rpos hineq'
  · have hrhs_ne : (delta_nat * (2 ^ s - 1) * (2 ^ gKeep - 1) +
        spNum * 2 ^ s * (2 ^ gKeep - 1) + sG_nat * (2 ^ s - 1) * 2 ^ gKeep) ^ 2 <
        delta_nat ^ 2 * q ^ n := by
      simpa [hg0, q, n, degs, gDegs, delta_nat, sG_nat] using hrhs
    have hI₀_card' : ((@Finset.filter F[X] Irreducible (Classical.decPred _)
        (X ^ n - 1 : F[X]).monicDivisors) \ G).card = gKeep := by
      rw [hI₀_eq', hI₀_card, min_eq_left]
      change gKeep ≤ degs.length at hgKeep
      rw [← hI_deg, List.length_map] at hgKeep
      exact hgKeep
    have hI₀_ne : ((@Finset.filter F[X] Irreducible (Classical.decPred _)
        (X ^ n - 1 : F[X]).monicDivisors) \ G).Nonempty :=
      Finset.card_pos.mp (hI₀_card' ▸ Nat.pos_of_ne_zero hg0)
    have hb2 : 2 ≤ 2 ^ gKeep := by
      have : 1 ≤ gKeep := Nat.pos_of_ne_zero hg0
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ gKeep := Nat.pow_le_pow_right (by decide) this
    have hineq := sieve_real_ineq ha_act_pos ha_act_le hb2 hdelta_pos hrhs_ne hdelta_le
      hsP hSG_bound
    rw [← hE_card] at hineq
    have hB_eq : (2 : ℝ) ^ ((@Finset.filter F[X] Irreducible (Classical.decPred _)
        (X ^ n - 1 : F[X]).monicDivisors) \ G).card = ((2 ^ gKeep : ℕ) : ℝ) := by
      rw [hI₀_card']; push_cast; rfl
    have hineq' :
        (1 - (∑ p ∈ P, (p : ℝ)⁻¹) - (∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹)) *
            ((2 : ℝ) ^ ((Nat.card E - 1).primeFactors \ P).card - 1) *
            ((2 : ℝ) ^ ((@Finset.filter F[X] Irreducible (Classical.decPred _)
              (X ^ n - 1 : F[X]).monicDivisors) \ G).card - 1) +
          (∑ p ∈ P, (1 - (p : ℝ)⁻¹)) * (2 : ℝ) ^ ((Nat.card E - 1).primeFactors \ P).card *
            ((2 : ℝ) ^ ((@Finset.filter F[X] Irreducible (Classical.decPred _)
              (X ^ n - 1 : F[X]).monicDivisors) \ G).card - 1) +
          (∑ h ∈ G, (1 - ((q : ℝ) ^ h.natDegree)⁻¹)) *
            ((2 : ℝ) ^ ((Nat.card E - 1).primeFactors \ P).card - 1) *
            (2 : ℝ) ^ ((@Finset.filter F[X] Irreducible (Classical.decPred _)
              (X ^ n - 1 : F[X]).monicDivisors) \ G).card <
        (1 - (∑ p ∈ P, (p : ℝ)⁻¹) - (∑ h ∈ G, ((q : ℝ) ^ h.natDegree)⁻¹)) *
          Real.sqrt (Nat.card E) := by
      simpa only [hA_eq, hB_eq] using hineq
    exact exists_isMFree_and_isGFree_of_sieve hP hG_sub' hI₀_ne hdelta_rpos hineq'

end Helpers

/-! ### 3. Soundness Theorems for Sieve Certificates -/

section Soundness

/-- **Soundness of `PaperLib.FiniteField.unfactoredSieveCert`**: for any finite field extension
`E / F` with `q = Nat.card F` and `n = Module.finrank F E`, if
`unfactoredSieveCert q n s gKeep = true`, then `E` contains an element that is simultaneously
`(|E| - 1)`-free and `(X^n - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_unfactoredSieveCert
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {s gKeep : ℕ}
    (hcert : unfactoredSieveCert (Nat.card F) (Module.finrank F E) s gKeep = true) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set q := Nat.card F
  set n := Module.finrank F E
  have hq2 : 2 ≤ q := Finite.one_lt_card
  rw [unfactoredSieveCert_def] at hcert
  dsimp only at hcert
  rw [pMin_eq_minFac hq2, decide_eq_true_eq] at hcert
  rcases hcert with ⟨_, _, hs_om, hom12, hqn_le, hgKeep1, hgKeep_len, hdelta_lt, hlhs_lt⟩
  set om : ℕ :=
    ((List.range 12).find? (fun k ↦ decide (q ^ n ≤ (smallPrimes12.take (k + 1)).prod))).getD 12
  have hE_card : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hE_two : 2 ≤ Nat.card E := Finite.one_lt_card
  set N := Nat.card E - 1
  have hN_pos : 0 < N := by omega
  have hN_lt_qn : N < q ^ n := by
    change Nat.card E - 1 < q ^ n
    rw [← hE_card]
    exact Nat.sub_lt (by omega) one_pos
  have hN_lt : N < (smallPrimes12.take (om + 1)).prod := lt_of_lt_of_le hN_lt_qn hqn_le
  have hom_card : N.primeFactors.card ≤ om :=
    primeFactors_card_le_of_lt_prod hN_pos hom12 hN_lt
  let qs := N.primeFactors.sort (· ≤ ·)
  obtain ⟨hqs_nodup, hqs_pair, hqs_fin, hqs_pr, _⟩ := primeFactors_sort_spec N
  have hqs_len : qs.length = N.primeFactors.card := by
    rw [← hqs_fin, List.toFinset_card_of_nodup hqs_nodup]
  let P_list := qs.drop s
  let P := P_list.toFinset
  have hP_nodup : P_list.Nodup := hqs_nodup.sublist (List.drop_sublist s qs)
  obtain ⟨hP_sub, hS₀_eq, hS₀_card⟩ := split_nodup_list hqs_nodup s
  rw [hqs_fin] at hP_sub hS₀_eq
  have hAs : (N.primeFactors \ P).card ≤ s := by
    rw [hS₀_eq, hS₀_card]
    exact min_le_left s qs.length
  let kP := om - s
  let pPrimes := (smallPrimes12.drop s).take kP
  have hpPrimes_len : pPrimes.length = kP := by
    rw [List.length_take, List.length_drop]
    change min (om - s) (12 - s) = om - s
    exact min_eq_left (Nat.sub_le_sub_right hom12.le s)
  have hP_len : P_list.length ≤ pPrimes.length := by
    rw [hpPrimes_len, List.length_drop, hqs_len]
    exact Nat.sub_le_sub_right hom_card s
  have hpPrimes_pos : ∀ p ∈ pPrimes, 0 < p := fun p hp ↦ by
    have hp' : p ∈ smallPrimes12 := List.mem_of_mem_drop (List.mem_of_mem_take hp)
    rcases eq_or_ne p 0 with rfl | h0
    · simp [smallPrimes12] at hp'
    · omega
  have hpSum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤
      (((pPrimes.map (fun a ↦ (10000 + a - 1) / a)).sum : ℕ) : ℝ) / 10000 := by
    change ∑ p ∈ P_list.toFinset, (p : ℝ)⁻¹ ≤ _
    rw [List.sum_toFinset _ hP_nodup,
      ← list_sum_map_div pPrimes (fun a ↦ (10000 + a - 1) / a)]
    refine sum_map_le_of_prefix_le hP_len (fun p ↦ (p : ℝ)⁻¹)
      (fun a ↦ (((10000 + a - 1) / a : ℕ) : ℝ) / 10000)
      (fun a b ha hab ↦ inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hab))
      (fun a ha ↦ inv_le_ceilDiv ha)
      (fun _ _ ↦ by positivity)
      (fun p hp ↦ (hqs_pr p (List.mem_of_mem_drop hp)).pos)
      hpPrimes_pos
      fun i h1 h2 ↦ ?_
    have hi1' : s + i < smallPrimes12.length := by
      have hi_kP : i < kP := hpPrimes_len ▸ h2
      change i < om - s at hi_kP
      have h_si_om : s + i < om := by
        calc s + i < s + (om - s) := Nat.add_lt_add_left hi_kP s
          _ = om := Nat.add_sub_cancel' hs_om
      exact h_si_om.trans hom12
    have hi2' : s + i < qs.length := by
      rw [List.length_drop] at h1
      omega
    have hget_l : pPrimes[i] = smallPrimes12[s + i] := by simp [pPrimes]
    have hget_r : P_list[i] = qs[s + i] := by simp [P_list]
    rw [hget_l, hget_r]
    exact smallPrimes12_get_le_of_pairwise hqs_pair hqs_pr (s + i) hi1' hi2'
  have hsP : ∑ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ ((kP * 10000 : ℕ) : ℝ) / 10000 := by
    have hle1 : ∑ p ∈ P, (1 - (p : ℝ)⁻¹) ≤ ∑ _ ∈ P, (1 : ℝ) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
      linarith
    have hcard : P.card ≤ kP := by
      change P_list.toFinset.card ≤ kP
      rw [List.toFinset_card_of_nodup hP_nodup, List.length_drop, hqs_len]
      exact Nat.sub_le_sub_right hom_card s
    have hcard_r : (P.card : ℝ) ≤ (kP : ℝ) := by exact_mod_cast hcard
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle1
    have h10000 : ((kP * 10000 : ℕ) : ℝ) / 10000 = (kP : ℝ) := by
      push_cast
      ring
    linarith
  have hgKeep_len' : gKeep ≤ ((List.range (n + 1)).flatMap
      (fun d ↦ List.replicate ((PaperLib.Polynomial.polyFactorDegrees q n).count d) d)).length :=
    hgKeep_len
  have hrhs_sq :
      let rawDegs := PaperLib.Polynomial.polyFactorDegrees q n
      let degs := (List.range (n + 1)).flatMap (fun d ↦ List.replicate (rawDegs.count d) d)
      let gDegs := degs.drop gKeep
      let pSum := (pPrimes.map (fun a ↦ (10000 + a - 1) / a)).sum
      let gSum := (gDegs.map (fun d ↦ (10000 + q ^ d - 1) / (q ^ d))).sum
      let delta := 10000 - pSum - gSum
      let sG := (gDegs.map (fun d ↦ 10000 - 10000 / (q ^ d))).sum
      let a := 2 ^ s
      let b := 2 ^ gKeep
      let m := q ^ n
      if gKeep = 0 then (sG * (a - 1)) ^ 2 * m < delta ^ 2 * (m - 1) ^ 2
      else (delta * (a - 1) * (b - 1) + (kP * 10000) * a * (b - 1) + sG * (a - 1) * b) ^ 2 <
        delta ^ 2 * m := by
    have hne : gKeep ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sq, sq]
    exact hlhs_lt
  exact exists_isMFree_and_isGFree_of_prime_split F E hP_sub hAs hgKeep_len' hpSum hsP
    hdelta_lt rfl hrhs_sq

/-- **Soundness of `PaperLib.FiniteField.factoredSieveCert`**: for any finite field extension
`E / F` with `q = Nat.card F` and `n = Module.finrank F E`, if
`factoredSieveCert q n s gKeep factors = true`, then `E` contains an element that is
simultaneously `(|E| - 1)`-free and `(X^n - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_factoredSieveCert
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {s gKeep : ℕ} {factors : List (ℕ × ℕ)}
    (hcert : factoredSieveCert (Nat.card F) (Module.finrank F E) s gKeep factors = true) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set q := Nat.card F
  set n := Module.finrank F E
  have hq2 : 2 ≤ q := Finite.one_lt_card
  rw [factoredSieveCert_def] at hcert
  dsimp only at hcert
  rw [pMin_eq_minFac hq2, decide_eq_true_eq] at hcert
  rcases hcert with ⟨_, _, hpair_lt, hfac_spec, hprod, _, hgKeep_len, hdelta_lt, hrhs⟩
  have hfac_pr : ∀ pe ∈ factors, Nat.Prime pe.1 ∧ 1 ≤ pe.2 := fun pe hpe ↦
    ⟨prime_of_forall_sq_not_dvd (hfac_spec pe hpe).1 (hfac_spec pe hpe).2.2,
      (hfac_spec pe hpe).2.1⟩
  have hE_card : Nat.card E = q ^ n := Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hE_two : 2 ≤ Nat.card E := Finite.one_lt_card
  set N := Nat.card E - 1
  have hN_pos : 0 < N := by omega
  let qs : List ℕ := factors.map Prod.fst
  have hqs_nodup : qs.Nodup :=
    (hpair_lt.imp fun {a b} h ↦ Nat.ne_of_lt h).nodup
  have hqs_pr : ∀ p ∈ qs, Nat.Prime p := fun p hp ↦ by
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hp
    exact (hfac_pr pe hpe).1
  have hprod_N : (factors.map (fun pe ↦ pe.1 ^ pe.2)).prod = N := by
    rw [hprod, ← hE_card]
  have hqs_fin : qs.toFinset = N.primeFactors := by
    ext p
    rw [List.mem_toFinset, Nat.mem_primeFactors]
    constructor
    · intro hp
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hp
      have hpe_s := hfac_pr pe hpe
      have hdvd_pow : pe.1 ∣ pe.1 ^ pe.2 := dvd_pow_self _ (by omega)
      have hdvd_prod : pe.1 ^ pe.2 ∣ (factors.map (fun pe ↦ pe.1 ^ pe.2)).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
      exact ⟨hpe_s.1, hdvd_pow.trans (hprod_N ▸ hdvd_prod), hN_pos.ne'⟩
    · rintro ⟨hp_pr, hp_dvd, _⟩
      rw [← hprod_N] at hp_dvd
      obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod hp_pr hp_dvd
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
      have hp_pe : p ∣ pe.1 := hp_pr.dvd_of_dvd_pow hpx
      have hpe_pr : Nat.Prime pe.1 := (hfac_pr pe hpe).1
      rw [(Nat.prime_dvd_prime_iff_eq hp_pr hpe_pr).mp hp_pe]
      exact List.mem_map.mpr ⟨pe, hpe, rfl⟩
  let P_list := qs.drop s
  let P := P_list.toFinset
  have hP_nodup : P_list.Nodup := hqs_nodup.sublist (List.drop_sublist s qs)
  obtain ⟨hP_sub, hS₀_eq, hS₀_card⟩ := split_nodup_list hqs_nodup s
  rw [hqs_fin] at hP_sub hS₀_eq
  have hAs : (N.primeFactors \ P).card ≤ s := by
    rw [hS₀_eq, hS₀_card]
    exact min_le_left s qs.length
  have hpSum : ∑ p ∈ P, (p : ℝ)⁻¹ ≤
      (((P_list.map (fun a ↦ (10000 + a - 1) / a)).sum : ℕ) : ℝ) / 10000 := by
    change ∑ p ∈ P_list.toFinset, (p : ℝ)⁻¹ ≤ _
    rw [List.sum_toFinset _ hP_nodup,
      ← list_sum_map_div P_list (fun a ↦ (10000 + a - 1) / a)]
    exact list_sum_map_le _ _ fun p hp ↦
      inv_le_ceilDiv (hqs_pr p (List.mem_of_mem_drop hp)).pos
  have hsP : ∑ p ∈ P, (1 - (p : ℝ)⁻¹) ≤
      (((P_list.map (fun p ↦ 10000 - 10000 / p)).sum : ℕ) : ℝ) / 10000 := by
    change ∑ p ∈ P_list.toFinset, (1 - (p : ℝ)⁻¹) ≤ _
    rw [List.sum_toFinset _ hP_nodup,
      ← list_sum_map_div P_list (fun p ↦ 10000 - 10000 / p)]
    exact list_sum_map_le _ _ fun p hp ↦
      one_sub_inv_le_sub_div (hqs_pr p (List.mem_of_mem_drop hp)).one_lt.le
  have hgKeep_len' : gKeep ≤ ((List.range (n + 1)).flatMap
      (fun d ↦ List.replicate ((PaperLib.Polynomial.polyFactorDegrees q n).count d) d)).length :=
    hgKeep_len
  exact exists_isMFree_and_isGFree_of_prime_split F E hP_sub hAs hgKeep_len' hpSum hsP
    hdelta_lt rfl hrhs

end Soundness

/-! ### 4. Exhaustive Small-Field Certificate Tables and Main Theorem -/

section SmallFieldCoverage

private def smallBaseCut (q : ℕ) : ℕ :=
  match q with
  | 2 => 41 | 3 => 26 | 4 => 21 | 5 => 17 | 7 => 14 | 8 => 13 | 9 => 13
  | 11 => 12 | 13 => 11 | 16 => 10 | 17 => 10 | 19 => 9 | 23 => 8 | _ => 0

private def unfactoredTableA : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,4,2,1), (2,8,2,1), (2,10,1,1), (2,11,1,1), (2,12,2,1), (2,13,1,1), (2,14,2,1), (2,16,1,1),
   (2,17,1,1), (2,18,1,2), (2,19,1,1), (2,20,1,1), (2,21,2,2), (2,22,1,1), (2,23,1,1), (2,24,1,2),
   (2,25,1,2), (2,26,1,1), (2,27,1,2), (2,28,2,1), (2,29,2,1), (2,30,2,2), (2,31,2,1), (2,32,1,1),
   (2,33,2,1), (2,34,2,1), (2,35,2,2), (2,36,2,1), (2,37,2,1), (2,38,2,1), (2,39,2,1), (2,40,2,1),
   (3,3,1,1), (3,7,1,1), (3,9,1,1), (3,10,2,2)]

private def unfactoredTableB : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3,11,1,1), (3,12,2,2), (3,13,2,1), (3,14,1,2), (3,15,1,1), (3,16,2,3), (3,17,1,1), (3,18,2,2),
   (3,19,2,1), (3,20,2,2), (3,21,2,1), (3,22,2,2), (3,23,2,1), (3,24,2,3), (3,25,2,1), (4,4,2,1),
   (4,7,1,1), (4,8,1,1), (4,9,2,2), (4,10,1,3), (4,11,1,1), (4,12,1,3), (4,13,1,1), (4,14,2,1),
   (4,15,2,4), (4,16,1,1), (4,17,2,1), (4,18,2,2), (4,19,2,1), (4,20,2,1), (5,5,1,1), (5,6,2,1),
   (5,7,1,1), (5,9,1,1), (5,10,1,2), (5,11,1,1)]

private def unfactoredTableC : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5,12,2,4), (5,13,2,1), (5,14,2,1), (5,15,2,1), (5,16,2,3), (7,5,1,1), (7,7,1,1), (7,8,1,2),
   (7,9,1,3), (7,10,2,1), (7,11,1,1), (7,12,2,5), (7,13,2,1), (8,4,1,1), (8,5,1,1), (8,6,1,1),
   (8,8,1,1), (8,9,1,3), (8,10,2,1), (8,11,2,1), (8,12,2,1), (9,3,1,1), (9,5,1,1), (9,6,1,2),
   (9,7,1,1), (9,8,4,3), (9,9,2,1), (9,10,2,1), (9,11,2,1), (9,12,2,2), (11,3,1,1), (11,4,1,1),
   (11,5,2,1), (11,6,1,2), (11,7,1,1), (11,8,1,2)]

private def unfactoredTableD : List (ℕ × ℕ × ℕ × ℕ) :=
  [(11,9,2,1), (11,10,2,8), (11,11,2,1), (13,3,2,1), (13,4,2,1), (13,5,1,1), (13,6,2,1),
   (13,7,1,1), (13,8,2,1), (13,9,2,1), (13,10,2,1), (16,3,2,1), (16,4,1,1), (16,5,2,1),
   (16,6,1,3), (16,7,2,1), (16,8,1,1), (16,9,2,1), (17,3,1,1), (17,4,2,1), (17,5,1,1),
   (17,6,1,2), (17,7,2,1), (17,8,2,3), (17,9,2,1), (19,3,2,1), (19,4,1,1), (19,5,1,1),
   (19,6,2,1), (19,7,2,1), (19,8,2,1), (23,3,1,1), (23,4,1,1), (23,5,1,1), (23,6,1,2),
   (23,7,1,1)]

private def unfactoredTable144 : List (ℕ × ℕ × ℕ × ℕ) :=
  unfactoredTableA ++ unfactoredTableB ++ unfactoredTableC ++ unfactoredTableD

private def factoredTable19 : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 3, 0, 1, [(7, 1)]),
   (2, 5, 0, 1, [(31, 1)]),
   (2, 6, 0, 1, [(3, 2), (7, 1)]),
   (2, 7, 0, 1, [(127, 1)]),
   (2, 9, 0, 1, [(7, 1), (73, 1)]),
   (2, 15, 0, 1, [(7, 1), (31, 1), (151, 1)]),
   (3, 5, 0, 1, [(2, 1), (11, 2)]),
   (3, 6, 0, 2, [(2, 3), (7, 1), (13, 1)]),
   (3, 8, 1, 2, [(2, 5), (5, 1), (41, 1)]),
   (4, 5, 0, 1, [(3, 1), (11, 1), (31, 1)]),
   (4, 6, 1, 2, [(3, 2), (5, 1), (7, 1), (13, 1)]),
   (5, 3, 0, 1, [(2, 2), (31, 1)]),
   (5, 8, 1, 2, [(2, 5), (3, 1), (13, 1), (313, 1)]),
   (7, 3, 1, 0, [(2, 1), (3, 2), (19, 1)]),
   (7, 4, 1, 1, [(2, 5), (3, 1), (5, 2)]),
   (7, 6, 2, 1, [(2, 4), (3, 2), (19, 1), (43, 1)]),
   (8, 3, 0, 1, [(7, 1), (73, 1)]),
   (8, 7, 0, 1, [(7, 2), (127, 1), (337, 1)]),
   (9, 4, 1, 1, [(2, 5), (5, 1), (41, 1)])]

private theorem unfactoredTableA_valid :
    unfactoredTableA.all (fun t ↦ unfactoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private theorem unfactoredTableB_valid :
    unfactoredTableB.all (fun t ↦ unfactoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private theorem unfactoredTableC_valid :
    unfactoredTableC.all (fun t ↦ unfactoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private theorem unfactoredTableD_valid :
    unfactoredTableD.all (fun t ↦ unfactoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by
  decide

private lemma unfactoredTable144_valid :
    ∀ t ∈ unfactoredTable144, unfactoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
  intro t ht
  simp only [unfactoredTable144, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact List.all_eq_true.mp unfactoredTableA_valid t ht
  · exact List.all_eq_true.mp unfactoredTableB_valid t ht
  · exact List.all_eq_true.mp unfactoredTableC_valid t ht
  · exact List.all_eq_true.mp unfactoredTableD_valid t ht

private theorem factoredTable19_valid :
    factoredTable19.all
      (fun t ↦ factoredSieveCert t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) = true := by
  decide

private def isPairCovered (q n : ℕ) : Bool :=
  unfactoredTableA.any (fun t ↦ decide (t.1 = q ∧ t.2.1 = n)) ||
  unfactoredTableB.any (fun t ↦ decide (t.1 = q ∧ t.2.1 = n)) ||
  unfactoredTableC.any (fun t ↦ decide (t.1 = q ∧ t.2.1 = n)) ||
  unfactoredTableD.any (fun t ↦ decide (t.1 = q ∧ t.2.1 = n)) ||
  factoredTable19.any (fun t ↦ decide (t.1 = q ∧ t.2.1 = n))

private theorem small_pairs_covered_low :
    ([2, 3, 4] : List ℕ).all (fun q ↦
      (List.range (smallBaseCut q)).all (fun n ↦
        if 3 ≤ n ∧ ¬ (q = 4 ∧ n = 3) ∧ ¬ (q = 3 ∧ n = 4) then isPairCovered q n
        else true)) = true := by
  decide

private theorem small_pairs_covered_mid :
    ([5, 7, 8, 9, 11] : List ℕ).all (fun q ↦
      (List.range (smallBaseCut q)).all (fun n ↦
        if 3 ≤ n ∧ ¬ (q = 5 ∧ n = 4) then isPairCovered q n else true)) = true := by
  decide

private theorem small_pairs_covered_high :
    ([13, 16, 17, 19, 23] : List ℕ).all (fun q ↦
      (List.range (smallBaseCut q)).all (fun n ↦
        if 3 ≤ n then isPairCovered q n else true)) = true := by
  decide

private theorem small_pairs_non_pp :
    (List.range 25).all (fun q ↦
      decide (q ∈ ([2, 3, 4] : List ℕ) ∨ q ∈ ([5, 7, 8, 9, 11] : List ℕ) ∨
        q ∈ ([13, 16, 17, 19, 23] : List ℕ) ∨ smallBaseCut q = 0)) = true := by
  decide

private lemma isPairCovered_spec {q n : ℕ} (h : isPairCovered q n = true) :
    (∃ t ∈ unfactoredTable144, t.1 = q ∧ t.2.1 = n) ∨
      (∃ t ∈ factoredTable19, t.1 = q ∧ t.2.1 = n) := by
  dsimp only [isPairCovered] at h
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩) | ⟨t, ht, h1, h2⟩) |
      ⟨t, ht, h1, h2⟩) | ⟨t, ht, h1, h2⟩)
  · exact Or.inl ⟨t, by simp [unfactoredTable144, ht], h1, h2⟩
  · exact Or.inl ⟨t, by simp [unfactoredTable144, ht], h1, h2⟩
  · exact Or.inl ⟨t, by simp [unfactoredTable144, ht], h1, h2⟩
  · exact Or.inl ⟨t, by simp [unfactoredTable144, ht], h1, h2⟩
  · exact Or.inr ⟨t, ht, h1, h2⟩

private lemma small_pairs_covered {q n : ℕ} (hq24 : q ≤ 24) (hn3 : 3 ≤ n)
    (hncut : n < smallBaseCut q) (h43 : ¬ (q = 4 ∧ n = 3)) (h34 : ¬ (q = 3 ∧ n = 4))
    (h54 : ¬ (q = 5 ∧ n = 4)) :
    (∃ t ∈ unfactoredTable144, t.1 = q ∧ t.2.1 = n) ∨
      (∃ t ∈ factoredTable19, t.1 = q ∧ t.2.1 = n) := by
  have hq_mem := List.all_eq_true.mp small_pairs_non_pp q (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hq_mem
  have hn_mem : n ∈ List.range (smallBaseCut q) := List.mem_range.mpr hncut
  rcases hq_mem with hq_lo | hq_mid | hq_hi | hq0
  · have h1 := List.all_eq_true.mp small_pairs_covered_low q hq_lo
    have h2 := List.all_eq_true.mp h1 n hn_mem
    have hcond : 3 ≤ n ∧ ¬ (q = 4 ∧ n = 3) ∧ ¬ (q = 3 ∧ n = 4) := ⟨hn3, h43, h34⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at h2
    exact isPairCovered_spec h2
  · have h1 := List.all_eq_true.mp small_pairs_covered_mid q hq_mid
    have h2 := List.all_eq_true.mp h1 n hn_mem
    have hcond : 3 ≤ n ∧ ¬ (q = 5 ∧ n = 4) := ⟨hn3, h54⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at h2
    exact isPairCovered_spec h2
  · have h1 := List.all_eq_true.mp small_pairs_covered_high q hq_hi
    have h2 := List.all_eq_true.mp h1 n hn_mem
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn3 h)] at h2
    exact isPairCovered_spec h2
  · omega

/-- **Small-Base Small-Degree Sieve Coverage**: for every finite field extension `E / F` with
`Nat.card F ≤ 24`, `3 ≤ Module.finrank F E < nCut (Nat.card F)` (tabulated cutoff), and
`(Nat.card F, Module.finrank F E) ∉ {(4, 3), (3, 4), (5, 4)}`, there exists an element `α : E`
that is simultaneously `(|E| - 1)`-free and `(X ^ [E : F] - 1)`-free over `F`. -/
theorem exists_isMFree_and_isGFree_of_small_base_small_finrank
    (F : Type u) (E : Type v) [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (hq : Nat.card F ≤ 24) (hn3 : 3 ≤ Module.finrank F E)
    (hncut : Module.finrank F E < match Nat.card F with
      | 2 => 41 | 3 => 26 | 4 => 21 | 5 => 17 | 7 => 14 | 8 => 13 | 9 => 13
      | 11 => 12 | 13 => 11 | 16 => 10 | 17 => 10 | 19 => 9 | 23 => 8 | _ => 0)
    (h43 : ¬ (Nat.card F = 4 ∧ Module.finrank F E = 3))
    (h34 : ¬ (Nat.card F = 3 ∧ Module.finrank F E = 4))
    (h54 : ¬ (Nat.card F = 5 ∧ Module.finrank F E = 4)) :
    ∃ α : E, IsMFree (Nat.card E - 1) α ∧ IsGFree F (X ^ Module.finrank F E - 1) α := by
  have hncut' : Module.finrank F E < smallBaseCut (Nat.card F) := hncut
  rcases small_pairs_covered hq hn3 hncut' h43 h34 h54 with
    ⟨⟨q', n', s, gKeep⟩, ht_mem, rfl, rfl⟩ |
    ⟨⟨q', n', s, gKeep, factors⟩, ht_mem, rfl, rfl⟩
  · have hcert := unfactoredTable144_valid _ ht_mem
    exact exists_isMFree_and_isGFree_of_unfactoredSieveCert F E hcert
  · have hcert := List.all_eq_true.mp factoredTable19_valid _ ht_mem
    exact exists_isMFree_and_isGFree_of_factoredSieveCert F E hcert

end SmallFieldCoverage

end PaperLib.FiniteField
