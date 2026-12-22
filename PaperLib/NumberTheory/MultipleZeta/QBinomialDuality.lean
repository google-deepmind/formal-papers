/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.MultipleZeta.MixedMonotoneSum

import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Multiple $q$-Binomial Duality and Cyclotomic Specialization

This module establishes the Hessami Pilehrood--Hessami Pilehrood--Tauraso (HPT) multiple
$q$-binomial duality theorem and its cyclotomic specialization at primitive roots of unity,
proved unconditionally under standard Lean axioms:

* the HPT $q$-binomial duality identity `MultipleZeta.hpt_qBinom_duality` over an arbitrary
  field $K$ whenever $[k]_q \ne 0$ for all $1 \le k \le n$, proved via telescoping $q$-binomial
  sums and lexicographic induction on $(w, n)$;
* the cyclotomic $q$-binomial evaluations `MultipleZeta.qBinom_cyclotomic_sub_one_eq` and
  `MultipleZeta.qBinom_cyclotomic_sub_one` for primitive $n$-th roots of unity $\zeta$ ($n > 1$)
  and $0 \le k < n$;
* the cyclotomic duality representation `MultipleZeta.cyclotomicQHarmonic_eq_mixedMono` expressing
  $z_n(\mathbf{s}; \zeta)$ as a signed mixed-monotone multiple $q$-harmonic sum.

## Main results

- `MultipleZeta.hpt_qBinom_duality`: the HPT $q$-binomial duality identity over an arbitrary
  field $K$.
- `MultipleZeta.qBinom_cyclotomic_sub_one_eq`, `MultipleZeta.qBinom_cyclotomic_sub_one`:
  cyclotomic evaluations of $\binom{n - 1}{k}_\zeta$ for $1 < n$ and $0 \le k < n$.
- `MultipleZeta.cyclotomicQHarmonic_eq_mixedMono`: cyclotomic mixed-monotone duality
  representation for $z_n(\mathbf{s}; \zeta)$.

## References

* [D. M. Bradley, *Duality for finite multiple harmonic $q$-series*, Discrete Math. 300 (2005),
  no. 1--3, 44--56](https://doi.org/10.1016/j.disc.2005.06.008)
* [Kh. Hessami Pilehrood, T. Hessami Pilehrood, and R. Tauraso, *New properties of multiple
  harmonic sums modulo $p$ and $p$-analogues of Leshchiner's series*, Trans. Amer. Math. Soc. 366
  (2014), no. 6, 3131--3159](https://doi.org/10.1090/s0002-9947-2013-05980-6)
* [Kh. Hessami Pilehrood and T. Hessami Pilehrood, *On $q$-analogues of two-one formulas for
  multiple harmonic sums and multiple zeta star values*, Monatsh. Math. 176 (2015), no. 2,
  275--291](https://doi.org/10.1007/s00605-014-0715-2)
* [G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press,
  1999](https://doi.org/10.1017/cbo9781107325937)
* [J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  World Scientific, 2015](https://doi.org/10.1142/9634)
* Khodabakhsh Hessami Pilehrood, Tatiana Hessami Pilehrood, Roberto Tauraso, *On $3-2-1$ values
  of finite multiple harmonic $q$-series at roots of unity*, arXiv:2101.03576 (2021) (source
  licensed under CC BY 4.0).

## Tags

q-binomial duality, multiple q-harmonic sum, cyclotomic root of unity, mixed-monotone sum
-/

public section

namespace MultipleZeta

open Finset

section HPTQBinomDuality

private lemma tri_succ (j : ℕ) : (j + 1) * j / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
  rw [show (j + 1) * (j + 2) = (j + 1) * j + 2 * (j + 1) by ring]
  exact (Nat.add_mul_div_left ((j + 1) * j) (j + 1) (by decide)).symm

private lemma pos_append_singleton {s₀ : List ℕ} (hs₀ : ∀ si ∈ s₀, 1 ≤ si) {a : ℕ}
    (ha : 1 ≤ a) : ∀ si ∈ s₀ ++ [a], 1 ≤ si := fun si hsi ↦ by
  simp only [List.mem_append, List.mem_singleton] at hsi
  exact hsi.elim (hs₀ si) (by omega)

private lemma sum_Icc_qBinom_neg_one_pow_mul_q_pow_eq {K : Type*} [Field K] (q : K) (n m : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) (n + 1),
      QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2) =
    -((-1 : K) ^ m * q ^ (m * (m + 1) / 2) * QAnalogue.qBinom q n m) := by
  rcases lt_or_ge n m with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, QAnalogue.qBinom_eq_zero_of_lt q hlt,
      mul_zero, neg_zero]
  · -- Step 1: write each summand as a telescoping difference `f (j + 1) - f j`.
    let f : ℕ → K := fun j ↦ (-1 : K) ^ j * q ^ (j * (j + 1) / 2) * QAnalogue.qBinom q n j
    have hstep : ∀ j : ℕ,
        QAnalogue.qBinom q (n + 1) (j + 1) * (-1 : K) ^ (j + 1) * q ^ ((j + 1) * j / 2) =
          f (j + 1) - f j := fun j ↦ by
      rw [QAnalogue.qBinom_succ_succ, add_mul, add_mul]
      have h1 : q ^ (j + 1) * QAnalogue.qBinom q n (j + 1) * (-1 : K) ^ (j + 1) *
            q ^ ((j + 1) * j / 2) = f (j + 1) := by
        dsimp only [f]; rw [← tri_succ j, pow_add]; ring
      have h2 : QAnalogue.qBinom q n j * (-1 : K) ^ (j + 1) * q ^ ((j + 1) * j / 2) = -f j := by
        dsimp only [f]; rw [pow_succ (-1 : K) j, mul_comm (j + 1) j]; ring
      rw [h1, h2]; ring
    -- Step 2: sum from `m + 1` to `n + 1` and use `qBinom q n (n + 1) = 0`.
    have htele : ∀ N : ℕ, m ≤ N →
        (∑ k ∈ Finset.Icc (m + 1) N,
          QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2)) = f N - f m := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N _ ih =>
        rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ N + 1), ih, Nat.add_sub_cancel, hstep N]
        ring
    rw [htele (n + 1) (by omega)]
    have htop : f (n + 1) = 0 := by
      dsimp only [f]; rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero]
    rw [htop, zero_sub]

private noncomputable def hptLHS {K : Type*} [Field K] (q : K) (n : ℕ) (s : List ℕ)
    (hs_ne : s ≠ []) : K :=
  ∑ k ∈ Finset.Icc 1 n,
    QAnalogue.qBinom q n k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
      ∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
          (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) + 1 =
            k},
        ∏ i : Fin s.length,
          q ^ (((u.val i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.val i : ℕ) + 1) ^ s[i]

private noncomputable def hptRHS {K : Type*} [Field K] (q : K) (n : ℕ) (s : List ℕ) : K :=
  (-1 : K) ^ s.length *
    ∑ j : {j : Fin s.sum → Fin n // MixedMono (prefixSumSet s) j},
      ∏ i : Fin s.sum, q ^ ((j.val i : ℕ) + 1) / QAnalogue.qInt q ((j.val i : ℕ) + 1)

private lemma hptLHS_eq_sum_bridge {K : Type*} [Field K] (q : K) (n : ℕ) (s : List ℕ)
    (hs_ne : s ≠ []) (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    hptLHS q n s hs_ne = ∑ k ∈ Finset.Icc 1 n,
      QAnalogue.qBinom q n k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
        ((q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
          qHarmonicSum q (k - 1) s.dropLast (s.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1)) := by
  rw [hptLHS]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [sum_strictMono_last_eq_mul_qHarmonicSum q n hk.1 hk.2 hs_ne hs_pos]

private lemma qInt_mul_hptLHS_succ_sub {K : Type*} [Field K] (q : K) (n : ℕ)
    (s : List ℕ) (hs_ne : s ≠ []) (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    QAnalogue.qInt q (n + 1) * (hptLHS q (n + 1) s hs_ne - hptLHS q n s hs_ne) =
      q ^ (n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
        QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2) *
          (QAnalogue.qInt q k *
            (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne)) *
          qHarmonicSum q (k - 1) s.dropLast (s.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1) := by
  let t₀ := s.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1
  change QAnalogue.qInt q (n + 1) * (hptLHS q (n + 1) s hs_ne - hptLHS q n s hs_ne) =
    q ^ (n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1), QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k *
      q ^ (k * (k - 1) / 2) * (QAnalogue.qInt q k *
        (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne)) *
      qHarmonicSum q (k - 1) s.dropLast t₀
  rw [hptLHS_eq_sum_bridge q (n + 1) s hs_ne hs_pos, hptLHS_eq_sum_bridge q n s hs_ne hs_pos]
  -- Step 1: apply the dual $q$-Pascal recurrence to isolate the step difference in `n`.
  have hsplit : ∀ k ∈ Finset.Icc 1 (n + 1),
      QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
        ((q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
          qHarmonicSum q (k - 1) s.dropLast t₀) =
      QAnalogue.qBinom q n k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
        ((q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
          qHarmonicSum q (k - 1) s.dropLast t₀) +
      q ^ (n + 1) * (QAnalogue.qBinom q n (k - 1) * (-1 : K) ^ k * q ^ (k * (k - 1) / 2) *
        (q ^ (k * (s.getLast hs_ne - 1)) / QAnalogue.qInt q k ^ s.getLast hs_ne) *
        qHarmonicSum q (k - 1) s.dropLast t₀) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hexp : (n - j) + (j + 1) * (j + 2) / 2 = (n + 1) + (j + 1) * j / 2 := by
      have := tri_succ j; omega
    have hpow : q ^ (n - j) * q ^ ((j + 1) * (j + 2) / 2) =
        q ^ (n + 1) * q ^ ((j + 1) * j / 2) := by
      rw [← pow_add, hexp, pow_add]
    rw [Nat.succ_eq_add_one, QAnalogue.qBinom_succ_succ' q n j, Nat.add_sub_cancel]
    linear_combination
      QAnalogue.qBinom q n j * (-1 : K) ^ (j + 1) *
        ((q ^ ((j + 1) * (s.getLast hs_ne - 1)) / QAnalogue.qInt q (j + 1) ^ s.getLast hs_ne) *
          qHarmonicSum q j s.dropLast t₀) * hpow
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
    Finset.sum_Icc_succ_top (Nat.succ_pos n),
    QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), zero_mul, zero_mul, zero_mul,
    add_zero, add_sub_cancel_left, ← Finset.mul_sum,
    mul_left_comm (QAnalogue.qInt q (n + 1)) (q ^ (n + 1))]
  -- Step 2: apply the $q$-binomial absorption identity
  -- `[n + 1]_q * qBinom n j = [j + 1]_q * qBinom (n + 1) (j + 1)`.
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have habs := QAnalogue.qBinom_succ_mul_qInt q n j
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  linear_combination
    -((-1 : K) ^ (j + 1) * q ^ ((j + 1) * j / 2) *
      (q ^ ((j + 1) * (s.getLast hs_ne - 1)) / QAnalogue.qInt q (j + 1) ^ s.getLast hs_ne) *
      qHarmonicSum q j s.dropLast t₀) * habs

private lemma hptLHS_succ_sub_of_two_le_last {K : Type*} [Field K] (q : K) (n : ℕ)
    (hq : ∀ k ∈ Finset.Icc 1 (n + 1), QAnalogue.qInt q k ≠ 0)
    (s₀ : List ℕ) (c : ℕ) (hs₀_pos : ∀ si ∈ s₀, 1 ≤ si) :
    hptLHS q (n + 1) (s₀ ++ [c + 2]) (by simp) - hptLHS q n (s₀ ++ [c + 2]) (by simp) =
      (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptLHS q (n + 1) (s₀ ++ [c + 1]) (by simp) := by
  have hqn1 : QAnalogue.qInt q (n + 1) ≠ 0 :=
    hq (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
  have hs_pos := pos_append_singleton hs₀_pos (show 1 ≤ c + 2 by omega)
  have hs'_pos := pos_append_singleton hs₀_pos (show 1 ≤ c + 1 by omega)
  let t₀ := s₀.map fun (si : ℕ) ↦ (si : ℤ) - 1
  apply mul_left_cancel₀ hqn1
  rw [qInt_mul_hptLHS_succ_sub q n _ (by simp) hs_pos,
    hptLHS_eq_sum_bridge q (n + 1) (s₀ ++ [c + 1]) (by simp) hs'_pos,
    ← mul_assoc, mul_div_cancel₀ (q ^ (n + 1)) hqn1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hqk : QAnalogue.qInt q k ≠ 0 := hq k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [List.getLast_append_singleton, List.dropLast_concat, Nat.succ_eq_add_one,
    Nat.add_sub_cancel]
  have hexp : (j + 1) * j / 2 + (j + 1) * (c + 1) = (j + 1) * (j + 2) / 2 + (j + 1) * c := by
    have htri := tri_succ j
    have hmul : (j + 1) * (c + 1) = (j + 1) + (j + 1) * c := by ring
    omega
  have hpow_div : QAnalogue.qInt q (j + 1) *
      (q ^ ((j + 1) * (c + 1)) / QAnalogue.qInt q (j + 1) ^ (c + 2)) =
      q ^ ((j + 1) * (c + 1)) / QAnalogue.qInt q (j + 1) ^ (c + 1) := by
    rw [pow_succ' (QAnalogue.qInt q (j + 1)) (c + 1)]; field_simp [hqk]
  have hqpow : q ^ ((j + 1) * j / 2) * q ^ ((j + 1) * (c + 1)) =
      q ^ ((j + 1) * (j + 2) / 2) * q ^ ((j + 1) * c) := by
    rw [← pow_add, hexp, pow_add]
  change q ^ (n + 1) * (QAnalogue.qBinom q (n + 1) (j + 1) * (-1 : K) ^ (j + 1) *
      q ^ ((j + 1) * j / 2) * (QAnalogue.qInt q (j + 1) *
        (q ^ ((j + 1) * (c + 1)) / QAnalogue.qInt q (j + 1) ^ (c + 2))) *
      qHarmonicSum q j s₀ t₀) =
    q ^ (n + 1) * (QAnalogue.qBinom q (n + 1) (j + 1) * (-1 : K) ^ (j + 1) *
      q ^ ((j + 1) * (j + 2) / 2) *
      ((q ^ ((j + 1) * c) / QAnalogue.qInt q (j + 1) ^ (c + 1)) * qHarmonicSum q j s₀ t₀))
  rw [hpow_div]
  linear_combination
    q ^ (n + 1) * QAnalogue.qBinom q (n + 1) (j + 1) * (-1 : K) ^ (j + 1) *
      qHarmonicSum q j s₀ t₀ / QAnalogue.qInt q (j + 1) ^ (c + 1) * hqpow

private lemma hptLHS_succ_sub_of_one_last {K : Type*} [Field K] (q : K) (n : ℕ)
    (hq : ∀ k ∈ Finset.Icc 1 (n + 1), QAnalogue.qInt q k ≠ 0)
    (s₀ : List ℕ) (hs₀_ne : s₀ ≠ []) (hs₀_pos : ∀ si ∈ s₀, 1 ≤ si) :
    hptLHS q (n + 1) (s₀ ++ [1]) (by simp) - hptLHS q n (s₀ ++ [1]) (by simp) =
      -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptLHS q n s₀ hs₀_ne := by
  have hqn1 : QAnalogue.qInt q (n + 1) ≠ 0 :=
    hq (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
  have hs_pos := pos_append_singleton hs₀_pos le_rfl
  apply mul_left_cancel₀ hqn1
  rw [qInt_mul_hptLHS_succ_sub q n _ (by simp) hs_pos, hptLHS_eq_sum_bridge q n s₀ hs₀_ne hs₀_pos,
    neg_mul, mul_neg, ← mul_assoc, mul_div_cancel₀ (q ^ (n + 1)) hqn1, ← mul_neg]
  congr 1
  simp only [List.getLast_append_singleton, List.dropLast_concat, Nat.sub_self,
    mul_zero, pow_zero, pow_one]
  let a₀ := s₀.getLast hs₀_ne
  let t₀ := s₀.dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1
  have hs₀_split : s₀ = s₀.dropLast ++ [a₀] := (List.dropLast_append_getLast hs₀_ne).symm
  have ht₀_split : s₀.map (fun (si : ℕ) ↦ (si : ℤ) - 1) = t₀ ++ [(a₀ : ℤ) - 1] := by
    conv_lhs => rw [hs₀_split]; rw [List.map_append, List.map_singleton]
  have hpos_last : 1 ≤ a₀ := hs₀_pos _ (List.getLast_mem hs₀_ne)
  let g : ℕ → K := fun k ↦ QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2)
  let h : ℕ → K := fun m ↦ (q ^ (m * (a₀ - 1)) / QAnalogue.qInt q m ^ a₀) *
    qHarmonicSum q (m - 1) s₀.dropLast t₀
  -- Step 1: cancel `[k]_q / [k]_q` and peel off the final entry `a₀` of `s₀`.
  have hinner : ∀ k ∈ Finset.Icc 1 (n + 1),
      g k * (QAnalogue.qInt q k * (1 / QAnalogue.qInt q k)) *
        qHarmonicSum q (k - 1) s₀ (s₀.map fun (si : ℕ) ↦ (si : ℤ) - 1) =
      ∑ m ∈ Finset.Icc 1 (k - 1), g k * h m := fun k hk ↦ by
    rw [mul_one_div_cancel (hq k hk), mul_one]
    conv_lhs => rw [ht₀_split]; arg 2; arg 3; rw [hs₀_split]
    rw [qHarmonicSum_append_singleton q (k - 1) (List.length_map _).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show q ^ ((m : ℤ) * ((a₀ : ℤ) - 1)) = q ^ (m * (a₀ - 1)) by
      rw [← zpow_natCast q, Nat.cast_mul, Nat.cast_sub hpos_last, Nat.cast_one]]
  -- Step 2: interchange the summation order `1 ≤ m < k ≤ n + 1`.
  have hswap : (∑ k ∈ Finset.Icc 1 (n + 1), ∑ m ∈ Finset.Icc 1 (k - 1), g k * h m) =
      ∑ m ∈ Finset.Icc 1 n, h m * ∑ k ∈ Finset.Icc (m + 1) (n + 1), g k := by
    rw [← Finset.sum_sigma (Finset.Icc 1 (n + 1)) (fun k ↦ Finset.Icc 1 (k - 1))
      (fun p ↦ g p.1 * h p.2)]
    trans (∑ p ∈ (Finset.Icc 1 n).sigma (fun m ↦ Finset.Icc (m + 1) (n + 1)), g p.2 * h p.1)
    · refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
        (fun p₁ _ p₂ _ e ↦ by cases p₁; cases p₂; cases e; rfl)
        (fun q_p hq_p ↦ ⟨⟨q_p.2, q_p.1⟩,
          by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq_p ⊢; omega, rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- Step 3: evaluate each inner telescoping $q$-binomial sum over `k ∈ [m + 1, n + 1]`.
  change (∑ k ∈ Finset.Icc 1 (n + 1), g k * (QAnalogue.qInt q k * (1 / QAnalogue.qInt q k)) *
    qHarmonicSum q (k - 1) s₀ (s₀.map fun (si : ℕ) ↦ (si : ℤ) - 1)) =
    -(∑ m ∈ Finset.Icc 1 n, QAnalogue.qBinom q n m * (-1 : K) ^ m * q ^ (m * (m + 1) / 2) * h m)
  rw [Finset.sum_congr rfl hinner, hswap, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [g, h]
  rw [sum_Icc_qBinom_neg_one_pow_mul_q_pow_eq]
  ring

private lemma hptLHS_succ_sub_of_singleton_one {K : Type*} [Field K] (q : K) (n : ℕ)
    (hq : ∀ k ∈ Finset.Icc 1 (n + 1), QAnalogue.qInt q k ≠ 0) :
    hptLHS q (n + 1) [1] (by simp) - hptLHS q n [1] (by simp) =
      -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) := by
  have hqn1 : QAnalogue.qInt q (n + 1) ≠ 0 :=
    hq (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
  apply mul_left_cancel₀ hqn1
  rw [qInt_mul_hptLHS_succ_sub q n [1] (by simp)
      (fun _ h ↦ by simp only [List.mem_singleton] at h; omega),
    mul_neg, mul_div_cancel₀ (q ^ (n + 1)) hqn1]
  have hcongr : ∀ k ∈ Finset.Icc 1 (n + 1),
      QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2) *
        (QAnalogue.qInt q k * (q ^ (k * ([1].getLast (by simp) - 1)) /
          QAnalogue.qInt q k ^ [1].getLast (by simp))) *
        qHarmonicSum q (k - 1) [1].dropLast ([1].dropLast.map fun (si : ℕ) ↦ (si : ℤ) - 1) =
      QAnalogue.qBinom q (n + 1) k * (-1 : K) ^ k * q ^ (k * (k - 1) / 2) := fun k hk ↦ by
    simp only [List.getLast_singleton, Nat.sub_self, mul_zero, pow_zero, pow_one,
      List.dropLast_singleton, List.map_nil, qHarmonicSum_nil_left, mul_one]
    rw [mul_one_div_cancel (hq k hk), mul_one]
  rw [Finset.sum_congr rfl hcongr, sum_Icc_qBinom_neg_one_pow_mul_q_pow_eq q n 0]
  simp

private lemma hptRHS_eq_mixedMonoSum {K : Type*} [Field K] (q : K) (n : ℕ) (s : List ℕ) :
    hptRHS q n s = (-1 : K) ^ s.length *
      mixedMonoSum (prefixSumSet s) s.sum n (fun m ↦ q ^ m / QAnalogue.qInt q m) := by
  dsimp [hptRHS]; rw [mixedMonoSum_def]

private lemma list_sum_pos_of_ne_nil {s : List ℕ} (hs_ne : s ≠ []) (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    1 ≤ s.sum := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hs_ne
  have ha : 1 ≤ a := hs_pos a List.mem_cons_self
  simp only [List.sum_cons]; omega

private lemma hptRHS_zero {K : Type*} [Field K] (q : K) {s : List ℕ} (hs_ne : s ≠ [])
    (hs_pos : ∀ si ∈ s, 1 ≤ si) : hptRHS q 0 s = 0 := by
  have hw : 1 ≤ s.sum := list_sum_pos_of_ne_nil hs_ne hs_pos
  rw [hptRHS_eq_mixedMonoSum, mixedMonoSum_cast (show s.sum = (s.sum - 1) + 1 by omega),
    mixedMonoSum_succ_zero, mul_zero]

private lemma hptRHS_succ_sub_of_two_le_last {K : Type*} [Field K] (q : K) (n : ℕ)
    (s₀ : List ℕ) (c : ℕ) (hs₀_pos : ∀ si ∈ s₀, 1 ≤ si) :
    hptRHS q (n + 1) (s₀ ++ [c + 2]) - hptRHS q n (s₀ ++ [c + 2]) =
      (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptRHS q (n + 1) (s₀ ++ [c + 1]) := by
  let s := s₀ ++ [c + 2]
  let s' := s₀ ++ [c + 1]
  have hs'_pos := pos_append_singleton hs₀_pos (show 1 ≤ c + 1 by omega)
  have hw : s.sum = s'.sum + 1 := by simp only [s, s', List.sum_append, List.sum_singleton]; omega
  have hI_eq : prefixSumSet s = prefixSumSet s' :=
    prefixSumSet_append_singleton_congr s₀ (c + 2) (c + 1)
  have hnotMem : s'.sum ∉ prefixSumSet s := by
    rw [hI_eq]; intro hmem
    exact absurd (pos_and_lt_sum_of_mem_prefixSumSet hs'_pos hmem).2 (lt_irrefl _)
  have hlen : s.length = s'.length := by simp [s, s']
  rw [hptRHS_eq_mixedMonoSum q (n + 1) s, hptRHS_eq_mixedMonoSum q n s,
    hptRHS_eq_mixedMonoSum q (n + 1) s', hw,
    mixedMonoSum_succ_of_notMem _ (prefixSumSet s') s'.sum n _ hnotMem (fun x _ ↦ by rw [hI_eq]),
    ← hlen]
  ring

private lemma hptRHS_succ_sub_of_one_last {K : Type*} [Field K] (q : K) (n : ℕ)
    (s₀ : List ℕ) (hs₀_ne : s₀ ≠ []) (hs₀_pos : ∀ si ∈ s₀, 1 ≤ si) :
    hptRHS q (n + 1) (s₀ ++ [1]) - hptRHS q n (s₀ ++ [1]) =
      -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptRHS q n s₀ := by
  let s := s₀ ++ [1]
  have hw : s.sum = s₀.sum + 1 := by simp [s]
  have hw_pos : 1 ≤ s₀.sum := list_sum_pos_of_ne_nil hs₀_ne hs₀_pos
  have hI_eq : prefixSumSet s = insert s₀.sum (prefixSumSet s₀) :=
    prefixSumSet_append_singleton hs₀_ne 1
  have hmem : s₀.sum ∈ prefixSumSet s := by rw [hI_eq]; exact Finset.mem_insert_self _ _
  have hI_lt : ∀ x < s₀.sum, x ∈ prefixSumSet s ↔ x ∈ prefixSumSet s₀ := fun x hx ↦ by
    rw [hI_eq, Finset.mem_insert, or_iff_right hx.ne]
  have hlen : s.length = s₀.length + 1 := by simp [s]
  rw [hptRHS_eq_mixedMonoSum q (n + 1) s, hptRHS_eq_mixedMonoSum q n s,
    hptRHS_eq_mixedMonoSum q n s₀, hw,
    mixedMonoSum_succ_of_mem _ (prefixSumSet s₀) s₀.sum n _ hw_pos hmem hI_lt, hlen, pow_succ]
  ring

private lemma hptRHS_succ_sub_of_singleton_one {K : Type*} [Field K] (q : K) (n : ℕ) :
    hptRHS q (n + 1) [1] - hptRHS q n [1] = -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) := by
  rw [hptRHS_eq_mixedMonoSum, hptRHS_eq_mixedMonoSum, List.sum_singleton,
    mixedMonoSum_succ_of_notMem _ ∅ 0 n _ (by simp) (fun _ h ↦ absurd h (Nat.not_lt_zero _)),
    mixedMonoSum_zero_len]
  simp

private lemma hpt_qBinom_duality_aux {K : Type*} [Field K] (q : K) :
    ∀ w n : ℕ, (∀ k ∈ Finset.Icc 1 n, QAnalogue.qInt q k ≠ 0) →
      ∀ (s : List ℕ) (hs_ne : s ≠ []), (∀ si ∈ s, 1 ≤ si) →
        s.sum = w → hptLHS q n s hs_ne = hptRHS q n s := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ihw =>
    intro n
    induction n with
    | zero =>
      intro _ s hs_ne hs_pos _
      rw [hptLHS, Finset.Icc_eq_empty (by decide), Finset.sum_empty, hptRHS_zero q hs_ne hs_pos]
    | succ n ihn =>
      intro hq s hs_ne hs_pos hw
      have hq_n : ∀ k ∈ Finset.Icc 1 n, QAnalogue.qInt q k ≠ 0 :=
        fun k hk ↦ hq k (Finset.Icc_subset_Icc_right (Nat.le_succ n) hk)
      have hprev := ihn hq_n s hs_ne hs_pos hw
      let s₀ := s.dropLast
      let a := s.getLast hs_ne
      have hs_eq : s = s₀ ++ [a] := (List.dropLast_append_getLast hs_ne).symm
      have ha_pos : 1 ≤ a := hs_pos _ (List.getLast_mem hs_ne)
      have hs₀_pos : ∀ si ∈ s₀, 1 ≤ si := fun si hsi ↦ hs_pos si (List.mem_of_mem_dropLast hsi)
      have hsum_eq : s₀.sum + a = w := by rw [← hw, hs_eq]; simp
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      cases c with
      | zero =>
        have hs_one : s = s₀ ++ [1] := by rw [hs_eq, hc]
        by_cases hs₀_nil : s₀ = []
        · -- Case 1: `s = [1]`.
          have hs_sing : s = [1] := by rw [hs_one, hs₀_nil, List.nil_append]
          have hL : hptLHS q (n + 1) s hs_ne - hptLHS q n s hs_ne =
              -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) := by
            simpa only [hs_sing] using hptLHS_succ_sub_of_singleton_one q n hq
          have hR : hptRHS q (n + 1) s - hptRHS q n s =
              -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) := by
            rw [hs_sing]; exact hptRHS_succ_sub_of_singleton_one q n
          linear_combination hL - hR + hprev
        · -- Case 2: `s = s₀ ++ [1]` with `s₀ ≠ []`.
          have hL : hptLHS q (n + 1) s hs_ne - hptLHS q n s hs_ne =
              -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptLHS q n s₀ hs₀_nil := by
            simpa only [hs_one] using hptLHS_succ_sub_of_one_last q n hq s₀ hs₀_nil hs₀_pos
          have hR : hptRHS q (n + 1) s - hptRHS q n s =
              -(q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptRHS q n s₀ := by
            rw [hs_one]; exact hptRHS_succ_sub_of_one_last q n s₀ hs₀_nil hs₀_pos
          have hind := ihw s₀.sum (by omega) n hq_n s₀ hs₀_nil hs₀_pos rfl
          linear_combination hL - hR + hprev - (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hind
      | succ c =>
        -- Case 3: `s = s₀ ++ [c + 2]`.
        have hs_two : s = s₀ ++ [c + 2] := by rw [hs_eq, hc]
        let s' := s₀ ++ [c + 1]
        have hs'_ne : s' ≠ [] := by simp [s']
        have hs'_pos := pos_append_singleton hs₀_pos (show 1 ≤ c + 1 by omega)
        have hL : hptLHS q (n + 1) s hs_ne - hptLHS q n s hs_ne =
            (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptLHS q (n + 1) s' hs'_ne := by
          simpa only [hs_two] using hptLHS_succ_sub_of_two_le_last q n hq s₀ c hs₀_pos
        have hR : hptRHS q (n + 1) s - hptRHS q n s =
            (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hptRHS q (n + 1) s' := by
          rw [hs_two]; exact hptRHS_succ_sub_of_two_le_last q n s₀ c hs₀_pos
        have hind := ihw s'.sum
          (by simp only [s', List.sum_append, List.sum_singleton]; omega)
          (n + 1) hq s' hs'_ne hs'_pos rfl
        linear_combination hL - hR + hprev + (q ^ (n + 1) / QAnalogue.qInt q (n + 1)) * hind

/-- **Hessami Pilehrood--Hessami Pilehrood--Tauraso (HPT) $q$-Binomial Duality** over an
arbitrary field `K`: whenever `[k]_q ≠ 0` for all `1 ≤ k ≤ n` and `s` is a nonempty list of
positive integers, the $q$-binomial weighted strict multiple $q$-harmonic sum equals
`(-1)^s.length` times the weight-`s.sum` mixed-monotone multiple $q$-harmonic sum determined by
`prefixSumSet s`. -/
theorem hpt_qBinom_duality {K : Type*} [Field K] {n : ℕ} {q : K}
    (hq : ∀ k ∈ Finset.Icc 1 n, QAnalogue.qInt q k ≠ 0) {s : List ℕ} (hs_ne : s ≠ [])
    (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    ∑ k ∈ Finset.Icc 1 n, QAnalogue.qBinom q n k * (-1 : K) ^ k * q ^ (k * (k + 1) / 2) *
      ∑ u : {u : Fin s.length → Fin n // StrictMono u ∧
          (u ⟨s.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hs_ne) Nat.one_pos⟩ : ℕ) + 1 =
            k},
        ∏ i : Fin s.length,
          q ^ (((u.val i : ℕ) + 1) * (s[i] - 1)) / QAnalogue.qInt q ((u.val i : ℕ) + 1) ^ s[i] =
    (-1 : K) ^ s.length *
      ∑ j : {j : Fin s.sum → Fin n // MixedMono (prefixSumSet s) j},
        ∏ i : Fin s.sum, q ^ ((j.val i : ℕ) + 1) / QAnalogue.qInt q ((j.val i : ℕ) + 1) := by
  simpa only [hptLHS, hptRHS] using hpt_qBinom_duality_aux q s.sum n hq s hs_ne hs_pos rfl

end HPTQBinomDuality

section CyclotomicDuality

private lemma sum_Icc_id (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, j = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, mul_comm k (k + 1), tri_succ]

/-- Explicit evaluation of $\binom{n - 1}{k}_\zeta$ at a primitive $n$-th root of unity $\zeta$
in any field `K` for $1 < n$ and $0 \le k < n$:
$\binom{n - 1}{k}_\zeta = (-1)^k \zeta^{-\binom{k + 1}{2}}$. -/
theorem qBinom_cyclotomic_sub_one_eq {K : Type*} [Field K] {n k : ℕ} {ζ : K}
    (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) (hkn : k < n) :
    QAnalogue.qBinom ζ (n - 1) k = (-1 : K) ^ k * ζ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) := by
  -- Step 1: split `[n - 1]_ζ!` at `n - 1 - k` and establish nonvanishing of lower $q$-factorials.
  have hζ1 : ζ ≠ 1 := hζ.ne_one hn
  have hfac := QAnalogue.qBinom_mul_qFactorial ζ (by omega : k ≤ n - 1)
  have hqfac_split : QAnalogue.qFactorial ζ (n - 1) = QAnalogue.qFactorial ζ (n - 1 - k) *
      ∏ j ∈ Finset.Icc (n - k) (n - 1), QAnalogue.qInt ζ j := by
    rw [QAnalogue.qFactorial_eq_prod_Icc,
      show Finset.Icc 1 (n - 1) = Finset.Icc 1 (n - 1 - k) ∪ Finset.Icc (n - k) (n - 1) by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_Icc] at hj1 hj2; omega),
      ← QAnalogue.qFactorial_eq_prod_Icc]
  have hqfac_ne : ∀ b ≤ n - 1, QAnalogue.qFactorial ζ b ≠ 0 := fun b hb ↦ by
    rw [QAnalogue.qFactorial_eq_prod_Icc, Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact qInt_ne_zero_of_isPrimitiveRoot hζ hj.1 (by omega)
  -- Step 2: reindex `j ↦ n - j` and apply `[n - j]_ζ = -ζ^{-j} [j]_ζ`.
  have hbij : ∏ j ∈ Finset.Icc (n - k) (n - 1), QAnalogue.qInt ζ j =
      ∏ j ∈ Finset.Icc 1 k, QAnalogue.qInt ζ (n - j) :=
    Finset.prod_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨n - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Nat.sub_sub_self (by omega)])
  have hrefl : ∏ j ∈ Finset.Icc 1 k, QAnalogue.qInt ζ (n - j) =
      (-1 : K) ^ k * ζ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * QAnalogue.qFactorial ζ k := by
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        QAnalogue.qInt ζ (n - j) = (-1 : K) * (ζ⁻¹) ^ j * QAnalogue.qInt ζ j := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [qInt_sub_of_pow_eq_one hζ.pow_eq_one hζ1 (by omega), zpow_neg, zpow_natCast, inv_pow]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_pow_eq_pow_sum, sum_Icc_id,
      ← QAnalogue.qFactorial_eq_prod_Icc, zpow_neg, zpow_natCast, inv_pow]
  -- Step 3: cancel the nonzero factor `[k]_ζ! * [n - 1 - k]_ζ!`.
  rw [hqfac_split, hbij, hrefl] at hfac
  apply mul_right_cancel₀ (hqfac_ne k (by omega))
  apply mul_right_cancel₀ (hqfac_ne (n - 1 - k) (by omega))
  linear_combination hfac

/-- Cyclotomic $q$-binomial normalization identity
$\binom{n - 1}{k}_\zeta (-1)^k \zeta^{\binom{k + 1}{2}} = 1$ at a primitive $n$-th root of unity
$\zeta$ in any field `K` for $1 < n$ and $0 \le k < n$. -/
theorem qBinom_cyclotomic_sub_one {K : Type*} [Field K] {n k : ℕ} {ζ : K}
    (hn : 1 < n) (hζ : IsPrimitiveRoot ζ n) (hkn : k < n) :
    QAnalogue.qBinom ζ (n - 1) k * (-1 : K) ^ k * ζ ^ ((k * (k + 1) / 2 : ℕ) : ℤ) = 1 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsign : ((-1 : K) ^ k) * ((-1 : K) ^ k) = 1 := by
    rw [← mul_pow]; norm_num
  have hpow : ζ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * ζ ^ ((k * (k + 1) / 2 : ℕ) : ℤ) = 1 := by
    rw [← zpow_add₀ hζ0, neg_add_cancel, zpow_zero]
  rw [qBinom_cyclotomic_sub_one_eq hn hζ hkn]
  calc
    (-1 : K) ^ k * ζ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * (-1 : K) ^ k *
        ζ ^ ((k * (k + 1) / 2 : ℕ) : ℤ)
      = ((-1 : K) ^ k * (-1 : K) ^ k) *
          (ζ ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * ζ ^ ((k * (k + 1) / 2 : ℕ) : ℤ)) := by ring
    _ = 1 := by rw [hsign, hpow, mul_one]

/-- **Cyclotomic Duality Representation** for `cyclotomicQHarmonic`: for any primitive $n$-th
root of unity $\zeta$ ($n > 0$) in any field `K` and any nonempty list `s` of positive integers,
$z_n(\mathbf{s}; \zeta)$ equals `(-1)^s.length` times the weight-`s.sum` mixed-monotone
multiple $q$-harmonic sum determined by `prefixSumSet s`. -/
theorem cyclotomicQHarmonic_eq_mixedMono {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) {s : List ℕ} (hs_ne : s ≠ [])
    (hs_pos : ∀ si ∈ s, 1 ≤ si) :
    cyclotomicQHarmonic n s ζ = (-1 : K) ^ s.length *
      ∑ j : {j : Fin s.sum → Fin (n - 1) // MixedMono (prefixSumSet s) j},
        ∏ i : Fin s.sum, ζ ^ ((j.val i : ℕ) + 1) / QAnalogue.qInt ζ ((j.val i : ℕ) + 1) := by
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with hn1 | hn1
  · subst hn1
    have hw : 1 ≤ s.sum := list_sum_pos_of_ne_nil hs_ne hs_pos
    have : IsEmpty {j : Fin s.sum → Fin (1 - 1) // MixedMono (prefixSumSet s) j} :=
      ⟨fun j ↦ Fin.elim0 (j.val ⟨0, hw⟩)⟩
    simp [cyclotomicQHarmonic_one_of_ne_nil hs_ne]
  · have hq : ∀ k ∈ Finset.Icc 1 (n - 1), QAnalogue.qInt ζ k ≠ 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; exact qInt_ne_zero_of_isPrimitiveRoot hζ hk.1 (by omega)
    have hdual := hpt_qBinom_duality hq hs_ne hs_pos
    have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
        QAnalogue.qBinom ζ (n - 1) k * (-1 : K) ^ k * ζ ^ (k * (k + 1) / 2) = 1 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      simpa only [zpow_natCast] using qBinom_cyclotomic_sub_one hn1 hζ (by omega)
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hterm k hk, one_mul]] at hdual
    rwa [sum_Icc_strictMono_last_eq_qHarmonicSum ζ (n - 1) hs_ne hs_pos,
      ← cyclotomicQHarmonic_def] at hdual

end CyclotomicDuality

end MultipleZeta
