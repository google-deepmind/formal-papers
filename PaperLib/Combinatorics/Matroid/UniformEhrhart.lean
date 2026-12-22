/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.WeightedLah
public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart

import PaperLib.Combinatorics.Derangements.EulerianSeries
import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.Combinatorics.Enumerative.WeightedLahStirling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Matroid Ehrhart Polynomials: Katzman's Formula, Ferroni's Formula, and Positivity

This module develops Katzman's alternating binomial formula and Ferroni's weighted Lah--Eulerian
polynomial formula for the Ehrhart polynomial of the uniform matroid `Matroid.unif k n` ($U_{k,n}$,
whose base polytope is the $(k, n)$-hypersimplex $\Delta(k, n)$), proves that the two formulas
coincide identically in $\mathbb{R}[t]$, and establishes Ehrhart positivity for all uniform
matroids `Matroid.unif k n` and `Matroid.unifOn E k` on finite ground sets.

## Main declarations

- `Matroid.unifKatzmanPoly`, `Matroid.unifEhrhartPoly`: Katzman's alternating binomial polynomial
  and Ferroni's weighted Lah--Eulerian polynomial for `unif k n` (with `_def` unfolding lemmas).
- `Matroid.ehrhartCount_unif_eq_katzman`, `Matroid.unifKatzmanPoly_eval`: exact lattice-point
  evaluation of `(unif k n).ehrhartCount t` and its truncated-binomial evaluation for `1 ≤ k < n`.
- `Matroid.unifEhrhartPoly_eq_unifKatzmanPoly`, `Matroid.isEhrhartPoly_unif`,
  `Matroid.coeff_unifEhrhartPoly`: polynomial equality $P_{k,n} = K_{k,n}$, proof that
  `unifEhrhartPoly k n` is the Ehrhart polynomial of `unif k n`, and coefficient formula via
  weighted Lah numbers and Eulerian numbers.
- `Matroid.coeff_unifEhrhartPoly_pos`, `Matroid.isEhrhartPositive_unif`,
  `Matroid.isEhrhartPositive_unifOn`: strict positivity of every coefficient in degree `< n` and
  Ehrhart positivity of all uniform matroids `unif k n` and `unifOn E k` on finite ground sets.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

public section

open Finset Polynomial

namespace Matroid

section UniformEhrhartDefs

/-- Katzman's polynomial $K_{k,n}(t) \in \mathbb{R}[t]$ for the uniform matroid `unif k n`:
$$K_{k,n}(t) = \frac{1}{(n - 1)!} \sum_{i = 0}^{k - 1} (-1)^i \binom{n}{i}
\prod_{c = 1}^{n - 1} \bigl((k - i)t - i + c\bigr)$$
when `1 ≤ k` and `k < n`, and `1` otherwise (rank `0` or free uniform matroid). -/
noncomputable def unifKatzmanPoly (k n : ℕ) : ℝ[X] :=
  if 1 ≤ k ∧ k < n then
    C (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.range k,
        C ((-1 : ℝ) ^ i * (n.choose i : ℝ)) *
          ∏ c ∈ Finset.Icc 1 (n - 1),
            (C ((k - i : ℕ) : ℝ) * X - C (i : ℝ) + C (c : ℝ))
  else 1

/-- Unfolded definition of `Matroid.unifKatzmanPoly`. -/
lemma unifKatzmanPoly_def (k n : ℕ) :
    unifKatzmanPoly k n =
      if 1 ≤ k ∧ k < n then
        C (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range k,
            C ((-1 : ℝ) ^ i * (n.choose i : ℝ)) *
              ∏ c ∈ Finset.Icc 1 (n - 1),
                (C ((k - i : ℕ) : ℝ) * X - C (i : ℝ) + C (c : ℝ))
      else 1 := by
  simp only [unifKatzmanPoly]

/-- Ferroni's weighted Lah--Eulerian polynomial $P_{k,n}(t) \in \mathbb{R}[t]$ for `unif k n`:
$$P_{k,n}(t) = \frac{1}{(n - 1)!} \sum_{m = 0}^{n - 1}
\left(\sum_{j = 0}^{k - 1} W(j, n, m + 1)\, A(m, k - j - 1)\right) t^m$$
when `1 ≤ k` and `k < n`, and `1` otherwise. -/
noncomputable def unifEhrhartPoly (k n : ℕ) : ℝ[X] :=
  if 1 ≤ k ∧ k < n then
    C (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
      ∑ m ∈ Finset.range n,
        C ((∑ j ∈ Finset.range k,
          Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℝ) * X ^ m
  else 1

/-- Unfolded definition of `Matroid.unifEhrhartPoly`. -/
lemma unifEhrhartPoly_def (k n : ℕ) :
    unifEhrhartPoly k n =
      if 1 ≤ k ∧ k < n then
        C (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n,
            C ((∑ j ∈ Finset.range k,
              Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℝ) * X ^ m
      else 1 := by
  simp only [unifEhrhartPoly]

end UniformEhrhartDefs

section Katzman

private lemma prod_Icc_natAdd (d m : ℕ) :
    ∏ c ∈ Finset.Icc 1 m, ((d : ℝ) + (c : ℝ)) =
      (m.factorial : ℝ) * (((d + m).choose m : ℕ) : ℝ) := by
  have hreindex :
      ∏ c ∈ Finset.Icc 1 m, ((d : ℝ) + (c : ℝ)) =
        ∏ j ∈ Finset.range m, ((d : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    refine Finset.prod_bij (fun c _ ↦ c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_Icc] at hc
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro c hc
      rw [Finset.mem_Icc] at hc
      rw [show c - 1 + 1 = c by omega]
  rw [hreindex]
  clear hreindex
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hch : (d + (m + 1)).choose (m + 1) * (m + 1) = (d + (m + 1)) * (d + m).choose m := by
      have := Nat.add_one_mul_choose_eq (d + m) m
      rw [show d + (m + 1) = d + m + 1 by omega]
      linarith
    have hchR := congr_arg (Nat.cast (R := ℝ)) hch
    push_cast at hchR ⊢
    nlinarith

/-- Evaluation of Katzman's polynomial at `t : ℕ` equals the truncated alternating binomial sum. -/
theorem unifKatzmanPoly_eval {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    (unifKatzmanPoly k n).eval (t : ℝ) =
      ∑ i ∈ Finset.range k,
        (-1 : ℝ) ^ i * (n.choose i : ℝ) *
          if i ≤ (k - i) * t then
            ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℝ)
          else 0 := by
  rw [unifKatzmanPoly_def]
  simp only [hk, hkn, and_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hfac_ne : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hle : i ≤ (k - i) * t
  · simp only [hle, ↓reduceIte]
    have hcast : ∀ c : ℕ,
        ((k - i : ℕ) : ℝ) * (t : ℝ) - (i : ℝ) + (c : ℝ) =
          (((k - i) * t - i : ℕ) : ℝ) + (c : ℝ) := fun c ↦ by
      rw [Nat.cast_sub hle, Nat.cast_mul]
    rw [Finset.prod_congr rfl fun c _ ↦ hcast c, prod_Icc_natAdd]
    have hadd : (k - i) * t - i + (n - 1) = (k - i) * t - i + n - 1 := by omega
    rw [hadd]
    calc
      (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
          ((-1 : ℝ) ^ i * (n.choose i : ℝ) *
            ((((n - 1).factorial : ℕ) : ℝ) *
              ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℝ)))
          = (-1 : ℝ) ^ i * (n.choose i : ℝ) *
              ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℝ) *
              ((((n - 1).factorial : ℕ) : ℝ)⁻¹ * (((n - 1).factorial : ℕ) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ i * (n.choose i : ℝ) *
            ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℝ) := by
          rw [inv_mul_cancel₀ hfac_ne, mul_one]
  · simp only [hle, ↓reduceIte, mul_zero]
    let c₀ : ℕ := i - (k - i) * t
    have hc₀_mem : c₀ ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc₀_eq : ((k - i : ℕ) : ℝ) * (t : ℝ) - (i : ℝ) + (c₀ : ℝ) = 0 := by
      have hsub : (k - i) * t ≤ i := by omega
      dsimp only [c₀]
      rw [Nat.cast_sub hsub, Nat.cast_mul]
      ring
    rw [Finset.prod_eq_zero hc₀_mem hc₀_eq, mul_zero, mul_zero]

private noncomputable def unifSumFinset (k n t : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (k * t + 1)).filter fun x ↦
    ∑ r : Fin n, x r = k * t

private lemma mem_unifSumFinset_iff {k n t : ℕ} {x : Fin n → ℕ} :
    x ∈ unifSumFinset k n t ↔ ∑ r : Fin n, x r = k * t := by
  simp only [unifSumFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun r ↦ ?_, hsum⟩⟩
  have hle : x r ≤ ∑ s : Fin n, x s :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
  omega

private lemma ehrhartCount_unif_eq_card_filter {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    (unif k n).ehrhartCount t =
      ((unifSumFinset k n t).filter fun x ↦ ∀ r : Fin n, x r ≤ t).card := by
  rw [ehrhartCount_eq_card_rankIneq]
  have hrank : (unif k n).rank = k := by
    rw [unif_rank_eq, min_eq_right hkn.le]
  let S : Set (Fin n → ℤ) :=
    {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * (unif k n).rank : ℤ)) ∧
      ∀ T : Finset (Fin n), ∑ i ∈ T, z i ≤ (t * (unif k n).rk (T : Set (Fin n)) : ℤ)}
  have hS_equiv :
      S ≃ ((unifSumFinset k n t).filter fun x ↦ ∀ r : Fin n, x r ≤ t) :=
    { toFun := fun z ↦
        ⟨fun r ↦ (z.val r).toNat, Finset.mem_filter.mpr ⟨mem_unifSumFinset_iff.mpr ?_, ?_⟩⟩
      invFun := fun x ↦ ⟨fun r ↦ (x.val r : ℤ), ?_⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun r ↦ Int.toNat_of_nonneg (z.property.1 r)
      right_inv := fun x ↦ Subtype.ext <| funext fun r ↦ Int.toNat_natCast (x.val r) }
  · rw [← Nat.card_coe_set_eq, Nat.card_congr hS_equiv, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  · obtain ⟨h0, hsum, _⟩ := z.property
    rw [hrank] at hsum
    have hz : ((∑ r : Fin n, (z.val r).toNat : ℕ) : ℤ) = ((k * t : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun r _ ↦ Int.toNat_of_nonneg (h0 r), hsum]
      push_cast; ring
    exact Int.ofNat.inj hz
  · intro r
    obtain ⟨h0, _, hrk⟩ := z.property
    have hr := hrk {r}
    have hrk1 : (unif k n).rk ({r} : Set (Fin n)) = 1 := by
      rw [unif_rk_eq, Set.ncard_singleton, min_eq_left hk]
    simp only [Finset.sum_singleton, Finset.coe_singleton, hrk1, Nat.cast_one, mul_one] at hr
    have hle : ((z.val r).toNat : ℤ) ≤ (t : ℤ) := by
      rwa [Int.toNat_of_nonneg (h0 r)]
    exact Int.ofNat_le.mp hle
  · have hx_mem := Finset.mem_filter.mp x.property
    have hx_sum : ∑ r : Fin n, x.val r = k * t := mem_unifSumFinset_iff.mp hx_mem.1
    have hx_le : ∀ r : Fin n, x.val r ≤ t := hx_mem.2
    refine ⟨fun r ↦ Nat.cast_nonneg (x.val r), ?_, fun T ↦ ?_⟩
    · rw [hrank, ← Nat.cast_sum, hx_sum]
      push_cast; ring
    · rw [unif_rk_eq, Set.ncard_coe_finset]
      rcases le_total T.card k with hTk | hkT
      · rw [min_eq_left hTk]
        calc
          ∑ r ∈ T, (x.val r : ℤ) ≤ ∑ _r ∈ T, (t : ℤ) :=
            Finset.sum_le_sum fun r _ ↦ Int.ofNat_le.mpr (hx_le r)
          _ = (t * T.card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [min_eq_right hkT]
        calc
          ∑ r ∈ T, (x.val r : ℤ) ≤ ∑ r : Fin n, (x.val r : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun r ↦ Nat.cast_nonneg (x.val r)
          _ = (t * k : ℤ) := by
            rw [← Nat.cast_sum, hx_sum]; push_cast; ring

private lemma card_unifSumFinset_filter_ge {k n t : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (I : Finset (Fin n)) :
    ((unifSumFinset k n t).filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r).card =
      if I.card < k ∧ I.card ≤ (k - I.card) * t then
        ((k - I.card) * t - I.card + n - 1).choose (n - 1)
      else 0 := by
  by_cases hcond : I.card < k ∧ I.card ≤ (k - I.card) * t
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    have hmul_le : I.card * (t + 1) ≤ k * t := by
      have h1 : I.card * t + I.card ≤ I.card * t + (k - I.card) * t :=
        Nat.add_le_add_left hcond.2 _
      have h2 : I.card * t + (k - I.card) * t = k * t := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hcond.1.le]
      linarith
    let m : ℕ := (k - I.card) * t - I.card
    have hm_eq : m = k * t - I.card * (t + 1) := by
      have hkt : (k - I.card) * t = k * t - I.card * t := Nat.sub_mul k I.card t
      dsimp only [m]
      rw [hkt, Nat.sub_sub, Nat.mul_add, Nat.mul_one]
    have hm_add : m + I.card * (t + 1) = k * t := Nat.sub_add_cancel hmul_le |>.symm ▸ hm_eq ▸ rfl
    let heq :
        ((unifSumFinset k n t).filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r) ≃ Sym (Fin n) m :=
      { toFun := fun x ↦
          ⟨Finset.univ.sum fun r ↦
              Multiset.replicate (if r ∈ I then x.val r - (t + 1) else x.val r) r, by
            rw [Multiset.card_sum]
            simp only [Multiset.card_replicate]
            have hmem := Finset.mem_filter.mp x.property
            have hsum := mem_unifSumFinset_iff.mp hmem.1
            have hge := hmem.2
            have hsub_sum :
                (∑ r : Fin n, if r ∈ I then x.val r - (t + 1) else x.val r) +
                    I.card * (t + 1) =
                  ∑ r : Fin n, x.val r := by
              have hs1 := Finset.sum_sdiff (Finset.subset_univ I)
                (f := fun r ↦ if r ∈ I then x.val r - (t + 1) else x.val r)
              have hs2 := Finset.sum_sdiff (Finset.subset_univ I) (f := x.val)
              have hI1 : ∑ r ∈ I, (if r ∈ I then x.val r - (t + 1) else x.val r) =
                  ∑ r ∈ I, (x.val r - (t + 1)) :=
                Finset.sum_congr rfl fun r hr ↦ by simp [hr]
              have hI2 : ∑ r ∈ Finset.univ \ I,
                  (if r ∈ I then x.val r - (t + 1) else x.val r) =
                  ∑ r ∈ Finset.univ \ I, x.val r :=
                Finset.sum_congr rfl fun r hr ↦ by
                  simp [(Finset.mem_sdiff.mp hr).2]
              have haddI : (∑ r ∈ I, (x.val r - (t + 1))) + I.card * (t + 1) =
                  ∑ r ∈ I, x.val r := by
                have hc : I.card * (t + 1) = ∑ _r ∈ I, (t + 1) := by
                  rw [Finset.sum_const, smul_eq_mul]
                rw [hc, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hge r hr)
              linarith
            omega⟩
        invFun := fun s ↦
          ⟨fun r ↦ if r ∈ I then Multiset.count r s.val + (t + 1) else Multiset.count r s.val,
            Finset.mem_filter.mpr ⟨mem_unifSumFinset_iff.mpr (by
              have hcard : ∑ r : Fin n, Multiset.count r s.val = m := by
                calc
                  ∑ r : Fin n, Multiset.count r s.val
                      = ∑ r ∈ s.val.toFinset, Multiset.count r s.val :=
                        (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦
                          Multiset.count_eq_zero.mpr (by simpa using hr)).symm
                  _ = Multiset.card s.val := Multiset.toFinset_sum_count_eq s.val
                  _ = m := s.property
              have hs1 := Finset.sum_sdiff (Finset.subset_univ I)
                (f := fun r ↦
                  if r ∈ I then Multiset.count r s.val + (t + 1) else Multiset.count r s.val)
              have hs2 := Finset.sum_sdiff (Finset.subset_univ I)
                (f := fun r ↦ Multiset.count r s.val)
              have h1 :
                  ∑ r ∈ I,
                      (if r ∈ I then Multiset.count r s.val + (t + 1) else Multiset.count r s.val) =
                    (∑ r ∈ I, Multiset.count r s.val) + I.card * (t + 1) := by
                calc
                  ∑ r ∈ I, (if r ∈ I then Multiset.count r s.val + (t +
                      1) else Multiset.count r s.val)
                      = ∑ r ∈ I, (Multiset.count r s.val + (t + 1)) :=
                        Finset.sum_congr rfl fun r hr ↦ by simp only [hr, ↓reduceIte]
                  _ = (∑ r ∈ I, Multiset.count r s.val) + I.card * (t + 1) := by
                        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
              have h2 :
                  ∑ r ∈ Finset.univ \ I,
                      (if r ∈ I then Multiset.count r s.val + (t + 1) else Multiset.count r s.val) =
                    ∑ r ∈ Finset.univ \ I, Multiset.count r s.val :=
                Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_sdiff.mp hr).2]
              linarith),
              fun r hr ↦ by simp only [hr, ↓reduceIte]; omega⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun r ↦ by
          have hge := (Finset.mem_filter.mp x.property).2
          simp only [Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          by_cases hr : r ∈ I
          · simp [hr, Nat.sub_add_cancel (hge r hr)]
          · simp [hr]
        right_inv := fun s ↦ Subtype.ext <| Multiset.ext.mpr fun r ↦ by
          simp only [Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp [hbr])
            (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          by_cases hr : r ∈ I <;> simp [hr] }
    rw [← Fintype.card_coe ((unifSumFinset k n t).filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r),
      Fintype.card_congr heq, Sym.card_sym_eq_choose, Fintype.card_fin]
    have hle_m : m ≤ n + m - 1 := by omega
    rw [← Nat.choose_symm hle_m]
    have hn1 : n + m - 1 - m = n - 1 := by omega
    have hn2 : n + m - 1 = (k - I.card) * t - I.card + n - 1 := by omega
    rw [hn1, hn2]
  · simp only [hcond, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hge
    have hsum := mem_unifSumFinset_iff.mp hx
    have hI_le : I.card * (t + 1) ≤ k * t := by
      calc
        I.card * (t + 1) = ∑ _r ∈ I, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ I, x r := Finset.sum_le_sum fun r hr ↦ hge r hr
        _ ≤ ∑ r : Fin n, x r := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
        _ = k * t := hsum
    apply hcond
    have hik : I.card < k := by
      by_contra hge_k
      have h1 : k ≤ I.card := by omega
      have h2 : k * (t + 1) ≤ I.card * (t + 1) := Nat.mul_le_mul_right (t + 1) h1
      nlinarith
    have hkt : I.card * t ≤ k * t := Nat.mul_le_mul_right t hik.le
    have hsub : (k - I.card) * t = k * t - I.card * t := Nat.sub_mul k I.card t
    have hid : I.card * (t + 1) = I.card * t + I.card := by ring
    exact ⟨hik, by omega⟩

/-- **Katzman's formula**: for all `1 ≤ k < n` and `t : ℕ`, `(unif k n).ehrhartCount t` equals
`(unifKatzmanPoly k n).eval (t : ℝ)`. -/
theorem ehrhartCount_unif_eq_katzman {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (t : ℕ) :
    (((unif k n).ehrhartCount t : ℕ) : ℝ) = (unifKatzmanPoly k n).eval (t : ℝ) := by
  rw [unifKatzmanPoly_eval hk hkn t, ehrhartCount_unif_eq_card_filter hk hkn t]
  set U := unifSumFinset k n t
  have hZ :
      ((U.filter fun x ↦ ∀ r : Fin n, x r ≤ t).card : ℤ) =
        ∑ i ∈ Finset.range k,
          (-1 : ℤ) ^ i * (n.choose i : ℤ) *
            if i ≤ (k - i) * t then
              ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℤ)
            else 0 := by
    have hprod_ind : ∀ x : Fin n → ℕ,
        (if ∀ r : Fin n, x r ≤ t then (1 : ℤ) else 0) =
          ∏ r ∈ (Finset.univ : Finset (Fin n)),
            (1 + -(if t + 1 ≤ x r then (1 : ℤ) else 0)) := by
      intro x
      by_cases hx : ∀ r : Fin n, x r ≤ t
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
        symm
        exact Finset.prod_eq_one fun r _ ↦ by
          have hn : ¬ (t + 1 ≤ x r) := by have := hx r; omega
          simp [hn]
      · simp only [hx, ↓reduceIte]
        push Not at hx
        obtain ⟨r₀, hr₀⟩ := hx
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by
          have hge : t + 1 ≤ x r₀ := by omega
          simp [hge])
    calc
      ((U.filter fun x ↦ ∀ r : Fin n, x r ≤ t).card : ℤ)
          = ∑ x ∈ U, (if ∀ r : Fin n, x r ≤ t then (1 : ℤ) else 0) := by
            rw [Finset.card_filter, Nat.cast_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑ x ∈ U, ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            (-1 : ℤ) ^ I.card * (if ∀ r ∈ I, t + 1 ≤ x r then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hprod_ind x, Finset.prod_one_add]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Finset.prod_neg, Finset.prod_boole]
            simp
      _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            (-1 : ℤ) ^ I.card *
              ((U.filter fun x ↦ ∀ r ∈ I, t + 1 ≤ x r).card : ℤ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
            congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset,
            if I.card < k then
              (-1 : ℤ) ^ I.card *
                (if I.card ≤ (k - I.card) * t then
                  ((((k - I.card) * t - I.card + n - 1).choose (n - 1) : ℕ) : ℤ)
                else 0)
            else 0 := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [card_unifSumFinset_filter_ge hk hkn I]
            by_cases hik : I.card < k
            · simp [hik]
            · simp [hik]
      _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset with I.card < k,
            (-1 : ℤ) ^ I.card *
              (if I.card ≤ (k - I.card) * t then
                ((((k - I.card) * t - I.card + n - 1).choose (n - 1) : ℕ) : ℤ)
              else 0) := (Finset.sum_filter _ _).symm
      _ = ∑ i ∈ Finset.range k,
            (-1 : ℤ) ^ i * (n.choose i : ℤ) *
              if i ≤ (k - i) * t then
                ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℤ)
              else 0 := by
            let g : ℕ → ℤ := fun i ↦
              (-1 : ℤ) ^ i *
                (if i ≤ (k - i) * t then
                  ((((k - i) * t - i + n - 1).choose (n - 1) : ℕ) : ℤ)
                else 0)
            have hfib := Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ I.card < k)
              (t := Finset.range k) (g := Finset.card)
              (fun I hI ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hI).2)
              (fun I ↦ g I.card)
            rw [← hfib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hik : i < k := Finset.mem_range.mp hi
            have hfilt :
                ((Finset.univ : Finset (Fin n)).powerset.filter fun I ↦ I.card < k).filter
                  (fun I ↦ I.card = i) =
                  (Finset.univ : Finset (Fin n)).powersetCard i := by
              ext I
              simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hik, h⟩⟩
            rw [hfilt, Finset.sum_congr rfl fun I hI ↦ by
                rw [(Finset.mem_powersetCard.mp hI).2],
              Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            dsimp only [g]
            ring
  exact_mod_cast hZ

end Katzman

section FerroniIdentity

private lemma prod_Icc_X_add (n : ℕ) (hn : 1 ≤ n) :
    ∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ)) =
      ∑ r ∈ Finset.range n, C (Nat.stirlingFirst n (r + 1) : ℤ) * (X : ℤ[X]) ^ r := by
  have hprod :
      (X : ℤ[X]) * ∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ)) =
        ascPochhammer ℤ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_sub_cancel] at ih ⊢
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.prod_insert hnot]
      calc
        (X : ℤ[X]) * ((X + C ((m + 1 : ℕ) : ℤ)) *
            ∏ c ∈ Finset.Icc 1 m, ((X : ℤ[X]) + C (c : ℤ)))
            = ((X : ℤ[X]) * ∏ c ∈ Finset.Icc 1 m, ((X : ℤ[X]) + C (c : ℤ))) *
                (X + C ((m + 1 : ℕ) : ℤ)) := by ring
        _ = ascPochhammer ℤ (m + 1) * (X + ((m + 1 : ℕ) : ℤ[X])) := by
            rw [ih, C_eq_natCast]
        _ = ascPochhammer ℤ (m + 2) := (ascPochhammer_succ_right ℤ (m + 1)).symm
  have hsum :
      ascPochhammer ℤ n =
        (X : ℤ[X]) *
          ∑ r ∈ Finset.range n, C (Nat.stirlingFirst n (r + 1) : ℤ) * (X : ℤ[X]) ^ r := by
    rw [ascPochhammer_eq_sum_C_stirlingFirst, Finset.sum_range_succ']
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.stirlingFirst_succ_zero, Nat.cast_zero, map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ']
    ring
  exact mul_left_cancel₀ (Polynomial.X_ne_zero : (X : ℤ[X]) ≠ 0) (hprod.trans hsum)

private lemma prod_Icc_X_sub (m : ℕ) (hm : 1 ≤ m) :
    (X : ℤ[X]) * ∏ a ∈ Finset.Icc 1 (m - 1), ((X : ℤ[X]) - C (a : ℤ)) =
      descPochhammer ℤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_sub_cancel] at ih ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot]
    calc
      (X : ℤ[X]) * ((X - C ((k + 1 : ℕ) : ℤ)) *
          ∏ a ∈ Finset.Icc 1 k, ((X : ℤ[X]) - C (a : ℤ)))
          = ((X : ℤ[X]) * ∏ a ∈ Finset.Icc 1 k, ((X : ℤ[X]) - C (a : ℤ))) *
              (X - C ((k + 1 : ℕ) : ℤ)) := by ring
      _ = descPochhammer ℤ (k + 1) * (X - ((k + 1 : ℕ) : ℤ[X])) := by
          rw [ih, C_eq_natCast]
      _ = descPochhammer ℤ (k + 2) := (descPochhammer_succ_right ℤ (k + 1)).symm

private lemma prod_Icc_X_add' (m : ℕ) (hm : 1 ≤ m) :
    (X : ℤ[X]) * ∏ b ∈ Finset.Icc 1 (m - 1), ((X : ℤ[X]) + C (b : ℤ)) =
      ascPochhammer ℤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_sub_cancel] at ih ⊢
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnot]
    calc
      (X : ℤ[X]) * ((X + C ((k + 1 : ℕ) : ℤ)) *
          ∏ b ∈ Finset.Icc 1 k, ((X : ℤ[X]) + C (b : ℤ)))
          = ((X : ℤ[X]) * ∏ b ∈ Finset.Icc 1 k, ((X : ℤ[X]) + C (b : ℤ))) *
              (X + C ((k + 1 : ℕ) : ℤ)) := by ring
      _ = ascPochhammer ℤ (k + 1) * (X + ((k + 1 : ℕ) : ℤ[X])) := by
          rw [ih, C_eq_natCast]
      _ = ascPochhammer ℤ (k + 2) := (ascPochhammer_succ_right ℤ (k + 1)).symm

private lemma X_mul_prod_Icc_sub_add {i n : ℕ} (hi : i < n) :
    (X : ℤ[X]) * ∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ)) =
      descPochhammer ℤ i * ascPochhammer ℤ (n - i) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [Nat.cast_zero, map_zero, sub_zero, descPochhammer_zero, one_mul, Nat.sub_zero]
    exact prod_Icc_X_add' n (Nat.pos_of_ne_zero (by omega))
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hni1 : 1 ≤ n - i := by omega
    have hsplit :
        ∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ)) =
          (∏ c ∈ Finset.Icc 1 (i - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ))) *
            ((X : ℤ[X]) - C (i : ℤ) + C (i : ℤ)) *
              (∏ c ∈ Finset.Icc (i + 1) (n - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ))) := by
      have hunion :
          Finset.Icc 1 (n - 1) =
            Finset.Icc 1 (i - 1) ∪ insert i (Finset.Icc (i + 1) (n - 1)) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
      have hdisj1 : Disjoint (Finset.Icc 1 (i - 1)) (insert i (Finset.Icc (i + 1) (n - 1))) :=
        Finset.disjoint_left.mpr fun c hc ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert] at hc ⊢; omega
      have hnot : i ∉ Finset.Icc (i + 1) (n - 1) := by simp
      rw [hunion, Finset.prod_union hdisj1, Finset.prod_insert hnot]
      ring
    have hleft :
        ∏ c ∈ Finset.Icc 1 (i - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ)) =
          ∏ a ∈ Finset.Icc 1 (i - 1), ((X : ℤ[X]) - C (a : ℤ)) := by
      refine Finset.prod_bij (fun c _ ↦ i - c) ?_ ?_ ?_ ?_
      · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro a ha; rw [Finset.mem_Icc] at ha
        exact ⟨i - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro c hc
        rw [Finset.mem_Icc] at hc
        have hsub : (i : ℤ) - (c : ℤ) = ((i - c : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega)]
        rw [show (X : ℤ[X]) - C (i : ℤ) + C (c : ℤ) = X - C ((i : ℤ) - (c : ℤ)) by
            rw [map_sub]; ring,
          hsub]
    have hright :
        ∏ c ∈ Finset.Icc (i + 1) (n - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ)) =
          ∏ b ∈ Finset.Icc 1 (n - i - 1), ((X : ℤ[X]) + C (b : ℤ)) := by
      refine Finset.prod_bij (fun c _ ↦ c - i) ?_ ?_ ?_ ?_
      · intro c hc; rw [Finset.mem_Icc] at hc ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro c hc
        rw [Finset.mem_Icc] at hc
        have hsub : (c : ℤ) - (i : ℤ) = ((c - i : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega)]
        rw [show (X : ℤ[X]) - C (i : ℤ) + C (c : ℤ) = X + C ((c : ℤ) - (i : ℤ)) by
            rw [map_sub]; ring,
          hsub]
    rw [hsplit, hleft, hright, show (X : ℤ[X]) - C (i : ℤ) + C (i : ℤ) = X by ring]
    calc
      (X : ℤ[X]) * ((∏ a ∈ Finset.Icc 1 (i - 1), ((X : ℤ[X]) - C (a : ℤ))) * (X : ℤ[X]) *
          ∏ b ∈ Finset.Icc 1 (n - i - 1), ((X : ℤ[X]) + C (b : ℤ)))
          = ((X : ℤ[X]) * ∏ a ∈ Finset.Icc 1 (i - 1), ((X : ℤ[X]) - C (a : ℤ))) *
              ((X : ℤ[X]) * ∏ b ∈ Finset.Icc 1 (n - i - 1), ((X : ℤ[X]) + C (b : ℤ))) := by ring
      _ = descPochhammer ℤ i * ascPochhammer ℤ (n - i) := by
          rw [prod_Icc_X_sub i hi1, prod_Icc_X_add' (n - i) hni1]

private lemma stirling_comp_coeff_identity {i n m : ℕ} (hi : i < n) :
    (-1 : ℤ) ^ i *
        ∑ r ∈ Finset.range n,
          ((Nat.stirlingFirst n (r + 1) * r.choose m : ℕ) : ℤ) * (-i : ℤ) ^ (r - m) =
      ∑ b ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ b * (Nat.stirlingFirst i b : ℤ) *
          (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) := by
  have hn1 : 1 ≤ n := by omega
  have hQ_eq :
      (∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ))).comp ((X : ℤ[X]) - C (i : ℤ)) =
        ∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) - C (i : ℤ) + C (c : ℤ)) := by
    simp [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp]
  have hL :
      ((-1 : ℤ) ^ i • ((X : ℤ[X]) *
          (∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ))).comp
            ((X : ℤ[X]) - C (i : ℤ)))).coeff (m + 1) =
        (-1 : ℤ) ^ i *
          ∑ r ∈ Finset.range n,
            ((Nat.stirlingFirst n (r + 1) * r.choose m : ℕ) : ℤ) * (-i : ℤ) ^ (r - m) := by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_mul,
      prod_Icc_X_add n hn1, Polynomial.sum_comp]
    simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow : (((X : ℤ[X]) - C (i : ℤ)) ^ r).coeff m =
        (r.choose m : ℤ) * (-i : ℤ) ^ (r - m) := by
      rw [show (X : ℤ[X]) - C (i : ℤ) = X + C (-i : ℤ) by rw [map_neg]; ring,
        add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ l ∈ Finset.range (r + 1),
          ((X : ℤ[X]) ^ l * C (-i : ℤ) ^ (r - l) * (r.choose l : ℤ[X])).coeff m =
            if m = l then (r.choose m : ℤ) * (-i : ℤ) ^ (r - m) else 0 := fun l _ ↦ by
        rw [← C_eq_natCast, ← map_pow, mul_assoc ((X : ℤ[X]) ^ l), ← map_mul,
          mul_comm ((X : ℤ[X]) ^ l), Polynomial.coeff_C_mul_X_pow]
        split_ifs with hml
        · subst hml; ring
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      split_ifs with hmr
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hmr; omega)]; simp
    rw [hpow]
    push_cast
    ring
  have hR :
      ((-1 : ℤ) ^ i • (descPochhammer ℤ i * ascPochhammer ℤ (n - i))).coeff (m + 1) =
        ∑ b ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ b * (Nat.stirlingFirst i b : ℤ) *
            (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) := by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun b c ↦ (descPochhammer ℤ i).coeff b * (ascPochhammer ℤ (n - i)).coeff c) (m + 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbm : b ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [coeff_descPochhammer, coeff_ascPochhammer, Nat.signedStirlingFirst_def]
    by_cases hbi : b ≤ i
    · have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (i - b) = (-1 : ℤ) ^ b := by
        rw [← pow_add]
        have hev : ∃ s, i + (i - b) = b + 2 * s := ⟨i - b, by omega⟩
        obtain ⟨s, hs⟩ := hev
        rw [hs, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      calc
        (-1 : ℤ) ^ i * (((-1 : ℤ) ^ (i - b) * (Nat.stirlingFirst i b : ℤ)) *
            (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ))
            = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (i - b)) * (Nat.stirlingFirst i b : ℤ) *
                (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) := by ring
        _ = (-1 : ℤ) ^ b * (Nat.stirlingFirst i b : ℤ) *
              (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) := by rw [hpow]
    · have hib : i < b := by omega
      rw [Nat.stirlingFirst_eq_zero_of_lt hib]
      simp
  have hpoly :
      (-1 : ℤ) ^ i • ((X : ℤ[X]) *
          (∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ))).comp
            ((X : ℤ[X]) - C (i : ℤ))) =
        (-1 : ℤ) ^ i • (descPochhammer ℤ i * ascPochhammer ℤ (n - i)) := by
    rw [hQ_eq, X_mul_prod_Icc_sub_add hi]
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff (m + 1)) hpoly
  rw [hL, hR] at hcoeff
  exact hcoeff

private lemma worpitzky_sum_range_eq (r m : ℕ) (hr : 1 ≤ r) :
    ∑ a ∈ Finset.range r, m.eulerianNumber a * (r + m - 1 - a).choose m = r ^ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [Finset.sum_range_succ', Nat.eulerianNumber_zero_zero, Nat.choose_zero_right, mul_one,
      pow_zero]
    have hzero : ∑ a ∈ Finset.range r', (0 : ℕ).eulerianNumber (a + 1) *
        (r' + 1 + 0 - 1 - (a + 1)).choose 0 = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [Nat.eulerianNumber_zero_succ, zero_mul]
    rw [hzero, zero_add]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hw := Nat.worpitzky_identity hm r
    let f : ℕ → ℕ := fun a ↦ m.eulerianNumber a * (r + m - 1 - a).choose m
    have htop1 : ∑ a ∈ Finset.range r, f a = ∑ a ∈ Finset.range (max r m), f a := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left r m)) fun a ha hna ↦ ?_
      rw [Finset.mem_range] at ha hna
      have har : r ≤ a := by omega
      have hlt : r + m - 1 - a < m := by omega
      dsimp only [f]
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    have htop2 : ∑ a ∈ Finset.range m, f a = ∑ a ∈ Finset.range (max r m), f a := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right r m)) fun a ha hna ↦ ?_
      rw [Finset.mem_range] at ha hna
      have ham : m ≤ a := by omega
      dsimp only [f]
      rw [Nat.eulerianNumber_eq_zero_of_le hm ham, zero_mul]
    exact htop1.trans (htop2.symm.trans hw)

/-- Polynomial identity equating Ferroni's polynomial `unifEhrhartPoly k n` with Katzman's
polynomial `unifKatzmanPoly k n` in `ℝ[X]`. -/
theorem unifEhrhartPoly_eq_unifKatzmanPoly (k n : ℕ) :
    unifEhrhartPoly k n = unifKatzmanPoly k n := by
  rw [unifEhrhartPoly_def, unifKatzmanPoly_def]
  split_ifs with hkn
  · obtain ⟨hk, hkn'⟩ := hkn
    have hn1 : 1 ≤ n := by omega
    congr 1
    let Pℤ : ℤ[X] := ∑ m ∈ Finset.range n,
      C ((∑ j ∈ Finset.range k,
        Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℤ) * X ^ m
    let Kℤ : ℤ[X] := ∑ i ∈ Finset.range k,
      C ((-1 : ℤ) ^ i * (n.choose i : ℤ)) *
        ∏ c ∈ Finset.Icc 1 (n - 1), (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (c : ℤ))
    suffices hℤ : Pℤ = Kℤ by
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hℤ
      simp only [Pℤ, Kℤ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
        Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C,
        Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one] at hmap
      exact hmap
    ext m
    by_cases hm : m < n
    · have hP : Pℤ.coeff m =
          ((∑ j ∈ Finset.range k,
            Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℤ) := by
        simp only [Pℤ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
          Finset.mem_range, hm, ↓reduceIte]
      have hK : Kℤ.coeff m =
          ∑ i ∈ Finset.range k,
            (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
              ∑ r ∈ Finset.range n,
                ((Nat.stirlingFirst n (r + 1) * r.choose m : ℕ) : ℤ) * (-i : ℤ) ^ (r - m) := by
        simp only [Kℤ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcomp :
            ∏ c ∈ Finset.Icc 1 (n - 1), (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (c : ℤ)) =
              (∏ c ∈ Finset.Icc 1 (n - 1), ((X : ℤ[X]) + C (c : ℤ))).comp
                (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ)) := by
          simp [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp]
        rw [hcomp, prod_Icc_X_add n hn1, Polynomial.sum_comp]
        simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        rw [mul_assoc ((-1 : ℤ) ^ i * (n.choose i : ℤ))]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hpow : ((C ((k - i : ℕ) : ℤ) * X - C (i : ℤ)) ^ r).coeff m =
            ((k - i : ℕ) : ℤ) ^ m * (r.choose m : ℤ) * (-i : ℤ) ^ (r - m) := by
          rw [show C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) =
                C ((k - i : ℕ) : ℤ) * X + C (-i : ℤ) by rw [map_neg]; ring,
            add_pow, Polynomial.finsetSum_coeff]
          have hterm : ∀ l ∈ Finset.range (r + 1),
              ((C ((k - i : ℕ) : ℤ) * X) ^ l * C (-i : ℤ) ^ (r - l) *
                (r.choose l : ℤ[X])).coeff m =
                if m = l then
                  ((k - i : ℕ) : ℤ) ^ m * (r.choose m : ℤ) * (-i : ℤ) ^ (r - m)
                else 0 := fun l _ ↦ by
            rw [mul_pow, ← C_eq_natCast, ← map_pow, ← map_pow,
              show C (((k - i : ℕ) : ℤ) ^ l) * X ^ l * C ((-i : ℤ) ^ (r - l)) *
                C (r.choose l : ℤ) =
                C (((k - i : ℕ) : ℤ) ^ l * (r.choose l : ℤ) * (-i : ℤ) ^ (r - l)) * X ^ l by
                  simp only [map_mul]; ring,
              Polynomial.coeff_C_mul_X_pow]
            split_ifs with hml
            · subst hml; rfl
            · rfl
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
          split_ifs with hmr
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hmr; omega)]; simp
        rw [hpow]
        push_cast
        ring
      have hK' : Kℤ.coeff m =
          ∑ i ∈ Finset.range k, ∑ b ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ b * ((n.choose i * Nat.stirlingFirst i b *
              Nat.stirlingFirst (n - i) (m + 1 - b) * (k - i) ^ m : ℕ) : ℤ) := by
        rw [hK]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := (Finset.mem_range.mp hi).trans hkn'
        have hst := stirling_comp_coeff_identity (m := m) hin
        calc
          (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
              ∑ r ∈ Finset.range n,
                ((Nat.stirlingFirst n (r + 1) * r.choose m : ℕ) : ℤ) * (-i : ℤ) ^ (r - m)
              = (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
                  ((-1 : ℤ) ^ i * ∑ r ∈ Finset.range n,
                    ((Nat.stirlingFirst n (r + 1) * r.choose m : ℕ) : ℤ) * (-i : ℤ) ^ (r - m)) := by
                ring
          _ = (n.choose i : ℤ) * ((k - i : ℕ) : ℤ) ^ m *
                ∑ b ∈ Finset.range (m + 2),
                  (-1 : ℤ) ^ b * (Nat.stirlingFirst i b : ℤ) *
                    (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) := by rw [hst]
          _ = ∑ b ∈ Finset.range (m + 2),
                (-1 : ℤ) ^ b * ((n.choose i * Nat.stirlingFirst i b *
                  Nat.stirlingFirst (n - i) (m + 1 - b) * (k - i) ^ m : ℕ) : ℤ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                push_cast; ring
      have hP' : Pℤ.coeff m =
          ∑ i ∈ Finset.range k, ∑ b ∈ Finset.range (m + 2),
            (-1 : ℤ) ^ b * ((n.choose i * Nat.stirlingFirst i b *
              Nat.stirlingFirst (n - i) (m + 1 - b) * (k - i) ^ m : ℕ) : ℤ) := by
        rw [hP, Nat.cast_sum]
        have hwl : ∀ j ∈ Finset.range k,
            ((Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℤ) =
              ∑ i ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (m + 2),
                (-1 : ℤ) ^ b * ((n.choose i * (m + j - i).choose m *
                  Nat.stirlingFirst i b * Nat.stirlingFirst (n - i) (m + 1 - b) *
                    m.eulerianNumber (k - j - 1) : ℕ) : ℤ) := fun j _ ↦ by
          rw [Nat.cast_mul, Nat.weightedLah_eq_sum_stirlingFirst (Nat.succ_pos m),
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have hm2 : m + 1 + j - i - 1 = m + j - i := by omega
          rw [hm1, hm2]
          push_cast
          ring
        rw [Finset.sum_congr rfl hwl]
        have hswap :
            ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1),
              ∑ b ∈ Finset.range (m + 2),
                (-1 : ℤ) ^ b * ((n.choose i * (m + j - i).choose m *
                  Nat.stirlingFirst i b * Nat.stirlingFirst (n - i) (m + 1 - b) *
                    m.eulerianNumber (k - j - 1) : ℕ) : ℤ) =
              ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico i k,
                ∑ b ∈ Finset.range (m + 2),
                  (-1 : ℤ) ^ b * ((n.choose i * (m + j - i).choose m *
                    Nat.stirlingFirst i b * Nat.stirlingFirst (n - i) (m + 1 - b) *
                      m.eulerianNumber (k - j - 1) : ℕ) : ℤ) := by
          conv_lhs => rw [Finset.sum_sigma']
          conv_rhs => rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
            ?_ ?_ ?_ ?_
          · intro ⟨j, i⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
            omega
          · intro ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ h
            have hj : i₁ = i₂ := congrArg Sigma.fst h
            have hi : j₁ = j₂ := congrArg Sigma.snd h
            subst hi
            subst hj
            rfl
          · intro ⟨i, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
            refine ⟨⟨j, i⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega
          · intro _ _; rfl
        rw [hswap]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hworp :
            ∑ j ∈ Finset.Ico i k, (m + j - i).choose m * m.eulerianNumber (k - j - 1) =
              (k - i) ^ m := by
          rw [← worpitzky_sum_range_eq (k - i) m (by omega)]
          refine Finset.sum_bij (fun j _ ↦ k - j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro a ha; rw [Finset.mem_range] at ha
            exact ⟨k - 1 - a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [show m + j - i = k - i + m - 1 - (k - j - 1) by omega, mul_comm]
        calc
          ∑ j ∈ Finset.Ico i k,
              (-1 : ℤ) ^ b * ((n.choose i * (m + j - i).choose m *
                Nat.stirlingFirst i b * Nat.stirlingFirst (n - i) (m + 1 - b) *
                  m.eulerianNumber (k - j - 1) : ℕ) : ℤ)
              = (-1 : ℤ) ^ b * (n.choose i : ℤ) * (Nat.stirlingFirst i b : ℤ) *
                  (Nat.stirlingFirst (n - i) (m + 1 - b) : ℤ) *
                    ((∑ j ∈ Finset.Ico i k,
                      (m + j - i).choose m * m.eulerianNumber (k - j - 1) : ℕ) : ℤ) := by
                  rw [Nat.cast_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  push_cast; ring
          _ = (-1 : ℤ) ^ b * ((n.choose i * Nat.stirlingFirst i b *
                Nat.stirlingFirst (n - i) (m + 1 - b) * (k - i) ^ m : ℕ) : ℤ) := by
                rw [hworp]; push_cast; ring
      exact hP'.trans hK'.symm
    · have hnm : n ≤ m := by omega
      have hP : Pℤ.coeff m = 0 := by
        simp only [Pℤ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [Finset.mem_range] at hr
          simp [show m ≠ r by omega]
      have hK : Kℤ.coeff m = 0 := by
        simp only [Kℤ, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hdeg1 : (C ((-1 : ℤ) ^ i * (n.choose i : ℤ))).natDegree = 0 :=
          Polynomial.natDegree_C _
        have hdeg2 : (∏ c ∈ Finset.Icc 1 (n - 1),
            (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (c : ℤ))).natDegree ≤ n - 1 := by
          calc
            (∏ c ∈ Finset.Icc 1 (n - 1),
                (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (c : ℤ))).natDegree
                ≤ ∑ _c ∈ Finset.Icc 1 (n - 1),
                    (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (_c : ℤ)).natDegree :=
                  Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _c ∈ Finset.Icc 1 (n - 1), 1 := by
                  refine Finset.sum_le_sum fun c _ ↦ ?_
                  have ha : (C ((k - i : ℕ) : ℤ) * X).natDegree ≤ 1 :=
                    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
                  have hb : (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ)).natDegree ≤ 1 :=
                    (Polynomial.natDegree_sub_le _ _).trans (max_le ha (by simp))
                  exact (Polynomial.natDegree_add_le _ _).trans (max_le hb (by simp))
            _ = n - 1 := by simp [Nat.card_Icc]
        have hmul := Polynomial.natDegree_mul_le
          (p := C ((-1 : ℤ) ^ i * (n.choose i : ℤ)))
          (q := ∏ c ∈ Finset.Icc 1 (n - 1),
            (C ((k - i : ℕ) : ℤ) * X - C (i : ℤ) + C (c : ℤ)))
        omega
      exact hP.trans hK.symm
  · rfl

private lemma ehrhartCount_unif_eq_one_of_zero (n t : ℕ) : (unif 0 n).ehrhartCount t = 1 := by
  classical
  have hsub : ∀ B₁ B₂ : Set (Fin n), (unif 0 n).IsBase B₁ → (unif 0 n).IsBase B₂ → B₁ = B₂ := by
    intro B₁ B₂ h₁ h₂
    have h₁' := (unif_isBase_iff (Nat.zero_le n)).mp h₁
    have h₂' := (unif_isBase_iff (Nat.zero_le n)).mp h₂
    simp only [Nat.cast_zero, Set.encard_eq_zero] at h₁' h₂'
    exact h₁'.trans h₂'.symm
  obtain ⟨B₀, hB₀⟩ := (unif 0 n).exists_isBase
  have hP : (unif 0 n).basePolytope = {baseIndicator B₀} := by
    rw [basePolytope_def]
    have himg :
        (fun B : Set (Fin n) ↦ Set.indicator B (1 : Fin n → ℝ)) '' {B | (unif 0 n).IsBase B} =
          {baseIndicator B₀} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨B, hB, hy⟩ ↦ by rw [← hy, hsub B B₀ hB hB₀]; rfl,
        fun hy ↦ ⟨B₀, hB₀, hy.symm⟩⟩
    rw [himg, convexHull_singleton]
  rw [ehrhartCount_def, hP]
  let z₀ : Fin n → ℤ := fun i ↦ if i ∈ B₀ then (t : ℤ) else 0
  have hset : {z : Fin n → ℤ | ∃ x ∈ ({baseIndicator B₀} : Set (Fin n → ℝ)),
      ∀ i, (z i : ℝ) = (t : ℝ) * x i} = {z₀} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun hz ↦ funext fun i ↦ ?_, fun hz ↦ hz ▸ fun i ↦ ?_⟩
    · have h := hz i
      by_cases hi : i ∈ B₀
      · simp only [hi, baseIndicator_apply_of_mem, mul_one] at h
        have hz' : z i = t := Int.cast_injective (by simpa using h : (z i : ℝ) = ((t : ℤ) : ℝ))
        simp [z₀, hi, hz']
      · rw [baseIndicator_apply_of_notMem hi, mul_zero] at h
        simp [z₀, hi, (by exact_mod_cast h : z i = 0)]
    · by_cases hi : i ∈ B₀ <;> simp [z₀, hi]
  rw [hset, Set.ncard_singleton]

private lemma ehrhartCount_unif_eq_one_of_le {k n : ℕ} (hnk : n ≤ k) (t : ℕ) :
    (unif k n).ehrhartCount t = 1 := by
  have huniv : (unif k n).IsBase Set.univ := by
    rw [unif_def, unifOn_eq_freeOn (by simp [hnk])]
    exact freeOn_isBase_iff.mpr rfl
  have hsub : ∀ B : Set (Fin n), (unif k n).IsBase B → B = Set.univ := fun B hB ↦
    hB.eq_of_subset_isBase huniv (by simp)
  have hP : (unif k n).basePolytope = {baseIndicator (Set.univ : Set (Fin n))} := by
    rw [basePolytope_def]
    have himg :
        (fun B : Set (Fin n) ↦ Set.indicator B (1 : Fin n → ℝ)) '' {B | (unif k n).IsBase B} =
          {baseIndicator (Set.univ : Set (Fin n))} := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨B, hB, hy⟩ ↦ by rw [← hy, hsub B hB]; rfl,
        fun hy ↦ ⟨Set.univ, huniv, hy.symm⟩⟩
    rw [himg, convexHull_singleton]
  rw [ehrhartCount_def, hP]
  let z₀ : Fin n → ℤ := fun _ ↦ (t : ℤ)
  have hset : {z : Fin n → ℤ |
      ∃ x ∈ ({baseIndicator (Set.univ : Set (Fin n))} : Set (Fin n → ℝ)),
        ∀ i, (z i : ℝ) = (t : ℝ) * x i} = {z₀} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun hz ↦ funext fun i ↦ ?_, fun hz ↦ hz ▸ fun i ↦ by simp [z₀]⟩
    have h := hz i
    simp only [Set.mem_univ, baseIndicator_apply_of_mem, mul_one] at h
    exact Int.cast_injective (by simpa using h : (z i : ℝ) = ((t : ℤ) : ℝ))
  rw [hset, Set.ncard_singleton]

/-- **Ferroni's theorem**: for all `k, n : ℕ`, `unifEhrhartPoly k n` is the Ehrhart polynomial of
the uniform matroid `unif k n`. -/
theorem isEhrhartPoly_unif (k n : ℕ) : (unif k n).IsEhrhartPoly (unifEhrhartPoly k n) := by
  intro t
  by_cases hcond : 1 ≤ k ∧ k < n
  · rw [unifEhrhartPoly_eq_unifKatzmanPoly, ← ehrhartCount_unif_eq_katzman hcond.1 hcond.2 t]
  · rw [unifEhrhartPoly_def]
    simp only [hcond, ↓reduceIte, Polynomial.eval_one]
    have hcases : k = 0 ∨ n ≤ k := by omega
    rcases hcases with rfl | hle
    · simp [ehrhartCount_unif_eq_one_of_zero]
    · simp [ehrhartCount_unif_eq_one_of_le hle]

/-- Coefficient formula for `unifEhrhartPoly k n` when `1 ≤ k`, `k < n`, and `m < n`. -/
theorem coeff_unifEhrhartPoly {k n m : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hm : m < n) :
    (unifEhrhartPoly k n).coeff m =
      (((n - 1).factorial : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k,
          ((Nat.weightedLah j n (m + 1) * m.eulerianNumber (k - j - 1) : ℕ) : ℝ) := by
  rw [unifEhrhartPoly_def]
  simp only [hk, hkn, and_self, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hm,
    ↓reduceIte]
  push_cast
  rfl

end FerroniIdentity

section Positivity

/-- Strict positivity of every coefficient of `unifEhrhartPoly k n` in degree `m < n` when
`1 ≤ k` and `k < n`. -/
theorem coeff_unifEhrhartPoly_pos {k n m : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hm : m < n) :
    0 < (unifEhrhartPoly k n).coeff m := by
  rw [coeff_unifEhrhartPoly hk hkn hm]
  have hfac : 0 < (((n - 1).factorial : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n - 1)))
  refine mul_pos hfac ?_
  let j₀ : ℕ := k - max 1 m
  have hj₀_mem : j₀ ∈ Finset.range k := Finset.mem_range.mpr (by dsimp only [j₀]; omega)
  have hterm_pos :
      0 < ((Nat.weightedLah j₀ n (m + 1) * m.eulerianNumber (k - j₀ - 1) : ℕ) : ℝ) := by
    have hwl_pos : 0 < Nat.weightedLah j₀ n (m + 1) :=
      Nat.weightedLah_pos_of_le (by omega) (by omega) (by dsimp only [j₀]; omega)
    have heul_pos : 0 < m.eulerianNumber (k - j₀ - 1) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · have hj₀_eq : k - j₀ - 1 = 0 := by dsimp only [j₀]; omega
        rw [hj₀_eq, Nat.eulerianNumber_zero_zero]
        omega
      · exact Nat.eulerianNumber_pos (by dsimp only [j₀]; omega)
    exact Nat.cast_pos.mpr (Nat.mul_pos hwl_pos heul_pos)
  exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨j₀, hj₀_mem, hterm_pos⟩

/-- Every uniform matroid `unif k n` ($U_{k,n}$) is Ehrhart positive. -/
theorem isEhrhartPositive_unif (k n : ℕ) : (unif k n).IsEhrhartPositive := by
  by_cases hk : k = 0
  · subst hk
    exact isEhrhartPositive_of_rank_eq_zero (by simp)
  · by_cases hkn : k < n
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hconn : (unif k n).Connected := unif_connected_iff.mpr (Or.inr ⟨hk1, hkn⟩)
      have hdim : (unif k n).basePolytopeDim = n - 1 := by
        simpa [unif_ground] using
          @basePolytopeDim_eq_card_sub_one_of_connected _ (unif k n) _ hconn
      have hdeg_le : (unifEhrhartPoly k n).natDegree ≤ n - 1 := by
        rw [unifEhrhartPoly_def]
        simp only [hk1, hkn, and_self, ↓reduceIte]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hpos_last : 0 < (unifEhrhartPoly k n).coeff (n - 1) :=
        coeff_unifEhrhartPoly_pos hk1 hkn (by omega)
      have hdeg_ge : n - 1 ≤ (unifEhrhartPoly k n).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hpos_last.ne'
      have hdeg : (unifEhrhartPoly k n).natDegree = (unif k n).basePolytopeDim :=
        (le_antisymm hdeg_le hdeg_ge).trans hdim.symm
      refine ⟨unifEhrhartPoly k n, isEhrhartPoly_unif k n, hdeg, fun m hm ↦ ?_⟩
      exact coeff_unifEhrhartPoly_pos hk1 hkn (by omega)
    · refine isEhrhartPositive_of_rank_eq_ground ?_
      rw [unif_rank_eq, unif_ground, Set.ncard_univ, Nat.card_fin]
      exact min_eq_left (by omega)

/-- Every uniform matroid `unifOn E k` on a finite ground set `E` is Ehrhart positive. -/
theorem isEhrhartPositive_unifOn {α : Type*} [Finite α] (E : Set α) (k : ℕ) :
    (unifOn E k).IsEhrhartPositive := by
  have hEfin : E.Finite := Set.toFinite E
  let eE : E ≃ Fin E.ncard := hEfin.equivFin
  let eGround : ((unifOn E k).E : Type _) ≃ ((unif k E.ncard).E : Type _) :=
    (Equiv.cast (by rw [unifOn_ground])).trans (eE.trans (Equiv.Set.univ (Fin E.ncard)).symm)
  have eIso : (unifOn E k).Iso (unif k E.ncard) :=
    Iso.ofForallIndep eGround fun I ↦ by
      rw [unifOn_indep_iff, unif_indep_iff]
      have hIsub : ((Subtype.val : (unifOn E k).E → α) '' I) ⊆ E := by
        rintro _ ⟨x, _, rfl⟩
        exact (unifOn_ground E k).subset x.property
      have hcard1 : ((Subtype.val : (unifOn E k).E → α) '' I).encard = I.encard :=
        Subtype.val_injective.encard_image I
      have hcard2 :
          ((Subtype.val : (unif k E.ncard).E → Fin E.ncard) '' (eGround '' I)).encard =
            I.encard := by
        rw [Subtype.val_injective.encard_image, eGround.injective.encard_image]
      rw [hcard1, hcard2, and_iff_right hIsub]
  exact (eIso.isEhrhartPositive_iff).mpr (isEhrhartPositive_unif k E.ncard)

end Positivity

end Matroid
