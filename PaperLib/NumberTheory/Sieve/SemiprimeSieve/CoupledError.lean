module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.SonoSieveError

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error-Term Reductions for the $p_1$-Sliced Sums ($S_{2,AB}$ and $S_{2,B}$)

This module proves that the error differences
`(sonoS2ABSum - sonoS2ABMain) / sonoNormFactor` and
`(sonoS2BSum - sonoS2BMain) / sonoNormFactor` converge to $0$ as $N \to \infty$ under
`BombieriVinogradovPrimes θ`.

Both bounds are deduced from a single unified $p_1$-slice error theorem `tendsto_p1_slice_err_zero`
that reduces any $p_1$-supported double divisor sum to dyadic congruence-class prime counts
`piFlatMod (N / p₁) Q b` and applies `sum_selbergSupport_discrepancy_le` together with
`BombieriVinogradovPrimes θ`.

## Main declarations

- `tendsto_sonoS2AB_err_zero`
- `tendsto_sonoS2B_err_zero`

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset SemiprimeSieve
open scoped Topology ArithmeticFunction.Moebius

namespace PaperLib.SemiprimeSieve

/-! ### 1. Shifted $p_1$-factorization count vs `piFlatMod` -/

/-- Inverting `p₁` modulo `Q` when `p₁.Coprime Q` and `IsCoprime a Q`. -/
private lemma exists_mul_modEq_coprime {p₁ Q : ℕ} (hp₁Q : p₁.Coprime Q) {a : ℤ}
    (ha : IsCoprime a (Q : ℤ)) :
    ∃ b : ℤ, IsCoprime b (Q : ℤ) ∧ (p₁ : ℤ) * b ≡ a [ZMOD (Q : ℤ)] := by
  have hbez : (p₁ : ℤ) * Nat.gcdA p₁ Q + (Q : ℤ) * Nat.gcdB p₁ Q = 1 := by
    have h := Nat.gcd_eq_gcd_ab p₁ Q
    rw [hp₁Q.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  refine ⟨Nat.gcdA p₁ Q * a, ?_, ?_⟩
  · have hcopA : IsCoprime (Nat.gcdA p₁ Q) (Q : ℤ) :=
      ⟨(p₁ : ℤ), Nat.gcdB p₁ Q, by linarith⟩
    exact hcopA.mul_left ha
  · rw [Int.modEq_iff_dvd]
    refine ⟨Nat.gcdB p₁ Q * a, ?_⟩
    have hmul : a * ((p₁ : ℤ) * Nat.gcdA p₁ Q + (Q : ℤ) * Nat.gcdB p₁ Q) = a * 1 :=
      congrArg (a * ·) hbez
    linarith

/-- Comparison between the shifted $p_1$-factorization prime count in `[N, 2N)` and the dyadic
congruence-class prime count `piFlatMod (N / p₁) Q b`: boundary error at most `2 |h_m| + 6`. -/
private lemma abs_card_p1_slice_sub_piFlatMod_le {N p₁ Q : ℕ} (hp₁ : 1 ≤ p₁) (hp₁Q : p₁.Coprime Q)
    (hm a b : ℤ) (hN_hm : hm.natAbs ≤ N)
    (hsqrt_lt : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < (N - hm.natAbs) / p₁)
    (hmb : (p₁ : ℤ) * b ≡ a [ZMOD (Q : ℤ)]) :
    |(((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
        (n : ℤ) + hm ≡ a [ZMOD (Q : ℤ)] ∧
        0 ≤ (n : ℤ) + hm ∧
        p₁ ∣ ((n : ℤ) + hm).toNat ∧
        (((n : ℤ) + hm).toNat / p₁).Prime ∧
        ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + hm).toNat / p₁)).card : ℝ) -
      (piFlatMod (N / p₁) Q b : ℝ)| ≤ 2 * (hm.natAbs : ℝ) + 6 := by
  set M := N / p₁
  let f : ℕ → ℕ := fun n ↦ ((n : ℤ) + hm).toNat / p₁
  let S₁ := (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
    (n : ℤ) + hm ≡ a [ZMOD (Q : ℤ)] ∧
    0 ≤ (n : ℤ) + hm ∧
    p₁ ∣ ((n : ℤ) + hm).toNat ∧
    (((n : ℤ) + hm).toNat / p₁).Prime ∧
    ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + hm).toNat / p₁)
  let S₂ := (Finset.Ico M (2 * M)).filter (fun p₂ : ℕ ↦ p₂.Prime ∧ (p₂ : ℤ) ≡ b [ZMOD (Q : ℤ)])
  have hp₁M_le : p₁ * M ≤ N := by
    rw [mul_comm]; exact Nat.div_mul_le_self N p₁
  have hN_lt : N < p₁ * (M + 1) := by
    rw [mul_add, mul_one, mul_comm]; exact Nat.lt_div_mul_add (a := N) hp₁
  have hf_mul : ∀ n ∈ S₁, p₁ * f n = ((n : ℤ) + hm).toNat := fun n hn ↦
    Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.2.2.1
  have hf_cast : ∀ n ∈ S₁, ((p₁ * f n : ℕ) : ℤ) = (n : ℤ) + hm := fun n hn ↦ by
    rw [hf_mul n hn, Int.toNat_of_nonneg (Finset.mem_filter.mp hn).2.2.1]
  have hf_mod : ∀ n ∈ S₁, (f n : ℤ) ≡ b [ZMOD (Q : ℤ)] := fun n hn ↦ by
    have hmul_mod : (p₁ : ℤ) * (f n : ℤ) ≡ (p₁ : ℤ) * b [ZMOD (Q : ℤ)] := by
      have h1 : (p₁ : ℤ) * (f n : ℤ) = (n : ℤ) + hm := by
        simpa [Nat.cast_mul] using hf_cast n hn
      rw [h1]
      exact (Finset.mem_filter.mp hn).2.1.trans hmb.symm
    rw [Int.modEq_iff_dvd] at hmul_mod ⊢
    have hfac : (p₁ : ℤ) * (b - (f n : ℤ)) = (p₁ : ℤ) * b - (p₁ : ℤ) * (f n : ℤ) := by ring
    rw [← hfac] at hmul_mod
    have hcop_int : IsCoprime (Q : ℤ) (p₁ : ℤ) := by
      exact_mod_cast hp₁Q.symm
    exact hcop_int.dvd_of_dvd_mul_left hmul_mod
  have hf_inj : Set.InjOn f (S₁ : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 := hf_cast n₁ hn₁
    have h2 := hf_cast n₂ hn₂
    rw [heq] at h1
    omega
  have hcard_eq : S₁.card = (S₁.image f).card := (Finset.card_image_of_injOn hf_inj).symm
  have h1_sub : S₁.image f \ S₂ ⊆
      Finset.Icc (M - hm.natAbs) M ∪ Finset.Icc (2 * M) (2 * M + hm.natAbs + 2) := by
    intro p₂ hp₂
    rcases Finset.mem_sdiff.mp hp₂ with ⟨himg, hnot⟩
    rcases Finset.mem_image.mp himg with ⟨n, hn, rfl⟩
    have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have hn_pr := (Finset.mem_filter.mp hn).2.2.2.2.1
    have hn_mod := hf_mod n hn
    have hcast := hf_cast n hn
    have hnot_ico : f n ∉ Finset.Ico M (2 * M) := fun hico ↦
      hnot (Finset.mem_filter.mpr ⟨hico, hn_pr, hn_mod⟩)
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot_ico
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hlow : N - hm.natAbs ≤ p₁ * f n := by omega
    have hhi : p₁ * f n < 2 * N + hm.natAbs := by omega
    rcases hnot_ico with hlt | hge
    · refine Or.inl ⟨?_, hlt.le⟩
      have hmul_le : p₁ * M ≤ p₁ * (f n + hm.natAbs) := by
        rw [mul_add]
        have : hm.natAbs ≤ p₁ * hm.natAbs := Nat.le_mul_of_pos_left _ hp₁
        omega
      have : M ≤ f n + hm.natAbs := Nat.le_of_mul_le_mul_left hmul_le hp₁
      omega
    · refine Or.inr ⟨hge, ?_⟩
      have hmul_lt : p₁ * f n < p₁ * (2 * M + hm.natAbs + 2) := by
        have h1 : 2 * N < p₁ * (2 * M + 2) := by
          have : p₁ * (2 * M + 2) = 2 * (p₁ * (M + 1)) := by ring
          omega
        have h2 : hm.natAbs ≤ p₁ * hm.natAbs := Nat.le_mul_of_pos_left _ hp₁
        have h3 : p₁ * (2 * M + hm.natAbs + 2) = p₁ * (2 * M + 2) + p₁ * hm.natAbs := by ring
        omega
      exact (Nat.lt_of_mul_lt_mul_left hmul_lt).le
  have h2_sub : S₂ \ S₁.image f ⊆
      Finset.Icc M (M + hm.natAbs + 2) ∪ Finset.Icc (2 * M - hm.natAbs - 2) (2 * M) := by
    intro p₂ hp₂
    rcases Finset.mem_sdiff.mp hp₂ with ⟨hmem, hnot⟩
    have hp₂_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
    have hp₂_pr := (Finset.mem_filter.mp hmem).2.1
    have hp₂_mod := (Finset.mem_filter.mp hmem).2.2
    simp only [Finset.mem_union, Finset.mem_Icc]
    by_contra hcontra
    push Not at hcontra
    have hp₂_lo : M + hm.natAbs + 2 < p₂ := hcontra.1 hp₂_ico.1
    have hp₂_hi : p₂ < 2 * M - hm.natAbs - 2 := by
      by_contra hge; exact (not_lt.mpr hp₂_ico.2.le) (hcontra.2 (by omega))
    have hprod_lo : N + hm.natAbs < p₁ * p₂ := by
      have h1 : p₁ * (M + 1) + p₁ * (hm.natAbs + 1) ≤ p₁ * p₂ := by
        have : M + 1 + (hm.natAbs + 1) ≤ p₂ := by omega
        calc p₁ * (M + 1) + p₁ * (hm.natAbs + 1)
            = p₁ * (M + 1 + (hm.natAbs + 1)) := by ring
          _ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ this
      have h2 : hm.natAbs + 1 ≤ p₁ * (hm.natAbs + 1) := Nat.le_mul_of_pos_left _ hp₁
      omega
    have hprod_hi : p₁ * p₂ + hm.natAbs < 2 * N := by
      have h1 : p₁ * p₂ + p₁ * (hm.natAbs + 2) ≤ p₁ * (2 * M) := by
        have : p₂ + (hm.natAbs + 2) ≤ 2 * M := by omega
        calc p₁ * p₂ + p₁ * (hm.natAbs + 2)
            = p₁ * (p₂ + (hm.natAbs + 2)) := by ring
          _ ≤ p₁ * (2 * M) := Nat.mul_le_mul_left p₁ this
      have h2 : hm.natAbs + 2 ≤ p₁ * (hm.natAbs + 2) := Nat.le_mul_of_pos_left _ hp₁
      have h3 : p₁ * (2 * M) = 2 * (p₁ * M) := by ring
      omega
    let n := (((p₁ * p₂ : ℕ) : ℤ) - hm).toNat
    have hn_cast : (n : ℤ) = ((p₁ * p₂ : ℕ) : ℤ) - hm := Int.toNat_of_nonneg (by omega)
    have hnhm_eq : (n : ℤ) + hm = ((p₁ * p₂ : ℕ) : ℤ) := by omega
    have htoNat : ((n : ℤ) + hm).toNat = p₁ * p₂ := by rw [hnhm_eq]; exact Int.toNat_natCast _
    have hdiv : ((n : ℤ) + hm).toNat / p₁ = p₂ := by
      rw [htoNat]; exact Nat.mul_div_right p₂ hp₁
    have hn_mem : n ∈ S₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hnhm_eq, Nat.cast_mul]
        exact (hp₂_mod.mul_left (p₁ : ℤ)).trans hmb
      · omega
      · rw [htoNat]; exact dvd_mul_right p₁ p₂
      · rwa [hdiv]
      · rw [hdiv]
        have hge : N - hm.natAbs ≤ p₁ * p₂ := by omega
        exact hsqrt_lt.trans_le ((Nat.div_le_div_right hge).trans_eq (Nat.mul_div_right p₂ hp₁))
    exact hnot (Finset.mem_image.mpr ⟨n, hn_mem, hdiv⟩)
  have hcard1 : ((S₁.image f \ S₂).card : ℝ) ≤ 2 * (hm.natAbs : ℝ) + 6 := by
    have h := (Finset.card_le_card h1_sub).trans (Finset.card_union_le _ _)
    simp only [Nat.card_Icc] at h
    have : (S₁.image f \ S₂).card ≤ 2 * hm.natAbs + 6 := by omega
    exact_mod_cast this
  have hcard2 : ((S₂ \ S₁.image f).card : ℝ) ≤ 2 * (hm.natAbs : ℝ) + 6 := by
    have h := (Finset.card_le_card h2_sub).trans (Finset.card_union_le _ _)
    simp only [Nat.card_Icc] at h
    have : (S₂ \ S₁.image f).card ≤ 2 * hm.natAbs + 6 := by omega
    exact_mod_cast this
  have hdiff : ((S₁.image f).card : ℝ) - (S₂.card : ℝ) =
      ((S₁.image f \ S₂).card : ℝ) - ((S₂ \ S₁.image f).card : ℝ) := by
    have h1 : (S₁.image f \ S₂).card + (S₁.image f ∩ S₂).card = (S₁.image f).card :=
      Finset.card_sdiff_add_card_inter (S₁.image f) S₂
    have h2 : (S₂ \ S₁.image f).card + (S₂ ∩ S₁.image f).card = S₂.card :=
      Finset.card_sdiff_add_card_inter S₂ (S₁.image f)
    rw [Finset.inter_comm] at h2
    have h1' : ((S₁.image f \ S₂).card : ℝ) + ((S₁.image f ∩ S₂).card : ℝ) =
        ((S₁.image f).card : ℝ) := by exact_mod_cast h1
    have h2' : ((S₂ \ S₁.image f).card : ℝ) + ((S₁.image f ∩ S₂).card : ℝ) =
        (S₂.card : ℝ) := by exact_mod_cast h2
    linarith
  rw [piFlatMod_def, hcard_eq]
  change |((S₁.image f).card : ℝ) - (S₂.card : ℝ)| ≤ 2 * (hm.natAbs : ℝ) + 6
  rw [hdiff, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (S₁.image f \ S₂).card,
    Nat.cast_nonneg (α := ℝ) (S₂ \ S₁.image f).card]

/-! ### 2. Unified $p_1$-slice error theorem -/

/-- Pointwise CRT + Bombieri--Vinogradov error bound for a single `(v₁', v₂') ∈ D₁ × D₂` pair in
a fixed `p₁` slice. -/
private lemma abs_p1_slice_term_le {d N p₁ R R₂ : ℕ}
    {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {ν : ℤ} {M_lam : ℝ} (m : Fin (d + 1))
    (hp₁_pos : 0 < p₁) (hp₁W : p₁.Coprime (wTrickModulus N))
    (hN_hm : (h m).natAbs ≤ N) (hM_lam : 0 ≤ M_lam)
    (hsqrt_lt : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < (N - (h m).natAbs) / p₁)
    (hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ wTrickModulus N)
    (hν_cop : IsCoprime (ν + h m) (wTrickModulus N : ℤ))
    {w₁ w₂ : (Fin d → ℕ) → ℝ}
    (hw₁ : ∀ v', |w₁ v'| ≤ M_lam) (hw₂ : ∀ v', |w₂ v'| ≤ M_lam)
    (hR₂_le_R : R₂ ≤ R)
    {v₁' v₂' : Fin d → ℕ}
    (hv₁' : v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁) R)
    (hv₂' : v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁) R₂) :
    |w₁ v₁' * w₂ v₂' *
        (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν [ZMOD (wTrickModulus N : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) -
      ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
        (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          w₁ v₁' * w₂ v₂' /
            ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
        else 0)| ≤
    M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 6) +
    M_lam ^ 2 * (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
        maxPiFlatDiscrepancy (N / p₁)
          (wTrickModulus N * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) := by
  set W := wTrickModulus N
  set M := N / p₁
  split_ifs with hcross
  · obtain ⟨hlcm_pos, hlcm_pair, hlcm_copWp, hlcm_tot⟩ :=
      cross_coprime_lcm_basic hv₁' hv₂' hcross
    have hlcm_copW : ∀ j, (Nat.lcm (v₁' j) (v₂' j)).Coprime W := fun j ↦
      (hlcm_copWp j).coprime_mul_right_right
    have hlcm_cop_p₁ : ∀ j, (Nat.lcm (v₁' j) (v₂' j)).Coprime p₁ := fun j ↦
      (hlcm_copWp j).coprime_mul_left_right
    have hprime_gt : ∀ j : Fin d, ∀ p : ℕ, p.Prime → p ∣ Nat.lcm (v₁' j) (v₂' j) →
        tupleDiam h < p := fun j p hp hdvd ↦ by
      by_contra hle; push Not at hle
      exact hp.not_dvd_one ((hlcm_copW j).gcd_eq_one ▸ Nat.dvd_gcd hdvd (hW_diam p hp hle))
    obtain ⟨a_m, ha_cop, hiff⟩ := exists_coprime_modEq_shifted_iff m hh hlcm_pos hlcm_pair
      hlcm_copW hprime_gt hν_cop
    set Q := W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)
    have hQ1 : 1 ≤ Q := Nat.mul_pos (wTrickModulus_pos N)
      (Finset.prod_pos fun j _ ↦ hlcm_pos j)
    have hp₁Q : p₁.Coprime Q :=
      hp₁W.mul_right (Nat.Coprime.prod_right fun j _ ↦ (hlcm_cop_p₁ j).symm)
    obtain ⟨b_m, hb_cop, hmb⟩ := exists_mul_modEq_coprime hp₁Q ha_cop
    have hQ_tot : (Q.totient : ℝ) =
        (W.totient : ℝ) * ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ) := by
      have hcop_prod : (∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)).Coprime W :=
        Nat.Coprime.prod_left fun j _ ↦ hlcm_copW j
      rw [Nat.totient_mul hcop_prod.symm, hlcm_tot, Nat.cast_mul, Nat.cast_prod]
    have hfilt_eq :
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν [ZMOD (W : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁) =
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)] ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁) := by
      ext n
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have hcrt :
          ((n : ℤ) ≡ ν [ZMOD (W : ℤ)] ∧
            (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
            (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j))) ↔
          (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)] := by
        rw [← hiff (n : ℤ)]
        refine and_congr_right fun _ ↦ ?_
        simp_rw [← int_dvd_and_iff_lcm_dvd]
        exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩,
          fun hall ↦ ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2⟩⟩
      tauto
    rw [hfilt_eq]
    have h1_err := abs_card_p1_slice_sub_piFlatMod_le hp₁_pos hp₁Q (h m) a_m b_m
      hN_hm hsqrt_lt hmb
    have h2_err := abs_piFlatMod_sub_le_maxPiFlatDiscrepancy M hQ1 hb_cop
    have htot_diff :
        |(((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)] ∧
            0 ≤ (n : ℤ) + h m ∧
            p₁ ∣ ((n : ℤ) + h m).toNat ∧
            (((n : ℤ) + h m).toNat / p₁).Prime ∧
            ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) -
          (piFlat M : ℝ) / (Q.totient : ℝ)| ≤
        (2 * ((h m).natAbs : ℝ) + 6) + maxPiFlatDiscrepancy M Q :=
      (abs_sub_le _ (piFlatMod M Q b_m : ℝ) _).trans (add_le_add h1_err h2_err)
    have hfac :
        w₁ v₁' * w₂ v₂' *
          (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)] ∧
            0 ≤ (n : ℤ) + h m ∧
            p₁ ∣ ((n : ℤ) + h m).toNat ∧
            (((n : ℤ) + h m).toNat / p₁).Prime ∧
            ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) -
        (piFlat M : ℝ) / (W.totient : ℝ) *
          (w₁ v₁' * w₂ v₂' /
            ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)) =
        (w₁ v₁' * w₂ v₂') *
        ((((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
            (n : ℤ) + h m ≡ a_m [ZMOD (Q : ℤ)] ∧
            0 ≤ (n : ℤ) + h m ∧
            p₁ ∣ ((n : ℤ) + h m).toNat ∧
            (((n : ℤ) + h m).toNat / p₁).Prime ∧
            ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) -
          (piFlat M : ℝ) / (Q.totient : ℝ)) := by
      rw [hQ_tot]; ring
    rw [hfac, abs_mul, abs_mul]
    have hprod_w : |w₁ v₁'| * |w₂ v₂'| ≤ M_lam ^ 2 := by
      rw [sq]
      exact mul_le_mul (hw₁ v₁') (hw₂ v₂') (abs_nonneg _) hM_lam
    calc _ ≤ M_lam ^ 2 * ((2 * ((h m).natAbs : ℝ) + 6) + maxPiFlatDiscrepancy M Q) :=
          mul_le_mul hprod_w htot_diff (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · simp only [mul_zero, sub_zero, add_zero]
    have hW_diam' : ∀ p : ℕ, p.Prime → p ≤ tupleDiam (fun j : Fin d ↦ h (m.succAbove j)) →
        p ∣ W := fun p hp hle ↦
      hW_diam p hp (hle.trans (by
        rw [tupleDiam_def]
        exact Finset.sup_le fun ij _ ↦ natAbs_sub_le_tupleDiam h _ _))
    have hv₁'_W : v₁' ∈ Nat.selbergSupportFinset d W R := by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv₁' with ⟨a, b, c⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨a, b, c.coprime_mul_right_right⟩
    have hv₂'_W : v₂' ∈ Nat.selbergSupportFinset d W R := by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv₂' with ⟨a, b, c⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨a.trans_le hR₂_le_R, b, c.coprime_mul_right_right⟩
    have hempty :
        (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
          (n : ℤ) ≡ ν [ZMOD (W : ℤ)] ∧
          (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
          0 ≤ (n : ℤ) + h m ∧
          p₁ ∣ ((n : ℤ) + h m).toNat ∧
          (((n : ℤ) + h m).toNat / p₁).Prime ∧
          ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨_, h1, h2, _, _, _, _⟩
      exact hcross (cross_coprime_of_dvd_shifted (hh.comp Fin.succAbove_right_injective)
        hW_diam' hv₁'_W hv₂'_W h1 h2)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero]
    positivity

/-- Cauchy--Schwarz + Bombieri--Vinogradov discrepancy bound on a fixed `p₁` slice. -/
private lemma abs_p1_slice_bv_le {d N p₁ R R₂ E_log : ℕ}
    {M_F C_bv : ℝ} (_hM_F : 0 ≤ M_F) (hC_bv : 0 < C_bv)
    (hE_eq : E_log = 2 * (d + 2) + 2 ^ (4 * d))
    (hp₁_pos : 0 < p₁) (hR_pos : 1 ≤ R) (hR₂_pos : 1 ≤ R₂)
    (hR_le_N : R ≤ N) (hR₂_le_R : R₂ ≤ R)
    (hlogN_ge1 : 1 ≤ Real.log (N : ℝ))
    (hlogM_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N / p₁ : ℕ) : ℝ))
    (hW_RR2_le_M : wTrickModulus N * (R * R₂) ≤ N / p₁)
    (hbv_bd : (∑ q ∈ Finset.Icc 1 (wTrickModulus N * (R * R₂)),
      ((μ q : ℝ) ^ 2) * maxPiFlatDiscrepancy (N / p₁) q) ≤
      C_bv * ((N / p₁ : ℕ) : ℝ) / (Real.log ((N / p₁ : ℕ) : ℝ)) ^ ((2 * E_log + 4 : ℕ) : ℝ)) :
    (M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2)) ^ 2 *
      (∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁) R,
        ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁) R₂,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            maxPiFlatDiscrepancy (N / p₁)
              (wTrickModulus N * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) ≤
    ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
      (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
      ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2))) *
      ((N : ℝ) * (p₁ : ℝ)⁻¹) := by
  set W := wTrickModulus N
  set M := N / p₁
  set M_lam := M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2)
  have hp₁_pos_r : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁_pos
  have hM_le_div : (M : ℝ) ≤ (N : ℝ) * (p₁ : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp₁_pos_r]
    exact_mod_cast Nat.div_mul_le_self N p₁
  have hD₁_sub : Nat.selbergSupportFinset d (W * p₁) R ⊆ Nat.selbergSupportFinset d W R :=
    fun v' hv' ↦ by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv' with ⟨hlt, hsq, hcop⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcop.coprime_mul_right_right⟩
  have hD₂_sub : Nat.selbergSupportFinset d (W * p₁) R₂ ⊆ Nat.selbergSupportFinset d W R₂ :=
    fun v' hv' ↦ by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv' with ⟨hlt, hsq, hcop⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcop.coprime_mul_right_right⟩
  have henlarge :
      (∑ v₁' ∈ Nat.selbergSupportFinset d (W * p₁) R,
        ∑ v₂' ∈ Nat.selbergSupportFinset d (W * p₁) R₂,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            maxPiFlatDiscrepancy M (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) ≤
      ∑ v₁' ∈ Nat.selbergSupportFinset d W R, ∑ v₂' ∈ Nat.selbergSupportFinset d W R₂,
        if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
          maxPiFlatDiscrepancy M (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0 := by
    refine (Finset.sum_le_sum fun v₁' _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hD₂_sub fun v₂' _ _ ↦ by
        split_ifs
        · exact maxPiFlatDiscrepancy_nonneg M _
        · exact le_rfl).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hD₁_sub fun v₁' _ _ ↦
        Finset.sum_nonneg fun v₂' _ ↦ by
          split_ifs
          · exact maxPiFlatDiscrepancy_nonneg M _
          · exact le_rfl)
  have hcs := sum_selbergSupport_discrepancy_le (d := d) (W := W) (R₁ := R) (R₂ := R₂)
    (Q_sq := R * R₂) (squarefree_wTrickModulus N) hR_pos hR₂_pos le_rfl
    (Nat.cast_nonneg M) (maxPiFlatDiscrepancy_nonneg M)
    (fun q hq1 hqle ↦ totient_mul_maxPiFlatDiscrepancy_le hq1 (hqle.trans hW_RR2_le_M))
  have hlog_RR2 : 1 + Real.log ((R * R₂ : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
    have hle : ((R * R₂ : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : R * R₂ ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hR_le_N (hR₂_le_R.trans hR_le_N)
      exact_mod_cast this
    have hlog : Real.log ((R * R₂ : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hpos : (0 : ℝ) < ((R * R₂ : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hR_pos hR₂_pos)
      simpa [Real.log_pow] using Real.log_le_log hpos hle
    linarith
  have hlogM_pow : ((Real.log (N : ℝ)) ^ (E_log + 2) / (2 : ℝ) ^ (E_log + 2)) ^ 2 ≤
      (Real.log (M : ℝ)) ^ ((2 * E_log + 4 : ℕ) : ℝ) := by
    have hB_eq : (Real.log (M : ℝ)) ^ ((2 * E_log + 4 : ℕ) : ℝ) =
        ((Real.log (M : ℝ)) ^ (E_log + 2)) ^ 2 := by
      rw [Real.rpow_natCast, ← pow_mul]; congr 1; ring
    rw [hB_eq, ← div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) (E_log + 2)) 2
  have hbv_N : C_bv * (M : ℝ) / (Real.log (M : ℝ)) ^ ((2 * E_log + 4 : ℕ) : ℝ) ≤
      C_bv * ((N : ℝ) * (p₁ : ℝ)⁻¹) /
        ((Real.log (N : ℝ)) ^ (E_log + 2) / (2 : ℝ) ^ (E_log + 2)) ^ 2 := by
    refine div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hM_le_div hC_bv.le) (by positivity) hlogM_pow
  have h1 : 2 * (M : ℝ) * (4 * (1 + Real.log ((R * R₂ : ℕ) : ℝ))) ^ (2 ^ (4 * d)) ≤
      2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
        (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * ((N : ℝ) * (p₁ : ℝ)⁻¹) := by
    have hpow : (4 * (1 + Real.log ((R * R₂ : ℕ) : ℝ))) ^ (2 ^ (4 * d)) ≤
        (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (4 * d)) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc 2 * (M : ℝ) * (4 * (1 + Real.log ((R * R₂ : ℕ) : ℝ))) ^ (2 ^ (4 * d))
        ≤ 2 * ((N : ℝ) * (p₁ : ℝ)⁻¹) * (4 * (2 * (1 + Real.log (N : ℝ)))) ^ (2 ^ (4 * d)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le_div zero_le_two) hpow
            (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have h2 :
      (2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
        (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) *
      (C_bv * ((N : ℝ) * (p₁ : ℝ)⁻¹) /
        ((Real.log (N : ℝ)) ^ (E_log + 2) / (2 : ℝ) ^ (E_log + 2)) ^ 2) =
      (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
        ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
        (((2 : ℝ) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) /
          (Real.log (N : ℝ)) ^ (E_log + 2)) ^ 2 := by
    rw [div_pow, div_pow]; field_simp
  have h3 : (2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) ≤
      ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) ^ 2 :=
    le_self_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))) (by omega)
  have hsqrt_le :
      Real.sqrt (2 * (M : ℝ) * (4 * (1 + Real.log ((R * R₂ : ℕ) : ℝ))) ^ (2 ^ (4 * d))) *
        Real.sqrt (∑ q ∈ Finset.Icc 1 (W * (R * R₂)),
          ((μ q : ℝ) ^ 2) * maxPiFlatDiscrepancy M q) ≤
      Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) * (2 : ℝ) ^ (2 ^ (4 * d)) *
        (2 : ℝ) ^ (E_log + 2) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) /
        (Real.log (N : ℝ)) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹) := by
    calc _ ≤ Real.sqrt (2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
              (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) *
            Real.sqrt (C_bv * ((N : ℝ) * (p₁ : ℝ)⁻¹) /
              ((Real.log (N : ℝ)) ^ (E_log + 2) / (2 : ℝ) ^ (E_log + 2)) ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt (hbv_bd.trans hbv_N))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((2 * (4 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (2 ^ (4 * d)) *
              (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) *
            (C_bv * ((N : ℝ) * (p₁ : ℝ)⁻¹) /
              ((Real.log (N : ℝ)) ^ (E_log + 2) / (2 : ℝ) ^ (E_log + 2)) ^ 2)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
            (((2 : ℝ) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) /
              (Real.log (N : ℝ)) ^ (E_log + 2)) ^ 2) := by rw [h2]
      _ ≤ Real.sqrt ((2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) ^ 2 *
            (((2 : ℝ) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) /
              (Real.log (N : ℝ)) ^ (E_log + 2)) ^ 2) := by gcongr
      _ = Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            ((2 : ℝ) ^ (2 ^ (4 * d)) * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) *
            (((2 : ℝ) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) /
              (Real.log (N : ℝ)) ^ (E_log + 2)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  have hM2_eq : M_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) =
      (M_F * 24 ^ (d + 2)) ^ 2 * (1 + Real.log (N : ℝ)) ^ E_log := by
    rw [hE_eq]; dsimp [M_lam]; simp only [mul_pow, ← pow_mul, pow_add]; ring
  calc _ ≤ M_lam ^ 2 * (Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
            (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d)) /
            (Real.log (N : ℝ)) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (henlarge.trans (hcs.trans hsqrt_le)) (sq_nonneg _)
    _ = Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) * (2 : ℝ) ^ (2 ^ (4 * d)) *
          (2 : ℝ) ^ (E_log + 2) * (M_lam ^ 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ (4 * d))) /
          (Real.log (N : ℝ)) ^ (E_log + 2) * ((N : ℝ) * (p₁ : ℝ)⁻¹) := by ring
    _ = _ := by rw [hM2_eq]; ring

/-- Arithmetic inequalities for a prime slice `p₁ < R = ⌈N^(θ/2 - δ)⌉₊`: bounds on
`R₂ = (R - 1) / p₁ + 1`, `M = N / p₁`, `log M`, and `W * (R * R₂) ≤ M^(θ - δ)`. -/
private lemma p1_slice_arith_bounds
    {θ δ : ℝ} (hθ₁ : θ ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    {N W R p₁ a : ℕ} (hN16 : 16 ≤ N) (hN_a : 2 * a + 16 ≤ N)
    (hN_δ : (16 : ℝ) ≤ (N : ℝ) ^ δ)
    (hR_le_2 : (R : ℝ) ≤ 2 * (N : ℝ) ^ (θ / 2 - δ))
    (hW_le_δ : (W : ℝ) ≤ (1 / 16) * (N : ℝ) ^ δ)
    (hp₁_pos : 1 ≤ p₁) (hp₁_hi : p₁ < R) :
    let R₂ := (R - 1) / p₁ + 1
    let M := N / p₁
    (1 ≤ R₂) ∧ (R₂ ≤ R) ∧ ((R₂ : ℝ) ≤ 4 * (N : ℝ) ^ (θ / 2 - δ) / (p₁ : ℝ)) ∧
    (2 ≤ M) ∧ ((1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ)) ∧
    (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < (N - a) / p₁) ∧
    (W * (R * R₂) ≤ ⌊(M : ℝ) ^ (θ - δ)⌋₊) ∧ (W * (R * R₂) ≤ M) := by
  intro R₂ M
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hp₁_pos_r : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁_pos
  have hR₂_pos : 1 ≤ R₂ := Nat.succ_le_succ (Nat.zero_le _)
  have hR₂_le_R : R₂ ≤ R := by
    have : (R - 1) / p₁ ≤ R - 1 := Nat.div_le_self _ _
    omega
  have hR₂_le_real : (R₂ : ℝ) ≤ 4 * R_real / (p₁ : ℝ) := by
    have h1 : (R₂ : ℝ) ≤ (R : ℝ) / (p₁ : ℝ) + 1 := by
      have hdiv : (((R - 1) / p₁ : ℕ) : ℝ) ≤ (R : ℝ) / (p₁ : ℝ) := by
        have hsub : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
        exact (Nat.cast_div_le (m := R - 1) (n := p₁) (α := ℝ)).trans
          (div_le_div_of_nonneg_right hsub hp₁_pos_r.le)
      have hcast : (R₂ : ℝ) = (((R - 1) / p₁ : ℕ) : ℝ) + 1 := by dsimp [R₂]; push_cast; ring
      rw [hcast]; linarith
    have h2 : (1 : ℝ) ≤ (R : ℝ) / (p₁ : ℝ) :=
      (one_le_div hp₁_pos_r).mpr (Nat.cast_le.mpr hp₁_hi.le)
    have h3 : (R : ℝ) / (p₁ : ℝ) ≤ 2 * R_real / (p₁ : ℝ) :=
      div_le_div_of_nonneg_right hR_le_2 hp₁_pos_r.le
    have h4 : 2 * (2 * R_real / (p₁ : ℝ)) = 4 * R_real / (p₁ : ℝ) := by ring
    linarith
  have hp₁_bd : (p₁ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 - δ) := by
    have hle : R_real ≤ (N : ℝ) ^ (1 / 2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
    exact (Nat.cast_le.mpr hp₁_hi.le).trans (by linarith)
  have hsplit : (N : ℝ) ^ (1 / 2 - δ) = (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ δ :=
    Real.rpow_sub hN_pos (1 / 2 : ℝ) δ
  have h8 : 8 * (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hsplit] at hp₁_bd
    have hle : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / 16 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by norm_num) hN_δ
    linarith
  have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have h4s : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
  have h2p₁_le_N : 2 * p₁ ≤ N := by
    have hle : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have : (2 * p₁ : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hM_ge_half : (N : ℝ) / (2 * (p₁ : ℝ)) ≤ (M : ℝ) := by
    have h1 : N < p₁ * (M + 1) := by
      rw [mul_add, mul_one, mul_comm]; exact Nat.lt_div_mul_add (a := N) hp₁_pos
    have hM_pos : 1 ≤ M := Nat.div_pos (by omega : p₁ ≤ N) hp₁_pos
    have h3 : N ≤ p₁ * (2 * M) := h1.le.trans (Nat.mul_le_mul_left p₁ (by omega))
    have h3r : (N : ℝ) ≤ (2 * (p₁ : ℝ)) * (M : ℝ) := by
      have : (N : ℝ) ≤ ((p₁ * (2 * M) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this; linarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hM_ge_sqrt : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
    have hle2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / (2 * (p₁ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (p₁ : ℝ))
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) := hsq
    exact hle2.trans hM_ge_half
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hlogM_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    simpa [Real.log_rpow hN_pos] using Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hM_ge_sqrt
  have hsqrt_lt : ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < (N - a) / p₁ := by
    have hN_sub : (N : ℝ) / 2 ≤ ((N - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ N)]
      have h2m : 2 * (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * a ≤ N)
      linarith
    have hge2 : 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((N - a : ℕ) : ℝ) / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp₁_pos_r]
      calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (p₁ : ℝ)
          = (1 / 4) * ((N : ℝ) ^ (1 / 2 : ℝ) * (8 * (p₁ : ℝ))) := by ring
        _ ≤ (1 / 4) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = (N : ℝ) / 4 := by rw [hsq]; ring
        _ ≤ ((N - a : ℕ) : ℝ) := by linarith
    have hdiv_ge : ((N - a : ℕ) : ℝ) / (p₁ : ℝ) - 1 < (((N - a) / p₁ : ℕ) : ℝ) := by
      have hlt_r : ((N - a : ℕ) : ℝ) <
          (((N - a) / p₁ : ℕ) : ℝ) * (p₁ : ℝ) + (p₁ : ℝ) := by
        exact_mod_cast Nat.lt_div_mul_add (a := N - a) hp₁_pos
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp₁_pos_r]; linarith
    have hfl : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    exact_mod_cast (by linarith : (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) < (((N - a) / p₁ : ℕ) : ℝ))
  have hW_RR2_le : ((W * (R * R₂) : ℕ) : ℝ) ≤ (M : ℝ) ^ (θ - δ) := by
    have hθδ_nn : 0 ≤ θ - δ := by linarith
    have hθδ_le1 : θ - δ ≤ 1 := by linarith
    have h1 : ((W * (R * R₂) : ℕ) : ℝ) ≤ (1 / 2) * (N : ℝ) ^ (θ - δ) / (p₁ : ℝ) := by
      have hRsq : R_real ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
        dsimp [R_real]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        congr 1; push_cast; ring
      have hRR2 : (R : ℝ) * (R₂ : ℝ) ≤ 8 * (N : ℝ) ^ (θ - 2 * δ) / (p₁ : ℝ) := by
        calc (R : ℝ) * (R₂ : ℝ)
            ≤ (2 * R_real) * (4 * R_real / (p₁ : ℝ)) :=
              mul_le_mul hR_le_2 hR₂_le_real (Nat.cast_nonneg _) (by positivity)
          _ = 8 * R_real ^ 2 / (p₁ : ℝ) := by ring
          _ = 8 * (N : ℝ) ^ (θ - 2 * δ) / (p₁ : ℝ) := by rw [hRsq]
      calc ((W * (R * R₂) : ℕ) : ℝ) = (W : ℝ) * ((R : ℝ) * (R₂ : ℝ)) := by push_cast; ring
        _ ≤ ((1 / 16) * (N : ℝ) ^ δ) * (8 * (N : ℝ) ^ (θ - 2 * δ) / (p₁ : ℝ)) :=
            mul_le_mul hW_le_δ hRR2 (by positivity) (by positivity)
        _ = (1 / 2) * ((N : ℝ) ^ δ * (N : ℝ) ^ (θ - 2 * δ)) / (p₁ : ℝ) := by ring
        _ = (1 / 2) * (N : ℝ) ^ (θ - δ) / (p₁ : ℝ) := by
            rw [← Real.rpow_add hN_pos, show δ + (θ - 2 * δ) = θ - δ by ring]
    have h2 : (1 / 2) * (N : ℝ) ^ (θ - δ) / (p₁ : ℝ) ≤ (M : ℝ) ^ (θ - δ) := by
      have h2pow : (2 * (p₁ : ℝ)) ^ (θ - δ) ≤ 2 * (p₁ : ℝ) := by
        have hge1 : (1 : ℝ) ≤ 2 * (p₁ : ℝ) := by
          have : (1 : ℝ) ≤ (p₁ : ℝ) := Nat.one_le_cast.mpr hp₁_pos; linarith
        simpa using Real.rpow_le_rpow_of_exponent_le hge1 hθδ_le1
      calc (1 / 2) * (N : ℝ) ^ (θ - δ) / (p₁ : ℝ)
          = (N : ℝ) ^ (θ - δ) / (2 * (p₁ : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (θ - δ) / (2 * (p₁ : ℝ)) ^ (θ - δ) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by positivity) h2pow
        _ = ((N : ℝ) / (2 * (p₁ : ℝ))) ^ (θ - δ) :=
            (Real.div_rpow hN_pos.le (by positivity) _).symm
        _ ≤ (M : ℝ) ^ (θ - δ) :=
            Real.rpow_le_rpow (by positivity) hM_ge_half hθδ_nn
    exact h1.trans h2
  have hW_RR2_le_M : W * (R * R₂) ≤ M := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have : (M : ℝ) ^ (θ - δ) ≤ (M : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by linarith : θ - δ ≤ 1)
    exact_mod_cast hW_RR2_le.trans this
  exact ⟨hR₂_pos, hR₂_le_R, hR₂_le_real, hM2, hlogM_ge, hsqrt_lt,
    Nat.le_floor hW_RR2_le, hW_RR2_le_M⟩

/-- Unified error-term convergence for $p_1$-sliced double divisor sums weighted by any
`(w₁, w₂)` satisfying the standard polylogarithmic bound and `R₂`-support condition on `w₂`. -/
private lemma tendsto_p1_slice_err_zero
    {d : ℕ} {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {θ η δ : ℝ} (hθ₁ : θ ≤ 1) (hbvP : BombieriVinogradovPrimes θ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ))
    (m : Fin (d + 1)) {M_F : ℝ} (hM_F : 0 ≤ M_F)
    (w₁ w₂ : ℕ → ℕ → (Fin d → ℕ) → ℝ)
    (hw₁_bd : ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        ∀ v', |w₁ N p₁ v'| ≤ M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2))
    (hw₂_bd : ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        ∀ v', |w₂ N p₁ v'| ≤ M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2))
    (hw₂_supp : ∀ᶠ N : ℕ in atTop,
      ∀ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
        ∀ v', v' ∉ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
            ((⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ - 1) / p₁ + 1) → w₂ N p₁ v' = 0) :
    Tendsto
      (fun N : ℕ ↦
        ((∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
            ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
              ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
                w₁ N p₁ v₁' * w₂ N p₁ v₂' *
                  (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                    (n : ℤ) ≡ ν₀ N [ZMOD (wTrickModulus N : ℤ)] ∧
                    (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                    (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                    0 ≤ (n : ℤ) + h m ∧
                    p₁ ∣ ((n : ℤ) + h m).toNat ∧
                    (((n : ℤ) + h m).toNat / p₁).Prime ∧
                    ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)) -
         (∑ p₁ ∈ (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊).filter Nat.Prime,
            ((piFlat (N / p₁) : ℝ) / ((wTrickModulus N).totient : ℝ)) *
              ∑ v₁' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
                  ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
                ∑ v₂' ∈ Nat.selbergSupportFinset d (wTrickModulus N * p₁)
                    ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊,
                  if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                    w₁ N p₁ v₁' * w₂ N p₁ v₂' /
                      ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
                  else 0)) /
          sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 0) := by
  refine tendsto_div_sonoNormFactor_zero_of_div_nat_zero (by omega : 1 ≤ d + 1) hδ₀ hδ₁ ?_
  -- Choose BV exponent B_bv large enough to beat all log factors + harmonic sum over p₁
  set E_log : ℕ := 2 * (d + 2) + 2 ^ (4 * d)
  set B_bv : ℝ := ((2 * E_log + 4 : ℕ) : ℝ)
  have hB_pos : 0 < B_bv := by positivity
  rw [bombieriVinogradovPrimes_def] at hbvP
  obtain ⟨C_bv, hC_bv, hbvP_bd⟩ := hbvP δ hδ₀ B_bv hB_pos
  set A₁ : ℕ := 2 * (d + 2) + 2 * 2 ^ d + 1
  set C₁ : ℝ := (2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d)
  set C₂ : ℝ := (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
      (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) * (2 : ℝ) ^ (E_log + 1)
  have hlim₁ : Tendsto (fun N : ℕ ↦ C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow_zero (by linarith : 0 < 2 * δ) A₁).const_mul C₁
  have hlim₂ : Tendsto (fun N : ℕ ↦ C₂ * (1 / Real.log (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hinv.const_mul C₂
  have hlim_sum :
      Tendsto (fun N : ℕ ↦
        C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) +
        C₂ * (1 / Real.log (N : ℝ))) atTop (𝓝 0) := by
    simpa using hlim₁.add hlim₂
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_sum
  have hcut := tendsto_wTrickCutoff_atTop.eventually (eventually_ge_atTop ((tupleDiam h : ℝ) + 1))
  have hR_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hW_small_δ : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) / (N : ℝ) ^ δ < 1 / 16 :=
    (tendsto_wTrickModulus_div_rpow_zero hδ₀).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  have hW_small_η : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) / (N : ℝ) ^ η < 1 / 2 :=
    (tendsto_wTrickModulus_div_rpow_zero hη₀).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN_η_large : ∀ᶠ N : ℕ in atTop, (tupleDiam h : ℝ) + 4 ≤ (N : ℝ) ^ η :=
    ((tendsto_rpow_atTop hη₀).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((tupleDiam h : ℝ) + 4))
  have hN_δ_large : ∀ᶠ N : ℕ in atTop, (16 : ℝ) ≤ (N : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ₀).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 16)
  filter_upwards [hcut, hR_large, hW_small_δ, hW_small_η, hN_η_large, hN_δ_large,
    hw₁_bd, hw₂_bd, hw₂_supp, eventually_ge_atTop (max 16 (2 * (h m).natAbs + 16))]
    with N hcutN hR2 hW_δ hW_η hN_η hN_δ hw₁N hw₂N hw₂sN hN_big
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_hm : 2 * (h m).natAbs + 16 ≤ N := le_trans (le_max_right _ _) hN_big
  set R_real := (N : ℝ) ^ (θ / 2 - δ)
  set R := ⌈R_real⌉₊
  set W := wTrickModulus N
  set P_R := (Finset.Ioo ⌊(N : ℝ) ^ η⌋₊ R).filter Nat.Prime
  set M_lam := M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle : R_real ≤ (R : ℝ) := Nat.le_ceil R_real
    rw [h0] at hle; simp at hle; linarith
  have hR_le_2 : (R : ℝ) ≤ 2 * R_real := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R_real)).le; linarith
  have hR_le_N : (R : ℝ) ≤ (N : ℝ) := by
    have h1 : R_real ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    linarith
  have hR_le_N_nat : R ≤ N := by exact_mod_cast hR_le_N
  have hW_diam : ∀ p : ℕ, p.Prime → p ≤ tupleDiam h → p ∣ W := fun p hp hle ↦
    prime_dvd_wTrickModulus_of_le hp (Nat.le_floor
      ((Nat.cast_le (α := ℝ)).mpr hle |>.trans (by linarith)))
  have hW_le_δ : (W : ℝ) ≤ (1 / 16) * (N : ℝ) ^ δ := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos δ)).mp hW_δ
    linarith
  have hW_lt_η : (W : ℝ) < (1 / 2) * (N : ℝ) ^ η :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos η)).mp hW_η
  -- Slice-by-slice error bound for each p₁ ∈ P_R
  have hslice : ∀ p₁ ∈ P_R,
      |(∑ v₁' ∈ Nat.selbergSupportFinset d W R,
          ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
            w₁ N p₁ v₁' * w₂ N p₁ v₂' *
              (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
                (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                0 ≤ (n : ℤ) + h m ∧
                p₁ ∣ ((n : ℤ) + h m).toNat ∧
                (((n : ℤ) + h m).toNat / p₁).Prime ∧
                ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)) -
        ((piFlat (N / p₁) : ℝ) / (W.totient : ℝ)) *
          ∑ v₁' ∈ Nat.selbergSupportFinset d (W * p₁) R,
            ∑ v₂' ∈ Nat.selbergSupportFinset d (W * p₁) R,
              if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                w₁ N p₁ v₁' * w₂ N p₁ v₂' /
                  ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
              else 0| ≤
      ((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
          ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) *
          ((N : ℝ) * (p₁ : ℝ)⁻¹) +
      ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
          (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
          ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2))) *
          ((N : ℝ) * (p₁ : ℝ)⁻¹) := by
    intro p₁ hp₁_mem
    rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁_ioo, hp₁_pr⟩
    rcases Finset.mem_Ioo.mp hp₁_ioo with ⟨hp₁_lo, hp₁_hi⟩
    have hp₁_pos : 1 ≤ p₁ := hp₁_pr.one_le
    have hp₁_pos_r : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁_pos
    have hp₁_gt_diam : tupleDiam h < p₁ := by
      have h1 : tupleDiam h + 3 ≤ ⌊(N : ℝ) ^ η⌋₊ :=
        Nat.le_floor (by push_cast; linarith)
      omega
    have hW_lt_p₁ : W < p₁ := by
      have h1 : W ≤ ⌊(N : ℝ) ^ η⌋₊ := Nat.le_floor (by linarith)
      omega
    have hp₁W : p₁.Coprime W :=
      hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (wTrickModulus_pos N) hW_lt_p₁)
    set R₂ := (R - 1) / p₁ + 1
    set M := N / p₁
    obtain ⟨hR₂_pos, hR₂_le_R, hR₂_le_real, hM2, hlogM_ge, hsqrt_lt,
      hW_RR2_floor, hW_RR2_le_M⟩ :=
      p1_slice_arith_bounds hθ₁ hδ₀ hδ₁ hN16 hN_hm hN_δ hR_le_2 hW_le_δ hp₁_pos hp₁_hi
    -- Restrict both sums to D₁ = D(W * p₁, R) and D₂ = D(W * p₁, R₂)
    set D₁ := Nat.selbergSupportFinset d (W * p₁) R
    set D₂ := Nat.selbergSupportFinset d (W * p₁) R₂
    have hD₁_sub : D₁ ⊆ Nat.selbergSupportFinset d W R := fun v' hv' ↦ by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv' with ⟨hlt, hsq, hcop⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcop.coprime_mul_right_right⟩
    have hD₂_sub_D₁ : D₂ ⊆ D₁ := fun v' hv' ↦ by
      rcases Nat.mem_selbergSupportFinset_iff.mp hv' with ⟨hlt, hsq, hcop⟩
      exact Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt.trans_le hR₂_le_R, hsq, hcop⟩
    have hD₂_sub : D₂ ⊆ Nat.selbergSupportFinset d W R := hD₂_sub_D₁.trans hD₁_sub
    have hsum_lhs_eq :
        (∑ v₁' ∈ Nat.selbergSupportFinset d W R,
          ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
            w₁ N p₁ v₁' * w₂ N p₁ v₂' *
              (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
                (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                0 ≤ (n : ℤ) + h m ∧
                p₁ ∣ ((n : ℤ) + h m).toNat ∧
                (((n : ℤ) + h m).toNat / p₁).Prime ∧
                ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)) =
        ∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂,
          w₁ N p₁ v₁' * w₂ N p₁ v₂' *
            (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              0 ≤ (n : ℤ) + h m ∧
              p₁ ∣ ((n : ℤ) + h m).toNat ∧
              (((n : ℤ) + h m).toNat / p₁).Prime ∧
              ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) := by
      symm
      rw [Finset.sum_subset hD₁_sub]
      · refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
        exact Finset.sum_subset hD₂_sub fun v₂' _ hv₂'_not ↦ by
          rw [hw₂sN p₁ hp₁_mem v₂' hv₂'_not, mul_zero, zero_mul]
      · intro v₁' hv₁' hv₁'_not
        refine Finset.sum_eq_zero fun v₂' _ ↦ ?_
        -- Since v₁' ∈ D(W, R) \ D(W * p₁, R), p₁ divides some v₁' j, so the n-filter is empty
        rcases Nat.mem_selbergSupportFinset_iff.mp hv₁' with ⟨hlt, hsq, hcopW⟩
        have hnot_cop : ¬ (∏ j, v₁' j).Coprime p₁ := fun hcop_p₁ ↦
          hv₁'_not (Nat.mem_selbergSupportFinset_iff.mpr ⟨hlt, hsq, hcopW.mul_right hcop_p₁⟩)
        have hp₁_dvd_prod : p₁ ∣ ∏ j, v₁' j := by
          by_contra hndvd
          exact hnot_cop (hp₁_pr.coprime_iff_not_dvd.mpr hndvd).symm
        obtain ⟨j₀, _, hj₀⟩ := hp₁_pr.prime.exists_mem_finset_dvd hp₁_dvd_prod
        have hempty :
            (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
              (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
              (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
              0 ≤ (n : ℤ) + h m ∧
              p₁ ∣ ((n : ℤ) + h m).toNat ∧
              (((n : ℤ) + h m).toNat / p₁).Prime ∧
              ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n _ ⟨_, h1, _, hnn, hdvd_m, _, _⟩
          have hd1 : (p₁ : ℤ) ∣ (n : ℤ) + h (m.succAbove j₀) :=
            (Int.ofNat_dvd.mpr hj₀).trans (h1 j₀)
          have hd2 : (p₁ : ℤ) ∣ (n : ℤ) + h m := by
            have := Int.ofNat_dvd.mpr hdvd_m
            rwa [Int.toNat_of_nonneg hnn] at this
          have hdiff : (p₁ : ℤ) ∣ h (m.succAbove j₀) - h m := by
            have hsub := dvd_sub hd1 hd2
            rwa [show ((n : ℤ) + h (m.succAbove j₀)) - ((n : ℤ) + h m) =
              h (m.succAbove j₀) - h m by ring] at hsub
          have hne : h (m.succAbove j₀) - h m ≠ 0 :=
            sub_ne_zero.mpr (hh.ne (Fin.succAbove_ne m j₀))
          have hdvd_abs : p₁ ∣ (h (m.succAbove j₀) - h m).natAbs :=
            Int.ofNat_dvd_left.mp hdiff
          have hle_diam : p₁ ≤ tupleDiam h :=
            (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_abs).trans
              (natAbs_sub_le_tupleDiam h (m.succAbove j₀) m)
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hsum_rhs_eq :
        (∑ v₁' ∈ D₁, ∑ v₂' ∈ D₁,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            w₁ N p₁ v₁' * w₂ N p₁ v₂' /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
          else 0) =
        ∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            w₁ N p₁ v₁' * w₂ N p₁ v₂' /
              ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun v₁' _ ↦ ?_
      symm
      exact Finset.sum_subset hD₂_sub_D₁ fun v₂' _ hv₂'_not ↦ by
        split_ifs
        · rw [hw₂sN p₁ hp₁_mem v₂' hv₂'_not, mul_zero, zero_div]
        · rfl
    rw [hsum_lhs_eq, hsum_rhs_eq, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    -- Pointwise bound on each (v₁', v₂') ∈ D₁ × D₂
    have hterm := fun (v₁' : Fin d → ℕ) (hv₁' : v₁' ∈ D₁) (v₂' : Fin d → ℕ) (hv₂' : v₂' ∈ D₂) ↦
      abs_p1_slice_term_le hh m hp₁_pos hp₁W (by omega) (by positivity) hsqrt_lt hW_diam (hν₀ N m)
        (hw₁N p₁ hp₁_mem) (hw₂N p₁ hp₁_mem) hR₂_le_R hv₁' hv₂'
    -- Sum over D₁ × D₂
    have hsum_2 :
        |∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂,
          (w₁ N p₁ v₁' * w₂ N p₁ v₂' *
              (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
                (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                0 ≤ (n : ℤ) + h m ∧
                p₁ ∣ ((n : ℤ) + h m).toNat ∧
                (((n : ℤ) + h m).toNat / p₁).Prime ∧
                ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ) -
            ((piFlat M : ℝ) / (W.totient : ℝ)) *
              (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                w₁ N p₁ v₁' * w₂ N p₁ v₂' /
                  ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
              else 0))| ≤
        (D₁.card : ℝ) * (D₂.card : ℝ) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 6)) +
        M_lam ^ 2 * (∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂,
          if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
            maxPiFlatDiscrepancy M (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0) := by
      calc _ ≤ ∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂, |_| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ v₁' ∈ D₁, ∑ v₂' ∈ D₂,
              (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 6) +
                M_lam ^ 2 * (if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                  maxPiFlatDiscrepancy M (W * ∏ j : Fin d, Nat.lcm (v₁' j) (v₂' j)) else 0)) :=
            Finset.sum_le_sum fun v₁' hv₁' ↦
              Finset.sum_le_sum fun v₂' hv₂' ↦ hterm v₁' hv₁' v₂' hv₂'
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
    -- Bound piece 1 (boundary) for this p₁
    have hp1 :
        (D₁.card : ℝ) * (D₂.card : ℝ) * (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 6)) ≤
        ((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
          ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) *
          ((N : ℝ) * (p₁ : ℝ)⁻¹) := by
      have hcard1 : (D₁.card : ℝ) ≤ (2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d) :=
        (card_selbergSupportFinset_le d (W * p₁) hR_pos).trans
          (mul_le_mul hR_le_2 (pow_le_pow_left₀ (by positivity) (by gcongr) _)
            (by positivity) (by positivity))
      have hR₂_le_N : (R₂ : ℝ) ≤ (N : ℝ) := (Nat.cast_le.mpr hR₂_le_R).trans hR_le_N
      have hcard2 : (D₂.card : ℝ) ≤
          (4 * R_real / (p₁ : ℝ)) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d) :=
        (card_selbergSupportFinset_le d (W * p₁) hR₂_pos).trans
          (mul_le_mul hR₂_le_real (pow_le_pow_left₀ (by positivity) (by gcongr) _)
            (by positivity) (by positivity))
      have hRsq : R_real ^ 2 ≤ (N : ℝ) ^ (1 - 2 * δ) := by
        have hpow : R_real ^ 2 = (N : ℝ) ^ (θ - 2 * δ) := by
          dsimp [R_real]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
          congr 1; push_cast; ring
        rw [hpow]
        exact Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
      have hN_split : (N : ℝ) ^ (1 - 2 * δ) = (N : ℝ) / (N : ℝ) ^ (2 * δ) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
      calc _ ≤ ((2 * R_real) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) *
                ((4 * R_real / (p₁ : ℝ)) * (4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) *
                (M_lam ^ 2 * (2 * ((h m).natAbs : ℝ) + 6)) := by gcongr
        _ = 8 * (2 * ((h m).natAbs : ℝ) + 6) * R_real ^ 2 * (p₁ : ℝ)⁻¹ *
              (((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2 * M_lam ^ 2) := by ring
        _ ≤ 8 * (2 * ((h m).natAbs : ℝ) + 6) * (N : ℝ) ^ (1 - 2 * δ) * (p₁ : ℝ)⁻¹ *
              (((4 * (1 + Real.log (N : ℝ))) ^ (2 ^ d)) ^ 2 * M_lam ^ 2) := by gcongr
        _ = _ := by
              rw [hN_split]
              dsimp [M_lam]
              simp only [mul_pow, ← pow_mul, pow_add]
              ring
    -- Bound piece 2 (BV discrepancy) for this p₁
    have hp2 := abs_p1_slice_bv_le hM_F hC_bv rfl hp₁_pos hR_pos hR₂_pos hR_le_N_nat hR₂_le_R
      hlogN_ge1 hlogM_ge hW_RR2_le_M
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hW_RR2_floor)
        fun q _ _ ↦ mul_nonneg (sq_nonneg _) (maxPiFlatDiscrepancy_nonneg M q)).trans
        (hbvP_bd M hM2))
    exact hsum_2.trans (add_le_add hp1 hp2)
  -- Sum slice bounds over p₁ ∈ P_R and use ∑_{p₁ ∈ P_R} 1/p₁ ≤ 1 + log N
  have hharm : (∑ p₁ ∈ P_R, (p₁ : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) :=
    (sum_prime_Ioo_inv_le_one_add_log hR_pos).trans
      (by linarith [Real.log_le_log (Nat.cast_pos.mpr hR_pos) hR_le_N])
  have hlog_ratio :
      (1 + Real.log (N : ℝ)) ^ (E_log + 1) / (Real.log (N : ℝ)) ^ (E_log + 2) ≤
      (2 : ℝ) ^ (E_log + 1) / Real.log (N : ℝ) := by
    have h1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hpow : (Real.log (N : ℝ)) ^ (E_log + 2) =
        (Real.log (N : ℝ)) ^ (E_log + 1) * Real.log (N : ℝ) := pow_succ _ _
    calc (1 + Real.log (N : ℝ)) ^ (E_log + 1) / (Real.log (N : ℝ)) ^ (E_log + 2)
        ≤ (2 * Real.log (N : ℝ)) ^ (E_log + 1) /
            ((Real.log (N : ℝ)) ^ (E_log + 1) * Real.log (N : ℝ)) := by
          rw [hpow]; gcongr
      _ = (2 : ℝ) ^ (E_log + 1) / Real.log (N : ℝ) := by
          rw [mul_pow]; field_simp
  rw [← Finset.sum_sub_distrib]
  have htot_sum :
      |∑ p₁ ∈ P_R,
        ((∑ v₁' ∈ Nat.selbergSupportFinset d W R,
            ∑ v₂' ∈ Nat.selbergSupportFinset d W R,
              w₁ N p₁ v₁' * w₂ N p₁ v₂' *
                (((Finset.Ico N (2 * N)).filter (fun n : ℕ ↦
                  (n : ℤ) ≡ ν₀ N [ZMOD (W : ℤ)] ∧
                  (∀ j : Fin d, (v₁' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                  (∀ j : Fin d, (v₂' j : ℤ) ∣ (n : ℤ) + h (m.succAbove j)) ∧
                  0 ≤ (n : ℤ) + h m ∧
                  p₁ ∣ ((n : ℤ) + h m).toNat ∧
                  (((n : ℤ) + h m).toNat / p₁).Prime ∧
                  ⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ < ((n : ℤ) + h m).toNat / p₁)).card : ℝ)) -
          ((piFlat (N / p₁) : ℝ) / (W.totient : ℝ)) *
            ∑ v₁' ∈ Nat.selbergSupportFinset d (W * p₁) R,
              ∑ v₂' ∈ Nat.selbergSupportFinset d (W * p₁) R,
                if ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → (v₁' i₁).Coprime (v₂' i₂) then
                  w₁ N p₁ v₁' * w₂ N p₁ v₂' /
                    ∏ j : Fin d, ((Nat.lcm (v₁' j) (v₂' j)).totient : ℝ)
                else 0)| ≤
      (((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
          ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) +
       ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
          (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
          ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2)))) *
        ((N : ℝ) * (1 + Real.log (N : ℝ))) := by
    calc _ ≤ ∑ p₁ ∈ P_R, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p₁ ∈ P_R,
            ((((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
                ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) +
              ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
                (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
                ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2)))) *
              ((N : ℝ) * (p₁ : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun p₁ hp₁ ↦ (hslice p₁ hp₁).trans_eq (by ring)
      _ = ((((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
              ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) +
            ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
              (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
              ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2)))) *
            (N : ℝ)) * (∑ p₁ ∈ P_R, (p₁ : ℝ)⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
          have hnn : 0 ≤ (((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 *
                4 ^ (2 * 2 ^ d) *
                ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) +
              ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
                (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
                ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2)))) *
              (N : ℝ) := by positivity
          calc _ ≤ _ * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hharm hnn
            _ = _ := by ring
  calc _ / (N : ℝ)
      ≤ ((((2 * ((h m).natAbs : ℝ) + 6) * 8 * (M_F * 24 ^ (d + 2)) ^ 2 * 4 ^ (2 * 2 ^ d) *
            ((1 + Real.log (N : ℝ)) ^ (2 * (d + 2) + 2 * 2 ^ d) / (N : ℝ) ^ (2 * δ))) +
          ((M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
            (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
            ((1 + Real.log (N : ℝ)) ^ E_log / (Real.log (N : ℝ)) ^ (E_log + 2)))) *
          ((N : ℝ) * (1 + Real.log (N : ℝ)))) / (N : ℝ) :=
        div_le_div_of_nonneg_right htot_sum hN_pos.le
    _ = C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) +
        (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
          (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
          ((1 + Real.log (N : ℝ)) ^ (E_log + 1) / (Real.log (N : ℝ)) ^ (E_log + 2)) := by
        have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
        dsimp [C₁, A₁]
        rw [pow_succ (1 + Real.log (N : ℝ)) (2 * (d + 2) + 2 * 2 ^ d),
          pow_succ (1 + Real.log (N : ℝ)) E_log]
        field_simp
    _ ≤ C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) +
        (M_F * 24 ^ (d + 2)) ^ 2 * Real.sqrt (2 * C_bv * (4 : ℝ) ^ (2 ^ (4 * d))) *
          (2 : ℝ) ^ (2 ^ (4 * d)) * (2 : ℝ) ^ (E_log + 2) *
          ((2 : ℝ) ^ (E_log + 1) / Real.log (N : ℝ)) := by gcongr
    _ = C₁ * ((1 + Real.log (N : ℝ)) ^ A₁ / (N : ℝ) ^ (2 * δ)) +
        C₂ * (1 / Real.log (N : ℝ)) := by dsimp [C₂]; ring

/-! ### 3. Corollaries for $S_{2,AB}^{(m)}$ and $S_{2,B}^{(m)}$ -/

/-- Support property of `maynardLambda` at `m.insertNth p₁ v'` for `1 ≤ p₁` and `1 ≤ R`. -/
private lemma maynardLambda_insertNth_prime_eq_zero_of_not_mem {d W : ℕ} {R_real : ℝ}
    {F : (Fin (d + 1) → ℝ) → ℝ} (m : Fin (d + 1)) {p₁ : ℕ} (hp₁ : 1 ≤ p₁)
    (hR_pos : 1 ≤ ⌈R_real⌉₊) {v' : Fin d → ℕ}
    (hv'_not : v' ∉ Nat.selbergSupportFinset d (W * p₁) ((⌈R_real⌉₊ - 1) / p₁ + 1)) :
    maynardLambda R_real W F (m.insertNth p₁ v') = 0 := by
  rw [maynardLambda_eq_selbergTupleLambda]
  apply Nat.selbergTupleLambda_eq_zero_of_notMem
  intro hmem
  rcases Nat.mem_selbergSupportFinset_iff.mp hmem with ⟨hlt, hsq, hcopW⟩
  rw [prod_insertNth] at hlt hsq hcopW
  refine hv'_not (Nat.mem_selbergSupportFinset_iff.mpr ⟨?_, ?_, ?_⟩)
  · have hle : p₁ * ∏ j, v' j ≤ ⌈R_real⌉₊ - 1 := by omega
    have hdiv : ∏ j, v' j ≤ (⌈R_real⌉₊ - 1) / p₁ := by
      rw [Nat.le_div_iff_mul_le hp₁, mul_comm]; exact hle
    omega
  · exact hsq.squarefree_of_dvd (dvd_mul_left _ p₁)
  · exact (Nat.coprime_mul_iff_left.mp hcopW).2.mul_right (Nat.coprime_of_squarefree_mul hsq).symm

/-- The error difference `(sonoS2ABSum - sonoS2ABMain) / sonoNormFactor` tends to $0$. -/
theorem tendsto_sonoS2AB_err_zero
    {d : ℕ} {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {θ η δ : ℝ} (hθ₁ : θ ≤ 1) (hbvP : BombieriVinogradovPrimes θ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ))
    (m : Fin (d + 1)) :
    Tendsto
      (fun N : ℕ ↦
        (sonoS2ABSum h θ η δ (ν₀ N) N F m - sonoS2ABMain θ η δ N F m) /
          sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 0) := by
  obtain ⟨M_F, _, hM_F, _, hF_bd, _⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  let w₁ : ℕ → ℕ → (Fin d → ℕ) → ℝ := fun N _ v' ↦
    maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth 1 v')
  let w₂ : ℕ → ℕ → (Fin d → ℕ) → ℝ := fun N p₁ v' ↦
    maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v')
  have hR_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hR_props : ∀ᶠ N : ℕ in atTop,
      1 ≤ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ ∧
      (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) ≤ (N : ℝ) := by
    filter_upwards [hR_large, eventually_ge_atTop 4] with N hR2 hN4
    set R_real := (N : ℝ) ^ (θ / 2 - δ)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hR_pos : 1 ≤ ⌈R_real⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle : R_real ≤ (⌈R_real⌉₊ : ℝ) := Nat.le_ceil R_real
      rw [h0] at hle; simp at hle; linarith
    have hR_le_2 : (⌈R_real⌉₊ : ℝ) ≤ 2 * R_real := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R_real)).le; linarith
    have h1 : R_real ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    exact ⟨hR_pos, by linarith⟩
  have hbd_all : ∀ᶠ N : ℕ in atTop, ∀ v : Fin (d + 1) → ℕ,
      |maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F v| ≤
        M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2) := by
    filter_upwards [hR_props] with N ⟨hR_pos, hR_le_N⟩ v
    rw [maynardLambda_eq_selbergTupleLambda]
    have hy_fold : (fun r : Fin (d + 1) → ℕ ↦
        if r ∈ Nat.selbergSupportFinset (d + 1) (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ)))
        else 0) = sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F := by
      ext r; rw [sonoY_def]
    rw [hy_fold]
    exact (abs_selbergTupleLambda_le hR_pos hM_F
      (abs_sonoY_le _ _ hM_F hF_bd) v).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) (d + 2)) hM_F)
  have hmain := tendsto_p1_slice_err_zero hh hθ₁ hbvP hδ₀ hδ₁ hη₀ hν₀ m hM_F w₁ w₂
    (hbd_all.mono fun N hN _ _ v' ↦ hN _)
    (hbd_all.mono fun N hN p₁ _ v' ↦ hN _)
    (hR_props.mono fun N ⟨hR_pos, _⟩ p₁ hp₁ v' hv' ↦
      maynardLambda_insertNth_prime_eq_zero_of_not_mem m
        (Finset.mem_filter.mp hp₁).2.one_le hR_pos hv')
  -- Identify the unified main sum with `sonoS2ABMain` for large N (once W < ⌊N^η⌋₊)
  have hW_small_η : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) / (N : ℝ) ^ η < 1 / 2 :=
    (tendsto_wTrickModulus_div_rpow_zero hη₀).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine hmain.congr' ?_
  filter_upwards [hW_small_η, eventually_ge_atTop 2] with N hW_η hN2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hW_lt_η : (wTrickModulus N : ℝ) < (1 / 2) * (N : ℝ) ^ η :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos η)).mp hW_η
  rw [sonoS2ABSum_def, sonoS2ABMain_def]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p₁ hp₁_mem ↦ ?_
  rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁_ioo, hp₁_pr⟩
  have hW_lt_p₁ : wTrickModulus N < p₁ := by
    have h1 : wTrickModulus N ≤ ⌊(N : ℝ) ^ η⌋₊ := Nat.le_floor (by linarith)
    exact lt_of_le_of_lt h1 (Finset.mem_Ioo.mp hp₁_ioo).1
  have hp₁W : p₁.Coprime (wTrickModulus N) :=
    hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (wTrickModulus_pos N) hW_lt_p₁)
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁' hv₁' ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₂' hv₂' ↦ ?_
  split_ifs
  · dsimp [w₁, w₂]
    have hy_fold : (fun r : Fin (d + 1) → ℕ ↦
        if r ∈ Nat.selbergSupportFinset (d + 1) (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ)))
        else 0) = sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F := by
      ext r; rw [sonoY_def]
    rw [maynardLambda_eq_selbergTupleLambda, maynardLambda_eq_selbergTupleLambda, hy_fold,
      selbergTupleLambda_insertNth_one_coprime hp₁_pr hp₁W (sonoY_supp _ _ F) m hv₁',
      selbergTupleLambda_insertNth_prime hp₁_pr hp₁W (sonoY_supp _ _ F) m hv₂']
    ring
  · ring

/-- The error difference `(sonoS2BSum - sonoS2BMain) / sonoNormFactor` tends to $0$. -/
theorem tendsto_sonoS2B_err_zero
    {d : ℕ} {h : Fin (d + 1) → ℤ} (hh : Function.Injective h)
    {θ η δ : ℝ} (hθ₁ : θ ≤ 1) (hbvP : BombieriVinogradovPrimes θ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < θ / 2)
    (hη₀ : 0 < η)
    {F : (Fin (d + 1) → ℝ) → ℝ} (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ u, u ∉ simplexRk (d + 1) → F u = 0)
    {ν₀ : ℕ → ℤ} (hν₀ : ∀ N m, IsCoprime (ν₀ N + h m) (wTrickModulus N : ℤ))
    (m : Fin (d + 1)) :
    Tendsto
      (fun N : ℕ ↦
        (sonoS2BSum h θ η δ (ν₀ N) N F m - sonoS2BMain θ η δ N F m) /
          sonoNormFactor (d + 1) θ δ N)
      atTop (𝓝 0) := by
  obtain ⟨M_F, _, hM_F, _, hF_bd, _⟩ :=
    exists_bound_and_lipschitz_of_contDiff_simplexRk hF_smooth hF_supp
  let w : ℕ → ℕ → (Fin d → ℕ) → ℝ := fun N p₁ v' ↦
    maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F (m.insertNth p₁ v')
  have hR_large : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (θ / 2 - δ) :=
    ((tendsto_rpow_atTop (by linarith : 0 < θ / 2 - δ)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  have hR_props : ∀ᶠ N : ℕ in atTop,
      1 ≤ ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ ∧
      (⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ : ℝ) ≤ (N : ℝ) := by
    filter_upwards [hR_large, eventually_ge_atTop 4] with N hR2 hN4
    set R_real := (N : ℝ) ^ (θ / 2 - δ)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hR_pos : 1 ≤ ⌈R_real⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle : R_real ≤ (⌈R_real⌉₊ : ℝ) := Nat.le_ceil R_real
      rw [h0] at hle; simp at hle; linarith
    have hR_le_2 : (⌈R_real⌉₊ : ℝ) ≤ 2 * R_real := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R_real)).le; linarith
    have h1 : R_real ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have h2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ)]
    exact ⟨hR_pos, by linarith⟩
  have hbd_all : ∀ᶠ N : ℕ in atTop, ∀ v : Fin (d + 1) → ℕ,
      |maynardLambda ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F v| ≤
        M_F * (24 * (1 + Real.log (N : ℝ))) ^ (d + 2) := by
    filter_upwards [hR_props] with N ⟨hR_pos, hR_le_N⟩ v
    rw [maynardLambda_eq_selbergTupleLambda]
    have hy_fold : (fun r : Fin (d + 1) → ℕ ↦
        if r ∈ Nat.selbergSupportFinset (d + 1) (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ)))
        else 0) = sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F := by
      ext r; rw [sonoY_def]
    rw [hy_fold]
    exact (abs_selbergTupleLambda_le hR_pos hM_F
      (abs_sonoY_le _ _ hM_F hF_bd) v).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) (d + 2)) hM_F)
  have hmain := tendsto_p1_slice_err_zero hh hθ₁ hbvP hδ₀ hδ₁ hη₀ hν₀ m hM_F w w
    (hbd_all.mono fun N hN p₁ _ v' ↦ hN _)
    (hbd_all.mono fun N hN p₁ _ v' ↦ hN _)
    (hR_props.mono fun N ⟨hR_pos, _⟩ p₁ hp₁ v' hv' ↦
      maynardLambda_insertNth_prime_eq_zero_of_not_mem m
        (Finset.mem_filter.mp hp₁).2.one_le hR_pos hv')
  have hW_small_η : ∀ᶠ N : ℕ in atTop, (wTrickModulus N : ℝ) / (N : ℝ) ^ η < 1 / 2 :=
    (tendsto_wTrickModulus_div_rpow_zero hη₀).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine hmain.congr' ?_
  filter_upwards [hW_small_η, eventually_ge_atTop 2] with N hW_η hN2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hW_lt_η : (wTrickModulus N : ℝ) < (1 / 2) * (N : ℝ) ^ η :=
    (div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos η)).mp hW_η
  rw [sonoS2BSum_def, sonoS2BMain_def]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun p₁ hp₁_mem ↦ ?_
  rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁_ioo, hp₁_pr⟩
  have hW_lt_p₁ : wTrickModulus N < p₁ := by
    have h1 : wTrickModulus N ≤ ⌊(N : ℝ) ^ η⌋₊ := Nat.le_floor (by linarith)
    exact lt_of_le_of_lt h1 (Finset.mem_Ioo.mp hp₁_ioo).1
  have hp₁W : p₁.Coprime (wTrickModulus N) :=
    hp₁_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (wTrickModulus_pos N) hW_lt_p₁)
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁' hv₁' ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₂' hv₂' ↦ ?_
  split_ifs
  · dsimp [w]
    have hy_fold : (fun r : Fin (d + 1) → ℕ ↦
        if r ∈ Nat.selbergSupportFinset (d + 1) (wTrickModulus N) ⌈(N : ℝ) ^ (θ / 2 - δ)⌉₊ then
          F (fun i ↦ Real.log (r i : ℝ) / Real.log ((N : ℝ) ^ (θ / 2 - δ)))
        else 0) = sonoY ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F := by
      ext r; rw [sonoY_def]
    rw [maynardLambda_eq_selbergTupleLambda, maynardLambda_eq_selbergTupleLambda, hy_fold,
      selbergTupleLambda_insertNth_prime hp₁_pr hp₁W (sonoY_supp _ _ F) m hv₁',
      selbergTupleLambda_insertNth_prime hp₁_pr hp₁W (sonoY_supp _ _ F) m hv₂']
    ring
  · ring

end PaperLib.SemiprimeSieve
