module

public import PaperLib.NumberTheory.RomanoffSumset.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals
import PaperLib.NumberTheory.Analytic.RomanoffSumset.DivSeqAveraging
import PaperLib.NumberTheory.Analytic.RomanoffSumset.PrimeSquareBound
import PaperLib.NumberTheory.Analytic.RomanoffSumset.RiegerBound

/-!
# Dai–Pan Romanoff Prime-Square Divisibility Theorem and Sharpness Witnesses

Unconditional proof under standard Lean axioms of L.-X. Dai and H. Pan (2027, Theorem 1.1) on the
positive lower asymptotic density of $\{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$
for strictly increasing positive divisibility sequences $a_k \mid a_{k+1}$, together with its
consequences (uniform-bound form, continuous-$x$ `liminf` form, powers of $2$ with $k, l \ge 1$,
and Liu–Liu–Zhan's theorem for $p^2 + q^2 + 2^k + 2^l$ with $k, l \ge 0$) and elementary base-case
and hypothesis-sharpness theorems.

## Main declarations

- `Nat.daiPan_pos_lowerAsymptoticDensity_primeSquareSumset`: Dai–Pan (2027, Theorem 1.1), proved
  via Cauchy–Schwarz, Rieger's fourth-moment bound, divisibility-sequence averaging, and the
  four-dimensional Selberg sieve with Kloosterman circle-method bounds.
- Consequences:
  `Nat.daiPan_pos_lowerAsymptoticDensity_of_bounds`,
  `Nat.daiPan_pos_liminf_prefixCardIcc_div`,
  `Nat.daiPan_pos_lowerAsymptoticDensity_two_pow`,
  `Nat.liuLiuZhan_pos_lowerAsymptoticDensity`.
- Base-case and hypothesis-sharpness theorems:
  `Nat.primeSquareSumset_two_pow_sub_one_eq`, `Nat.divSeq_two_pow_hypotheses`,
  `Nat.divSeq_two_pow_sub_one_hypotheses`, `Nat.hasAsymptoticDensity_primeSquareSumset_id_one`,
  `Nat.hasAsymptoticDensity_primeSquareSumset_const_one_zero`,
  `Nat.hasAsymptoticDensity_primeSquareSumset_two_pow_sq_zero`,
  `Nat.witness_divSeq_growth_and_unbounded_divisorRecipSum`.

## References

* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped symmDiff Topology

namespace Nat

/-! ### 1. Dai–Pan Romanoff Divisibility Theorem (Dai and Pan, 2027) -/

/-- **Dai–Pan Romanoff Divisibility Theorem** (L.-X. Dai and H. Pan, *On Erdős' generalization
of the Romanoff theorem*, J. Number Theory **291** (2027), 65–73, Theorem 1.1):
if $\{a_k\}_{k \ge 1}$ is a strictly increasing sequence of positive integers satisfying
$a_k \mid a_{k+1}$ for all $k \ge 1$, $\limsup_{k \to \infty} (\log a_k) / k < \infty$, and
$\sup_{k \ge 1} \sum_{d \mid a_k} 1 / d < \infty$, then
$\mathcal{S}(a) = \{p^2 + q^2 + a_k + a_l : p, q \text{ prime},\; k, l \ge 1\}$ has positive
lower asymptotic density. -/
theorem daiPan_pos_lowerAsymptoticDensity_primeSquareSumset (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hgrowth : Filter.limsup
      (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤)
    (hdiv : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset a) := by
  classical
  obtain ⟨C₁₀, hC₁₀⟩ := (limsup_log_div_lt_top_iff a).mp hgrowth
  obtain ⟨C₂₀, hC₂₀⟩ := (sSup_divisorRecipSum_lt_top_iff a).mp hdiv
  set C₁ : ℝ := max C₁₀ 1
  set C₂ : ℝ := max C₂₀ 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₂_nn : 0 ≤ C₂ := le_trans (by norm_num) (le_max_right _ _)
  have hgrowth' : ∀ k : ℕ, 1 ≤ k → Real.log (a k : ℝ) / (k : ℝ) ≤ C₁ := fun k hk ↦
    (hC₁₀ k hk).trans (le_max_left _ _)
  have hdiv' : ∀ k : ℕ, 1 ≤ k → divisorRecipSum (a k) ≤ C₂ := fun k hk ↦
    (hC₂₀ k hk).trans (le_max_left _ _)
  obtain ⟨C_R, hCR_pos, hCR⟩ :=
    PaperLib.NumberTheory.RomanoffSumset.exists_card_prime_sq_sum_eq_le
  obtain ⟨C₄, hC₄_pos, hC₄⟩ :=
    PaperLib.NumberTheory.RomanoffSumset.exists_card_prime_sq_sum_sub_eq_le
  obtain ⟨B, hB_pos, hB⟩ :=
    PaperLib.NumberTheory.RomanoffSumset.exists_sum_quadruples_prod_one_add_div_prime_le
      (show (0 : ℝ) ≤ 26 by norm_num) hC₁_pos hC₂_nn
  set c₁ : ℝ := (Real.log 2) ^ 2 / (4 * C₁ ^ 2)
  set M₂ : ℝ := 16 * C_R / C₁ ^ 2 + 16 * C₄ * B / C₁ ^ 4
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₁_pos : 0 < c₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  set δ : ℝ := c₁ ^ 2 / (16 * M₂)
  have hδ_pos : 0 < δ := by positivity
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div_nat]
  have hY₀ : ∃ Y₀ : ℕ, 300 ≤ Y₀ ∧ Real.exp (2 * C₁) ≤ (Y₀ : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max (300 : ℝ) (Real.exp (2 * C₁)))
    exact ⟨m, by exact_mod_cast (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  obtain ⟨Y₀, hY₀_300, hY₀_exp⟩ := hY₀
  set N₀ : ℕ := 16 * Y₀ ^ 2 + 16
  have hfreq : ∀ N : ℕ, N₀ ≤ N →
      δ ≤ (Dynamics.prefixCardIcc (primeSquareSumset a) N : ℝ) / (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set Y : ℕ := Nat.floor (Real.sqrt ((N : ℝ) / 4))
    have hY_ge_Y₀ : Y₀ ≤ Y := by
      refine Nat.le_floor ?_
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : 4 * (Y₀ : ℝ) ^ 2 ≤ (N : ℝ) := by
        exact_mod_cast (show 4 * Y₀ ^ 2 ≤ N by dsimp [N₀] at hN; nlinarith)
      linarith
    have hY_300 : 300 ≤ Y := le_trans hY₀_300 hY_ge_Y₀
    have hY_4 : 4 ≤ Y := by omega
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    have h4Y2_le_N : 4 * Y ^ 2 ≤ N := by
      have h1 : (Y : ℝ) ^ 2 ≤ (N : ℝ) / 4 := by
        calc (Y : ℝ) ^ 2 ≤ (Real.sqrt ((N : ℝ) / 4)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
          _ = (N : ℝ) / 4 := Real.sq_sqrt (by positivity)
      have h2 : ((4 * Y ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hN_le_16Y2 : (N : ℝ) ≤ 16 * (Y : ℝ) ^ 2 := by
      have hsqrt_le : Real.sqrt ((N : ℝ) / 4) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
      have hY1 : (Y : ℝ) + 1 ≤ 2 * (Y : ℝ) := by
        have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
        linarith
      have hsq : (N : ℝ) / 4 ≤ (2 * (Y : ℝ)) ^ 2 := by
        calc (N : ℝ) / 4 = (Real.sqrt ((N : ℝ) / 4)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (2 * (Y : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.le.trans hY1) 2
      linarith
    set z : ℕ := Nat.floor ((Y : ℝ) ^ ((1 : ℝ) / 2000))
    set P' : Finset ℕ := (Finset.Ioc z Y).filter Nat.Prime
    set P : Finset ℕ := (Finset.Icc 1 Y).filter Nat.Prime
    set K : ℕ := Nat.floor (2 * Real.log (Y : ℝ) / C₁)
    set I : Finset ℕ := Finset.Icc 1 K
    have hlogY_ge : 2 * C₁ ≤ Real.log (Y : ℝ) := by
      have h1 : Real.exp (2 * C₁) ≤ (Y : ℝ) :=
        hY₀_exp.trans (by exact_mod_cast hY_ge_Y₀)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hK_ge_2 : 2 ≤ K := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hC₁_pos]
      push_cast; linarith
    have hK_ge : Real.log (Y : ℝ) / C₁ ≤ (K : ℝ) := by
      have hlt : 2 * Real.log (Y : ℝ) / C₁ - 1 < (K : ℝ) := by
        linarith [Nat.lt_floor_add_one (2 * Real.log (Y : ℝ) / C₁)]
      have h1 : (1 : ℝ) ≤ Real.log (Y : ℝ) / C₁ := by
        rw [le_div_iff₀ hC₁_pos]; linarith
      have h2 : 2 * Real.log (Y : ℝ) / C₁ = Real.log (Y : ℝ) / C₁ + Real.log (Y : ℝ) / C₁ := by
        ring
      linarith
    have hK_le : (K : ℝ) ≤ 2 * Real.log (Y : ℝ) / C₁ :=
      Nat.floor_le (by positivity)
    have hak_le : ∀ k ∈ I, a k ≤ Y ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog_ak : Real.log (a k : ℝ) ≤ Real.log ((Y : ℝ) ^ 2) := by
        have h1 : Real.log (a k : ℝ) ≤ C₁ * (k : ℝ) :=
          (div_le_iff₀ hk_pos).mp (hgrowth' k hk1)
        have h2 : C₁ * (k : ℝ) ≤ C₁ * (K : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hkK) hC₁_pos.le
        have h3 : C₁ * (K : ℝ) ≤ 2 * Real.log (Y : ℝ) :=
          (le_div_iff₀' hC₁_pos).mp hK_le
        rw [Real.log_pow]
        push_cast
        linarith
      have ha_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast hpos k hk1
      have hreal : (a k : ℝ) ≤ (Y : ℝ) ^ 2 :=
        (Real.log_le_log_iff ha_pos (by positivity)).mp hlog_ak
      exact_mod_cast hreal
    have hP'_sub_P : P' ⊆ P := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_Ioc.mp hI).2⟩, hpr⟩
    have hP'_card_ge : (Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ)) ≤ (P'.card : ℝ) := by
      have hP_card : P.card = Nat.primeCounting Y := by
        dsimp [P]
        rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
      have hpi_ge : (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) ≤ (P.card : ℝ) := by
        rw [hP_card]; exact Chebyshev.pi_ge_of_four_le hY_4
      have hP_sub : P \ P' ⊆ Finset.Icc 1 z := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpnot⟩
        rcases Finset.mem_filter.mp hpP with ⟨hpI, hpr⟩
        have hpY : p ≤ Y := (Finset.mem_Icc.mp hpI).2
        have hpz : p ≤ z := by
          by_contra hgt
          push Not at hgt
          exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hpY⟩, hpr⟩)
        exact Finset.mem_Icc.mpr ⟨hpr.one_le, hpz⟩
      have hdiff_card : P.card ≤ P'.card + z := by
        have h1 := Finset.card_sdiff_add_card_eq_card hP'_sub_P
        have h2 : (P \ P').card ≤ z := by
          simpa using Finset.card_le_card hP_sub
        omega
      have hz_le : (z : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2000) :=
        Nat.floor_le (by positivity)
      have hz_small : (z : ℝ) ≤ (Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ)) := by
        have hlog_le : Real.log (Y : ℝ) ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
          have h1 : Real.log ((Y : ℝ) ^ ((1 : ℝ) / 4)) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          rw [Real.log_rpow hY_pos] at h1
          linarith
        have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
        have hprod : (Y : ℝ) ^ ((1 : ℝ) / 2000) * Real.log (Y : ℝ) ≤
            4 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
          calc (Y : ℝ) ^ ((1 : ℝ) / 2000) * Real.log (Y : ℝ)
              ≤ (Y : ℝ) ^ ((1 : ℝ) / 2000) * (4 * (Y : ℝ) ^ ((1 : ℝ) / 4)) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = 4 * (Y : ℝ) ^ ((1 : ℝ) / 2000 + (1 : ℝ) / 4) := by
                rw [Real.rpow_add hY_pos]; ring
            _ ≤ 4 * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
        have h4_le : 4 * (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Real.log 2 / 2) * (Y : ℝ) := by
          have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hsqY : (16 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            refine Real.le_sqrt_of_sq_le ?_
            have hY300 : (300 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_300
            linarith
          have hY_eq : (Y : ℝ) = (Y : ℝ) ^ ((1 : ℝ) / 2) * (Y : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hY_pos]; norm_num
          nlinarith [show (0 : ℝ) ≤ (Y : ℝ) ^ ((1 : ℝ) / 2) by positivity]
        have hdiv : (Y : ℝ) ^ ((1 : ℝ) / 2000) ≤
            (Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hlogY_pos]
          exact hprod.trans h4_le
        exact hz_le.trans hdiv
      have hcast : (P.card : ℝ) ≤ (P'.card : ℝ) + (z : ℝ) := by exact_mod_cast hdiff_card
      have hpi' : (Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ)) +
          (Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ)) =
          (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by ring
      linarith
    set T := (P' ×ˢ P') ×ˢ (I ×ˢ I)
    let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun t ↦ t.1.1 ^ 2 + t.1.2 ^ 2 + a t.2.1 + a t.2.2
    set S_N := (Finset.Icc 1 N).filter (· ∈ primeSquareSumset a)
    have hf_mem : ∀ t ∈ T, f t ∈ S_N := by
      intro t ht
      rcases Finset.mem_product.mp ht with ⟨hpq, hkl⟩
      rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
      rcases Finset.mem_product.mp hkl with ⟨hk, hl⟩
      have hprp : t.1.1.Prime := (Finset.mem_filter.mp hp).2
      have hprq : t.1.2.Prime := (Finset.mem_filter.mp hq).2
      have hpY : t.1.1 ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hqY : t.1.2 ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hk1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp hk).1
      have hl1 : 1 ≤ t.2.2 := (Finset.mem_Icc.mp hl).1
      have hakY : a t.2.1 ≤ Y ^ 2 := hak_le t.2.1 hk
      have halY : a t.2.2 ≤ Y ^ 2 := hak_le t.2.2 hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have := hprp.two_le; dsimp [f]; nlinarith
      · dsimp [f]
        have hp2 : t.1.1 ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hpY 2
        have hq2 : t.1.2 ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hqY 2
        omega
      · exact mem_primeSquareSumset.mpr
          ⟨t.1.1, t.1.2, t.2.1, t.2.2, hprp, hprq, hk1, hl1, rfl⟩
    let r : ℕ → ℕ := fun n ↦ (T.filter fun t ↦ f t = n).card
    have hsum1 : (∑ n ∈ S_N, (r n : ℝ)) = (T.card : ℝ) := by
      have hnat : (∑ n ∈ S_N, r n) = T.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext t
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ⟨_, _, ht, _⟩ ↦ ht, fun ht ↦ ⟨f t, hf_mem t ht, ht, rfl⟩⟩
        · intro n₁ _ n₂ _ hne
          refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
          exact (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
      exact_mod_cast hnat
    have hT_card_ge : c₁ * (Y : ℝ) ^ 2 ≤ (T.card : ℝ) := by
      have hTc : (T.card : ℝ) = (P'.card : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
        have hnat : T.card = P'.card ^ 2 * K ^ 2 := by
          dsimp [T, I]
          rw [Finset.card_product, Finset.card_product, Finset.card_product, Nat.card_Icc]
          simp [pow_two]
        exact_mod_cast hnat
      rw [hTc]
      have hP2 : ((Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ))) ^ 2 ≤ (P'.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hP'_card_ge 2
      have hK2 : (Real.log (Y : ℝ) / C₁) ^ 2 ≤ (K : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hK_ge 2
      calc c₁ * (Y : ℝ) ^ 2
          = ((Real.log 2 / 2) * ((Y : ℝ) / Real.log (Y : ℝ))) ^ 2 *
              (Real.log (Y : ℝ) / C₁) ^ 2 := by
            dsimp [c₁]; field_simp [hlogY_pos.ne', hC₁_pos.ne']; ring
        _ ≤ (P'.card : ℝ) ^ 2 * (K : ℝ) ^ 2 :=
            mul_le_mul hP2 hK2 (by positivity) (by positivity)
    have hsum2_eq : (∑ n ∈ S_N, (r n : ℝ) ^ 2) =
        ∑ q ∈ (I ×ˢ I) ×ˢ (I ×ˢ I),
          ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
            fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
              (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
              ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card : ℝ) := by
      have hnat : (∑ n ∈ S_N, r n ^ 2) =
          ∑ q ∈ (I ×ˢ I) ×ˢ (I ×ˢ I),
            (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
              fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
                ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card := by
        have h1 : (∑ n ∈ S_N, r n ^ 2) = ((T ×ˢ T).filter fun p ↦ f p.1 = f p.2).card := by
          have hsq : ∀ n ∈ S_N, r n ^ 2 =
              ((T.filter fun t ↦ f t = n) ×ˢ (T.filter fun t ↦ f t = n)).card := fun n _ ↦ by
            rw [Finset.card_product, pow_two]
          rw [Finset.sum_congr rfl hsq, ← Finset.card_biUnion]
          · congr 1
            ext ⟨t₁, t₂⟩
            simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
            constructor
            · rintro ⟨n, _, ⟨ht₁, h1⟩, ⟨ht₂, h2⟩⟩
              exact ⟨⟨ht₁, ht₂⟩, h1.trans h2.symm⟩
            · rintro ⟨⟨ht₁, ht₂⟩, heq⟩
              exact ⟨f t₁, hf_mem t₁ ht₁, ⟨ht₁, rfl⟩, ⟨ht₂, heq.symm⟩⟩
          · intro n₁ _ n₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
        rw [h1]
        let e : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) ≃
            ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) :=
          { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
            invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
        have h2 : ((T ×ˢ T).filter fun p ↦ f p.1 = f p.2).card =
            ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')) ×ˢ ((I ×ˢ I) ×ˢ (I ×ˢ I))).filter
              fun p ↦ (p.1.1.1 : ℤ) ^ 2 + (p.1.1.2 : ℤ) ^ 2 -
                (p.1.2.1 : ℤ) ^ 2 - (p.1.2.2 : ℤ) ^ 2 =
                ((a p.2.2.1 + a p.2.2.2 : ℕ) : ℤ) - ((a p.2.1.1 + a p.2.1.2 : ℕ) : ℤ)).card := by
          refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpT, heq⟩
            rcases Finset.mem_product.mp hpT with ⟨hp1, hp2⟩
            rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
            rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨h11, h21⟩, Finset.mem_product.mpr ⟨h12, h22⟩⟩, ?_⟩
            dsimp [e, f] at heq ⊢
            have heq' : (p.1.1.1 : ℤ) ^ 2 + (p.1.1.2 : ℤ) ^ 2 + (a p.1.2.1 : ℤ) + (a p.1.2.2 : ℤ) =
                (p.2.1.1 : ℤ) ^ 2 + (p.2.1.2 : ℤ) ^ 2 + (a p.2.2.1 : ℤ) + (a p.2.2.2 : ℤ) := by
              exact_mod_cast heq
            linarith
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpP, heq⟩
            rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
            rcases Finset.mem_product.mp hp1 with ⟨h11, h12⟩
            rcases Finset.mem_product.mp hp2 with ⟨h21, h22⟩
            refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨h11, h21⟩, Finset.mem_product.mpr ⟨h12, h22⟩⟩, ?_⟩,
              e.apply_symm_apply p⟩
            dsimp [e, f] at heq ⊢
            have heq' : (p.1.1.1 : ℤ) ^ 2 + (p.1.1.2 : ℤ) ^ 2 + (a p.2.1.1 : ℤ) + (a p.2.1.2 : ℤ) =
                (p.1.2.1 : ℤ) ^ 2 + (p.1.2.2 : ℤ) ^ 2 + (a p.2.2.1 : ℤ) + (a p.2.2.2 : ℤ) := by
              linarith
            exact_mod_cast heq'
        rw [h2, Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.card_filter]
      exact_mod_cast hnat
    have hsum2_le : (∑ n ∈ S_N, (r n : ℝ) ^ 2) ≤ M₂ * (Y : ℝ) ^ 2 := by
      rw [hsum2_eq]
      let Q4 := (I ×ˢ I) ×ˢ (I ×ˢ I)
      let diag := Q4.filter fun q ↦ a q.1.1 + a q.1.2 = a q.2.1 + a q.2.2
      let off := Q4.filter fun q ↦ a q.1.1 + a q.1.2 ≠ a q.2.1 + a q.2.2
      have hsplit : ∀ g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ,
          (∑ q ∈ Q4, g q) = (∑ q ∈ diag, g q) + (∑ q ∈ off, g q) := fun g ↦
        (Finset.sum_filter_add_sum_filter_not Q4
          (fun q ↦ a q.1.1 + a q.1.2 = a q.2.1 + a q.2.2) g).symm
      rw [hsplit]
      have hdiag_le : (∑ q ∈ diag,
          ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
            fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
              (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
              ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card : ℝ)) ≤
          (16 * C_R / C₁ ^ 2) * (Y : ℝ) ^ 2 := by
        have hterm : ∀ q ∈ diag,
            ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
              fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
                ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card : ℝ) ≤
            C_R * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2 := by
          intro q hq
          have heq : a q.1.1 + a q.1.2 = a q.2.1 + a q.2.2 := (Finset.mem_filter.mp hq).2
          have hsub : (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
              fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
                ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)) ⊆
              (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
                fun t ↦ t.1.1 ^ 2 + t.1.2 ^ 2 = t.2.1 ^ 2 + t.2.2 ^ 2) := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htP', hteq⟩
            rcases Finset.mem_product.mp htP' with ⟨h1, h2⟩
            rcases Finset.mem_product.mp h1 with ⟨h11, h12⟩
            rcases Finset.mem_product.mp h2 with ⟨h21, h22⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hP'_sub_P h11, hP'_sub_P h12⟩,
               Finset.mem_product.mpr ⟨hP'_sub_P h21, hP'_sub_P h22⟩⟩, ?_⟩
            have hteq' : (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 = (t.2.1 : ℤ) ^ 2 + (t.2.2 : ℤ) ^ 2 := by
              rw [heq, sub_self] at hteq; linarith
            exact_mod_cast hteq'
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hCR Y hY_4)
        calc _ ≤ ∑ _q ∈ diag, (C_R * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) :=
              Finset.sum_le_sum hterm
          _ = (diag.card : ℝ) * (C_R * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * (K : ℝ) ^ 2) * (C_R * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact PaperLib.NumberTheory.RomanoffSumset.card_quadruples_add_eq_le
                a hpos hmono hdvd K
          _ ≤ (4 * (2 * Real.log (Y : ℝ) / C₁) ^ 2) *
                (C_R * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2)
                (by norm_num)
          _ = (16 * C_R / C₁ ^ 2) * (Y : ℝ) ^ 2 := by
              field_simp [hlogY_pos.ne', hC₁_pos.ne']; ring
      have hoff_le : (∑ q ∈ off,
          ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
            fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
              (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
              ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card : ℝ)) ≤
          (16 * C₄ * B / C₁ ^ 4) * (Y : ℝ) ^ 2 := by
        have hterm : ∀ q ∈ off,
            ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
              fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
                ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)).card : ℝ) ≤
            (C₄ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) *
              ∏ p ∈ (((a q.2.1 + a q.2.2 : ℤ) - (a q.1.1 + a q.1.2 : ℤ)).natAbs).primeFactors,
                (1 + 26 / (p : ℝ)) := by
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqQ, hne⟩
          rcases Finset.mem_product.mp hqQ with ⟨hq1, hq2⟩
          rcases Finset.mem_product.mp hq1 with ⟨hk₁, hl₁⟩
          rcases Finset.mem_product.mp hq2 with ⟨hk₂, hl₂⟩
          set m : ℤ := ((a q.2.1 + a q.2.2 : ℕ) : ℤ) - ((a q.1.1 + a q.1.2 : ℕ) : ℤ)
          have hm_ge : 1 ≤ |m| := by
            have hm0 : m ≠ 0 := by dsimp [m]; omega
            exact Int.one_le_abs hm0
          have hm_le : |m| ≤ 2 * (Y : ℤ) ^ 2 := by
            have h1 : (a q.1.1 : ℤ) ≤ (Y : ℤ) ^ 2 := by exact_mod_cast hak_le q.1.1 hk₁
            have h2 : (a q.1.2 : ℤ) ≤ (Y : ℤ) ^ 2 := by exact_mod_cast hak_le q.1.2 hl₁
            have h3 : (a q.2.1 : ℤ) ≤ (Y : ℤ) ^ 2 := by exact_mod_cast hak_le q.2.1 hk₂
            have h4 : (a q.2.2 : ℤ) ≤ (Y : ℤ) ^ 2 := by exact_mod_cast hak_le q.2.2 hl₂
            have h01 : (0 : ℤ) ≤ (a q.1.1 : ℤ) := Int.natCast_nonneg _
            have h02 : (0 : ℤ) ≤ (a q.1.2 : ℤ) := Int.natCast_nonneg _
            have h03 : (0 : ℤ) ≤ (a q.2.1 : ℤ) := Int.natCast_nonneg _
            have h04 : (0 : ℤ) ≤ (a q.2.2 : ℤ) := Int.natCast_nonneg _
            dsimp [m]
            rw [abs_le]
            constructor <;> linarith
          have hbound := hC₄ Y hY_4 m hm_ge hm_le
          have hm_eq : m = (a q.2.1 : ℤ) + (a q.2.2 : ℤ) - ((a q.1.1 : ℤ) + (a q.1.2 : ℤ)) := by
            dsimp [m]
          rw [hm_eq] at hbound
          have hcard_eq :
              (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
                fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                  (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card =
              (((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
                fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
                  (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 =
                  ((a q.2.1 : ℤ) + (a q.2.2 : ℤ) - ((a q.1.1 : ℤ) + (a q.1.2 : ℤ)))).card := by
            rw [hm_eq]
          change ((((P' ×ˢ P') ×ˢ (P' ×ˢ P')).filter
            fun t ↦ (t.1.1 : ℤ) ^ 2 + (t.1.2 : ℤ) ^ 2 -
              (t.2.1 : ℤ) ^ 2 - (t.2.2 : ℤ) ^ 2 = m).card : ℝ) ≤ _
          rw [hcard_eq]
          exact hbound
        calc _ ≤ ∑ q ∈ off,
              ((C₄ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) *
                ∏ p ∈ (((a q.2.1 + a q.2.2 : ℤ) - (a q.1.1 + a q.1.2 : ℤ)).natAbs).primeFactors,
                  (1 + 26 / (p : ℝ))) := Finset.sum_le_sum hterm
          _ = (C₄ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) *
              ∑ q ∈ off,
                ∏ p ∈ (((a q.2.1 + a q.2.2 : ℤ) - (a q.1.1 + a q.1.2 : ℤ)).natAbs).primeFactors,
                  (1 + 26 / (p : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (C₄ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) * (B * (K : ℝ) ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact hB a hpos hmono hdvd hgrowth' hdiv' K hK_ge_2
          _ ≤ (C₄ * (Y : ℝ) ^ 2 / (Real.log (Y : ℝ)) ^ 4) *
                (B * (2 * Real.log (Y : ℝ) / C₁) ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 4)
                hB_pos.le
          _ = (16 * C₄ * B / C₁ ^ 4) * (Y : ℝ) ^ 2 := by
              field_simp [hlogY_pos.ne', hC₁_pos.ne']; ring
      have hM₂_eq : (16 * C_R / C₁ ^ 2) * (Y : ℝ) ^ 2 + (16 * C₄ * B / C₁ ^ 4) * (Y : ℝ) ^ 2 =
          M₂ * (Y : ℝ) ^ 2 := by dsimp [M₂]; ring
      linarith
    have hcs : (T.card : ℝ) ^ 2 ≤ (S_N.card : ℝ) * (∑ n ∈ S_N, (r n : ℝ) ^ 2) := by
      rw [← hsum1]
      exact sq_sum_le_card_mul_sum_sq (s := S_N) (f := fun n ↦ (r n : ℝ))
    have hS_ge : (c₁ ^ 2 / M₂) * (Y : ℝ) ^ 2 ≤ (S_N.card : ℝ) := by
      have h1 : (c₁ * (Y : ℝ) ^ 2) ^ 2 ≤ (S_N.card : ℝ) * (M₂ * (Y : ℝ) ^ 2) :=
        (pow_le_pow_left₀ (by positivity) hT_card_ge 2).trans
          (hcs.trans (mul_le_mul_of_nonneg_left hsum2_le (Nat.cast_nonneg _)))
      have hY2_pos : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
      have h2 : c₁ ^ 2 * (Y : ℝ) ^ 2 ≤ (S_N.card : ℝ) * M₂ := by
        nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hM₂_pos]
      exact h2
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    rw [le_div_iff₀ hN_pos]
    calc δ * (N : ℝ) ≤ δ * (16 * (Y : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hN_le_16Y2 hδ_pos.le
      _ = (c₁ ^ 2 / M₂) * (Y : ℝ) ^ 2 := by dsimp [δ]; field_simp [hM₂_pos.ne']
      _ ≤ (S_N.card : ℝ) := hS_ge
  have hlim_ge : δ ≤ Filter.liminf
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) N : ℝ) / (N : ℝ))
      Filter.atTop := by
    refine Filter.le_liminf_of_le (by
      refine Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := (1 : ℝ)) fun N ↦ ?_
      by_cases hN0 : N = 0
      · subst hN0; simp
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN0)]
        rw [Dynamics.prefixCardIcc_eq_card_filter]
        have hle := Finset.card_filter_le (Finset.Icc 1 N) (· ∈ primeSquareSumset a)
        simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ)).mpr hle) ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    exact hfreq N hN
  exact lt_of_lt_of_le hδ_pos hlim_ge

/-! ### 2. Base-Case and Hypothesis-Sharpness Witnesses -/

section BaseAndSharpnessWitnesses

/-- Set equality identifying `Nat.primeSquareSumset (fun k ↦ 2 ^ (k - 1))` with the $0$-indexed
Liu–Liu–Zhan sumset $\{p^2 + q^2 + 2^k + 2^l : p, q \text{ prime},\; k, l \ge 0\}$. -/
theorem primeSquareSumset_two_pow_sub_one_eq :
    primeSquareSumset (fun k : ℕ ↦ 2 ^ (k - 1)) =
      {n : ℕ | ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2 + 2 ^ k + 2 ^ l} := by
  ext n
  constructor
  · rintro ⟨p, q, k, l, hp, hq, _, _, rfl⟩
    exact ⟨p, q, k - 1, l - 1, hp, hq, rfl⟩
  · rintro ⟨p, q, k, l, hp, hq, rfl⟩
    refine ⟨p, q, k + 1, l + 1, hp, hq, by omega, by omega, ?_⟩
    simp

/-- Verification of all five Dai–Pan hypotheses for $a_k = 2^k$. -/
theorem divSeq_two_pow_hypotheses :
    (∀ k : ℕ, 1 ≤ k → 0 < (2 ^ k : ℕ)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ k : ℕ) < 2 ^ (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ k : ℕ) ∣ 2 ^ (k + 1)) ∧
    Filter.limsup
      (fun k : ℕ ↦ ((Real.log ((2 ^ k : ℕ) : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
    sSup ((fun k : ℕ ↦ ((divisorRecipSum (2 ^ k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ := by
  refine ⟨fun k _ ↦ by positivity,
    fun k _ ↦ Nat.pow_lt_pow_right (by omega) (by omega),
    fun k _ ↦ Nat.pow_dvd_pow 2 (Nat.le_succ k), ?_, ?_⟩
  · rw [limsup_log_div_lt_top_iff (fun k : ℕ ↦ 2 ^ k)]
    refine ⟨Real.log 2, fun k hk ↦ ?_⟩
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hk0]
  · rw [sSup_divisorRecipSum_lt_top_iff]
    refine ⟨2, fun k _ ↦ ?_⟩
    have hle := divisorRecipSum_prime_pow_le Nat.prime_two k
    norm_num at hle
    exact hle

/-- Verification of all five Dai–Pan hypotheses for $a_k = 2^{k - 1}$. -/
theorem divSeq_two_pow_sub_one_hypotheses :
    (∀ k : ℕ, 1 ≤ k → 0 < (2 ^ (k - 1) : ℕ)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ (k - 1) : ℕ) < 2 ^ k) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ (k - 1) : ℕ) ∣ 2 ^ k) ∧
    Filter.limsup
      (fun k : ℕ ↦ ((Real.log ((2 ^ (k - 1) : ℕ) : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
    sSup ((fun k : ℕ ↦ ((divisorRecipSum (2 ^ (k - 1)) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ := by
  refine ⟨fun k _ ↦ by positivity,
    fun k hk ↦ Nat.pow_lt_pow_right (by omega) (by omega),
    fun k hk ↦ Nat.pow_dvd_pow 2 (by omega), ?_, ?_⟩
  · rw [limsup_log_div_lt_top_iff (fun k : ℕ ↦ 2 ^ (k - 1))]
    refine ⟨Real.log 2, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (2 ^ k : ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : k - 1 ≤ k)
    calc Real.log ((2 ^ (k - 1) : ℕ) : ℝ) / (k : ℝ)
        ≤ Real.log ((2 ^ k : ℕ) : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hpow) hk_pos.le
      _ = Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hk_pos.ne']
  · rw [sSup_divisorRecipSum_lt_top_iff]
    refine ⟨2, fun k _ ↦ ?_⟩
    have hle := divisorRecipSum_prime_pow_le Nat.prime_two (k - 1)
    norm_num at hle
    exact hle

/-- Sharpness when divisibility is dropped: the identity sequence $a_k = k$ is strictly
increasing, positive, and has $(\log k) / k \to 0$, and its sumset `Nat.primeSquareSumset id`
contains every $n \ge 10$ (equalling `Set.Ici 10`), hence has asymptotic density $1 > 0$. -/
theorem hasAsymptoticDensity_primeSquareSumset_id_one :
    primeSquareSumset id = Set.Ici 10 ∧
      ProbabilityTheory.HasAsymptoticDensity (primeSquareSumset id) 1 := by
  have heq : primeSquareSumset id = Set.Ici 10 := by
    ext n
    constructor
    · intro hn
      exact ten_le_of_mem_primeSquareSumset (fun _ hk ↦ hk) hn
    · intro hn
      have hn10 : 10 ≤ n := hn
      refine mem_primeSquareSumset.mpr ⟨2, 2, 1, n - 9, Nat.prime_two, Nat.prime_two,
        le_rfl, by omega, ?_⟩
      dsimp [id]
      omega
  refine ⟨heq, ?_⟩
  have hfin : (Set.univ ∆ Set.Ici 10).Finite := by
    have hdiff : Set.univ ∆ Set.Ici 10 = Set.Iio 10 := by
      ext n
      simp [Set.symmDiff_def]
    rw [hdiff]
    exact Set.finite_Iio 10
  simpa [heq] using ProbabilityTheory.hasAsymptoticDensity_univ.congr_symmDiff hfin

/-- Sharpness of strict monotonicity: the constant sequence $a_k = 1$ satisfies positivity,
$a_k \mid a_{k+1}$, $\limsup (\log a_k) / k < \infty$, and $\sup \sigma_{-1}(a_k) < \infty$, yet
`Nat.primeSquareSumset (fun _ ↦ 1)` has asymptotic density $0$. -/
theorem hasAsymptoticDensity_primeSquareSumset_const_one_zero :
    (∀ k : ℕ, 1 ≤ k → 0 < (1 : ℕ)) ∧
    (∀ k : ℕ, 1 ≤ k → (1 : ℕ) ∣ 1) ∧
    Filter.limsup (fun k : ℕ ↦ ((Real.log (1 : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
    sSup ((fun _ : ℕ ↦ ((divisorRecipSum 1 : ℝ) : EReal)) '' Set.Ici 1) < ⊤ ∧
    ProbabilityTheory.HasAsymptoticDensity (primeSquareSumset fun _ ↦ 1) 0 := by
  refine ⟨fun _ _ ↦ Nat.zero_lt_one, fun _ _ ↦ dvd_rfl, ?_, ?_, ?_⟩
  · have hls := (limsup_log_div_lt_top_iff (fun _ : ℕ ↦ 1)).mpr ⟨0, fun _ _ ↦ by simp⟩
    simp only [Real.log_one, zero_div]
    simp only [Nat.cast_one, Real.log_one, zero_div] at hls
    exact hls
  · rw [sSup_divisorRecipSum_lt_top_iff]
    exact ⟨1, fun _ _ ↦ by simp⟩
  · classical
    rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (256 : ℝ) / (Real.log x) ^ 2)
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2) Filter.atTop Filter.atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp Real.tendsto_log_atTop
      exact tendsto_const_nhds.div_atTop hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      set P : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ primeSquareSumset fun _ ↦ 1) ⊆
          (P ×ˢ P).image (fun pq : ℕ × ℕ ↦ pq.1 ^ 2 + pq.2 ^ 2 + 1 + 1) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hmem⟩
        have hn_le_nat : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hnI).2
        rcases mem_primeSquareSumset.mp hmem with ⟨p, q, _, _, hp, hq, _, _, rfl⟩
        have hp2_nat : p ^ 2 ≤ ⌊x⌋₊ := le_trans (by omega) hn_le_nat
        have hq2_nat : q ^ 2 ≤ ⌊x⌋₊ := le_trans (by omega) hn_le_nat
        have hp2_le : (p : ℝ) ^ 2 ≤ x :=
          (by exact_mod_cast hp2_nat : (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
        have hq2_le : (q : ℝ) ^ 2 ≤ x :=
          (by exact_mod_cast hq2_nat : (q : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
        have hp_le : p ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (Real.le_sqrt_of_sq_le hp2_le)
        have hq_le : q ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (Real.le_sqrt_of_sq_le hq2_le)
        refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hq_le⟩, hq⟩⟩, rfl⟩
      have hP_card : P.card = Nat.primeCounting ⌊Real.sqrt x⌋₊ := by
        dsimp [P]
        rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
      have hcard_le :
          (Dynamics.prefixCardIcc (primeSquareSumset fun _ ↦ 1) ⌊x⌋₊ : ℝ) ≤
            256 * x / (Real.log x) ^ 2 := by
        rw [Dynamics.prefixCardIcc_eq_card_filter]
        have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ primeSquareSumset fun _ ↦ 1)).card ≤
            Nat.primeCounting ⌊Real.sqrt x⌋₊ ^ 2 := by
          calc _ ≤ ((P ×ˢ P).image (fun pq : ℕ × ℕ ↦ pq.1 ^ 2 + pq.2 ^ 2 + 1 + 1)).card :=
                  Finset.card_le_card hsub
            _ ≤ (P ×ˢ P).card := Finset.card_image_le
            _ = P.card * P.card := Finset.card_product P P
            _ = Nat.primeCounting ⌊Real.sqrt x⌋₊ ^ 2 := by rw [hP_card, pow_two]
        exact (Nat.cast_le.mpr hnat).trans_eq (by push_cast; rfl) |>.trans
          (primeCounting_floor_sqrt_sq_le hx)
      calc (Dynamics.prefixCardIcc (primeSquareSumset fun _ ↦ 1) ⌊x⌋₊ : ℝ) / x
          ≤ (256 * x / (Real.log x) ^ 2) / x :=
              div_le_div_of_nonneg_right hcard_le hx_pos.le
        _ = 256 / (Real.log x) ^ 2 := by
              field_simp [hx_pos.ne']

/-- Sharpness of the exponential growth hypothesis: the super-exponential sequence
$a_k = 2^{k^2}$ is strictly increasing, positive, satisfies $a_k \mid a_{k+1}$, and satisfies
$\sup_{k \ge 1} \sigma_{-1}(a_k) < \infty$, yet $\limsup (\log a_k) / k = \infty$ and
`Nat.primeSquareSumset (fun k ↦ 2 ^ (k ^ 2))` has asymptotic density $0$. -/
theorem hasAsymptoticDensity_primeSquareSumset_two_pow_sq_zero :
    (∀ k : ℕ, 1 ≤ k → 0 < (2 ^ (k ^ 2) : ℕ)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ (k ^ 2) : ℕ) < 2 ^ ((k + 1) ^ 2)) ∧
    (∀ k : ℕ, 1 ≤ k → (2 ^ (k ^ 2) : ℕ) ∣ 2 ^ ((k + 1) ^ 2)) ∧
    Filter.limsup
      (fun k : ℕ ↦ ((Real.log ((2 ^ (k ^ 2) : ℕ) : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop =
        ⊤ ∧
    sSup ((fun k : ℕ ↦ ((divisorRecipSum (2 ^ (k ^ 2)) : ℝ) : EReal)) '' Set.Ici 1) < ⊤ ∧
    ProbabilityTheory.HasAsymptoticDensity (primeSquareSumset fun k ↦ 2 ^ (k ^ 2)) 0 := by
  refine ⟨fun _ _ ↦ by positivity,
    fun k hk ↦ Nat.pow_lt_pow_right (by omega) (by nlinarith),
    fun k _ ↦ Nat.pow_dvd_pow 2 (by nlinarith), ?_, ?_, ?_⟩
  · rw [← not_lt_top_iff, limsup_log_div_lt_top_iff (fun k : ℕ ↦ 2 ^ (k ^ 2))]
    rintro ⟨C, hC⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (C / Real.log 2) 1)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk_gt
      exact_mod_cast this.le
    have hkC : C / Real.log 2 < k := lt_of_le_of_lt (le_max_left _ _) hk_gt
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hval : Real.log ((2 ^ (k ^ 2) : ℕ) : ℝ) / (k : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, pow_two]
      push_cast
      field_simp [hk0]
    have hle := hC k hk1
    rw [hval] at hle
    exact not_lt_of_ge hle ((div_lt_iff₀ hlog2_pos).mp hkC)
  · rw [sSup_divisorRecipSum_lt_top_iff]
    refine ⟨2, fun k _ ↦ ?_⟩
    have hle := divisorRecipSum_prime_pow_le Nat.prime_two (k ^ 2)
    norm_num at hle
    exact hle
  · classical
    rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (256 / Real.log 2) / Real.log x)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · filter_upwards [Filter.eventually_ge_atTop (16 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
      set P : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime
      set K : ℕ := ⌊Real.sqrt (Real.log x / Real.log 2)⌋₊
      set I : Finset ℕ := Finset.Icc 1 K
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ primeSquareSumset fun k ↦ 2 ^ (k ^ 2)) ⊆
          ((P ×ˢ P) ×ˢ (I ×ˢ I)).image
            (fun pqkl : (ℕ × ℕ) × (ℕ × ℕ) ↦
              pqkl.1.1 ^ 2 + pqkl.1.2 ^ 2 + 2 ^ (pqkl.2.1 ^ 2) + 2 ^ (pqkl.2.2 ^ 2)) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hmem⟩
        have hn_le_nat : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hnI).2
        rcases mem_primeSquareSumset.mp hmem with ⟨p, q, k, l, hp, hq, hk, hl, rfl⟩
        have hp2_nat : p ^ 2 ≤ ⌊x⌋₊ :=
          (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans
            (Nat.le_add_right _ _)).trans hn_le_nat
        have hq2_nat : q ^ 2 ≤ ⌊x⌋₊ :=
          (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _) |>.trans
            (Nat.le_add_right _ _)).trans hn_le_nat
        have hk2_nat : 2 ^ (k ^ 2) ≤ ⌊x⌋₊ :=
          (Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _)).trans hn_le_nat
        have hl2_nat : 2 ^ (l ^ 2) ≤ ⌊x⌋₊ :=
          (Nat.le_add_left _ _).trans hn_le_nat
        have hp_le : p ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor <| Real.le_sqrt_of_sq_le <|
          (by exact_mod_cast hp2_nat : (p : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
        have hq_le : q ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor <| Real.le_sqrt_of_sq_le <|
          (by exact_mod_cast hq2_nat : (q : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
        have hk_le : k ≤ K := by
          have hpow_le : (2 : ℝ) ^ (k ^ 2) ≤ x :=
            (by exact_mod_cast hk2_nat : (2 : ℝ) ^ (k ^ 2) ≤ (⌊x⌋₊ : ℝ)).trans
              (Nat.floor_le hx_pos.le)
          have hlog_pow : ((k : ℝ) ^ 2) * Real.log 2 ≤ Real.log x := by
            have h1 := Real.log_le_log (by positivity) hpow_le
            rw [Real.log_pow] at h1
            simpa using h1
          exact Nat.le_floor <| Real.le_sqrt_of_sq_le <| (le_div_iff₀ hlog2_pos).mpr hlog_pow
        have hl_le : l ≤ K := by
          have hpow_le : (2 : ℝ) ^ (l ^ 2) ≤ x :=
            (by exact_mod_cast hl2_nat : (2 : ℝ) ^ (l ^ 2) ≤ (⌊x⌋₊ : ℝ)).trans
              (Nat.floor_le hx_pos.le)
          have hlog_pow : ((l : ℝ) ^ 2) * Real.log 2 ≤ Real.log x := by
            have h1 := Real.log_le_log (by positivity) hpow_le
            rw [Real.log_pow] at h1
            simpa using h1
          exact Nat.le_floor <| Real.le_sqrt_of_sq_le <| (le_div_iff₀ hlog2_pos).mpr hlog_pow
        refine Finset.mem_image.mpr ⟨((p, q), (k, l)), Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩, hp⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hq_le⟩, hq⟩⟩,
           Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hk, hk_le⟩, Finset.mem_Icc.mpr ⟨hl, hl_le⟩⟩⟩, rfl⟩
      have hP_card : P.card = Nat.primeCounting ⌊Real.sqrt x⌋₊ := by
        dsimp [P]
        rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
      have hI_card : I.card = K := by simp [I]
      have hK_sq : (K : ℝ) ^ 2 ≤ Real.log x / Real.log 2 := by
        have hK_le : (K : ℝ) ≤ Real.sqrt (Real.log x / Real.log 2) :=
          Nat.floor_le (Real.sqrt_nonneg _)
        calc (K : ℝ) ^ 2 ≤ (Real.sqrt (Real.log x / Real.log 2)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2
          _ = Real.log x / Real.log 2 :=
              Real.sq_sqrt (div_nonneg hlogx_pos.le hlog2_pos.le)
      have hcard_le :
          (Dynamics.prefixCardIcc (primeSquareSumset fun k ↦ 2 ^ (k ^ 2)) ⌊x⌋₊ : ℝ) ≤
            (256 * x / (Real.log x) ^ 2) * (Real.log x / Real.log 2) := by
        rw [Dynamics.prefixCardIcc_eq_card_filter]
        have hnat :
            ((Finset.Icc 1 ⌊x⌋₊).filter
              (· ∈ primeSquareSumset fun k ↦ 2 ^ (k ^ 2))).card ≤
              Nat.primeCounting ⌊Real.sqrt x⌋₊ ^ 2 * K ^ 2 := by
          calc _ ≤ (((P ×ˢ P) ×ˢ (I ×ˢ I)).image
                  (fun pqkl : (ℕ × ℕ) × (ℕ × ℕ) ↦
                    pqkl.1.1 ^ 2 + pqkl.1.2 ^ 2 + 2 ^ (pqkl.2.1 ^ 2) + 2 ^ (pqkl.2.2 ^ 2))).card :=
                  Finset.card_le_card hsub
            _ ≤ ((P ×ˢ P) ×ˢ (I ×ˢ I)).card := Finset.card_image_le
            _ = (P.card * P.card) * (I.card * I.card) := by
                  rw [Finset.card_product, Finset.card_product, Finset.card_product]
            _ = Nat.primeCounting ⌊Real.sqrt x⌋₊ ^ 2 * K ^ 2 := by
                  rw [hP_card, hI_card, pow_two, pow_two]
        have hcast :
            (((Finset.Icc 1 ⌊x⌋₊).filter
              (· ∈ primeSquareSumset fun k ↦ 2 ^ (k ^ 2))).card : ℝ) ≤
              (Nat.primeCounting ⌊Real.sqrt x⌋₊ : ℝ) ^ 2 * (K : ℝ) ^ 2 := by
          exact_mod_cast hnat
        exact hcast.trans (mul_le_mul (primeCounting_floor_sqrt_sq_le hx) hK_sq (by positivity)
          (by positivity))
      calc (Dynamics.prefixCardIcc (primeSquareSumset fun k ↦ 2 ^ (k ^ 2)) ⌊x⌋₊ : ℝ) / x
          ≤ ((256 * x / (Real.log x) ^ 2) * (Real.log x / Real.log 2)) / x :=
              div_le_div_of_nonneg_right hcard_le hx_pos.le
        _ = (256 / Real.log 2) / Real.log x := by
              field_simp [hx_pos.ne', hlogx_pos.ne', hlog2_pos.ne']

/-- Independence witness showing that bounded exponential growth $\limsup (\log b_k) / k < \infty$
along a strictly increasing positive divisibility sequence does not force
$\sup_{k \ge 1} \sigma_{-1}(b_k) < \infty$: taking
$b_k = \prod_{j=1}^k (\text{if } j \text{ is prime then } j \text{ else } 2)$ satisfies
`hpos`, `hmono`, `hdvd`, and $\limsup (\log b_k) / k \le \log 8 < \infty$, while
$\sup_{k \ge 1} \sigma_{-1}(b_k) = \infty$. -/
theorem witness_divSeq_growth_and_unbounded_divisorRecipSum :
    ∃ b : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → 0 < b k) ∧
      (∀ k : ℕ, 1 ≤ k → b k < b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → b k ∣ b (k + 1)) ∧
      Filter.limsup
        (fun k : ℕ ↦ ((Real.log (b k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤ ∧
      sSup ((fun k : ℕ ↦ ((divisorRecipSum (b k) : ℝ) : EReal)) '' Set.Ici 1) = ⊤ := by
  let b : ℕ → ℕ := fun k ↦ ∏ j ∈ Finset.Icc 1 k, if j.Prime then j else 2
  have hb_step : ∀ k : ℕ, b (k + 1) = b k * (if (k + 1).Prime then k + 1 else 2) := by
    intro k
    dsimp [b]
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), mul_comm]
  have hf_two : ∀ j : ℕ, 2 ≤ if j.Prime then j else 2 := fun j ↦ by
    split_ifs with hj
    · exact hj.two_le
    · exact le_rfl
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦
    Finset.prod_pos fun j _ ↦ by positivity [hf_two j]
  refine ⟨b, fun k _ ↦ hb_pos k, ?_, ?_, ?_, ?_⟩
  · intro k _
    rw [hb_step k]
    exact lt_mul_of_one_lt_right (hb_pos k) (by have := hf_two (k + 1); omega)
  · intro k _
    exact ⟨if (k + 1).Prime then k + 1 else 2, hb_step k⟩
  · rw [limsup_log_div_lt_top_iff b]
    refine ⟨Real.log 8, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog_eq : Real.log (b k : ℝ) =
        ∑ j ∈ Finset.Icc 1 k, Real.log ((if j.Prime then j else 2 : ℕ) : ℝ) := by
      dsimp [b]
      push_cast
      refine Real.log_prod fun j _ ↦ ?_
      exact_mod_cast (by have := hf_two j; omega : (if j.Prime then j else 2) ≠ 0)
    have hsplit :
        ∀ j ∈ Finset.Icc 1 k,
          Real.log ((if j.Prime then j else 2 : ℕ) : ℝ) ≤
            (if j.Prime then Real.log (j : ℝ) else 0) + Real.log 2 := by
      intro j _
      split_ifs with hj
      · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · rw [zero_add]; norm_num
    have hθ : (∑ j ∈ Finset.Icc 1 k, if j.Prime then Real.log (j : ℝ) else 0) =
        Chebyshev.theta (k : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.sum_filter]
      have h0 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp
    have hbound : Real.log (b k : ℝ) ≤ Real.log 8 * (k : ℝ) := by
      have h8 : Real.log 8 = Real.log 4 + Real.log 2 := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      calc Real.log (b k : ℝ)
          = ∑ j ∈ Finset.Icc 1 k, Real.log ((if j.Prime then j else 2 : ℕ) : ℝ) := hlog_eq
        _ ≤ ∑ j ∈ Finset.Icc 1 k, ((if j.Prime then Real.log (j : ℝ) else 0) + Real.log 2) :=
            Finset.sum_le_sum hsplit
        _ = Chebyshev.theta (k : ℝ) + (k : ℝ) * Real.log 2 := by
            rw [Finset.sum_add_distrib, hθ, Finset.sum_const, Nat.card_Icc]
            simp [nsmul_eq_mul]
        _ ≤ Real.log 4 * (k : ℝ) + Real.log 2 * (k : ℝ) := by
            linarith [Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)]
        _ = Real.log 8 * (k : ℝ) := by
            rw [h8, add_mul]
    exact (div_le_iff₀ hk_pos).mpr hbound
  · rw [sSup_divisorRecipSum_eq_top_iff]
    intro M
    have hnot : ¬ Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n)) :=
      not_summable_one_div_on_primes
    have hnot_bd : ¬ ∃ C : ℝ, ∀ N : ℕ,
        ∑ n ∈ Finset.range N, Set.indicator {p : ℕ | p.Prime} (fun m : ℕ ↦ (1 : ℝ) / m) n ≤ C := by
      intro ⟨C, hC⟩
      exact hnot (summable_of_sum_range_le
        (fun n ↦ Set.indicator_nonneg (fun m _ ↦ by positivity) n) hC)
    push Not at hnot_bd
    obtain ⟨N, hN⟩ := hnot_bd M
    set s : Finset ℕ := (Finset.range N).filter Nat.Prime
    have hs_gt : M < ∑ p ∈ s, (p : ℝ)⁻¹ := by
      have hsum_eq :
          ∑ p ∈ s, (p : ℝ)⁻¹ =
            ∑ n ∈ Finset.range N,
              Set.indicator {p : ℕ | p.Prime} (fun m : ℕ ↦ (1 : ℝ) / m) n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn : n.Prime <;> simp [Set.indicator, hn, one_div]
      linarith
    set K : ℕ := max N 1
    refine ⟨K, le_max_right N 1, ?_⟩
    have hdvd_s : ∀ p ∈ s, p.Prime ∧ p ∣ b K := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpr⟩
      have hpK : p ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hpr.one_le, by
        have := Finset.mem_range.mp hpN
        omega⟩
      refine ⟨hpr, ?_⟩
      dsimp [b]
      have hdvd_term := Finset.dvd_prod_of_mem
        (fun j ↦ if j.Prime then j else 2) hpK
      simpa [hpr] using hdvd_term
    have hrec := one_add_sum_inv_le_divisorRecipSum (hb_pos K) s hdvd_s
    linarith

end BaseAndSharpnessWitnesses

/-! ### 3. Unconditional Consequences -/

section Corollaries

/-- Uniform-bound variant of Dai–Pan's theorem: replacing the `EReal` `limsup` and `sSup`
conditions with real constants $C_1, C_2 \in \mathbb{R}$. -/
theorem daiPan_pos_lowerAsymptoticDensity_of_bounds (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    {C₁ C₂ : ℝ}
    (hgrowth : ∀ k : ℕ, 1 ≤ k → Real.log (a k : ℝ) / (k : ℝ) ≤ C₁)
    (hdiv : ∀ k : ℕ, 1 ≤ k → divisorRecipSum (a k) ≤ C₂) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset a) :=
  daiPan_pos_lowerAsymptoticDensity_primeSquareSumset a hpos hmono hdvd
    ((limsup_log_div_lt_top_iff a).mpr ⟨C₁, hgrowth⟩)
    ((sSup_divisorRecipSum_lt_top_iff a).mpr ⟨C₂, hdiv⟩)

/-- Continuous-$x$ `liminf` form of Dai–Pan's theorem: under the Dai–Pan hypotheses,
$\liminf_{x \to \infty,\, x \in \mathbb{R}} |\mathcal{S}(a) \cap [1, \lfloor x \rfloor_+]| / x >
0$. -/
theorem daiPan_pos_liminf_prefixCardIcc_div (a : ℕ → ℕ)
    (hpos : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (hmono : ∀ k : ℕ, 1 ≤ k → a k < a (k + 1))
    (hdvd : ∀ k : ℕ, 1 ≤ k → a k ∣ a (k + 1))
    (hgrowth : Filter.limsup
      (fun k : ℕ ↦ ((Real.log (a k : ℝ) / (k : ℝ) : ℝ) : EReal)) Filter.atTop < ⊤)
    (hdiv : sSup ((fun k : ℕ ↦ ((divisorRecipSum (a k) : ℝ) : EReal)) '' Set.Ici 1) < ⊤) :
    0 < Filter.liminf
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc (primeSquareSumset a) ⌊x⌋₊ : ℝ) / x) Filter.atTop := by
  rw [← ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div]
  exact daiPan_pos_lowerAsymptoticDensity_primeSquareSumset a hpos hmono hdvd hgrowth hdiv

/-- Specialization of Dai–Pan's theorem to powers of $2$ ($k, l \ge 1$):
$\{p^2 + q^2 + 2^k + 2^l : p, q \text{ prime},\; k, l \ge 1\}$ has positive lower asymptotic
density. -/
theorem daiPan_pos_lowerAsymptoticDensity_two_pow :
    0 < ProbabilityTheory.lowerAsymptoticDensity (primeSquareSumset fun k : ℕ ↦ 2 ^ k) := by
  obtain ⟨hpos, hmono, hdvd, hgrowth, hdiv⟩ := divSeq_two_pow_hypotheses
  exact daiPan_pos_lowerAsymptoticDensity_primeSquareSumset (fun k ↦ 2 ^ k)
    hpos hmono hdvd hgrowth hdiv

/-- **Liu–Liu–Zhan Theorem** (J.-Y. Liu, M.-C. Liu, and T. Zhan, *Squares of primes and powers
of $2$*, Monatsh. Math. **128** (1999), 283–313):
the set $\{p^2 + q^2 + 2^k + 2^l : p, q \text{ prime},\; k, l \ge 0\}$ has positive lower
asymptotic density. -/
theorem liuLiuZhan_pos_lowerAsymptoticDensity :
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | ∃ p q k l : ℕ, p.Prime ∧ q.Prime ∧ n = p ^ 2 + q ^ 2 + 2 ^ k + 2 ^ l} := by
  rw [← primeSquareSumset_two_pow_sub_one_eq]
  obtain ⟨hpos, hmono, hdvd, hgrowth, hdiv⟩ := divSeq_two_pow_sub_one_hypotheses
  exact daiPan_pos_lowerAsymptoticDensity_primeSquareSumset (fun k ↦ 2 ^ (k - 1))
    hpos hmono hdvd hgrowth hdiv

end Corollaries

end Nat
