module

public import PaperLib.Analysis.QCalculus.AnalyticBailey
public import PaperLib.Analysis.QCalculus.QuintupleProduct
public import PaperLib.NumberTheory.QSeries.SlaterBaileyPairs

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Analytic Slater Modulo-16 Rogers--Ramanujan Identities

Analytic formalization of L. J. Slater's two modulo-16 Rogers--Ramanujan type $q$-series
identities (Proc. London Math. Soc. (2) 54 (1952), 147--167) over arbitrary complete normed fields
`𝕜` with $\lVert q \rVert < 1$, together with their Watson quintuple-product factorizations and
nonvanishing:

1. $\sum_{n=0}^{\infty} \frac{q^{2n^2}}{(q; q)_{2n}} =
   \frac{(q^8; q^8)_\infty (q^7; q^8)_\infty (q; q^8)_\infty
   (q^6; q^{16})_\infty (q^{10}; q^{16})_\infty}{(q; q)_\infty}
   = \frac{\mathcal{Q}(-q; q^8)}{(q; q)_\infty}$,
2. $\sum_{n=0}^{\infty} \frac{q^{2n(n+1)}}{(q; q)_{2n+1}} =
   \frac{(q^8; q^8)_\infty (q^5; q^8)_\infty (q^3; q^8)_\infty
   (q^2; q^{16})_\infty (q^{14}; q^{16})_\infty}{(q; q)_\infty}
   = \frac{\mathcal{Q}(-q^3; q^8)}{(q; q)_\infty}$.

## Main declarations

* First modulo-16 identity (`namespace QCalculus`):
  `QCalculus.summable_slaterModSixteenEven`, `QCalculus.tsum_slaterModSixteenEven`,
  `QCalculus.hasSum_slaterModSixteenEven`,
  `QCalculus.tsum_slaterModSixteenEven_eq_quintupleProduct`,
  `QCalculus.tsum_slaterModSixteenEven_ne_zero`.
* Second modulo-16 identity (`namespace QCalculus`):
  `QCalculus.summable_slaterModSixteenOdd`, `QCalculus.tsum_slaterModSixteenOdd`,
  `QCalculus.hasSum_slaterModSixteenOdd`,
  `QCalculus.tsum_slaterModSixteenOdd_eq_quintupleProduct`,
  `QCalculus.tsum_slaterModSixteenOdd_ne_zero`.

## References

* Darlison Nyirenda, Molatelo Rapudi, *Some consequences of Glaisher's map and a generalization
  of Sylvester's theorem*, arXiv:2209.10274 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Analytic Slater modulo-16 identities and quintuple-product bridges -/

section AnalyticIdentities

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_pow_lt_one_of_lt {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

private lemma summable_norm_slaterEvenAlpha {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦
      ‖slaterModSixteenEvenAlpha q r‖ * ‖(1 : 𝕜)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) := by
  have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left 2)
  have hr : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero r
  have hpow : ‖q ^ 2‖ ^ (r ^ 2) ≤ ‖q ^ 2‖ ^ r :=
    pow_le_pow_of_le_one (norm_nonneg _) hq2.le hr
  have hα : ‖slaterModSixteenEvenAlpha q r‖ ≤ 2 := by
    rw [slaterModSixteenEvenAlpha_def]
    split_ifs
    · norm_num
    · refine (norm_add_le _ _).trans ?_
      rw [norm_pow, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r ^ 2 - r),
        pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r ^ 2 + r)]
  calc ‖slaterModSixteenEvenAlpha q r‖ * ‖(1 : 𝕜)‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2)
      = ‖slaterModSixteenEvenAlpha q r‖ * ‖q ^ 2‖ ^ (r ^ 2) := by simp
    _ ≤ 2 * ‖q ^ 2‖ ^ r := by gcongr

private lemma summable_norm_slaterOddAlpha {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦
      ‖slaterModSixteenOddAlpha q r‖ * ‖q ^ 2‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2) := by
  have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (2 / ‖1 + q‖))
  have h1q : 0 ≤ ‖1 + q‖ := norm_nonneg _
  have hα : ‖slaterModSixteenOddAlpha q r‖ ≤ 2 / ‖1 + q‖ := by
    rw [slaterModSixteenOddAlpha_def, norm_div, norm_mul, norm_pow]
    refine div_le_div_of_nonneg_right ?_ h1q
    have h1 : ‖q‖ ^ (2 * r ^ 2 + r) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h2 : ‖1 + q ^ (2 * r + 1)‖ ≤ 2 :=
      (norm_add_le (1 : 𝕜) _).trans (by
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)])
    linarith [mul_le_mul h1 h2 (norm_nonneg _) zero_le_one]
  have hpow : ‖q ^ 2‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
  calc ‖slaterModSixteenOddAlpha q r‖ * ‖q ^ 2‖ ^ r * ‖q ^ 2‖ ^ (r ^ 2)
      ≤ (2 / ‖1 + q‖) * ‖q ^ 2‖ ^ r * 1 := by gcongr
    _ = 2 / ‖1 + q‖ * ‖q ^ 2‖ ^ r := by ring

variable [CompleteSpace 𝕜]

private lemma int_sum_even_split (f : ℤ → 𝕜) (hf : Summable f) :
    (∑' k : ℤ, f k) = f 0 + ∑' r : ℕ, (f (r + 1 : ℕ) + f (-((r + 1 : ℕ) : ℤ))) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun | Sum.inl r => (r : ℤ) | Sum.inr r => -((r + 1 : ℕ) : ℤ)
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
      left_inv := by
        rintro (r | r)
        · simp
        · dsimp only; split_ifs with h
          · omega
          · congr 1; omega
      right_inv := fun k ↦ by dsimp only; split_ifs with h <;> dsimp only <;> omega }
  have hse : Summable fun c ↦ f (e c) := e.summable_iff.mpr hf
  have hl : Summable fun r : ℕ ↦ f (e (Sum.inl r)) := hse.comp_injective Sum.inl_injective
  have hr : Summable fun r : ℕ ↦ f (e (Sum.inr r)) := hse.comp_injective Sum.inr_injective
  have hl' : Summable fun r : ℕ ↦ f ((r + 1 : ℕ) : ℤ) :=
    (hl.comp_injective Nat.succ_injective).congr fun _ ↦ rfl
  have hr' : Summable fun r : ℕ ↦ f (-((r + 1 : ℕ) : ℤ)) := hr.congr fun _ ↦ rfl
  rw [← e.tsum_eq f, hl.tsum_sum hr, hl.tsum_eq_zero_add, add_assoc]
  have h1 : (∑' b : ℕ, f (e (Sum.inl (b + 1)))) = ∑' b : ℕ, f ((b + 1 : ℕ) : ℤ) :=
    tsum_congr fun _ ↦ rfl
  have h2 : (∑' i : ℕ, f (e (Sum.inr i))) = ∑' i : ℕ, f (-((i + 1 : ℕ) : ℤ)) :=
    tsum_congr fun _ ↦ rfl
  have h0 : f (e (Sum.inl 0)) = f 0 := rfl
  rw [h0, h1, h2, ← hl'.tsum_add hr']

private lemma int_sum_odd_split (f : ℤ → 𝕜) (hf : Summable f) :
    (∑' k : ℤ, f k) = ∑' r : ℕ, (f (-(r : ℤ)) + f ((r + 1 : ℕ) : ℤ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun | Sum.inl r => -(r : ℤ) | Sum.inr r => ((r + 1 : ℕ) : ℤ)
      invFun := fun k ↦ if k ≤ 0 then Sum.inl (-k).toNat else Sum.inr (k - 1).toNat
      left_inv := by
        rintro (r | r)
        · simp
        · dsimp only; split_ifs with h
          · omega
          · congr 1; omega
      right_inv := fun k ↦ by dsimp only; split_ifs with h <;> dsimp only <;> omega }
  have hse : Summable fun c ↦ f (e c) := e.summable_iff.mpr hf
  have hl : Summable fun r : ℕ ↦ f (e (Sum.inl r)) := hse.comp_injective Sum.inl_injective
  have hr : Summable fun r : ℕ ↦ f (e (Sum.inr r)) := hse.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f, hl.tsum_sum hr, ← hl.tsum_add hr]
  exact tsum_congr fun _ ↦ rfl

private lemma qPochhammerInf_split_mod_eight {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8)) := by
  have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
  have hq4 := norm_pow_lt_one_of_lt hq (by decide : 4 ≠ 0)
  have h1 := qPochhammerInf_eq_mul_even_odd q hq
  have h2 := qPochhammerInf_eq_mul_even_odd q hq2
  have h3 := qPochhammerInf_eq_mul_even_odd q hq4
  have h4 := qPochhammerInf_eq_mul_even_odd (q ^ 3) hq4
  rw [show q * q = q ^ 2 by ring] at h1
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show q * q ^ 2 = q ^ 3 by ring] at h2
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q * q ^ 4 = q ^ 5 by ring] at h3
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 3 * q ^ 4 = q ^ 7 by ring] at h4
  rw [h1, h2, h3, h4]; ring

/-- Summability of the series in Slater's first modulo-16 identity over any complete normed field
`𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_slaterModSixteenEven {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    rw [zero_pow (by positivity : 2 * n ^ 2 ≠ 0), zero_div]
  · have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
    have hq2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hpair : IsBaileyPair 1 (q ^ 2)
        (slaterModSixteenEvenAlpha q) (slaterModSixteenEvenBeta q) :=
      isBaileyPair_slaterModSixteenEven
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq2 m)
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m))
    refine (summable_weak_bailey_lemma_lhs hpair hq2 (by simpa using hq2_ne)
      (summable_norm_slaterEvenAlpha hq)).congr fun n ↦ ?_
    rw [slaterModSixteenEvenBeta_def, one_pow, one_mul, ← pow_mul, div_eq_mul_inv]

/-- **Slater's first modulo-16 Rogers--Ramanujan identity** over any complete normed field `𝕜` for
$\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} \frac{q^{2n^2}}{(q; q)_{2n}} =
  \frac{(q^8; q^8)_\infty (q^7; q^8)_\infty (q; q^8)_\infty
  (q^6; q^{16})_\infty (q^{10}; q^{16})_\infty}{(q; q)_\infty}.$$ -/
theorem tsum_slaterModSixteenEven {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) *
          TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) /
        TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℕ) fun n hn ↦ by
      rw [zero_pow (by positivity : 2 * n ^ 2 ≠ 0), zero_div]]
    simp
  · have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
    have hq8 := norm_pow_lt_one_of_lt hq (by decide : 8 ≠ 0)
    have hq2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hpair : IsBaileyPair 1 (q ^ 2)
        (slaterModSixteenEvenAlpha q) (slaterModSixteenEvenBeta q) :=
      isBaileyPair_slaterModSixteenEven
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq2 m)
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m))
    have hbailey := tsum_weak_bailey_lemma hpair hq2 (by simpa using hq2_ne)
      (summable_norm_slaterEvenAlpha hq)
    have hlhs :
        (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) =
          ∑' n : ℕ, (1 : 𝕜) ^ n * (q ^ 2) ^ (n ^ 2) * slaterModSixteenEvenBeta q n :=
      tsum_congr fun n ↦ by
        rw [slaterModSixteenEvenBeta_def, one_pow, one_mul, ← pow_mul, div_eq_mul_inv]
    have hjtp := tsum_jacobi_triple_product_pos hq8 (pow_ne_zero 3 hq0)
    rw [show -(q ^ 8) / q ^ 3 = -q ^ 5 by field_simp [hq0]] at hjtp
    have hjtp_sum : Summable fun k : ℤ ↦ (q ^ 8) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k :=
      (summable_norm_jacobi_triple_product hq8 (neg_ne_zero.mpr (pow_ne_zero 3 hq0))).of_norm.congr
        fun k ↦ by
          rw [neg_eq_neg_one_mul (q ^ 3), mul_zpow]
          have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two,
              neg_mul_neg, one_mul, one_zpow]
          calc (-1 : 𝕜) ^ k * (q ^ 8) ^ (k * (k - 1) / 2) * ((-1 : 𝕜) ^ k * (q ^ 3) ^ k)
              = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ 8) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k := by
                  ring
            _ = _ := by rw [hsq, one_mul]
    have hrhs_alpha :
        (∑' r : ℕ, (1 : 𝕜) ^ r * (q ^ 2) ^ (r ^ 2) * slaterModSixteenEvenAlpha q r) =
          ∑' k : ℤ, (q ^ 8) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k := by
      have hs_alpha : Summable fun r : ℕ ↦
          (1 : 𝕜) ^ r * (q ^ 2) ^ (r ^ 2) * slaterModSixteenEvenAlpha q r :=
        summable_weak_bailey_lemma_rhs (summable_norm_slaterEvenAlpha hq)
      have hs0 := hs_alpha.tsum_eq_zero_add
      have hje := int_sum_even_split
        (fun k : ℤ ↦ (q ^ 8) ^ (k * (k - 1) / 2) * (q ^ 3) ^ k) hjtp_sum
      have h0_eq : (1 : 𝕜) ^ 0 * (q ^ 2) ^ (0 ^ 2) * slaterModSixteenEvenAlpha q 0 =
          (q ^ 8) ^ ((0 : ℤ) * (0 - 1) / 2) * (q ^ 3) ^ (0 : ℤ) := by simp
      rw [hs0, hje, h0_eq]
      refine congrArg (_ + ·) (tsum_congr fun r ↦ ?_)
      have he1 : 8 * (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2) +
          3 * ((r + 1 : ℕ) : ℤ) = ((4 * (r + 1) ^ 2 - (r + 1) : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := (Int.even_mul_pred_self ((r + 1 : ℕ) : ℤ)).two_dvd
        have hle : r + 1 ≤ 4 * (r + 1) ^ 2 := by nlinarith
        rw [ht, Int.mul_ediv_cancel_left t (by norm_num)]
        push_cast at ht
        zify [hle]
        nlinarith
      have he2 : 8 * ((-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) - 1) / 2) +
          3 * (-((r + 1 : ℕ) : ℤ)) = ((4 * (r + 1) ^ 2 + (r + 1) : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := (Int.even_mul_pred_self (-((r + 1 : ℕ) : ℤ))).two_dvd
        rw [ht, Int.mul_ediv_cancel_left t (by norm_num)]
        push_cast at ht
        zify
        nlinarith
      have hp1 : (q ^ 8) ^ (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2) *
          (q ^ 3) ^ ((r + 1 : ℕ) : ℤ) = q ^ (4 * (r + 1) ^ 2 - (r + 1)) := by
        rw [← zpow_natCast q 8, ← zpow_mul, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0,
          Nat.cast_ofNat, Nat.cast_ofNat, he1, zpow_natCast]
      have hp2 : (q ^ 8) ^ ((-((r + 1 : ℕ) : ℤ)) * (-((r + 1 : ℕ) : ℤ) - 1) / 2) *
          (q ^ 3) ^ (-((r + 1 : ℕ) : ℤ)) = q ^ (4 * (r + 1) ^ 2 + (r + 1)) := by
        rw [← zpow_natCast q 8, ← zpow_mul, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0,
          Nat.cast_ofNat, Nat.cast_ofNat, he2, zpow_natCast]
      have hle : r + 1 ≤ 2 * (r + 1) ^ 2 := by nlinarith
      rw [hp1, hp2, one_pow, one_mul, slaterModSixteenEvenAlpha_succ, ← pow_mul, mul_add,
        ← pow_add, ← pow_add, show 2 * (r + 1) ^ 2 + (2 * (r + 1) ^ 2 - (r + 1)) =
          4 * (r + 1) ^ 2 - (r + 1) by omega,
        show 2 * (r + 1) ^ 2 + (2 * (r + 1) ^ 2 + (r + 1)) = 4 * (r + 1) ^ 2 + (r + 1) by omega]
    have hsplit := qPochhammerInf_split_mod_eight hq
    have hs3 := qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq8
    have hs5 := qPochhammerInf_sq_eq_mul_neg (q ^ 5) hq8
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs3
    rw [show (q ^ 5) ^ 2 = q ^ 10 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs5
    rw [hlhs, hbailey, one_mul, hrhs_alpha, hjtp, hs3, hs5, hsplit]
    have h1ne : TauCeti.qPochhammerInf q (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq
    have h3ne : TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    have h5ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    have h7ne : TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    field_simp [hq2_ne, h1ne, h3ne, h5ne, h7ne]

/-- `HasSum` form of Slater's first modulo-16 identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$. -/
theorem hasSum_slaterModSixteenEven {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n))
      (TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) *
          TauCeti.qPochhammerInf q (q ^ 8) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 10) (q ^ 16) /
        TauCeti.qPochhammerInf q q) :=
  tsum_slaterModSixteenEven hq ▸ (summable_slaterModSixteenEven hq).hasSum

/-- Quintuple-product bridge for Slater's first modulo-16 identity over any complete normed field
`𝕜` with $\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} \frac{q^{2n^2}}{(q; q)_{2n}} =
  \frac{\mathcal{Q}(-q; q^8)}{(q; q)_\infty}.$$ -/
theorem tsum_slaterModSixteenEven_eq_quintupleProduct {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) =
      quintupleProduct (-q) (q ^ 8) / TauCeti.qPochhammerInf q q := by
  rw [tsum_slaterModSixteenEven hq]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [quintupleProduct_def, show -(q ^ 8) / (-q) = q ^ 7 by field_simp [hq0], neg_neg,
      show q ^ 8 / (-q) ^ 2 = q ^ 6 by field_simp [hq0],
      show q ^ 8 * (-q) ^ 2 = q ^ 10 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring]
    ring

/-- Summability of the series in Slater's second modulo-16 identity over any complete normed field
`𝕜` for $\lVert q \rVert < 1$. -/
theorem summable_slaterModSixteenOdd {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    rw [zero_pow (by positivity : 2 * n * (n + 1) ≠ 0), zero_div]
  · have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
    have hq4 := norm_pow_lt_one_of_lt hq (by decide : 4 ≠ 0)
    have h1pq : 1 + q ≠ 0 := fun h ↦
      hq.ne (by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one])
    have h1mq : 1 - q ≠ 0 := fun h ↦
      hq.ne (by rw [← sub_eq_zero.mp h, norm_one])
    have hq4_ne : TauCeti.qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [← pow_add] using hq4)
    have hpair : IsBaileyPair (q ^ 2) (q ^ 2)
        (slaterModSixteenOddAlpha q) (slaterModSixteenOddBeta q) :=
      isBaileyPair_slaterModSixteenOdd h1pq
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq2 m)
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m + 1))
    have hs := (summable_weak_bailey_lemma_lhs hpair hq2 hq4_ne
      (summable_norm_slaterOddAlpha hq)).mul_left (1 - q)⁻¹
    refine hs.congr fun n ↦ ?_
    rw [slaterModSixteenOddBeta_def, ← pow_mul, ← pow_mul, ← pow_add,
      show 2 * n + 2 * n ^ 2 = 2 * n * (n + 1) by ring]
    field_simp [h1mq]

/-- **Slater's second modulo-16 Rogers--Ramanujan identity** over any complete normed field `𝕜` for
$\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} \frac{q^{2n(n+1)}}{(q; q)_{2n+1}} =
  \frac{(q^8; q^8)_\infty (q^5; q^8)_\infty (q^3; q^8)_\infty
  (q^2; q^{16})_\infty (q^{14}; q^{16})_\infty}{(q; q)_\infty}.$$ -/
theorem tsum_slaterModSixteenOdd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) /
        TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℕ) fun n hn ↦ by
      rw [zero_pow (by positivity : 2 * n * (n + 1) ≠ 0), zero_div]]
    simp
  · have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
    have hq4 := norm_pow_lt_one_of_lt hq (by decide : 4 ≠ 0)
    have hq8 := norm_pow_lt_one_of_lt hq (by decide : 8 ≠ 0)
    have h1pq : 1 + q ≠ 0 := fun h ↦ by
      have hn : ‖q‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
      exact hq.ne hn
    have h1mq : 1 - q ≠ 0 := fun h ↦ by
      have hn : ‖q‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      exact hq.ne hn
    have hq2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    have hq4_ne : TauCeti.qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [← pow_add] using hq4)
    have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hpair : IsBaileyPair (q ^ 2) (q ^ 2)
        (slaterModSixteenOddAlpha q) (slaterModSixteenOddBeta q) :=
      isBaileyPair_slaterModSixteenOdd h1pq
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq2 m)
        (fun m ↦ qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * m + 1))
    have hbailey := tsum_weak_bailey_lemma hpair hq2 hq4_ne (summable_norm_slaterOddAlpha hq)
    have hlhs :
        (1 - q) * ∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1) =
          ∑' n : ℕ, (q ^ 2) ^ n * (q ^ 2) ^ (n ^ 2) * slaterModSixteenOddBeta q n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [slaterModSixteenOddBeta_def, ← pow_mul, ← pow_mul, ← pow_add,
        show 2 * n + 2 * n ^ 2 = 2 * n * (n + 1) by ring]; ring
    have hjtp := tsum_jacobi_triple_product_pos hq8 hq0
    rw [show -(q ^ 8) / q = -q ^ 7 by field_simp [hq0]] at hjtp
    have hjtp_sum : Summable fun k : ℤ ↦ (q ^ 8) ^ (k * (k - 1) / 2) * q ^ k :=
      (summable_norm_jacobi_triple_product hq8 (neg_ne_zero.mpr hq0)).of_norm.congr fun k ↦ by
        rw [neg_eq_neg_one_mul q, mul_zpow]
        have hsq : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two,
            neg_mul_neg, one_mul, one_zpow]
        calc (-1 : 𝕜) ^ k * (q ^ 8) ^ (k * (k - 1) / 2) * ((-1 : 𝕜) ^ k * q ^ k)
            = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ 8) ^ (k * (k - 1) / 2) * q ^ k := by ring
          _ = _ := by rw [hsq, one_mul]
    have hrhs_alpha :
        (1 + q) * ∑' r : ℕ, (q ^ 2) ^ r * (q ^ 2) ^ (r ^ 2) * slaterModSixteenOddAlpha q r =
          ∑' k : ℤ, (q ^ 8) ^ (k * (k - 1) / 2) * q ^ k := by
      rw [← tsum_mul_left, int_sum_odd_split _ hjtp_sum]
      refine tsum_congr fun r ↦ ?_
      have he1 : 8 * (-(r : ℤ) * (-(r : ℤ) - 1) / 2) + -(r : ℤ) =
          ((4 * r ^ 2 + 3 * r : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := (Int.even_mul_pred_self (-(r : ℤ))).two_dvd
        rw [ht, Int.mul_ediv_cancel_left t (by norm_num)]
        zify
        nlinarith
      have he2 : 8 * (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2) + ((r + 1 : ℕ) : ℤ) =
          ((4 * r ^ 2 + 5 * r + 1 : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := (Int.even_mul_pred_self ((r + 1 : ℕ) : ℤ)).two_dvd
        rw [ht, Int.mul_ediv_cancel_left t (by norm_num)]
        push_cast at ht
        zify
        nlinarith
      have hp1 : (q ^ 8) ^ (-(r : ℤ) * (-(r : ℤ) - 1) / 2) * q ^ (-(r : ℤ)) =
          q ^ (4 * r ^ 2 + 3 * r) := by
        rw [← zpow_natCast q 8, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, he1, zpow_natCast]
      have hp2 : (q ^ 8) ^ (((r + 1 : ℕ) : ℤ) * (((r + 1 : ℕ) : ℤ) - 1) / 2) *
          q ^ ((r + 1 : ℕ) : ℤ) = q ^ (4 * r ^ 2 + 5 * r + 1) := by
        rw [← zpow_natCast q 8, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat, he2, zpow_natCast]
      rw [hp1, hp2, slaterModSixteenOddAlpha_def, ← pow_mul, ← pow_mul]
      field_simp [h1pq]
      rw [← pow_add, ← pow_add, show 2 * r + 2 * r ^ 2 + (2 * r ^ 2 + r) = 4 * r ^ 2 + 3 * r by
          ring,
        mul_add, mul_one, ← pow_add,
        show 4 * r ^ 2 + 3 * r + (2 * r + 1) = 4 * r ^ 2 + 5 * r + 1 by ring]
    have hshift : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
        (1 - q ^ 2) * TauCeti.qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2) :=
      TauCeti.qPochhammerInf_eq_mul_shift hq2 (q ^ 2)
    have hsplit := qPochhammerInf_split_mod_eight hq
    have hs1 := qPochhammerInf_sq_eq_mul_neg q hq8
    have hs7 := qPochhammerInf_sq_eq_mul_neg (q ^ 7) hq8
    rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs1
    rw [show (q ^ 7) ^ 2 = q ^ 14 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring] at hs7
    have h1mq2 : 1 - q ^ 2 ≠ 0 := by
      rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]; exact mul_ne_zero h1mq h1pq
    have hcomb := congrArg ((1 + q) * ·) (hlhs.trans (hbailey.trans
      (congrArg ((TauCeti.qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2))⁻¹ * ·)
        (eq_div_of_mul_eq h1pq (mul_comm (1 + q) _ ▸ hrhs_alpha)))))
    rw [hjtp] at hcomb
    have h12 : (1 + q) * ((1 - q) *
        ∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) =
        (1 - q ^ 2) * ∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1) := by
      ring
    have h12r : (1 + q) * ((TauCeti.qPochhammerInf (q ^ 2 * q ^ 2) (q ^ 2))⁻¹ *
          ((TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (-q) (q ^ 8) *
            TauCeti.qPochhammerInf (-q ^ 7) (q ^ 8)) / (1 + q))) =
        (1 - q ^ 2) * (TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) *
            TauCeti.qPochhammerInf (-q) (q ^ 8) * TauCeti.qPochhammerInf (-q ^ 7) (q ^ 8) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
      rw [hshift]
      field_simp [h1pq, hq4_ne, h1mq2]
    rw [h12, h12r] at hcomb
    have hdiv := mul_left_cancel₀ h1mq2 hcomb
    rw [hdiv, hs1, hs7, hsplit]
    have h1ne : TauCeti.qPochhammerInf q (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq
    have h3ne : TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    have h5ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    have h7ne : TauCeti.qPochhammerInf (q ^ 7) (q ^ 8) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 (norm_pow_lt_one_of_lt hq (by decide))
    field_simp [hq2_ne, h1ne, h3ne, h5ne, h7ne]

/-- `HasSum` form of Slater's second modulo-16 identity over any complete normed field `𝕜` with
$\lVert q \rVert < 1$. -/
theorem hasSum_slaterModSixteenOdd {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1))
      (TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 8) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 8) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 16) *
          TauCeti.qPochhammerInf (q ^ 14) (q ^ 16) /
        TauCeti.qPochhammerInf q q) :=
  tsum_slaterModSixteenOdd hq ▸ (summable_slaterModSixteenOdd hq).hasSum

/-- Quintuple-product bridge for Slater's second modulo-16 identity over any complete normed field
`𝕜` with $\lVert q \rVert < 1$:
$$\sum_{n=0}^{\infty} \frac{q^{2n(n+1)}}{(q; q)_{2n+1}} =
  \frac{\mathcal{Q}(-q^3; q^8)}{(q; q)_\infty}.$$ -/
theorem tsum_slaterModSixteenOdd_eq_quintupleProduct {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) =
      quintupleProduct (-(q ^ 3)) (q ^ 8) / TauCeti.qPochhammerInf q q := by
  rw [tsum_slaterModSixteenOdd hq]
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [quintupleProduct_def, show -(q ^ 8) / (-(q ^ 3)) = q ^ 5 by field_simp [hq0], neg_neg,
      show q ^ 8 / (-(q ^ 3)) ^ 2 = q ^ 2 by field_simp [hq0],
      show q ^ 8 * (-(q ^ 3)) ^ 2 = q ^ 14 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring]
    ring

/-- Nonvanishing of the series in Slater's first modulo-16 identity over any complete normed field
`𝕜` for $\lVert q \rVert < 1$. -/
theorem tsum_slaterModSixteenEven_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) / TauCeti.qPochhammer q q (2 * n)) ≠ 0 := by
  rw [tsum_slaterModSixteenEven hq]
  have hq6 := norm_pow_lt_one_of_lt hq (by decide : 6 ≠ 0)
  have hq7 := norm_pow_lt_one_of_lt hq (by decide : 7 ≠ 0)
  have hq8 := norm_pow_lt_one_of_lt hq (by decide : 8 ≠ 0)
  have hq10 := norm_pow_lt_one_of_lt hq (by decide : 10 ≠ 0)
  have hq16 := norm_pow_lt_one_of_lt hq (by decide : 16 ≠ 0)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq8)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq7))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq16 hq6))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq16 hq10))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

/-- Nonvanishing of the series in Slater's second modulo-16 identity over any complete normed field
`𝕜` for $\lVert q \rVert < 1$. -/
theorem tsum_slaterModSixteenOdd_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q q (2 * n + 1)) ≠ 0 := by
  rw [tsum_slaterModSixteenOdd hq]
  have hq2 := norm_pow_lt_one_of_lt hq two_ne_zero
  have hq3 := norm_pow_lt_one_of_lt hq (by decide : 3 ≠ 0)
  have hq5 := norm_pow_lt_one_of_lt hq (by decide : 5 ≠ 0)
  have hq8 := norm_pow_lt_one_of_lt hq (by decide : 8 ≠ 0)
  have hq14 := norm_pow_lt_one_of_lt hq (by decide : 14 ≠ 0)
  have hq16 := norm_pow_lt_one_of_lt hq (by decide : 16 ≠ 0)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq8)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq5))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq8 hq3))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq16 hq2))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq16 hq14))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)

end AnalyticIdentities

end QCalculus
