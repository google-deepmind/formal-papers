module

public import PaperLib.Analysis.QCalculus.QBinomial
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.ClassicalBaileyPairs
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Analytic Rogers--Ramanujan Identities and $q$-Series Foundations

Analytic $q$-series theory for the Rogers--Ramanujan identities over complete normed fields:

1. **Mod-$m$ $q$-Pochhammer splitting (`PaperLib.QCalculus`)**: finite and infinite base-$q^m$
   product splittings `PaperLib.QCalculus.qPochhammer_mul_eq_prod_range`,
   `PaperLib.QCalculus.qPochhammerInf_eq_prod_range`, and the five-fold Euler product splitting
   `PaperLib.QCalculus.qPochhammerInf_self_eq_prod_five`.
2. **Analytic Rogers--Ramanujan Identities I & II (`PaperLib.RogersRamanujan`)**:
   `PaperLib.RogersRamanujan.summable_first`, `PaperLib.RogersRamanujan.hasSum_first`,
   `PaperLib.RogersRamanujan.tsum_first`, `PaperLib.RogersRamanujan.summable_second`,
   `PaperLib.RogersRamanujan.hasSum_second`, and `PaperLib.RogersRamanujan.tsum_second` over every
   complete normed field `𝕜` for `‖q‖ < 1`, proved via `QCalculus.tsum_weak_bailey_lemma` applied
   to Euler's and Slater's pentagonal Bailey pairs and Jacobi's triple product identity.
3. **Finite and analytic $q$-binomial partition sums (`PaperLib.QCalculus`)**:
   `PaperLib.QCalculus.sum_mono_tuple_pow_eq_qBinom`,
   `PaperLib.QCalculus.summable_mono_ge_tuple_pow`,
   `PaperLib.QCalculus.hasSum_mono_ge_tuple_pow`, `PaperLib.QCalculus.tsum_mono_ge_tuple_pow`,
   `PaperLib.QCalculus.summable_qBinom_add_mul_pow`,
   `PaperLib.QCalculus.hasSum_qBinom_add_mul_pow`, and
   `PaperLib.QCalculus.tsum_qBinom_add_mul_pow`.
4. **Power-series coefficient uniqueness and infinite $q$-Pochhammer derivative**:
   `PaperLib.RogersRamanujan.eq_of_tsum_pow_eq_on_ball`,
   `PaperLib.QCalculus.summable_mul_pow_div_one_sub`, and
   `PaperLib.QCalculus.hasDerivAt_inv_qPochhammerInf_mul_one`, together with real non-vacuity
   examples at `q = 1 / 2`.

## Main declarations

* `PaperLib.QCalculus.qPochhammer_mul_eq_prod_range`,
  `PaperLib.QCalculus.qPochhammerInf_eq_prod_range`,
  `PaperLib.QCalculus.qPochhammerInf_self_eq_prod_five`.
* `PaperLib.RogersRamanujan.summable_first`, `PaperLib.RogersRamanujan.hasSum_first`,
  `PaperLib.RogersRamanujan.tsum_first`, `PaperLib.RogersRamanujan.summable_second`,
  `PaperLib.RogersRamanujan.hasSum_second`, `PaperLib.RogersRamanujan.tsum_second`.
* `PaperLib.QCalculus.sum_mono_tuple_pow_eq_qBinom`,
  `PaperLib.QCalculus.summable_mono_ge_tuple_pow`,
  `PaperLib.QCalculus.hasSum_mono_ge_tuple_pow`, `PaperLib.QCalculus.tsum_mono_ge_tuple_pow`,
  `PaperLib.QCalculus.summable_qBinom_add_mul_pow`,
  `PaperLib.QCalculus.hasSum_qBinom_add_mul_pow`,
  `PaperLib.QCalculus.tsum_qBinom_add_mul_pow`.
* `PaperLib.RogersRamanujan.eq_of_tsum_pow_eq_on_ball`,
  `PaperLib.QCalculus.summable_mul_pow_div_one_sub`,
  `PaperLib.QCalculus.hasDerivAt_inv_qPochhammerInf_mul_one`.

## References

* L. J. Rogers, *Second Memoir on the Expansion of certain Infinite Products*, Proc. London Math.
  Soc. **s1-25** (1893), 318–343, `doi:10.1112/plms/s1-25.1.318`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Cambridge University Press,
  2004, `doi:10.1017/cbo9780511526251`.
* D. M. Bressoud, *An easy proof of the Rogers--Ramanujan identities*, J. Number Theory **16**
  (1983), 235–241, `doi:10.1016/0022-314x(83)90043-4`.
* Cristina Ballantine, Amanda Folsom, *On the number of parts in all partitions enumerated by
  the Rogers-Ramanujan identities*, arXiv:2303.03330 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.QCalculus

/-! ### Mod-$m$ $q$-Pochhammer Splitting -/

section ModMSplitting

/-- Finite mod-$m$ $q$-Pochhammer base splitting: for any `a q : R` in a commutative ring `R` and
`m k : ℕ`, `(a; q)_{m k} = ∏_{r = 0}^{m - 1} (a q^r; q^m)_k`. -/
theorem qPochhammer_mul_eq_prod_range {R : Type*} [CommRing R] (a q : R) (m k : ℕ) :
    TauCeti.qPochhammer a q (m * k) =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, TauCeti.qPochhammer_add, ih, TauCeti.qPochhammer_def,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [TauCeti.qPochhammer_succ, mul_assoc a (q ^ r) ((q ^ m) ^ k), ← pow_mul, ← pow_add,
      add_comm r (m * k), pow_add, ← mul_assoc]

private lemma tendsto_mul_atTop {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun k : ℕ ↦ m * k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left m h)
    fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hm⟩

/-- Infinite mod-$m$ $q$-Pochhammer base splitting: over any complete normed field `𝕜`, if
`‖q‖ < 1` and `0 < m`, then `(a; q)_∞ = ∏_{r = 0}^{m - 1} (a q^r; q^m)_∞`. -/
theorem qPochhammerInf_eq_prod_range {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) (hm : 0 < m) :
    TauCeti.qPochhammerInf a q =
      ∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  have hlim_lhs := (TauCeti.tendsto_qPochhammer hq a).comp (tendsto_mul_atTop hm)
  have hlim_rhs :
      Filter.Tendsto
        (fun k : ℕ ↦ ∏ r ∈ Finset.range m, TauCeti.qPochhammer (a * q ^ r) (q ^ m) k)
        Filter.atTop
        (nhds (∏ r ∈ Finset.range m, TauCeti.qPochhammerInf (a * q ^ r) (q ^ m))) :=
    tendsto_finsetProd (Finset.range m) fun r _ ↦ TauCeti.tendsto_qPochhammer hqm (a * q ^ r)
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr fun k ↦ (qPochhammer_mul_eq_prod_range a q m k).symm)

/-- Five-fold mod-$5$ splitting of Euler's infinite $q$-Pochhammer symbol `(q; q)_∞` for `‖q‖ < 1`
over any complete normed field `𝕜`. -/
theorem qPochhammerInf_self_eq_prod_five {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q =
      TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) *
        TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
  have h := qPochhammerInf_eq_prod_range q hq 5 (by decide)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at h
  rw [show q * q ^ 0 = q by ring, show q * q ^ 1 = q ^ 2 by ring,
    show q * q ^ 2 = q ^ 3 by ring, show q * q ^ 3 = q ^ 4 by ring,
    show q * q ^ 4 = q ^ 5 by ring] at h
  exact h

end ModMSplitting

end PaperLib.QCalculus

namespace PaperLib.RogersRamanujan

open _root_.QCalculus

/-! ### Analytic Rogers--Ramanujan Identities I & II -/

section AnalyticIdentities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_pos {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

omit [CompleteSpace 𝕜] in
private lemma summable_eulerPentagonalAlpha_bound {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖QCalculus.eulerPentagonalAlpha q r‖ * ‖(1 : 𝕜)‖ ^ r * ‖q‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 : ℝ))
  cases r with
  | zero => simp
  | succ r =>
    rw [QCalculus.eulerPentagonalAlpha_succ, norm_one, one_pow, mul_one, norm_mul, norm_mul,
      norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖1 + q ^ (r + 1)‖ ≤ 2 :=
      (norm_add_le (1 : 𝕜) (q ^ (r + 1))).trans (by
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := r + 1)])
    have hexp_le : r + 1 ≤ (r + 1) * (3 * (r + 1) - 1) / 2 + (r + 1) ^ 2 := by
      have hsq : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
      exact hsq.trans (Nat.le_add_left _ _)
    have hpow : ‖q‖ ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * ‖q‖ ^ ((r + 1) ^ 2) ≤
        ‖q‖ ^ (r + 1) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp_le
    calc ‖q‖ ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * ‖1 + q ^ (r + 1)‖ * ‖q‖ ^ ((r + 1) ^ 2)
        = (‖q‖ ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * ‖q‖ ^ ((r + 1) ^ 2)) *
            ‖1 + q ^ (r + 1)‖ := by ring
      _ ≤ ‖q‖ ^ (r + 1) * 2 := mul_le_mul hpow h1 (norm_nonneg _) (by positivity)
      _ = 2 * ‖q‖ ^ (r + 1) := by ring

omit [CompleteSpace 𝕜] in
private lemma summable_slaterPentagonalAlpha_bound {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖QCalculus.slaterPentagonalAlpha q r‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 / ‖1 - q‖))
  rw [QCalculus.slaterPentagonalAlpha_def, norm_div, norm_mul, norm_mul, norm_pow (-1 : 𝕜),
    norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have h1 : ‖1 - q ^ (2 * r + 1)‖ ≤ 2 :=
    (norm_sub_le (1 : 𝕜) (q ^ (2 * r + 1))).trans (by
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)])
  have hpow1 : ‖q‖ ^ (r * (3 * r + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hpow2 : ‖q‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  calc ‖q‖ ^ (r * (3 * r + 1) / 2) * ‖1 - q ^ (2 * r + 1)‖ / ‖1 - q‖ * ‖q‖ ^ r * ‖q‖ ^ (r ^ 2)
      ≤ 1 * 2 / ‖1 - q‖ * ‖q‖ ^ r * 1 := by gcongr
    _ = 2 / ‖1 - q‖ * ‖q‖ ^ r := by ring

/-- Summability of the series in the first analytic Rogers--Ramanujan identity for `‖q‖ < 1`
over any complete normed field `𝕜`. -/
theorem summable_first {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2) / TauCeti.qPochhammer q q n := by
  have hne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq
  have haq : TauCeti.qPochhammerInf ((1 : 𝕜) * q) q ≠ 0 := by
    simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have h := QCalculus.summable_weak_bailey_lemma_lhs
    (QCalculus.isBaileyPair_eulerPentagonal hne) hq haq (summable_eulerPentagonalAlpha_bound hq)
  exact h.congr fun n ↦ by
    rw [QCalculus.eulerPentagonalBeta_def, one_pow, one_mul, div_eq_mul_inv]

/-- Summability of the series in the second analytic Rogers--Ramanujan identity for `‖q‖ < 1`
over any complete normed field `𝕜`. -/
theorem summable_second {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n := by
  have hne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq
  have hq2 : ‖q * q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg q) hq.le).trans_lt hq
  have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
  have h := QCalculus.summable_weak_bailey_lemma_lhs
    (QCalculus.isBaileyPair_slaterPentagonal hne) hq haq (summable_slaterPentagonalAlpha_bound hq)
  exact h.congr fun n ↦ by
    rw [QCalculus.slaterPentagonalBeta_def, pow_add, mul_comm (q ^ (n ^ 2)) (q ^ n),
      div_eq_mul_inv]

private def intEquivNatSumNat : ℤ ≃ ℕ ⊕ ℕ where
  toFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  invFun
    | Sum.inl n => Int.ofNat n
    | Sum.inr n => Int.negSucc n
  left_inv k := by cases k <;> rfl
  right_inv x := by cases x <;> rfl

private lemma tsum_int_split_zero {f : ℤ → 𝕜} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (∑' k : ℤ, f k) = f 0 + ∑' n : ℕ, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) := by
  have hfz : Summable f := hf.of_norm
  have hnat : Summable fun n : ℕ ↦ f (n : ℤ) :=
    (summable_int_iff_summable_nat_and_neg.mp hfz).1
  have hnat1 : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    hnat.comp_injective Nat.succ_injective
  have hneg1 : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) :=
    ((summable_int_iff_summable_nat_and_neg.mp hfz).2).comp_injective Nat.succ_injective
  have hsum_equiv : (∑' k : ℤ, f k) =
      (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
    rw [← intEquivNatSumNat.symm.tsum_eq]
    have hs : Summable fun x : ℕ ⊕ ℕ ↦ f (intEquivNatSumNat.symm x) :=
      intEquivNatSumNat.symm.summable_iff.mpr hfz
    exact (hs.comp_injective Sum.inl_injective).tsum_sum (hs.comp_injective Sum.inr_injective)
  rw [hsum_equiv, hnat.tsum_eq_zero_add, add_assoc, ← hnat1.tsum_add hneg1]
  simp

private lemma tsum_int_split_neg_nat {f : ℤ → 𝕜} (hf : Summable fun k : ℤ ↦ ‖f k‖) :
    (∑' k : ℤ, f k) = ∑' n : ℕ, (f (-((n : ℕ) : ℤ)) + f ((n + 1 : ℕ) : ℤ)) := by
  have hfz : Summable f := hf.of_norm
  have hnat1 : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    (summable_int_iff_summable_nat_and_neg.mp hfz).1.comp_injective Nat.succ_injective
  have hneg : Summable fun n : ℕ ↦ f (-((n : ℕ) : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hfz).2
  have hneg1 : Summable fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ)) :=
    hneg.comp_injective Nat.succ_injective
  rw [tsum_int_split_zero hf, hnat1.tsum_add hneg1, hneg.tsum_add hnat1, hneg.tsum_eq_zero_add]
  simp only [Nat.cast_zero, neg_zero]
  ring

private lemma two_mul_tri_pred (r : ℕ) : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd

private lemma two_mul_tri_succ (r : ℕ) : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd

private lemma five_mul_tri_pred_add_two_nat (r : ℕ) :
    5 * (r * (r - 1) / 2) + 2 * r = r ^ 2 + r * (3 * r - 1) / 2 := by
  have hd2 : 2 ∣ r * (3 * r - 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) - 1), by ring⟩
    · refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
      have hsub : 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) := by omega
      rw [hsub]
      ring
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add, mul_left_comm 2 5, two_mul_tri_pred, Nat.mul_add, Nat.mul_div_cancel' hd2]
  cases r with
  | zero => simp
  | succ r =>
    rw [show r + 1 - 1 = r by omega, show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
    ring

private lemma five_mul_tri_pred_sub_two_nat (r : ℕ) :
    (5 : ℤ) * ((-(r : ℤ)) * (-(r : ℤ) - 1) / 2) + 2 * (-(r : ℤ)) =
      ((r ^ 2 + r * (3 * r - 1) / 2 + r : ℕ) : ℤ) := by
  have ht : (-(r : ℤ)) * (-(r : ℤ) - 1) / 2 = ((r * (r + 1) / 2 : ℕ) : ℤ) := by
    have hmul : (-(r : ℤ)) * (-(r : ℤ) - 1) = ((r * (r + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hmul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
  rw [ht]
  have hle : 2 * r ≤ 5 * (r * (r + 1) / 2) := by
    refine Nat.le_of_mul_le_mul_left ?_ two_pos
    rw [mul_left_comm 2 5, two_mul_tri_succ]
    nlinarith
  have hdiff : r * (r + 1) / 2 = r * (r - 1) / 2 + r := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [two_mul_tri_succ, Nat.mul_add 2, two_mul_tri_pred]
    cases r <;> simp; ring
  have hexp : 5 * (r * (r + 1) / 2) - 2 * r = r ^ 2 + r * (3 * r - 1) / 2 + r := by
    have h := five_mul_tri_pred_add_two_nat r
    omega
  omega

private lemma five_mul_tri_pred_sub_one_nat (n : ℕ) :
    (5 : ℤ) * ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) + (-(n : ℤ)) =
      ((n ^ 2 + n + n * (3 * n + 1) / 2 : ℕ) : ℤ) := by
  have ht : (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    have hmul : (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hmul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
  rw [ht]
  have hd2 : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · refine ⟨(2 * k + 1) * (3 * k + 2), ?_⟩
      rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by omega]
      ring
  have hle : n ≤ 5 * (n * (n + 1) / 2) := by
    refine Nat.le_of_mul_le_mul_left ?_ two_pos
    rw [mul_left_comm 2 5, two_mul_tri_succ]
    nlinarith
  have hexp : 5 * (n * (n + 1) / 2) - n = n ^ 2 + n + n * (3 * n + 1) / 2 := by
    refine Nat.eq_of_mul_eq_mul_left two_pos ?_
    rw [Nat.mul_sub_left_distrib, mul_left_comm 2 5, two_mul_tri_succ,
      show 2 * (n ^ 2 + n + n * (3 * n + 1) / 2) =
        2 * (n ^ 2 + n) + 2 * (n * (3 * n + 1) / 2) by ring,
      Nat.mul_div_cancel' hd2,
      show 5 * (n * (n + 1)) = 2 * n + (2 * (n ^ 2 + n) + n * (3 * n + 1)) by ring,
      Nat.add_sub_cancel_left]
  rw [← hexp, Nat.cast_sub hle]
  push_cast
  ring

private lemma five_mul_tri_pred_add_one_succ (n : ℕ) :
    5 * ((n + 1) * ((n + 1) - 1) / 2) + (n + 1) =
      n ^ 2 + n + n * (3 * n + 1) / 2 + (2 * n + 1) := by
  have hd2 : 2 ∣ n * (3 * n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · refine ⟨(2 * k + 1) * (3 * k + 2), ?_⟩
      rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by omega]
      ring
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add 2, mul_left_comm 2 5, two_mul_tri_pred, show n + 1 - 1 = n by omega,
    show 2 * (n ^ 2 + n + n * (3 * n + 1) / 2 + (2 * n + 1)) =
      2 * (n ^ 2 + n) + 2 * (n * (3 * n + 1) / 2) + 2 * (2 * n + 1) by ring,
    Nat.mul_div_cancel' hd2]
  ring

omit [CompleteSpace 𝕜] in
private lemma neg_one_zpow_neg_nat (n : ℕ) : (-1 : 𝕜) ^ (-(n : ℤ)) = (-1 : 𝕜) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

/-- **First analytic Rogers--Ramanujan identity** (`tsum` form): for `‖q‖ < 1` in any complete
normed field `𝕜`,
`∑' n : ℕ, q ^ (n ^ 2) / (q; q)_n = ((q; q^5)_∞ (q^4; q^5)_∞)⁻¹`. -/
theorem tsum_first {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℕ)]
    · simp
    · intro n hn
      rw [zero_pow (pow_ne_zero 2 hn), zero_div]
  · have hne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq
    have haq : TauCeti.qPochhammerInf ((1 : 𝕜) * q) q ≠ 0 := by
      simpa using TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hbailey := QCalculus.tsum_weak_bailey_lemma
      (QCalculus.isBaileyPair_eulerPentagonal hne) hq haq (summable_eulerPentagonalAlpha_bound hq)
    have hlhs : (∑' n : ℕ, (1 : 𝕜) ^ n * q ^ (n ^ 2) * QCalculus.eulerPentagonalBeta q n) =
        ∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer q q n :=
      tsum_congr fun n ↦ by
        rw [QCalculus.eulerPentagonalBeta_def, one_pow, one_mul, div_eq_mul_inv]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 (pow_ne_zero 2 hq0)
    have h52 : q ^ 5 / q ^ 2 = q ^ 3 := by field_simp [hq0]
    rw [h52] at hjtp
    have hrhs_jtp :
        (∑' n : ℕ, (1 : 𝕜) ^ n * q ^ (n ^ 2) * QCalculus.eulerPentagonalAlpha q n) =
          ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 5) ^ (k * (k - 1) / 2) * (q ^ 2) ^ k := by
      rw [tsum_int_split_zero (QCalculus.summable_norm_jacobi_triple_product hq5
        (pow_ne_zero 2 hq0))]
      have hsumm : Summable fun n : ℕ ↦
          (1 : 𝕜) ^ n * q ^ (n ^ 2) * QCalculus.eulerPentagonalAlpha q n :=
        QCalculus.summable_weak_bailey_lemma_rhs (summable_eulerPentagonalAlpha_bound hq)
      rw [hsumm.tsum_eq_zero_add]
      congr 1
      · simp
      · refine tsum_congr fun n ↦ ?_
        rw [one_pow, one_mul, QCalculus.eulerPentagonalAlpha_succ]
        have he1 : (-1 : 𝕜) ^ ((n + 1 : ℕ) : ℤ) = (-1 : 𝕜) ^ (n + 1) := zpow_natCast _ _
        have he2 : (-1 : 𝕜) ^ (-((n + 1 : ℕ) : ℤ)) = (-1 : 𝕜) ^ (n + 1) :=
          neg_one_zpow_neg_nat (n + 1)
        have hp1 : (q ^ 5) ^ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) *
            (q ^ 2) ^ ((n + 1 : ℕ) : ℤ) =
            q ^ ((n + 1) ^ 2 + (n + 1) * (3 * (n + 1) - 1) / 2) := by
          have ht : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 =
              (((n + 1) * ((n + 1) - 1) / 2 : ℕ) : ℤ) := by
            have hmul : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) =
                (((n + 1) * ((n + 1) - 1) : ℕ) : ℤ) := by
              rw [show (n + 1) - 1 = n by omega]; push_cast; ring
            rw [hmul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
          rw [ht, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, ← pow_add,
            five_mul_tri_pred_add_two_nat (n + 1)]
        have hp2 : (q ^ 5) ^ ((-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2) *
            (q ^ 2) ^ (-((n + 1 : ℕ) : ℤ)) =
            q ^ ((n + 1) ^ 2 + (n + 1) * (3 * (n + 1) - 1) / 2 + (n + 1)) := by
          rw [← zpow_natCast q 5, ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hq0,
            Nat.cast_ofNat, Nat.cast_ofNat, five_mul_tri_pred_sub_two_nat (n + 1), zpow_natCast]
        calc q ^ (n + 1) ^ 2 *
              ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) * (1 + q ^ (n + 1)))
            = (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2 + (n + 1) * (3 * (n + 1) - 1) / 2) +
                (-1 : 𝕜) ^ (n + 1) *
                  q ^ ((n + 1) ^ 2 + (n + 1) * (3 * (n + 1) - 1) / 2 + (n + 1)) := by
              rw [pow_add, pow_add]; ring
          _ = (-1 : 𝕜) ^ ((n + 1 : ℕ) : ℤ) *
                  ((q ^ 5) ^ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) *
                    (q ^ 2) ^ ((n + 1 : ℕ) : ℤ)) +
                (-1 : 𝕜) ^ (-((n + 1 : ℕ) : ℤ)) *
                  ((q ^ 5) ^ ((-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2) *
                    (q ^ 2) ^ (-((n + 1 : ℕ) : ℤ))) := by
              rw [he1, he2, hp1, hp2]
          _ = _ := by ring
    rw [← hlhs, hbailey, hrhs_jtp, hjtp, one_mul, QCalculus.qPochhammerInf_self_eq_prod_five hq]
    have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
    have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq two_pos)
    have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq (by decide))
    have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq (by decide))
    have h5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
    field_simp [h1, h2, h3, h4, h5]

/-- **First analytic Rogers--Ramanujan identity** (`HasSum` form) for `‖q‖ < 1` over any complete
normed field `𝕜`. -/
theorem hasSum_first {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2) / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf q (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5))⁻¹ :=
  tsum_first hq ▸ (summable_first hq).hasSum

/-- **Second analytic Rogers--Ramanujan identity** (`tsum` form): for `‖q‖ < 1` in any complete
normed field `𝕜`,
`∑' n : ℕ, q ^ (n ^ 2 + n) / (q; q)_n = ((q^2; q^5)_∞ (q^3; q^5)_∞)⁻¹`. -/
theorem tsum_second {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single (0 : ℕ)]
    · simp
    · intro n hn
      rw [zero_pow (Nat.add_pos_left (pow_pos (Nat.pos_of_ne_zero hn) 2) n).ne', zero_div]
  · have hne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq
    have hq2 : ‖q * q‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg q) hq.le).trans_lt hq
    have haq : TauCeti.qPochhammerInf (q * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2
    have hbailey := QCalculus.tsum_weak_bailey_lemma
      (QCalculus.isBaileyPair_slaterPentagonal hne) hq haq
      (summable_slaterPentagonalAlpha_bound hq)
    have hlhs : (∑' n : ℕ, q ^ n * q ^ (n ^ 2) * QCalculus.slaterPentagonalBeta q n) =
        ∑' n : ℕ, q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n :=
      tsum_congr fun n ↦ by
        rw [QCalculus.slaterPentagonalBeta_def, pow_add, mul_comm (q ^ (n ^ 2)) (q ^ n),
          div_eq_mul_inv]
    have hq5 : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_pos hq (by decide)
    have hjtp := QCalculus.tsum_jacobi_triple_product hq5 hq0
    have h51 : q ^ 5 / q = q ^ 4 := by field_simp [hq0]
    rw [h51] at hjtp
    have h1q : 1 - q ≠ 0 := by simpa using hne 1
    have hrhs_jtp :
        (∑' n : ℕ, q ^ n * q ^ (n ^ 2) * QCalculus.slaterPentagonalAlpha q n) =
          (1 - q)⁻¹ * ∑' k : ℤ, (-1 : 𝕜) ^ k * (q ^ 5) ^ (k * (k - 1) / 2) * q ^ k := by
      rw [tsum_int_split_neg_nat (QCalculus.summable_norm_jacobi_triple_product hq5 hq0),
        ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [QCalculus.slaterPentagonalAlpha_def]
      have he1 : (-1 : 𝕜) ^ (-((n : ℕ) : ℤ)) = (-1 : 𝕜) ^ n := neg_one_zpow_neg_nat n
      have he2 : (-1 : 𝕜) ^ ((n + 1 : ℕ) : ℤ) = (-1 : 𝕜) ^ (n + 1) := zpow_natCast _ _
      have hp1 : (q ^ 5) ^ ((-((n : ℕ) : ℤ)) * (-((n : ℕ) : ℤ) - 1) / 2) * q ^ (-((n : ℕ) : ℤ)) =
          q ^ (n ^ 2 + n + n * (3 * n + 1) / 2) := by
        rw [← zpow_natCast q 5, ← zpow_mul, ← zpow_add₀ hq0, Nat.cast_ofNat,
          five_mul_tri_pred_sub_one_nat n, zpow_natCast]
      have hp2 : (q ^ 5) ^ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) *
          q ^ ((n + 1 : ℕ) : ℤ) =
          q ^ (n ^ 2 + n + n * (3 * n + 1) / 2 + (2 * n + 1)) := by
        have ht : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 =
            (((n + 1) * ((n + 1) - 1) / 2 : ℕ) : ℤ) := by
          have hmul : ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) =
              (((n + 1) * ((n + 1) - 1) : ℕ) : ℤ) := by
            rw [show (n + 1) - 1 = n by omega]; push_cast; ring
          rw [hmul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← Int.natCast_ediv]
        rw [ht, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_add,
          five_mul_tri_pred_add_one_succ n]
      calc q ^ n * q ^ (n ^ 2) *
            ((-1 : 𝕜) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) / (1 - q))
          = (1 - q)⁻¹ * ((-1 : 𝕜) ^ n * q ^ (n ^ 2 + n + n * (3 * n + 1) / 2) +
              (-1 : 𝕜) ^ (n + 1) * q ^ (n ^ 2 + n + n * (3 * n + 1) / 2 + (2 * n + 1))) := by
            rw [← pow_add q n (n ^ 2), add_comm n (n ^ 2), pow_add q _ (2 * n + 1),
              pow_succ (-1 : 𝕜) n]
            field_simp [h1q]
            ring
        _ = (1 - q)⁻¹ * ((-1 : 𝕜) ^ (-((n : ℕ) : ℤ)) *
                ((q ^ 5) ^ ((-((n : ℕ) : ℤ)) * (-((n : ℕ) : ℤ) - 1) / 2) *
                  q ^ (-((n : ℕ) : ℤ))) +
              (-1 : 𝕜) ^ ((n + 1 : ℕ) : ℤ) *
                ((q ^ 5) ^ (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) *
                  q ^ ((n + 1 : ℕ) : ℤ))) := by
            rw [he1, he2, hp1, hp2]
        _ = _ := by ring
    have hshift : TauCeti.qPochhammerInf q q = (1 - q) * TauCeti.qPochhammerInf (q * q) q :=
      TauCeti.qPochhammerInf_eq_mul_shift hq q
    rw [← hlhs, hbailey, hrhs_jtp, hjtp, ← mul_assoc, ← mul_inv,
      mul_comm (TauCeti.qPochhammerInf (q * q) q) (1 - q), ← hshift,
      QCalculus.qPochhammerInf_self_eq_prod_five hq]
    have h1 : TauCeti.qPochhammerInf q (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq
    have h2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq two_pos)
    have h3 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq (by decide))
    have h4 : TauCeti.qPochhammerInf (q ^ 4) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 (norm_pow_lt_one_of_pos hq (by decide))
    have h5 : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
    field_simp [h1, h2, h3, h4, h5]

/-- **Second analytic Rogers--Ramanujan identity** (`HasSum` form) for `‖q‖ < 1` over any complete
normed field `𝕜`. -/
theorem hasSum_second {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2 + n) / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 5))⁻¹ :=
  tsum_second hq ▸ (summable_second hq).hasSum

end AnalyticIdentities

end PaperLib.RogersRamanujan

namespace PaperLib.QCalculus

open _root_.QCalculus _root_.QAnalogue

/-! ### Finite and Analytic $q$-Binomial Partition Sums -/

section QBinomialPartitionSums

private lemma sum_mono_tuple_pow_aux {R : Type*} [CommRing R] (q : R) :
    ∀ N A k : ℕ, A + k = N →
      (∑ f : {f : Fin k → Fin (A + 1) // Monotone f},
          q ^ (∑ i : Fin k, (f.val i : ℕ))) =
        QAnalogue.qBinom q (A + k) k := by
  intro N
  induction N with
  | zero =>
    intro A k hN
    obtain rfl : A = 0 := by omega
    obtain rfl : k = 0 := by omega
    have huniq : Unique {f : Fin 0 → Fin 1 // Monotone f} :=
      { default := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
        uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
    rw [@Fintype.sum_unique _ _ _ _ huniq]
    simp
  | succ N ih =>
    intro A k hN
    cases k with
    | zero =>
      have huniq : Unique {f : Fin 0 → Fin (A + 1) // Monotone f} :=
        { default := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
          uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      rw [@Fintype.sum_unique _ _ _ _ huniq]
      simp
    | succ k =>
      cases A with
      | zero =>
        have huniq : Unique {f : Fin (k + 1) → Fin 1 // Monotone f} :=
          { default := ⟨fun _ ↦ 0, monotone_const⟩
            uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.eq_zero (f i)) }
        rw [@Fintype.sum_unique _ _ _ _ huniq]
        simp [QAnalogue.qBinom_self]
      | succ A =>
        let P0 : {f : Fin (k + 1) → Fin (A + 2) // Monotone f} → Prop :=
          fun f ↦ f.val 0 = 0
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P0]
        have hsum0 :
            (∑ f ∈ Finset.univ.filter P0, q ^ (∑ i : Fin (k + 1), (f.val i : ℕ))) =
              ∑ g : {g : Fin k → Fin (A + 2) // Monotone g},
                q ^ (∑ j : Fin k, (g.val j : ℕ)) := by
          refine Finset.sum_nbij' (fun f ↦ ⟨fun j ↦ f.val j.succ, fun _ _ hij ↦
              f.property (Fin.succ_le_succ_iff.mpr hij)⟩)
            (fun g ↦ ⟨Fin.cons 0 g.val, fun a b hab ↦ by
              cases a using Fin.cases with
              | zero => simp
              | succ a' =>
                cases b using Fin.cases with
                | zero => exact absurd hab (by simp)
                | succ b' => exact g.property (Fin.succ_le_succ_iff.mp hab)⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · intro f hf
            rw [Finset.mem_filter] at hf
            refine Subtype.ext (funext fun i ↦ ?_)
            cases i using Fin.cases with
            | zero => exact hf.2.symm
            | succ j => rfl
          · intro g _; refine Subtype.ext (funext fun j ↦ rfl)
          · intro f hf
            rw [Finset.mem_filter] at hf
            rw [Fin.sum_univ_succ, hf.2]
            simp
        have hsumPos :
            (∑ f ∈ Finset.univ.filter (fun x ↦ ¬ P0 x), q ^ (∑ i : Fin (k + 1), (f.val i : ℕ))) =
              q ^ (k + 1) * ∑ g : {g : Fin (k + 1) → Fin (A + 1) // Monotone g},
                q ^ (∑ i : Fin (k + 1), (g.val i : ℕ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij'
            (fun f ↦ ⟨fun i ↦ ⟨(f.val i : ℕ) - 1, by omega⟩, fun a b hab ↦ by
              change (f.val a : ℕ) - 1 ≤ (f.val b : ℕ) - 1
              exact Nat.sub_le_sub_right (f.property hab) 1⟩)
            (fun g ↦ ⟨fun i ↦ ⟨(g.val i : ℕ) + 1, by omega⟩, fun a b hab ↦ by
              change (g.val a : ℕ) + 1 ≤ (g.val b : ℕ) + 1
              exact Nat.add_le_add_right (g.property hab) 1⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
            have hv := congrArg Fin.val h0
            dsimp at hv
            omega
          · intro f hf
            rw [Finset.mem_filter] at hf
            refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
            have h0 : 0 < (f.val 0 : ℕ) := Nat.pos_of_ne_zero fun h ↦ hf.2 (Fin.ext h)
            have hi : 1 ≤ (f.val i : ℕ) := h0.trans_le (f.property (Fin.zero_le i))
            dsimp; omega
          · intro g _; refine Subtype.ext (funext fun i ↦ Fin.ext rfl)
          · intro f hf
            rw [Finset.mem_filter] at hf
            have h0 : 0 < (f.val 0 : ℕ) := Nat.pos_of_ne_zero fun h ↦ hf.2 (Fin.ext h)
            have hsum_eq : (∑ i : Fin (k + 1), (f.val i : ℕ)) =
                (k + 1) + ∑ i : Fin (k + 1), ((f.val i : ℕ) - 1) := by
              have h1 : ∀ i : Fin (k + 1), (f.val i : ℕ) = 1 + ((f.val i : ℕ) - 1) := fun i ↦ by
                have hi : 1 ≤ (f.val i : ℕ) := h0.trans_le (f.property (Fin.zero_le i))
                omega
              calc (∑ i : Fin (k + 1), (f.val i : ℕ))
                  = ∑ i : Fin (k + 1), (1 + ((f.val i : ℕ) - 1)) :=
                    Finset.sum_congr rfl fun i _ ↦ h1 i
                _ = (∑ _i : Fin (k + 1), 1) + ∑ i : Fin (k + 1), ((f.val i : ℕ) - 1) :=
                    Finset.sum_add_distrib
                _ = (k + 1) + ∑ i : Fin (k + 1), ((f.val i : ℕ) - 1) := by simp
            rw [hsum_eq, pow_add]
        have h1 := ih (A + 1) k (by omega)
        have h2 := ih A (k + 1) (by omega)
        rw [hsum0, hsumPos, h1, h2, show A + 1 + k = A + k + 1 by omega,
          show A + (k + 1) = A + k + 1 by omega, show (A + 1) + (k + 1) = (A + k + 1) + 1 by omega]
        rw [QAnalogue.qBinom_succ_succ q (A + k + 1) k, add_comm]

/-- Finite $q$-binomial partition sum over weakly increasing tuples in `{0, ..., A}^k` over any
commutative ring `R`:
`∑_{0 ≤ f₀ ≤ ... ≤ f_{k-1} ≤ A} q^{∑ f_i} = \binom{A + k}{k}_q`. -/
theorem sum_mono_tuple_pow_eq_qBinom {R : Type*} [CommRing R] (q : R) (A k : ℕ) :
    (∑ f : {f : Fin k → Fin (A + 1) // Monotone f},
        q ^ (∑ i : Fin k, (f.val i : ℕ))) =
      QAnalogue.qBinom q (A + k) k :=
  sum_mono_tuple_pow_aux q (A + k) A k rfl

private def monoGeShiftEquiv (A k : ℕ) :
    {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i} ≃ {g : Fin k → ℕ // Monotone g} where
  toFun f := ⟨fun i ↦ f.val i - A, fun _ _ hab ↦ Nat.sub_le_sub_right (f.property.1 hab) A⟩
  invFun g := ⟨fun i ↦ A + g.val i, fun _ _ hab ↦ Nat.add_le_add_left (g.property hab) A,
    fun _ ↦ Nat.le_add_right A _⟩
  left_inv f := Subtype.ext (funext fun i ↦ Nat.add_sub_of_le (f.property.2 i))
  right_inv g := Subtype.ext (funext fun i ↦ Nat.add_sub_cancel_left A (g.val i))

private lemma sum_monoGeShiftEquiv {A k : ℕ}
    (f : {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i}) :
    (∑ i : Fin k, f.val i) = A * k + ∑ i : Fin k, (monoGeShiftEquiv A k f).val i := by
  have h1 : ∀ i : Fin k, f.val i = A + (f.val i - A) :=
      fun i ↦ (Nat.add_sub_of_le (f.property.2 i)).symm
  calc (∑ i : Fin k, f.val i)
      = ∑ i : Fin k, (A + (f.val i - A)) := Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = (∑ _i : Fin k, A) + ∑ i : Fin k, (f.val i - A) := Finset.sum_add_distrib
    _ = A * k + ∑ i : Fin k, (monoGeShiftEquiv A k f).val i := by
        simp [monoGeShiftEquiv, mul_comm]

private def monoDiffEquiv (k : ℕ) : {g : Fin k → ℕ // Monotone g} ≃ (Fin k → ℕ) where
  toFun g i := if i.val = 0 then g.val i else g.val i - g.val ⟨i.val - 1, by omega⟩
  invFun d :=
    ⟨fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ≤ i), d j, fun a b hab ↦
      Finset.sum_le_sum_of_subset fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans hab⟩⟩
  left_inv g := by
    ext i
    have hrec : ∀ m (hm : m < k),
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨m, hm⟩),
          if j.val = 0 then g.val j else g.val j - g.val ⟨j.val - 1, by omega⟩) =
              g.val ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hflt : Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.le_def]
          omega
        rw [hflt, Finset.sum_singleton]
        simp
      | succ m ih =>
        intro hm
        have hm' : m < k := by omega
        have hflt : Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨m + 1, hm⟩) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨m, hm'⟩)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            Fin.le_def]
          omega
        have hnot : (⟨m + 1, hm⟩ : Fin k) ∉
            Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨m, hm'⟩) := by
          simp [Fin.le_def]
        rw [hflt, Finset.sum_insert hnot, ih hm']
        have hif : (if ((⟨m + 1, hm⟩ : Fin k).val = 0) then g.val ⟨m + 1, hm⟩ else
            g.val ⟨m + 1, hm⟩ - g.val ⟨(m + 1) - 1, by omega⟩) =
            g.val ⟨m + 1, hm⟩ - g.val ⟨m, hm'⟩ := by simp
        rw [hif]
        have hle : g.val ⟨m, hm'⟩ ≤ g.val ⟨m + 1, hm⟩ := g.property (by simp [Fin.le_def])
        omega
    exact hrec i.val i.isLt
  right_inv d := by
    ext i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hflt : Finset.univ.filter (fun j : Fin k ↦ j ≤ i) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.le_def]
        omega
      simp [hi0, hflt]
    · have hne : i.val ≠ 0 := hipos.ne'
      have hi' : i.val - 1 < k := by omega
      have hflt : Finset.univ.filter (fun j : Fin k ↦ j ≤ i) =
          insert i (Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨i.val - 1, hi'⟩)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          Fin.le_def]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k ↦ j ≤ ⟨i.val - 1, hi'⟩) := by
        simp [Fin.le_def]; omega
      dsimp
      rw [ite_eq_right hne, hflt, Finset.sum_insert hnot, Nat.add_sub_cancel_right]

private lemma sum_monoDiffEquiv_symm (k : ℕ) (d : Fin k → ℕ) :
    (∑ i : Fin k, ((monoDiffEquiv k).symm d).val i) = ∑ j : Fin k, (k - j.val) * d j := by
  dsimp only [monoDiffEquiv, Equiv.coe_fn_symm_mk]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Finset.card_range (k - j.val)]
  congr 1
  refine Finset.card_bij (fun (i : Fin k) _ ↦ i.val - j.val) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_filter] at hi₁ hi₂
    have _h1 : j.val ≤ i₁.val := Fin.le_def.mp hi₁.2
    have _h2 : j.val ≤ i₂.val := Fin.le_def.mp hi₂.2
    exact Fin.ext (by omega)
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨⟨j.val + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]⟩,
      by simp⟩

private lemma summable_pi_prod_nonneg' {l : ℕ} {f : Fin l → ℕ → ℝ}
    (hnn : ∀ i m, 0 ≤ f i m) (hf : ∀ i, Summable (f i)) :
    Summable fun d : Fin l → ℕ ↦ ∏ i : Fin l, f i (d i) := by
  induction l with
  | zero => exact (hasSum_fintype _).summable
  | succ l ih =>
    let e : ℕ × (Fin l → ℕ) ≃ (Fin (l + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, Fin.tail v)
        left_inv := fun _ ↦ Prod.ext rfl (by ext _; rfl)
        right_inv := fun v ↦ Fin.cons_self_tail v }
    refine e.summable_iff.mp (((hf 0).mul_of_nonneg
      (ih (fun j m ↦ hnn j.succ m) (fun j ↦ hf j.succ)) (hnn 0)
      (fun v ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (v j))).congr fun p ↦ ?_)
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp

/-- Summability of the infinite $q$-binomial partition sum over monotone tuples bounded below by
`A` in any complete normed field `𝕜` with `‖q‖ < 1`. -/
theorem summable_mono_ge_tuple_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (A k : ℕ) :
    Summable fun f : {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i} ↦
      q ^ (∑ i : Fin k, f.val i) := by
  let e := (monoGeShiftEquiv A k).trans (monoDiffEquiv k)
  refine (e.symm.summable_iff).mp ?_
  have hnorm : Summable fun d : Fin k → ℕ ↦
      ‖q ^ (A * k) * ∏ j : Fin k, (q ^ (k - j.val)) ^ d j‖ := by
    refine (summable_pi_prod_nonneg' (f := fun j : Fin k ↦ fun m : ℕ ↦ (‖q‖ ^ (k - j.val)) ^ m)
      (fun _ _ ↦ by positivity) (fun j ↦ ?_)).mul_left ‖q ^ (A * k)‖ |>.congr fun d ↦ ?_
    · refine summable_geometric_of_lt_one (by positivity) ?_
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    · rw [norm_mul, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_pow, norm_pow]
  refine hnorm.of_norm.congr fun d ↦ ?_
  have hd : e.symm d = (monoGeShiftEquiv A k).symm ((monoDiffEquiv k).symm d) := rfl
  simp only [Function.comp_apply]
  rw [hd, sum_monoGeShiftEquiv]
  simp only [Equiv.apply_symm_apply, sum_monoDiffEquiv_symm, pow_add, pow_mul]
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Infinite $q$-binomial partition sum (`tsum` form) over monotone tuples bounded below by `A` in
any complete normed field `𝕜` with `‖q‖ < 1`:
`∑' (f : {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i}), q ^ (∑ i, f.1 i) = q ^ (A * k) / (q; q)_k`.
-/
theorem tsum_mono_ge_tuple_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (A k : ℕ) :
    (∑' f : {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i}, q ^ (∑ i : Fin k, f.val i)) =
      q ^ (A * k) / TauCeti.qPochhammer q q k := by
  let e := (monoGeShiftEquiv A k).trans (monoDiffEquiv k)
  rw [← e.symm.tsum_eq]
  have heq : (∑' d : Fin k → ℕ, q ^ (∑ i : Fin k, (e.symm d).val i)) =
      q ^ (A * k) * ∑' d : Fin k → ℕ, ∏ j : Fin k, (q ^ (k - j.val)) ^ d j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    have hd : e.symm d = (monoGeShiftEquiv A k).symm ((monoDiffEquiv k).symm d) := rfl
    rw [hd, sum_monoGeShiftEquiv]
    simp only [Equiv.apply_symm_apply, sum_monoDiffEquiv_symm, pow_add, pow_mul]
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  change (∑' d : Fin k → ℕ, q ^ (∑ i : Fin k, (e.symm d).val i)) =
    q ^ (A * k) / TauCeti.qPochhammer q q k
  rw [heq, QCalculus.tsum_pi_prod (f := fun j : Fin k ↦ fun m : ℕ ↦ (q ^ (k - j.val)) ^ m)]
  · have hgeom : ∀ j : Fin k, (∑' m : ℕ, (q ^ (k - j.val)) ^ m) = (1 - q ^ (k - j.val))⁻¹ := by
      intro j
      have hlt : ‖q ^ (k - j.val)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      simpa only [Ring.inverse_eq_inv'] using (hasSum_geometric_of_norm_lt_one hlt).tsum_eq
    simp_rw [hgeom, Finset.prod_inv_distrib, ← div_eq_mul_inv]
    congr 1
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_bij (fun (j : Fin k) _ ↦ k - 1 - j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (by omega)
    · intro j₁ _ j₂ _ heq
      have := j₁.isLt; have := j₂.isLt
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_range] at hr
      exact ⟨⟨k - 1 - r, by omega⟩, Finset.mem_univ _, by change k - 1 - (k - 1 - r) = r; omega⟩
    · intro j _
      have hj : j.val < k := j.isLt
      rw [← pow_succ', show (k - 1 - j.val) + 1 = k - j.val by omega]
  · intro j
    have hlt : ‖q ^ (k - j.val)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt

/-- Infinite $q$-binomial partition sum (`HasSum` form) over monotone tuples bounded below by `A`
in any complete normed field `𝕜` with `‖q‖ < 1`. -/
theorem hasSum_mono_ge_tuple_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (A k : ℕ) :
    HasSum (fun f : {f : Fin k → ℕ // Monotone f ∧ ∀ i, A ≤ f i} ↦ q ^ (∑ i : Fin k, f.val i))
      (q ^ (A * k) / TauCeti.qPochhammer q q k) :=
  tsum_mono_ge_tuple_pow hq A k ▸ (summable_mono_ge_tuple_pow hq A k).hasSum

/-- Summability of the $q$-binomial generating series `∑_{k ≥ 0} qBinom q (A + k) k * t ^ k` for
`‖q‖ < 1` and `‖t‖ < 1` over any complete normed field `𝕜`. -/
theorem summable_qBinom_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (A : ℕ) :
    Summable fun k : ℕ ↦ QAnalogue.qBinom q (A + k) k * t ^ k := by
  refine (QCalculus.summable_qBinomial_term (q ^ (A + 1)) hq ht).congr fun k ↦ ?_
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_left k A),
    Nat.add_sub_cancel, TauCeti.qPochhammer_add q q A k, ← pow_succ' q A]
  have hA : TauCeti.qPochhammer q q A ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq A
  have hk : TauCeti.qPochhammer q q k ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  field_simp [hA, hk]

/-- Shifted $q$-binomial generating series (`HasSum` form): for `‖q‖ < 1` and `‖t‖ < 1` in any
complete normed field `𝕜`,
`HasSum (fun k ↦ qBinom q (A + k) k * t ^ k) (TauCeti.qPochhammer t q (A + 1))⁻¹`. -/
theorem hasSum_qBinom_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (A : ℕ) :
    HasSum (fun k : ℕ ↦ QAnalogue.qBinom q (A + k) k * t ^ k)
      (TauCeti.qPochhammer t q (A + 1))⁻¹ := by
  have h : HasSum (fun k : ℕ ↦ QAnalogue.qBinom q (A + k) k * t ^ k)
      (1 / TauCeti.qPochhammer t q (A + 1)) := by
    refine (QCalculus.hasSum_qBinomial_pow (A + 1) hq ht).congr_fun fun k ↦ ?_
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_left k A),
      Nat.add_sub_cancel, TauCeti.qPochhammer_add q q A k, ← pow_succ' q A]
    have hA : TauCeti.qPochhammer q q A ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq A
    have hk : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    field_simp [hA, hk]
  rwa [one_div] at h

/-- Shifted $q$-binomial generating series (`tsum` form): for `‖q‖ < 1` and `‖t‖ < 1` in any
complete normed field `𝕜`,
`∑' k : ℕ, qBinom q (A + k) k * t ^ k = (TauCeti.qPochhammer t q (A + 1))⁻¹`. -/
theorem tsum_qBinom_add_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (A : ℕ) :
    (∑' k : ℕ, QAnalogue.qBinom q (A + k) k * t ^ k) =
      (TauCeti.qPochhammer t q (A + 1))⁻¹ :=
  (hasSum_qBinom_add_mul_pow hq ht A).tsum_eq

end QBinomialPartitionSums

end PaperLib.QCalculus

namespace PaperLib.RogersRamanujan

/-! ### Power-Series Coefficient Uniqueness -/

/-- Analytic power-series coefficient uniqueness on `ℝ`: if two real power series
`∑' n, a n * q ^ n` and `∑' n, b n * q ^ n` converge and agree on an open ball `|q| < r` with
`0 < r`, then `a n = b n` for every `n : ℕ`. -/
theorem eq_of_tsum_pow_eq_on_ball {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ q : ℝ, |q| < r → Summable fun n : ℕ ↦ a n * q ^ n)
    (hb : ∀ q : ℝ, |q| < r → Summable fun n : ℕ ↦ b n * q ^ n)
    (heq : ∀ q : ℝ, |q| < r → (∑' n : ℕ, a n * q ^ n) = ∑' n : ℕ, b n * q ^ n) :
    ∀ n : ℕ, a n = b n := by
  let s : NNReal := ⟨r / 2, (half_pos hr).le⟩
  have hs_pos : (0 : ℝ) < s := half_pos hr
  have hs_lt : |(s : ℝ)| < r := by
    rw [abs_of_pos hs_pos]
    change r / 2 < r
    linarith
  let pa : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let pb : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hpa_rad : (s : ENNReal) ≤ pa.radius := by
    refine pa.le_radius_of_tendsto (l := 0) ?_
    have ht : Filter.Tendsto (fun n : ℕ ↦ ‖a n * (s : ℝ) ^ n‖) Filter.atTop (nhds 0) := by
      simpa only [norm_zero] using (ha s hs_lt).tendsto_atTop_zero.norm
    refine ht.congr fun n ↦ ?_
    simp only [pa, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_of_nonneg hs_pos.le]
  have hpb_rad : (s : ENNReal) ≤ pb.radius := by
    refine pb.le_radius_of_tendsto (l := 0) ?_
    have ht : Filter.Tendsto (fun n : ℕ ↦ ‖b n * (s : ℝ) ^ n‖) Filter.atTop (nhds 0) := by
      simpa only [norm_zero] using (hb s hs_lt).tendsto_atTop_zero.norm
    refine ht.congr fun n ↦ ?_
    simp only [pb, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_of_nonneg hs_pos.le]
  have hpa_pos : 0 < pa.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hs_pos) hpa_rad
  have hpb_pos : 0 < pb.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hs_pos) hpb_rad
  have hfa := pa.hasFPowerSeriesOnBall hpa_pos
  have hfb := pb.hasFPowerSeriesOnBall hpb_pos
  have hev : pa.sum =ᶠ[nhds (0 : ℝ)] pb.sum := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (ENNReal.coe_pos.mpr hs_pos)] with q hq
    have hq_abs : |q| < r := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe,
        ← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs] at hq
      exact hq.trans (by change r / 2 < r; linarith)
    change (∑' n : ℕ, pa n fun _ ↦ q) = ∑' n : ℕ, pb n fun _ ↦ q
    simp_rw [pa, pb, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact heq q hq_abs
  have hp_eq : pa = pb :=
    hfa.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hfb.hasFPowerSeriesAt hev
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ hp_eq)

end PaperLib.RogersRamanujan

namespace PaperLib.QCalculus

/-! ### Derivative of `(z * a; Q)_∞⁻¹` at `z = 1` -/

section InfiniteQPochhammerDeriv

/-- Summability of the logarithmic-derivative series `∑' n, a * Q ^ n / (1 - a * Q ^ n)` for
`‖Q‖ < 1` and `‖a‖ < 1` in any complete normed field `𝕜`. -/
theorem summable_mul_pow_div_one_sub {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a Q : 𝕜} (hQ : ‖Q‖ < 1) (ha : ‖a‖ < 1) :
    Summable fun n : ℕ ↦ a * Q ^ n / (1 - a * Q ^ n) := by
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (‖a‖ / (1 - ‖a‖))) fun n ↦ ?_
  have hle : 1 - ‖a‖ ≤ ‖1 - a * Q ^ n‖ := by
    have h1 := norm_sub_norm_le (1 : 𝕜) (a * Q ^ n)
    have h2 : ‖a * Q ^ n‖ ≤ ‖a‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg Q) hQ.le)
    rw [norm_one] at h1
    linarith
  rw [norm_div, norm_mul, norm_pow]
  calc ‖a‖ * ‖Q‖ ^ n / ‖1 - a * Q ^ n‖
      ≤ ‖a‖ * ‖Q‖ ^ n / (1 - ‖a‖) :=
        div_le_div_of_nonneg_left (by positivity) h1a hle
    _ = ‖a‖ / (1 - ‖a‖) * ‖Q‖ ^ n := by ring

private lemma hasDerivAt_inv_qPochhammer_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a Q : 𝕜) (N : ℕ) {z : 𝕜} (hz : ∀ k < N, 1 - z * a * Q ^ k ≠ 0) :
    HasDerivAt (fun w : 𝕜 ↦ (TauCeti.qPochhammer (w * a) Q N)⁻¹)
      ((TauCeti.qPochhammer (z * a) Q N)⁻¹ *
        ∑ n ∈ Finset.range N, a * Q ^ n / (1 - z * a * Q ^ n)) z := by
  induction N with
  | zero =>
    simpa only [TauCeti.qPochhammer_zero, inv_one, Finset.range_zero, Finset.sum_empty,
      mul_zero] using hasDerivAt_const z (1 : 𝕜)
  | succ N ih =>
    have hih := ih fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)
    have hN : 1 - z * a * Q ^ N ≠ 0 := hz N (Nat.lt_succ_self N)
    have hlin : HasDerivAt (fun w : 𝕜 ↦ 1 - w * a * Q ^ N) (-(a * Q ^ N)) z := by
      have h1 : HasDerivAt (fun w : 𝕜 ↦ w * (a * Q ^ N)) (1 * (a * Q ^ N)) z :=
        (hasDerivAt_id z).mul_const (a * Q ^ N)
      simpa only [one_mul, mul_assoc] using h1.const_sub 1
    have hinv : HasDerivAt (fun w : 𝕜 ↦ (1 - w * a * Q ^ N)⁻¹)
        (-(-(a * Q ^ N)) / (1 - z * a * Q ^ N) ^ 2) z := hlin.inv hN
    have hmul := hih.mul hinv
    convert hmul using 1
    · funext w
      simp [TauCeti.qPochhammer_succ, mul_comm]
    · rw [TauCeti.qPochhammer_succ, mul_inv, Finset.sum_range_succ]
      field_simp [hN]

private lemma norm_inv_qPochhammer_le_exp_of_bound {𝕜 : Type*} [NormedField 𝕜]
    {w Q : 𝕜} {M : ℝ} (hQ : ‖Q‖ < 1) (hM : M < 1) (hw : ‖w‖ ≤ M) (N : ℕ) :
    ‖(TauCeti.qPochhammer w Q N)⁻¹‖ ≤ Real.exp (M / ((1 - M) * (1 - ‖Q‖))) := by
  have hM_nn : 0 ≤ M := (norm_nonneg w).trans hw
  have h1M : 0 < 1 - M := sub_pos.mpr hM
  have h1Q : 0 < 1 - ‖Q‖ := sub_pos.mpr hQ
  have hfac : ∀ k : ℕ, ‖(1 - w * Q ^ k)⁻¹‖ ≤ Real.exp (M * ‖Q‖ ^ k / (1 - M)) := fun k ↦ by
    have hwk : ‖w * Q ^ k‖ ≤ M * ‖Q‖ ^ k := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg Q) k)
    have hle1 : ‖w * Q ^ k‖ ≤ M :=
      hwk.trans (mul_le_of_le_one_right hM_nn (pow_le_one₀ (norm_nonneg Q) hQ.le))
    have hne : 1 - w * Q ^ k ≠ 0 := fun h ↦ by
      have h1 := norm_sub_norm_le (1 : 𝕜) (w * Q ^ k)
      rw [h, norm_zero, norm_one] at h1
      linarith
    have hden : 1 - M ≤ ‖1 - w * Q ^ k‖ := by
      have h1 := norm_sub_norm_le (1 : 𝕜) (w * Q ^ k)
      rw [norm_one] at h1
      linarith
    have heq : (1 - w * Q ^ k)⁻¹ = 1 + w * Q ^ k / (1 - w * Q ^ k) := by
      field_simp [hne]; ring
    rw [heq]
    calc ‖1 + w * Q ^ k / (1 - w * Q ^ k)‖
        ≤ 1 + ‖w * Q ^ k / (1 - w * Q ^ k)‖ :=
          (norm_add_le (1 : 𝕜) _).trans (by rw [norm_one])
      _ = 1 + ‖w * Q ^ k‖ / ‖1 - w * Q ^ k‖ := by rw [norm_div]
      _ ≤ 1 + M * ‖Q‖ ^ k / (1 - M) := by gcongr
      _ ≤ Real.exp (M * ‖Q‖ ^ k / (1 - M)) := by
          rw [add_comm]; exact Real.add_one_le_exp _
  rw [TauCeti.qPochhammer_def, norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  calc ∏ k ∈ Finset.range N, ‖1 - w * Q ^ k‖⁻¹
      ≤ ∏ k ∈ Finset.range N, Real.exp (M * ‖Q‖ ^ k / (1 - M)) := by
        gcongr with k
        simpa only [norm_inv] using hfac k
    _ = Real.exp (∑ k ∈ Finset.range N, M * ‖Q‖ ^ k / (1 - M)) :=
        (Real.exp_sum (Finset.range N) _).symm
    _ ≤ Real.exp (M / ((1 - M) * (1 - ‖Q‖))) := by
        apply Real.exp_le_exp.mpr
        have hsum_eq : (∑ k ∈ Finset.range N, M * ‖Q‖ ^ k / (1 - M)) =
            (M / (1 - M)) * ∑ k ∈ Finset.range N, ‖Q‖ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hgeom : (∑ k ∈ Finset.range N, ‖Q‖ ^ k) ≤ (1 - ‖Q‖)⁻¹ := by
          rw [← tsum_geometric_of_lt_one (norm_nonneg Q) hQ]
          exact (summable_geometric_of_lt_one (norm_nonneg Q) hQ).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg (norm_nonneg Q) _
        have hMnn : 0 ≤ M / (1 - M) := div_nonneg hM_nn h1M.le
        rw [hsum_eq]
        refine (mul_le_mul_of_nonneg_left hgeom hMnn).trans_eq ?_
        field_simp [h1M.ne', h1Q.ne']

/-- Derivative at `z = 1` of `z ↦ (z * a; Q)_∞⁻¹` over any real or complex complete normed field
`𝕜` (`[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]`): for `‖Q‖ < 1` and
`‖a‖ < 1`, the derivative equals `(a; Q)_∞⁻¹ * ∑' n : ℕ, a * Q ^ n / (1 - a * Q ^ n)`. -/
theorem hasDerivAt_inv_qPochhammerInf_mul_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] {a Q : 𝕜} (hQ : ‖Q‖ < 1) (ha : ‖a‖ < 1) :
    HasDerivAt (fun z : 𝕜 ↦ (TauCeti.qPochhammerInf (z * a) Q)⁻¹)
      ((TauCeti.qPochhammerInf a Q)⁻¹ * ∑' n : ℕ, a * Q ^ n / (1 - a * Q ^ n)) 1 := by
  let M : ℝ := (1 + ‖a‖) / 2
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hM_lt : M < 1 := by dsimp [M]; linarith
  have h1M : 0 < 1 - M := sub_pos.mpr hM_lt
  let r : ℝ := (1 - ‖a‖) / (2 * (‖a‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  let s : Set 𝕜 := Metric.ball (1 : 𝕜) r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_one : (1 : 𝕜) ∈ s := Metric.mem_ball_self hr
  have hza_le : ∀ z ∈ s, ‖z * a‖ ≤ M := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_le : ‖z‖ ≤ r + 1 := by
      have h1 := norm_le_norm_sub_add z (1 : 𝕜)
      rw [norm_one] at h1
      linarith
    have h_aux : r * ‖a‖ ≤ (1 - ‖a‖) / 2 := by
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg a]
    rw [norm_mul]
    calc ‖z‖ * ‖a‖ ≤ (r + 1) * ‖a‖ := mul_le_mul_of_nonneg_right hz_le (norm_nonneg a)
      _ = ‖a‖ + r * ‖a‖ := by ring
      _ ≤ ‖a‖ + (1 - ‖a‖) / 2 := by linarith
      _ = M := by dsimp [M]; ring
  have hza_lt : ∀ z ∈ s, ‖z * a‖ < 1 := fun z hz ↦ (hza_le z hz).trans_lt hM_lt
  have hne_fac : ∀ z ∈ s, ∀ n : ℕ, 1 - z * a * Q ^ n ≠ 0 := fun z hz n h ↦ by
    have h1 := norm_sub_norm_le (1 : 𝕜) (z * a * Q ^ n)
    have h2 : ‖z * a * Q ^ n‖ ≤ M := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans
        (hza_le z hz)
    rw [h, norm_zero, norm_one] at h1
    linarith
  let C : ℝ := Real.exp (M / ((1 - M) * (1 - ‖Q‖)))
  have hC_pos : 0 < C := Real.exp_pos _
  let f : ℕ → 𝕜 → 𝕜 := fun N z ↦ (TauCeti.qPochhammer (z * a) Q N)⁻¹
  let S : ℕ → 𝕜 → 𝕜 := fun N z ↦ ∑ n ∈ Finset.range N, a * Q ^ n / (1 - z * a * Q ^ n)
  let f' : ℕ → 𝕜 → 𝕜 := fun N z ↦ f N z * S N z
  let g : 𝕜 → 𝕜 := fun z ↦ (TauCeti.qPochhammerInf (z * a) Q)⁻¹
  let Sinf : 𝕜 → 𝕜 := fun z ↦ ∑' n : ℕ, a * Q ^ n / (1 - z * a * Q ^ n)
  let g' : 𝕜 → 𝕜 := fun z ↦ g z * Sinf z
  have hf_bound : ∀ N : ℕ, ∀ z ∈ s, ‖f N z‖ ≤ C := fun N z hz ↦
    norm_inv_qPochhammer_le_exp_of_bound hQ hM_lt (hza_le z hz) N
  have hf_tendsto : ∀ z ∈ s, Filter.Tendsto (fun N : ℕ ↦ f N z) Filter.atTop (nhds (g z)) :=
    fun z hz ↦ (TauCeti.tendsto_qPochhammer hQ (z * a)).inv₀
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (hza_lt z hz))
  have hg_bound : ∀ z ∈ s, ‖g z‖ ≤ C := fun z hz ↦
    le_of_tendsto (hf_tendsto z hz).norm (Filter.Eventually.of_forall fun N ↦ hf_bound N z hz)
  let u₁ : ℕ → ℝ := fun N ↦
    (1 + M) * (Real.exp (‖Q‖ * (M * ‖Q‖ ^ N) / (1 - ‖Q‖)) - 1) + M * ‖Q‖ ^ N
  have hu1_nn : ∀ N : ℕ, 0 ≤ u₁ N := fun N ↦ by
    have hexp : 0 ≤ Real.exp (‖Q‖ * (M * ‖Q‖ ^ N) / (1 - ‖Q‖)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp [u₁]
    positivity
  have hu1_tendsto : Filter.Tendsto u₁ Filter.atTop (nhds 0) := by
    have hqN : Filter.Tendsto (fun N : ℕ ↦ ‖Q‖ ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ
    have hexp : Filter.Tendsto
        (fun N : ℕ ↦ Real.exp (‖Q‖ * (M * ‖Q‖ ^ N) / (1 - ‖Q‖)) - 1)
        Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun N : ℕ ↦ ‖Q‖ * (M * ‖Q‖ ^ N) / (1 - ‖Q‖))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero, zero_div] using
          ((tendsto_const_nhds.mul (tendsto_const_nhds.mul hqN)).div_const (1 - ‖Q‖))
      simpa using ((Real.continuous_exp.tendsto 0).comp harg).sub_const 1
    simpa only [u₁, mul_zero, add_zero] using
      (tendsto_const_nhds.mul hexp).add (tendsto_const_nhds.mul hqN)
  have hfg_bound : ∀ (N : ℕ) (z : 𝕜), z ∈ s → ‖f N z - g z‖ ≤ C * u₁ N := by
    intro N z hz
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ (z * a) N
    have hrem_norm : ‖z * a * Q ^ N‖ ≤ M * ‖Q‖ ^ N := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hza_le z hz) (pow_nonneg (norm_nonneg Q) N)
    have hrem_le_M : ‖z * a * Q ^ N‖ ≤ M :=
      hrem_norm.trans (mul_le_of_le_one_right hM_nn (pow_le_one₀ (norm_nonneg Q) hQ.le))
    have hrem_lt : ‖z * a * Q ^ N‖ < 1 := hrem_le_M.trans_lt hM_lt
    have hrem_ne : TauCeti.qPochhammerInf (z * a * Q ^ N) Q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ hrem_lt
    have hgz_ne : TauCeti.qPochhammerInf (z * a) Q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hQ (hza_lt z hz)
    have hfN_ne : TauCeti.qPochhammer (z * a) Q N ≠ 0 :=
      left_ne_zero_of_mul (hsplit ▸ hgz_ne)
    have hdiff_eq : f N z - g z = g z * (TauCeti.qPochhammerInf (z * a * Q ^ N) Q - 1) := by
      dsimp only [f, g]
      rw [hsplit]
      field_simp [hfN_ne, hrem_ne]
    have hrem_sub : ‖TauCeti.qPochhammerInf (z * a * Q ^ N) Q - 1‖ ≤ u₁ N := by
      rw [TauCeti.qPochhammerInf_def]
      set P := ∏' n : ℕ, (1 - Q ^ (n + 1) * (z * a * Q ^ N))
      set w := z * a * Q ^ N
      have heq : (1 - w) * P - 1 = (1 - w) * (P - 1) - w := by ring
      have h1w : ‖1 - w‖ ≤ 1 + M := (norm_sub_le (1 : 𝕜) w).trans (by
        rw [norm_one]; linarith [hrem_le_M])
      have hP1 : ‖P - 1‖ ≤ Real.exp (‖Q‖ * (M * ‖Q‖ ^ N) / (1 - ‖Q‖)) - 1 := by
        refine (TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hQ w).trans ?_
        gcongr
      rw [heq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add (mul_le_mul h1w hP1 (norm_nonneg _) (by positivity)) hrem_norm
    rw [hdiff_eq, norm_mul]
    exact mul_le_mul (hg_bound z hz) hrem_sub (norm_nonneg _) hC_pos.le
  let CS : ℝ := (‖a‖ / (1 - M)) / (1 - ‖Q‖)
  have hterm_le : ∀ z ∈ s, ∀ n : ℕ, ‖a * Q ^ n / (1 - z * a * Q ^ n)‖ ≤ (‖a‖ / (1 - M)) * ‖Q‖ ^ n :=
    fun z hz n ↦ by
      have hden : 1 - M ≤ ‖1 - z * a * Q ^ n‖ := by
        have h1 := norm_sub_norm_le (1 : 𝕜) (z * a * Q ^ n)
        have h2 : ‖z * a * Q ^ n‖ ≤ M := by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans
            (hza_le z hz)
        rw [norm_one] at h1
        linarith
      rw [norm_div, norm_mul, norm_pow]
      calc ‖a‖ * ‖Q‖ ^ n / ‖1 - z * a * Q ^ n‖
          ≤ ‖a‖ * ‖Q‖ ^ n / (1 - M) := div_le_div_of_nonneg_left (by positivity) h1M hden
        _ = (‖a‖ / (1 - M)) * ‖Q‖ ^ n := by ring
  have hS_norm : ∀ z ∈ s, Summable fun n : ℕ ↦ ‖a * Q ^ n / (1 - z * a * Q ^ n)‖ :=
    fun z hz ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le z hz)
      ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (‖a‖ / (1 - M)))
  have hS_summable : ∀ z ∈ s, Summable fun n : ℕ ↦ a * Q ^ n / (1 - z * a * Q ^ n) :=
    fun z hz ↦ (hS_norm z hz).of_norm
  have hS_bound : ∀ (N : ℕ) (z : 𝕜), z ∈ s → ‖S N z‖ ≤ CS := fun N z hz ↦ by
    dsimp only [S]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖a * Q ^ n / (1 - z * a * Q ^ n)‖
        ≤ ∑ n ∈ Finset.range N, (‖a‖ / (1 - M)) * ‖Q‖ ^ n :=
          Finset.sum_le_sum fun n _ ↦ hterm_le z hz n
      _ = (‖a‖ / (1 - M)) * ∑ n ∈ Finset.range N, ‖Q‖ ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ (‖a‖ / (1 - M)) * (1 - ‖Q‖)⁻¹ := by
          gcongr
          rw [← tsum_geometric_of_lt_one (norm_nonneg Q) hQ]
          exact (summable_geometric_of_lt_one (norm_nonneg Q) hQ).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg (norm_nonneg Q) _
      _ = CS := by dsimp [CS]; ring
  have hS_diff_bound : ∀ (N : ℕ) (z : 𝕜), z ∈ s → ‖S N z - Sinf z‖ ≤ CS * ‖Q‖ ^ N := by
    intro N z hz
    have hsplit := (hS_summable z hz).sum_add_tsum_nat_add N
    have hdiff : S N z - Sinf z = -∑' k : ℕ, a * Q ^ (k + N) / (1 - z * a * Q ^ (k + N)) := by
      dsimp only [S, Sinf]
      rw [← hsplit]
      ring
    have htail_norm : Summable fun k : ℕ ↦ ‖a * Q ^ (k + N) / (1 - z * a * Q ^ (k + N))‖ :=
      (summable_nat_add_iff N).mpr (hS_norm z hz)
    have htail_dom : Summable fun k : ℕ ↦ (‖a‖ / (1 - M) * ‖Q‖ ^ N) * ‖Q‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left _
    rw [hdiff, norm_neg]
    refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
    calc ∑' k : ℕ, ‖a * Q ^ (k + N) / (1 - z * a * Q ^ (k + N))‖
        ≤ ∑' k : ℕ, (‖a‖ / (1 - M) * ‖Q‖ ^ N) * ‖Q‖ ^ k := by
          refine htail_norm.tsum_le_tsum (fun k ↦ ?_) htail_dom
          exact (hterm_le z hz (k + N)).trans_eq (by rw [pow_add]; ring)
      _ = (‖a‖ / (1 - M) * ‖Q‖ ^ N) * (1 - ‖Q‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg Q) hQ]
      _ = CS * ‖Q‖ ^ N := by dsimp [CS]; ring
  have hf'_tendsto : TendstoUniformlyOn f' g' Filter.atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : ∀ᶠ N in Filter.atTop, C * u₁ N * CS < ε / 2 := by
      have hlim : Filter.Tendsto (fun N ↦ C * u₁ N * CS) Filter.atTop (nhds 0) := by
        simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds.mul hu1_tendsto).mul_const CS)
      exact hlim.eventually (gt_mem_nhds (half_pos hε))
    have h2 : ∀ᶠ N in Filter.atTop, C * (CS * ‖Q‖ ^ N) < ε / 2 := by
      have hlim : Filter.Tendsto (fun N ↦ C * (CS * ‖Q‖ ^ N)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ)))
      exact hlim.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [h1, h2] with N hN1 hN2 z hz
    rw [dist_eq_norm, norm_sub_rev]
    have hdecomp : f' N z - g' z = (f N z - g z) * S N z + g z * (S N z - Sinf z) := by
      dsimp only [f', g']; ring
    rw [hdecomp]
    calc ‖(f N z - g z) * S N z + g z * (S N z - Sinf z)‖
        ≤ ‖(f N z - g z) * S N z‖ + ‖g z * (S N z - Sinf z)‖ := norm_add_le _ _
      _ = ‖f N z - g z‖ * ‖S N z‖ + ‖g z‖ * ‖S N z - Sinf z‖ := by rw [norm_mul, norm_mul]
      _ ≤ (C * u₁ N) * CS + C * (CS * ‖Q‖ ^ N) :=
          add_le_add
            (mul_le_mul (hfg_bound N z hz) (hS_bound N z hz) (norm_nonneg _)
              (mul_nonneg hC_pos.le (hu1_nn N)))
            (mul_le_mul (hg_bound z hz) (hS_diff_bound N z hz) (norm_nonneg _) hC_pos.le)
      _ < ε / 2 + ε / 2 := add_lt_add hN1 hN2
      _ = ε := add_halves ε
  have hderiv := hasDerivAt_of_tendstoUniformlyOn hs_open hf'_tendsto
    (Filter.Eventually.of_forall fun N z hz ↦
      hasDerivAt_inv_qPochhammer_mul a Q N fun k _ ↦ hne_fac z hz k)
    hf_tendsto hs_one
  simpa only [g, g', Sinf, one_mul] using hderiv

end InfiniteQPochhammerDeriv

end PaperLib.QCalculus

/-! ### Non-Vacuity Witnesses on `ℝ` at `q = 1 / 2` -/

namespace PaperLib.RogersRamanujan

example :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n) =
      (TauCeti.qPochhammerInf (1 / 2 : ℝ) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 4) ((1 / 2) ^ 5))⁻¹ ∧
      0 < (TauCeti.qPochhammerInf (1 / 2 : ℝ) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 4) ((1 / 2) ^ 5))⁻¹ := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hpos : 0 < ∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 ^ 2) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 0 := by
      simp
    have hle := (summable_first hq).sum_le_tsum {0} fun n _ ↦ by
      have hp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) n
      positivity
    rw [Finset.sum_singleton] at hle
    exact lt_of_lt_of_le h0 hle
  refine ⟨tsum_first hq, ?_⟩
  rwa [← tsum_first hq]

example :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2 + n) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n) =
      (TauCeti.qPochhammerInf ((1 / 2) ^ 2 : ℝ) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 3) ((1 / 2) ^ 5))⁻¹ ∧
      0 < (TauCeti.qPochhammerInf ((1 / 2) ^ 2 : ℝ) ((1 / 2) ^ 5) *
        TauCeti.qPochhammerInf ((1 / 2) ^ 3) ((1 / 2) ^ 5))⁻¹ := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hpos : 0 <
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n ^ 2 + n) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (0 ^ 2 + 0) / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) 0 := by
      simp
    have hle := (summable_second hq).sum_le_tsum {0} fun n _ ↦ by
      have hp := TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) n
      positivity
    rw [Finset.sum_singleton] at hle
    exact lt_of_lt_of_le h0 hle
  refine ⟨tsum_second hq, ?_⟩
  rwa [← tsum_second hq]

end PaperLib.RogersRamanujan

namespace PaperLib.QCalculus

example :
    HasDerivAt (fun z : ℝ ↦ (TauCeti.qPochhammerInf (z * (1 / 2)) (1 / 2))⁻¹)
      ((TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ *
        ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2) ^ n / (1 - (1 / 2 : ℝ) * (1 / 2) ^ n)) 1 ∧
      0 < (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ *
        ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2) ^ n / (1 - (1 / 2 : ℝ) * (1 / 2) ^ n) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hderiv := hasDerivAt_inv_qPochhammerInf_mul_one (𝕜 := ℝ) hq hq
  have hsum := summable_mul_pow_div_one_sub (𝕜 := ℝ) hq hq
  have h0 : (0 : ℝ) < (1 / 2 : ℝ) * (1 / 2) ^ 0 / (1 - (1 / 2 : ℝ) * (1 / 2) ^ 0) := by norm_num
  have hsum_pos : 0 < ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2) ^ n / (1 - (1 / 2 : ℝ) * (1 / 2) ^ n) := by
    have hle := hsum.sum_le_tsum {0} fun n _ ↦ by
      have hlt : (1 / 2 : ℝ) * (1 / 2) ^ n < 1 := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have _hden : 0 < 1 - (1 / 2 : ℝ) * (1 / 2) ^ n := sub_pos.mpr hlt
      positivity
    rw [Finset.sum_singleton] at hle
    exact lt_of_lt_of_le h0 hle
  have hp_pos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
    have hle : 0 ≤ TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hq (1 / 2 : ℝ))
        (Filter.Eventually.of_forall fun m ↦
          (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) m).le)
    exact lt_of_le_of_ne hle (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq).symm
  exact ⟨hderiv, mul_pos (inv_pos.mpr hp_pos) hsum_pos⟩

end PaperLib.QCalculus
