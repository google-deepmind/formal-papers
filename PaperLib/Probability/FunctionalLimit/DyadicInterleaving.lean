module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dyadic Digit Interleaving of the Unit Interval

This module constructs the canonical binary digit interleaving map `MeasureTheory.dyadicSplit`
from `ℝ` into `[0, 1] × [0, 1]` and proves that it is Borel measurable and pushes forward
Lebesgue measure on `(0, 1)` to the product Lebesgue measure on `(0, 1) × [0, 1)`.

For `t ∈ [0, 1)`, writing `t = ∑_{k ≥ 0} b_k(t) 2^{-(k + 1)}` with `b_k(t) = ⌊2^{k + 1} t⌋ mod 2`,
the coordinates of `dyadicSplit t = (u, v)` are formed from the even- and odd-indexed digits:
`u = ∑_{k ≥ 0} b_{2k}(t) 2^{-(k + 1)}` and `v = ∑_{k ≥ 0} b_{2k + 1}(t) 2^{-(k + 1)}`.

## Main declarations

* `MeasureTheory.dyadicSplit`: binary digit interleaving map `ℝ → ℝ × ℝ`.
* `MeasureTheory.dyadicSplit_mem_Icc`: image containment
  `dyadicSplit t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1`.
* `MeasureTheory.measurable_dyadicSplit`: Borel measurability of `dyadicSplit`.
* `MeasureTheory.map_dyadicSplit_volume_Ioo`: pushforward identity
  `(volume.restrict (Set.Ioo (0 : ℝ) 1)).map dyadicSplit =
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))`.

## References

* Francesco Tornabene, Marco Veneroni, Giuseppe Savaré, *Generalized Wasserstein Barycenters*,
  arXiv:2411.06838 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private noncomputable def dyadicBit (k : ℕ) (t : ℝ) : ℝ :=
  if Int.fract (2 ^ k * t) < 1 / 2 then 0 else 1

private lemma measurable_dyadicBit (k : ℕ) : Measurable (dyadicBit k) :=
  Measurable.ite
    (measurableSet_lt (measurable_fract.comp (measurable_const.mul measurable_id)) measurable_const)
    measurable_const measurable_const

private lemma dyadicBit_nonneg (k : ℕ) (t : ℝ) : 0 ≤ dyadicBit k t := by
  unfold dyadicBit; split_ifs <;> norm_num

private lemma dyadicBit_le_one (k : ℕ) (t : ℝ) : dyadicBit k t ≤ 1 := by
  unfold dyadicBit; split_ifs <;> norm_num

private lemma dyadicBit_eq_natFloor_mod_two {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    dyadicBit k t = ((⌊2 ^ (k + 1) * t⌋₊ % 2 : ℕ) : ℝ) := by
  have hx : 0 ≤ 2 ^ k * t := by positivity
  set n : ℕ := ⌊2 ^ k * t⌋₊
  have hfract : Int.fract (2 ^ k * t) = 2 ^ k * t - n := by
    rw [Int.fract, Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one _⟩,
      Int.cast_natCast]
    push_cast; rfl
  have h2 : 2 ^ (k + 1) * t = 2 * (n : ℝ) + 2 * Int.fract (2 ^ k * t) := by
    rw [hfract, pow_succ]; ring
  unfold dyadicBit; split_ifs with hlt
  · have hf : ⌊2 ^ (k + 1) * t⌋₊ = 2 * n := by
      rw [Nat.floor_eq_iff (by positivity)]
      have := Int.fract_nonneg (2 ^ k * t); push_cast; constructor <;> linarith
    simp [hf]
  · push Not at hlt
    have hf : ⌊2 ^ (k + 1) * t⌋₊ = 2 * n + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      have := Int.fract_lt_one (2 ^ k * t); push_cast; constructor <;> linarith
    simp [hf]

private lemma natFloor_two_pow_div_two_pow {k N : ℕ} (hk : k < N) {t : ℝ} (ht : 0 ≤ t) :
    ⌊2 ^ (k + 1) * t⌋₊ = ⌊2 ^ N * t⌋₊ / 2 ^ (N - 1 - k) := by
  have hpow : (2 : ℝ) ^ N * t = (2 : ℝ) ^ (N - 1 - k) * ((2 : ℝ) ^ (k + 1) * t) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  set m : ℕ := ⌊2 ^ (k + 1) * t⌋₊
  have hm1 : (m : ℝ) ≤ 2 ^ (k + 1) * t := Nat.floor_le (by positivity)
  have hm2 : 2 ^ (k + 1) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - 1 - k) := by positivity
  refine (le_antisymm ?_ ?_).symm
  · refine Nat.le_of_lt_succ ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.floor_lt (by positivity), hpow]
    push_cast; nlinarith
  · rw [Nat.le_div_iff_mul_le (by positivity), Nat.le_floor_iff (by positivity), hpow]
    push_cast; nlinarith

private noncomputable def dyadicSubseq (off : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, dyadicBit (2 * k + off) t * (1 / 2 : ℝ) ^ (k + 1)

private lemma summable_dyadicSubseq (off : ℕ) (t : ℝ) :
    Summable fun k : ℕ ↦ dyadicBit (2 * k + off) t * (1 / 2 : ℝ) ^ (k + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (dyadicBit_nonneg _ _) (by positivity))
    (fun k ↦ by
      calc dyadicBit (2 * k + off) t * (1 / 2 : ℝ) ^ (k + 1)
          ≤ 1 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
            gcongr; exacts [dyadicBit_le_one _ _, (pow_succ' _ _).le]
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := one_mul _)
    (summable_geometric_two.mul_left _)

private lemma measurable_dyadicSubseq (off : ℕ) : Measurable (dyadicSubseq off) :=
  measurable_of_tendsto_metrizable
    (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ (measurable_dyadicBit _).mul measurable_const)
    (tendsto_pi_nhds.mpr fun t ↦ (summable_dyadicSubseq off t).hasSum.tendsto_sum_nat)

private lemma dyadicSubseq_nonneg (off : ℕ) (t : ℝ) : 0 ≤ dyadicSubseq off t :=
  tsum_nonneg fun _ ↦ mul_nonneg (dyadicBit_nonneg _ _) (by positivity)

private lemma dyadicSubseq_le_one (off : ℕ) (t : ℝ) : dyadicSubseq off t ≤ 1 := by
  calc dyadicSubseq off t
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
        (summable_dyadicSubseq off t).tsum_le_tsum (fun k ↦ by
          calc dyadicBit (2 * k + off) t * (1 / 2 : ℝ) ^ (k + 1)
              ≤ 1 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
                gcongr; exacts [dyadicBit_le_one _ _, (pow_succ' _ _).le]
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := one_mul _)
          (summable_geometric_two.mul_left _)
    _ = 1 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num

/-- Binary digit interleaving map from `ℝ` into `[0, 1] × [0, 1]`: for `t ∈ [0, 1)`, the two
coordinates are formed from the even- and odd-indexed binary digits of `t`. -/
noncomputable def dyadicSplit (t : ℝ) : ℝ × ℝ := (dyadicSubseq 0 t, dyadicSubseq 1 t)

/-- Every real number `t` is mapped by `dyadicSplit` into `[0, 1] × [0, 1]`. -/
theorem dyadicSplit_mem_Icc (t : ℝ) :
    dyadicSplit t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  ⟨⟨dyadicSubseq_nonneg 0 t, dyadicSubseq_le_one 0 t⟩,
    ⟨dyadicSubseq_nonneg 1 t, dyadicSubseq_le_one 1 t⟩⟩

/-- The binary digit interleaving map `dyadicSplit : ℝ → ℝ × ℝ` is Borel measurable. -/
theorem measurable_dyadicSplit : Measurable dyadicSplit :=
  (measurable_dyadicSubseq 0).prodMk (measurable_dyadicSubseq 1)

private def interleaveBits : (M : ℕ) → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | M + 1, p, q => 4 * interleaveBits M (p / 2) (q / 2) + 2 * (p % 2) + q % 2

private lemma interleaveBits_lt : ∀ {M p q : ℕ}, p < 2 ^ M → q < 2 ^ M →
    interleaveBits M p q < 2 ^ (2 * M)
  | 0, _, _, _, _ => by simp [interleaveBits]
  | M + 1, p, q, hp, hq => by
    have hp' : p / 2 < 2 ^ M := by rw [pow_succ'] at hp; omega
    have hq' : q / 2 < 2 ^ M := by rw [pow_succ'] at hq; omega
    have ih := interleaveBits_lt hp' hq'
    simp only [interleaveBits]
    have hpow : 2 ^ (2 * (M + 1)) = 4 * 2 ^ (2 * M) := by
      rw [show 2 * (M + 1) = 2 * M + 2 by omega, pow_add]; ring
    omega

private lemma interleaveBits_bit : ∀ {M p q k off : ℕ}, off ≤ 1 → k < M →
    (interleaveBits M p q / 2 ^ (2 * M - 1 - (2 * k + off))) % 2 =
      ((if off = 0 then p else q) / 2 ^ (M - 1 - k)) % 2
  | 0, _, _, k, _, _, hk => by omega
  | M + 1, p, q, k, off, hoff, hk => by
    by_cases hkm : k < M
    · have hexp1 : 2 * (M + 1) - 1 - (2 * k + off) = (2 * M - 1 - (2 * k + off)) + 2 := by omega
      have hexp2 : (M + 1) - 1 - k = (M - 1 - k) + 1 := by omega
      have hpow1 : 2 ^ (2 * (M + 1) - 1 - (2 * k + off)) =
          2 ^ (2 * M - 1 - (2 * k + off)) * 4 := by rw [hexp1, pow_add]; norm_num
      have hpow2 : 2 ^ ((M + 1) - 1 - k) = 2 ^ (M - 1 - k) * 2 := by rw [hexp2, pow_add]; norm_num
      have hdiv1 : interleaveBits (M + 1) p q / 4 = interleaveBits M (p / 2) (q / 2) := by
        simp only [interleaveBits]; omega
      rw [hpow1, mul_comm _ 4, ← Nat.div_div_eq_div_mul, hdiv1,
        hpow2, mul_comm _ 2, ← Nat.div_div_eq_div_mul, interleaveBits_bit hoff hkm]
      split_ifs <;> rfl
    · have hkeq : k = M := by omega
      subst k
      have hexp2 : (M + 1) - 1 - M = 0 := by omega
      rw [hexp2, pow_zero, Nat.div_one]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
      · have hexp1 : 2 * (M + 1) - 1 - (2 * M + 0) = 1 := by omega
        rw [hexp1, pow_one]; simp only [interleaveBits, ite_true]; omega
      · have hexp1 : 2 * (M + 1) - 1 - (2 * M + 1) = 0 := by omega
        rw [hexp1, pow_zero, Nat.div_one]; simp only [interleaveBits, one_ne_zero, ite_false]; omega

private lemma sum_nat_div_two_pow_mod_two : ∀ {M p : ℕ}, p < 2 ^ M →
    (∑ k ∈ Finset.range M, (((p / 2 ^ (M - 1 - k)) % 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
      (p : ℝ) / 2 ^ M
  | 0, p, hp => by simp at hp; simp [hp]
  | M + 1, p, hp => by
    rw [Finset.sum_range_succ]
    have hp' : p / 2 < 2 ^ M := by rw [pow_succ'] at hp; omega
    have hsplit : (∑ k ∈ Finset.range M,
        (((p / 2 ^ (M + 1 - 1 - k)) % 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) =
        (∑ k ∈ Finset.range M,
          ((((p / 2) / 2 ^ (M - 1 - k)) % 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < M := Finset.mem_range.mp hk
      have hexp : M + 1 - 1 - k = (M - 1 - k) + 1 := by omega
      rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_right_comm]
    rw [hsplit, sum_nat_div_two_pow_mod_two (M := M) hp']
    have hlast : M + 1 - 1 - M = 0 := by omega
    rw [hlast, pow_zero, Nat.div_one]
    have hp_decomp : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + ((p % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod p 2).symm
    rw [hp_decomp, pow_succ, one_div_pow]; field_simp; ring

private noncomputable def dyadicIco (N r : ℕ) : Set ℝ :=
  Set.Ico ((r : ℝ) / 2 ^ N) (((r : ℝ) + 1) / 2 ^ N)

private lemma pairwise_disjoint_dyadicIco (M : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicIco M)) := by
  intro p q hpq; dsimp [Function.onFun]; rw [Set.disjoint_left]; intro t htp htq
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have h1 : ((p : ℝ) + 1) / 2 ^ M ≤ (q : ℝ) / 2 ^ M := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [htp.2, htq.1]
  · exact hpq rfl
  · have h1 : ((q : ℝ) + 1) / 2 ^ M ≤ (p : ℝ) / 2 ^ M := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [htq.2, htp.1]

private lemma biUnion_dyadicIco_range (M K : ℕ) :
    (⋃ p ∈ Finset.range K, dyadicIco M p) = Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ M) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.range_add_one, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    rw [ih]; ext t; simp only [dyadicIco, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro (⟨hK, hK1⟩ | ⟨h0, hK⟩)
      · exact ⟨le_trans (by positivity) hK, by simpa [Nat.cast_succ] using hK1⟩
      · refine ⟨h0, lt_of_lt_of_le hK ?_⟩
        rw [div_le_div_iff_of_pos_right (by positivity)]; push_cast; linarith
    · rintro ⟨h0, hK1⟩
      by_cases hlt : t < (K : ℝ) / 2 ^ M
      · exact Or.inr ⟨h0, hlt⟩
      · push Not at hlt; exact Or.inl ⟨hlt, by simpa [Nat.cast_succ] using hK1⟩

private lemma dyadicIco_subset_Ico_zero_one {N r : ℕ} (hr : r < 2 ^ N) :
    dyadicIco N r ⊆ Set.Ico (0 : ℝ) 1 := by
  intro t ht; refine ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt hr

private lemma mem_dyadicIco_iff_natFloor_eq {N r : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    t ∈ dyadicIco N r ↔ ⌊2 ^ N * t⌋₊ = r := by
  simp only [dyadicIco, Set.mem_Ico, div_le_iff₀ (show (0 : ℝ) < 2 ^ N by positivity),
    lt_div_iff₀ (show (0 : ℝ) < 2 ^ N by positivity), mul_comm t]
  rw [Nat.floor_eq_iff (by positivity)]

private lemma dyadicSubseq_mem_Icc_of_mem_dyadicIco {M p q off : ℕ} (hoff : off ≤ 1)
    (hp : p < 2 ^ M) (hq : q < 2 ^ M)
    {t : ℝ} (ht : t ∈ dyadicIco (2 * M) (interleaveBits M p q)) :
    dyadicSubseq off t ∈
      Set.Icc (((if off = 0 then p else q : ℕ) : ℝ) / 2 ^ M)
        ((((if off = 0 then p else q : ℕ) : ℝ) + 1) / 2 ^ M) := by
  set r : ℕ := if off = 0 then p else q
  have hr : r < 2 ^ M := by dsimp [r]; split_ifs <;> assumption
  have ht0 : 0 ≤ t := (dyadicIco_subset_Ico_zero_one (interleaveBits_lt hp hq) ht).1
  have hfl : ⌊2 ^ (2 * M) * t⌋₊ = interleaveBits M p q :=
    (mem_dyadicIco_iff_natFloor_eq ht0).mp ht
  have hsum := (summable_dyadicSubseq off t).sum_add_tsum_nat_add M
  have hhead : (∑ k ∈ Finset.range M, dyadicBit (2 * k + off) t * (1 / 2 : ℝ) ^ (k + 1)) =
      (r : ℝ) / 2 ^ M := by
    rw [← sum_nat_div_two_pow_mod_two hr]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < M := Finset.mem_range.mp hk
    have h2k : 2 * k + off < 2 * M := by omega
    rw [dyadicBit_eq_natFloor_mod_two ht0, natFloor_two_pow_div_two_pow h2k ht0, hfl,
      interleaveBits_bit hoff hkm]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, dyadicBit (2 * (k + M) + off) t * (1 / 2 : ℝ) ^ (k + M + 1) :=
    tsum_nonneg fun _ ↦ mul_nonneg (dyadicBit_nonneg _ _) (by positivity)
  have htail_le : (∑' k : ℕ, dyadicBit (2 * (k + M) + off) t * (1 / 2 : ℝ) ^ (k + M + 1)) ≤
      (1 / 2 : ℝ) ^ M := by
    calc (∑' k : ℕ, dyadicBit (2 * (k + M) + off) t * (1 / 2 : ℝ) ^ (k + M + 1))
        ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (M + 1)) * (1 / 2 : ℝ) ^ k :=
          ((summable_dyadicSubseq off t).comp_injective (add_left_injective M)).tsum_le_tsum
            (fun k ↦ by
              calc dyadicBit (2 * (k + M) + off) t * (1 / 2 : ℝ) ^ (k + M + 1)
                  ≤ 1 * ((1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ k) := by
                    gcongr
                    · exact dyadicBit_le_one _ _
                    · rw [← pow_add, show k + M + 1 = M + 1 + k by omega]
                _ = (1 / 2 : ℝ) ^ (M + 1) * (1 / 2 : ℝ) ^ k := one_mul _)
            (summable_geometric_two.mul_left _)
      _ = (1 / 2 : ℝ) ^ M := by rw [tsum_mul_left, tsum_geometric_two, pow_succ]; ring
  rw [dyadicSubseq, ← hsum, hhead]; refine ⟨by linarith, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ M = 1 / 2 ^ M := by simp
  linarith [add_div (r : ℝ) 1 ((2 : ℝ) ^ M)]

private lemma exists_deinterleave : ∀ {M r : ℕ}, r < 2 ^ (2 * M) →
    ∃ p < 2 ^ M, ∃ q < 2 ^ M, interleaveBits M p q = r
  | 0, r, hr => ⟨0, by simp, 0, by simp, by simp at hr; simp [interleaveBits, hr]⟩
  | M + 1, r, hr => by
    have hpow : 2 ^ (2 * (M + 1)) = 4 * 2 ^ (2 * M) := by
      rw [show 2 * (M + 1) = 2 * M + 2 by omega, pow_add]; ring
    obtain ⟨p', hp', q', hq', hrec⟩ := exists_deinterleave (M := M) (r := r / 4) (by omega)
    refine ⟨2 * p' + (r / 2) % 2, ?_, 2 * q' + r % 2, ?_, ?_⟩
    · rw [pow_succ']; omega
    · rw [pow_succ']; omega
    · have hp_div : (2 * p' + (r / 2) % 2) / 2 = p' := by omega
      have hp_mod : (2 * p' + (r / 2) % 2) % 2 = (r / 2) % 2 := by omega
      have hq_div : (2 * q' + r % 2) / 2 = q' := by omega
      have hq_mod : (2 * q' + r % 2) % 2 = r % 2 := by omega
      simp only [interleaveBits, hp_div, hp_mod, hq_div, hq_mod, hrec]; omega

private lemma exists_interleave_of_mem_Ico_zero_one {M : ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ p < 2 ^ M, ∃ q < 2 ^ M, t ∈ dyadicIco (2 * M) (interleaveBits M p q) := by
  have ht0 : 0 ≤ t := ht.1
  have ht2 : ⌊2 ^ (2 * M) * t⌋₊ < 2 ^ (2 * M) := by
    rw [Nat.floor_lt (by positivity)]; push_cast
    linarith [mul_lt_mul_of_pos_left ht.2 (show (0 : ℝ) < (2 : ℝ) ^ (2 * M) by positivity)]
  obtain ⟨p, hp, q, hq, hrec⟩ := exists_deinterleave ht2
  exact ⟨p, hp, q, hq, (mem_dyadicIco_iff_natFloor_eq ht0).mpr hrec.symm⟩

private lemma volume_dyadicIco (N r : ℕ) :
    volume (dyadicIco N r) = ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
  rw [dyadicIco, Real.volume_Ico]; congr 1; rw [one_div_pow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  field_simp; ring

private lemma dyadicSubseq_preimage_singleton_null {off : ℕ} (hoff : off ≤ 1) (y : ℝ) :
    volume {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq off t = y} = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (1 / 2 : ℝ) ^ M < ε := by
    have htend : Tendsto (fun M : ℕ ↦ 2 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2
    exact ((tendsto_order.mp htend).2 (ε : ℝ) (NNReal.coe_pos.mpr hε)).exists
  let R : Finset ℕ := {⌊y * 2 ^ M⌋₊ - 1, ⌊y * 2 ^ M⌋₊}
  let P : Finset ℕ := if off = 0 then R else Finset.range (2 ^ M)
  let Q : Finset ℕ := if off = 0 then Finset.range (2 ^ M) else R
  have hsub : {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq off t = y} ⊆
      ⋃ p ∈ P, ⋃ q ∈ Q, dyadicIco (2 * M) (interleaveBits M p q) := by
    intro t ⟨ht0, hty⟩
    obtain ⟨p, hp, q, hq, hmem⟩ := exists_interleave_of_mem_Ico_zero_one (M := M) ht0
    have hyIcc := dyadicSubseq_mem_Icc_of_mem_dyadicIco hoff hp hq hmem
    rw [hty] at hyIcc
    set r : ℕ := if off = 0 then p else q
    have hr_le : (r : ℝ) ≤ y * 2 ^ M := (div_le_iff₀ (by positivity)).mp hyIcc.1
    have hy_le : y * 2 ^ M ≤ (r : ℝ) + 1 := (le_div_iff₀ (by positivity)).mp hyIcc.2
    have hy_nonneg : 0 ≤ y * 2 ^ M := le_trans (by positivity) hr_le
    have hr1 : r ≤ ⌊y * 2 ^ M⌋₊ := (Nat.le_floor_iff hy_nonneg).mpr hr_le
    have hr2 : ⌊y * 2 ^ M⌋₊ ≤ r + 1 := Nat.lt_succ_iff.mp <|
      (Nat.floor_lt hy_nonneg).mpr (by push_cast; linarith)
    have hrR : r ∈ R := by simp only [R, Finset.mem_insert, Finset.mem_singleton]; omega
    have hpP : p ∈ P := by dsimp [P, r] at hrR ⊢; split_ifs with h0 <;> simp_all
    have hqQ : q ∈ Q := by dsimp [Q, r] at hrR ⊢; split_ifs with h0 <;> simp_all
    exact Set.mem_iUnion₂.mpr ⟨p, hpP, Set.mem_iUnion₂.mpr ⟨q, hqQ, hmem⟩⟩
  have hcard : (P.card : ℝ≥0∞) * (Q.card : ℝ≥0∞) ≤ 2 * ((2 ^ M : ℕ) : ℝ≥0∞) := by
    have hR : (R.card : ℝ≥0∞) ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
    dsimp [P, Q]; split_ifs <;> simp only [Finset.card_range]
    · exact mul_le_mul_of_nonneg_right hR (by positivity)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right hR (by positivity)
  calc volume {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq off t = y}
      ≤ volume (⋃ p ∈ P, ⋃ q ∈ Q, dyadicIco (2 * M) (interleaveBits M p q)) := measure_mono hsub
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q, volume (dyadicIco (2 * M) (interleaveBits M p q)) :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun p _ ↦ measure_biUnion_finset_le _ _)
    _ = ((P.card : ℝ≥0∞) * (Q.card : ℝ≥0∞)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * M)) := by
        simp [volume_dyadicIco, mul_assoc]
    _ ≤ (2 * ((2 ^ M : ℕ) : ℝ≥0∞)) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * M)) := by gcongr
    _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast
        have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        rw [show 2 * M = M + M by omega, pow_add, one_div_pow]; field_simp
    _ ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hM.le
    _ = 0 + (ε : ℝ≥0∞) := (zero_add _).symm

private lemma volume_preimage_dyadicIco_prod {M p q : ℕ} (hp : p < 2 ^ M) (hq : q < 2 ^ M) :
    volume (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ M) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := by
  let S := Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q)
  let I := dyadicIco (2 * M) (interleaveBits M p q)
  let N := (⋃ k ∈ Finset.range (2 ^ M + 1),
      {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq 0 t = (k : ℝ) / 2 ^ M}) ∪
    (⋃ k ∈ Finset.range (2 ^ M + 1),
      {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq 1 t = (k : ℝ) / 2 ^ M})
  have hN : volume N = 0 := measure_union_null
    (le_antisymm ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_nonpos fun k _ ↦ (dyadicSubseq_preimage_singleton_null (by omega) _).le)) bot_le)
    (le_antisymm ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_nonpos fun k _ ↦ (dyadicSubseq_preimage_singleton_null (by omega) _).le)) bot_le)
  have hI_sub : I ⊆ S ∪ N := by
    intro t ht
    have ht0 : t ∈ Set.Ico (0 : ℝ) 1 := dyadicIco_subset_Ico_zero_one (interleaveBits_lt hp hq) ht
    have hev := by simpa using dyadicSubseq_mem_Icc_of_mem_dyadicIco (off := 0) (by omega) hp hq ht
    have hodd := by simpa using dyadicSubseq_mem_Icc_of_mem_dyadicIco (off := 1) (by omega) hp hq ht
    by_cases hev_eq : dyadicSubseq 0 t = ((p : ℝ) + 1) / 2 ^ M
    · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr
        ⟨p + 1, Finset.mem_range.mpr (by omega), ht0, by simpa [Nat.cast_succ] using hev_eq⟩))
    · by_cases hodd_eq : dyadicSubseq 1 t = ((q : ℝ) + 1) / 2 ^ M
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr
          ⟨q + 1, Finset.mem_range.mpr (by omega), ht0, by simpa [Nat.cast_succ] using hodd_eq⟩))
      · exact Or.inl ⟨ht0, ⟨hev.1, lt_of_le_of_ne hev.2 hev_eq⟩,
          ⟨hodd.1, lt_of_le_of_ne hodd.2 hodd_eq⟩⟩
  have hS_sub : S ⊆ I ∪ N := by
    intro t ⟨ht0, hsp1, hsp2⟩
    obtain ⟨p', hp', q', hq', hmem⟩ := exists_interleave_of_mem_Ico_zero_one (M := M) ht0
    have hev := by
      simpa using dyadicSubseq_mem_Icc_of_mem_dyadicIco (off := 0) (by omega) hp' hq' hmem
    have hodd := by
      simpa using dyadicSubseq_mem_Icc_of_mem_dyadicIco (off := 1) (by omega) hp' hq' hmem
    by_cases hev_eq : dyadicSubseq 0 t = ((p' : ℝ) + 1) / 2 ^ M
    · exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr
        ⟨p' + 1, Finset.mem_range.mpr (by omega), ht0, by simpa [Nat.cast_succ] using hev_eq⟩))
    · by_cases hodd_eq : dyadicSubseq 1 t = ((q' : ℝ) + 1) / 2 ^ M
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr
          ⟨q' + 1, Finset.mem_range.mpr (by omega), ht0, by simpa [Nat.cast_succ] using hodd_eq⟩))
      · have hp_eq : p' = p := by
          have h1 : (p' : ℝ) / 2 ^ M < ((p : ℝ) + 1) / 2 ^ M := lt_of_le_of_lt hev.1 hsp1.2
          have h2 : (p : ℝ) / 2 ^ M < ((p' : ℝ) + 1) / 2 ^ M :=
            lt_of_le_of_lt hsp1.1 (lt_of_le_of_ne hev.2 hev_eq)
          rw [div_lt_div_iff_of_pos_right (by positivity)] at h1 h2
          have h1' : p' < p + 1 := by exact_mod_cast h1
          have h2' : p < p' + 1 := by exact_mod_cast h2
          omega
        have hq_eq : q' = q := by
          have h1 : (q' : ℝ) / 2 ^ M < ((q : ℝ) + 1) / 2 ^ M := lt_of_le_of_lt hodd.1 hsp2.2
          have h2 : (q : ℝ) / 2 ^ M < ((q' : ℝ) + 1) / 2 ^ M :=
            lt_of_le_of_lt hsp2.1 (lt_of_le_of_ne hodd.2 hodd_eq)
          rw [div_lt_div_iff_of_pos_right (by positivity)] at h1 h2
          have h1' : q' < q + 1 := by exact_mod_cast h1
          have h2' : q < q' + 1 := by exact_mod_cast h2
          omega
        exact Or.inl (by simpa [I, hp_eq, hq_eq] using hmem)
  have hvol : volume S = volume I := le_antisymm
    ((measure_mono hS_sub).trans ((measure_union_le _ _).trans (by simp [hN])))
    ((measure_mono hI_sub).trans ((measure_union_le _ _).trans (by simp [hN])))
  rw [hvol, volume_dyadicIco, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [show 2 * M = M + M by omega, pow_add]

private lemma volume_preimage_dyadicIco_union {M : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p < 2 ^ M) (hQ : ∀ q ∈ Q, q < 2 ^ M) :
    volume (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹'
      ((⋃ p ∈ P, dyadicIco M p) ×ˢ (⋃ q ∈ Q, dyadicIco M q))) =
      ((P.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) *
        ((Q.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) := by
  have hset : Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹'
      ((⋃ p ∈ P, dyadicIco M p) ×ˢ (⋃ q ∈ Q, dyadicIco M q)) =
      ⋃ p ∈ P, ⋃ q ∈ Q,
        Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨ht0, ⟨p, hpP, htp⟩, ⟨q, hqQ, htq⟩⟩ ↦ ⟨p, hpP, q, hqQ, ht0, htp, htq⟩,
      fun ⟨p, hpP, q, hqQ, ht0, htp, htq⟩ ↦ ⟨ht0, ⟨p, hpP, htp⟩, ⟨q, hqQ, htq⟩⟩⟩
  have hdisjP : (P : Set ℕ).PairwiseDisjoint fun p ↦ ⋃ q ∈ Q,
      Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q) := by
    intro p₁ _ p₂ _ hp12; refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    rcases Set.mem_iUnion₂.mp ht1 with ⟨_, _, _, hsp1⟩
    rcases Set.mem_iUnion₂.mp ht2 with ⟨_, _, _, hsp2⟩
    exact Set.disjoint_left.mp (pairwise_disjoint_dyadicIco M hp12) hsp1.1 hsp2.1
  have hdisjQ : ∀ p, (Q : Set ℕ).PairwiseDisjoint fun q ↦
      Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q) := fun p _ _ _ _ hq12 ↦
    Set.disjoint_left.mpr fun _ ht1 ht2 ↦
      Set.disjoint_left.mp (pairwise_disjoint_dyadicIco M hq12) ht1.2.2 ht2.2.2
  rw [hset, measure_biUnion_finset hdisjP (fun _ _ ↦ MeasurableSet.biUnion
    (Finset.countable_toSet _) fun _ _ ↦ measurableSet_Ico.inter
      (measurable_dyadicSplit (measurableSet_Ico.prod measurableSet_Ico)))]
  have hinner : ∀ p ∈ P, volume (⋃ q ∈ Q,
      Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (dyadicIco M p ×ˢ dyadicIco M q)) =
      (Q.card : ℝ≥0∞) * (ENNReal.ofReal ((1 / 2 : ℝ) ^ M) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) := by
    intro p hp
    rw [measure_biUnion_finset (hdisjQ p) (fun _ _ ↦ measurableSet_Ico.inter
      (measurable_dyadicSplit (measurableSet_Ico.prod measurableSet_Ico)))]
    rw [Finset.sum_congr rfl fun q hq ↦ volume_preimage_dyadicIco_prod (hP p hp) (hQ q hq)]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]; ring

private noncomputable def dyadicCount (M : ℕ) (z : ℝ) : ℕ :=
  if z < 0 then 0 else min (2 ^ M) (⌊z * 2 ^ M⌋₊ + 1)

private lemma dyadicCount_le_two_pow (M : ℕ) (z : ℝ) : dyadicCount M z ≤ 2 ^ M := by
  unfold dyadicCount; split_ifs; exacts [Nat.zero_le _, Nat.min_le_left _ _]

private lemma Ico_inter_Iic_subset_biUnion_dyadicCount (M : ℕ) (z : ℝ) :
    Set.Ico (0 : ℝ) 1 ∩ Set.Iic z ⊆ ⋃ p ∈ Finset.range (dyadicCount M z), dyadicIco M p := by
  rw [biUnion_dyadicIco_range]; intro w ⟨hw0, hwz⟩
  simp only [Set.mem_Ico, Set.mem_Iic] at hw0 hwz ⊢; simp only [dyadicCount]
  split_ifs with hz0
  · linarith [hw0.1]
  · push Not at hz0; refine ⟨hw0.1, ?_⟩; rw [lt_div_iff₀ (by positivity)]
    rcases le_or_gt (2 ^ M) (⌊z * 2 ^ M⌋₊ + 1) with hmin | hmin
    · rw [min_eq_left hmin]; push_cast
      linarith [mul_lt_mul_of_pos_left hw0.2 (show (0 : ℝ) < (2 : ℝ) ^ M by positivity)]
    · rw [min_eq_right hmin.le]; push_cast
      have hfl := Nat.lt_floor_add_one (z * 2 ^ M)
      have hwmul := mul_le_mul_of_nonneg_right hwz (show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity)
      linarith

private lemma biUnion_dyadicCount_pred_subset_Ico_inter_Iic (M : ℕ) (z : ℝ) :
    (⋃ p ∈ Finset.range (dyadicCount M z - 1), dyadicIco M p) ⊆
      Set.Ico (0 : ℝ) 1 ∩ Set.Iic z := by
  rw [biUnion_dyadicIco_range]; intro w hw
  have hcnt : dyadicCount M z - 1 < 2 ^ M := by
    have := dyadicCount_le_two_pow M z
    have : 0 < 2 ^ M := by positivity
    omega
  refine ⟨⟨hw.1, lt_of_lt_of_le hw.2 ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]; exact_mod_cast hcnt.le
  · unfold dyadicCount at hw; split_ifs at hw with hz0
    · simp at hw
    · push Not at hz0
      have hle : dyadicCount M z - 1 ≤ ⌊z * 2 ^ M⌋₊ := by
        unfold dyadicCount; rw [ite_eq_right (not_lt.mpr hz0)]; omega
      have hw' : w < ((dyadicCount M z - 1 : ℕ) : ℝ) / 2 ^ M := by
        simpa [dyadicCount, ite_eq_right (not_lt.mpr hz0)] using hw.2
      rw [lt_div_iff₀ (by positivity)] at hw'
      have hfl : ((⌊z * 2 ^ M⌋₊ : ℕ) : ℝ) ≤ z * 2 ^ M := Nat.floor_le (by positivity)
      have hcast : ((dyadicCount M z - 1 : ℕ) : ℝ) ≤ ((⌊z * 2 ^ M⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hle
      exact (mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ M by positivity)).mp (by linarith)

private lemma volume_Ico_inter_Iic_sandwich (M : ℕ) (z : ℝ) :
    ((dyadicCount M z - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) ≤
        volume (Set.Ico (0 : ℝ) 1 ∩ Set.Iic z) ∧
      volume (Set.Ico (0 : ℝ) 1 ∩ Set.Iic z) ≤
        ((dyadicCount M z : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := by
  have hvol_range : ∀ K ≤ 2 ^ M, volume (⋃ p ∈ Finset.range K, dyadicIco M p) =
      (K : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := fun K _ ↦ by
    rw [measure_biUnion_finset (fun _ _ _ _ hp ↦ pairwise_disjoint_dyadicIco M hp)
      (fun _ _ ↦ (measurableSet_Ico : MeasurableSet (dyadicIco M _)))]
    simp [volume_dyadicIco, Finset.sum_const, nsmul_eq_mul]
  exact ⟨(hvol_range _ (le_trans (Nat.sub_le _ _) (dyadicCount_le_two_pow M z))).symm.trans_le
    (measure_mono (biUnion_dyadicCount_pred_subset_Ico_inter_Iic M z)),
    (measure_mono (Ico_inter_Iic_subset_biUnion_dyadicCount M z)).trans
      (hvol_range _ (dyadicCount_le_two_pow M z)).le⟩

private lemma ennreal_prod_le_add_three {a b a' b' δ : ℝ≥0∞} (ha : a ≤ a' + δ) (hb : b ≤ b' + δ)
    (ha' : a' ≤ 1) (hb' : b' ≤ 1) (hδ : δ ≤ 1) : a * b ≤ a' * b' + 3 * δ := by
  calc a * b ≤ (a' + δ) * (b' + δ) := mul_le_mul' ha hb
    _ = a' * b' + (a' * δ + δ * b' + δ * δ) := by ring
    _ ≤ a' * b' + (1 * δ + δ * 1 + δ * 1) := by gcongr
    _ = a' * b' + 3 * δ := by ring

private lemma map_dyadicSplit_Iic_prod_Iic (x y : ℝ) :
    ((volume.restrict (Set.Ico (0 : ℝ) 1)).map dyadicSplit) (Set.Iic x ×ˢ Set.Iic y) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Iic x) *
        (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Iic y) := by
  let μ₀ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hmap : (μ₀.map dyadicSplit) (Set.Iic x ×ˢ Set.Iic y) =
      volume (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) := by
    rw [Measure.map_apply measurable_dyadicSplit (measurableSet_Iic.prod measurableSet_Iic),
      Measure.restrict_apply (measurable_dyadicSplit (measurableSet_Iic.prod measurableSet_Iic)),
      Set.inter_comm]
  have hmarg : ∀ z : ℝ, μ₀ (Set.Iic z) = volume (Set.Ico (0 : ℝ) 1 ∩ Set.Iic z) := fun z ↦ by
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
  rw [hmap, hmarg x, hmarg y]
  have hstep : ∀ (M : ℕ) (z : ℝ),
      ((dyadicCount M z : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) ≤
        ((dyadicCount M z - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ M) := fun M z ↦ by
    rcases Nat.eq_zero_or_pos (dyadicCount M z) with h0 | hpos
    · simp [h0]
    · have : ((dyadicCount M z : ℕ) : ℝ≥0∞) = ((dyadicCount M z - 1 : ℕ) : ℝ≥0∞) + 1 := by
        norm_cast; omega
      rw [this, add_mul, one_mul]
  have hle1 : ∀ z : ℝ, volume (Set.Ico (0 : ℝ) 1 ∩ Set.Iic z) ≤ 1 := fun _ ↦
    (measure_mono Set.inter_subset_left).trans (by simp)
  have hh_le1 : ∀ M : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ M) ≤ 1 := fun M ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))
  have hex_M : ∀ ε : ℝ≥0, 0 < ε → ∃ M : ℕ, 3 * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) ≤ (ε : ℝ≥0∞) := by
    intro ε hε
    have htend : Tendsto (fun M : ℕ ↦ 3 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 3
    obtain ⟨M, hM⟩ := ((tendsto_order.mp htend).2 (ε : ℝ) (NNReal.coe_pos.mpr hε)).exists
    refine ⟨M, ?_⟩
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hM.le
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, hM⟩ := hex_M ε hε
    let N₁ : Set ℝ := {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq 0 t = 1} ∪
      {t ∈ Set.Ico (0 : ℝ) 1 | dyadicSubseq 1 t = 1}
    have hN₁ : volume N₁ = 0 := measure_union_null
      (dyadicSubseq_preimage_singleton_null (by omega) 1)
      (dyadicSubseq_preimage_singleton_null (by omega) 1)
    have hsub : Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (Set.Iic x ×ˢ Set.Iic y) ⊆
        (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹'
          ((⋃ p ∈ Finset.range (dyadicCount M x), dyadicIco M p) ×ˢ
            (⋃ q ∈ Finset.range (dyadicCount M y), dyadicIco M q))) ∪ N₁ := by
      intro t ⟨ht0, htx, hty⟩
      by_cases hev1 : dyadicSubseq 0 t = 1
      · exact Or.inr (Or.inl ⟨ht0, hev1⟩)
      · by_cases hodd1 : dyadicSubseq 1 t = 1
        · exact Or.inr (Or.inr ⟨ht0, hodd1⟩)
        · exact Or.inl ⟨ht0,
            Ico_inter_Iic_subset_biUnion_dyadicCount M x
              ⟨⟨dyadicSubseq_nonneg 0 t, lt_of_le_of_ne (dyadicSubseq_le_one 0 t) hev1⟩, htx⟩,
            Ico_inter_Iic_subset_biUnion_dyadicCount M y
              ⟨⟨dyadicSubseq_nonneg 1 t, lt_of_le_of_ne (dyadicSubseq_le_one 1 t) hodd1⟩, hty⟩⟩
    have hvol_up : volume (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) ≤
        ((dyadicCount M x : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) *
          (((dyadicCount M y : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hN₁, add_zero, volume_preimage_dyadicIco_union
        (fun p hp ↦ lt_of_lt_of_le (Finset.mem_range.mp hp) (dyadicCount_le_two_pow M x))
        (fun q hq ↦ lt_of_lt_of_le (Finset.mem_range.mp hq) (dyadicCount_le_two_pow M y))]
      simp
    refine hvol_up.trans ((ennreal_prod_le_add_three
      ((hstep M x).trans (add_le_add_left (volume_Ico_inter_Iic_sandwich M x).1 _))
      ((hstep M y).trans (add_le_add_left (volume_Ico_inter_Iic_sandwich M y).1 _))
      (hle1 x) (hle1 y) (hh_le1 M)).trans (add_le_add_right hM _))
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨M, hM⟩ := hex_M ε hε
    have hsub : Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹'
        ((⋃ p ∈ Finset.range (dyadicCount M x - 1), dyadicIco M p) ×ˢ
          (⋃ q ∈ Finset.range (dyadicCount M y - 1), dyadicIco M q)) ⊆
        Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (Set.Iic x ×ˢ Set.Iic y) :=
      fun _ ⟨ht0, htx, hty⟩ ↦ ⟨ht0, (biUnion_dyadicCount_pred_subset_Ico_inter_Iic M x htx).2,
        (biUnion_dyadicCount_pred_subset_Ico_inter_Iic M y hty).2⟩
    have hvol_low : ((dyadicCount M x - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M) *
        (((dyadicCount M y - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ M)) ≤
        volume (Set.Ico (0 : ℝ) 1 ∩ dyadicSplit ⁻¹' (Set.Iic x ×ˢ Set.Iic y)) := by
      refine le_trans ?_ (measure_mono hsub)
      rw [volume_preimage_dyadicIco_union
        (fun _ hp ↦ lt_of_lt_of_le (Finset.mem_range.mp hp)
          (le_trans (Nat.sub_le _ _) (dyadicCount_le_two_pow M x)))
        (fun _ hq ↦ lt_of_lt_of_le (Finset.mem_range.mp hq)
          (le_trans (Nat.sub_le _ _) (dyadicCount_le_two_pow M y)))]
      simp
    refine (ennreal_prod_le_add_three
      ((volume_Ico_inter_Iic_sandwich M x).2.trans (hstep M x))
      ((volume_Ico_inter_Iic_sandwich M y).2.trans (hstep M y))
      ((volume_Ico_inter_Iic_sandwich M x).1.trans (hle1 x))
      ((volume_Ico_inter_Iic_sandwich M y).1.trans (hle1 y))
      (hh_le1 M)).trans (add_le_add hvol_low hM)

/-- The binary digit interleaving map `dyadicSplit` pushes forward Lebesgue measure on `(0, 1)` to
the product of Lebesgue measures on `(0, 1)` and `[0, 1)`. -/
theorem map_dyadicSplit_volume_Ioo :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map dyadicSplit =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  let μ₀ := volume.restrict (Set.Ico (0 : ℝ) 1)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]
  have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  have : IsFiniteMeasure (μ₀.map dyadicSplit) := Measure.isFiniteMeasure_map _ _
  have hprod : ∀ (s t : Set ℝ), MeasurableSet s → MeasurableSet t →
      (μ₀.map dyadicSplit) (s ×ˢ t) = μ₀ s * μ₀ t := by
    have hIic_meas : ∀ (x : ℝ) {t : Set ℝ}, MeasurableSet t →
        (μ₀.map dyadicSplit) (Set.Iic x ×ˢ t) = μ₀ (Set.Iic x) * μ₀ t := by
      intro x t ht
      let ν₁ : Measure ℝ := ((μ₀.map dyadicSplit).restrict (Set.Iic x ×ˢ Set.univ)).map Prod.snd
      let ν₂ : Measure ℝ := μ₀ (Set.Iic x) • μ₀
      have hν₁_apply : ∀ {B : Set ℝ}, MeasurableSet B →
          ν₁ B = (μ₀.map dyadicSplit) (Set.Iic x ×ˢ B) := fun {B} hB ↦ by
        rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
        congr 1; ext ⟨a, b⟩; simp [and_comm]
      have hν₁2 : ν₁ = ν₂ := Measure.ext_of_Iic ν₁ ν₂ fun y ↦ by
        rw [hν₁_apply measurableSet_Iic, map_dyadicSplit_Iic_prod_Iic]
        simp [ν₂, smul_eq_mul, μ₀, Measure.restrict_apply measurableSet_Iic]
      simpa [hν₁_apply ht, ν₂, smul_eq_mul] using congrArg (fun m : Measure ℝ ↦ m t) hν₁2
    intro s t hs ht
    let η₁ : Measure ℝ := ((μ₀.map dyadicSplit).restrict (Set.univ ×ˢ t)).map Prod.fst
    let η₂ : Measure ℝ := μ₀ t • μ₀
    have hη₁_apply : ∀ {A : Set ℝ}, MeasurableSet A →
        η₁ A = (μ₀.map dyadicSplit) (A ×ˢ t) := fun {A} hA ↦ by
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      congr 1; ext ⟨a, b⟩; simp [and_comm]
    have hη₁2 : η₁ = η₂ := Measure.ext_of_Iic η₁ η₂ fun x ↦ by
      rw [hη₁_apply measurableSet_Iic, hIic_meas x ht]
      simp [η₂, smul_eq_mul, mul_comm, μ₀, Measure.restrict_apply measurableSet_Iic]
    simpa [hη₁_apply hs, η₂, smul_eq_mul, mul_comm] using congrArg (fun m : Measure ℝ ↦ m s) hη₁2
  exact (Measure.prod_eq hprod).symm

end MeasureTheory
