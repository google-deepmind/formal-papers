module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Analysis.Approximation.UniversalDiscretization.BesselLayerA
import PaperLib.Analysis.Approximation.UniversalDiscretization.EmpiricalChaining

/-!
# Layer B: Random $L_p$-Universal Discretization ($1 \le p \le 2$) for Bessel Systems

This module proves the Dai–Temlyakov random $L_p$-universal discretization theorem ($1 \le p \le 2$)
for finite measurable uniformly bounded Bessel systems on probability spaces directly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), bootstrapping Layer A ($L_2$) from
`PaperLib.Analysis.Approximation.UniversalDiscretization.BesselLayerA` via inductive Maurey
$\ell_\infty^m$-nets and multi-scale Rademacher $L_q$-chaining.

## Main results

* `dai_temlyakov_bessel_lp_random_discretization_proved` (in
  `PaperLib.Analysis.Approximation.UniversalDiscretization`): Dai–Temlyakov random $L_p$-universal
  discretization ($1 \le p \le 2$) for uniformly bounded Bessel systems.

## References

* F. Dai and V. Temlyakov, *Random points are good for universal discretization*,
  J. Math. Anal. Appl. **529** (2024), no. 1, 127570, Theorem 1.2
  (DOI: `10.1016/j.jmaa.2023.127570`).
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018
  (DOI: `10.1017/9781108231596`).
-/

public section

noncomputable section

open MeasureTheory PaperLib.MeasureTheory

namespace PaperLib.Analysis.Approximation.UniversalDiscretization

open scoped ENNReal

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α]
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ}
    (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun x ↦ s.sup' hs (fun b ↦ f b x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b ↦ f b x)) =
        fun x ↦ f a x ⊔ s.sup' hs (fun b ↦ f b x) := by
      ext x
      refine le_antisymm (Finset.sup'_le _ _ fun b hb ↦ ?_)
        (sup_le (Finset.le_sup' (fun b ↦ f b x) (Finset.mem_cons_self a s))
          (Finset.sup'_le _ _ fun b hb ↦
            Finset.le_sup' (fun b ↦ f b x) (Finset.mem_cons_of_mem hb)))
      rcases Finset.mem_cons.mp hb with rfl | hb
      · exact le_sup_left
      · exact (Finset.le_sup' (fun b ↦ f b x) hb).trans le_sup_right
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma le_finset_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : f a ≤ s.sup' hs f :=
  Finset.le_sup' f ha

private lemma sup'_congr_fun {α : Type*} {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : s.sup' hs f = s.sup' hs g :=
  le_antisymm (Finset.sup'_le hs _ fun a ha ↦ (h a ha).le.trans (le_finset_sup' hs g ha))
    (Finset.sup'_le hs _ fun a ha ↦ (h a ha).symm.le.trans (le_finset_sup' hs f ha))

/-! ### 4. Layer B: Random $L_p$-universal discretization ($1 \le p \le 2$) -/

private lemma layerB_chaining_sum_bound {p K Mp q : ℝ} {Ncard u m L : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 1 ≤ K) (hMp : 1 ≤ Mp)
    (hu1 : 1 ≤ u) (huN : u ≤ Ncard) (hm1 : 1 ≤ m)
    (hL_le : (L : ℝ) ≤ 40 * Real.log (2 * K * (u : ℝ)))
    (hlog8m_budget : (259200000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ))
    (hq0 : 0 < q) (hq_le : K * (u : ℝ) * q / (m : ℝ) ≤ (1 / 32000 : ℝ) ^ 2)
    (E : ℕ → ℕ) (hE_le : ∀ k : ℕ, (E k : ℝ) ≤
      32769 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)))
    (c : Fin (L + 1) → ℕ) (hc_pos : ∀ k, 0 < c k)
    (hc_le : ∀ k : Fin (L + 1), c k ≤ (4 * Ncard + 1) ^ E k.val) :
    (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) *
        (5 * Real.sqrt Mp * (((K * (u : ℝ)) ^ (1 / p) / (2 : ℝ) ^ k.val) ^ (p / 2))) *
      (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q)) ≤
      (1 / 100 : ℝ) * Mp := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hN1 : 1 ≤ Ncard := hu1.trans huN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  have hM1 : 1 ≤ max 1 (Real.log (Ncard : ℝ)) := le_max_left _ _
  have hlog2Ku_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have hlog8m_ge1 : 1 ≤ Real.log (8 * (m : ℝ)) := by
    have h8m : Real.exp 1 ≤ 8 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h8m
  let σ : Fin L → ℝ := fun k ↦
    5 * Real.sqrt Mp * (((K * (u : ℝ)) ^ (1 / p) / (2 : ℝ) ^ k.val) ^ (p / 2))
  have hσ0 : ∀ k : Fin L, 0 ≤ σ k := fun k ↦ by
    have : 0 ≤ ((K * (u : ℝ)) ^ (1 / p) / (2 : ℝ) ^ k.val) ^ (p / 2) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have hsk_p2 : ∀ k : ℕ,
      ((K * (u : ℝ)) ^ (1 / p) / (2 : ℝ) ^ k) ^ (p / 2) =
        Real.sqrt (K * (u : ℝ)) / ((2 : ℝ) ^ (p / 2)) ^ k := fun k ↦ by
    rw [Real.div_rpow (Real.rpow_nonneg hKu_pos.le _) (by positivity),
      ← Real.rpow_mul hKu_pos.le,
      show (1 / p) * (p / 2) = 1 / 2 by field_simp [hp0.ne'],
      ← Real.sqrt_eq_rpow]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hterm_log : ∀ k : Fin L,
      Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
        810 * ((2 : ℝ) ^ (p / 2)) ^ k.val * Real.sqrt Mp *
          Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := fun k ↦ by
    have hbase_ge2 : (2 : ℝ) ≤ (4 * Ncard + 1 : ℝ) := by
      have : (1 : ℝ) ≤ Ncard := Nat.one_le_cast.mpr hN1; linarith
    have hcard_prod : 2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)) ≤
        (4 * (Ncard : ℝ) + 1) ^ (1 + E k.val + E (k.val + 1)) := by
      have hc0 : (c k.castSucc : ℝ) ≤ (4 * (Ncard : ℝ) + 1) ^ E k.val := by
        simpa only [Fin.val_castSucc, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr (hc_le k.castSucc)
      have hc1 : (c k.succ : ℝ) ≤ (4 * (Ncard : ℝ) + 1) ^ E (k.val + 1) := by
        simpa only [Fin.val_succ, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one] using Nat.cast_le (α := ℝ).mpr (hc_le k.succ)
      have hb0 : (0 : ℝ) ≤ 4 * (Ncard : ℝ) + 1 := by linarith
      calc
        2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))
          ≤ (4 * (Ncard : ℝ) + 1) ^ 1 *
              ((4 * (Ncard : ℝ) + 1) ^ E k.val * (4 * (Ncard : ℝ) + 1) ^ E (k.val + 1)) := by
            rw [pow_one]
            exact mul_le_mul hbase_ge2
              (mul_le_mul hc0 hc1 (Nat.cast_nonneg _) (pow_nonneg hb0 (E k.val)))
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb0
        _ = (4 * (Ncard : ℝ) + 1) ^ (1 + E k.val + E (k.val + 1)) := by rw [pow_add, pow_add]; ring
    have hpos_card : 0 < 2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)) :=
      mul_pos zero_lt_two (mul_pos (Nat.cast_pos.mpr (hc_pos k.castSucc))
        (Nat.cast_pos.mpr (hc_pos k.succ)))
    have hE_sum : ((1 + E k.val + E (k.val + 1) : ℕ) : ℝ) ≤
        163846 * ((2 : ℝ) ^ p) ^ k.val * Mp * Real.log (8 * (m : ℝ)) := by
      have h2p_le4 : (2 : ℝ) ^ p ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hp2).trans_eq (by norm_num)
      have h2pk_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ k.val :=
        one_le_pow₀ (Real.one_le_rpow one_le_two hp0.le)
      have hprod1 : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ k.val * Mp * Real.log (8 * (m : ℝ)) := by
        nlinarith [mul_le_mul h2pk_ge1 hMp zero_le_one (by positivity)]
      have hE0 := hE_le k.val
      have hE1 := hE_le (k.val + 1)
      rw [pow_succ] at hE1
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2p_le4
        (show 0 ≤ ((2 : ℝ) ^ p) ^ k.val * Mp * Real.log (8 * (m : ℝ)) by positivity)]
    have h2p_sq : ((2 : ℝ) ^ p) ^ k.val = (((2 : ℝ) ^ (p / 2)) ^ k.val) ^ 2 := by
      rw [← pow_mul, mul_comm k.val 2, pow_mul]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
      congr 1; norm_num
    have hlog_le : Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))) ≤
        (810 * ((2 : ℝ) ^ (p / 2)) ^ k.val * Real.sqrt Mp *
          Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) ^ 2 := by
      calc
        Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))
          ≤ Real.log ((4 * (Ncard : ℝ) + 1) ^ (1 + E k.val + E (k.val + 1))) :=
            Real.log_le_log hpos_card hcard_prod
        _ = ((1 + E k.val + E (k.val + 1) : ℕ) : ℝ) * Real.log (4 * (Ncard : ℝ) + 1) :=
            Real.log_pow _ _
        _ ≤ (163846 * ((2 : ℝ) ^ p) ^ k.val * Mp * Real.log (8 * (m : ℝ))) *
              (4 * max 1 (Real.log (Ncard : ℝ))) :=
            mul_le_mul hE_sum (log_four_card_add_one_le hN1)
              (Real.log_nonneg (by linarith)) (by positivity)
        _ ≤ 656100 * (((2 : ℝ) ^ (p / 2)) ^ k.val) ^ 2 * Mp *
              (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by
            have hnn : 0 ≤ (((2 : ℝ) ^ (p / 2)) ^ k.val) ^ 2 * Mp *
                (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by positivity
            have hrew :
                (163846 * (((2 : ℝ) ^ (p / 2)) ^ k.val) ^ 2 * Mp * Real.log (8 * (m : ℝ))) *
                  (4 * max 1 (Real.log (Ncard : ℝ))) =
                655384 * ((((2 : ℝ) ^ (p / 2)) ^ k.val) ^ 2 * Mp *
                  (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) := by ring
            rw [h2p_sq, hrew]; linarith
        _ = (810 * ((2 : ℝ) ^ (p / 2)) ^ k.val * Real.sqrt Mp *
              Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith),
              Real.sq_sqrt (by positivity)]; ring
    exact (Real.sqrt_le_sqrt hlog_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsum_split : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q) =
      (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
        Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))))) +
      (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  change ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
    (Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) + Real.sqrt q) ≤ _
  rw [hsum_split]
  have hpart1 : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
      (1 / 200 : ℝ) * Mp := by
    have hterm1 : ∀ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
        Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ)))) ≤
        32400 * Mp *
          Real.sqrt (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
            Real.log (8 * (m : ℝ)) / (m : ℝ)) := fun k ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hterm_log k)
        (show 0 ≤ (8 / Real.sqrt (m : ℝ)) * σ k by have := hσ0 k; positivity)
      refine h1.trans_eq ?_
      dsimp [σ]; rw [hsk_p2 k.val]
      have h2k : ((2 : ℝ) ^ (p / 2)) ^ k.val ≠ 0 :=
        (pow_pos (Real.rpow_pos_of_pos zero_lt_two _) k.val).ne'
      have hfac : K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ)) =
          (K * (u : ℝ)) * (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) := by ring
      have hsqMp : Real.sqrt Mp * Real.sqrt Mp = Mp := Real.mul_self_sqrt (by linarith)
      rw [hfac, Real.sqrt_div (by positivity), Real.sqrt_mul hKu_pos.le]
      calc
        8 / Real.sqrt (m : ℝ) *
            (5 * Real.sqrt Mp * (Real.sqrt (K * (u : ℝ)) / ((2 : ℝ) ^ (p / 2)) ^ k.val)) *
            (810 * ((2 : ℝ) ^ (p / 2)) ^ k.val * Real.sqrt Mp *
              Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))))
          = 32400 * (Real.sqrt Mp * Real.sqrt Mp) *
              (Real.sqrt (K * (u : ℝ)) *
                Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) /
                  Real.sqrt (m : ℝ)) := by
            field_simp [h2k, (Real.sqrt_pos.mpr hm_pos).ne']; ring
        _ = 32400 * Mp *
              (Real.sqrt (K * (u : ℝ)) *
                Real.sqrt (max 1 (Real.log (Ncard : ℝ)) * Real.log (8 * (m : ℝ))) /
                  Real.sqrt (m : ℝ)) := by rw [hsqMp]
    calc
      ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
          Real.sqrt (Real.log (2 * ((c k.castSucc : ℝ) * (c k.succ : ℝ))))
        ≤ ∑ _k : Fin L, (32400 * Mp *
            Real.sqrt (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              Real.log (8 * (m : ℝ)) / (m : ℝ))) := Finset.sum_le_sum fun k _ ↦ hterm1 k
      _ = (L : ℝ) * (32400 * Mp *
            Real.sqrt (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              Real.log (8 * (m : ℝ)) / (m : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (40 * Real.log (2 * K * (u : ℝ))) * (32400 * Mp *
            Real.sqrt (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              Real.log (8 * (m : ℝ)) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = (1 / 200 : ℝ) * Mp *
            Real.sqrt ((259200000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) / (m : ℝ)) := by
          have heq : (259200000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
              (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) / (m : ℝ) =
              (259200000 * Real.log (2 * K * (u : ℝ))) ^ 2 *
                (K * (u : ℝ) * max 1 (Real.log (Ncard : ℝ)) *
                  Real.log (8 * (m : ℝ)) / (m : ℝ)) := by ring
          rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
      _ ≤ (1 / 200 : ℝ) * Mp * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.sqrt_le_one, div_le_one hm_pos]; exact hlog8m_budget
      _ = (1 / 200 : ℝ) * Mp := mul_one _
  have hpart2 : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q ≤
      (1 / 200 : ℝ) * Mp := by
    have h2p2_ge : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := by
      have h1 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans ((Real.sqrt_eq_rpow 2).le.trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)))
    have hinv_le : ((2 : ℝ) ^ (p / 2))⁻¹ ≤ 3 / 4 := by
      rw [inv_le_comm₀ (Real.rpow_pos_of_pos zero_lt_two _) (by norm_num)]; linarith
    have hfac : ∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k * Real.sqrt q ≤
        (40 * Mp * (Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ))) *
          ∑ k : Fin L, (3 / 4 : ℝ) ^ (k : ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp [σ]; rw [hsk_p2 k.val]
      have hsqMp_le : Real.sqrt Mp ≤ Mp := by
        have h := Real.sqrt_le_sqrt (show Mp ≤ Mp ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at h
      have hpow_le : (((2 : ℝ) ^ (p / 2)) ^ k.val)⁻¹ ≤ (3 / 4 : ℝ) ^ k.val := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv_le k.val
      have hrew : (8 / Real.sqrt (m : ℝ)) *
          (5 * Real.sqrt Mp * (Real.sqrt (K * (u : ℝ)) / ((2 : ℝ) ^ (p / 2)) ^ k.val)) *
          Real.sqrt q =
          40 * Real.sqrt Mp * (Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ)) *
            (((2 : ℝ) ^ (p / 2)) ^ k.val)⁻¹ := by ring
      rw [hrew]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqMp_le (by norm_num)) (by positivity))
        hpow_le (by positivity) (by positivity)
    have hgeom : ∑ k : Fin L, (3 / 4 : ℝ) ^ (k : ℕ) ≤ 4 :=
      (geom_sum_fin_le (r := 3 / 4) (by norm_num) (by norm_num) L).trans_eq (by norm_num)
    have hq_ratio : Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ) ≤ 1 / 32000 := by
      rw [← Real.sqrt_mul hKu_pos.le, ← Real.sqrt_div (by positivity)]
      exact (Real.sqrt_le_sqrt hq_le).trans_eq (Real.sqrt_sq (by norm_num))
    have hstep : 40 * Mp * (Real.sqrt (K * (u : ℝ)) * Real.sqrt q / Real.sqrt (m : ℝ)) *
        ∑ k : Fin L, (3 / 4 : ℝ) ^ (k : ℕ) ≤ 40 * Mp * (1 / 32000 : ℝ) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_ratio (by positivity)) hgeom
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    linarith
  linarith

private lemma layerB_rademacher_chaining {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype I] {D : I → Ω → ℂ}
    (hD_meas : ∀ i, Measurable (D i)) (hD_ub : IsUniformlyBoundedSystem D)
    {K p : ℝ} (hK : 1 ≤ K) (hB : IsBesselSystem μ D K) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {u m : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ Fintype.card I) (hm1 : 1 ≤ m)
    (hlog8m_budget : (259200000 : ℝ) ^ 2 * (K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ))
    {q : ℝ} (hq1 : 1 ≤ q) (hq_le : K * (u : ℝ) * q / (m : ℝ) ≤ (1 / 32000 : ℝ) ^ 2)
    (F : Finset (Ω → ℂ)) (hF : F.Nonempty)
    (hF_prop : ∀ f ∈ F, f ∈ sparseSet D u ∧ lpNorm f (ENNReal.ofReal p) μ = 1)
    {ξ : Fin m → Ω} (hξ2u : IsSparseLpUniversalDiscretization μ 2 D (2 * u) ξ) :
    (rademacherAvg (fun ε : Fin m → Bool ↦
      (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) *
        ‖f (ξ j)‖ ^ p|) ^ q)) ^ (1 / q) ≤
      (1 / 50 : ℝ) * (1 + F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  have hlog8m_ge1 : 1 ≤ Real.log (8 * (m : ℝ)) := by
    have h8m : Real.exp 1 ≤ 8 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1; linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h8m
  set S₀ : ℝ := (K * (u : ℝ)) ^ (1 / p)
  have hS₀_ge1 : 1 ≤ S₀ := Real.one_le_rpow hKu_ge1 (by positivity)
  have hS₀_pos : 0 < S₀ := zero_lt_one.trans_le hS₀_ge1
  have hS₀_le_Ku : S₀ ≤ K * (u : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hKu_ge1 ((div_le_one hp0).mpr hp1)).trans_eq
      (Real.rpow_one _)
  have hS₀_p : S₀ ^ p = K * (u : ℝ) := by
    dsimp [S₀]; rw [← Real.rpow_mul hKu_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  let h : (Ω → ℂ) → Ω → ℝ := fun f x ↦ ‖f x‖ ^ p
  set Zξ : ℝ := F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|
  have hZ0 : 0 ≤ Zξ :=
    (abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
      |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|) hF.choose_spec)
  set Mp : ℝ := max 1 (F.sup' hF fun f ↦ (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j))
  have hMp_ge1 : 1 ≤ Mp := le_max_left _ _
  have hMp_le : Mp ≤ 1 + Zξ := by
    refine max_le (by linarith) (Finset.sup'_le hF _ fun f hf ↦ ?_)
    have h1 : |(1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j) - 1| ≤ Zξ := by
      dsimp only [h]
      exact le_finset_sup' hF (fun g ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖g (ξ j)‖ ^ p - 1|) hf
    linarith [(abs_le.mp h1).2]
  have hemp_le_Mp : ∀ f, (f = 0 ∨ f ∈ F) → (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j) ≤ Mp := by
    intro f hf
    rcases hf with rfl | hf
    · simp [h, Real.zero_rpow hp0.ne']; linarith
    · exact (le_finset_sup' hF (fun g ↦ (1 / (m : ℝ)) * ∑ j : Fin m, h g (ξ j)) hf).trans
        (le_max_right _ _)
  let L : ℕ := Nat.clog 2 (Nat.ceil (160000 * S₀)) + 1
  have hL_ge2 : 2 ≤ L := by
    have hceil : 1 < Nat.ceil (160000 * S₀) := Nat.lt_ceil.mpr (by norm_num; linarith)
    have hclog : 1 ≤ Nat.clog 2 (Nat.ceil (160000 * S₀)) := Nat.clog_pos one_lt_two hceil
    omega
  have hL_le : (L : ℝ) ≤ 40 * Real.log (2 * K * (u : ℝ)) := by
    have hpow_lt : (2 : ℕ) ^ (L - 2) < Nat.ceil (160000 * S₀) := by
      by_contra hle; push Not at hle
      have h1 : Nat.clog 2 (Nat.ceil (160000 * S₀)) ≤ L - 2 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hle
      omega
    have hpow_lt_r : (2 : ℝ) ^ (L - 2) < 160001 * (K * (u : ℝ)) := by
      have h1 : ((2 : ℕ) ^ (L - 2) : ℝ) < (Nat.ceil (160000 * S₀) : ℝ) := by exact_mod_cast hpow_lt
      have h2 : (Nat.ceil (160000 * S₀) : ℝ) < 160000 * S₀ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      push_cast at h1; linarith
    have hlog_lt : ((L - 2 : ℕ) : ℝ) * Real.log 2 < Real.log (160001 * (K * (u : ℝ))) := by
      have h := Real.log_lt_log (by positivity) hpow_lt_r; rwa [Real.log_pow] at h
    have hlog160001 : Real.log 160001 ≤ 18 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num) (show (160001 : ℝ) ≤ (2 : ℝ) ^ (18 : ℕ) by norm_num)
      rwa [Real.log_pow] at h
    have hsplit : Real.log (160001 * (K * (u : ℝ))) = Real.log 160001 + Real.log (K * (u : ℝ)) :=
      Real.log_mul (by norm_num) hKu_pos.ne'
    have hLm2 : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub hL_ge2]; norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2Ku_split : Real.log (2 * K * (u : ℝ)) = Real.log 2 + Real.log (K * (u : ℝ)) := by
      rw [mul_assoc, Real.log_mul two_ne_zero hKu_pos.ne']
    have hlogKu0 : 0 ≤ Real.log (K * (u : ℝ)) := Real.log_nonneg hKu_ge1
    rw [hLm2, hsplit] at hlog_lt
    have hL_lt : (L : ℝ) < 20 + Real.log (K * (u : ℝ)) / Real.log 2 := by
      have h1 : ((L : ℝ) - 2) * Real.log 2 < 18 * Real.log 2 + Real.log (K * (u : ℝ)) := by linarith
      have h2 : (L : ℝ) - 2 < (18 * Real.log 2 + Real.log (K * (u : ℝ))) / Real.log 2 :=
        (lt_div_iff₀ hlog2_pos).mpr h1
      have h3 : (18 * Real.log 2 + Real.log (K * (u : ℝ))) / Real.log 2 =
          18 + Real.log (K * (u : ℝ)) / Real.log 2 := by field_simp [hlog2_pos.ne']
      linarith
    have hdiv_le : Real.log (K * (u : ℝ)) / Real.log 2 ≤ 2 * Real.log (K * (u : ℝ)) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith [log_two_gt_half]
    rw [hlog2Ku_split]; nlinarith [log_two_gt_half]
  let s : ℕ → ℝ := fun k ↦ S₀ / (2 : ℝ) ^ k
  have hs_pos : ∀ k, 0 < s k := fun k ↦ div_pos hS₀_pos (by positivity)
  have hsL_le : s L ≤ 1 / 160000 := by
    have h1 : 160000 * S₀ ≤ (2 : ℝ) ^ (L - 1) := by
      have hc : Nat.ceil (160000 * S₀) ≤ 2 ^ Nat.clog 2 (Nat.ceil (160000 * S₀)) :=
        Nat.le_pow_clog one_lt_two _
      have hc_r : (Nat.ceil (160000 * S₀) : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by
        have : L - 1 = Nat.clog 2 (Nat.ceil (160000 * S₀)) := by omega
        rw [this]; exact_mod_cast hc
      exact (Nat.le_ceil _).trans hc_r
    have h2 : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    dsimp [s]; rw [h2, div_le_iff₀ (by positivity)]; linarith
  have hs_pow_p : ∀ k : ℕ, (s k) ^ p = K * (u : ℝ) / ((2 : ℝ) ^ p) ^ k := fun k ↦ by
    dsimp [s]; rw [Real.div_rpow hS₀_pos.le (by positivity), hS₀_p]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ),
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  let eStep : ℕ → ℕ := fun k ↦
    Nat.floor (32768 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ))) + 1
  let E : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range n, eStep j
  have hE_le : ∀ k : ℕ, (E k : ℝ) ≤
      32769 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := by
    intro k
    induction k with
    | zero => simp only [E, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]; positivity
    | succ k ih =>
      have hek : (eStep k : ℝ) ≤ 32769 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := by
        have hfl : (Nat.floor (32768 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ))) : ℝ) ≤
            32768 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := Nat.floor_le (by positivity)
        have h2p_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ k :=
          one_le_pow₀ (Real.one_le_rpow one_le_two hp0.le)
        have hprod1 : (1 : ℝ) ≤ ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := by
          nlinarith [mul_le_mul h2p_ge1 hMp_ge1 zero_le_one (by positivity)]
        dsimp [eStep]; push_cast; linarith
      have h2le2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hp1
      have hEsucc : (E (k + 1) : ℝ) = (E k : ℝ) + (eStep k : ℝ) := by
        simp [E, Finset.sum_range_succ]
      rw [hEsucc, pow_succ]
      have hnn : 0 ≤ 32769 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := by positivity
      nlinarith
  have hnet_exists : ∀ k : ℕ, ∃ Nk : Finset (Ω → ℂ),
      (k = 0 → Nk = {0}) ∧ (k ≠ 0 → Nk ⊆ F) ∧
      Nk.card ≤ (4 * Fintype.card I + 1) ^ E k ∧
      ∀ f ∈ F, ∃ g ∈ Nk, ∀ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ≤ s k := by
    intro k
    induction k with
    | zero =>
      refine ⟨{0}, fun _ ↦ rfl, fun h ↦ (h rfl).elim, by simp [E],
        fun f hf ↦ ⟨0, by simp, fun j ↦ ?_⟩⟩
      simp only [Pi.zero_apply, sub_zero, s, pow_zero, div_one]
      have hsup := bessel_sup_norm_le_lp hD_meas hD_ub hK hB hp1 hp2 hu1 (hF_prop f hf).1 (ξ j)
      rwa [(hF_prop f hf).2, mul_one] at hsup
    | succ k ih =>
      rcases ih with ⟨Nk, hNk0, hNksub, hNk_card, hNk_cov⟩
      set Rk : ℝ := Real.sqrt (32 * K * (u : ℝ) * Mp * (s k) ^ (2 - p))
      have hRk_pos : 0 < Rk := Real.sqrt_pos.mpr (by
        have : 0 < (s k) ^ (2 - p) := Real.rpow_pos_of_pos (hs_pos k) _; positivity)
      have hRk_sq : Rk ^ 2 = 32 * K * (u : ℝ) * Mp * (s k) ^ (2 - p) :=
        Real.sq_sqrt (by have := Real.rpow_nonneg (hs_pos k).le (2 - p); positivity)
      rcases maurey_linf_covering hm1 (fun i j ↦ D i (ξ j)) (fun i j ↦ hD_ub i (ξ j))
          hRk_pos (half_pos (hs_pos (k + 1))) with ⟨𝒜, h𝒜_card, h𝒜_cov⟩
      have hexp_eq : 64 * Rk ^ 2 * Real.log (8 * (m : ℝ)) / (s (k + 1) / 2) ^ 2 =
          32768 * ((2 : ℝ) ^ p) ^ k * Mp * Real.log (8 * (m : ℝ)) := by
        have hs1 : s (k + 1) / 2 = s k / 4 := by dsimp [s]; rw [pow_succ]; ring
        rw [hs1, hRk_sq, div_pow]
        have hpow_div : (s k) ^ (2 - p) / (s k) ^ 2 = 1 / (s k) ^ p := by
          rw [← Real.rpow_two (s k), ← Real.rpow_sub (hs_pos k),
            show (2 - p) - 2 = -p by ring, Real.rpow_neg (hs_pos k).le, one_div]
        have hsimp : 64 * (32 * K * (u : ℝ) * Mp * (s k) ^ (2 - p)) * Real.log (8 * (m : ℝ)) /
            ((s k) ^ 2 / 4 ^ 2) =
            32768 * K * (u : ℝ) * Mp * Real.log (8 * (m : ℝ)) *
              ((s k) ^ (2 - p) / (s k) ^ 2) := by ring
        rw [hsimp, hpow_div, hs_pow_p k]
        field_simp [hKu_pos.ne', (pow_pos (Real.rpow_pos_of_pos zero_lt_two p) k).ne']
      have h𝒜_card' : 𝒜.card ≤ (4 * Fintype.card I + 1) ^ eStep k := by
        dsimp [eStep]; rwa [hexp_eq] at h𝒜_card
      have hchild : ∀ g ∈ Nk, ∃ Cg : Finset (Ω → ℂ),
          Cg ⊆ F ∧ Cg.card ≤ (4 * Fintype.card I + 1) ^ eStep k ∧
          ∀ f ∈ F, (∀ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ≤ s k) →
            ∃ f' ∈ Cg, ∀ j : Fin m, ‖f (ξ j) - f' (ξ j)‖ ≤ s (k + 1) := by
        intro g hgNk
        have hg_or : g = 0 ∨ g ∈ F := by
          by_cases hk0 : k = 0
          · left; exact Finset.mem_singleton.mp ((hNk0 hk0) ▸ hgNk)
          · right; exact hNksub hk0 hgNk
        have hg_sp : g ∈ sparseSet D u := by
          rcases hg_or with rfl | hgF
          · exact zero_mem_sparseSet D u
          · exact (hF_prop g hgF).1
        let Fg : Finset (Ω → ℂ) := F.filter fun f ↦ ∀ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ≤ s k
        let 𝒜g : Finset (Fin m → ℂ) := 𝒜.image fun y j ↦ g (ξ j) + y j
        have hFg_cov : ∀ f ∈ Fg, ∃ z ∈ 𝒜g, ∀ j : Fin m, ‖f (ξ j) - z j‖ ≤ s (k + 1) / 2 := by
          intro f hfFg
          rcases Finset.mem_filter.mp hfFg with ⟨hfF, hf_close⟩
          have hsub_sp : f - g ∈ sparseSet D (2 * u) := by
            rw [two_mul]; exact sub_mem_sparseSet (hF_prop f hfF).1 hg_sp
          have hl2_emp : (1 / 2 : ℝ) * lpNorm (f - g) 2 μ ^ (2 : ℝ) ≤
              (1 / (m : ℝ)) * ∑ j : Fin m, ‖(f - g) (ξ j)‖ ^ (2 : ℝ) := by
            have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
            simpa [htwo] using (hξ2u.2 (f - g) hsub_sp).1
          have hpt_2 : ∀ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ^ (2 : ℝ) ≤
              (s k) ^ (2 - p) * (4 * (h f (ξ j) + h g (ξ j))) := fun j ↦ by
            have h2p : ‖f (ξ j) - g (ξ j)‖ ^ (2 : ℝ) ≤
                (s k) ^ (2 - p) * ‖f (ξ j) - g (ξ j)‖ ^ p := by
              rcases eq_or_lt_of_le (norm_nonneg (f (ξ j) - g (ξ j))) with h0 | hpos
              · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow hp0.ne', mul_zero]
              · have hsp : (2 : ℝ) = (2 - p) + p := by ring
                conv_lhs => rw [hsp, Real.rpow_add hpos]
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hpos.le (hf_close j) (sub_nonneg.mpr hp2))
                  (Real.rpow_nonneg hpos.le p)
            have hsum_p : ‖f (ξ j) - g (ξ j)‖ ^ p ≤ 4 * (h f (ξ j) + h g (ξ j)) := by
              have htri : ‖f (ξ j) - g (ξ j)‖ ≤ 2 * max ‖f (ξ j)‖ ‖g (ξ j)‖ := by
                have h1 := norm_sub_le (f (ξ j)) (g (ξ j))
                linarith [le_max_left ‖f (ξ j)‖ ‖g (ξ j)‖, le_max_right ‖f (ξ j)‖ ‖g (ξ j)‖]
              have hmax_p : (max ‖f (ξ j)‖ ‖g (ξ j)‖) ^ p ≤ h f (ξ j) + h g (ξ j) := by
                rcases le_total ‖f (ξ j)‖ ‖g (ξ j)‖ with hle | hle
                · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (f (ξ j))) p]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (g (ξ j))) p]
              have h2p_le4 : (2 : ℝ) ^ p ≤ 4 :=
                (Real.rpow_le_rpow_of_exponent_le one_le_two hp2).trans_eq (by norm_num)
              calc
                ‖f (ξ j) - g (ξ j)‖ ^ p
                  ≤ (2 * max ‖f (ξ j)‖ ‖g (ξ j)‖) ^ p :=
                    Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
                _ = (2 : ℝ) ^ p * (max ‖f (ξ j)‖ ‖g (ξ j)‖) ^ p :=
                    Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _))
                _ ≤ 4 * (h f (ξ j) + h g (ξ j)) :=
                    mul_le_mul h2p_le4 hmax_p
                      (Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) p) (by norm_num)
            exact h2p.trans (mul_le_mul_of_nonneg_left hsum_p
              (Real.rpow_nonneg (hs_pos k).le _))
          have hl2_sq_le : lpNorm (f - g) 2 μ ^ 2 ≤ 16 * Mp * (s k) ^ (2 - p) := by
            have hemp_sum : (1 / (m : ℝ)) * ∑ j : Fin m, ‖(f - g) (ξ j)‖ ^ (2 : ℝ) ≤
                8 * Mp * (s k) ^ (2 - p) := by
              calc
                (1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j) - g (ξ j)‖ ^ (2 : ℝ)
                  ≤ (1 / (m : ℝ)) * ∑ j : Fin m,
                      ((s k) ^ (2 - p) * (4 * (h f (ξ j) + h g (ξ j)))) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt_2 j) (by positivity)
                _ = 4 * (s k) ^ (2 - p) *
                      (((1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j)) +
                       ((1 / (m : ℝ)) * ∑ j : Fin m, h g (ξ j))) := by
                    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
                _ ≤ 4 * (s k) ^ (2 - p) * (Mp + Mp) :=
                    mul_le_mul_of_nonneg_left
                      (add_le_add (hemp_le_Mp f (Or.inr hfF)) (hemp_le_Mp g hg_or))
                      (by have := Real.rpow_nonneg (hs_pos k).le (2 - p); positivity)
                _ = 8 * Mp * (s k) ^ (2 - p) := by ring
            rw [Real.rpow_two] at hl2_emp; linarith
          rcases mem_sparseSet_iff_exists_sum.mp hsub_sp with ⟨J, a, hJ, hsum⟩
          let a' : I → ℂ := fun i ↦ if i ∈ J then a i else 0
          have ha'_sum : ∑ i : I, ‖a' i‖ ≤ Rk := by
            have h1 : ∑ i : I, ‖a' i‖ = ∑ j ∈ J, ‖a j‖ := by
              rw [← Finset.sum_subset (Finset.subset_univ J)]
              · exact Finset.sum_congr rfl fun i hi ↦ by simp [a', hi]
              · intro i _ hi; simp [a', hi]
            rw [h1]
            have h2 := bessel_sum_norm_le hB hJ a
            rw [hsum] at h2
            have hsq_b : (Real.sqrt (K * ((2 * u : ℕ) : ℝ)) * lpNorm (f - g) 2 μ) ^ 2 ≤
                Rk ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), hRk_sq, Nat.cast_mul, Nat.cast_ofNat]
              have := mul_le_mul_of_nonneg_left hl2_sq_le
                (show 0 ≤ K * (2 * (u : ℝ)) by positivity)
              linarith
            exact h2.trans ((le_abs_self _).trans (abs_le_of_sq_le_sq hsq_b hRk_pos.le))
          rcases h𝒜_cov a' ha'_sum with ⟨y, hy𝒜, hy⟩
          refine ⟨fun j ↦ g (ξ j) + y j, Finset.mem_image_of_mem _ hy𝒜, fun j ↦ ?_⟩
          have hfg_eq : f (ξ j) - g (ξ j) = ∑ i : I, a' i * D i (ξ j) := by
            have hev : (f - g) (ξ j) = (∑ i ∈ J, a i • D i) (ξ j) := congrFun hsum.symm (ξ j)
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev
            rw [hev, ← Finset.sum_subset (Finset.subset_univ J)]
            · exact Finset.sum_congr rfl fun i hi ↦ by simp [a', hi]
            · intro i _ hi; simp [a', hi]
          have hdiff : f (ξ j) - (g (ξ j) + y j) = (∑ i : I, a' i * D i (ξ j)) - y j := by
            rw [← hfg_eq]; ring
          rw [hdiff]; exact hy j
        rcases net_subset_of_ambient_net Fg (fun f j ↦ f (ξ j)) 𝒜g hFg_cov with
          ⟨Cg, hCg_sub, hCg_card, hCg_cov⟩
        refine ⟨Cg, hCg_sub.trans (Finset.filter_subset _ _),
          hCg_card.trans (Finset.card_image_le.trans h𝒜_card'), fun f hfF hcl ↦
          hCg_cov f (Finset.mem_filter.mpr ⟨hfF, hcl⟩)⟩
      choose Cg hCg_sub hCg_card hCg_cov using hchild
      let Nk1 : Finset (Ω → ℂ) := Nk.attach.biUnion fun g ↦ Cg g.val g.property
      refine ⟨Nk1, fun h0 ↦ (Nat.succ_ne_zero k h0).elim, fun _ f hf ↦ ?_, ?_, fun f hf ↦ ?_⟩
      · rcases Finset.mem_biUnion.mp hf with ⟨g, _, hfg⟩; exact hCg_sub g.val g.property hfg
      · calc
          Nk1.card ≤ ∑ g ∈ Nk.attach, (Cg g.val g.property).card := Finset.card_biUnion_le
          _ ≤ ∑ _g ∈ Nk.attach, (4 * Fintype.card I + 1) ^ eStep k :=
              Finset.sum_le_sum fun g _ ↦ hCg_card g.val g.property
          _ = Nk.card * (4 * Fintype.card I + 1) ^ eStep k := by simp
          _ ≤ (4 * Fintype.card I + 1) ^ E k * (4 * Fintype.card I + 1) ^ eStep k :=
              Nat.mul_le_mul_right _ hNk_card
          _ = (4 * Fintype.card I + 1) ^ E (k + 1) := by
              rw [← pow_add]; simp [E, Finset.sum_range_succ]
      · rcases hNk_cov f hf with ⟨g, hgNk, hfg⟩
        rcases hCg_cov g hgNk f hf hfg with ⟨f', hf'C, hff'⟩
        exact ⟨f', Finset.mem_biUnion.mpr ⟨⟨g, hgNk⟩, Finset.mem_attach _ _, hf'C⟩, hff'⟩
  choose Nraw hN0 hNsub hNcard hNcov using hnet_exists
  let N : Fin (L + 1) → Finset (Ω → ℂ) := fun k ↦ Nraw k.val
  let π : Fin (L + 1) → (Ω → ℂ) → (Ω → ℂ) := fun k f ↦
    if hf : f ∈ F then (hNcov k.val f hf).choose else 0
  have hπ_mem : ∀ k : Fin (L + 1), ∀ f ∈ F, π k f ∈ N k := fun k f hf ↦ by
    simp only [π, hf, ↓reduceDIte, N]; exact (hNcov k.val f hf).choose_spec.1
  have hπ_dist : ∀ k : Fin (L + 1), ∀ f ∈ F, ∀ j : Fin m, ‖f (ξ j) - π k f (ξ j)‖ ≤ s k.val :=
    fun k f hf j ↦ by simp only [π, hf, ↓reduceDIte]; exact (hNcov k.val f hf).choose_spec.2 j
  have hπ_or : ∀ k : Fin (L + 1), ∀ f ∈ F, π k f = 0 ∨ π k f ∈ F := fun k f hf ↦ by
    by_cases hk : k.val = 0
    · left; exact Finset.mem_singleton.mp ((hN0 k.val hk) ▸ hπ_mem k f hf)
    · right; exact hNsub k.val hk (hπ_mem k f hf)
  let σ : Fin L → ℝ := fun k ↦ 5 * Real.sqrt Mp * (s k.val) ^ (p / 2)
  have hσ0 : ∀ k : Fin L, 0 ≤ σ k := fun k ↦ by
    have := Real.rpow_nonneg (hs_pos k.val).le (p / 2); positivity
  have hp2_mul : p / 2 * ((2 : ℕ) : ℝ) = p := by norm_num
  have hlink : ∀ k : Fin L, ∀ f ∈ F,
      (1 / (m : ℝ)) * ∑ j : Fin m,
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2 ≤ (σ k) ^ 2 := by
    intro k f hf
    have hdiff_j : ∀ j : Fin m,
        ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ≤ (3 / 2) * s k.val := by
      intro j
      have hs_half : s (k.val + 1) = s k.val / 2 := by dsimp [s]; rw [pow_succ]; ring
      have htri : ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ≤
          ‖f (ξ j) - π k.succ f (ξ j)‖ + ‖f (ξ j) - π k.castSucc f (ξ j)‖ := by
        have heq : π k.succ f (ξ j) - π k.castSucc f (ξ j) =
            -(f (ξ j) - π k.succ f (ξ j)) + (f (ξ j) - π k.castSucc f (ξ j)) := by ring
        rw [heq]
        exact (norm_add_le (-(f (ξ j) - π k.succ f (ξ j)))
          (f (ξ j) - π k.castSucc f (ξ j))).trans_eq (by rw [norm_neg])
      have h1 : ‖f (ξ j) - π k.succ f (ξ j)‖ ≤ s (k.val + 1) := hπ_dist k.succ f hf j
      have h2 : ‖f (ξ j) - π k.castSucc f (ξ j)‖ ≤ s k.val := hπ_dist k.castSucc f hf j
      linarith only [htri, hs_half, h1, h2]
    have h32_p : (3 / 2 : ℝ) ^ p ≤ 9 / 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans_eq (by norm_num)
    have hpt_j : ∀ j : Fin m,
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2 ≤
          9 * (s k.val) ^ p * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) := fun j ↦ by
      have h1 := abs_rpow_sub_rpow_sq_le hp1 hp2 (π k.succ f (ξ j)) (π k.castSucc f (ξ j))
      rw [sq_abs] at h1
      have h2 : ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ^ p ≤ (9 / 4) * (s k.val) ^ p := by
        calc
          ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ^ p
            ≤ ((3 / 2) * s k.val) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hdiff_j j) hp0.le
          _ = (3 / 2 : ℝ) ^ p * (s k.val) ^ p := Real.mul_rpow (by norm_num) (hs_pos k.val).le
          _ ≤ (9 / 4) * (s k.val) ^ p :=
              mul_le_mul_of_nonneg_right h32_p (Real.rpow_nonneg (hs_pos k.val).le p)
      have hp2_le4 : p ^ 2 ≤ 4 := by nlinarith only [hp1, hp2]
      have hnn : 0 ≤ h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j) :=
        add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)
      calc
        (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2
          ≤ p ^ 2 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) *
              ‖π k.succ f (ξ j) - π k.castSucc f (ξ j)‖ ^ p := h1
        _ ≤ 4 * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) * ((9 / 4) * (s k.val) ^ p) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hp2_le4 hnn) h2
              (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
        _ = 9 * (s k.val) ^ p * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j)) := by ring
    calc
      (1 / (m : ℝ)) * ∑ j : Fin m, (h (π k.succ f) (ξ j) - h (π k.castSucc f) (ξ j)) ^ 2
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m,
            (9 * (s k.val) ^ p * (h (π k.succ f) (ξ j) + h (π k.castSucc f) (ξ j))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt_j j) (by positivity)
      _ = 9 * (s k.val) ^ p *
            (((1 / (m : ℝ)) * ∑ j : Fin m, h (π k.succ f) (ξ j)) +
             ((1 / (m : ℝ)) * ∑ j : Fin m, h (π k.castSucc f) (ξ j))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      _ ≤ 9 * (s k.val) ^ p * (Mp + Mp) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hemp_le_Mp _ (hπ_or k.succ f hf))
              (hemp_le_Mp _ (hπ_or k.castSucc f hf)))
            (by have := Real.rpow_nonneg (hs_pos k.val).le p; positivity)
      _ ≤ (σ k) ^ 2 := by
          dsimp [σ]
          have hsp : ((s k.val) ^ (p / 2)) ^ 2 = (s k.val) ^ p := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hs_pos k.val).le, hp2_mul]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hMp_ge1]), hsp]
          nlinarith only [hMp_ge1, Real.rpow_nonneg (hs_pos k.val).le p]
  let τ : ℝ := (1 / 100 : ℝ) * Mp
  have htail : ∀ f ∈ F,
      (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - h (π (Fin.last L) f) (ξ j)| ≤ τ := by
    intro f hf
    set g := π (Fin.last L) f
    have hg_or : g = 0 ∨ g ∈ F := hπ_or (Fin.last L) f hf
    have hsLp2 : (s L) ^ (p / 2) ≤ 1 / 400 := by
      have hsL1 : s L ≤ 1 := hsL_le.trans (by norm_num)
      calc
        (s L) ^ (p / 2) ≤ (s L) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (hs_pos L) hsL1 (by linarith only [hp1])
        _ ≤ (1 / 160000 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (hs_pos L).le hsL_le (by norm_num)
        _ = 1 / 400 := by
          rw [← Real.sqrt_eq_rpow, show (1 / 160000 : ℝ) = (1 / 400 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hpt : ∀ j : Fin m,
        |h f (ξ j) - h g (ξ j)| ≤ (1 / 200 : ℝ) * Real.sqrt (h f (ξ j) + h g (ξ j)) := by
      intro j
      have h1 := abs_rpow_sub_rpow_sq_le hp1 hp2 (f (ξ j)) (g (ξ j))
      have h2 : ‖f (ξ j) - g (ξ j)‖ ^ p ≤ (s L) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hπ_dist (Fin.last L) f hf j) hp0.le
      have hp2_le4 : p ^ 2 ≤ 4 := by nlinarith only [hp1, hp2]
      have hnn : 0 ≤ h f (ξ j) + h g (ξ j) :=
        add_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p)
      have hsq : |h f (ξ j) - h g (ξ j)| ^ 2 ≤
          ((1 / 200 : ℝ) * Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2 := by
        have hsLp : (s L) ^ p ≤ (1 / 400 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.rpow_nonneg (hs_pos L).le _) hsLp2 2
          rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hs_pos L).le, hp2_mul] at this
        calc
          |h f (ξ j) - h g (ξ j)| ^ 2
            ≤ p ^ 2 * (h f (ξ j) + h g (ξ j)) * ‖f (ξ j) - g (ξ j)‖ ^ p := h1
          _ ≤ 4 * (h f (ξ j) + h g (ξ j)) * (1 / 400 : ℝ) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hp2_le4 hnn) (h2.trans hsLp)
                (Real.rpow_nonneg (norm_nonneg _) p) (by positivity)
          _ = ((1 / 200 : ℝ) * Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hnn]; ring
      simpa [abs_abs] using abs_le_of_sq_le_sq hsq (by positivity)
    have hcs : (1 / (m : ℝ)) * ∑ j : Fin m, Real.sqrt (h f (ξ j) + h g (ξ j)) ≤ 2 * Mp := by
      have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin m))
        (fun j ↦ Real.sqrt (h f (ξ j) + h g (ξ j)))
      simp only [Finset.card_univ, Fintype.card_fin] at hsq
      have havg_sq : ((1 / (m : ℝ)) * ∑ j : Fin m, Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2 ≤
          (2 * Mp) ^ 2 := by
        calc
          ((1 / (m : ℝ)) * ∑ j : Fin m, Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2
            = (1 / (m : ℝ) ^ 2) * (∑ j : Fin m, Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2 := by ring
          _ ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) * ∑ j : Fin m, (h f (ξ j) + h g (ξ j))) := by
              have hrew : ∀ j : Fin m, (Real.sqrt (h f (ξ j) + h g (ξ j))) ^ 2 =
                  h f (ξ j) + h g (ξ j) := fun j ↦ Real.sq_sqrt (add_nonneg
                (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (norm_nonneg _) p))
              simp_rw [hrew] at hsq
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j)) +
              ((1 / (m : ℝ)) * ∑ j : Fin m, h g (ξ j)) := by
              rw [Finset.sum_add_distrib]; field_simp [hm_pos.ne']
          _ ≤ Mp + Mp := add_le_add (hemp_le_Mp f (Or.inr hf)) (hemp_le_Mp g hg_or)
          _ ≤ (2 * Mp) ^ 2 := by nlinarith only [hMp_ge1]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq havg_sq (by positivity))
    calc
      (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - h g (ξ j)|
        ≤ (1 / (m : ℝ)) * ∑ j : Fin m, ((1 / 200 : ℝ) * Real.sqrt (h f (ξ j) + h g (ξ j))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = (1 / 200 : ℝ) * ((1 / (m : ℝ)) * ∑ j : Fin m, Real.sqrt (h f (ξ j) + h g (ξ j))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / 200 : ℝ) * (2 * Mp) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = τ := by dsimp [τ]; ring
  have hchain := rademacher_chaining_lq hm1 hq1 (by positivity : 0 ≤ τ) F hF
    (fun f j ↦ h f (ξ j)) N π hπ_mem (fun f hf j ↦ by
      have hm0 : π 0 f ∈ ({0} : Finset (Ω → ℂ)) := (hN0 0 rfl) ▸ hπ_mem 0 f hf
      rw [Finset.mem_singleton.mp hm0]
      simp [h, Real.zero_rpow hp0.ne'])
    σ hσ0 hlink htail
  have hsum_bound : (∑ k : Fin L, (8 / Real.sqrt (m : ℝ)) * σ k *
      (Real.sqrt (Real.log (2 * ((N k.castSucc).card * (N k.succ).card : ℝ))) +
        Real.sqrt q)) ≤ (1 / 100 : ℝ) * Mp :=
    layerB_chaining_sum_bound hp1 hp2 hK hMp_ge1 hu1 huN hm1 hL_le hlog8m_budget hq0 hq_le
      E hE_le (fun k ↦ (N k).card)
      (fun k ↦ Finset.Nonempty.card_pos ⟨π k hF.choose, hπ_mem k hF.choose hF.choose_spec⟩)
      (fun k ↦ hNcard k.val)
  calc
    (rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) *
          ‖f (ξ j)‖ ^ p|) ^ q)) ^ (1 / q)
      ≤ (1 / 100 : ℝ) * Mp + τ := hchain.trans (add_le_add hsum_bound le_rfl)
    _ = (1 / 50 : ℝ) * Mp := by dsimp [τ]; ring
    _ ≤ (1 / 50 : ℝ) * (1 + Zξ) := mul_le_mul_of_nonneg_left hMp_le (by norm_num)

/-- **Dai–Temlyakov random $L_p$-universal discretization for uniformly bounded Bessel systems**
($1 \le p \le 2$), proved directly under standard Lean axioms by bootstrapping Layer A ($L_2$)
via inductive Maurey $\ell_\infty^m$-nets and multi-scale Rademacher $L_q$-chaining. -/
theorem dai_temlyakov_bessel_lp_random_discretization_proved.{w₁, w₂} {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C c : ℝ, 1 < C ∧ 0 < c ∧
      ∀ {Ω : Type w₁} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {I : Type w₂} [Fintype I] (D : I → Ω → ℂ),
        (∀ i, Measurable (D i)) →
        IsUniformlyBoundedSystem D →
        ∀ {K : ℝ}, 1 ≤ K → IsBesselSystem μ D K →
        ∀ {u m : ℕ}, 1 ≤ u → u ≤ Fintype.card I → 1 ≤ m →
          C * K * (u : ℝ) * max 1 (Real.log (Fintype.card I)) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I)))) ≤
              (m : ℝ) →
          ENNReal.ofReal
            (1 - 2 * Real.exp
              (-(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2))) ≤
            (Measure.pi fun _ : Fin m ↦ μ)
              {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} := by
  rcases layerA_l2_random_discretization.{w₁, w₂} with ⟨C₂, c₂, hC₂, hc₂, hLayerA⟩
  let C₀ : ℝ := (259200000 : ℝ) ^ 2
  let c : ℝ := min (c₂ / 40) (1 / (64000 : ℝ) ^ 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let C : ℝ := max (16 * C₂) (max (70 * C₀ ^ 2) (2 / c))
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, c, hC_gt1, hc_pos, ?_⟩
  intro Ω _ μ _ I _ D hD_meas hD_ub K hK hB u m hu1 huN hm1 hthresh
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hu_r : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu1
  have hN1 : 1 ≤ Fintype.card I := hu1.trans huN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hKu_ge1 : 1 ≤ K * (u : ℝ) := by nlinarith
  have hKu_pos : 0 < K * (u : ℝ) := by positivity
  have hM1 : 1 ≤ max 1 (Real.log (Fintype.card I : ℝ)) := le_max_left _ _
  have hlog2Ku_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) :=
    log_two_gt_half.le.trans (Real.log_le_log zero_lt_two (by nlinarith))
  have hlog8m_budget : C₀ * (K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
      (Real.log (2 * K * (u : ℝ))) ^ 2) * Real.log (8 * (m : ℝ)) ≤ (m : ℝ) := by
    refine log_eight_mul_le_of_threshold (by norm_num [C₀]) hK hu1 hm1 ?_
    have h70_le_C : 70 * C₀ ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hfac_nn : 0 ≤ K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 *
        (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
      have : 0 ≤ Real.log (max 1 (Real.log (Fintype.card I : ℝ))) := Real.log_nonneg hM1
      positivity
    linarith [mul_le_mul_of_nonneg_right h70_le_C hfac_nn, hthresh]
  set u' : ℕ := min (2 * u) (Fintype.card I)
  have hu'1 : 1 ≤ u' := le_min (by omega) hN1
  have hu'N : u' ≤ Fintype.card I := min_le_right _ _
  have hu'_le_2u : (u' : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast min_le_left (2 * u) (Fintype.card I)
  have hthresh_A : C₂ * K * (u' : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
      (Real.log (2 * K * (u' : ℝ))) ^ 2 *
      (Real.log (2 * K * (u' : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) ≤
        (m : ℝ) := by
    have h2Ku'_le : 2 * K * (u' : ℝ) ≤ (2 * K * (u : ℝ)) ^ 2 := by nlinarith
    have hlog_u' : Real.log (2 * K * (u' : ℝ)) ≤ 2 * Real.log (2 * K * (u : ℝ)) := by
      have h := Real.log_le_log (by have : (1 : ℝ) ≤ u' := Nat.one_le_cast.mpr hu'1; positivity)
        h2Ku'_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have hlog_u'_nn : 0 ≤ Real.log (2 * K * (u' : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ u' := Nat.one_le_cast.mpr hu'1; nlinarith)
    have hsq_u' : (Real.log (2 * K * (u' : ℝ))) ^ 2 ≤ 4 * (Real.log (2 * K * (u : ℝ))) ^ 2 := by
      have h := pow_le_pow_left₀ hlog_u'_nn hlog_u' 2; linarith
    have hB_u' : Real.log (2 * K * (u' : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ))) ≤
        2 * (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
      linarith [Real.log_nonneg hM1]
    have h16C₂ : 16 * C₂ ≤ C := le_max_left _ _
    have hstep1 : C₂ * K * (u' : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u' : ℝ))) ^ 2 ≤
        8 * C₂ * K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
          (Real.log (2 * K * (u : ℝ))) ^ 2 := by
      have h1 : C₂ * K * (u' : ℝ) ≤ 2 * C₂ * K * (u : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hu'_le_2u (by positivity : 0 ≤ C₂ * K)]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
        0 ≤ max 1 (Real.log (Fintype.card I : ℝ)))
      have h3 := mul_le_mul h2 hsq_u' (sq_nonneg _) (by positivity)
      linarith
    have hstep2 : C₂ * K * (u' : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u' : ℝ))) ^ 2 *
        (Real.log (2 * K * (u' : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) ≤
        16 * C₂ * K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
          (Real.log (2 * K * (u : ℝ))) ^ 2 *
          (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
      have hnn : 0 ≤ Real.log (2 * K * (u' : ℝ)) +
          Real.log (max 1 (Real.log (Fintype.card I : ℝ))) := by linarith [Real.log_nonneg hM1]
      linarith [mul_le_mul hstep1 hB_u' hnn (by positivity)]
    have hstep3 : 16 * C₂ * K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
        (Real.log (2 * K * (u : ℝ))) ^ 2 *
        (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) ≤
        (m : ℝ) := by
      have hfac_nn : 0 ≤ K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
          (Real.log (2 * K * (u : ℝ))) ^ 2 *
          (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
        have : 0 ≤ Real.log (max 1 (Real.log (Fintype.card I : ℝ))) := Real.log_nonneg hM1
        positivity
      linarith [mul_le_mul_of_nonneg_right h16C₂ hfac_nn]
    exact hstep2.trans hstep3
  rcases hLayerA μ D hD_meas hD_ub hK hB hu'1 hu'N hm1 hthresh_A with
    ⟨G₂, hG₂_meas, hG₂_sub, hG₂_prob⟩
  let ν : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  have hG₂_2u : ∀ ξ ∈ G₂, IsSparseLpUniversalDiscretization μ 2 D (2 * u) ξ := fun ξ hξ ↦
    (isSparseLpUniversalDiscretization_min_card_iff μ 2 D (2 * u) ξ).mp (hG₂_sub hξ)
  have hG₂_tail : ν.real G₂ᶜ ≤ Real.exp (-(c₂ * (m : ℝ)) / (2 * K * (u : ℝ))) := by
    have hKu'_pos : 0 < K * (u' : ℝ) := by
      have : (1 : ℝ) ≤ u' := Nat.one_le_cast.mpr hu'1; positivity
    have hexp_le : Real.exp (-(c₂ * (m : ℝ)) / (K * (u' : ℝ))) ≤
        Real.exp (-(c₂ * (m : ℝ)) / (2 * K * (u : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hKu'_pos (by nlinarith)
    have h1 : ν G₂ᶜ ≤ ENNReal.ofReal (Real.exp (-(c₂ * (m : ℝ)) / (2 * K * (u : ℝ)))) :=
      hG₂_prob.trans (ENNReal.ofReal_le_ofReal hexp_le)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  set q : ℝ := c * (m : ℝ) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2)
  have hq1 : 1 ≤ q := by
    have h2c : 2 / c ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hB_ge : (1 / 2 : ℝ) ≤ Real.log (2 * K * (u : ℝ)) +
        Real.log (max 1 (Real.log (Fintype.card I : ℝ))) := by linarith [Real.log_nonneg hM1]
    have hden_pos : 0 < K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2 := by positivity
    have h1 : (2 / c) * (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2) * (1 / 2 : ℝ) ≤
        (m : ℝ) := by
      have hA_le : K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2 * (1 / 2 : ℝ) ≤
          K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) * (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ)))) := by
        have ha : K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2 ≤
            K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
              (Real.log (2 * K * (u : ℝ))) ^ 2 := by nlinarith
        linarith [mul_le_mul ha hB_ge (by norm_num) (by positivity)]
      have hc1 : (2 / c) * (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2 * (1 / 2 : ℝ)) ≤
          C * (K * (u : ℝ) * max 1 (Real.log (Fintype.card I : ℝ)) *
            (Real.log (2 * K * (u : ℝ))) ^ 2 *
            (Real.log (2 * K * (u : ℝ)) + Real.log (max 1 (Real.log (Fintype.card I : ℝ))))) :=
        mul_le_mul h2c hA_le (by positivity) (by linarith)
      linarith
    dsimp [q]; rw [one_le_div hden_pos]
    have hsimp : (2 / c) * (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2) * (1 / 2 : ℝ) =
        (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2) / c := by
      field_simp [hc_pos.ne']
    rw [hsimp, div_le_iff₀ hc_pos] at h1; linarith
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq_le : K * (u : ℝ) * q / (m : ℝ) ≤ (1 / 32000 : ℝ) ^ 2 := by
    have hc_le : c ≤ 1 / (64000 : ℝ) ^ 2 := min_le_right _ _
    have hq_simp : K * (u : ℝ) * q / (m : ℝ) = c / (Real.log (2 * K * (u : ℝ))) ^ 2 := by
      dsimp [q]; field_simp [hKu_pos.ne', hm_pos.ne', (by linarith :
        Real.log (2 * K * (u : ℝ)) ≠ 0)]
    rw [hq_simp, div_le_iff₀ (by positivity)]
    have hsq_ge : (1 / 4 : ℝ) ≤ (Real.log (2 * K * (u : ℝ))) ^ 2 := by nlinarith
    nlinarith
  have hexh : ∃ G : Set (Fin m → Ω), MeasurableSet G ∧
      G ⊆ {ξ : Fin m → Ω | IsSparseLpUniversalDiscretization μ p D u ξ} ∧
      ν Gᶜ ≤ ENNReal.ofReal (Real.exp (-q)) := by
    refine countable_exhaustion_discretization hD_meas hD_ub hK hB hp1 hp2 hu1 hm1 ?_
    intro F hF hF_prop
    set S₀ : ℝ := (K * (u : ℝ)) ^ (1 / p)
    have hS₀_p : S₀ ^ p = K * (u : ℝ) := by
      dsimp [S₀]; rw [← Real.rpow_mul hKu_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    let h : (Ω → ℂ) → Ω → ℝ := fun f x ↦ ‖f x‖ ^ p
    have hh_meas : ∀ f ∈ F, Measurable (h f) := fun f hf ↦
      (measurable_of_mem_sparseSet hD_meas (hF_prop f hf).1).norm.pow_const p
    have hh_bdd : ∀ f ∈ F, ∀ x, 0 ≤ h f x ∧ h f x ≤ K * (u : ℝ) := fun f hf x ↦ by
      refine ⟨Real.rpow_nonneg (norm_nonneg _) p, ?_⟩
      have hsup := bessel_sup_norm_le_lp hD_meas hD_ub hK hB hp1 hp2 hu1 (hF_prop f hf).1 x
      rw [(hF_prop f hf).2, mul_one] at hsup
      exact (Real.rpow_le_rpow (norm_nonneg _) hsup hp0.le).trans_eq hS₀_p
    have hh_mean : ∀ f ∈ F, ∫ x, h f x ∂μ = 1 := fun f hf ↦ by
      have hlp := lpNorm_rpow_eq_integral_sparse (μ := μ) hD_meas hp0 (hF_prop f hf).1
      rw [(hF_prop f hf).2, Real.one_rpow] at hlp; exact hlp.symm
    let Z : (Fin m → Ω) → ℝ := fun ξ ↦
      F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - 1)|
    have hZ_eq : ∀ ξ, Z ξ =
        F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1| := fun ξ ↦
      sup'_congr_fun hF fun f _ ↦ by
        simp [h, Finset.sum_sub_distrib, mul_sub, one_div, inv_mul_cancel₀ hm_pos.ne']
    have hZ_meas : Measurable Z :=
      measurable_finset_sup' hF fun f hf ↦ continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          ((hh_meas f hf).comp (measurable_pi_apply j)).sub measurable_const))
    have hZ0 : ∀ ξ, 0 ≤ Z ξ := fun ξ ↦
      (abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - 1)|) hF.choose_spec)
    have hZ_bdd : ∀ ξ, Z ξ ≤ K * (u : ℝ) + 1 := fun ξ ↦ by
      refine Finset.sup'_le hF _ fun f hf ↦ ?_
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
      calc
        (1 / (m : ℝ)) * |∑ j : Fin m, (h f (ξ j) - 1)|
          ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |h f (ξ j) - 1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (K * (u : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_le]; constructor <;> linarith [(hh_bdd f hf (ξ j)).1, (hh_bdd f hf (ξ j)).2])
              (by positivity)
        _ = K * (u : ℝ) + 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm_pos.ne']
    let W : (Fin m → Ω) → ℝ := fun ξ ↦
      (rademacherAvg (fun ε : Fin m → Bool ↦
        (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^ q)) ^
        (1 / q)
    have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ ↦ Real.rpow_nonneg (rademacherAvg_nonneg fun ε ↦
      Real.rpow_nonneg ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
        |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)) q) _
    have hW_triv : ∀ ξ, W ξ ≤ K * (u : ℝ) := fun ξ ↦ by
      have hpt : ∀ ε : Fin m → Bool,
          (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ≤
            K * (u : ℝ) := fun ε ↦ by
        refine Finset.sup'_le hF _ fun f hf ↦ ?_
        have habs_s : ∀ b : Bool, |rademacherSign b| = 1 := fun b ↦ by
          cases b
          · exact show |(-1 : ℝ)| = 1 by norm_num
          · exact show |(1 : ℝ)| = 1 by norm_num
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
        calc
          (1 / (m : ℝ)) * |∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|
            ≤ (1 / (m : ℝ)) * ∑ j : Fin m, |rademacherSign (ε j) * h f (ξ j)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = (1 / (m : ℝ)) * ∑ j : Fin m, h f (ξ j) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, habs_s, one_mul, abs_of_nonneg (hh_bdd f hf (ξ j)).1]
          _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, (K * (u : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hh_bdd f hf (ξ j)).2)
                (by positivity)
          _ = K * (u : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_pos.ne']
      have havg : rademacherAvg (fun ε : Fin m → Bool ↦
          (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^
            q) ≤ (K * (u : ℝ)) ^ q :=
        (rademacherAvg_mono fun ε ↦ Real.rpow_le_rpow
          ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
            |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec))
          (hpt ε) hq0.le).trans_eq (rademacherAvg_const _)
      have hr := Real.rpow_le_rpow (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg
        ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
          |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)) q)
        havg (one_div_nonneg.mpr hq0.le)
      rwa [← Real.rpow_mul hKu_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hr
    have hW_good : ∀ ξ ∈ G₂, W ξ ≤ (1 / 50 : ℝ) * (1 + Z ξ) := fun ξ hξG₂ ↦ by
      rw [hZ_eq ξ]
      exact layerB_rademacher_chaining hD_meas hD_ub hK hB hp1 hp2 hu1 huN hm1 hlog8m_budget
        hq1 hq_le F hF hF_prop (hG₂_2u ξ hξG₂)
    let f1 : (Fin m → Ω) → ℝ := fun ξ ↦ (1 / 50 : ℝ) * (1 + Z ξ)
    let f2 : (Fin m → Ω) → ℝ := G₂ᶜ.indicator (fun _ ↦ K * (u : ℝ))
    have hf1_m : Measurable f1 := measurable_const.mul (measurable_const.add hZ_meas)
    have hf2_m : Measurable f2 := measurable_const.indicator hG₂_meas.compl
    have hf1_0 : ∀ ξ, 0 ≤ f1 ξ := fun ξ ↦ by dsimp [f1]; linarith [hZ0 ξ]
    have hf2_0 : ∀ ξ, 0 ≤ f2 ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ G₂ᶜ <;> simp [f2, hξ, hKu_pos.le]
    have hf1_bdd : ∀ ξ, f1 ξ ≤ (1 / 50 : ℝ) * (1 + (K * (u : ℝ) + 1)) := fun ξ ↦ by
      dsimp [f1]; linarith [hZ_bdd ξ]
    have hf2_bdd : ∀ ξ, f2 ξ ≤ K * (u : ℝ) := fun ξ ↦ by
      by_cases hξ : ξ ∈ G₂ᶜ <;> simp [f2, hξ, hKu_pos.le]
    have hW_le_sum : ∀ ξ, W ξ ≤ f1 ξ + f2 ξ := fun ξ ↦ by
      by_cases hξ : ξ ∈ G₂
      · have hnot : ξ ∉ G₂ᶜ := fun hc ↦ hc hξ
        simp only [f2, Set.indicator_of_notMem hnot, add_zero]; exact hW_good ξ hξ
      · have hmem : ξ ∈ G₂ᶜ := hξ
        simp only [f2, Set.indicator_of_mem hmem]; linarith [hW_triv ξ, hf1_0 ξ]
    have hWq_eq : (fun ξ ↦ (W ξ) ^ q) = fun ξ ↦
        rademacherAvg (fun ε : Fin m → Bool ↦
          (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^
            q) := by
      ext ξ; dsimp [W]
      rw [← Real.rpow_mul (rademacherAvg_nonneg fun ε ↦ Real.rpow_nonneg
        ((abs_nonneg _).trans (le_finset_sup' hF (fun f ↦
          |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) hF.choose_spec)) q),
        one_div_mul_cancel hq0.ne', Real.rpow_one]
    have hWq_int : Integrable (fun ξ ↦ (W ξ) ^ q) ν := by
      rw [hWq_eq]
      have hm_W : Measurable (fun ξ : Fin m → Ω ↦ rademacherAvg (fun ε : Fin m → Bool ↦
          (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, rademacherSign (ε j) * h f (ξ j)|) ^
            q)) :=
        measurable_const.mul (Finset.measurable_sum Finset.univ fun ε _ ↦
          (measurable_finset_sup' hF fun f hf ↦ continuous_abs.measurable.comp
            (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
              measurable_const.mul ((hh_meas f hf).comp (measurable_pi_apply j))))).pow_const q)
      refine Integrable.of_bound hm_W.aestronglyMeasurable ((K * (u : ℝ)) ^ q)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [← congrFun hWq_eq ξ, Real.norm_of_nonneg (Real.rpow_nonneg (hW0 ξ) q)]
      exact Real.rpow_le_rpow (hW0 ξ) (hW_triv ξ) hq0.le
    have hsum_int : Integrable (fun ξ ↦ (f1 ξ + f2 ξ) ^ q) ν :=
      Integrable.of_bound ((hf1_m.add hf2_m).pow_const q).aestronglyMeasurable
        (((1 / 50 : ℝ) * (1 + (K * (u : ℝ) + 1)) + K * (u : ℝ)) ^ q)
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (hf1_0 ξ) (hf2_0 ξ)) q)]
          exact Real.rpow_le_rpow (add_nonneg (hf1_0 ξ) (hf2_0 ξ))
            (add_le_add (hf1_bdd ξ) (hf2_bdd ξ)) hq0.le)
    have hW_lq : (∫ ξ, (W ξ) ^ q ∂ν) ^ (1 / q) ≤
        (∫ ξ, (f1 ξ) ^ q ∂ν) ^ (1 / q) + (∫ ξ, (f2 ξ) ^ q ∂ν) ^ (1 / q) := by
      have h1 := Real.rpow_le_rpow
        (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hW0 ξ) q)
        (integral_mono hWq_int hsum_int fun ξ ↦ Real.rpow_le_rpow (hW0 ξ) (hW_le_sum ξ) hq0.le)
        (one_div_nonneg.mpr hq0.le)
      exact h1.trans (integral_add_rpow_le (μ := ν) hq1 hf1_m hf2_m hf1_0 hf2_0 hf1_bdd hf2_bdd)
    set Zq : ℝ := (∫ ξ, (Z ξ) ^ q ∂ν) ^ (1 / q)
    have hf1_lq : (∫ ξ, (f1 ξ) ^ q ∂ν) ^ (1 / q) ≤ (1 / 50 : ℝ) * (1 + Zq) := by
      have heq : (fun ξ ↦ (f1 ξ) ^ q) = fun ξ ↦ (1 / 50 : ℝ) ^ q * (1 + Z ξ) ^ q := by
        ext ξ; exact Real.mul_rpow (by norm_num) (by linarith [hZ0 ξ])
      rw [heq, integral_const_mul,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) q)
          (integral_nonneg fun ξ ↦ Real.rpow_nonneg (by linarith [hZ0 ξ]) q),
        ← Real.rpow_mul (by norm_num), mul_one_div_cancel hq0.ne', Real.rpow_one]
      have hMink : (∫ ξ, (1 + Z ξ) ^ q ∂ν) ^ (1 / q) ≤ 1 + Zq := by
        have h1 := integral_add_rpow_le (μ := ν) hq1 measurable_const hZ_meas
          (fun _ ↦ zero_le_one) hZ0 (Mf := 1) (fun _ ↦ le_rfl) hZ_bdd
        rw [show (∫ _ : Fin m → Ω, (1 : ℝ) ^ q ∂ν) ^ (1 / q) = 1 by
          rw [Real.one_rpow, integral_const, probReal_univ, one_smul, Real.one_rpow]] at h1
        exact h1
      exact mul_le_mul_of_nonneg_left hMink (by norm_num)
    have hf2_lq : (∫ ξ, (f2 ξ) ^ q ∂ν) ^ (1 / q) ≤ 1 / 100 := by
      have heq : (fun ξ ↦ (f2 ξ) ^ q) = G₂ᶜ.indicator (fun _ ↦ (K * (u : ℝ)) ^ q) := by
        ext ξ; by_cases hξ : ξ ∈ G₂ᶜ <;> simp [f2, hξ, Real.zero_rpow hq0.ne']
      have hν_nn : 0 ≤ ν.real G₂ᶜ := ENNReal.toReal_nonneg
      rw [heq, integral_indicator hG₂_meas.compl, setIntegral_const, smul_eq_mul,
        Real.mul_rpow hν_nn (Real.rpow_nonneg hKu_pos.le q),
        ← Real.rpow_mul hKu_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
      have htail_q : (ν.real G₂ᶜ) ^ (1 / q) ≤ (2 * K * (u : ℝ)) ^ (-10 : ℝ) := by
        have h1 := Real.rpow_le_rpow hν_nn hG₂_tail (one_div_nonneg.mpr hq0.le)
        rw [← Real.exp_mul] at h1
        have hexp_bound : -(c₂ * (m : ℝ)) / (2 * K * (u : ℝ)) * (1 / q) ≤
            -10 * Real.log (2 * K * (u : ℝ)) := by
          have hc_le : c ≤ c₂ / 40 := min_le_left _ _
          have hsimp : -(c₂ * (m : ℝ)) / (2 * K * (u : ℝ)) * (1 / q) =
              -(c₂ / (2 * c)) * (Real.log (2 * K * (u : ℝ))) ^ 2 := by
            dsimp [q]; field_simp [hKu_pos.ne', hm_pos.ne', hc_pos.ne', (by linarith :
              Real.log (2 * K * (u : ℝ)) ≠ 0)]
          rw [hsimp]
          have hc20 : (20 : ℝ) ≤ c₂ / (2 * c) := by
            rw [le_div_iff₀ (by positivity)]; linarith only [hc_le]
          have h10 : 10 ≤ c₂ / (2 * c) * Real.log (2 * K * (u : ℝ)) := by
            nlinarith only [hc20, hlog2Ku_ge]
          nlinarith only [h10, hlog2Ku_ge]
        refine h1.trans ((Real.exp_le_exp.mpr hexp_bound).trans_eq ?_)
        rw [mul_comm (-10 : ℝ), Real.exp_mul, Real.exp_log (by positivity)]
      calc
        (ν.real G₂ᶜ) ^ (1 / q) * (K * (u : ℝ))
          ≤ (2 * K * (u : ℝ)) ^ (-10 : ℝ) * (2 * K * (u : ℝ)) :=
            mul_le_mul htail_q (by linarith only [hKu_pos]) hKu_pos.le
              (Real.rpow_nonneg (by positivity) _)
        _ = (2 * K * (u : ℝ)) ^ (-9 : ℝ) := by
            rw [show (2 * K * (u : ℝ)) ^ (-10 : ℝ) * (2 * K * (u : ℝ)) =
                (2 * K * (u : ℝ)) ^ (-10 : ℝ) * (2 * K * (u : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add (by positivity)]; norm_num
        _ ≤ (2 : ℝ) ^ (-9 : ℝ) := by
            have h2le : (2 : ℝ) ≤ 2 * K * (u : ℝ) := by linarith only [hKu_ge1]
            rw [Real.rpow_neg (by positivity), Real.rpow_neg zero_le_two]
            exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two 9)
              (Real.rpow_le_rpow zero_le_two h2le (by norm_num))
        _ ≤ 1 / 100 := by
            rw [Real.rpow_neg zero_le_two, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            norm_num
    have hsym := gine_zinn_lq_symmetrization μ F hF h hh_meas
      ⟨K * (u : ℝ), fun f hf x ↦ by rw [abs_of_nonneg (hh_bdd f hf x).1]; exact (hh_bdd f hf x).2⟩
      hm1 hq1
    have hZq_le_2W : Zq ≤ 2 * (∫ ξ, (W ξ) ^ q ∂ν) ^ (1 / q) := by
      have hL_eq : (fun ξ ↦ (Z ξ) ^ q) = fun ξ ↦
          (F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, (h f (ξ j) - ∫ x, h f x ∂μ)|) ^ q := by
        ext ξ; congr 1; exact sup'_congr_fun hF fun f hf ↦ by rw [hh_mean f hf]
      have h1 : ∫ ξ, (Z ξ) ^ q ∂ν ≤ (2 : ℝ) ^ q * ∫ ξ, (W ξ) ^ q ∂ν := by
        rw [hL_eq, hWq_eq]; exact hsym
      have h2 := Real.rpow_le_rpow (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hZ0 ξ) q) h1
        (one_div_nonneg.mpr hq0.le)
      rwa [Real.mul_rpow (Real.rpow_nonneg zero_le_two q)
          (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hW0 ξ) q),
        ← Real.rpow_mul zero_le_two, mul_one_div_cancel hq0.ne', Real.rpow_one] at h2
    have hZq_le : Zq ≤ 1 / 16 := by linarith [hZq_le_2W, hW_lq, hf1_lq, hf2_lq]
    have hmarkov := markov_lq_le (μ := ν) hq0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hZ_meas hZ0 hZ_bdd hZq_le
    have hset_eq : {ξ : Fin m → Ω | (1 / 2 : ℝ) <
        F.sup' hF fun f ↦ |(1 / (m : ℝ)) * ∑ j : Fin m, ‖f (ξ j)‖ ^ p - 1|} =
        {ξ | (1 / 2 : ℝ) < Z ξ} := by ext ξ; simp [hZ_eq ξ]
    rw [hset_eq]
    refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
    have h8e : ((1 / 16 : ℝ) / (1 / 2 : ℝ)) ^ q ≤ Real.exp (-q) := by
      have hbase : (1 / 16 : ℝ) / (1 / 2 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, show (1 / 16 : ℝ) / (1 / 2 : ℝ) = 1 / 8 by norm_num, one_div,
          inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      have hr := Real.rpow_le_rpow (by norm_num) hbase hq0.le
      rwa [← Real.exp_mul, neg_one_mul] at hr
    exact h8e
  rcases hexh with ⟨G, hG_meas, hG_sub, hG_compl⟩
  have hG_ge : ENNReal.ofReal (1 - Real.exp (-q)) ≤ ν G := by
    rw [← compl_compl G, prob_compl_eq_one_sub hG_meas.compl]
    have hsub : 1 - ENNReal.ofReal (Real.exp (-q)) ≤ 1 - ν Gᶜ := tsub_le_tsub_left hG_compl 1
    refine (le_of_eq ?_).trans hsub
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  have h2exp : ENNReal.ofReal (1 - 2 * Real.exp (-q)) ≤ ENNReal.ofReal (1 - Real.exp (-q)) :=
    ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-q)])
  have hneg : -(c * (m : ℝ)) / (K * (u : ℝ) * (Real.log (2 * K * (u : ℝ))) ^ 2) = -q := by
    dsimp [q]; rw [neg_div]
  rw [hneg]
  exact h2exp.trans (hG_ge.trans (measure_mono hG_sub))

end PaperLib.Analysis.Approximation.UniversalDiscretization

end
