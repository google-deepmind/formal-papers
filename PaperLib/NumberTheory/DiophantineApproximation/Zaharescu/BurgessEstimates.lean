/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.BurgessMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# Analytic and counting estimates for Burgess averaging

We bound the number of coprime shifts and the second moment of their residue multiplicities.
-/

public section

open scoped BigOperators
open Finset Real

namespace Zaharescu

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Real.mul_rpow (hf a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Bound the exponential of the number of distinct prime factors by a small power. -/
lemma primeFactors_pow_le (K : ℝ) (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → K ^ d.primeFactors.card ≤ C * (d : ℝ) ^ ε := by
  let M : ℕ := Nat.ceil (K ^ (1 / ε)) + 1
  have hKpos : 0 < K := by linarith
  refine ⟨K ^ M, pow_pos hKpos M, fun d hd ↦ ?_⟩
  let S1 := d.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ^ ε < K
  let S2 := d.primeFactors.filter fun p : ℕ ↦ K ≤ (p : ℝ) ^ ε
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    linarith
  have hunion : S1 ∪ S2 = d.primeFactors := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp,
      fun hp ↦ by
        by_cases hlt : (p : ℝ) ^ ε < K
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, not_lt.mp hlt⟩⟩
  have hcard : d.primeFactors.card = S1.card + S2.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS1_sub : S1 ⊆ Finset.range M := by
    intro p hp
    rw [Finset.mem_range]
    have hlt : (p : ℝ) ^ ε < K := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hp_le : (p : ℝ) ≤ K ^ (1 / ε) := by
      have h1 : ((p : ℝ) ^ ε) ^ (1 / ε) ≤ K ^ (1 / ε) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hp_pos _) (le_of_lt hlt) (by positivity)
      rw [← Real.rpow_mul hp_pos, mul_one_div_cancel (ne_of_gt hε), Real.rpow_one] at h1
      exact h1
    have hp_ceil : p ≤ Nat.ceil (K ^ (1 / ε)) := by
      exact_mod_cast hp_le.trans (Nat.le_ceil _)
    omega
  have hS1_le : K ^ S1.card ≤ K ^ M :=
    pow_le_pow_right₀ hK ((Finset.card_le_card hS1_sub).trans (by simp))
  have hS2_le : K ^ S2.card ≤ (d : ℝ) ^ ε := by
    have hprod_S2 : ∏ p ∈ S2, p ≤ d := by
      have hdvd : ∏ p ∈ S2, p ∣ d := by
        calc
          ∏ p ∈ S2, p ∣ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
          _ ∣ d := Nat.prod_primeFactors_dvd d
      exact Nat.le_of_dvd (by omega) hdvd
    calc
      K ^ S2.card = ∏ _p ∈ S2, K := by simp
      _ ≤ ∏ p ∈ S2, (p : ℝ) ^ ε :=
          prod_le_prod_nonneg S2 _ _ (fun _ _ ↦ hKpos.le) fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ = (∏ p ∈ S2, (p : ℝ)) ^ ε :=
          (finset_prod_rpow S2 (fun p ↦ (p : ℝ)) ε (fun p _ ↦ Nat.cast_nonneg p)).symm
      _ ≤ (d : ℝ) ^ ε := by
          refine Real.rpow_le_rpow (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) ?_
              (le_of_lt hε)
          rw [← Nat.cast_prod]
          exact_mod_cast hprod_S2
  rw [hcard, pow_add]
  exact mul_le_mul hS1_le hS2_le (by positivity) (by positivity)

private lemma harmonic_sum_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hexp : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
            Real.exp (-(1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 2 : ℕ) : ℝ))
          have heq : -(1 : ℝ) / ((m + 2 : ℕ) : ℝ) + 1 =
              ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
            push_cast
            field_simp
            ring
          rwa [heq] at h1
        have hlog := Real.log_le_log (div_pos hm1 hm2) hexp
        rw [Real.log_div (ne_of_gt hm1) (ne_of_gt hm2), Real.log_exp, neg_div] at hlog
        linarith
      linarith

/-- Weighted three-factor Hölder inequality for nonnegative functions. -/
lemma holder3_sum_le {ι : Type*} (s : Finset ι) (u v w : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (hw : ∀ i ∈ s, 0 ≤ w i)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) :
    ∑ i ∈ s, (u i) ^ a * (v i) ^ b * (w i) ^ c ≤
      (∑ i ∈ s, u i) ^ a * (∑ i ∈ s, v i) ^ b * (∑ i ∈ s, w i) ^ c := by
  let U := ∑ i ∈ s, u i
  let V := ∑ i ∈ s, v i
  let W := ∑ i ∈ s, w i
  have hU_nn : 0 ≤ U := Finset.sum_nonneg hu
  have hV_nn : 0 ≤ V := Finset.sum_nonneg hv
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hzero : U = 0 ∨ V = 0 ∨ W = 0
  · have hlhs : ∑ i ∈ s, (u i) ^ a * (v i) ^ b * (w i) ^ c = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases hzero with hU0 | hV0 | hW0
      · have hui : u i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hU0 i hi
        simp [hui, Real.zero_rpow (ne_of_gt ha)]
      · have hvi : v i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hv).mp hV0 i hi
        simp [hvi, Real.zero_rpow (ne_of_gt hb)]
      · have hwi : w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0 i hi
        simp [hwi, Real.zero_rpow (ne_of_gt hc)]
    rw [hlhs]
    positivity
  · push Not at hzero
    have hU : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hzero.1)
    have hV : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hzero.2.1)
    have hW : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hzero.2.2)
    have hnorm : ∑ i ∈ s, (u i / U) ^ a * (v i / V) ^ b * (w i / W) ^ c ≤ 1 := by
      calc
        ∑ i ∈ s, (u i / U) ^ a * (v i / V) ^ b * (w i / W) ^ c
            ≤ ∑ i ∈ s, (a * (u i / U) + b * (v i / V) + c * (w i / W)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact Real.geom_mean_le_arith_mean3_weighted (le_of_lt ha) (le_of_lt hb) (le_of_lt hc)
                (div_nonneg (hu i hi) (le_of_lt hU)) (div_nonneg (hv i hi) (le_of_lt hV))
                (div_nonneg (hw i hi) (le_of_lt hW)) habc
        _ = a * (∑ i ∈ s, u i / U) + b * (∑ i ∈ s, v i / V) + c * (∑ i ∈ s, w i / W) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = a * (U / U) + b * (V / V) + c * (W / W) := by
              simp only [← Finset.sum_div, U, V, W]
        _ = 1 := by
              rw [div_self (ne_of_gt hU), div_self (ne_of_gt hV), div_self (ne_of_gt hW)]
              linarith
    have hden_pos : 0 < U ^ a * V ^ b * W ^ c := by positivity
    have hmul := mul_le_mul_of_nonneg_right hnorm (le_of_lt hden_pos)
    rw [one_mul, Finset.sum_mul] at hmul
    refine (le_of_eq ?_).trans hmul
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.div_rpow (hu i hi) (le_of_lt hU), Real.div_rpow (hv i hi) (le_of_lt hV),
        Real.div_rpow (hw i hi) (le_of_lt hW)]
    have hUa : U ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hU a)
    have hVb : V ^ b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hV b)
    have hWc : W ^ c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hW c)
    field_simp

private def coprimeCount (s : Finset ℕ) (A : ℕ) : ℕ :=
  ((Finset.Icc 1 A).filter fun a ↦ ∀ p ∈ s, ¬ p ∣ a).card

private lemma coprimeCount_insert {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ s, q.Prime) (hnot : p ∉ s) (A : ℕ) :
    coprimeCount (insert p s) A + coprimeCount s (A / p) = coprimeCount s A := by
  unfold coprimeCount
  let T := (Finset.Icc 1 A).filter fun a ↦ ∀ q ∈ s, ¬ q ∣ a
  let T1 := T.filter fun a ↦ ¬ p ∣ a
  let T2 := T.filter fun a ↦ p ∣ a
  have hT1 : T1 = (Finset.Icc 1 A).filter fun a ↦ ∀ q ∈ insert p s, ¬ q ∣ a := by
    ext a
    simp only [T1, T, Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨⟨ha, hs'⟩, hnp⟩ ↦ ⟨ha, fun q hq ↦ by
      rcases hq with rfl | hq'
      · exact hnp
      · exact hs' q hq'⟩,
      fun ⟨ha, hins⟩ ↦ ⟨⟨ha, fun q hq ↦ hins q (Or.inr hq)⟩, hins p (Or.inl rfl)⟩⟩
  have hpart : T1.card + T2.card = T.card := by
    simpa [T1, T2, add_comm] using
      Finset.card_filter_add_card_filter_not (s := T) (p := fun a ↦ p ∣ a)
  have hT2_eq : T2.card = ((Finset.Icc 1 (A / p)).filter fun b ↦ ∀ q ∈ s, ¬ q ∣ b).card := by
    refine Finset.card_bij (fun a _ ↦ a / p) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have haT : a ∈ T := ha.1
      have hpa : p ∣ a := ha.2
      have haI : a ∈ Finset.Icc 1 A := (Finset.mem_filter.mp haT).1
      have ha_s : ∀ q ∈ s, ¬ q ∣ a := (Finset.mem_filter.mp haT).2
      have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp haI).1
      have ha_le : a ≤ A := (Finset.mem_Icc.mp haI).2
      rcases hpa with ⟨b, rfl⟩
      have hb_eq : p * b / p = b := Nat.mul_div_cancel_left b hp.pos
      rw [hb_eq]
      refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, fun q hq hqb ↦ ha_s q hq (dvd_mul_of_dvd_right hqb p)⟩
      · by_contra hb0
        have : b = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    · intro a1 ha1 a2 ha2 hdiv
      have hp1 : p ∣ a1 := (Finset.mem_filter.mp ha1).2
      have hp2 : p ∣ a2 := (Finset.mem_filter.mp ha2).2
      calc
        a1 = p * (a1 / p) := (Nat.mul_div_cancel' hp1).symm
        _ = p * (a2 / p) := by rw [hdiv]
        _ = a2 := Nat.mul_div_cancel' hp2
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hb_pos : 1 ≤ b := (Finset.mem_Icc.mp hb.1).1
      have hb_le : b ≤ A / p := (Finset.mem_Icc.mp hb.1).2
      refine ⟨p * b, ?_, Nat.mul_div_cancel_left b hp.pos⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, dvd_mul_right p b⟩
      · nlinarith [hp.two_le]
      · have h1 := (Nat.le_div_iff_mul_le hp.pos).mp hb_le; linarith
      · intro q hq hqpb
        rcases (hs q hq).dvd_mul.mp hqpb with hqp | hqb
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp
          exact hnot (heq ▸ hq)
        · exact hb.2 q hq hqb
  rw [← hT1, ← hT2_eq]
  exact hpart

private lemma abs_coprimeCount_sub_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ A : ℕ, |(coprimeCount s A : ℝ) - (A : ℝ) * ∏ p ∈ s, (1 - 1 / (p : ℝ))| ≤
      (2 : ℝ) ^ s.card - 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro A
    simp [coprimeCount]
  | insert p s hnot ih =>
    intro A
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hrec := coprimeCount_insert hp hs' hnot A
    have hrecR : (coprimeCount (insert p s) A : ℝ) =
        (coprimeCount s A : ℝ) - (coprimeCount s (A / p) : ℝ) := by
      have : (coprimeCount (insert p s) A : ℝ) + (coprimeCount s (A / p) : ℝ) =
          (coprimeCount s A : ℝ) := by exact_mod_cast hrec
      linarith
    let P := ∏ q ∈ s, (1 - 1 / (q : ℝ))
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun q hq ↦ by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hs' q hq).one_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq1
      linarith
    have hP_le1 : P ≤ 1 := by
      calc
        P ≤ ∏ _q ∈ s, (1 : ℝ) := prod_le_prod_nonneg s _ _
              (fun q hq ↦ by
                have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hs' q hq).one_le
                have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq1
                linarith)
              (fun q _ ↦ by
                have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
                linarith)
        _ = 1 := by simp
    have hrem : |((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ))| ≤ 1 := by
      have hlow : ((A / p : ℕ) : ℝ) ≤ (A : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hup : (A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ) < 1 := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        have hlt : A < p * (A / p + 1) := by
          have := Nat.div_add_mod A p
          have := Nat.mod_lt A hp.pos
          nlinarith
        have hltR : (A : ℝ) < (p : ℝ) * (((A / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]
        linarith
      rw [abs_of_nonneg (by linarith)]
      exact le_of_lt hup
    have hsplit : (coprimeCount (insert p s) A : ℝ) -
        (A : ℝ) * ∏ q ∈ insert p s, (1 - 1 / (q : ℝ)) =
        ((coprimeCount s A : ℝ) - (A : ℝ) * P) -
        ((coprimeCount s (A / p) : ℝ) - ((A / p : ℕ) : ℝ) * P) +
        ((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)) * P := by
      rw [hrecR, Finset.prod_insert hnot]
      ring
    rw [hsplit, Finset.card_insert_of_notMem hnot, pow_succ]
    have h1 := ih hs' A
    have h2 := ih hs' (A / p)
    have h3 : |((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)) * P| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hP_nn]
      calc
        |(A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)| * P ≤ 1 * 1 :=
          mul_le_mul hrem hP_le1 hP_nn zero_le_one
        _ = 1 := one_mul 1
    calc
      |((coprimeCount s A : ℝ) - (A : ℝ) * P) -
          ((coprimeCount s (A / p) : ℝ) - ((A / p : ℕ) : ℝ) * P) +
          ((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)) * P|
          ≤ |((coprimeCount s A : ℝ) - (A : ℝ) * P) -
              ((coprimeCount s (A / p) : ℝ) - ((A / p : ℕ) : ℝ) * P)| +
            |((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)) * P| := abs_add_le _ _
      _ ≤ |(coprimeCount s A : ℝ) - (A : ℝ) * P| +
          |(coprimeCount s (A / p) : ℝ) - ((A / p : ℕ) : ℝ) * P| +
          |((A : ℝ) / (p : ℝ) - ((A / p : ℕ) : ℝ)) * P| := by
            linarith [abs_sub ((coprimeCount s A : ℝ) - (A : ℝ) * P)
              ((coprimeCount s (A / p) : ℝ) - ((A / p : ℕ) : ℝ) * P)]
      _ ≤ ((2 : ℝ) ^ s.card - 1) + ((2 : ℝ) ^ s.card - 1) + 1 := by linarith
      _ = (2 : ℝ) ^ s.card * 2 - 1 := by ring

lemma card_coprime_Icc_ge {d : ℕ} (hd : d ≠ 0) (hodd : Odd d) (A : ℕ) :
    (((Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d).card : ℝ) ≥
      (A : ℝ) / (2 : ℝ) ^ d.primeFactors.card - (2 : ℝ) ^ d.primeFactors.card := by
  have heq : ((Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d) =
      (Finset.Icc 1 A).filter fun a ↦ ∀ p ∈ d.primeFactors, ¬ p ∣ a := by
    ext a
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hcop p hp hpa
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
      rw [hcop.gcd_eq_one] at h1
      exact hp_prime.ne_one (Nat.dvd_one.mp h1)
    · intro hnodiv
      by_contra hncop
      have hgt1 : Nat.gcd a d ≠ 1 := hncop
      obtain ⟨p, hp_prime, hpg⟩ := Nat.exists_prime_and_dvd hgt1
      have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a d)
      have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right a d)
      exact hnodiv p (Nat.mem_primeFactors.mpr ⟨hp_prime, hpd, hd⟩) hpa
  rw [heq]
  have herr := abs_coprimeCount_sub_le d.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) A
  have herr_low : (A : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) -
      ((2 : ℝ) ^ d.primeFactors.card - 1) ≤ (coprimeCount d.primeFactors A : ℝ) := by
    have := (abs_le.mp herr).1
    linarith
  have hprod_ge : (1 / (2 : ℝ)) ^ d.primeFactors.card ≤
      ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    calc
      (1 / (2 : ℝ)) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (1 / (2 : ℝ)) := by simp
      _ ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
          refine prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_dvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
          have hp2 : p ≠ 2 := by
            intro h2
            rw [h2] at hp_dvd
            exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp_dvd)
          have hp3 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp3
          linarith
  have hmain : (A : ℝ) / (2 : ℝ) ^ d.primeFactors.card ≤
      (A : ℝ) * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div, ← one_div_pow]
    exact mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg A)
  unfold coprimeCount at herr_low
  linarith

private lemma int_eq_zero_of_zmod_eq_zero {d : ℕ} (hd : 0 < d) {z : ℤ}
    (hmod : (z : ZMod d) = 0) (hlt : |z| < (d : ℤ)) : z = 0 := by
  have hdvd : (d : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp hmod
  rcases hdvd with ⟨k, rfl⟩
  have hk : |k| < 1 := by
    rw [abs_mul, abs_of_pos (by exact_mod_cast hd : (0 : ℤ) < (d : ℤ))] at hlt
    nlinarith
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · rw [abs_of_neg h] at hk; omega
    · exact h
    · rw [abs_of_pos h] at hk; omega
  simp [hk0]

/-- First and second moments of the number of representations by shifted residues. -/
lemma sum_sq_collision_shifted_le {d H A : ℕ} [NeZero d] (M : ℤ)
    (hH : 1 ≤ H) (hA : 1 ≤ A) (hA_le_H : A ≤ H) (h2AH : 2 * A * H < d) :
    let Aset := (Finset.Icc 1 A).filter fun a ↦ Nat.Coprime a d
    let v : ZMod d → ℕ := fun x =>
      ((Finset.Icc 1 H ×ˢ Aset).filter fun ma =>
        ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x).card
    (∑ x : ZMod d, (v x : ℝ) = (Aset.card : ℝ) * (H : ℝ)) ∧
    (∑ x : ZMod d, (v x : ℝ) ^ 2 ≤ 2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2) := by
  intro Aset v
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  constructor
  · rw [← Nat.cast_sum]
    have hsum_v : ∑ x : ZMod d, v x = (Finset.Icc 1 H ×ˢ Aset).card := by
      unfold v
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨m, a⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨_, hma, _⟩; exact hma
        · intro hma
          have hcop : Nat.Coprime a d := (Finset.mem_filter.mp (Finset.mem_product.mp hma).2).2
          let u := ZMod.unitOfCoprime a hcop
          refine ⟨((u⁻¹ : (ZMod d)ˣ) : ZMod d) * ((M + (m : ℤ) : ℤ) : ZMod d), hma, ?_⟩
          have hu : (a : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime a hcop
          rw [hu, ← mul_assoc, Units.mul_inv, one_mul]
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        rintro ⟨m, a⟩ hma hx hy
        have hcop : Nat.Coprime a d := (Finset.mem_filter.mp (Finset.mem_product.mp hma).2).2
        let u := ZMod.unitOfCoprime a hcop
        have hu : (a : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime a hcop
        have hEq : (u : ZMod d) * x = (u : ZMod d) * y := by rw [← hu, ← hx, ← hy]
        have hxy' : x = y := by
          have := congrArg (fun z ↦ ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * z) hEq
          simpa [← mul_assoc] using this
        exact hxy hxy'
    rw [hsum_v, Finset.card_product, Nat.card_Icc]
    simp [mul_comm]
  · let Q := ((Finset.Icc 1 H ×ˢ Finset.Icc 1 A) ×ˢ (Finset.Icc 1 H ×ˢ Finset.Icc 1 A)).filter
      fun p ↦ (((M + (p.1.1 : ℤ)) * (p.2.2 : ℤ) : ℤ) : ZMod d) =
               (((M + (p.2.1 : ℤ)) * (p.1.2 : ℤ) : ℤ) : ZMod d)
    have hsum_sq : ∑ x : ZMod d, (v x) ^ 2 ≤ Q.card := by
      have h1 : ∑ x : ZMod d, (v x) ^ 2 =
          (Finset.univ.biUnion fun x : ZMod d =>
            ((Finset.Icc 1 H ×ˢ Aset).filter fun ma =>
              ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x) ×ˢ
            ((Finset.Icc 1 H ×ˢ Aset).filter fun ma =>
              ((M + (ma.1 : ℤ) : ℤ) : ZMod d) = (ma.2 : ZMod d) * x)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_product, sq]
        · intro x _ y _ hxy
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨⟨m1, a1⟩, _⟩ h1 h2
          have h1' := (Finset.mem_product.mp h1).1
          have h2' := (Finset.mem_product.mp h2).1
          have hma := (Finset.mem_filter.mp h1').1
          have hx := (Finset.mem_filter.mp h1').2
          have hy := (Finset.mem_filter.mp h2').2
          have hcop : Nat.Coprime a1 d := (Finset.mem_filter.mp (Finset.mem_product.mp hma).2).2
          let u := ZMod.unitOfCoprime a1 hcop
          have hu : (a1 : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime a1 hcop
          have hEq : (u : ZMod d) * x = (u : ZMod d) * y := by rw [← hu, ← hx, ← hy]
          have hxy' : x = y := by
            have := congrArg (fun z ↦ ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * z) hEq
            simpa [← mul_assoc] using this
          exact hxy hxy'
      rw [h1]
      refine Finset.card_le_card ?_
      intro ⟨⟨m1, a1⟩, ⟨m2, a2⟩⟩ hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨x, _, hxmem⟩
      have h1' := Finset.mem_filter.mp (Finset.mem_product.mp hxmem).1
      have h2' := Finset.mem_filter.mp (Finset.mem_product.mp hxmem).2
      have hm1 : m1 ∈ Finset.Icc 1 H := (Finset.mem_product.mp h1'.1).1
      have ha1 : a1 ∈ Finset.Icc 1 A := (Finset.mem_filter.mp (Finset.mem_product.mp h1'.1).2).1
      have hm2 : m2 ∈ Finset.Icc 1 H := (Finset.mem_product.mp h2'.1).1
      have ha2 : a2 ∈ Finset.Icc 1 A := (Finset.mem_filter.mp (Finset.mem_product.mp h2'.1).2).1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hm1, ha1⟩,
        Finset.mem_product.mpr ⟨hm2, ha2⟩⟩, ?_⟩
      have e1 := h1'.2
      have e2 := h2'.2
      push_cast at e1 e2 ⊢
      rw [e1, e2]
      ring
    have hQ_bound : (Q.card : ℝ) ≤ 2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := by
      let projA : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun p ↦ (p.1.2, p.2.2)
      have hmaps : ∀ p ∈ Q, projA p ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A := fun p hp ↦ by
        have h0 := (Finset.mem_filter.mp hp).1
        exact Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp (Finset.mem_product.mp h0).1).2,
           (Finset.mem_product.mp (Finset.mem_product.mp h0).2).2⟩
      have hQ_eq : (Q.card : ℝ) = ∑ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
          ((Q.filter fun p ↦ projA p = aa).card : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        exact Finset.card_eq_sum_card_fiberwise hmaps
      have hfiber_aa : ∀ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
          ((Q.filter fun p ↦ projA p = aa).card : ℝ) ≤
            (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ) + 1 := by
        rintro ⟨a1, a2⟩ haa
        have ha1_pos : 1 ≤ a1 := (Finset.mem_Icc.mp (Finset.mem_product.mp haa).1).1
        have ha1_le : a1 ≤ A := (Finset.mem_Icc.mp (Finset.mem_product.mp haa).1).2
        have ha2_le : a2 ≤ A := (Finset.mem_Icc.mp (Finset.mem_product.mp haa).2).2
        let g := Nat.gcd a1 a2
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a2 ha1_pos
        let u1 := a1 / g
        let u2 := a2 / g
        have hu1_pos : 0 < u1 := Nat.div_pos (Nat.le_of_dvd ha1_pos (Nat.gcd_dvd_left a1 a2)) hg_pos
        have hcop_u : Nat.Coprime u1 u2 := Nat.coprime_div_gcd_div_gcd hg_pos
        let F := Q.filter fun p ↦ projA p = (a1, a2)
        by_cases hne : F.Nonempty
        · obtain ⟨p0, hp0⟩ := hne
          have hp0Q := (Finset.mem_filter.mp hp0).1
          have hp0a := (Finset.mem_filter.mp hp0).2
          have hp0_m1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hp0Q).1).1).1
          have hp0_m2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hp0Q).1).2).1
          have hp0_eq := (Finset.mem_filter.mp hp0Q).2
          have hp0_a1 : p0.1.2 = a1 := congrArg Prod.fst hp0a
          have hp0_a2 : p0.2.2 = a2 := congrArg Prod.snd hp0a
          rw [hp0_a1, hp0_a2] at hp0_eq
          have hdiff_eq : ∀ p ∈ F,
              ((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ) =
                  ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ) := by
            intro p hp
            have hpQ := (Finset.mem_filter.mp hp).1
            have hpa := (Finset.mem_filter.mp hp).2
            have hp_m1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp hpQ).1).1).1
            have hp_m2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
                (Finset.mem_filter.mp hpQ).1).2).1
            have hp_eq := (Finset.mem_filter.mp hpQ).2
            have hpa1 : p.1.2 = a1 := congrArg Prod.fst hpa
            have hpa2 : p.2.2 = a2 := congrArg Prod.snd hpa
            rw [hpa1, hpa2] at hp_eq
            have hzmod : ((((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ) -
                ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ) : ℤ) : ZMod d) = 0 := by
              have hsub : ((((M + (p.1.1 : ℤ)) * (a2 : ℤ) - (M + (p.2.1 : ℤ)) * (a1 : ℤ)) -
                  ((M + (p0.1.1 : ℤ)) * (a2 : ℤ) - (M + (p0.2.1 : ℤ)) *
                      (a1 : ℤ)) : ℤ) : ZMod d) = 0 := by
                push_cast at hp_eq hp0_eq ⊢
                linear_combination hp_eq - hp0_eq
              convert hsub using 2
              ring
            have hlt : |((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ) -
                ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ)| < (d : ℤ) := by
              have h1 : |(p.1.1 : ℤ) - (p0.1.1 : ℤ)| ≤ (H : ℤ) := by
                rw [abs_le]; constructor <;> omega
              have h2 : |(p.2.1 : ℤ) - (p0.2.1 : ℤ)| ≤ (H : ℤ) := by
                rw [abs_le]; constructor <;> omega
              have h3 : |((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ)| ≤ (H : ℤ) * (A : ℤ) := by
                rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a2)]
                exact mul_le_mul h1 (by exact_mod_cast ha2_le) (Int.natCast_nonneg a2)
                    (Int.natCast_nonneg H)
              have h4 : |((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ)| ≤ (H : ℤ) * (A : ℤ) := by
                rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a1)]
                exact mul_le_mul h2 (by exact_mod_cast ha1_le) (Int.natCast_nonneg a1)
                    (Int.natCast_nonneg H)
              have h5 : |((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ) -
                  ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ)| ≤ 2 * (H : ℤ) * (A : ℤ) := by
                have := abs_sub (((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ))
                  (((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ))
                linarith
              have h6 : 2 * (H : ℤ) * (A : ℤ) < (d : ℤ) := by
                have : 2 * A * H < d := h2AH
                have : (2 * A * H : ℤ) < (d : ℤ) := by exact_mod_cast this
                linarith
              linarith
            have h0 := int_eq_zero_of_zmod_eq_zero hd_pos hzmod hlt
            linarith
          have hmod_u1 : ∀ p ∈ F, p.1.1 ≡ p0.1.1 [MOD u1] := by
            intro p hp
            have hd1 := hdiff_eq p hp
            have h1 : (a1 : ℤ) = (g : ℤ) * (u1 : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a1 a2)).symm
            have h2 : (a2 : ℤ) = (g : ℤ) * (u2 : ℤ) := by
              exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a1 a2)).symm
            have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
            have hu_eq : ((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (u2 : ℤ) =
                ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (u1 : ℤ) := by
              apply mul_left_cancel₀ hg_ne
              calc
                (g : ℤ) * (((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (u2 : ℤ))
                    = ((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * ((g : ℤ) * (u2 : ℤ)) := by ring
                _ = ((p.1.1 : ℤ) - (p0.1.1 : ℤ)) * (a2 : ℤ) := by rw [← h2]
                _ = ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ) := hd1
                _ = ((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * ((g : ℤ) * (u1 : ℤ)) := by rw [h1]
                _ = (g : ℤ) * (((p.2.1 : ℤ) - (p0.2.1 : ℤ)) * (u1 : ℤ)) := by ring
            have hcopZ : IsCoprime (u1 : ℤ) (u2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_u
            have hdvdZ : (u1 : ℤ) ∣ ((p.1.1 : ℤ) - (p0.1.1 : ℤ)) :=
              hcopZ.dvd_of_dvd_mul_right ⟨(p.2.1 : ℤ) - (p0.2.1 : ℤ), by linarith⟩
            exact (Int.natCast_modEq_iff).mp ((Int.modEq_iff_dvd).mpr (by
              simpa [neg_sub] using hdvdZ.neg_right))
          have hcard_le : F.card ≤ H / u1 + 1 := by
            refine (Finset.card_le_card_of_injOn (t := Finset.range (H / u1 + 1))
              (fun p ↦ p.1.1 / u1) ?_ ?_).trans (by simp)
            · intro p hp
              rw [Finset.mem_coe, Finset.mem_range]
              have hpQ := (Finset.mem_filter.mp hp).1
              have hm1 := (Finset.mem_Icc.mp
                (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpQ).1).1).1).2
              exact Nat.lt_succ_of_le (Nat.div_le_div_right hm1)
            · intro p1 hp1 p2 hp2 hdiv
              dsimp only at hdiv
              have hm1_mod : p1.1.1 % u1 = p2.1.1 % u1 :=
                (hmod_u1 p1 hp1).trans (hmod_u1 p2 hp2).symm
              have hm1_eq : p1.1.1 = p2.1.1 := by
                calc
                  p1.1.1 = u1 * (p1.1.1 / u1) + p1.1.1 % u1 := (Nat.div_add_mod _ _).symm
                  _ = u1 * (p2.1.1 / u1) + p2.1.1 % u1 := by rw [hdiv, hm1_mod]
                  _ = p2.1.1 := Nat.div_add_mod _ _
              have hd1 := hdiff_eq p1 hp1
              have hd2 := hdiff_eq p2 hp2
              have hm2_eq : p1.2.1 = p2.2.1 := by
                have ha1Z : (a1 : ℤ) ≠ 0 := by exact_mod_cast (by omega : a1 ≠ 0)
                have hsub : ((p1.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ) =
                    ((p2.2.1 : ℤ) - (p0.2.1 : ℤ)) * (a1 : ℤ) := by
                  rw [← hd1, ← hd2, hm1_eq]
                have := mul_right_cancel₀ ha1Z hsub
                omega
              have hpa1 := (Finset.mem_filter.mp hp1).2
              have hpa2 := (Finset.mem_filter.mp hp2).2
              rcases p1 with ⟨⟨m11, a11⟩, ⟨m12, a12⟩⟩
              rcases p2 with ⟨⟨m21, a21⟩, ⟨m22, a22⟩⟩
              dsimp only at hm1_eq hm2_eq
              have ha11 : a11 = a1 := congrArg Prod.fst hpa1
              have ha12 : a12 = a2 := congrArg Prod.snd hpa1
              have ha21 : a21 = a1 := congrArg Prod.fst hpa2
              have ha22 : a22 = a2 := congrArg Prod.snd hpa2
              subst hm1_eq; subst hm2_eq; rw [ha11, ha12, ha21, ha22]
          calc
            (F.card : ℝ) ≤ ((H / u1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ = ((H / u1 : ℕ) : ℝ) + 1 := by push_cast; rfl
            _ ≤ (H : ℝ) / (u1 : ℝ) + 1 := by linarith [Nat.cast_div_le (α := ℝ) (m := H) (n := u1)]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          change (F.card : ℝ) ≤ _
          rw [hne]
          simp only [Finset.card_empty, Nat.cast_zero]
          positivity
      have hgcd_mem : ∀ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
          Nat.gcd aa.1 aa.2 ∈ Finset.Icc 1 A := fun aa haa ↦ by
        have ha1 := Finset.mem_Icc.mp (Finset.mem_product.mp haa).1
        exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left aa.2 ha1.1,
          (Nat.le_of_dvd ha1.1 (Nat.gcd_dvd_left aa.1 aa.2)).trans ha1.2⟩
      have hsum_aa : ∑ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
          (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ) ≤
          (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to hgcd_mem]
        have hg_bound : ∀ g ∈ Finset.Icc 1 A,
            ∑ aa ∈ (Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter (fun aa ↦ Nat.gcd aa.1 aa.2 = g),
              (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ) ≤
            ((A : ℝ) / (g : ℝ)) * (H : ℝ) * (Real.log A + 1) := by
          intro g hg
          have hg_pos : 1 ≤ g := (Finset.mem_Icc.mp hg).1
          let S_g := (Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter (fun aa ↦ Nat.gcd aa.1 aa.2 = g)
          let T_g := Finset.Icc 1 (A / g) ×ˢ Finset.Icc 1 (A / g)
          have hinj : Set.InjOn (fun aa : ℕ × ℕ ↦ (aa.1 / g, aa.2 / g)) (S_g : Set (ℕ × ℕ)) := by
            intro x hx y hy hxy
            have hgx : Nat.gcd x.1 x.2 = g := (Finset.mem_filter.mp hx).2
            have hgy : Nat.gcd y.1 y.2 = g := (Finset.mem_filter.mp hy).2
            have hdx1 : g ∣ x.1 := hgx ▸ Nat.gcd_dvd_left x.1 x.2
            have hdx2 : g ∣ x.2 := hgx ▸ Nat.gcd_dvd_right x.1 x.2
            have hdy1 : g ∣ y.1 := hgy ▸ Nat.gcd_dvd_left y.1 y.2
            have hdy2 : g ∣ y.2 := hgy ▸ Nat.gcd_dvd_right y.1 y.2
            dsimp only at hxy
            have hxy1 : x.1 / g = y.1 / g := (Prod.mk.inj hxy).1
            have hxy2 : x.2 / g = y.2 / g := (Prod.mk.inj hxy).2
            have h1 : x.1 = y.1 := by
              calc x.1 = g * (x.1 / g) := (Nat.mul_div_cancel' hdx1).symm
                _ = g * (y.1 / g) := by rw [hxy1]
                _ = y.1 := Nat.mul_div_cancel' hdy1
            have h2 : x.2 = y.2 := by
              calc x.2 = g * (x.2 / g) := (Nat.mul_div_cancel' hdx2).symm
                _ = g * (y.2 / g) := by rw [hxy2]
                _ = y.2 := Nat.mul_div_cancel' hdy2
            exact Prod.ext h1 h2
          have hmaps_g : ∀ aa ∈ S_g, (aa.1 / g, aa.2 / g) ∈ T_g := by
            intro aa haa
            have ha0 := (Finset.mem_filter.mp haa).1
            have hga := (Finset.mem_filter.mp haa).2
            have ha1 := Finset.mem_Icc.mp (Finset.mem_product.mp ha0).1
            have ha2 := Finset.mem_Icc.mp (Finset.mem_product.mp ha0).2
            have hd1 : g ∣ aa.1 := hga ▸ Nat.gcd_dvd_left aa.1 aa.2
            have hd2 : g ∣ aa.2 := hga ▸ Nat.gcd_dvd_right aa.1 aa.2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha1.1 hd1) hg_pos,
                  Nat.div_le_div_right ha1.2⟩,
               Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha2.1 hd2) hg_pos,
                   Nat.div_le_div_right ha2.2⟩⟩
          have hsum_le : ∑ aa ∈ S_g, (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ) ≤
              ∑ uu ∈ T_g, (H : ℝ) / (uu.1 : ℝ) := by
            calc
              ∑ aa ∈ S_g, (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ)
                  = ∑ aa ∈ S_g, (H : ℝ) / ((aa.1 / g : ℕ) : ℝ) := by
                    refine Finset.sum_congr rfl fun aa haa ↦ ?_
                    rw [(Finset.mem_filter.mp haa).2]
              _ = ∑ uu ∈ S_g.image (fun aa ↦ (aa.1 / g, aa.2 / g)), (H : ℝ) / (uu.1 : ℝ) := by
                    rw [Finset.sum_image hinj]
              _ ≤ ∑ uu ∈ T_g, (H : ℝ) / (uu.1 : ℝ) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                    intro uu huu
                    rcases Finset.mem_image.mp huu with ⟨aa, haa, rfl⟩
                    exact hmaps_g aa haa
          have hTg_eq : ∑ uu ∈ T_g, (H : ℝ) / (uu.1 : ℝ) =
              ((A / g : ℕ) : ℝ) * (H : ℝ) * ∑ u1 ∈ Finset.Icc 1 (A / g), (1 : ℝ) / (u1 : ℝ) := by
            unfold T_g
            rw [Finset.sum_product]
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u1 _ ↦ ?_
            ring
          have hharm : ∑ u1 ∈ Finset.Icc 1 (A / g), (1 : ℝ) / (u1 : ℝ) ≤ Real.log A + 1 := by
            by_cases hAg : 1 ≤ A / g
            · have h1 := harmonic_sum_le_log_add_one (A / g) hAg
              have h2 : Real.log ((A / g : ℕ) : ℝ) ≤ Real.log (A : ℝ) :=
                Real.log_le_log (by exact_mod_cast hAg) (by exact_mod_cast Nat.div_le_self A g)
              linarith
            · have h0 : A / g = 0 := Nat.lt_one_iff.mp (not_le.mp hAg)
              rw [h0]
              simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
              have hlog_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA)
              linarith
          have hAg_le : ((A / g : ℕ) : ℝ) ≤ (A : ℝ) / (g : ℝ) := Nat.cast_div_le
          calc
            ∑ aa ∈ S_g, (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ)
                ≤ ∑ uu ∈ T_g, (H : ℝ) / (uu.1 : ℝ) := hsum_le
            _ = ((A / g : ℕ) : ℝ) * (H : ℝ) * ∑ u1 ∈ Finset.Icc 1 (A / g),
                (1 : ℝ) / (u1 : ℝ) := hTg_eq
            _ ≤ ((A : ℝ) / (g : ℝ)) * (H : ℝ) * (Real.log A + 1) := by
                have h1 : ((A / g : ℕ) : ℝ) * (H : ℝ) ≤ ((A : ℝ) / (g : ℝ)) * (H : ℝ) :=
                  mul_le_mul_of_nonneg_right hAg_le (Nat.cast_nonneg H)
                exact mul_le_mul h1 hharm (Finset.sum_nonneg fun _ _ ↦ by positivity)
                    (by positivity)
        calc
          ∑ g ∈ Finset.Icc 1 A,
              ∑ aa ∈ (Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter (fun aa ↦ Nat.gcd aa.1 aa.2 = g),
                (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ)
              ≤ ∑ g ∈ Finset.Icc 1 A, ((A : ℝ) / (g : ℝ)) * (H : ℝ) * (Real.log A + 1) :=
                Finset.sum_le_sum hg_bound
          _ = (A : ℝ) * (H : ℝ) * (Real.log A + 1) * ∑ g ∈ Finset.Icc 1 A, (1 : ℝ) / (g : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun g _ ↦ ?_
                ring
          _ ≤ (A : ℝ) * (H : ℝ) * (Real.log A + 1) * (Real.log A + 1) := by
                have hlog_nn : 0 ≤ Real.log (A : ℝ) + 1 := by
                  linarith [Real.log_nonneg (by exact_mod_cast hA : (1 : ℝ) ≤ (A : ℝ))]
                exact mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one A hA) (by positivity)
          _ = (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := by ring
      have hA2_le : ((Finset.Icc 1 A ×ˢ Finset.Icc 1 A).card : ℝ) ≤
          (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := by
        rw [Finset.card_product, Nat.card_Icc]
        simp only [add_tsub_cancel_right, Nat.cast_mul]
        have hlog1 : (1 : ℝ) ≤ Real.log (A : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hA : (1 : ℝ) ≤ (A : ℝ))]
        have hlogsq : (1 : ℝ) ≤ (Real.log (A : ℝ) + 1) ^ 2 := by nlinarith
        have hAH_le : (A : ℝ) * (A : ℝ) ≤ (A : ℝ) * (H : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hA_le_H) (Nat.cast_nonneg A)
        nlinarith
      calc
        (Q.card : ℝ) = ∑ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
            ((Q.filter fun p ↦ projA p = aa).card : ℝ) := hQ_eq
        _ ≤ ∑ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
              ((H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ) + 1) := Finset.sum_le_sum hfiber_aa
        _ = (∑ aa ∈ Finset.Icc 1 A ×ˢ Finset.Icc 1 A,
              (H : ℝ) / ((aa.1 / Nat.gcd aa.1 aa.2 : ℕ) : ℝ)) +
            ((Finset.Icc 1 A ×ˢ Finset.Icc 1 A).card : ℝ) := by
              rw [Finset.sum_add_distrib]
              simp [Finset.sum_const]
        _ ≤ 2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := by linarith
    calc
      ∑ x : ZMod d, (v x : ℝ) ^ 2 = ((∑ x : ZMod d, (v x) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Q.card : ℝ) := by exact_mod_cast hsum_sq
      _ ≤ 2 * (A : ℝ) * (H : ℝ) * (Real.log A + 1) ^ 2 := hQ_bound

end Zaharescu

end
