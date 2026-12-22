/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Partition.SaddlePoint

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.ZetaValues

/-!
# Boltzmann Log-Partition Function and Weak Hardy–Ramanujan Asymptotics

This module establishes the monotonicity and small-size evaluations of the integer partition
function `p(n) = Fintype.card (Nat.Partition n)`, the series representation and small-parameter
Riemann-sum asymptotic `t log Z(t) → π² / 6` (`t → 0⁺`) of Euler's partition generating function
`Nat.Partition.boltzmannZ`, the explicit Hardy–Ramanujan upper bound `p(n) ≤ exp(π √(2n / 3))`,
and the weak Hardy–Ramanujan asymptotic `log p(n) ~ π √(2n / 3)` via Chebyshev concentration of
`Nat.Partition.boltzmannMeasure` at the calibrated saddle point `Nat.Partition.saddlePoint`.

## Main declarations

* `Nat.Partition.card_partition_mono`, `Nat.Partition.card_partition_two`,
  `Nat.Partition.card_partition_three`, `Nat.Partition.two_le_card_partition`,
  `Nat.Partition.log_card_partition_pos`: monotonicity and strict positivity of partition counts.
* `Nat.Partition.log_boltzmannZ`, `Nat.Partition.integrableOn_neg_log_one_sub_exp_neg`,
  `Nat.Partition.integral_Ioi_neg_log_one_sub_exp_neg`, `Nat.Partition.mul_log_boltzmannZ_le`,
  `Nat.Partition.integral_Ioi_le_mul_log_boltzmannZ`, `Nat.Partition.tendsto_mul_log_boltzmannZ`:
  series expansion, integral evaluation, Riemann-sum bounds, and `t → 0⁺` limit of `t log Z(t)`.
* `Nat.Partition.card_partition_le_exp`, `Nat.Partition.log_card_partition_le`: explicit
  Hardy–Ramanujan upper bounds valid for all `n : ℕ`.
* `Nat.Partition.tendsto_log_card_partition_div_sqrt`,
  `Nat.Partition.isEquivalent_log_card_partition`,
  `Nat.Partition.tendsto_log_card_partition_floor_div`,
  `Nat.Partition.tendsto_log_card_partition_floor_mul_div`: weak Hardy–Ramanujan log-asymptotics.
* `Nat.Partition.logAsymptotic_nonvacuity_witness`: concrete non-vacuity witness.

## References

* Asaf Cohen Antonir, Asaf Shapira, *Exact Limit Theorems for Restricted Integer Partitions*,
  arXiv:2104.02692 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Nat.Partition

/-! ### Monotonicity and Small Evaluations of Partition Counts -/

/-- The partition function `n ↦ p(n)` is monotone on `ℕ`. -/
theorem card_partition_mono {m n : ℕ} (hmn : m ≤ n) :
    Fintype.card (Nat.Partition m) ≤ Fintype.card (Nat.Partition n) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · have ha1 : 1 ≤ n - m := by omega
    have han : n - m ≤ n := Nat.sub_le n m
    have hsub : n - (n - m) = m := by omega
    calc Fintype.card (Nat.Partition m)
        = Fintype.card (Nat.Partition (n - (n - m))) := by rw [hsub]
      _ = Fintype.card {p : Nat.Partition n // n - m ∈ p.parts} :=
          (Fintype.card_congr (partitionWithPartEquiv ha1 han)).symm
      _ ≤ Fintype.card (Nat.Partition n) := Fintype.card_subtype_le _

/-- Exact evaluation of the partition number `p(2) = 2`. -/
theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  let p₁ : Nat.Partition 2 := indiscrete 2
  let p₂ : Nat.Partition 2 := ofSums 2 {1, 1} rfl
  have hne : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
    have h2 : p₂.parts = {1, 1} := by
      simp [p₂, ofSums, Multiset.filter_eq_self]
    rw [indiscrete_parts (by decide), h2] at hc
    simp at hc
  have huniv : ({p₁, p₂} : Finset (Nat.Partition 2)) = Finset.univ := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases h2mem : 2 ∈ p.parts
    · left
      ext
      rw [indiscrete_parts (by decide)]
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2mem
      have hsum : s.sum = 0 := by
        have := p.parts_sum
        rw [hs, Multiset.sum_cons] at this
        omega
      have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
        (p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)).ne'
          (Multiset.sum_eq_zero_iff.mp hsum x hx)
      rw [hs, hs0]; rfl
    · right
      ext
      have h2p : p₂.parts = {1, 1} := by simp [p₂, ofSums, Multiset.filter_eq_self]
      rw [h2p]
      have hones : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
        have hxpos := p.parts_pos hx
        have hxle := p.le_of_mem_parts hx
        have hxne : x ≠ 2 := fun h ↦ h2mem (h ▸ hx)
        omega
      have hrep := Multiset.eq_replicate_card.mpr hones
      have hcard : p.parts.card = 2 := by
        have hs := congrArg Multiset.sum hrep
        rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
        exact hs.symm
      rw [hrep, hcard]; rfl
  rw [← Finset.card_univ, ← huniv, Finset.card_pair hne]

/-- Exact evaluation of the partition number `p(3) = 3`. -/
theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  let p₁ : Nat.Partition 3 := indiscrete 3
  let p₂ : Nat.Partition 3 := ofSums 3 {2, 1} rfl
  let p₃ : Nat.Partition 3 := ofSums 3 {1, 1, 1} rfl
  have hp₂ : p₂.parts = {2, 1} := by simp [p₂, ofSums, Multiset.filter_eq_self]
  have hp₃ : p₃.parts = {1, 1, 1} := by simp [p₃, ofSums, Multiset.filter_eq_self]
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have hc := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    rw [indiscrete_parts (by decide), hp₂] at hc; simp at hc
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have hc := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    rw [indiscrete_parts (by decide), hp₃] at hc; simp at hc
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have hc := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
    rw [hp₂, hp₃] at hc; simp at hc
  have huniv : ({p₁, p₂, p₃} : Finset (Nat.Partition 3)) = Finset.univ := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases h3mem : 3 ∈ p.parts
    · left
      ext
      rw [indiscrete_parts (by decide)]
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h3mem
      have hsum : s.sum = 0 := by
        have := p.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
      have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦
        (p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)).ne'
          (Multiset.sum_eq_zero_iff.mp hsum x hx)
      rw [hs, hs0]; rfl
    · by_cases h2mem : 2 ∈ p.parts
      · right; left
        ext
        rw [hp₂]
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2mem
        have hsum : s.sum = 1 := by
          have := p.parts_sum; rw [hs, Multiset.sum_cons] at this; omega
        have hones : ∀ x ∈ s, x = 1 := fun x hx ↦ by
          have hxpos := p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
          have hxle := Multiset.le_sum_of_mem hx
          omega
        have hrep := Multiset.eq_replicate_card.mpr hones
        have hcard : s.card = 1 := by
          have hs' := congrArg Multiset.sum hrep
          rw [hsum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs'
          exact hs'.symm
        rw [hs, hrep, hcard, Multiset.replicate_one]; rfl
      · right; right
        ext
        rw [hp₃]
        have hones : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
          have hxpos := p.parts_pos hx
          have hxle := p.le_of_mem_parts hx
          have hx2 : x ≠ 2 := fun h ↦ h2mem (h ▸ hx)
          have hx3 : x ≠ 3 := fun h ↦ h3mem (h ▸ hx)
          omega
        have hrep := Multiset.eq_replicate_card.mpr hones
        have hcard : p.parts.card = 3 := by
          have hs := congrArg Multiset.sum hrep
          rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
          exact hs.symm
        rw [hrep, hcard]; rfl
  rw [← Finset.card_univ, ← huniv, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23]

/-- For every `n ≥ 2`, `2 ≤ p(n)`. -/
theorem two_le_card_partition {n : ℕ} (hn : 2 ≤ n) : 2 ≤ Fintype.card (Nat.Partition n) :=
  card_partition_two ▸ card_partition_mono hn

/-- For every `n ≥ 2`, `0 < log p(n)`. -/
theorem log_card_partition_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log (Fintype.card (Nat.Partition n) : ℝ) := by
  have h2 : 2 ≤ Fintype.card (Nat.Partition n) := two_le_card_partition hn
  exact Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card (Nat.Partition n)))

/-! ### Boltzmann Log-Partition Series and Small-Parameter Limit -/

/-- Double-series representation of `log Z(t)` for `t > 0`:
`log Z(t) = ∑' k : ℕ, -Real.log (1 - e^{-t(k+1)}) = ∑' m : ℕ, (m + 1)⁻¹ / (e^{t(m + 1)} - 1)`. -/
theorem log_boltzmannZ {t : ℝ} (ht : 0 < t) :
    Real.log (boltzmannZ t) = ∑' k : ℕ, -Real.log (1 - Real.exp (-t * (k + 1))) ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ / (Real.exp (t * (m + 1)) - 1))
        (Real.log (boltzmannZ t)) := by
  have hlt1 : ∀ k : ℕ, Real.exp (-t * (k + 1)) < 1 := fun k ↦
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hlog_summ : Summable fun k : ℕ ↦ Real.log (1 - Real.exp (-t * (k + 1))) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable (summable_exp_neg_mul_succ ht).neg
  have hprod_pos : 0 < ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) := by
    rw [← Real.rexp_tsum_eq_tprod (fun k ↦ sub_pos.mpr (hlt1 k)) hlog_summ]
    exact Real.exp_pos _
  have hprod_inv : boltzmannZ t = (∏' k : ℕ, (1 - Real.exp (-t * (k + 1))))⁻¹ := by
    rw [boltzmannZ_def]
    exact ((multipliable_one_sub_of_summable (f := fun k : ℕ ↦ Real.exp (-t * (k + 1))) <|
      (summable_exp_neg_mul_succ ht).congr fun _ ↦
        (Real.norm_of_nonneg (Real.exp_nonneg _)).symm).hasProd.inv₀
      hprod_pos.ne').tprod_eq
  have hlog_eq : Real.log (boltzmannZ t) = ∑' k : ℕ, -Real.log (1 - Real.exp (-t * (k + 1))) := by
    rw [hprod_inv, Real.log_inv,
      ← Real.rexp_tsum_eq_tprod (fun k ↦ sub_pos.mpr (hlt1 k)) hlog_summ,
      Real.log_exp, tsum_neg]
  have hrow : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1))
        (-Real.log (1 - Real.exp (-t * (k + 1)))) := fun k ↦ by
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact hlt1 k
  have hnn : ∀ p : ℕ × ℕ, 0 ≤ (Real.exp (-t * (p.1 + 1))) ^ (p.2 + 1) / ((p.2 : ℝ) + 1) :=
    fun p ↦ div_nonneg (pow_nonneg (Real.exp_nonneg _) _) (by positivity)
  have hsumm_row : ∀ k : ℕ,
      Summable fun m : ℕ ↦ (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) := fun k ↦
    (hrow k).summable
  have hsumm_outer : Summable fun k : ℕ ↦
      ∑' m : ℕ, (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) := by
    refine hlog_summ.neg.congr fun k ↦ (hrow k).tsum_eq.symm
  have hsumm_prod :
      Summable (Function.uncurry
        fun k m : ℕ ↦ (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1)) :=
    (summable_prod_of_nonneg fun p ↦ hnn p).mpr ⟨hsumm_row, hsumm_outer⟩
  have hcol : ∀ m : ℕ,
      ∑' k : ℕ, (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) =
        ((m : ℝ) + 1)⁻¹ / (Real.exp (t * (m + 1)) - 1) := fun m ↦ by
    have hr_lt : Real.exp (-t * ((m : ℝ) + 1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hg := (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left
      (Real.exp (-t * ((m : ℝ) + 1)))
    have hg' : HasSum (fun k : ℕ ↦ (Real.exp (-t * (k + 1))) ^ (m + 1))
        (Real.exp (-t * ((m : ℝ) + 1)) / (1 - Real.exp (-t * ((m : ℝ) + 1)))) := by
      refine hg.congr_fun fun k ↦ ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hdiv := hg'.div_const ((m : ℝ) + 1)
    rw [hdiv.tsum_eq]
    have hpos : 0 < t * ((m : ℝ) + 1) := by positivity
    have h1 : Real.exp (-t * ((m : ℝ) + 1)) / (1 - Real.exp (-t * ((m : ℝ) + 1))) =
        1 / (Real.exp (t * ((m : ℝ) + 1)) - 1) := by
      have hexp : Real.exp (t * ((m : ℝ) + 1)) * Real.exp (-t * ((m : ℝ) + 1)) = 1 := by
        rw [← Real.exp_add, show t * ((m : ℝ) + 1) + -t * ((m : ℝ) + 1) = 0 by ring, Real.exp_zero]
      have hne1 : 1 - Real.exp (-t * ((m : ℝ) + 1)) ≠ 0 :=
        (sub_pos.mpr hr_lt).ne'
      have hne2 : Real.exp (t * ((m : ℝ) + 1)) - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)).ne'
      rw [div_eq_div_iff hne1 hne2]
      linear_combination hexp
    rw [h1]
    ring
  have hsumm_col : ∀ m : ℕ,
      Summable fun k : ℕ ↦ (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) := fun m ↦
    ((summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦
        (Real.exp (-t * (q.2 + 1))) ^ (q.1 + 1) / ((q.1 : ℝ) + 1))
      (fun q ↦ hnn q.swap)).mp hsumm_prod.prod_symm).1 m
  have hswap :
      ∑' (k : ℕ) (m : ℕ), (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) =
        ∑' (m : ℕ) (k : ℕ), (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) :=
    (hsumm_prod.tsum_comm' hsumm_row hsumm_col).symm
  have hsumm_m : Summable fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ / (Real.exp (t * (m + 1)) - 1) := by
    have hswap_summ : Summable fun m : ℕ ↦
        ∑' k : ℕ, (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) :=
      ((summable_prod_of_nonneg (f := fun q : ℕ × ℕ ↦
          (Real.exp (-t * (q.2 + 1))) ^ (q.1 + 1) / ((q.1 : ℝ) + 1))
        (fun q ↦ hnn q.swap)).mp hsumm_prod.prod_symm).2
    exact hswap_summ.congr fun m ↦ hcol m
  have htsum_m : ∑' m : ℕ, ((m : ℝ) + 1)⁻¹ / (Real.exp (t * (m + 1)) - 1) =
      Real.log (boltzmannZ t) := by
    calc ∑' m : ℕ, ((m : ℝ) + 1)⁻¹ / (Real.exp (t * (m + 1)) - 1)
        = ∑' m : ℕ, ∑' k : ℕ, (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) :=
          tsum_congr fun m ↦ (hcol m).symm
      _ = ∑' k : ℕ, ∑' m : ℕ, (Real.exp (-t * (k + 1))) ^ (m + 1) / ((m : ℝ) + 1) := hswap.symm
      _ = ∑' k : ℕ, -Real.log (1 - Real.exp (-t * (k + 1))) :=
          tsum_congr fun k ↦ (hrow k).tsum_eq
      _ = Real.log (boltzmannZ t) := hlog_eq.symm
  exact ⟨hlog_eq, htsum_m ▸ hsumm_m.hasSum⟩

private lemma lintegral_neg_log_one_sub_exp_neg :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (-Real.log (1 - Real.exp (-x))) =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  have hterm : ∀ m : ℕ,
      IntegrableOn (fun x : ℝ ↦ Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1) =
        (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := fun m ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hint_val := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := (m : ℝ) + 1)
      zero_lt_one hm
    have hpow : IntegrableOn (fun x : ℝ ↦ Real.exp (-(((m : ℝ) + 1) * x))) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg'
        (a := (0 : ℝ)) (g := fun x : ℝ ↦ -Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1))
        (g' := fun x : ℝ ↦ Real.exp (-(((m : ℝ) + 1) * x)))
        (fun x _ ↦ by
          have hd := (Real.hasDerivAt_exp (-(((m : ℝ) + 1) * x))).comp x
            (((hasDerivAt_id x).const_mul ((m : ℝ) + 1)).neg)
          refine (hd.neg.div_const ((m : ℝ) + 1)).congr_deriv ?_
          field_simp [hm.ne'])
        (fun _ _ ↦ (Real.exp_pos _).le)
        (by
          have h0 : Tendsto (fun x : ℝ ↦ -(((m : ℝ) + 1) * x)) atTop atBot :=
            tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hm)
          simpa using (Real.tendsto_exp_atBot.comp h0).neg.div_const ((m : ℝ) + 1))
    refine ⟨hpow.div_const _, ?_⟩
    rw [integral_div]
    have heq : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(((m : ℝ) + 1) * x)) =
        ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) * Real.exp (-(((m : ℝ) + 1) * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
    rw [heq, hint_val]
    simp only [Real.Gamma_one, Real.rpow_one, one_div]
    field_simp [hm.ne']
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (-Real.log (1 - Real.exp (-x))) =
        ∑' m : ℕ, ENNReal.ofReal (Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1)) := by
    intro x hx
    have hser := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-x)) (by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx]))
    have hser' : HasSum (fun m : ℕ ↦ Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1))
        (-Real.log (1 - Real.exp (-x))) := hser.congr_fun fun m ↦ by
      rw [← Real.exp_natCast_mul]; push_cast; ring_nf
    rw [← hser'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hser'.summable]
  have hsumm_sq : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) :=
    (hasSum_zeta_two.summable.comp_injective Nat.succ_injective).congr fun _ ↦ by simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
    lintegral_tsum fun _ ↦ (by fun_prop : Measurable _).aemeasurable]
  have hcon : (fun m : ℕ ↦ ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(((m : ℝ) + 1) * x)) / ((m : ℝ) + 1))) =
      fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1) ^ 2) := funext fun m ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm m).1
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by positivity), (hterm m).2]
  rw [hcon, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_sq,
    show ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 by
      rw [← hasSum_zeta_two.tsum_eq, hasSum_zeta_two.summable.tsum_eq_zero_add]; simp]

/-- The kernel `x ↦ -log(1 - e^{-x})` is integrable on `(0, ∞)`. -/
theorem integrableOn_neg_log_one_sub_exp_neg :
    IntegrableOn (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x))) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x)))
      (volume.restrict (Set.Ioi 0)) :=
    (ContinuousOn.neg (ContinuousOn.log (by fun_prop) fun x hx ↦
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr
        (by linarith [Set.mem_Ioi.mp hx]))).ne')).aestronglyMeasurable
      measurableSet_Ioi
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ -Real.log (1 - Real.exp (-x)) := fun x hx ↦
    neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [Set.mem_Ioi.mp hx]))) (by linarith [Real.exp_pos (-x)]))
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    Real.eNorm_eq_ofReal (hnn x hx), lintegral_neg_log_one_sub_exp_neg]
  exact ENNReal.ofReal_lt_top

/-- Exact integral `∫ x in Ioi 0, -log(1 - e^{-x}) = π² / 6`. -/
theorem integral_Ioi_neg_log_one_sub_exp_neg :
    ∫ x in Set.Ioi (0 : ℝ), -Real.log (1 - Real.exp (-x)) = Real.pi ^ 2 / 6 := by
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ -Real.log (1 - Real.exp (-x)) := fun x hx ↦
    neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by linarith [Set.mem_Ioi.mp hx]))) (by linarith [Real.exp_pos (-x)]))
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono hnn)
    integrableOn_neg_log_one_sub_exp_neg.aestronglyMeasurable,
    lintegral_neg_log_one_sub_exp_neg, ENNReal.toReal_ofReal (by positivity)]

private lemma scaled_kernel_integrableOn {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ t * -Real.log (1 - Real.exp (-t * u))) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), t * -Real.log (1 - Real.exp (-t * u)) = Real.pi ^ 2 / 6 := by
  have hcomp_int : IntegrableOn (fun u : ℝ ↦ -Real.log (1 - Real.exp (-(t * u)))) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x))) 0 ht,
      mul_zero]
    exact integrableOn_neg_log_one_sub_exp_neg
  have hcomp_val : ∫ u in Set.Ioi (0 : ℝ), -Real.log (1 - Real.exp (-(t * u))) =
      t⁻¹ * (Real.pi ^ 2 / 6) := by
    rw [integral_comp_mul_left_Ioi (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x))) 0 ht,
      mul_zero, smul_eq_mul, integral_Ioi_neg_log_one_sub_exp_neg]
  have heq : (fun u : ℝ ↦ t * -Real.log (1 - Real.exp (-t * u))) =
      fun u : ℝ ↦ t * -Real.log (1 - Real.exp (-(t * u))) := by
    ext u; ring_nf
  rw [heq]
  refine ⟨hcomp_int.const_mul t, ?_⟩
  rw [integral_const_mul, hcomp_val, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- Universal upper Riemann-sum bound `t * log Z(t) ≤ π² / 6` for all `t > 0`. -/
theorem mul_log_boltzmannZ_le {t : ℝ} (ht : 0 < t) :
    t * Real.log (boltzmannZ t) ≤ Real.pi ^ 2 / 6 := by
  let g : ℝ → ℝ := fun u ↦ t * -Real.log (1 - Real.exp (-t * u))
  have hg_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u := fun u hu ↦ by
    refine mul_nonneg ht.le (neg_nonneg.mpr (Real.log_nonpos ?_ ?_))
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hu]))
    · linarith [Real.exp_pos (-t * u)]
  have hg_anti : AntitoneOn g (Set.Ioi 0) := fun u hu v hv huv ↦ by
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    have h1 : 0 < 1 - Real.exp (-t * u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hu]))
    have h2 : 1 - Real.exp (-t * u) ≤ 1 - Real.exp (-t * v) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    exact neg_le_neg (Real.log_le_log h1 h2)
  have hg_int : IntegrableOn g (Set.Ioi 0) := (scaled_kernel_integrableOn ht).1
  have hlog := (log_boltzmannZ ht).1
  have hsum_nn : Summable (fun k : ℕ ↦ g (k + 1 : ℕ)) := by
    have hs : Summable (fun k : ℕ ↦ -Real.log (1 - Real.exp (-t * (k + 1)))) := by
      simpa only [sub_eq_add_neg] using
        (Real.summable_log_one_add_of_summable (summable_exp_neg_mul_succ ht).neg).neg
    exact (hs.mul_left t).congr fun k ↦ by dsimp only [g]; push_cast; ring_nf
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, g (k + 1 : ℕ) ≤ ∫ u in Set.Ioi (0 : ℝ), g u := by
    intro N
    have hstep : ∀ k : ℕ, g (k + 1 : ℕ) ≤ ∫ u in Set.Ioc (k : ℝ) ((k : ℝ) + 1), g u := fun k ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hint_k := hg_int.mono_set (s := Set.Ioc (k : ℝ) ((k : ℝ) + 1))
        fun u hu ↦ lt_of_le_of_lt hk0 hu.1
      have hle := setIntegral_mono_on
        (integrableOn_const (C := g (k + 1 : ℕ)) (hs := measure_Ioc_lt_top.ne))
        hint_k measurableSet_Ioc fun u hu ↦ hg_anti
          (lt_of_le_of_lt hk0 hu.1)
          (show (0 : ℝ) < (k + 1 : ℕ) by positivity)
          (by push_cast; exact hu.2)
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)] at hle
      simpa using hle
    have hind : ∀ M : ℕ,
        ∑ k ∈ Finset.range M, g (k + 1 : ℕ) ≤ ∫ u in Set.Ioc (0 : ℝ) (M : ℝ), g u := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hunion : ∫ u in Set.Ioc (0 : ℝ) ((M + 1 : ℕ) : ℝ), g u =
            (∫ u in Set.Ioc (0 : ℝ) (M : ℝ), g u) +
              (∫ u in Set.Ioc (M : ℝ) ((M : ℝ) + 1), g u) := by
          rw [Nat.cast_succ, ← Set.Ioc_union_Ioc_eq_Ioc hM0 (by linarith),
            setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              (hg_int.mono_set Set.Ioc_subset_Ioi_self)
              (hg_int.mono_set fun u hu ↦ lt_of_le_of_lt hM0 hu.1)]
        have hstepM := hstep M
        rw [Finset.sum_range_succ, hunion]
        linarith
    exact (hind N).trans (setIntegral_mono_set hg_int
      ((ae_restrict_mem measurableSet_Ioi).mono hg_nn)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self))
  calc t * Real.log (boltzmannZ t)
      = ∑' k : ℕ, g (k + 1 : ℕ) := by
        rw [hlog, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp only [g]; push_cast; ring_nf
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), g u := hsum_nn.tsum_le_of_sum_range_le hpart
    _ = Real.pi ^ 2 / 6 := (scaled_kernel_integrableOn ht).2

/-- Lower Riemann-sum bound `∫_{t}^∞ (-log(1 - e^{-x})) dx ≤ t * log Z(t)` for all `t > 0`. -/
theorem integral_Ioi_le_mul_log_boltzmannZ {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi t, -Real.log (1 - Real.exp (-x)) ≤ t * Real.log (boltzmannZ t) := by
  let h : ℝ → ℝ := fun x ↦ -Real.log (1 - Real.exp (-x))
  have hh_anti : AntitoneOn h (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have h1 : 0 < 1 - Real.exp (-x) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx]))
    have h2 : 1 - Real.exp (-x) ≤ 1 - Real.exp (-y) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
    exact neg_le_neg (Real.log_le_log h1 h2)
  have hh_int : IntegrableOn h (Set.Ioi t) :=
    integrableOn_neg_log_one_sub_exp_neg.mono_set (Set.Ioi_subset_Ioi ht.le)
  have hterm : ∀ k : ℕ, h (((k : ℝ) + 1) * t) = -Real.log (1 - Real.exp (-t * (k + 1))) :=
    fun k ↦ by dsimp only [h]; ring_nf
  have hstep : ∀ k : ℕ,
      ∫ x in Set.Ioc (((k : ℝ) + 1) * t) (((k : ℝ) + 2) * t), h x ≤
        t * h (((k : ℝ) + 1) * t) := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hint_k := hh_int.mono_set (s := Set.Ioc (((k : ℝ) + 1) * t) (((k : ℝ) + 2) * t))
      fun x hx ↦ lt_of_le_of_lt (by nlinarith) hx.1
    have hle := setIntegral_mono_on hint_k
      (integrableOn_const (C := h (((k : ℝ) + 1) * t)) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun x hx ↦ hh_anti (show (0 : ℝ) < ((k : ℝ) + 1) * t by positivity)
        (lt_trans (show (0 : ℝ) < ((k : ℝ) + 1) * t by positivity) hx.1) hx.1.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by nlinarith)] at hle
    exact hle.trans_eq (by ring)
  have hpart : ∀ N : ℕ,
      ∫ x in Set.Ioc t (((N : ℝ) + 1) * t), h x ≤
        t * ∑ k ∈ Finset.range N, h (((k : ℝ) + 1) * t) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hN1 : t ≤ ((N : ℝ) + 1) * t := by nlinarith
      have hN2 : ((N : ℝ) + 1) * t ≤ ((N : ℝ) + 2) * t := by nlinarith
      have hunion : ∫ x in Set.Ioc t ((((N + 1 : ℕ) : ℝ) + 1) * t), h x =
          (∫ x in Set.Ioc t (((N : ℝ) + 1) * t), h x) +
            (∫ x in Set.Ioc (((N : ℝ) + 1) * t) (((N : ℝ) + 2) * t), h x) := by
        rw [Nat.cast_succ, show ((N : ℝ) + 1 + 1) * t = ((N : ℝ) + 2) * t by ring,
          ← Set.Ioc_union_Ioc_eq_Ioc hN1 hN2,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hh_int.mono_set fun x hx ↦ hx.1)
            (hh_int.mono_set fun x hx ↦ lt_of_le_of_lt hN1 hx.1)]
      have hstepN := hstep N
      rw [Finset.sum_range_succ, mul_add, hunion]
      linarith
  have hIoc : Tendsto (fun N : ℕ ↦ ∫ x in Set.Ioc t (((N : ℝ) + 1) * t), h x)
      atTop (𝓝 (∫ x in Set.Ioi t, h x)) :=
    (intervalIntegral_tendsto_integral_Ioi t hh_int
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const ht)).congr
      fun N ↦ intervalIntegral.integral_of_le (by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith)
  have hsumm : Summable (fun k : ℕ ↦ h (((k : ℝ) + 1) * t)) := by
    have hs : Summable (fun k : ℕ ↦ -Real.log (1 - Real.exp (-t * (k + 1)))) := by
      simpa only [sub_eq_add_neg] using
        (Real.summable_log_one_add_of_summable (summable_exp_neg_mul_succ ht).neg).neg
    exact hs.congr fun k ↦ (hterm k).symm
  have hsum_lim := (hsumm.hasSum.tendsto_sum_nat).const_mul t
  refine (le_of_tendsto_of_tendsto hIoc hsum_lim (Eventually.of_forall hpart)).trans_eq ?_
  rw [(log_boltzmannZ ht).1]
  change t * (∑' k : ℕ, h (((k : ℝ) + 1) * t)) =
    t * (∑' k : ℕ, -Real.log (1 - Real.exp (-t * (k + 1))))
  congr 1
  exact tsum_congr hterm

/-- Small-parameter asymptotic `t * log Z(t) → π² / 6` as `t → 0⁺`. -/
theorem tendsto_mul_log_boltzmannZ :
    Tendsto (fun t : ℝ ↦ t * Real.log (boltzmannZ t)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have hlo : Tendsto (fun t : ℝ ↦ ∫ x in Set.Ioi t, -Real.log (1 - Real.exp (-x)))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
    have hIoc_tendsto :
        Tendsto (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, -Real.log (1 - Real.exp (-x)))
          (𝓝[>] 0) (𝓝 0) := by
      have hsub : ContinuousWithinAt
          (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, -Real.log (1 - Real.exp (-x)))
          (Set.uIcc 0 1) 0 := by
        have hint1 : IntervalIntegrable (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x)))
            volume 0 1 := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact integrableOn_neg_log_one_sub_exp_neg.mono_set Set.Ioc_subset_Ioi_self
        exact intervalIntegral.continuousOn_primitive_interval' hint1
          (by simp : (0 : ℝ) ∈ Set.uIcc 0 1) 0 (by simp : (0 : ℝ) ∈ Set.uIcc 0 1)
      have h1 : Tendsto (fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, -Real.log (1 - Real.exp (-x)))
          (𝓝[Set.Ioc 0 1] 0) (𝓝 0) := by
        simpa using hsub.tendsto.mono_left
          (nhdsWithin_mono _ (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc))
      exact h1.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset
          (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
            self_mem_nhdsWithin)
          fun x hx ↦ ⟨hx.2, hx.1.le⟩))
    have hG_tendsto :
        Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / 6 -
            ∫ x in (0 : ℝ)..t, -Real.log (1 - Real.exp (-x)))
          (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := Real.pi ^ 2 / 6)).sub hIoc_tendsto
    refine hG_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsplit := intervalIntegral.integral_interval_add_Ioi
      integrableOn_neg_log_one_sub_exp_neg
      (integrableOn_neg_log_one_sub_exp_neg.mono_set (Set.Ioi_subset_Ioi (le_of_lt ht)))
    rw [integral_Ioi_neg_log_one_sub_exp_neg] at hsplit
    linarith [hsplit]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun _ ht ↦ integral_Ioi_le_mul_log_boltzmannZ ht)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ mul_log_boltzmannZ_le ht)

/-! ### Explicit Upper Bound and Weak Hardy–Ramanujan Asymptotic -/

/-- Explicit Hardy–Ramanujan upper bound `p(n) ≤ exp(π √(2n / 3))` valid for all `n : ℕ`. -/
theorem card_partition_le_exp (n : ℕ) :
    (Fintype.card (Nat.Partition n) : ℝ) ≤
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let t : ℝ := Real.pi / Real.sqrt (6 * (n : ℝ))
  have ht : 0 < t := _root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  have hle1 : (boltzmannMeasure t {p : Σ m : ℕ, Nat.Partition m | p.1 = n}).toReal ≤ 1 := by
    have := isProbabilityMeasure_boltzmannMeasure ht
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (measure_mono (Set.subset_univ _) |>.trans
      (by simp [measure_univ]))
  have hm_eq : (boltzmannMeasure t {p : Σ m : ℕ, Nat.Partition m | p.1 = n}).toReal =
      (Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-t * n) / boltzmannZ t := by
    rw [boltzmannMeasure_size_eq ht n, ENNReal.toReal_ofReal]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) (boltzmannZ_pos ht).le
  have h1 : (Fintype.card (Nat.Partition n) : ℝ) ≤ Real.exp (t * n) * boltzmannZ t := by
    rw [hm_eq, div_le_one (boltzmannZ_pos ht)] at hle1
    calc (Fintype.card (Nat.Partition n) : ℝ)
        = (Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-t * n) * Real.exp (t * n) := by
          rw [mul_assoc, ← Real.exp_add, show -t * n + t * n = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ boltzmannZ t * Real.exp (t * n) := mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
      _ = Real.exp (t * n) * boltzmannZ t := mul_comm _ _
  have hZ : boltzmannZ t ≤ Real.exp (Real.pi ^ 2 / (6 * t)) := by
    have hlogZ : Real.log (boltzmannZ t) ≤ Real.pi ^ 2 / (6 * t) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log (boltzmannZ t) * (6 * t) = 6 * (t * Real.log (boltzmannZ t)) := by ring
        _ ≤ 6 * (Real.pi ^ 2 / 6) := by gcongr; exact mul_log_boltzmannZ_le ht
        _ = Real.pi ^ 2 := by ring
    calc boltzmannZ t = Real.exp (Real.log (boltzmannZ t)) :=
          (Real.exp_log (boltzmannZ_pos ht)).symm
      _ ≤ Real.exp (Real.pi ^ 2 / (6 * t)) := Real.exp_le_exp.mpr hlogZ
  have hexp_eq : t * (n : ℝ) + Real.pi ^ 2 / (6 * t) = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    have h6n : (Real.sqrt (6 * (n : ℝ))) ^ 2 = 6 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hsq_pos : Real.sqrt (6 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hrt : Real.sqrt (6 * (n : ℝ)) = 3 * Real.sqrt (2 * (n : ℝ) / 3) := by
      rw [show (6 : ℝ) * (n : ℝ) = 9 * (2 * (n : ℝ) / 3) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [t]
    calc Real.pi / Real.sqrt (6 * (n : ℝ)) * (n : ℝ) +
          Real.pi ^ 2 / (6 * (Real.pi / Real.sqrt (6 * (n : ℝ))))
        = (Real.pi * (n : ℝ) + Real.pi * (Real.sqrt (6 * (n : ℝ))) ^ 2 / 6) /
            Real.sqrt (6 * (n : ℝ)) := by
          field_simp [hsq_pos, hpi_ne]
      _ = Real.pi * (n : ℝ) * 2 / Real.sqrt (6 * (n : ℝ)) := by rw [h6n]; ring
      _ = Real.pi * (6 * (n : ℝ)) / (3 * Real.sqrt (6 * (n : ℝ))) := by ring
      _ = Real.pi * (Real.sqrt (6 * (n : ℝ))) ^ 2 / (3 * Real.sqrt (6 * (n : ℝ))) := by rw [h6n]
      _ = Real.pi * (Real.sqrt (6 * (n : ℝ)) / 3) := by field_simp [hsq_pos]
      _ = Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by rw [hrt]; ring
  calc (Fintype.card (Nat.Partition n) : ℝ)
      ≤ Real.exp (t * n) * boltzmannZ t := h1
    _ ≤ Real.exp (t * n) * Real.exp (Real.pi ^ 2 / (6 * t)) :=
        mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
    _ = Real.exp (t * n + Real.pi ^ 2 / (6 * t)) := (Real.exp_add _ _).symm
    _ = Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by rw [hexp_eq]

/-- Explicit Hardy–Ramanujan logarithm upper bound `log p(n) ≤ π √(2n / 3)` for all `n : ℕ`. -/
theorem log_card_partition_le (n : ℕ) :
    Real.log (Fintype.card (Nat.Partition n) : ℝ) ≤ Real.pi * Real.sqrt (2 * (n : ℝ) / 3) :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos) |>.mpr (card_partition_le_exp n)

private lemma boltzmannVar_pos {t : ℝ} (ht : 0 < t) : 0 < boltzmannVar t := by
  rw [boltzmannVar_def]
  exact (summable_boltzmannVar ht).tsum_pos (fun _ ↦ by positivity) 0 <|
    _root_.div_pos (mul_pos (by positivity) (Real.exp_pos _))
      (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))))

private lemma memLp_size_boltzmannMeasure {t : ℝ} (ht : 0 < t) :
    MemLp (fun p : Σ m : ℕ, Nat.Partition m ↦ (p.1 : ℝ)) 2 (boltzmannMeasure t) := by
  have := isProbabilityMeasure_boltzmannMeasure ht
  have hvar := variance_size_boltzmannMeasure ht
  by_contra hnot
  have hv0 : variance (fun p : Σ m : ℕ, Nat.Partition m ↦ (p.1 : ℝ)) (boltzmannMeasure t) = 0 :=
    variance_of_not_memLp Measurable.of_discrete.aestronglyMeasurable hnot
  rw [hv0] at hvar
  exact (boltzmannVar_pos ht).ne' hvar.symm

private noncomputable def deviationRadius (n : ℕ) : ℝ :=
  2 * Real.sqrt (boltzmannVar (saddlePoint n))

private lemma deviationRadius_pos {n : ℕ} (hn : 0 < n) : 0 < deviationRadius n :=
  mul_pos two_pos (Real.sqrt_pos.mpr (boltzmannVar_pos (saddlePoint_pos hn)))

private lemma tendsto_saddlePoint_mul_sqrt :
    Tendsto (fun n : ℕ ↦ saddlePoint n * Real.sqrt n) atTop (𝓝 (Real.pi / Real.sqrt 6)) := by
  have heq : Tendsto (fun n : ℕ ↦ saddlePoint n / (Real.pi / Real.sqrt (6 * (n : ℝ))))
      atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp isEquivalent_saddlePoint
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (_root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  have h2 := heq.const_mul (Real.pi / Real.sqrt 6)
  rw [mul_one] at h2
  refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
  field_simp [hpi, hs6, hsn]

private lemma tendsto_deviationRadius_div_rpow :
    Tendsto (fun n : ℕ ↦ deviationRadius n / (n : ℝ) ^ (3 / 4 : ℝ)) atTop
      (𝓝 (2 * Real.sqrt ((Real.pi ^ 2 / 3) / (Real.pi / Real.sqrt 6) ^ 3))) := by
  have hvar_lim : Tendsto (fun n : ℕ ↦ saddlePoint n ^ 3 * boltzmannVar (saddlePoint n))
      atTop (𝓝 (Real.pi ^ 2 / 3)) :=
    tendsto_cube_mul_boltzmannVar.comp tendsto_saddlePoint_zero
  have hvar_div : Tendsto (fun n : ℕ ↦ boltzmannVar (saddlePoint n) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 ((Real.pi ^ 2 / 3) / (Real.pi / Real.sqrt 6) ^ 3)) := by
    refine (hvar_lim.div (tendsto_saddlePoint_mul_sqrt.pow 3) (by positivity)).congr' ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ht_ne : saddlePoint n ≠ 0 := (saddlePoint_pos hn).ne'
    have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt n ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num
    change saddlePoint n ^ 3 * boltzmannVar (saddlePoint n) / (saddlePoint n * Real.sqrt n) ^ 3 =
      boltzmannVar (saddlePoint n) / (n : ℝ) ^ (3 / 2 : ℝ)
    rw [hrpow, mul_pow]
    field_simp [ht_ne, hsq]
  refine ((Real.continuous_sqrt.continuousAt.tendsto.comp hvar_div).const_mul 2).congr' ?_
  refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [deviationRadius, Function.comp_def]
  rw [Real.sqrt_div (boltzmannVar_pos (saddlePoint_pos hn)).le]
  have hrpow : Real.sqrt ((n : ℝ) ^ (3 / 2 : ℝ)) = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]
    norm_num
  rw [hrpow, mul_div_assoc]

private lemma tendsto_ceil_deviationRadius_div :
    Tendsto (fun n : ℕ ↦ (Nat.ceil (deviationRadius n) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hR_div_n : Tendsto (fun n : ℕ ↦ deviationRadius n / (n : ℝ)) atTop (𝓝 0) := by
    have hn_inv14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have hprod := tendsto_deviationRadius_div_rpow.mul hn_inv14
    rw [mul_zero] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos,
      show -(3 / 4 : ℝ) + -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hsum : Tendsto (fun n : ℕ ↦ (deviationRadius n + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h := hR_div_n.add h1
    rw [add_zero] at h
    exact h.congr fun n ↦ by rw [add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (deviationRadius_pos hn).le).le
    (Nat.cast_nonneg n)

private lemma boltzmannMeasure_window_ge_half {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 2 ≤ (boltzmannMeasure (saddlePoint n)
      {p : Σ m : ℕ, Nat.Partition m | |(p.1 : ℝ) - n| ≤ deviationRadius n}).toReal := by
  have ht := saddlePoint_pos hn
  have hvar := boltzmannVar_pos ht
  have hR0 := deviationRadius_pos hn
  have := isProbabilityMeasure_boltzmannMeasure ht
  have hcheb := meas_ge_le_variance_div_sq (memLp_size_boltzmannMeasure ht) hR0
  rw [integral_size_boltzmannMeasure ht, variance_size_boltzmannMeasure ht,
    boltzmannMean_saddlePoint hn] at hcheb
  have hsq : deviationRadius n ^ 2 = 4 * boltzmannVar (saddlePoint n) := by
    dsimp only [deviationRadius]; rw [mul_pow, Real.sq_sqrt hvar.le]; norm_num
  have hsub_le : boltzmannMeasure (saddlePoint n) {p | deviationRadius n < |(p.1 : ℝ) - n|} ≤
      boltzmannMeasure (saddlePoint n) {p | deviationRadius n ≤ |(p.1 : ℝ) - n|} :=
    measure_mono fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).le
  have hprob_le : (boltzmannMeasure (saddlePoint n)
      {p | deviationRadius n < |(p.1 : ℝ) - n|}).toReal ≤ 1 / 4 := by
    have h1 : (boltzmannMeasure (saddlePoint n)
        {p | deviationRadius n < |(p.1 : ℝ) - n|}).toReal ≤
        (ENNReal.ofReal (boltzmannVar (saddlePoint n) / deviationRadius n ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (hsub_le.trans hcheb)
    rw [ENNReal.toReal_ofReal (by positivity)] at h1
    refine h1.trans_eq ?_
    rw [hsq]
    field_simp [hvar.ne']
  have hcompl : {p : Σ m : ℕ, Nat.Partition m | deviationRadius n < |(p.1 : ℝ) - n|} =
      {p : Σ m : ℕ, Nat.Partition m | |(p.1 : ℝ) - n| ≤ deviationRadius n}ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hsum_prob :
      (boltzmannMeasure (saddlePoint n)
          {p : Σ m : ℕ, Nat.Partition m | |(p.1 : ℝ) - n| ≤ deviationRadius n}).toReal +
        (boltzmannMeasure (saddlePoint n)
          {p : Σ m : ℕ, Nat.Partition m | |(p.1 : ℝ) - n| ≤ deviationRadius n}ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl MeasurableSet.of_discrete, measure_univ, ENNReal.toReal_one]
  rw [hcompl] at hprob_le
  linarith

private lemma lower_log_card_partition_shifted {n : ℕ} (hn : 0 < n) :
    saddlePoint n * ((n : ℝ) - Nat.ceil (deviationRadius n)) +
        Real.log (boltzmannZ (saddlePoint n)) -
        Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) - Real.log 2 ≤
      Real.log (Fintype.card (Nat.Partition (n + Nat.ceil (deviationRadius n))) : ℝ) := by
  let t := saddlePoint n
  let M : ℕ := Nat.ceil (deviationRadius n)
  let W : Set (Σ m : ℕ, Nat.Partition m) := {p | |(p.1 : ℝ) - n| ≤ deviationRadius n}
  let S : Finset ℕ := Finset.Icc (n - M) (n + M)
  have ht : 0 < t := saddlePoint_pos hn
  have hS_card_le : (S.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    exact_mod_cast (show S.card ≤ 2 * M + 1 by dsimp only [S]; rw [Nat.card_Icc]; omega)
  have hW_sub : W ⊆ ⋃ m ∈ S, {p : Σ k : ℕ, Nat.Partition k | p.1 = m} := by
    intro p hp
    simp only [W, Set.mem_ofPred_eq] at hp
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨p.1, Finset.mem_Icc.mpr ?_, rfl⟩
    have habs := abs_le.mp hp
    have hM_ge : deviationRadius n ≤ (M : ℝ) := Nat.le_ceil (deviationRadius n)
    constructor
    · by_cases hnm : M ≤ n
      · exact_mod_cast (show ((n - M : ℕ) : ℝ) ≤ p.1 by rw [Nat.cast_sub hnm]; linarith)
      · omega
    · exact_mod_cast (show (p.1 : ℝ) ≤ ((n + M : ℕ) : ℝ) by push_cast; linarith)
  have hW_le_union : (1 : ℝ) / 2 ≤
      ∑ m ∈ S, (boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m}).toReal := by
    have := isProbabilityMeasure_boltzmannMeasure ht
    have hfin : boltzmannMeasure t (⋃ m ∈ S, {p : Σ k : ℕ, Nat.Partition k | p.1 = m}) ≤
        ∑ m ∈ S, boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m} :=
      measure_biUnion_finset_le S _
    have hne : ∑ m ∈ S, boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    calc (1 : ℝ) / 2 ≤ (boltzmannMeasure t W).toReal := boltzmannMeasure_window_ge_half hn
      _ ≤ (boltzmannMeasure t (⋃ m ∈ S, {p : Σ k : ℕ, Nat.Partition k | p.1 = m})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hW_sub)
      _ ≤ (∑ m ∈ S, boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m}).toReal :=
          ENNReal.toReal_mono hne hfin
      _ = ∑ m ∈ S, (boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m}).toReal :=
          ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
  have hterm_le : ∀ m ∈ S,
      (boltzmannMeasure t {p : Σ k : ℕ, Nat.Partition k | p.1 = m}).toReal ≤
        (Fintype.card (Nat.Partition (n + M)) : ℝ) *
          Real.exp (-t * ((n : ℝ) - M)) / boltzmannZ t := fun m hm ↦ by
    have hZ_pos : 0 < boltzmannZ t := boltzmannZ_pos ht
    rw [boltzmannMeasure_size_eq ht m, ENNReal.toReal_ofReal
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) hZ_pos.le)]
    have hcard_le : (Fintype.card (Nat.Partition m) : ℝ) ≤
        (Fintype.card (Nat.Partition (n + M)) : ℝ) :=
      Nat.cast_le.mpr (card_partition_mono (Finset.mem_Icc.mp hm).2)
    have hm_ge : (n : ℝ) - M ≤ (m : ℝ) := by
      have h2 : ((n - M : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).1
      refine le_trans ?_ h2
      by_cases hnm : M ≤ n
      · rw [Nat.cast_sub hnm]
      · have hlt : n < M := Nat.lt_of_not_ge hnm
        rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
        linarith [(Nat.cast_lt (α := ℝ)).mpr hlt]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hcard_le (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_nonneg _) (Nat.cast_nonneg _)) hZ_pos.le
  have hsum_le : (1 : ℝ) / 2 ≤ (2 * (M : ℝ) + 1) *
      ((Fintype.card (Nat.Partition (n + M)) : ℝ) *
        Real.exp (-t * ((n : ℝ) - M)) / boltzmannZ t) :=
    (hW_le_union.trans ((Finset.sum_le_sum hterm_le).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]))).trans
      (mul_le_mul_of_nonneg_right hS_card_le
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)) (boltzmannZ_pos ht).le))
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hineq : boltzmannZ t * Real.exp (t * ((n : ℝ) - M)) / (2 * (2 * (M : ℝ) + 1)) ≤
      (Fintype.card (Nat.Partition (n + M)) : ℝ) := by
    have hZ_pos : 0 < boltzmannZ t := boltzmannZ_pos ht
    rw [mul_div_assoc', le_div_iff₀ hZ_pos] at hsum_le
    rw [div_le_iff₀ (by positivity)]
    calc boltzmannZ t * Real.exp (t * ((n : ℝ) - M))
        ≤ (2 * (2 * (M : ℝ) + 1) * (Fintype.card (Nat.Partition (n + M)) : ℝ) *
            Real.exp (-t * ((n : ℝ) - M))) * Real.exp (t * ((n : ℝ) - M)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = (Fintype.card (Nat.Partition (n + M)) : ℝ) * (2 * (2 * (M : ℝ) + 1)) := by
          rw [mul_assoc, ← Real.exp_add, show -t * ((n : ℝ) - M) + t * ((n : ℝ) - M) = 0 by ring,
            Real.exp_zero, mul_one]; ring
  have hlog_mono := Real.log_le_log
    (_root_.div_pos (mul_pos (boltzmannZ_pos ht) (Real.exp_pos _)) (by positivity)) hineq
  rw [Real.log_div (mul_pos (boltzmannZ_pos ht) (Real.exp_pos _)).ne' (by positivity),
    Real.log_mul (boltzmannZ_pos ht).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by norm_num) h2M1_pos.ne'] at hlog_mono
  linarith

private lemma tendsto_log_two_mul_ceil_div_sqrt :
    Tendsto (fun n : ℕ ↦
        Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) / Real.sqrt n)
      atTop (𝓝 0) := by
  have hle_sqrt : ∀ᶠ n in atTop,
      0 ≤ Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) / Real.sqrt n ∧
      Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) / Real.sqrt n ≤
        Real.log (2 * (n : ℝ) + 1) / Real.sqrt n := by
    filter_upwards [tendsto_ceil_deviationRadius_div.eventually (Iio_mem_nhds zero_lt_one),
      eventually_ge_atTop (1 : ℕ)] with n hMn hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_le : (Nat.ceil (deviationRadius n) : ℝ) ≤ (n : ℝ) := (div_lt_one hnpos).mp hMn |>.le
    have hlog_nn : 0 ≤ Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (deviationRadius n))])
    exact ⟨div_nonneg hlog_nn (Real.sqrt_nonneg _), by gcongr⟩
  have hlog_n_div : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / Real.sqrt n)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) :=
      h0.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / (n : ℝ)) ^ (1 / 2 : ℝ))
        atTop (𝓝 ((2 : ℝ) ^ (1 / 2 : ℝ))) := by
      have hfrac : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 2) := by
        simpa only [add_zero, Function.comp_def] using
          (tendsto_const_nhds (x := (2 : ℝ))).add
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hfrac' : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 2) :=
        hfrac.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hnpos.ne']⟩)
      exact (Real.continuousAt_rpow_const _ _ (by norm_num)).tendsto.comp hfrac'
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    rw [Real.div_rpow (by positivity) hnpos.le, Real.sqrt_eq_rpow]
    have hp : (2 * (n : ℝ) + 1) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_n_div
    (hle_sqrt.mono fun _ h ↦ h.1) (hle_sqrt.mono fun _ h ↦ h.2)

private lemma log_card_partition_div_sqrt_le {n : ℕ} (hn : 0 < n) :
    Real.log (Fintype.card (Nat.Partition n) : ℝ) / Real.sqrt n ≤
      Real.pi * Real.sqrt (2 / 3) := by
  have hle := log_card_partition_le n
  have hsqrt : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (2 / 3) * Real.sqrt n := by
    rw [show (2 : ℝ) * (n : ℝ) / 3 = (2 / 3) * (n : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  rw [hsqrt] at hle
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (by linarith)

private lemma tendsto_log_card_partition_shifted_div_sqrt :
    Tendsto (fun n : ℕ ↦
        Real.log (Fintype.card (Nat.Partition (n + Nat.ceil (deviationRadius n))) : ℝ) /
          Real.sqrt ((n + Nat.ceil (deviationRadius n) : ℕ) : ℝ))
      atTop (𝓝 (Real.pi * Real.sqrt (2 / 3))) := by
  let f : ℕ → ℝ := fun n ↦
    (saddlePoint n * ((n : ℝ) - Nat.ceil (deviationRadius n)) +
        Real.log (boltzmannZ (saddlePoint n)) -
        Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) - Real.log 2) /
      Real.sqrt ((n + Nat.ceil (deviationRadius n) : ℕ) : ℝ)
  have hterm1 : Tendsto (fun n : ℕ ↦
      saddlePoint n * ((n : ℝ) - Nat.ceil (deviationRadius n)) / Real.sqrt n)
      atTop (𝓝 (Real.pi / Real.sqrt 6)) := by
    have h := tendsto_saddlePoint_mul_sqrt.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_ceil_deviationRadius_div)
    rw [sub_zero, mul_one] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
    dsimp only; field_simp [hsn, hnpos.ne']; rw [hsq]
  have hterm2 : Tendsto (fun n : ℕ ↦ Real.log (boltzmannZ (saddlePoint n)) / Real.sqrt n)
      atTop (𝓝 (Real.pi / Real.sqrt 6)) := by
    have hZ : Tendsto (fun n : ℕ ↦ saddlePoint n * Real.log (boltzmannZ (saddlePoint n)))
        atTop (𝓝 (Real.pi ^ 2 / 6)) :=
      tendsto_mul_log_boltzmannZ.comp tendsto_saddlePoint_zero
    have h := hZ.div tendsto_saddlePoint_mul_sqrt
      (_root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
    have hlim_eq : (Real.pi ^ 2 / 6) / (Real.pi / Real.sqrt 6) = Real.pi / Real.sqrt 6 := by
      have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hs6_ne, hpi]; nlinarith [hs6]
    rw [hlim_eq] at h
    refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have ht_ne : saddlePoint n ≠ 0 := (saddlePoint_pos hn).ne'
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [Pi.div_apply]; field_simp [ht_ne, hsn]
  have hnum : Tendsto (fun n : ℕ ↦
      (saddlePoint n * ((n : ℝ) - Nat.ceil (deviationRadius n)) +
        Real.log (boltzmannZ (saddlePoint n)) -
        Real.log (2 * (Nat.ceil (deviationRadius n) : ℝ) + 1) - Real.log 2) / Real.sqrt n)
      atTop (𝓝 (Real.pi * Real.sqrt (2 / 3))) := by
    have h := ((hterm1.add hterm2).sub tendsto_log_two_mul_ceil_div_sqrt).sub
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ Real.log 2 / Real.sqrt n) atTop (𝓝 0))
    have hval : Real.pi / Real.sqrt 6 + Real.pi / Real.sqrt 6 - 0 - 0 =
        Real.pi * Real.sqrt (2 / 3) := by
      have hsq6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
        rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hsq6, Real.sqrt_div (by norm_num) 3]
      field_simp [hs2_ne, hs3_ne]; rw [hs2]; ring
    rw [hval] at h
    exact h.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by ring⟩)
  have hratio : Tendsto (fun n : ℕ ↦
      Real.sqrt n / Real.sqrt ((n + Nat.ceil (deviationRadius n) : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (Nat.ceil (deviationRadius n) : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add tendsto_ceil_deviationRadius_div
    have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp h1).inv₀ (by norm_num)
    rw [Real.sqrt_one, inv_one] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]
    rw [← Real.sqrt_inv, show ((1 : ℝ) + (Nat.ceil (deviationRadius n) : ℝ) / (n : ℝ))⁻¹ =
        (n : ℝ) / ((n : ℝ) + (Nat.ceil (deviationRadius n) : ℝ)) by field_simp [hnpos.ne'],
      Real.sqrt_div hnpos.le]
    push_cast; rfl
  have hf_lim : Tendsto f atTop (𝓝 (Real.pi * Real.sqrt (2 / 3))) := by
    have hprod := hnum.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    dsimp only [f]; field_simp [hsn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_lim tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ log_card_partition_div_sqrt_le (by omega)⟩)
  exact div_le_div_of_nonneg_right (lower_log_card_partition_shifted hn) (Real.sqrt_nonneg _)

private lemma backoff_seq_properties :
    let b : ℕ → ℕ := fun n ↦ n - Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ))
    Tendsto b atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (𝓝 1) ∧
      (∀ᶠ n in atTop, b n + Nat.ceil (deviationRadius (b n)) ≤ n) := by
  intro b
  have hpow_div : Tendsto (fun n : ℕ ↦ (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          tendsto_natCast_atTop_atTop).const_mul 2
    have hsum : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) + 1 / (n : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hceil : (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) ≤
        2 * (n : ℝ) ^ (7 / 8 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hle := div_le_div_of_nonneg_right hceil hnpos.le
    refine hle.trans_eq ?_
    rw [add_div, mul_div_assoc, div_eq_mul_inv ((n : ℝ) ^ (7 / 8 : ℝ)),
      ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnpos]
    norm_num
  have hb_atTop : Tendsto b atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow_div.eventually (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 2)))
    refine ⟨max (2 * N + 1) (max M 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlt := hM n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rw [div_lt_iff₀ hnpos] at hlt
    have hnat : 2 * Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) < n := by
      exact_mod_cast (by linarith : 2 * (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) < (n : ℝ))
    have hN : 2 * N + 1 ≤ n := le_trans (le_max_left _ _) hn
    dsimp only [b]; omega
  have hb_ratio_one : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) / (n : ℝ))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hpow_div
    refine hsub.congr' ?_
    filter_upwards [hpow_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℕ)] with n hMn hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    rw [div_lt_iff₀ hnpos] at hMn
    have hle : Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) ≤ n := by
      exact_mod_cast (by linarith : (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) ≤ n)
    dsimp only [b]; rw [Nat.cast_sub hle, sub_div, div_self hnpos.ne']
  have hb_add_le : ∀ᶠ n in atTop, b n + Nat.ceil (deviationRadius (b n)) ≤ n := by
    have hRb_lim : Tendsto (fun n : ℕ ↦ deviationRadius (b n) / (n : ℝ) ^ (7 / 8 : ℝ))
        atTop (𝓝 0) := by
      have hratio : Tendsto (fun n : ℕ ↦ ((b n : ℝ) / (n : ℝ)) ^ (3 / 4 : ℝ)) atTop (𝓝 1) := by
        simpa only [Real.one_rpow, Function.comp_def] using
          (Real.continuousAt_rpow_const _ _ (by norm_num)).tendsto.comp hb_ratio_one
      have hinv18 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
      have h := ((tendsto_deviationRadius_div_rpow.comp hb_atTop).mul hratio).mul hinv18
      rw [mul_one, mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hb_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hbn hn1
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hbpos : (0 : ℝ) < b n := Nat.cast_pos.mpr hbn
      have hp1 : (b n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hbpos _).ne'
      have hp2 : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      have hp78 : (n : ℝ) ^ (7 / 8 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      have hp18 : (n : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      change deviationRadius (b n) / (b n : ℝ) ^ (3 / 4 : ℝ) *
          (((b n : ℝ) / (n : ℝ)) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) =
        deviationRadius (b n) / (n : ℝ) ^ (7 / 8 : ℝ)
      rw [Real.div_rpow hbpos.le hnpos.le, hp78, Real.rpow_neg hnpos.le (1 / 8 : ℝ)]
      field_simp [hp1, hp2, hp18]
    have h1_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        tendsto_natCast_atTop_atTop).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only [Function.comp_def]
      rw [Real.rpow_neg (Nat.cast_pos.mpr hn).le, one_div]
    have hR_b_div : Tendsto (fun n : ℕ ↦
        (Nat.ceil (deviationRadius (b n)) : ℝ) / (n : ℝ) ^ (7 / 8 : ℝ)) atTop (𝓝 0) := by
      have hsum := hRb_lim.add h1_lim
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩) ?_
      filter_upwards [hb_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hbn hn1
      have hceil := (Nat.ceil_lt_add_one (deviationRadius_pos hbn).le).le
      rw [← add_div]
      exact div_le_div_of_nonneg_right hceil
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).le
    filter_upwards [hR_b_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hpow_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℕ)] with n hMn hpow_lt hn1
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hr78_pos : 0 < (n : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hnpos _
    rw [div_lt_one hr78_pos] at hMn
    have hM_le_ceil : Nat.ceil (deviationRadius (b n)) ≤ Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) :=
      Nat.cast_le.mp (show (Nat.ceil (deviationRadius (b n)) : ℝ) ≤
        (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) by
        linarith [hr78_pos, Nat.le_ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ))])
    rw [div_lt_iff₀ hnpos] at hpow_lt
    have hbn_le : Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) ≤ n := by
      exact_mod_cast (by linarith : (Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) : ℝ) ≤ n)
    change n - Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ)) + Nat.ceil (deviationRadius (b n)) ≤ n
    omega
  exact ⟨hb_atTop, hb_ratio_one, hb_add_le⟩

/-- Weak Hardy–Ramanujan asymptotic in ratio form:
`log p(n) / √n → π √(2 / 3)` as `n → ∞`. -/
theorem tendsto_log_card_partition_div_sqrt :
    Tendsto (fun n : ℕ ↦ Real.log (Fintype.card (Nat.Partition n) : ℝ) / Real.sqrt n)
      atTop (𝓝 (Real.pi * Real.sqrt (2 / 3))) := by
  let b : ℕ → ℕ := fun n ↦ n - Nat.ceil (2 * (n : ℝ) ^ (7 / 8 : ℝ))
  obtain ⟨hb_atTop, hb_ratio_one, hb_add_le⟩ := backoff_seq_properties
  have hb_shifted_lim := tendsto_log_card_partition_shifted_div_sqrt.comp hb_atTop
  have hsqrt_ratio : Tendsto (fun n : ℕ ↦
      Real.sqrt ((b n + Nat.ceil (deviationRadius (b n)) : ℕ) : ℝ) / Real.sqrt n)
      atTop (𝓝 1) := by
    have hM_b : Tendsto (fun n : ℕ ↦ (Nat.ceil (deviationRadius (b n)) : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_ceil_deviationRadius_div.comp hb_atTop).mul hb_ratio_one
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [hb_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hbn hn1
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hbpos : (0 : ℝ) < b n := Nat.cast_pos.mpr hbn
      dsimp only [Function.comp_def, b]; field_simp [hbpos.ne', hnpos.ne']
    have hsum := hb_ratio_one.add hM_b
    rw [add_zero] at hsum
    have h_inner : Tendsto (fun n : ℕ ↦
        ((b n + Nat.ceil (deviationRadius (b n)) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      hsum.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by push_cast; rw [add_div]⟩)
    have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp h_inner
    rw [Real.sqrt_one] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Function.comp_def]; rw [Real.sqrt_div (by positivity)]
  have hlow_lim := hb_shifted_lim.mul hsqrt_ratio
  rw [mul_one] at hlow_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_
    (eventually_atTop.mpr ⟨1, fun n hn ↦ log_card_partition_div_sqrt_le hn⟩)
  filter_upwards [hb_add_le, hb_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with
      n hn_le hbn1 hn1
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hsbn : 0 < Real.sqrt ((b n + Nat.ceil (deviationRadius (b n)) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp only [b] at hbn1 ⊢; omega))
  have hlog_mono :
      Real.log (Fintype.card (Nat.Partition (b n + Nat.ceil (deviationRadius (b n)))) : ℝ) ≤
        Real.log (Fintype.card (Nat.Partition n) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_le.mpr (card_partition_mono hn_le))
  calc Real.log (Fintype.card (Nat.Partition (b n + Nat.ceil (deviationRadius (b n)))) : ℝ) /
        Real.sqrt ((b n + Nat.ceil (deviationRadius (b n)) : ℕ) : ℝ) *
        (Real.sqrt ((b n + Nat.ceil (deviationRadius (b n)) : ℕ) : ℝ) / Real.sqrt n)
      = Real.log (Fintype.card (Nat.Partition (b n + Nat.ceil (deviationRadius (b n)))) : ℝ) /
          Real.sqrt n := by field_simp [hsbn.ne', hsn.ne']
    _ ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ) / Real.sqrt n :=
        div_le_div_of_nonneg_right hlog_mono hsn.le

/-- Weak Hardy–Ramanujan asymptotic equivalence: `log p(n) ~ π √(2n / 3)` as `n → ∞`. -/
theorem isEquivalent_log_card_partition :
    (fun n : ℕ ↦ Real.log (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'⟩)]
  have h := tendsto_log_card_partition_div_sqrt.div_const (Real.pi * Real.sqrt (2 / 3))
  rw [div_self (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'] at h
  refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (2 / 3) * Real.sqrt n := by
    rw [show (2 : ℝ) * (n : ℝ) / 3 = (2 / 3) * (n : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs23 : Real.sqrt (2 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
  rw [Pi.div_apply, hsqrt]
  field_simp [hpi, hs23, hsn]

/-- Weak Hardy–Ramanujan asymptotic along `atTop : Filter ℝ`:
`log p(⌊x⌋₊) / (π √(2x / 3)) → 1` as `x → ∞`. -/
theorem tendsto_log_card_partition_floor_div :
    Tendsto (fun x : ℝ ↦
        Real.log (Fintype.card (Nat.Partition (Nat.floor x)) : ℝ) /
          (Real.pi * Real.sqrt (2 * x / 3)))
      atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ ↦
      Real.log (Fintype.card (Nat.Partition n) : ℝ) /
        (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp isEquivalent_log_card_partition
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  have hfloor : Tendsto (fun x : ℝ ↦
      Real.log (Fintype.card (Nat.Partition (Nat.floor x)) : ℝ) /
        (Real.pi * Real.sqrt (2 * (Nat.floor x : ℝ) / 3))) atTop (𝓝 1) :=
    hnat.comp tendsto_nat_floor_atTop
  have hratio : Tendsto (fun x : ℝ ↦
      Real.sqrt (2 * (Nat.floor x : ℝ) / 3) / Real.sqrt (2 * x / 3)) atTop (𝓝 1) := by
    have h2 := Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_nat_floor_div_atTop (R := ℝ))
    rw [Real.sqrt_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    dsimp only [Function.comp_def]
    rw [Real.sqrt_div (Nat.cast_nonneg _),
      show Real.sqrt (2 * (Nat.floor x : ℝ) / 3) =
        Real.sqrt (2 / 3) * Real.sqrt (Nat.floor x) by
          rw [show (2 : ℝ) * (Nat.floor x : ℝ) / 3 = (2 / 3) * (Nat.floor x : ℝ) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)],
      show Real.sqrt (2 * x / 3) = Real.sqrt (2 / 3) * Real.sqrt x by
          rw [show (2 : ℝ) * x / 3 = (2 / 3) * x by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]]
    have hs23 : Real.sqrt (2 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    field_simp [hs23, hsx]
  have hprod := hfloor.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hflpos : 0 < Nat.floor x := Nat.floor_pos.mpr hx
  have h1 : Real.sqrt (2 * (Nat.floor x : ℝ) / 3) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : Real.sqrt (2 * x / 3) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi, h1, h2]

/-- Weak Hardy–Ramanujan asymptotic along `n ↦ ⌊c * n⌋₊` for any `c > 0`:
`log p(⌊c * n⌋₊) / (π √(2 * c * n / 3)) → 1` as `n → ∞`. -/
theorem tendsto_log_card_partition_floor_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
        Real.log (Fintype.card (Nat.Partition (Nat.floor (c * n))) : ℝ) /
          (Real.pi * Real.sqrt (2 * c * (n : ℝ) / 3)))
      atTop (𝓝 1) := by
  simpa only [Function.comp_def, mul_assoc] using
    tendsto_log_card_partition_floor_div.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: `Nat.Partition 2` is nontrivial, `p(2) ≤ exp(π √(4 / 3))`,
`0 < log p(2)`, and `0 < log Z(1)`. -/
theorem logAsymptotic_nonvacuity_witness :
    Nontrivial (Nat.Partition 2) ∧
      (Fintype.card (Nat.Partition 2) : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (2 : ℝ) / 3)) ∧
      0 < Real.log (Fintype.card (Nat.Partition 2) : ℝ) ∧
      0 < Real.log (boltzmannZ 1) := by
  have hnt : Nontrivial (Nat.Partition 2) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_partition_two]; decide)
  have hlogZ : 0 < Real.log (boltzmannZ 1) := by
    have hs := (log_boltzmannZ zero_lt_one).2
    have hnn : ∀ m : ℕ, 0 ≤ ((m : ℝ) + 1)⁻¹ / (Real.exp (1 * (m + 1)) - 1) := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact div_nonneg (inv_nonneg.mpr hm.le)
        (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
    have hpos : 0 < ∑' m : ℕ, ((m : ℝ) + 1)⁻¹ / (Real.exp (1 * (m + 1)) - 1) :=
      hs.summable.tsum_pos hnn 0 <|
        _root_.div_pos (by norm_num)
          (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
    rwa [hs.tsum_eq] at hpos
  exact ⟨hnt, card_partition_le_exp 2, log_card_partition_pos le_rfl, hlogZ⟩

end Nat.Partition
