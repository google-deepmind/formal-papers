module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
public import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
public import TauCeti.Probability.Distributions.Uniform.Finite.Moments
public import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Classical Coupon Collector Problem and Gumbel Limit Theorem

Reusable combinatorial-probability foundations for the classical coupon collector problem
(Feller 1957; Erdős–Rényi 1961; Motwani–Raghavan 1995, Section 3.6.3):
1. Elementary analytic inequalities used in coupon-collector and occupancy bounds:
   $1 - x \le e^{-x}$ for $x \in \mathbb{R}$, $4^{-x} \le 1 - x$ for $x \in [0, 1/2]$, and
   $\binom{a}{b} \le (a e / b)^b$ for $0 < b$.
2. The uniform sample space `couponSampleMeasure α r` on sequences `Fin r → α` of $r$ independent
   uniform draws with replacement from a finite nonempty coupon set $\alpha$, together with exact
   subset-omission probabilities
   $\mathbb{P}(\forall t,\, \omega(t) \notin S) = (1 - |S|/|\alpha|)^r$,
   single-coupon miss probabilities, and the union bound
   $\mathbb{P}(\neg \mathrm{Surjective}(\omega)) \le |\alpha| (1 - 1/|\alpha|)^r$.
3. Bonferroni inclusion–exclusion upper and lower bounds for the incomplete-collection event
   $\{\omega : \neg \mathrm{Surjective}(\omega)\}$ via alternating binomial partial sums.
4. The Erdős–Rényi / Motwani–Raghavan Gumbel limit theorem: for every $c \in \mathbb{R}$ and any
   sample-count sequence $r_n$ with $(r_n - n \ln n)/n \to c$, the completion probability on $n$
   coupons converges to $\exp(-e^{-c})$ (equivalently, the failure probability converges to
   $1 - \exp(-e^{-c})$), together with monotonicity in $r$ and an asymptotic sub-threshold
   vanishing corollary.

## Main declarations

- `ProbabilityTheory.one_sub_le_exp_neg`, `ProbabilityTheory.four_rpow_neg_le_one_sub`,
  `ProbabilityTheory.choose_le_mul_exp_div_pow`: elementary exponential, base-$4$, and binomial
  coefficient inequalities.
- `ProbabilityTheory.couponSampleMeasure`: uniform probability measure on `Fin r → α` for finite
  nonempty $\alpha$.
- `ProbabilityTheory.couponSampleMeasure_real_forall_notMem`,
  `ProbabilityTheory.couponSampleMeasure_real_notMem_range`,
  `ProbabilityTheory.couponSampleMeasure_real_not_surjective_le`,
  `ProbabilityTheory.couponSampleMeasure_real_not_surjective_le_exp`: exact subset-omission
  probabilities and elementary union bounds.
- `ProbabilityTheory.couponSampleMeasure_real_not_surjective_le_bonferroni`,
  `ProbabilityTheory.bonferroni_le_couponSampleMeasure_real_not_surjective`: Bonferroni
  inclusion–exclusion inequalities for incomplete coupon collections.
- `ProbabilityTheory.couponSampleMeasure_real_surjective_mono`,
  `ProbabilityTheory.tendsto_couponSampleMeasure_real_not_surjective`,
  `ProbabilityTheory.tendsto_couponSampleMeasure_real_surjective`,
  `ProbabilityTheory.exists_couponSampleMeasure_real_surjective_lt`,
  `ProbabilityTheory.exists_nontrivial_couponCollector_witness`: monotonicity, Erdős–Rényi /
  Motwani–Raghavan Gumbel limit theorems, sub-threshold vanishing, and a concrete witness.

## References

* Dan Alistarh, Peter Davies, *Collecting Coupons is Faster with Friends*, arXiv:2112.05830
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset Filter Topology

namespace ProbabilityTheory

/-! ### Elementary analytic inequalities -/

/-- For every real `x`, `1 - x ≤ Real.exp (-x)`. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- For every `x ∈ [0, 1 / 2]`, `(4 : ℝ) ^ (-x) ≤ 1 - x`. -/
theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have hw1 : 0 ≤ 1 - 2 * x := by linarith
  have hw2 : 0 ≤ 2 * x := by linarith
  have hw : (1 - 2 * x) + 2 * x = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) hw
  have hpow1 : (1 : ℝ) ^ (1 - 2 * x) = 1 := Real.one_rpow _
  have hpow2 : ((1 / 2 : ℝ)) ^ (2 * x) = (4 : ℝ) ^ (-x) := by
    have hhalf : (1 / 2 : ℝ) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hhalf, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [hpow1, one_mul, hpow2] at hgm
  linarith

/-- Upper bound on binomial coefficients: for every `a b : ℕ` with `0 < b`,
`(a.choose b : ℝ) ≤ (a * Real.exp 1 / b) ^ b`. -/
theorem choose_le_mul_exp_div_pow (a b : ℕ) (hb : 0 < b) :
    (a.choose b : ℝ) ≤ ((a : ℝ) * Real.exp 1 / b) ^ b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.choose_eq_zero_of_lt hb]
  · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hbinom :
        ((b : ℝ) / a) ^ b * (a.choose b : ℝ) ≤ (1 + (b : ℝ) / a) ^ a := by
      rw [add_comm, add_pow]
      by_cases hba : b ≤ a
      · have hmem : b ∈ range (a + 1) := mem_range.mpr (Nat.lt_succ_of_le hba)
        calc
          ((b : ℝ) / a) ^ b * (a.choose b : ℝ)
              = ((b : ℝ) / a) ^ b * (1 : ℝ) ^ (a - b) * (a.choose b : ℝ) := by ring
          _ ≤ ∑ i ∈ range (a + 1),
                ((b : ℝ) / a) ^ i * (1 : ℝ) ^ (a - i) * (a.choose i : ℝ) := by
              refine single_le_sum
                (f := fun i ↦ ((b : ℝ) / a) ^ i * (1 : ℝ) ^ (a - i) * (a.choose i : ℝ))
                (fun i _ ↦ ?_) hmem
              positivity
      · have hzero : a.choose b = 0 := Nat.choose_eq_zero_of_lt (Nat.not_le.mp hba)
        rw [hzero]
        simp only [Nat.cast_zero, mul_zero]
        positivity
    have hexp : (1 + (b : ℝ) / a) ^ a ≤ (Real.exp 1) ^ b := by
      have h1 : 1 + (b : ℝ) / a ≤ Real.exp ((b : ℝ) / a) := by
        linarith [Real.add_one_le_exp ((b : ℝ) / a)]
      calc
        (1 + (b : ℝ) / a) ^ a ≤ (Real.exp ((b : ℝ) / a)) ^ a :=
          pow_le_pow_left₀ (by positivity) h1 a
        _ = Real.exp (((b : ℝ) / a) * a) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ = Real.exp (b : ℝ) := by field_simp
        _ = (Real.exp 1) ^ b := by rw [← Real.exp_natCast_mul]; ring_nf
    have hcomb : ((b : ℝ) / a) ^ b * (a.choose b : ℝ) ≤ (Real.exp 1) ^ b :=
      hbinom.trans hexp
    have hpos_pow : 0 < ((b : ℝ) / a) ^ b := by positivity
    calc
      (a.choose b : ℝ)
          = (Real.exp 1) ^ b / ((b : ℝ) / a) ^ b *
              (((b : ℝ) / a) ^ b * (a.choose b : ℝ) / (Real.exp 1) ^ b) := by
            field_simp
      _ ≤ (Real.exp 1) ^ b / ((b : ℝ) / a) ^ b * 1 := by
            gcongr
            exact (div_le_one (by positivity)).mpr hcomb
      _ = ((a : ℝ) * Real.exp 1 / b) ^ b := by
            rw [mul_one, ← div_pow]
            congr 1
            field_simp

/-! ### Uniform coupon sampling space and subset-omission probabilities -/

/-- The uniform measure on sequences `Fin r → α` of `r` independent uniform coupon draws with
replacement from a finite coupon alphabet `α` (a probability measure when `[Nonempty α]`). -/
@[expose] noncomputable def couponSampleMeasure (α : Type*) [Fintype α]
    [MeasurableSpace α] (r : ℕ) : Measure (Fin r → α) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin r → α))

/-- Definitional unfolding of `couponSampleMeasure`. -/
theorem couponSampleMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α]
    (r : ℕ) :
    couponSampleMeasure α r = Measure.uniformOfFinset (Finset.univ : Finset (Fin r → α)) :=
  rfl

/-- `couponSampleMeasure α r` is a probability measure whenever `α` is finite and nonempty. -/
instance isProbabilityMeasure_couponSampleMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (r : ℕ) :
    IsProbabilityMeasure (couponSampleMeasure α r) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

private lemma card_filter_forall_notMem (α : Type*) [Fintype α] [DecidableEq α]
    (r : ℕ) (S : Finset α) :
    #(Finset.univ.filter fun ω : Fin r → α ↦ ∀ t : Fin r, ω t ∉ S) =
      (Fintype.card α - S.card) ^ r := by
  let e : {ω : Fin r → α // ∀ t : Fin r, ω t ∉ S} ≃ (Fin r → {a : α // a ∉ S}) :=
    { toFun := fun ω t ↦ ⟨ω.val t, ω.property t⟩
      invFun := fun f ↦ ⟨fun t ↦ (f t).val, fun t ↦ (f t).property⟩
      left_inv := fun ω ↦ by ext t; rfl
      right_inv := fun f ↦ by ext t; rfl }
  have h1 : #(Finset.univ.filter fun ω : Fin r → α ↦ ∀ t : Fin r, ω t ∉ S) =
      Fintype.card {ω : Fin r → α // ∀ t : Fin r, ω t ∉ S} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Exact probability that `r` uniform draws from `α` avoid every coupon in `S : Finset α`. -/
theorem couponSampleMeasure_real_forall_notMem {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r : ℕ) (S : Finset α) :
    (couponSampleMeasure α r).real {ω : Fin r → α | ∀ t : Fin r, ω t ∉ S} =
      (1 - (S.card : ℝ) / Fintype.card α) ^ r := by
  classical
  have hset : {ω : Fin r → α | ∀ t : Fin r, ω t ∉ S} =
      ((Finset.univ.filter fun ω : Fin r → α ↦ ∀ t : Fin r, ω t ∉ S) : Set (Fin r → α)) := by
    ext ω
    simp
  rw [couponSampleMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, hset, Finset.uniformOn_univ_real_finset, card_filter_forall_notMem]
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hle : S.card ≤ Fintype.card α := S.card_le_univ
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hle, ← div_pow]
  congr 1
  field_simp

/-- Exact probability that a fixed coupon `a : α` is never drawn in `r` uniform trials. -/
theorem couponSampleMeasure_real_notMem_range {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r : ℕ) (a : α) :
    (couponSampleMeasure α r).real {ω : Fin r → α | a ∉ Set.range ω} =
      (1 - 1 / (Fintype.card α : ℝ)) ^ r := by
  have hset : {ω : Fin r → α | a ∉ Set.range ω} =
      {ω : Fin r → α | ∀ t : Fin r, ω t ∉ ({a} : Finset α)} := by
    ext ω
    simp [Set.mem_range]
  rw [hset, couponSampleMeasure_real_forall_notMem]
  simp

/-- Union bound on the probability that `r` uniform draws fail to collect all coupons in `α`. -/
theorem couponSampleMeasure_real_not_surjective_le {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r : ℕ) :
    (couponSampleMeasure α r).real {ω : Fin r → α | ¬ Function.Surjective ω} ≤
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ r := by
  have hunion : {ω : Fin r → α | ¬ Function.Surjective ω} =
      ⋃ a : α, {ω : Fin r → α | a ∉ Set.range ω} := by
    ext ω
    simp [Function.Surjective, Set.mem_range]
  rw [hunion]
  calc
    (couponSampleMeasure α r).real (⋃ a : α, {ω : Fin r → α | a ∉ Set.range ω})
        ≤ ∑ a : α, (couponSampleMeasure α r).real {ω : Fin r → α | a ∉ Set.range ω} :=
          measureReal_iUnion_fintype_le _
    _ = ∑ _a : α, (1 - 1 / (Fintype.card α : ℝ)) ^ r := by
          simp_rw [couponSampleMeasure_real_notMem_range]
    _ = (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ r := by
          simp

/-- Exponential union bound: the probability that `r` uniform draws fail to collect all coupons
in `α` is at most `|α| * exp(-r / |α|)`. -/
theorem couponSampleMeasure_real_not_surjective_le_exp {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r : ℕ) :
    (couponSampleMeasure α r).real {ω : Fin r → α | ¬ Function.Surjective ω} ≤
      (Fintype.card α : ℝ) * Real.exp (-(r : ℝ) / Fintype.card α) := by
  have hbase : 0 ≤ 1 - 1 / (Fintype.card α : ℝ) := by
    have h1 : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.mpr Fintype.card_pos
    have hpos : (0 : ℝ) < Fintype.card α := by linarith
    rw [sub_nonneg, div_le_one hpos]
    exact h1
  have hexp1 : 1 - 1 / (Fintype.card α : ℝ) ≤ Real.exp (-1 / (Fintype.card α : ℝ)) := by
    simpa [neg_div] using one_sub_le_exp_neg (1 / (Fintype.card α : ℝ))
  calc
    (couponSampleMeasure α r).real {ω : Fin r → α | ¬ Function.Surjective ω}
        ≤ (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ r :=
          couponSampleMeasure_real_not_surjective_le r
    _ ≤ (Fintype.card α : ℝ) * (Real.exp (-1 / (Fintype.card α : ℝ))) ^ r := by
          gcongr
    _ = (Fintype.card α : ℝ) * Real.exp (-(r : ℝ) / Fintype.card α) := by
          congr 1
          rw [← Real.exp_natCast_mul]
          congr 1
          ring

/-! ### Bonferroni inclusion–exclusion inequalities -/

private lemma alternating_choose_sum_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (N.choose k : ℝ) =
      (-1 : ℝ) ^ m * ((N - 1).choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, (Nat.sub_add_cancel hN).symm⟩
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private lemma bonferroni_nat_upper (N s : ℕ) :
    (if 1 ≤ N then (1 : ℝ) else 0) ≤
      ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hite : (if 1 ≤ (0 : ℕ) then (1 : ℝ) else 0) = 0 := by simp
    have h0 : ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * ((0 : ℕ).choose k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [Nat.choose_eq_zero_of_lt hk1]
    linarith
  · have hsum := alternating_choose_sum_pos hN (2 * s + 1)
    have hsplit : ∑ k ∈ range (2 * s + 2), (-1 : ℝ) ^ k * (N.choose k : ℝ) =
        1 - ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) := by
      have h0 : 0 ∈ range (2 * s + 2) := mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have herase : (range (2 * s + 2)).erase 0 = Icc 1 (2 * s + 1) := by
        ext k
        simp only [mem_erase, mem_range, mem_Icc]
        omega
      rw [herase]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    have hneg : (-1 : ℝ) ^ (2 * s + 1) * ((N - 1).choose (2 * s + 1) : ℝ) ≤ 0 := by
      have hp : (-1 : ℝ) ^ (2 * s + 1) = -1 := by
        rw [pow_succ, Even.neg_one_pow (even_two_mul s)]
        ring
      rw [hp]
      have hnonneg : (0 : ℝ) ≤ ((N - 1).choose (2 * s + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    have h1N : 1 ≤ N := hN
    simp only [h1N, ↓reduceIte]
    linarith

private lemma bonferroni_nat_lower (N s : ℕ) :
    ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) ≤
      if 1 ≤ N then (1 : ℝ) else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hite : (if 1 ≤ (0 : ℕ) then (1 : ℝ) else 0) = 0 := rfl
    have h0 : ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * ((0 : ℕ).choose k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [Nat.choose_eq_zero_of_lt hk1]
    linarith
  · have hsum := alternating_choose_sum_pos hN (2 * s)
    have hsplit : ∑ k ∈ range (2 * s + 1), (-1 : ℝ) ^ k * (N.choose k : ℝ) =
        1 - ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (N.choose k : ℝ) := by
      have h0 : 0 ∈ range (2 * s + 1) := mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have herase : (range (2 * s + 1)).erase 0 = Icc 1 (2 * s) := by
        ext k
        simp only [mem_erase, mem_range, mem_Icc]
        omega
      rw [herase]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]
      ring
    have hpos : 0 ≤ (-1 : ℝ) ^ (2 * s) * ((N - 1).choose (2 * s) : ℝ) := by
      rw [Even.neg_one_pow (even_two_mul s), one_mul]
      exact Nat.cast_nonneg _
    have h1N : 1 ≤ N := hN
    simp only [h1N, ↓reduceIte]
    linarith

private noncomputable def missingCoupons {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (ω : Fin r → α) : Finset α :=
  Finset.univ.filter fun a : α ↦ ∀ t : Fin r, ω t ≠ a

private lemma not_surjective_iff_one_le_card_missing {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (ω : Fin r → α) :
    ¬ Function.Surjective ω ↔ 1 ≤ (missingCoupons ω).card := by
  rw [Finset.one_le_card]
  simp [missingCoupons, Finset.Nonempty, Function.Surjective]

private lemma sum_choose_missing_eq {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (r k : ℕ) :
    ∑ ω : Fin r → α, ((missingCoupons ω).card.choose k : ℝ) =
      ((Fintype.card α).choose k : ℝ) *
        ((Fintype.card α : ℝ) ^ r * (1 - (k : ℝ) / Fintype.card α) ^ r) := by
  have h1 : ∀ ω : Fin r → α,
      ((missingCoupons ω).card.choose k : ℝ) =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard k,
          if ∀ t : Fin r, ω t ∉ S then (1 : ℝ) else 0 := by
    intro ω
    rw [← Finset.card_powersetCard]
    have hfilt : ((missingCoupons ω).powersetCard k : Finset (Finset α)) =
        ((Finset.univ : Finset α).powersetCard k).filter fun S ↦ ∀ t : Fin r, ω t ∉ S := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_filter, missingCoupons,
        Finset.subset_iff, Finset.mem_univ, implies_true, true_and]
      constructor
      · rintro ⟨hS, hk⟩
        exact ⟨hk, fun t htS ↦ hS htS t rfl⟩
      · rintro ⟨hk, hnot⟩
        exact ⟨fun a haS t hta ↦ hnot t (hta ▸ haS), hk⟩
    rw [hfilt, Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hinner : ∀ S ∈ (Finset.univ : Finset α).powersetCard k,
      ∑ ω : Fin r → α, (if ∀ t : Fin r, ω t ∉ S then (1 : ℝ) else 0) =
        (Fintype.card α : ℝ) ^ r * (1 - (k : ℝ) / Fintype.card α) ^ r := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_boole]
    norm_cast
    rw [card_filter_forall_notMem]
    have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hle : S.card ≤ Fintype.card α := S.card_le_univ
    push_cast
    rw [Nat.cast_sub hle, hS.2]
    have hdiv : (Fintype.card α : ℝ) - (k : ℝ) =
        (Fintype.card α : ℝ) * (1 - (k : ℝ) / Fintype.card α) := by
      field_simp
    rw [hdiv, mul_pow]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul]

/-- Odd-order Bonferroni upper bound for the incomplete-collection probability. -/
theorem couponSampleMeasure_real_not_surjective_le_bonferroni {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r s : ℕ) :
    (couponSampleMeasure α r).real {ω : Fin r → α | ¬ Function.Surjective ω} ≤
      ∑ k ∈ Icc 1 (2 * s + 1),
        (-1 : ℝ) ^ (k + 1) * ((Fintype.card α).choose k : ℝ) *
          (1 - (k : ℝ) / Fintype.card α) ^ r := by
  classical
  have hset : {ω : Fin r → α | ¬ Function.Surjective ω} =
      ((Finset.univ.filter fun ω : Fin r → α ↦ ¬ Function.Surjective ω) : Set (Fin r → α)) := by
    ext ω; simp
  rw [couponSampleMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, hset, Finset.uniformOn_univ_real_finset]
  have hcard_tot : (Fintype.card (Fin r → α) : ℝ) = (Fintype.card α : ℝ) ^ r := by
    simp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ r := by
    have : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [hcard_tot]
  have hnum : ((Finset.univ.filter fun ω : Fin r → α ↦ ¬ Function.Surjective ω).card : ℝ) =
      ∑ ω : Fin r → α, if 1 ≤ (missingCoupons ω).card then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    norm_cast
    congr 1
    ext ω
    simp [not_surjective_iff_one_le_card_missing]
  rw [hnum, div_le_iff₀ hcard_pos]
  calc
    ∑ ω : Fin r → α, (if 1 ≤ (missingCoupons ω).card then (1 : ℝ) else 0)
        ≤ ∑ ω : Fin r → α, ∑ k ∈ Icc 1 (2 * s + 1),
            (-1 : ℝ) ^ (k + 1) * ((missingCoupons ω).card.choose k : ℝ) := by
          refine Finset.sum_le_sum fun ω _ ↦ bonferroni_nat_upper _ s
    _ = ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) *
          ∑ ω : Fin r → α, ((missingCoupons ω).card.choose k : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ = (∑ k ∈ Icc 1 (2 * s + 1),
          (-1 : ℝ) ^ (k + 1) * ((Fintype.card α).choose k : ℝ) *
            (1 - (k : ℝ) / Fintype.card α) ^ r) * (Fintype.card α : ℝ) ^ r := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_choose_missing_eq]
          ring

/-- Even-order Bonferroni lower bound for the incomplete-collection probability. -/
theorem bonferroni_le_couponSampleMeasure_real_not_surjective {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r s : ℕ) :
    ∑ k ∈ Icc 1 (2 * s),
        (-1 : ℝ) ^ (k + 1) * ((Fintype.card α).choose k : ℝ) *
          (1 - (k : ℝ) / Fintype.card α) ^ r ≤
      (couponSampleMeasure α r).real {ω : Fin r → α | ¬ Function.Surjective ω} := by
  classical
  have hset : {ω : Fin r → α | ¬ Function.Surjective ω} =
      ((Finset.univ.filter fun ω : Fin r → α ↦ ¬ Function.Surjective ω) : Set (Fin r → α)) := by
    ext ω; simp
  rw [couponSampleMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.coe_univ, hset, Finset.uniformOn_univ_real_finset]
  have hcard_tot : (Fintype.card (Fin r → α) : ℝ) = (Fintype.card α : ℝ) ^ r := by
    simp
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ r := by
    have : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [hcard_tot]
  have hnum : ((Finset.univ.filter fun ω : Fin r → α ↦ ¬ Function.Surjective ω).card : ℝ) =
      ∑ ω : Fin r → α, if 1 ≤ (missingCoupons ω).card then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    norm_cast
    congr 1
    ext ω
    simp [not_surjective_iff_one_le_card_missing]
  rw [hnum, le_div_iff₀ hcard_pos]
  calc
    (∑ k ∈ Icc 1 (2 * s),
          (-1 : ℝ) ^ (k + 1) * ((Fintype.card α).choose k : ℝ) *
            (1 - (k : ℝ) / Fintype.card α) ^ r) * (Fintype.card α : ℝ) ^ r
        = ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) *
            ∑ ω : Fin r → α, ((missingCoupons ω).card.choose k : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_choose_missing_eq]
          ring
    _ = ∑ ω : Fin r → α, ∑ k ∈ Icc 1 (2 * s),
          (-1 : ℝ) ^ (k + 1) * ((missingCoupons ω).card.choose k : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ ≤ ∑ ω : Fin r → α, (if 1 ≤ (missingCoupons ω).card then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun ω _ ↦ bonferroni_nat_lower _ s

/-! ### Monotonicity and Erdős–Rényi / Motwani–Raghavan Gumbel limit theorem -/

/-- The probability of collecting all coupons in `α` is monotone nondecreasing in the number of
trials `r`. -/
theorem couponSampleMeasure_real_surjective_mono {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (couponSampleMeasure α r₁).real {ω : Fin r₁ → α | Function.Surjective ω} ≤
      (couponSampleMeasure α r₂).real {ω : Fin r₂ → α | Function.Surjective ω} := by
  classical
  let proj : (Fin r₂ → α) → (Fin r₁ → α) := fun ω t ↦ ω (Fin.castLE hr t)
  have hproj_surj : ∀ ω : Fin r₂ → α,
      Function.Surjective (proj ω) → Function.Surjective ω := by
    intro ω h a
    obtain ⟨t, ht⟩ := h a
    exact ⟨Fin.castLE hr t, ht⟩
  have hmap : (couponSampleMeasure α r₂).map proj = couponSampleMeasure α r₁ := by
    rw [couponSampleMeasure_def, couponSampleMeasure_def]
    ext S hS
    rw [Measure.map_apply (measurable_of_finite _) hS,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.coe_univ, Finset.coe_univ]
    let F₂ : Finset (Fin r₂ → α) := Finset.univ.filter fun ω ↦ proj ω ∈ S
    let F₁ : Finset (Fin r₁ → α) := Finset.univ.filter fun ω ↦ ω ∈ S
    have hpre : proj ⁻¹' S = (F₂ : Set (Fin r₂ → α)) := by
      ext ω; simp [F₂]
    have hSfin : S = (F₁ : Set (Fin r₁ → α)) := by
      ext ω; simp [F₁]
    rw [hpre, hSfin]
    simp only [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
      Set.univ_inter, Measure.count_apply_finset, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hcard_fib_nat : F₂.card = F₁.card * Fintype.card α ^ (r₂ - r₁) := by
      let e : {ω : Fin r₂ → α // proj ω ∈ S} ≃
          {ω : Fin r₁ → α // ω ∈ S} × (Fin (r₂ - r₁) → α) :=
        { toFun := fun ω ↦
            (⟨proj ω.val, ω.property⟩, fun s ↦ ω.val ⟨r₁ + s.val, by omega⟩)
          invFun := fun p ↦
            ⟨fun t ↦ if h : (t : ℕ) < r₁ then p.1.val ⟨t, h⟩ else p.2 ⟨(t : ℕ) - r₁, by omega⟩, by
              convert p.1.property using 1
              ext t
              simp [proj, t.isLt]⟩
          left_inv := fun ω ↦ by
            ext t
            by_cases h : (t : ℕ) < r₁
            · simp [proj, h]
            · simp only [h, ↓reduceDIte]
              exact congrArg ω.val (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp h)))
          right_inv := fun p ↦ by
            ext
            · simp [proj]
            · next s =>
              have hnot : ¬ (r₁ + s.val < r₁) := by omega
              simp [hnot] }
      have hcard1 : F₂.card = Fintype.card {ω : Fin r₂ → α // proj ω ∈ S} := by
        simp [F₂, Fintype.card_subtype]
      have hcard2 : F₁.card = Fintype.card {ω : Fin r₁ → α // ω ∈ S} := by
        simp [F₁, Fintype.card_subtype]
      rw [hcard1, hcard2, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin]
    have hcard_fib :
        (F₂.card : ENNReal) = (F₁.card : ENNReal) * (Fintype.card α : ENNReal) ^ (r₂ - r₁) := by
      exact_mod_cast hcard_fib_nat
    rw [hcard_fib]
    push_cast
    have hpow_eq : (Fintype.card α : ENNReal) ^ r₂ =
        (Fintype.card α : ENNReal) ^ r₁ * (Fintype.card α : ENNReal) ^ (r₂ - r₁) := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    have hne0 : (Fintype.card α : ENNReal) ^ (r₂ - r₁) ≠ 0 := by
      have : (Fintype.card α : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact pow_ne_zero _ this
    have hnetop : (Fintype.card α : ENNReal) ^ (r₂ - r₁) ≠ ⊤ := by
      exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
    rw [hpow_eq, ENNReal.mul_inv (Or.inr hnetop) (Or.inr hne0)]
    calc
      ((Fintype.card α : ENNReal) ^ r₁)⁻¹ * ((Fintype.card α : ENNReal) ^ (r₂ - r₁))⁻¹ *
          ((F₁.card : ENNReal) * (Fintype.card α : ENNReal) ^ (r₂ - r₁))
          = ((Fintype.card α : ENNReal) ^ r₁)⁻¹ * (F₁.card : ENNReal) *
              (((Fintype.card α : ENNReal) ^ (r₂ - r₁))⁻¹ *
                (Fintype.card α : ENNReal) ^ (r₂ - r₁)) := by ring
      _ = ((Fintype.card α : ENNReal) ^ r₁)⁻¹ * (F₁.card : ENNReal) := by
          rw [ENNReal.inv_mul_cancel hne0 hnetop, mul_one]
  rw [← hmap, Measure.real_def,
    Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  exact measureReal_mono fun ω hω ↦ hproj_surj ω hω

private lemma taylor_exp_neg_remainder (x : ℝ) (m : ℕ) :
    Real.exp (-x) - ∑ k ∈ range (m + 1), (-x) ^ k / (k.factorial : ℝ) =
      (-1 : ℝ) ^ (m + 1) * ∫ t in (0 : ℝ)..x, (x - t) ^ m / (m.factorial : ℝ) * Real.exp (-t) := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, one_mul]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := by
        simpa [Pi.neg_def] using (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) h1
      convert h2.neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [neg_zero, Real.exp_zero]
    ring
  | succ m ih =>
    have hderiv_u : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ -(x - s) ^ (m + 1) / ((m + 1).factorial : ℝ))
          ((x - t) ^ m / (m.factorial : ℝ)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t x).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (x - t) ^ (m + 1 - 1) * (-1)) t :=
        HasDerivAt.comp t (hasDerivAt_pow (m + 1) (x - t)) h1
      have h3 : HasDerivAt (fun s : ℝ ↦ -(x - s) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (-(((m + 1 : ℕ) : ℝ) * (x - t) ^ (m + 1 - 1) * (-1)) / ((m + 1).factorial : ℝ)) t :=
        h2.neg.div_const ((m + 1).factorial : ℝ)
      convert h3 using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      have hfact : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hderiv_v : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := by
        simpa [Pi.neg_def] using (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) h1
      convert h2 using 1
      ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, neg_zero, zero_div, zero_mul, sub_zero, Real.exp_zero, mul_one] at hibp
    have hrec : ∫ t in (0 : ℝ)..x, (x - t) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t) =
        x ^ (m + 1) / ((m + 1).factorial : ℝ) -
          ∫ t in (0 : ℝ)..x, (x - t) ^ m / (m.factorial : ℝ) * Real.exp (-t) := by
      have hibp' :
          ∫ t in (0 : ℝ)..x, (x - t) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t) =
            0 - -x ^ (m + 1) / ((m + 1).factorial : ℝ) -
              ∫ t in (0 : ℝ)..x, (x - t) ^ m / (m.factorial : ℝ) * Real.exp (-t) := by
        rw [← hibp]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
      rw [hibp']
      ring
    rw [Finset.sum_range_succ, ← sub_sub, ih, hrec]
    have hneg_pow : (-x) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * x ^ (m + 1) := by
      rw [← mul_pow]; ring_nf
    rw [hneg_pow, pow_succ (-1 : ℝ) (m + 1)]
    ring

private lemma one_sub_exp_neg_le_partial {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    1 - Real.exp (-x) ≤
      ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)) := by
  have hrem := taylor_exp_neg_remainder x (2 * s + 1)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x,
      (x - t) ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ) * Real.exp (-t) := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
    positivity
  have hpow : (-1 : ℝ) ^ (2 * s + 1 + 1) = 1 := by
    have : 2 * s + 1 + 1 = 2 * (s + 1) := by ring
    rw [this, Even.neg_one_pow (even_two_mul (s + 1))]
  have h0 : 0 ∈ range (2 * s + 2) := mem_range.mpr (by omega)
  have hsplit : ∑ k ∈ range (2 * s + 2), (-x) ^ k / (k.factorial : ℝ) =
      1 - ∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ h0]
    have herase : (range (2 * s + 2)).erase 0 = Icc 1 (2 * s + 1) := by
      ext k; simp only [mem_erase, mem_range, mem_Icc]; omega
    rw [herase]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkx : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [← mul_pow]; ring_nf
    rw [hkx, pow_succ]
    ring
  rw [hpow, one_mul, hsplit] at hrem
  linarith

private lemma partial_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)) ≤ 1 - Real.exp (-x) := by
  have hrem := taylor_exp_neg_remainder x (2 * s)
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x,
      (x - t) ^ (2 * s) / ((2 * s).factorial : ℝ) * Real.exp (-t) := by
    refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    have hxt : 0 ≤ x - t := sub_nonneg.mpr ht.2
    positivity
  have hpow : (-1 : ℝ) ^ (2 * s + 1) = -1 := by
    rw [pow_succ, Even.neg_one_pow (even_two_mul s)]
    ring
  have h0 : 0 ∈ range (2 * s + 1) := mem_range.mpr (by omega)
  have hsplit : ∑ k ∈ range (2 * s + 1), (-x) ^ k / (k.factorial : ℝ) =
      1 - ∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ h0]
    have herase : (range (2 * s + 1)).erase 0 = Icc 1 (2 * s) := by
      ext k; simp only [mem_erase, mem_range, mem_Icc]; omega
    rw [herase]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkx : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [← mul_pow]; ring_nf
    rw [hkx, pow_succ]
    ring
  rw [hpow, hsplit] at hrem
  linarith

private lemma partial_gap_le (x : ℝ) (s : ℕ) :
    (∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ))) -
      (∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ))) =
        x ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ) := by
  have hIcc : Icc 1 (2 * s + 1) = insert (2 * s + 1) (Icc 1 (2 * s)) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hpow : (-1 : ℝ) ^ (2 * s + 1 + 1) = 1 := by
    have : 2 * s + 1 + 1 = 2 * (s + 1) := by ring
    rw [this, Even.neg_one_pow (even_two_mul (s + 1))]
  rw [hpow]
  ring

private lemma tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n.choose k : ℝ) / (n : ℝ) ^ k))
      atTop (nhds (1 / (k.factorial : ℝ))) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hmul : Tendsto (fun n : ℕ ↦
        ((n.choose k : ℝ) / (n : ℝ) ^ k) * (((n : ℝ) - k) / ((n : ℝ) * (k + 1)))) atTop
        (nhds ((1 / (k.factorial : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)))) := by
      refine ih.mul ?_
      have h1 : Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / n) / ((k + 1 : ℕ) : ℝ)) atTop
          (nhds ((1 - 0) / ((k + 1 : ℕ) : ℝ))) := by
        refine (tendsto_const_nhds.sub ?_).div_const _
        exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hev : (fun n : ℕ ↦ ((n : ℝ) - k) / ((n : ℝ) * (k + 1))) =ᶠ[atTop]
          (fun n : ℕ ↦ (1 - (k : ℝ) / n) / ((k + 1 : ℕ) : ℝ)) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        push_cast
        field_simp
      rw [sub_zero] at h1
      exact h1.congr' hev.symm
    have hev_choose : (fun n : ℕ ↦ ((n.choose (k + 1) : ℝ) / (n : ℝ) ^ (k + 1))) =ᶠ[atTop]
        (fun n : ℕ ↦ ((n.choose k : ℝ) / (n : ℝ) ^ k) * (((n : ℝ) - k) / ((n : ℝ) * (k + 1)))) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsucc := Nat.choose_succ_right_eq n k
      have hcast : ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
          (n.choose k : ℝ) * ((n : ℝ) - k) := by
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega)
        rw [← hsub]
        exact_mod_cast hsucc
      rw [pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc
        ((n.choose (k + 1) : ℝ) / ((n : ℝ) ^ k * (n : ℝ)))
            = ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) /
                ((n : ℝ) ^ k * ((n : ℝ) * ((k + 1 : ℕ) : ℝ))) := by field_simp
        _ = ((n.choose k : ℝ) * ((n : ℝ) - k)) /
              ((n : ℝ) ^ k * ((n : ℝ) * ((k + 1 : ℕ) : ℝ))) := by rw [hcast]
        _ = ((n.choose k : ℝ) / (n : ℝ) ^ k) * (((n : ℝ) - k) / ((n : ℝ) * (k + 1))) := by
              push_cast
              field_simp
    have hlim : (1 / (k.factorial : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) =
        1 / ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hlim] at hmul
    exact hmul.congr' hev_choose.symm

private lemma log_one_sub_ge_of_le_half {y : ℝ} (hy1 : y ≤ 1 / 2) :
    -y - 2 * y ^ 2 ≤ Real.log (1 - y) := by
  have h1y_pos : 0 < 1 - y := by linarith
  have hexp := Real.add_one_le_exp (y / (1 - y))
  have hfrac : y / (1 - y) + 1 = (1 - y)⁻¹ := by
    field_simp
    ring
  rw [hfrac] at hexp
  have hlog := Real.log_le_log (inv_pos.mpr h1y_pos) hexp
  rw [Real.log_inv, Real.log_exp] at hlog
  have hquad : y / (1 - y) ≤ y + 2 * y ^ 2 := by
    rw [div_le_iff₀ h1y_pos]
    nlinarith
  linarith

private lemma tendsto_term_k (k : ℕ) (hk : 1 ≤ k) (c : ℝ) {r : ℕ → ℕ}
    (hr : Tendsto (fun n : ℕ ↦ ((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ ↦
        ((n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (r n))) atTop
      (nhds ((Real.exp (-c)) ^ k / (k.factorial : ℝ))) := by
  have h1 := tendsto_choose_div_pow k
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.rpow_one] using h0
  have hr_div_n2 : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦
        (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) * (1 / (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ) ^ 2) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      field_simp
      ring
    have hlim : Tendsto (fun n : ℕ ↦
        (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) * (1 / (n : ℝ)) +
          Real.log (n : ℝ) / (n : ℝ)) atTop (nhds (c * 0 + 0)) := by
      refine (hr.mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add hlog_n
    rw [mul_zero, zero_add] at hlim
    exact hlim.congr' heq
  have hexp_arg : Tendsto (fun n : ℕ ↦
      (k : ℝ) * Real.log n + (r n : ℝ) * Real.log (1 - (k : ℝ) / n)) atTop
      (nhds (-(k : ℝ) * c)) := by
    have hupper : Tendsto (fun n : ℕ ↦
        -(k : ℝ) * (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)))
        atTop (nhds (-(k : ℝ) * c)) := tendsto_const_nhds.mul hr
    have hlower : Tendsto (fun n : ℕ ↦
        -(k : ℝ) * (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) -
          2 * (k : ℝ) ^ 2 * ((r n : ℝ) / (n : ℝ) ^ 2)) atTop
        (nhds (-(k : ℝ) * c - 2 * (k : ℝ) ^ 2 * 0)) :=
      hupper.sub (tendsto_const_nhds.mul hr_div_n2)
    rw [mul_zero, sub_zero] at hlower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hy1 : (k : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        have : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hlog_ge := log_one_sub_ge_of_le_half hy1
      have hr_nonneg : (0 : ℝ) ≤ r n := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hr_nonneg
      calc
        -(k : ℝ) * (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) -
            2 * (k : ℝ) ^ 2 * ((r n : ℝ) / (n : ℝ) ^ 2)
            = (k : ℝ) * Real.log n + (r n : ℝ) * (-((k : ℝ) / n) - 2 * ((k : ℝ) / n) ^ 2) := by
              field_simp
              ring
        _ ≤ (k : ℝ) * Real.log n + (r n : ℝ) * Real.log (1 - (k : ℝ) / n) := by linarith
    · filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1y_pos : 0 < 1 - (k : ℝ) / n := by
        rw [sub_pos, div_lt_one hn_pos]
        have : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hlog_le : Real.log (1 - (k : ℝ) / n) ≤ -((k : ℝ) / n) := by
        have := Real.log_le_log h1y_pos (one_sub_le_exp_neg ((k : ℝ) / n))
        rwa [Real.log_exp] at this
      have hr_nonneg : (0 : ℝ) ≤ r n := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hlog_le hr_nonneg
      calc
        (k : ℝ) * Real.log n + (r n : ℝ) * Real.log (1 - (k : ℝ) / n)
            ≤ (k : ℝ) * Real.log n + (r n : ℝ) * (-((k : ℝ) / n)) := by linarith
        _ = -(k : ℝ) * (((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) := by
              field_simp
              ring
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (1 - (k : ℝ) / n) ^ (r n)) atTop
      (nhds ((Real.exp (-c)) ^ k)) := by
    have hcont := (Real.continuous_exp.tendsto (-(k : ℝ) * c)).comp hexp_arg
    have hlim_eq : Real.exp (-(k : ℝ) * c) = (Real.exp (-c)) ^ k := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hlim_eq] at hcont
    have hev : (fun n : ℕ ↦
        Real.exp ((k : ℝ) * Real.log n + (r n : ℝ) * Real.log (1 - (k : ℝ) / n))) =ᶠ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ k * (1 - (k : ℝ) / n) ^ (r n)) := by
      filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1y_pos : 0 < 1 - (k : ℝ) / n := by
        rw [sub_pos, div_lt_one hn_pos]
        have : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log hn_pos,
        Real.exp_natCast_mul, Real.exp_log h1y_pos]
    exact hcont.congr' hev
  have hprod := h1.mul h2
  have hev_prod : (fun n : ℕ ↦
      ((n.choose k : ℝ) / (n : ℝ) ^ k) * ((n : ℝ) ^ k * (1 - (k : ℝ) / n) ^ (r n))) =ᶠ[atTop]
      (fun n : ℕ ↦ (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (r n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hn_pos.ne'
    field_simp
  have hlim_prod : (1 / (k.factorial : ℝ)) * (Real.exp (-c)) ^ k =
      (Real.exp (-c)) ^ k / (k.factorial : ℝ) := by ring
  rw [hlim_prod] at hprod
  exact hprod.congr' hev_prod

private lemma tendsto_finset_sum_atTop {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ S, f i n) atTop (nhds (∑ i ∈ S, l i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Erdős–Rényi / Motwani–Raghavan Gumbel limit for the failure probability in the classical
coupon collector problem: if `r n` satisfies `(r n - n * log n) / n → c`, then the probability of
failing to collect all `n` coupons after `r n` uniform draws converges to
`1 - exp(-exp(-c))`. -/
theorem tendsto_couponSampleMeasure_real_not_surjective (c : ℝ) {r : ℕ → ℕ}
    (hr : Tendsto (fun n : ℕ ↦ ((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ ↦
        (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | ¬ Function.Surjective ω})
      atTop (nhds (1 - Real.exp (-Real.exp (-c)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let x : ℝ := Real.exp (-c)
  have hx_nonneg : 0 ≤ x := (Real.exp_pos _).le
  have htail_lim : Tendsto (fun s : ℕ ↦ x ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ))
      atTop (nhds 0) := by
    have h0 := (Real.summable_pow_div_factorial x).tendsto_atTop_zero
    have hsub : Tendsto (fun s : ℕ ↦ 2 * s + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
    exact h0.comp hsub
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  have hs0 : x ^ (2 * s + 1) / ((2 * s + 1).factorial : ℝ) < ε / 2 := by
    have h := hs s le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hlim_even : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Icc 1 (2 * s),
        (-1 : ℝ) ^ (k + 1) * (((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))))
      atTop
      (nhds (∑ k ∈ Icc 1 (2 * s), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)))) := by
    refine tendsto_finset_sum_atTop (Icc 1 (2 * s)) _ _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hshift : Tendsto (fun n : ℕ ↦
        ((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))) atTop
        (nhds (x ^ k / (k.factorial : ℝ))) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, x] using
        (tendsto_term_k k hk1 c hr).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.mul hshift
  have hlim_odd : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Icc 1 (2 * s + 1),
        (-1 : ℝ) ^ (k + 1) * (((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))))
      atTop
      (nhds (∑ k ∈ Icc 1 (2 * s + 1), (-1 : ℝ) ^ (k + 1) * (x ^ k / (k.factorial : ℝ)))) := by
    refine tendsto_finset_sum_atTop (Icc 1 (2 * s + 1)) _ _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hshift : Tendsto (fun n : ℕ ↦
        ((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))) atTop
        (nhds (x ^ k / (k.factorial : ℝ))) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, x] using
        (tendsto_term_k k hk1 c hr).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.mul hshift
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_even) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_odd) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hbonf_lo : ∑ k ∈ Icc 1 (2 * s),
      (-1 : ℝ) ^ (k + 1) * (((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))) ≤
      (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | ¬ Function.Surjective ω} := by
    simpa [Fintype.card_fin, mul_assoc] using
      bonferroni_le_couponSampleMeasure_real_not_surjective (α := Fin (n + 1)) (r (n + 1)) s
  have hbonf_hi :
      (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | ¬ Function.Surjective ω} ≤
      ∑ k ∈ Icc 1 (2 * s + 1),
        (-1 : ℝ) ^ (k + 1) * (((n + 1).choose k : ℝ) * (1 - (k : ℝ) / (n + 1)) ^ (r (n + 1))) := by
    simpa [Fintype.card_fin, mul_assoc] using
      couponSampleMeasure_real_not_surjective_le_bonferroni (α := Fin (n + 1)) (r (n + 1)) s
  have htaylor_lo := partial_le_one_sub_exp_neg hx_nonneg s
  have htaylor_hi := one_sub_exp_neg_le_partial hx_nonneg s
  have hgap := partial_gap_le x s
  have hx_def : x = Real.exp (-c) := rfl
  rw [← hx_def]
  constructor <;> linarith

/-- Erdős–Rényi / Motwani–Raghavan Gumbel limit for the success probability in the classical
coupon collector problem: if `(r n - n * log n) / n → -c`, then the probability of collecting
all `n` coupons after `r n` uniform draws converges to `exp(-exp c)`. -/
theorem tendsto_couponSampleMeasure_real_surjective (c : ℝ) {r : ℕ → ℕ}
    (hr : Tendsto (fun n : ℕ ↦ ((r n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ)) atTop (nhds (-c))) :
    Tendsto (fun n : ℕ ↦
        (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | Function.Surjective ω})
      atTop (nhds (Real.exp (-Real.exp c))) := by
  have hfail := tendsto_couponSampleMeasure_real_not_surjective (-c) hr
  rw [neg_neg] at hfail
  have hcomp : ∀ n : ℕ,
      (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | Function.Surjective ω} =
        1 - (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real {ω | ¬ Function.Surjective ω} := by
    intro n
    have h := measureReal_add_measureReal_compl
      (μ := couponSampleMeasure (Fin (n + 1)) (r (n + 1)))
      (s := {ω : Fin (r (n + 1)) → Fin (n + 1) | Function.Surjective ω})
      (Set.toFinite _).measurableSet
    have huniv : (couponSampleMeasure (Fin (n + 1)) (r (n + 1))).real Set.univ = 1 := by
      simp [Measure.real]
    have hcompl :
        ({ω : Fin (r (n + 1)) → Fin (n + 1) | Function.Surjective ω}ᶜ) =
          {ω : Fin (r (n + 1)) → Fin (n + 1) | ¬ Function.Surjective ω} := by
      ext ω; simp
    rw [huniv, hcompl] at h
    linarith
  simp_rw [hcomp]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail
  have hval : (1 : ℝ) - (1 - Real.exp (-Real.exp c)) = Real.exp (-Real.exp c) := by ring
  rwa [hval] at hlim

/-- Sub-threshold vanishing corollary: for every `ε > 0`, there exist `c > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀` and all `r : ℕ` with `(r : ℝ) ≤ n * (Real.log n - c)`, the
probability that `r` uniform draws collect all `n` coupons is strictly less than `ε`. -/
theorem exists_couponSampleMeasure_real_surjective_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 2 ≤ N₀ ∧ ∀ (n r : ℕ) [NeZero n], N₀ ≤ n →
      (r : ℝ) ≤ (n : ℝ) * (Real.log n - c) →
      (couponSampleMeasure (Fin n) r).real {ω | Function.Surjective ω} < ε := by
  let M : ℝ := max 1 (Real.log (2 / ε) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := max 1 (Real.log M + 1)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_bound : Real.exp (-Real.exp c) < ε / 2 := by
    have hlogM : Real.log M < c := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hM_lt : M < Real.exp c := (Real.log_lt_iff_lt_exp hM_pos).mp hlogM
    have hlog2ε : Real.log (2 / ε) < Real.exp c :=
      lt_of_lt_of_le (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) hM_lt.le
    have h2ε_lt : 2 / ε < Real.exp (Real.exp c) :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp hlog2ε
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (by positivity) h2ε_lt
    have heq : (2 / ε)⁻¹ = ε / 2 := by field_simp
    rwa [heq] at hinv
  let r₀ : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * (Real.log n - c))
  have hr₀_lim : Tendsto (fun n : ℕ ↦ ((r₀ n : ℝ) - (n : ℝ) * Real.log n) / (n : ℝ))
      atTop (nhds (-c)) := by
    have hlo : Tendsto (fun n : ℕ ↦ -c - 1 / (n : ℝ)) atTop (nhds (-c - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp c) + 2)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt : Real.exp c < n := by
        have : (Nat.ceil (Real.exp c) : ℝ) + 2 ≤ n := by exact_mod_cast hn
        linarith [Nat.le_ceil (Real.exp c)]
      have hlog_ge : c ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
      have harg_nonneg : 0 ≤ (n : ℝ) * (Real.log n - c) := by
        have : 0 ≤ Real.log n - c := sub_nonneg.mpr hlog_ge
        positivity
      have hfloor_gt : (n : ℝ) * (Real.log n - c) - 1 < (r₀ n : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log n - c))]
      have hmul : (-c - 1 / (n : ℝ)) * (n : ℝ) ≤ ((r₀ n : ℝ) - (n : ℝ) * Real.log n) := by
        calc
          (-c - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (Real.log n - c) - 1 - (n : ℝ) * Real.log n := by
            field_simp
            ring
          _ ≤ (r₀ n : ℝ) - (n : ℝ) * Real.log n := by linarith
      exact (le_div_iff₀ hn_pos).mpr hmul
    · filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp c) + 2)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt : Real.exp c < n := by
        have : (Nat.ceil (Real.exp c) : ℝ) + 2 ≤ n := by exact_mod_cast hn
        linarith [Nat.le_ceil (Real.exp c)]
      have hlog_ge : c ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hn_gt.le
      have harg_nonneg : 0 ≤ (n : ℝ) * (Real.log n - c) := by
        have : 0 ≤ Real.log n - c := sub_nonneg.mpr hlog_ge
        positivity
      have hfloor_le : (r₀ n : ℝ) ≤ (n : ℝ) * (Real.log n - c) := Nat.floor_le harg_nonneg
      rw [div_le_iff₀ hn_pos]
      linarith
  have hlim := tendsto_couponSampleMeasure_real_surjective c hr₀_lim
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨c, N₁ + 2, hc_pos, by omega, fun n r _ hn hr ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : N₁ ≤ m := by omega
  have hdist := hN₁ m hm
  rw [Real.dist_eq, abs_lt] at hdist
  have hmon : (couponSampleMeasure (Fin (m + 1)) r).real {ω | Function.Surjective ω} ≤
      (couponSampleMeasure (Fin (m + 1)) (r₀ (m + 1))).real {ω | Function.Surjective ω} := by
    refine couponSampleMeasure_real_surjective_mono (Nat.le_floor hr)
  linarith

/-- Concrete non-vacuity witness for `couponSampleMeasure`: for `α = Fin 2` and `r = 2`,
exactly half of the `2 ^ 2 = 4` sample sequences are surjective. -/
theorem exists_nontrivial_couponCollector_witness :
    ∃ (r : ℕ), Nontrivial (Fin 2) ∧
      (couponSampleMeasure (Fin 2) r).real {ω : Fin r → Fin 2 | Function.Surjective ω} = 1 / 2 := by
  refine ⟨2, inferInstance, ?_⟩
  have hcomp :
      (couponSampleMeasure (Fin 2) 2).real {ω : Fin 2 → Fin 2 | Function.Surjective ω} =
        1 - (couponSampleMeasure (Fin 2) 2).real {ω : Fin 2 → Fin 2 | ¬ Function.Surjective ω} := by
    have h := measureReal_add_measureReal_compl (μ := couponSampleMeasure (Fin 2) 2)
      (s := {ω : Fin 2 → Fin 2 | Function.Surjective ω}) (Set.toFinite _).measurableSet
    have huniv : (couponSampleMeasure (Fin 2) 2).real Set.univ = 1 := by
      simp [Measure.real]
    have hcompl :
        ({ω : Fin 2 → Fin 2 | Function.Surjective ω}ᶜ) =
          {ω : Fin 2 → Fin 2 | ¬ Function.Surjective ω} := by
      ext ω; simp
    rw [huniv, hcompl] at h
    linarith
  rw [hcomp]
  have hunion : {ω : Fin 2 → Fin 2 | ¬ Function.Surjective ω} =
      ({ω : Fin 2 → Fin 2 | ∀ t : Fin 2, ω t ∉ ({0} : Finset (Fin 2))} ∪
       {ω : Fin 2 → Fin 2 | ∀ t : Fin 2, ω t ∉ ({1} : Finset (Fin 2))}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Function.Surjective, Set.mem_union, Finset.mem_singleton]
    constructor
    · intro h
      push Not at h
      obtain ⟨a, ha⟩ := h
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (h0 | h1) h
      · obtain ⟨t, ht⟩ := h 0; exact h0 t ht
      · obtain ⟨t, ht⟩ := h 1; exact h1 t ht
  have hdisj : Disjoint
      {ω : Fin 2 → Fin 2 | ∀ t : Fin 2, ω t ∉ ({0} : Finset (Fin 2))}
      {ω : Fin 2 → Fin 2 | ∀ t : Fin 2, ω t ∉ ({1} : Finset (Fin 2))} := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    have h0' := h0 0
    have h1' := h1 0
    simp only [Finset.mem_singleton] at h0' h1'
    rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h | h
    · exact h0' h
    · exact h1' h
  rw [hunion, measureReal_union hdisj (Set.toFinite _).measurableSet,
    couponSampleMeasure_real_forall_notMem, couponSampleMeasure_real_forall_notMem]
  simp only [Finset.card_singleton, Nat.cast_one, Fintype.card_fin, Nat.cast_ofNat]
  norm_num

end ProbabilityTheory
