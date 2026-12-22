module

public import PaperLib.NumberTheory.ArithmeticFunction.PiltzDivisor
public import PaperLib.NumberTheory.Multiplicative.Random.Models
public import PaperLib.NumberTheory.Multiplicative.Random.Orthogonality
public import PaperLib.NumberTheory.Multiplicative.Random.SmoothFiltrations

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Short-Interval Fourth Moments for Random Multiplicative Functions

This module establishes short-interval fourth-moment bounds for partial sums of Steinhaus and
Rademacher random multiplicative functions via the $k$-fold Piltz divisor functions
`ArithmeticFunction.piltzDivisor` and squarefree four-tuple divisor factorizations.

## Main declarations

- `RandomMultiplicative.IsSteinhausRandomMult.integral_norm_sum_mul_pow_four_le`,
  `RandomMultiplicative.IsSteinhausRandomMult.integral_norm_partialSum_sub_pow_four_le`:
  Steinhaus fourth-moment divisor-weight inequality and short-interval bound with logarithmic
  exponent $14/3$.
- `RandomMultiplicative.IsRademacherRandomMult.integral_norm_sum_mul_pow_four_le`,
  `RandomMultiplicative.IsRademacherRandomMult.integral_norm_partialSum_sub_pow_four_le`:
  Rademacher fourth-moment $d_3$-weight inequality and short-interval bound with logarithmic
  exponent $52/3$.
- `RandomMultiplicative.IsRandomMultiplicative.integral_norm_partialSum_sub_pow_four_le`:
  unified short-interval fourth-moment bound across both models.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ArithmeticFunction Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real Topology

namespace RandomMultiplicative

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

private lemma measurableSet_intUnits (s : Set ℤˣ) : MeasurableSet s :=
  ⟨Units.val '' s, MeasurableSet.of_discrete, Units.val_injective.preimage_image s⟩

private lemma sum_Icc_sub_sum_Icc_eq_sum_Ioc {α : Type*} [AddCommGroup α] (g : ℕ → α)
    {u v : ℕ} (huv : u ≤ v) :
    (∑ n ∈ Finset.Icc 1 v, g n) - (∑ n ∈ Finset.Icc 1 u, g n) =
      ∑ n ∈ Finset.Ioc u v, g n := by
  have hsub : Finset.Icc 1 u ⊆ Finset.Icc 1 v := Finset.Icc_subset_Icc_right huv
  have hsdiff : Finset.Icc 1 v \ Finset.Icc 1 u = Finset.Ioc u v := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

private lemma holder_sum_Ioc_rpow_three (u v : ℕ) (g : ℕ → ℝ)
    (hg : ∀ n ∈ Finset.Ioc u v, 0 ≤ g n) :
    (∑ n ∈ Finset.Ioc u v, g n) ^ 2 ≤
      ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (∑ n ∈ Finset.Ioc u v, g n ^ 3) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.Ioc u v)
    (f := fun _ ↦ (1 : ℝ)) (g := g) hpq (fun _ _ ↦ zero_le_one) hg
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, mul_one] at hholder
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc u v, g n := Finset.sum_nonneg hg
  have hpow := pow_le_pow_left₀ hsum_nn hholder 2
  rw [mul_pow, ← Real.rpow_natCast (((v - u : ℕ) : ℝ) ^ (1 / (3 / 2 : ℝ))) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_natCast ((∑ n ∈ Finset.Ioc u v, g n ^ (3 : ℝ)) ^ (1 / (3 : ℝ))) 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun n hn ↦ Real.rpow_nonneg (hg n hn) 3)] at hpow
  have hexp1 : (1 / (3 / 2 : ℝ)) * (2 : ℕ) = (4 / 3 : ℝ) := by norm_num
  have hexp2 : (1 / (3 : ℝ)) * (2 : ℕ) = (2 / 3 : ℝ) := by norm_num
  rw [hexp1, hexp2] at hpow
  simpa only [Real.rpow_ofNat] using hpow

/-- **Steinhaus fourth-moment divisor-weight bound:** for any finite set `J` of positive integers
and complex weights `a`,
$\int \|\sum_{n \in J} a_n f(n)\|^4 \, d\mu \le \bigl(\sum_{n \in J} d(n) \|a_n\|^2\bigr)^2$. -/
theorem IsSteinhausRandomMult.integral_norm_sum_mul_pow_four_le (hf : IsSteinhausRandomMult μ f)
    (J : Finset ℕ) (hJ : ∀ n ∈ J, 1 ≤ n) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ) ≤
      (∑ n ∈ J, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) ^ 2 := by
  classical
  let M : ℕ := J.sup id
  let K : Finset ℕ := Finset.Icc 1 (M * M)
  let c : ℕ → ℕ → ℂ := fun m d ↦ if d ∈ J ∧ m / d ∈ J then a d * a (m / d) else 0
  let b : ℕ → ℂ := fun m ↦ ∑ d ∈ m.divisors, c m d
  have hsq_eq : ∀ ω : Ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 = ‖∑ m ∈ K, b m * f m ω‖ ^ 2 := by
    intro ω
    have h1 : (∑ n ∈ J, a n * f n ω) ^ 2 = ∑ m ∈ K, b m * f m ω := by
      rw [sq, Finset.sum_mul_sum]
      have hpair : ∑ r ∈ J, ∑ s ∈ J, (a r * f r ω) * (a s * f s ω) =
          ∑ r ∈ J, ∑ s ∈ J, ∑ m ∈ K, if r * s = m then (a r * a s) * f m ω else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
        have hr1 := hJ r hr; have hs1 := hJ s hs
        have hrs_mem : r * s ∈ K := Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hr1 hs1, Nat.mul_le_mul (Finset.le_sup (f := id) hr)
            (Finset.le_sup (f := id) hs)⟩
        rw [Finset.sum_ite_eq K (r * s) (fun m ↦ (a r * a s) * f m ω),
          ite_eq_left_iff.mpr fun h ↦ absurd hrs_mem h, hf.map_mul r s ω]
        ring
      have hswap_m : ∑ r ∈ J, ∑ s ∈ J, ∑ m ∈ K, (if r * s = m then (a r * a s) * f m ω else 0) =
          ∑ m ∈ K, ∑ r ∈ J, ∑ s ∈ J, if r * s = m then (a r * a s) * f m ω else 0 := by
        simp_rw [Finset.sum_comm (s := J) (t := K)]
      rw [hpair, hswap_m]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Finset.sum_mul]
      have hinner : ∀ r ∈ J,
          (∑ s ∈ J, if r * s = m then a r * a s * f m ω else 0) =
            if r ∣ m then c m r * f m ω else 0 := by
        intro r hr
        have hr1 : 1 ≤ r := hJ r hr
        by_cases hdvd : r ∣ m
        · have huniq : ∀ s : ℕ, r * s = m ↔ s = m / r := fun s ↦
            ⟨fun h ↦ by rw [← h, Nat.mul_div_cancel_left s hr1],
             fun h ↦ by rw [h, Nat.mul_div_cancel' hdvd]⟩
          simp_rw [huniq]
          rw [Finset.sum_ite_eq' J (m / r) (fun x ↦ a r * a x * f m ω)]
          dsimp [c]
          by_cases hmd : m / r ∈ J
          · rw [ite_eq_left_iff.mpr (fun h : ¬ (m / r ∈ J) ↦ absurd hmd h),
              ite_eq_left_iff.mpr (fun h : ¬ (r ∈ J ∧ m / r ∈ J) ↦ absurd ⟨hr, hmd⟩ h),
              ite_eq_left_iff.mpr (fun h : ¬ (r ∣ m) ↦ absurd hdvd h)]
          · rw [ite_eq_right_iff.mpr (fun h : m / r ∈ J ↦ absurd h hmd),
              ite_eq_right_iff.mpr (fun h : r ∈ J ∧ m / r ∈ J ↦ absurd h.2 hmd), zero_mul,
              ite_eq_left_iff.mpr (fun h : ¬ (r ∣ m) ↦ absurd hdvd h)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
          exact Finset.sum_eq_zero fun s _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨s, h.symm⟩ hdvd
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      have hflt : J.filter (· ∣ m) = m.divisors.filter (· ∈ J) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨hdJ, hdm⟩ ↦ ⟨⟨hdm, by omega⟩, hdJ⟩, fun ⟨⟨hdm, _⟩, hdJ⟩ ↦ ⟨hdJ, hdm⟩⟩
      rw [hflt]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ by
        have hdJ : d ∉ J := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
        dsimp [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hdJ, zero_mul]
    calc ‖∑ n ∈ J, a n * f n ω‖ ^ 4
        = (‖∑ n ∈ J, a n * f n ω‖ ^ 2) ^ 2 := by ring
      _ = ‖(∑ n ∈ J, a n * f n ω) ^ 2‖ ^ 2 := by rw [norm_pow]
      _ = ‖∑ m ∈ K, b m * f m ω‖ ^ 2 := by rw [h1]
  simp_rw [hsq_eq]
  rw [hf.integral_norm_sum_mul_sq K b]
  have hflt_K : K.filter (· ≠ 0) = K :=
    Finset.filter_true_of_mem fun m hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega
  rw [hflt_K]
  have hb_sq : ∀ m ∈ K, ‖b m‖ ^ 2 ≤ (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, ‖c m d‖ ^ 2 := by
    intro m _
    have hnorm : ‖b m‖ ≤ ∑ d ∈ m.divisors, 1 * ‖c m d‖ := by
      simpa only [one_mul] using norm_sum_le m.divisors (c m)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq m.divisors (fun _ ↦ (1 : ℝ)) (fun d ↦ ‖c m d‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
  have hsum_K : ∑ m ∈ K, (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, ‖c m d‖ ^ 2 =
      ∑ r ∈ J, ∑ s ∈ J, ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 := by
    have hstep1 : ∀ m ∈ K,
        (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, ‖c m d‖ ^ 2 =
          ∑ r ∈ J, ∑ s ∈ J, if r * s = m then
            ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Finset.mul_sum]
      have hsub_eq : ∑ d ∈ m.divisors, (m.divisors.card : ℝ) * ‖c m d‖ ^ 2 =
          ∑ d ∈ m.divisors.filter (fun d ↦ d ∈ J ∧ m / d ∈ J),
            (m.divisors.card : ℝ) * ‖c m d‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
        have hnc : ¬ (d ∈ J ∧ m / d ∈ J) := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hd, hc⟩)
        dsimp [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc, norm_zero, zero_pow two_ne_zero, mul_zero]
      rw [hsub_eq]
      have hflt : m.divisors.filter (fun d ↦ d ∈ J ∧ m / d ∈ J) =
          J.filter (fun r ↦ r ∣ m ∧ m / r ∈ J) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨⟨hdm, _⟩, hdJ, hmd⟩ ↦ ⟨hdJ, hdm, hmd⟩,
          fun ⟨hdJ, hdm, hmd⟩ ↦ ⟨⟨hdm, by omega⟩, hdJ, hmd⟩⟩
      rw [hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr1 := hJ r hr
      by_cases hcond : r ∣ m ∧ m / r ∈ J
      · rcases hcond with ⟨hdm, hmdJ⟩
        have huniq : ∀ s : ℕ, r * s = m ↔ s = m / r := fun s ↦
          ⟨fun h ↦ by rw [← h, Nat.mul_div_cancel_left s hr1],
           fun h ↦ by rw [h, Nat.mul_div_cancel' hdm]⟩
        simp_rw [huniq]
        rw [Finset.sum_ite_eq' J (m / r)
          (fun x ↦ ((r * x).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a x‖ ^ 2)]
        dsimp [c]
        rw [ite_eq_left_iff.mpr (fun h : ¬ (m / r ∈ J) ↦ absurd hmdJ h),
          ite_eq_left_iff.mpr (fun h : ¬ (r ∣ m ∧ m / r ∈ J) ↦ absurd ⟨hdm, hmdJ⟩ h),
          ite_eq_left_iff.mpr (fun h : ¬ (r ∈ J ∧ m / r ∈ J) ↦ absurd ⟨hr, hmdJ⟩ h),
          Nat.mul_div_cancel' hdm, norm_mul, mul_pow]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        symm
        exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun (h : r * s = m) ↦
          absurd ⟨⟨s, h.symm⟩, by rwa [← h, Nat.mul_div_cancel_left s hr1]⟩ hcond
    have hswap_rs : ∑ m ∈ K, ∑ r ∈ J, ∑ s ∈ J,
          (if r * s = m then ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 else 0) =
        ∑ r ∈ J, ∑ s ∈ J, ∑ m ∈ K,
          if r * s = m then ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hstep1, hswap_rs]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs_mem : r * s ∈ K := Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (hJ r hr) (hJ s hs), Nat.mul_le_mul (Finset.le_sup (f := id) hr)
        (Finset.le_sup (f := id) hs)⟩
    rw [Finset.sum_ite_eq K (r * s) (fun _ ↦ ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2),
      ite_eq_left_iff.mpr fun h ↦ absurd hrs_mem h]
  calc ∑ m ∈ K, ‖b m‖ ^ 2
      ≤ ∑ m ∈ K, (m.divisors.card : ℝ) * ∑ d ∈ m.divisors, ‖c m d‖ ^ 2 := Finset.sum_le_sum hb_sq
    _ = ∑ r ∈ J, ∑ s ∈ J, ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 := hsum_K
    _ ≤ ∑ r ∈ J, ∑ s ∈ J,
          ((r.divisors.card : ℝ) * ‖a r‖ ^ 2) * ((s.divisors.card : ℝ) * ‖a s‖ ^ 2) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        have hsub : ((r * s).divisors.card : ℝ) ≤
            (r.divisors.card : ℝ) * (s.divisors.card : ℝ) := by
          exact_mod_cast Nat.card_divisors_mul_le r s
        have : ((r * s).divisors.card : ℝ) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 ≤
            ((r.divisors.card : ℝ) * (s.divisors.card : ℝ)) * ‖a r‖ ^ 2 * ‖a s‖ ^ 2 := by
          gcongr
        linarith
    _ = (∑ n ∈ J, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

/-- **Steinhaus short-interval fourth-moment bound:** for integers $0 \le u \le v$ with $v \ge 1$,
$\int \|M_f(v) - M_f(u)\|^4 \, d\mu \le 2^{14} v^{2/3} (v - u)^{4/3} (\log(2 v))^{14/3}$. -/
theorem IsSteinhausRandomMult.integral_norm_partialSum_sub_pow_four_le
    (hf : IsSteinhausRandomMult μ f) {u v : ℕ} (huv : u ≤ v) (hv : 1 ≤ v) :
    (∫ ω, ‖partialSum f v ω - partialSum f u ω‖ ^ 4 ∂μ) ≤
      (2 : ℝ) ^ 14 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
        (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ) := by
  have heq : ∀ ω : Ω, partialSum f v ω - partialSum f u ω =
      ∑ n ∈ Finset.Ioc u v, (1 : ℂ) * f n ω := fun ω ↦ by
    simp only [partialSum_apply, Nat.floor_natCast, one_mul]
    exact sum_Icc_sub_sum_Icc_eq_sum_Ioc (fun n ↦ f n ω) huv
  simp_rw [heq]
  have h4 := hf.integral_norm_sum_mul_pow_four_le (Finset.Ioc u v)
    (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega) (fun _ ↦ 1)
  simp only [norm_one, one_pow, mul_one] at h4
  have hholder := holder_sum_Ioc_rpow_three u v (fun n ↦ (n.divisors.card : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _)
  have hv1 : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr hv
  have hsum3 : ∑ n ∈ Finset.Ioc u v, (n.divisors.card : ℝ) ^ 3 ≤
      (3 : ℝ) ^ 7 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 7 := by
    calc ∑ n ∈ Finset.Ioc u v, (n.divisors.card : ℝ) ^ 3
        ≤ ∑ n ∈ Finset.Icc 1 v, (n.divisors.card : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
              (Finset.mem_Ioc.mp hn).2⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 v, (piltzDivisor 8 n : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by
            exact_mod_cast card_divisors_pow_three_le_piltzDivisor_eight (Finset.mem_Icc.mp hn).1
      _ ≤ (3 : ℝ) ^ 7 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 7 := by
          simpa using sum_Icc_piltzDivisor_le (k := 8) (by omega) hv1
  have hpow23 : (∑ n ∈ Finset.Ioc u v, (n.divisors.card : ℝ) ^ 3) ^ (2 / 3 : ℝ) ≤
      ((3 : ℝ) ^ 7 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 7) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum3 (by norm_num)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hlog_pos : 0 < Real.log (2 * (v : ℝ)) := Real.log_pos (by linarith)
  have hdecomp : ((3 : ℝ) ^ 7 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 7) ^ (2 / 3 : ℝ) =
      (3 : ℝ) ^ (14 / 3 : ℝ) * (v : ℝ) ^ (2 / 3 : ℝ) *
        (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hv_pos.le,
      ← Real.rpow_natCast (3 : ℝ) 7, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (Real.log (2 * (v : ℝ))) 7, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have h3_le : (3 : ℝ) ^ (14 / 3 : ℝ) ≤ (2 : ℝ) ^ 14 := by
    calc (3 : ℝ) ^ (14 / 3 : ℝ) ≤ (3 : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (243 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ 14 := by norm_num
  refine h4.trans (hholder.trans ?_)
  rw [hdecomp] at hpow23
  calc ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
        (∑ n ∈ Finset.Ioc u v, (n.divisors.card : ℝ) ^ 3) ^ (2 / 3 : ℝ)
      ≤ ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          ((3 : ℝ) ^ (14 / 3 : ℝ) * (v : ℝ) ^ (2 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow23 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          ((2 : ℝ) ^ 14 * (v : ℝ) ^ (2 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ)) := by
        gcongr
    _ = (2 : ℝ) ^ 14 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ) := by ring

private lemma integral_mul_four_eq_zero_of_not_even_factorization
    (hf : IsRademacherRandomMult μ f) {n₁ n₂ n₃ n₄ : ℕ}
    (hne : ¬ ∀ p : ℕ, Even (n₁.factorization p + n₂.factorization p +
      n₃.factorization p + n₄.factorization p)) :
    (∫ ω, f n₁ ω * f n₂ ω * f n₃ ω * f n₄ ω ∂μ) = 0 := by
  have := hf.isProbabilityMeasure
  by_cases hsq : Squarefree n₁ ∧ Squarefree n₂ ∧ Squarefree n₃ ∧ Squarefree n₄
  · rcases hsq with ⟨h1, h2, h3, h4⟩
    push Not at hne
    obtain ⟨p, hp_odd'⟩ := hne
    have hp_odd : ¬ Even (n₁.factorization p + n₂.factorization p +
        n₃.factorization p + n₄.factorization p) := Nat.not_even_iff_odd.mpr hp_odd'
    have hp : p.Prime := by
      by_contra hnp
      exact hp_odd (by simp [Nat.factorization_eq_zero_of_not_prime _ hnp])
    have hcont : Continuous (fun x : ℕ → ℂ ↦ x n₁ * x n₂ * x n₃ * x n₄) := by fun_prop
    have htrans : (∫ ω, f n₁ ω * f n₂ ω * f n₃ ω * f n₄ ω ∂μ) =
        ∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
          canonicalRademacher n₃ ε * canonicalRademacher n₄ ε ∂rademacherMeasure := by
      have hmap1 := integral_map (μ := μ) (measurable_seqMap hf.measurable).aemeasurable
        hcont.aestronglyMeasurable
      simp only [seqMap_apply] at hmap1
      calc (∫ ω, f n₁ ω * f n₂ ω * f n₃ ω * f n₄ ω ∂μ)
          = ∫ x : ℕ → ℂ, x n₁ * x n₂ * x n₃ * x n₄ ∂Measure.map (seqMap f) μ := hmap1.symm
        _ = ∫ x : ℕ → ℂ, x n₁ * x n₂ * x n₃ * x n₄
              ∂Measure.map (seqMap canonicalRademacher) rademacherMeasure := by
            rw [hf.map_seqMap_eq]
        _ = ∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
              canonicalRademacher n₃ ε * canonicalRademacher n₄ ε ∂rademacherMeasure := by
            rw [integral_map (μ := rademacherMeasure)
              (measurable_seqMap isRademacherRandomMult_canonicalRademacher.measurable).aemeasurable
              hcont.aestronglyMeasurable]
            simp only [seqMap_apply]
    rw [htrans]
    set I : ℂ := ∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
      canonicalRademacher n₃ ε * canonicalRademacher n₄ ε ∂rademacherMeasure
    let z₀ : ℕ → ℤˣ := Function.update 1 (Nat.count Nat.Prime p) (-1)
    have hz₀_meas : Measurable (z₀ * ·) := measurable_pi_iff.mpr fun k ↦
      Measurable.comp (fun s _ ↦ measurableSet_intUnits ((z₀ k * ·) ⁻¹' s))
        (measurable_pi_apply k)
    have hprod_meas : Measurable (fun ε : ℕ → ℤˣ ↦
        canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
          canonicalRademacher n₃ ε * canonicalRademacher n₄ ε) :=
      (((isRademacherRandomMult_canonicalRademacher.measurable n₁).mul
        (isRademacherRandomMult_canonicalRademacher.measurable n₂)).mul
        (isRademacherRandomMult_canonicalRademacher.measurable n₃)).mul
        (isRademacherRandomMult_canonicalRademacher.measurable n₄)
    have hshift :
        (∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ (z₀ * ε) * canonicalRademacher n₂ (z₀ * ε) *
          canonicalRademacher n₃ (z₀ * ε) * canonicalRademacher n₄ (z₀ * ε)
          ∂rademacherMeasure) = I := by
      calc (∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ (z₀ * ε) * canonicalRademacher n₂ (z₀ * ε) *
              canonicalRademacher n₃ (z₀ * ε) * canonicalRademacher n₄ (z₀ * ε)
              ∂rademacherMeasure)
          = ∫ ε : ℕ → ℤˣ, canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
              canonicalRademacher n₃ ε * canonicalRademacher n₄ ε
              ∂Measure.map (z₀ * ·) rademacherMeasure :=
            (integral_map hz₀_meas.aemeasurable hprod_meas.aestronglyMeasurable).symm
        _ = I := by rw [rademacherMeasure_map_mul_left z₀]
    have hpow_neg : (-1 : ℂ) ^ (n₁.factorization p + n₂.factorization p +
        n₃.factorization p + n₄.factorization p) = -1 := by
      rw [neg_one_pow_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hp_odd]
    simp_rw [show ∀ ε : ℕ → ℤˣ,
        canonicalRademacher n₁ (z₀ * ε) * canonicalRademacher n₂ (z₀ * ε) *
          canonicalRademacher n₃ (z₀ * ε) * canonicalRademacher n₄ (z₀ * ε) =
          -(canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
            canonicalRademacher n₃ ε * canonicalRademacher n₄ ε) from fun ε ↦ by
      rw [canonicalRademacher_mul_update_neg_one h1 hp ε,
        canonicalRademacher_mul_update_neg_one h2 hp ε,
        canonicalRademacher_mul_update_neg_one h3 hp ε,
        canonicalRademacher_mul_update_neg_one h4 hp ε]
      calc ((-1 : ℂ) ^ n₁.factorization p * canonicalRademacher n₁ ε) *
            ((-1 : ℂ) ^ n₂.factorization p * canonicalRademacher n₂ ε) *
            ((-1 : ℂ) ^ n₃.factorization p * canonicalRademacher n₃ ε) *
            ((-1 : ℂ) ^ n₄.factorization p * canonicalRademacher n₄ ε)
          = (-1 : ℂ) ^ (n₁.factorization p + n₂.factorization p +
              n₃.factorization p + n₄.factorization p) *
            (canonicalRademacher n₁ ε * canonicalRademacher n₂ ε *
              canonicalRademacher n₃ ε * canonicalRademacher n₄ ε) := by
            simp only [pow_add]; ring
        _ = _ := by rw [hpow_neg, neg_one_mul]] at hshift
    rw [integral_neg] at hshift
    exact (mul_eq_zero.mp (show (2 : ℂ) * I = 0 by linear_combination -hshift)).resolve_left
      two_ne_zero
  · have hzero : ∀ ω : Ω, f n₁ ω * f n₂ ω * f n₃ ω * f n₄ ω = 0 := fun ω ↦ by
      rcases not_and_or.mp hsq with h1 | hrest
      · simp [hf.apply_of_not_squarefree h1 ω]
      · rcases not_and_or.mp hrest with h2 | hrest2
        · simp [hf.apply_of_not_squarefree h2 ω]
        · rcases not_and_or.mp hrest2 with h3 | h4
          · simp [hf.apply_of_not_squarefree h3 ω]
          · simp [hf.apply_of_not_squarefree h4 ω]
    simp [hzero]

private lemma rademacher_quad_gcd_decomp {n₁ n₂ n₃ n₄ : ℕ}
    (h1 : Squarefree n₁) (h2 : Squarefree n₂) (h3 : Squarefree n₃) (h4 : Squarefree n₄)
    (heven : ∀ p : ℕ, Even (n₁.factorization p + n₂.factorization p +
      n₃.factorization p + n₄.factorization p)) :
    let g₀ := Nat.gcd n₁ (Nat.gcd n₂ (Nat.gcd n₃ n₄))
    let h₁₂ := g₀ * Nat.gcd (n₁ / g₀) (n₂ / g₀)
    let h₃₄ := g₀ * Nat.gcd (n₃ / g₀) (n₄ / g₀)
    let g₁₃ := Nat.gcd (n₁ / g₀) (n₃ / g₀)
    let g₁₄ := Nat.gcd (n₁ / g₀) (n₄ / g₀)
    let g₂₃ := Nat.gcd (n₂ / g₀) (n₃ / g₀)
    let g₂₄ := Nat.gcd (n₂ / g₀) (n₄ / g₀)
    n₁ = h₁₂ * g₁₃ * g₁₄ ∧ n₂ = h₁₂ * g₂₃ * g₂₄ ∧
      n₃ = h₃₄ * g₁₃ * g₂₃ ∧ n₄ = h₃₄ * g₁₄ * g₂₄ := by
  intro g₀ h₁₂ h₃₄ g₁₃ g₁₄ g₂₃ g₂₄
  have hn10 : n₁ ≠ 0 := h1.ne_zero
  have hn20 : n₂ ≠ 0 := h2.ne_zero
  have hn30 : n₃ ≠ 0 := h3.ne_zero
  have hn40 : n₄ ≠ 0 := h4.ne_zero
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn10)
  have hdvd1 : g₀ ∣ n₁ := Nat.gcd_dvd_left _ _
  have hdvd2 : g₀ ∣ n₂ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hdvd3 : g₀ ∣ n₃ := (Nat.gcd_dvd_right _ _).trans
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hdvd4 : g₀ ∣ n₄ := (Nat.gcd_dvd_right _ _).trans
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hq10 : n₁ / g₀ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn10) hdvd1) hg₀_pos).ne'
  have hq20 : n₂ / g₀ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn20) hdvd2) hg₀_pos).ne'
  have hq30 : n₃ / g₀ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn30) hdvd3) hg₀_pos).ne'
  have hsq_le : ∀ {m : ℕ}, Squarefree m → ∀ p, m.factorization p ≤ 1 := by
    intro m hm p
    by_cases hp : p.Prime
    · by_contra hgt
      have hdvd : p ^ 2 ∣ m := (hp.pow_dvd_iff_le_factorization hm.ne_zero).mpr (by omega)
      exact hp.ne_one (Nat.isUnit_iff.mp (hm p (by simpa [sq] using hdvd)))
    · simp [Nat.factorization_eq_zero_of_not_prime m hp]
  have hg34_0 : Nat.gcd n₃ n₄ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn30)).ne'
  have hg234_0 : Nat.gcd n₂ (Nat.gcd n₃ n₄) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn20)).ne'
  have hfac_g₀ : ∀ p, g₀.factorization p =
      min (n₁.factorization p) (min (n₂.factorization p)
        (min (n₃.factorization p) (n₄.factorization p))) := fun p ↦ by
    dsimp [g₀]
    rw [Nat.factorization_gcd hn10 hg234_0, Nat.factorization_gcd hn20 hg34_0,
      Nat.factorization_gcd hn30 hn40]
    rfl
  have hfac_gcd_div : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → g₀ ∣ a → g₀ ∣ b → ∀ p,
      (Nat.gcd (a / g₀) (b / g₀)).factorization p =
        min (a.factorization p - g₀.factorization p) (b.factorization p - g₀.factorization p) :=
    fun ha0 hb0 ha hb p ↦ by
      rw [Nat.factorization_gcd
        (Nat.div_ne_zero_iff.mpr ⟨hg₀_pos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha⟩)
        (Nat.div_ne_zero_iff.mpr ⟨hg₀_pos.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hb⟩),
        Nat.factorization_div ha, Nat.factorization_div hb]
      rfl
  have hgq12_0 : Nat.gcd (n₁ / g₀) (n₂ / g₀) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq10)).ne'
  have hgq34_0 : Nat.gcd (n₃ / g₀) (n₄ / g₀) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq30)).ne'
  have hh12_0 : h₁₂ ≠ 0 := mul_ne_zero hg₀_pos.ne' hgq12_0
  have hh34_0 : h₃₄ ≠ 0 := mul_ne_zero hg₀_pos.ne' hgq34_0
  have hg13_0 : g₁₃ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq10)).ne'
  have hg14_0 : g₁₄ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq10)).ne'
  have hg23_0 : g₂₃ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq20)).ne'
  have hg24_0 : g₂₄ ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq20)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Nat.factorization_inj hn10 (mul_ne_zero (mul_ne_zero hh12_0 hg13_0) hg14_0) ?_
    ext p
    rw [Nat.factorization_mul (mul_ne_zero hh12_0 hg13_0) hg14_0,
      Nat.factorization_mul hh12_0 hg13_0, Nat.factorization_mul hg₀_pos.ne' hgq12_0]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hfac_gcd_div hn10 hn20 hdvd1 hdvd2 p, hfac_gcd_div hn10 hn30 hdvd1 hdvd3 p,
      hfac_gcd_div hn10 hn40 hdvd1 hdvd4 p, hfac_g₀ p]
    have := hsq_le h1 p; have := hsq_le h2 p; have := hsq_le h3 p; have := hsq_le h4 p
    obtain ⟨k, hk⟩ := heven p; omega
  · refine Nat.factorization_inj hn20 (mul_ne_zero (mul_ne_zero hh12_0 hg23_0) hg24_0) ?_
    ext p
    rw [Nat.factorization_mul (mul_ne_zero hh12_0 hg23_0) hg24_0,
      Nat.factorization_mul hh12_0 hg23_0, Nat.factorization_mul hg₀_pos.ne' hgq12_0]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hfac_gcd_div hn10 hn20 hdvd1 hdvd2 p, hfac_gcd_div hn20 hn30 hdvd2 hdvd3 p,
      hfac_gcd_div hn20 hn40 hdvd2 hdvd4 p, hfac_g₀ p]
    have := hsq_le h1 p; have := hsq_le h2 p; have := hsq_le h3 p; have := hsq_le h4 p
    obtain ⟨k, hk⟩ := heven p; omega
  · refine Nat.factorization_inj hn30 (mul_ne_zero (mul_ne_zero hh34_0 hg13_0) hg23_0) ?_
    ext p
    rw [Nat.factorization_mul (mul_ne_zero hh34_0 hg13_0) hg23_0,
      Nat.factorization_mul hh34_0 hg13_0, Nat.factorization_mul hg₀_pos.ne' hgq34_0]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hfac_gcd_div hn30 hn40 hdvd3 hdvd4 p, hfac_gcd_div hn10 hn30 hdvd1 hdvd3 p,
      hfac_gcd_div hn20 hn30 hdvd2 hdvd3 p, hfac_g₀ p]
    have := hsq_le h1 p; have := hsq_le h2 p; have := hsq_le h3 p; have := hsq_le h4 p
    obtain ⟨k, hk⟩ := heven p; omega
  · refine Nat.factorization_inj hn40 (mul_ne_zero (mul_ne_zero hh34_0 hg14_0) hg24_0) ?_
    ext p
    rw [Nat.factorization_mul (mul_ne_zero hh34_0 hg14_0) hg24_0,
      Nat.factorization_mul hh34_0 hg14_0, Nat.factorization_mul hg₀_pos.ne' hgq34_0]
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [hfac_gcd_div hn30 hn40 hdvd3 hdvd4 p, hfac_gcd_div hn10 hn40 hdvd1 hdvd4 p,
      hfac_gcd_div hn20 hn40 hdvd2 hdvd4 p, hfac_g₀ p]
    have := hsq_le h1 p; have := hsq_le h2 p; have := hsq_le h3 p; have := hsq_le h4 p
    obtain ⟨k, hk⟩ := heven p; omega

/-- **Rademacher fourth-moment $d_3$-weight bound:** for any finite set `J` of positive integers
and complex weights `a`,
$\int \|\sum_{n \in J} a_n f(n)\|^4 \, d\mu \le
\bigl(\sum_{n \in J,\, \mathrm{Squarefree}(n)} d_3(n) \|a_n\|^2\bigr)^2$. -/
theorem IsRademacherRandomMult.integral_norm_sum_mul_pow_four_le (hf : IsRademacherRandomMult μ f)
    (J : Finset ℕ) (hJ : ∀ n ∈ J, 1 ≤ n) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ) ≤
      (∑ n ∈ J.filter Squarefree, (piltzDivisor 3 n : ℝ) * ‖a n‖ ^ 2) ^ 2 := by
  classical
  have := hf.isProbabilityMeasure
  let b : ℕ → ℝ := fun n ↦ if n ∈ J ∧ Squarefree n then ‖a n‖ else 0
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ by dsimp [b]; split_ifs <;> positivity
  let J4 := J ×ˢ (J ×ˢ (J ×ˢ J))
  let P4 : ℕ × (ℕ × (ℕ × ℕ)) → Prop := fun q ↦
    Squarefree q.1 ∧ Squarefree q.2.1 ∧ Squarefree q.2.2.1 ∧ Squarefree q.2.2.2 ∧
      ∀ p : ℕ, Even (q.1.factorization p + q.2.1.factorization p +
        q.2.2.1.factorization p + q.2.2.2.factorization p)
  let Q := J4.filter P4
  have h4_bound : (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ) ≤
      ∑ q ∈ Q, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 := by
    let c : ℕ × (ℕ × (ℕ × ℕ)) → ℂ := fun q ↦
      a q.1 * starRingEnd ℂ (a q.2.1) * a q.2.2.1 * starRingEnd ℂ (a q.2.2.2)
    have hexp : ∀ ω : Ω, ((‖∑ n ∈ J, a n * f n ω‖ ^ 4 : ℝ) : ℂ) =
        ∑ q ∈ J4, c q * (f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω) := fun ω ↦ by
      have hsq : ((‖∑ n ∈ J, a n * f n ω‖ ^ 2 : ℝ) : ℂ) =
          ∑ n₁ ∈ J, ∑ n₂ ∈ J, a n₁ * starRingEnd ℂ (a n₂) * (f n₁ ω * f n₂ ω) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, _root_.map_sum,
          Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
        rw [map_mul, hf.conj_eq_self n₂ ω]; ring
      calc ((‖∑ n ∈ J, a n * f n ω‖ ^ 4 : ℝ) : ℂ)
          = ((‖∑ n ∈ J, a n * f n ω‖ ^ 2 : ℝ) : ℂ) *
              ((‖∑ n ∈ J, a n * f n ω‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (∑ n₁ ∈ J, ∑ n₂ ∈ J, a n₁ * starRingEnd ℂ (a n₂) * (f n₁ ω * f n₂ ω)) *
              (∑ n₃ ∈ J, ∑ n₄ ∈ J, a n₃ * starRingEnd ℂ (a n₄) * (f n₃ ω * f n₄ ω)) := by
            rw [hsq]
        _ = ∑ n₁ ∈ J, ∑ n₂ ∈ J, ∑ n₃ ∈ J, ∑ n₄ ∈ J,
              c (n₁, n₂, n₃, n₄) * (f n₁ ω * f n₂ ω * f n₃ ω * f n₄ ω) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦
              Finset.sum_congr rfl fun n₃ _ ↦ Finset.sum_congr rfl fun n₄ _ ↦ ?_
            dsimp [c]; ring
        _ = ∑ q ∈ J4, c q * (f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω) := by
            simp only [J4, Finset.sum_product]
    have hint_q : ∀ q ∈ J4, Integrable
        (fun ω ↦ c q * (f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω)) μ := fun q _ ↦
      Integrable.of_bound
        (measurable_const.mul ((((hf.measurable q.1).mul (hf.measurable q.2.1)).mul
          (hf.measurable q.2.2.1)).mul (hf.measurable q.2.2.2))).aestronglyMeasurable
        ‖c q‖
        (Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [norm_mul, norm_mul, norm_mul]
          have h1 := hf.norm_le_one q.1 ω; have h2 := hf.norm_le_one q.2.1 ω
          have h3 := hf.norm_le_one q.2.2.1 ω; have h4 := hf.norm_le_one q.2.2.2 ω
          calc ‖f q.1 ω‖ * ‖f q.2.1 ω‖ * ‖f q.2.2.1 ω‖ * ‖f q.2.2.2 ω‖
              ≤ 1 * 1 * 1 * 1 := by gcongr
            _ = 1 := by ring)
    have hint_eq : ((∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ : ℝ) : ℂ) =
        ∑ q ∈ J4, c q * ∫ ω, f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω ∂μ := by
      have h_ofR : ((∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ : ℝ) : ℂ) =
          ∫ ω, ((‖∑ n ∈ J, a n * f n ω‖ ^ 4 : ℝ) : ℂ) ∂μ := (integral_ofReal).symm
      rw [h_ofR]
      simp_rw [hexp]
      rw [integral_finsetSum J4 hint_q]
      exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul (c q) _
    have hnorm_eq : (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ) =
        ‖∑ q ∈ J4, c q * ∫ ω, f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω ∂μ‖ := by
      rw [← hint_eq, Complex.norm_real, Real.norm_of_nonneg
        (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) 4)]
    rw [hnorm_eq]
    refine (norm_sum_le J4 _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not J4 P4]
    have hzero_out : ∑ q ∈ J4.filter (fun q ↦ ¬ P4 q),
        ‖c q * ∫ ω, f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω ∂μ‖ = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hnot := (Finset.mem_filter.mp hq).2
      by_cases hsq : Squarefree q.1 ∧ Squarefree q.2.1 ∧ Squarefree q.2.2.1 ∧ Squarefree q.2.2.2
      · have hne : ¬ ∀ p, Even (q.1.factorization p + q.2.1.factorization p +
            q.2.2.1.factorization p + q.2.2.2.factorization p) := fun hev ↦
          hnot ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2, hev⟩
        rw [integral_mul_four_eq_zero_of_not_even_factorization hf hne, mul_zero, norm_zero]
      · have hzero : ∀ ω, f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω = 0 := fun ω ↦ by
          rcases not_and_or.mp hsq with h1 | hrest
          · simp [hf.apply_of_not_squarefree h1 ω]
          · rcases not_and_or.mp hrest with h2 | hrest2
            · simp [hf.apply_of_not_squarefree h2 ω]
            · rcases not_and_or.mp hrest2 with h3 | h4
              · simp [hf.apply_of_not_squarefree h3 ω]
              · simp [hf.apply_of_not_squarefree h4 ω]
        simp [hzero]
    rw [hzero_out, add_zero]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨hqJ4, hqP⟩
    rcases Finset.mem_product.mp hqJ4 with ⟨hq1, hq234⟩
    rcases Finset.mem_product.mp hq234 with ⟨hq2, hq34⟩
    rcases Finset.mem_product.mp hq34 with ⟨hq3, hq4⟩
    have hc_norm : ‖c q‖ = b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 := by
      dsimp [c, b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq1, hqP.1⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq2, hqP.2.1⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq3, hqP.2.2.1⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq4, hqP.2.2.2.1⟩ h,
        norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    rw [norm_mul, hc_norm]
    refine mul_le_of_le_one_right (by positivity) ?_
    have h1 := norm_integral_le_of_norm_le_const (C := 1)
      (f := fun ω ↦ f q.1 ω * f q.2.1 ω * f q.2.2.1 ω * f q.2.2.2 ω) (μ := μ)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_mul, norm_mul]
        have := hf.norm_le_one q.1 ω; have := hf.norm_le_one q.2.1 ω
        have := hf.norm_le_one q.2.2.1 ω; have := hf.norm_le_one q.2.2.2 ω
        calc ‖f q.1 ω‖ * ‖f q.2.1 ω‖ * ‖f q.2.2.1 ω‖ * ‖f q.2.2.2 ω‖
            ≤ 1 * 1 * 1 * 1 := by gcongr
          _ = 1 := by ring)
    simpa using h1
  let M : ℕ := J.sup id
  let I : Finset ℕ := Finset.Icc 1 M
  let φ : ℕ × (ℕ × (ℕ × ℕ)) → ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) := fun q ↦
    let g₀ := Nat.gcd q.1 (Nat.gcd q.2.1 (Nat.gcd q.2.2.1 q.2.2.2))
    (g₀ * Nat.gcd (q.1 / g₀) (q.2.1 / g₀),
      g₀ * Nat.gcd (q.2.2.1 / g₀) (q.2.2.2 / g₀),
      Nat.gcd (q.1 / g₀) (q.2.2.1 / g₀),
      Nat.gcd (q.1 / g₀) (q.2.2.2 / g₀),
      Nat.gcd (q.2.1 / g₀) (q.2.2.1 / g₀),
      Nat.gcd (q.2.1 / g₀) (q.2.2.2 / g₀))
  let I6 := I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ I))))
  have hQ_le_I6 : ∑ q ∈ Q, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 ≤
      ∑ t ∈ I6, b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
        b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2) := by
    have himg : Q.image φ ⊆ I6 := by
      refine Finset.image_subset_iff.mpr fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqJ4, hqP⟩
      rcases Finset.mem_product.mp hqJ4 with ⟨hq1, hq234⟩
      rcases Finset.mem_product.mp hq234 with ⟨hq2, hq34⟩
      rcases Finset.mem_product.mp hq34 with ⟨hq3, _⟩
      have hd := rademacher_quad_gcd_decomp hqP.1 hqP.2.1 hqP.2.2.1 hqP.2.2.2.1 hqP.2.2.2.2
      dsimp only [φ]
      set g₀ := Nat.gcd q.1 (Nat.gcd q.2.1 (Nat.gcd q.2.2.1 q.2.2.2))
      set h₁₂ := g₀ * Nat.gcd (q.1 / g₀) (q.2.1 / g₀)
      set h₃₄ := g₀ * Nat.gcd (q.2.2.1 / g₀) (q.2.2.2 / g₀)
      set g₁₃ := Nat.gcd (q.1 / g₀) (q.2.2.1 / g₀)
      set g₁₄ := Nat.gcd (q.1 / g₀) (q.2.2.2 / g₀)
      set g₂₃ := Nat.gcd (q.2.1 / g₀) (q.2.2.1 / g₀)
      set g₂₄ := Nat.gcd (q.2.1 / g₀) (q.2.2.2 / g₀)
      have hpos1 : 0 < q.1 := Nat.pos_of_ne_zero hqP.1.ne_zero
      have hpos2 : 0 < q.2.1 := Nat.pos_of_ne_zero hqP.2.1.ne_zero
      have hpos3 : 0 < q.2.2.1 := Nat.pos_of_ne_zero hqP.2.2.1.ne_zero
      have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hpos1
      have hq1_pos : 0 < q.1 / g₀ :=
        Nat.div_pos (Nat.le_of_dvd hpos1 (Nat.gcd_dvd_left _ _)) hg₀_pos
      have hq2_pos : 0 < q.2.1 / g₀ := Nat.div_pos (Nat.le_of_dvd hpos2
        ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))) hg₀_pos
      have hq3_pos : 0 < q.2.2.1 / g₀ := Nat.div_pos (Nat.le_of_dvd hpos3
        ((Nat.gcd_dvd_right _ _).trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))))
        hg₀_pos
      have hh12_pos : 0 < h₁₂ := Nat.mul_pos hg₀_pos (Nat.gcd_pos_of_pos_left _ hq1_pos)
      have hh34_pos : 0 < h₃₄ := Nat.mul_pos hg₀_pos (Nat.gcd_pos_of_pos_left _ hq3_pos)
      have hg13_pos : 0 < g₁₃ := Nat.gcd_pos_of_pos_left _ hq1_pos
      have hg14_pos : 0 < g₁₄ := Nat.gcd_pos_of_pos_left _ hq1_pos
      have hg23_pos : 0 < g₂₃ := Nat.gcd_pos_of_pos_left _ hq2_pos
      have hg24_pos : 0 < g₂₄ := Nat.gcd_pos_of_pos_left _ hq2_pos
      have hle1 : q.1 ≤ M := Finset.le_sup (f := id) hq1
      have hle2 : q.2.1 ≤ M := Finset.le_sup (f := id) hq2
      have hle3 : q.2.2.1 ≤ M := Finset.le_sup (f := id) hq3
      have hmem_I : ∀ {x y : ℕ}, 0 < x → 0 < y → x ∣ y → y ≤ M → x ∈ I := fun hx hy hxy hyM ↦
        Finset.mem_Icc.mpr ⟨hx, (Nat.le_of_dvd hy hxy).trans hyM⟩
      have hd1 : q.1 = h₁₂ * g₁₃ * g₁₄ := hd.1
      have hd2 : q.2.1 = h₁₂ * g₂₃ * g₂₄ := hd.2.1
      have hd3 : q.2.2.1 = h₃₄ * g₁₃ * g₂₃ := hd.2.2.1
      dsimp only [I6]
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Finset.mem_product, Finset.mem_product]
      exact ⟨hmem_I hh12_pos hpos1 ⟨g₁₃ * g₁₄, by rw [hd1]; ring⟩ hle1,
        hmem_I hh34_pos hpos3 ⟨g₁₃ * g₂₃, by rw [hd3]; ring⟩ hle3,
        hmem_I hg13_pos hpos1 ⟨h₁₂ * g₁₄, by rw [hd1]; ring⟩ hle1,
        hmem_I hg14_pos hpos1 ⟨h₁₂ * g₁₃, by rw [hd1]; ring⟩ hle1,
        hmem_I hg23_pos hpos2 ⟨h₁₂ * g₂₄, by rw [hd2]; ring⟩ hle2,
        hmem_I hg24_pos hpos2 ⟨h₁₂ * g₂₃, by rw [hd2]; ring⟩ hle2⟩
    have hinj : Set.InjOn φ Q := by
      intro q₁ hq₁ q₂ hq₂ hφ
      have hd₁ := rademacher_quad_gcd_decomp (Finset.mem_filter.mp hq₁).2.1
        (Finset.mem_filter.mp hq₁).2.2.1 (Finset.mem_filter.mp hq₁).2.2.2.1
        (Finset.mem_filter.mp hq₁).2.2.2.2.1 (Finset.mem_filter.mp hq₁).2.2.2.2.2
      have hd₂ := rademacher_quad_gcd_decomp (Finset.mem_filter.mp hq₂).2.1
        (Finset.mem_filter.mp hq₂).2.2.1 (Finset.mem_filter.mp hq₂).2.2.2.1
        (Finset.mem_filter.mp hq₂).2.2.2.2.1 (Finset.mem_filter.mp hq₂).2.2.2.2.2
      have h1 : (φ q₁).1 = (φ q₂).1 := congrArg Prod.fst hφ
      have h2 : (φ q₁).2.1 = (φ q₂).2.1 := congrArg (fun t ↦ t.2.1) hφ
      have h3 : (φ q₁).2.2.1 = (φ q₂).2.2.1 := congrArg (fun t ↦ t.2.2.1) hφ
      have h4 : (φ q₁).2.2.2.1 = (φ q₂).2.2.2.1 := congrArg (fun t ↦ t.2.2.2.1) hφ
      have h5 : (φ q₁).2.2.2.2.1 = (φ q₂).2.2.2.2.1 := congrArg (fun t ↦ t.2.2.2.2.1) hφ
      have h6 : (φ q₁).2.2.2.2.2 = (φ q₂).2.2.2.2.2 := congrArg (fun t ↦ t.2.2.2.2.2) hφ
      have hq1_1 : q₁.1 = (φ q₁).1 * (φ q₁).2.2.1 * (φ q₁).2.2.2.1 := hd₁.1
      have hq1_2 : q₁.2.1 = (φ q₁).1 * (φ q₁).2.2.2.2.1 * (φ q₁).2.2.2.2.2 := hd₁.2.1
      have hq1_3 : q₁.2.2.1 = (φ q₁).2.1 * (φ q₁).2.2.1 * (φ q₁).2.2.2.2.1 := hd₁.2.2.1
      have hq1_4 : q₁.2.2.2 = (φ q₁).2.1 * (φ q₁).2.2.2.1 * (φ q₁).2.2.2.2.2 := hd₁.2.2.2
      have hq2_1 : q₂.1 = (φ q₂).1 * (φ q₂).2.2.1 * (φ q₂).2.2.2.1 := hd₂.1
      have hq2_2 : q₂.2.1 = (φ q₂).1 * (φ q₂).2.2.2.2.1 * (φ q₂).2.2.2.2.2 := hd₂.2.1
      have hq2_3 : q₂.2.2.1 = (φ q₂).2.1 * (φ q₂).2.2.1 * (φ q₂).2.2.2.2.1 := hd₂.2.2.1
      have hq2_4 : q₂.2.2.2 = (φ q₂).2.1 * (φ q₂).2.2.2.1 * (φ q₂).2.2.2.2.2 := hd₂.2.2.2
      ext <;> [exact hq1_1.trans (by rw [h1, h3, h4]; exact hq2_1.symm);
        exact hq1_2.trans (by rw [h1, h5, h6]; exact hq2_2.symm);
        exact hq1_3.trans (by rw [h2, h3, h5]; exact hq2_3.symm);
        exact hq1_4.trans (by rw [h2, h4, h6]; exact hq2_4.symm)]
    let w : ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → ℝ := fun t ↦
      b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
        b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2)
    have hmatch : ∑ q ∈ Q, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 = ∑ q ∈ Q, w (φ q) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hd := rademacher_quad_gcd_decomp (Finset.mem_filter.mp hq).2.1
        (Finset.mem_filter.mp hq).2.2.1 (Finset.mem_filter.mp hq).2.2.2.1
        (Finset.mem_filter.mp hq).2.2.2.2.1 (Finset.mem_filter.mp hq).2.2.2.2.2
      dsimp only [w, φ]
      rw [← hd.1, ← hd.2.1, ← hd.2.2.1, ← hd.2.2.2]
    change ∑ q ∈ Q, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 ≤ ∑ t ∈ I6, w t
    rw [hmatch, ← Finset.sum_image (f := w) (g := φ) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (hb_nn _) (hb_nn _)) (hb_nn _)) (hb_nn _)
  let I4 := I ×ˢ (I ×ˢ (I ×ˢ I))
  let F : ℕ × (ℕ × (ℕ × ℕ)) → ℝ := fun u ↦
    ∑ h ∈ I, b (h * u.1 * u.2.1) * b (h * u.2.2.1 * u.2.2.2)
  have hcs1 : ∑ t ∈ I6, b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
        b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2) ≤
      ∑ u ∈ I4, (F u) ^ 2 := by
    have hrewrite : ∑ t ∈ I6, b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
          b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2) =
        ∑ u ∈ I4, F u * F (u.1, u.2.2.1, u.2.1, u.2.2.2) := by
      have h6_eq : ∑ t ∈ I6, b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
            b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2) =
          ∑ p ∈ I ×ˢ I, ∑ u ∈ I4,
            b (p.1 * u.1 * u.2.1) * b (p.1 * u.2.2.1 * u.2.2.2) *
              b (p.2 * u.1 * u.2.2.1) * b (p.2 * u.2.1 * u.2.2.2) := by
        dsimp only [I6, I4]
        simp only [Finset.sum_product]
      rw [h6_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [F]
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun p2 _ ↦ ?_
      ring
    rw [hrewrite]
    have hswap : ∑ u ∈ I4, (F (u.1, u.2.2.1, u.2.1, u.2.2.2)) ^ 2 = ∑ u ∈ I4, (F u) ^ 2 := by
      dsimp only [I4]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun g₁₃ _ ↦ ?_
      rw [Finset.sum_comm]
    calc ∑ u ∈ I4, F u * F (u.1, u.2.2.1, u.2.1, u.2.2.2)
        ≤ ∑ u ∈ I4, ((F u) ^ 2 + (F (u.1, u.2.2.1, u.2.1, u.2.2.2)) ^ 2) / 2 :=
          Finset.sum_le_sum fun u _ ↦ by
            nlinarith [sq_nonneg (F u - F (u.1, u.2.2.1, u.2.1, u.2.2.2))]
      _ = ((∑ u ∈ I4, (F u) ^ 2) + ∑ u ∈ I4, (F (u.1, u.2.2.1, u.2.1, u.2.2.2)) ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ u ∈ I4, (F u) ^ 2 := by rw [hswap]; ring
  let I2 := I ×ˢ I
  let G : ℕ → ℝ := fun h ↦ ∑ p ∈ I2, b (h * p.1 * p.2) ^ 2
  have hcs2 : ∑ u ∈ I4, (F u) ^ 2 ≤ (∑ h ∈ I, G h) ^ 2 := by
    have hreord : ∑ u ∈ I4, (F u) ^ 2 =
        ∑ h ∈ I, ∑ h' ∈ I, (∑ p ∈ I2, b (h * p.1 * p.2) * b (h' * p.1 * p.2)) ^ 2 := by
      have h1 : ∑ u ∈ I4, (F u) ^ 2 =
          ∑ u ∈ I4, ∑ p ∈ I ×ˢ I,
            (b (p.1 * u.1 * u.2.1) * b (p.2 * u.1 * u.2.1)) *
              (b (p.1 * u.2.2.1 * u.2.2.2) * b (p.2 * u.2.2.1 * u.2.2.2)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [F]
        rw [sq, Finset.sum_mul_sum]
        simp only [Finset.sum_product]
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun h' _ ↦ ?_
        ring
      have h2 : ∑ h ∈ I, ∑ h' ∈ I, (∑ p ∈ I2, b (h * p.1 * p.2) * b (h' * p.1 * p.2)) ^ 2 =
          ∑ p ∈ I ×ˢ I, ∑ u ∈ I4,
            (b (p.1 * u.1 * u.2.1) * b (p.2 * u.1 * u.2.1)) *
              (b (p.1 * u.2.2.1 * u.2.2.2) * b (p.2 * u.2.2.1 * u.2.2.2)) := by
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]
        simp only [I4, I2, Finset.sum_product]
      exact h1.trans (Finset.sum_comm.trans h2.symm)
    rw [hreord, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun h' _ ↦ ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq I2 (fun p ↦ b (h * p.1 * p.2)) (fun p ↦ b (h' * p.1 * p.2))
  have hG_sum : ∑ h ∈ I, G h = ∑ n ∈ J.filter Squarefree, (piltzDivisor 3 n : ℝ) * ‖a n‖ ^ 2 := by
    let I3 := I ×ˢ I2
    have hsplit : ∑ h ∈ I, G h =
        ∑ t ∈ I3, ∑ n ∈ J.filter Squarefree, if t.1 * t.2.1 * t.2.2 = n then ‖a n‖ ^ 2 else 0 := by
      dsimp only [I3, I2, G]
      simp only [Finset.sum_product]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [b]
      split_ifs with hmem
      · have hmem_flt : h * x * y ∈ J.filter Squarefree := Finset.mem_filter.mpr hmem
        rw [Finset.sum_ite_eq (J.filter Squarefree) (h * x * y) (fun n ↦ ‖a n‖ ^ 2)]
        split_ifs
        rfl
      · rw [zero_pow two_ne_zero]
        symm; refine Finset.sum_eq_zero fun n hn ↦ ?_
        split_ifs with heq
        · exact absurd (heq ▸ Finset.mem_filter.mp hn) hmem
        · rfl
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Finset.mem_filter.mp hn with ⟨hnJ, hn_sq⟩
    have hn1 : 1 ≤ n := hJ n hnJ
    have hnM : n ≤ M := Finset.le_sup (f := id) hnJ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    let S_n := I3.filter (fun t ↦ t.1 * t.2.1 * t.2.2 = n)
    let D_n := n.divisors.sigma (fun d ↦ d.divisors)
    have hcard_D : D_n.card = piltzDivisor 3 n := by
      rw [Finset.card_sigma, show (3 : ℕ) = 2 + 1 from rfl, piltzDivisor_succ]
      exact Finset.sum_congr rfl fun d _ ↦ (piltzDivisor_two_eq_card_divisors d).symm
    rw [← hcard_D]
    refine Finset.card_bij (fun t _ ↦ ⟨t.2.1 * t.2.2, t.2.1⟩) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI3, hmul⟩
      rcases Finset.mem_product.mp htI3 with ⟨_, htI2⟩
      rcases Finset.mem_product.mp htI2 with ⟨hxI, _⟩
      have hx1 : 1 ≤ t.2.1 := (Finset.mem_Icc.mp hxI).1
      rw [Finset.mem_sigma]
      have hprod_pos : 0 < t.2.1 * t.2.2 := Nat.mul_pos hx1
        (Finset.mem_Icc.mp (Finset.mem_product.mp htI2).2).1
      refine ⟨Nat.mem_divisors.mpr ⟨⟨t.1, by rw [← hmul]; ring⟩, by omega⟩,
        Nat.mem_divisors.mpr ⟨⟨t.2.2, rfl⟩, hprod_pos.ne'⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hmul1 : t₁.1 * t₁.2.1 * t₁.2.2 = n := (Finset.mem_filter.mp ht₁).2
      have hmul2 : t₂.1 * t₂.2.1 * t₂.2.2 = n := (Finset.mem_filter.mp ht₂).2
      have hprod_eq : t₁.2.1 * t₁.2.2 = t₂.2.1 * t₂.2.2 := congrArg Sigma.fst heq
      have hx_eq : t₁.2.1 = t₂.2.1 := by
        have := congrArg (fun s : (d : ℕ) × ℕ ↦ s.2) heq; simpa using this
      have hx_pos : 0 < t₁.2.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).2).1).1
      have hy_eq : t₁.2.2 = t₂.2.2 := Nat.eq_of_mul_eq_mul_left hx_pos (hx_eq ▸ hprod_eq)
      have hd_pos : 0 < t₁.2.1 * t₁.2.2 := Nat.mul_pos hx_pos (Finset.mem_Icc.mp
        (Finset.mem_product.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).2).2).1
      have hh_eq : t₁.1 = t₂.1 := Nat.eq_of_mul_eq_mul_right hd_pos
        (by calc t₁.1 * (t₁.2.1 * t₁.2.2) = n := by rw [← mul_assoc]; exact hmul1
          _ = t₂.1 * (t₂.2.1 * t₂.2.2) := by rw [← mul_assoc]; exact hmul2.symm
          _ = t₂.1 * (t₁.2.1 * t₁.2.2) := by rw [hprod_eq])
      ext <;> assumption
    · intro s hs
      rw [Finset.mem_sigma] at hs
      rcases hs with ⟨hd_div, hx_div⟩
      have hd_dvd : s.1 ∣ n := Nat.dvd_of_mem_divisors hd_div
      have hx_dvd : s.2 ∣ s.1 := Nat.dvd_of_mem_divisors hx_div
      have hd_pos : 0 < s.1 := Nat.pos_of_mem_divisors hd_div
      have hx_pos : 0 < s.2 := Nat.pos_of_mem_divisors hx_div
      let h := n / s.1
      let y := s.1 / s.2
      have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd_pos
      have hy_pos : 0 < y := Nat.div_pos (Nat.le_of_dvd hd_pos hx_dvd) hx_pos
      have hmul : h * s.2 * y = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hx_dvd, Nat.div_mul_cancel hd_dvd]
      refine ⟨(h, s.2, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩, hmul⟩, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨hh_pos, (Nat.div_le_self n s.1).trans hnM⟩
      · exact Finset.mem_Icc.mpr ⟨hx_pos,
          ((Nat.le_of_dvd hd_pos hx_dvd).trans (Nat.le_of_dvd hn1 hd_dvd)).trans hnM⟩
      · exact Finset.mem_Icc.mpr ⟨hy_pos,
          ((Nat.div_le_self s.1 s.2).trans (Nat.le_of_dvd hn1 hd_dvd)).trans hnM⟩
      · ext
        · exact Nat.mul_div_cancel' hx_dvd
        · simp
  calc (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 4 ∂μ)
      ≤ ∑ q ∈ Q, b q.1 * b q.2.1 * b q.2.2.1 * b q.2.2.2 := h4_bound
    _ ≤ ∑ t ∈ I6, b (t.1 * t.2.2.1 * t.2.2.2.1) * b (t.1 * t.2.2.2.2.1 * t.2.2.2.2.2) *
          b (t.2.1 * t.2.2.1 * t.2.2.2.2.1) * b (t.2.1 * t.2.2.2.1 * t.2.2.2.2.2) := hQ_le_I6
    _ ≤ ∑ u ∈ I4, (F u) ^ 2 := hcs1
    _ ≤ (∑ h ∈ I, G h) ^ 2 := hcs2
    _ = (∑ n ∈ J.filter Squarefree, (piltzDivisor 3 n : ℝ) * ‖a n‖ ^ 2) ^ 2 := by rw [hG_sum]

/-- **Rademacher short-interval fourth-moment bound:** for integers $0 \le u \le v$ with $v \ge 1$,
$\int \|M_f(v) - M_f(u)\|^4 \, d\mu \le 2^{52} v^{2/3} (v - u)^{4/3} (\log(2 v))^{52/3}$. -/
theorem IsRademacherRandomMult.integral_norm_partialSum_sub_pow_four_le
    (hf : IsRademacherRandomMult μ f) {u v : ℕ} (huv : u ≤ v) (hv : 1 ≤ v) :
    (∫ ω, ‖partialSum f v ω - partialSum f u ω‖ ^ 4 ∂μ) ≤
      (2 : ℝ) ^ 52 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
        (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by
  classical
  have heq : ∀ ω : Ω, partialSum f v ω - partialSum f u ω =
      ∑ n ∈ Finset.Ioc u v, (1 : ℂ) * f n ω := fun ω ↦ by
    simp only [partialSum_apply, Nat.floor_natCast, one_mul]
    exact sum_Icc_sub_sum_Icc_eq_sum_Ioc (fun n ↦ f n ω) huv
  simp_rw [heq]
  have h4 := hf.integral_norm_sum_mul_pow_four_le (Finset.Ioc u v)
    (fun n hn ↦ by have := (Finset.mem_Ioc.mp hn).1; omega) (fun _ ↦ 1)
  simp only [norm_one, one_pow, mul_one] at h4
  let g : ℕ → ℝ := fun n ↦ if Squarefree n then (piltzDivisor 3 n : ℝ) else 0
  have hsum_eq : ∑ n ∈ (Finset.Ioc u v).filter Squarefree, (piltzDivisor 3 n : ℝ) =
      ∑ n ∈ Finset.Ioc u v, g n := by
    rw [Finset.sum_filter]
  rw [hsum_eq] at h4
  have hholder := holder_sum_Ioc_rpow_three u v g
    (fun n _ ↦ by dsimp [g]; split_ifs <;> positivity)
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
  have hsum3 : ∑ n ∈ Finset.Ioc u v, (g n) ^ 3 ≤
      (3 : ℝ) ^ 26 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 26 := by
    calc ∑ n ∈ Finset.Ioc u v, (g n) ^ 3
        ≤ ∑ n ∈ Finset.Icc 1 v, (g n) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
              (Finset.mem_Ioc.mp hn).2⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 v, (piltzDivisor 27 n : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by
            dsimp [g]; split_ifs with hsq
            · exact_mod_cast piltzDivisor_three_pow_three_le_of_squarefree hsq
            · rw [zero_pow three_ne_zero]; exact Nat.cast_nonneg (piltzDivisor 27 n)
      _ ≤ (3 : ℝ) ^ 26 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 26 := by
          simpa using sum_Icc_piltzDivisor_le (k := 27) (by omega) hv1
  have hpow23 : (∑ n ∈ Finset.Ioc u v, (g n) ^ 3) ^ (2 / 3 : ℝ) ≤
      ((3 : ℝ) ^ 26 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 26) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum3 (by norm_num)
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hlog_pos : 0 < Real.log (2 * (v : ℝ)) := Real.log_pos (by linarith)
  have hdecomp : ((3 : ℝ) ^ 26 * (v : ℝ) * (Real.log (2 * (v : ℝ))) ^ 26) ^ (2 / 3 : ℝ) =
      (3 : ℝ) ^ (52 / 3 : ℝ) * (v : ℝ) ^ (2 / 3 : ℝ) *
        (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hv_pos.le,
      ← Real.rpow_natCast (3 : ℝ) 26, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (Real.log (2 * (v : ℝ))) 26, ← Real.rpow_mul hlog_pos.le]
    norm_num
  have h3_le : (3 : ℝ) ^ (52 / 3 : ℝ) ≤ (2 : ℝ) ^ 52 := by
    calc (3 : ℝ) ^ (52 / 3 : ℝ) ≤ (3 : ℝ) ^ (18 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (4 : ℝ) ^ (18 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (18 : ℝ) := by norm_num
      _ = (2 : ℝ) ^ 36 := by rw [← Real.rpow_mul zero_le_two]; norm_num
      _ ≤ (2 : ℝ) ^ 52 := by norm_num
  refine h4.trans (hholder.trans ?_)
  rw [hdecomp] at hpow23
  calc ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (∑ n ∈ Finset.Ioc u v, (g n) ^ 3) ^ (2 / 3 : ℝ)
      ≤ ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          ((3 : ℝ) ^ (52 / 3 : ℝ) * (v : ℝ) ^ (2 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow23 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          ((2 : ℝ) ^ 52 * (v : ℝ) ^ (2 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ)) := by
        gcongr
    _ = (2 : ℝ) ^ 52 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by ring

/-- **Unified short-interval fourth-moment bound:** in either random multiplicative model, for all
integers $0 \le u \le v$ with $v \ge 1$,
$\int \|M_f(v) - M_f(u)\|^4 \, d\mu \le 2^{70} v^{2/3} (v - u)^{4/3} (\log(2 v))^{52/3}$. -/
theorem IsRandomMultiplicative.integral_norm_partialSum_sub_pow_four_le
    (hf : IsRandomMultiplicative μ f) {u v : ℕ} (huv : u ≤ v) (hv : 1 ≤ v) :
    (∫ ω, ‖partialSum f v ω - partialSum f u ω‖ ^ 4 ∂μ) ≤
      (2 : ℝ) ^ 70 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
        (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have h2le : (2 : ℝ) ≤ 2 * (v : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (2 * (v : ℝ)) := Real.log_pos (by linarith)
  have htail_nn : 0 ≤ (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
      (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by positivity
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · refine (hS.integral_norm_partialSum_sub_pow_four_le huv hv).trans ?_
    have hlog2 : (1 : ℝ) ≤ 2 * Real.log (2 * (v : ℝ)) := by
      have h4 : Real.exp 1 < 4 := (Real.exp_one_lt_d9).trans (by norm_num)
      have hlog4 : 1 < Real.log 4 := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h4
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at hlog4
      linarith [Real.log_le_log zero_lt_two h2le]
    have hlog_pow : (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ) ≤
        (2 : ℝ) ^ (18 : ℝ) * (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by
      calc (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ)
          ≤ (2 * Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ) :=
            Real.rpow_le_rpow hlog_pos.le (by linarith) (by norm_num)
        _ ≤ (2 * Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog2 (by norm_num)
        _ = (2 : ℝ) ^ (52 / 3 : ℝ) * (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) :=
            Real.mul_rpow zero_le_two hlog_pos.le
        _ ≤ (2 : ℝ) ^ (18 : ℝ) * (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
              (Real.rpow_nonneg hlog_pos.le _)
    have h2_eq : (2 : ℝ) ^ 14 * (2 : ℝ) ^ (18 : ℝ) = (2 : ℝ) ^ 32 := by
      rw [← Real.rpow_natCast (2 : ℝ) 14, ← Real.rpow_add two_pos]; norm_num
    have h2_le : (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 70 := by norm_num
    calc (2 : ℝ) ^ 14 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (v : ℝ))) ^ (14 / 3 : ℝ)
        ≤ (2 : ℝ) ^ 14 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
            ((2 : ℝ) ^ (18 : ℝ) * (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = ((2 : ℝ) ^ 14 * (2 : ℝ) ^ (18 : ℝ)) * (v : ℝ) ^ (2 / 3 : ℝ) *
            ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by ring
      _ = (2 : ℝ) ^ 32 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by rw [h2_eq]
      _ ≤ (2 : ℝ) ^ 70 * (v : ℝ) ^ (2 / 3 : ℝ) * ((v - u : ℕ) : ℝ) ^ (4 / 3 : ℝ) *
            (Real.log (2 * (v : ℝ))) ^ (52 / 3 : ℝ) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2_le htail_nn
  · refine (hR.integral_norm_partialSum_sub_pow_four_le huv hv).trans ?_
    have h2_le : (2 : ℝ) ^ 52 ≤ (2 : ℝ) ^ 70 := by norm_num
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2_le htail_nn

end RandomMultiplicative

end

end
