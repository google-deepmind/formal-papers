module

public import PaperLib.NumberTheory.Pretentious.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
import PaperLib.NumberTheory.Pretentious.ZetaBound
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Two-Sided Euler-Product Bridges for Completely Multiplicative Functions

Unconditional two-sided Euler-product, convolution, and Mertens bridges for `1`-bounded completely
multiplicative functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$:

1. **Euler-product logarithm identity**:
   `Pretentious.LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative` proves
   $\exp(\sum_p -\log(1 - f(p) p^{-s})) = L(f, s)$ for $\mathrm{Re}(s) > 1$.
2. **Two-sided $L$-series bridge**:
   `Pretentious.exists_abs_sum_primes_re_sub_log_norm_LSeries_le` and
   `Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative` establish
   $c \exp(\sum_{p \le x} \mathrm{Re}(f(p) p^{-it})/p) \le \|L(f, 1 + 1/\log x + it)\| \le
   C \exp(\sum_{p \le x} \mathrm{Re}(f(p) p^{-it})/p)$ for $x \ge 3$ and $t \in \mathbb{R}$.
3. **Dirichlet convolution with $\zeta$, pole lower bound, and vertical shift stability**:
   `Pretentious.LSeries_zeta_mul_eq_riemannZeta_mul` proves $L(\zeta * f, s) = \zeta(s) L(f, s)$,
   `Pretentious.one_le_sub_one_mul_norm_riemannZeta` proves $1 \le (\sigma - 1)\|\zeta(\sigma)\|$
   for $\sigma > 1$, and `Pretentious.exists_norm_LSeries_zeta_mul_shift_bounds` proves
   $\|L(\zeta * f, 1 + 1/\log x + it)\| \asymp \|L(\zeta * f, 1 + 1/\log x + i\xi)\|$ for
   $\|t - \xi\| \le 1/\log x$.
4. **Two-sided Mertens--distance bridge**:
   `Pretentious.exists_log_mul_exp_neg_distanceSq_bounds` proves
   $c \exp(\sum_{p \le x} \mathrm{Re}(f(p))/p) \le (\log x) \exp(-\mathbb{D}^2(f, 1; x)) \le
   C \exp(\sum_{p \le x} \mathrm{Re}(f(p))/p)$ uniformly for $x \ge 2$.

## Main declarations

* `Pretentious.LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative`
* `Pretentious.exists_abs_sum_primes_re_sub_log_norm_LSeries_le`
* `Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative`
* `Pretentious.LSeries_zeta_mul_eq_riemannZeta_mul`
* `Pretentious.one_le_sub_one_mul_norm_riemannZeta`
* `Pretentious.exists_norm_LSeries_zeta_mul_shift_bounds`
* `Pretentious.exists_log_mul_exp_neg_distanceSq_bounds`

## References

* Alexander P. Mangerel, *On a conjecture of Goldmakher*, arXiv:2605.29111 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Finset MeasureTheory
open scoped Topology ComplexConjugate

namespace Pretentious

/-! ### Section 1: Euler-Product Logarithm and Two-Sided $L$-Series Bridge -/

private noncomputable def compMultSummandHom {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := f n * (n : ℂ) ^ (-s)
  map_zero' := by simp
  map_one' := by simp [hf_cm.map_one]
  map_mul' m n := by
    rw [hf_cm.map_mul, Nat.cast_mul, ← Complex.ofReal_natCast,
      Complex.ofReal_mul_cpow m.cast_nonneg _ (-s), Complex.ofReal_natCast]
    ring

private lemma summable_norm_compMultSummandHom {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖compMultSummandHom hf_cm s n‖) := by
  refine (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  change ‖f n * (n : ℂ) ^ (-s)‖ ≤ ((n : ℝ) ^ s.re)⁻¹
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith : s.re ≠ 0)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      neg_re, Real.rpow_neg hn_pos.le]
    exact mul_le_of_le_one_left (by positivity) (hf n)

private lemma summable_neg_log_one_sub_compMult {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ -Complex.log (1 - f p * (p : ℂ) ^ (-s))) := by
  have hsum : Summable (fun p : Nat.Primes ↦ f p * (p : ℂ) ^ (-s)) :=
    (summable_norm_compMultSummandHom hf_cm hf hs).of_norm.comp_injective Subtype.coe_injective
  exact hsum.clog_one_sub.neg

/-- **Euler-product logarithm identity** for a `1`-bounded completely multiplicative arithmetic
function $f$ on $\mathrm{Re}(s) > 1$:
$\exp(\sum_p -\log(1 - f(p) p^{-s})) = L(f, s)$. -/
theorem LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative
    {f : ArithmeticFunction ℂ} (hf_cm : f.IsCompletelyMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' p : Nat.Primes, -Complex.log (1 - f p * (p : ℂ) ^ (-s))) =
      LSeries (fun n ↦ f n) s := by
  let g := compMultSummandHom hf_cm s
  have hterm : ∀ n : ℕ, LSeries.term (fun n ↦ f n) s n = g n := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · simp only [g, compMultSummandHom, LSeries.term_of_ne_zero hn, Complex.cpow_neg,
        div_eq_mul_inv, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
  simpa only [LSeries, hterm, g, compMultSummandHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk] using
    EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_compMultSummandHom hf_cm hf hs)

private lemma primesInRange_zero_eq_primesLE (x : ℝ) :
    primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p; rw [mem_primesInRange, Nat.mem_primesLE]
  by_cases hx : 0 ≤ x
  · exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hpx, hp⟩,
      fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩
  · push Not at hx
    rw [Nat.floor_of_nonpos hx.le]
    exact ⟨fun ⟨hp, _, hpx⟩ ↦ absurd (Nat.cast_pos.mpr hp.pos) (by linarith),
      fun ⟨_, hp⟩ ↦ absurd hp.pos (by omega)⟩

private lemma cpow_neg_split {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (s.im : ℂ))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : -s = (-s.re : ℂ) + (-(Complex.I * (s.im : ℂ))) := by apply Complex.ext <;> simp
  rw [hre, Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast,
    Complex.ofReal_cpow hn0.le, Complex.ofReal_neg]

private lemma sum_primesLE_shell_one_div_le {x : ℝ} (hx : 3 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ Nat.primesLE ⌊x ^ (m + 1)⌋₊ \ Nat.primesLE ⌊x ^ m⌋₊, (1 / (p : ℝ)) ≤ 31 := by
  have hx1 : 1 ≤ x := by linarith
  have hxm_ge3 : 3 ≤ x ^ m :=
    hx.trans <| (pow_one x).symm.trans_le (pow_le_pow_right₀ hx1 hm)
  have hxm_ge2 : 2 ≤ x ^ m := by linarith
  have hxm1_ge : x ^ m ≤ x ^ (m + 1) := pow_le_pow_right₀ hx1 (by omega)
  have hmert := abs_le.mp (EulerProduct.abs_sum_sdiff_prime_one_div_sub_log_div_le hxm_ge2 hxm1_ge)
  rw [← Nat.primesLE_eq_filter_Icc_one, ← Nat.primesLE_eq_filter_Icc_one] at hmert
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3 : 1 < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hlogxm : 1 < Real.log (x ^ m) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) hxm_ge3)
  have h30 : 30 / Real.log (x ^ m) ≤ 30 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_diff : Real.log (Real.log (x ^ (m + 1)) / Real.log (x ^ m)) ≤ 1 := by
    rw [Real.log_pow, Real.log_pow, mul_div_mul_right _ _ hlogx.ne']
    have hratio : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]; push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
    exact (Real.log_le_log (by positivity) hratio).trans (by linarith [Real.log_two_lt_d9])
  linarith

private lemma sum_primesLE_tail_rpow_le {x : ℝ} (hx : 3 ≤ x) :
    ∀ k : ℕ,
      ∑ p ∈ Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊,
        (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
      ∑ m ∈ Ico 1 (k + 1), 31 * (Real.exp (-1)) ^ m
  | 0 => by simp
  | k + 1 => by
      have hx1 : 1 ≤ x := by linarith
      have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
      have hsub1 : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 1)⌋₊ := fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.floor_mono (by
          simpa only [pow_one] using pow_le_pow_right₀ hx1 (by omega : 1 ≤ k + 1))), hp.2⟩
      have hsub2 : Nat.primesLE ⌊x ^ (k + 1)⌋₊ ⊆ Nat.primesLE ⌊x ^ (k + 2)⌋₊ := fun p hp ↦ by
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨hp.1.trans (Nat.floor_mono (pow_le_pow_right₀ hx1 (by omega))), hp.2⟩
      have hU : Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x⌋₊ =
          (Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊) ∪
            (Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
        have := @hsub1 p; have := @hsub2 p; tauto
      have hD : Disjoint (Nat.primesLE ⌊x ^ (k + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊)
          (Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊) := by
        rw [disjoint_left]; intro p h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hIco : Ico 1 (k + 2) = insert (k + 1) (Ico 1 (k + 1)) := by
        ext m; simp only [mem_Ico, mem_insert]; omega
      rw [hU, sum_union hD, hIco, sum_insert (by simp)]
      have hih := sum_primesLE_tail_rpow_le hx k
      have hshell : ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
          (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤ 31 * (Real.exp (-1)) ^ (k + 1) := by
        have hterm : ∀ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
            (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
              (Real.exp (-1)) ^ (k + 1) * (1 / (p : ℝ)) := fun p hp ↦ by
          rcases Finset.mem_sdiff.mp hp with ⟨hp2, hnp1⟩
          have hpr : p.Prime := (Nat.mem_primesLE.mp hp2).2
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
          have hgt : x ^ (k + 1) < (p : ℝ) := by
            by_contra hle; push Not at hle
            exact hnp1 (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr hle, hpr⟩)
          have hpow_le : (p : ℝ) ^ (-(1 / Real.log x)) ≤ (Real.exp (-1)) ^ (k + 1) := by
            calc (p : ℝ) ^ (-(1 / Real.log x))
                ≤ (x ^ (k + 1)) ^ (-(1 / Real.log x)) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) hgt.le
                    (neg_nonpos.mpr (by positivity))
              _ = Real.exp (Real.log (x ^ (k + 1)) * (-(1 / Real.log x))) :=
                  Real.rpow_def_of_pos (by positivity) _
              _ = Real.exp (-((k + 1 : ℕ) : ℝ)) := by
                  rw [Real.log_pow]; congr 1; field_simp [hlogx.ne']
              _ = (Real.exp (-1)) ^ (k + 1) := by rw [← Real.exp_natCast_mul]; congr 1; ring
          calc (p : ℝ) ^ (-(1 + 1 / Real.log x))
              = (p : ℝ) ^ (-(1 / Real.log x)) * (p : ℝ) ^ (-(1 : ℝ)) := by
                rw [← Real.rpow_add hp_pos]; congr 1; ring
            _ = (p : ℝ) ^ (-(1 / Real.log x)) * (1 / (p : ℝ)) := by
                rw [Real.rpow_neg_one, ← one_div]
            _ ≤ (Real.exp (-1)) ^ (k + 1) * (1 / (p : ℝ)) := by gcongr
        calc ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊,
              (p : ℝ) ^ (-(1 + 1 / Real.log x))
            ≤ (Real.exp (-1)) ^ (k + 1) *
              ∑ p ∈ Nat.primesLE ⌊x ^ (k + 2)⌋₊ \ Nat.primesLE ⌊x ^ (k + 1)⌋₊, (1 / (p : ℝ)) := by
                rw [mul_sum]; exact sum_le_sum hterm
          _ ≤ (Real.exp (-1)) ^ (k + 1) * 31 := by
                gcongr; exact sum_primesLE_shell_one_div_le hx (by omega)
          _ = 31 * (Real.exp (-1)) ^ (k + 1) := by ring
      linarith

private lemma tsum_primes_gt_rpow_le {x : ℝ} (hx : 3 ≤ x) :
    ∑' p : Nat.Primes, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
      else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) ≤ 31 / (1 - Real.exp (-1)) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1e : 0 < 1 - Real.exp (-1) := by linarith
  refine Real.tsum_le_of_sum_le (fun p ↦ by split_ifs <;> positivity) fun s ↦ ?_
  let s' := s.filter (fun p : Nat.Primes ↦ ¬ (p : ℕ) ≤ ⌊x⌋₊)
  rw [show ∑ p ∈ s, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) =
      ∑ p ∈ s', ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x)) by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : (p : ℕ) ≤ ⌊x⌋₊ <;> simp [h]]
  let P : ℕ := s'.sup (fun p : Nat.Primes ↦ (p : ℕ))
  have himg_sub : s'.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆
      Nat.primesLE ⌊x ^ (P + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    intro n hn
    rcases mem_image.mp hn with ⟨p, hp, rfl⟩
    have hP_lt : (P : ℝ) ≤ x ^ (P + 1) := by
      have h2r : (P : ℝ) + 1 ≤ (2 : ℝ) ^ (P + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ x) (P + 1)]
    have hp_le : (p : ℕ) ≤ ⌊x ^ (P + 1)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr <|
      (Nat.cast_le.mpr (Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp)).trans hP_lt
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, p.prop⟩,
      fun h ↦ (mem_filter.mp hp).2 (Nat.mem_primesLE.mp h).1⟩
  have hinj : Set.InjOn (fun p : Nat.Primes ↦ (p : ℕ)) s' := fun _ _ _ _ h ↦ Subtype.ext h
  calc ∑ p ∈ s', ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))
      = ∑ n ∈ s'.image (fun p : Nat.Primes ↦ (p : ℕ)), (n : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        (Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 + 1 / Real.log x))) hinj).symm
    _ ≤ ∑ n ∈ Nat.primesLE ⌊x ^ (P + 1)⌋₊ \ Nat.primesLE ⌊x⌋₊,
          (n : ℝ) ^ (-(1 + 1 / Real.log x)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ m ∈ Ico 1 (P + 1), 31 * (Real.exp (-1)) ^ m := sum_primesLE_tail_rpow_le hx P
    _ ≤ 31 * ∑ m ∈ range (P + 1), (Real.exp (-1)) ^ m := by
        rw [mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ mem_range.mpr (mem_Ico.mp hm).2) (fun _ _ _ ↦ by positivity)
    _ = 31 * ((1 - (Real.exp (-1)) ^ (P + 1)) / (1 - Real.exp (-1))) := by
        rw [geom_sum_eq he1.ne]; congr 1; field_simp [h1e.ne', (sub_ne_zero.mpr he1.ne)]; ring
    _ ≤ 31 / (1 - Real.exp (-1)) := by
        rw [mul_div_assoc']; gcongr; linarith [pow_nonneg (Real.exp_pos (-1)).le (P + 1)]

private lemma exists_sum_primesLE_rpow_diff_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {x : ℝ}, 3 ≤ x →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ) ≤ C₁ := by
  obtain ⟨C_M, hC_M, hMert⟩ := exists_sum_primes_log_div_le
  refine ⟨C_M, hC_M, fun {x} hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊,
      (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ) ≤
        (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    have h1 : 1 - (p : ℝ) ^ (-(1 / Real.log x)) ≤ Real.log (p : ℝ) / Real.log x := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h2 := Real.add_one_le_exp (Real.log (p : ℝ) * (-(1 / Real.log x)))
      have h3 : Real.log (p : ℝ) * (-(1 / Real.log x)) = -(Real.log (p : ℝ) / Real.log x) := by
        ring
      linarith
    calc (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ)
        ≤ (Real.log (p : ℝ) / Real.log x) / (p : ℝ) := by gcongr
      _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log x := by ring
  have hm := hMert (by linarith : 2 ≤ x)
  rw [← Nat.primesLE_eq_filter_Icc_one] at hm
  calc ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ) ^ (-(1 / Real.log x))) / (p : ℝ)
      ≤ (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) / Real.log x := by
        rw [sum_div]; exact sum_le_sum hterm
    _ ≤ (C_M * Real.log x) / Real.log x := by gcongr
    _ = C_M := by field_simp [hlogx.ne']

private lemma exists_abs_sum_primesLE_sub_re_le :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {f : ArithmeticFunction ℂ}, (∀ n, ‖f n‖ ≤ 1) →
      ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊,
          (f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re / (p : ℝ)) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊,
          (f p * (p : ℂ) ^ (-(1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)))).re| ≤ C₁ := by
  obtain ⟨C₁, hC₁, hdiff⟩ := exists_sum_primesLE_rpow_diff_le
  refine ⟨C₁, hC₁, fun {f} hf t {x} hx ↦ ?_⟩
  set δ : ℝ := 1 / Real.log x; set s : ℂ := 1 + (δ : ℂ) + Complex.I * (t : ℂ)
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := by positivity
  have hs_re : s.re = 1 + δ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  rw [show (1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ],
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun p hp ↦ ?_).trans (hdiff hx)
  have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp1 : 1 ≤ p := hpr.one_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hre_split : (f p * (p : ℂ) ^ (-s)).re =
      (p : ℝ) ^ (-s.re) * (f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
    have hcp := cpow_neg_split hp1 s; rw [hs_im] at hcp
    rw [hcp, ← mul_assoc, mul_comm (f p), mul_assoc, Complex.re_ofReal_mul]
  have hpow_split : (p : ℝ) ^ (-s.re) = (p : ℝ) ^ (-δ) / (p : ℝ) := by
    rw [hs_re, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
  have hnn : 0 ≤ (1 - (p : ℝ) ^ (-δ)) / (p : ℝ) :=
    div_nonneg (sub_nonneg.mpr <| (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp1)
      (by linarith)).trans_eq (Real.rpow_zero _)) hp_pos.le
  have hnorm_le1 : |(f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re| ≤ 1 := by
    calc |(f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re|
        ≤ ‖f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := Complex.abs_re_le_norm _
      _ = ‖f p‖ * ‖(p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := norm_mul _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact hf p
          · rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp
      _ = 1 := mul_one 1
  rw [show (f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re / (p : ℝ) -
      (f p * (p : ℂ) ^ (-s)).re =
      (f p * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re *
        ((1 - (p : ℝ) ^ (-δ)) / (p : ℝ)) by rw [hre_split, hpow_split]; ring,
    abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn hnorm_le1

/-- **Logarithmic Euler-product prime-sum bridge** for `1`-bounded completely multiplicative
arithmetic functions: there exists an absolute constant $C_0 \ge 0$ such that for all such $f$,
$t \in \mathbb{R}$, and $x \ge 3$,
$\bigl|\sum_{p \le x} \frac{\mathrm{Re}(f(p) p^{-it})}{p} -
  \log \|L(f, 1 + 1/\log x + it)\|\bigr| \le C_0$. -/
theorem exists_abs_sum_primes_re_sub_log_norm_LSeries_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      |(∑ p ∈ primesInRange 0 x, (f p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
        Real.log ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log x + Complex.I * t)‖| ≤ C₀ := by
  let C₂ : ℝ := ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ))
  have hC₂_nn : 0 ≤ C₂ := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨C₁, hC₁, hsub_re⟩ := exists_abs_sum_primesLE_sub_re_le
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  refine ⟨C₂ + C₁ + 31 / (1 - Real.exp (-1)), by positivity,
    fun {f} hf_cm hf t {x} hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set δ : ℝ := 1 / Real.log x; set s : ℂ := 1 + (δ : ℂ) + Complex.I * (t : ℂ)
  rw [show (1 + 1 / (Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ],
    primesInRange_zero_eq_primesLE]
  have hs_re : s.re = 1 + δ := by simp [s]
  have hs1 : 1 < s.re := by linarith [show 0 < δ by positivity]
  let z : Nat.Primes → ℂ := fun p ↦ f p * (p : ℂ) ^ (-s)
  have hH := summable_neg_log_one_sub_compMult hf_cm hf hs1
  have hlog_eq : Real.log ‖LSeries (fun n ↦ f n) s‖ =
      ∑' p : Nat.Primes, (-Complex.log (1 - z p)).re := by
    rw [← LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative hf_cm hf hs1,
      Complex.norm_exp, Real.log_exp, Complex.re_tsum hH]
  have hz_norm : ∀ p : Nat.Primes, ‖z p‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := fun p ↦ by
    have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    exact mul_le_of_le_one_left (by positivity) (hf p)
  have hz_norm_inv : ∀ p : Nat.Primes, ‖z p‖ ≤ ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) := fun p ↦
    (hz_norm p).trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p.prop.one_le)
      (by linarith))
  have hz_summ : Summable (fun p : Nat.Primes ↦ (z p).re) := Summable.of_abs <|
    (Nat.Primes.summable_rpow.mpr (by linarith)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun p ↦ (Complex.abs_re_le_norm (z p)).trans (hz_norm p))
  have hH_re : Summable (fun p : Nat.Primes ↦ (-Complex.log (1 - z p)).re) :=
    (Complex.hasSum_re hH.hasSum).summable
  have hdiff1 : |(∑' p : Nat.Primes, (-Complex.log (1 - z p)).re) -
      ∑' p : Nat.Primes, (z p).re| ≤ C₂ := by
    rw [← hH_re.tsum_sub hz_summ]
    have hpt : ∀ p : Nat.Primes,
        |(-Complex.log (1 - z p)).re - (z p).re| ≤ ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun p ↦ by
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := Nat.cast_le.mpr p.prop.two_le
      have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
      have hz_half : ‖z p‖ ≤ 1 / 2 :=
        (hz_norm_inv p).trans (by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos hp2)
      calc |(-Complex.log (1 - z p)).re - (z p).re|
          = |(-Complex.log (1 - z p) - z p).re| := by simp
        _ ≤ ‖-Complex.log (1 - z p) - z p‖ := Complex.abs_re_le_norm _
        _ ≤ ‖z p‖ ^ 2 := Complex.norm_neg_log_one_sub_sub_le hz_half
        _ ≤ (((p : ℕ) : ℝ) ^ (-(1 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hz_norm_inv p) 2
        _ = ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
    calc |∑' p : Nat.Primes, ((-Complex.log (1 - z p)).re - (z p).re)|
        ≤ ∑' p : Nat.Primes, |(-Complex.log (1 - z p)).re - (z p).re| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hH_re.sub hz_summ).norm
      _ ≤ ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          (hH_re.sub hz_summ).abs.tsum_le_tsum hpt (Nat.Primes.summable_rpow.mpr (by norm_num))
  let S_le : Finset Nat.Primes := (Nat.primesLE ⌊x⌋₊).attach.map
    (⟨fun q ↦ ⟨q.val, (Nat.mem_primesLE.mp q.property).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩ :
      {q // q ∈ Nat.primesLE ⌊x⌋₊} ↪ Nat.Primes)
  have hmem_S_le : ∀ p : Nat.Primes, p ∈ S_le ↔ (p : ℕ) ≤ ⌊x⌋₊ := fun p ↦
    ⟨fun hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨q, _, hq⟩
      exact (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hq) ▸ (Nat.mem_primesLE.mp q.property).1,
      fun hle ↦ Finset.mem_map.mpr ⟨⟨p.val, Nat.mem_primesLE.mpr ⟨hle, p.prop⟩⟩, mem_attach _ _,
          rfl⟩⟩
  let f₁ : Nat.Primes → ℝ := fun p ↦ if p ∈ S_le then (z p).re else 0
  let f₂ : Nat.Primes → ℝ := fun p ↦ if p ∈ S_le then 0 else (z p).re
  have hf₁_summ : Summable f₁ :=
    summable_of_ne_finset_zero (s := S_le) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp
  have hf₂_summ : Summable f₂ := by
    rw [show f₂ = fun p ↦ (z p).re - f₁ p by ext p; dsimp only [f₁, f₂]; split_ifs <;> ring]
    exact hz_summ.sub hf₁_summ
  have htsum_split : (∑' p : Nat.Primes, (z p).re) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p * (p : ℂ) ^ (-s)).re) + ∑' p : Nat.Primes, f₂ p := by
    have hadd : (fun p : Nat.Primes ↦ (z p).re) = fun p ↦ f₁ p + f₂ p := by
      ext p; dsimp only [f₁, f₂]; split_ifs <;> ring
    have hf₁_eq : ∑' p : Nat.Primes, f₁ p = ∑ p ∈ S_le, (z p).re := by
      rw [tsum_eq_sum (s := S_le) (fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
      exact sum_congr rfl fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp h
    have hS_eq : ∑ p ∈ S_le, (z p).re =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (f p * (p : ℂ) ^ (-s)).re := by
      rw [Finset.sum_map]
      exact Finset.sum_attach (Nat.primesLE ⌊x⌋₊) fun n ↦ (f n * (n : ℂ) ^ (-s)).re
    rw [hadd, hf₁_summ.tsum_add hf₂_summ, hf₁_eq, hS_eq]
  have hsmall := hsub_re hf t hx
  rw [show (1 + (1 / Real.log x : ℂ) + Complex.I * (t : ℂ)) = s by simp [s, δ]] at hsmall
  have htail : |∑' p : Nat.Primes, f₂ p| ≤ 31 / (1 - Real.exp (-1)) := by
    have hdom : Summable (fun p : Nat.Primes ↦ if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
        else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) := by
      have h0 : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) :=
        Nat.Primes.summable_rpow.mpr (by linarith [show 0 < 1 / Real.log x by positivity])
      exact h0.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity)
        (fun p ↦ by split_ifs <;> [positivity; exact le_rfl])
    have hpt : ∀ p : Nat.Primes, |f₂ p| ≤ if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
        else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x)) := fun p ↦ by
      dsimp only [f₂]
      by_cases h : (p : ℕ) ≤ ⌊x⌋₊
      · simp [h, (hmem_S_le p).mpr h]
      · simp only [h, ↓reduceIte, (hmem_S_le p).not.mpr h]
        exact (Complex.abs_re_le_norm (z p)).trans <| by simpa only [hs_re, δ] using hz_norm p
    calc |∑' p : Nat.Primes, f₂ p|
        ≤ ∑' p : Nat.Primes, |f₂ p| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf₂_summ.norm
      _ ≤ ∑' p : Nat.Primes, (if (p : ℕ) ≤ ⌊x⌋₊ then (0 : ℝ)
            else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log x))) :=
          hf₂_summ.abs.tsum_le_tsum hpt hdom
      _ ≤ 31 / (1 - Real.exp (-1)) := tsum_primes_gt_rpow_le hx
  have h1 := abs_le.mp hdiff1; have h2 := abs_le.mp hsmall; have h3 := abs_le.mp htail
  rw [hlog_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Two-sided Euler-product bridge** for `1`-bounded completely multiplicative functions:
there exist absolute constants $c, C > 0$ such that for all such $f$, $t \in \mathbb{R}$, and
$x \ge 3$,
$c \exp(\sum_{p \le x} \mathrm{Re}(f(p) p^{-it})/p) \le \|L(f, 1 + 1/\log x + it)\| \le
  C \exp(\sum_{p \le x} \mathrm{Re}(f(p) p^{-it})/p)$. -/
theorem exists_norm_LSeries_bounds_of_isCompletelyMultiplicative :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ (t : ℝ) {x : ℝ}, 3 ≤ x →
      c * Real.exp (∑ p ∈ primesInRange 0 x,
          (f p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) ≤
        ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log x + Complex.I * t)‖ ∧
      ‖LSeries (fun n ↦ f n) (1 + 1 / Real.log x + Complex.I * t)‖ ≤
        C * Real.exp (∑ p ∈ primesInRange 0 x,
          (f p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) := by
  obtain ⟨C₀, _, hlog⟩ := exists_abs_sum_primes_re_sub_log_norm_LSeries_le
  refine ⟨Real.exp (-C₀), Real.exp C₀, Real.exp_pos _, Real.exp_pos _,
    fun {f} hf_cm hf t {x} hx ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set s : ℂ := 1 + 1 / Real.log x + Complex.I * t
  have hs1 : 1 < s.re := by
    have hre : s.re = 1 + 1 / Real.log x := by simp [s]
    linarith [show 0 < 1 / Real.log x by positivity]
  have hL_pos : 0 < ‖LSeries (fun n ↦ f n) s‖ := by
    rw [← LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative hf_cm hf hs1, Complex.norm_exp]
    exact Real.exp_pos _
  have habs := abs_le.mp (hlog hf_cm hf t hx)
  set S : ℝ := ∑ p ∈ primesInRange 0 x, (f p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)
  have hlo : S - C₀ ≤ Real.log ‖LSeries (fun n ↦ f n) s‖ := by linarith [habs.2]
  have hhi : Real.log ‖LSeries (fun n ↦ f n) s‖ ≤ S + C₀ := by linarith [habs.1]
  constructor
  · calc Real.exp (-C₀) * Real.exp S = Real.exp (S - C₀) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log ‖LSeries (fun n ↦ f n) s‖) := Real.exp_le_exp.mpr hlo
      _ = ‖LSeries (fun n ↦ f n) s‖ := Real.exp_log hL_pos
  · calc ‖LSeries (fun n ↦ f n) s‖
        = Real.exp (Real.log ‖LSeries (fun n ↦ f n) s‖) := (Real.exp_log hL_pos).symm
      _ ≤ Real.exp (S + C₀) := Real.exp_le_exp.mpr hhi
      _ = Real.exp C₀ * Real.exp S := by rw [← Real.exp_add]; congr 1; ring

/-! ### Section 2: Convolution with $\zeta$, Pole Bound, Shift Stability, and Distance Bridge -/

/-- For a `1`-bounded arithmetic function $f$ and $\mathrm{Re}(s) > 1$,
$L(\zeta * f, s) = \zeta(s) L(f, s)$. -/
theorem LSeries_zeta_mul_eq_riemannZeta_mul
    {f : ArithmeticFunction ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) s =
      riemannZeta s * LSeries (fun n ↦ f n) s := by
  have hzeta : LSeriesSummable (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  have hf_sum : LSeriesSummable (fun n ↦ f n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) hs
  have hzeta_eq : LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s =
      riemannZeta s := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  rw [ArithmeticFunction.LSeries_mul' hzeta hf_sum, hzeta_eq]

/-- Pole lower bound for $\zeta(\sigma)$ on $\sigma > 1$: $1 \le (\sigma - 1)\|\zeta(\sigma)\|$. -/
theorem one_le_sub_one_mul_norm_riemannZeta {σ : ℝ} (hσ : 1 < σ) :
    1 ≤ (σ - 1) * ‖riemannZeta (σ : ℂ)‖ := by
  have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    have h1 := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (Nat.cast_nonneg (n + 1))]
  have hzeta_eq : ‖riemannZeta (σ : ℂ)‖ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ_re]
    have hterm : (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (σ : ℂ)) =
        fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, ← Complex.ofReal_cpow hn_pos.le, one_div, ← Complex.ofReal_inv,
        Real.rpow_neg hn_pos.le]
    rw [hterm, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  have hint_le : ∀ N : ℕ,
      ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-σ) ≤
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      have hint1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-σ)) volume (1 : ℝ) ((k : ℝ) + 1) :=
        ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [Set.uIcc_of_le hk1] at hu
          exact (Real.continuousAt_rpow_const u (-σ)
            (Or.inl (by linarith [hu.1]))).continuousWithinAt
      have hint2 :
          IntervalIntegrable (fun u : ℝ ↦ u ^ (-σ)) volume ((k : ℝ) + 1) ((k : ℝ) + 2) :=
        ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [Set.uIcc_of_le hk2] at hu
          exact (Real.continuousAt_rpow_const u (-σ)
            (Or.inl (by linarith [hu.1]))).continuousWithinAt
      have hstep : ∫ u in ((k : ℝ) + 1)..((k : ℝ) + 2), u ^ (-σ) ≤
          ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        calc ∫ u in ((k : ℝ) + 1)..((k : ℝ) + 2), u ^ (-σ)
            ≤ ∫ _ in ((k : ℝ) + 1)..((k : ℝ) + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
              refine intervalIntegral.integral_mono_on hk2 hint2 intervalIntegrable_const
                fun u hu ↦ ?_
              have hpos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
              have hle : ((k + 1 : ℕ) : ℝ) ≤ u := by push_cast; exact hu.1
              exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
          _ = ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      rw [Nat.cast_succ] at hstep
      exact add_le_add ih hstep
  have hint_eval : ∀ N : ℕ,
      ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-σ) =
        (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := fun N ↦ by
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((N : ℝ) + 1) :=
      Set.notMem_uIcc_of_lt (by positivity) (by positivity)
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow]
    have hne1 : 1 - σ ≠ 0 := by linarith
    have hne2 : σ - 1 ≠ 0 := by linarith
    rw [show -σ + 1 = 1 - σ by ring]
    field_simp; ring
  have htend_lhs : Tendsto (fun N : ℕ ↦ (1 - ((N : ℝ) + 1) ^ (1 - σ)) / (σ - 1))
      atTop (𝓝 (1 / (σ - 1))) := by
    have hpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (1 - σ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (-(σ - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      refine (h1.comp h2).congr fun N ↦ ?_
      simp only [Function.comp_apply, neg_sub]
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (σ - 1))
  have hdiv_le : 1 / (σ - 1) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    refine le_of_tendsto_of_tendsto htend_lhs hsum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only; rw [← hint_eval N]; exact hint_le N
  rw [hzeta_eq]
  exact (div_le_iff₀' (by linarith : 0 < σ - 1)).mp hdiv_le

private lemma norm_cpow_neg_I_mul_sub_le {p : ℕ} (hp : p.Prime) (ξ t : ℝ) :
    ‖(p : ℂ) ^ (-(Complex.I * t)) - (p : ℂ) ^ (-(Complex.I * ξ))‖ ≤
      |t - ξ| * Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hcp : ∀ u : ℝ, (p : ℂ) ^ (-(Complex.I * u)) =
      Complex.exp (Complex.I * (((-u * Real.log (p : ℝ) : ℝ) : ℂ))) := fun u ↦ by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 1; push_cast; ring
  rw [hcp t, hcp ξ]
  set θ : ℝ := (ξ - t) * Real.log (p : ℝ)
  have hfac : Complex.exp (Complex.I * (((-t * Real.log (p : ℝ) : ℝ) : ℂ))) -
      Complex.exp (Complex.I * (((-ξ * Real.log (p : ℝ) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (((-ξ * Real.log (p : ℝ) : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; simp only [θ]; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hexp_le : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
    set w : ℂ := Complex.exp (Complex.I * (θ : ℂ)) - 1
    have hw_re : w.re = Real.cos θ - 1 := by
      dsimp only [w]; rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hw_im : w.im = Real.sin θ := by
      dsimp only [w]; rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hnorm_sq : ‖w‖ ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re, hw_im]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : 2 * (θ / 2) = θ := by ring
      have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        simpa [h2] using Real.cos_two_mul' (θ / 2)
      have hcs2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (θ / 2)
      nlinarith
    have hsin_sq : 4 * (Real.sin (θ / 2)) ^ 2 ≤ |θ| ^ 2 := by
      have hsq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      have hθ : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      linarith
    nlinarith [norm_nonneg w, abs_nonneg θ]
  calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := hexp_le
    _ = |ξ - t| * |Real.log (p : ℝ)| := abs_mul _ _
    _ = |t - ξ| * Real.log (p : ℝ) := by rw [abs_sub_comm, abs_of_nonneg hlog_nn]

private lemma exists_abs_sum_primes_re_shift_sub_le :
    ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ {h : ArithmeticFunction ℂ}, (∀ n, ‖h n‖ ≤ 1) →
      ∀ {x : ℝ}, 3 ≤ x → ∀ {ξ t : ℝ}, |t - ξ| ≤ 1 / Real.log x →
      |(∑ p ∈ primesInRange 0 x, (h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
        (∑ p ∈ primesInRange 0 x, (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ))| ≤ C_s := by
  obtain ⟨C_M, hC_M, hMert⟩ := exists_sum_primes_log_div_le
  refine ⟨C_M, hC_M, fun {h} hh {x} hx {ξ t} htξ ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ primesInRange 0 x,
      |(h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) -
        (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ)| ≤
        |t - ξ| * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp ↦ by
    have hpr : p.Prime := (mem_primesInRange.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
    have hre : (h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) -
        (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ) =
        (h p * ((p : ℂ) ^ (-(Complex.I * t)) - (p : ℂ) ^ (-(Complex.I * ξ)))).re / (p : ℝ) := by
      rw [mul_sub, Complex.sub_re, sub_div]
    rw [hre, abs_div, abs_of_pos hp_pos]
    calc |(h p * ((p : ℂ) ^ (-(Complex.I * t)) - (p : ℂ) ^ (-(Complex.I * ξ)))).re| / (p : ℝ)
        ≤ ‖h p * ((p : ℂ) ^ (-(Complex.I * t)) - (p : ℂ) ^ (-(Complex.I * ξ)))‖ / (p : ℝ) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hp_pos.le
      _ = (‖h p‖ * ‖(p : ℂ) ^ (-(Complex.I * t)) - (p : ℂ) ^ (-(Complex.I * ξ))‖) / (p : ℝ) := by
          rw [norm_mul]
      _ ≤ (1 * (|t - ξ| * Real.log (p : ℝ))) / (p : ℝ) := by
          gcongr
          · exact hh p
          · exact norm_cpow_neg_I_mul_sub_le hpr ξ t
      _ = |t - ξ| * (Real.log (p : ℝ) / (p : ℝ)) := by ring
  have hm := hMert (by linarith : 2 ≤ x)
  rw [← Nat.primesLE_eq_filter_Icc_one, ← primesInRange_zero_eq_primesLE] at hm
  calc |∑ p ∈ primesInRange 0 x,
          ((h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) -
            (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ))|
      ≤ ∑ p ∈ primesInRange 0 x,
          |(h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ) -
            (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primesInRange 0 x, |t - ξ| * (Real.log (p : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = |t - ξ| * ∑ p ∈ primesInRange 0 x, Real.log (p : ℝ) / (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / Real.log x) * (C_M * Real.log x) := by gcongr
    _ = C_M := by field_simp [hlogx.ne']

private lemma exists_norm_LSeries_shift_bounds_of_isCompletelyMultiplicative :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ {h : ArithmeticFunction ℂ},
      h.IsCompletelyMultiplicative → (∀ n, ‖h n‖ ≤ 1) → ∀ {x : ℝ}, 3 ≤ x →
      ∀ {ξ t : ℝ}, |t - ξ| ≤ 1 / Real.log x →
      c₁ * ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖ ≤
        ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖ ∧
      ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖ ≤
        C₁ * ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖ := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hL⟩ := exists_norm_LSeries_bounds_of_isCompletelyMultiplicative
  obtain ⟨C_s, _, hshift⟩ := exists_abs_sum_primes_re_shift_sub_le
  refine ⟨(c₀ / C₀) * Real.exp (-C_s), (C₀ / c₀) * Real.exp C_s, by positivity, by positivity,
    fun {h} hh_cm hh {x} hx {ξ t} htξ ↦ ?_⟩
  set S_t : ℝ := ∑ p ∈ primesInRange 0 x, (h p * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)
  set S_ξ : ℝ := ∑ p ∈ primesInRange 0 x, (h p * (p : ℂ) ^ (-(Complex.I * ξ))).re / (p : ℝ)
  have hLt := hL hh_cm hh t hx
  have hLξ := hL hh_cm hh ξ hx
  change c₀ * Real.exp S_t ≤ ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖ ∧
    ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖ ≤ C₀ * Real.exp S_t at hLt
  change c₀ * Real.exp S_ξ ≤ ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖ ∧
    ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖ ≤ C₀ * Real.exp S_ξ at hLξ
  have hs := abs_le.mp (hshift hh hx htξ)
  have hs_lo : S_ξ - C_s ≤ S_t := by linarith [hs.2]
  have hs_hi : S_t ≤ S_ξ + C_s := by linarith [hs.1]
  have hexp_lo : Real.exp (-C_s) * Real.exp S_ξ ≤ Real.exp S_t := by
    calc Real.exp (-C_s) * Real.exp S_ξ = Real.exp (S_ξ - C_s) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp S_t := Real.exp_le_exp.mpr hs_lo
  have hexp_hi : Real.exp S_t ≤ Real.exp C_s * Real.exp S_ξ := by
    calc Real.exp S_t ≤ Real.exp (S_ξ + C_s) := Real.exp_le_exp.mpr hs_hi
      _ = Real.exp C_s * Real.exp S_ξ := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · calc ((c₀ / C₀) * Real.exp (-C_s)) *
          ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖
        ≤ ((c₀ / C₀) * Real.exp (-C_s)) * (C₀ * Real.exp S_ξ) :=
          mul_le_mul_of_nonneg_left hLξ.2 (by positivity)
      _ = c₀ * (Real.exp (-C_s) * Real.exp S_ξ) := by field_simp [hC₀.ne']
      _ ≤ c₀ * Real.exp S_t := mul_le_mul_of_nonneg_left hexp_lo hc₀.le
      _ ≤ ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖ := hLt.1
  · calc ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * t)‖
        ≤ C₀ * Real.exp S_t := hLt.2
      _ ≤ C₀ * (Real.exp C_s * Real.exp S_ξ) := mul_le_mul_of_nonneg_left hexp_hi hC₀.le
      _ = ((C₀ / c₀) * Real.exp C_s) * (c₀ * Real.exp S_ξ) := by
          field_simp [hc₀.ne']
      _ ≤ ((C₀ / c₀) * Real.exp C_s) *
          ‖LSeries (fun n ↦ h n) (1 + 1 / Real.log x + Complex.I * ξ)‖ :=
          mul_le_mul_of_nonneg_left hLξ.1 (by positivity)

/-- **Vertical shift stability** for $L(\zeta * f, 1 + 1/\log x + it)$ across shifts
$\|t - \xi\| \le 1/\log x$: there exist absolute constants $c, C > 0$ such that for every
`1`-bounded completely multiplicative $f$, $x \ge 3$, and $\|t - \xi\| \le 1/\log x$,
$c \|L(\zeta * f, 1 + 1/\log x + i\xi)\| \le \|L(\zeta * f, 1 + 1/\log x + it)\| \le
  C \|L(\zeta * f, 1 + 1/\log x + i\xi)\|$. -/
theorem exists_norm_LSeries_zeta_mul_shift_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ}, 3 ≤ x → ∀ {ξ t : ℝ}, |t - ξ| ≤ 1 / Real.log x →
      c * ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * ξ)‖ ≤
        ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * t)‖ ∧
      ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * t)‖ ≤
        C * ‖LSeries (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n)
          (1 + 1 / Real.log x + Complex.I * ξ)‖ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hshift⟩ :=
    exists_norm_LSeries_shift_bounds_of_isCompletelyMultiplicative
  refine ⟨c₁ * c₁, C₁ * C₁, mul_pos hc₁ hc₁, mul_pos hC₁ hC₁,
    fun {f} hf_cm hf {x} hx {ξ t} htξ ↦ ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set s_t : ℂ := 1 + 1 / Real.log x + Complex.I * t
  set s_ξ : ℂ := 1 + 1 / Real.log x + Complex.I * ξ
  have hst_re : 1 < s_t.re := by
    have hre : s_t.re = 1 + 1 / Real.log x := by simp [s_t]
    linarith [show 0 < 1 / Real.log x by positivity]
  have hsξ_re : 1 < s_ξ.re := by
    have hre : s_ξ.re = 1 + 1 / Real.log x := by simp [s_ξ]
    linarith [show 0 < 1 / Real.log x by positivity]
  have hzeta_cm : (ArithmeticFunction.zeta : ArithmeticFunction ℂ).IsCompletelyMultiplicative := by
    rw [← archTwist_zero_param]; exact isCompletelyMultiplicative_archTwist 0
  have hzeta_bd : ∀ n, ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) n‖ ≤ 1 := by
    rw [← archTwist_zero_param]; exact norm_archTwist_le_one 0
  have hLf := hshift hf_cm hf hx htξ
  have hLz := hshift hzeta_cm hzeta_bd hx htξ
  have hzeta_eq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s :=
    fun s hs ↦ ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  rw [hzeta_eq _ hst_re, hzeta_eq _ hsξ_re] at hLz
  change c₁ * ‖LSeries (fun n ↦ f n) s_ξ‖ ≤ ‖LSeries (fun n ↦ f n) s_t‖ ∧
    ‖LSeries (fun n ↦ f n) s_t‖ ≤ C₁ * ‖LSeries (fun n ↦ f n) s_ξ‖ at hLf
  change c₁ * ‖riemannZeta s_ξ‖ ≤ ‖riemannZeta s_t‖ ∧
    ‖riemannZeta s_t‖ ≤ C₁ * ‖riemannZeta s_ξ‖ at hLz
  rw [LSeries_zeta_mul_eq_riemannZeta_mul hf hst_re,
    LSeries_zeta_mul_eq_riemannZeta_mul hf hsξ_re, norm_mul, norm_mul]
  constructor
  · calc (c₁ * c₁) * (‖riemannZeta s_ξ‖ * ‖LSeries (fun n ↦ f n) s_ξ‖)
        = (c₁ * ‖riemannZeta s_ξ‖) * (c₁ * ‖LSeries (fun n ↦ f n) s_ξ‖) := by ring
      _ ≤ ‖riemannZeta s_t‖ * ‖LSeries (fun n ↦ f n) s_t‖ :=
          mul_le_mul hLz.1 hLf.1 (by positivity) (by positivity)
  · calc ‖riemannZeta s_t‖ * ‖LSeries (fun n ↦ f n) s_t‖
        ≤ (C₁ * ‖riemannZeta s_ξ‖) * (C₁ * ‖LSeries (fun n ↦ f n) s_ξ‖) :=
          mul_le_mul hLz.2 hLf.2 (norm_nonneg _) (by positivity)
      _ = (C₁ * C₁) * (‖riemannZeta s_ξ‖ * ‖LSeries (fun n ↦ f n) s_ξ‖) := by ring

/-- **Two-sided Mertens--distance bridge**: there exist absolute constants $c, C > 0$ such that
for every $f : \mathbb{N} \to \mathbb{C}$ with $\|f(p)\| \le 1$ on primes and every $x \ge 2$,
$c \exp(\sum_{p \le x} \mathrm{Re}(f(p))/p) \le (\log x) \exp(-\mathbb{D}^2(f, 1; x)) \le
  C \exp(\sum_{p \le x} \mathrm{Re}(f(p))/p)$. -/
theorem exists_log_mul_exp_neg_distanceSq_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {f : ℕ → ℂ}, (∀ p : ℕ, p.Prime → ‖f p‖ ≤ 1) →
      ∀ {x : ℝ}, 2 ≤ x →
      c * Real.exp (∑ p ∈ primesInRange 0 x, (f p).re / (p : ℝ)) ≤
        Real.log x * Real.exp (-distanceSq f (archTwist 0) x) ∧
      Real.log x * Real.exp (-distanceSq f (archTwist 0) x) ≤
        C * Real.exp (∑ p ∈ primesInRange 0 x, (f p).re / (p : ℝ)) := by
  set B : ℝ := EulerProduct.meisselMertensConstant
  refine ⟨Real.exp (-(B + 30)), Real.exp (30 - B), Real.exp_pos _, Real.exp_pos _,
    fun {f} _ {x} hx ↦ ?_⟩
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlogx_pos : 0 < Real.log x := (Real.log_pos one_lt_two).trans_le hlog2_le
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x := by linarith
  have h15 : 15 / Real.log x ≤ 30 := by
    rw [div_le_iff₀ hlogx_pos]; linarith
  have hm := abs_le.mp (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hx)
  have hfilter : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = primesInRange 0 x := by
    rw [primesInRange_zero_eq_primesLE, Nat.primesLE_eq_filter_Icc_one]
  rw [hfilter] at hm
  set M₂ : ℝ := ∑ p ∈ primesInRange 0 x, (1 : ℝ) / (p : ℝ)
  set S : ℝ := ∑ p ∈ primesInRange 0 x, (f p).re / (p : ℝ)
  have hdist : -distanceSq f (archTwist 0) x = S - M₂ := by
    rw [distanceSq_def, distanceSqOn_def]
    have hcongr : ∑ p ∈ primesInRange 0 x,
        (1 - (f p * starRingEnd ℂ (archTwist 0 p)).re) / (p : ℝ) =
        ∑ p ∈ primesInRange 0 x, ((1 : ℝ) / (p : ℝ) - (f p).re / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ 0 := (mem_primesInRange.mp hp).1.ne_zero
      rw [archTwist_apply_of_ne_zero 0 hne, Complex.ofReal_zero, mul_zero,
        Complex.cpow_zero, map_one, mul_one, sub_div]
    rw [hcongr, Finset.sum_sub_distrib]
    change -(M₂ - S) = S - M₂
    ring
  have hlo : S - Real.log (Real.log x) - (B + 30) ≤ -distanceSq f (archTwist 0) x := by
    linarith [hm.2]
  have hhi : -distanceSq f (archTwist 0) x ≤ S - Real.log (Real.log x) - (B - 30) := by
    linarith [hm.1]
  have hinv_log : (Real.log x)⁻¹ = Real.exp (-Real.log (Real.log x)) := by
    rw [Real.exp_neg, Real.exp_log hlogx_pos]
  have hexp_lo : Real.exp (-(B + 30)) * (Real.log x)⁻¹ * Real.exp S ≤
      Real.exp (-distanceSq f (archTwist 0) x) := by
    calc Real.exp (-(B + 30)) * (Real.log x)⁻¹ * Real.exp S
        = Real.exp (-(B + 30)) * Real.exp (-Real.log (Real.log x)) * Real.exp S := by
          rw [hinv_log]
      _ = Real.exp (S - Real.log (Real.log x) - (B + 30)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-distanceSq f (archTwist 0) x) := Real.exp_le_exp.mpr hlo
  have hexp_hi : Real.exp (-distanceSq f (archTwist 0) x) ≤
      Real.exp (30 - B) * (Real.log x)⁻¹ * Real.exp S := by
    calc Real.exp (-distanceSq f (archTwist 0) x)
        ≤ Real.exp (S - Real.log (Real.log x) - (B - 30)) := Real.exp_le_exp.mpr hhi
      _ = Real.exp (30 - B) * Real.exp (-Real.log (Real.log x)) * Real.exp S := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (30 - B) * (Real.log x)⁻¹ * Real.exp S := by
          rw [hinv_log]
  constructor
  · calc Real.exp (-(B + 30)) * Real.exp S
        = Real.log x * (Real.exp (-(B + 30)) * (Real.log x)⁻¹ * Real.exp S) := by
          field_simp [hlogx_pos.ne']
      _ ≤ Real.log x * Real.exp (-distanceSq f (archTwist 0) x) :=
          mul_le_mul_of_nonneg_left hexp_lo hlogx_pos.le
  · calc Real.log x * Real.exp (-distanceSq f (archTwist 0) x)
        ≤ Real.log x * (Real.exp (30 - B) * (Real.log x)⁻¹ * Real.exp S) :=
          mul_le_mul_of_nonneg_left hexp_hi hlogx_pos.le
      _ = Real.exp (30 - B) * Real.exp S := by
          field_simp [hlogx_pos.ne']

end Pretentious
