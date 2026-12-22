module

public import PaperLib.Algebra.ContinuedFractions.Luczak
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Łuczak–Huang–Wu–Xu Bounds for Bounded-Product Positive Integer Tuples

This module develops strict real-cutoff bounded-product tuple sets and weighted power-sum upper
bounds for positive integer tuples with bounded entrywise product, extending
`PaperLib.Algebra.ContinuedFractions.Luczak` following Łuczak (1997) and Huang–Wu–Xu (2020).

1. **Strict real-cutoff tuples (`Nat.strictBoundedProdTuples`)**: for $x \in \mathbb{R}$ and
   $k \in \mathbb{N}$, `strictBoundedProdTuples x k = boundedProdTuples (⌈x⌉₊ - 1) k`.
2. **One-dimensional estimates**: mean-value-theorem bound $\sum_{d=1}^{m} d^{-s} \le
   (1 - s)^{-1} m^{1 - s}$ for $0 < s < 1$, harmonic bound at $s = 1$, and $p$-series bound
   for $s > 1$.
3. **Weighted Łuczak–Huang–Wu–Xu bounds**: for $0 < s < 1$, $x \ge 1$, and $k \ge 1$,
   $$\sum_{a \in \mathrm{strictBoundedProdTuples}(x, k)} \Bigl(\prod_i a_i\Bigr)^{-s}
   \le \frac{1}{1 - s}\, x^{1 - s} (1 + \log x)^{k - 1},$$
   with non-strict, $x \ge e$, $s = 1$, and $s > 1$ variants, plus concrete/sharpness witnesses.

## Axioms

All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Strict real-cutoff bounded-product positive integer tuples -/

section StrictBoundedProdTuples

/-- Finite set of length-`k` positive tuples with real product `< x`. -/
noncomputable def strictBoundedProdTuples (x : ℝ) (k : ℕ) : Finset (Fin k → ℕ) :=
  (boundedProdTuples ⌈x⌉₊ k).filter fun a ↦ ∏ i, (a i : ℝ) < x

/-- Unfolding identity for `Nat.strictBoundedProdTuples`. -/
theorem strictBoundedProdTuples_def (x : ℝ) (k : ℕ) :
    strictBoundedProdTuples x k = (boundedProdTuples ⌈x⌉₊ k).filter fun a ↦ ∏ i, (a i : ℝ) < x :=
  by rfl

/-- Unconditional membership characterization of `Nat.strictBoundedProdTuples`. -/
@[simp, grind =]
theorem mem_strictBoundedProdTuples_iff {x : ℝ} {k : ℕ} {a : Fin k → ℕ} :
    a ∈ strictBoundedProdTuples x k ↔ (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) < x := by
  simp only [strictBoundedProdTuples, Finset.mem_filter, mem_boundedProdTuples_iff]
  refine ⟨fun ⟨⟨h1, _⟩, hlt⟩ ↦ ⟨h1, hlt⟩, fun ⟨h1, hlt⟩ ↦ ⟨⟨h1, ?_⟩, hlt⟩⟩
  rw [← Nat.cast_prod (R := ℝ), ← Nat.lt_ceil] at hlt; exact hlt.le

/-- Exact reduction of `Nat.strictBoundedProdTuples` to `Nat.boundedProdTuples` across all
real cutoffs `x : ℝ` and lengths `k : ℕ`. -/
theorem strictBoundedProdTuples_eq_boundedProdTuples (x : ℝ) (k : ℕ) :
    strictBoundedProdTuples x k = boundedProdTuples (⌈x⌉₊ - 1) k := by
  ext a; simp only [mem_strictBoundedProdTuples_iff, mem_boundedProdTuples_iff]
  refine and_congr_right fun ha ↦ ?_
  rw [← Nat.cast_prod (R := ℝ), ← Nat.lt_ceil]
  have hprod : 1 ≤ ∏ i : Fin k, a i := Finset.one_le_prod fun i _ ↦ ha i; omega

/-- For `(m : ℝ)`, `strictBoundedProdTuples (m : ℝ) k = boundedProdTuples (m - 1) k`. -/
theorem strictBoundedProdTuples_nat (m k : ℕ) :
    strictBoundedProdTuples (m : ℝ) k = boundedProdTuples (m - 1) k := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples, Nat.ceil_natCast]

/-- Whenever `x ≤ 1`, no positive tuple has product `< x` (even at `k = 0`). -/
@[simp, grind =]
theorem strictBoundedProdTuples_le_one_left {x : ℝ} (hx : x ≤ 1) (k : ℕ) :
    strictBoundedProdTuples x k = ∅ := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples]
  have hceil : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
  rw [show ⌈x⌉₊ - 1 = 0 by omega, boundedProdTuples_zero_left]

/-- When `1 < x`, `strictBoundedProdTuples x 0 = {Fin.elim0}`. -/
theorem strictBoundedProdTuples_zero_right {x : ℝ} (hx : 1 < x) :
    strictBoundedProdTuples x 0 = {Fin.elim0} := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples]
  have hceil : (1 : ℕ) < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
  exact boundedProdTuples_zero_right (by omega)

/-- `Nat.strictBoundedProdTuples` is monotone in the real cutoff `x`. -/
theorem strictBoundedProdTuples_mono_left {x y : ℝ} (h : x ≤ y) (k : ℕ) :
    strictBoundedProdTuples x k ⊆ strictBoundedProdTuples y k := fun _ ha ↦ by
  rw [mem_strictBoundedProdTuples_iff] at ha ⊢; exact ⟨ha.1, ha.2.trans_le h⟩

/-- `Nat.strictBoundedProdTuples x k` is nonempty if and only if `1 < x`. -/
theorem strictBoundedProdTuples_nonempty_iff {x : ℝ} {k : ℕ} :
    (strictBoundedProdTuples x k).Nonempty ↔ 1 < x := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples, boundedProdTuples_nonempty_iff]
  exact ⟨fun h ↦ by simpa using Nat.lt_ceil.mp (by omega : (1 : ℕ) < ⌈x⌉₊),
    fun hx ↦ by have hlt : (1 : ℕ) < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx); omega⟩

/-- Every strict-cutoff tuple belongs to `boundedProdTuples ⌊x⌋₊ k`. -/
theorem strictBoundedProdTuples_subset_boundedProdTuples (x : ℝ) (k : ℕ) :
    strictBoundedProdTuples x k ⊆ boundedProdTuples ⌊x⌋₊ k := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples]
  exact boundedProdTuples_mono_left (Nat.sub_le_iff_le_add.mpr (Nat.ceil_le_floor_add_one x)) k

/-- If `x ≤ (m : ℝ)`, `strictBoundedProdTuples x k ⊆ boundedProdTuples m k`. -/
theorem strictBoundedProdTuples_subset_boundedProdTuples_nat {x : ℝ} {m : ℕ} (hx : x ≤ (m : ℝ))
    (k : ℕ) : strictBoundedProdTuples x k ⊆ boundedProdTuples m k := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples]
  exact boundedProdTuples_mono_left ((Nat.sub_le ⌈x⌉₊ 1).trans (Nat.ceil_le.mpr hx)) k

end StrictBoundedProdTuples

/-! ### One-dimensional power and harmonic sum bounds -/

section OneDimPowerSum

/-- Mean-value-theorem upper bound for the $1$-dimensional $p$-sum ($0 < s < 1$, $m \ge 1$):
$\sum_{d=1}^{m} d^{-s} \le \frac{1}{1 - s} m^{1 - s}$. -/
theorem sum_inv_rpow_Icc_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) ≤ (1 / (1 - s)) * (m : ℝ) ^ (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  induction hm with
  | refl =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
    exact (one_le_div h1s).mpr (by linarith)
  | @step k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hk)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - s)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
      fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans_le ht.1).ne')).continuousAt
        |>.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - s)) ((1 - s) * t ^ (-s)) t := fun t ht ↦ by
      simpa [show 1 - s - 1 = -s by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl (hk_pos.trans ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - s))
      (fun t ↦ (1 - s) * t ^ (-s)) (lt_add_one (k : ℝ)) hcont hderiv
    have hc_le : ((k : ℝ) + 1) ^ (-s) ≤ c ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (neg_nonpos.mpr hs0.le)
    rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hslope
    have hstep : ((k : ℝ) + 1) ^ (-s) ≤
        (1 / (1 - s)) * (((k : ℝ) + 1) ^ (1 - s) - (k : ℝ) ^ (1 - s)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' h1s]
      exact (mul_le_mul_of_nonneg_left hc_le h1s.le).trans_eq hslope
    push_cast; linarith

/-- Real-cutoff form of `Nat.sum_inv_rpow_Icc_le` for `0 < s < 1` and `1 ≤ x`. -/
theorem sum_inv_rpow_Icc_floor_le {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) ^ (-s) ≤ (1 / (1 - s)) * x ^ (1 - s) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
  exact (sum_inv_rpow_Icc_le hs0 hs1 (Nat.floor_pos.mpr hx)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) h1s)
    (one_div_nonneg.mpr h1s))

/-- Real-cutoff harmonic bound: for `1 ≤ x`, `∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ)⁻¹ ≤ 1 + log x`. -/
theorem sum_inv_Icc_floor_le_one_add_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ)⁻¹ ≤ 1 + Real.log x := by
  have hm : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  refine (sum_inv_Icc_le_one_add_log hm).trans ?_
  linarith [Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.floor_le (by linarith))]

/-- Summability of the shifted $p$-series `∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)` for `1 < s`. -/
theorem summable_one_add_nat_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s) := by
  have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) := Real.summable_nat_rpow.mpr (by linarith)
  simpa only [Function.comp_def, Nat.cast_succ] using h0.comp_injective Nat.succ_injective

/-- Every finite partial sum of `d ^ (-s)` over `Finset.Icc 1 m` is bounded by
`∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)` when `1 < s`. -/
theorem sum_inv_rpow_Icc_le_tsum {s : ℝ} (hs : 1 < s) (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  have hsum : ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) =
      ∑ n ∈ Finset.range m, ((n : ℝ) + 1) ^ (-s) :=
    Finset.sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by rw [Finset.mem_Icc] at hd₁ hd₂; omega)
      (fun n hn ↦ by rw [Finset.mem_range] at hn; exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega,
        by omega⟩, by omega⟩)
      (fun d hd ↦ by rw [Finset.mem_Icc] at hd; rw [show ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) by
        exact_mod_cast Nat.sub_add_cancel hd.1])
  rw [hsum]
  exact (summable_one_add_nat_rpow_neg hs).sum_le_tsum (Finset.range m)
    fun _ _ ↦ Real.rpow_nonneg (by positivity) _

end OneDimPowerSum

/-! ### Weighted Łuczak–Huang–Wu–Xu bounds -/

section WeightedLuczakBounds

/-- Exact fiberwise recurrence for the weighted product sum over
`Nat.boundedProdTuples m (k + 1)`, splitting off $d = a_k \in \{1, \dots, m\}$. -/
theorem sum_inv_rpow_boundedProdTuples_succ (m k : ℕ) (s : ℝ) :
    ∑ a ∈ boundedProdTuples m (k + 1), (∏ i : Fin (k + 1), (a i : ℝ)) ^ (-s) =
      ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) *
        ∑ b ∈ boundedProdTuples (m / d) k, (∏ i : Fin k, (b i : ℝ)) ^ (-s) := by
  have hmaps : ∀ a ∈ boundedProdTuples m (k + 1), a (Fin.last k) ∈ Finset.Icc 1 m := by
    intro a ha; rw [mem_boundedProdTuples_iff] at ha
    refine Finset.mem_Icc.mpr ⟨ha.1 (Fin.last k), ?_⟩
    have hle : a (Fin.last k) ≤ ∏ i : Fin (k + 1), a i := by
      rw [Fin.prod_univ_castSucc]
      exact Nat.le_mul_of_pos_left _ (Finset.one_le_prod fun i _ ↦ ha.1 (Fin.castSucc i))
    exact hle.trans ha.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd; rw [Finset.mul_sum]
  refine Finset.sum_bij (fun a _ ↦ Fin.init a) (fun a ha ↦ ?_)
    (fun a₁ ha₁ a₂ ha₂ hinit ↦ ?_) (fun b hb ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, mem_boundedProdTuples_iff] at ha; rw [mem_boundedProdTuples_iff]
    refine ⟨fun i ↦ ha.1.1 i.castSucc, (Nat.le_div_iff_mul_le hd.1).mpr ?_⟩
    simpa [Fin.init, Fin.prod_univ_castSucc, ha.2] using ha.1.2
  · rw [Finset.mem_filter] at ha₁ ha₂; funext i
    exact Fin.lastCases (ha₁.2.trans ha₂.2.symm) (fun j ↦ congr_fun hinit j) i
  · rw [mem_boundedProdTuples_iff] at hb
    refine ⟨Fin.snoc b d, ?_, by simp⟩
    rw [Finset.mem_filter, mem_boundedProdTuples_iff]
    refine ⟨⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hd.1)
      (fun j ↦ by simpa [Fin.snoc_castSucc] using hb.1 j) i, ?_⟩, by simp⟩
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    exact (Nat.le_div_iff_mul_le hd.1).mp hb.2
  · rw [Finset.mem_filter] at ha
    rw [Fin.prod_univ_castSucc, ha.2, Real.mul_rpow
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg d), mul_comm]; rfl

/-- At `k = 1`, the weighted sum reduces to `∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s)`. -/
theorem sum_inv_rpow_boundedProdTuples_one_right (m : ℕ) (s : ℝ) :
    ∑ a ∈ boundedProdTuples m 1, (∏ i : Fin 1, (a i : ℝ)) ^ (-s) =
      ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) := by
  rw [sum_inv_rpow_boundedProdTuples_succ]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd; rw [boundedProdTuples_zero_right (Nat.div_pos hd.2 hd.1)]; simp

private lemma rpow_neg_mul_div_rpow_one_sub_le {s : ℝ} (hs1 : s < 1) {m d : ℕ} (hd1 : 1 ≤ d) :
    (d : ℝ) ^ (-s) * ((m / d : ℕ) : ℝ) ^ (1 - s) ≤ (m : ℝ) ^ (1 - s) * (d : ℝ)⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
  calc (d : ℝ) ^ (-s) * ((m / d : ℕ) : ℝ) ^ (1 - s)
      ≤ (d : ℝ) ^ (-s) * ((m : ℝ) / (d : ℝ)) ^ (1 - s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le h1s)
          (Real.rpow_nonneg hd_pos.le _)
    _ = (m : ℝ) ^ (1 - s) * ((d : ℝ) ^ (-s) * (d : ℝ) ^ (-(1 - s))) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hd_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hd_pos.le]; ring
    _ = (m : ℝ) ^ (1 - s) * (d : ℝ)⁻¹ := by
        rw [← Real.rpow_add hd_pos, show -s + -(1 - s) = (-1 : ℝ) by ring, Real.rpow_neg_one]

private lemma inv_one_sub_mul_rpow_add_log_mono {s y x : ℝ} (hs1 : s < 1)
    (hy : 1 ≤ y) (hyx : y ≤ x) (n : ℕ) :
    (1 / (1 - s)) * y ^ (1 - s) * (1 + Real.log y) ^ n ≤
      (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ n := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
  have hlog_y : 0 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy]
  have hcoef : 0 ≤ 1 / (1 - s) := one_div_nonneg.mpr h1s
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hyx h1s) hcoef)
    (pow_le_pow_left₀ hlog_y (by linarith [Real.log_le_log (by linarith) hyx]) n)
    (pow_nonneg hlog_y n) (mul_nonneg hcoef (Real.rpow_nonneg (by linarith) _))

/-- Weighted Łuczak–Huang–Wu–Xu bound over `boundedProdTuples m (k + 1)` in successor form
(avoiding natural subtraction) for `0 < s < 1`, `m ≥ 1`, and `k : ℕ`. -/
theorem sum_inv_rpow_boundedProdTuples_succ_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ a ∈ boundedProdTuples m (k + 1), (∏ i : Fin (k + 1), (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * (m : ℝ) ^ (1 - s) * (1 + Real.log (m : ℝ)) ^ k := by
  induction k generalizing m with
  | zero =>
    rw [sum_inv_rpow_boundedProdTuples_one_right, pow_zero, mul_one]
    exact sum_inv_rpow_Icc_le hs0 hs1 hm
  | @succ k ih =>
    rw [sum_inv_rpow_boundedProdTuples_succ]
    have hcoef : 0 ≤ 1 / (1 - s) := one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)
    have hlog_m : 0 ≤ 1 + Real.log (m : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ))]
    have hsum_le : ∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ (-s) *
          ∑ b ∈ boundedProdTuples (m / d) (k + 1), (∏ i : Fin (k + 1), (b i : ℝ)) ^ (-s) ≤
        ∑ d ∈ Finset.Icc 1 m,
          (1 / (1 - s)) * (m : ℝ) ^ (1 - s) * (1 + Real.log (m : ℝ)) ^ k * (d : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Finset.mem_Icc] at hd
      have hmd : 1 ≤ m / d := Nat.div_pos hd.2 hd.1
      have hlog_md : 0 ≤ 1 + Real.log ((m / d : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (by exact_mod_cast hmd : (1 : ℝ) ≤ ((m / d : ℕ) : ℝ))]
      have hlog_le : 1 + Real.log ((m / d : ℕ) : ℝ) ≤ 1 + Real.log (m : ℝ) := by
        linarith [Real.log_le_log (Nat.cast_pos.mpr hmd)
          ((Nat.cast_le (α := ℝ)).mpr (Nat.div_le_self m d))]
      have h1 := (mul_le_mul_of_nonneg_left (ih hmd)
        (Real.rpow_nonneg (Nat.cast_nonneg d) (-s))).trans_eq (by ring :
          (d : ℝ) ^ (-s) * ((1 / (1 - s)) * ((m / d : ℕ) : ℝ) ^ (1 - s) *
            (1 + Real.log ((m / d : ℕ) : ℝ)) ^ k) =
          (1 / (1 - s)) * ((d : ℝ) ^ (-s) * ((m / d : ℕ) : ℝ) ^ (1 - s)) *
            (1 + Real.log ((m / d : ℕ) : ℝ)) ^ k)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left
        (rpow_neg_mul_div_rpow_one_sub_le hs1 hd.1) hcoef)
        (pow_le_pow_left₀ hlog_md hlog_le k) (pow_nonneg hlog_md k)
        (mul_nonneg hcoef (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
          (inv_nonneg.mpr (Nat.cast_nonneg d))))
      exact (h1.trans h2).trans_eq (by ring)
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hm) (mul_nonneg
      (mul_nonneg hcoef (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (pow_nonneg hlog_m k))).trans_eq
      (by rw [mul_assoc, ← pow_succ])

/-- Weighted Łuczak–Huang–Wu–Xu bound over `boundedProdTuples m k` (`0 < s < 1`, `m ≥ 1`,
`k ≥ 1`). -/
theorem sum_inv_rpow_boundedProdTuples_nat {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ a ∈ boundedProdTuples m k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * (m : ℝ) ^ (1 - s) * (1 + Real.log (m : ℝ)) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using sum_inv_rpow_boundedProdTuples_succ_le hs0 hs1 hm j

/-- Weighted Łuczak–Huang–Wu–Xu bound over `boundedProdTuples ⌊x⌋₊ k` (`1 ≤ x`, `1 ≤ k`). -/
theorem sum_inv_rpow_boundedProdTuples {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ boundedProdTuples ⌊x⌋₊ k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ (k - 1) :=
  (sum_inv_rpow_boundedProdTuples_nat hs0 hs1 (Nat.floor_pos.mpr hx) hk).trans
    (inv_one_sub_mul_rpow_add_log_mono hs1 (by exact_mod_cast Nat.floor_pos.mpr hx)
      (Nat.floor_le (by linarith)) (k - 1))

/-- Comparison between the strict-cutoff and floor-cutoff weighted product sums. -/
theorem sum_inv_rpow_strictBoundedProdTuples_le_boundedProdTuples (x : ℝ) (k : ℕ) (s : ℝ) :
    ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      ∑ a ∈ boundedProdTuples ⌊x⌋₊ k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) :=
  Finset.sum_le_sum_of_subset_of_nonneg (strictBoundedProdTuples_subset_boundedProdTuples x k)
    fun _ _ _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _

/-- Weighted Łuczak–Huang–Wu–Xu bound over `strictBoundedProdTuples x k` (`0 < s < 1`, `1 ≤ x`,
`1 ≤ k`), proved via `m = ⌈x⌉₊ - 1 < x`. -/
theorem sum_inv_rpow_strictBoundedProdTuples {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ (k - 1) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [strictBoundedProdTuples_le_one_left hx1, Finset.sum_empty]
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    have hlog : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    positivity
  · rw [strictBoundedProdTuples_eq_boundedProdTuples]
    set m := ⌈x⌉₊ - 1
    have hceil : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx1)
    have hm : 1 ≤ m := by omega
    exact (sum_inv_rpow_boundedProdTuples_nat hs0 hs1 hm hk).trans
      (inv_one_sub_mul_rpow_add_log_mono hs1 (by exact_mod_cast hm)
        (Nat.lt_ceil.mp (by omega : m < ⌈x⌉₊)).le (k - 1))

private lemma exp_threshold_rpow_log_le {s x : ℝ} (hs1 : s < 1) (hx : Real.exp 1 ≤ x) (n : ℕ) :
    (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ n ≤
      (1 / (1 - s)) * 2 ^ n * x ^ (1 - s) * (Real.log x) ^ n := by
  have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr one_pos).le.trans hx
  have hlog1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hpow := pow_le_pow_left₀ (by linarith) (by linarith : 1 + Real.log x ≤ 2 * Real.log x) n
  have hcoef : 0 ≤ (1 / (1 - s)) * x ^ (1 - s) :=
    mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hs1.le)) (Real.rpow_nonneg (by linarith) _)
  exact (mul_le_mul_of_nonneg_left hpow hcoef).trans_eq (by rw [mul_pow]; ring)

/-- Exponential-threshold specialization of `Nat.sum_inv_rpow_strictBoundedProdTuples`. -/
theorem sum_inv_rpow_strictBoundedProdTuples_exp {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : Real.exp 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * 2 ^ (k - 1) * x ^ (1 - s) * (Real.log x) ^ (k - 1) :=
  (sum_inv_rpow_strictBoundedProdTuples hs0 hs1
    ((Real.one_lt_exp_iff.mpr one_pos).le.trans hx) hk).trans
    (exp_threshold_rpow_log_le hs1 hx (k - 1))

/-- Exponential-threshold specialization of `Nat.sum_inv_rpow_boundedProdTuples`. -/
theorem sum_inv_rpow_boundedProdTuples_exp {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : Real.exp 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ boundedProdTuples ⌊x⌋₊ k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * 2 ^ (k - 1) * x ^ (1 - s) * (Real.log x) ^ (k - 1) :=
  (sum_inv_rpow_boundedProdTuples hs0 hs1
    ((Real.one_lt_exp_iff.mpr one_pos).le.trans hx) hk).trans
    (exp_threshold_rpow_log_le hs1 hx (k - 1))

/-- Subset form of `Nat.sum_inv_rpow_strictBoundedProdTuples` for product `< x`. -/
theorem sum_inv_rpow_le_of_forall_mem_strictBoundedProdTuples {s x : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k → ℕ))
    (hS : ∀ a ∈ S, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) < x) :
    ∑ a ∈ S, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ (k - 1) :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ mem_strictBoundedProdTuples_iff.mpr (hS a ha))
    fun _ _ _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _).trans
    (sum_inv_rpow_strictBoundedProdTuples hs0 hs1 hx hk)

/-- Subset form of `Nat.sum_inv_rpow_boundedProdTuples` for product `≤ x`. -/
theorem sum_inv_rpow_le_of_forall_mem_boundedProdTuples {s x : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k → ℕ))
    (hS : ∀ a ∈ S, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) ≤ x) :
    ∑ a ∈ S, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 / (1 - s)) * x ^ (1 - s) * (1 + Real.log x) ^ (k - 1) :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha ↦ (mem_boundedProdTuples_floor_iff (by linarith)).mpr (hS a ha))
    fun _ _ _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _).trans
    (sum_inv_rpow_boundedProdTuples hs0 hs1 hx hk)

private lemma sum_prod_rpow_boundedProdTuples_le (m k : ℕ) (r : ℝ) :
    ∑ a ∈ boundedProdTuples m k, (∏ i : Fin k, (a i : ℝ)) ^ r ≤
      (∑ d ∈ Finset.Icc 1 m, (d : ℝ) ^ r) ^ k := by
  have hsub : boundedProdTuples m k ⊆ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m := by
    rw [boundedProdTuples_def]; exact Finset.filter_subset _ _
  have hle : ∑ a ∈ boundedProdTuples m k, (∏ i : Fin k, (a i : ℝ)) ^ r ≤
      ∑ a ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 m, ∏ i : Fin k, (a i : ℝ) ^ r :=
    (Finset.sum_congr rfl fun a _ ↦ (Real.finsetProd_rpow Finset.univ (fun i ↦ (a i : ℝ))
      (fun i _ ↦ Nat.cast_nonneg _) r).symm).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rwa [← Finset.sum_pow' (Finset.Icc 1 m) (fun d : ℕ ↦ (d : ℝ) ^ r) k] at hle

/-- Boundary case `s = 1` over `Nat.boundedProdTuples m k` for `m ≥ 1` and `k : ℕ`. -/
theorem sum_inv_boundedProdTuples_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ a ∈ boundedProdTuples m k, (∏ i : Fin k, (a i : ℝ))⁻¹ ≤ (1 + Real.log (m : ℝ)) ^ k := by
  simpa only [Real.rpow_neg_one] using (sum_prod_rpow_boundedProdTuples_le m k (-1)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by rw [Real.rpow_neg_one]; positivity)
      (by simpa only [Real.rpow_neg_one] using sum_inv_Icc_le_one_add_log hm) k)

/-- Boundary case `s = 1` over `Nat.strictBoundedProdTuples x k` for `1 ≤ x` and `k : ℕ`. -/
theorem sum_inv_strictBoundedProdTuples_le {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ))⁻¹ ≤ (1 + Real.log x) ^ k := by
  have hm : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hle : ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ))⁻¹ ≤
      ∑ a ∈ boundedProdTuples ⌊x⌋₊ k, (∏ i : Fin k, (a i : ℝ))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (strictBoundedProdTuples_subset_boundedProdTuples x k)
      fun _ _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hlog : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ))]
  exact hle.trans ((sum_inv_boundedProdTuples_le hm k).trans (pow_le_pow_left₀ hlog
    (by linarith [Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.floor_le (by linarith))]) k))

/-- Convergent regime `1 < s` over `Nat.boundedProdTuples m k`. -/
theorem sum_inv_rpow_boundedProdTuples_of_one_lt {s : ℝ} (hs : 1 < s) (m k : ℕ) :
    ∑ a ∈ boundedProdTuples m k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)) ^ k :=
  (sum_prod_rpow_boundedProdTuples_le m k (-s)).trans (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (sum_inv_rpow_Icc_le_tsum hs m) k)

/-- Convergent regime `1 < s` over `Nat.strictBoundedProdTuples x k`. -/
theorem sum_inv_rpow_strictBoundedProdTuples_of_one_lt {s : ℝ} (hs : 1 < s) (x : ℝ) (k : ℕ) :
    ∑ a ∈ strictBoundedProdTuples x k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)) ^ k :=
  (sum_inv_rpow_strictBoundedProdTuples_le_boundedProdTuples x k s).trans
    (sum_inv_rpow_boundedProdTuples_of_one_lt hs ⌊x⌋₊ k)

end WeightedLuczakBounds

/-! ### Concrete evaluations, non-vacuity, and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation at `x = 2`: `strictBoundedProdTuples 2 k = {fun _ ↦ 1}`. -/
theorem sum_inv_rpow_strictBoundedProdTuples_two_left (k : ℕ) (s : ℝ) :
    ∑ a ∈ strictBoundedProdTuples 2 k, (∏ i : Fin k, (a i : ℝ)) ^ (-s) = 1 := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples, Nat.ceil_ofNat,
    show (2 - 1 : ℕ) = 1 from rfl, boundedProdTuples_one_left]; simp

/-- Concrete evaluation at `(m, k) = (2, 2)`: the sum equals `1 + 2 * (2 : ℝ) ^ (-s)`. -/
theorem sum_inv_rpow_boundedProdTuples_two_two (s : ℝ) :
    ∑ a ∈ boundedProdTuples 2 2, (∏ i : Fin 2, (a i : ℝ)) ^ (-s) = 1 + 2 * (2 : ℝ) ^ (-s) := by
  rw [sum_inv_rpow_boundedProdTuples_succ 2 1 s]
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by omega)]; norm_num only
  rw [sum_inv_rpow_boundedProdTuples_one_right, sum_inv_rpow_boundedProdTuples_one_right,
    h12, Finset.sum_pair (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, Real.one_rpow, Nat.cast_ofNat, one_mul]; ring

/-- Concrete evaluation at `(x, k) = (3, 2)` and `s = 1`: the reciprocal product sum is `2`. -/
theorem sum_inv_strictBoundedProdTuples_three_two :
    ∑ a ∈ strictBoundedProdTuples 3 2, (∏ i : Fin 2, (a i : ℝ))⁻¹ = 2 := by
  rw [strictBoundedProdTuples_eq_boundedProdTuples, Nat.ceil_ofNat, show (3 - 1 : ℕ) = 2 from rfl]
  have h := sum_inv_rpow_boundedProdTuples_two_two 1
  simp only [Real.rpow_neg_one] at h; rw [h]; norm_num

/-- Separation and non-vacuity witness at `(x, k) = (4, 2)`: `(1, 2)` belongs to
`strictBoundedProdTuples 4 2`, whereas `(2, 2)` belongs only to `boundedProdTuples ⌊4⌋₊ 2`. -/
theorem exists_mem_boundedProdTuples_and_not_mem_strictBoundedProdTuples :
    (fun i : Fin 2 ↦ if i = 0 then 1 else 2) ∈ strictBoundedProdTuples 4 2 ∧
      (fun _ : Fin 2 ↦ 2) ∈ boundedProdTuples ⌊(4 : ℝ)⌋₊ 2 ∧
      (fun _ : Fin 2 ↦ 2) ∉ strictBoundedProdTuples 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_strictBoundedProdTuples_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.prod_univ_two]; norm_num⟩
  · rw [mem_boundedProdTuples_floor_iff (by norm_num)]
    exact ⟨fun _ ↦ by norm_num, by rw [Fin.prod_univ_two]; norm_num⟩
  · rw [mem_strictBoundedProdTuples_iff]
    rintro ⟨_, hlt⟩; rw [Fin.prod_univ_two] at hlt; norm_num at hlt

/-- Sharpness of `Nat.sum_inv_boundedProdTuples_le`: equality holds at `m = 1` for all `k`. -/
theorem sum_inv_boundedProdTuples_sharp_one_left (k : ℕ) :
    ∑ a ∈ boundedProdTuples 1 k, (∏ i : Fin k, (a i : ℝ))⁻¹ = (1 + Real.log (1 : ℝ)) ^ k := by
  rw [boundedProdTuples_one_left, Finset.sum_singleton]; simp

end Witnesses

end Nat
