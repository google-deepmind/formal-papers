module

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.LogSineBinomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Clausen Function Symmetries, Multiplication Formulas, and Derivatives

This module extends `PaperLib.Analysis.SpecialFunctions.Clausen` with reflection and periodicity
identities, special values at $0$, $\pi$, and $\pi / 2$ for odd-weight Clausen functions
$\mathrm{Cl}_{2m+1}$, Lewin's multiplication formula
$$\sum_{k=0}^{r-1} \mathrm{Cl}_{2m+1}\!\left(\theta + \frac{2\pi k}{r}\right)
  = \frac{\mathrm{Cl}_{2m+1}(r\theta)}{r^{2m}},$$
its weight-$3$ odd- and even-multiple corollaries and explicit evaluations at
$\pi / 4, 3\pi / 4, \pi / 5, 2\pi / 5, 3\pi / 5, 4\pi / 5, \pi / 6, 5\pi / 6$, global continuity
of $\mathrm{Cl}_n$ ($n \ge 2$), and the exact derivatives
$\mathrm{Cl}_3'(\theta) = -\mathrm{Cl}_2(\theta)$ and
$\mathrm{Cl}_2'(\theta) = -\log(2 \sin(\theta / 2))$ on $(0, 2\pi)$.

## Main declarations

- `Real.multipleClausen_two_pi_add`, `Real.multipleClausen_two_pi_sub`,
  `Real.multipleClausen_odd_neg`, `Real.multipleClausen_odd_two_pi_sub`,
  `Real.multipleClausen_even_zero`, `Real.multipleClausen_even_pi`: reflection, $2\pi$-periodicity,
  and boundary vanishing for even weights.
- `Real.multipleClausen_odd_zero`, `Real.multipleClausen_odd_pi`,
  `Real.multipleClausen_odd_pi_div_two`, `Real.multipleClausen_three_zero`,
  `Real.multipleClausen_three_pi`, `Real.multipleClausen_three_pi_div_two`: special values at
  $0$, $\pi$, and $\pi / 2$ in terms of $\mathrm{Re}\,\zeta(2m+1)$.
- `Real.sum_multipleClausen_odd_add_two_pi_div`, `Real.sum_multipleClausen_three_odd_pi_div`,
  `Real.sum_multipleClausen_three_even_pi_div`: general odd-weight multiplication formula and
  weight-$3$ distribution sums.
- `Real.multipleClausen_three_pi_div_four_add`, `Real.multipleClausen_three_pi_div_five_add`,
  `Real.multipleClausen_three_pi_div_six_add`, `Real.multipleClausen_three_two_pi_div_five_add`:
  explicit paired evaluations of $\mathrm{Cl}_3$ at rational multiples of $\pi$.
- `Real.continuous_multipleClausen_singleton`, `Real.hasDerivAt_multipleClausen_three`,
  `Real.hasDerivAt_multipleClausen_two`, `Real.multipleClausen_three_zero_pos`: continuity,
  derivatives of $\mathrm{Cl}_3$ and $\mathrm{Cl}_2$, and positivity witness.

## References

* Ce Xu, Jianqiang Zhao, *A Note on Sun's Conjectures on Ap\'ery-like Sums Involving Lucas
  Sequences and Harmonic Numbers*, arXiv:2204.08277 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

open Complex Filter Finset MeasureTheory MultipleZeta Set
open scoped Topology

/-! ### Symmetries and Special Values -/

section SymmetriesAndValues

/-- Left-shift $2\pi$-periodicity of `Real.multipleClausen`. -/
@[simp] theorem multipleClausen_two_pi_add (s : List ℕ) (θ : ℝ) :
    multipleClausen s (2 * π + θ) = multipleClausen s θ := by
  rw [add_comm, multipleClausen_add_two_pi]

/-- Reflection around $2\pi$:
$\mathrm{Cl}_s(2\pi - \theta) = -(-1)^{\sum s_i} \mathrm{Cl}_s(\theta)$. -/
theorem multipleClausen_two_pi_sub (s : List ℕ) (θ : ℝ) :
    multipleClausen s (2 * π - θ) = -(-1 : ℝ) ^ s.sum * multipleClausen s θ := by
  rw [sub_eq_add_neg, multipleClausen_two_pi_add, multipleClausen_neg]

/-- Evenness of odd-weight one-dimensional Clausen functions:
$\mathrm{Cl}_n(-\theta) = \mathrm{Cl}_n(\theta)$. -/
theorem multipleClausen_odd_neg {n : ℕ} (hn : Odd n) (θ : ℝ) :
    multipleClausen [n] (-θ) = multipleClausen [n] θ := by
  rw [multipleClausen_neg, List.sum_singleton, hn.neg_one_pow]; ring

/-- Symmetry of odd-weight one-dimensional Clausen functions about $\pi$:
$\mathrm{Cl}_n(2\pi - \theta) = \mathrm{Cl}_n(\theta)$. -/
theorem multipleClausen_odd_two_pi_sub {n : ℕ} (hn : Odd n) (θ : ℝ) :
    multipleClausen [n] (2 * π - θ) = multipleClausen [n] θ := by
  rw [multipleClausen_two_pi_sub, List.sum_singleton, hn.neg_one_pow]; ring

/-- Even-weight one-dimensional Clausen functions vanish at $0$. -/
theorem multipleClausen_even_zero {n : ℕ} (hn : Even n) :
    multipleClausen [n] 0 = 0 := by
  rw [multipleClausen_zero, List.sum_singleton, ite_eq_left hn]

/-- Even-weight one-dimensional Clausen functions ($n \ge 2$) vanish at $\pi$. -/
theorem multipleClausen_even_pi {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    multipleClausen [n] π = 0 := by
  rw [multipleClausen_singleton hn2 π, ite_eq_left hn]
  have hzero : ∀ k : ℕ, Real.sin ((k + 1 : ℝ) * π) / ((k + 1 : ℝ) ^ n) = 0 := fun k ↦ by
    rw [show (k + 1 : ℝ) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; rfl, Real.sin_nat_mul_pi,
      zero_div]
  simp [hzero]

private lemma summable_one_div_add_one_pow_real {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ s)) := by
  have h := ((Real.summable_one_div_nat_pow (p := s)).mpr (by omega : 1 < s)).comp_injective
    (add_left_injective 1)
  exact h.congr fun k ↦ by simp

private lemma summable_cos_div_add_one_pow {s : ℕ} (hs : 2 ≤ s) (θ : ℝ) :
    Summable (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ s)) := by
  refine (summable_one_div_add_one_pow_real hs).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ s)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

private lemma multipleZeta_singleton_eq_riemannZeta_re {s : ℕ} (hs : 2 ≤ s) :
    multipleZeta [s] = (riemannZeta (s : ℕ)).re := by
  rw [← Complex.ofReal_re (multipleZeta [s]), multipleZeta_singleton_eq_riemannZeta hs]

private lemma tsum_div_pow_dvd_real {s d : ℕ} (hd : 0 < d) :
    (∑' k : ℕ, if d ∣ (k + 1) then (1 : ℝ) / ((k + 1 : ℝ) ^ s) else 0) =
      (1 / (d : ℝ) ^ s) * multipleZeta [s] := by
  let f : ℕ → ℕ := fun j ↦ d * (j + 1) - 1
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    dsimp only [f] at h
    have h1 : 1 ≤ d * (j₁ + 1) := Nat.mul_pos hd (Nat.succ_pos j₁)
    have h2 : 1 ≤ d * (j₂ + 1) := Nat.mul_pos hd (Nat.succ_pos j₂)
    have hmul : d * (j₁ + 1) = d * (j₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hd hmul)
  have hf_range : Set.range f = {k : ℕ | d ∣ (k + 1)} := by
    ext k; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos j))]
      exact dvd_mul_right d (j + 1)
    · rintro ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hq; omega
      exact ⟨q - 1, by rw [Nat.sub_add_cancel hq_pos, ← hq, Nat.add_sub_cancel]⟩
  let g : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ s)
  have hind : (fun k : ℕ ↦ if d ∣ (k + 1) then g k else 0) = (Set.range f).indicator g := by
    ext k; rw [hf_range, Set.indicator_apply]; rfl
  change (∑' k : ℕ, if d ∣ (k + 1) then g k else 0) = _
  rw [hind, ← tsum_subtype (Set.range f) g, ← (Equiv.ofInjective f hf_inj).tsum_eq,
    multipleZeta_singleton, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hj : ((Equiv.ofInjective f hf_inj j : Set.range f) : ℕ) = d * (j + 1) - 1 := rfl
  dsimp only [g]; rw [hj]
  have hcast : ((d * (j + 1) - 1 : ℕ) : ℝ) + 1 = ((d * (j + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos hd (Nat.succ_pos j))
  rw [hcast, Nat.cast_mul, mul_pow, Nat.cast_add, Nat.cast_one, one_div_mul_one_div]

/-- At $\theta = 0$, every odd-weight Clausen function ($m \ge 1$) evaluates to
$\mathrm{Cl}_{2m+1}(0) = \mathrm{Re}\,\zeta(2m+1)$. -/
theorem multipleClausen_odd_zero {m : ℕ} (hm : 1 ≤ m) :
    multipleClausen [2 * m + 1] 0 = (riemannZeta (2 * m + 1 : ℕ)).re := by
  rw [multipleClausen_zero, List.sum_singleton,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)),
    multipleZeta_singleton_eq_riemannZeta_re (by omega)]

/-- At $\theta = \pi$, every odd-weight Clausen function ($m \ge 1$) evaluates to
$\mathrm{Cl}_{2m+1}(\pi) = (2^{-2m} - 1)\,\mathrm{Re}\,\zeta(2m+1)$. -/
theorem multipleClausen_odd_pi {m : ℕ} (hm : 1 ≤ m) :
    multipleClausen [2 * m + 1] π =
      ((2 : ℝ) ^ (-(2 * m : ℤ)) - 1) * (riemannZeta (2 * m + 1 : ℕ)).re := by
  have hs : 2 ≤ 2 * m + 1 := by omega
  rw [multipleClausen_singleton hs π,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]
  have hbase : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * m + 1))) :=
    summable_one_div_add_one_pow_real hs
  have hdvd : Summable (fun k : ℕ ↦ if 2 ∣ (k + 1) then
      (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * m + 1)) else 0) :=
    hbase.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hrew : (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * π) / ((k + 1 : ℝ) ^ (2 * m + 1))) =
      fun k : ℕ ↦ (2 : ℝ) * (if 2 ∣ (k + 1) then
        (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * m + 1)) else 0) -
        (1 : ℝ) / ((k + 1 : ℝ) ^ (2 * m + 1)) := by
    ext k
    rw [show (k + 1 : ℝ) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; rfl, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd (k + 1) with he | ho
    · rw [he.neg_one_pow, ite_eq_left (even_iff_two_dvd.mp he)]; ring
    · rw [ho.neg_one_pow,
        ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h))]
      ring
  rw [hrew, (hdvd.mul_left 2).tsum_sub hbase, tsum_mul_left,
    tsum_div_pow_dvd_real (by decide : 0 < 2), ← multipleZeta_singleton (2 * m + 1),
    multipleZeta_singleton_eq_riemannZeta_re hs,
    show (-(2 * m : ℤ)) = -(((2 * m : ℕ) : ℤ)) by push_cast; rfl, zpow_neg, zpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [pow_succ (2 : ℝ) (2 * m)]
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  field_simp [h2ne]

/-- At $\theta = \pi / 2$, every odd-weight Clausen function ($m \ge 1$) satisfies
$\mathrm{Cl}_{2m+1}(\pi / 2) = \mathrm{Cl}_{2m+1}(\pi) / 2^{2m+1}$. -/
theorem multipleClausen_odd_pi_div_two {m : ℕ} (hm : 1 ≤ m) :
    multipleClausen [2 * m + 1] (π / 2) =
      multipleClausen [2 * m + 1] π / (2 : ℝ) ^ (2 * m + 1) := by
  have hs : 2 ≤ 2 * m + 1 := by omega
  rw [multipleClausen_singleton hs (π / 2),
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)),
    multipleClausen_singleton hs π,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))]
  let f : ℕ → ℕ := fun j ↦ 2 * j + 1
  have hf_inj : Function.Injective f := fun a b h ↦ by dsimp only [f] at h; omega
  let g : ℕ → ℝ := fun k ↦ Real.cos ((k + 1 : ℝ) * (π / 2)) / ((k + 1 : ℝ) ^ (2 * m + 1))
  have hg_ind : g = (Set.range f).indicator g := by
    ext k
    by_cases hmem : k ∈ Set.range f
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hodd : Odd (k + 1) := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j, by omega⟩
        · exact absurd ⟨j, by dsimp [f]⟩ hmem
      obtain ⟨j, hj⟩ := hodd
      have hk_eq : (k + 1 : ℝ) * (π / 2) = (j : ℝ) * π + π / 2 := by
        have hcast : (k + 1 : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
        rw [hcast]; ring
      dsimp only [g]
      rw [hk_eq, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, zero_div]
  change ∑' k : ℕ, g k = _
  rw [hg_ind, ← tsum_subtype (Set.range f) g, ← (Equiv.ofInjective f hf_inj).tsum_eq,
    ← tsum_div_const]
  refine tsum_congr fun j ↦ ?_
  have hj : ((Equiv.ofInjective f hf_inj j : Set.range f) : ℕ) = 2 * j + 1 := rfl
  dsimp only [g]; rw [hj]
  have hcast : ((2 * j + 1 : ℕ) : ℝ) + 1 = 2 * ((j : ℝ) + 1) := by push_cast; ring
  rw [hcast, show 2 * ((j : ℝ) + 1) * (π / 2) = ((j : ℝ) + 1) * π by ring, mul_pow, div_div,
    mul_comm ((j + 1 : ℝ) ^ (2 * m + 1))]

/-- Weight-$3$ Clausen value at $0$: $\mathrm{Cl}_3(0) = \mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_zero :
    multipleClausen [3] 0 = (riemannZeta 3).re := by
  simpa using multipleClausen_odd_zero (m := 1) le_rfl

/-- Weight-$3$ Clausen value at $\pi$:
$\mathrm{Cl}_3(\pi) = -\frac{3}{4}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_pi :
    multipleClausen [3] π = -(3 / 4 : ℝ) * (riemannZeta 3).re := by
  have h := multipleClausen_odd_pi (m := 1) le_rfl
  norm_num at h ⊢
  linarith

/-- Weight-$3$ Clausen value at $\pi / 2$:
$\mathrm{Cl}_3(\pi / 2) = -\frac{3}{32}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_pi_div_two :
    multipleClausen [3] (π / 2) = -(3 / 32 : ℝ) * (riemannZeta 3).re := by
  have h := multipleClausen_odd_pi_div_two (m := 1) le_rfl
  norm_num [multipleClausen_three_pi] at h ⊢
  linarith

end SymmetriesAndValues

/-! ### Multiplication Formula and Rational-Multiple Evaluations -/

section MultiplicationFormula

private lemma sum_range_cos_add_two_pi_div {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (θ : ℝ) :
    ∑ k ∈ Finset.range r, Real.cos ((n : ℝ) * (θ + 2 * π * (k : ℝ) / (r : ℝ))) =
      if r ∣ n then (r : ℝ) * Real.cos ((n : ℝ) * θ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (n : ℂ) / (r : ℂ))
  have hC : ∑ k ∈ Finset.range r,
      Complex.exp (Complex.I * ((n : ℝ) * (θ + 2 * π * (k : ℝ) / (r : ℝ)) : ℝ)) =
      Complex.exp (Complex.I * ((n : ℝ) * θ : ℝ)) * ∑ k ∈ Finset.range r, ζ ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre : (∑ k ∈ Finset.range r,
      Complex.exp (Complex.I * ((n : ℝ) * (θ + 2 * π * (k : ℝ) / (r : ℝ)) : ℝ))).re =
      ∑ k ∈ Finset.range r, Real.cos ((n : ℝ) * (θ + 2 * π * (k : ℝ) / (r : ℝ))) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [← hre, hC]
  by_cases hdvd : r ∣ n
  · rw [ite_eq_left hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_mul, show 2 * (π : ℂ) * Complex.I * ((r : ℂ) * (q : ℂ)) / (r : ℂ) =
          (q : ℂ) * (2 * (π : ℂ) * Complex.I) by field_simp [hr0],
        Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    ring
  · rw [ite_eq_right hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq' : (n : ℂ) = (q : ℂ) * (r : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have := congrArg (· * (r : ℂ)) hq
        rw [div_mul_cancel₀ _ hr0] at this
        linear_combination this
      have hqZ : (n : ℤ) = q * (r : ℤ) := by exact_mod_cast hq'
      have hqnat : r ∣ n := Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩
      exact hdvd hqnat
    have hζr : ζ ^ r = 1 := by
      dsimp only [ζ]
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Complex.exp_natCast_mul, show (r : ℂ) * (2 * (π : ℂ) * Complex.I * (n : ℂ) / (r : ℂ)) =
          (n : ℂ) * (2 * (π : ℂ) * Complex.I) by field_simp [hr0],
        Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hζne, hζr, sub_self, zero_div, mul_zero, Complex.zero_re]

/-- Lewin's multiplication formula for odd-weight Clausen functions: for integers $m \ge 1$ and
$r \ge 1$ and every $\theta \in \mathbb{R}$,
$$\sum_{k=0}^{r-1} \mathrm{Cl}_{2m+1}\!\left(\theta + \frac{2\pi k}{r}\right)
  = \frac{\mathrm{Cl}_{2m+1}(r\theta)}{r^{2m}}.$$ -/
theorem sum_multipleClausen_odd_add_two_pi_div {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (θ : ℝ) :
    ∑ k ∈ Finset.range r, multipleClausen [2 * m + 1] (θ + 2 * π * (k : ℝ) / (r : ℝ)) =
      multipleClausen [2 * m + 1] ((r : ℝ) * θ) / (r : ℝ) ^ (2 * m) := by
  have hs : 2 ≤ 2 * m + 1 := by omega
  have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
  simp_rw [multipleClausen_singleton hs, ite_eq_right hodd]
  rw [← Summable.tsum_finsetSum (fun k _ ↦ summable_cos_div_add_one_pow hs _)]
  have hterm : (fun n : ℕ ↦ ∑ k ∈ Finset.range r,
      Real.cos ((n + 1 : ℝ) * (θ + 2 * π * (k : ℝ) / (r : ℝ))) / ((n + 1 : ℝ) ^ (2 * m + 1))) =
      fun n : ℕ ↦ if r ∣ (n + 1) then
        (r : ℝ) * Real.cos ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ (2 * m + 1)) else 0 := by
    ext n
    rw [← Finset.sum_div]
    have hc := sum_range_cos_add_two_pi_div hr (n + 1) θ
    rw [Nat.cast_add, Nat.cast_one] at hc
    rw [hc]; split_ifs <;> simp
  rw [hterm]
  let f : ℕ → ℕ := fun j ↦ r * (j + 1) - 1
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    dsimp only [f] at h
    have h1 : 1 ≤ r * (j₁ + 1) := Nat.mul_pos hr (Nat.succ_pos j₁)
    have h2 : 1 ≤ r * (j₂ + 1) := Nat.mul_pos hr (Nat.succ_pos j₂)
    have hmul : r * (j₁ + 1) = r * (j₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hr hmul)
  have hf_range : Set.range f = {n : ℕ | r ∣ (n + 1)} := by
    ext n; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨j, rfl⟩
      rw [Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos j))]
      exact dvd_mul_right r (j + 1)
    · rintro ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra h0; push Not at h0; rw [Nat.lt_one_iff.mp h0, mul_zero] at hq; omega
      exact ⟨q - 1, by rw [Nat.sub_add_cancel hq_pos, ← hq, Nat.add_sub_cancel]⟩
  let g : ℕ → ℝ := fun n ↦ (r : ℝ) * Real.cos ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ (2 * m + 1))
  have hind : (fun n : ℕ ↦ if r ∣ (n + 1) then g n else 0) = (Set.range f).indicator g := by
    ext n; rw [hf_range, Set.indicator_apply]; rfl
  change (∑' n : ℕ, if r ∣ (n + 1) then g n else 0) = _
  rw [hind, ← tsum_subtype (Set.range f) g, ← (Equiv.ofInjective f hf_inj).tsum_eq,
    ← tsum_div_const]
  refine tsum_congr fun j ↦ ?_
  have hj : ((Equiv.ofInjective f hf_inj j : Set.range f) : ℕ) = r * (j + 1) - 1 := rfl
  dsimp only [g]; rw [hj]
  have hcast : ((r * (j + 1) - 1 : ℕ) : ℝ) + 1 = (r : ℝ) * ((j : ℝ) + 1) := by
    have h1 : ((r * (j + 1) - 1 : ℕ) : ℝ) + 1 = ((r * (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos j))
    rw [h1]; push_cast; ring
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcast, mul_pow, pow_succ (r : ℝ) (2 * m),
    show (r : ℝ) * ((j : ℝ) + 1) * θ = ((j : ℝ) + 1) * ((r : ℝ) * θ) by ring]
  field_simp [hr0]

/-- Weight-$3$ odd-multiple distribution formula: for every integer $r \ge 1$,
$$\sum_{k=0}^{r-1} \mathrm{Cl}_3\!\left(\frac{(2k + 1)\pi}{r}\right)
  = -\frac{3}{4 r^2}\,\mathrm{Re}\,\zeta(3).$$ -/
theorem sum_multipleClausen_three_odd_pi_div {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range r, multipleClausen [3] ((2 * (k : ℝ) + 1) * π / (r : ℝ)) =
      -(3 : ℝ) / (4 * (r : ℝ) ^ 2) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_odd_add_two_pi_div (m := 1) le_rfl hr (π / (r : ℝ))
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs : ∑ k ∈ Finset.range r, multipleClausen [3] (π / (r : ℝ) + 2 * π * (k : ℝ) / (r : ℝ)) =
      ∑ k ∈ Finset.range r, multipleClausen [3] ((2 * (k : ℝ) + 1) * π / (r : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  rw [hlhs, mul_div_cancel₀ _ hr0, multipleClausen_three_pi] at h
  norm_num at h ⊢
  rw [h]; field_simp [hr0]

/-- Weight-$3$ even-multiple distribution formula: for every integer $r \ge 1$,
$$\sum_{k=1}^{r-1} \mathrm{Cl}_3\!\left(\frac{2 k \pi}{r}\right)
  = -\left(1 - \frac{1}{r^2}\right)\mathrm{Re}\,\zeta(3).$$ -/
theorem sum_multipleClausen_three_even_pi_div {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Ico 1 r, multipleClausen [3] (2 * (k : ℝ) * π / (r : ℝ)) =
      -(1 - 1 / (r : ℝ) ^ 2) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_odd_add_two_pi_div (m := 1) le_rfl hr 0
  simp only [zero_add, mul_zero] at h
  have hsplit : ∑ k ∈ Finset.range r, multipleClausen [3] (2 * π * (k : ℝ) / (r : ℝ)) =
      multipleClausen [3] 0 +
        ∑ k ∈ Finset.Ico 1 r, multipleClausen [3] (2 * (k : ℝ) * π / (r : ℝ)) := by
    have hdisj : Disjoint (Finset.range 1) (Finset.Ico 1 r) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    have hunion : Finset.range 1 ∪ Finset.Ico 1 r = Finset.range r := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      mul_zero, zero_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  rw [hsplit, multipleClausen_three_zero] at h
  norm_num at h ⊢
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∑ k ∈ Finset.Ico 1 r, multipleClausen [3] (2 * (k : ℝ) * π / (r : ℝ)) =
      (riemannZeta 3).re / (r : ℝ) ^ 2 - (riemannZeta 3).re := by linarith
  rw [h1]; field_simp [hr0]

/-- Explicit paired evaluation:
$\mathrm{Cl}_3(\pi / 4) + \mathrm{Cl}_3(3\pi / 4) = -\frac{3}{128}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_pi_div_four_add :
    multipleClausen [3] (π / 4) + multipleClausen [3] (3 * π / 4) =
      -(3 / 128 : ℝ) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_three_odd_pi_div (r := 4) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num at h ⊢
  have h5 : multipleClausen [3] (5 * π / 4) = multipleClausen [3] (3 * π / 4) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (3 * π / 4)]; congr 1; ring
  have h7 : multipleClausen [3] (7 * π / 4) = multipleClausen [3] (π / 4) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (π / 4)]; congr 1; ring
  rw [h5, h7] at h
  linarith

/-- Explicit paired evaluation:
$\mathrm{Cl}_3(\pi / 5) + \mathrm{Cl}_3(3\pi / 5) = \frac{9}{25}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_pi_div_five_add :
    multipleClausen [3] (π / 5) + multipleClausen [3] (3 * π / 5) =
      (9 / 25 : ℝ) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_three_odd_pi_div (r := 5) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num at h ⊢
  have h7 : multipleClausen [3] (7 * π / 5) = multipleClausen [3] (3 * π / 5) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (3 * π / 5)]; congr 1; ring
  have h9 : multipleClausen [3] (9 * π / 5) = multipleClausen [3] (π / 5) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (π / 5)]; congr 1; ring
  rw [h7, h9, multipleClausen_three_pi] at h
  linarith

/-- Explicit paired evaluation:
$\mathrm{Cl}_3(\pi / 6) + \mathrm{Cl}_3(5\pi / 6) = \frac{1}{12}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_pi_div_six_add :
    multipleClausen [3] (π / 6) + multipleClausen [3] (5 * π / 6) =
      (1 / 12 : ℝ) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_three_odd_pi_div (r := 6) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h ⊢
  have h3 : (3 * π / 6 : ℝ) = π / 2 := by ring
  have h7 : multipleClausen [3] (7 * π / 6) = multipleClausen [3] (5 * π / 6) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (5 * π / 6)]; congr 1; ring
  have h9 : multipleClausen [3] (9 * π / 6) = multipleClausen [3] (π / 2) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (π / 2)]; congr 1; ring
  have h11 : multipleClausen [3] (11 * π / 6) = multipleClausen [3] (π / 6) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (π / 6)]; congr 1; ring
  rw [h3, h7, h9, h11, multipleClausen_three_pi_div_two] at h
  linarith

/-- Explicit paired evaluation:
$\mathrm{Cl}_3(2\pi / 5) + \mathrm{Cl}_3(4\pi / 5) = -\frac{12}{25}\,\mathrm{Re}\,\zeta(3)$. -/
theorem multipleClausen_three_two_pi_div_five_add :
    multipleClausen [3] (2 * π / 5) + multipleClausen [3] (4 * π / 5) =
      -(12 / 25 : ℝ) * (riemannZeta 3).re := by
  have h := sum_multipleClausen_three_even_pi_div (r := 5) (by decide)
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_one, Nat.cast_ofNat] at h
  norm_num at h ⊢
  have h6 : multipleClausen [3] (6 * π / 5) = multipleClausen [3] (4 * π / 5) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (4 * π / 5)]; congr 1; ring
  have h8 : multipleClausen [3] (8 * π / 5) = multipleClausen [3] (2 * π / 5) := by
    rw [← multipleClausen_odd_two_pi_sub (n := 3) (by decide) (2 * π / 5)]; congr 1; ring
  rw [h6, h8] at h
  linarith

end MultiplicationFormula

/-! ### Continuity and Derivatives of $\mathrm{Cl}_3$ and $\mathrm{Cl}_2$ -/

section ContinuityAndDerivatives

/-- Every one-dimensional Clausen function $\mathrm{Cl}_n$ ($n \ge 2$) is globally continuous on
$\mathbb{R}$. -/
theorem continuous_multipleClausen_singleton {n : ℕ} (hn : 2 ≤ n) :
    Continuous (multipleClausen [n]) := by
  have hfun : multipleClausen [n] =
      if Even n then fun θ : ℝ ↦ ∑' k : ℕ, Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n)
      else fun θ : ℝ ↦ ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ n) := by
    split_ifs with he
    · ext θ; rw [multipleClausen_singleton hn θ, ite_eq_left he]
    · ext θ; rw [multipleClausen_singleton hn θ, ite_eq_right he]
  rw [hfun]
  split_ifs
  · refine continuous_tsum (fun k ↦ by fun_prop) (summable_one_div_add_one_pow_real hn) fun k θ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ n)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  · refine continuous_tsum (fun k ↦ by fun_prop) (summable_one_div_add_one_pow_real hn) fun k θ ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ n)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

/-- Derivative of $\mathrm{Cl}_3$: $\mathrm{Cl}_3'(\theta) = -\mathrm{Cl}_2(\theta)$ for every
$\theta \in \mathbb{R}$. -/
theorem hasDerivAt_multipleClausen_three (θ : ℝ) :
    HasDerivAt (multipleClausen [3]) (-multipleClausen [2] θ) θ := by
  have hfun : multipleClausen [3] =
      fun t : ℝ ↦ ∑' k : ℕ, Real.cos ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 3) := by
    ext t; rw [multipleClausen_singleton (by decide) t, ite_eq_right (by decide)]
  have hval : -multipleClausen [2] θ =
      ∑' k : ℕ, -Real.sin ((k + 1 : ℝ) * θ) / ((k + 1 : ℝ) ^ 2) := by
    rw [multipleClausen_singleton (by decide) θ, ite_eq_left (by decide), ← tsum_neg]
    exact tsum_congr fun k ↦ by ring
  rw [hfun, hval]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k (t : ℝ) ↦ Real.cos ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 3))
    (g' := fun k (t : ℝ) ↦ -Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2))
    (u := fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2))
    (summable_one_div_add_one_pow_real le_rfl) isOpen_univ isPreconnected_univ
    (fun k t _ ↦ ?_) (fun k t _ ↦ ?_) (Set.mem_univ (0 : ℝ))
    (summable_cos_div_add_one_pow (by decide) 0) (Set.mem_univ θ)
  · have hlin : HasDerivAt (fun x : ℝ ↦ (k + 1 : ℝ) * x) (k + 1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k + 1 : ℝ)
    have hcos := ((Real.hasDerivAt_cos ((k + 1 : ℝ) * t)).comp t hlin).div_const ((k + 1 : ℝ) ^ 3)
    refine hcos.congr_deriv ?_
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  · rw [Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private lemma hasDerivAt_damped_clausen2 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑' k : ℕ, r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2))
      (-Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ)‖) θ := by
  have hsum_r : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr1).mul_left r
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ ∑' k : ℕ, r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2))
      (∑' k : ℕ, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) / (k + 1 : ℝ)) θ := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k (t : ℝ) ↦ r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2))
      (g' := fun k (t : ℝ) ↦ r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * t) / (k + 1 : ℝ))
      (u := fun k : ℕ ↦ r ^ (k + 1))
      hsum_r isOpen_univ isPreconnected_univ (fun k t _ ↦ ?_) (fun k t _ ↦ ?_)
      (Set.mem_univ (0 : ℝ)) ?_ (Set.mem_univ θ)
    · have hlin : HasDerivAt (fun x : ℝ ↦ (k + 1 : ℝ) * x) (k + 1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k + 1 : ℝ)
      have hs := (((Real.hasDerivAt_sin ((k + 1 : ℝ) * t)).comp t hlin).const_mul
        (r ^ (k + 1))).div_const ((k + 1 : ℝ) ^ 2)
      refine hs.congr_deriv ?_
      have hk : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hk]
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr0 _),
        abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
      have hle1 : r ^ (k + 1) * |Real.cos ((k + 1 : ℝ) * t)| ≤ r ^ (k + 1) :=
        mul_le_of_le_one_right (pow_nonneg hr0.le _) (Real.abs_cos_le_one _)
      exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hle1
    · simp only [mul_zero, Real.sin_zero, mul_zero, zero_div]
      exact summable_zero
  refine hderiv.congr_deriv ?_
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hlog := Complex.hasSum_taylorSeries_neg_log' hz_norm
  have hre := Complex.hasSum_re hlog
  have hneg_re : (-Complex.log (1 - z)).re = -Real.log ‖1 - z‖ := by
    rw [Complex.neg_re, Complex.log_re]
  rw [hneg_re] at hre
  have hcongr : (fun k : ℕ ↦ (z ^ (k + 1) / (k + 1 : ℂ)).re) =
      fun k : ℕ ↦ r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) / (k + 1 : ℝ) := by
    ext k
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_natCast_mul,
      show ((k + 1 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        (((k + 1 : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show (k + 1 : ℂ) = (((k + 1 : ℝ)) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  rw [hcongr] at hre
  exact hre.tsum_eq

private lemma norm_one_sub_exp_I_mul_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 * π)) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * θ)‖ = 2 * Real.sin (θ / 2) := by
  have hfac := ofReal_two_sin_half_rpow_eq_exp_mul_one_sub_exp_cpow hθ 1
  simp only [Real.rpow_one, Complex.ofReal_one, Complex.cpow_one, mul_one] at hfac
  have hnorm := congrArg (‖·‖) hfac
  have hsin_pos : 0 < 2 * Real.sin (θ / 2) := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have h1 : ‖Complex.exp (Complex.I * (π : ℂ) / 2)‖ = 1 := by
    rw [show Complex.I * (π : ℂ) / 2 = (((π / 2 : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-Complex.I * (θ : ℂ) / 2)‖ = 1 := by
    rw [show -Complex.I * (θ : ℂ) / 2 = (((-(θ / 2) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [Complex.norm_real, Real.norm_of_nonneg hsin_pos.le, norm_mul, norm_mul, h1, h2, one_mul,
    one_mul] at hnorm
  exact hnorm.symm

/-- Derivative of $\mathrm{Cl}_2$ on $(0, 2\pi)$:
$\mathrm{Cl}_2'(\theta) = -\log(2 \sin(\theta / 2))$. -/
theorem hasDerivAt_multipleClausen_two {θ : ℝ} (hθ0 : 0 < θ) (hθ2pi : θ < 2 * π) :
    HasDerivAt (multipleClausen [2]) (-Real.log (2 * Real.sin (θ / 2))) θ := by
  let a : ℝ := θ / 2
  let b : ℝ := (θ + 2 * π) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb2pi : b < 2 * π := by dsimp [b]; linarith
  have hθ_mem : θ ∈ Set.Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hcont_rhs : ContinuousOn (fun t : ℝ ↦ -Real.log (2 * Real.sin (t / 2))) (Set.Icc a b) := by
    refine (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_).neg
    have hsin : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, ha0]) (by linarith [ht.2, hb2pi])
    positivity
  have hftc : ∀ x ∈ Set.Icc a b,
      multipleClausen [2] x - multipleClausen [2] a =
        ∫ t in a..x, -Real.log (2 * Real.sin (t / 2)) := by
    intro x hx
    let F : ℝ → ℝ → ℝ := fun r t ↦
      ∑' k : ℕ, r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2)
    have hF_ftc : ∀ r : ℝ, 0 < r → r < 1 →
        F r x - F r a =
          ∫ t in a..x, -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ := by
      intro r hr0 hr1
      have hcont_int : ContinuousOn
          (fun t : ℝ ↦ -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖)
          (Set.uIcc a x) := by
        refine (ContinuousOn.log (by fun_prop) fun t _ ↦ ?_).neg
        have hlt : ‖(r : ℂ) * Complex.exp (Complex.I * t)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm Complex.I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr1
        intro h0
        have h1 : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t) = 0 := norm_eq_zero.mp h0
        have heq : (r : ℂ) * Complex.exp (Complex.I * t) = 1 := (sub_eq_zero.mp h1).symm
        rw [heq, norm_one] at hlt
        exact lt_irrefl 1 hlt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_damped_clausen2 hr0 hr1 t)
        hcont_int.intervalIntegrable).symm
    have hF_lim : ∀ t : ℝ, Tendsto (fun r : ℝ ↦ F r t) (𝓝[<] 1) (𝓝 (multipleClausen [2] t)) := by
      intro t
      rw [multipleClausen_singleton le_rfl t, ite_eq_left (by decide)]
      refine tendsto_tsum_of_dominated_convergence (summable_one_div_add_one_pow_real le_rfl)
        (fun k ↦ ?_) ?_
      · have hc : Continuous fun r : ℝ ↦
            r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr k
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hr.1 _),
          abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2)]
        have hle : r ^ (k + 1) * |Real.sin ((k + 1 : ℝ) * t)| ≤ 1 :=
          (mul_le_of_le_one_right (pow_nonneg hr.1.le _) (Real.abs_sin_le_one _)).trans
            (pow_le_one₀ hr.1.le hr.2.le)
        exact div_le_div_of_nonneg_right hle (by positivity)
    have hLHS : Tendsto (fun r : ℝ ↦ F r x - F r a) (𝓝[<] 1)
        (𝓝 (multipleClausen [2] x - multipleClausen [2] a)) := (hF_lim x).sub (hF_lim a)
    let δ : ℝ := min (Real.sin (a / 2)) (Real.sin (b / 2))
    have hδ_pos : 0 < δ := lt_min
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hsin_ge : ∀ t ∈ Set.Icc a b, δ ≤ Real.sin (t / 2) := by
      intro t ht
      rcases le_total (t / 2) (π / 2) with hle | hge
      · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith) hle (by linarith [ht.1]))
      · have h1 : Real.sin (b / 2) ≤ Real.sin (t / 2) := by
          rw [← Real.sin_pi_sub (b / 2), ← Real.sin_pi_sub (t / 2)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith) (by linarith) (by linarith [ht.2])
        exact (min_le_right _ _).trans h1
    have hlow : ∀ t ∈ Set.Icc a b, ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
        δ ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ := by
      intro t ht r hr
      have hsq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ ^ 2 =
          (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)).re = 1 - r * Real.cos t := by
          simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        have him : ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)).im = -r * Real.sin t := by
          simp [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
        rw [hre, him]
        have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          have := Real.cos_two_mul' (t / 2)
          rw [show 2 * (t / 2) = t by ring] at this
          linarith [Real.sin_sq_add_cos_sq (t / 2)]
        have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
        linear_combination r ^ 2 * hsc - 2 * r * hcos
      have hge : δ ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ ^ 2 := by
        rw [hsq]
        have hsin_d : δ ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
          nlinarith [hsin_ge t ht, hδ_pos]
        nlinarith [sq_nonneg (1 - r), hr.1, hsin_d]
      nlinarith [norm_nonneg ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t))]
    have hRHS : Tendsto (fun r : ℝ ↦
        ∫ t in a..x, -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖) (𝓝[<] 1)
        (𝓝 (∫ t in a..x, -Real.log (2 * Real.sin (t / 2)))) := by
      let B : ℝ := max (|Real.log δ|) (|Real.log 2|)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r _
        exact (by fun_prop : Measurable _).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
        refine ae_of_all _ fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht
        have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.trans hx.2⟩
        have hlo := hlow t ht_ab r hr
        have hhi : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ ≤ 2 := by
          calc
            ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖
                ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (Complex.I * t)‖ := norm_sub_le _ _
            _ = 1 + r := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
                mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ 2 := by linarith [hr.2]
        rw [Real.norm_eq_abs, abs_neg]
        have hlog_lo : Real.log δ ≤ Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ :=
          Real.log_le_log hδ_pos hlo
        have hlog_hi : Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ ≤ Real.log 2 :=
          Real.log_le_log (hδ_pos.trans_le hlo) hhi
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log δ), le_max_left (|Real.log δ|) (|Real.log 2|)]
        · linarith [le_abs_self (Real.log 2), le_max_right (|Real.log δ|) (|Real.log 2|)]
      · refine ae_of_all _ fun t ht ↦ ?_
        rw [uIoc_of_le hx.1] at ht
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) (2 * π) :=
          ⟨ha0.trans ht.1, (ht.2.trans hx.2).trans_lt hb2pi⟩
        have hsin_pos : 0 < 2 * Real.sin (t / 2) := mul_pos two_pos
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht_oo.1]) (by linarith [ht_oo.2]))
        have hnorm_lim : Tendsto (fun r : ℝ ↦ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖)
            (𝓝[<] 1) (𝓝 (2 * Real.sin (t / 2))) := by
          have hc : Continuous fun r : ℝ ↦ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ := by
            fun_prop
          have h1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio 1))
          simpa [norm_one_sub_exp_I_mul_eq ht_oo] using h1
        exact ((Real.continuousAt_log hsin_pos.ne').tendsto.comp hnorm_lim).neg
    have hev : (fun r : ℝ ↦ F r x - F r a) =ᶠ[𝓝[<] 1]
        fun r : ℝ ↦ ∫ t in a..x, -Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * t)‖ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hF_ftc r hr.1 hr.2
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  have hsub_uIcc : Set.uIcc a θ ⊆ Set.Icc a b := by
    rw [uIcc_of_le hθ_mem.1.le]
    exact Set.Icc_subset_Icc_right hθ_mem.2.le
  have hderiv_int : HasDerivAt (fun x : ℝ ↦ ∫ t in a..x, -Real.log (2 * Real.sin (t / 2)))
      (-Real.log (2 * Real.sin (θ / 2))) θ :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont_rhs.mono hsub_uIcc).intervalIntegrable
      ((by fun_prop : Measurable fun t : ℝ ↦ -Real.log (2 * Real.sin (t / 2))).stronglyMeasurable
        |>.stronglyMeasurableAtFilter)
      (hcont_rhs.continuousAt (Icc_mem_nhds hθ_mem.1 hθ_mem.2))
  have hcongr : multipleClausen [2] =ᶠ[𝓝 θ]
      fun x : ℝ ↦ multipleClausen [2] a + ∫ t in a..x, -Real.log (2 * Real.sin (t / 2)) := by
    filter_upwards [Icc_mem_nhds hθ_mem.1 hθ_mem.2] with x hx
    linarith [hftc x hx]
  exact ((hderiv_int.const_add (multipleClausen [2] a)).congr_of_eventuallyEq hcongr)

/-- Concrete positivity witness: $\mathrm{Cl}_3(0) = \mathrm{Re}\,\zeta(3) > 0$. -/
theorem multipleClausen_three_zero_pos : 0 < multipleClausen [3] 0 := by
  rw [multipleClausen_singleton (by decide) 0, ite_eq_right (by decide)]
  have hsum := summable_one_div_add_one_pow_real (s := 3) (by decide)
  have hcongr : (fun k : ℕ ↦ Real.cos ((k + 1 : ℝ) * 0) / ((k + 1 : ℝ) ^ 3)) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := by
    ext k; simp
  rw [hcongr]
  have h0 : (0 : ℝ) < (1 : ℝ) / (((0 : ℕ) + 1 : ℝ) ^ 3) := by norm_num
  exact h0.trans_le (hsum.le_tsum 0 fun k _ ↦ by positivity)

end ContinuityAndDerivatives

end Real
