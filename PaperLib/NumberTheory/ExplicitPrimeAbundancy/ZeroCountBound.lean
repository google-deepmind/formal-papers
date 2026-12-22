module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import TauCeti.Analysis.Complex.GrowthOrder.Zero.Count

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# Explicit Upper Bound for the Zero-Counting Function `N^+(T)`

This module defines the weighted zero-counting functions `zetaZeroCountPos T` (counting nontrivial
zeros of `riemannZeta` with $0 < \mathrm{Im}\,\rho \le T$ with multiplicity) and
`zetaZeroCountAbs T` (counting $|\mathrm{Im}\,\rho| \le T$), establishes conjugate symmetry
`zetaZeroCountAbs T = 2 * zetaZeroCountPos T`, and proves the explicit upper bound
$$N^+(T) \le \frac{(T + 38.15)\left(\log\frac{T + 38.15}{2\pi} - 1\right) + 23}{6.15}$$
for every $T \ge 1$ by integrating the real-part Hadamard identity on the vertical line
$\mathrm{Re}\,s = \frac{23}{20}$ over $[-T - 35, T + 35]$.
-/

@[expose] public section

open Complex Real Filter Metric Set Topology ComplexConjugate MeasureTheory
open ArithmeticFunction (vonMangoldt)
open scoped BigOperators LSeries.notation

namespace Nat.ExplicitPrimeAbundancy

/-! ### Shared analyticity and Dirichlet-series helpers -/

/-- `logDeriv riemannZeta` is complex-differentiable on `1 < z.re`. -/
theorem differentiableAt_logDeriv_riemannZeta_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    DifferentiableAt ℂ (logDeriv riemannZeta) z := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz; simp at hz
  have hdiff : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hana : AnalyticAt ℂ riemannZeta z := hdiff.analyticAt (isOpen_ne.mem_nhds hz1)
  exact (hana.deriv.div hana (riemannZeta_ne_zero_of_one_le_re hz.le)).differentiableAt

/-- Real part of the `n`-th term of the von Mangoldt Dirichlet series at `σ + i t`. -/
theorem re_term_vonMangoldt_eq {σ t : ℝ} {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n).re =
      vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rw [LSeries.term_of_ne_zero hn]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
  have hcpow : ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))⁻¹ =
      Complex.exp ((((Real.log (n : ℝ) * (-σ) : ℝ) : ℂ) + (-(t * Real.log n) : ℝ) * I)) := by
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), hlog]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv, hcpow, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
    ← Real.rpow_def_of_pos hnpos]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re,
    I_re, mul_zero, add_zero, I_im, mul_one, Real.cos_neg]
  ring

/-! ### Finite zero sets and weighted zero counts -/

/-- The finite set of nontrivial zeros of `riemannZeta` in the upper half-plane with
`0 < ρ.im ≤ T`. -/
noncomputable def zetaZeroFinset (T : ℝ) : Finset zetaZeroSupport :=
  (MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (|T| + 2)).toFinset.filter fun ρ ↦
      0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T

/-- The finite set of nontrivial zeros of `riemannZeta` with `|ρ.im| ≤ T`. -/
noncomputable def zetaZeroFinsetAbs (T : ℝ) : Finset zetaZeroSupport :=
  (MeromorphicOn.divisor_norm_sublevel_finite
    TauCeti.LFunctions.zetaEntireCompletion (|T| + 2)).toFinset.filter fun ρ ↦
      |(ρ : ℂ).im| ≤ T

/-- Weighted count of nontrivial zeros of `riemannZeta` with `0 < ρ.im ≤ T`. -/
noncomputable def zetaZeroCountPos (T : ℝ) : ℕ :=
  ∑ ρ ∈ zetaZeroFinset T,
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat

/-- Weighted count of nontrivial zeros of `riemannZeta` with `|ρ.im| ≤ T`. -/
noncomputable def zetaZeroCountAbs (T : ℝ) : ℕ :=
  ∑ ρ ∈ zetaZeroFinsetAbs T,
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat

private lemma norm_le_abs_im_add_one_of_zetaZeroSupport (ρ : zetaZeroSupport) :
    ‖(ρ : ℂ)‖ ≤ |(ρ : ℂ).im| + 1 := by
  have hre := Set.mem_Ioo.mp
    (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
  have h1 := Complex.norm_le_abs_re_add_abs_im (ρ : ℂ)
  rw [abs_of_pos hre.1] at h1
  linarith

/-- Membership characterization for `zetaZeroFinset T`. -/
@[simp]
theorem mem_zetaZeroFinset_iff {T : ℝ} {ρ : zetaZeroSupport} :
    ρ ∈ zetaZeroFinset T ↔ 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T := by
  classical
  simp only [zetaZeroFinset, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  intro ⟨hpos, hle⟩
  change ‖(ρ : ℂ)‖ ≤ |T| + 2
  have h1 := norm_le_abs_im_add_one_of_zetaZeroSupport ρ
  rw [abs_of_pos hpos] at h1
  have hT : T ≤ |T| := le_abs_self T
  linarith

/-- Membership characterization for `zetaZeroFinsetAbs T`. -/
@[simp]
theorem mem_zetaZeroFinsetAbs_iff {T : ℝ} {ρ : zetaZeroSupport} :
    ρ ∈ zetaZeroFinsetAbs T ↔ |(ρ : ℂ).im| ≤ T := by
  classical
  simp only [zetaZeroFinsetAbs, Finset.mem_filter, Set.Finite.mem_toFinset, and_iff_right_iff_imp]
  intro hle
  change ‖(ρ : ℂ)‖ ≤ |T| + 2
  have h1 := norm_le_abs_im_add_one_of_zetaZeroSupport ρ
  have hT : T ≤ |T| := le_abs_self T
  linarith

/-- Monotonicity of the weighted upper half-plane zero count `zetaZeroCountPos`. -/
theorem zetaZeroCountPos_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCountPos T₁ ≤ zetaZeroCountPos T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [mem_zetaZeroFinset_iff] at hρ ⊢
  exact ⟨hρ.1, hρ.2.trans hT⟩

/-- Complex conjugation involution on `zetaZeroSupport`. -/
noncomputable def conjEquivZetaZeros : zetaZeroSupport ≃ zetaZeroSupport where
  toFun ρ := ⟨conj (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_conj,
      mem_zetaZeroSupport_iff.mp ρ.property, _root_.map_zero]⟩
  invFun ρ := ⟨conj (ρ : ℂ), by
    rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_conj,
      mem_zetaZeroSupport_iff.mp ρ.property, _root_.map_zero]⟩
  left_inv ρ := Subtype.ext (conj_conj _)
  right_inv ρ := Subtype.ext (conj_conj _)

private lemma toNat_divisor_zetaEntireCompletion_conj (ρ : ℂ) :
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (conj ρ)).toNat =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat := by
  have h := TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    |>.divisor_dual_entireCompletion_conj ρ
  rw [TauCeti.LFunctions.riemannZetaData_dual,
    TauCeti.LFunctions.riemannZetaData_entireCompletion] at h
  exact congrArg Int.toNat h

/-- Conjugate symmetry: the total weighted count in `|Im ρ| ≤ T` equals `2 * zetaZeroCountPos T`. -/
theorem zetaZeroCountAbs_eq_two_mul (T : ℝ) :
    zetaZeroCountAbs T = 2 * zetaZeroCountPos T := by
  classical
  let negSet : Finset zetaZeroSupport := (zetaZeroFinset T).map conjEquivZetaZeros.toEmbedding
  have hdisj : Disjoint (zetaZeroFinset T) negSet := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    rw [Finset.mem_map] at h2
    obtain ⟨ρ', hρ', rfl⟩ := h2
    have hp1 := (mem_zetaZeroFinset_iff.mp h1).1
    have hp2 := (mem_zetaZeroFinset_iff.mp hρ').1
    change 0 < (conj (ρ' : ℂ)).im at hp1
    simp only [conj_im] at hp1
    linarith
  have hunion : zetaZeroFinsetAbs T = zetaZeroFinset T ∪ negSet := by
    ext ρ
    rw [Finset.mem_union, mem_zetaZeroFinsetAbs_iff, mem_zetaZeroFinset_iff, Finset.mem_map]
    constructor
    · intro hle
      have hne : (ρ : ℂ).im ≠ 0 := fun him ↦
        TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_im_eq_zero him
          (mem_zetaZeroSupport_iff.mp ρ.property)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right
        refine ⟨conjEquivZetaZeros ρ, ?_, by simp [conjEquivZetaZeros]⟩
        rw [mem_zetaZeroFinset_iff]
        change 0 < (conj (ρ : ℂ)).im ∧ (conj (ρ : ℂ)).im ≤ T
        simp only [conj_im]
        rw [abs_of_neg hneg] at hle
        exact ⟨neg_pos.mpr hneg, hle⟩
      · left
        rw [abs_of_pos hpos] at hle
        exact ⟨hpos, hle⟩
    · rintro (⟨hpos, hle⟩ | ⟨ρ', hρ', rfl⟩)
      · rw [abs_of_pos hpos]; exact hle
      · have h := mem_zetaZeroFinset_iff.mp hρ'
        change |(conj (ρ' : ℂ)).im| ≤ T
        simp only [conj_im, abs_neg, abs_of_pos h.1]
        exact h.2
  have hneg_sum : ∑ ρ ∈ negSet,
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat =
        zetaZeroCountPos T := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    exact toNat_divisor_zetaEntireCompletion_conj (ρ : ℂ)
  rw [zetaZeroCountAbs, hunion, Finset.sum_union hdisj, hneg_sum, ← zetaZeroCountPos, two_mul]

/-! ### Vertical integral estimates on `Re s = 23/20` -/

private lemma summable_rpow_neg_23_div_20 :
    Summable (fun n : ℕ ↦ if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (23 / 20 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine hbase.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs with h
    · rw [Real.rpow_neg (Nat.cast_nonneg n)]
    · positivity

private lemma tsum_rpow_neg_23_div_20_le :
    (∑' n : ℕ, if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0) ≤ 20 / 3 := by
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by split_ifs <;> positivity) fun N ↦ ?_
  rcases le_or_gt N 2 with hN | hN
  · have hzero : ∀ n ∈ Finset.range N, (if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0) = 0 := by
      intro n hn
      have : n < 2 := lt_of_lt_of_le (Finset.mem_range.mp hn) hN
      simp [not_le.mpr this]
    rw [Finset.sum_eq_zero hzero]
    norm_num
  · have hstep : ∀ n : ℕ, 2 ≤ n →
        (n : ℝ) ^ (-(23 / 20 : ℝ)) ≤
          ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-(23 / 20 : ℝ)) := by
      intro n hn
      have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(23 / 20 : ℝ)))
          (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
      have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(23 / 20 : ℝ))) volume
          ((n - 1 : ℕ) : ℝ) (n : ℝ) := hcont.intervalIntegrable
      have hbd := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
      simpa [intervalIntegral.integral_const, hsub] using hbd
    have hsplit : ∑ n ∈ Finset.range N, (if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0) =
        ∑ k ∈ Finset.range (N - 2), ((k + 2 : ℕ) : ℝ) ^ (-(23 / 20 : ℝ)) := by
      have hN2 : N = 2 + (N - 2) := by omega
      conv_lhs => rw [hN2, Finset.sum_range_add]
      have hlow : ∑ n ∈ Finset.range 2, (if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0) = 0 := by
        simp [Finset.sum_range_succ]
      rw [hlow, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [add_comm]
    rw [hsplit]
    have hsum_le : ∑ k ∈ Finset.range (N - 2), ((k + 2 : ℕ) : ℝ) ^ (-(23 / 20 : ℝ)) ≤
        ∑ k ∈ Finset.range (N - 2),
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(23 / 20 : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ by simpa using hstep (k + 2) (by omega)
    have htele : ∑ k ∈ Finset.range (N - 2),
          ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-(23 / 20 : ℝ)) =
        ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(23 / 20 : ℝ)) := by
      have hint : ∀ k < N - 2, IntervalIntegrable
          (fun x : ℝ ↦ x ^ (-(23 / 20 : ℝ))) volume ((k + 1 : ℕ) : ℝ) (((k + 1) + 1 : ℕ) : ℝ) := by
        intro k _
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (((k + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (k + 1)
        rw [Set.uIcc_of_le hle] at hx
        have hpos : (0 : ℝ) < x := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          linarith [hx.1]
        exact (Real.continuousAt_rpow_const x _ (Or.inl hpos.ne')).continuousWithinAt
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun x : ℝ ↦ x ^ (-(23 / 20 : ℝ))) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))
        (n := N - 2) hint
      have hlast : (((N - 2 + 1 : ℕ) : ℝ)) = ((N - 1 : ℕ) : ℝ) := by congr 1; omega
      have hstep_eq : ∀ k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := fun k ↦ by
        push_cast; ring
      simpa [hlast, hstep_eq] using h
    have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((N - 1 : ℕ) : ℝ) := by
      have hle : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
      rw [Set.uIcc_of_le hle]
      simp
    have hval : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(23 / 20 : ℝ)) =
        (((N - 1 : ℕ) : ℝ) ^ (-(3 / 20 : ℝ)) - 1) / (-(3 / 20 : ℝ)) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, hzero_not_mem⟩)]
      norm_num
    have hpos_pow : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (-(3 / 20 : ℝ)) := by positivity
    calc ∑ k ∈ Finset.range (N - 2), ((k + 2 : ℕ) : ℝ) ^ (-(23 / 20 : ℝ))
        ≤ ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(23 / 20 : ℝ)) := hsum_le.trans_eq htele
      _ = (1 - ((N - 1 : ℕ) : ℝ) ^ (-(3 / 20 : ℝ))) * (20 / 3) := by rw [hval]; ring
      _ ≤ 20 / 3 := by nlinarith

private lemma abs_integral_neg_re_logDeriv_riemannZeta_le {U : ℝ} :
    |∫ t in -U..U, -(logDeriv riemannZeta ((23 / 20 : ℝ) + (t : ℂ) * I)).re| ≤ 40 / 3 := by
  let σ₀ : ℝ := 23 / 20
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ,
    if 2 ≤ n then (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) * Real.sin (t * Real.log n) else 0
  let u : ℕ → ℝ := fun n ↦ if 2 ≤ n then vonMangoldt n * (n : ℝ) ^ (-σ₀) else 0
  have hu_sum : Summable u := by
    have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ₀ : ℂ))
      (by dsimp [σ₀]; norm_num)).norm
    refine hL.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · dsimp [u]; split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      · exact le_rfl
    · dsimp [u]
      split_ifs with hn
      · have hn0 : n ≠ 0 := by omega
        rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
        simp [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
      · exact norm_nonneg _
  have hF0_sum : Summable (fun n : ℕ ↦
      if 2 ≤ n then (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) * Real.sin (0 * Real.log n)
      else 0) := by
    simp
  have hderiv : ∀ t : ℝ, HasDerivAt F (-(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re) t := by
    intro t
    have hg : ∀ n : ℕ, ∀ y ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun x : ℝ ↦
            if 2 ≤ n then (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) *
              Real.sin (x * Real.log n) else 0)
          (if 2 ≤ n then vonMangoldt n * (n : ℝ) ^ (-σ₀) * Real.cos (y * Real.log n) else 0) y := by
      intro n y _
      split_ifs with hn
      · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (x * Real.log n))
            (Real.cos (y * Real.log n) * Real.log n) y := by
          simpa using ((hasDerivAt_id' y).mul_const (Real.log (n : ℝ))).sin
        refine (h1.const_mul ((vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀))).congr_deriv ?_
        field_simp [hlog_pos.ne']
      · exact hasDerivAt_const y 0
    have hg' : ∀ n : ℕ, ∀ y ∈ (Set.univ : Set ℝ),
        ‖if 2 ≤ n then vonMangoldt n * (n : ℝ) ^ (-σ₀) * Real.cos (y * Real.log n) else 0‖ ≤
          u n := by
      intro n y _
      dsimp [u]
      split_ifs with hn
      · rw [abs_mul, abs_mul,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₀))]
        exact mul_le_of_le_one_right
          (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
          (Real.abs_cos_le_one _)
      · simp
    have hdt := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_univ isPreconnected_univ
      hg hg' (Set.mem_univ 0) hF0_sum (Set.mem_univ t)
    refine hdt.congr_deriv ?_
    have hsre : 1 < ((σ₀ : ℂ) + (t : ℂ) * I).re := by simp [σ₀]; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsre
    have hsumL := ArithmeticFunction.LSeriesSummable_vonMangoldt hsre
    have hreL : -(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re =
        ∑' n : ℕ, (LSeries.term (fun k ↦ (vonMangoldt k : ℂ)) ((σ₀ : ℂ) + (t : ℂ) * I) n).re := by
      have heq : -(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)) =
          LSeries (fun k ↦ (vonMangoldt k : ℂ)) ((σ₀ : ℂ) + (t : ℂ) * I) := by
        rw [hL, logDeriv_apply, neg_div]
      rw [← Complex.neg_re, heq, LSeries]
      exact Complex.reCLM.map_tsum hsumL
    rw [hreL]
    congr 1; funext n
    split_ifs with hn2
    · exact (re_term_vonMangoldt_eq (by omega)).symm
    · have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · simp [LSeries.term_zero]
      · simp [LSeries.term_of_ne_zero, ArithmeticFunction.vonMangoldt_apply_one]
  have hcont : Continuous (fun t : ℝ ↦ -(logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re) := by
    let γ : ℝ → ℂ := fun t ↦ (σ₀ : ℂ) + (t : ℂ) * I
    have hγ : Continuous γ := by fun_prop
    have hcomp : Continuous (fun t : ℝ ↦ logDeriv riemannZeta (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_logDeriv_riemannZeta_of_one_lt_re (by simp [γ, σ₀]; norm_num)
          |>.continuousAt).comp (hγ.continuousAt)
    exact (Complex.continuous_re.comp hcomp).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -U) (b := U)
    (fun t _ ↦ hderiv t) (hcont.intervalIntegrable (-U) U)
  have hodd : F (-U) = -F U := by
    dsimp [F]
    rw [← tsum_neg]
    congr 1; funext n
    split_ifs <;> simp [Real.sin_neg]
  have hF_bd : |F U| ≤ 20 / 3 := by
    have hnorm_le : ∀ n : ℕ,
        ‖if 2 ≤ n then (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) *
            Real.sin (U * Real.log n) else 0‖ ≤
          if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0 := by
      intro n
      split_ifs with hn
      · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hfrac : vonMangoldt n / Real.log n ≤ 1 :=
          (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (_root_.div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-σ₀))]
        calc (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) * |Real.sin (U * Real.log n)|
            ≤ 1 * (n : ℝ) ^ (-σ₀) * 1 := by
              gcongr; exact Real.abs_sin_le_one _
          _ = (n : ℝ) ^ (-(23 / 20 : ℝ)) := by simp [σ₀]
      · simp
    calc |F U| = ‖F U‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n : ℕ, ‖if 2 ≤ n then (vonMangoldt n / Real.log n) * (n : ℝ) ^ (-σ₀) *
            Real.sin (U * Real.log n) else 0‖ :=
          norm_tsum_le_tsum_norm (summable_rpow_neg_23_div_20.of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) hnorm_le)
      _ ≤ ∑' n : ℕ, if 2 ≤ n then (n : ℝ) ^ (-(23 / 20 : ℝ)) else 0 :=
          (summable_rpow_neg_23_div_20.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            hnorm_le).tsum_le_tsum hnorm_le summable_rpow_neg_23_div_20
      _ ≤ 20 / 3 := tsum_rpow_neg_23_div_20_le
  rw [hftc, hodd, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma integral_re_inv_add_I_eq {a γ U : ℝ} (ha : 0 < a) :
    ∫ t in -U..U, (((a : ℂ) + ((t - γ : ℝ) : ℂ) * I)⁻¹).re =
      Real.arctan ((U - γ) / a) + Real.arctan ((U + γ) / a) := by
  have hre : ∀ t : ℝ, (((a : ℂ) + ((t - γ : ℝ) : ℂ) * I)⁻¹).re = a / (a ^ 2 + (t - γ) ^ 2) := by
    intro t
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [sq]
  simp_rw [hre]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - γ) / a))
      (a / (a ^ 2 + (t - γ) ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - γ) / a) (1 / a) t :=
      ((hasDerivAt_id' t).sub_const γ).div_const a
    refine h1.arctan.congr_deriv ?_
    have hden : a ^ 2 + (t - γ) ^ 2 ≠ 0 := by positivity
    field_simp [ha.ne', hden]
  have hcont : Continuous (fun t : ℝ ↦ a / (a ^ 2 + (t - γ) ^ 2)) :=
    continuous_const.div (by fun_prop) fun t ↦ by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable _ _)]
  have hneg : (-U - γ) / a = -((U + γ) / a) := by ring
  rw [hneg, Real.arctan_neg, sub_neg_eq_add]

private lemma arctan_ge_pi_div_two_sub_inv {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - x⁻¹ ≤ Real.arctan x := by
  have hinv : Real.arctan x = Real.pi / 2 - Real.arctan x⁻¹ := by
    have h := Real.arctan_inv_of_pos hx
    linarith
  have hle : Real.arctan x⁻¹ ≤ x⁻¹ := by
    have h0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
    have hftc : Real.arctan x⁻¹ = ∫ t in (0 : ℝ)..x⁻¹, (1 + t ^ 2)⁻¹ := by
      simp [integral_inv_one_add_sq]
    have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
        ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2)
    rw [hftc]
    have hbd := intervalIntegral.integral_mono_on h0 (hcont.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const fun t _ ↦ inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    simpa using hbd
  linarith

private lemma integral_digamma_half_add_one_le {U : ℝ} (hU : 0 ≤ U) :
    ∫ t in -U..U, ((Complex.digamma (((23 / 20 : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 -
        Real.log Real.pi / 2) ≤
      (U + 63 / 20) * (Real.log ((U + 63 / 20) / (2 * Real.pi)) - 1) + 6 := by
  let c : ℝ := 63 / 20
  have hpt : ∀ t : ℝ,
      (Complex.digamma (((23 / 20 : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 - Real.log Real.pi / 2 ≤
        Real.log ((c + |t|) / (2 * Real.pi)) / 2 := by
    intro t
    set z : ℂ := ((23 / 20 : ℂ) + (t : ℂ) * I) / 2 + 1
    have hzre_eq : z.re = c / 2 := by
      have h23 : ((23 / 20 : ℂ)).re = 23 / 20 := by norm_num
      simp only [z, c, add_re, div_ofNat_re, h23, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_zero, add_zero, one_re]
      norm_num
    have hzim_eq : z.im = t / 2 := by
      have h23 : ((23 / 20 : ℂ)).im = 0 := by norm_num
      simp only [z, add_im, div_ofNat_im, h23, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero, zero_add, one_im]
    have hzre : (1 / 2 : ℝ) ≤ z.re := by rw [hzre_eq]; dsimp [c]; norm_num
    have hznorm1 : 1 ≤ ‖z‖ := by
      have h := Complex.re_le_norm z
      rw [hzre_eq] at h
      dsimp [c] at h
      linarith
    have hdig := re_digamma_le_log_norm_of_half_le_re hzre hznorm1
    have hnorm_le : ‖z‖ ≤ (c + |t|) / 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im z
      rw [hzre_eq, hzim_eq, abs_of_pos (by dsimp [c]; norm_num), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith
    have hlog_le : Real.log ‖z‖ ≤ Real.log ((c + |t|) / 2) :=
      Real.log_le_log (by linarith) hnorm_le
    have hdiv : Real.log ((c + |t|) / 2) - Real.log Real.pi =
        Real.log ((c + |t|) / (2 * Real.pi)) := by
      rw [← Real.log_div (by dsimp [c]; positivity) Real.pi_pos.ne', div_div]
    linarith
  have hcont_lhs : Continuous (fun t : ℝ ↦
      (Complex.digamma (((23 / 20 : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 -
        Real.log Real.pi / 2) := by
    let γ : ℝ → ℂ := fun t ↦ ((23 / 20 : ℂ) + (t : ℂ) * I) / 2 + 1
    have hγ : Continuous γ := by fun_prop
    have hcomp : Continuous (fun t : ℝ ↦ Complex.digamma (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hre : 0 < (γ t).re := by
          have h23 : ((23 / 20 : ℂ)).re = 23 / 20 := by norm_num
          simp [γ, h23]; norm_num
        exact (Complex.analyticOnNhd_digamma_re_pos _ hre).continuousAt.comp hγ.continuousAt
    exact ((Complex.continuous_re.comp hcomp).div_const 2).sub continuous_const
  have hcont_rhs : Continuous (fun t : ℝ ↦ Real.log ((c + |t|) / (2 * Real.pi)) / 2) :=
    (((continuous_const.add continuous_abs).div_const _).log
      (fun t ↦ ne_of_gt (_root_.div_pos (by dsimp [c]; positivity) (by positivity)))).div_const 2
  have hmono := intervalIntegral.integral_mono_on (by linarith : -U ≤ U)
    (hcont_lhs.intervalIntegrable (μ := volume) _ _)
    (hcont_rhs.intervalIntegrable (μ := volume) _ _) fun t _ ↦ hpt t
  have heven : ∫ t in -U..U, Real.log ((c + |t|) / (2 * Real.pi)) / 2 =
      ∫ t in (0 : ℝ)..U, Real.log ((c + t) / (2 * Real.pi)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_rhs.intervalIntegrable (-U) 0) (hcont_rhs.intervalIntegrable 0 U)]
    have hneg : ∫ t in -U..0, Real.log ((c + |t|) / (2 * Real.pi)) / 2 =
        ∫ t in (0 : ℝ)..U, Real.log ((c + |t|) / (2 * Real.pi)) / 2 := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ ↦ Real.log ((c + |t|) / (2 * Real.pi)) / 2) (a := 0) (b := U)
      simpa [abs_neg] using hcomp.symm
    rw [hneg, ← two_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hU] at ht
    rw [abs_of_nonneg ht.1]
    ring
  have hftc : ∫ t in (0 : ℝ)..U, Real.log ((c + t) / (2 * Real.pi)) =
      (U + c) * (Real.log ((U + c) / (2 * Real.pi)) - 1) -
        c * (Real.log (c / (2 * Real.pi)) - 1) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) U,
        HasDerivAt (fun x : ℝ ↦ (c + x) * (Real.log ((c + x) / (2 * Real.pi)) - 1))
          (Real.log ((c + t) / (2 * Real.pi))) t := by
      intro t ht
      rw [Set.uIcc_of_le hU] at ht
      have hpos : 0 < c + t := by dsimp [c]; linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ ↦ c + x) 1 t := (hasDerivAt_id' t).const_add c
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log ((c + x) / (2 * Real.pi)) - 1)
          ((c + t)⁻¹) t := by
        have hq : HasDerivAt (fun x : ℝ ↦ (c + x) / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
          h1.div_const (2 * Real.pi)
        refine ((hq.log (ne_of_gt (_root_.div_pos hpos (by positivity)))).sub_const 1).congr_deriv
          ?_
        field_simp [hpos.ne', Real.pi_pos.ne']
      refine (h1.mul h2).congr_deriv ?_
      field_simp [hpos.ne']
      ring
    have hcont2 : ContinuousOn (fun t : ℝ ↦ Real.log ((c + t) / (2 * Real.pi))) (Set.uIcc 0 U) :=
      fun t ht ↦ by
        rw [Set.uIcc_of_le hU] at ht
        have hpos : 0 < c + t := by dsimp [c]; linarith [ht.1]
        exact (((continuousAt_const.add continuousAt_id).div_const _).log
          (ne_of_gt (_root_.div_pos hpos (by positivity)))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont2.intervalIntegrable)]
    ring_nf
  have hconst_bd : -c * (Real.log (c / (2 * Real.pi)) - 1) ≤ 6 := by
    have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
    have hratio : 1 / 2 ≤ c / (2 * Real.pi) := by
      dsimp [c]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have hlog_ge : -0.7 ≤ Real.log (c / (2 * Real.pi)) := by
      have hlog2 := Real.log_two_lt_d9
      have hle : Real.log (1 / 2 : ℝ) ≤ Real.log (c / (2 * Real.pi)) :=
        Real.log_le_log (by norm_num) hratio
      rw [one_div, Real.log_inv] at hle
      linarith
    dsimp [c] at hlog_ge ⊢
    nlinarith
  linarith

private lemma re_logDeriv_zetaEntireCompletion_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re =
      ∑' ρ : zetaZeroSupport,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          ((s - (ρ : ℂ))⁻¹).re := by
  have hξ_ne : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have hre :=
    TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation.re_logDeriv_entireCompletion_eq_tsum
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
      (by
        rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]
        exact TauCeti.LFunctions.orderLE_zetaEntireCompletion)
      (fun z hz ↦ by
        rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]
        exact TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hz)
      (by
        rw [TauCeti.LFunctions.riemannZetaData_entireCompletion]
        exact hξ_ne)
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at hre
  simp_rw [one_div] at hre
  exact hre

/-- **Explicit upper bound on the zero-counting function `N^+(T)`**: for every `T ≥ 1`, letting
`W = T + 38.15`, the weighted count of nontrivial zeros of `riemannZeta` with `0 < Im ρ ≤ T`
satisfies
$$N^+(T) \le \frac{W \left(\log\frac{W}{2\pi} - 1\right) + 23}{6.15}.$$ -/
theorem zetaZeroCountPos_le {T : ℝ} (hT : 1 ≤ T) :
    (zetaZeroCountPos T : ℝ) ≤
      ((T + 38.15) * (Real.log ((T + 38.15) / (2 * Real.pi)) - 1) + 23) / 6.15 := by
  let σ₀ : ℝ := 23 / 20
  let U : ℝ := T + 35
  have hU_nonneg : 0 ≤ U := by dsimp [U]; linarith
  have hU_le : -U ≤ U := by linarith
  let F : Finset zetaZeroSupport := zetaZeroFinsetAbs T
  -- Step 1: Lower bound on the integral of `(logDeriv ξ (σ₀ + i t)).re` over `[-U, U]`.
  have hxi_ge : ∀ t : ℝ,
      ∑ ρ ∈ F,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re ≤
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ₀ : ℂ) + (t : ℂ) * I)).re := by
    intro t
    have hsre : 1 < ((σ₀ : ℂ) + (t : ℂ) * I).re := by simp [σ₀]; norm_num
    rw [re_logDeriv_zetaEntireCompletion_eq_tsum hsre]
    refine (summable_zetaZeroMult_mul_re_inv_sub hsre).sum_le_tsum F fun ρ _ ↦ ?_
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hre_pos : 0 < (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re := by
      rw [Complex.inv_re]
      refine _root_.div_pos (by simp [σ₀]; linarith) (Complex.normSq_pos.mpr fun h0 ↦ ?_)
      have := congrArg Complex.re h0; simp [σ₀] at this; linarith
    exact mul_nonneg (Nat.cast_nonneg _) hre_pos.le
  have hcont_xi : Continuous (fun t : ℝ ↦
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ₀ : ℂ) + (t : ℂ) * I)).re) := by
    let γ : ℝ → ℂ := fun t ↦ (σ₀ : ℂ) + (t : ℂ) * I
    have hγ : Continuous γ := by fun_prop
    have hcomp : Continuous (fun t : ℝ ↦
        logDeriv TauCeti.LFunctions.zetaEntireCompletion (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hsre : 1 < (γ t).re := by simp [γ, σ₀]; norm_num
        have hne := TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hsre.le
        have hana := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt (γ t)
        exact (hana.deriv.div hana hne).differentiableAt.continuousAt.comp (hγ.continuousAt)
    exact Complex.continuous_re.comp hcomp
  have hcont_term : ∀ ρ ∈ F, Continuous (fun t : ℝ ↦
      ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
        (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re) := by
    intro ρ _
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hne : ∀ t : ℝ, (σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ) ≠ 0 := fun t h0 ↦ by
      have := congrArg Complex.re h0; simp [σ₀] at this; linarith
    exact continuous_const.mul (Complex.continuous_re.comp
      ((by fun_prop : Continuous fun t : ℝ ↦ (σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ)).inv₀ hne))
  have hint_lower : (zetaZeroCountAbs T : ℝ) * 3.075 ≤
      ∫ t in -U..U,
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ₀ : ℂ) + (t : ℂ) * I)).re := by
    have hsum_int : ∫ t in -U..U, ∑ ρ ∈ F,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re =
      ∑ ρ ∈ F,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          ∫ t in -U..U, (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re := by
      rw [intervalIntegral.integral_finsetSum fun ρ hρ ↦ (hcont_term ρ hρ).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _
    have hint_sum : IntervalIntegrable (fun t : ℝ ↦ ∑ ρ ∈ F,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re) volume (-U) U := by
      convert IntervalIntegrable.sum (μ := volume) F fun ρ hρ ↦
        (hcont_term ρ hρ).intervalIntegrable (-U) U using 1
      funext t; simp [Finset.sum_apply]
    have hmono := intervalIntegral.integral_mono_on hU_le hint_sum
      (hcont_xi.intervalIntegrable _ _) fun t _ ↦ hxi_ge t
    rw [hsum_int] at hmono
    refine le_trans ?_ hmono
    rw [zetaZeroCountAbs, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hρ_re := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hρ_im : |(ρ : ℂ).im| ≤ T := mem_zetaZeroFinsetAbs_iff.mp hρ
    have ha_pos : 0 < σ₀ - (ρ : ℂ).re := by dsimp [σ₀]; linarith
    have ha_le : σ₀ - (ρ : ℂ).re ≤ σ₀ := by linarith
    have heq : (fun t : ℝ ↦ (((σ₀ : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹).re) =
        fun t : ℝ ↦ ((((σ₀ - (ρ : ℂ).re : ℝ) : ℂ) + ((t - (ρ : ℂ).im : ℝ) : ℂ) * I)⁻¹).re := by
      funext t; congr 2; apply Complex.ext <;> simp
    rw [heq, integral_re_inv_add_I_eq ha_pos]
    have h1 : 35 / σ₀ ≤ (U - (ρ : ℂ).im) / (σ₀ - (ρ : ℂ).re) := by
      have hnum : 35 ≤ U - (ρ : ℂ).im := by dsimp [U]; linarith [(le_abs_self _).trans hρ_im]
      exact div_le_div₀ (by linarith) hnum ha_pos ha_le
    have h2 : 35 / σ₀ ≤ (U + (ρ : ℂ).im) / (σ₀ - (ρ : ℂ).re) := by
      have hnum : 35 ≤ U + (ρ : ℂ).im := by dsimp [U]; linarith [(neg_le_abs _).trans hρ_im]
      exact div_le_div₀ (by linarith) hnum ha_pos ha_le
    have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
    have harctan : 3.075 / 2 ≤ Real.arctan (35 / σ₀) := by
      have hge := arctan_ge_pi_div_two_sub_inv (x := 35 / σ₀) (by dsimp [σ₀]; norm_num)
      dsimp [σ₀] at hge ⊢
      linarith
    have hmono1 := Real.arctan_mono h1
    have hmono2 := Real.arctan_mono h2
    have hsum_arc : 3.075 ≤
        Real.arctan ((U - (ρ : ℂ).im) / (σ₀ - (ρ : ℂ).re)) +
          Real.arctan ((U + (ρ : ℂ).im) / (σ₀ - (ρ : ℂ).re)) := by linarith
    exact mul_le_mul_of_nonneg_left hsum_arc (Nat.cast_nonneg _)
  -- Step 2: Upper bound on the integral via Hadamard identity + digamma shift `+ 1`.
  have hident : ∀ t : ℝ,
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ₀ : ℂ) + (t : ℂ) * I)).re =
        (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re +
          ((((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹).re +
          ((Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 -
            Real.log Real.pi / 2) := by
    intro t
    set s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    have hsre : 1 < s.re := by simp [s, σ₀]; norm_num
    have hhad := neg_re_logDeriv_riemannZeta_eq hsre
    rw [← re_logDeriv_zetaEntireCompletion_eq_tsum hsre] at hhad
    have hshift : Complex.digamma (s / 2 + 1) = Complex.digamma (s / 2) + (s / 2)⁻¹ := by
      rw [Complex.digamma_apply_add_one]
      intro m hm
      have hre := congrArg Complex.re hm
      simp only [div_ofNat_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hshift_re : (Complex.digamma (s / 2 + 1)).re / 2 =
        (Complex.digamma (s / 2)).re / 2 + (s⁻¹).re := by
      have h2s : ((s / 2)⁻¹).re = 2 * (s⁻¹).re := by
        rw [inv_div, div_eq_mul_inv]; simp
      rw [hshift, add_re, h2s]
      ring
    have hs_sub : s - 1 = ((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      dsimp [s]; push_cast; ring
    rw [← hs_sub, hshift_re]
    linarith
  have hcont_zeta : Continuous (fun t : ℝ ↦
      (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re) := by
    let γ : ℝ → ℂ := fun t ↦ (σ₀ : ℂ) + (t : ℂ) * I
    have hγ : Continuous γ := by fun_prop
    have hcomp : Continuous (fun t : ℝ ↦ logDeriv riemannZeta (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_logDeriv_riemannZeta_of_one_lt_re (by simp [γ, σ₀]; norm_num)
          |>.continuousAt).comp (hγ.continuousAt)
    exact Complex.continuous_re.comp hcomp
  have hcont_pole : Continuous (fun t : ℝ ↦ ((((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹).re) := by
    have hlin : Continuous (fun t : ℝ ↦ ((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I) := by fun_prop
    refine Complex.continuous_re.comp (hlin.inv₀ fun t h0 ↦ ?_)
    have := congrArg Complex.re h0; simp [σ₀] at this; norm_num at this
  have hcont_dig : Continuous (fun t : ℝ ↦
      (Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 - Real.log Real.pi / 2) := by
    let γ : ℝ → ℂ := fun t ↦ ((σ₀ : ℂ) + (t : ℂ) * I) / 2 + 1
    have hγ : Continuous γ := by fun_prop
    have hcomp : Continuous (fun t : ℝ ↦ Complex.digamma (γ t)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (Complex.analyticOnNhd_digamma_re_pos _ (by simp [γ, σ₀]; norm_num)).continuousAt.comp
          hγ.continuousAt
    exact ((Complex.continuous_re.comp hcomp).div_const 2).sub continuous_const
  have hsplit : ∫ t in -U..U,
        (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((σ₀ : ℂ) + (t : ℂ) * I)).re =
      (∫ t in -U..U, (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re) +
        (∫ t in -U..U, ((((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹).re) +
        (∫ t in -U..U, ((Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 -
          Real.log Real.pi / 2)) := by
    simp_rw [hident]
    have h1 := intervalIntegral.integral_add
      ((hcont_zeta.add hcont_pole).intervalIntegrable (μ := volume) (-U) U)
      (hcont_dig.intervalIntegrable (μ := volume) (-U) U)
    have h2 := intervalIntegral.integral_add
      (hcont_zeta.intervalIntegrable (μ := volume) (-U) U)
      (hcont_pole.intervalIntegrable (μ := volume) (-U) U)
    simp only [Pi.add_apply] at h1
    rw [h1, h2]
  have hzeta_ub : ∫ t in -U..U, (logDeriv riemannZeta ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤ 40 / 3 := by
    have h := abs_integral_neg_re_logDeriv_riemannZeta_le (U := U)
    rw [intervalIntegral.integral_neg, abs_neg] at h
    exact (le_abs_self _).trans h
  have hpole_ub : ∫ t in -U..U, ((((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹).re ≤ Real.pi := by
    have h := integral_re_inv_add_I_eq (a := σ₀ - 1) (γ := 0) (U := U) (by dsimp [σ₀]; norm_num)
    simp only [sub_zero, add_zero] at h
    rw [h]
    have hlt := Real.arctan_lt_pi_div_two (U / (σ₀ - 1))
    linarith
  have hdig_ub : ∫ t in -U..U, ((Complex.digamma (((σ₀ : ℂ) + (t : ℂ) * I) / 2 + 1)).re / 2 -
        Real.log Real.pi / 2) ≤
      (T + 38.15) * (Real.log ((T + 38.15) / (2 * Real.pi)) - 1) + 6 := by
    have h := integral_digamma_half_add_one_le hU_nonneg
    have hW : U + 63 / 20 = T + 38.15 := by dsimp [U]; ring
    have h23 : (σ₀ : ℂ) = (23 / 20 : ℂ) := by dsimp [σ₀]; norm_num
    rw [hW] at h
    simpa [h23] using h
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hcnt : (zetaZeroCountAbs T : ℝ) = 2 * (zetaZeroCountPos T : ℝ) := by
    exact_mod_cast zetaZeroCountAbs_eq_two_mul T
  rw [hsplit] at hint_lower
  rw [hcnt] at hint_lower
  rw [le_div_iff₀ (by norm_num)]
  linarith

end Nat.ExplicitPrimeAbundancy
