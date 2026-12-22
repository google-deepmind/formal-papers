/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import TauCeti.Analysis.Complex.BorelCaratheodory
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.DivisorFactorization
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Liouville
public import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Genus-one Hadamard factorization for entire functions of order at most one

This module proves the genus-one Hadamard product factorization and logarithmic-derivative
partial-fraction expansion for any entire function `f : ℂ → ℂ` satisfying `TauCeti.OrderLE f 1`
and `f 0 ≠ 0`:

* `TauCeti.canonicalProd`: the canonical product `∏' ρ, E₁(z / ρ) ^ m(ρ)` where
  `E₁(w) = Complex.weierstrassFactor 1 w = (1 - w) * exp w`.
* `TauCeti.summable_analyticOrderNatAt_div_norm_rpow`: `∑' ρ, m(ρ) / ‖ρ‖ ^ α < ∞` for all `α > 1`.
* `TauCeti.hadamard_factorization_orderLE_one`:
  `f z = f 0 * exp (logDeriv f 0 * z) * canonicalProd (analyticOrderNatAt f) z`.
* `TauCeti.logDeriv_eq_hadamard_tsum`:
  `logDeriv f z = logDeriv f 0 + ∑' ρ, m(ρ) * ((z - ρ)⁻¹ + ρ⁻¹)` whenever `f z ≠ 0`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology Bornology Asymptotics

namespace TauCeti

/-! ### 1. Zero-counting and reciprocal-power summability from `OrderLE f 1` -/

/-- The genus-one canonical product associated with a multiplicity function `m : ℂ → ℕ`. -/
def canonicalProd (m : ℂ → ℕ) (z : ℂ) : ℂ :=
  ∏' ρ : ℂ, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ

theorem canonicalProd_def (m : ℂ → ℕ) (z : ℂ) :
    canonicalProd m z = ∏' ρ : ℂ, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ := by rfl

@[simp]
theorem canonicalProd_zero (m : ℂ → ℕ) : canonicalProd m 0 = 1 := by
  simp [canonicalProd_def]

/-- For an entire function with `f 0 ≠ 0`, `analyticOrderAt f z ≠ ⊤` everywhere. -/
private theorem analyticOrderAt_ne_top_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨0, mem_univ 0, hf0⟩ (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq] at hm
  intro h
  exact hm (by simp [h])

/-- For an entire function with `f 0 ≠ 0`, `analyticOrderNatAt f z ≠ 0 ↔ f z = 0`. -/
private theorem analyticOrderNatAt_ne_zero_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (z : ℂ) : analyticOrderNatAt f z ≠ 0 ↔ f z = 0 := by
  have hne := analyticOrderAt_ne_top_of_ne_zero hf hf0 z
  have h0 : analyticOrderNatAt f z = 0 ↔ analyticOrderAt f z = 0 := by
    unfold analyticOrderNatAt
    lift analyticOrderAt f z to ℕ using hne with n
    simp
  rw [ne_eq, h0, (hf.analyticAt z).analyticOrderAt_eq_zero, not_not]

/-- A global exponential bound for an entire function of order at most `1`. -/
private theorem exists_global_exp_bound_of_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (‖z‖ ^ p) := by
  have hO := hord.isBigO hp
  obtain ⟨C₀, hC₀, hbound⟩ := hO.exists_pos
  obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hbound.bound
  have hcpct : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcpct.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max 1 (max C₀ M), le_max_left _ _, fun z ↦ ?_⟩
  by_cases hz : R ≤ ‖z‖
  · have h1 := hR hz
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₀ M).trans (le_max_right 1 _)) (Real.exp_pos _).le)
  · have hzb : z ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have h1 := hM z hzb
    have hexp : 1 ≤ Real.exp (‖z‖ ^ p) := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) p)
    calc ‖f z‖ ≤ M := h1
      _ ≤ max 1 (max C₀ M) := (le_max_right C₀ M).trans (le_max_right 1 _)
      _ ≤ max 1 (max C₀ M) * Real.exp (‖z‖ ^ p) :=
        le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) hexp

/-- Jensen zero-count upper bound: for `p > 1`, the total zero multiplicity of `f` in
`closedBall 0 r` is bounded by `A + B * r ^ p` for all `r > 0`. -/
private theorem exists_divisor_closedBall_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) {p : ℝ} (hp : 1 < p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ r : ℝ, 0 < r →
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u : ℤ) : ℝ) ≤ A + B * r ^ p := by
  obtain ⟨C, hC1, hC⟩ := exists_global_exp_bound_of_orderLE_one hf hord hp
  have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A := max 0 (Real.log (C / ‖f 0‖) / Real.log 2)
  let B := (2 : ℝ) ^ p / Real.log 2
  refine ⟨A, B, le_max_left _ _, by positivity, fun r hr ↦ ?_⟩
  let M := C * Real.exp ((2 * r) ^ p)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ Real.exp ((2 * r) ^ p) := Real.one_le_exp (by positivity)
    nlinarith
  have hj := AnalyticOnNhd.sum_divisor_le (c := (0 : ℂ)) (r := r) (R := 2 * r) (M := M)
    (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith)
    hM1 (fun z _ ↦ hf.analyticAt z) hf0
    (fun z hz ↦ by
      rw [abs_of_pos (by linarith : 0 < 2 * r), mem_sphere, dist_zero_right] at hz
      simpa [M, hz] using hC z)
  rw [abs_of_pos hr, mul_div_cancel_right₀ 2 hr.ne'] at hj
  have hlogM : Real.log (M / ‖f 0‖) = Real.log (C / ‖f 0‖) + (2 * r) ^ p := by
    have hC0 : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC1
    rw [show M / ‖f 0‖ = (C / ‖f 0‖) * Real.exp ((2 * r) ^ p) by dsimp [M]; ring,
      Real.log_mul (div_pos hC0 hf0_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlogM, add_div, Real.mul_rpow zero_le_two hr.le, mul_div_right_comm] at hj
  have hA : Real.log (C / ‖f 0‖) / Real.log 2 ≤ A := le_max_right _ _
  calc ((∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 r) u : ℤ) : ℝ)
      ≤ Real.log (C / ‖f 0‖) / Real.log 2 + (2 : ℝ) ^ p / Real.log 2 * r ^ p := hj
    _ ≤ A + B * r ^ p := by dsimp [B]; linarith

/-- Zeros of `f` are bounded away from `0` when `f 0 ≠ 0`. -/
private theorem exists_norm_ge_of_analyticOrderNatAt_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℂ, analyticOrderNatAt f ρ ≠ 0 → r₀ ≤ ‖ρ‖ := by
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 :=
    hf.continuous.continuousAt.eventually_ne hf0
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hne
  refine ⟨r₀, hr₀, fun ρ hρ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : dist ρ 0 < r₀ := by simpa [dist_zero_right] using hlt
  exact hball hmem ((analyticOrderNatAt_ne_zero_iff hf hf0 ρ).mp hρ)

/-- The finite set of zeros of `f` in `closedBall 0 R`. -/
private theorem finite_zeros_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ) :
    {ρ : ℂ | analyticOrderNatAt f ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite := by
  have han : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  have hfin := MeromorphicOn.divisor_norm_sublevel_finite f R
  refine (hfin.image (Subtype.val : (MeromorphicOn.divisor f univ).support → ℂ)).subset ?_
  intro ρ ⟨hρ, hnorm⟩
  have hmem : ρ ∈ (MeromorphicOn.divisor f univ).support := by
    rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
      (hf.analyticAt ρ) (mem_univ ρ)]
    exact Nat.cast_ne_zero.mpr hρ
  exact ⟨⟨ρ, hmem⟩, hnorm, rfl⟩

/-- Sum of `analyticOrderNatAt f ρ` over any finite subset of `closedBall 0 R` is bounded by the
divisor count on `closedBall 0 R`. -/
private theorem sum_analyticOrderNatAt_le_divisor_closedBall {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {R : ℝ} (s : Finset ℂ) (hs : ∀ ρ ∈ s, ‖ρ‖ ≤ R) :
    (∑ ρ ∈ s, (analyticOrderNatAt f ρ : ℝ)) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f (closedBall 0 R) u : ℤ) : ℝ) := by
  classical
  have han : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  let S₀ : Set (MeromorphicOn.divisor f univ).support :=
    {ρ | (ρ : ℂ) ∈ s}
  have hsub := han.tsum_divisor_subtype_le_sum_closedBall S₀ (fun ρ hρ ↦ hs ρ hρ)
  have hfinS₀ : S₀.Finite :=
    (MeromorphicOn.divisor_norm_sublevel_finite f R).subset fun ρ hρ ↦ hs ρ hρ
  let s' : Finset ℂ := s.filter (fun ρ ↦ analyticOrderNatAt f ρ ≠ 0)
  have hsum_eq : ∑ ρ ∈ s, (analyticOrderNatAt f ρ : ℝ) =
      ∑' ρ : S₀, (MeromorphicOn.divisor f univ ρ.val : ℝ) := by
    have h1 : ∑ ρ ∈ s, (analyticOrderNatAt f ρ : ℝ) = ∑ ρ ∈ s', (analyticOrderNatAt f ρ : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      by_cases h : analyticOrderNatAt f ρ = 0 <;> simp [h]
    rw [h1]
    let e : S₀ ≃ s' :=
      { toFun := fun ρ ↦ ⟨ρ.val.val, Finset.mem_filter.mpr ⟨ρ.property, by
          have hm := ρ.val.property
          rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
            (hf.analyticAt ρ.val.val) (mem_univ _)] at hm
          exact Nat.cast_ne_zero.mp hm⟩⟩
        invFun := fun ρ ↦ ⟨⟨ρ.val, by
          rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
            (hf.analyticAt ρ.val) (mem_univ _)]
          exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp ρ.property).2⟩,
          (Finset.mem_filter.mp ρ.property).1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort s']
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt ρ.val)
      (mem_univ _), Int.cast_natCast]
  linarith

/-- **Exponent of convergence for order `≤ 1`**: `∑' ρ, m(ρ) / ‖ρ‖ ^ α` converges for every
`α > 1`. -/
theorem summable_analyticOrderNatAt_div_norm_rpow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) {α : ℝ} (hα : 1 < α) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α) := by
  classical
  obtain ⟨r₀, hr₀, hge⟩ := exists_norm_ge_of_analyticOrderNatAt_ne_zero hf hf0
  set p := (1 + α) / 2
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hpα : p < α := by dsimp [p]; linarith
  obtain ⟨A, B, hA0, hB0, hJ⟩ := exists_divisor_closedBall_le hf hord hf0 hp1
  have hα0 : 0 < α := by linarith
  -- Bound finite sums by a geometric dyadic series starting at `r₀`.
  let q : ℝ := (2 : ℝ) ^ (p - α)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let q' : ℝ := (2 : ℝ) ^ (-α)
  have hq'0 : 0 ≤ q' := by positivity
  have hq'1 : q' < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let M : ℝ := (A / r₀ ^ α) * (1 - q')⁻¹ + (B * (2 * r₀) ^ p / r₀ ^ α) * (1 - q)⁻¹
  refine summable_of_sum_le (c := M) (fun ρ ↦ by positivity) fun s ↦ ?_
  -- Only nonzero-multiplicity points contribute, and each has `r₀ ≤ ‖ρ‖`.
  let s' := s.filter (fun ρ ↦ analyticOrderNatAt f ρ ≠ 0)
  have hfilter : ∑ ρ ∈ s, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α =
      ∑ ρ ∈ s', (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    by_cases h : analyticOrderNatAt f ρ = 0 <;> simp [h]
  rw [hfilter]
  -- Pick `N` so every `ρ ∈ s'` has `‖ρ‖ < 2^N * r₀`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ρ ∈ s', ‖ρ‖ < (2 : ℝ) ^ N * r₀ := by
    by_cases hs' : s'.Nonempty
    · obtain ⟨ρm, _, hmax⟩ := s'.exists_max_image (fun ρ ↦ ‖ρ‖) hs'
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖ρm‖ / r₀) one_lt_two
      refine ⟨N, fun ρ hρ ↦ ?_⟩
      exact (div_lt_iff₀ hr₀).mp ((div_le_div_of_nonneg_right (hmax ρ hρ) hr₀.le).trans_lt hN)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      exact ⟨0, fun ρ hρ ↦ by simp [hs'] at hρ⟩
  -- Partition `s'` into dyadic shells `k ∈ range N`: `2^k * r₀ ≤ ‖ρ‖ < 2^(k+1) * r₀`.
  let shell (k : ℕ) : Finset ℂ :=
    s'.filter (fun ρ ↦ (2 : ℝ) ^ k * r₀ ≤ ‖ρ‖ ∧ ‖ρ‖ < (2 : ℝ) ^ (k + 1) * r₀)
  have hcover : ∀ ρ ∈ s', ∃ k ∈ Finset.range N, ρ ∈ shell k := by
    intro ρ hρ
    have hρ_lo : r₀ ≤ ‖ρ‖ := hge ρ (Finset.mem_filter.mp hρ).2
    have hρ_hi : ‖ρ‖ < (2 : ℝ) ^ N * r₀ := hN ρ hρ
    have h1 : 1 ≤ ‖ρ‖ / r₀ := (one_le_div hr₀).mpr hρ_lo
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let k := Nat.floor (Real.log (‖ρ‖ / r₀) / Real.log 2)
    have hlog_nn : 0 ≤ Real.log (‖ρ‖ / r₀) / Real.log 2 :=
      div_nonneg (Real.log_nonneg h1) hlog2.le
    have hk_le : (k : ℝ) ≤ Real.log (‖ρ‖ / r₀) / Real.log 2 := Nat.floor_le hlog_nn
    have hk_lt : Real.log (‖ρ‖ / r₀) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2k_le : (2 : ℝ) ^ k ≤ ‖ρ‖ / r₀ := by
      have hmul : (k : ℝ) * Real.log 2 ≤ Real.log (‖ρ‖ / r₀) := (le_div_iff₀ hlog2).mp hk_le
      calc (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm]
        _ ≤ Real.exp (Real.log (‖ρ‖ / r₀)) := Real.exp_le_exp.mpr hmul
        _ = ‖ρ‖ / r₀ := Real.exp_log (by positivity)
    have h2k_lt : ‖ρ‖ / r₀ < (2 : ℝ) ^ (k + 1) := by
      have hmul : Real.log (‖ρ‖ / r₀) < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk_lt
      calc ‖ρ‖ / r₀ = Real.exp (Real.log (‖ρ‖ / r₀)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp (((k : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hmul
        _ = (2 : ℝ) ^ (k + 1) := by
            rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
              Real.rpow_def_of_pos zero_lt_two, mul_comm]
    have hkN : k < N := by
      by_contra hgeN
      push Not at hgeN
      have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ one_le_two hgeN
      have := hpow.trans h2k_le
      rw [le_div_iff₀ hr₀] at this
      linarith
    refine ⟨k, Finset.mem_range.mpr hkN, Finset.mem_filter.mpr ⟨hρ, ?_, ?_⟩⟩
    · exact (le_div_iff₀ hr₀).mp h2k_le
    · exact (div_lt_iff₀ hr₀).mp h2k_lt
  have hsub_biUnion : s' ⊆ (Finset.range N).biUnion shell := by
    intro ρ hρ
    obtain ⟨k, hk, hmem⟩ := hcover ρ hρ
    exact Finset.mem_biUnion.mpr ⟨k, hk, hmem⟩
  have hdisj_shell : Set.PairwiseDisjoint (↑(Finset.range N)) shell := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hlt
      nlinarith
    · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two hgt
      nlinarith
  have hstep1 : ∑ ρ ∈ s', (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α ≤
      ∑ k ∈ Finset.range N, ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α := by
    calc ∑ ρ ∈ s', (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α
        ≤ ∑ ρ ∈ (Finset.range N).biUnion shell, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ Finset.range N, ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α :=
          Finset.sum_biUnion hdisj_shell
  have hshell_le (k : ℕ) :
      ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α ≤
        (A / r₀ ^ α) * q' ^ k + (B * (2 * r₀) ^ p / r₀ ^ α) * q ^ k := by
    have hdenom_pos : 0 < ((2 : ℝ) ^ k * r₀) ^ α := by positivity
    have h1 : ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α ≤
        (∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ)) / ((2 : ℝ) ^ k * r₀) ^ α := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have hlo := (Finset.mem_filter.mp hρ).2.1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdenom_pos
        (Real.rpow_le_rpow (by positivity) hlo hα0.le)
    have h2 : ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) ≤
        A + B * ((2 : ℝ) ^ (k + 1) * r₀) ^ p :=
      (sum_analyticOrderNatAt_le_divisor_closedBall hf (shell k)
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2.2.le)).trans
        (hJ ((2 : ℝ) ^ (k + 1) * r₀) (by positivity))
    have h3 := h1.trans (div_le_div_of_nonneg_right h2 hdenom_pos.le)
    have hq'k : (((2 : ℝ) ^ k * r₀) ^ α)⁻¹ = (r₀ ^ α)⁻¹ * q' ^ k := by
      rw [Real.mul_rpow (by positivity) hr₀.le, mul_inv, mul_comm,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
      congr 1
      dsimp [q']
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hqk : ((2 : ℝ) ^ (k + 1) * r₀) ^ p / ((2 : ℝ) ^ k * r₀) ^ α =
        ((2 * r₀) ^ p / r₀ ^ α) * q ^ k := by
      have hnum : ((2 : ℝ) ^ (k + 1) * r₀) ^ p = (2 : ℝ) ^ (k * p) * (2 * r₀) ^ p := by
        rw [show (2 : ℝ) ^ (k + 1) * r₀ = (2 : ℝ) ^ k * (2 * r₀) by rw [pow_succ]; ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two]
      have hden : ((2 : ℝ) ^ k * r₀) ^ α = (2 : ℝ) ^ (k * α) * r₀ ^ α := by
        rw [Real.mul_rpow (by positivity) hr₀.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two]
      rw [hnum, hden, mul_div_mul_comm, ← Real.rpow_sub zero_lt_two]
      rw [show (k : ℝ) * p - (k : ℝ) * α = (p - α) * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast, mul_comm]
    calc ∑ ρ ∈ shell k, (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α
        ≤ (A + B * ((2 : ℝ) ^ (k + 1) * r₀) ^ p) / ((2 : ℝ) ^ k * r₀) ^ α := h3
      _ = A * (((2 : ℝ) ^ k * r₀) ^ α)⁻¹ +
            B * (((2 : ℝ) ^ (k + 1) * r₀) ^ p / ((2 : ℝ) ^ k * r₀) ^ α) := by ring
      _ = (A / r₀ ^ α) * q' ^ k + (B * (2 * r₀) ^ p / r₀ ^ α) * q ^ k := by
          rw [hq'k, hqk]; ring
  have hgeo1 : ∑ k ∈ Finset.range N, q' ^ k ≤ (1 - q')⁻¹ := by
    rw [geom_sum_eq hq'1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq'0 N]) (by linarith)
  have hgeo2 : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (by linarith)
  calc ∑ ρ ∈ s', (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ α
      ≤ ∑ k ∈ Finset.range N, ((A / r₀ ^ α) * q' ^ k + (B * (2 * r₀) ^ p / r₀ ^ α) * q ^ k) :=
        hstep1.trans (Finset.sum_le_sum fun k _ ↦ hshell_le k)
    _ = (A / r₀ ^ α) * (∑ k ∈ Finset.range N, q' ^ k) +
          (B * (2 * r₀) ^ p / r₀ ^ α) * (∑ k ∈ Finset.range N, q ^ k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (A / r₀ ^ α) * (1 - q')⁻¹ + (B * (2 * r₀) ^ p / r₀ ^ α) * (1 - q)⁻¹ := by
        gcongr

/-! ### 2. Analyticity, divisor, and log-derivative of the canonical product -/

/-- For `‖w‖ ≤ 1 / 2`, `log (1 - w) + w` is bounded by `‖w‖ ^ 2`. -/
private theorem norm_log_one_sub_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w) + w‖ ≤ ‖w‖ ^ 2 := by
  have hlt : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_sub_self_le hlt
  rw [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) zero_lt_two]; linarith
  have hmul : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
  linarith

/-- For `‖w‖ ≤ 1 / 2`, `weierstrassFactor 1 w = exp (log (1 - w) + w)`. -/
private theorem weierstrassFactorOne_eq_exp_log {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Complex.weierstrassFactor 1 w = Complex.exp (Complex.log (1 - w) + w) := by
  have hne : (1 : ℂ) - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw
    linarith
  rw [Complex.weierstrassFactor_one_left, Complex.exp_add, Complex.exp_log hne]

/-- For `‖w‖ ≤ 1 / 2`, `1 - w ∈ slitPlane`. -/
private theorem one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : (1 : ℂ) - w ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : w.re ≤ 1 / 2 := (Complex.re_le_norm w).trans hw
  simp only [sub_re, one_re]
  linarith

/-- Local splitting of `canonicalProd m` on `ball 0 R`: for any `R > 0`, if `S` is a finite set
containing all nonzero-multiplicity points with `‖ρ‖ ≤ 2 * R`, then on `ball 0 R` the canonical
product equals the finite product over `S` times the exponential of a holomorphic tail sum. -/
private theorem canonicalProd_eq_mul_exp_tail {m : ℂ → ℕ}
    (hm0 : m 0 = 0)
    (hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ 2))
    {R : ℝ} (hR : 0 < R) (S : Finset ℂ)
    (hS : ∀ ρ : ℂ, m ρ ≠ 0 → ‖ρ‖ ≤ 2 * R → ρ ∈ S) :
    let L : ℂ → ℂ := fun z ↦
      ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ), (m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)
    DifferentiableOn ℂ L (ball 0 R) ∧
    (∀ z ∈ ball 0 R,
      canonicalProd m z = (∏ ρ ∈ S, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ) *
        Complex.exp (L z)) ∧
    (∀ z ∈ ball 0 R,
      HasSum (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦ (m ρ.val : ℂ) * ((z - ρ.val)⁻¹ + ρ.val⁻¹))
        (deriv L z)) := by
  intro L
  have hnorm_gt : ∀ ρ : ((S : Set ℂ)ᶜ : Set ℂ), m ρ.val ≠ 0 → 2 * R < ‖ρ.val‖ := by
    intro ρ hm
    by_contra hle
    push Not at hle
    exact ρ.property (hS ρ.val hm hle)
  have hquot_le : ∀ (ρ : ((S : Set ℂ)ᶜ : Set ℂ)) (z : ℂ), m ρ.val ≠ 0 → z ∈ ball 0 R →
      ‖z / ρ.val‖ ≤ 1 / 2 := by
    intro ρ z hm hz
    have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
    have hρ : 2 * R < ‖ρ.val‖ := hnorm_gt ρ hm
    rw [norm_div, div_le_iff₀ (by linarith)]
    linarith
  have hu : Summable (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦ R ^ 2 * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ 2)) :=
    (hsum2.comp_injective Subtype.val_injective).mul_left (R ^ 2)
  have hterm_le : ∀ (ρ : ((S : Set ℂ)ᶜ : Set ℂ)) (z : ℂ), z ∈ ball 0 R →
      ‖(m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)‖ ≤
        R ^ 2 * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by
    intro ρ z hz
    by_cases hm : m ρ.val = 0
    · simp [hm]
    · have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
      have hq := hquot_le ρ z hm hz
      have hle := norm_log_one_sub_add_le hq
      rw [norm_mul, Complex.norm_natCast]
      calc (m ρ.val : ℝ) * ‖Complex.log (1 - z / ρ.val) + z / ρ.val‖
          ≤ (m ρ.val : ℝ) * ‖z / ρ.val‖ ^ 2 := by gcongr
        _ = (m ρ.val : ℝ) * (‖z‖ ^ 2 / ‖ρ.val‖ ^ 2) := by rw [norm_div, div_pow]
        _ ≤ (m ρ.val : ℝ) * (R ^ 2 / ‖ρ.val‖ ^ 2) := by gcongr
        _ = R ^ 2 * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by ring
  have hterm_hasDeriv : ∀ (ρ : ((S : Set ℂ)ᶜ : Set ℂ)) (z : ℂ), z ∈ ball 0 R →
      HasDerivAt (fun w : ℂ ↦ (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val))
        ((m ρ.val : ℂ) * ((z - ρ.val)⁻¹ + ρ.val⁻¹)) z := by
    intro ρ z hz
    by_cases hm : m ρ.val = 0
    · simp only [hm, Nat.cast_zero, zero_mul]
      exact hasDerivAt_const z 0
    · have hq := hquot_le ρ z hm hz
      have hρ0 : ρ.val ≠ 0 := fun h0 ↦ hm (h0 ▸ hm0)
      have hzρ : z - ρ.val ≠ 0 := by
        intro h0
        have hzeq : z = ρ.val := sub_eq_zero.mp h0
        have hzR : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
        have hρ := hnorm_gt ρ hm
        rw [hzeq] at hzR; linarith
      have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w / ρ.val) (-ρ.val⁻¹) z := by
        simpa [one_div] using ((hasDerivAt_id z).div_const ρ.val).const_sub (1 : ℂ)
      have hdlog := (Complex.hasDerivAt_log (one_sub_mem_slitPlane hq)).comp z hd1
      have hd2 : HasDerivAt (fun w : ℂ ↦ w / ρ.val) ρ.val⁻¹ z := by
        simpa [one_div] using (hasDerivAt_id z).div_const ρ.val
      have hd := (hdlog.add hd2).const_mul (m ρ.val : ℂ)
      refine hd.congr_deriv ?_
      have hne1 : 1 - z / ρ.val ≠ 0 := by
        intro h
        have : z / ρ.val = 1 := (sub_eq_zero.mp h).symm
        exact hzρ (sub_eq_zero.mpr ((div_eq_one_iff_eq hρ0).mp this))
      have hρz : ρ.val - z ≠ 0 := fun h ↦ hzρ (by linear_combination -h)
      field_simp [hρ0, hzρ, hρz, hne1]
      ring
  have hterm_diff : ∀ ρ : ((S : Set ℂ)ᶜ : Set ℂ),
      DifferentiableOn ℂ (fun w ↦ (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val))
        (ball 0 R) :=
    fun ρ z hz ↦ (hterm_hasDeriv ρ z hz).differentiableAt.differentiableWithinAt
  have hL_diff : DifferentiableOn ℂ L (ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hterm_diff isOpen_ball hterm_le
  refine ⟨hL_diff, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · -- Product formula via `HasProd.mul_compl` + `HasSum.cexp`.
    let g : ℂ → ℂ := fun ρ ↦ Complex.weierstrassFactor 1 (z / ρ) ^ m ρ
    have hsum_L : Summable (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦
        (m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)) :=
      Summable.of_norm_bounded hu (fun ρ ↦ hterm_le ρ z hz)
    have hp_compl : HasProd (g ∘ ((↑) : ((S : Set ℂ)ᶜ : Set ℂ) → ℂ)) (Complex.exp (L z)) := by
      convert hsum_L.hasSum.cexp using 1
      funext ρ
      simp only [Function.comp_apply, g]
      by_cases hm : m ρ.val = 0
      · simp [hm]
      · rw [weierstrassFactorOne_eq_exp_log (hquot_le ρ z hm hz), ← exp_natCast_mul]
    have hp_fin : HasProd (g ∘ ((↑) : ↥S → ℂ)) (∏ ρ ∈ S, g ρ) := by
      rw [← Finset.prod_coe_sort S g]
      exact hasProd_fintype (g ∘ ((↑) : ↥S → ℂ))
    have hp_all := hp_fin.mul_compl hp_compl
    rw [canonicalProd_def, hp_all.tprod_eq]
  · -- Termwise derivative via `Complex.hasSum_deriv_of_summable_norm`.
    have hhd := Complex.hasSum_deriv_of_summable_norm hu hterm_diff isOpen_ball hterm_le hz
    refine hhd.congr_fun fun ρ ↦ ?_
    exact (hterm_hasDeriv ρ z hz).deriv.symm

/-- Local factorization of `canonicalProd m` on `ball 0 (‖z‖ + 1)`: extracts the finite set `S` of
zeros with `‖ρ‖ ≤ 2 * (‖z‖ + 1)` together with the analytic tail exponent `L` and its termwise
derivative. -/
private lemma canonicalProd_local_factor {m : ℂ → ℕ}
    (hm0 : m 0 = 0)
    (hfin : ∀ R : ℝ, {ρ : ℂ | m ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite)
    (hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ 2)) (z : ℂ) :
    let R : ℝ := ‖z‖ + 1
    let S : Finset ℂ := (hfin (2 * R)).toFinset
    (∀ ρ : ℂ, m ρ ≠ 0 → ‖ρ‖ ≤ 2 * R → ρ ∈ S) ∧
    z ∈ ball (0 : ℂ) R ∧
    DifferentiableOn ℂ (fun w ↦ ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
      (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val)) (ball 0 R) ∧
    (∀ w ∈ ball (0 : ℂ) R, canonicalProd m w =
      (∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) *
      Complex.exp (∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
        (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val))) ∧
    (∀ w ∈ ball (0 : ℂ) R, HasSum (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦
      (m ρ.val : ℂ) * ((w - ρ.val)⁻¹ + ρ.val⁻¹))
      (deriv (fun u ↦ ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
        (m ρ.val : ℂ) * (Complex.log (1 - u / ρ.val) + u / ρ.val)) w)) := by
  intro R S
  have hR : 0 < R := by positivity
  have hS : ∀ ρ : ℂ, m ρ ≠ 0 → ‖ρ‖ ≤ 2 * R → ρ ∈ S := fun ρ hm hle ↦
    (Set.Finite.mem_toFinset _).mpr ⟨hm, hle⟩
  obtain ⟨hL_diff, hEq, hderiv_L⟩ := canonicalProd_eq_mul_exp_tail hm0 hsum2 hR S hS
  exact ⟨hS, by simp [mem_ball, dist_zero_right, R], hL_diff, hEq, hderiv_L⟩

/-- `canonicalProd m` is entire whenever `m 0 = 0`, `m` has finitely many support points in every
ball, and `∑' ρ, m ρ / ‖ρ‖ ^ 2 < ∞`. -/
private theorem differentiable_canonicalProd {m : ℂ → ℕ}
    (hm0 : m 0 = 0)
    (hfin : ∀ R : ℝ, {ρ : ℂ | m ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite)
    (hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ 2)) :
    Differentiable ℂ (canonicalProd m) := by
  intro z
  let R := ‖z‖ + 1
  let S := (hfin (2 * R)).toFinset
  obtain ⟨_, hz, hL_diff, hEq, _⟩ := canonicalProd_local_factor hm0 hfin hsum2 z
  have hprod_diff : DifferentiableAt ℂ
      (fun w ↦ (∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) *
        Complex.exp (∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
          (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val))) z := by
    refine DifferentiableAt.mul ?_ ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).cexp)
    exact (Finset.analyticAt_fun_prod S fun ρ _ ↦
      (((Complex.differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const ρ)).analyticAt z).pow (m ρ)).differentiableAt
  exact hprod_diff.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hEq w hw)

/-- The analytic order of `w ↦ weierstrassFactor 1 (w / ρ)` at `z` is `1` if `z = ρ` and `0`
otherwise (for `ρ ≠ 0`). -/
private theorem analyticOrderAt_weierstrassFactorOne_div {ρ : ℂ} (hρ : ρ ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w ↦ Complex.weierstrassFactor 1 (w / ρ)) z =
      if z = ρ then 1 else 0 := by
  have han : AnalyticAt ℂ (fun w ↦ Complex.weierstrassFactor 1 (w / ρ)) z :=
    ((Complex.differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const ρ)).analyticAt z
  by_cases hz : z = ρ
  · subst hz
    simp only [↓reduceIte]
    have hdiv : (fun w : ℂ ↦ Complex.weierstrassFactor 1 (w / z)) =
        fun w : ℂ ↦ Complex.weierstrassFactor 1 (z⁻¹ * w) := by
      funext w; rw [div_eq_mul_inv, mul_comm]
    rw [hdiv]
    exact Complex.analyticOrderAt_weierstrassFactor_mul 1 (inv_mul_cancel₀ hρ)
  · simp only [hz, ↓reduceIte]
    rw [han.analyticOrderAt_eq_zero, ne_eq, Complex.weierstrassFactor_eq_zero_iff]
    intro hdiv
    exact hz ((div_eq_one_iff_eq hρ).mp hdiv)

/-- The divisor of `canonicalProd m` on `univ` equals `m`. -/
private theorem divisor_canonicalProd_eq {m : ℂ → ℕ}
    (hm0 : m 0 = 0)
    (hfin : ∀ R : ℝ, {ρ : ℂ | m ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite)
    (hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ 2)) :
    ∀ z : ℂ, MeromorphicOn.divisor (canonicalProd m) univ z = (m z : ℤ) := by
  intro z
  have hP_diff := differentiable_canonicalProd hm0 hfin hsum2
  have hP_an : AnalyticOnNhd ℂ (canonicalProd m) univ := fun w _ ↦ hP_diff.analyticAt w
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hP_an.meromorphicOn (hP_diff.analyticAt z)
    (mem_univ z)]
  congr 1
  let R := ‖z‖ + 1
  let S := (hfin (2 * R)).toFinset
  obtain ⟨hS, hz, hL_diff, hEq, _⟩ := canonicalProd_local_factor hm0 hfin hsum2 z
  set P_in : ℂ → ℂ := fun w ↦ ∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ
  set E_out : ℂ → ℂ := fun w ↦ Complex.exp (∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
    (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val))
  have hS_ne_zero : ∀ ρ ∈ S, ρ ≠ 0 := fun ρ hρ h0 ↦
    ((Set.Finite.mem_toFinset _).mp hρ).1 (h0 ▸ hm0)
  have hPin_an : AnalyticAt ℂ P_in z :=
    Finset.analyticAt_fun_prod S fun ρ _ ↦
      (((Complex.differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const ρ)).analyticAt z).pow (m ρ)
  have hEout_an : AnalyticAt ℂ E_out z :=
    (hL_diff.cexp.analyticOnNhd isOpen_ball) z hz
  have hord_eq : analyticOrderAt (canonicalProd m) z = analyticOrderAt P_in z := by
    have hev : canonicalProd m =ᶠ[𝓝 z] P_in * E_out :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hEq w hw
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hPin_an hEout_an,
      hEout_an.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), add_zero]
  have hord_Pin : analyticOrderAt P_in z = (m z : ℕ∞) := by
    have hprod_ord : ∀ T : Finset ℂ, (∀ ρ ∈ T, ρ ≠ 0) →
        analyticOrderAt (fun w ↦ ∏ ρ ∈ T, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) z =
          ∑ ρ ∈ T, analyticOrderAt (fun w ↦ Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) z := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Finset.sum_empty]
        exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
      | insert a t ha ih =>
        intro hT
        have ht_ne : ∀ ρ ∈ t, ρ ≠ 0 := fun ρ hρ ↦ hT ρ (Finset.mem_insert_of_mem hρ)
        let fa : ℂ → ℂ := fun w ↦ Complex.weierstrassFactor 1 (w / a) ^ m a
        let ft : ℂ → ℂ := fun w ↦ ∏ ρ ∈ t, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ
        have hta : AnalyticAt ℂ fa z :=
          (((Complex.differentiable_weierstrassFactor 1).comp
            (differentiable_id.div_const a)).analyticAt z).pow (m a)
        have htt : AnalyticAt ℂ ft z :=
          Finset.analyticAt_fun_prod t fun ρ _ ↦
            (((Complex.differentiable_weierstrassFactor 1).comp
              (differentiable_id.div_const ρ)).analyticAt z).pow (m ρ)
        have heq_mul : (fun w ↦ ∏ ρ ∈ insert a t, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) =
            fa * ft := by
          funext w; exact Finset.prod_insert ha
        rw [heq_mul, Finset.sum_insert ha, analyticOrderAt_mul hta htt, ih ht_ne]
    rw [show P_in = fun w ↦ ∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ from rfl,
      hprod_ord S hS_ne_zero]
    have hterm_ord : ∀ ρ ∈ S,
        analyticOrderAt (fun w ↦ Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) z =
          if z = ρ then (m z : ℕ∞) else 0 := by
      intro ρ hρ
      have hρ0 := hS_ne_zero ρ hρ
      let fρ : ℂ → ℂ := fun w ↦ Complex.weierstrassFactor 1 (w / ρ)
      have han : AnalyticAt ℂ fρ z :=
        ((Complex.differentiable_weierstrassFactor 1).comp
          (differentiable_id.div_const ρ)).analyticAt z
      have hpow_eq : (fun w ↦ Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) = fρ ^ m ρ := rfl
      rw [hpow_eq, analyticOrderAt_pow han (m ρ), analyticOrderAt_weierstrassFactorOne_div hρ0 z]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hterm_ord]
    by_cases hzS : z ∈ S
    · rw [Finset.sum_eq_single z (fun ρ _ hne ↦ by simp [Ne.symm hne]) (fun h ↦ absurd hzS h)]
      simp
    · have hmz : m z = 0 := by
        by_contra hne
        exact hzS (hS z hne (by linarith [norm_nonneg z]))
      rw [Finset.sum_eq_zero fun ρ hρ ↦ by
        have : z ≠ ρ := fun heq ↦ hzS (heq ▸ hρ)
        simp [this], hmz, Nat.cast_zero]
  rw [analyticOrderNatAt, hord_eq, hord_Pin, ENat.toNat_natCast]

/-- Logarithmic derivative of `canonicalProd m` at any non-zero point `z`. -/
private theorem hasSum_logDeriv_canonicalProd {m : ℂ → ℕ}
    (hm0 : m 0 = 0)
    (hfin : ∀ R : ℝ, {ρ : ℂ | m ρ ≠ 0 ∧ ‖ρ‖ ≤ R}.Finite)
    (hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ 2))
    {z : ℂ} (hz_ne : m z = 0) :
    HasSum (fun ρ : ℂ ↦ (m ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) (logDeriv (canonicalProd m) z) := by
  classical
  let R := ‖z‖ + 1
  let S := (hfin (2 * R)).toFinset
  obtain ⟨_, hz, hL_diff, hEq, hderiv_L⟩ := canonicalProd_local_factor hm0 hfin hsum2 z
  set L : ℂ → ℂ := fun w ↦ ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
    (m ρ.val : ℂ) * (Complex.log (1 - w / ρ.val) + w / ρ.val)
  set P_in : ℂ → ℂ := fun w ↦ ∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ
  have hS_ne_zero : ∀ ρ ∈ S, ρ ≠ 0 := fun ρ hρ h0 ↦
    ((Set.Finite.mem_toFinset _).mp hρ).1 (h0 ▸ hm0)
  have hS_ne_z : ∀ ρ ∈ S, z ≠ ρ := fun ρ hρ h0 ↦
    ((Set.Finite.mem_toFinset _).mp hρ).1 (h0 ▸ hz_ne)
  have hfac_ne : ∀ ρ ∈ S, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ ≠ 0 := fun ρ hρ ↦ by
    refine pow_ne_zero _ ?_
    rw [ne_eq, Complex.weierstrassFactor_eq_zero_iff]
    intro h1
    exact hS_ne_z ρ hρ ((div_eq_one_iff_eq (hS_ne_zero ρ hρ)).mp h1)
  have hfac_diff : ∀ ρ ∈ S,
      DifferentiableAt ℂ (fun w ↦ Complex.weierstrassFactor 1 (w / ρ) ^ m ρ) z := fun ρ _ ↦
    ((Complex.differentiable_weierstrassFactor 1 _).comp z
      (differentiableAt_id.div_const ρ)).pow (m ρ)
  have hPin_ne : P_in z ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac_ne
  have hPin_diff : DifferentiableAt ℂ P_in z :=
    (Finset.analyticAt_fun_prod S fun ρ _ ↦
      (((Complex.differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const ρ)).analyticAt z).pow (m ρ)).differentiableAt
  have hL_at : DifferentiableAt ℂ L z := hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)
  have hlogP : logDeriv (canonicalProd m) z = logDeriv P_in z + deriv L z := by
    have hev : canonicalProd m =ᶠ[𝓝 z] fun w ↦ P_in w * Complex.exp (L w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hEq w hw
    rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, ← logDeriv_apply,
      logDeriv_fun_mul (f := P_in) (g := fun w ↦ Complex.exp (L w)) z hPin_ne
        (Complex.exp_ne_zero _) hPin_diff hL_at.cexp,
      logDeriv_apply (f := fun w ↦ Complex.exp (L w)), deriv_cexp hL_at,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hlogPin : logDeriv P_in z = ∑ ρ ∈ S, (m ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹) := by
    rw [show P_in = fun w ↦ ∏ ρ ∈ S, Complex.weierstrassFactor 1 (w / ρ) ^ m ρ from rfl,
      logDeriv_fun_prod hfac_ne hfac_diff]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hρ0 := hS_ne_zero ρ hρ
    have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr (hS_ne_z ρ hρ)
    have hE_ne : Complex.weierstrassFactor 1 (z / ρ) ≠ 0 := by
      rw [ne_eq, Complex.weierstrassFactor_eq_zero_iff]
      intro h1; exact hS_ne_z ρ hρ ((div_eq_one_iff_eq hρ0).mp h1)
    have hE_diff : DifferentiableAt ℂ (fun w ↦ Complex.weierstrassFactor 1 (w / ρ)) z :=
      (Complex.differentiable_weierstrassFactor 1 _).comp z (differentiableAt_id.div_const ρ)
    rw [logDeriv_apply, deriv_fun_pow hE_diff (m ρ),
      show (m ρ : ℂ) * Complex.weierstrassFactor 1 (z / ρ) ^ (m ρ - 1) *
          deriv (fun w ↦ Complex.weierstrassFactor 1 (w / ρ)) z /
          Complex.weierstrassFactor 1 (z / ρ) ^ m ρ =
        (m ρ : ℂ) * logDeriv (fun w ↦ Complex.weierstrassFactor 1 (w / ρ)) z by
          by_cases hm : m ρ = 0
          · simp [hm]
          · have hpow : Complex.weierstrassFactor 1 (z / ρ) ^ m ρ =
                Complex.weierstrassFactor 1 (z / ρ) ^ (m ρ - 1) *
                Complex.weierstrassFactor 1 (z / ρ) := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
            rw [logDeriv_apply, hpow]
            have hne1 : Complex.weierstrassFactor 1 (z / ρ) ^ (m ρ - 1) ≠ 0 :=
              pow_ne_zero _ hE_ne
            field_simp [hne1, hE_ne]]
    congr 1
    rw [logDeriv_fun_comp (f := Complex.weierstrassFactor 1) (g := fun w ↦ w / ρ)
      (Complex.differentiable_weierstrassFactor 1 _) (differentiableAt_id.div_const ρ),
      Complex.logDeriv_weierstrassFactor 1, pow_one,
      show deriv (fun w : ℂ ↦ w / ρ) z = ρ⁻¹ by simp [one_div]]
    have hne1 : 1 - z / ρ ≠ 0 := by
      intro h; exact hzρ (sub_eq_zero.mpr ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h).symm))
    have hρz : ρ - z ≠ 0 := fun h ↦ hzρ (by linear_combination -h)
    field_simp [hρ0, hzρ, hρz, hne1]
    ring
  rw [hlogP, hlogPin]
  let hfun : ℂ → ℂ := fun ρ ↦ (m ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)
  have hfin_sum : HasSum (hfun ∘ ((↑) : ↥S → ℂ)) (∑ ρ ∈ S, hfun ρ) := by
    rw [← Finset.sum_coe_sort S hfun]
    exact hasSum_fintype (hfun ∘ ((↑) : ↥S → ℂ))
  have hcompl_sum : HasSum (hfun ∘ ((↑) : ((S : Set ℂ)ᶜ : Set ℂ) → ℂ)) (deriv L z) :=
    hderiv_L z hz
  exact hfin_sum.add_compl hcompl_sum

/-! ### 3. Pigeonhole zero-avoiding circle and minimum modulus of `canonicalProd` -/

/-- Given a finite set `T` of at most `N` reals and `R > 0`, there exists `R' ∈ [R, 2 * R]` at
distance at least `R / (2 * (N + 1))` from every element of `T`. -/
private theorem exists_radius_avoiding_finset {R : ℝ} (hR : 0 < R) (T : Finset ℝ) :
    ∃ R' : ℝ, R ≤ R' ∧ R' ≤ 2 * R ∧
      ∀ y ∈ T, R / (2 * ((T.card : ℝ) + 1)) ≤ |R' - y| := by
  classical
  set N := T.card
  set δ := R / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let center (j : Fin (N + 1)) : ℝ := R + (2 * (j : ℝ) + 1) * δ
  let bucket (j : Fin (N + 1)) : Finset ℝ := T.filter (fun y ↦ |center j - y| < δ)
  have hdisj : Pairwise fun i j : Fin (N + 1) ↦ Disjoint (bucket i) (bucket j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro y hi hj
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    have hdiff : |center i - center j| < 2 * δ := by
      have htri : |center i - center j| ≤ |center i - y| + |center j - y| := by
        calc |center i - center j| = |(center i - y) - (center j - y)| := by ring_nf
          _ ≤ |center i - y| + |center j - y| := abs_sub _ _
      linarith
    have hge : 2 * δ ≤ |center i - center j| := by
      have hne : (i : ℤ) ≠ (j : ℤ) := by
        intro h; exact hij (Fin.ext (Int.ofNat.inj h))
      have h1z : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        have : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      have heq : |center i - center j| = (2 * δ) * |(i : ℝ) - (j : ℝ)| := by
        rw [show center i - center j = (2 * δ) * ((i : ℝ) - (j : ℝ)) by dsimp [center]; ring,
          abs_mul, abs_of_pos (by linarith : 0 < 2 * δ)]
      rw [heq]
      exact le_mul_of_one_le_right (by linarith) h1z
    linarith
  have hsum_le : ∑ j : Fin (N + 1), (bucket j).card ≤ N := by
    rw [← Finset.card_biUnion (fun i _ j _ h ↦ hdisj h)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ ↦ Finset.filter_subset _ _)
  obtain ⟨j, hj⟩ : ∃ j : Fin (N + 1), (bucket j).card = 0 := by
    by_contra hall
    push Not at hall
    have hge : N + 1 ≤ ∑ j : Fin (N + 1), (bucket j).card := by
      calc N + 1 = ∑ _j : Fin (N + 1), 1 := by simp
        _ ≤ ∑ j : Fin (N + 1), (bucket j).card :=
          Finset.sum_le_sum fun j _ ↦ Nat.pos_of_ne_zero (hall j)
    omega
  refine ⟨center j, ?_, ?_, fun y hy ↦ ?_⟩
  · dsimp [center]
    have : 0 ≤ (2 * (j : ℝ) + 1) * δ := by positivity
    linarith
  · dsimp [center]
    have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have h1 : (2 * (j : ℝ) + 1) * δ ≤ (2 * ((N : ℝ) + 1)) * δ := by
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have h2 : (2 * ((N : ℝ) + 1)) * δ = R := by
      dsimp [δ]; field_simp [show (N : ℝ) + 1 ≠ 0 by positivity]
    linarith
  · by_contra hlt
    push Not at hlt
    have hmem : y ∈ bucket j := Finset.mem_filter.mpr ⟨hy, hlt⟩
    rw [Finset.card_eq_zero] at hj
    rw [hj] at hmem
    exact Finset.notMem_empty y hmem

/-- Minimum modulus of `canonicalProd (analyticOrderNatAt f)` on a zero-avoiding circle
`sphere 0 R'` with `R' ∈ [R, 2 * R]` for an entire function `f` of order `≤ 1`. -/
private theorem exists_circle_lower_bound_canonicalProd {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ R' : ℝ, R ≤ R' ∧ R' ≤ 2 * R ∧
        ∀ z ∈ sphere (0 : ℂ) R',
          Real.exp (-K * R ^ ((3 : ℝ) / 2)) ≤ ‖canonicalProd (analyticOrderNatAt f) z‖ := by
  classical
  set m := analyticOrderNatAt f
  have hm0 : m 0 = 0 := by
    by_contra h
    exact hf0 ((analyticOrderNatAt_ne_zero_iff hf hf0 0).mp h)
  have hsum_q := summable_analyticOrderNatAt_div_norm_rpow hf hord hf0 (α := (5 : ℝ) / 4)
    (by norm_num)
  have hsum2 := summable_analyticOrderNatAt_div_norm_rpow hf hord hf0 (α := (2 : ℝ))
    (by norm_num)
  obtain ⟨A, B, hA0, hB0, hJ⟩ := exists_divisor_closedBall_le hf hord hf0 (p := (5 : ℝ) / 4)
    (by norm_num)
  set S_q := ∑' ρ : ℂ, (m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4)
  have hSq0 : 0 ≤ S_q := tsum_nonneg fun _ ↦ by positivity
  -- Constant controlling all three contributions on `sphere 0 R'`:
  let C_cnt := A + B * (4 : ℝ) ^ ((5 : ℝ) / 4) + 1
  have hCcnt_pos : 0 < C_cnt := by positivity
  let K : ℝ := C_cnt * (Real.log (4 * C_cnt + 4) + 5) + 8 * S_q + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ Real.log (4 * C_cnt + 4) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨K, hK_pos, fun R hR1 ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  -- Finite set of zeros with `‖ρ‖ ≤ 4 * R` (strictly containing `‖ρ‖ ≤ 2 * R'`).
  let S : Finset ℂ := (finite_zeros_norm_le hf (4 * R)).toFinset
  have hS_spec : ∀ ρ : ℂ, ρ ∈ S ↔ m ρ ≠ 0 ∧ ‖ρ‖ ≤ 4 * R := fun ρ ↦
    Set.Finite.mem_toFinset _
  -- Total multiplicity `N_mul = ∑ ρ ∈ S, m ρ`, bounded by `C_cnt * R^(5/4)`.
  have hN_le : (∑ ρ ∈ S, (m ρ : ℝ)) ≤ C_cnt * R ^ ((5 : ℝ) / 4) := by
    have h1 := (sum_analyticOrderNatAt_le_divisor_closedBall hf S
      (fun ρ hρ ↦ (hS_spec ρ).mp hρ |>.2)).trans (hJ (4 * R) (by linarith))
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR0.le] at h1
    have hR54 : 1 ≤ R ^ ((5 : ℝ) / 4) := Real.one_le_rpow hR1 (by norm_num)
    calc ∑ ρ ∈ S, (m ρ : ℝ)
        ≤ A + B * ((4 : ℝ) ^ ((5 : ℝ) / 4) * R ^ ((5 : ℝ) / 4)) := h1
      _ ≤ A * R ^ ((5 : ℝ) / 4) + B * (4 : ℝ) ^ ((5 : ℝ) / 4) * R ^ ((5 : ℝ) / 4) := by
          nlinarith
      _ ≤ C_cnt * R ^ ((5 : ℝ) / 4) := by
          dsimp [C_cnt]; nlinarith
  -- Choose `R' ∈ [R, 2 * R]` avoiding the radii `‖ρ‖` for `ρ ∈ S`.
  let T : Finset ℝ := S.image (fun ρ ↦ ‖ρ‖)
  obtain ⟨R', hR'_lo, hR'_hi, hR'_avoid⟩ := exists_radius_avoiding_finset hR0 T
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR0 hR'_lo
  have hTcard_le : (T.card : ℝ) ≤ ∑ ρ ∈ S, (m ρ : ℝ) := by
    have h1 : T.card ≤ S.card := Finset.card_image_le
    have h2 : S.card ≤ ∑ ρ ∈ S, m ρ := by
      calc S.card = ∑ _ρ ∈ S, 1 := by simp
        _ ≤ ∑ ρ ∈ S, m ρ := Finset.sum_le_sum fun ρ hρ ↦
            Nat.pos_of_ne_zero ((hS_spec ρ).mp hρ).1
    exact_mod_cast h1.trans h2
  refine ⟨R', hR'_lo, hR'_hi, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = R' := by simpa [mem_sphere, dist_zero_right] using hz
  -- Apply local product splitting on `ball 0 (3 * R / 2)`? No, `ball 0 (2 * R)` doesn't contain `z`
  -- if `R' = 2 * R`! So use radius `R_split = 2 * R`? No, use `R_split = R' + 1 / 2`? Careful:
  -- we need `2 * R_split ≤ 4 * R`? Actually `2 * R' ≤ 4 * R`! Wait: `z ∈ sphere 0 R'`, so we
  -- don't even need `R_split > R'` to get `‖z / ρ‖ ≤ 1/2` for `ρ ∉ S`!
  -- Wait: `canonicalProd_eq_mul_exp_tail` needs `z ∈ ball 0 R_ball` and `‖ρ‖ ≤ 2 * R_ball → ρ ∈ S`.
  -- If we enlarge `S` to `S_big := (finite_zeros_norm_le hf (5 * R)).toFinset` and use
  -- `R_ball = 5 * R / 2`, then `R' ≤ 2 * R < 5 * R / 2 = R_ball` AND `2 * R_ball = 5 * R`!
  -- Even simpler: here `S` has `4 * R`, so if we set `S_big = finite_zeros_norm_le (5 * R)`?
  -- Wait: for any `ρ ∈ S_big \ S`, `4 * R < ‖ρ‖`, so `‖z / ρ‖ ≤ R' / (4 * R) ≤ 1 / 2`, so `ρ`
  -- has `‖z - ρ‖ ≥ 2 * R` automatically! Let's split directly with `HasProd.mul_compl` at `S`!
  -- For `ρ ∉ S`, if `m ρ ≠ 0`, then `4 * R < ‖ρ‖`, so `‖z / ρ‖ = R' / ‖ρ‖ ≤ 2R / (4R) = 1/2`.
  have htail_quot : ∀ ρ : ((S : Set ℂ)ᶜ : Set ℂ), m ρ.val ≠ 0 → ‖z / ρ.val‖ ≤ 1 / 2 := by
    intro ρ hm
    have hgt : 4 * R < ‖ρ.val‖ := by
      by_contra hle; push Not at hle
      exact ρ.property ((hS_spec ρ.val).mpr ⟨hm, hle⟩)
    rw [norm_div, hz_norm, div_le_iff₀ (by linarith)]
    linarith
  have hsum2_nat : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using hsum2
  have hsum_L : Summable (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦
      (m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)) := by
    refine Summable.of_norm_bounded
      ((hsum2_nat.comp_injective Subtype.val_injective).mul_left (R' ^ 2)) fun ρ ↦ ?_
    by_cases hm : m ρ.val = 0
    · simp [hm]
    · rw [norm_mul, Complex.norm_natCast]
      calc (m ρ.val : ℝ) * ‖Complex.log (1 - z / ρ.val) + z / ρ.val‖
          ≤ (m ρ.val : ℝ) * ‖z / ρ.val‖ ^ 2 := by
            gcongr; exact norm_log_one_sub_add_le (htail_quot ρ hm)
        _ = R' ^ 2 * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ (2 : ℕ)) := by rw [norm_div, hz_norm, div_pow]; ring
  set Lz : ℂ := ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
    (m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)
  have hP_eq : canonicalProd m z =
      (∏ ρ ∈ S, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ) * Complex.exp Lz := by
    let g : ℂ → ℂ := fun ρ ↦ Complex.weierstrassFactor 1 (z / ρ) ^ m ρ
    have hp_compl : HasProd (g ∘ ((↑) : ((S : Set ℂ)ᶜ : Set ℂ) → ℂ)) (Complex.exp Lz) := by
      convert hsum_L.hasSum.cexp using 1
      funext ρ
      simp only [Function.comp_apply, g]
      by_cases hm : m ρ.val = 0
      · simp [hm]
      · rw [weierstrassFactorOne_eq_exp_log (htail_quot ρ hm), ← exp_natCast_mul]
    have hp_fin : HasProd (g ∘ ((↑) : ↥S → ℂ)) (∏ ρ ∈ S, g ρ) := by
      rw [← Finset.prod_coe_sort S g]
      exact hasProd_fintype (g ∘ ((↑) : ↥S → ℂ))
    rw [canonicalProd_def, (hp_fin.mul_compl hp_compl).tprod_eq]
  -- Bound 1 (Tail): `‖Lz‖ ≤ 2 * S_q * R^(5/4)`.
  have hLz_le : ‖Lz‖ ≤ 2 * S_q * R ^ ((5 : ℝ) / 4) := by
    have hnorm_sum : ‖Lz‖ ≤
        ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ), ‖(m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) +
          z / ρ.val)‖ :=
      norm_tsum_le_tsum_norm hsum_L.norm
    have hdom : Summable (fun ρ : ((S : Set ℂ)ᶜ : Set ℂ) ↦
        (2 * R ^ ((5 : ℝ) / 4)) * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4))) :=
      (hsum_q.comp_injective Subtype.val_injective).mul_left _
    have hpt : ∀ ρ : ((S : Set ℂ)ᶜ : Set ℂ),
        ‖(m ρ.val : ℂ) * (Complex.log (1 - z / ρ.val) + z / ρ.val)‖ ≤
          (2 * R ^ ((5 : ℝ) / 4)) * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4)) := by
      intro ρ
      by_cases hm : m ρ.val = 0
      · simp [hm]
      · have hgt : 4 * R < ‖ρ.val‖ := by
          by_contra hle; push Not at hle
          exact ρ.property ((hS_spec ρ.val).mpr ⟨hm, hle⟩)
        have hρpos : 0 < ‖ρ.val‖ := by linarith
        have hle := norm_log_one_sub_add_le (htail_quot ρ hm)
        rw [norm_mul, Complex.norm_natCast]
        have hsplit : ‖ρ.val‖ ^ (2 : ℕ) = ‖ρ.val‖ ^ ((5 : ℝ) / 4) * ‖ρ.val‖ ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hρpos, show (5 : ℝ) / 4 + 3 / 4 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        have h34 : (4 * R) ^ ((3 : ℝ) / 4) ≤ ‖ρ.val‖ ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hgt.le (by norm_num)
        have hR2_le : R' ^ 2 / ‖ρ.val‖ ^ ((3 : ℝ) / 4) ≤ 2 * R ^ ((5 : ℝ) / 4) := by
          calc R' ^ 2 / ‖ρ.val‖ ^ ((3 : ℝ) / 4)
              ≤ (2 * R) ^ 2 / (4 * R) ^ ((3 : ℝ) / 4) := by
                gcongr
            _ = (4 / (4 : ℝ) ^ ((3 : ℝ) / 4)) * (R ^ (2 : ℝ) / R ^ ((3 : ℝ) / 4)) := by
                rw [mul_pow, Real.mul_rpow (by norm_num) hR0.le, Real.rpow_two]; ring
            _ = (4 / (4 : ℝ) ^ ((3 : ℝ) / 4)) * R ^ ((5 : ℝ) / 4) := by
                rw [← Real.rpow_sub hR0]; norm_num
            _ ≤ 2 * R ^ ((5 : ℝ) / 4) := by
                have h4 : (2 : ℝ) ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by
                  calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                    _ ≤ (2 : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 4)) :=
                      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                    _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_mul zero_le_two _ _
                    _ = (4 : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
                have hdiv : 4 / (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
                  rw [div_le_iff₀ (by positivity)]; linarith
                gcongr
        calc (m ρ.val : ℝ) * ‖Complex.log (1 - z / ρ.val) + z / ρ.val‖
            ≤ (m ρ.val : ℝ) * (R' ^ 2 / ‖ρ.val‖ ^ 2) := by
              have : ‖z / ρ.val‖ ^ 2 = R' ^ 2 / ‖ρ.val‖ ^ 2 := by rw [norm_div, hz_norm, div_pow]
              rw [← this]; gcongr
          _ = ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4)) * (R' ^ 2 / ‖ρ.val‖ ^ ((3 : ℝ) / 4)) := by
              rw [hsplit]; ring
          _ ≤ ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4)) * (2 * R ^ ((5 : ℝ) / 4)) := by gcongr
          _ = (2 * R ^ ((5 : ℝ) / 4)) * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4)) := by ring
    calc ‖Lz‖
        ≤ ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ),
            (2 * R ^ ((5 : ℝ) / 4)) * ((m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4)) :=
          hnorm_sum.trans (hsum_L.norm.tsum_le_tsum hpt hdom)
      _ = (2 * R ^ ((5 : ℝ) / 4)) *
            ∑' ρ : ((S : Set ℂ)ᶜ : Set ℂ), (m ρ.val : ℝ) / ‖ρ.val‖ ^ ((5 : ℝ) / 4) := tsum_mul_left
      _ ≤ (2 * R ^ ((5 : ℝ) / 4)) * S_q := by
          gcongr
          have hsplit_S := hsum_q.sum_add_tsum_compl (s := S)
          have hS_nn : 0 ≤ ∑ ρ ∈ S, (m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ = 2 * S_q * R ^ ((5 : ℝ) / 4) := by ring
  -- Bound 2 (Finite product over `S`): each factor `E₁(z / ρ)` has norm
  -- `‖1 - z/ρ‖ * exp(Re(z/ρ)) ≥ (δ / (4R)) * exp(-2R / ‖ρ‖)`.
  set δ := R / (2 * ((T.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hfac_lo : ∀ ρ ∈ S,
      Real.exp (-(m ρ : ℝ) * (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖)) ≤
        ‖Complex.weierstrassFactor 1 (z / ρ) ^ m ρ‖ := by
    intro ρ hρ
    have ⟨hm_ne, hρ_le⟩ := (hS_spec ρ).mp hρ
    have hρ0 : ρ ≠ 0 := fun h0 ↦ hm_ne (h0 ▸ hm0)
    have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
    have hdist : δ ≤ ‖ρ - z‖ := by
      have hav := hR'_avoid ‖ρ‖ (Finset.mem_image_of_mem _ hρ)
      have htri : |R' - ‖ρ‖| ≤ ‖ρ - z‖ := by
        rw [← hz_norm, abs_sub_comm]
        exact abs_norm_sub_norm_le ρ z
      exact hav.trans htri
    have h1sub : (8 * ((T.card : ℝ) + 1))⁻¹ ≤ ‖1 - z / ρ‖ := by
      have heq : 1 - z / ρ = (ρ - z) / ρ := by field_simp [hρ0]
      rw [heq, norm_div]
      have hinv : (8 * ((T.card : ℝ) + 1))⁻¹ = δ / (4 * R) := by
        dsimp [δ]; field_simp [hR0.ne', show (T.card : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hinv]
      exact div_le_div₀ (by positivity) hdist hρ_pos hρ_le
    have hre : -(2 * R / ‖ρ‖) ≤ (z / ρ).re := by
      have := neg_le_of_abs_le (Complex.abs_re_le_norm (z / ρ))
      rw [norm_div, hz_norm] at this
      have : R' / ‖ρ‖ ≤ 2 * R / ‖ρ‖ := by gcongr
      linarith
    have hbase : Real.exp (-(Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖)) ≤
        ‖Complex.weierstrassFactor 1 (z / ρ)‖ := by
      rw [Complex.weierstrassFactor_one_left, norm_mul, Complex.norm_exp,
        neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
      exact mul_le_mul h1sub (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (norm_nonneg _)
    calc Real.exp (-(m ρ : ℝ) * (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖))
        = (Real.exp (-(Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖))) ^ (m ρ) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ ‖Complex.weierstrassFactor 1 (z / ρ)‖ ^ (m ρ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hbase (m ρ)
      _ = ‖Complex.weierstrassFactor 1 (z / ρ) ^ (m ρ)‖ := (norm_pow _ _).symm
  -- Combine inner product and tail.
  have hsum_inv_ρ : ∑ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖) ≤ 4 * S_q * R ^ ((5 : ℝ) / 4) := by
    have hpt : ∀ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖) ≤
        (4 * R ^ ((5 : ℝ) / 4)) * ((m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4)) := by
      intro ρ hρ
      have ⟨hm_ne, hρ_le⟩ := (hS_spec ρ).mp hρ
      have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h0 ↦ hm_ne (h0 ▸ hm0)
      have h14 : ‖ρ‖ ^ ((1 : ℝ) / 4) ≤ (4 * R) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow hρ_pos.le hρ_le (by norm_num)
      have h414 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        calc (4 : ℝ) ^ ((1 : ℝ) / 4)
            = ((2 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) := by norm_num
          _ = (2 : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) / 4)) := (Real.rpow_mul zero_le_two _ _).symm
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hρ_split : ‖ρ‖ ^ ((5 : ℝ) / 4) = ‖ρ‖ * ‖ρ‖ ^ ((1 : ℝ) / 4) := by
        conv_lhs => rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hρ_pos,
          Real.rpow_one]
      have hR_split : R * R ^ ((1 : ℝ) / 4) = R ^ ((5 : ℝ) / 4) := by
        conv_rhs => rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add hR0,
          Real.rpow_one]
      have hratio : 2 * R / ‖ρ‖ ≤ (4 * R ^ ((5 : ℝ) / 4)) / ‖ρ‖ ^ ((5 : ℝ) / 4) := by
        rw [hρ_split, ← hR_split]
        rw [div_le_div_iff₀ hρ_pos (by positivity)]
        have hmul : 2 * R * (‖ρ‖ * ‖ρ‖ ^ ((1 : ℝ) / 4)) ≤
            2 * R * (‖ρ‖ * (2 * R ^ ((1 : ℝ) / 4))) := by
          have : ‖ρ‖ ^ ((1 : ℝ) / 4) ≤ 2 * R ^ ((1 : ℝ) / 4) := by
            calc ‖ρ‖ ^ ((1 : ℝ) / 4) ≤ (4 * R) ^ ((1 : ℝ) / 4) := h14
              _ = (4 : ℝ) ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) :=
                Real.mul_rpow (by norm_num) hR0.le
              _ ≤ 2 * R ^ ((1 : ℝ) / 4) := by gcongr
          gcongr
        linarith
      calc (m ρ : ℝ) * (2 * R / ‖ρ‖)
          ≤ (m ρ : ℝ) * ((4 * R ^ ((5 : ℝ) / 4)) / ‖ρ‖ ^ ((5 : ℝ) / 4)) := by gcongr
        _ = (4 * R ^ ((5 : ℝ) / 4)) * ((m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4)) := by ring
    calc ∑ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖)
        ≤ ∑ ρ ∈ S, (4 * R ^ ((5 : ℝ) / 4)) * ((m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4)) :=
          Finset.sum_le_sum hpt
      _ = (4 * R ^ ((5 : ℝ) / 4)) * ∑ ρ ∈ S, (m ρ : ℝ) / ‖ρ‖ ^ ((5 : ℝ) / 4) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * R ^ ((5 : ℝ) / 4)) * S_q := by
          gcongr
          exact hsum_q.sum_le_tsum S (fun _ _ ↦ by positivity)
      _ = 4 * S_q * R ^ ((5 : ℝ) / 4) := by ring
  -- Bound the log factor: `log(8 * (T.card + 1)) ≤ log(4 * C_cnt + 4) + 5 * R^(1/4)`.
  have hlogT : Real.log (8 * ((T.card : ℝ) + 1)) ≤
      Real.log (4 * C_cnt + 4) + 5 * R ^ ((1 : ℝ) / 4) := by
    have hR54 : 1 ≤ R ^ ((5 : ℝ) / 4) := Real.one_le_rpow hR1 (by norm_num)
    have hTle : 8 * ((T.card : ℝ) + 1) ≤ (4 * C_cnt + 4) * (2 * R ^ ((5 : ℝ) / 4)) := by
      have : (T.card : ℝ) + 1 ≤ (C_cnt + 1) * R ^ ((5 : ℝ) / 4) := by nlinarith
      nlinarith
    have hlogR : Real.log (2 * R ^ ((5 : ℝ) / 4)) ≤ 5 * R ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log (R ^ ((1 : ℝ) / 4)) ≤ R ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow hR0]
      rw [Real.log_rpow hR0] at h1
      linarith
    calc Real.log (8 * ((T.card : ℝ) + 1))
        ≤ Real.log ((4 * C_cnt + 4) * (2 * R ^ ((5 : ℝ) / 4))) :=
          Real.log_le_log (by positivity) hTle
      _ = Real.log (4 * C_cnt + 4) + Real.log (2 * R ^ ((5 : ℝ) / 4)) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (4 * C_cnt + 4) + 5 * R ^ ((1 : ℝ) / 4) := by linarith
  -- Assemble the full lower bound on `‖canonicalProd m z‖`.
  have hprod_lo : Real.exp (-(∑ ρ ∈ S, (m ρ : ℝ) *
      (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖))) ≤
      ‖∏ ρ ∈ S, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ‖ := by
    rw [norm_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
    gcongr with ρ hρ
    simpa [neg_mul] using hfac_lo ρ hρ
  have hexp_Lz_lo : Real.exp (-‖Lz‖) ≤ ‖Complex.exp Lz‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le (Complex.abs_re_le_norm Lz))
  have htotal_exp :
      (∑ ρ ∈ S, (m ρ : ℝ) * (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖)) + ‖Lz‖ ≤
        K * R ^ ((3 : ℝ) / 2) := by
    have hsplit_sum :
        ∑ ρ ∈ S, (m ρ : ℝ) * (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖) =
          (∑ ρ ∈ S, (m ρ : ℝ)) * Real.log (8 * ((T.card : ℝ) + 1)) +
            ∑ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hR_prod : R ^ ((5 : ℝ) / 4) * R ^ ((1 : ℝ) / 4) = R ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hR0]; norm_num
    have hR54_le : R ^ ((5 : ℝ) / 4) ≤ R ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hlogC_nn : 0 ≤ Real.log (4 * C_cnt + 4) := Real.log_nonneg (by linarith)
    have hterm1 : (∑ ρ ∈ S, (m ρ : ℝ)) * Real.log (8 * ((T.card : ℝ) + 1)) ≤
        C_cnt * (Real.log (4 * C_cnt + 4) + 5) * R ^ ((3 : ℝ) / 2) := by
      have h1 : (∑ ρ ∈ S, (m ρ : ℝ)) * Real.log (8 * ((T.card : ℝ) + 1)) ≤
          (C_cnt * R ^ ((5 : ℝ) / 4)) * (Real.log (4 * C_cnt + 4) + 5 * R ^ ((1 : ℝ) / 4)) := by
        refine mul_le_mul hN_le hlogT (Real.log_nonneg (by linarith)) (by positivity)
      calc (∑ ρ ∈ S, (m ρ : ℝ)) * Real.log (8 * ((T.card : ℝ) + 1))
          ≤ C_cnt * Real.log (4 * C_cnt + 4) * R ^ ((5 : ℝ) / 4) +
              5 * C_cnt * (R ^ ((5 : ℝ) / 4) * R ^ ((1 : ℝ) / 4)) := by linarith
        _ ≤ C_cnt * Real.log (4 * C_cnt + 4) * R ^ ((3 : ℝ) / 2) +
              5 * C_cnt * R ^ ((3 : ℝ) / 2) := by
            rw [hR_prod]
            gcongr
        _ = C_cnt * (Real.log (4 * C_cnt + 4) + 5) * R ^ ((3 : ℝ) / 2) := by ring
    rw [hsplit_sum]
    have hterm23 : ∑ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖) + ‖Lz‖ ≤ 6 * S_q * R ^ ((3 : ℝ) / 2) := by
      have : ∑ ρ ∈ S, (m ρ : ℝ) * (2 * R / ‖ρ‖) + ‖Lz‖ ≤ 6 * S_q * R ^ ((5 : ℝ) / 4) := by
        linarith
      exact this.trans (by gcongr)
    have hR32_nn : 0 ≤ R ^ ((3 : ℝ) / 2) := by positivity
    dsimp [K]
    nlinarith
  rw [hP_eq, norm_mul]
  calc Real.exp (-K * R ^ ((3 : ℝ) / 2))
      ≤ Real.exp (-((∑ ρ ∈ S, (m ρ : ℝ) *
          (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖)) + ‖Lz‖)) := by
        exact Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(∑ ρ ∈ S, (m ρ : ℝ) *
          (Real.log (8 * ((T.card : ℝ) + 1)) + 2 * R / ‖ρ‖))) * Real.exp (-‖Lz‖) := by
        rw [neg_add, Real.exp_add]
    _ ≤ ‖∏ ρ ∈ S, Complex.weierstrassFactor 1 (z / ρ) ^ m ρ‖ * ‖Complex.exp Lz‖ :=
        mul_le_mul hprod_lo hexp_Lz_lo (Real.exp_pos _).le (norm_nonneg _)

/-! ### 4. Main Hadamard factorization and logarithmic derivative theorems -/

/-- **Genus-one Hadamard factorization theorem**: every entire function `f : ℂ → ℂ` of order at
most `1` with `f 0 ≠ 0` factors as `f z = f 0 * exp (logDeriv f 0 * z) * ∏' ρ, E₁(z / ρ)^m(ρ)`. -/
theorem hadamard_factorization_orderLE_one {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) :
    ∀ z : ℂ, f z = f 0 * Complex.exp (logDeriv f 0 * z) *
      canonicalProd (analyticOrderNatAt f) z := by
  set m := analyticOrderNatAt f
  have hm0 : m 0 = 0 := by
    by_contra h
    exact hf0 ((analyticOrderNatAt_ne_zero_iff hf hf0 0).mp h)
  have hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using
      summable_analyticOrderNatAt_div_norm_rpow hf hord hf0 (α := (2 : ℝ)) (by norm_num)
  have hP_diff : Differentiable ℂ (canonicalProd m) :=
    differentiable_canonicalProd hm0 (finite_zeros_norm_le hf) hsum2
  have hf_an : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  have hP_an : AnalyticOnNhd ℂ (canonicalProd m) univ := fun w _ ↦ hP_diff.analyticAt w
  have hdiv_eq : MeromorphicOn.divisor f univ = MeromorphicOn.divisor (canonicalProd m) univ := by
    ext z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn (hf.analyticAt z)
      (mem_univ z), divisor_canonicalProd_eq hm0 (finite_zeros_norm_le hf) hsum2 z]
  have hU_sc : IsSimplyConnected (univ : Set ℂ) :=
    have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
    SimplyConnectedSpace.ofContractible _
  obtain ⟨H, hH_on, hfac⟩ := exists_differentiableOn_eqOn_mul_exp_of_divisor_eq hU_sc isOpen_univ
    hf_an hP_an ⟨0, mem_univ 0, hf0⟩ ⟨0, mem_univ 0, by simp⟩ hdiv_eq
  have hH_diff : Differentiable ℂ H := differentiableOn_univ.mp hH_on
  -- Show `exp (H z) = O(exp (‖z‖^(7/4)))` using the zero-avoiding circles and maximum modulus.
  obtain ⟨K, hK_pos, hcircle⟩ := exists_circle_lower_bound_canonicalProd hf hord hf0
  obtain ⟨C, hC1, hC⟩ := exists_global_exp_bound_of_orderLE_one hf hord (p := (3 : ℝ) / 2)
    (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hre_bound : ∀ z : ℂ,
      (H z).re ≤ Real.log C + ((2 : ℝ) ^ ((3 : ℝ) / 2) + K) * (‖z‖ + 1) ^ ((3 : ℝ) / 2) := by
    intro z
    set R := ‖z‖ + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
    obtain ⟨R', hR'_lo, hR'_hi, hP_lo⟩ := hcircle R hR1
    have hball : z ∈ ball (0 : ℂ) R' := by
      rw [mem_ball, dist_zero_right]; dsimp [R] at hR'_lo; linarith
    let B_sph := C * Real.exp (((2 : ℝ) ^ ((3 : ℝ) / 2) + K) * R ^ ((3 : ℝ) / 2))
    have hB_pos : 0 < B_sph := by positivity
    have hsph : ∀ w ∈ sphere (0 : ℂ) R', ‖Complex.exp (H w)‖ ≤ B_sph := by
      intro w hw
      have hw_norm : ‖w‖ = R' := by simpa [mem_sphere, dist_zero_right] using hw
      have hP_pos : 0 < ‖canonicalProd m w‖ := lt_of_lt_of_le (Real.exp_pos _) (hP_lo w hw)
      have hfw := hC w
      have hfeq : ‖f w‖ = ‖canonicalProd m w‖ * ‖Complex.exp (H w)‖ := by
        rw [hfac (mem_univ w), norm_mul]
      have hR'_pow : R' ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * R ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow zero_le_two (by linarith)]
        exact Real.rpow_le_rpow (by linarith) hR'_hi (by norm_num)
      have h1 : ‖Complex.exp (H w)‖ ≤
          (C * Real.exp (R' ^ ((3 : ℝ) / 2))) / Real.exp (-K * R ^ ((3 : ℝ) / 2)) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        calc ‖Complex.exp (H w)‖ * Real.exp (-K * R ^ ((3 : ℝ) / 2))
            ≤ ‖Complex.exp (H w)‖ * ‖canonicalProd m w‖ := by gcongr; exact hP_lo w hw
          _ = ‖f w‖ := by rw [hfeq, mul_comm]
          _ ≤ C * Real.exp (R' ^ ((3 : ℝ) / 2)) := by rwa [hw_norm] at hfw
      calc ‖Complex.exp (H w)‖
          ≤ C * Real.exp (R' ^ ((3 : ℝ) / 2) + K * R ^ ((3 : ℝ) / 2)) := by
            convert h1 using 1
            rw [mul_div_assoc, ← Real.exp_sub, neg_mul, sub_neg_eq_add]
        _ ≤ B_sph := by
            dsimp [B_sph]
            gcongr
            linarith
    have hlogB := hH_diff.re_le_log_of_forall_mem_sphere_norm_cexp_le hB_pos hsph hball
    rw [show Real.log B_sph = Real.log C + ((2 : ℝ) ^ ((3 : ℝ) / 2) + K) * R ^ ((3 : ℝ) / 2) by
      dsimp [B_sph]
      rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp]] at hlogB
    exact hlogB
  -- Upgrade to `(exp ∘ H) =O[cobounded ℂ] exp(‖z‖^(7/4))`.
  have hcexp_O : (fun z ↦ Complex.exp (H z)) =O[cobounded ℂ]
      (fun z ↦ Real.exp (‖z‖ ^ ((7 : ℝ) / 4))) := by
    let M₁ := ((2 : ℝ) ^ ((3 : ℝ) / 2) + K) * (2 : ℝ) ^ ((3 : ℝ) / 2)
    have hM₁_nn : 0 ≤ M₁ := by positivity
    have h1 : (fun z ↦ Complex.exp (H z)) =O[cobounded ℂ]
        (fun z ↦ Real.exp (M₁ * ‖z‖ ^ ((3 : ℝ) / 2))) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [eventually_cobounded_le_norm 1] with z hz1
      rw [Complex.norm_exp, Real.norm_eq_abs, Real.abs_exp,
        ← Real.exp_log hC_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpow : (‖z‖ + 1) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖z‖ ^ ((3 : ℝ) / 2) := by
        rw [← Real.mul_rpow zero_le_two (norm_nonneg z)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hpos : 0 ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) + K := by positivity
      have := hre_bound z
      dsimp [M₁]
      nlinarith [hpos, hpow]
    exact h1.trans (isBigO_exp_mul_norm_rpow (E := ℂ) M₁ (by norm_num : (3 : ℝ) / 2 < 7 / 4))
  -- Apply Borel–Carathéodory + affine Liouville.
  have hH_O : H =O[cobounded ℂ] (fun z ↦ ‖z‖ ^ ((7 : ℝ) / 4)) :=
    hH_diff.isBigO_of_cexp_isBigO (by norm_num) hcexp_O
  have hH_o : H =o[cobounded ℂ] (fun z ↦ z ^ 2) := by
    have hpow_o : (fun z : ℂ ↦ ‖z‖ ^ ((7 : ℝ) / 4)) =o[cobounded ℂ] (fun z : ℂ ↦ z ^ 2) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨L, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ L ^ (-(1 : ℝ) / 4) ≤ c := by
        refine ⟨max 1 (c⁻¹ ^ (4 : ℝ)), le_max_left _ _, ?_⟩
        have hc4 : 0 < c⁻¹ ^ (4 : ℝ) := by positivity
        have hle : (max 1 (c⁻¹ ^ (4 : ℝ))) ^ (-(1 : ℝ) / 4) ≤ (c⁻¹ ^ (4 : ℝ)) ^ (-(1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_nonpos hc4 (le_max_right _ _) (by norm_num)
        rw [← Real.rpow_mul (by positivity), show (4 : ℝ) * (-(1 : ℝ) / 4) = -1 by norm_num,
          Real.rpow_neg_one, inv_inv] at hle
        exact hle
      filter_upwards [eventually_cobounded_le_norm L] with z hzL
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hL.1) hzL
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_pow]
      have h1 : ‖z‖ ^ ((7 : ℝ) / 4) = ‖z‖ ^ (-(1 : ℝ) / 4) * ‖z‖ ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hz0]; norm_num
      have h2 : ‖z‖ ^ (-(1 : ℝ) / 4) ≤ c :=
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hL.1) hzL (by norm_num)).trans hL.2
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact hH_O.trans_isLittleO hpow_o
  have hH_aff : ∀ z : ℂ, H z = H 0 + deriv H 0 * z := hH_diff.eq_affine_of_isLittleO_sq hH_o
  -- Identify `exp (H 0) = f 0` and `deriv H 0 = logDeriv f 0`.
  have hexpH0 : Complex.exp (H 0) = f 0 := by
    have := hfac (mem_univ 0)
    simpa using this.symm
  have hderivP0 : logDeriv (canonicalProd m) 0 = 0 := by
    have hhs := hasSum_logDeriv_canonicalProd hm0 (finite_zeros_norm_le hf) hsum2 hm0
    have hzero : ∀ ρ : ℂ, (m ρ : ℂ) * (((0 : ℂ) - ρ)⁻¹ + ρ⁻¹) = 0 := fun ρ ↦ by
      simp
    have h0 : HasSum (fun ρ : ℂ ↦ (m ρ : ℂ) * (((0 : ℂ) - ρ)⁻¹ + ρ⁻¹)) 0 := by
      simp_rw [hzero]; exact hasSum_zero
    exact hhs.unique h0
  have hderivH0 : deriv H 0 = logDeriv f 0 := by
    have heq : f = fun z ↦ canonicalProd m z * Complex.exp (H z) :=
      funext fun z ↦ hfac (mem_univ z)
    rw [heq, logDeriv_fun_mul (f := canonicalProd m) (g := fun w ↦ Complex.exp (H w)) 0 (by simp)
        (Complex.exp_ne_zero _) (hP_diff 0) (hH_diff 0).cexp,
      hderivP0, zero_add, logDeriv_apply, deriv_cexp (hH_diff 0),
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  intro z
  have hfz : f z = canonicalProd m z * Complex.exp (H z) := hfac (mem_univ z)
  rw [hfz, hH_aff z, Complex.exp_add, hexpH0, hderivH0]
  ring

/-- Summability of the Hadamard partial-fraction terms `(m ρ) * ((z - ρ)⁻¹ + ρ⁻¹)`. -/
theorem summable_hadamard_logDeriv_term {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) {z : ℂ} (hz : f z ≠ 0) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹)) := by
  have hm0 : analyticOrderNatAt f 0 = 0 := by
    by_contra h; exact hf0 ((analyticOrderNatAt_ne_zero_iff hf hf0 0).mp h)
  have hmz : analyticOrderNatAt f z = 0 := by
    by_contra h; exact hz ((analyticOrderNatAt_ne_zero_iff hf hf0 z).mp h)
  have hsum2 : Summable (fun ρ : ℂ ↦ (analyticOrderNatAt f ρ : ℝ) / ‖ρ‖ ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using
      summable_analyticOrderNatAt_div_norm_rpow hf hord hf0 (α := (2 : ℝ)) (by norm_num)
  exact (hasSum_logDeriv_canonicalProd hm0 (finite_zeros_norm_le hf) hsum2 hmz).summable

/-- **Hadamard partial-fraction expansion of the logarithmic derivative**:
`logDeriv f z = logDeriv f 0 + ∑' ρ, m(ρ) * ((z - ρ)⁻¹ + ρ⁻¹)` whenever `f z ≠ 0`. -/
theorem logDeriv_eq_hadamard_tsum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hord : OrderLE f 1) (hf0 : f 0 ≠ 0) {z : ℂ} (hz : f z ≠ 0) :
    logDeriv f z = logDeriv f 0 +
      ∑' ρ : ℂ, (analyticOrderNatAt f ρ : ℂ) * ((z - ρ)⁻¹ + ρ⁻¹) := by
  set m := analyticOrderNatAt f
  have hm0 : m 0 = 0 := by
    by_contra h; exact hf0 ((analyticOrderNatAt_ne_zero_iff hf hf0 0).mp h)
  have hmz : m z = 0 := by
    by_contra h; exact hz ((analyticOrderNatAt_ne_zero_iff hf hf0 z).mp h)
  have hsum2 : Summable (fun ρ : ℂ ↦ (m ρ : ℝ) / ‖ρ‖ ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using
      summable_analyticOrderNatAt_div_norm_rpow hf hord hf0 (α := (2 : ℝ)) (by norm_num)
  have hP_diff : Differentiable ℂ (canonicalProd m) :=
    differentiable_canonicalProd hm0 (finite_zeros_norm_le hf) hsum2
  have hfac := hadamard_factorization_orderLE_one hf hord hf0
  have hPz : canonicalProd m z ≠ 0 := by
    intro h0
    exact hz (by rw [hfac z, h0, mul_zero])
  have hhs := hasSum_logDeriv_canonicalProd hm0 (finite_zeros_norm_le hf) hsum2 hmz
  conv_lhs => rw [funext hfac]
  rw [logDeriv_fun_mul (f := fun w ↦ f 0 * Complex.exp (logDeriv f 0 * w)) (g := canonicalProd m)
      z (mul_ne_zero hf0 (Complex.exp_ne_zero _)) hPz
      (differentiableAt_const _ |>.mul (differentiableAt_const _ |>.mul differentiableAt_id).cexp)
      (hP_diff z),
    logDeriv_const_mul (f := fun w ↦ Complex.exp (logDeriv f 0 * w)) z (f 0) hf0,
    logDeriv_apply, deriv_cexp ((differentiableAt_const _).mul differentiableAt_id),
    deriv_const_mul_field, deriv_id'', mul_one,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), hhs.tsum_eq]

end TauCeti
