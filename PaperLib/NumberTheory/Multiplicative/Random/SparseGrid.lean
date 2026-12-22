/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Multiplicative.Random.FourthMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Dyadic Maximal $L^4$ Inequality and Lau--Tenenbaum--Wu Sparse-Grid Interpolation

This module lifts the short-interval fourth-moment bounds from
`PaperLib.NumberTheory.Multiplicative.Random.FourthMoments` via dyadic $L^4$ chaining to a
uniform maximal inequality over integer intervals, and proves the Lau--Tenenbaum--Wu sparse-grid
interpolation theorem on the super-exponential grid $x_i = \lfloor \exp(i^{c_0}) \rfloor_+$,
all under standard Lean axioms.

## Main definitions

- `RandomMultiplicative.sparseGridExp`: explicit sparse-grid exponent
  $c_0(A) = \frac{1}{6(4 A + 20)}$.
- `RandomMultiplicative.sparseGridPoint`: sparse-grid integer test point
  $x_i = \lfloor \exp(i^{c_0}) \rfloor_+$.

## Main results

- `RandomMultiplicative.IsRandomMultiplicative.integral_sup'_Ioc_partialSum_sub_pow_four_le`:
  dyadic maximal $L^4$ inequality over integer intervals $(U, U + N]$.
- `RandomMultiplicative.sparseGridExp_pos`, `RandomMultiplicative.sparseGridExp_lt_one`:
  positivity and unit-interval upper bound $c_0(A) \in (0, 1)$ for $A > 0$.
- `RandomMultiplicative.IsRandomMultiplicative.sparseGrid_interpolation`,
  `RandomMultiplicative.IsRandomMultiplicative.sparseGrid_interpolation_at`,
  `RandomMultiplicative.IsRandomMultiplicative.exists_sparseGrid_interpolation`:
  Lau--Tenenbaum--Wu sparse-grid interpolation theorem for any valid exponent
  $c_0 \in (0, 1 / (12 A + 56))$, together with its explicit-exponent and existential forms.

## References

- Y.-K. Lau, G. Tenenbaum, and J. Wu, *On mean values of random multiplicative functions*,
  Proc. Amer. Math. Soc. (2013).
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real Topology

namespace RandomMultiplicative

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

private lemma measurable_partialSum (hf : IsRandomMultiplicative μ f) (x : ℝ) :
    Measurable (partialSum f x) := by
  have hfun : partialSum f x = fun ω ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω :=
    funext fun ω ↦ partialSum_apply f x ω
  rw [hfun]
  exact Finset.measurable_sum _ fun n _ ↦ hf.measurable n

private lemma norm_partialSum_le (hf : IsRandomMultiplicative μ f) (x : ℝ) (ω : Ω) :
    ‖partialSum f x ω‖ ≤ (⌊x⌋₊ : ℝ) := by
  rw [partialSum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n ω‖
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω
    _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]

private lemma measurable_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ F i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hF a (Finset.mem_singleton_self a)
  | cons a t _ hst ih =>
    simp only [Finset.sup'_cons hst]
    exact (hF a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h4
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
  push_cast at hlog4
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have he1_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log zero_lt_two he1_gt2.le

private lemma nat_clog_two_bounds {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 2 ^ Nat.clog 2 N ∧ 2 ^ Nat.clog 2 N ≤ 2 * N := by
  refine ⟨Nat.le_pow_clog one_lt_two N, ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp
  · have hK1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos one_lt_two hN2
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      by_contra hge
      push Not at hge
      have hclog : Nat.clog 2 N ≤ Nat.clog 2 N - 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
      omega
    calc 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hK1]
      _ ≤ 2 * N := by omega

private lemma finset_sup'_pow_four_le_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (φ : ι → ℝ) (hφ : ∀ j ∈ s, 0 ≤ φ j) :
    (s.sup' hs φ) ^ 4 ≤ ∑ j ∈ s, (φ j) ^ 4 := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t _ ht ih =>
    rw [Finset.sup'_cons ht, Finset.sum_cons]
    have h1 : 0 ≤ φ a := hφ a (Finset.mem_cons_self a t)
    have h2 : 0 ≤ t.sup' ht φ :=
      (hφ ht.choose (Finset.mem_cons_of_mem ht.choose_spec)).trans
        (Finset.le_sup' φ ht.choose_spec)
    have hmax : max (φ a) (t.sup' ht φ) ^ 4 ≤ (φ a) ^ 4 + (t.sup' ht φ) ^ 4 := by
      rcases le_total (φ a) (t.sup' ht φ) with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg h1 4]
      · rw [max_eq_left h]; linarith [pow_nonneg h2 4]
    have hih := ih fun j hj ↦ hφ j (Finset.mem_cons_of_mem hj)
    exact hmax.trans (by gcongr)

private lemma eLpNorm_four_toReal_eq {h : Ω → ℝ} (hh_nn : ∀ ω, 0 ≤ h ω) (hh_lp : MemLp h 4 μ) :
    (eLpNorm h 4 μ).toReal = (∫ ω, (h ω) ^ 4 ∂μ) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hh_lp.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint_h4 : Integrable (fun ω ↦ (h ω) ^ 4) μ := by
    have := hh_lp.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hh_nn _)] using this
  have hlint : (∫⁻ ω, ‖h ω‖ₑ ^ (4 : ℝ) ∂μ) = ∫⁻ ω, ENNReal.ofReal ((h ω) ^ 4) ∂μ := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_of_nonneg (hh_nn ω), ENNReal.ofReal_rpow_of_nonneg (hh_nn ω) (by norm_num),
      Real.rpow_ofNat]
  rw [hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint_h4 (Eventually.of_forall fun ω ↦ by positivity),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ by positivity)]

private lemma geom_sum_two_rpow_div_twelve_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ ((k : ℝ) / 12) ≤
      (2 : ℝ) ^ 6 * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12) := by
  let r : ℝ := (2 : ℝ) ^ (1 / 12 : ℝ)
  have hr_gt1 : 1 < r := Real.one_lt_rpow one_lt_two (by norm_num)
  have hgeom_eq : ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ ((k : ℝ) / 12) =
      (r ^ (K + 1) - 1) / (r - 1) := by
    have hterm : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℝ) / 12) = r ^ k := fun k ↦ by
      dsimp [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 12 : ℝ)) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    simp_rw [hterm]
    rw [geom_sum_eq hr_gt1.ne']
  have hr_sub : (1 : ℝ) / 24 ≤ r - 1 := by
    have hexp : r = Real.exp (Real.log 2 / 12) := by
      dsimp [r]; rw [Real.rpow_def_of_pos two_pos]; ring_nf
    have h1 := Real.add_one_le_exp (Real.log 2 / 12)
    have hlog2 := one_half_le_log_two
    linarith
  rw [hgeom_eq, div_le_iff₀ (by linarith)]
  have hrK : r ^ (K + 1) = (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12) := by
    dsimp [r]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 12 : ℝ)) (K + 1), ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rw [hrK]
  have hpos_pow : 0 ≤ (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12) := Real.rpow_nonneg zero_le_two _
  nlinarith

private lemma dyadic_chaining_bound (g : ℕ → ℂ) (K : ℕ) :
    let Δ : ℕ → ℝ := fun k ↦
      Finset.sup' (Finset.Icc 1 (2 ^ (K - k))) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
        (fun j ↦ ‖g (j * 2 ^ k) - g ((j - 1) * 2 ^ k)‖)
    ∀ d ≤ K, ∀ a < 2 ^ (K - d), ∀ m ≤ 2 ^ d,
      (m = 2 ^ d → ‖g (a * 2 ^ d + m) - g (a * 2 ^ d)‖ ≤ Δ d) ∧
        (m < 2 ^ d → ‖g (a * 2 ^ d + m) - g (a * 2 ^ d)‖ ≤ ∑ k ∈ Finset.range d, Δ k) := by
  intro Δ d
  induction d with
  | zero =>
    intro _ a _ m hm
    refine ⟨fun hm1 ↦ ?_, fun hm0 ↦ ?_⟩
    · subst hm1
      have hmem : a + 1 ∈ Finset.Icc 1 (2 ^ (K - 0)) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := Finset.le_sup' (s := Finset.Icc 1 (2 ^ (K - 0)))
        (fun j : ℕ ↦ ‖g (j * 2 ^ 0) - g ((j - 1) * 2 ^ 0)‖) hmem
      dsimp only [Δ]
      simpa using hle
    · have : m = 0 := by omega
      subst this; simp
  | succ d ih =>
    intro hdK a ha m hm
    have hΔd_nn : 0 ≤ Δ d :=
      (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖g (j * 2 ^ d) - g ((j - 1) * 2 ^ d)‖)
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩))
    refine ⟨fun hm_eq ↦ ?_, fun hm_lt ↦ ?_⟩
    · subst hm_eq
      have hmem : a + 1 ∈ Finset.Icc 1 (2 ^ (K - (d + 1))) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := Finset.le_sup'
        (fun j ↦ ‖g (j * 2 ^ (d + 1)) - g ((j - 1) * 2 ^ (d + 1))‖) hmem
      have heq1 : (a + 1) * 2 ^ (d + 1) = a * 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have heq2 : (a + 1 - 1) * 2 ^ (d + 1) = a * 2 ^ (d + 1) := by simp
      rwa [heq1, heq2] at hle
    · have hexp_eq : 2 ^ (K - d) = 2 * 2 ^ (K - (d + 1)) := by
        rw [← pow_succ', show K - (d + 1) + 1 = K - d by omega]
      by_cases hm_half : m < 2 ^ d
      · have ha' : 2 * a < 2 ^ (K - d) := by omega
        have hih := (ih (by omega) (2 * a) ha' m hm_half.le).2 hm_half
        have heq_base : (2 * a) * 2 ^ d = a * 2 ^ (d + 1) := by ring
        rw [heq_base] at hih
        rw [Finset.sum_range_succ]
        linarith
      · set m' := m - 2 ^ d
        have hm'_lt : m' < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have ha' : 2 * a + 1 < 2 ^ (K - d) := by omega
        have hih := (ih (by omega) (2 * a + 1) ha' m' hm'_lt.le).2 hm'_lt
        have heq_top : (2 * a + 1) * 2 ^ d + m' = a * 2 ^ (d + 1) + m := by
          have : m = 2 ^ d + m' := by omega
          calc (2 * a + 1) * 2 ^ d + m' = a * (2 * 2 ^ d) + (2 ^ d + m') := by ring
            _ = a * 2 ^ (d + 1) + m := by rw [← this]; ring
        have heq_bot : (2 * a + 1 - 1) * 2 ^ d = a * 2 ^ (d + 1) := by simp; ring
        have hmem_step : 2 * a + 1 ∈ Finset.Icc 1 (2 ^ (K - d)) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hstep := Finset.le_sup'
          (fun j ↦ ‖g (j * 2 ^ d) - g ((j - 1) * 2 ^ d)‖) hmem_step
        rw [heq_bot] at hstep
        have htri : ‖g (a * 2 ^ (d + 1) + m) - g (a * 2 ^ (d + 1))‖ ≤
            ‖g ((2 * a + 1) * 2 ^ d + m') - g ((2 * a + 1) * 2 ^ d)‖ +
              ‖g ((2 * a + 1) * 2 ^ d) - g (a * 2 ^ (d + 1))‖ := by
          rw [← heq_top]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [Finset.sum_range_succ]
        linarith

/-- **Dyadic maximal $L^4$ inequality:** for all integers $U \ge 0$ and $N \ge 1$,
$\int \max_{U < m \le U + N} \|M_f(m) - M_f(U)\|^4 \, d\mu \le
2^{96} (U + N)^{2/3} N^{4/3} (\log(2(U + N)))^{52/3}$. -/
theorem IsRandomMultiplicative.integral_sup'_Ioc_partialSum_sub_pow_four_le
    (hf : IsRandomMultiplicative μ f) (U : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∫ ω, (Finset.sup' (Finset.Ioc U (U + N))
        ⟨U + N, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
        (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) ^ 4 ∂μ) ≤
      (2 : ℝ) ^ 96 * ((U + N : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ) *
        (Real.log (2 * ((U + N : ℕ) : ℝ))) ^ (52 / 3 : ℝ) := by
  -- Step 1: Set dyadic ceiling `K = ⌈log₂ N⌉` and clamped increment `S` / scale maxima `Δ`.
  have := hf.isProbabilityMeasure
  let V := U + N
  have hV1 : 1 ≤ V := by omega
  let K := Nat.clog 2 N
  obtain ⟨hN_le_2K, h2K_le_2N⟩ := nat_clog_two_bounds hN
  let S : ℕ → Ω → ℂ := fun m ω ↦ partialSum f (U + min m N) ω - partialSum f U ω
  let Δ : ℕ → Ω → ℝ := fun k ω ↦
    Finset.sup' (Finset.Icc 1 (2 ^ (K - k))) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
      (fun j ↦ ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖)
  have hS_meas : ∀ m, Measurable (S m) := fun m ↦
    (measurable_partialSum hf _).sub (measurable_partialSum hf _)
  have hΔ_meas : ∀ k, Measurable (Δ k) := fun k ↦
    measurable_finset_sup' _ _ fun _ _ ↦ ((hS_meas _).sub (hS_meas _)).norm
  have hΔ_nn : ∀ k ω, 0 ≤ Δ k ω := fun k ω ↦
    (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩))
  have hpt_max : ∀ ω : Ω,
      Finset.sup' (Finset.Ioc U (U + N)) ⟨U + N, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
        (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖) ≤
      ∑ k ∈ Finset.range (K + 1), Δ k ω := by
    intro ω
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    rcases Finset.mem_Ioc.mp hm with ⟨hmU, hmV⟩
    let d := m - U
    have hd_le_N : d ≤ N := by omega
    have hm_eq : U + min d N = m := by omega
    have hS0 : S 0 ω = 0 := by simp [S]
    have hchain := dyadic_chaining_bound (fun r ↦ S r ω) K K le_rfl 0
      (by simp) d (hd_le_N.trans hN_le_2K)
    rw [zero_mul, zero_add, hS0, sub_zero] at hchain
    have hd_le_sum : ‖S d ω‖ ≤ ∑ k ∈ Finset.range (K + 1), Δ k ω := by
      rcases eq_or_lt_of_le (hd_le_N.trans hN_le_2K) with heq | hlt
      · have h1 := hchain.1 heq
        rw [Finset.sum_range_succ]
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, Δ k ω :=
          Finset.sum_nonneg fun k _ ↦ hΔ_nn k ω
        linarith
      · have h1 := hchain.2 hlt
        rw [Finset.sum_range_succ]
        linarith [hΔ_nn K ω]
    have hcast : (U : ℝ) + ((min d N : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    dsimp only [S] at hd_le_sum
    rwa [hcast] at hd_le_sum
  -- Step 2: Establish uniform $L^4$ bounds on `Δ k` via short-interval fourth moments.
  have hS_bound : ∀ m, ∃ B : ℝ, ∀ ω, ‖S m ω‖ ≤ B := fun m ↦
    ⟨(((U + min m N : ℕ) : ℝ) + (U : ℝ)), fun ω ↦ by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have hcast : (U : ℝ) + ((min m N : ℕ) : ℝ) = ((U + min m N : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast]
        simpa only [Nat.floor_natCast] using norm_partialSum_le hf ((U + min m N : ℕ) : ℝ) ω
      · simpa only [Nat.floor_natCast] using norm_partialSum_le hf (U : ℝ) ω⟩
  have hΔ_memLp : ∀ k, MemLp (Δ k) 4 μ := fun k ↦ by
    have hB : ∃ B : ℝ, ∀ ω, ‖Δ k ω‖ ≤ B := by
      let S_idx := Finset.Icc 1 (2 ^ (K - k))
      have hne : S_idx.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩⟩
      let B_j : ℕ → ℝ := fun j ↦
        (hS_bound (j * 2 ^ k)).choose + (hS_bound ((j - 1) * 2 ^ k)).choose
      have hB_j : ∀ j ω, ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ≤ B_j j := fun j ω ↦
        (norm_sub_le _ _).trans (add_le_add ((hS_bound (j * 2 ^ k)).choose_spec ω)
          ((hS_bound ((j - 1) * 2 ^ k)).choose_spec ω))
      refine ⟨S_idx.sup' hne B_j, fun ω ↦ ?_⟩
      rw [Real.norm_of_nonneg (hΔ_nn k ω)]
      exact Finset.sup'_le _ _ fun j hj ↦ (hB_j j ω).trans (Finset.le_sup' B_j hj)
    obtain ⟨B, hB⟩ := hB
    exact MemLp.of_bound (hΔ_meas k).aestronglyMeasurable B (Eventually.of_forall hB)
  have hsum_memLp : MemLp (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Δ k ω) 4 μ :=
    memLp_finsetSum (Finset.range (K + 1)) fun k _ ↦ hΔ_memLp k
  have hmink : eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Δ k ω) 4 μ ≤
      ∑ k ∈ Finset.range (K + 1), eLpNorm (Δ k) 4 μ := by
    have heq : (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Δ k ω) =
        ∑ k ∈ Finset.range (K + 1), Δ k := by ext ω; simp
    rw [heq]
    exact eLpNorm_sum_le (by norm_num)
  have hΔ4_int : ∀ k, (∫ ω, (Δ k ω) ^ 4 ∂μ) ≤
      (2 : ℝ) ^ (K - k) * ((2 : ℝ) ^ 70 * (V : ℝ) ^ (2 / 3 : ℝ) *
        ((2 ^ k : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ)) := by
    intro k
    have hsup4 : ∀ ω : Ω, (Δ k ω) ^ 4 ≤
        ∑ j ∈ Finset.Icc 1 (2 ^ (K - k)), ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ^ 4 :=
      fun ω ↦ finset_sup'_pow_four_le_sum _ _ _ fun _ _ ↦ norm_nonneg _
    have hint_j : ∀ j ∈ Finset.Icc 1 (2 ^ (K - k)),
        Integrable (fun ω ↦ ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ^ 4) μ := by
      intro j _
      obtain ⟨B₁, hB₁⟩ := hS_bound (j * 2 ^ k)
      obtain ⟨B₂, hB₂⟩ := hS_bound ((j - 1) * 2 ^ k)
      exact Integrable.of_bound
        ((((hS_meas _).sub (hS_meas _)).norm).pow_const 4).aestronglyMeasurable
        ((B₁ + B₂) ^ 4) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (add_le_add (hB₁ ω) (hB₂ ω))) 4)
    have hint_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (2 ^ (K - k)),
        ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ^ 4) μ :=
      integrable_finsetSum _ hint_j
    have hΔ4_meas : Integrable (fun ω ↦ (Δ k ω) ^ 4) μ := by
      have := (hΔ_memLp k).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hΔ_nn k _)] using this
    calc (∫ ω, (Δ k ω) ^ 4 ∂μ)
        ≤ ∫ ω, (∑ j ∈ Finset.Icc 1 (2 ^ (K - k)),
            ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ^ 4) ∂μ :=
          integral_mono hΔ4_meas hint_sum hsup4
      _ = ∑ j ∈ Finset.Icc 1 (2 ^ (K - k)),
            ∫ ω, ‖S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω‖ ^ 4 ∂μ :=
          integral_finsetSum _ hint_j
      _ ≤ ∑ _j ∈ Finset.Icc 1 (2 ^ (K - k)),
            ((2 : ℝ) ^ 70 * (V : ℝ) ^ (2 / 3 : ℝ) *
              ((2 ^ k : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          let a' := U + min ((j - 1) * 2 ^ k) N
          let b' := U + min (j * 2 ^ k) N
          have hab' : a' ≤ b' := by
            have : (j - 1) * 2 ^ k ≤ j * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
            omega
          have hb'V : b' ≤ V := by dsimp [b', V]; omega
          have hdiff : b' - a' ≤ 2 ^ k := by
            have h1 : j * 2 ^ k = (j - 1) * 2 ^ k + 2 ^ k := by
              conv_lhs => rw [← Nat.sub_add_cancel hj1]
              ring
            have hmin : min (j * 2 ^ k) N ≤ min ((j - 1) * 2 ^ k) N + 2 ^ k := by
              rw [h1]
              rcases le_total ((j - 1) * 2 ^ k) N with hle | hle
              · rw [min_eq_left hle]; exact min_le_left _ _
              · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) (Nat.le_add_right N _)
            dsimp [a', b']
            omega
          have hb'1 : 1 ≤ b' := by
            dsimp [b']
            have hj2k : 1 ≤ j * 2 ^ k := Nat.mul_pos hj1 (Nat.two_pow_pos k)
            omega
          have hsub_eq : ∀ ω, S (j * 2 ^ k) ω - S ((j - 1) * 2 ^ k) ω =
              partialSum f b' ω - partialSum f a' ω := fun ω ↦ by
            dsimp only [S, a', b']
            push_cast
            ring
          simp_rw [hsub_eq]
          refine (hf.integral_norm_partialSum_sub_pow_four_le hab' hb'1).trans ?_
          have hlog_mono : Real.log (2 * (b' : ℝ)) ≤ Real.log (2 * (V : ℝ)) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (show 2 * b' ≤ 2 * V by omega))
          have hlog_b'_nn : 0 ≤ Real.log (2 * (b' : ℝ)) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * b' by omega))
          gcongr
      _ = (2 : ℝ) ^ (K - k) * ((2 : ℝ) ^ 70 * (V : ℝ) ^ (2 / 3 : ℝ) *
            ((2 ^ k : ℕ) : ℝ) ^ (4 / 3 : ℝ) * (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
  -- Step 3: Take fourth roots to bound `‖Δ k‖_{L^4}` and sum the geometric series in `k`.
  let M_const : ℝ := (2 : ℝ) ^ (70 / 4 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) *
    (2 : ℝ) ^ ((K : ℝ) / 4) * (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ)
  have hV_pos : (0 : ℝ) < V := Nat.cast_pos.mpr hV1
  have hlogV_pos : 0 < Real.log (2 * (V : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * V))
  have hM_nn : 0 ≤ M_const := by positivity
  have hΔ_lp_le : ∀ k ∈ Finset.range (K + 1),
      (eLpNorm (Δ k) 4 μ).toReal ≤ M_const * (2 : ℝ) ^ ((k : ℝ) / 12) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eLpNorm_four_toReal_eq (hΔ_nn k) (hΔ_memLp k)]
    have h4 := hΔ4_int k
    have hpow := Real.rpow_le_rpow (integral_nonneg fun ω ↦ by positivity) h4
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine hpow.trans_eq ?_
    have h2K_sub : (2 : ℝ) ^ (K - k) = (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (K - k), Nat.cast_sub hkK, Real.rpow_sub two_pos,
        Real.rpow_neg zero_le_two, div_eq_mul_inv]
    have h2k_pow : ((2 ^ k : ℕ) : ℝ) ^ (4 / 3 : ℝ) = (2 : ℝ) ^ ((4 / 3 : ℝ) * (k : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
      ring_nf
    rw [h2K_sub, h2k_pow]
    have hcomb : (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) *
        ((2 : ℝ) ^ 70 * (V : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ ((4 / 3 : ℝ) * (k : ℝ)) *
          (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ)) =
        (2 : ℝ) ^ (70 : ℝ) * (V : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (K : ℝ) *
          (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ) * (2 : ℝ) ^ ((1 / 3 : ℝ) * (k : ℝ)) := by
      have h2_70 : (2 : ℝ) ^ 70 = (2 : ℝ) ^ (70 : ℝ) := (Real.rpow_natCast (2 : ℝ) 70).symm
      rw [h2_70]
      have h2k_merge : (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ ((4 / 3 : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ ((1 / 3 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) *
            ((2 : ℝ) ^ (70 : ℝ) * (V : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ ((4 / 3 : ℝ) * (k : ℝ)) *
              (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ))
          = (2 : ℝ) ^ (70 : ℝ) * (V : ℝ) ^ (2 / 3 : ℝ) * (2 : ℝ) ^ (K : ℝ) *
              (Real.log (2 * (V : ℝ))) ^ (52 / 3 : ℝ) *
              ((2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ ((4 / 3 : ℝ) * (k : ℝ))) := by ring
        _ = _ := by rw [h2k_merge]
    rw [hcomb, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hV_pos.le,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hlogV_pos.le,
      ← Real.rpow_mul zero_le_two]
    dsimp only [M_const]
    have hexp1 : (70 : ℝ) * (1 / 4) = 70 / 4 := by norm_num
    have hexp2 : (2 / 3 : ℝ) * (1 / 4) = 1 / 6 := by norm_num
    have hexp3 : (K : ℝ) * (1 / 4) = (K : ℝ) / 4 := by ring
    have hexp4 : (52 / 3 : ℝ) * (1 / 4) = 13 / 3 := by norm_num
    have hexp5 : (1 / 3 : ℝ) * (k : ℝ) * (1 / 4) = (k : ℝ) / 12 := by ring
    rw [hexp1, hexp2, hexp3, hexp4, hexp5]
  -- Step 4: Apply $L^4$ Minkowski inequality and raise the resulting $L^4$ bound to power 4.
  let hs_ne : (Finset.Ioc U (U + N)).Nonempty :=
    ⟨U + N, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
  have hmax_meas : Measurable (fun ω ↦ Finset.sup' (Finset.Ioc U (U + N)) hs_ne
      (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) :=
    measurable_finset_sup' (Finset.Ioc U (U + N)) hs_ne fun _ _ ↦
      ((measurable_partialSum hf _).sub (measurable_partialSum hf _)).norm
  have hmax_nn : ∀ ω, 0 ≤ Finset.sup' (Finset.Ioc U (U + N)) hs_ne
      (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖) := fun ω ↦
    (norm_nonneg _).trans (Finset.le_sup'
      (fun m : ℕ ↦ ‖partialSum f (m : ℝ) ω - partialSum f (U : ℝ) ω‖)
      (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))
  have hmax_memLp : MemLp (fun ω ↦ Finset.sup' (Finset.Ioc U (U + N)) hs_ne
      (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) 4 μ := by
    refine MemLp.mono' hsum_memLp hmax_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hmax_nn ω)]
    exact hpt_max ω
  have hmax_le_sum : (eLpNorm (fun ω ↦ Finset.sup' (Finset.Ioc U (U + N)) hs_ne
      (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) 4 μ).toReal ≤
      ∑ k ∈ Finset.range (K + 1), (eLpNorm (Δ k) 4 μ).toReal := by
    have heLp_le : eLpNorm (fun ω ↦ Finset.sup' (Finset.Ioc U (U + N)) hs_ne
        (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) 4 μ ≤
        eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (K + 1), Δ k ω) 4 μ :=
      eLpNorm_mono_ae hmax_meas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hmax_nn ω),
          Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hΔ_nn k ω)]
        exact hpt_max ω)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun k _ ↦ (hΔ_memLp k).eLpNorm_ne_top)
      (heLp_le.trans hmink)
    rwa [ENNReal.toReal_sum fun k _ ↦ (hΔ_memLp k).eLpNorm_ne_top] at htoReal
  have htot_lp : (eLpNorm (fun ω ↦ Finset.sup' (Finset.Ioc U (U + N))
      ⟨U + N, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
      (fun m ↦ ‖partialSum f m ω - partialSum f U ω‖)) 4 μ).toReal ≤
      (2 : ℝ) ^ (24 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) *
        (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by
    calc (eLpNorm _ 4 μ).toReal
        ≤ ∑ k ∈ Finset.range (K + 1), (eLpNorm (Δ k) 4 μ).toReal := hmax_le_sum
      _ ≤ ∑ k ∈ Finset.range (K + 1), M_const * (2 : ℝ) ^ ((k : ℝ) / 12) :=
          Finset.sum_le_sum hΔ_lp_le
      _ = M_const * ∑ k ∈ Finset.range (K + 1), (2 : ℝ) ^ ((k : ℝ) / 12) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ M_const * ((2 : ℝ) ^ 6 * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left (geom_sum_two_rpow_div_twelve_le K) hM_nn
      _ ≤ (2 : ℝ) ^ (24 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) *
            (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by
          have h2K_rpow : (2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12) ≤
              (2 : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
            have h2K_real : (2 : ℝ) ^ (K : ℝ) ≤ 2 * (N : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast h2K_le_2N
            have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have h1 : (2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12) =
                (2 : ℝ) ^ (1 / 12 : ℝ) * ((2 : ℝ) ^ (K : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
            rw [h1]
            have h2 : ((2 : ℝ) ^ (K : ℝ)) ^ (1 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2K_real (by norm_num)
            rw [Real.mul_rpow zero_le_two hN_pos.le] at h2
            calc (2 : ℝ) ^ (1 / 12 : ℝ) * ((2 : ℝ) ^ (K : ℝ)) ^ (1 / 3 : ℝ)
                ≤ (2 : ℝ) ^ (1 / 12 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two _)
              _ = ((2 : ℝ) ^ (1 / 12 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ)) *
                  (N : ℝ) ^ (1 / 3 : ℝ) := by ring
              _ = (2 : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
                  rw [← Real.rpow_add two_pos]; norm_num
          dsimp only [M_const]
          have h2_6 : (2 : ℝ) ^ 6 = (2 : ℝ) ^ (6 : ℝ) := (Real.rpow_natCast (2 : ℝ) 6).symm
          rw [h2_6]
          calc (2 : ℝ) ^ (70 / 4 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) * (2 : ℝ) ^ ((K : ℝ) / 4) *
                (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) *
                ((2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12))
              = (2 : ℝ) ^ (70 / 4 : ℝ) * (2 : ℝ) ^ (6 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) *
                  ((2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / 12)) *
                  (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by ring
            _ ≤ (2 : ℝ) ^ (70 / 4 : ℝ) * (2 : ℝ) ^ (6 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) *
                  ((2 : ℝ) ^ (5 / 12 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
                  (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by gcongr
            _ = ((2 : ℝ) ^ (70 / 4 : ℝ) * (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (5 / 12 : ℝ)) *
                  (V : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) *
                  (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by ring
            _ ≤ (2 : ℝ) ^ (24 : ℝ) * (V : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) *
                  (Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ) := by
                have h2_le : (2 : ℝ) ^ (70 / 4 : ℝ) * (2 : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ (5 / 12 : ℝ) ≤
                    (2 : ℝ) ^ (24 : ℝ) := by
                  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
                gcongr
  rw [eLpNorm_four_toReal_eq hmax_nn hmax_memLp] at htot_lp
  have hpow4 := pow_le_pow_left₀
    (Real.rpow_nonneg (integral_nonneg fun ω ↦ by positivity) _) htot_lp 4
  rw [← Real.rpow_natCast ((∫ ω, _ ^ 4 ∂μ) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul (integral_nonneg fun ω ↦ by positivity),
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow4
  refine hpow4.trans_eq ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ (24 : ℝ)) 4, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast ((V : ℝ) ^ (1 / 6 : ℝ)) 4, ← Real.rpow_mul hV_pos.le,
    ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)) 4, ← Real.rpow_mul hN_pos.le,
    ← Real.rpow_natCast ((Real.log (2 * (V : ℝ))) ^ (13 / 3 : ℝ)) 4, ← Real.rpow_mul hlogV_pos.le]
  dsimp only [V]
  norm_num

/-- Explicit sparse-grid exponent $c_0(A) = \frac{1}{6(4 A + 20)} \in (0, 1)$ for $A > 0$. -/
def sparseGridExp (A : ℝ) : ℝ :=
  1 / (6 * (4 * A + 20))

/-- Definitional formula for `sparseGridExp`. -/
theorem sparseGridExp_def (A : ℝ) :
    sparseGridExp A = 1 / (6 * (4 * A + 20)) := by rfl

/-- Positivity of `sparseGridExp A` for `A > 0`. -/
theorem sparseGridExp_pos {A : ℝ} (hA : 0 < A) : 0 < sparseGridExp A := by
  rw [sparseGridExp_def]; positivity

/-- Strict upper bound `sparseGridExp A < 1` for `A > 0`. -/
theorem sparseGridExp_lt_one {A : ℝ} (hA : 0 < A) : sparseGridExp A < 1 := by
  rw [sparseGridExp_def, div_lt_one (by positivity)]; linarith

/-- Sparse-grid integer test point $x_i = \lfloor \exp(i^{c_0}) \rfloor_+$. -/
def sparseGridPoint (c₀ : ℝ) (i : ℕ) : ℕ :=
  ⌊Real.exp ((i : ℝ) ^ c₀)⌋₊

/-- Definitional formula for `sparseGridPoint`. -/
theorem sparseGridPoint_def (c₀ : ℝ) (i : ℕ) :
    sparseGridPoint c₀ i = ⌊Real.exp ((i : ℝ) ^ c₀)⌋₊ := by rfl

private lemma rpow_sub_pred_bounds {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_lt1 : c₀ < 1)
    {i : ℕ} (hi : 2 ≤ i) :
    c₀ * (i : ℝ) ^ (c₀ - 1) ≤ (i : ℝ) ^ c₀ - ((i - 1 : ℕ) : ℝ) ^ c₀ ∧
      (i : ℝ) ^ c₀ - ((i - 1 : ℕ) : ℝ) ^ c₀ ≤ c₀ * ((i - 1 : ℕ) : ℝ) ^ (c₀ - 1) := by
  have him1_ge1 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
  have hwidth : (i : ℝ) - ((i - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hmvt := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ c₀)
    (a := ((i - 1 : ℕ) : ℝ)) (b := (i : ℝ))
    (by linarith)
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (by linarith [ht.1]))
    (fun t ht ↦
      (Real.differentiableAt_rpow_const_of_ne c₀ (by linarith [ht.1])).differentiableWithinAt)
  obtain ⟨ξ, hξ, hslope⟩ := hmvt
  have hderiv_eq : deriv (fun t : ℝ ↦ t ^ c₀) ξ = c₀ * ξ ^ (c₀ - 1) :=
    (Real.hasDerivAt_rpow_const (p := c₀) (Or.inl (by linarith [hξ.1]))).deriv
  rw [hderiv_eq, hwidth, div_one] at hslope
  refine ⟨?_, ?_⟩
  · rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1]) hξ.2.le (by linarith)) hc₀_pos.le
  · rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) hξ.1.le (by linarith)) hc₀_pos.le

private lemma tendsto_sparseGrid_gap {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_lt1 : c₀ < 1) :
    ∀ᶠ i : ℕ in atTop,
      2 ≤ i ∧ 2 ≤ (i : ℝ) ^ c₀ ∧
        2 < c₀ * Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) * (i : ℝ) ^ (c₀ - 1) := by
  have h1 : ∀ᶠ i : ℕ in atTop, 2 ≤ i := eventually_ge_atTop 2
  have h2 : ∀ᶠ i : ℕ in atTop, 2 ≤ (i : ℝ) ^ c₀ :=
    ((tendsto_rpow_atTop hc₀_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)
  have h3 : ∀ᶠ i : ℕ in atTop,
      2 < c₀ * Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) * (i : ℝ) ^ (c₀ - 1) := by
    have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp u / (u + 2) ^ (1 / c₀)) atTop atTop := by
      have hlo := (isLittleO_rpow_exp_atTop (1 / c₀)).tendsto_div_nhds_zero
      have hinv : Tendsto (fun u : ℝ ↦ ((u + 2) ^ (1 / c₀) / Real.exp (u + 2))⁻¹)
          atTop atTop :=
        Tendsto.inv_tendsto_nhdsGT_zero (by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hlo.comp (tendsto_atTop_add_const_right atTop 2 tendsto_id)) ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact Set.mem_Ioi.mpr (by positivity))
      refine tendsto_atTop_mono' atTop ?_ (hinv.const_mul_atTop (Real.exp_pos (-2)))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
      have heq_u : Real.exp (-2) * ((u + 2) ^ (1 / c₀) / Real.exp (u + 2))⁻¹ =
          Real.exp u / (u + 2) ^ (1 / c₀) := by
        rw [inv_div, mul_div_assoc', ← Real.exp_add]
        ring_nf
      exact heq_u.le
    have hu_lim : Tendsto (fun i : ℕ ↦ (((i - 1 : ℕ) : ℝ) ^ c₀)) atTop atTop := by
      refine (tendsto_rpow_atTop hc₀_pos).comp ?_
      have hsub : Tendsto (fun i : ℕ ↦ (i : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ hsub
      filter_upwards [eventually_ge_atTop 1] with i hi
      rw [Nat.cast_sub hi, Nat.cast_one]
    have hcomp := (hexp_lim.comp hu_lim).const_mul_atTop hc₀_pos
    filter_upwards [hcomp.eventually (eventually_gt_atTop 2), eventually_ge_atTop 2] with i hi hi2
    refine hi.trans_le ?_
    have hi_pos : (0 : ℝ) < i := by positivity
    have hbase_le : (i : ℝ) ≤ (((i - 1 : ℕ) : ℝ) ^ c₀ + 2) ^ (1 / c₀) := by
      have hpow_eq : (i : ℝ) = ((i : ℝ) ^ c₀) ^ (1 / c₀) := by
        rw [← Real.rpow_mul hi_pos.le, mul_one_div_cancel hc₀_pos.ne', Real.rpow_one]
      rw [hpow_eq]
      refine Real.rpow_le_rpow (Real.rpow_nonneg hi_pos.le _) ?_ (by positivity)
      have him1_ge1 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
      have hdiff_ub := (rpow_sub_pred_bounds hc₀_pos hc₀_lt1 hi2).2
      have him1_pow : ((i - 1 : ℕ) : ℝ) ^ (c₀ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos him1_ge1 (by linarith)
      nlinarith
    have h_pow_rel : (i : ℝ) ^ (c₀ - 1) = (i : ℝ) ^ c₀ / (i : ℝ) := by
      rw [Real.rpow_sub hi_pos, Real.rpow_one]
    have hi_c0_ge1 : (1 : ℝ) ≤ (i : ℝ) ^ c₀ :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ i)) hc₀_pos.le
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₀_pos.le
    rw [div_eq_mul_inv, h_pow_rel, div_eq_mul_inv]
    have hinv_le : ((((i - 1 : ℕ) : ℝ) ^ c₀ + 2) ^ (1 / c₀))⁻¹ ≤ (i : ℝ)⁻¹ :=
      inv_anti₀ hi_pos hbase_le
    calc Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) * ((((i - 1 : ℕ) : ℝ) ^ c₀ + 2) ^ (1 / c₀))⁻¹
        ≤ Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) * (i : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
      _ ≤ Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀) * ((i : ℝ) ^ c₀ * (i : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact le_mul_of_one_le_left (inv_nonneg.mpr hi_pos.le) hi_c0_ge1
  filter_upwards [h1, h2, h3] with i h1i h2i h3i
  exact ⟨h1i, h2i, h3i⟩

/-- **Lau--Tenenbaum--Wu sparse-grid interpolation:** for any $A > 0$ and any exponent
$c_0 \in (0, 1 / (12 A + 56))$, setting $x_i = \mathrm{sparseGridPoint}(c_0, i)$, $\mu$-almost
surely for all sufficiently large $i$, every real $x \in (x_{i-1}, x_i]$ satisfies
$\|M_f(x) - M_f(x_{i-1})\| \le \sqrt{x_i} / (\log x_i)^A$. -/
theorem IsRandomMultiplicative.sparseGrid_interpolation
    (hf : IsRandomMultiplicative μ f) {A c₀ : ℝ} (hA : 0 < A)
    (hc₀_pos : 0 < c₀) (hc₀_lt : c₀ < 1 / (12 * A + 56)) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
      ∀ x : ℝ, (sparseGridPoint c₀ (i - 1) : ℝ) < x →
        x ≤ (sparseGridPoint c₀ i : ℝ) →
        ‖partialSum f x ω - partialSum f (sparseGridPoint c₀ (i - 1) : ℝ) ω‖ ≤
          Real.sqrt (sparseGridPoint c₀ i : ℝ) /
            (Real.log (sparseGridPoint c₀ i : ℝ)) ^ A := by
  -- Step 1: Define grid points `x i`, thresholds `thr i`, and bad events `E i`.
  have := hf.isProbabilityMeasure
  have hc₀_lt1 : c₀ < 1 := hc₀_lt.trans (by
    rw [div_lt_one (by positivity)]
    linarith)
  let x : ℕ → ℕ := sparseGridPoint c₀
  let thr : ℕ → ℝ := fun i ↦ Real.sqrt (x i : ℝ) / (Real.log (x i : ℝ)) ^ A
  let E : ℕ → Set Ω := fun i ↦ {ω : Ω | ∃ r : ℝ, (x (i - 1) : ℝ) < r ∧ r ≤ (x i : ℝ) ∧
    thr i < ‖partialSum f r ω - partialSum f (x (i - 1) : ℝ) ω‖}
  -- Step 2: Bound the bad-event probabilities `μ.real (E i) ≤ C_bc * i ^ e` eventually,
  -- where `e = (4 / 3) * (c₀ - 1) + (52 / 3) * c₀ + 4 * A * c₀ < -1`.
  let e : ℝ := (4 / 3 : ℝ) * (c₀ - 1) + (52 / 3 : ℝ) * c₀ + 4 * A * c₀
  have he_lt : e < -1 := by
    have hmul : c₀ * (12 * A + 56) < 1 := (lt_div_iff₀ (by positivity)).mp hc₀_lt
    have he_eq : e = -(4 / 3 : ℝ) + c₀ * (12 * A + 56) / 3 := by dsimp only [e]; ring
    linarith
  let C_bc : ℝ := (2 : ℝ) ^ 96 * (24 * c₀) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (52 / 3 : ℝ)
  have hBC_bound : ∀ᶠ i : ℕ in atTop, μ.real (E i) ≤ C_bc * (i : ℝ) ^ e := by
    filter_upwards [tendsto_sparseGrid_gap hc₀_pos hc₀_lt1] with i ⟨hi2, hic2, hgap⟩
    have hi_pos : (0 : ℝ) < i := by positivity
    have him1_ge1 : (1 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - 1)
    let y_i := Real.exp ((i : ℝ) ^ c₀)
    let y_im1 := Real.exp (((i - 1 : ℕ) : ℝ) ^ c₀)
    have hyi_ge_e2 : Real.exp 2 ≤ y_i := Real.exp_le_exp.mpr hic2
    have he1_gt2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
    have he2_gt4 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hxi_ge4 : 4 ≤ x i := by
      dsimp [x, sparseGridPoint]
      exact Nat.le_floor (show (4 : ℝ) ≤ y_i by linarith)
    have hxi_pos : (0 : ℝ) < x i := by positivity
    have hxi_gt_half_yi : (1 / 2 : ℝ) * y_i ≤ (x i : ℝ) := by
      have hlt : y_i - 1 < (x i : ℝ) := Nat.sub_one_lt_floor y_i
      linarith
    have hxi_le_yi : (x i : ℝ) ≤ y_i := Nat.floor_le (Real.exp_pos _).le
    have hlog_xi_le : Real.log (x i : ℝ) ≤ (i : ℝ) ^ c₀ := by
      calc Real.log (x i : ℝ) ≤ Real.log y_i := Real.log_le_log hxi_pos hxi_le_yi
        _ = (i : ℝ) ^ c₀ := Real.log_exp _
    have hlog_xi_ge : (1 / 2 : ℝ) * (i : ℝ) ^ c₀ ≤ Real.log (x i : ℝ) := by
      have h1 : Real.log ((1 / 2 : ℝ) * y_i) ≤ Real.log (x i : ℝ) :=
        Real.log_le_log (by positivity) hxi_gt_half_yi
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]
        linarith [log_two_le_one]
      linarith
    have hlog_2xi_le : Real.log (2 * (x i : ℝ)) ≤ 2 * (i : ℝ) ^ c₀ := by
      rw [Real.log_mul two_ne_zero hxi_pos.ne']
      linarith [log_two_le_one]
    set δ := (i : ℝ) ^ c₀ - ((i - 1 : ℕ) : ℝ) ^ c₀
    obtain ⟨hδ_ge, hδ_le⟩ := rpow_sub_pred_bounds hc₀_pos hc₀_lt1 hi2
    have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ_ge
    have hδ_le1 : δ ≤ 1 := by
      have : ((i - 1 : ℕ) : ℝ) ^ (c₀ - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos him1_ge1 (by linarith)
      nlinarith
    have hy_eq : y_i - y_im1 = y_im1 * (Real.exp δ - 1) := by
      have : y_im1 * Real.exp δ = y_i := by
        dsimp [y_i, y_im1, δ]; rw [← Real.exp_add]; ring_nf
      linarith
    have hy_diff_gt2 : 2 < y_i - y_im1 := by
      have hexp_ge : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
      rw [hy_eq]
      calc 2 < c₀ * y_im1 * (i : ℝ) ^ (c₀ - 1) := hgap
        _ = y_im1 * (c₀ * (i : ℝ) ^ (c₀ - 1)) := by ring
        _ ≤ y_im1 * δ := mul_le_mul_of_nonneg_left hδ_ge (Real.exp_pos _).le
        _ ≤ y_im1 * (Real.exp δ - 1) := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
    have hxim1_lt_xi : x (i - 1) < x i := by
      have h1 : (x (i - 1) : ℝ) ≤ y_im1 := Nat.floor_le (Real.exp_pos _).le
      have h2 : y_i - 1 < (x i : ℝ) := Nat.sub_one_lt_floor y_i
      exact_mod_cast (by linarith : (x (i - 1) : ℝ) < (x i : ℝ))
    have hxi_diff_le : ((x i - x (i - 1) : ℕ) : ℝ) ≤ 24 * c₀ * (x i : ℝ) * (i : ℝ) ^ (c₀ - 1) := by
      have hexp_le : Real.exp δ - 1 ≤ 3 * δ := by
        rcases eq_or_lt_of_le hδ_nn with h0 | hpos
        · simp [← h0]
        · obtain ⟨η, hη, hsl⟩ := exists_deriv_eq_slope Real.exp hpos
            Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
          rw [Real.deriv_exp, Real.exp_zero, sub_zero, eq_div_iff hpos.ne'] at hsl
          have hη_le : Real.exp η ≤ 3 :=
            (Real.exp_le_exp.mpr (hη.2.le.trans hδ_le1)).trans
              (Real.exp_one_lt_d9.le.trans (by norm_num))
          nlinarith
      have him1_pow : ((i - 1 : ℕ) : ℝ) ^ (c₀ - 1) ≤ 2 * (i : ℝ) ^ (c₀ - 1) := by
        have h1 : (i : ℝ) ≤ 2 * ((i - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have : (2 : ℝ) ≤ i := by exact_mod_cast hi2
          linarith
        have h2 : (2 * ((i - 1 : ℕ) : ℝ)) ^ (c₀ - 1) ≤ (i : ℝ) ^ (c₀ - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        rw [Real.mul_rpow zero_le_two (by positivity)] at h2
        have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (c₀ - 1) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ)) (c₀ - 1)]
      have hcast_sub : ((x i - x (i - 1) : ℕ) : ℝ) = (x i : ℝ) - (x (i - 1) : ℝ) :=
        Nat.cast_sub hxim1_lt_xi.le
      rw [hcast_sub]
      have hx_ub : (x i : ℝ) - (x (i - 1) : ℝ) ≤ 2 * (y_i - y_im1) := by
        have h2 : y_im1 - 1 < (x (i - 1) : ℝ) := Nat.sub_one_lt_floor y_im1
        linarith
      have hy_le : y_im1 ≤ y_i := Real.exp_le_exp.mpr (by linarith)
      have hexp_nn : 0 ≤ Real.exp δ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ_nn)
      have hy_le_2x : y_i ≤ 2 * (x i : ℝ) := by linarith
      calc (x i : ℝ) - (x (i - 1) : ℝ)
          ≤ 2 * (y_i - y_im1) := hx_ub
        _ = 2 * (y_im1 * (Real.exp δ - 1)) := by rw [hy_eq]
        _ ≤ 2 * (y_i * (3 * δ)) := by gcongr
        _ ≤ 2 * ((2 * (x i : ℝ)) * (3 * (c₀ * ((i - 1 : ℕ) : ℝ) ^ (c₀ - 1)))) := by gcongr
        _ ≤ 2 * ((2 * (x i : ℝ)) * (3 * (c₀ * (2 * (i : ℝ) ^ (c₀ - 1))))) := by gcongr
        _ = 24 * c₀ * (x i : ℝ) * (i : ℝ) ^ (c₀ - 1) := by ring
    let N_i := x i - x (i - 1)
    have hNi_pos : 1 ≤ N_i := by omega
    have hxi_eq_add : x (i - 1) + N_i = x i := Nat.add_sub_of_le hxim1_lt_xi.le
    let hs_i : (Finset.Ioc (x (i - 1)) (x (i - 1) + N_i)).Nonempty :=
      ⟨x (i - 1) + N_i, Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩⟩
    let M_i : Ω → ℝ := fun ω ↦ Finset.sup' (Finset.Ioc (x (i - 1)) (x (i - 1) + N_i)) hs_i
      (fun m ↦ ‖partialSum f m ω - partialSum f (x (i - 1)) ω‖)
    have hE_sub : E i ⊆ {ω : Ω | thr i < M_i ω} := by
      intro ω ⟨r, hr_gt, hr_le, hr_thr⟩
      have hfl_ge : x (i - 1) ≤ ⌊r⌋₊ := Nat.le_floor hr_gt.le
      have hfl_le : ⌊r⌋₊ ≤ x i := Nat.floor_le_of_le hr_le
      have hr_eq : partialSum f r ω = partialSum f (⌊r⌋₊ : ℝ) ω := partialSum_eq_floor f r ω
      have hthr_pos : 0 < thr i := by
        dsimp [thr]
        exact div_pos (Real.sqrt_pos.mpr hxi_pos)
          (Real.rpow_pos_of_pos (by linarith) A)
      have hfl_ne : ⌊r⌋₊ ≠ x (i - 1) := by
        intro heq
        rw [hr_eq, heq, sub_self, norm_zero] at hr_thr
        linarith
      have hfl_mem : ⌊r⌋₊ ∈ Finset.Ioc (x (i - 1)) (x (i - 1) + N_i) :=
        Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      exact hr_thr.trans_le (by
        dsimp only [M_i]
        rw [hr_eq]
        exact Finset.le_sup' (fun m : ℕ ↦ ‖partialSum f (m : ℝ) ω - partialSum f (x (i - 1) : ℝ) ω‖)
          hfl_mem)
    have hMi_meas : Measurable M_i :=
      measurable_finset_sup' _ hs_i fun _ _ ↦
        ((measurable_partialSum hf _).sub (measurable_partialSum hf _)).norm
    have hMi_nn : ∀ ω, 0 ≤ M_i ω := fun ω ↦
      (norm_nonneg _).trans (Finset.le_sup'
        (fun m : ℕ ↦ ‖partialSum f (m : ℝ) ω - partialSum f (x (i - 1) : ℝ) ω‖)
        (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩))
    have hMi4_int : Integrable (fun ω ↦ (M_i ω) ^ 4) μ := by
      have hB : ∃ B : ℝ, ∀ ω, M_i ω ≤ B := by
        refine ⟨(x i : ℝ) + (x (i - 1) : ℝ), fun ω ↦ ?_⟩
        refine Finset.sup'_le _ _ fun m hm ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · have hm_le : (m : ℝ) ≤ (x i : ℝ) := by
            exact_mod_cast (by have := (Finset.mem_Ioc.mp hm).2; omega : m ≤ x i)
          have hpm : ‖partialSum f (m : ℝ) ω‖ ≤ (m : ℝ) := by
            simpa only [Nat.floor_natCast] using norm_partialSum_le hf (m : ℝ) ω
          exact hpm.trans hm_le
        · simpa only [Nat.floor_natCast] using norm_partialSum_le hf (x (i - 1) : ℝ) ω
      obtain ⟨B, hB⟩ := hB
      exact Integrable.of_bound (hMi_meas.pow_const 4).aestronglyMeasurable (B ^ 4)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hMi_nn ω) 4)]
          exact pow_le_pow_left₀ (hMi_nn ω) (hB ω) 4)
    have hthr_pos : 0 < thr i := div_pos (Real.sqrt_pos.mpr hxi_pos)
      (Real.rpow_pos_of_pos (by linarith) A)
    have hset_eq : {ω : Ω | (thr i) ^ 4 ≤ (M_i ω) ^ 4} ⊇ {ω : Ω | thr i < M_i ω} :=
      fun ω hω ↦ pow_le_pow_left₀ hthr_pos.le (le_of_lt hω) 4
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ pow_nonneg (hMi_nn ω) 4) hMi4_int ((thr i) ^ 4)
    have hmeas_le : μ.real (E i) ≤ μ.real {ω : Ω | (thr i) ^ 4 ≤ (M_i ω) ^ 4} :=
      measureReal_mono (hE_sub.trans hset_eq)
    have hsup4 : (∫ ω, (M_i ω) ^ 4 ∂μ) ≤
        (2 : ℝ) ^ 96 * (x i : ℝ) ^ (2 / 3 : ℝ) * (N_i : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ) := by
      refine (hf.integral_sup'_Ioc_partialSum_sub_pow_four_le (x (i - 1)) hNi_pos).trans_eq ?_
      rw [hxi_eq_add]
    have hthr4 : (thr i) ^ 4 = (x i : ℝ) ^ 2 / (Real.log (x i : ℝ)) ^ (4 * A) := by
      dsimp [thr]
      rw [div_pow, ← Real.rpow_natCast (Real.sqrt _) 4, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hxi_pos.le, show (1 / 2 : ℝ) * (4 : ℕ) = 2 by norm_num, Real.rpow_two,
        ← Real.rpow_natCast ((Real.log _) ^ A) 4, ← Real.rpow_mul (by linarith)]
      ring_nf
    have hμ_le_div : μ.real (E i) ≤
        ((2 : ℝ) ^ 96 * (x i : ℝ) ^ (2 / 3 : ℝ) * (N_i : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ)) / (thr i) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hthr_pos 4), mul_comm]
      exact (mul_le_mul_of_nonneg_left hmeas_le (pow_nonneg hthr_pos.le 4)).trans
        (hmarkov.trans hsup4)
    rw [hthr4, div_div_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hxi_pos)] at hμ_le_div
    have hN_pow : (N_i : ℝ) ^ (4 / 3 : ℝ) ≤
        (24 * c₀) ^ (4 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ) * (i : ℝ) ^ ((4 / 3 : ℝ) * (c₀ - 1)) := by
      calc (N_i : ℝ) ^ (4 / 3 : ℝ)
          ≤ (24 * c₀ * (x i : ℝ) * (i : ℝ) ^ (c₀ - 1)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hxi_diff_le (by norm_num)
        _ = (24 * c₀) ^ (4 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ) *
              ((i : ℝ) ^ (c₀ - 1)) ^ (4 / 3 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hxi_pos.le]
        _ = (24 * c₀) ^ (4 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ) *
              (i : ℝ) ^ ((4 / 3 : ℝ) * (c₀ - 1)) := by
            rw [← Real.rpow_mul hi_pos.le]; congr 2; ring
    have hlog2xi_nn : 0 ≤ Real.log (2 * (x i : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_pow1 : (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ) ≤
        (2 : ℝ) ^ (52 / 3 : ℝ) * (i : ℝ) ^ ((52 / 3 : ℝ) * c₀) := by
      calc (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ)
          ≤ (2 * (i : ℝ) ^ c₀) ^ (52 / 3 : ℝ) :=
            Real.rpow_le_rpow hlog2xi_nn hlog_2xi_le (by norm_num)
        _ = (2 : ℝ) ^ (52 / 3 : ℝ) * ((i : ℝ) ^ c₀) ^ (52 / 3 : ℝ) :=
            Real.mul_rpow zero_le_two (Real.rpow_nonneg hi_pos.le _)
        _ = (2 : ℝ) ^ (52 / 3 : ℝ) * (i : ℝ) ^ ((52 / 3 : ℝ) * c₀) := by
            rw [← Real.rpow_mul hi_pos.le]; congr 2; ring
    have hlog_pow2 : (Real.log (x i : ℝ)) ^ (4 * A) ≤ (i : ℝ) ^ (4 * A * c₀) := by
      calc (Real.log (x i : ℝ)) ^ (4 * A)
          ≤ ((i : ℝ) ^ c₀) ^ (4 * A) :=
            Real.rpow_le_rpow (by linarith) hlog_xi_le (by positivity)
        _ = (i : ℝ) ^ (4 * A * c₀) := by rw [← Real.rpow_mul hi_pos.le]; congr 1; ring
    have hx_cancel : (x i : ℝ) ^ (2 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ) = (x i : ℝ) ^ 2 := by
      rw [← Real.rpow_add hxi_pos, show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two]
    have h_rhs : (2 : ℝ) ^ 96 * (x i : ℝ) ^ (2 / 3 : ℝ) * (N_i : ℝ) ^ (4 / 3 : ℝ) *
          (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ) * (Real.log (x i : ℝ)) ^ (4 * A) ≤
        C_bc * (i : ℝ) ^ e * (x i : ℝ) ^ 2 := by
      calc (2 : ℝ) ^ 96 * (x i : ℝ) ^ (2 / 3 : ℝ) * (N_i : ℝ) ^ (4 / 3 : ℝ) *
            (Real.log (2 * (x i : ℝ))) ^ (52 / 3 : ℝ) * (Real.log (x i : ℝ)) ^ (4 * A)
          ≤ (2 : ℝ) ^ 96 * (x i : ℝ) ^ (2 / 3 : ℝ) *
              ((24 * c₀) ^ (4 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ) *
                (i : ℝ) ^ ((4 / 3 : ℝ) * (c₀ - 1))) *
              ((2 : ℝ) ^ (52 / 3 : ℝ) * (i : ℝ) ^ ((52 / 3 : ℝ) * c₀)) *
              ((i : ℝ) ^ (4 * A * c₀)) := by gcongr
        _ = (2 : ℝ) ^ 96 * (24 * c₀) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (52 / 3 : ℝ) *
              ((x i : ℝ) ^ (2 / 3 : ℝ) * (x i : ℝ) ^ (4 / 3 : ℝ)) *
              ((i : ℝ) ^ ((4 / 3 : ℝ) * (c₀ - 1)) * (i : ℝ) ^ ((52 / 3 : ℝ) * c₀) *
                (i : ℝ) ^ (4 * A * c₀)) := by ring
        _ = (2 : ℝ) ^ 96 * (24 * c₀) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (52 / 3 : ℝ) *
              (x i : ℝ) ^ 2 * (i : ℝ) ^ e := by
            dsimp only [e]
            rw [hx_cancel, ← Real.rpow_add hi_pos, ← Real.rpow_add hi_pos]
        _ = C_bc * (i : ℝ) ^ e * (x i : ℝ) ^ 2 := by dsimp [C_bc]; ring
    exact le_of_mul_le_mul_right (hμ_le_div.trans h_rhs) (sq_pos_of_pos hxi_pos)
  -- Step 3: Conclude by summability of `i ^ e` (`e < -1`) and the first Borel--Cantelli lemma.
  have hsummable : Summable (fun i : ℕ ↦ μ.real (E i)) := by
    have hp_sum : Summable (fun i : ℕ ↦ C_bc * (i : ℝ) ^ e) :=
      (Real.summable_nat_rpow.mpr he_lt).mul_left C_bc
    refine Summable.of_norm_bounded_eventually_nat hp_sum ?_
    filter_upwards [hBC_bound] with i hi
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  have htsum_ne_top : (∑' i : ℕ, μ (E i)) ≠ ∞ := by
    have heq : (fun i : ℕ ↦ μ (E i)) = fun i : ℕ ↦ ENNReal.ofReal (μ.real (E i)) :=
      funext fun i ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (E i))]
    rw [heq]
    exact hsummable.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  filter_upwards [hω] with i hi r hr_gt hr_le
  by_contra hgt
  push Not at hgt
  exact hi ⟨r, hr_gt, hr_le, hgt⟩

/-- **Lau--Tenenbaum--Wu sparse-grid interpolation (explicit exponent):** for any $A > 0$,
setting $c_0 = \mathrm{sparseGridExp}(A)$ and $x_i = \mathrm{sparseGridPoint}(c_0, i)$, $\mu$-almost
surely for all sufficiently large $i$, every real $x \in (x_{i-1}, x_i]$ satisfies
$\|M_f(x) - M_f(x_{i-1})\| \le \sqrt{x_i} / (\log x_i)^A$. -/
theorem IsRandomMultiplicative.sparseGrid_interpolation_at
    (hf : IsRandomMultiplicative μ f) {A : ℝ} (hA : 0 < A) :
    ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
      ∀ x : ℝ, (sparseGridPoint (sparseGridExp A) (i - 1) : ℝ) < x →
        x ≤ (sparseGridPoint (sparseGridExp A) i : ℝ) →
        ‖partialSum f x ω - partialSum f (sparseGridPoint (sparseGridExp A) (i - 1) : ℝ) ω‖ ≤
          Real.sqrt (sparseGridPoint (sparseGridExp A) i : ℝ) /
            (Real.log (sparseGridPoint (sparseGridExp A) i : ℝ)) ^ A :=
  hf.sparseGrid_interpolation hA (sparseGridExp_pos hA) (by
    rw [sparseGridExp_def, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith)

/-- **Lau--Tenenbaum--Wu sparse-grid interpolation (existential exponent):** for every $A > 0$,
there exists $c_0 \in (0, 1)$ such that, setting $x_i = \lfloor \exp(i^{c_0}) \rfloor_+$,
$\mu$-almost surely for all sufficiently large $i$, every real $x \in (x_{i-1}, x_i]$ satisfies
$\|M_f(x) - M_f(x_{i-1})\| \le \sqrt{x_i} / (\log x_i)^A$. -/
theorem IsRandomMultiplicative.exists_sparseGrid_interpolation
    (hf : IsRandomMultiplicative μ f) {A : ℝ} (hA : 0 < A) :
    ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᵐ ω ∂μ, ∀ᶠ i : ℕ in atTop,
        ∀ x : ℝ, (sparseGridPoint c₀ (i - 1) : ℝ) < x →
          x ≤ (sparseGridPoint c₀ i : ℝ) →
          ‖partialSum f x ω - partialSum f (sparseGridPoint c₀ (i - 1) : ℝ) ω‖ ≤
            Real.sqrt (sparseGridPoint c₀ i : ℝ) /
              (Real.log (sparseGridPoint c₀ i : ℝ)) ^ A :=
  ⟨sparseGridExp A, ⟨sparseGridExp_pos hA, sparseGridExp_lt_one hA⟩,
    hf.sparseGrid_interpolation_at hA⟩

end RandomMultiplicative

end

end
