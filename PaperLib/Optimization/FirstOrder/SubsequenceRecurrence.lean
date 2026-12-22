module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Subsequence Contraction-Perturbation Recurrences and Maingé's Boundedness Lemma

In Halpern, viscosity, and inertial operator-splitting schemes in Banach and Hilbert spaces, an
anchor residual `t n = ‖x n - x⋆‖ ^ 2` frequently obeys a contraction-perturbation inequality
`t (n + 1) ≤ (1 - σ n) * t n + σ n * h n` (or `t (n + 1) ≤ (1 - σ n) * t n + s n + r n`) in which
full-sequence asymptotic nonpositivity of `h` cannot be established directly because dissipation
estimates apply only at indices where `t` fails to decrease strictly.

This module proves two reusable scalar recurrence principles under standard Lean axioms together
with positive and hypothesis-sharpness witnesses:
1. **Saejung–Yotkaew subsequence recurrence criterion** (2012): deduces `Tendsto t atTop (𝓝 0)`
   when `t n ≥ 0`, `0 < σ n < 1`, `∑ σ n = ∞`, `t (n + 1) ≤ (1 - σ n) * t n + σ n * h n`, and
   `limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ 0` holds along every strictly increasing
   subsequence `φ` with `0 ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop` in
   `EReal` (avoiding totalization defaults on unbounded sequences).
2. **Maingé's perturbed contraction boundedness lemma** (2007): establishes the quantitative upper
   bound `t (N + m) ≤ max (t N) M + ∑ i ∈ range m, r (N + i)` and deduces
   `Bornology.IsBounded (Set.range t)` in eventual, `0`-indexed, and `1`-indexed forms.

## Main declarations

- `Optimization.max_sub_le_exp_neg_sum_mul_of_rec`: quantitative exponential decay bound
  `max (U (N + m) - δ) 0 ≤ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0` for multiplicative
  contraction-perturbation recurrences `U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k`.
- `Optimization.saejung_yotkaew_tendsto_zero_of_eventually`: eventual form of the Saejung–Yotkaew
  subsequence recurrence criterion with `EReal`-valued `liminf` and `limsup` subsequence bounds.
- `Optimization.saejung_yotkaew_tendsto_zero`: `0`-indexed global form of the Saejung–Yotkaew
  subsequence recurrence criterion.
- `Optimization.saejung_yotkaew_tendsto_zero_of_one_le`: `1`-indexed global form of the
  Saejung–Yotkaew criterion with partial sums over `Icc 1 N`.
- `Optimization.mainge_le_max_add_sum_of_rec`: quantitative upper bound
  `t (N + m) ≤ max (t N) M + ∑ i ∈ range m, r (N + i)` for Maingé's perturbed contraction
  inequality `t (k + 1) ≤ (1 - σ k) * t k + s k + r k`.
- `Optimization.mainge_isBounded_range_of_eventually`: eventual form of Maingé's boundedness lemma
  concluding `Bornology.IsBounded (Set.range t)`.
- `Optimization.mainge_isBounded_range`, `Optimization.mainge_isBounded_range_of_one_le`:
  `0`-indexed and `1`-indexed global forms of Maingé's boundedness lemma.
- `Optimization.saejung_yotkaew_positive_witness`: non-monotone oscillatory witness satisfying all
  hypotheses of `saejung_yotkaew_tendsto_zero` with infinitely many strictly increasing steps and
  `t n → 0`.
- `Optimization.saejung_yotkaew_sharpness_divergent_sum`: sharpness witness
  `σ n = (1 / 2) ^ (n + 1)`, `h n = 0`, `t n = ∏ i ∈ range n, (1 - σ i) ≥ 1 / 4` showing
  `∑ σ n = ∞` is essential in the Saejung–Yotkaew criterion.
- `Optimization.mainge_sharpness_summable_error`: sharpness witness `σ n = 1 / (n + 2)`,
  `s n = 0`, `M = 0`, `r n = 1`, `t n = n * (n + 3) / (2 * (n + 1))` showing `Summable r` is
  essential in Maingé's boundedness lemma even when `0 < σ n < 1`, `∑ σ n = ∞`, and
  `s n ≤ σ n * M`.

## References

* Chinedu Izuchukwu, Simeon Reich, Yekini Shehu, Adeolu Taiwo, *Strong Convergence of
  Forward–Reflected–Backward Splitting Methods for Solving Monotone Inclusions with Applications
  to Image Restoration and Optimal Control*, arXiv:2208.06871 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

open Filter Finset Real Topology

/-! ### Exponential Contraction-Perturbation Decay -/

section ExponentialDecay

/-- Quantitative exponential decay estimate for multiplicative contraction-perturbation
recurrences: if `θ k ∈ [0, 1]`, `ε k ≤ δ`, and `U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k` for all
`k ≥ N`, then `max (U (N + m) - δ) 0 ≤ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0` for
every `m : ℕ`. -/
theorem max_sub_le_exp_neg_sum_mul_of_rec {U θ ε : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hθ₀ : ∀ k ≥ N, 0 ≤ θ k) (hθ₁ : ∀ k ≥ N, θ k ≤ 1)
    (hε : ∀ k ≥ N, ε k ≤ δ)
    (hrec : ∀ k ≥ N, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k) (m : ℕ) :
    max (U (N + m) - δ) 0 ≤
      exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 := by
  induction m with
  | zero =>
    simp only [add_zero, range_zero, sum_empty, neg_zero, exp_zero, one_mul, le_refl]
  | succ m ih =>
    have hk : N + m ≥ N := Nat.le_add_right N m
    have hθ₀k : 0 ≤ θ (N + m) := hθ₀ (N + m) hk
    have hθ₁k : θ (N + m) ≤ 1 := hθ₁ (N + m) hk
    have hεk : ε (N + m) ≤ δ := hε (N + m) hk
    have hreck : U (N + m + 1) ≤ (1 - θ (N + m)) * U (N + m) + θ (N + m) * ε (N + m) :=
      hrec (N + m) hk
    have hone_sub_nonneg : 0 ≤ 1 - θ (N + m) := sub_nonneg.mpr hθ₁k
    have hstep_sub : U (N + (m + 1)) - δ ≤
        (1 - θ (N + m)) * max (U (N + m) - δ) 0 := by
      have h1 : (1 - θ (N + m)) * (U (N + m) - δ) ≤
          (1 - θ (N + m)) * max (U (N + m) - δ) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hone_sub_nonneg
      have h2 : θ (N + m) * ε (N + m) ≤ θ (N + m) * δ :=
        mul_le_mul_of_nonneg_left hεk hθ₀k
      rw [← Nat.add_assoc]
      linarith
    have hstep_max : max (U (N + (m + 1)) - δ) 0 ≤
        (1 - θ (N + m)) * max (U (N + m) - δ) 0 :=
      max_le hstep_sub (mul_nonneg hone_sub_nonneg (le_max_right _ _))
    have hexp_bound : 1 - θ (N + m) ≤ exp (-θ (N + m)) := by
      linarith [add_one_le_exp (-θ (N + m))]
    calc max (U (N + (m + 1)) - δ) 0
        ≤ (1 - θ (N + m)) * max (U (N + m) - δ) 0 := hstep_max
      _ ≤ exp (-θ (N + m)) * max (U (N + m) - δ) 0 :=
          mul_le_mul_of_nonneg_right hexp_bound (le_max_right _ _)
      _ ≤ exp (-θ (N + m)) * (exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0) :=
          mul_le_mul_of_nonneg_left ih (exp_nonneg _)
      _ = exp (-∑ i ∈ range (m + 1), θ (N + i)) * max (U N - δ) 0 := by
          rw [← mul_assoc, ← exp_add, sum_range_succ (fun i ↦ θ (N + i))]
          ring_nf

private lemma tendsto_zero_of_eventually_one_sub_mul {U θ ε : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hε : ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ) :
    Tendsto U atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ : 0 < η / 2 := half_pos hη
  have hev : ∀ᶠ k in atTop,
      0 ≤ U k ∧ 0 ≤ θ k ∧ θ k ≤ 1 ∧ ε k ≤ η / 2 ∧
        U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k := by
    filter_upwards [hU, hθ₀, hθ₁, hε (η / 2) hδ, hrec] with k hUk hθ₀k hθ₁k hεk hreck
    exact ⟨hUk, hθ₀k, hθ₁k, hεk, hreck⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hθ_shift_div : Tendsto (fun m ↦ ∑ i ∈ range m, θ (N + i)) atTop atTop := by
    have hshift : Tendsto (fun m ↦ ∑ k ∈ range (m + N), θ k) atTop atTop :=
      hθ_div.comp (tendsto_add_atTop_nat N)
    have hsub : Tendsto (fun m ↦ (∑ k ∈ range (m + N), θ k) + -(∑ k ∈ range N, θ k))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(∑ k ∈ range N, θ k)) hshift
    refine hsub.congr fun m ↦ ?_
    rw [Nat.add_comm m N, sum_range_add]
    ring
  have hexp_zero :
      Tendsto (fun m ↦ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - η / 2) 0) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m ↦ -∑ i ∈ range m, θ (N + i)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hθ_shift_div
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_exp_atBot.comp hneg).mul_const (max (U N - η / 2) 0)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hexp_zero).2 (η / 2) hδ)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
  have hMn : M ≤ n - N := Nat.le_sub_of_add_le' hn
  have hU_nonneg : 0 ≤ U n := (hN n hNn).1
  have hbound := max_sub_le_exp_neg_sum_mul_of_rec
    (fun k hk ↦ (hN k hk).2.1) (fun k hk ↦ (hN k hk).2.2.1)
    (fun k hk ↦ (hN k hk).2.2.2.1) (fun k hk ↦ (hN k hk).2.2.2.2) (n - N)
  rw [Nat.add_sub_of_le hNn] at hbound
  have hexp_lt : exp (-∑ i ∈ range (n - N), θ (N + i)) * max (U N - η / 2) 0 < η / 2 :=
    hM (n - N) hMn
  have hle : U n - η / 2 ≤ max (U n - η / 2) 0 := le_max_left _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hU_nonneg]
  linarith

end ExponentialDecay

/-! ### Saejung–Yotkaew Subsequence Recurrence Criterion -/

section SaejungYotkaew

private lemma liminf_ereal_nonneg_of_tendsto_zero {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    (0 : EReal) ≤ liminf (fun i ↦ (d i : EReal)) atTop := by
  have hle : ∀ ε : ℝ, 0 < ε → ((-ε : ℝ) : EReal) ≤ liminf (fun i ↦ (d i : EReal)) atTop := by
    intro ε hε
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_order.mp hd).1 (-ε) (by linarith)] with i hi
    exact EReal.coe_le_coe_iff.mpr hi.le
  generalize liminf (fun i ↦ (d i : EReal)) atTop = L at hle
  cases L using EReal.rec with
  | bot => exact absurd (hle 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    refine EReal.coe_nonneg.mpr ?_
    by_contra hr
    have hhalf : -(-r / 2) ≤ r := EReal.coe_le_coe_iff.mp (hle (-r / 2) (by linarith))
    linarith
  | top => exact le_top

private lemma limsup_ereal_nonpos_of_tendsto_zero {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    limsup (fun i ↦ (d i : EReal)) atTop ≤ (0 : EReal) := by
  have hle : ∀ ε : ℝ, 0 < ε → limsup (fun i ↦ (d i : EReal)) atTop ≤ (ε : EReal) := by
    intro ε hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_order.mp hd).2 ε hε] with i hi
    exact EReal.coe_le_coe_iff.mpr hi.le
  generalize limsup (fun i ↦ (d i : EReal)) atTop = U at hle
  cases U using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    refine EReal.coe_nonpos.mpr ?_
    by_contra hr
    have hhalf : r ≤ r / 2 := EReal.coe_le_coe_iff.mp (hle (r / 2) (by linarith))
    linarith
  | top => exact absurd (hle 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))

private lemma eventually_lt_of_limsup_ereal_nonpos {g : ℕ → ℝ}
    (hg : limsup (fun i ↦ (g i : EReal)) atTop ≤ (0 : EReal)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, g i < δ := by
  have hlt : limsup (fun i ↦ (g i : EReal)) atTop < (δ : EReal) :=
    hg.trans_lt (EReal.coe_lt_coe_iff.mpr hδ)
  exact (eventually_lt_of_limsup_lt hlt).mono fun _ hi ↦ EReal.coe_lt_coe_iff.mp hi

private lemma succ_le_of_le_succ {t σ h : ℕ → ℝ} {k : ℕ}
    (hσ₀ : 0 < σ k) (hσ₁ : σ k ≤ 1)
    (hrec : t (k + 1) ≤ (1 - σ k) * t k + σ k * h k) (hinc : t k ≤ t (k + 1)) :
    t (k + 1) ≤ h k := by
  have hone : 0 ≤ 1 - σ k := sub_nonneg.mpr hσ₁
  have hmul : (1 - σ k) * t k ≤ (1 - σ k) * t (k + 1) :=
    mul_le_mul_of_nonneg_left hinc hone
  have hσ_mul : σ k * t (k + 1) ≤ σ k * h k := by linarith
  exact le_of_mul_le_mul_left hσ_mul hσ₀

private lemma le_succ_of_forall_Ioo_le {t : ℕ → ℝ} {a : ℕ} :
    ∀ {n : ℕ}, a < n → (∀ k, a < k → k < n → t (k + 1) ≤ t k) → t n ≤ t (a + 1)
  | 0, han, _ => absurd han (Nat.not_lt_zero a)
  | m + 1, han, hdec => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ han) with hlt | rfl
    · exact (hdec m hlt (Nat.lt_succ_self m)).trans
        (le_succ_of_forall_Ioo_le hlt fun k hka hkm ↦ hdec k hka (Nat.lt_succ_of_lt hkm))
    · exact le_rfl

/-- Saejung–Yotkaew subsequence recurrence criterion (eventual form): if eventually `0 ≤ t n`,
`0 < σ n < 1`, and `t (n + 1) ≤ (1 - σ n) * t n + σ n * h n`, the partial sums
`∑ n ∈ range N, σ n` diverge to `+∞`, and for every strictly increasing subsequence `φ : ℕ → ℕ`
satisfying `(0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop` one has
`limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)`, then `Tendsto t atTop (𝓝 0)`. -/
theorem saejung_yotkaew_tendsto_zero_of_eventually {t σ h : ℕ → ℝ}
    (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hσ₀ : ∀ᶠ n in atTop, 0 < σ n) (hσ₁ : ∀ᶠ n in atTop, σ n < 1)
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop)
    (hrec : ∀ᶠ n in atTop, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)) :
    Tendsto t atTop (𝓝 0) := by
  by_cases hdec_ev : ∀ᶠ n in atTop, t (n + 1) < t n
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (hdec_ev.mono fun _ hn ↦ hn.le))
    let u : ℕ → ℝ := fun k ↦ t (N + k)
    have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
      dsimp only [u]
      rw [← Nat.add_assoc]
      exact (hN (N + k) (Nat.le_add_right N k)).2
    have hu_bdd : BddBelow (Set.range u) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (hN (N + k) (Nat.le_add_right N k)).1
    have hu_lim : Tendsto (fun k ↦ t (k + N)) atTop (𝓝 (⨅ k, u k)) := by
      simpa only [u, Nat.add_comm] using tendsto_atTop_ciInf hu_anti hu_bdd
    have ht_lim : Tendsto t atTop (𝓝 (⨅ k, u k)) := (tendsto_add_atTop_iff_nat N).mp hu_lim
    have hdiff_zero : Tendsto (fun n ↦ t (n + 1) - t n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        (ht_lim.comp (tendsto_add_atTop_nat 1)).sub ht_lim
    have hh_ls : limsup (fun i ↦ (h i : EReal)) atTop ≤ (0 : EReal) :=
      hsub id strictMono_id (liminf_ereal_nonneg_of_tendsto_zero hdiff_zero)
    exact tendsto_zero_of_eventually_one_sub_mul ht (hσ₀.mono fun _ hn ↦ hn.le)
      (hσ₁.mono fun _ hn ↦ hn.le) hrec hσ_div fun δ hδ ↦
      (eventually_lt_of_limsup_ereal_nonpos hh_ls hδ).mono fun _ hn ↦ hn.le
  · classical
    have hfreq : ∃ᶠ n in atTop, t n ≤ t (n + 1) := by
      simpa only [not_lt] using Filter.not_eventually.mp hdec_ev
    have hev₀ : ∀ᶠ n in atTop,
        0 ≤ t n ∧ 0 < σ n ∧ σ n < 1 ∧ t (n + 1) ≤ (1 - σ n) * t n + σ n * h n := by
      filter_upwards [ht, hσ₀, hσ₁, hrec] with n htn hσ₀n hσ₁n hrecn
      exact ⟨htn, hσ₀n, hσ₁n, hrecn⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hstep_small : ∀ᶠ k in atTop, t k ≤ t (k + 1) → t (k + 1) < ε := by
      by_contra hnot
      have hfreq_bad : ∃ᶠ k in atTop, N₀ ≤ k ∧ t k ≤ t (k + 1) ∧ ε ≤ t (k + 1) := by
        have hbad : ∃ᶠ k in atTop, t k ≤ t (k + 1) ∧ ε ≤ t (k + 1) := by
          refine (Filter.not_eventually.mp hnot).mono fun k hk ↦ ?_
          rw [not_imp, not_lt] at hk
          exact hk
        exact hbad.and_eventually (eventually_ge_atTop N₀) |>.mono fun k hk ↦
          ⟨hk.2, hk.1.1, hk.1.2⟩
      obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq_bad
      have hli : (0 : EReal) ≤
          liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop := by
        refine le_liminf_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun i ↦ ?_)
        exact EReal.coe_nonneg.mpr (sub_nonneg.mpr (hφ_prop i).2.1)
      have hls : limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) :=
        hsub φ hφ_mono hli
      obtain ⟨i, hi⟩ := (eventually_lt_of_limsup_ereal_nonpos hls hε).exists
      have hNφ : N₀ ≤ φ i := (hφ_prop i).1
      have hle_h : t (φ i + 1) ≤ h (φ i) :=
        succ_le_of_le_succ (hN₀ (φ i) hNφ).2.1 (hN₀ (φ i) hNφ).2.2.1.le
          (hN₀ (φ i) hNφ).2.2.2 (hφ_prop i).2.1
      linarith [(hφ_prop i).2.2]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev₀.and hstep_small)
    obtain ⟨k₁, hk₁_ge, hk₁_inc⟩ := (frequently_atTop.mp hfreq) N₁
    refine ⟨k₁ + 1, fun n hn ↦ ?_⟩
    have hk₁_lt : k₁ < n := Nat.lt_of_succ_le hn
    let F : Finset ℕ := (Ico N₁ n).filter fun k ↦ t k ≤ t (k + 1)
    have hk₁_mem : k₁ ∈ F := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk₁_ge, hk₁_lt⟩, hk₁_inc⟩
    let τ : ℕ := F.max' ⟨k₁, hk₁_mem⟩
    have hτ_mem : τ ∈ F := max'_mem F ⟨k₁, hk₁_mem⟩
    have hτ_Ico : N₁ ≤ τ ∧ τ < n := mem_Ico.mp (mem_filter.mp hτ_mem).1
    have hτ_inc : t τ ≤ t (τ + 1) := (mem_filter.mp hτ_mem).2
    have hτ_lt_ε : t (τ + 1) < ε := (hN₁ τ hτ_Ico.1).2 hτ_inc
    have hdec_after : ∀ k, τ < k → k < n → t (k + 1) ≤ t k := by
      intro k hτk hkn
      by_contra hnot_le
      have hk_inc : t k ≤ t (k + 1) := le_of_not_ge hnot_le
      have hk_mem : k ∈ F :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨le_trans hτ_Ico.1 hτk.le, hkn⟩, hk_inc⟩
      exact absurd (le_max' F k hk_mem) (not_le_of_gt hτk)
    have htn_le : t n ≤ t (τ + 1) := le_succ_of_forall_Ioo_le hτ_Ico.2 hdec_after
    have htn_nonneg : 0 ≤ t n := (hN₁ n (le_trans hk₁_ge hk₁_lt.le)).1.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htn_nonneg]
    exact htn_le.trans_lt hτ_lt_ε

/-- Saejung–Yotkaew subsequence recurrence criterion (`0`-indexed global form): if `0 ≤ t n`,
`0 < σ n < 1`, and `t (n + 1) ≤ (1 - σ n) * t n + σ n * h n` hold for all `n : ℕ`,
`∑ n ∈ range N, σ n → +∞`, and every strictly increasing subsequence `φ : ℕ → ℕ` with
`(0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop` satisfies
`limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)`, then `Tendsto t atTop (𝓝 0)`. -/
theorem saejung_yotkaew_tendsto_zero {t σ h : ℕ → ℝ}
    (ht : ∀ n, 0 ≤ t n)
    (hσ₀ : ∀ n, 0 < σ n) (hσ₁ : ∀ n, σ n < 1)
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop)
    (hrec : ∀ n, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)) :
    Tendsto t atTop (𝓝 0) :=
  saejung_yotkaew_tendsto_zero_of_eventually (Filter.Eventually.of_forall ht)
    (Filter.Eventually.of_forall hσ₀) (Filter.Eventually.of_forall hσ₁) hσ_div
    (Filter.Eventually.of_forall hrec) hsub

/-- Saejung–Yotkaew subsequence recurrence criterion (`1`-indexed global form): if `0 ≤ t n`,
`0 < σ n < 1`, and `t (n + 1) ≤ (1 - σ n) * t n + σ n * h n` hold for all `n ≥ 1`,
`∑ n ∈ Icc 1 N, σ n → +∞`, and every strictly increasing subsequence `φ : ℕ → ℕ` with
`(0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop` satisfies
`limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)`, then `Tendsto t atTop (𝓝 0)`. -/
theorem saejung_yotkaew_tendsto_zero_of_one_le {t σ h : ℕ → ℝ}
    (ht : ∀ n ≥ 1, 0 ≤ t n)
    (hσ₀ : ∀ n ≥ 1, 0 < σ n) (hσ₁ : ∀ n ≥ 1, σ n < 1)
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Icc 1 N, σ n) atTop atTop)
    (hrec : ∀ n ≥ 1, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)) :
    Tendsto t atTop (𝓝 0) := by
  have hrange_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop := by
    have hshift : Tendsto (fun N ↦ σ 0 + ∑ n ∈ Icc 1 (N - 1), σ n) atTop atTop :=
      tendsto_atTop_add_const_left atTop (σ 0) (hσ_div.comp (tendsto_sub_atTop_nat 1))
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hIcc : Icc 1 (N - 1) = Ico 1 N := by
      ext k
      simp only [mem_Icc, mem_Ico]
      omega
    rw [hIcc, ← sum_range_add_sum_Ico σ hN, sum_range_one]
  exact saejung_yotkaew_tendsto_zero_of_eventually
    ((eventually_ge_atTop 1).mono ht) ((eventually_ge_atTop 1).mono hσ₀)
    ((eventually_ge_atTop 1).mono hσ₁) hrange_div ((eventually_ge_atTop 1).mono hrec) hsub

end SaejungYotkaew

/-! ### Maingé's Perturbed Contraction Boundedness Lemma -/

section MaingeBoundedness

private lemma isBounded_range_of_forall_norm_le {t : ℕ → ℝ} {B : ℝ}
    (hB : ∀ n, ‖t n‖ ≤ B) : Bornology.IsBounded (Set.range t) := by
  rw [Metric.isBounded_iff]
  refine ⟨2 * B, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  have hm : ‖t m‖ ≤ B := hB m
  have hn : ‖t n‖ ≤ B := hB n
  exact (dist_le_norm_add_norm (t m) (t n)).trans (by linarith)

/-- Quantitative upper bound for Maingé's perturbed contraction inequality: if `0 ≤ σ k ≤ 1`,
`s k ≤ σ k * M`, `0 ≤ r k`, and `t (k + 1) ≤ (1 - σ k) * t k + s k + r k` hold for all `k ≥ N`,
then `t (N + m) ≤ max (t N) M + ∑ i ∈ range m, r (N + i)` for every `m : ℕ`. -/
theorem mainge_le_max_add_sum_of_rec {t σ s r : ℕ → ℝ} {N : ℕ} {M : ℝ}
    (hσ₀ : ∀ k ≥ N, 0 ≤ σ k) (hσ₁ : ∀ k ≥ N, σ k ≤ 1)
    (hs : ∀ k ≥ N, s k ≤ σ k * M) (hr : ∀ k ≥ N, 0 ≤ r k)
    (hrec : ∀ k ≥ N, t (k + 1) ≤ (1 - σ k) * t k + s k + r k) (m : ℕ) :
    t (N + m) ≤ max (t N) M + ∑ i ∈ range m, r (N + i) := by
  induction m with
  | zero =>
    simp only [add_zero, range_zero, sum_empty, le_max_left]
  | succ m ih =>
    have hk : N + m ≥ N := Nat.le_add_right N m
    have hσ₀k : 0 ≤ σ (N + m) := hσ₀ (N + m) hk
    have hone_nonneg : 0 ≤ 1 - σ (N + m) := sub_nonneg.mpr (hσ₁ (N + m) hk)
    have hsk : s (N + m) ≤ σ (N + m) * max (t N) M :=
      (hs (N + m) hk).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hσ₀k)
    have hsum_nonneg : 0 ≤ ∑ i ∈ range m, r (N + i) :=
      sum_nonneg fun i _ ↦ hr (N + i) (Nat.le_add_right N i)
    have hstep1 : (1 - σ (N + m)) * t (N + m) ≤
        (1 - σ (N + m)) * (max (t N) M + ∑ i ∈ range m, r (N + i)) :=
      mul_le_mul_of_nonneg_left ih hone_nonneg
    have hstep2 : σ (N + m) * ∑ i ∈ range m, r (N + i) ≥ 0 := mul_nonneg hσ₀k hsum_nonneg
    have hreck := hrec (N + m) hk
    rw [← Nat.add_assoc, sum_range_succ (fun i ↦ r (N + i))]
    linarith

/-- Maingé's perturbed contraction boundedness lemma (eventual form): if eventually `0 ≤ t n`,
`0 ≤ σ n ≤ 1`, `0 ≤ r n`, `s n ≤ σ n * M`, and `t (n + 1) ≤ (1 - σ n) * t n + s n + r n`, with
`Summable r`, then `Bornology.IsBounded (Set.range t)`. -/
theorem mainge_isBounded_range_of_eventually {t σ s r : ℕ → ℝ} {M : ℝ}
    (ht : ∀ᶠ n in atTop, 0 ≤ t n)
    (hσ₀ : ∀ᶠ n in atTop, 0 ≤ σ n) (hσ₁ : ∀ᶠ n in atTop, σ n ≤ 1)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hr_sum : Summable r)
    (hs : ∀ᶠ n in atTop, s n ≤ σ n * M)
    (hrec : ∀ᶠ n in atTop, t (n + 1) ≤ (1 - σ n) * t n + s n + r n) :
    Bornology.IsBounded (Set.range t) := by
  have hev : ∀ᶠ n in atTop, 0 ≤ t n ∧ 0 ≤ σ n ∧ σ n ≤ 1 ∧ 0 ≤ r n ∧
      s n ≤ σ n * M ∧ t (n + 1) ≤ (1 - σ n) * t n + s n + r n := by
    filter_upwards [ht, hσ₀, hσ₁, hr, hs, hrec] with n htn hσ₀n hσ₁n hrn hsn hrecn
    exact ⟨htn, hσ₀n, hσ₁n, hrn, hsn, hrecn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hr_shift : Summable (fun i ↦ r (N + i)) := by
    have hadd : Summable (fun i ↦ r (i + N)) := (summable_nat_add_iff N).mpr hr_sum
    exact hadd.congr fun i ↦ by rw [Nat.add_comm]
  refine isBounded_range_of_forall_norm_le (B := max (∑ j ∈ range N, ‖t j‖)
    (max (t N) M + ∑' i, r (N + i))) fun n ↦ ?_
  rcases lt_or_ge n N with hn | hn
  · have hj : ‖t n‖ ≤ ∑ j ∈ range N, ‖t j‖ :=
      single_le_sum (fun j _ ↦ norm_nonneg (t j)) (mem_range.mpr hn)
    exact hj.trans (le_max_left _ _)
  · have hrec_bound := mainge_le_max_add_sum_of_rec
      (fun k hk ↦ (hN k hk).2.1) (fun k hk ↦ (hN k hk).2.2.1)
      (fun k hk ↦ (hN k hk).2.2.2.2.1) (fun k hk ↦ (hN k hk).2.2.2.1)
      (fun k hk ↦ (hN k hk).2.2.2.2.2) (n - N)
    rw [Nat.add_sub_of_le hn] at hrec_bound
    have hsum_le : ∑ i ∈ range (n - N), r (N + i) ≤ ∑' i, r (N + i) :=
      hr_shift.sum_le_tsum (range (n - N)) fun i _ ↦ (hN (N + i) (Nat.le_add_right N i)).2.2.2.1
    have htn_nonneg : 0 ≤ t n := (hN n hn).1
    rw [Real.norm_eq_abs, abs_of_nonneg htn_nonneg]
    exact (hrec_bound.trans (by linarith)).trans (le_max_right _ _)

/-- Maingé's perturbed contraction boundedness lemma (`0`-indexed global form): if `0 ≤ t n`,
`0 ≤ r n`, `0 < σ n < 1`, `s n ≤ σ n * M` (`0 ≤ M`), and
`t (n + 1) ≤ (1 - σ n) * t n + s n + r n` hold for all `n : ℕ` with `Summable r`, then
`Bornology.IsBounded (Set.range t)`. -/
theorem mainge_isBounded_range {t σ s r : ℕ → ℝ} {M : ℝ}
    (ht : ∀ n, 0 ≤ t n) (hr : ∀ n, 0 ≤ r n)
    (hσ₀ : ∀ n, 0 < σ n) (hσ₁ : ∀ n, σ n < 1)
    (hr_sum : Summable r)
    (hM : 0 ≤ M) (hs : ∀ n, s n ≤ σ n * M)
    (hrec : ∀ n, t (n + 1) ≤ (1 - σ n) * t n + s n + r n) :
    Bornology.IsBounded (Set.range t) := by
  refine isBounded_range_of_forall_norm_le (B := t 0 + M + ∑' i, r i) fun n ↦ ?_
  have hbound := mainge_le_max_add_sum_of_rec (N := 0)
    (fun k _ ↦ (hσ₀ k).le) (fun k _ ↦ (hσ₁ k).le)
    (fun k _ ↦ hs k) (fun k _ ↦ hr k) (fun k _ ↦ hrec k) n
  rw [Nat.zero_add] at hbound
  have hmax : max (t 0) M ≤ t 0 + M := max_le_add_of_nonneg (ht 0) hM
  have hsum : ∑ i ∈ range n, r (0 + i) ≤ ∑' i, r i := by
    simpa only [Nat.zero_add] using hr_sum.sum_le_tsum (range n) fun i _ ↦ hr i
  rw [Real.norm_eq_abs, abs_of_nonneg (ht n)]
  linarith

/-- Maingé's perturbed contraction boundedness lemma (`1`-indexed global form): if `0 ≤ t n`,
`0 ≤ r n`, `0 < σ n < 1`, `s n ≤ σ n * M` (`0 ≤ M`), and
`t (n + 1) ≤ (1 - σ n) * t n + s n + r n` hold for all `n ≥ 1` with
`Summable (fun k ↦ r (k + 1))`, then `Bornology.IsBounded (Set.range t)`. -/
theorem mainge_isBounded_range_of_one_le {t σ s r : ℕ → ℝ} {M : ℝ}
    (ht : ∀ n ≥ 1, 0 ≤ t n) (hr : ∀ n ≥ 1, 0 ≤ r n)
    (hσ₀ : ∀ n ≥ 1, 0 < σ n) (hσ₁ : ∀ n ≥ 1, σ n < 1)
    (hr_sum : Summable (fun k ↦ r (k + 1)))
    (hM : 0 ≤ M) (hs : ∀ n ≥ 1, s n ≤ σ n * M)
    (hrec : ∀ n ≥ 1, t (n + 1) ≤ (1 - σ n) * t n + s n + r n) :
    Bornology.IsBounded (Set.range t) := by
  refine isBounded_range_of_forall_norm_le (B := ‖t 0‖ + t 1 + M + ∑' k, r (k + 1)) fun n ↦ ?_
  cases n with
  | zero =>
    have ht1 : 0 ≤ t 1 := ht 1 le_rfl
    have htsum : 0 ≤ ∑' k, r (k + 1) := tsum_nonneg fun k ↦ hr (k + 1) (Nat.le_add_left 1 k)
    linarith
  | succ m =>
    have hbound := mainge_le_max_add_sum_of_rec (N := 1)
      (fun k hk ↦ (hσ₀ k hk).le) (fun k hk ↦ (hσ₁ k hk).le)
      hs hr hrec m
    rw [Nat.add_comm 1 m] at hbound
    have hmax : max (t 1) M ≤ t 1 + M := max_le_add_of_nonneg (ht 1 le_rfl) hM
    have hsum : ∑ i ∈ range m, r (1 + i) ≤ ∑' k, r (k + 1) := by
      have heq : (∑ i ∈ range m, r (1 + i)) = ∑ k ∈ range m, r (k + 1) :=
        sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
      rw [heq]
      exact hr_sum.sum_le_tsum (range m) fun k _ ↦ hr (k + 1) (Nat.le_add_left 1 k)
    have h0 : 0 ≤ ‖t 0‖ := norm_nonneg (t 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (ht (m + 1) (Nat.le_add_left 1 m))]
    linarith

end MaingeBoundedness

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_natCast_real_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈b⌉₊, fun _ hn ↦ (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)⟩

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ range m, f i ≤ ∏ i ∈ range m, (1 - f i) := by
  induction m with
  | zero => simp only [range_zero, sum_empty, sub_zero, prod_empty, le_refl]
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : 0 ≤ 1 - f m := sub_nonneg.mpr (hf₁ m)
    have h2 : 0 ≤ ∑ i ∈ range m, f i := sum_nonneg fun i _ ↦ hf₀ i
    have h3 : (1 - ∑ i ∈ range m, f i) * (1 - f m) ≤
        (∏ i ∈ range m, (1 - f i)) * (1 - f m) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg h2 (hf₀ m)]

private lemma sum_half_pow_add_two (m : ℕ) :
    ∑ i ∈ range m, ((1 / 2 : ℝ) ^ (i + 2)) = 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

/-- Active non-monotone witness for `saejung_yotkaew_tendsto_zero`: the oscillatory sequence
`t n = 0` for even `n` and `t n = 1 / (n + 1)` for odd `n`, paired with `σ n = 1 / 2` and
`h n = 2 / (n + 2)`, satisfies all hypotheses of `saejung_yotkaew_tendsto_zero`, exhibits
infinitely many strictly increasing steps `t (2 * k) < t (2 * k + 1)`, and converges to `0`. -/
theorem saejung_yotkaew_positive_witness :
    let t : ℕ → ℝ := fun n ↦ if Even n then 0 else 1 / ((n : ℝ) + 1)
    let σ : ℕ → ℝ := fun _ ↦ 1 / 2
    let h : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 2)
    (∀ n, 0 ≤ t n) ∧ (∀ k, t (2 * k) < t (2 * k + 1)) ∧
      (∀ n, 0 < σ n) ∧ (∀ n, σ n < 1) ∧
      Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop ∧
      (∀ n, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
        limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)) ∧
      Tendsto t atTop (𝓝 0) := by
  intro t σ h
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ by
    by_cases hn : Even n <;> simp only [t, hn, ↓reduceIte] <;> positivity
  have ht_osc : ∀ k, t (2 * k) < t (2 * k + 1) := fun k ↦ by
    have hev : Even (2 * k) := even_two_mul k
    have hodd : ¬ Even (2 * k + 1) := by simpa only [Nat.even_add_one, not_not] using hev
    simp only [t, hev, hodd, ↓reduceIte]
    positivity
  have hσ₀ : ∀ n, 0 < σ n := fun _ ↦ by norm_num [σ]
  have hσ₁ : ∀ n, σ n < 1 := fun _ ↦ by norm_num [σ]
  have hσ_div : Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop := by
    have heq : (fun N ↦ ∑ n ∈ range N, σ n) = fun N : ℕ ↦ (N : ℝ) * (1 / 2 : ℝ) := by
      ext N
      simp only [σ, sum_const, card_range, nsmul_eq_mul]
    rw [heq]
    exact tendsto_natCast_real_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hrec : ∀ n, t (n + 1) ≤ (1 - σ n) * t n + σ n * h n := fun n ↦ by
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa only [Nat.even_add_one, not_not] using hn
      simp only [t, σ, h, hn, hn1, ↓reduceIte]
      push_cast
      have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      linarith
    · have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
      simp only [t, σ, h, hn, hn1, ↓reduceIte]
      positivity
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_real_atTop.comp (tendsto_add_atTop_nat 2))
    have hmul : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv.const_mul (2 : ℝ)
    refine hmul.congr fun n ↦ ?_
    simp only [h, div_eq_mul_inv, Nat.cast_add, Nat.cast_ofNat]
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) := fun φ hφ _ ↦
    limsup_ereal_nonpos_of_tendsto_zero (hh_zero.comp hφ.tendsto_atTop)
  exact ⟨ht_nonneg, ht_osc, hσ₀, hσ₁, hσ_div, hrec, hsub,
    saejung_yotkaew_tendsto_zero ht_nonneg hσ₀ hσ₁ hσ_div hrec hsub⟩

/-- Sharpness witness for divergence of `∑ σ n` in `saejung_yotkaew_tendsto_zero`: for
`σ n = (1 / 2) ^ (n + 1)`, `h n = 0`, and `t n = ∏ i ∈ range n, (1 - σ i)`, all hypotheses of
`saejung_yotkaew_tendsto_zero` except divergence of `∑ σ n` hold (including the `EReal`
subsequence `limsup` bound), yet `1 / 4 ≤ t n` for all `n` and `¬ Tendsto t atTop (𝓝 0)`. -/
theorem saejung_yotkaew_sharpness_divergent_sum :
    let σ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    let h : ℕ → ℝ := fun _ ↦ 0
    let t : ℕ → ℝ := fun n ↦ ∏ i ∈ range n, (1 - σ i)
    (∀ n, 0 ≤ t n) ∧ (∀ n, 0 < σ n) ∧ (∀ n, σ n < 1) ∧ Summable σ ∧
      (∀ n, t (n + 1) = (1 - σ n) * t n + σ n * h n) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
        limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal)) ∧
      (∀ n, (1 / 4 : ℝ) ≤ t n) ∧ ¬ Tendsto t atTop (𝓝 0) := by
  intro σ h t
  have hσ₀ : ∀ k, 0 < σ k := fun k ↦ by dsimp only [σ]; positivity
  have hσ₁ : ∀ k, σ k < 1 := fun k ↦ by
    dsimp only [σ]
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
      _ < 1 := by norm_num
  have hσ_sum : Summable σ := by
    have heq : σ = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      ext k; simp only [σ, pow_succ]
    rw [heq]
    exact summable_geometric_two.mul_right (1 / 2 : ℝ)
  have ht_ge : ∀ k, (1 / 4 : ℝ) ≤ t k := fun k ↦ by
    cases k with
    | zero => simp only [t, range_zero, prod_empty]; norm_num
    | succ m =>
      have hprod_split :
          t (m + 1) = (∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2))) * (1 / 2 : ℝ) := by
        dsimp only [t, σ]; rw [prod_range_succ']; norm_num
      have hbern : 1 - ∑ i ∈ range m, ((1 / 2 : ℝ) ^ (i + 2)) ≤
          ∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2)) :=
        one_sub_sum_le_prod_one_sub (fun _ ↦ by positivity) (fun i ↦ (hσ₁ (i + 1)).le) m
      have htail_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2)) := by
        rw [sum_half_pow_add_two] at hbern
        linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1))]
      rw [hprod_split]; linarith
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ by linarith [ht_ge n]
  have hrec : ∀ n, t (n + 1) = (1 - σ n) * t n + σ n * h n := fun n ↦ by
    dsimp only [t, h]; rw [prod_range_succ]; ring
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      (0 : EReal) ≤ liminf (fun i ↦ ((t (φ i + 1) - t (φ i) : ℝ) : EReal)) atTop →
      limsup (fun i ↦ (h (φ i) : EReal)) atTop ≤ (0 : EReal) := fun _ _ _ ↦
    limsup_ereal_nonpos_of_tendsto_zero tendsto_const_nhds
  have hnot_lim : ¬ Tendsto t atTop (𝓝 0) := fun hlim ↦ by
    have hle : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto' hlim ht_ge
    norm_num at hle
  exact ⟨ht_nonneg, hσ₀, hσ₁, hσ_sum, hrec, hsub, ht_ge, hnot_lim⟩

/-- Sharpness witness for `Summable r` in `mainge_isBounded_range`: with `σ n = 1 / (n + 2)`,
`s n = 0`, `M = 0`, `r n = 1`, and `t n = n * (n + 3) / (2 * (n + 1))`, one has `0 ≤ t n`,
`0 ≤ r n`, `0 < σ n < 1`, `∑ n ∈ range N, σ n → +∞`, `0 ≤ M`, `s n ≤ σ n * M`, and exact
equality `t (n + 1) = (1 - σ n) * t n + s n + r n`, yet `n / 2 ≤ t n`, `t n → +∞`, and
`¬ Bornology.IsBounded (Set.range t)`. -/
theorem mainge_sharpness_summable_error :
    let σ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let s : ℕ → ℝ := fun _ ↦ 0
    let M : ℝ := 0
    let r : ℕ → ℝ := fun _ ↦ 1
    let t : ℕ → ℝ := fun n ↦ (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1))
    (∀ n, 0 ≤ t n) ∧ (∀ n, 0 ≤ r n) ∧ ¬ Summable r ∧
      (∀ n, 0 < σ n) ∧ (∀ n, σ n < 1) ∧
      Tendsto (fun N ↦ ∑ n ∈ range N, σ n) atTop atTop ∧
      0 ≤ M ∧ (∀ n, s n ≤ σ n * M) ∧
      (∀ n, t (n + 1) = (1 - σ n) * t n + s n + r n) ∧
      (∀ n : ℕ, (n : ℝ) / 2 ≤ t n) ∧ Tendsto t atTop atTop ∧
      ¬ Bornology.IsBounded (Set.range t) := by
  intro σ s M r t
  have hσ₀ : ∀ k, 0 < σ k := fun k ↦ by dsimp only [σ]; positivity
  have hσ₁ : ∀ k, σ k < 1 := fun k ↦ by
    dsimp only [σ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hσ_div : Tendsto (fun n ↦ ∑ k ∈ range n, σ k) atTop atTop := by
    have hnsum : ¬ Summable σ := by
      have heq : σ = fun k ↦ (((k + 2 : ℕ) : ℝ))⁻¹ := by
        ext k; simp only [σ, one_div, Nat.cast_add, Nat.cast_ofNat]
      rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2]
      exact Real.not_summable_natCast_inv
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hσ₀ k).le).mp hnsum
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ by dsimp only [t]; positivity
  have hr_nonneg : ∀ n, 0 ≤ r n := fun _ ↦ zero_le_one
  have hr_nsum : ¬ Summable r := fun hsum ↦ by
    have hzero : Tendsto r atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
    norm_num at h10
  have hs_le : ∀ n, s n ≤ σ n * M := fun _ ↦ by simp only [s, M, mul_zero, le_rfl]
  have hrec : ∀ n, t (n + 1) = (1 - σ n) * t n + s n + r n := fun n ↦ by
    dsimp only [t, σ, s, r]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have ht_ge : ∀ n : ℕ, (n : ℝ) / 2 ≤ t n := fun n ↦ by
    dsimp only [t]
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ zero_lt_two hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_div : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono ht_ge ?_
    simpa only [div_eq_mul_inv] using
      tendsto_natCast_real_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have ht_unbdd : ¬ Bornology.IsBounded (Set.range t) := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht_div (t 0 + C + 1)).exists
    have hdist : dist (t n) (t 0) ≤ C := hC ⟨n, rfl⟩ ⟨0, rfl⟩
    rw [Real.dist_eq] at hdist
    have hsub : t n - t 0 ≤ C := (le_abs_self _).trans hdist
    linarith
  exact ⟨ht_nonneg, hr_nonneg, hr_nsum, hσ₀, hσ₁, hσ_div, le_rfl, hs_le, hrec, ht_ge, ht_div,
    ht_unbdd⟩

end Witnesses

end Optimization
