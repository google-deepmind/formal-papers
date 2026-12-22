module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.PSeries

/-!
# Xu's Contraction-Perturbation Recurrence

Convergence of Halpern, viscosity, and regularized iterative schemes in Banach and Hilbert spaces
routinely reduces to a scalar contraction-perturbation inequality of the form
`U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k` (or its quotient form
`U (k + 1) ≤ (1 - θ k) * U k + ζ k`), where `θ k ∈ [0, 1]` has divergent partial sums, the
relative perturbation `ε k` (or `ζ k / θ k`) is asymptotically nonpositive, and `γ` is a
summable nonnegative additive error.

This module establishes the quantitative exponential decay bound for such recurrences via
`1 - x ≤ Real.exp (-x)`, proves Xu's convergence theorem in full eventual additive-perturbation
generality together with its multiplicative, `limsup`, quotient, non-summability, and global
everywhere specializations, and supplies positive and hypothesis-sharpness witnesses showing that
both divergence of `∑ θ k` and asymptotic vanishing of `ζ k / θ k` are essential.

## Main declarations

- `max_sub_le_exp_neg_sum_mul_add_sum_of_rec`: quantitative exponential decay bound
  `max (U (N + m) - δ) 0 ≤ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 +`
  `∑ i ∈ range m, γ (N + i)` for recurrences with nonnegative additive perturbations `γ`.
- `max_sub_le_exp_neg_sum_mul_of_rec`: quantitative exponential decay bound without additive
  perturbation (`γ = 0`).
- `xu_tendsto_zero_of_summable_add`: full Xu convergence theorem with eventually nonnegative `U`,
  eventually `θ k ∈ [0, 1]` with divergent partial sums, `∀ δ > 0, ∀ᶠ k, ε k ≤ δ`, and eventually
  nonnegative summable `γ`.
- `xu_tendsto_zero_of_eventually_mul`, `xu_tendsto_zero_of_eventually_mul_tendsto`,
  `xu_tendsto_zero_of_eventually_mul_limsup`, `xu_tendsto_zero_of_eventually_mul_of_not_summable`:
  eventual multiplicative-perturbation forms (`γ = 0`) under tail upper bounds, convergence to `0`,
  upper-bounded `limsup ≤ 0`, and non-summability of `θ`.
- `xu_tendsto_zero_of_eventually_div`, `xu_tendsto_zero_of_eventually_div_tendsto`,
  `xu_tendsto_zero_of_eventually_div_of_not_summable`: eventual quotient forms
  `U (k + 1) ≤ (1 - θ k) * U k + ζ k` with eventually `0 < θ k ≤ 1`.
- `xu_tendsto_zero_of_le_one`, `xu_tendsto_zero_of_not_summable`, `xu_tendsto_zero`: direct
  everywhere forms with `0 < θ k ≤ 1` or `0 < θ k < 1`, divergent partial sums or `¬ Summable θ`,
  and `ζ k / θ k → 0`.
- `xu_positive_witness`: active nontrivial witness `θ k = 1 / (k + 2)`, `ζ k = 0`,
  `U k = 1 / (k + 1)` satisfying all hypotheses of `xu_tendsto_zero` with `U k → 0`.
- `xu_sharpness_divergent_sum`: sharpness witness `θ k = (1 / 2) ^ (k + 1)`, `ζ k = 0`,
  `U k = ∏ i ∈ range k, (1 - θ i)` showing `1 / 4 ≤ U k` for all `k` and `¬ Tendsto U atTop (𝓝 0)`
  when `Summable θ`.
- `xu_sharpness_quotient_tendsto_zero`: sharpness witness `θ k = 1 / 2`, `ζ k = 1 / 2`, `U k = 1`
  showing `¬ Tendsto U atTop (𝓝 0)` when `∑ θ k = ∞` but `ζ k / θ k` does not tend to `0`.

## References

* Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed
  Parameters*, arXiv:2110.07015 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Real Topology

section Quantitative

/-- Quantitative exponential decay estimate with nonnegative additive perturbations: if
`θ k ∈ [0, 1]`, `ε k ≤ δ`, `0 ≤ γ k`, and
`U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k` for all `k ≥ N`, then for every `m : ℕ`,
`max (U (N + m) - δ) 0` is bounded by
`exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 + ∑ i ∈ range m, γ (N + i)`. -/
theorem max_sub_le_exp_neg_sum_mul_add_sum_of_rec {U θ ε γ : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hθ₀ : ∀ k ≥ N, 0 ≤ θ k) (hθ₁ : ∀ k ≥ N, θ k ≤ 1)
    (hε : ∀ k ≥ N, ε k ≤ δ) (hγ : ∀ k ≥ N, 0 ≤ γ k)
    (hrec : ∀ k ≥ N, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k) (m : ℕ) :
    max (U (N + m) - δ) 0 ≤
      exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 + ∑ i ∈ range m, γ (N + i) := by
  induction m with
  | zero =>
    simp only [add_zero, range_zero, sum_empty, neg_zero, exp_zero, one_mul, le_refl]
  | succ m ih =>
    have hk : N + m ≥ N := Nat.le_add_right N m
    have hθ₀k : 0 ≤ θ (N + m) := hθ₀ (N + m) hk
    have hθ₁k : θ (N + m) ≤ 1 := hθ₁ (N + m) hk
    have hεk : ε (N + m) ≤ δ := hε (N + m) hk
    have hγk : 0 ≤ γ (N + m) := hγ (N + m) hk
    have hreck : U (N + m + 1) ≤
        (1 - θ (N + m)) * U (N + m) + θ (N + m) * ε (N + m) + γ (N + m) := hrec (N + m) hk
    have hone_sub_nonneg : 0 ≤ 1 - θ (N + m) := sub_nonneg.mpr hθ₁k
    have hstep_sub : U (N + (m + 1)) - δ ≤
        (1 - θ (N + m)) * max (U (N + m) - δ) 0 + γ (N + m) := by
      have h1 : θ (N + m) * ε (N + m) ≤ θ (N + m) * δ :=
        mul_le_mul_of_nonneg_left hεk hθ₀k
      have h2 : (1 - θ (N + m)) * (U (N + m) - δ) ≤
          (1 - θ (N + m)) * max (U (N + m) - δ) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hone_sub_nonneg
      rw [← Nat.add_assoc]
      linarith
    have hstep_max : max (U (N + (m + 1)) - δ) 0 ≤
        (1 - θ (N + m)) * max (U (N + m) - δ) 0 + γ (N + m) :=
      max_le hstep_sub (add_nonneg (mul_nonneg hone_sub_nonneg (le_max_right _ _)) hγk)
    have hexp_step : 1 - θ (N + m) ≤ exp (-θ (N + m)) := by
      simpa only [neg_add_eq_sub] using add_one_le_exp (-θ (N + m))
    have hexp_le_one : exp (-θ (N + m)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hθ₀k)
    have hsum_γ_nonneg : 0 ≤ ∑ i ∈ range m, γ (N + i) :=
      sum_nonneg fun i _ ↦ hγ (N + i) (Nat.le_add_right N i)
    have hmul_γ : exp (-θ (N + m)) * (∑ i ∈ range m, γ (N + i)) ≤ ∑ i ∈ range m, γ (N + i) :=
      mul_le_of_le_one_left hsum_γ_nonneg hexp_le_one
    calc max (U (N + (m + 1)) - δ) 0
        ≤ (1 - θ (N + m)) * max (U (N + m) - δ) 0 + γ (N + m) := hstep_max
      _ ≤ exp (-θ (N + m)) * max (U (N + m) - δ) 0 + γ (N + m) := by gcongr
      _ ≤ exp (-θ (N + m)) *
            (exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 + ∑ i ∈ range m, γ (N + i)) +
            γ (N + m) := by gcongr
      _ = exp (-∑ i ∈ range (m + 1), θ (N + i)) * max (U N - δ) 0 +
            exp (-θ (N + m)) * (∑ i ∈ range m, γ (N + i)) + γ (N + m) := by
          rw [sum_range_succ, neg_add, exp_add]
          ring
      _ ≤ exp (-∑ i ∈ range (m + 1), θ (N + i)) * max (U N - δ) 0 +
            ∑ i ∈ range (m + 1), γ (N + i) := by
          rw [sum_range_succ (fun i ↦ γ (N + i))]
          linarith

/-- Quantitative exponential decay estimate for Xu's contraction-perturbation recurrence: if
`0 ≤ θ k`, `θ k ≤ 1`, `ε k ≤ δ`, and `U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k` for all `k ≥ N`,
then for every `m : ℕ`,
`max (U (N + m) - δ) 0 ≤ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0`. -/
theorem max_sub_le_exp_neg_sum_mul_of_rec {U θ ε : ℕ → ℝ} {N : ℕ} {δ : ℝ}
    (hθ₀ : ∀ k ≥ N, 0 ≤ θ k) (hθ₁ : ∀ k ≥ N, θ k ≤ 1)
    (hε : ∀ k ≥ N, ε k ≤ δ)
    (hrec : ∀ k ≥ N, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k) (m : ℕ) :
    max (U (N + m) - δ) 0 ≤ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - δ) 0 := by
  simpa only [sum_const_zero, add_zero] using
    max_sub_le_exp_neg_sum_mul_add_sum_of_rec hθ₀ hθ₁ hε (fun _ _ ↦ le_rfl)
      (fun k hk ↦ by simpa only [add_zero] using hrec k hk) m

end Quantitative

section XuConvergence

private lemma tendsto_sum_range_atTop_of_eventually_nonneg_of_not_summable {θ : ℕ → ℝ}
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ_nsum : ¬ Summable θ) :
    Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hθ₀
  have hshift_nsum : ¬ Summable (fun k ↦ θ (k + N)) := by
    rwa [summable_nat_add_iff N]
  have hshift_nonneg : ∀ k, 0 ≤ θ (k + N) := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  have hshift_div : Tendsto (fun m ↦ ∑ k ∈ range m, θ (k + N)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hshift_nonneg).mp hshift_nsum
  have hcomp : Tendsto (fun n ↦ ∑ k ∈ range N, θ k + ∑ i ∈ range (n - N), θ (i + N))
      atTop atTop :=
    tendsto_atTop_add_const_left atTop (∑ k ∈ range N, θ k)
      (hshift_div.comp (tendsto_sub_atTop_nat N))
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsplit := sum_range_add θ N (n - N)
  rw [Nat.add_sub_of_le hn] at hsplit
  rw [hsplit]
  congr 1
  exact sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

private lemma eventually_le_of_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ :=
  fun δ hδ ↦ ((tendsto_order.mp hε).2 δ hδ).mono fun _ h ↦ h.le

/-- Full Xu contraction-perturbation convergence theorem with an additive summable error: if
eventually `0 ≤ U k`, `0 ≤ θ k ≤ 1`, `0 ≤ γ k`, and
`U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k`, the partial sums `∑ k ∈ range n, θ k` diverge to
`+∞`, `ε k` is eventually at most every positive threshold `δ > 0`, and `Summable γ`, then
`Tendsto U atTop (𝓝 0)`. -/
theorem xu_tendsto_zero_of_summable_add {U θ ε γ : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hε : ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ)
    (hγ₀ : ∀ᶠ k in atTop, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Tendsto U atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hδ : 0 < η / 3 := by linarith
  have hS_cauchy : CauchySeq (fun n ↦ ∑ k ∈ range n, γ k) :=
    hγ_sum.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨Nγ, hNγ⟩ := Metric.cauchySeq_iff.mp hS_cauchy (η / 3) hδ
  have hev : ∀ᶠ k in atTop,
      0 ≤ U k ∧ 0 ≤ θ k ∧ θ k ≤ 1 ∧ ε k ≤ η / 3 ∧ 0 ≤ γ k ∧
        U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k + γ k ∧ Nγ ≤ k := by
    filter_upwards [hU, hθ₀, hθ₁, hε (η / 3) hδ, hγ₀, hrec, eventually_ge_atTop Nγ] with k
      hUk hθ₀k hθ₁k hεk hγ₀k hreck hkNγ
    exact ⟨hUk, hθ₀k, hθ₁k, hεk, hγ₀k, hreck, hkNγ⟩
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
      Tendsto (fun m ↦ exp (-∑ i ∈ range m, θ (N + i)) * max (U N - η / 3) 0) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m ↦ -∑ i ∈ range m, θ (N + i)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hθ_shift_div
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_exp_atBot.comp hneg).mul_const (max (U N - η / 3) 0)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hexp_zero).2 (η / 3) hδ)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
  have hMn : M ≤ n - N := Nat.le_sub_of_add_le' hn
  have hU_nonneg : 0 ≤ U n := (hN n hNn).1
  have hbound := max_sub_le_exp_neg_sum_mul_add_sum_of_rec
    (fun k hk ↦ (hN k hk).2.1) (fun k hk ↦ (hN k hk).2.2.1)
    (fun k hk ↦ (hN k hk).2.2.2.1) (fun k hk ↦ (hN k hk).2.2.2.2.1)
    (fun k hk ↦ (hN k hk).2.2.2.2.2.1) (n - N)
  rw [Nat.add_sub_of_le hNn] at hbound
  have htail_γ : ∑ i ∈ range (n - N), γ (N + i) < η / 3 := by
    have hN_ge : Nγ ≤ N := (hN N le_rfl).2.2.2.2.2.2
    have hdist := hNγ (N + (n - N)) (le_trans hN_ge (Nat.le_add_right N _)) N hN_ge
    rw [Real.dist_eq, sum_range_add, add_sub_cancel_left] at hdist
    exact (le_abs_self _).trans_lt hdist
  have hexp_lt : exp (-∑ i ∈ range (n - N), θ (N + i)) * max (U N - η / 3) 0 < η / 3 :=
    hM (n - N) hMn
  have hU_lt : U n < η := by
    have hle : U n - η / 3 ≤ max (U n - η / 3) 0 := le_max_left _ _
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hU_nonneg]
  exact hU_lt

/-- Xu's recurrence convergence theorem in eventual multiplicative form: if eventually `0 ≤ U k`,
`0 ≤ θ k ≤ 1`, and `U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k`, the partial sums
`∑ k ∈ range n, θ k` diverge to `+∞`, and `ε k` is eventually at most every `δ > 0`, then
`Tendsto U atTop (𝓝 0)`. -/
theorem xu_tendsto_zero_of_eventually_mul {U θ ε : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hε : ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_summable_add hU hθ₀ hθ₁
    (hrec.mono fun _ h ↦ by simpa only [add_zero] using h)
    hθ_div hε (Eventually.of_forall fun _ ↦ le_rfl) summable_zero

/-- Xu's recurrence convergence theorem in eventual multiplicative form with
`Tendsto ε atTop (𝓝 0)`. -/
theorem xu_tendsto_zero_of_eventually_mul_tendsto {U θ ε : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_mul hU hθ₀ hθ₁ hrec hθ_div (eventually_le_of_tendsto_zero hε)

/-- Xu's recurrence convergence theorem in eventual multiplicative form under an upper-bounded
`limsup ε atTop ≤ 0` hypothesis. -/
theorem xu_tendsto_zero_of_eventually_mul_limsup {U θ ε : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε) (hε_ls : limsup ε atTop ≤ 0) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_mul hU hθ₀ hθ₁ hrec hθ_div fun _ hδ ↦
    (eventually_lt_of_limsup_lt (hε_ls.trans_lt hδ) hε_bdd).mono fun _ h ↦ h.le

/-- Xu's recurrence convergence theorem in eventual multiplicative form using `¬ Summable θ` in
place of explicit divergence of partial sums. -/
theorem xu_tendsto_zero_of_eventually_mul_of_not_summable {U θ ε : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 ≤ θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + θ k * ε k)
    (hθ_nsum : ¬ Summable θ)
    (hε : ∀ δ > 0, ∀ᶠ k in atTop, ε k ≤ δ) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_mul hU hθ₀ hθ₁ hrec
    (tendsto_sum_range_atTop_of_eventually_nonneg_of_not_summable hθ₀ hθ_nsum) hε

/-- Xu's recurrence convergence theorem in eventual quotient form: if eventually `0 ≤ U k`,
`0 < θ k ≤ 1`, and `U (k + 1) ≤ (1 - θ k) * U k + ζ k`, the partial sums `∑ k ∈ range n, θ k`
diverge to `+∞`, and `ζ k / θ k` is eventually at most every `δ > 0`, then
`Tendsto U atTop (𝓝 0)`. -/
theorem xu_tendsto_zero_of_eventually_div {U θ ζ : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 < θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hζ : ∀ δ > 0, ∀ᶠ k in atTop, ζ k / θ k ≤ δ) :
    Tendsto U atTop (𝓝 0) := by
  refine xu_tendsto_zero_of_eventually_mul hU (hθ₀.mono fun _ h ↦ h.le) hθ₁ ?_ hθ_div hζ
  filter_upwards [hθ₀, hrec] with k hθk hreck
  rwa [mul_div_cancel₀ (ζ k) hθk.ne']

/-- Xu's recurrence convergence theorem in eventual quotient form with
`Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0)`. -/
theorem xu_tendsto_zero_of_eventually_div_tendsto {U θ ζ : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 < θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hζ : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_div hU hθ₀ hθ₁ hrec hθ_div (eventually_le_of_tendsto_zero hζ)

/-- Xu's recurrence convergence theorem in eventual quotient form using `¬ Summable θ`. -/
theorem xu_tendsto_zero_of_eventually_div_of_not_summable {U θ ζ : ℕ → ℝ}
    (hU : ∀ᶠ k in atTop, 0 ≤ U k)
    (hθ₀ : ∀ᶠ k in atTop, 0 < θ k) (hθ₁ : ∀ᶠ k in atTop, θ k ≤ 1)
    (hrec : ∀ᶠ k in atTop, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_nsum : ¬ Summable θ)
    (hζ : ∀ δ > 0, ∀ᶠ k in atTop, ζ k / θ k ≤ δ) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_div hU hθ₀ hθ₁ hrec
    (tendsto_sum_range_atTop_of_eventually_nonneg_of_not_summable
      (hθ₀.mono fun _ h ↦ h.le) hθ_nsum) hζ

/-- Global quotient form of Xu's recurrence convergence theorem with `0 < θ k ≤ 1` and divergent
partial sums `∑ k ∈ range n, θ k → +∞`. -/
theorem xu_tendsto_zero_of_le_one {U θ ζ : ℕ → ℝ}
    (hU : ∀ k, 0 ≤ U k) (hθ₀ : ∀ k, 0 < θ k) (hθ₁ : ∀ k, θ k ≤ 1)
    (hrec : ∀ k, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hζ : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_eventually_div_tendsto (Eventually.of_forall hU) (Eventually.of_forall hθ₀)
    (Eventually.of_forall hθ₁) (Eventually.of_forall hrec) hθ_div hζ

/-- Global quotient form of Xu's recurrence convergence theorem with `0 < θ k ≤ 1` and
`¬ Summable θ`. -/
theorem xu_tendsto_zero_of_not_summable {U θ ζ : ℕ → ℝ}
    (hU : ∀ k, 0 ≤ U k) (hθ₀ : ∀ k, 0 < θ k) (hθ₁ : ∀ k, θ k ≤ 1)
    (hrec : ∀ k, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_nsum : ¬ Summable θ)
    (hζ : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_le_one hU hθ₀ hθ₁ hrec
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hθ₀ k).le).mp hθ_nsum) hζ

/-- Classical global quotient form of Xu's contraction-perturbation recurrence theorem: if
`0 ≤ U k`, `0 < θ k < 1`, `U (k + 1) ≤ (1 - θ k) * U k + ζ k` for all `k : ℕ`,
`∑ k ∈ range n, θ k → +∞`, and `ζ k / θ k → 0`, then `Tendsto U atTop (𝓝 0)`. -/
theorem xu_tendsto_zero {U θ ζ : ℕ → ℝ}
    (hU : ∀ k, 0 ≤ U k) (hθ₀ : ∀ k, 0 < θ k) (hθ₁ : ∀ k, θ k < 1)
    (hrec : ∀ k, U (k + 1) ≤ (1 - θ k) * U k + ζ k)
    (hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop)
    (hζ : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0)) :
    Tendsto U atTop (𝓝 0) :=
  xu_tendsto_zero_of_le_one hU hθ₀ (fun k ↦ (hθ₁ k).le) hrec hθ_div hζ

end XuConvergence

section Witnesses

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

/-- Positive non-vacuity witness for `xu_tendsto_zero`: the harmonic-step sequence
`θ k = 1 / (k + 2)`, `ζ k = 0`, `U k = 1 / (k + 1)` satisfies `0 < U k`, `0 < θ k < 1`,
`U (k + 1) = (1 - θ k) * U k + ζ k`, `∑ k ∈ range n, θ k → +∞`, `ζ k / θ k → 0`, and
`Tendsto U atTop (𝓝 0)`. -/
theorem xu_positive_witness :
    let U : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let ζ : ℕ → ℝ := fun _ ↦ 0
    (∀ k, 0 < U k) ∧ (∀ k, 0 < θ k) ∧ (∀ k, θ k < 1) ∧
      (∀ k, U (k + 1) = (1 - θ k) * U k + ζ k) ∧
      Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop ∧
      Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0) ∧
      Tendsto U atTop (𝓝 0) := by
  intro U θ ζ
  have hU_pos : ∀ k, 0 < U k := fun k ↦ by dsimp only [U]; positivity
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by dsimp only [θ]; positivity
  have hθ_lt : ∀ k, θ k < 1 := fun k ↦ by
    dsimp only [θ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrec_eq : ∀ k, U (k + 1) = (1 - θ k) * U k + ζ k := fun k ↦ by
    dsimp only [U, θ, ζ]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop := by
    have hnsum : ¬ Summable θ := by
      have heq : θ = fun k ↦ (((k + 2 : ℕ) : ℝ))⁻¹ := by
        ext k
        simp only [θ, one_div, Nat.cast_add, Nat.cast_ofNat]
      rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2]
      exact Real.not_summable_natCast_inv
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hθ_pos k).le).mp hnsum
  have hζ_lim : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0) := by
    simpa only [ζ, zero_div] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  have hU_lim : Tendsto U atTop (𝓝 0) :=
    xu_tendsto_zero (fun k ↦ (hU_pos k).le) hθ_pos hθ_lt (fun k ↦ (hrec_eq k).le) hθ_div hζ_lim
  exact ⟨hU_pos, hθ_pos, hθ_lt, hrec_eq, hθ_div, hζ_lim, hU_lim⟩

/-- Sharpness witness for divergence of `∑ θ k` in Xu's recurrence: with the summable step sizes
`θ k = (1 / 2) ^ (k + 1)`, zero perturbation `ζ k = 0`, and
`U k = ∏ i ∈ range k, (1 - θ i)`, all hypotheses of `xu_tendsto_zero` except divergence of
`∑ θ k` hold, yet `1 / 4 ≤ U k` for every `k : ℕ` and consequently `¬ Tendsto U atTop (𝓝 0)`. -/
theorem xu_sharpness_divergent_sum :
    let θ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let ζ : ℕ → ℝ := fun _ ↦ 0
    let U : ℕ → ℝ := fun k ↦ ∏ i ∈ range k, (1 - θ i)
    (∀ k, 0 < θ k) ∧ (∀ k, θ k < 1) ∧ Summable θ ∧
      (∀ k, U (k + 1) = (1 - θ k) * U k + ζ k) ∧
      Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0) ∧
      (∀ k, (1 / 4 : ℝ) ≤ U k) ∧ ¬ Tendsto U atTop (𝓝 0) := by
  intro θ ζ U
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ by dsimp only [θ]; positivity
  have hθ_lt : ∀ k, θ k < 1 := fun k ↦ by
    dsimp only [θ]
    calc (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
      _ < 1 := by norm_num
  have hθ_sum : Summable θ := by
    have heq : θ = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      ext k
      simp only [θ, pow_succ]
    rw [heq]
    exact summable_geometric_two.mul_right (1 / 2 : ℝ)
  have hrec_eq : ∀ k, U (k + 1) = (1 - θ k) * U k + ζ k := fun k ↦ by
    simp only [U, ζ, prod_range_succ, add_zero, mul_comm]
  have hζ_lim : Tendsto (fun k ↦ ζ k / θ k) atTop (𝓝 0) := by
    simpa only [ζ, zero_div] using tendsto_const_nhds (x := (0 : ℝ)) (f := atTop)
  have hU_ge : ∀ k, (1 / 4 : ℝ) ≤ U k := fun k ↦ by
    cases k with
    | zero =>
      simp only [U, range_zero, prod_empty]
      norm_num
    | succ m =>
      have hprod_split :
          U (m + 1) = (∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2))) * (1 / 2 : ℝ) := by
        dsimp only [U, θ]
        rw [prod_range_succ']
        norm_num
      have hbern : 1 - ∑ i ∈ range m, ((1 / 2 : ℝ) ^ (i + 2)) ≤
          ∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2)) :=
        one_sub_sum_le_prod_one_sub (fun i ↦ by positivity)
          (fun i ↦ (hθ_lt (i + 1)).le) m
      have htail_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ range m, (1 - (1 / 2 : ℝ) ^ (i + 2)) := by
        rw [sum_half_pow_add_two] at hbern
        have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
        linarith
      rw [hprod_split]
      linarith
  have hnot_lim : ¬ Tendsto U atTop (𝓝 0) := fun hlim ↦ by
    have hle : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto' hlim hU_ge
    norm_num at hle
  exact ⟨hθ_pos, hθ_lt, hθ_sum, hrec_eq, hζ_lim, hU_ge, hnot_lim⟩

/-- Sharpness witness for `ζ k / θ k → 0` in Xu's recurrence: with `θ k = 1 / 2`, `ζ k = 1 / 2`,
and `U k = 1`, all hypotheses of `xu_tendsto_zero` except `ζ k / θ k → 0` hold (including
`∑ k ∈ range n, θ k → +∞`), yet `ζ k / θ k = 1` and `¬ Tendsto U atTop (𝓝 0)`. -/
theorem xu_sharpness_quotient_tendsto_zero :
    let θ : ℕ → ℝ := fun _ ↦ 1 / 2
    let ζ : ℕ → ℝ := fun _ ↦ 1 / 2
    let U : ℕ → ℝ := fun _ ↦ 1
    (∀ k, 0 < U k) ∧ (∀ k, 0 < θ k) ∧ (∀ k, θ k < 1) ∧
      (∀ k, U (k + 1) = (1 - θ k) * U k + ζ k) ∧
      Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop ∧
      (∀ k, ζ k / θ k = 1) ∧ ¬ Tendsto U atTop (𝓝 0) := by
  intro θ ζ U
  have hθ_div : Tendsto (fun n ↦ ∑ k ∈ range n, θ k) atTop atTop := by
    have heq : (fun n ↦ ∑ k ∈ range n, θ k) = fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) := by
      ext n
      simp only [θ, sum_const, card_range, nsmul_eq_mul]
    rw [heq]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hnot_lim : ¬ Tendsto U atTop (𝓝 0) := fun hlim ↦ by
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h1
  exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num [U, θ, ζ], hθ_div, fun _ ↦ by norm_num [θ, ζ], hnot_lim⟩

end Witnesses
