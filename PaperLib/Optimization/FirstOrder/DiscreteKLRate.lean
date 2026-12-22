/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# R-Linear Convergence, Three-Sequence Decay, and Discrete KL Rate Trichotomy

Reusable infrastructure for discrete Kurdyka–Łojasiewicz (`KL`) convergence rate analysis
and R-linear sequence decay on pseudometric and normed spaces:

1. **R-linear convergence (`Optimization.ConvergesRLinearlyTo`)**: geometric envelope
   `dist (x k) xStar ≤ C * μ ^ k` (`μ ∈ (0, 1)`, `C > 0`, `k ≥ k₀`), complete API (`_def`, `_iff`,
   eventual-equality congruence, limit, error summability, uniqueness), and implication
   `ConvergesQLinearlyTo.convergesRLinearlyTo`.
2. **Three-sequence Q/R-linear decay lemma**: if `c₁ * β k ^ 2 ≤ α k - α (k + 1)`,
   `c₂ * γ k ≤ β k`, and `α k ≤ c₃ * γ k ^ 2` eventually for nonnegative `α, β, γ : ℕ → ℝ`,
   then `α` decays Q-linearly to `0` while `β` and `γ` converge R-linearly to `0`.
3. **Discrete power-telescoping tail lemmas and Łojasiewicz rate trichotomy**: proved in Lean with
   standard axioms, finite
   termination (`θ = 0`), R-linear convergence (`θ ∈ (0, 1 / 2]`), and polynomial
   `O(k ^ (-((1 - θ) / (2 * θ - 1))))` rate (`θ ∈ (1 / 2, 1)`), together with bridges from
   `VariationalAnalysis.SatisfiesSubdiffKLOn` and `VariationalAnalysis.HasSubdiffLojasiewiczAt`.
4. **Positive and negative sharpness witnesses on `ℝ`**: concrete `[Nontrivial]` witnesses for
   `θ = 0`, `θ = 1 / 2`, `θ = 3 / 4`, the three-sequence decay lemma, and a proof that
   `fun k ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)` does not converge R-linearly to `0`.

## Main declarations

- `Optimization.ConvergesRLinearlyTo`, `Optimization.convergesRLinearlyTo_def`,
  `Optimization.convergesRLinearlyTo_iff`, `Optimization.convergesRLinearlyTo_congr`,
  `Optimization.convergesRLinearlyTo_of_eventually_le`,
  `Optimization.ConvergesRLinearlyTo.tendsto_dist_zero`,
  `Optimization.ConvergesRLinearlyTo.tendsto`,
  `Optimization.ConvergesRLinearlyTo.summable_dist`,
  `Optimization.ConvergesRLinearlyTo.unique_limit`,
  `Optimization.ConvergesQLinearlyTo.convergesRLinearlyTo`,
  `Optimization.convergesRLinearlyTo_iff_exists_norm_le`.
- `Optimization.exists_convergesQLinearlyTo_and_convergesRLinearlyTo_of_three_seq`.
- `Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ`,
  `Optimization.convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc`,
  `Optimization.rpow_tail_le_of_rpow_le_sub_succ_gt_one`,
  `Optimization.norm_sub_le_mul_rpow_of_kl_descent`,
  `Optimization.discrete_lojasiewicz_rate_trichotomy`,
  `Optimization.subdiffKL_lojasiewicz_rate_trichotomy`,
  `Optimization.hasSubdiffLojasiewiczAt_rate_dichotomy`.
- `Optimization.exists_three_seq_qLinear_rLinear_witness`,
  `Optimization.exists_discreteKLRate_zero_witness`,
  `Optimization.exists_discreteKLRate_one_half_witness`,
  `Optimization.exists_discreteKLRate_three_quarters_witness`,
  `Optimization.not_convergesRLinearlyTo_inv_sqrt`.

## References

* Peng Wang, Huikang Liu, Anthony Man-Cho So, *Linear Convergence of a Proximal Alternating
  Minimization Method with Extrapolation for $\ell_1$-Norm Principal Component Analysis*,
  arXiv:2107.07107 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### R-linear convergence -/

section RLinear

variable {H : Type*} [PseudoMetricSpace H]

/-- A sequence `x : ℕ → H` in a pseudometric space converges R-linearly to `xStar` if there exist
`μ ∈ (0, 1)`, `C > 0`, and `k₀ : ℕ` such that `dist (x k) xStar ≤ C * μ ^ k` for all
`k ≥ k₀`. -/
def ConvergesRLinearlyTo (x : ℕ → H) (xStar : H) : Prop :=
  ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, dist (x k) xStar ≤ C * μ ^ k

/-- Definitional equality unfolding `Optimization.ConvergesRLinearlyTo`. -/
lemma convergesRLinearlyTo_def (x : ℕ → H) (xStar : H) :
    ConvergesRLinearlyTo x xStar =
      (∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, dist (x k) xStar ≤ C * μ ^ k) :=
  rfl

/-- Simplification characterization of `Optimization.ConvergesRLinearlyTo`. -/
@[simp, grind =]
lemma convergesRLinearlyTo_iff {x : ℕ → H} {xStar : H} :
    ConvergesRLinearlyTo x xStar ↔
      ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, dist (x k) xStar ≤ C * μ ^ k :=
  Iff.rfl

/-- R-linear convergence is invariant under eventual equality of sequences. -/
theorem convergesRLinearlyTo_congr {x y : ℕ → H} {xStar : H} (hxy : x =ᶠ[atTop] y) :
    ConvergesRLinearlyTo x xStar ↔ ConvergesRLinearlyTo y xStar := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxy
  constructor <;> rintro ⟨μ, hμ, C, hC, k₀, hk₀⟩ <;>
    refine ⟨μ, hμ, C, hC, max k₀ N, fun k hk ↦ ?_⟩
  · rw [← hN k ((le_max_right k₀ N).trans hk)]
    exact hk₀ k ((le_max_left k₀ N).trans hk)
  · rw [hN k ((le_max_right k₀ N).trans hk)]
    exact hk₀ k ((le_max_left k₀ N).trans hk)

/-- Sufficient criterion for R-linear convergence from an eventual geometric upper bound with
nonnegative prefactor `C ≥ 0`. -/
theorem convergesRLinearlyTo_of_eventually_le {x : ℕ → H} {xStar : H} {μ C : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hle : ∀ᶠ k in atTop, dist (x k) xStar ≤ C * μ ^ k) :
    ConvergesRLinearlyTo x xStar := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hle
  refine ⟨μ, ⟨hμ0, hμ1⟩, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), k₀,
    fun k hk ↦ (hk₀ k hk).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hμ0.le k)

/-- Any R-linearly convergent sequence has distances to `xStar` tending to `0`. -/
theorem ConvergesRLinearlyTo.tendsto_dist_zero {x : ℕ → H} {xStar : H}
    (hx : ConvergesRLinearlyTo x xStar) :
    Tendsto (fun k ↦ dist (x k) xStar) atTop (𝓝 0) := by
  rcases hx with ⟨μ, hμ, C, _, k₀, hk₀⟩
  have hpow : Tendsto (fun k : ℕ ↦ C * μ ^ (k + k₀)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).comp
      (tendsto_add_atTop_nat k₀)
    simpa using h1.const_mul C
  have hshift : Tendsto (fun k : ℕ ↦ dist (x (k + k₀)) xStar) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)) hpow
  exact (tendsto_add_atTop_iff_nat k₀).1 hshift

/-- Any R-linearly convergent sequence converges to `xStar`. -/
theorem ConvergesRLinearlyTo.tendsto {x : ℕ → H} {xStar : H}
    (hx : ConvergesRLinearlyTo x xStar) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_iff_dist_tendsto_zero.2 hx.tendsto_dist_zero

/-- The errors `dist (x k) xStar` of an R-linearly convergent sequence are summable. -/
theorem ConvergesRLinearlyTo.summable_dist {x : ℕ → H} {xStar : H}
    (hx : ConvergesRLinearlyTo x xStar) : Summable (fun k ↦ dist (x k) xStar) := by
  rcases hx with ⟨μ, hμ, C, _, k₀, hk₀⟩
  have hgeom : Summable (fun k : ℕ ↦ (C * μ ^ k₀) * μ ^ k) :=
    (summable_geometric_of_lt_one hμ.1.le hμ.2).mul_left (C * μ ^ k₀)
  have htail : Summable (fun k : ℕ ↦ dist (x (k + k₀)) xStar) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun k ↦ (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).trans_eq (by rw [pow_add]; ring))
      hgeom
  exact (summable_nat_add_iff k₀).1 htail

/-- Every Q-linearly convergent sequence is R-linearly convergent. -/
theorem ConvergesQLinearlyTo.convergesRLinearlyTo {x : ℕ → H} {xStar : H} {r : ℝ}
    (hx : ConvergesQLinearlyTo x xStar r) : ConvergesRLinearlyTo x xStar := by
  obtain ⟨N, hN⟩ := hx.exists_geometric_tail_bound
  refine ⟨r, ⟨hx.1, hx.2.1⟩, (dist (x N) xStar + 1) / r ^ N,
    div_pos (by linarith [dist_nonneg (x := x N) (y := xStar)]) (pow_pos hx.1 N), N,
    fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : r ^ (N + m) = r ^ m * r ^ N := by rw [add_comm, pow_add]
  have hrN : 0 < r ^ N := pow_pos hx.1 N
  calc dist (x (N + m)) xStar
      ≤ r ^ m * dist (x N) xStar := hN m
    _ ≤ r ^ m * (dist (x N) xStar + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx.1.le m)
    _ = ((dist (x N) xStar + 1) / r ^ N) * r ^ (N + m) := by
        rw [hpow]
        field_simp [hrN.ne']

end RLinear

section RLinearMetric

/-- Uniqueness of R-linear limits in a metric space. -/
theorem ConvergesRLinearlyTo.unique_limit {H : Type*} [MetricSpace H]
    {x : ℕ → H} {x₁ x₂ : H} (h₁ : ConvergesRLinearlyTo x x₁)
    (h₂ : ConvergesRLinearlyTo x x₂) : x₁ = x₂ :=
  tendsto_nhds_unique h₁.tendsto h₂.tendsto

/-- Norm characterization of R-linear convergence in a normed additive group. -/
theorem convergesRLinearlyTo_iff_exists_norm_le {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xStar : H} :
    ConvergesRLinearlyTo x xStar ↔
      ∃ μ ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖x k - xStar‖ ≤ C * μ ^ k := by
  simp only [convergesRLinearlyTo_iff, dist_eq_norm]

end RLinearMetric

/-! ### Three-sequence Q/R-linear decay lemma -/

section ThreeSequence

/-- **Three-sequence Q/R-linear decay lemma**: if nonnegative sequences `α, β, γ : ℕ → ℝ`
eventually satisfy `c₁ * β k ^ 2 ≤ α k - α (k + 1)`, `c₂ * γ k ≤ β k`, and `α k ≤ c₃ * γ k ^ 2`
with `c₁, c₂, c₃ > 0`, then `α` converges Q-linearly to `0` (for an explicit factor `μ ∈ (0, 1)`),
and both `β` and `γ` converge R-linearly to `0`. -/
theorem exists_convergesQLinearlyTo_and_convergesRLinearlyTo_of_three_seq
    {α β γ : ℕ → ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : ∀ᶠ k in atTop, 0 ≤ α k)
    (hβ : ∀ᶠ k in atTop, 0 ≤ β k)
    (hγ : ∀ᶠ k in atTop, 0 ≤ γ k)
    (h1 : ∀ᶠ k in atTop, c₁ * β k ^ 2 ≤ α k - α (k + 1))
    (h2 : ∀ᶠ k in atTop, c₂ * γ k ≤ β k)
    (h3 : ∀ᶠ k in atTop, α k ≤ c₃ * γ k ^ 2) :
    (∃ μ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ k in atTop, α (k + 1) ≤ μ * α k) ∧ ConvergesQLinearlyTo α 0 μ) ∧
      ConvergesRLinearlyTo β 0 ∧ ConvergesRLinearlyTo γ 0 := by
  let δ : ℝ := min (c₁ * c₂ ^ 2 / c₃) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_ratio : δ ≤ c₁ * c₂ ^ 2 / c₃ := min_le_left _ _
  let μ : ℝ := 1 - δ
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_lt : μ < 1 := by dsimp [μ]; linarith
  have hα_succ : ∀ᶠ k in atTop, 0 ≤ α (k + 1) :=
    (tendsto_add_atTop_nat 1).eventually hα
  have hstep : ∀ᶠ k in atTop, α (k + 1) ≤ μ * α k := by
    filter_upwards [hα, hγ, h1, h2, h3] with k hkα hkγ hk1 hk2 hk3
    have hγ_sq : (c₂ * γ k) ^ 2 ≤ β k ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc₂.le hkγ) hk2 2
    have hdiff : c₁ * c₂ ^ 2 / c₃ * α k ≤ α k - α (k + 1) := by
      calc c₁ * c₂ ^ 2 / c₃ * α k
          ≤ c₁ * c₂ ^ 2 / c₃ * (c₃ * γ k ^ 2) :=
            mul_le_mul_of_nonneg_left hk3 (by positivity)
        _ = c₁ * (c₂ * γ k) ^ 2 := by field_simp [hc₃.ne']
        _ ≤ c₁ * β k ^ 2 := mul_le_mul_of_nonneg_left hγ_sq hc₁.le
        _ ≤ α k - α (k + 1) := hk1
    have hδ_mul : δ * α k ≤ α k - α (k + 1) :=
      (mul_le_mul_of_nonneg_right hδ_le_ratio hkα).trans hdiff
    dsimp [μ]
    linarith
  have hq : ConvergesQLinearlyTo α 0 μ := by
    refine ⟨hμ_pos, hμ_lt, ?_⟩
    filter_upwards [hα, hα_succ, hstep] with k hkα hkα1 hkstep
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hkα1, Real.dist_eq, sub_zero, abs_of_nonneg hkα]
    exact hkstep
  obtain ⟨μ', hμ', C₀, hC₀, k₀, hk₀⟩ := hq.convergesRLinearlyTo
  have hα_geom : ∀ᶠ k in atTop, α k ≤ C₀ * μ' ^ k := by
    filter_upwards [hα, eventually_ge_atTop k₀] with k hkα hk
    have hle := hk₀ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hkα] at hle
  let q : ℝ := Real.sqrt μ'
  have hq_pos : 0 < q := Real.sqrt_pos.2 hμ'.1
  have hq_lt : q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hμ'.1.le hμ'.2
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt (μ' ^ k) = q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hμ'.1.le k), ih]
  have hβ_r : ConvergesRLinearlyTo β 0 := by
    refine convergesRLinearlyTo_of_eventually_le hq_pos hq_lt (C := Real.sqrt (C₀ / c₁)) ?_
    filter_upwards [hβ, hα_succ, h1, hα_geom] with k hkβ hkα1 hk1 hkα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hkβ]
    have hsq : β k ^ 2 ≤ (C₀ / c₁) * μ' ^ k := by
      have hdiff : c₁ * β k ^ 2 ≤ C₀ * μ' ^ k := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
      exact hdiff
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hkβ, Real.sqrt_mul (div_pos hC₀ hc₁).le, hsqrt_pow k] at hsqrt
    exact hsqrt
  have hγ_r : ConvergesRLinearlyTo γ 0 := by
    refine convergesRLinearlyTo_of_eventually_le hq_pos hq_lt (C := Real.sqrt (C₀ / c₁) / c₂) ?_
    filter_upwards [hγ, hβ, hα_succ, h1, h2, hα_geom] with k hkγ hkβ hkα1 hk1 hk2 hkα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hkγ]
    have hsq : β k ^ 2 ≤ (C₀ / c₁) * μ' ^ k := by
      have hdiff : c₁ * β k ^ 2 ≤ C₀ * μ' ^ k := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
      exact hdiff
    have hβ_le : β k ≤ Real.sqrt (C₀ / c₁) * q ^ k := by
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hkβ, Real.sqrt_mul (div_pos hC₀ hc₁).le, hsqrt_pow k] at hsqrt
      exact hsqrt
    have hγ_le : γ k ≤ β k / c₂ := (le_div_iff₀ hc₂).2 (by linarith)
    exact hγ_le.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hβ_le hc₂.le)
  exact ⟨⟨μ, ⟨hμ_pos, hμ_lt⟩, hstep, hq⟩, hβ_r, hγ_r⟩

end ThreeSequence

/-! ### Discrete power-telescoping tail lemmas -/

section DiscretePowerTelescoping

private lemma antitone_of_succ_le_ge {f : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ k ≥ N, f (k + 1) ≤ f k) {j k : ℕ} (hj : N ≤ j) (hjk : j ≤ k) :
    f k ≤ f j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction m with
  | zero => simp
  | succ m ih =>
    calc f (j + (m + 1)) = f (j + m + 1) := by rw [Nat.add_assoc]
      _ ≤ f (j + m) := hstep (j + m) (Nat.le_trans hj (Nat.le_add_right j m))
      _ ≤ f j := ih

private lemma sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) : ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]
    abel

/-- **Finite-termination lemma (`θ = 0` regime)**: if `E, Δ : ℕ → ℝ` are nonnegative from `N`,
`E` is nonincreasing from `N`, and every index `k ≥ N` with `0 < E k` satisfies
`c ≤ Δ k - Δ (k + 1)` for a fixed `c > 0`, then `E k = 0` for all sufficiently large `k`. -/
theorem exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
    {E Δ : ℕ → ℝ} {c : ℝ} {N : ℕ} (hc : 0 < c)
    (hE_nn : ∀ k ≥ N, 0 ≤ E k) (hE_anti : ∀ k ≥ N, E (k + 1) ≤ E k)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k)
    (hstep : ∀ k ≥ N, 0 < E k → c ≤ Δ k - Δ (k + 1)) :
    ∃ k₀ ≥ N, ∀ k ≥ k₀, E k = 0 := by
  have hex : ∃ k₀ ≥ N, E k₀ = 0 := by
    by_contra hpos
    push Not at hpos
    have hE_pos : ∀ k ≥ N, 0 < E k := fun k hk ↦
      lt_of_le_of_ne (hE_nn k hk) (Ne.symm (hpos k hk))
    have htele : ∀ m : ℕ, (m : ℝ) * c ≤ Δ N - Δ (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstepm := hstep (N + m) (Nat.le_add_right N m)
          (hE_pos (N + m) (Nat.le_add_right N m))
        have hcast : ((m + 1 : ℕ) : ℝ) * c = (m : ℝ) * c + c := by push_cast; ring
        rw [hcast, ← Nat.add_assoc]
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (Δ N / c)
    have hmc : Δ N < (m : ℝ) * c := (div_lt_iff₀ hc).1 hm
    have hle := htele m
    have hΔNm := hΔ_nn (N + m) (Nat.le_add_right N m)
    linarith
  obtain ⟨k₀, hk₀N, hk₀⟩ := hex
  refine ⟨k₀, hk₀N, fun k hk ↦ ?_⟩
  exact le_antisymm (hk₀ ▸ antitone_of_succ_le_ge hE_anti hk₀N hk) (hE_nn k (hk₀N.trans hk))

/-- **Discrete power-telescoping geometric tail lemma (`α ∈ (0, 1]`)**: if `Δ : ℕ → ℝ` is
nonnegative and nonincreasing from `N`, converges to `0`, and satisfies
`Δ k ^ α ≤ C * (Δ k - Δ (k + 1))` whenever `0 < Δ k` and `k ≥ N` (for `α ∈ (0, 1]` and `C > 0`),
then `Δ` converges R-linearly to `0`. -/
theorem convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc
    {Δ : ℕ → ℝ} {α C : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioc 0 1) (hC : 0 < C)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hΔ_lim : Tendsto Δ atTop (𝓝 0))
    (hstep : ∀ k ≥ N, 0 < Δ k → Δ k ^ α ≤ C * (Δ k - Δ (k + 1))) :
    ConvergesRLinearlyTo Δ 0 := by
  let δ : ℝ := min (1 / C) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (one_div_pos.2 hC) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_C : δ ≤ 1 / C := min_le_left _ _
  let μ : ℝ := 1 - δ
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_lt : μ < 1 := by dsimp [μ]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hΔ_lim (Iic_mem_nhds zero_lt_one))
  let M₀ : ℕ := max N N₁
  have hrec : ∀ k ≥ M₀, dist (Δ (k + 1)) 0 ≤ μ * dist (Δ k) 0 := by
    intro k hk
    have hkN : N ≤ k := (le_max_left N N₁).trans hk
    have hkN₁ : N₁ ≤ k := (le_max_right N N₁).trans hk
    have hk1N : N ≤ k + 1 := hkN.trans (Nat.le_succ k)
    have hnn : 0 ≤ Δ k := hΔ_nn k hkN
    have hnn1 : 0 ≤ Δ (k + 1) := hΔ_nn (k + 1) hk1N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · have h0' : Δ (k + 1) = 0 := le_antisymm (by linarith [hΔ_anti k hkN]) hnn1
      rw [← h0, h0', mul_zero]
    · have hle1 : Δ k ≤ 1 := hN₁ k hkN₁
      have hrpow_ge : Δ k ≤ Δ k ^ α := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα.2
      have hdiff : (1 / C) * Δ k ≤ Δ k - Δ (k + 1) := by
        rw [one_div_mul_eq_div, div_le_iff₀ hC, mul_comm]
        exact hrpow_ge.trans (hstep k hkN hpos)
      have hδ_mul : δ * Δ k ≤ Δ k - Δ (k + 1) :=
        (mul_le_mul_of_nonneg_right hδ_C hnn).trans hdiff
      dsimp [μ]
      linarith
  have hq : ConvergesQLinearlyTo Δ 0 μ := ⟨hμ_pos, hμ_lt, eventually_atTop.2 ⟨M₀, hrec⟩⟩
  exact hq.convergesRLinearlyTo

/-- **Discrete power-telescoping polynomial tail lemma (`α > 1`)**: if `Δ : ℕ → ℝ` is
nonnegative and nonincreasing from `N` and satisfies `Δ k ^ α ≤ C * (Δ k - Δ (k + 1))` whenever
`0 < Δ k` and `k ≥ N` (for `α > 1` and `C > 0`), then for all `k ≥ max (2 * N) 1`,
`Δ k ≤ ((α - 1) / (2 * C)) ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1)))`. -/
theorem rpow_tail_le_of_rpow_le_sub_succ_gt_one
    {Δ : ℕ → ℝ} {α C : ℝ} {N : ℕ}
    (hα : 1 < α) (hC : 0 < C)
    (hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k) (hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k)
    (hstep : ∀ k ≥ N, 0 < Δ k → Δ k ^ α ≤ C * (Δ k - Δ (k + 1))) :
    ∀ k ≥ max (2 * N) 1,
      Δ k ≤ ((α - 1) / (2 * C)) ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1))) := by
  have hα1_pos : 0 < α - 1 := sub_pos.2 hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let c₀ : ℝ := (α - 1) / (2 * C)
  have hc₀_pos : 0 < c₀ := div_pos hα1_pos (mul_pos two_pos hC)
  intro k hk
  have hkN : N ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le (hΔ_nn k hkN) with hΔk0 | hΔk_pos
  · rw [← hΔk0]
    exact mul_nonneg (Real.rpow_nonneg hc₀_pos.le _) (Real.rpow_nonneg hk_pos.le _)
  · have hpos_range : ∀ j, N ≤ j → j ≤ k → 0 < Δ j := fun j hjN hjk ↦
      hΔk_pos.trans_le (antitone_of_succ_le_ge hΔ_anti hjN hjk)
    have hstep_gap : ∀ j ∈ Finset.Ico N k,
        (α - 1) / C ≤ Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_pos : 0 < Δ j := hpos_range j hj.1 hj.2.le
      have hj1_pos : 0 < Δ (j + 1) := hpos_range (j + 1) (hj.1.trans (Nat.le_succ j)) hj.2
      have hj_step := hstep j hj.1 hj_pos
      have hj_lt : Δ (j + 1) < Δ j := by
        rcases eq_or_lt_of_le (hΔ_anti j hj.1) with heq | hlt
        · exfalso
          have hpow_pos : 0 < Δ j ^ α := Real.rpow_pos_of_pos hj_pos α
          rw [heq, sub_self, mul_zero] at hj_step
          linarith
        · exact hlt
      have hdiff_cont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - α)) (Set.Icc (Δ (j + 1)) (Δ j)) :=
        fun t ht ↦ (Real.continuousAt_rpow_const t (1 - α)
          (Or.inl (hj1_pos.trans_le ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (Δ (j + 1)) (Δ j),
          HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * t ^ (-α)) t := by
        intro t ht
        have ht_pos : 0 < t := hj1_pos.trans ht.1
        have hd := Real.hasDerivAt_rpow_const (x := t) (p := 1 - α) (Or.inl ht_pos.ne')
        simpa [show (1 - α) - 1 = -α by ring] using hd
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (1 - α))
        (fun t ↦ (1 - α) * t ^ (-α)) hj_lt hdiff_cont hderiv
      have hc_pos : 0 < c := hj1_pos.trans hc_mem.1
      have hdiff_pos : 0 < Δ j - Δ (j + 1) := sub_pos.2 hj_lt
      have hmvt : Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α) =
          (α - 1) * c ^ (-α) * (Δ j - Δ (j + 1)) := by
        rw [eq_div_iff hdiff_pos.ne'] at hc_eq
        linarith
      have hc_pow : Δ j ^ (-α) ≤ c ^ (-α) := by
        rw [Real.rpow_neg hj_pos.le, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α)
          (Real.rpow_le_rpow hc_pos.le hc_mem.2.le hα_pos.le)
      have hj_div : 1 / C ≤ Δ j ^ (-α) * (Δ j - Δ (j + 1)) := by
        rw [Real.rpow_neg hj_pos.le, inv_mul_eq_div,
          div_le_div_iff₀ hC (Real.rpow_pos_of_pos hj_pos α), one_mul]
        simpa [mul_comm] using hj_step
      rw [hmvt]
      calc (α - 1) / C = (α - 1) * (1 / C) := by ring
        _ ≤ (α - 1) * (Δ j ^ (-α) * (Δ j - Δ (j + 1))) :=
            mul_le_mul_of_nonneg_left hj_div hα1_pos.le
        _ ≤ (α - 1) * (c ^ (-α) * (Δ j - Δ (j + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hα1_pos.le
            exact mul_le_mul_of_nonneg_right hc_pow hdiff_pos.le
        _ = (α - 1) * c ^ (-α) * (Δ j - Δ (j + 1)) := by ring
    have hsum : ((k - N : ℕ) : ℝ) * ((α - 1) / C) ≤ Δ k ^ (1 - α) - Δ N ^ (1 - α) := by
      have h1 : ∑ _j ∈ Finset.Ico N k, ((α - 1) / C) ≤
          ∑ j ∈ Finset.Ico N k, (Δ (j + 1) ^ (1 - α) - Δ j ^ (1 - α)) :=
        Finset.sum_le_sum hstep_gap
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        sum_Ico_sub_succ (fun j ↦ Δ j ^ (1 - α)) hkN] at h1
      exact h1
    have hΔN_pos : 0 < Δ N ^ (1 - α) :=
      Real.rpow_pos_of_pos (hpos_range N le_rfl hkN) (1 - α)
    have hkN_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkN]
      have h2N : 2 * (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_left (2 * N) 1).trans hk
      linarith
    have hlower : c₀ * (k : ℝ) ≤ Δ k ^ (1 - α) := by
      calc c₀ * (k : ℝ) = ((k : ℝ) / 2) * ((α - 1) / C) := by dsimp [c₀]; ring
        _ ≤ ((k - N : ℕ) : ℝ) * ((α - 1) / C) :=
            mul_le_mul_of_nonneg_right hkN_half (div_pos hα1_pos hC).le
        _ ≤ Δ k ^ (1 - α) - Δ N ^ (1 - α) := hsum
        _ ≤ Δ k ^ (1 - α) := by linarith
    have hinv_le : Δ k ^ (α - 1) ≤ (c₀ * (k : ℝ))⁻¹ := by
      have hck_pos : 0 < c₀ * (k : ℝ) := mul_pos hc₀_pos hk_pos
      have hneg_eq : 1 - α = -(α - 1) := by ring
      rw [hneg_eq, Real.rpow_neg hΔk_pos.le] at hlower
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hΔk_pos (α - 1)) hck_pos).2 hlower
    have hrpow_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hΔk_pos (α - 1)).le hinv_le
      (one_div_pos.2 hα1_pos).le
    have hlhs : (Δ k ^ (α - 1)) ^ (1 / (α - 1)) = Δ k := by
      rw [← Real.rpow_mul hΔk_pos.le, mul_one_div_cancel hα1_pos.ne', Real.rpow_one]
    have hrhs : ((c₀ * (k : ℝ))⁻¹) ^ (1 / (α - 1)) =
        c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (mul_pos hc₀_pos hk_pos).le, neg_one_mul,
        Real.mul_rpow hc₀_pos.le hk_pos.le]
    rwa [hlhs, hrhs] at hrpow_le

end DiscretePowerTelescoping

/-! ### Discrete KL convergence rate trichotomy and subdifferential bridges -/

section DiscreteKLRate

/-- **Telescoping tail bound for discrete KL descent**: under
`‖x (k + 1) - x k‖ ≤ C₁ * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ))` with `E k ≥ 0` and
`x k → xBar`, every `k ≥ N` satisfies `‖x k - xBar‖ ≤ C₁ * (M * E k ^ (1 - θ))`. -/
theorem norm_sub_le_mul_rpow_of_kl_descent
    {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xBar : H} {E : ℕ → ℝ} {M θ C₁ : ℝ} {N : ℕ}
    (hM : 0 < M) (hC₁ : 0 < C₁)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hE_nn : ∀ k ≥ N, 0 ≤ E k)
    (hstep : ∀ k ≥ N, ‖x (k + 1) - x k‖ ≤ C₁ * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)))
    {k : ℕ} (hk : N ≤ k) :
    ‖x k - xBar‖ ≤ C₁ * (M * E k ^ (1 - θ)) := by
  let Δ : ℕ → ℝ := fun j ↦ M * E j ^ (1 - θ)
  have hΔ_nn : ∀ j ≥ N, 0 ≤ Δ j := fun j hj ↦
    mul_nonneg hM.le (Real.rpow_nonneg (hE_nn j hj) (1 - θ))
  have hpartial : ∀ m : ℕ, k ≤ m → ‖x m - x k‖ ≤ C₁ * Δ k := by
    intro m hkm
    have htri : ‖x m - x k‖ ≤ ∑ j ∈ Finset.Ico k m, ‖x (j + 1) - x j‖ := by
      have htele : x m - x k = ∑ j ∈ Finset.Ico k m, (x (j + 1) - x j) :=
        (sum_Ico_sub_succ x hkm).symm
      rw [htele]
      exact norm_sum_le _ _
    have hsum_step : ∑ j ∈ Finset.Ico k m, ‖x (j + 1) - x j‖ ≤
        ∑ j ∈ Finset.Ico k m, C₁ * (Δ j - Δ (j + 1)) :=
      Finset.sum_le_sum fun j hj ↦ hstep j (hk.trans (Finset.mem_Ico.1 hj).1)
    have hsum_eq : ∑ j ∈ Finset.Ico k m, C₁ * (Δ j - Δ (j + 1)) = C₁ * (Δ k - Δ m) := by
      rw [← Finset.mul_sum]
      congr 1
      have hsub := sum_Ico_sub_succ (fun j ↦ -Δ j) hkm
      simpa [sub_eq_add_neg, add_comm] using hsub
    have hΔm := hΔ_nn m (hk.trans hkm)
    calc ‖x m - x k‖ ≤ ∑ j ∈ Finset.Ico k m, ‖x (j + 1) - x j‖ := htri
      _ ≤ C₁ * (Δ k - Δ m) := hsum_step.trans_eq hsum_eq
      _ ≤ C₁ * Δ k := mul_le_mul_of_nonneg_left (by linarith) hC₁.le
  have hlim : Tendsto (fun m : ℕ ↦ ‖x m - x k‖) atTop (𝓝 ‖x k - xBar‖) := by
    rw [norm_sub_rev]
    exact (hx.sub_const (x k)).norm
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨k, hpartial⟩)

/-- **Discrete Łojasiewicz sequence rate trichotomy**:
for any sequence `x : ℕ → H` converging to `xBar` and tail-nonincreasing nonnegative error `E → 0`
satisfying the discrete Łojasiewicz descent and subgradient conditions from `N` with exponent
`θ ∈ [0, 1)` and constants `M, C₁, C₂ > 0`:
- (i) if `θ = 0`, then `x` terminates at `xBar` in finitely many steps;
- (ii) if `θ ∈ Set.Ioc 0 (1 / 2)`, then `x` converges R-linearly to `xBar`;
- (iii) if `θ ∈ Set.Ioo (1 / 2) 1`, then `‖x k - xBar‖ ≤ μ * k ^ (-((1 - θ) / (2 * θ - 1)))`
  eventually for some `μ > 0`. -/
theorem discrete_lojasiewicz_rate_trichotomy
    {H : Type*} [NormedAddCommGroup H]
    {x : ℕ → H} {xBar : H} {E : ℕ → ℝ} {M θ C₁ C₂ : ℝ} {N : ℕ}
    (hM : 0 < M) (hθ : θ ∈ Set.Ico 0 1) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hE_nn : ∀ k ≥ N, 0 ≤ E k) (hE_anti : ∀ k ≥ N, E (k + 1) ≤ E k)
    (hE_lim : Tendsto E atTop (𝓝 0))
    (hzero : ∀ k ≥ N, E k = 0 → x (k + 1) = x k)
    (hdesc : ∀ k ≥ N, ‖x (k + 1) - x k‖ ≤ C₁ * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)))
    (hkl : ∀ k ≥ N, 0 < E k → 1 ≤ M * (1 - θ) * E k ^ (-θ) * (C₂ * ‖x (k + 1) - x k‖)) :
    (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  let Δ : ℕ → ℝ := fun k ↦ M * E k ^ (1 - θ)
  have hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k := fun k hk ↦
    mul_nonneg hM.le (Real.rpow_nonneg (hE_nn k hk) (1 - θ))
  have hΔ_anti : ∀ k ≥ N, Δ (k + 1) ≤ Δ k := fun k hk ↦ by
    dsimp [Δ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hE_nn (k + 1) (hk.trans (Nat.le_succ k))) (hE_anti k hk) h1θ.le)
      hM.le
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ E k ^ (1 - θ)) atTop (𝓝 ((0 : ℝ) ^ (1 - θ))) :=
      (Real.continuous_rpow_const h1θ.le).continuousAt.tendsto.comp hE_lim
    rw [Real.zero_rpow h1θ.ne'] at hpow
    simpa [Δ] using hpow.const_mul M
  have htail : ∀ k ≥ N, ‖x k - xBar‖ ≤ C₁ * Δ k := fun k hk ↦
    norm_sub_le_mul_rpow_of_kl_descent hM hC₁ hx hE_nn hdesc hk
  let α : ℝ := θ / (1 - θ)
  let C : ℝ := M ^ (1 + α) * (1 - θ) * C₁ * C₂
  have hC_pos : 0 < C := by positivity
  have hpow_step : ∀ k ≥ N, 0 < Δ k → Δ k ^ α ≤ C * (Δ k - Δ (k + 1)) := by
    intro k hk hΔk_pos
    have hEk_pos : 0 < E k := by
      by_contra hle
      push Not at hle
      have h0 : E k = 0 := le_antisymm hle (hE_nn k hk)
      have hΔ0 : Δ k = 0 := by simp [Δ, h0, Real.zero_rpow h1θ.ne']
      linarith
    have hkl_k := hkl k hk hEk_pos
    have hdesc_k := hdesc k hk
    have hEkθ_pos : 0 < E k ^ θ := Real.rpow_pos_of_pos hEk_pos θ
    have hEkθ_le : E k ^ θ ≤ M * (1 - θ) * C₁ * C₂ * (Δ k - Δ (k + 1)) := by
      have h1 : E k ^ θ ≤ E k ^ θ * (M * (1 - θ) * E k ^ (-θ) * (C₂ * ‖x (k + 1) - x k‖)) :=
        le_mul_of_one_le_right hEkθ_pos.le hkl_k
      have hcancel : E k ^ θ * (M * (1 - θ) * E k ^ (-θ) * (C₂ * ‖x (k + 1) - x k‖)) =
          M * (1 - θ) * C₂ * ‖x (k + 1) - x k‖ := by
        calc E k ^ θ * (M * (1 - θ) * E k ^ (-θ) * (C₂ * ‖x (k + 1) - x k‖))
            = M * (1 - θ) * C₂ * ((E k ^ θ * E k ^ (-θ)) * ‖x (k + 1) - x k‖) := by ring
          _ = M * (1 - θ) * C₂ * (1 * ‖x (k + 1) - x k‖) := by
              rw [← Real.rpow_add hEk_pos, add_neg_cancel, Real.rpow_zero]
          _ = M * (1 - θ) * C₂ * ‖x (k + 1) - x k‖ := by rw [one_mul]
      rw [hcancel] at h1
      calc E k ^ θ ≤ M * (1 - θ) * C₂ * ‖x (k + 1) - x k‖ := h1
        _ ≤ M * (1 - θ) * C₂ * (C₁ * (Δ k - Δ (k + 1))) :=
            mul_le_mul_of_nonneg_left hdesc_k (by positivity)
        _ = M * (1 - θ) * C₁ * C₂ * (Δ k - Δ (k + 1)) := by ring
    have hΔα : Δ k ^ α = M ^ α * E k ^ θ := by
      dsimp [Δ]
      rw [Real.mul_rpow hM.le (Real.rpow_nonneg hEk_pos.le (1 - θ)), ← Real.rpow_mul hEk_pos.le]
      congr 2
      dsimp [α]
      field_simp [h1θ.ne']
    rw [hΔα]
    calc M ^ α * E k ^ θ ≤ M ^ α * (M * (1 - θ) * C₁ * C₂ * (Δ k - Δ (k + 1))) :=
          mul_le_mul_of_nonneg_left hEkθ_le (Real.rpow_nonneg hM.le α)
      _ = (M ^ α * M) * (1 - θ) * C₁ * C₂ * (Δ k - Δ (k + 1)) := by ring
      _ = C * (Δ k - Δ (k + 1)) := by
          congr 4
          nth_rw 2 [← Real.rpow_one M]
          rw [← Real.rpow_add hM, add_comm α 1]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hconst : ∀ k ≥ N, 0 < E k → (M * C₁ * C₂)⁻¹ ≤ Δ k - Δ (k + 1) := by
      intro k hk hEk_pos
      have hkl_k := hkl k hk hEk_pos
      rw [neg_zero, Real.rpow_zero, mul_one, sub_zero, mul_one] at hkl_k
      have h1 : 1 ≤ M * C₂ * (C₁ * (Δ k - Δ (k + 1))) := by
        calc (1 : ℝ) ≤ M * (C₂ * ‖x (k + 1) - x k‖) := hkl_k
          _ = M * C₂ * ‖x (k + 1) - x k‖ := by ring
          _ ≤ M * C₂ * (C₁ * (Δ k - Δ (k + 1))) :=
              mul_le_mul_of_nonneg_left (hdesc k hk) (mul_pos hM hC₂).le
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    obtain ⟨k₀, hk₀N, hk₀⟩ := exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
      (inv_pos.2 (by positivity : 0 < M * C₁ * C₂)) hE_nn hE_anti hΔ_nn hconst
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have hconst_x : ∀ m ≥ k₀, x m = x k₀ := by
      intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih, ← Nat.add_assoc]
        exact hzero (k₀ + j) (hk₀N.trans (Nat.le_add_right k₀ j))
          (hk₀ (k₀ + j) (Nat.le_add_right k₀ j))
    have hlim_x : Tendsto (fun _ : ℕ ↦ x k₀) atTop (𝓝 xBar) :=
      hx.congr' ((eventually_ge_atTop k₀).mono hconst_x)
    rw [hconst_x k hk]
    exact tendsto_nhds_unique tendsto_const_nhds hlim_x
  · intro hθ_ioc
    have hα_pos : 0 < α := div_pos hθ_ioc.1 h1θ
    have hα_le1 : α ≤ 1 := by
      dsimp [α]
      rw [div_le_one h1θ]
      linarith [hθ_ioc.2]
    have hΔ_r : ConvergesRLinearlyTo Δ 0 :=
      convergesRLinearlyTo_of_rpow_le_sub_succ_Ioc ⟨hα_pos, hα_le1⟩ hC_pos
        hΔ_nn hΔ_anti hΔ_lim hpow_step
    rcases hΔ_r with ⟨μ, hμ, C₀, hC₀, k₀, hk₀⟩
    refine convergesRLinearlyTo_iff_exists_norm_le.2
      ⟨μ, hμ, C₁ * C₀, mul_pos hC₁ hC₀, max N k₀, fun k hk ↦ ?_⟩
    have hΔ_le := hk₀ k ((le_max_right N k₀).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ_nn k ((le_max_left N k₀).trans hk))] at hΔ_le
    calc ‖x k - xBar‖ ≤ C₁ * Δ k := htail k ((le_max_left N k₀).trans hk)
      _ ≤ C₁ * (C₀ * μ ^ k) := mul_le_mul_of_nonneg_left hΔ_le hC₁.le
      _ = (C₁ * C₀) * μ ^ k := by ring
  · intro hθ_ioo
    have h2θ : 0 < 2 * θ - 1 := by linarith [hθ_ioo.1]
    have hα_gt1 : 1 < α := by
      dsimp [α]
      rw [one_lt_div h1θ]
      linarith [hθ_ioo.1]
    have hΔ_poly := rpow_tail_le_of_rpow_le_sub_succ_gt_one hα_gt1 hC_pos
      hΔ_nn hΔ_anti hpow_step
    have hexp_eq : -(1 / (α - 1)) = -((1 - θ) / (2 * θ - 1)) := by
      dsimp [α]
      have hne1 : 1 - θ ≠ 0 := h1θ.ne'
      have hne2 : 2 * θ - 1 ≠ 0 := h2θ.ne'
      field_simp [hne1, hne2]
      ring
    let c₀ : ℝ := (α - 1) / (2 * C)
    have hc₀_pos : 0 < c₀ := div_pos (sub_pos.2 hα_gt1) (mul_pos two_pos hC_pos)
    refine ⟨C₁ * c₀ ^ (-(1 / (α - 1))), mul_pos hC₁ (Real.rpow_pos_of_pos hc₀_pos _),
      max (2 * N) 1, fun k hk ↦ ?_⟩
    have hkN : N ≤ k := by omega
    calc ‖x k - xBar‖ ≤ C₁ * Δ k := htail k hkN
      _ ≤ C₁ * (c₀ ^ (-(1 / (α - 1))) * (k : ℝ) ^ (-(1 / (α - 1)))) :=
          mul_le_mul_of_nonneg_left (hΔ_poly k hk) hC₁.le
      _ = (C₁ * c₀ ^ (-(1 / (α - 1)))) * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1))) := by
          rw [hexp_eq]; ring

private lemma discrete_kl_rate_of_satisfiesSubdiffKLOn_eq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → EReal} {U : Set H} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ} {xBar : H}
    {c_star η M θ a b : ℝ} {ψ : ℝ → ℝ} {N : ℕ}
    (hM : 0 < M) (hθ : θ ∈ Set.Ico 0 1) (ha : 0 < a) (hb : 0 < b)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ)
    (hψ_eq : ∀ t ∈ Set.Ico 0 η, ψ t = M * t ^ (1 - θ))
    (hx : Tendsto x atTop (𝓝 xBar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c_star))
    (hxU : ∀ k ≥ N, x k ∈ U)
    (hbot : ∀ k ≥ N, φ (x k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (x k) ≠ ⊤)
    (hge : ∀ k ≥ N, c_star ≤ (φ (x k)).toReal)
    (hdec : ∀ k ≥ N, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k ≥ N, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k ≥ N, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hφ_lim (Iio_mem_nhds (lt_add_of_pos_right c_star hkl.1.eta_pos)))
  let N₀ : ℕ := max N N₁
  let E : ℕ → ℝ := fun k ↦ (φ (x k)).toReal - c_star
  have hE_nn : ∀ k ≥ N₀, 0 ≤ E k := fun k hk ↦
    sub_nonneg.2 (hge k ((le_max_left N N₁).trans hk))
  have hE_lt : ∀ k ≥ N₀, E k < η := fun k hk ↦ by
    have hlt : (φ (x k)).toReal < c_star + η := hN₁ k ((le_max_right N N₁).trans hk)
    dsimp [E]
    linarith
  have hE_anti : ∀ k ≥ N₀, E (k + 1) ≤ E k := fun k hk ↦ by
    have hd := hdec k ((le_max_left N N₁).trans hk)
    have hsq : 0 ≤ a * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    dsimp [E]
    linarith
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using hφ_lim.sub_const c_star
  have hzero : ∀ k ≥ N₀, E k = 0 → x (k + 1) = x k := by
    intro k hk h0
    have hkN : N ≤ k := (le_max_left N N₁).trans hk
    have h1 : E (k + 1) = 0 :=
      le_antisymm (h0 ▸ hE_anti k hk) (hE_nn (k + 1) (hk.trans (Nat.le_succ k)))
    have hdec_k := hdec k hkN
    have hdiff0 : (φ (x k)).toReal - (φ (x (k + 1))).toReal = 0 := by
      dsimp [E] at h0 h1
      linarith
    have hnorm0 : ‖x (k + 1) - x k‖ = 0 := by
      have hsq0 : ‖x (k + 1) - x k‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x (k + 1) - x k‖]
      exact sq_eq_zero_iff.1 hsq0
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hderiv_eq : ∀ t ∈ Set.Ioo 0 η, deriv ψ t = M * (1 - θ) * t ^ (-θ) := by
    intro t ht
    have hcongr : ψ =ᶠ[𝓝 t] fun s ↦ M * s ^ (1 - θ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hψ_eq s ⟨hs.1.le, hs.2⟩
    have hd : HasDerivAt (fun s : ℝ ↦ M * s ^ (1 - θ)) (M * ((1 - θ) * t ^ (1 - θ - 1))) t :=
      (Real.hasDerivAt_rpow_const (x := t) (p := 1 - θ) (Or.inl ht.1.ne')).const_mul M
    have heq : M * ((1 - θ) * t ^ (1 - θ - 1)) = M * (1 - θ) * t ^ (-θ) := by
      rw [mul_assoc, show (1 - θ - 1 : ℝ) = -θ by ring]
    rw [heq] at hd
    exact (hd.congr_of_eventuallyEq hcongr).deriv
  have hkl_step : ∀ k ≥ N₀, 0 < E k →
      1 ≤ M * (1 - θ) * E k ^ (-θ) * (b * ‖x (k + 1) - x k‖) := by
    intro k hk hEk_pos
    have hkN : N ≤ k := (le_max_left N N₁).trans hk
    have hEk_mem : E k ∈ Set.Ioo 0 η := ⟨hEk_pos, hE_lt k hk⟩
    have hφ_mem : (φ (x k)).toReal ∈ Set.Ioo c_star (c_star + η) :=
      ⟨by dsimp [E] at hEk_pos; linarith, by dsimp [E] at hEk_mem; linarith [hEk_mem.2]⟩
    have hkl_k := hkl.2 (x k) (hxU k hkN) (hbot k hkN) (htop k hkN) hφ_mem (ξ k) (hξ k hkN)
    rw [show (φ (x k)).toReal - c_star = E k from rfl, hderiv_eq (E k) hEk_mem] at hkl_k
    have hcoeff_nn : 0 ≤ M * (1 - θ) * E k ^ (-θ) :=
      mul_nonneg (mul_nonneg hM.le h1θ.le) (Real.rpow_nonneg hEk_pos.le (-θ))
    exact hkl_k.trans (mul_le_mul_of_nonneg_left (hgrad k hkN) hcoeff_nn)
  have hdesc_step : ∀ k ≥ N₀,
      ‖x (k + 1) - x k‖ ≤ (b / a) * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)) := by
    intro k hk
    have hkN : N ≤ k := (le_max_left N N₁).trans hk
    have hEk_nn : 0 ≤ E k := hE_nn k hk
    have hEk1_nn : 0 ≤ E (k + 1) := hE_nn (k + 1) (hk.trans (Nat.le_succ k))
    rcases eq_or_lt_of_le (norm_nonneg (x (k + 1) - x k)) with hnorm0 | hnorm_pos
    · rw [← hnorm0]
      have hpow_le : E (k + 1) ^ (1 - θ) ≤ E k ^ (1 - θ) :=
        Real.rpow_le_rpow hEk1_nn (hE_anti k hk) h1θ.le
      exact mul_nonneg (div_pos hb ha).le (sub_nonneg.2 (mul_le_mul_of_nonneg_left hpow_le hM.le))
    · have hEk_pos : 0 < E k := by
        by_contra hle
        push Not at hle
        have h0 : E k = 0 := le_antisymm hle hEk_nn
        have hxeq := hzero k hk h0
        rw [hxeq, sub_self, norm_zero] at hnorm_pos
        exact lt_irrefl 0 hnorm_pos
      have hEk_mem : E k ∈ Set.Ioo 0 η := ⟨hEk_pos, hE_lt k hk⟩
      have hconc := hkl.1.mul_sub_le_sub hEk1_nn (hE_anti k hk) hEk_mem.2 hEk_pos
      rw [hψ_eq (E k) ⟨hEk_nn, hEk_mem.2⟩,
        hψ_eq (E (k + 1)) ⟨hEk1_nn, (hE_anti k hk).trans_lt hEk_mem.2⟩] at hconc
      have hkl_k := hkl.2 (x k) (hxU k hkN) (hbot k hkN) (htop k hkN)
        ⟨by dsimp [E] at hEk_pos; linarith, by dsimp [E] at hEk_mem; linarith [hEk_mem.2]⟩
        (ξ k) (hξ k hkN)
      rw [show (φ (x k)).toReal - c_star = E k from rfl] at hkl_k
      have hderiv_pos : 0 < deriv ψ (E k) := hkl.1.deriv_pos hEk_mem
      have h1 : 1 ≤ deriv ψ (E k) * (b * ‖x (k + 1) - x k‖) :=
        hkl_k.trans (mul_le_mul_of_nonneg_left (hgrad k hkN) hderiv_pos.le)
      have h2 : a * ‖x (k + 1) - x k‖ ^ 2 ≤
          deriv ψ (E k) * (b * ‖x (k + 1) - x k‖) * (E k - E (k + 1)) := by
        have hdec_k : a * ‖x (k + 1) - x k‖ ^ 2 ≤ E k - E (k + 1) := by
          have := hdec k hkN
          dsimp [E]
          linarith
        exact hdec_k.trans (le_mul_of_one_le_left (sub_nonneg.2 (hE_anti k hk)) h1)
      have h3 : a * ‖x (k + 1) - x k‖ ^ 2 ≤
          b * ‖x (k + 1) - x k‖ * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)) := by
        calc a * ‖x (k + 1) - x k‖ ^ 2
            ≤ b * ‖x (k + 1) - x k‖ * (deriv ψ (E k) * (E k - E (k + 1))) := by
              linarith
          _ ≤ b * ‖x (k + 1) - x k‖ * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)) :=
              mul_le_mul_of_nonneg_left hconc (mul_nonneg hb.le hnorm_pos.le)
      have h4 : a * ‖x (k + 1) - x k‖ ≤ b * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ)) := by
        have hmul : ‖x (k + 1) - x k‖ * (a * ‖x (k + 1) - x k‖) ≤
            ‖x (k + 1) - x k‖ * (b * (M * E k ^ (1 - θ) - M * E (k + 1) ^ (1 - θ))) := by
          linarith
        exact le_of_mul_le_mul_left hmul hnorm_pos
      rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  exact discrete_lojasiewicz_rate_trichotomy hM hθ (div_pos hb ha) hb hx
    hE_nn hE_anti hE_lim hzero hdesc_step hkl_step

/-- **Subdifferential KL discrete convergence rate trichotomy**: connects
`VariationalAnalysis.SatisfiesSubdiffKLOn` with power desingularizing function `t ↦ M * t ^ (1 - θ)`
(`M > 0`, `θ ∈ [0, 1)`) together with sufficient decrease and relative subgradient error bounds
directly to `Optimization.discrete_lojasiewicz_rate_trichotomy`. -/
theorem subdiffKL_lojasiewicz_rate_trichotomy
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → EReal} {U : Set H} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ} {xBar : H}
    {c_star η M θ a b : ℝ} {N : ℕ}
    (hM : 0 < M) (hθ : θ ∈ Set.Ico 0 1) (ha : 0 < a) (hb : 0 < b)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η (fun t ↦ M * t ^ (1 - θ)))
    (hx : Tendsto x atTop (𝓝 xBar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c_star))
    (hxU : ∀ k ≥ N, x k ∈ U)
    (hbot : ∀ k ≥ N, φ (x k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (x k) ≠ ⊤)
    (hge : ∀ k ≥ N, c_star ≤ (φ (x k)).toReal)
    (hdec : ∀ k ≥ N, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k ≥ N, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k ≥ N, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    (θ = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) :=
  discrete_kl_rate_of_satisfiesSubdiffKLOn_eq hM hθ ha hb hkl
    (fun _ _ ↦ rfl) hx hφ_lim hxU hbot htop hge hdec hξ hgrad

/-- **Łojasiewicz exponent discrete convergence rate dichotomy**: connects
`VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar θ` (`θ ∈ (0, 1)`) together with sufficient
decrease and relative subgradient error bounds directly to
`Optimization.discrete_lojasiewicz_rate_trichotomy`. -/
theorem hasSubdiffLojasiewiczAt_rate_dichotomy
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → EReal} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ} {xBar : H}
    {θ a b : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar θ)
    (hx : Tendsto x atTop (𝓝 xBar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 (φ xBar).toReal))
    (hbot : ∀ k ≥ N, φ (x k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (x k) ≠ ⊤)
    (hge : ∀ k ≥ N, (φ xBar).toReal ≤ (φ (x k)).toReal)
    (hdec : ∀ k ≥ N, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k ≥ N, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k ≥ N, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    (θ ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (θ ∈ Set.Ioo (1 / 2) 1 →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  rcases hloj with ⟨hθ, _, _, U, hU, η, c, hc, hkl⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx hU)
  let N₀ : ℕ := max N N₁
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hres := discrete_kl_rate_of_satisfiesSubdiffKLOn_eq (M := c / (1 - θ))
    (div_pos hc h1θ) ⟨hθ.1.le, hθ.2⟩ ha hb hkl
    (fun t ht ↦ TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hθ.2 ht.1)
    hx hφ_lim (fun k hk ↦ hN₁ k ((le_max_right N N₁).trans hk))
    (fun k hk ↦ hbot k ((le_max_left N N₁).trans hk))
    (fun k hk ↦ htop k ((le_max_left N N₁).trans hk))
    (fun k hk ↦ hge k ((le_max_left N N₁).trans hk))
    (fun k hk ↦ hdec k ((le_max_left N N₁).trans hk))
    (fun k hk ↦ hξ k ((le_max_left N N₁).trans hk))
    (fun k hk ↦ hgrad k ((le_max_left N N₁).trans hk))
  exact ⟨hres.2.1, hres.2.2⟩

end DiscreteKLRate

/-! ### Positive and negative sharpness witnesses on `ℝ` -/

section Witnesses

/-- `[Nontrivial]` positive witness for the three-sequence Q/R-linear decay lemma on `ℝ`:
`α k = (1 / 4) ^ k`, `β k = (1 / 2) ^ k`, `γ k = (1 / 2) ^ k` satisfy all hypotheses with
`c₁ = 3 / 4`, `c₂ = 1`, `c₃ = 1`. -/
theorem exists_three_seq_qLinear_rLinear_witness :
    ∃ (α β γ : ℕ → ℝ) (c₁ c₂ c₃ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧ (∀ k, 0 ≤ γ k) ∧
      (∀ k, c₁ * β k ^ 2 ≤ α k - α (k + 1)) ∧
      (∀ k, c₂ * γ k ≤ β k) ∧
      (∀ k, α k ≤ c₃ * γ k ^ 2) ∧
      (∃ μ ∈ Set.Ioo (0 : ℝ) 1, ConvergesQLinearlyTo α 0 μ) ∧
      ConvergesRLinearlyTo β 0 ∧ ConvergesRLinearlyTo γ 0 := by
  let α : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  let β : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have h1 : ∀ k : ℕ, (3 / 4 : ℝ) * β k ^ 2 ≤ α k - α (k + 1) := fun k ↦ by
    have hsq : β k ^ 2 = α k := by
      dsimp [α, β]
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hsq]
    dsimp [α]
    rw [pow_succ']
    linarith
  have h3 : ∀ k : ℕ, α k ≤ (1 : ℝ) * β k ^ 2 := fun k ↦ by
    have hsq : β k ^ 2 = α k := by
      dsimp [α, β]
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hsq, one_mul]
  have hres := exists_convergesQLinearlyTo_and_convergesRLinearlyTo_of_three_seq
    (α := α) (β := β) (γ := β) (c₁ := 3 / 4) (c₂ := 1) (c₃ := 1)
    (by norm_num) zero_lt_one zero_lt_one
    (Eventually.of_forall fun k ↦ by positivity)
    (Eventually.of_forall fun k ↦ by positivity)
    (Eventually.of_forall fun k ↦ by positivity)
    (Eventually.of_forall h1)
    (Eventually.of_forall fun k ↦ by simp)
    (Eventually.of_forall h3)
  exact ⟨α, β, β, 3 / 4, 1, 1, by norm_num, zero_lt_one, zero_lt_one,
    fun k ↦ by positivity, fun k ↦ by positivity, fun k ↦ by positivity,
    h1, fun k ↦ by simp, h3, ⟨hres.1.choose, hres.1.choose_spec.1, hres.1.choose_spec.2.2⟩,
    hres.2.1, hres.2.2⟩

/-- `[Nontrivial]` positive `θ = 0` witness on `ℝ`: the active finite-termination sequence
`x k = if k = 0 then 1 else 0` satisfies the `θ = 0` KL descent conditions and vanishes for
`k ≥ 1`. -/
theorem exists_discreteKLRate_zero_witness :
    ∃ (x : ℕ → ℝ) (E : ℕ → ℝ),
      x 0 ≠ 0 ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k, 0 ≤ E k) ∧ (∀ k, E (k + 1) ≤ E k) ∧ Tendsto E atTop (𝓝 0) ∧
      (∀ k, E k = 0 → x (k + 1) = x k) ∧
      (∀ k, ‖x (k + 1) - x k‖ ≤ 1 * (1 * E k ^ (1 - (0 : ℝ)) - 1 * E (k + 1) ^ (1 - (0 : ℝ)))) ∧
      (∀ k, 0 < E k → 1 ≤ 1 * (1 - (0 : ℝ)) * E k ^ (-(0 : ℝ)) * (1 * ‖x (k + 1) - x k‖)) ∧
      (∃ k₀ : ℕ, ∀ k ≥ k₀, x k = 0) := by
  let x : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ by
      have hk0 : k ≠ 0 := by omega
      simp [x, hk0])
  have hE_nn : ∀ k, 0 ≤ x k := fun k ↦ by by_cases hk : k = 0 <;> simp [x, hk]
  have hE_anti : ∀ k, x (k + 1) ≤ x k := fun k ↦ by by_cases hk : k = 0 <;> simp [x, hk]
  have hzero : ∀ k, x k = 0 → x (k + 1) = x k := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ by simp [x, h] at hk
    simp [x, hk0]
  have hdesc : ∀ k, ‖x (k + 1) - x k‖ ≤
      1 * (1 * x k ^ (1 - (0 : ℝ)) - 1 * x (k + 1) ^ (1 - (0 : ℝ))) := fun k ↦ by
    by_cases hk : k = 0 <;> simp [x, hk]
  have hkl : ∀ k, 0 < x k →
      1 ≤ 1 * (1 - (0 : ℝ)) * x k ^ (-(0 : ℝ)) * (1 * ‖x (k + 1) - x k‖) := fun k hk ↦ by
    by_cases hk0 : k = 0
    · simp [x, hk0]
    · simp [x, hk0] at hk
  have hres := discrete_lojasiewicz_rate_trichotomy (x := x) (xBar := 0) (E := x)
    (M := 1) (θ := 0) (C₁ := 1) (C₂ := 1) (N := 0)
    zero_lt_one ⟨le_rfl, zero_lt_one⟩ zero_lt_one zero_lt_one hx_lim
    (fun k _ ↦ hE_nn k) (fun k _ ↦ hE_anti k) hx_lim
    (fun k _ ↦ hzero k) (fun k _ ↦ hdesc k) (fun k _ ↦ hkl k)
  exact ⟨x, x, by simp [x], hx_lim, hE_nn, hE_anti, hx_lim, hzero, hdesc, hkl, hres.1 rfl⟩

/-- `[Nontrivial]` positive `θ = 1 / 2` witness on `ℝ`: `x k = (1 / 2) ^ k` and
`E k = (1 / 4) ^ k` satisfy all discrete Łojasiewicz conditions with `θ = 1 / 2`, yielding
`ConvergesRLinearlyTo x 0`. -/
theorem exists_discreteKLRate_one_half_witness :
    ∃ (x : ℕ → ℝ) (E : ℕ → ℝ),
      x 0 ≠ 0 ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k, 0 ≤ E k) ∧ (∀ k, E (k + 1) ≤ E k) ∧ Tendsto E atTop (𝓝 0) ∧
      (∀ k, E k = 0 → x (k + 1) = x k) ∧
      (∀ k, ‖x (k + 1) - x k‖ ≤
        1 * (1 * E k ^ (1 - (1 / 2 : ℝ)) - 1 * E (k + 1) ^ (1 - (1 / 2 : ℝ)))) ∧
      (∀ k, 0 < E k →
        1 ≤ 1 * (1 - (1 / 2 : ℝ)) * E k ^ (-(1 / 2 : ℝ)) * (4 * ‖x (k + 1) - x k‖)) ∧
      ConvergesRLinearlyTo x 0 := by
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let E : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hE_lim : Tendsto E atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hE_sqrt : ∀ k : ℕ, E k ^ (1 - (1 / 2 : ℝ)) = x k := fun k ↦ by
    have h12 : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    have hquarter : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h12, ← Real.sqrt_eq_rpow]
    dsimp [E, x]
    rw [hquarter, Real.sqrt_sq (pow_nonneg (by norm_num) k)]
  have hE_inv_sqrt : ∀ k : ℕ, E k ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ k := fun k ↦ by
    have hpos : 0 < E k := by dsimp [E]; positivity
    have heq : E k ^ (1 / 2 : ℝ) = x k := by
      have h := hE_sqrt k
      norm_num at h
      exact h
    rw [Real.rpow_neg hpos.le, heq]
    dsimp [x]
    rw [one_div, inv_pow, inv_inv]
  have hstep_norm : ∀ k : ℕ, ‖x (k + 1) - x k‖ = (1 / 2 : ℝ) * x k := fun k ↦ by
    dsimp [x]
    rw [pow_succ', abs_of_nonpos (by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      linarith)]
    ring
  have hdesc : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤
      1 * (1 * E k ^ (1 - (1 / 2 : ℝ)) - 1 * E (k + 1) ^ (1 - (1 / 2 : ℝ))) := fun k ↦ by
    rw [hE_sqrt k, hE_sqrt (k + 1), hstep_norm k]
    dsimp [x]
    rw [pow_succ']
    linarith
  have hkl : ∀ k : ℕ, 0 < E k →
      1 ≤ 1 * (1 - (1 / 2 : ℝ)) * E k ^ (-(1 / 2 : ℝ)) * (4 * ‖x (k + 1) - x k‖) := fun k _ ↦ by
    rw [hE_inv_sqrt k, hstep_norm k]
    dsimp [x]
    have hmul : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc (1 : ℝ) = 1 * (1 - 1 / 2) * (4 * (1 / 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k))) := by
          rw [hmul]; norm_num
      _ ≤ 1 * (1 - 1 / 2) * (2 : ℝ) ^ k * (4 * (1 / 2 * (1 / 2 : ℝ) ^ k)) := by
          linarith [show (1 : ℝ) * (1 - 1 / 2) * (4 * (1 / 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k))) =
            1 * (1 - 1 / 2) * (2 : ℝ) ^ k * (4 * (1 / 2 * (1 / 2 : ℝ) ^ k)) by ring]
  have hres := discrete_lojasiewicz_rate_trichotomy (x := x) (xBar := 0) (E := E)
    (M := 1) (θ := 1 / 2) (C₁ := 1) (C₂ := 4) (N := 0)
    zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one (by norm_num) hx_lim
    (fun k _ ↦ by dsimp [E]; positivity)
    (fun k _ ↦ by
      dsimp [E]; rw [pow_succ']
      linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity])
    hE_lim
    (fun k _ h0 ↦ absurd h0 (by dsimp [E]; positivity))
    (fun k _ ↦ hdesc k)
    (fun k _ ↦ hkl k)
  exact ⟨x, E, by simp [x], hx_lim, fun k ↦ by dsimp [E]; positivity,
    fun k ↦ by dsimp [E]; rw [pow_succ']; linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity],
    hE_lim, fun k h0 ↦ absurd h0 (by dsimp [E]; positivity), hdesc, hkl,
    hres.2.1 ⟨by norm_num, le_rfl⟩⟩

/-- `[Nontrivial]` positive `θ = 3 / 4` witness on `ℝ`: `x k = ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)` and
`E k = ((k : ℝ) + 1) ^ (-2 : ℝ)` satisfy all discrete Łojasiewicz conditions with `θ = 3 / 4`,
yielding the polynomial rate `‖x k - 0‖ ≤ μ * (k : ℝ) ^ (-1 / 2 : ℝ)`. -/
theorem exists_discreteKLRate_three_quarters_witness :
    ∃ (x : ℕ → ℝ) (E : ℕ → ℝ),
      x 0 ≠ 0 ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ k, 0 ≤ E k) ∧ (∀ k, E (k + 1) ≤ E k) ∧ Tendsto E atTop (𝓝 0) ∧
      (∀ k, E k = 0 → x (k + 1) = x k) ∧
      (∀ k, ‖x (k + 1) - x k‖ ≤
        1 * (1 * E k ^ (1 - (3 / 4 : ℝ)) - 1 * E (k + 1) ^ (1 - (3 / 4 : ℝ)))) ∧
      (∀ k, 0 < E k →
        1 ≤ 1 * (1 - (3 / 4 : ℝ)) * E k ^ (-(3 / 4 : ℝ)) * (24 * ‖x (k + 1) - x k‖)) ∧
      (∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - 0‖ ≤ μ * (k : ℝ) ^ (-((1 - (3 / 4 : ℝ)) / (2 * (3 / 4 : ℝ) - 1)))) := by
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)
  let E : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)
  have hx_eq_inv_sqrt : ∀ k : ℕ, x k = (Real.sqrt ((k : ℝ) + 1))⁻¹ := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [x]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hk.le, ← Real.sqrt_eq_rpow]
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact h1.congr fun k ↦ (hx_eq_inv_sqrt k).symm
  have hE_nn : ∀ k : ℕ, 0 ≤ E k := fun k ↦ Real.rpow_nonneg (by positivity) _
  have hE_anti : ∀ k : ℕ, E (k + 1) ≤ E k := fun k ↦ by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    dsimp [E]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hk1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk1 2) (Real.rpow_le_rpow hk1.le hle (by norm_num))
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (2 : ℝ))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h1.congr fun k ↦ (Real.rpow_neg (by positivity) 2).symm
  have hE_pow : ∀ k : ℕ, E k ^ (1 - (3 / 4 : ℝ)) = x k := fun k ↦ by
    dsimp [E, x]
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    norm_num
  have hE_neg34 : ∀ k : ℕ, E k ^ (-(3 / 4 : ℝ)) = (Real.sqrt ((k : ℝ) + 1)) ^ 3 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp [E]
    rw [← Real.rpow_mul hk.le, show (-2 : ℝ) * -(3 / 4 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul hk.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hx_anti : ∀ k : ℕ, x (k + 1) ≤ x k := fun k ↦ by
    rw [hx_eq_inv_sqrt (k + 1), hx_eq_inv_sqrt k]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact inv_anti₀ (Real.sqrt_pos.2 hk) (Real.sqrt_le_sqrt hle)
  have hdesc : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤
      1 * (1 * E k ^ (1 - (3 / 4 : ℝ)) - 1 * E (k + 1) ^ (1 - (3 / 4 : ℝ))) := fun k ↦ by
    rw [hE_pow k, hE_pow (k + 1), Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (hx_anti k))]
    linarith
  have hkl : ∀ k : ℕ, 0 < E k →
      1 ≤ 1 * (1 - (3 / 4 : ℝ)) * E k ^ (-(3 / 4 : ℝ)) * (24 * ‖x (k + 1) - x k‖) := fun k _ ↦ by
    let s₁ : ℝ := Real.sqrt ((k : ℝ) + 1)
    let s₂ : ℝ := Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.2 (by positivity)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.2 (by positivity)
    have hs₂_le : s₂ ≤ 2 * s₁ := by
      have hsq : ((k + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((k : ℝ) + 1) := by push_cast; linarith
      calc s₂ ≤ Real.sqrt (4 * ((k : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
        _ = 2 * s₁ := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
              Real.sqrt_sq zero_le_two]
    have hdiff_sq : s₂ ^ 2 - s₁ ^ 2 = 1 := by
      dsimp [s₁, s₂]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hnorm_eq : ‖x (k + 1) - x k‖ = (s₁ * s₂ * (s₂ + s₁))⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 (hx_anti k)), neg_sub,
        hx_eq_inv_sqrt k, hx_eq_inv_sqrt (k + 1)]
      change s₁⁻¹ - s₂⁻¹ = (s₁ * s₂ * (s₂ + s₁))⁻¹
      have hsum_pos : 0 < s₂ + s₁ := add_pos hs₂_pos hs₁_pos
      have hdiff_eq : s₂ - s₁ = (s₂ + s₁)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by linarith)
      field_simp [hs₁_pos.ne', hs₂_pos.ne']
      rw [hdiff_eq]
      field_simp [hsum_pos.ne']
    have hdenom_le : s₁ * s₂ * (s₂ + s₁) ≤ 6 * s₁ ^ 3 := by
      calc s₁ * s₂ * (s₂ + s₁) ≤ s₁ * (2 * s₁) * (2 * s₁ + s₁) := by
            gcongr
        _ = 6 * s₁ ^ 3 := by ring
    have hlow : (6 * s₁ ^ 3)⁻¹ ≤ ‖x (k + 1) - x k‖ := by
      rw [hnorm_eq]
      exact inv_anti₀ (by positivity) hdenom_le
    rw [hE_neg34 k]
    change 1 ≤ 1 * (1 - 3 / 4) * s₁ ^ 3 * (24 * ‖x (k + 1) - x k‖)
    calc (1 : ℝ) = 1 * (1 - 3 / 4) * s₁ ^ 3 * (24 * (6 * s₁ ^ 3)⁻¹) := by
          field_simp [hs₁_pos.ne']; norm_num
      _ ≤ 1 * (1 - 3 / 4) * s₁ ^ 3 * (24 * ‖x (k + 1) - x k‖) := by gcongr
  have hres := discrete_lojasiewicz_rate_trichotomy (x := x) (xBar := 0) (E := E)
    (M := 1) (θ := 3 / 4) (C₁ := 1) (C₂ := 24) (N := 0)
    zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one (by norm_num) hx_lim
    (fun k _ ↦ hE_nn k) (fun k _ ↦ hE_anti k) hE_lim
    (fun k _ h0 ↦ absurd h0 (Real.rpow_pos_of_pos (by positivity) _).ne')
    (fun k _ ↦ hdesc k) (fun k _ ↦ hkl k)
  exact ⟨x, E, by dsimp [x]; simp, hx_lim, hE_nn, hE_anti, hE_lim,
    fun k h0 ↦ absurd h0 (Real.rpow_pos_of_pos (by positivity) _).ne',
    hdesc, hkl, hres.2.2 ⟨by norm_num, by norm_num⟩⟩

/-- `[Nontrivial]` negative sharpness witness on `ℝ`: the polynomial sequence
`fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)` (from the `θ = 3 / 4` regime) does **not** converge
R-linearly to `0`. -/
theorem not_convergesRLinearlyTo_inv_sqrt :
    ¬ ConvergesRLinearlyTo (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-1 / 2 : ℝ)) 0 := by
  rintro ⟨μ, hμ, C, hC, k₀, hk₀⟩
  let δ : ℝ := μ⁻¹ - 1
  have hδ_pos : 0 < δ := sub_pos.2 (one_lt_inv₀ hμ.1 |>.2 hμ.2)
  have hμ_inv : 1 + δ = μ⁻¹ := by dsimp [δ]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C ^ 2 / δ ^ 2 + 2)
  let k : ℕ := max (max k₀ M) 1
  have hk0 : k₀ ≤ k := (le_max_left k₀ M).trans (le_max_left _ 1)
  have hkM : M ≤ k := (le_max_right k₀ M).trans (le_max_left _ 1)
  have hk1 : 1 ≤ k := le_max_right _ 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hbern : (k : ℝ) * δ ≤ (μ ^ k)⁻¹ := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    rw [hμ_inv, inv_pow] at h1
    linarith
  have hμk_le : μ ^ k ≤ ((k : ℝ) * δ)⁻¹ :=
    (le_inv_comm₀ (mul_pos hk_pos hδ_pos) (pow_pos hμ.1 k)).1 hbern
  have hbound := hk₀ k hk0
  have hk_cast : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrpow_pos : 0 < ((k : ℝ) + 1) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hk_cast _
  rw [Real.dist_eq, sub_zero, abs_of_pos hrpow_pos,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hk_cast.le,
    ← Real.sqrt_eq_rpow] at hbound
  have hsqrt_inv : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ C * ((k : ℝ) * δ)⁻¹ :=
    hbound.trans (mul_le_mul_of_nonneg_left hμk_le hC.le)
  have hcross : (k : ℝ) * δ ≤ C * Real.sqrt ((k : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_inv (mul_pos hk_pos hδ_pos).le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_pos.2 hk_cast).le
    have hne1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hk_cast).ne'
    have hne2 : (k : ℝ) * δ ≠ 0 := (mul_pos hk_pos hδ_pos).ne'
    field_simp [hne1, hne2] at h2
    linarith
  have hsq' : (k : ℝ) ^ 2 * δ ^ 2 ≤ C ^ 2 * ((k : ℝ) + 1) := by
    have hsqrt_sq : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk_cast.le
    calc (k : ℝ) ^ 2 * δ ^ 2 ≤ (C * Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (mul_pos hk_pos hδ_pos).le hcross 2
      _ = C ^ 2 * ((k : ℝ) + 1) := by rw [mul_pow, hsqrt_sq]
  have hk_gt : 2 * C ^ 2 / δ ^ 2 + 2 < (k : ℝ) :=
    hM.trans_le (Nat.cast_le.2 hkM)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : (0 : ℝ) ≤ 2 * C ^ 2 / δ ^ 2 := by positivity
    linarith
  have hk_div : 2 * C ^ 2 / δ ^ 2 < (k : ℝ) := by linarith
  have hk_mul : 2 * C ^ 2 < (k : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).1 hk_div
  have hbig : C ^ 2 * ((k : ℝ) + 1) < (k : ℝ) ^ 2 * δ ^ 2 := by
    have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    calc C ^ 2 * ((k : ℝ) + 1) ≤ C ^ 2 * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
      _ = (2 * C ^ 2) * (k : ℝ) := by ring
      _ < ((k : ℝ) * δ ^ 2) * (k : ℝ) := mul_lt_mul_of_pos_right hk_mul hk_pos
      _ = (k : ℝ) ^ 2 * δ ^ 2 := by ring
  linarith

end Witnesses

end Optimization
