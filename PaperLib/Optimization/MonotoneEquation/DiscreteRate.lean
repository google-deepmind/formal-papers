module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete Comparison Principles, Complexity Bounds, and Solver Performance Profiles

Reusable discrete rate and complexity theory for iterative optimization methods: quartic-decrease
comparison inequalities, `o(ℓ⁻¹/²)` decay for antitone square-summable sequences, sublinear
`O(ε⁻²)` best-iterate hitting-time bounds, geometric `R`-linear `O(log ε⁻¹)` hitting-time bounds,
safeguarded geometric backtracking evaluation bounds, and Dolan–Moré / Kimiaei–Neumaier solver
performance and efficiency profiles.

## Main declarations

- Quartic comparison & square-summable decay:
  `MonotoneEquation.one_div_sq_sub_one_div_sq_ge_of_quartic_rec`,
  `MonotoneEquation.sq_le_div_one_add_mul_of_quartic_rec`,
  `MonotoneEquation.isBigO_rpow_neg_half_of_quartic_rec`,
  `MonotoneEquation.isBigO_rpow_neg_half_of_quartic_rec_of_liminf_pos`,
  `MonotoneEquation.tendsto_mul_sq_zero_of_antitone_of_summable_sq`,
  `MonotoneEquation.isLittleO_rpow_neg_half_of_antitone_of_summable_sq`.
- Sublinear, linear-regime, and backtracking complexity: `MonotoneEquation.minPrefixVal`,
  `MonotoneEquation.isBigO_minPrefixVal_rpow_neg_half`,
  `MonotoneEquation.exists_le_ceil_sub_one_le_of_sum_range_sq_le`,
  `MonotoneEquation.isBigO_ceil_mul_rpow_neg_two_sub_one`,
  `MonotoneEquation.isLittleO_rpow_neg_one_of_le_mul_pow`,
  `MonotoneEquation.summable_mul_of_le_mul_pow`, `MonotoneEquation.linearRegimeBound`,
  `MonotoneEquation.isBigO_linearRegimeBound_log_inv`, `MonotoneEquation.backtrackStep`,
  `MonotoneEquation.backtrackBound`, `MonotoneEquation.le_backtrackBound_of_lt_backtrackStep`.
- Performance & efficiency profiles: `MonotoneEquation.minSolverCost`, `MonotoneEquation.perfRatio`,
  `MonotoneEquation.perfProfile`, `MonotoneEquation.solverEfficiency`,
  `MonotoneEquation.meanEfficiency`, `MonotoneEquation.perfProfile_fin2_witness`,
  `MonotoneEquation.meanEfficiency_fin2_witness`.

## References

* Vinícius R. Máximo, Jean-François Cordeau, Mariá C. V. Nascimento, *AILS-II: An Adaptive
  Iterated Local Search Heuristic for the Large-scale Capacitated Vehicle Routing Problem*,
  arXiv:2205.12082 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MonotoneEquation

/-! ### Section 1: Discrete Comparison Principles -/

section DiscreteComparison

/-- Single-step reciprocal-square growth from `a (k + 1) ^ 2 ≤ a k ^ 2 - γ k * a k ^ 4`. -/
theorem one_div_sq_sub_one_div_sq_ge_of_quartic_rec
    {a γ : ℕ → ℝ} {k : ℕ}
    (hmono : a (k + 1) ≤ a k) (hpos : 0 < a (k + 1)) (hγ : 0 ≤ γ k)
    (hrec : a (k + 1) ^ 2 ≤ a k ^ 2 - γ k * a k ^ 4) :
    γ k ≤ 1 / a (k + 1) ^ 2 - 1 / a k ^ 2 := by
  have hak_pos : 0 < a k := lt_of_lt_of_le hpos hmono
  have hsq_le : a (k + 1) ^ 2 ≤ a k ^ 2 := sq_le_sq' (by linarith) hmono
  have hmul : γ k * (a k ^ 2 * a (k + 1) ^ 2) ≤ a k ^ 2 - a (k + 1) ^ 2 := by
    have h1 : γ k * (a k ^ 2 * a (k + 1) ^ 2) ≤ γ k * a k ^ 4 := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (a k))) hγ
      linarith [show γ k * (a k ^ 2 * a k ^ 2) = γ k * a k ^ 4 by ring]
    linarith
  have hdiv := (le_div_iff₀ (show 0 < a k ^ 2 * a (k + 1) ^ 2 by positivity)).2 hmul
  have heq : 1 / a (k + 1) ^ 2 - 1 / a k ^ 2 =
      (a k ^ 2 - a (k + 1) ^ 2) / (a k ^ 2 * a (k + 1) ^ 2) := by field_simp
  linarith

/-- Telescoping lower bound on `1 / a ℓ ^ 2` from the quartic recurrence on `[ℓ₀, ℓ)`. -/
theorem one_div_sq_add_sum_le_one_div_sq_of_quartic_rec
    {a γ : ℕ → ℝ} {ℓ₀ ℓ : ℕ}
    (hanti : Antitone a) (hγ : ∀ k, ℓ₀ ≤ k → 0 ≤ γ k)
    (hrec : ∀ k, ℓ₀ ≤ k → a (k + 1) ^ 2 ≤ a k ^ 2 - γ k * a k ^ 4)
    (hℓ : ℓ₀ ≤ ℓ) (hpos : 0 < a ℓ) :
    1 / a ℓ₀ ^ 2 + ∑ k ∈ Finset.Ico ℓ₀ ℓ, γ k ≤ 1 / a ℓ ^ 2 := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpos_m : 0 < a m := lt_of_lt_of_le hpos (hanti (Nat.le_succ m))
    have hstep := one_div_sq_sub_one_div_sq_ge_of_quartic_rec
      (hanti (Nat.le_succ m)) hpos (hγ m hm) (hrec m hm)
    rw [Finset.sum_Ico_succ_top hm]
    linarith [ih hpos_m]

/-- Explicit sublinear bound on `a ℓ ^ 2` under the constant-coefficient quartic recurrence. -/
theorem sq_le_div_one_add_mul_of_quartic_rec
    {a : ℕ → ℝ} {ω : ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a) (hω : 0 ≤ ω)
    (hrec : ∀ k, a (k + 1) ^ 2 ≤ a k ^ 2 - ω * a k ^ 4) (ℓ : ℕ) :
    a ℓ ^ 2 ≤ a 0 ^ 2 / (1 + (ℓ : ℝ) * ω * a 0 ^ 2) := by
  by_cases hpos : 0 < a ℓ
  · have ha0_pos : 0 < a 0 := lt_of_lt_of_le hpos (hanti (Nat.zero_le ℓ))
    have htel := one_div_sq_add_sum_le_one_div_sq_of_quartic_rec (γ := fun _ ↦ ω)
      hanti (fun _ _ ↦ hω) (fun k _ ↦ hrec k) (Nat.zero_le ℓ) hpos
    simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul] at htel
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left htel (show 0 ≤ a 0 ^ 2 * a ℓ ^ 2 by positivity)
    have hlhs : a 0 ^ 2 * a ℓ ^ 2 * (1 / a 0 ^ 2 + (ℓ : ℝ) * ω) =
        a ℓ ^ 2 * (1 + (ℓ : ℝ) * ω * a 0 ^ 2) := by field_simp
    have hrhs : a 0 ^ 2 * a ℓ ^ 2 * (1 / a ℓ ^ 2) = a 0 ^ 2 := by field_simp
    linarith
  · rw [le_antisymm (not_lt.1 hpos) (hnonneg ℓ), zero_pow two_ne_zero]; positivity

/-- Explicit square-root sublinear bound on `a ℓ` under the constant-coefficient quartic
recurrence. -/
theorem le_div_sqrt_one_add_mul_of_quartic_rec
    {a : ℕ → ℝ} {ω : ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a) (hω : 0 ≤ ω)
    (hrec : ∀ k, a (k + 1) ^ 2 ≤ a k ^ 2 - ω * a k ^ 4) (ℓ : ℕ) :
    a ℓ ≤ a 0 / Real.sqrt (1 + (ℓ : ℝ) * ω * a 0 ^ 2) := by
  have hsqrt := Real.sqrt_le_sqrt (sq_le_div_one_add_mul_of_quartic_rec hnonneg hanti hω hrec ℓ)
  rwa [Real.sqrt_sq (hnonneg ℓ), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hnonneg 0)] at hsqrt

/-- Asymptotic `O(ℓ⁻¹/²)` decay from a quartic recurrence whose coefficients are eventually
bounded below by `γBar > 0`. -/
theorem isBigO_rpow_neg_half_of_quartic_rec
    {a γ : ℕ → ℝ} {ℓ₀ ℓ₁ : ℕ} {γBar : ℝ}
    (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hrec : ∀ k, ℓ₀ ≤ k → a (k + 1) ^ 2 ≤ a k ^ 2 - γ k * a k ^ 4)
    (hγBar : 0 < γBar) (hℓ₁ : ℓ₀ ≤ ℓ₁) (hγ_ge : ∀ k, ℓ₁ ≤ k → γBar ≤ γ k) :
    a =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt (2 / γBar), eventually_atTop.2 ⟨2 * ℓ₁ + 1, fun ℓ hℓ ↦ ?_⟩⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  rw [Real.norm_of_nonneg (hnonneg ℓ), Real.norm_of_nonneg (Real.rpow_pos_of_pos hℓ_pos _).le]
  by_cases ha_pos : 0 < a ℓ
  · have htel := one_div_sq_add_sum_le_one_div_sq_of_quartic_rec hanti
      (fun k hk ↦ le_trans hγBar.le (hγ_ge k hk))
      (fun k hk ↦ hrec k (le_trans hℓ₁ hk)) (show ℓ₁ ≤ ℓ by omega) ha_pos
    have hsum_ge : ((ℓ - ℓ₁ : ℕ) : ℝ) * γBar ≤ ∑ k ∈ Finset.Ico ℓ₁ ℓ, γ k := by
      simpa using Finset.sum_le_sum fun k (hk : k ∈ Finset.Ico ℓ₁ ℓ) ↦
        hγ_ge k (Finset.mem_Ico.1 hk).1
    have hhalf : (ℓ : ℝ) ≤ 2 * ((ℓ - ℓ₁ : ℕ) : ℝ) := by
      exact_mod_cast (show ℓ ≤ 2 * (ℓ - ℓ₁) by omega)
    have hinv_ge : (ℓ : ℝ) * (γBar / 2) ≤ 1 / a ℓ ^ 2 := by
      have : 0 ≤ 1 / a ℓ₁ ^ 2 := by positivity
      nlinarith
    have hsq_le : a ℓ ^ 2 ≤ (2 / γBar) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]
      have hmul := mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg (a ℓ))
      rw [show a ℓ ^ 2 * (1 / a ℓ ^ 2) = 1 by field_simp] at hmul
      have hdiv := (le_div_iff₀ (half_pos hγBar)).2
        (show a ℓ ^ 2 * (ℓ : ℝ) * (γBar / 2) ≤ 1 by linarith)
      linarith [show (1 : ℝ) / (γBar / 2) = 2 / γBar by field_simp]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (hnonneg ℓ), Real.sqrt_div (by positivity)] at hsqrt
    rwa [Real.rpow_neg hℓ_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  · rw [le_antisymm (not_lt.1 ha_pos) (hnonneg ℓ)]; positivity

/-- Asymptotic `O(ℓ⁻¹/²)` decay from a quartic recurrence with nonnegative coefficients satisfying
`0 < liminf γ atTop`. -/
theorem isBigO_rpow_neg_half_of_quartic_rec_of_liminf_pos
    {a γ : ℕ → ℝ} {ℓ₀ : ℕ}
    (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hγ_nonneg : ∀ k, ℓ₀ ≤ k → 0 ≤ γ k)
    (hrec : ∀ k, ℓ₀ ≤ k → a (k + 1) ^ 2 ≤ a k ^ 2 - γ k * a k ^ 4)
    (hliminf : 0 < liminf γ atTop) :
    a =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop γ := ⟨0, eventually_atTop.2 ⟨ℓ₀, hγ_nonneg⟩⟩
  rcases eventually_atTop.1 (eventually_lt_of_lt_liminf (half_lt_self hliminf) hbdd) with ⟨N, hN⟩
  exact isBigO_rpow_neg_half_of_quartic_rec hnonneg hanti hrec (half_pos hliminf)
    (le_max_left ℓ₀ N) (fun k hk ↦ (hN k (le_trans (le_max_right ℓ₀ N) hk)).le)

/-- Dyadic-block bound `ℓ * a ℓ ^ 2 ≤ 2 * ∑ k ∈ Icc (ℓ / 2) ℓ, a k ^ 2` for antitone `a ≥ 0`. -/
theorem mul_sq_le_two_mul_sum_Icc_div_two_of_antitone
    {a : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a) (ℓ : ℕ) :
    (ℓ : ℝ) * a ℓ ^ 2 ≤ 2 * ∑ k ∈ Finset.Icc (ℓ / 2) ℓ, a k ^ 2 := by
  have hsum : ((Finset.Icc (ℓ / 2) ℓ).card : ℝ) * a ℓ ^ 2 ≤
      ∑ k ∈ Finset.Icc (ℓ / 2) ℓ, a k ^ 2 := by
    simpa using Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc (ℓ / 2) ℓ) ↦
      pow_le_pow_left₀ (hnonneg ℓ) (hanti (Finset.mem_Icc.1 hk).2) 2
  have hcard : (ℓ : ℝ) ≤ 2 * ((Finset.Icc (ℓ / 2) ℓ).card : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (show ℓ ≤ 2 * (ℓ + 1 - ℓ / 2) by omega)
  nlinarith [sq_nonneg (a ℓ)]

/-- Every antitone nonnegative square-summable sequence satisfies `ℓ * a ℓ ^ 2 → 0`. -/
theorem tendsto_mul_sq_zero_of_antitone_of_summable_sq
    {a : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hsum : Summable (fun k ↦ a k ^ 2)) :
    Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) * a ℓ ^ 2) atTop (𝓝 0) := by
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hdiv : Tendsto (fun ℓ : ℕ ↦ ℓ / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hdiff : Tendsto (fun ℓ : ℕ ↦ 2 * ((∑ k ∈ Finset.range (ℓ + 1), a k ^ 2) -
      ∑ k ∈ Finset.range (ℓ / 2), a k ^ 2)) atTop (𝓝 0) := by
    simpa using ((htsum.comp (tendsto_add_atTop_nat 1)).sub (htsum.comp hdiv)).const_mul 2
  refine squeeze_zero (fun ℓ ↦ by positivity) (fun ℓ ↦ ?_) hdiff
  have hIcc : ∑ k ∈ Finset.Icc (ℓ / 2) ℓ, a k ^ 2 =
      (∑ k ∈ Finset.range (ℓ + 1), a k ^ 2) - ∑ k ∈ Finset.range (ℓ / 2), a k ^ 2 := by
    rw [show Finset.Icc (ℓ / 2) ℓ = Finset.Ico (ℓ / 2) (ℓ + 1) by ext k; simp]
    exact Finset.sum_Ico_eq_sub (fun k ↦ a k ^ 2) (show ℓ / 2 ≤ ℓ + 1 by omega)
  rw [← hIcc]
  exact mul_sq_le_two_mul_sum_Icc_div_two_of_antitone hnonneg hanti ℓ

/-- Every antitone nonnegative square-summable sequence satisfies `√ℓ * a ℓ → 0`. -/
theorem tendsto_sqrt_mul_zero_of_antitone_of_summable_sq
    {a : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hsum : Summable (fun k ↦ a k ^ 2)) :
    Tendsto (fun ℓ : ℕ ↦ Real.sqrt (ℓ : ℝ) * a ℓ) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (tendsto_mul_sq_zero_of_antitone_of_summable_sq hnonneg hanti hsum)
  rw [Real.sqrt_zero] at h
  exact h.congr fun ℓ ↦ by
    simp only [Function.comp_apply, Real.sqrt_mul (Nat.cast_nonneg ℓ), Real.sqrt_sq (hnonneg ℓ)]

/-- Every antitone nonnegative square-summable sequence satisfies `a ℓ = o(ℓ⁻¹/²)`. -/
theorem isLittleO_rpow_neg_half_of_antitone_of_summable_sq
    {a : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ a k) (hanti : Antitone a)
    (hsum : Summable (fun k ↦ a k ^ 2)) :
    a =o[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_sqrt_mul_zero_of_antitone_of_summable_sq hnonneg hanti hsum).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [Real.rpow_neg hℓ_pos.le, ← Real.sqrt_eq_rpow, div_inv_eq_mul, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ hzero
    exact absurd hzero (Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _).ne'

end DiscreteComparison

/-! ### Section 2: Sublinear, Linear-Regime, and Backtracking Complexity Bounds -/

section SublinearComplexity

/-- Best (minimum) value attained by a real sequence `r` over the prefix `{0, …, ℓ}`. -/
def minPrefixVal (r : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (Finset.range (ℓ + 1)).inf' Finset.nonempty_range_add_one r

theorem minPrefixVal_def (r : ℕ → ℝ) (ℓ : ℕ) :
    minPrefixVal r ℓ = (Finset.range (ℓ + 1)).inf' Finset.nonempty_range_add_one r := rfl

@[simp]
theorem minPrefixVal_zero (r : ℕ → ℝ) : minPrefixVal r 0 = r 0 := by simp [minPrefixVal]

theorem minPrefixVal_le_of_le (r : ℕ → ℝ) {k ℓ : ℕ} (hk : k ≤ ℓ) : minPrefixVal r ℓ ≤ r k :=
  Finset.inf'_le r (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

theorem exists_le_eq_minPrefixVal (r : ℕ → ℝ) (ℓ : ℕ) : ∃ k ≤ ℓ, r k = minPrefixVal r ℓ :=
  let ⟨k, hk, hEq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one r
  ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hEq.symm⟩

theorem minPrefixVal_antitone (r : ℕ → ℝ) : Antitone (minPrefixVal r) := fun _ _ h ↦
  Finset.inf'_mono r (Finset.range_mono (Nat.add_le_add_right h 1)) _

theorem minPrefixVal_nonneg {r : ℕ → ℝ} {ℓ : ℕ} (hnonneg : ∀ k ≤ ℓ, 0 ≤ r k) :
    0 ≤ minPrefixVal r ℓ :=
  (Finset.le_inf'_iff _ _).2 fun k hk ↦ hnonneg k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

theorem minPrefixVal_le_iff_exists_le (r : ℕ → ℝ) (ℓ : ℕ) (c : ℝ) :
    minPrefixVal r ℓ ≤ c ↔ ∃ k ≤ ℓ, r k ≤ c :=
  ⟨fun h ↦ let ⟨k, hk, hEq⟩ := exists_le_eq_minPrefixVal r ℓ; ⟨k, hk, hEq.symm ▸ h⟩,
    fun ⟨_, hk, hle⟩ ↦ le_trans (minPrefixVal_le_of_le r hk) hle⟩

/-- Prefix-minimum squared bound `(ℓ + 1) * (minPrefixVal r ℓ) ^ 2 ≤ ∑ k < ℓ + 1, r k ^ 2`. -/
theorem mul_minPrefixVal_sq_le_sum_range {r : ℕ → ℝ} {ℓ : ℕ} (hnonneg : ∀ k ≤ ℓ, 0 ≤ r k) :
    ((ℓ + 1 : ℕ) : ℝ) * (minPrefixVal r ℓ) ^ 2 ≤ ∑ k ∈ Finset.range (ℓ + 1), (r k) ^ 2 := by
  simpa using Finset.sum_le_sum fun k (hk : k ∈ Finset.range (ℓ + 1)) ↦
    pow_le_pow_left₀ (minPrefixVal_nonneg hnonneg)
      (minPrefixVal_le_of_le r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) 2

/-- Sublinear best-iterate bound `minPrefixVal r ℓ ≤ √(C / (ℓ + 1))` from a uniform sum bound. -/
theorem minPrefixVal_le_sqrt_div_add_one
    {r : ℕ → ℝ} {C : ℝ} {ℓ : ℕ} (hnonneg : ∀ k ≤ ℓ, 0 ≤ r k)
    (hsum : ∑ k ∈ Finset.range (ℓ + 1), (r k) ^ 2 ≤ C) :
    minPrefixVal r ℓ ≤ Real.sqrt (C / ((ℓ + 1 : ℕ) : ℝ)) := by
  have hsq : (minPrefixVal r ℓ) ^ 2 ≤ C / ((ℓ + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact le_trans (mul_minPrefixVal_sq_le_sum_range hnonneg) hsum
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (minPrefixVal_nonneg hnonneg)] at hsqrt

/-- Asymptotic `O(ℓ⁻¹/²)` best-iterate decay from uniformly bounded prefix sums of squares. -/
theorem isBigO_minPrefixVal_rpow_neg_half
    {r : ℕ → ℝ} {C : ℝ} (hnonneg : ∀ k, 0 ≤ r k)
    (hsum : ∀ ℓ, ∑ k ∈ Finset.range (ℓ + 1), (r k) ^ 2 ≤ C) :
    minPrefixVal r =O[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hC : 0 ≤ C := le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hsum 0)
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt C, eventually_atTop.2 ⟨1, fun ℓ hℓ ↦ ?_⟩⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [Real.norm_of_nonneg (minPrefixVal_nonneg fun k _ ↦ hnonneg k),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hℓ_pos _).le]
  calc minPrefixVal r ℓ
      ≤ Real.sqrt (C / ((ℓ + 1 : ℕ) : ℝ)) :=
        minPrefixVal_le_sqrt_div_add_one (fun k _ ↦ hnonneg k) (hsum ℓ)
    _ ≤ Real.sqrt (C / (ℓ : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hC hℓ_pos (by exact_mod_cast Nat.le_succ ℓ))
    _ = Real.sqrt C / Real.sqrt (ℓ : ℝ) := Real.sqrt_div hC _
    _ = Real.sqrt C * (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hℓ_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Positivity guard ensuring `Nat.ceil (C * ε ^ (-2 : ℝ)) - 1` does not underflow in `ℕ`. -/
theorem one_le_ceil_mul_rpow_neg_two {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    1 ≤ Nat.ceil (C * ε ^ (-2 : ℝ)) :=
  Nat.succ_le_of_lt (Nat.ceil_pos.2 (mul_pos hC (Real.rpow_pos_of_pos hε _)))

/-- Existence of an `ε`-accurate iterate within `⌈C * ε⁻²⌉ - 1` steps under bounded prefix sums. -/
theorem exists_le_ceil_sub_one_le_of_sum_range_sq_le
    {r : ℕ → ℝ} {C ε : ℝ} (hnonneg : ∀ k, 0 ≤ r k)
    (hsum : ∀ ℓ, ∑ k ∈ Finset.range (ℓ + 1), (r k) ^ 2 ≤ C) (hC : 0 < C) (hε : 0 < ε) :
    ∃ k ≤ Nat.ceil (C * ε ^ (-2 : ℝ)) - 1, r k ≤ ε := by
  set L : ℕ := Nat.ceil (C * ε ^ (-2 : ℝ)) - 1
  have hL_cast : C * ε ^ (-2 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    rw [Nat.sub_add_cancel (one_le_ceil_mul_rpow_neg_two hC hε)]; exact Nat.le_ceil _
  have hrpow : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
  have hdiv : C / ((L + 1 : ℕ) : ℝ) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [hrpow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hε)] at hL_cast; linarith
  refine (minPrefixVal_le_iff_exists_le r L ε).1 ?_
  calc minPrefixVal r L
      ≤ Real.sqrt (C / ((L + 1 : ℕ) : ℝ)) :=
        minPrefixVal_le_sqrt_div_add_one (fun k _ ↦ hnonneg k) (hsum L)
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hdiv
    _ = ε := Real.sqrt_sq hε.le

/-- First-hitting-time bound `Nat.find hex ≤ ⌈C * ε⁻²⌉ - 1` under bounded prefix sums. -/
theorem natFind_le_ceil_sub_one_of_sum_range_sq_le
    {r : ℕ → ℝ} {C ε : ℝ} [DecidablePred (fun k ↦ r k ≤ ε)]
    (hnonneg : ∀ k, 0 ≤ r k) (hsum : ∀ ℓ, ∑ k ∈ Finset.range (ℓ + 1), (r k) ^ 2 ≤ C)
    (hC : 0 < C) (hε : 0 < ε) (hex : ∃ k, r k ≤ ε) :
    Nat.find hex ≤ Nat.ceil (C * ε ^ (-2 : ℝ)) - 1 :=
  let ⟨_, hk_le, hk⟩ := exists_le_ceil_sub_one_le_of_sum_range_sq_le hnonneg hsum hC hε
  le_trans (Nat.find_min' hex hk) hk_le

/-- Asymptotic `O(ε⁻²)` growth of `⌈C * ε⁻²⌉ - 1` as `ε → 0⁺`. -/
theorem isBigO_ceil_mul_rpow_neg_two_sub_one {C : ℝ} (hC : 0 ≤ C) :
    (fun ε : ℝ ↦ ((Nat.ceil (C * ε ^ (-2 : ℝ)) - 1 : ℕ) : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ε ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_nhdsWithin_of_forall fun ε hε ↦ ?_⟩
  have hrpow_pos : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrpow_pos.le]
  by_cases hC_pos : 0 < C
  · rw [Nat.cast_sub (one_le_ceil_mul_rpow_neg_two hC_pos hε), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC hrpow_pos.le)]
  · simp [le_antisymm (not_lt.1 hC_pos) hC]

end SublinearComplexity

section LinearComplexity

/-- Geometric `R`-linear decay `a ℓ ≤ C * q ^ (ℓ - ℓ₀)` with `0 ≤ q < 1` implies `ℓ * a ℓ → 0`. -/
theorem tendsto_mul_zero_of_le_mul_pow
    {a : ℕ → ℝ} {ℓ₀ : ℕ} {C q : ℝ}
    (hnonneg : ∀ ℓ, ℓ₀ ≤ ℓ → 0 ≤ a ℓ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → a ℓ ≤ C * q ^ (ℓ - ℓ₀)) :
    Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) * a ℓ) atTop (𝓝 0) := by
  by_cases hq_zero : q = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (ℓ₀ + 1)] with ℓ hℓ
    have hb := hbound ℓ (by omega)
    rw [hq_zero, zero_pow (by omega), mul_zero] at hb
    simp [le_antisymm hb (hnonneg ℓ (by omega))]
  · have hq_pos : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq_zero)
    have hupper : Tendsto (fun ℓ : ℕ ↦ (max C 0 / q ^ ℓ₀) * ((ℓ : ℝ) ^ 1 / (q⁻¹) ^ ℓ))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1
        ((one_lt_inv₀ hq_pos).2 hq₁)).const_mul (max C 0 / q ^ ℓ₀)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ
      exact mul_nonneg (Nat.cast_nonneg ℓ) (hnonneg ℓ hℓ)
    · filter_upwards [eventually_ge_atTop ℓ₀] with ℓ hℓ
      have hpow : q ^ (ℓ - ℓ₀) = q ^ ℓ / q ^ ℓ₀ := by
        rw [eq_div_iff (pow_ne_zero ℓ₀ hq_pos.ne'), ← pow_add, Nat.sub_add_cancel hℓ]
      calc (ℓ : ℝ) * a ℓ ≤ (ℓ : ℝ) * (C * q ^ (ℓ - ℓ₀)) :=
            mul_le_mul_of_nonneg_left (hbound ℓ hℓ) (Nat.cast_nonneg ℓ)
        _ ≤ (ℓ : ℝ) * (max C 0 * q ^ (ℓ - ℓ₀)) := by gcongr; exact le_max_left C 0
        _ = (max C 0 / q ^ ℓ₀) * ((ℓ : ℝ) ^ 1 / (q⁻¹) ^ ℓ) := by
            rw [hpow, pow_one, div_eq_mul_inv ((ℓ : ℝ)), inv_pow, inv_inv]; ring

/-- Geometric `R`-linear decay `a ℓ ≤ C * q ^ (ℓ - ℓ₀)` with `0 ≤ q < 1` implies `a ℓ = o(ℓ⁻¹)`. -/
theorem isLittleO_rpow_neg_one_of_le_mul_pow
    {a : ℕ → ℝ} {ℓ₀ : ℕ} {C q : ℝ}
    (hnonneg : ∀ ℓ, ℓ₀ ≤ ℓ → 0 ≤ a ℓ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → a ℓ ≤ C * q ^ (ℓ - ℓ₀)) :
    a =o[atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (-1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine (tendsto_mul_zero_of_le_mul_pow hnonneg hq₀ hq₁ hbound).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ _
    rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ hzero
    exact absurd hzero (Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _).ne'

/-- Weighted summability `Summable (fun ℓ ↦ (ℓ : ℝ) * a ℓ)` under geometric `R`-linear decay. -/
theorem summable_mul_of_le_mul_pow
    {a : ℕ → ℝ} {ℓ₀ : ℕ} {C q : ℝ}
    (hnonneg : ∀ ℓ, ℓ₀ ≤ ℓ → 0 ≤ a ℓ) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → a ℓ ≤ C * q ^ (ℓ - ℓ₀)) :
    Summable (fun ℓ : ℕ ↦ (ℓ : ℝ) * a ℓ) := by
  rw [← summable_nat_add_iff ℓ₀]
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hq₀])
  have hdom : Summable (fun k : ℕ ↦ max C 0 * ((k : ℝ) * q ^ k + (ℓ₀ : ℝ) * q ^ k)) :=
    (hs1.add ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (ℓ₀ : ℝ))).mul_left (max C 0)
  refine Summable.of_nonneg_of_le (fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hnonneg (k + ℓ₀) (Nat.le_add_left ℓ₀ k))) (fun k ↦ ?_) hdom
  have hb := hbound (k + ℓ₀) (Nat.le_add_left ℓ₀ k)
  rw [Nat.add_sub_cancel] at hb
  calc ((k + ℓ₀ : ℕ) : ℝ) * a (k + ℓ₀) ≤ ((k + ℓ₀ : ℕ) : ℝ) * (max C 0 * q ^ k) := by
        gcongr
        exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hq₀ k))
    _ = max C 0 * ((k : ℝ) * q ^ k + (ℓ₀ : ℝ) * q ^ k) := by push_cast; ring

/-- Hitting-time bound `ℓ₀ + ⌈max 0 (log (Clin / ε) / log (1 / q))⌉` in the linear regime. -/
noncomputable def linearRegimeBound (ℓ₀ : ℕ) (Clin q ε : ℝ) : ℕ :=
  ℓ₀ + Nat.ceil (max 0 (Real.log (Clin / ε) / Real.log (1 / q)))

theorem linearRegimeBound_def (ℓ₀ : ℕ) (Clin q ε : ℝ) :
    linearRegimeBound ℓ₀ Clin q ε =
      ℓ₀ + Nat.ceil (max 0 (Real.log (Clin / ε) / Real.log (1 / q))) := rfl

theorem le_linearRegimeBound (ℓ₀ : ℕ) (Clin q ε : ℝ) :
    ℓ₀ ≤ linearRegimeBound ℓ₀ Clin q ε := Nat.le_add_right ℓ₀ _

/-- In the geometric `R`-linear regime `r ℓ ≤ Clin * q ^ (ℓ - ℓ₀)`, accuracy `ε` is achieved at
`linearRegimeBound ℓ₀ Clin q ε`. -/
theorem le_at_linearRegimeBound_of_le_mul_pow
    {r : ℕ → ℝ} {ℓ₀ : ℕ} {Clin q ε : ℝ}
    (hClin : 0 < Clin) (hq₀ : 0 < q) (hq₁ : q < 1) (hε : 0 < ε)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → r ℓ ≤ Clin * q ^ (ℓ - ℓ₀)) :
    r (linearRegimeBound ℓ₀ Clin q ε) ≤ ε := by
  set m : ℕ := Nat.ceil (max 0 (Real.log (Clin / ε) / Real.log (1 / q)))
  have hb := hbound (ℓ₀ + m) (Nat.le_add_right ℓ₀ m)
  rw [Nat.add_sub_cancel_left] at hb
  refine le_trans hb ?_
  have hlog_inv_pos : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hq₀).2 hq₁)
  have hmul : Real.log (Clin / ε) ≤ (m : ℝ) * Real.log (1 / q) :=
    (div_le_iff₀ hlog_inv_pos).1 (le_trans (le_max_right _ _) (Nat.le_ceil _))
  have hlog_le : Real.log (Clin * q ^ m) ≤ Real.log ε := by
    rw [Real.log_mul hClin.ne' (pow_pos hq₀ m).ne', Real.log_pow]
    rw [Real.log_div hClin.ne' hε.ne', one_div, Real.log_inv] at hmul; linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  rwa [Real.exp_log (mul_pos hClin (pow_pos hq₀ m)), Real.exp_log hε] at hexp

/-- Existence of an `ε`-accurate iterate in `[ℓ₀, linearRegimeBound ℓ₀ Clin q ε]`. -/
theorem exists_ge_and_le_linearRegimeBound_of_le_mul_pow
    {r : ℕ → ℝ} {ℓ₀ : ℕ} {Clin q ε : ℝ}
    (hClin : 0 < Clin) (hq₀ : 0 < q) (hq₁ : q < 1) (hε : 0 < ε)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → r ℓ ≤ Clin * q ^ (ℓ - ℓ₀)) :
    ∃ ℓ, ℓ₀ ≤ ℓ ∧ ℓ ≤ linearRegimeBound ℓ₀ Clin q ε ∧ r ℓ ≤ ε :=
  ⟨linearRegimeBound ℓ₀ Clin q ε, le_linearRegimeBound ℓ₀ Clin q ε, le_rfl,
    le_at_linearRegimeBound_of_le_mul_pow hClin hq₀ hq₁ hε hbound⟩

/-- First-hitting-time bound `Nat.find hex ≤ linearRegimeBound ℓ₀ Clin q ε` in the linear regime. -/
theorem natFind_le_linearRegimeBound_of_le_mul_pow
    {r : ℕ → ℝ} {ℓ₀ : ℕ} {Clin q ε : ℝ} [DecidablePred (fun ℓ ↦ ℓ₀ ≤ ℓ ∧ r ℓ ≤ ε)]
    (hClin : 0 < Clin) (hq₀ : 0 < q) (hq₁ : q < 1) (hε : 0 < ε)
    (hbound : ∀ ℓ, ℓ₀ ≤ ℓ → r ℓ ≤ Clin * q ^ (ℓ - ℓ₀)) (hex : ∃ ℓ, ℓ₀ ≤ ℓ ∧ r ℓ ≤ ε) :
    Nat.find hex ≤ linearRegimeBound ℓ₀ Clin q ε :=
  Nat.find_min' hex
    ⟨le_linearRegimeBound ℓ₀ Clin q ε,
      le_at_linearRegimeBound_of_le_mul_pow hClin hq₀ hq₁ hε hbound⟩

/-- Asymptotic `O(log ε⁻¹)` growth of `linearRegimeBound` as `ε → 0⁺`. -/
theorem isBigO_linearRegimeBound_log_inv
    (ℓ₀ : ℕ) {Clin q : ℝ} (hClin : 0 < Clin) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (fun ε : ℝ ↦ (linearRegimeBound ℓ₀ Clin q ε : ℝ)) =O[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ Real.log ε⁻¹) := by
  have hlog_inv_pos : 0 < Real.log (1 / q) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hq₀).2 hq₁)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(ℓ₀ : ℝ) + 1 + (|Real.log Clin| + 1) / Real.log (1 / q), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε ⟨hε_pos, hε_lt⟩
  have hlog_ge_one : 1 ≤ Real.log ε⁻¹ := by
    have hinv : Real.exp 1 < ε⁻¹ := by rwa [lt_inv_comm₀ (Real.exp_pos 1) hε_pos, ← Real.exp_neg]
    have := Real.log_lt_log (Real.exp_pos 1) hinv
    rw [Real.log_exp] at this; exact this.le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith),
    linearRegimeBound_def, Nat.cast_add]
  have hceil := (Nat.ceil_lt_add_one (le_max_left 0 (Real.log (Clin / ε) / Real.log (1 / q)))).le
  have hratio_le : max 0 (Real.log (Clin / ε) / Real.log (1 / q)) ≤
      (|Real.log Clin| + 1) / Real.log (1 / q) * Real.log ε⁻¹ := by
    refine max_le (by positivity) ?_
    rw [div_eq_mul_inv Clin ε, Real.log_mul hClin.ne' (inv_pos.2 hε_pos).ne']
    have hnum : Real.log Clin + Real.log ε⁻¹ ≤ (|Real.log Clin| + 1) * Real.log ε⁻¹ := by
      have := le_abs_self (Real.log Clin); nlinarith [abs_nonneg (Real.log Clin)]
    calc (Real.log Clin + Real.log ε⁻¹) / Real.log (1 / q)
        ≤ ((|Real.log Clin| + 1) * Real.log ε⁻¹) / Real.log (1 / q) :=
          div_le_div_of_nonneg_right hnum hlog_inv_pos.le
      _ = (|Real.log Clin| + 1) / Real.log (1 / q) * Real.log ε⁻¹ := by ring
  nlinarith

end LinearComplexity

section Backtracking

/-- Trial step size after `j` safeguarded geometric backtracking reductions from `μInit` with
factor `γ` and safeguard `μMin`. -/
noncomputable def backtrackStep (μInit γ μMin : ℝ) : ℕ → ℝ
  | 0 => μInit
  | j + 1 => max (backtrackStep μInit γ μMin j / γ) μMin

@[simp]
theorem backtrackStep_zero (μInit γ μMin : ℝ) : backtrackStep μInit γ μMin 0 = μInit := rfl

@[simp]
theorem backtrackStep_succ (μInit γ μMin : ℝ) (j : ℕ) :
    backtrackStep μInit γ μMin (j + 1) = max (backtrackStep μInit γ μMin j / γ) μMin := rfl

/-- Closed form `backtrackStep μInit γ μMin j = max (μInit / γ ^ j) μMin`. -/
theorem backtrackStep_eq_max_div_pow
    {μInit γ μMin : ℝ} (hμMin : 0 ≤ μMin) (hμ : μMin ≤ μInit) (hγ : 1 ≤ γ) (j : ℕ) :
    backtrackStep μInit γ μMin j = max (μInit / γ ^ j) μMin := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  induction j with
  | zero => simp [max_eq_left hμ]
  | succ j ih =>
    rw [backtrackStep_succ, ih, div_eq_mul_inv (max _ _),
      max_mul_of_nonneg _ _ (inv_nonneg.2 hγ_pos.le), ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_div, ← pow_succ, max_assoc, max_eq_right (div_le_self hμMin hγ)]

theorem μMin_le_backtrackStep {μInit γ μMin : ℝ} (hμ : μMin ≤ μInit) (j : ℕ) :
    μMin ≤ backtrackStep μInit γ μMin j := by
  cases j with | zero => exact hμ | succ _ => exact le_max_right _ _

theorem backtrackStep_le_μInit
    {μInit γ μMin : ℝ} (hμMin : 0 ≤ μMin) (hμ : μMin ≤ μInit) (hγ : 1 ≤ γ) (j : ℕ) :
    backtrackStep μInit γ μMin j ≤ μInit := by
  rw [backtrackStep_eq_max_div_pow hμMin hμ hγ]
  exact max_le (div_le_self (le_trans hμMin hμ) (one_le_pow₀ hγ)) hμ

theorem backtrackStep_antitone
    {μInit γ μMin : ℝ} (hμMin : 0 ≤ μMin) (hμ : μMin ≤ μInit) (hγ : 1 ≤ γ) :
    Antitone (backtrackStep μInit γ μMin) := fun i j hij ↦ by
  rw [backtrackStep_eq_max_div_pow hμMin hμ hγ, backtrackStep_eq_max_div_pow hμMin hμ hγ]
  exact max_le_max_right μMin (div_le_div_of_nonneg_left (le_trans hμMin hμ)
    (pow_pos (lt_of_lt_of_le zero_lt_one hγ) i) (pow_le_pow_right₀ hγ hij))

/-- Maximum number of geometric backtracking reductions `⌈log (μInit / μMin) / log γ⌉`. -/
noncomputable def backtrackBound (μInit γ μMin : ℝ) : ℕ :=
  Nat.ceil (Real.log (μInit / μMin) / Real.log γ)

theorem backtrackBound_def (μInit γ μMin : ℝ) :
    backtrackBound μInit γ μMin = Nat.ceil (Real.log (μInit / μMin) / Real.log γ) := rfl

/-- After `backtrackBound μInit γ μMin` reductions, `μInit / γ ^ k ≤ μMin`. -/
theorem div_pow_backtrackBound_le
    {μInit γ μMin : ℝ} (hμInit : 0 < μInit) (hμMin : 0 < μMin) (hγ : 1 < γ) :
    μInit / γ ^ backtrackBound μInit γ μMin ≤ μMin := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hmul : Real.log (μInit / μMin) ≤ (backtrackBound μInit γ μMin : ℝ) * Real.log γ :=
    (div_le_iff₀ (Real.log_pos hγ)).1 (Nat.le_ceil _)
  have hlog_le : Real.log (μInit / γ ^ backtrackBound μInit γ μMin) ≤ Real.log μMin := by
    rw [Real.log_div hμInit.ne' (pow_pos hγ_pos _).ne', Real.log_pow]
    rw [Real.log_div hμInit.ne' hμMin.ne'] at hmul; linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  rwa [Real.exp_log (div_pos hμInit (pow_pos hγ_pos _)), Real.exp_log hμMin] at hexp

/-- At index `backtrackBound μInit γ μMin`, the safeguarded trial step reaches `μMin`. -/
theorem backtrackStep_backtrackBound_eq
    {μInit γ μMin : ℝ} (hμMin : 0 < μMin) (hμ : μMin ≤ μInit) (hγ : 1 < γ) :
    backtrackStep μInit γ μMin (backtrackBound μInit γ μMin) = μMin := by
  rw [backtrackStep_eq_max_div_pow hμMin.le hμ hγ.le]
  exact max_eq_right (div_pow_backtrackBound_le (lt_of_lt_of_le hμMin hμ) hμMin hγ)

/-- Any reduction count `j` whose prior trials stay strictly above `μMin` satisfies
`j ≤ backtrackBound μInit γ μMin`. -/
theorem le_backtrackBound_of_lt_backtrackStep
    {μInit γ μMin : ℝ} {j : ℕ} (hμMin : 0 < μMin) (hμ : μMin ≤ μInit) (hγ : 1 < γ)
    (hrej : ∀ i < j, μMin < backtrackStep μInit γ μMin i) :
    j ≤ backtrackBound μInit γ μMin := by
  by_contra h; push Not at h
  have hlt := hrej (backtrackBound μInit γ μMin) h
  rw [backtrackStep_backtrackBound_eq hμMin hμ hγ] at hlt
  exact lt_irrefl _ hlt

/-- Any reduction count `j` whose prior trials stay strictly above `μMin` has total trial count
`j + 1 ≤ 1 + backtrackBound μInit γ μMin`. -/
theorem add_one_le_one_add_backtrackBound_of_lt_backtrackStep
    {μInit γ μMin : ℝ} {j : ℕ} (hμMin : 0 < μMin) (hμ : μMin ≤ μInit) (hγ : 1 < γ)
    (hrej : ∀ i < j, μMin < backtrackStep μInit γ μMin i) :
    j + 1 ≤ 1 + backtrackBound μInit γ μMin := by
  have := le_backtrackBound_of_lt_backtrackStep hμMin hμ hγ hrej; omega

end Backtracking

/-! ### Section 3: Dolan–Moré Performance Profiles and Solver Efficiency -/

section PointwiseProfile

variable {σ ι : Type*} (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)

/-- Minimum cost achieved on problem `p` among solvers in `S` solving `p` (`0` if none). -/
noncomputable def minSolverCost (p : ι) : ℝ := by
  classical
  exact if h : (S.filter (fun s ↦ solves s p)).Nonempty then
    (S.filter (fun s ↦ solves s p)).inf' h (fun s ↦ cost s p)
  else 0

theorem minSolverCost_def (p : ι) [DecidablePred (fun s ↦ solves s p)]
    (h : (S.filter (fun s ↦ solves s p)).Nonempty) :
    minSolverCost S solves cost p = (S.filter (fun s ↦ solves s p)).inf' h (fun s ↦ cost s p) := by
  unfold minSolverCost
  split_ifs with h'
  · congr 1; ext s; simp
  · exact absurd (by convert h using 1; ext s; simp) h'

/-- `minSolverCost` bounds the cost of every solver `s ∈ S` that solves `p`. -/
theorem minSolverCost_le {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p) :
    minSolverCost S solves cost p ≤ cost s p := by
  classical
  have hmem : s ∈ S.filter (fun s' ↦ solves s' p) := Finset.mem_filter.2 ⟨hs, hsol⟩
  rw [minSolverCost_def S solves cost p ⟨s, hmem⟩]; exact Finset.inf'_le _ hmem

/-- Any uniform lower bound `c` on successful solver costs in `S` bounds `minSolverCost`. -/
theorem le_minSolverCost {p : ι} {c : ℝ} (hex : ∃ s ∈ S, solves s p)
    (hc : ∀ s ∈ S, solves s p → c ≤ cost s p) : c ≤ minSolverCost S solves cost p := by
  classical
  obtain ⟨s, hs, hsol⟩ := hex
  rw [minSolverCost_def S solves cost p ⟨s, Finset.mem_filter.2 ⟨hs, hsol⟩⟩]
  exact (Finset.le_inf'_iff _ _).2 fun s' hs' ↦
    let ⟨hs'S, hs'sol⟩ := Finset.mem_filter.1 hs'; hc s' hs'S hs'sol

/-- Positivity of `minSolverCost` under positive successful solver costs. -/
theorem minSolverCost_pos {p : ι} (hex : ∃ s ∈ S, solves s p)
    (hpos : ∀ s ∈ S, solves s p → 0 < cost s p) : 0 < minSolverCost S solves cost p := by
  classical
  obtain ⟨s, hs, hsol⟩ := hex
  rw [minSolverCost_def S solves cost p ⟨s, Finset.mem_filter.2 ⟨hs, hsol⟩⟩]
  exact (Finset.lt_inf'_iff _).2 fun s' hs' ↦
    let ⟨hs'S, hs'sol⟩ := Finset.mem_filter.1 hs'; hpos s' hs'S hs'sol

/-- Dolan–Moré performance ratio of solver `s` on problem `p` in `WithTop ℝ` (`⊤` on failure). -/
noncomputable def perfRatio (s : σ) (p : ι) : WithTop ℝ := by
  classical
  exact if solves s p then ((cost s p / minSolverCost S solves cost p : ℝ) : WithTop ℝ) else ⊤

theorem perfRatio_of_solves {s : σ} {p : ι} (hsol : solves s p) :
    perfRatio S solves cost s p =
      ((cost s p / minSolverCost S solves cost p : ℝ) : WithTop ℝ) := by
  classical simp [perfRatio, hsol]

/-- On an unsolved problem, `perfRatio` equals `⊤`. -/
theorem perfRatio_eq_top_of_not_solves {s : σ} {p : ι} (hnot : ¬ solves s p) :
    perfRatio S solves cost s p = ⊤ := by classical simp [perfRatio, hnot]

theorem perfRatio_ne_top_of_solves {s : σ} {p : ι} (hsol : solves s p) :
    perfRatio S solves cost s p ≠ ⊤ := by
  rw [perfRatio_of_solves S solves cost hsol]; exact WithTop.coe_ne_top

/-- Every solver `s ∈ S` has performance ratio at least `1` under positive successful costs. -/
theorem one_le_perfRatio {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    (1 : WithTop ℝ) ≤ perfRatio S solves cost s p := by
  by_cases hsol : solves s p
  · rw [perfRatio_of_solves S solves cost hsol]
    exact_mod_cast (one_le_div (minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos)).2
      (minSolverCost_le S solves cost hs hsol)
  · rw [perfRatio_eq_top_of_not_solves S solves cost hsol]; exact le_top

/-- `perfRatio = 1` iff solver `s` solves `p` and attains the minimum solver cost on `p`. -/
theorem perfRatio_eq_one_iff {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    perfRatio S solves cost s p = (1 : WithTop ℝ) ↔
      solves s p ∧ cost s p = minSolverCost S solves cost p := by
  by_cases hsol : solves s p
  · rw [perfRatio_of_solves S solves cost hsol]
    have hm_pos := minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos
    exact ⟨fun h ↦ ⟨hsol, (div_eq_one_iff_eq hm_pos.ne').1 (by exact_mod_cast h)⟩,
      fun ⟨_, hEq⟩ ↦ by exact_mod_cast (div_eq_one_iff_eq hm_pos.ne').2 hEq⟩
  · rw [perfRatio_eq_top_of_not_solves S solves cost hsol]; simp [hsol]

/-- Kimiaei–Neumaier scalar efficiency percentage of solver `s` on problem `p`. -/
noncomputable def solverEfficiency (s : σ) (p : ι) : ℝ := by
  classical
  exact if solves s p then 100 * (minSolverCost S solves cost p / cost s p) else 0

theorem solverEfficiency_of_solves {s : σ} {p : ι} (hsol : solves s p) :
    solverEfficiency S solves cost s p = 100 * (minSolverCost S solves cost p / cost s p) := by
  classical simp [solverEfficiency, hsol]

/-- On an unsolved problem, `solverEfficiency` equals `0`. -/
theorem solverEfficiency_eq_zero_of_not_solves {s : σ} {p : ι} (hnot : ¬ solves s p) :
    solverEfficiency S solves cost s p = 0 := by classical simp [solverEfficiency, hnot]

/-- Nonnegativity of `solverEfficiency` under positive successful costs. -/
theorem solverEfficiency_nonneg {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) : 0 ≤ solverEfficiency S solves cost s p := by
  by_cases hsol : solves s p
  · rw [solverEfficiency_of_solves S solves cost hsol]
    have := minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos
    have := hpos s hs hsol; positivity
  · rw [solverEfficiency_eq_zero_of_not_solves S solves cost hsol]

/-- Upper bound `solverEfficiency ≤ 100` under positive successful costs. -/
theorem solverEfficiency_le_hundred {s : σ} {p : ι} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) : solverEfficiency S solves cost s p ≤ 100 := by
  by_cases hsol : solves s p
  · rw [solverEfficiency_of_solves S solves cost hsol]
    linarith [(div_le_one (hpos s hs hsol)).2 (minSolverCost_le S solves cost hs hsol)]
  · rw [solverEfficiency_eq_zero_of_not_solves S solves cost hsol]; norm_num

/-- Strict positivity of `solverEfficiency` on a solved problem under positive costs. -/
theorem solverEfficiency_pos_of_solves {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) : 0 < solverEfficiency S solves cost s p := by
  rw [solverEfficiency_of_solves S solves cost hsol]
  have := minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos
  have := hpos s hs hsol; positivity

/-- Reciprocal relation `solverEfficiency = 100 / perfRatio` on any solved problem. -/
theorem solverEfficiency_eq_hundred_div_perfRatio {s : σ} {p : ι} (hsol : solves s p) :
    solverEfficiency S solves cost s p =
      100 / (perfRatio S solves cost s p).untop
        (perfRatio_ne_top_of_solves S solves cost hsol) := by
  rw [solverEfficiency_of_solves S solves cost hsol]
  have huntop : (perfRatio S solves cost s p).untop
      (perfRatio_ne_top_of_solves S solves cost hsol) =
      cost s p / minSolverCost S solves cost p :=
    WithTop.coe_inj.1 (by rw [WithTop.coe_untop, perfRatio_of_solves S solves cost hsol])
  rw [huntop, div_eq_mul_inv (100 : ℝ), inv_div, div_eq_mul_inv]

/-- On a solved problem, `solverEfficiency = 100` iff solver `s` achieves the minimum cost. -/
theorem solverEfficiency_eq_hundred_iff_of_solves {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    solverEfficiency S solves cost s p = 100 ↔ cost s p = minSolverCost S solves cost p := by
  rw [solverEfficiency_of_solves S solves cost hsol]
  exact ⟨fun h ↦ ((div_eq_one_iff_eq (hpos s hs hsol).ne').1 (by linarith)).symm,
    fun hEq ↦ by rw [hEq, div_self (minSolverCost_pos S solves cost ⟨s, hs, hsol⟩ hpos).ne',
      mul_one]⟩

/-- On a solved problem, `solverEfficiency < 100` iff `minSolverCost < cost s p`. -/
theorem solverEfficiency_lt_hundred_iff_of_solves {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p)
    (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    solverEfficiency S solves cost s p < 100 ↔ minSolverCost S solves cost p < cost s p := by
  rw [solverEfficiency_of_solves S solves cost hsol]
  exact ⟨fun h ↦ (div_lt_one (hpos s hs hsol)).1 (by linarith),
    fun hlt ↦ by linarith [(div_lt_one (hpos s hs hsol)).2 hlt]⟩

end PointwiseProfile

section AggregateProfile

variable {σ ι : Type*} (S : Finset σ) (P : Finset ι)
  (solves : σ → ι → Prop) (cost : σ → ι → ℝ)

/-- Dolan–Moré performance profile of solver `s` over problem set `P` at factor `τ`. -/
noncomputable def perfProfile (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((P.filter (fun p ↦ perfRatio S solves cost s p ≤ (τ : WithTop ℝ))).card : ℝ) /
    (P.card : ℝ)

theorem perfProfile_def (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ perfRatio S solves cost s p ≤ (τ : WithTop ℝ))] :
    perfProfile S P solves cost s τ =
      ((P.filter (fun p ↦ perfRatio S solves cost s p ≤ (τ : WithTop ℝ))).card : ℝ) /
        (P.card : ℝ) := by unfold perfProfile; congr 3; ext p; simp

/-- The Dolan–Moré performance profile is nonnegative. -/
theorem perfProfile_nonneg (s : σ) (τ : ℝ) : 0 ≤ perfProfile S P solves cost s τ := by
  classical rw [perfProfile_def]; positivity

/-- The Dolan–Moré performance profile is bounded above by `1`. -/
theorem perfProfile_le_one (s : σ) (τ : ℝ) : perfProfile S P solves cost s τ ≤ 1 := by
  classical
  rw [perfProfile_def]
  by_cases hP : P.card = 0
  · simp [hP]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hP)]
    exact_mod_cast Finset.card_filter_le P _

/-- The Dolan–Moré performance profile `τ ↦ perfProfile S P solves cost s τ` is monotone. -/
theorem perfProfile_mono (s : σ) : Monotone (perfProfile S P solves cost s) := by
  classical
  intro τ₁ τ₂ hτ
  rw [perfProfile_def, perfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.subset_iff.2 fun p hp ↦ by
    rcases Finset.mem_filter.1 hp with ⟨hpP, hle⟩
    exact Finset.mem_filter.2 ⟨hpP, le_trans hle (WithTop.coe_le_coe.2 hτ)⟩)

/-- At `τ = 1`, `perfProfile` equals the fraction of problems where `s` attains the minimum cost. -/
theorem perfProfile_one_eq {s : σ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p)
    [DecidablePred (fun p ↦ solves s p ∧ cost s p = minSolverCost S solves cost p)] :
    perfProfile S P solves cost s 1 =
      ((P.filter (fun p ↦ solves s p ∧ cost s p = minSolverCost S solves cost p)).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [perfProfile_def]
  have hfilt : P.filter (fun p ↦ perfRatio S solves cost s p ≤ ((1 : ℝ) : WithTop ℝ)) =
      P.filter (fun p ↦ solves s p ∧ cost s p = minSolverCost S solves cost p) := by
    ext p; simp only [Finset.mem_filter, and_congr_right_iff]; intro hp
    have h1 := one_le_perfRatio S solves cost hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')
    rw [show (perfRatio S solves cost s p ≤ ((1 : ℝ) : WithTop ℝ) ↔
        perfRatio S solves cost s p = (1 : WithTop ℝ)) from ⟨fun h ↦ le_antisymm h h1, le_of_eq⟩,
      perfRatio_eq_one_iff S solves cost hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')]
  rw [hfilt]

/-- On a nonempty `P`, if `perfRatio S solves cost s p ≤ τ` for all `p ∈ P`, then
`perfProfile S P solves cost s τ = 1`. -/
theorem perfProfile_eq_one_of_forall {s : σ} {τ : ℝ} (hP : P.Nonempty)
    (hall : ∀ p ∈ P, perfRatio S solves cost s p ≤ (τ : WithTop ℝ)) :
    perfProfile S P solves cost s τ = 1 := by
  classical
  rw [perfProfile_def, Finset.filter_true_of_mem hall]
  exact div_self (Nat.cast_ne_zero.2 hP.card_pos.ne')

/-- Mean efficiency of solver `s` over problem set `P`. -/
noncomputable def meanEfficiency (s : σ) : ℝ :=
  (∑ p ∈ P, solverEfficiency S solves cost s p) / (P.card : ℝ)

theorem meanEfficiency_def (s : σ) :
    meanEfficiency S P solves cost s =
      (∑ p ∈ P, solverEfficiency S solves cost s p) / (P.card : ℝ) := rfl

/-- Mean efficiency restricts to the subset of problems solved by `s`. -/
theorem meanEfficiency_eq_sum_solved (s : σ) [DecidablePred (solves s)] :
    meanEfficiency S P solves cost s =
      (100 / (P.card : ℝ)) *
        ∑ p ∈ P.filter (solves s), (minSolverCost S solves cost p / cost s p) := by
  rw [meanEfficiency_def]
  have hsum : ∑ p ∈ P, solverEfficiency S solves cost s p =
      ∑ p ∈ P.filter (solves s), 100 * (minSolverCost S solves cost p / cost s p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hsol : solves s p
    · simp [solverEfficiency_of_solves S solves cost hsol, hsol]
    · simp [solverEfficiency_eq_zero_of_not_solves S solves cost hsol, hsol]
  rw [hsum, ← Finset.mul_sum]; ring

/-- Nonnegativity of `meanEfficiency` under positive successful costs. -/
theorem meanEfficiency_nonneg {s : σ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p) :
    0 ≤ meanEfficiency S P solves cost s :=
  div_nonneg (Finset.sum_nonneg fun p hp ↦
    solverEfficiency_nonneg S solves cost hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol'))
    (Nat.cast_nonneg _)

/-- Upper bound `meanEfficiency ≤ 100` under positive successful costs. -/
theorem meanEfficiency_le_hundred {s : σ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p) :
    meanEfficiency S P solves cost s ≤ 100 := by
  rw [meanEfficiency_def]
  by_cases hP : P.card = 0
  · simp [hP]
  · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hP)]
    calc ∑ p ∈ P, solverEfficiency S solves cost s p
        ≤ ∑ _p ∈ P, (100 : ℝ) := Finset.sum_le_sum fun p hp ↦
          solverEfficiency_le_hundred S solves cost hs (fun s' hs' hsol' ↦ hpos s' hs' p hp hsol')
      _ = 100 * (P.card : ℝ) := by simp [mul_comm]

end AggregateProfile

/-! ### Concrete `Fin 2 × Fin 2` Witness for Profiles and Efficiency -/

section ProfileWitness

/-- Two-solver, two-problem solve relation: solver `0` solves both; solver `1` solves only `0`. -/
def sampleSolves (s p : Fin 2) : Prop := s = 0 ∨ p = 0

/-- Positive cost table on `Fin 2 × Fin 2`: costs `4, 2` on problem `0`, and `5` on problem `1`. -/
def sampleCost (s p : Fin 2) : ℝ := if p = 0 then (if s = 0 then 4 else 2) else 5

/-- Positivity witness confirming `sampleCost` satisfies the positive-cost guard everywhere. -/
theorem sampleCost_pos (s p : Fin 2) : 0 < sampleCost s p := by
  fin_cases s <;> fin_cases p <;> norm_num [sampleCost]

private lemma minSolverCost_sample_zero :
    minSolverCost (Finset.univ : Finset (Fin 2)) sampleSolves sampleCost 0 = 2 := by
  refine le_antisymm ?_ (le_minSolverCost _ _ _ ⟨1, Finset.mem_univ _, Or.inr rfl⟩ fun s _ _ ↦ by
    fin_cases s <;> norm_num [sampleCost])
  simpa [sampleCost] using minSolverCost_le (Finset.univ : Finset (Fin 2))
    sampleSolves sampleCost (s := (1 : Fin 2)) (p := (0 : Fin 2)) (Finset.mem_univ _) (Or.inr rfl)

private lemma minSolverCost_sample_one :
    minSolverCost (Finset.univ : Finset (Fin 2)) sampleSolves sampleCost 1 = 5 := by
  refine le_antisymm ?_ (le_minSolverCost _ _ _ ⟨0, Finset.mem_univ _, Or.inl rfl⟩ fun s _ _ ↦ by
    fin_cases s <;> norm_num [sampleCost])
  simpa [sampleCost] using minSolverCost_le (Finset.univ : Finset (Fin 2))
    sampleSolves sampleCost (s := (0 : Fin 2)) (p := (1 : Fin 2)) (Finset.mem_univ _) (Or.inl rfl)

/-- Exact Dolan–Moré performance profile values on the `Fin 2 × Fin 2` witness where solver `1`
fails problem `1` (keeping its performance profile strictly below `1` even at `τ = 2`). -/
theorem perfProfile_fin2_witness :
    perfProfile Finset.univ Finset.univ sampleSolves sampleCost 0 1 = 1 / 2 ∧
    perfProfile Finset.univ Finset.univ sampleSolves sampleCost 0 2 = 1 ∧
    perfProfile Finset.univ Finset.univ sampleSolves sampleCost 1 1 = 1 / 2 ∧
    perfProfile Finset.univ Finset.univ sampleSolves sampleCost 1 2 = 1 / 2 := by
  classical
  have hr00 : perfRatio Finset.univ sampleSolves sampleCost 0 0 = ((2 : ℝ) : WithTop ℝ) := by
    rw [perfRatio_of_solves _ _ _ (show sampleSolves 0 0 from Or.inl rfl),
      minSolverCost_sample_zero]; norm_num [sampleCost]
  have hr01 : perfRatio Finset.univ sampleSolves sampleCost 0 1 = ((1 : ℝ) : WithTop ℝ) := by
    rw [perfRatio_of_solves _ _ _ (show sampleSolves 0 1 from Or.inl rfl),
      minSolverCost_sample_one]; norm_num [sampleCost]
  have hr10 : perfRatio Finset.univ sampleSolves sampleCost 1 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [perfRatio_of_solves _ _ _ (show sampleSolves 1 0 from Or.inr rfl),
      minSolverCost_sample_zero]; norm_num [sampleCost]
  have hr11 : perfRatio Finset.univ sampleSolves sampleCost 1 1 = ⊤ :=
    perfRatio_eq_top_of_not_solves _ _ _ (by simp [sampleSolves])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [perfProfile_def, show (Finset.univ : Finset (Fin 2)).filter
        (fun p ↦ perfRatio Finset.univ sampleSolves sampleCost 0 p ≤ ((1 : ℝ) : WithTop ℝ)) =
        {1} by ext p; fin_cases p <;> simp [hr00, hr01]]; norm_num
  · refine perfProfile_eq_one_of_forall _ _ _ _ Finset.univ_nonempty fun p _ ↦ ?_
    fin_cases p <;> simp [hr00, hr01]
  · rw [perfProfile_def, show (Finset.univ : Finset (Fin 2)).filter
        (fun p ↦ perfRatio Finset.univ sampleSolves sampleCost 1 p ≤ ((1 : ℝ) : WithTop ℝ)) =
        {0} by ext p; fin_cases p <;> simp [hr10, hr11]]; norm_num
  · rw [perfProfile_def, show (Finset.univ : Finset (Fin 2)).filter
        (fun p ↦ perfRatio Finset.univ sampleSolves sampleCost 1 p ≤ ((2 : ℝ) : WithTop ℝ)) =
        {0} by ext p; fin_cases p <;> simp [hr10, hr11]]; norm_num

/-- Exact Kimiaei–Neumaier mean efficiency values on the `Fin 2 × Fin 2` witness (`75` and `50`). -/
theorem meanEfficiency_fin2_witness :
    meanEfficiency Finset.univ Finset.univ sampleSolves sampleCost 0 = 75 ∧
    meanEfficiency Finset.univ Finset.univ sampleSolves sampleCost 1 = 50 := by
  have he00 : solverEfficiency Finset.univ sampleSolves sampleCost 0 0 = 50 := by
    rw [solverEfficiency_of_solves _ _ _ (show sampleSolves 0 0 from Or.inl rfl),
      minSolverCost_sample_zero]; norm_num [sampleCost]
  have he01 : solverEfficiency Finset.univ sampleSolves sampleCost 0 1 = 100 := by
    rw [solverEfficiency_of_solves _ _ _ (show sampleSolves 0 1 from Or.inl rfl),
      minSolverCost_sample_one]; norm_num [sampleCost]
  have he10 : solverEfficiency Finset.univ sampleSolves sampleCost 1 0 = 100 := by
    rw [solverEfficiency_of_solves _ _ _ (show sampleSolves 1 0 from Or.inr rfl),
      minSolverCost_sample_zero]; norm_num [sampleCost]
  have he11 : solverEfficiency Finset.univ sampleSolves sampleCost 1 1 = 0 :=
    solverEfficiency_eq_zero_of_not_solves _ _ _ (by simp [sampleSolves])
  exact ⟨by rw [meanEfficiency_def, Fin.sum_univ_two, he00, he01]; norm_num,
    by rw [meanEfficiency_def, Fin.sum_univ_two, he10, he11]; norm_num⟩

end ProfileWitness

end MonotoneEquation
