module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Martingale.ContractionDrift
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Conditional Azuma–Hoeffding Bounds and Piecewise Exponential Queue Drift

Reusable conditional exponential-moment and Lyapunov drift tools for discrete-time adapted
processes and queueing stability:

1. Conditional Hoeffding and multi-step `Finset.Ico` conditional Azuma–Hoeffding MGF bounds
   (interval, centered, upper-drift, event-localized, and two-sided martingale difference forms).
2. Quadratic-to-linear conditional drift reductions via AM–GM and conditional Jensen.
3. Piecewise exponential queue drift recurrences, `τ`-strided contraction unrolling, and Jensen
   MGF-to-expectation bounds.
4. Discrete harmonic and inverse-square-root sum bounds on `Finset.Icc 1 T`.
5. Non-vacuity and sharpness witnesses on fair-coin `Bool` and at `ρ = 1`.

## Main declarations

* `ProbabilityTheory.condExp_exp_mul_le_of_mem_Icc`,
  `ProbabilityTheory.condExp_exp_mul_le_of_abs_le`,
  `ProbabilityTheory.condExp_exp_mul_le_of_condExp_le_of_abs_le`,
  `ProbabilityTheory.condExp_indicator_exp_mul_sum_Ico_le`,
  `ProbabilityTheory.condExp_exp_mul_sum_Ico_le_on_event`,
  `ProbabilityTheory.condExp_exp_mul_sum_Ico_le_of_condExp_le`,
  `ProbabilityTheory.condExp_exp_mul_sum_Ico_le_of_martingale_diff`
* `ProbabilityTheory.sub_le_sq_sub_sq_div_two_mul`,
  `ProbabilityTheory.condExp_le_sub_of_condExp_sq_le_sq`,
  `ProbabilityTheory.condExp_sub_le_of_condExp_sq_le_sq`,
  `ProbabilityTheory.condExp_le_sub_of_condExp_sq_le_sq_of_nonneg`
* `ProbabilityTheory.condExp_exp_mul_le_mul_exp_of_condExp_exp_sub_le`,
  `ProbabilityTheory.integral_exp_queue_step_le_of_condExp_le`,
  `ProbabilityTheory.integral_exp_queue_step_le`,
  `ProbabilityTheory.integral_exp_queue_unroll_le_of_le`,
  `ProbabilityTheory.integral_exp_queue_unroll_le`,
  `ProbabilityTheory.integral_queue_le_of_integral_exp_le`,
  `ProbabilityTheory.integral_queue_le_of_exp_drift_bound`
* `ProbabilityTheory.sqrt_le_sum_inv_sqrt_Icc`,
  `ProbabilityTheory.sum_inv_sqrt_Icc_le_two_mul_sub_sqrt`,
  `ProbabilityTheory.sum_inv_sqrt_Icc_le_two_mul_sqrt`,
  `ProbabilityTheory.sum_inv_Icc_le_one_add_log`,
  `ProbabilityTheory.sum_sqrt_Icc_le`
* `ProbabilityTheory.exists_nontrivial_condExp_exp_mul_witness`,
  `ProbabilityTheory.exists_nontrivial_exp_queue_drift_witness`,
  `ProbabilityTheory.not_bddAbove_of_unit_drift`

## References

* Liwei Zhang, Yule Zhang, Jia Wu, Xiantao Xiao, *Solving Stochastic Optimization with
  Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm*,
  arXiv:2106.11577 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Conditional Hoeffding and multi-step Conditional Azuma–Hoeffding MGF bounds -/

section ConditionalHoeffdingAzuma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma chord_eval_le_exp_add_sq {a b y : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b) (r : ℝ) :
    (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
        (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y ≤
      Real.exp (r * y + r ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hchord := TauCeti.Probability.chord_le_exp (sub_nonpos.mpr hy.1) (sub_nonneg.mpr hy.2)
    (sub_lt_sub_right hab y) r
  rw [show (b - y) - (a - y) = b - a by ring] at hchord
  rw [show ((‖b - a‖₊ / 2) ^ 2 : ℝ) * r ^ 2 / 2 = r ^ 2 * (b - a) ^ 2 / 8 by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos hba]; ring] at hchord
  have h1 : Real.exp (r * y) * Real.exp (r * (a - y)) = Real.exp (r * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (r * y) * Real.exp (r * (b - y)) = Real.exp (r * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
      (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y =
      Real.exp (r * y) *
        (((b - y) * Real.exp (r * (a - y)) - (a - y) * Real.exp (r * (b - y))) / (b - a)) := by
    rw [← h1, ← h2]; field_simp [hba.ne']; ring
  rw [hfac, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hchord (Real.exp_pos _).le

/-- **Conditional Hoeffding's lemma on an arbitrary interval `[a, b]`**: for `m ≤ mΩ`, an
integrable `D` taking values in `[a, b]` a.e. (`a ≤ b`), and any `r : ℝ`,
`P[exp (r * D) | m] ≤ᵐ[P] fun ω ↦ exp (r * P[D | m] ω + r ^ 2 * (b - a) ^ 2 / 8)`. -/
theorem condExp_exp_mul_le_of_mem_Icc [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {D : Ω → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hD_int : Integrable D P) (hbound : ∀ᵐ ω ∂P, D ω ∈ Set.Icc a b) (r : ℝ) :
    P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (r * P[D | m] ω + r ^ 2 * (b - a) ^ 2 / 8) := by
  have hint := integrable_exp_mul_of_mem_Icc hD_int.aemeasurable hbound (t := r)
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hDa : D =ᵐ[P] fun _ ↦ a := hbound.mono fun _ hω ↦ le_antisymm hω.2 hω.1
    have hmean : P[D | m] =ᵐ[P] fun _ ↦ a :=
      (condExp_congr_ae hDa).trans (by rw [condExp_const hm])
    have hexp : (fun ω ↦ Real.exp (r * D ω)) =ᵐ[P] fun _ ↦ Real.exp (r * a) :=
      hDa.mono fun _ hω ↦ by simp [hω]
    filter_upwards [(condExp_congr_ae hexp).trans (by rw [condExp_const hm]), hmean] with ω h1 h2
    simp [h1, h2]
  · have hlo : (fun _ ↦ a) ≤ᵐ[P] P[D | m] := by
      simpa [condExp_const hm] using
        condExp_mono (m := m) (integrable_const a) hD_int (hbound.mono fun _ hω ↦ hω.1)
    have hhi : P[D | m] ≤ᵐ[P] fun _ ↦ b := by
      simpa [condExp_const hm] using
        condExp_mono (m := m) hD_int (integrable_const b) (hbound.mono fun _ hω ↦ hω.2)
    let c₀ : ℝ := (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a)
    let c₁ : ℝ := (Real.exp (r * b) - Real.exp (r * a)) / (b - a)
    have h1 := condExp_mono (m := m) hint ((integrable_const c₀).add (hD_int.const_mul c₁))
      (hbound.mono fun ω hω ↦ Real.exp_mul_le_add_mul hab_lt hω r)
    have h2 := condExp_add (integrable_const c₀) (hD_int.const_mul c₁) m
    rw [condExp_const hm] at h2
    filter_upwards [h1, h2, condExp_smul (m := m) (μ := P) c₁ D, hlo, hhi] with ω h1 h2 h3 hlo hhi
    have h3' : P[fun x ↦ c₁ * D x | m] ω = c₁ * P[D | m] ω := h3
    exact (h1.trans_eq (by rw [h2, Pi.add_apply, h3'])).trans
      (chord_eval_le_exp_add_sq hab_lt ⟨hlo, hhi⟩ r)

/-- **Centered conditional Hoeffding bound**: for `m ≤ mΩ`, `0 ≤ c`, `Integrable D P`,
`∀ᵐ ω ∂P, |D ω| ≤ c`, `P[D | m] =ᵐ[P] 0`, and any `r : ℝ`,
`P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * c ^ 2 / 2)`. -/
theorem condExp_exp_mul_le_of_abs_le [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {D : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hD_int : Integrable D P)
    (hbound : ∀ᵐ ω ∂P, |D ω| ≤ c) (hmean : P[D | m] =ᵐ[P] 0) (r : ℝ) :
    P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * c ^ 2 / 2) := by
  filter_upwards [condExp_exp_mul_le_of_mem_Icc hm (by linarith) hD_int
    (hbound.mono fun _ hω ↦ abs_le.mp hω) r, hmean] with ω h1 h2
  refine h1.trans_eq ?_; rw [h2, Pi.zero_apply]; congr 1; ring

/-- **Upper-drift conditional Hoeffding bound**: for `m ≤ mΩ`, `0 ≤ c`, `0 ≤ r`, `Integrable D P`,
`∀ᵐ ω ∂P, |D ω| ≤ c`, and `P[D | m] ≤ᵐ[P] fun _ ↦ μ`,
`P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (r * μ + r ^ 2 * c ^ 2 / 2)`. -/
theorem condExp_exp_mul_le_of_condExp_le_of_abs_le [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {D : Ω → ℝ} {μ c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hD_int : Integrable D P)
    (hbound : ∀ᵐ ω ∂P, |D ω| ≤ c) (hdrift : P[D | m] ≤ᵐ[P] fun _ ↦ μ) :
    P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (r * μ + r ^ 2 * c ^ 2 / 2) := by
  filter_upwards [condExp_exp_mul_le_of_mem_Icc hm (by linarith) hD_int
    (hbound.mono fun _ hω ↦ abs_le.mp hω) r, hdrift] with ω h1 h2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h2 hr,
    show r ^ 2 * (c - -c) ^ 2 / 8 = r ^ 2 * c ^ 2 / 2 by ring]

/-- **Event-localized indicator form of multi-step Conditional Azuma–Hoeffding**: on an
`ℱ t`-measurable event `A`, if increments `D k` (`k ∈ Finset.Ico t (t + τ)`) are
`ℱ (k + 1)`-measurable, integrable, bounded by `c k ≥ 0` on `A`, and satisfy conditional drift
`P[D k | ℱ k] ≤ μ k` on `A`, then for every `r ≥ 0`,
`P[A.indicator (fun ω ↦ exp (r * ∑ k ∈ Ico t (t + τ), D k ω)) | ℱ t]` is a.e. bounded by
`A.indicator (fun _ ↦ exp (r * ∑ μ k + (r ^ 2 / 2) * ∑ c k ^ 2))`. -/
theorem condExp_indicator_exp_mul_sum_Ico_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {μ c : ℕ → ℝ} {A : Set Ω} {r : ℝ}
    (hr : 0 ≤ r) (t τ : ℕ) (hA : MeasurableSet[ℱ t] A)
    (hc : ∀ k ∈ Finset.Ico t (t + τ), 0 ≤ c k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k ∈ Finset.Ico t (t + τ), Integrable (D k) P)
    (hD_bdd : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, ω ∈ A → |D k ω| ≤ c k)
    (hD_drift : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, ω ∈ A → P[D k | ℱ k] ω ≤ μ k) :
    P[A.indicator (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω)) | ℱ t] ≤ᵐ[P]
      A.indicator (fun _ ↦ Real.exp (r * (∑ k ∈ Finset.Ico t (t + τ), μ k) +
        (r ^ 2 / 2) * ∑ k ∈ Finset.Ico t (t + τ), c k ^ 2)) := by
  induction τ with
  | zero =>
    have hconst : P[A.indicator (fun _ : Ω ↦ (1 : ℝ)) | ℱ t] = A.indicator (fun _ ↦ (1 : ℝ)) :=
      condExp_of_stronglyMeasurable (ℱ.le t) (stronglyMeasurable_const.indicator hA)
        ((integrable_const (1 : ℝ)).indicator (ℱ.le t A hA))
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, hconst]
    exact EventuallyLE.rfl
  | succ τ ih =>
    have hsub : ∀ k ∈ Finset.Ico t (t + τ), k ∈ Finset.Ico t (t + (τ + 1)) := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk ⊢; omega
    have hlast : t + τ ∈ Finset.Ico t (t + (τ + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsucc : t + (τ + 1) = (t + τ) + 1 := by omega
    have hIH := ih (fun k hk ↦ hc k (hsub k hk)) (fun k hk ↦ hD_meas k (hsub k hk))
      (fun k hk ↦ hD_int k (hsub k hk)) (fun k hk ↦ hD_bdd k (hsub k hk))
      (fun k hk ↦ hD_drift k (hsub k hk))
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico t (t + τ), D k ω
    let I_prev : Ω → ℝ := A.indicator (fun ω ↦ Real.exp (r * S ω))
    let X : Ω → ℝ := A.indicator (D (t + τ))
    have hA_cur : MeasurableSet[ℱ (t + τ)] A := ℱ.mono (Nat.le_add_right t τ) A hA
    have hI_meas : StronglyMeasurable[ℱ (t + τ)] I_prev :=
      (Real.continuous_exp.comp_stronglyMeasurable ((Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hD_meas k (hsub k hk)).mono (ℱ.mono (by rw [Finset.mem_Ico] at hk; omega))).const_mul
          r)).indicator hA_cur
    have hI_bdd : ∀ᵐ ω ∂P, ‖I_prev ω‖ ≤ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), c k) := by
      filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr
        fun k hk ↦ hD_bdd k (hsub k hk)] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [I_prev, Set.indicator_of_mem hωA, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hS_le : |S ω| ≤ ∑ k ∈ Finset.Ico t (t + τ), c k :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ hω k hk hωA)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hS_le) hr)
      · simp only [I_prev, Set.indicator_of_notMem hωA, norm_zero]; exact (Real.exp_pos _).le
    have hI_int : Integrable I_prev P :=
      Integrable.of_bound (hI_meas.mono (ℱ.le (t + τ))).aestronglyMeasurable _ hI_bdd
    have hX_bdd : ∀ᵐ ω ∂P, |X ω| ≤ c (t + τ) := (hD_bdd (t + τ) hlast).mono fun ω hω ↦ by
      by_cases hωA : ω ∈ A
      · simpa [X, Set.indicator_of_mem hωA] using hω hωA
      · simp [X, Set.indicator_of_notMem hωA, hc (t + τ) hlast]
    have hX_int : Integrable X P := (hD_int (t + τ) hlast).indicator (ℱ.le t A hA)
    have hexpX_bdd : ∀ᵐ ω ∂P, ‖Real.exp (r * X ω)‖ ≤ Real.exp (r * c (t + τ)) :=
      hX_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hω) hr)
    have hexpX_int : Integrable (fun ω ↦ Real.exp (r * X ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.const_mul r))
        _ hexpX_bdd
    have hprod_eq : A.indicator (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + (τ + 1)), D k ω)) =
        I_prev * fun ω ↦ Real.exp (r * X ω) := by
      ext ω; by_cases hωA : ω ∈ A
      · simp [I_prev, X, Set.indicator_of_mem hωA, hsucc,
          Finset.sum_Ico_succ_top (Nat.le_add_right t τ), S, mul_add, Real.exp_add]
      · simp [I_prev, Set.indicator_of_notMem hωA]
    have hprod_int : Integrable (I_prev * fun ω ↦ Real.exp (r * X ω)) P :=
      Integrable.of_bound
        ((hI_meas.mono (ℱ.le (t + τ))).aestronglyMeasurable.mul hexpX_int.aestronglyMeasurable) _
        (by filter_upwards [hI_bdd, hexpX_bdd] with ω h1 h2
            rw [Pi.mul_apply, norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le)
    let κ : ℝ := Real.exp (r * μ (t + τ) + r ^ 2 * c (t + τ) ^ 2 / 2)
    have hstep_ce : P[I_prev * fun ω ↦ Real.exp (r * X ω) | ℱ (t + τ)] ≤ᵐ[P] κ • I_prev := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hI_meas hprod_int hexpX_int,
        condExp_exp_mul_le_of_mem_Icc (ℱ.le (t + τ)) (by linarith [hc (t + τ) hlast]) hX_int
          (hX_bdd.mono fun _ hω ↦ abs_le.mp hω) r,
        condExp_indicator (hD_int (t + τ) hlast) hA_cur, hD_drift (t + τ) hlast] with ω h1 h2 h3 h4
      rw [h1, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hωA : ω ∈ A
      · have hce_le : P[fun ω' ↦ Real.exp (r * X ω') | ℱ (t + τ)] ω ≤ κ := by
          refine h2.trans (Real.exp_le_exp.mpr ?_)
          have hdrift_ω : P[X | ℱ (t + τ)] ω ≤ μ (t + τ) := by
            rw [h3, Set.indicator_of_mem hωA]; exact h4 hωA
          linarith [mul_le_mul_of_nonneg_left hdrift_ω hr,
            show r ^ 2 * (c (t + τ) - -c (t + τ)) ^ 2 / 8 = r ^ 2 * c (t + τ) ^ 2 / 2 by ring]
        simpa [I_prev, Set.indicator_of_mem hωA, mul_comm] using
          mul_le_mul_of_nonneg_left hce_le (Real.exp_pos (r * S ω)).le
      · simp [I_prev, Set.indicator_of_notMem hωA]
    have htower : P[I_prev * fun ω ↦ Real.exp (r * X ω) | ℱ t] =ᵐ[P]
        P[P[I_prev * fun ω ↦ Real.exp (r * X ω) | ℱ (t + τ)] | ℱ t] :=
      (condExp_condExp_of_le (ℱ.mono (Nat.le_add_right t τ)) (ℱ.le (t + τ))).symm
    rw [hprod_eq]
    filter_upwards [htower,
      condExp_mono (m := ℱ t) integrable_condExp (hI_int.const_mul κ) hstep_ce,
      condExp_smul (m := ℱ t) (μ := P) κ I_prev, hIH] with ω h1 h2 h3 h4
    have hle : P[I_prev * fun ω ↦ Real.exp (r * X ω) | ℱ t] ω ≤
        κ * A.indicator (fun _ ↦ Real.exp (r * (∑ k ∈ Finset.Ico t (t + τ), μ k) +
          (r ^ 2 / 2) * ∑ k ∈ Finset.Ico t (t + τ), c k ^ 2)) ω :=
      (h1.trans_le h2).trans
        ((le_of_eq h3).trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le))
    refine hle.trans_eq ?_
    by_cases hωA : ω ∈ A
    · simp only [Set.indicator_of_mem hωA, κ, ← Real.exp_add]; congr 1
      rw [hsucc, Finset.sum_Ico_succ_top (Nat.le_add_right t τ),
        Finset.sum_Ico_succ_top (Nat.le_add_right t τ)]; ring
    · simp [Set.indicator_of_notMem hωA]

/-- **Event-localized a.e. form of multi-step Conditional Azuma–Hoeffding**: under the hypotheses
of `condExp_indicator_exp_mul_sum_Ico_le` together with integrability of the full exponential,
the conditional MGF bound holds almost everywhere on `A`. -/
theorem condExp_exp_mul_sum_Ico_le_on_event [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {μ c : ℕ → ℝ} {A : Set Ω} {r : ℝ}
    (hr : 0 ≤ r) (t τ : ℕ) (hA : MeasurableSet[ℱ t] A)
    (hc : ∀ k ∈ Finset.Ico t (t + τ), 0 ≤ c k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_int : ∀ k ∈ Finset.Ico t (t + τ), Integrable (D k) P)
    (hD_bdd : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, ω ∈ A → |D k ω| ≤ c k)
    (hD_drift : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, ω ∈ A → P[D k | ℱ k] ω ≤ μ k)
    (hexp_int : Integrable (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω)) P) :
    ∀ᵐ ω ∂P, ω ∈ A →
      P[fun ω' ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω') | ℱ t] ω ≤
        Real.exp (r * (∑ k ∈ Finset.Ico t (t + τ), μ k) +
          (r ^ 2 / 2) * ∑ k ∈ Finset.Ico t (t + τ), c k ^ 2) := by
  filter_upwards [condExp_indicator_exp_mul_sum_Ico_le hr t τ hA hc hD_meas hD_int hD_bdd hD_drift,
    condExp_indicator hexp_int hA] with ω h1 h2 hωA
  rwa [h2, Set.indicator_of_mem hωA, Set.indicator_of_mem hωA] at h1

/-- **Multi-step Conditional Azuma–Hoeffding MGF bound** on `Finset.Ico t (t + τ)` for bounded
adapted increments with deterministic conditional drift upper bounds `μ k` and `r ≥ 0`. -/
theorem condExp_exp_mul_sum_Ico_le_of_condExp_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {μ c : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (t τ : ℕ)
    (hc : ∀ k ∈ Finset.Ico t (t + τ), 0 ≤ c k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_bdd : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, |D k ω| ≤ c k)
    (hD_drift : ∀ k ∈ Finset.Ico t (t + τ), P[D k | ℱ k] ≤ᵐ[P] fun _ ↦ μ k) :
    P[fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω) | ℱ t] ≤ᵐ[P]
      fun _ ↦ Real.exp (r * (∑ k ∈ Finset.Ico t (t + τ), μ k) +
        (r ^ 2 / 2) * ∑ k ∈ Finset.Ico t (t + τ), c k ^ 2) := by
  have hD_int : ∀ k ∈ Finset.Ico t (t + τ), Integrable (D k) P := fun k hk ↦
    Integrable.of_bound ((hD_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable (c k)
      ((hD_bdd k hk).mono fun _ hω ↦ by simpa [Real.norm_eq_abs] using hω)
  simpa only [Set.indicator_univ] using
    condExp_indicator_exp_mul_sum_Ico_le (A := Set.univ) hr t τ MeasurableSet.univ hc
      hD_meas hD_int (fun k hk ↦ (hD_bdd k hk).mono fun _ hω _ ↦ hω)
      (fun k hk ↦ (hD_drift k hk).mono fun _ hω _ ↦ hω)

/-- **Two-sided multi-step Conditional Azuma–Hoeffding MGF bound** on `Finset.Ico t (t + τ)` for
bounded martingale difference sequences (`P[D k | ℱ k] =ᵐ[P] 0`) and arbitrary `r : ℝ`. -/
theorem condExp_exp_mul_sum_Ico_le_of_martingale_diff [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ} {c : ℕ → ℝ} (r : ℝ) (t τ : ℕ)
    (hc : ∀ k ∈ Finset.Ico t (t + τ), 0 ≤ c k)
    (hD_meas : ∀ k ∈ Finset.Ico t (t + τ), StronglyMeasurable[ℱ (k + 1)] (D k))
    (hD_bdd : ∀ k ∈ Finset.Ico t (t + τ), ∀ᵐ ω ∂P, |D k ω| ≤ c k)
    (hD_mart : ∀ k ∈ Finset.Ico t (t + τ), P[D k | ℱ k] =ᵐ[P] 0) :
    P[fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω) | ℱ t] ≤ᵐ[P]
      fun _ ↦ Real.exp ((r ^ 2 / 2) * ∑ k ∈ Finset.Ico t (t + τ), c k ^ 2) := by
  by_cases hr : 0 ≤ r
  · simpa only [Finset.sum_const_zero, mul_zero, zero_add] using
      condExp_exp_mul_sum_Ico_le_of_condExp_le (μ := fun _ ↦ 0) hr t τ hc hD_meas hD_bdd
        (fun k hk ↦ (hD_mart k hk).le)
  · have h := condExp_exp_mul_sum_Ico_le_of_condExp_le (μ := fun _ ↦ 0) (r := -r) (by linarith)
      t τ hc (fun k hk ↦ (hD_meas k hk).neg)
      (fun k hk ↦ (hD_bdd k hk).mono fun _ hω ↦ by simpa [Pi.neg_apply, abs_neg] using hω)
      (fun k hk ↦ by
        filter_upwards [condExp_neg (D k) (ℱ k), hD_mart k hk] with ω h1 h2; simp [h1, h2])
    rw [show (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.Ico t (t + τ), D k ω)) =
      fun ω ↦ Real.exp (-r * ∑ k ∈ Finset.Ico t (t + τ), (-D k) ω) by
        ext ω; simp [Finset.sum_neg_distrib]]
    filter_upwards [h] with ω hω
    simpa only [Finset.sum_const_zero, mul_zero, zero_add, neg_sq] using hω

end ConditionalHoeffdingAzuma

/-! ### Quadratic-to-linear conditional drift reductions -/

section QuadraticToLinearDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pointwise quadratic-to-linear reduction: for `0 < q` and any `q' : ℝ`,
`q' - q ≤ (q' ^ 2 - q ^ 2) / (2 * q)`. -/
theorem sub_le_sq_sub_sq_div_two_mul {q q' : ℝ} (hq : 0 < q) :
    q' - q ≤ (q' ^ 2 - q ^ 2) / (2 * q) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (q' - q)]

/-- **Quadratic-to-linear conditional drift reduction (expectation form)**: if `Q₀` is
`m`-measurable and strictly positive on an `m`-measurable event `A`, `Q₁` and `Q₁ ^ 2` are
integrable, and `P[Q₁ ^ 2 | m] ≤ Q₀ ^ 2 - 2 * η * Q₀` a.e. on `A`, then
`P[Q₁ | m] ≤ Q₀ - η` a.e. on `A`. -/
theorem condExp_le_sub_of_condExp_sq_le_sq [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {Q₀ Q₁ : Ω → ℝ} {A : Set Ω} {η : ℝ}
    (hQ0_meas : StronglyMeasurable[m] Q₀) (hQ1_int : Integrable Q₁ P)
    (hQ1_sq_int : Integrable (fun ω ↦ Q₁ ω ^ 2) P) (hA : MeasurableSet[m] A)
    (hQ0_pos : ∀ ω ∈ A, 0 < Q₀ ω)
    (hdrift : ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Q₁ ω' ^ 2 | m] ω ≤ Q₀ ω ^ 2 - 2 * η * Q₀ ω) :
    ∀ᵐ ω ∂P, ω ∈ A → P[Q₁ | m] ω ≤ Q₀ ω - η := by
  let An : ℕ → Set Ω := fun n ↦
    A ∩ {ω | ((n : ℝ) + 1)⁻¹ ≤ Q₀ ω ∧ Q₀ ω ≤ (n : ℝ) + 1}
  have hAn_meas : ∀ n, MeasurableSet[m] (An n) := fun n ↦
    hA.inter ((measurableSet_le measurable_const hQ0_meas.measurable).inter
      (measurableSet_le hQ0_meas.measurable measurable_const))
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ An n → P[Q₁ | m] ω ≤ Q₀ ω - η := fun n ↦ by
    let w : Ω → ℝ := (An n).indicator (fun ω ↦ 1 / (2 * Q₀ ω))
    let qhalf : Ω → ℝ := (An n).indicator (fun ω ↦ Q₀ ω / 2)
    have hw_meas : StronglyMeasurable[m] w :=
      (stronglyMeasurable_const.div (hQ0_meas.const_mul 2)).indicator (hAn_meas n)
    have hqhalf_meas : StronglyMeasurable[m] qhalf :=
      (hQ0_meas.mul_const (2 : ℝ)⁻¹).indicator (hAn_meas n)
    have hw_sq_int : Integrable (w * fun ω ↦ Q₁ ω ^ 2) P :=
      (hQ1_sq_int.const_mul (((n : ℝ) + 1) / 2)).mono'
        ((hw_meas.mono hm).aestronglyMeasurable.mul hQ1_sq_int.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases hω : ω ∈ An n
          · have hpos := hQ0_pos ω hω.1
            simp only [w, Set.indicator_of_mem hω,
              Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Q₀ ω))]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left hω.2.1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
            rw [mul_inv_cancel₀ (by positivity)] at this; linarith
          · simp only [w, Set.indicator_of_notMem hω, norm_zero]; positivity)
    have hqhalf_int : Integrable qhalf P :=
      Integrable.of_bound (hqhalf_meas.mono hm).aestronglyMeasurable (((n : ℝ) + 1) / 2)
        (ae_of_all _ fun ω ↦ by
          by_cases hω : ω ∈ An n
          · simp only [qhalf, Set.indicator_of_mem hω,
              Real.norm_of_nonneg (by linarith [hQ0_pos ω hω.1] : 0 ≤ Q₀ ω / 2)]; linarith [hω.2.2]
          · simp only [qhalf, Set.indicator_of_notMem hω, norm_zero]; positivity)
    have hpt : (An n).indicator Q₁ ≤ᵐ[P] qhalf + w * fun ω ↦ Q₁ ω ^ 2 :=
      ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ An n
        · simp only [qhalf, w, Pi.add_apply, Pi.mul_apply, Set.indicator_of_mem hω]
          have hq := hQ0_pos ω hω.1
          have heq : Q₀ ω / 2 + 1 / (2 * Q₀ ω) * Q₁ ω ^ 2 =
              Q₀ ω + (Q₁ ω ^ 2 - Q₀ ω ^ 2) / (2 * Q₀ ω) := by field_simp [hq.ne']; ring
          linarith [sub_le_sq_sub_sq_div_two_mul (q' := Q₁ ω) hq]
        · simp [qhalf, w, Set.indicator_of_notMem hω]
    have hqhalf_ce : P[qhalf | m] = qhalf := condExp_of_stronglyMeasurable hm hqhalf_meas hqhalf_int
    filter_upwards [condExp_mono (m := m) (hQ1_int.indicator (hm _ (hAn_meas n)))
        (hqhalf_int.add hw_sq_int) hpt,
      condExp_indicator hQ1_int (hAn_meas n), condExp_add hqhalf_int hw_sq_int m,
      condExp_mul_of_stronglyMeasurable_left hw_meas hw_sq_int hQ1_sq_int,
      hdrift] with ω hm_ω hl_ω ha_ω hp_ω hd_ω hω
    have hq := hQ0_pos ω hω.1
    rw [hl_ω, Set.indicator_of_mem hω, ha_ω, Pi.add_apply, hqhalf_ce, hp_ω, Pi.mul_apply] at hm_ω
    simp only [qhalf, w, Set.indicator_of_mem hω] at hm_ω
    have hdiv := mul_le_mul_of_nonneg_left (hd_ω hω.1) (by positivity : 0 ≤ 1 / (2 * Q₀ ω))
    have hsimp : Q₀ ω / 2 + 1 / (2 * Q₀ ω) * (Q₀ ω ^ 2 - 2 * η * Q₀ ω) = Q₀ ω - η := by
      field_simp [hq.ne']; ring
    linarith
  filter_upwards [ae_all_iff.mpr hstep] with ω hω hωA
  have hpos := hQ0_pos ω hωA
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (Q₀ ω)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Q₀ ω)⁻¹
  refine hω (max n₁ n₂) ⟨hωA, ?_, by linarith [Nat.cast_le (α := ℝ).mpr (le_max_left n₁ n₂)]⟩
  exact (inv_le_comm₀ hpos (by positivity)).mp
    (by linarith [Nat.cast_le (α := ℝ).mpr (le_max_right n₁ n₂)])

/-- **Quadratic-to-linear conditional drift reduction (increment form)**: under the hypotheses of
`condExp_le_sub_of_condExp_sq_le_sq` together with `Integrable Q₀ P`,
`P[fun ω' ↦ Q₁ ω' - Q₀ ω' | m] ω ≤ -η` almost everywhere on `A`. -/
theorem condExp_sub_le_of_condExp_sq_le_sq [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {Q₀ Q₁ : Ω → ℝ} {A : Set Ω} {η : ℝ}
    (hQ0_meas : StronglyMeasurable[m] Q₀) (hQ0_int : Integrable Q₀ P)
    (hQ1_int : Integrable Q₁ P) (hQ1_sq_int : Integrable (fun ω ↦ Q₁ ω ^ 2) P)
    (hA : MeasurableSet[m] A) (hQ0_pos : ∀ ω ∈ A, 0 < Q₀ ω)
    (hdrift : ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Q₁ ω' ^ 2 | m] ω ≤ Q₀ ω ^ 2 - 2 * η * Q₀ ω) :
    ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Q₁ ω' - Q₀ ω' | m] ω ≤ -η := by
  have hQ0_ce : P[Q₀ | m] = Q₀ := condExp_of_stronglyMeasurable hm hQ0_meas hQ0_int
  filter_upwards [condExp_le_sub_of_condExp_sq_le_sq hm hQ0_meas hQ1_int hQ1_sq_int hA hQ0_pos
    hdrift, condExp_sub hQ1_int hQ0_int m] with ω h1 h2 hωA
  have h2' : P[fun ω' ↦ Q₁ ω' - Q₀ ω' | m] ω = P[Q₁ | m] ω - P[Q₀ | m] ω := h2
  rw [h2', hQ0_ce]; linarith [h1 hωA]

/-- **Conditional Jensen square-root drift reduction**: if `P[Q₁ ^ 2 | m] ≤ (Q₀ - η) ^ 2` a.e. on
`A` and `η ≤ Q₀` on `A`, then `P[Q₁ | m] ≤ Q₀ - η` a.e. on `A`. -/
theorem condExp_le_sub_of_condExp_sq_le_sq_of_nonneg [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {Q₀ Q₁ : Ω → ℝ} {A : Set Ω} {η : ℝ}
    (hQ1_int : Integrable Q₁ P) (hQ1_sq_int : Integrable (fun ω ↦ Q₁ ω ^ 2) P)
    (hQ0_ge : ∀ ω ∈ A, η ≤ Q₀ ω)
    (hdrift : ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Q₁ ω' ^ 2 | m] ω ≤ (Q₀ ω - η) ^ 2) :
    ∀ᵐ ω ∂P, ω ∈ A → P[Q₁ | m] ω ≤ Q₀ ω - η := by
  have hsq_cvx : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]; nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
  have hsq := hsq_cvx.map_condExp_le_univ hm (continuous_pow 2).lowerSemicontinuous
    hQ1_int hQ1_sq_int
  filter_upwards [hsq, hdrift] with ω hsq_ω hd hωA
  have hle : (P[Q₁ | m] ω) ^ 2 ≤ (Q₀ ω - η) ^ 2 := hsq_ω.trans (hd hωA)
  nlinarith [sub_nonneg.mpr (hQ0_ge ω hωA)]

end QuadraticToLinearDrift

/-! ### Piecewise exponential queue drift recurrence, unrolling, and Jensen reduction -/

section PiecewiseExponentialQueueDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pull-out bridge converting a conditional MGF bound on increments `Q₁ - Q₀` over an event `A`
into a multiplicative contraction bound on `exp (r * Q₁)`. -/
theorem condExp_exp_mul_le_mul_exp_of_condExp_exp_sub_le
    {m : MeasurableSpace Ω} {Q₀ Q₁ : Ω → ℝ} {A : Set Ω} {r ρ : ℝ}
    (hQ0_meas : StronglyMeasurable[m] Q₀)
    (hQ1_int : Integrable (fun ω ↦ Real.exp (r * Q₁ ω)) P)
    (hsub_int : Integrable (fun ω ↦ Real.exp (r * (Q₁ ω - Q₀ ω))) P)
    (hdrift : ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Real.exp (r * (Q₁ ω' - Q₀ ω')) | m] ω ≤ ρ) :
    ∀ᵐ ω ∂P, ω ∈ A → P[fun ω' ↦ Real.exp (r * Q₁ ω') | m] ω ≤ ρ * Real.exp (r * Q₀ ω) := by
  have heq : (fun ω ↦ Real.exp (r * Q₁ ω)) =
      (fun ω ↦ Real.exp (r * Q₀ ω)) * (fun ω ↦ Real.exp (r * (Q₁ ω - Q₀ ω))) := by
    ext ω; simp only [Pi.mul_apply, ← Real.exp_add]; congr 1; ring
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable (hQ0_meas.const_mul r)) (heq ▸ hQ1_int) hsub_int
  rw [heq]
  filter_upwards [hpull, hdrift] with ω hp hd hωA
  rw [hp, Pi.mul_apply]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (hd hωA) (Real.exp_pos _).le

/-- **One-step piecewise exponential queue drift recurrence** (multiplicative conditional form):
if `Q₁ - Q₀ ≤ δ` on `{Q₀ ≤ θ}` and `P[exp (r * Q₁) | m] ≤ ρ * exp (r * Q₀)` on `{θ < Q₀}`,
then `∫ exp (r * Q₁) ∂P ≤ ρ * ∫ exp (r * Q₀) ∂P + exp (r * (δ + θ))`. -/
theorem integral_exp_queue_step_le_of_condExp_le [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Q₀ Q₁ : Ω → ℝ} {r θ δ ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hQ0_meas : StronglyMeasurable[m] Q₀)
    (hQ0_int : Integrable (fun ω ↦ Real.exp (r * Q₀ ω)) P)
    (hQ1_int : Integrable (fun ω ↦ Real.exp (r * Q₁ ω)) P)
    (hsmall : ∀ᵐ ω ∂P, Q₀ ω ≤ θ → Q₁ ω - Q₀ ω ≤ δ)
    (hlarge : ∀ᵐ ω ∂P, θ < Q₀ ω →
      P[fun ω' ↦ Real.exp (r * Q₁ ω') | m] ω ≤ ρ * Real.exp (r * Q₀ ω)) :
    ∫ ω, Real.exp (r * Q₁ ω) ∂P ≤
      ρ * ∫ ω, Real.exp (r * Q₀ ω) ∂P + Real.exp (r * (δ + θ)) := by
  let A : Set Ω := {ω | θ < Q₀ ω}
  have hA : MeasurableSet[m] A := measurableSet_lt measurable_const hQ0_meas.measurable
  have hsplit := (integral_add_compl (hm A hA) hQ1_int).symm
  have hA_le : ∫ ω in A, Real.exp (r * Q₁ ω) ∂P ≤ ρ * ∫ ω, Real.exp (r * Q₀ ω) ∂P :=
    calc ∫ ω in A, Real.exp (r * Q₁ ω) ∂P
        = ∫ ω in A, P[fun ω' ↦ Real.exp (r * Q₁ ω') | m] ω ∂P :=
          (setIntegral_condExp hm hQ1_int hA).symm
      _ ≤ ∫ ω in A, ρ * Real.exp (r * Q₀ ω) ∂P :=
          setIntegral_mono_ae_restrict integrable_condExp.integrableOn
            (hQ0_int.const_mul ρ).integrableOn ((ae_restrict_iff' (hm A hA)).mpr hlarge)
      _ = ρ * ∫ ω in A, Real.exp (r * Q₀ ω) ∂P := integral_const_mul _ _
      _ ≤ ρ * ∫ ω, Real.exp (r * Q₀ ω) ∂P :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hQ0_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)) hρ
  have hAc_le : ∫ ω in Aᶜ, Real.exp (r * Q₁ ω) ∂P ≤ Real.exp (r * (δ + θ)) := by
    have hprob : P.real Aᶜ ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    calc ∫ ω in Aᶜ, Real.exp (r * Q₁ ω) ∂P
        ≤ ∫ _ in Aᶜ, Real.exp (r * (δ + θ)) ∂P := by
          refine setIntegral_mono_ae_restrict hQ1_int.integrableOn integrableOn_const
            ((ae_restrict_iff' (hm A hA).compl).mpr ?_)
          filter_upwards [hsmall] with ω hω hωAc
          have hle : Q₀ ω ≤ θ := not_lt.mp hωAc
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hω hle]) hr)
      _ = P.real Aᶜ * Real.exp (r * (δ + θ)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * Real.exp (r * (δ + θ)) := mul_le_mul_of_nonneg_right hprob (Real.exp_pos _).le
      _ = Real.exp (r * (δ + θ)) := one_mul _
  linarith

/-- **One-step piecewise exponential queue drift recurrence** (increment-MGF form):
if `Q₁ - Q₀ ≤ δ` on `{Q₀ ≤ θ}` and `P[exp (r * (Q₁ - Q₀)) | m] ≤ ρ` on `{θ < Q₀}`,
then `∫ exp (r * Q₁) ∂P ≤ ρ * ∫ exp (r * Q₀) ∂P + exp (r * (δ + θ))`. -/
theorem integral_exp_queue_step_le [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Q₀ Q₁ : Ω → ℝ} {r θ δ ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hQ0_meas : StronglyMeasurable[m] Q₀)
    (hQ0_int : Integrable (fun ω ↦ Real.exp (r * Q₀ ω)) P)
    (hQ1_int : Integrable (fun ω ↦ Real.exp (r * Q₁ ω)) P)
    (hsub_int : Integrable (fun ω ↦ Real.exp (r * (Q₁ ω - Q₀ ω))) P)
    (hsmall : ∀ᵐ ω ∂P, Q₀ ω ≤ θ → Q₁ ω - Q₀ ω ≤ δ)
    (hlarge : ∀ᵐ ω ∂P, θ < Q₀ ω →
      P[fun ω' ↦ Real.exp (r * (Q₁ ω' - Q₀ ω')) | m] ω ≤ ρ) :
    ∫ ω, Real.exp (r * Q₁ ω) ∂P ≤
      ρ * ∫ ω, Real.exp (r * Q₀ ω) ∂P + Real.exp (r * (δ + θ)) :=
  integral_exp_queue_step_le_of_condExp_le hm hr hρ hQ0_meas hQ0_int hQ1_int hsmall
    (condExp_exp_mul_le_mul_exp_of_condExp_exp_sub_le (A := {ω | θ < Q₀ ω})
      hQ0_meas hQ1_int hsub_int hlarge)

/-- **Finite-horizon `τ`-strided contraction unrolling**: if `u (k + τ) ≤ ρ * u k + B` for all
`t₀ ≤ k` with `k + τ ≤ T` (`1 ≤ τ`, `0 ≤ ρ < 1`), `u s ≤ M` on the initial window
`t₀ ≤ s < t₀ + τ` (`s ≤ T`), and `B / (1 - ρ) ≤ M`, then `u t ≤ M` for all `t₀ ≤ t ≤ T`. -/
theorem integral_exp_queue_unroll_le_of_le {u : ℕ → ℝ} {τ t₀ T : ℕ} {ρ B M : ℝ}
    (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ k, t₀ ≤ k → k + τ ≤ T → u (k + τ) ≤ ρ * u k + B)
    (hinit : ∀ s, t₀ ≤ s → s < t₀ + τ → s ≤ T → u s ≤ M)
    (hM : B / (1 - ρ) ≤ M) :
    ∀ t, t₀ ≤ t → t ≤ T → u t ≤ M := fun t ht0 htT ↦ by
  set d : ℕ := t - t₀; set q : ℕ := d / τ; set rem : ℕ := d % τ
  have hrem_lt : rem < τ := Nat.mod_lt d (by omega)
  have ht_eq : t₀ + rem + q * τ = t := by
    have hdiv : τ * q + rem = d := Nat.div_add_mod d τ
    have hcomm : τ * q = q * τ := Nat.mul_comm τ q; omega
  let v : ℕ → ℝ := fun j ↦ u (t₀ + rem + j * τ)
  have hgeom := PaperLib.Real.le_geom_sum_of_step_le_from (u := v) hρ0 hρ1.ne (Nat.zero_le q)
    fun j _ hj ↦ by
    simpa only [v, show t₀ + rem + (j + 1) * τ = t₀ + rem + j * τ + τ by ring] using
      hstep (t₀ + rem + j * τ) (by omega) (by linarith [Nat.mul_le_mul_right τ hj])
  have hv0 : v 0 ≤ M := by
    simpa only [v, zero_mul, add_zero] using hinit (t₀ + rem) (by omega) (by omega) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hM
    (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1.le) : 0 ≤ 1 - ρ ^ (q - 0))
  have h2 := mul_le_mul_of_nonneg_left hv0 (pow_nonneg hρ0 (q - 0))
  simpa only [v, ht_eq] using (by linarith : v q ≤ M)

/-- **Infinite-horizon `τ`-strided contraction unrolling**: if `u (k + τ) ≤ ρ * u k + B` for all
`t₀ ≤ k` (`1 ≤ τ`, `0 ≤ ρ < 1`), `u s ≤ M` on the initial window `t₀ ≤ s < t₀ + τ`, and
`B / (1 - ρ) ≤ M`, then `u t ≤ M` for all `t ≥ t₀`. -/
theorem integral_exp_queue_unroll_le {u : ℕ → ℝ} {τ t₀ : ℕ} {ρ B M : ℝ}
    (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ k, t₀ ≤ k → u (k + τ) ≤ ρ * u k + B)
    (hinit : ∀ s, t₀ ≤ s → s < t₀ + τ → u s ≤ M)
    (hM : B / (1 - ρ) ≤ M) :
    ∀ t, t₀ ≤ t → u t ≤ M := fun t ht0 ↦
  integral_exp_queue_unroll_le_of_le (T := t) hτ hρ0 hρ1
    (fun k hk _ ↦ hstep k hk) (fun s hs1 hs2 _ ↦ hinit s hs1 hs2) hM t ht0 le_rfl

/-- **Jensen MGF-to-expectation reduction**: on a probability space, if `0 < r`, `0 < C`, and
`∫ ω, exp (r * Q ω) ∂P ≤ C`, then `∫ ω, Q ω ∂P ≤ Real.log C / r`. -/
theorem integral_queue_le_of_integral_exp_le [IsProbabilityMeasure P] {Q : Ω → ℝ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hQ_int : Integrable Q P)
    (hexp_int : Integrable (fun ω ↦ Real.exp (r * Q ω)) P)
    (hbd : ∫ ω, Real.exp (r * Q ω) ∂P ≤ C) :
    ∫ ω, Q ω ∂P ≤ Real.log C / r := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hQ_int.const_mul r) hexp_int
  rw [integral_const_mul] at hj
  rw [le_div_iff₀ hr, mul_comm]
  exact (Real.le_log_iff_exp_le hC).mpr (hj.trans hbd)

/-- **Exponential-drift expectation bound**: combining Jensen's inequality with a stationary
geometric-series bound `∫ exp (r * Q) ∂P ≤ exp (r * A) / (1 - ρ)` (`0 < r`, `ρ < 1`) yields
`∫ Q ∂P ≤ A + Real.log (1 / (1 - ρ)) / r`. -/
theorem integral_queue_le_of_exp_drift_bound [IsProbabilityMeasure P] {Q : Ω → ℝ} {r A ρ : ℝ}
    (hr : 0 < r) (hρ : ρ < 1) (hQ_int : Integrable Q P)
    (hexp_int : Integrable (fun ω ↦ Real.exp (r * Q ω)) P)
    (hbd : ∫ ω, Real.exp (r * Q ω) ∂P ≤ Real.exp (r * A) / (1 - ρ)) :
    ∫ ω, Q ω ∂P ≤ A + Real.log (1 / (1 - ρ)) / r := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  refine (integral_queue_le_of_integral_exp_le hr (div_pos (Real.exp_pos _) h1ρ)
    hQ_int hexp_int hbd).trans_eq ?_
  rw [Real.log_div (Real.exp_pos _).ne' h1ρ.ne', Real.log_exp, one_div, Real.log_inv]
  field_simp [hr.ne']; ring

end PiecewiseExponentialQueueDrift

/-! ### Discrete harmonic and inverse-square-root sum bounds -/

section DiscreteHarmonicSqrtSums

/-- Lower bound `√T ≤ ∑_{t=1}^T 1 / √t` for every `T : ℕ`. -/
theorem sqrt_le_sum_inv_sqrt_Icc (T : ℕ) :
    Real.sqrt (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, 1 / Real.sqrt (t : ℝ) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
    have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) ↦ by
      rw [Finset.mem_Icc] at ht
      have hsqt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      exact one_div_le_one_div_of_le hsqt (Real.sqrt_le_sqrt (Nat.cast_le.mpr ht.2))
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    refine le_trans ?_ hsum
    rw [mul_one_div, le_div_iff₀ hsqrtT, Real.mul_self_sqrt (Nat.cast_nonneg T)]

/-- Telescoping upper bound `∑_{t=a+1}^b 1 / √t ≤ 2 * (√b - √a)` for all `a ≤ b` in `ℕ`. -/
theorem sum_inv_sqrt_Icc_le_two_mul_sub_sqrt {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Icc (a + 1) b, 1 / Real.sqrt (t : ℝ) ≤
      2 * (Real.sqrt (b : ℝ) - Real.sqrt (a : ℝ)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      rw [div_le_iff₀ hpos]; nlinarith
    linarith

/-- Upper bound `∑_{t=1}^T 1 / √t ≤ 2 * √T` for every `T : ℕ`. -/
theorem sum_inv_sqrt_Icc_le_two_mul_sqrt (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, 1 / Real.sqrt (t : ℝ) ≤ 2 * Real.sqrt (T : ℝ) := by
  simpa using sum_inv_sqrt_Icc_le_two_mul_sub_sqrt (a := 0) (b := T) (Nat.zero_le T)

/-- Discrete harmonic upper bound `∑_{t=1}^T (1 : ℝ) / t ≤ 1 + Real.log T` for all `T ≥ 1`. -/
theorem sum_inv_Icc_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    linarith

/-- Elementary upper bound `∑_{t=1}^T √t ≤ T * √T` for every `T : ℕ`. -/
theorem sum_sqrt_Icc_le (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, Real.sqrt (t : ℝ) ≤ (T : ℝ) * Real.sqrt (T : ℝ) := by
  have h := Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) ↦
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2)
  simpa [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] using h

end DiscreteHarmonicSqrtSums

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial fair-coin witness on `Bool` realizing `condExp_exp_mul_le_of_abs_le` for a
non-constant Rademacher variable with `D true ≠ D false`. -/
theorem exists_nontrivial_condExp_exp_mul_witness :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    ∃ D : Bool → ℝ, D true ≠ D false ∧ Integrable D P ∧ (∀ᵐ ω ∂P, |D ω| ≤ 1) ∧
      P[D | ⊥] =ᵐ[P] 0 ∧
      ∀ r : ℝ, P[fun ω ↦ Real.exp (r * D ω) | ⊥] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 / 2) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let D : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hD_int : Integrable D P := integrable_bernoulliMeasure _ _ _ _
  have hD_bdd : ∀ᵐ ω ∂P, |D ω| ≤ 1 := ae_of_all _ fun b ↦ by cases b <;> simp [D]
  have hD_mean : P[D | ⊥] =ᵐ[P] 0 := by
    have hbot : P[D | ⊥] = fun _ ↦ ∫ ω, D ω ∂P := by simp
    rw [hbot]; exact ae_of_all _ fun _ ↦ by rw [integral_bernoulliMeasure]; norm_num [D]
  refine ⟨D, by norm_num [D], hD_int, hD_bdd, hD_mean, fun r ↦ ?_⟩
  simpa only [one_pow, mul_one] using
    condExp_exp_mul_le_of_abs_le (m := ⊥) bot_le zero_le_one hD_int hD_bdd hD_mean r

/-- Nontrivial fair-coin witness on `Bool` realizing `integral_exp_queue_step_le` with a strictly
contracting factor `ρ < 1` and a non-constant next state `Q₁ true ≠ Q₁ false`. -/
theorem exists_nontrivial_exp_queue_drift_witness :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    ∃ (Q₀ Q₁ : Bool → ℝ) (r θ δ ρ : ℝ),
      Q₁ true ≠ Q₁ false ∧ 0 < r ∧ 0 ≤ ρ ∧ ρ < 1 ∧ StronglyMeasurable[⊥] Q₀ ∧
      (∀ᵐ ω ∂P, Q₀ ω ≤ θ → Q₁ ω - Q₀ ω ≤ δ) ∧
      (∀ᵐ ω ∂P, θ < Q₀ ω → P[fun ω' ↦ Real.exp (r * (Q₁ ω' - Q₀ ω')) | ⊥] ω ≤ ρ) ∧
      ∫ ω, Real.exp (r * Q₁ ω) ∂P ≤
        ρ * ∫ ω, Real.exp (r * Q₀ ω) ∂P + Real.exp (r * (δ + θ)) := by
  let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let Q₀ : Bool → ℝ := fun _ ↦ 2
  let Q₁ : Bool → ℝ := fun b ↦ if b then 2 else 1
  let r : ℝ := 1 / 2
  let ρ : ℝ := Real.exp (-(1 / 8))
  have hsub_int : Integrable (fun ω ↦ Q₁ ω - Q₀ ω) P := integrable_bernoulliMeasure _ _ _ _
  have hsub_bdd : ∀ᵐ ω ∂P, |Q₁ ω - Q₀ ω| ≤ 1 := ae_of_all _ fun b ↦ by cases b <;> norm_num [Q₀, Q₁]
  have hsub_drift : P[fun ω ↦ Q₁ ω - Q₀ ω | ⊥] ≤ᵐ[P] fun _ ↦ -(1 / 2 : ℝ) := by
    have hbot : P[fun ω ↦ Q₁ ω - Q₀ ω | ⊥] = fun _ ↦ ∫ ω, (Q₁ ω - Q₀ ω) ∂P := by simp
    rw [hbot]; exact ae_of_all _ fun _ ↦ by rw [integral_bernoulliMeasure]; norm_num [Q₀, Q₁]
  have hmgf : P[fun ω ↦ Real.exp (r * (Q₁ ω - Q₀ ω)) | ⊥] ≤ᵐ[P] fun _ ↦ ρ := by
    filter_upwards [condExp_exp_mul_le_of_condExp_le_of_abs_le (m := ⊥) (c := 1) (r := r)
      bot_le zero_le_one (by norm_num [r]) hsub_int hsub_bdd hsub_drift] with ω hω
    exact hω.trans_eq (by norm_num [ρ, r])
  have hsmall : ∀ᵐ ω ∂P, Q₀ ω ≤ 1 → Q₁ ω - Q₀ ω ≤ 0 := ae_of_all _ fun _ h ↦ by norm_num [Q₀] at h
  have hlarge : ∀ᵐ ω ∂P, 1 < Q₀ ω → P[fun ω' ↦ Real.exp (r * (Q₁ ω' - Q₀ ω')) | ⊥] ω ≤ ρ :=
    hmgf.mono fun _ hω _ ↦ hω
  exact ⟨Q₀, Q₁, r, 1, 0, ρ, by norm_num [Q₁], by norm_num [r], (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by norm_num), stronglyMeasurable_const, hsmall, hlarge,
    integral_exp_queue_step_le (m := ⊥) bot_le (by norm_num [r]) (Real.exp_pos _).le
      stronglyMeasurable_const (integrable_bernoulliMeasure _ _ _ _)
      (integrable_bernoulliMeasure _ _ _ _) (integrable_bernoulliMeasure _ _ _ _) hsmall hlarge⟩

/-- Sharpness witness for `ρ < 1` in `integral_exp_queue_unroll_le`: at the critical boundary
`ρ = 1` with strictly positive additive drift `B > 0`, the recurrence `u (k + 1) = 1 * u k + B`
admits no uniform upper bound. -/
theorem not_bddAbove_of_unit_drift {B : ℝ} (hB : 0 < B) (u₀ : ℝ) :
    ∃ u : ℕ → ℝ, u 0 = u₀ ∧ (∀ k, u (k + 1) = 1 * u k + B) ∧ ∀ M : ℝ, ∃ k, M < u k := by
  refine ⟨fun k ↦ u₀ + (k : ℝ) * B, by simp, fun k ↦ by push_cast; ring, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - u₀) / B)
  have hmul := mul_lt_mul_of_pos_right hk hB
  rw [div_mul_cancel₀ _ hB.ne'] at hmul
  exact ⟨k, by linarith⟩

end Witnesses

end ProbabilityTheory
