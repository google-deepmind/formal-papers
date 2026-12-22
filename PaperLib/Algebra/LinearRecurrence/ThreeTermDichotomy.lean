module

public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Three-Term Linear Recurrences, Casoratians, and Diagonal-Dominance Dichotomy

Non-autonomous three-term linear recurrences `y m = b m * y (m - 1) + a m * y (m - 2)` over
general rings and normed fields, including their shifted `ℕ`-indexed form, the Casoratian
(discrete Wronskian) evolution identity, and the sharp dominant/minimal branch dichotomy and
super-exponential decay under the diagonal-dominance bound `2 * ‖a n‖ + 2 ≤ ‖b n‖`.

## Main declarations

* `LinearRecurrence.IsThreeTermRec`, `LinearRecurrence.isThreeTermRec_def`,
  `LinearRecurrence.isThreeTermRec_iff`, `LinearRecurrence.IsShiftedRec`,
  `LinearRecurrence.isShiftedRec_def`, `LinearRecurrence.isShiftedRec_iff`,
  `LinearRecurrence.isShiftedRec_iff_isThreeTermRec`: `ℤ`-indexed and `ℕ`-indexed non-autonomous
  three-term linear recurrences and their shift equivalence.
* `LinearRecurrence.casoratian`, `LinearRecurrence.casoratian_def`,
  `LinearRecurrence.casoratian_apply`, `LinearRecurrence.casoratian_succ`,
  `LinearRecurrence.casoratian_eq_prod`: Casoratian (discrete Wronskian) and its closed-form
  product evolution.
* `LinearRecurrence.dichotomy_of_diag_dom`, `LinearRecurrence.tendsto_norm_atTop_of_branch_a`,
  `LinearRecurrence.norm_le_half_pow_of_branch_b`, `LinearRecurrence.superexp_decay_of_diag_dom`,
  `LinearRecurrence.not_both_branch_b_of_casoratian_ne_zero`: sharp growth/decay dichotomy under
  diagonal dominance, geometric and super-exponential decay along the minimal branch, and
  Casoratian exclusion of two independent minimal solutions.

## References

* David Berenstein, Upamanyu Moitra, *Analytic Bootstrap Solution for Quantum Mechanics on a
  Circle*, arXiv:2610.36031 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace LinearRecurrence

/-! ### 1. Non-Autonomous Three-Term Recurrences and Casoratian Evolution -/

section Recurrences

variable {K : Type*}

/-- A `ℤ`-indexed sequence `y : ℤ → K` satisfies the three-term linear recurrence associated with
`(a, b)` if `y m = b m * y (m - 1) + a m * y (m - 2)` for every natural number `m ≥ 1`. -/
def IsThreeTermRec [Semiring K] (a b : ℕ → K) (y : ℤ → K) : Prop :=
  ∀ m : ℕ, 1 ≤ m → y m = b m * y ((m : ℤ) - 1) + a m * y ((m : ℤ) - 2)

/-- Definitional unfolding of `LinearRecurrence.IsThreeTermRec`. -/
theorem isThreeTermRec_def [Semiring K] (a b : ℕ → K) (y : ℤ → K) :
    IsThreeTermRec a b y ↔
      ∀ m : ℕ, 1 ≤ m → y m = b m * y ((m : ℤ) - 1) + a m * y ((m : ℤ) - 2) :=
  Iff.rfl

/-- Pointwise characterization of `LinearRecurrence.IsThreeTermRec`. -/
theorem isThreeTermRec_iff [Semiring K] (a b : ℕ → K) (y : ℤ → K) :
    IsThreeTermRec a b y ↔
      ∀ m : ℕ, 1 ≤ m → y m = b m * y ((m : ℤ) - 1) + a m * y ((m : ℤ) - 2) :=
  Iff.rfl

/-- An `ℕ`-indexed sequence `x : ℕ → K` satisfies the shifted three-term recurrence associated with
`(a, b)` if `x (n + 1) = b n * x n + a n * x (n - 1)` for every `n ≥ 1`. -/
def IsShiftedRec [Semiring K] (a b : ℕ → K) (x : ℕ → K) : Prop :=
  ∀ n : ℕ, 1 ≤ n → x (n + 1) = b n * x n + a n * x (n - 1)

/-- Definitional unfolding of `LinearRecurrence.IsShiftedRec`. -/
theorem isShiftedRec_def [Semiring K] (a b : ℕ → K) (x : ℕ → K) :
    IsShiftedRec a b x ↔ ∀ n : ℕ, 1 ≤ n → x (n + 1) = b n * x n + a n * x (n - 1) :=
  Iff.rfl

/-- Pointwise characterization of `LinearRecurrence.IsShiftedRec`. -/
theorem isShiftedRec_iff [Semiring K] (a b : ℕ → K) (x : ℕ → K) :
    IsShiftedRec a b x ↔ ∀ n : ℕ, 1 ≤ n → x (n + 1) = b n * x n + a n * x (n - 1) :=
  Iff.rfl

/-- Shift equivalence between `IsShiftedRec` on `ℕ → K` (via `x n = y ((n : ℤ) - 1)`) and
`IsThreeTermRec` on `ℤ → K`. -/
theorem isShiftedRec_iff_isThreeTermRec [Semiring K] (a b : ℕ → K) (y : ℤ → K) :
    IsShiftedRec a b (fun n : ℕ ↦ y ((n : ℤ) - 1)) ↔ IsThreeTermRec a b y := by
  simp only [isShiftedRec_iff, isThreeTermRec_iff]
  refine ⟨fun h m hm ↦ ?_, fun h n hn ↦ ?_⟩
  · have hm' := h m hm
    have h1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    have h2 : (((m - 1 : ℕ) : ℤ) - 1) = (m : ℤ) - 2 := by omega
    rwa [h1, h2] at hm'
  · have hn' := h n hn
    have h1 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
    have h2 : (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 := by omega
    rwa [h1, h2]

/-- The Casoratian (discrete Wronskian) `x₁ n * x₂ (n + 1) - x₂ n * x₁ (n + 1)` of two
sequences `x₁, x₂ : ℕ → K`. -/
def casoratian [Ring K] (x₁ x₂ : ℕ → K) (n : ℕ) : K :=
  x₁ n * x₂ (n + 1) - x₂ n * x₁ (n + 1)

/-- Definitional unfolding of `LinearRecurrence.casoratian`. -/
theorem casoratian_def [Ring K] (x₁ x₂ : ℕ → K) (n : ℕ) :
    casoratian x₁ x₂ n = x₁ n * x₂ (n + 1) - x₂ n * x₁ (n + 1) := by
  rw [casoratian]

/-- Pointwise evaluation of `LinearRecurrence.casoratian`. -/
@[simp, grind =]
theorem casoratian_apply [Ring K] (x₁ x₂ : ℕ → K) (n : ℕ) :
    casoratian x₁ x₂ n = x₁ n * x₂ (n + 1) - x₂ n * x₁ (n + 1) := by
  rw [casoratian]

/-- One-step Casoratian evolution for two solutions of the shifted three-term recurrence:
`casoratian x₁ x₂ (n + 1) = (-a (n + 1)) * casoratian x₁ x₂ n`. -/
theorem casoratian_succ [CommRing K] {a b x₁ x₂ : ℕ → K}
    (hx₁ : IsShiftedRec a b x₁) (hx₂ : IsShiftedRec a b x₂) (n : ℕ) :
    casoratian x₁ x₂ (n + 1) = (-a (n + 1)) * casoratian x₁ x₂ n := by
  have h1 := (isShiftedRec_iff a b x₁).mp hx₁ (n + 1) (Nat.le_add_left 1 n)
  have h2 := (isShiftedRec_iff a b x₂).mp hx₂ (n + 1) (Nat.le_add_left 1 n)
  simp only [Nat.add_sub_cancel] at h1 h2
  simp only [casoratian_apply, h1, h2]
  ring

/-- Closed-form product formula for the Casoratian of two solutions of the shifted three-term
recurrence: `casoratian x₁ x₂ n = casoratian x₁ x₂ 0 * ∏ k ∈ Finset.range n, (-a (k + 1))`. -/
theorem casoratian_eq_prod [CommRing K] {a b x₁ x₂ : ℕ → K}
    (hx₁ : IsShiftedRec a b x₁) (hx₂ : IsShiftedRec a b x₂) (n : ℕ) :
    casoratian x₁ x₂ n = casoratian x₁ x₂ 0 * ∏ k ∈ Finset.range n, (-a (k + 1)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [casoratian_succ hx₁ hx₂ n, ih, Finset.prod_range_succ]
    ring

end Recurrences

/-! ### 2. Sharp Branch Dichotomy and Super-Exponential Decay under Diagonal Dominance -/

section DiagonallyDominant

variable {K : Type*} [NormedField K]

private lemma norm_mul_le_add_of_shiftedRec {a b x : ℕ → K}
    (hx : IsShiftedRec a b x) {n : ℕ} (hn : 1 ≤ n) :
    ‖b n‖ * ‖x n‖ ≤ ‖x (n + 1)‖ + ‖a n‖ * ‖x (n - 1)‖ := by
  have h1 : b n * x n = x (n + 1) + -(a n * x (n - 1)) := by
    rw [(isShiftedRec_iff a b x).mp hx n hn]
    ring
  simpa only [norm_mul, norm_neg] using (congrArg norm h1).trans_le (norm_add_le _ _)

private lemma branch_a_of_step {a b x : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (hx : IsShiftedRec a b x)
    {m₀ : ℕ} (hm₀ : max M₀ 1 ≤ m₀) (hprev : ‖x (m₀ - 1)‖ ≤ ‖x m₀‖) (hne : x m₀ ≠ 0) :
    ∀ k : ℕ, ‖x (m₀ + k - 1)‖ ≤ ‖x (m₀ + k)‖ ∧ x (m₀ + k) ≠ 0 ∧
      (‖b (m₀ + k)‖ - ‖a (m₀ + k)‖) * ‖x (m₀ + k)‖ ≤ ‖x (m₀ + k + 1)‖ := by
  intro k
  induction k with
  | zero =>
    refine ⟨hprev, hne, ?_⟩
    have h1 : ‖b m₀‖ * ‖x m₀‖ ≤ ‖x (m₀ + 1)‖ + ‖a m₀‖ * ‖x (m₀ - 1)‖ :=
      norm_mul_le_add_of_shiftedRec hx (by omega)
    have h2 : ‖a m₀‖ * ‖x (m₀ - 1)‖ ≤ ‖a m₀‖ * ‖x m₀‖ :=
      mul_le_mul_of_nonneg_left hprev (norm_nonneg _)
    simp only [Nat.add_zero]
    linarith
  | succ k ih =>
    obtain ⟨_, hxk, hstep⟩ := ih
    have hdomk := hdom (m₀ + k) (by omega)
    have hxk_pos : 0 < ‖x (m₀ + k)‖ := norm_pos_iff.mpr hxk
    have hle : ‖x (m₀ + k)‖ ≤ ‖x (m₀ + k + 1)‖ := by
      nlinarith [norm_nonneg (a (m₀ + k))]
    have hsucc_pos : 0 < ‖x (m₀ + k + 1)‖ := lt_of_lt_of_le hxk_pos hle
    have hsucc_ne : x (m₀ + k + 1) ≠ 0 := norm_pos_iff.mp hsucc_pos
    have hsub : m₀ + (k + 1) - 1 = m₀ + k := by omega
    have hadd : m₀ + (k + 1) = m₀ + k + 1 := by omega
    have h1 := norm_mul_le_add_of_shiftedRec hx (show 1 ≤ m₀ + (k + 1) by omega)
    rw [hsub, hadd] at h1
    have h2 : ‖a (m₀ + k + 1)‖ * ‖x (m₀ + k)‖ ≤
        ‖a (m₀ + k + 1)‖ * ‖x (m₀ + k + 1)‖ :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    refine ⟨by rw [hsub, hadd]; exact hle, hsucc_ne, ?_⟩
    rw [hadd]
    linarith

/-- **Sharp Dichotomy for Diagonally-Dominant Three-Term Recurrences**: Under
`∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖`, every solution `IsShiftedRec a b x` satisfies either:
(a) eventual exponential growth `(‖b n‖ - ‖a n‖) * ‖x n‖ ≤ ‖x (n + 1)‖` with `x n ≠ 0` from some
`m₀ ≥ max M₀ 1`, or
(b) monotone decay `‖x n‖ ≤ ‖x (n - 1)‖` and `(‖b n‖ - 1) * ‖x n‖ ≤ ‖a n‖ * ‖x (n - 1)‖` for all
`n ≥ max M₀ 1`. -/
theorem dichotomy_of_diag_dom {a b x : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (hx : IsShiftedRec a b x) :
    (∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀, (‖b n‖ - ‖a n‖) * ‖x n‖ ≤ ‖x (n + 1)‖ ∧ x n ≠ 0) ∨
      (∀ n ≥ max M₀ 1, ‖x n‖ ≤ ‖x (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x n‖ ≤ ‖a n‖ * ‖x (n - 1)‖) := by
  by_cases ha : ∃ m₀ ≥ max M₀ 1,
      ∀ n ≥ m₀, (‖b n‖ - ‖a n‖) * ‖x n‖ ≤ ‖x (n + 1)‖ ∧ x n ≠ 0
  · exact Or.inl ha
  · refine Or.inr ?_
    have hmono : ∀ m ≥ max M₀ 1, ‖x m‖ ≤ ‖x (m - 1)‖ := by
      intro m hm
      by_cases hxm : x m = 0
      · simp [hxm]
      · by_contra! hlt
        refine ha ⟨m, hm, fun n hn ↦ ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        have hba := branch_a_of_step hdom hx hm hlt.le hxm k
        exact ⟨hba.2.2, hba.2.1⟩
    intro n hn
    refine ⟨hmono n hn, ?_⟩
    have hnext : ‖x (n + 1)‖ ≤ ‖x n‖ := by
      simpa using hmono (n + 1) (by omega)
    have htri := norm_mul_le_add_of_shiftedRec hx (show 1 ≤ n by omega)
    linarith

/-- Any solution in the dominant branch `(a)` satisfies `‖x n‖ → +∞` as `n → ∞` and `x n ≠ 0`
eventually. -/
theorem tendsto_norm_atTop_of_branch_a {a b x : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖)
    (ha : ∃ m₀ ≥ max M₀ 1, ∀ n ≥ m₀, (‖b n‖ - ‖a n‖) * ‖x n‖ ≤ ‖x (n + 1)‖ ∧ x n ≠ 0) :
    Tendsto (fun n ↦ ‖x n‖) atTop atTop ∧ ∀ᶠ n in atTop, x n ≠ 0 := by
  obtain ⟨m₀, hm₀, hbranch⟩ := ha
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k * ‖x m₀‖ ≤ ‖x (m₀ + k)‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdomk := hdom (m₀ + k) (by omega)
      have hstep := (hbranch (m₀ + k) (by omega)).1
      have h2 : (2 : ℝ) ≤ ‖b (m₀ + k)‖ - ‖a (m₀ + k)‖ := by
        linarith [norm_nonneg (a (m₀ + k))]
      calc
        (2 : ℝ) ^ (k + 1) * ‖x m₀‖ = 2 * ((2 : ℝ) ^ k * ‖x m₀‖) := by ring
        _ ≤ (‖b (m₀ + k)‖ - ‖a (m₀ + k)‖) * ‖x (m₀ + k)‖ :=
          mul_le_mul h2 ih (by positivity) (by positivity)
        _ ≤ ‖x (m₀ + k + 1)‖ := hstep
  have hxm_pos : 0 < ‖x m₀‖ := norm_pos_iff.mpr (hbranch m₀ le_rfl).2
  have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖x m₀‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hxm_pos
  refine ⟨tendsto_atTop.mpr fun R ↦ ?_, eventually_atTop.mpr ⟨m₀, fun n hn ↦ (hbranch n hn).2⟩⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp htend R)
  refine eventually_atTop.mpr ⟨m₀ + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hle := hpow (K + k)
  have hKR := hK (K + k) (by omega)
  have hassoc : m₀ + (K + k) = m₀ + K + k := by omega
  rw [hassoc] at hle
  exact hKR.trans hle

/-- Geometric decay `‖x (max M₀ 1 + k)‖ ≤ (1 / 2) ^ k * ‖x (max M₀ 1)‖` along the minimal
branch `(b)`. -/
theorem norm_le_half_pow_of_branch_b {a b x : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖)
    (hb : ∀ n ≥ max M₀ 1, ‖x n‖ ≤ ‖x (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x n‖ ≤ ‖a n‖ * ‖x (n - 1)‖)
    (k : ℕ) :
    ‖x (max M₀ 1 + k)‖ ≤ (1 / 2 : ℝ) ^ k * ‖x (max M₀ 1)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    set N₀ := max M₀ 1
    have hstep := (hb (N₀ + k + 1) (by omega)).2
    have hdomk := hdom (N₀ + k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hhalf : 2 * ‖x (N₀ + k + 1)‖ ≤ ‖x (N₀ + k)‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (a (N₀ + k + 1))) with ha0 | hapos
      · nlinarith [norm_nonneg (x (N₀ + k + 1)), norm_nonneg (x (N₀ + k))]
      · have hmul : ‖a (N₀ + k + 1)‖ * (2 * ‖x (N₀ + k + 1)‖) ≤
            ‖a (N₀ + k + 1)‖ * ‖x (N₀ + k)‖ := by
          nlinarith [norm_nonneg (x (N₀ + k + 1)), norm_nonneg (x (N₀ + k))]
        exact le_of_mul_le_mul_left hmul hapos
    calc
      ‖x (N₀ + (k + 1))‖ = ‖x (N₀ + k + 1)‖ := by ring_nf
      _ ≤ (1 / 2 : ℝ) * ‖x (N₀ + k)‖ := by linarith
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x N₀‖) := by linarith
      _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x N₀‖ := by ring

/-- Super-exponential decay along the minimal branch `(b)`: if `‖a n‖ / (‖b n‖ - 1) → 0`, then
`‖x n‖ / r ^ n → 0` for every `r > 0`. -/
theorem superexp_decay_of_diag_dom {a b x : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖)
    (hb : ∀ n ≥ max M₀ 1, ‖x n‖ ≤ ‖x (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x n‖ ≤ ‖a n‖ * ‖x (n - 1)‖)
    (hratio : Tendsto (fun n ↦ ‖a n‖ / (‖b n‖ - 1)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ ‖x n‖ / r ^ n) atTop (𝓝 0) := by
  have hε : ∀ᶠ n in atTop, ‖a n‖ / (‖b n‖ - 1) ≤ r / 2 :=
    ((tendsto_order.1 hratio).2 (r / 2) (by positivity)).mono fun _ h ↦ h.le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hε
  set N := max (max M₀ 1) N₁
  have hpow : ∀ k : ℕ, ‖x (N + k)‖ ≤ (r / 2) ^ k * ‖x N‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hdomk := hdom (N + k + 1) (by omega)
      have hstep := (hb (N + k + 1) (by omega)).2
      simp only [Nat.add_sub_cancel] at hstep
      have hden_pos : 0 < ‖b (N + k + 1)‖ - 1 := by linarith [norm_nonneg (a (N + k + 1))]
      have h1 : ‖x (N + k + 1)‖ ≤
          (‖a (N + k + 1)‖ / (‖b (N + k + 1)‖ - 1)) * ‖x (N + k)‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      have h2 : (‖a (N + k + 1)‖ / (‖b (N + k + 1)‖ - 1)) * ‖x (N + k)‖ ≤
          (r / 2) * ‖x (N + k)‖ :=
        mul_le_mul_of_nonneg_right (hN₁ (N + k + 1) (by omega)) (norm_nonneg _)
      calc
        ‖x (N + (k + 1))‖ = ‖x (N + k + 1)‖ := by ring_nf
        _ ≤ (r / 2) * ‖x (N + k)‖ := h1.trans h2
        _ ≤ (r / 2) * ((r / 2) ^ k * ‖x N‖) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (r / 2) ^ (k + 1) * ‖x N‖ := by ring
  have hmaj : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (‖x N‖ / r ^ N)) atTop (𝓝 0) := by
    have h12 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h12.mul_const (‖x N‖ / r ^ N)
  have hshift : Tendsto (fun k : ℕ ↦ ‖x (k + N)‖ / r ^ (k + N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun k ↦ by positivity) (fun k ↦ ?_)
    have hrk_pos : 0 < r ^ (k + N) := pow_pos hr _
    rw [div_le_iff₀ hrk_pos, Nat.add_comm k N]
    have hrN : r ^ N ≠ 0 := (pow_pos hr N).ne'
    have hpowk := hpow k
    have h12 : (r / 2) ^ k * ‖x N‖ = (1 / 2 : ℝ) ^ k * (‖x N‖ / r ^ N) * r ^ (N + k) := by
      field_simp [hrN]
      ring
    linarith
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- **Casoratian Exclusion of Two Minimal Solutions**: Under diagonal dominance
`∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖` and `∀ n, a n ≠ 0`, two solutions `x₁, x₂` of `IsShiftedRec a b`
with `casoratian x₁ x₂ 0 ≠ 0` cannot both lie in the minimal decaying branch `(b)`. -/
theorem not_both_branch_b_of_casoratian_ne_zero {a b x₁ x₂ : ℕ → K} {M₀ : ℕ}
    (hdom : ∀ n ≥ M₀, 2 * ‖a n‖ + 2 ≤ ‖b n‖) (ha : ∀ n, a n ≠ 0)
    (hx₁ : IsShiftedRec a b x₁) (hx₂ : IsShiftedRec a b x₂)
    (hcas : casoratian x₁ x₂ 0 ≠ 0)
    (hb₁ : ∀ n ≥ max M₀ 1, ‖x₁ n‖ ≤ ‖x₁ (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x₁ n‖ ≤ ‖a n‖ * ‖x₁ (n - 1)‖)
    (hb₂ : ∀ n ≥ max M₀ 1, ‖x₂ n‖ ≤ ‖x₂ (n - 1)‖ ∧ (‖b n‖ - 1) * ‖x₂ n‖ ≤ ‖a n‖ * ‖x₂ (n - 1)‖) :
    False := by
  set N₀ := max M₀ 1
  have hprod_le : ∀ m : ℕ, (2 : ℝ) ^ m * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖) ≤
      (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) * (‖x₁ N₀‖ * ‖x₂ N₀‖) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdomm := hdom (N₀ + m + 1) (by omega)
      have hs1 := (hb₁ (N₀ + m + 1) (by omega)).2
      have hs2 := (hb₂ (N₀ + m + 1) (by omega)).2
      simp only [Nat.add_sub_cancel] at hs1 hs2
      have hx1_le : ‖x₁ (N₀ + m + 1)‖ ≤ ‖a (N₀ + m + 1)‖ * ‖x₁ (N₀ + m)‖ := by
        nlinarith [norm_nonneg (a (N₀ + m + 1)), norm_nonneg (x₁ (N₀ + m + 1))]
      have ha_pos : 0 < ‖a (N₀ + m + 1)‖ := norm_pos_iff.mpr (ha _)
      have hx2_le : 2 * ‖x₂ (N₀ + m + 1)‖ ≤ ‖x₂ (N₀ + m)‖ := by
        have hmul : ‖a (N₀ + m + 1)‖ * (2 * ‖x₂ (N₀ + m + 1)‖) ≤
            ‖a (N₀ + m + 1)‖ * ‖x₂ (N₀ + m)‖ := by
          nlinarith [norm_nonneg (x₂ (N₀ + m + 1)), norm_nonneg (x₂ (N₀ + m))]
        exact le_of_mul_le_mul_left hmul ha_pos
      have hstep : 2 * (‖x₁ (N₀ + m + 1)‖ * ‖x₂ (N₀ + m + 1)‖) ≤
          ‖a (N₀ + m + 1)‖ * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖) := by
        nlinarith [norm_nonneg (x₁ (N₀ + m + 1)), norm_nonneg (x₂ (N₀ + m))]
      rw [Finset.prod_range_succ]
      have hassoc : N₀ + (m + 1) = N₀ + m + 1 := by omega
      have hidx : N₀ + m + 1 = N₀ + 1 + m := by omega
      rw [hassoc]
      calc
        (2 : ℝ) ^ (m + 1) * (‖x₁ (N₀ + m + 1)‖ * ‖x₂ (N₀ + m + 1)‖)
            = (2 : ℝ) ^ m * (2 * (‖x₁ (N₀ + m + 1)‖ * ‖x₂ (N₀ + m + 1)‖)) := by ring
        _ ≤ (2 : ℝ) ^ m * (‖a (N₀ + m + 1)‖ * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = ‖a (N₀ + m + 1)‖ * ((2 : ℝ) ^ m * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖)) := by ring
        _ ≤ ‖a (N₀ + m + 1)‖ *
              ((∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) * (‖x₁ N₀‖ * ‖x₂ N₀‖)) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = ((∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) * ‖a (N₀ + 1 + m)‖) *
              (‖x₁ N₀‖ * ‖x₂ N₀‖) := by rw [hidx]; ring
  have hconst_pos : 0 < ‖casoratian x₁ x₂ 0‖ * ∏ k ∈ Finset.range N₀, ‖a (k + 1)‖ :=
    mul_pos (norm_pos_iff.mpr hcas) (Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (ha _))
  have hpow_atTop : Tendsto
      (fun m : ℕ ↦ (2 : ℝ) ^ m * (‖casoratian x₁ x₂ 0‖ * ∏ k ∈ Finset.range N₀, ‖a (k + 1)‖))
      atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hconst_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (tendsto_atTop.mp hpow_atTop (2 * (‖x₁ N₀‖ * ‖x₂ N₀‖) + 1))
  set m := max M 1
  have hcas_norm : ‖casoratian x₁ x₂ (N₀ + m)‖ =
      ‖casoratian x₁ x₂ 0‖ * ∏ k ∈ Finset.range (N₀ + m), ‖a (k + 1)‖ := by
    rw [casoratian_eq_prod hx₁ hx₂ (N₀ + m), norm_mul, norm_prod]
    simp only [norm_neg]
  have hnext1 : ‖x₁ (N₀ + m + 1)‖ ≤ ‖x₁ (N₀ + m)‖ := by
    simpa using (hb₁ (N₀ + m + 1) (by omega)).1
  have hnext2 : ‖x₂ (N₀ + m + 1)‖ ≤ ‖x₂ (N₀ + m)‖ := by
    simpa using (hb₂ (N₀ + m + 1) (by omega)).1
  have hcas_ub : ‖casoratian x₁ x₂ (N₀ + m)‖ ≤ 2 * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖) := by
    rw [casoratian_apply]
    have h1 : ‖x₁ (N₀ + m) * x₂ (N₀ + m + 1) - x₂ (N₀ + m) * x₁ (N₀ + m + 1)‖ ≤
        ‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m + 1)‖ + ‖x₂ (N₀ + m)‖ * ‖x₁ (N₀ + m + 1)‖ := by
      simpa only [norm_mul] using norm_sub_le (x₁ (N₀ + m) * x₂ (N₀ + m + 1))
        (x₂ (N₀ + m) * x₁ (N₀ + m + 1))
    nlinarith [norm_nonneg (x₁ (N₀ + m)), norm_nonneg (x₂ (N₀ + m))]
  have hsplit : ∏ k ∈ Finset.range (N₀ + m), ‖a (k + 1)‖ =
      (∏ k ∈ Finset.range N₀, ‖a (k + 1)‖) * (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) := by
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  have htail_pos : 0 < ∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖ :=
    Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (ha _)
  have hcomb : (2 : ℝ) ^ m * (‖casoratian x₁ x₂ 0‖ * ∏ k ∈ Finset.range N₀, ‖a (k + 1)‖) *
      (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) ≤
      (2 * (‖x₁ N₀‖ * ‖x₂ N₀‖)) * (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) := by
    have h1 : (2 : ℝ) ^ m * (‖casoratian x₁ x₂ 0‖ * ∏ k ∈ Finset.range N₀, ‖a (k + 1)‖) *
        (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) =
        (2 : ℝ) ^ m * ‖casoratian x₁ x₂ (N₀ + m)‖ := by
      rw [hcas_norm, hsplit]; ring
    have h2 : (2 : ℝ) ^ m * ‖casoratian x₁ x₂ (N₀ + m)‖ ≤
        (2 : ℝ) ^ m * (2 * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖)) :=
      mul_le_mul_of_nonneg_left hcas_ub (by positivity)
    have h3 : (2 : ℝ) ^ m * (2 * (‖x₁ (N₀ + m)‖ * ‖x₂ (N₀ + m)‖)) ≤
        (2 * (‖x₁ N₀‖ * ‖x₂ N₀‖)) * (∏ i ∈ Finset.range m, ‖a (N₀ + 1 + i)‖) := by
      have hp := mul_le_mul_of_nonneg_left (hprod_le m) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  linarith [le_of_mul_le_mul_right hcomb htail_pos, hM m (le_max_left M 1)]

end DiagonallyDominant

end LinearRecurrence
