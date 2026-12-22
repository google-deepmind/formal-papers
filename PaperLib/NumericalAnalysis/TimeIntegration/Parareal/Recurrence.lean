module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Parareal Error Recurrence and Generating-Function Binomial Bounds

General discrete two-parameter Parareal error recurrence, comparison principles, negative-binomial
power series identities, finite Mean Value Theorem binomial coefficient estimates, and closed-form
binomial-plus-defect recurrence bounds.

## Main declarations

- `NumericalAnalysis.Parareal.pararealRecurrence`,
  `NumericalAnalysis.Parareal.pararealRecurrence_nonneg`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence_of_le`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence_of_le_of_lt`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence_of_nonneg_init`,
  `NumericalAnalysis.Parareal.le_zero_of_parareal_step_le`.
- `NumericalAnalysis.Parareal.inv_one_sub_pow_hasSum`,
  `NumericalAnalysis.Parareal.inv_one_sub_pow_eq_tsum`,
  `NumericalAnalysis.Parareal.binomial_bound_one`,
  `NumericalAnalysis.Parareal.sum_choose_mul_pow_le_mvt`,
  `NumericalAnalysis.Parareal.binomial_bound_two`,
  `NumericalAnalysis.Parareal.pararealRecurrence_le_self`,
  `NumericalAnalysis.Parareal.pararealRecurrence_le`,
  `NumericalAnalysis.Parareal.le_parareal_binomial_of_general_init`,
  `NumericalAnalysis.Parareal.le_parareal_binomial_of_zero_bound`,
  `NumericalAnalysis.Parareal.pararealRecurrence_le_add_pow`,
  `NumericalAnalysis.Parareal.le_pararealRecurrence_subdiag_add_pow`.
- `NumericalAnalysis.Parareal.pararealHomog`, `NumericalAnalysis.Parareal.pararealInhomog`,
  `NumericalAnalysis.Parareal.pararealRecurrence_eq_pararealInhomog`,
  `NumericalAnalysis.Parareal.pararealRecurrence_zero_delta`,
  `NumericalAnalysis.Parareal.pararealHomog_one_right`,
  `NumericalAnalysis.Parareal.pararealHomog_le_choose_mul_max_pow`,
  `NumericalAnalysis.Parareal.pararealHomog_nonneg`,
  `NumericalAnalysis.Parareal.pararealInhomog_nonneg`,
  `NumericalAnalysis.Parareal.pararealHomog_mono_params`,
  `NumericalAnalysis.Parareal.pararealInhomog_mono_params`,
  `NumericalAnalysis.Parareal.pararealHomog_mono_right`,
  `NumericalAnalysis.Parareal.pararealInhomog_mono_right`.

## References

* Juliane Rosemeier, Terry Haut, Beth Wingate, *Multi-level Parareal algorithm with Averaging
  for Oscillatory Problems*, arXiv:2211.17239 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.Parareal

/-! ### Discrete Parareal Recurrence -/

section Recurrence

/-- Discrete two-parameter Parareal error recurrence `e n k` at slice `n` and iteration `k`. -/
@[expose] def pararealRecurrence (α β γ δ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, 0 => γ + β * pararealRecurrence α β γ δ n 0
  | n + 1, k + 1 =>
    α * pararealRecurrence α β γ δ n k + β * pararealRecurrence α β γ δ n (k + 1) + δ

lemma pararealRecurrence_def (α β γ δ : ℝ) (n k : ℕ) :
    pararealRecurrence α β γ δ n k =
      match n, k with
      | 0, _ => 0
      | m + 1, 0 => γ + β * pararealRecurrence α β γ δ m 0
      | m + 1, j + 1 =>
        α * pararealRecurrence α β γ δ m j + β * pararealRecurrence α β γ δ m (j + 1) + δ := by
  cases n <;> cases k <;> rfl

@[simp, grind =] lemma pararealRecurrence_zero_left (α β γ δ : ℝ) (k : ℕ) :
    pararealRecurrence α β γ δ 0 k = 0 := rfl

@[simp, grind =] lemma pararealRecurrence_succ_zero (α β γ δ : ℝ) (n : ℕ) :
    pararealRecurrence α β γ δ (n + 1) 0 = γ + β * pararealRecurrence α β γ δ n 0 := rfl

@[simp, grind =] lemma pararealRecurrence_succ_succ (α β γ δ : ℝ) (n k : ℕ) :
    pararealRecurrence α β γ δ (n + 1) (k + 1) =
      α * pararealRecurrence α β γ δ n k + β * pararealRecurrence α β γ δ n (k + 1) + δ := rfl

/-- Nonnegativity of `pararealRecurrence` under nonnegative parameters `α, β, γ, δ ≥ 0`. -/
theorem pararealRecurrence_nonneg {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (n k : ℕ) : 0 ≤ pararealRecurrence α β γ δ n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp only [pararealRecurrence_succ_zero]; exact add_nonneg hγ (mul_nonneg hβ (ih 0))
    | succ k =>
      simp only [pararealRecurrence_succ_succ]
      exact add_nonneg (add_nonneg (mul_nonneg hα (ih k)) (mul_nonneg hβ (ih (k + 1)))) hδ

/-- Finite-horizon comparison principle for `pararealRecurrence` up to horizon `N`. -/
theorem le_pararealRecurrence_of_le {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {e : ℕ → ℕ → ℝ}
    {N : ℕ} (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ n < N, e (n + 1) 0 ≤ γ + β * e n 0)
    (hstep : ∀ n < N, ∀ k, e (n + 1) (k + 1) ≤ α * e n k + β * e n (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    e n k ≤ pararealRecurrence α β γ δ n k := by
  induction n generalizing k with
  | zero => simpa using h0 k
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    cases k with
    | zero =>
      refine (hk0 n hn_lt).trans ?_; rw [pararealRecurrence_succ_zero]; gcongr; exact ih hn_lt.le 0
    | succ k =>
      refine (hstep n hn_lt k).trans ?_; rw [pararealRecurrence_succ_succ]
      gcongr <;> exact ih hn_lt.le _

/-- Global comparison principle for `pararealRecurrence` for all `n, k : ℕ`. -/
theorem le_pararealRecurrence {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {e : ℕ → ℕ → ℝ}
    (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ n, e (n + 1) 0 ≤ γ + β * e n 0)
    (hstep : ∀ n k, e (n + 1) (k + 1) ≤ α * e n k + β * e n (k + 1) + δ) (n k : ℕ) :
    e n k ≤ pararealRecurrence α β γ δ n k :=
  le_pararealRecurrence_of_le hα hβ h0 (fun m _ ↦ hk0 m) (fun m _ ↦ hstep m) le_rfl k

/-- Finite-horizon two-parameter comparison principle indexed as `(sweep k ≤ K, slice i ≤ N)`
with coarse amplification `B` and defect amplification `A`. -/
theorem le_pararealRecurrence_of_le_of_lt {A B γ Λ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {E : ℕ → ℕ → ℝ} {K N : ℕ} (h0 : ∀ k ≤ K, E k 0 ≤ 0)
    (hinit : ∀ i < N, E 0 (i + 1) ≤ B * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrence A B γ Λ i k := by
  induction i generalizing k with
  | zero => simpa using h0 k hk
  | succ i ih =>
    have hi_lt : i < N := Nat.lt_of_succ_le hi
    cases k with
    | zero =>
      rw [pararealRecurrence_succ_zero]
      have h1 := hinit i hi_lt
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.zero_le K) hi_lt.le) hB
      linarith
    | succ k =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      refine (hstep k hk_lt i hi_lt).trans ?_
      rw [pararealRecurrence_succ_succ]
      have h1 := mul_le_mul_of_nonneg_left (ih hk hi_lt.le) hB
      have h2 := mul_le_mul_of_nonneg_left (ih hk_lt.le hi_lt.le) hA
      linarith

/-- Finite-horizon `(K, N)` comparison principle with relaxed initial growth `β₀ ≤ B` when
`0 ≤ E 0 i` for `i < N`. -/
theorem le_pararealRecurrence_of_nonneg_init {A B β₀ γ Λ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hβ₀ : β₀ ≤ B) {E : ℕ → ℕ → ℝ} {K N : ℕ} (hE0 : ∀ i < N, 0 ≤ E 0 i)
    (h0 : ∀ k ≤ K, E k 0 ≤ 0) (hinit : ∀ i < N, E 0 (i + 1) ≤ β₀ * E 0 i + γ)
    (hstep : ∀ k < K, ∀ i < N, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i + Λ)
    {k i : ℕ} (hk : k ≤ K) (hi : i ≤ N) :
    E k i ≤ pararealRecurrence A B γ Λ i k := by
  refine le_pararealRecurrence_of_le_of_lt hA hB h0 (fun m hm ↦ ?_) hstep hk hi
  linarith [hinit m hm, mul_le_mul_of_nonneg_right hβ₀ (hE0 m hm)]

/-- Subdiagonal non-positivity for homogeneous two-parameter recurrences (`Λ = 0`): if `A, B ≥ 0`,
`E k 0 ≤ 0`, and `E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i`, then `E k i ≤ 0` for all
`i ≤ k`. -/
theorem le_zero_of_parareal_step_le {E : ℕ → ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ k, E k 0 ≤ 0)
    (hstep : ∀ k i, E (k + 1) (i + 1) ≤ B * E (k + 1) i + A * E k i)
    {k i : ℕ} (hik : i ≤ k) :
    E k i ≤ 0 := by
  induction i generalizing k with
  | zero => exact h0 k
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hik' : i ≤ k := Nat.le_of_succ_le_succ hik
      have h1 := hstep k i
      have h2 : B * E (k + 1) i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB (ih (Nat.le_succ_of_le hik'))
      have h3 : A * E k i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (ih hik')
      linarith

end Recurrence

/-! ### Generating-Function and Binomial Recurrence Bounds -/

section GeneratingFunctions

private lemma choose_add_eq_choose_right (k j : ℕ) : (k + j).choose j = (j + k).choose k := by
  have h := Nat.choose_symm (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel] at h
  rw [add_comm k j, h]

/-- Negative-binomial power series `HasSum` identity for `(1 - x)⁻¹ ^ (k + 1)` when `|x| < 1`. -/
theorem inv_one_sub_pow_hasSum {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    HasSum (fun j ↦ ((k + j).choose j : ℝ) * x ^ j) ((1 - x)⁻¹ ^ (k + 1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (r := x) k
    (by simpa [Real.norm_eq_abs] using hx)
  simp_rw [← choose_add_eq_choose_right] at h
  simpa [one_div, inv_pow] using h

/-- Negative-binomial `tsum` formula `(1 - x)⁻¹ ^ (k + 1) = ∑' j, ((k + j).choose j : ℝ) * x ^ j`
for `|x| < 1`. -/
theorem inv_one_sub_pow_eq_tsum {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    (1 - x)⁻¹ ^ (k + 1) = ∑' j, ((k + j).choose j : ℝ) * x ^ j :=
  (inv_one_sub_pow_hasSum hx k).tsum_eq.symm

private lemma hasSum_shifted_choose_mul_pow {c β ζ : ℝ} (hβ : 1 ≤ β)
    (hζ : 0 < ζ) (hβζ : β * ζ < 1) (r : ℕ) :
    HasSum
      (fun j ↦ if r + 1 ≤ j then (j.choose (r + 1) : ℝ) * c * β ^ (j - r - 1) * ζ ^ j else 0)
      (c * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) := by
  let f : ℕ → ℝ := fun j ↦
    if r + 1 ≤ j then (j.choose (r + 1) : ℝ) * c * β ^ (j - r - 1) * ζ ^ j else 0
  have habs : |β * ζ| < 1 := (abs_of_pos (mul_pos (by linarith) hζ)).trans_lt hβζ
  have hs := (inv_one_sub_pow_hasSum habs (r + 1)).mul_left (c * ζ ^ (r + 1))
  have hrange : ∑ i ∈ Finset.range (r + 1), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (by rw [Finset.mem_range] at hi; omega)
  change HasSum f _
  rw [← add_zero (c * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)), ← hrange,
    ← hasSum_nat_add_iff (f := f) (r + 1)]
  refine hs.congr_fun fun m ↦ ?_
  dsimp only [f]
  rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left (r + 1) m)).elim),
    show m + (r + 1) - r - 1 = m by omega, ← choose_add_eq_choose_right (r + 1) m,
    mul_pow, pow_add]
  ring

/-- First generating-function binomial bound for `1 ≤ β`, `0 < ζ`, `β * ζ < 1`, `0 ≤ γ`,
`0 ≤ α`. -/
theorem binomial_bound_one {α β γ ζ : ℝ} (hβ : 1 ≤ β) (hζ : 0 < ζ) (hβζ : β * ζ < 1)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (k : ℕ) :
    γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1)) ≤
      ∑' j, if k + 1 ≤ j then
        (j.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (j - k - 1) * ζ ^ j else 0 := by
  have hζ_le : ζ ≤ β * ζ := le_mul_of_one_le_left hζ.le hβ
  have h1mβζ : 0 < 1 - β * ζ := sub_pos.mpr hβζ
  have hden_pos : 0 < (1 - β * ζ) * (1 - β * ζ) ^ (k + 1) :=
    mul_pos h1mβζ (pow_pos h1mβζ (k + 1))
  have hden_le : (1 - β * ζ) * (1 - β * ζ) ^ (k + 1) ≤ (1 - ζ) * (1 - β * ζ) ^ (k + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1mβζ.le (k + 1))
  have hs := hasSum_shifted_choose_mul_pow (c := γ * α ^ k) hβ hζ hβζ k
  calc γ * α ^ k * ζ ^ (k + 1) / ((1 - ζ) * (1 - β * ζ) ^ (k + 1))
      ≤ γ * α ^ k * ζ ^ (k + 1) / ((1 - β * ζ) * (1 - β * ζ) ^ (k + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ = γ * α ^ k * ζ ^ (k + 1) * (1 - β * ζ)⁻¹ ^ (k + 2) := by
        rw [inv_pow, ← pow_succ', div_eq_mul_inv]
    _ = _ := by simpa [mul_assoc] using hs.tsum_eq.symm

/-- Finite Mean Value Theorem coefficient bound: for `0 ≤ α`, `1 ≤ β`, and `n k : ℕ`, there
exists `α₀ ∈ Set.Icc 0 (α / β)` (hence `α₀ ∈ Set.Icc 0 α` and `β * (1 + α₀) ≤ β + α`) bounding
the truncated binomial sum by `n * β ^ (n - 1) * (1 + α₀) ^ (n - 1)`. -/
theorem sum_choose_mul_pow_le_mvt {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (n k : ℕ) :
    ∃ α₀ ∈ Set.Icc 0 (α / β),
      ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
        (n : ℝ) * β ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  have hβ_pos : 0 < β := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, ⟨le_rfl, div_nonneg hα hβ_pos.le⟩, by simp⟩
  · have hsub_le :
        ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
          ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_right k n))
        (fun _ _ _ ↦ by positivity)
    rcases hα.eq_or_lt with rfl | hα_pos
    · refine ⟨0, ⟨le_rfl, by simp⟩, hsub_le.trans_eq ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      rw [Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range m,
          (((m + 1).choose (x + 2) : ℝ) * (0 : ℝ) ^ (x + 1) * β ^ (m - (x + 1))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [pow_succ]
      simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ (β + t) ^ n) (Set.Icc 0 α) := by fun_prop
      have hderiv : ∀ t ∈ Set.Ioo 0 α,
          HasDerivAt (fun x : ℝ ↦ (β + x) ^ n) ((n : ℝ) * (β + t) ^ (n - 1)) t := by
        intro t _
        have hb : HasDerivAt (fun x : ℝ ↦ β + x) 1 t := (hasDerivAt_id' t).const_add β
        convert hb.pow n using 1; simp
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (β + t) ^ n)
        (fun t : ℝ ↦ (n : ℝ) * (β + t) ^ (n - 1)) hα_pos hcont hderiv
      have hbinom : (β + α) ^ n - β ^ n =
          α * ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) := by
        rw [add_comm β α, add_pow α β n, Finset.sum_range_succ']
        have h0 : α ^ 0 * β ^ (n - 0) * (n.choose 0 : ℝ) = β ^ n := by simp
        rw [h0, add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show n - (r + 1) = n - 1 - r by omega, pow_succ']; ring
      have hsum_eq :
          ∑ r ∈ Finset.range n, (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) =
            (n : ℝ) * (β + c) ^ (n - 1) := by
        rw [add_zero, sub_zero] at hc_eq
        have hmul : α * ((n : ℝ) * (β + c) ^ (n - 1)) = (β + α) ^ n - β ^ n := by
          rw [hc_eq, mul_div_cancel₀ _ hα_pos.ne']
        rw [hbinom] at hmul
        exact (mul_left_cancel₀ hα_pos.ne' hmul).symm
      refine ⟨c / β, ⟨div_nonneg hc_mem.1.le hβ_pos.le,
        div_le_div_of_nonneg_right hc_mem.2.le hβ_pos.le⟩, hsub_le.trans_eq ?_⟩
      rw [hsum_eq, mul_assoc, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hβ_pos.ne']

/-- Second generating-function binomial bound under the sharp summability guards
`β * ζ < 1` and `α * ζ / (1 - β * ζ) < 1` (with `1 ≤ β`, `0 < ζ`, `0 ≤ α`, `0 ≤ δ`). -/
theorem binomial_bound_two {α β δ ζ : ℝ} (hβ : 1 ≤ β) (hζ : 0 < ζ)
    (hβζ : β * ζ < 1) (hαζ : α * ζ / (1 - β * ζ) < 1) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (k : ℕ) :
    ∃ α₀ : ℕ → ℝ, (∀ n, α₀ n ∈ Set.Icc 0 α) ∧
      δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) ≤
        ∑' n : ℕ, if 1 ≤ n then
          (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n else 0 := by
  classical
  have hβ_pos : 0 < β := by linarith
  have h1mβζ : 0 < 1 - β * ζ := sub_pos.mpr hβζ
  have hβαζ : (β + α) * ζ < 1 := by
    have hlt : α * ζ < 1 - β * ζ := (div_lt_one h1mβζ).mp hαζ
    linarith
  have hinv_le : (1 - ζ)⁻¹ ≤ (1 - β * ζ)⁻¹ :=
    inv_anti₀ h1mβζ (by linarith [le_mul_of_one_le_left hζ.le hβ])
  let g : ℕ → ℕ → ℝ := fun r n ↦
    if r + 1 ≤ n then (n.choose (r + 1) : ℝ) * (δ * α ^ r) * β ^ (n - r - 1) * ζ ^ n else 0
  have hg_hasSum : ∀ r : ℕ,
      HasSum (g r) (δ * α ^ r * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) :=
    fun r ↦ hasSum_shifted_choose_mul_pow (c := δ * α ^ r) hβ hζ hβζ r
  have hg_summable : ∀ r : ℕ, Summable (g r) := fun r ↦ (hg_hasSum r).summable
  have hchoose := fun n ↦ sum_choose_mul_pow_le_mvt hα hβ n k
  let α₀ : ℕ → ℝ := fun n ↦ (hchoose n).choose
  have hα₀_div : ∀ n, α₀ n ∈ Set.Icc 0 (α / β) := fun n ↦ (hchoose n).choose_spec.1
  have hα₀_mem : ∀ n, α₀ n ∈ Set.Icc 0 α := fun n ↦
    ⟨(hα₀_div n).1, (hα₀_div n).2.trans (div_le_self hα hβ)⟩
  have hα₀_le : ∀ n,
      ∑ r ∈ Finset.range (min k n), (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) ≤
        (n : ℝ) * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) :=
    fun n ↦ (hchoose n).choose_spec.2
  let rhs : ℕ → ℝ := fun n ↦
    if 1 ≤ n then (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n else 0
  let dom : ℕ → ℝ := fun n ↦
    if 1 ≤ n then (n : ℝ) * δ * (β + α) ^ (n - 1) * ζ ^ n else 0
  have hdom_summable : Summable dom := by
    have habs : |(β + α) * ζ| < 1 := (abs_of_nonneg (by positivity)).trans_lt hβαζ
    rw [← summable_nat_add_iff 1]
    refine ((inv_one_sub_pow_hasSum habs 1).summable.mul_left (δ * ζ)).congr fun m ↦ ?_
    have hm_choose : ((1 + m).choose m : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      rw [choose_add_eq_choose_right, Nat.choose_one_right]
    simp only [dom, le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, hm_choose]
    rw [mul_pow, pow_succ]; ring
  have hrhs_summable : Summable rhs := by
    refine hdom_summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · by_cases hn : 1 ≤ n
      · have h0 : 0 ≤ α₀ n := (hα₀_mem n).1; simp only [rhs, hn, ↓reduceIte]; positivity
      · simp [rhs, hn]
    · by_cases hn : 1 ≤ n
      · have hmem := hα₀_div n; simp only [rhs, dom, hn, ↓reduceIte]
        have hmul_le : β * (1 + α₀ n) ≤ β + α := by
          have hle := mul_le_mul_of_nonneg_left hmem.2 hβ_pos.le
          rw [mul_div_cancel₀ _ hβ_pos.ne'] at hle
          linarith
        have hpow : β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) ≤ (β + α) ^ (n - 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg hβ_pos.le (by linarith [hmem.1])) hmul_le (n - 1)
        calc (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀ n) ^ (n - 1) * ζ ^ n
            = (n : ℝ) * δ * (β ^ (n - 1) * (1 + α₀ n) ^ (n - 1)) * ζ ^ n := by ring
          _ ≤ (n : ℝ) * δ * (β + α) ^ (n - 1) * ζ ^ n := by gcongr
      · simp [rhs, dom, hn]
  have hpt : ∀ n, ∑ r ∈ Finset.range k, g r n ≤ rhs n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [g, rhs]
    · have hfilter : ∑ r ∈ Finset.range k, g r n =
          δ * ζ ^ n * ∑ r ∈ Finset.range (min k n),
            (n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r) := by
        have hrew : ∀ r ∈ Finset.range k,
            g r n = if r < n then
              δ * ζ ^ n * ((n.choose (r + 1) : ℝ) * α ^ r * β ^ (n - 1 - r)) else 0 := by
          intro r _
          by_cases hrn : r + 1 ≤ n
          · have hr_lt : r < n := hrn
            simp only [g, hrn, hr_lt, ↓reduceIte, show n - r - 1 = n - 1 - r by omega]; ring
          · have hnot : ¬ r < n := by omega
            simp [g, hnot]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.mul_sum]
        congr 1; ext r; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      have hn1 : 1 ≤ n := hn_pos
      rw [hfilter]; simp only [rhs, hn1, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (hα₀_le n) (by positivity)).trans_eq (by ring)
  refine ⟨α₀, hα₀_mem, ?_⟩
  have hsum_le :
      δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) ≤
        ∑ r ∈ Finset.range k, ∑' n, g r n := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) :=
      Finset.sum_nonneg fun _ _ ↦ div_nonneg (by positivity) (by positivity)
    calc δ * ζ / (1 - ζ) * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1)
        = (δ * ζ) * (1 - ζ)⁻¹ * ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) := by
          rw [div_eq_mul_inv]
      _ ≤ (δ * ζ) * (1 - β * ζ)⁻¹ *
            ∑ r ∈ Finset.range k, (α * ζ) ^ r / (1 - β * ζ) ^ (r + 1) := by gcongr
      _ = ∑ r ∈ Finset.range k, (δ * α ^ r * ζ ^ (r + 1) * (1 - β * ζ)⁻¹ ^ (r + 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [div_eq_mul_inv, mul_pow, ← inv_pow, pow_succ' ζ r,
            show (1 - β * ζ)⁻¹ ^ (r + 2) = (1 - β * ζ)⁻¹ * (1 - β * ζ)⁻¹ ^ (r + 1) by
              rw [← pow_succ']]; ring
      _ = ∑ r ∈ Finset.range k, ∑' n, g r n :=
          Finset.sum_congr rfl fun r _ ↦ (hg_hasSum r).tsum_eq.symm
  have hswap : ∑ r ∈ Finset.range k, ∑' n, g r n = ∑' n, ∑ r ∈ Finset.range k, g r n :=
    (Summable.tsum_finsetSum (fun r _ ↦ hg_summable r)).symm
  have hfin_sum : Summable (fun n ↦ ∑ r ∈ Finset.range k, g r n) :=
    summable_sum fun r _ ↦ hg_summable r
  exact hsum_le.trans (hswap ▸ hfin_sum.tsum_le_tsum hpt hrhs_summable)

private lemma delta_recurrence_step {α β δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hδ : 0 ≤ δ) (m : ℕ) :
    α * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
      β * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ ≤
      ((m + 1 : ℕ) : ℝ) * δ * β ^ m * (1 + α) ^ m := by
  have h1pα : 1 ≤ 1 + α := le_add_of_nonneg_right hα
  rcases m with _ | m
  · simp
  · have hαpβ : α + β ≤ β * (1 + α) := by nlinarith
    have h1_le : 1 ≤ β ^ (m + 1) * (1 + α) ^ (m + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) (one_le_pow₀ h1pα)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc α * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) +
          β * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) + δ
        = (α + β) * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) + δ * 1 := by ring
      _ ≤ (β * (1 + α)) * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m) +
            δ * (β ^ (m + 1) * (1 + α) ^ (m + 1)) := by gcongr
      _ = (m + 1 + 1 : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by
          rw [pow_succ' β m, pow_succ' (1 + α) m]; ring

/-- Explicit binomial-plus-defect upper bound on `pararealRecurrence α β γ δ n k` with `α₀ = α`
for all `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, `0 ≤ δ`, and `n k : ℕ`. -/
theorem pararealRecurrence_le_self {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (n k : ℕ) :
    pararealRecurrence α β γ δ n k ≤
      (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α) ^ (n - 1) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    have hβ_pos : 0 ≤ β := by linarith
    have h1pα : 1 ≤ 1 + α := le_add_of_nonneg_right hα
    cases k with
    | zero =>
      rw [pararealRecurrence_succ_zero]
      rcases m with _ | m
      · simp only [pararealRecurrence_zero_left, mul_zero, add_zero, zero_add, Nat.choose_self,
          Nat.cast_one, one_mul, pow_zero, mul_one, tsub_zero, tsub_self]
        exact le_add_of_nonneg_right (by positivity)
      · have hβ_pow : 1 ≤ β ^ (m + 1) := one_le_pow₀ hβ
        have hγ_part : γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1)) ≤
            ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) := by
          simp only [Nat.choose_one_right, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          calc γ + β * ((m + 1 : ℝ) * γ * β ^ m)
              = γ * 1 + (m + 1 : ℝ) * γ * (β * β ^ m) := by ring
            _ ≤ γ * β ^ (m + 1) + (m + 1 : ℝ) * γ * β ^ (m + 1) := by
                rw [← pow_succ']; gcongr
            _ = (m + 2 : ℝ) * γ * β ^ (m + 1) := by ring
        have hδ_part : β * (((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) ≤
            ((m + 2 : ℕ) : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          calc β * ((m + 1 : ℝ) * δ * β ^ m * (1 + α) ^ m)
              = (m + 1 : ℝ) * δ * (β * β ^ m) * (1 + α) ^ m := by ring
            _ ≤ (m + 2 : ℝ) * δ * β ^ (m + 1) * ((1 + α) ^ m * (1 + α)) := by
                rw [← pow_succ']
                refine mul_le_mul ?_ (le_mul_of_one_le_right (by positivity) h1pα) (by positivity)
                  (by positivity)
                gcongr; linarith
            _ = (m + 2 : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) := by rw [← pow_succ]
        calc γ + β * pararealRecurrence α β γ δ (m + 1) 0
            ≤ γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1) +
                ((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) := by
              gcongr; exact ih 0
          _ = (γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1))) +
                β * (((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1)) := by ring
          _ ≤ ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) +
                ((m + 2 : ℕ) : ℝ) * δ * β ^ (m + 1) * (1 + α) ^ (m + 1) :=
              add_le_add hγ_part hδ_part
    | succ j =>
      rw [pararealRecurrence_succ_succ]
      have hγ_part :
          α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
            β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1)) ≤
            ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) := by
        rcases lt_trichotomy m (j + 1) with hm_lt | rfl | hm_gt
        · rw [Nat.choose_eq_zero_of_lt hm_lt, Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
        · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero,
            show j + 1 - j - 1 = 0 by omega, show j + 1 + 1 - (j + 1) - 1 = 0 by omega,
            pow_zero, mul_one]
          rw [pow_succ']; linarith
        · have hpow_β : β * β ^ (m - (j + 1) - 1) = β ^ (m - j - 1) := by
            rw [← pow_succ', show m - (j + 1) - 1 + 1 = m - j - 1 by omega]
          rw [show m + 1 - (j + 1) - 1 = m - j - 1 by omega]
          refine le_of_eq ?_
          calc α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))
              = (m.choose (j + 1) : ℝ) * γ * (α * α ^ j) * β ^ (m - j - 1) +
                  (m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) *
                    (β * β ^ (m - (j + 1) - 1)) := by ring
            _ = ((m.choose (j + 1) + m.choose (j + 2) : ℕ) : ℝ) * γ * α ^ (j + 1) *
                  β ^ (m - j - 1) := by rw [← pow_succ', hpow_β, Nat.cast_add]; ring
            _ = ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - j - 1) := by
                rw [Nat.choose_succ_succ m (j + 1)]
      have hδ_part := delta_recurrence_step hα hβ hδ m
      calc α * pararealRecurrence α β γ δ m j + β * pararealRecurrence α β γ δ m (j + 1) + δ
          ≤ α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
              β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1) +
                (m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ := by
            gcongr
            · exact ih j
            · exact ih (j + 1)
        _ = (α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))) +
              (α * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) +
                β * ((m : ℝ) * δ * β ^ (m - 1) * (1 + α) ^ (m - 1)) + δ) := by ring
        _ ≤ ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) +
              ((m + 1 : ℕ) : ℝ) * δ * β ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1) := by
            simpa only [Nat.add_sub_cancel] using add_le_add hγ_part hδ_part

/-- Explicit binomial-plus-defect upper bound on `pararealRecurrence α β γ δ n k` with
existential `α₀ ∈ Set.Icc 0 α` for all `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, `0 ≤ δ`, and `n k : ℕ`. -/
theorem pararealRecurrence_le {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (n k : ℕ) :
    ∃ α₀ ∈ Set.Icc 0 α,
      pararealRecurrence α β γ δ n k ≤
        (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
          (n : ℝ) * δ * β ^ (n - 1) * (1 + α₀) ^ (n - 1) :=
  ⟨α, ⟨hα, le_rfl⟩, pararealRecurrence_le_self hα hβ hγ hδ n k⟩

/-- General-initialization binomial-plus-defect recurrence comparison with `max 1 β`, allowing
nonnegative `0 ≤ β` and arbitrary `e 0 0 ≤ γ₀` (without requiring `e 0 0 ≤ 0`). -/
theorem le_parareal_binomial_of_general_init {α β γ₀ δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 ≤ δ) {e : ℕ → ℕ → ℝ} {N : ℕ}
    (h0 : ∀ k, e 0 (k + 1) ≤ 0) (hk0 : ∀ m ≤ N, e m 0 ≤ γ₀ * (max 1 β) ^ m)
    (hstep : ∀ m < N, ∀ k, e (m + 1) (k + 1) ≤ α * e m k + β * e m (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    e n k ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * (max 1 β) ^ (n - k) +
        (n : ℝ) * δ * (max 1 β) ^ (n - 1) * (1 + α) ^ (n - 1) := by
  let M := max 1 β
  have hM1 : 1 ≤ M := le_max_left 1 β
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      simpa [M] using hk0 0 (Nat.zero_le N)
    | succ k =>
      refine (h0 k).trans ?_
      simp
  | succ m ih =>
    have hm_le : m ≤ N := (Nat.le_succ m).trans hn
    have hm_lt : m < N := Nat.lt_of_succ_le hn
    cases k with
    | zero =>
      refine (hk0 (m + 1) hn).trans ?_
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ j =>
      have hγ_part :
          α * ((m.choose j : ℝ) * γ₀ * α ^ j * M ^ (m - j)) +
            M * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1))) ≤
            ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m + 1 - (j + 1)) := by
        rcases lt_trichotomy m j with hm_lt_j | rfl | hm_gt_j
        · rw [Nat.choose_eq_zero_of_lt hm_lt_j, Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
        · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero,
            tsub_self, pow_zero, mul_one]
          rw [pow_succ']; linarith
        · have hpow_M : M * M ^ (m - (j + 1)) = M ^ (m - j) := by
            rw [← pow_succ', show m - (j + 1) + 1 = m - j by omega]
          rw [show m + 1 - (j + 1) = m - j by omega]
          refine le_of_eq ?_
          calc α * ((m.choose j : ℝ) * γ₀ * α ^ j * M ^ (m - j)) +
                M * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1)))
              = (m.choose j : ℝ) * γ₀ * (α * α ^ j) * M ^ (m - j) +
                  (m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * (M * M ^ (m - (j + 1))) := by
                ring
            _ = ((m.choose j + m.choose (j + 1) : ℕ) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - j) := by
                rw [← pow_succ', hpow_M, Nat.cast_add]; ring
            _ = ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - j) := by
                rw [Nat.choose_succ_succ m j]
      have hδ_part := delta_recurrence_step hα hM1 hδ m
      have hrhs_nn :
          0 ≤ (m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1)) +
            (m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1) := by positivity
      have hβ_le : β * e m (j + 1) ≤
          M * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1)) +
            (m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) :=
        (mul_le_mul_of_nonneg_left (ih hm_le (j + 1)) hβ).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 β) hrhs_nn)
      have hα_le : α * e m j ≤
          α * ((m.choose j : ℝ) * γ₀ * α ^ j * M ^ (m - j) +
            (m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left (ih hm_le j) hα
      calc e (m + 1) (j + 1)
          ≤ α * e m j + β * e m (j + 1) + δ := hstep m hm_lt j
        _ ≤ α * ((m.choose j : ℝ) * γ₀ * α ^ j * M ^ (m - j) +
                (m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) +
              M * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1)) +
                (m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) + δ := by linarith
        _ = (α * ((m.choose j : ℝ) * γ₀ * α ^ j * M ^ (m - j)) +
                M * ((m.choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m - (j + 1)))) +
              (α * ((m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) +
                M * ((m : ℝ) * δ * M ^ (m - 1) * (1 + α) ^ (m - 1)) + δ) := by ring
        _ ≤ ((m + 1).choose (j + 1) : ℝ) * γ₀ * α ^ (j + 1) * M ^ (m + 1 - (j + 1)) +
              ((m + 1 : ℕ) : ℝ) * δ * M ^ (m + 1 - 1) * (1 + α) ^ (m + 1 - 1) := by
            simpa only [Nat.add_sub_cancel] using add_le_add hγ_part hδ_part

/-- Binomial-plus-defect recurrence comparison when a direct bound `e n 0 ≤ γ₀ * β ^ n` on the
`k = 0` initial rollout is available (producing `(n.choose k) * γ₀ * α ^ k * β ^ (n - k)`). -/
theorem le_parareal_binomial_of_zero_bound {α β γ₀ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β)
    (hγ₀ : 0 ≤ γ₀) (hδ : 0 ≤ δ) {e : ℕ → ℕ → ℝ} {N : ℕ}
    (h0 : ∀ k, e 0 k ≤ 0) (hk0 : ∀ m ≤ N, e m 0 ≤ γ₀ * β ^ m)
    (hstep : ∀ m < N, ∀ k, e (m + 1) (k + 1) ≤ α * e m k + β * e m (k + 1) + δ)
    {n : ℕ} (hn : n ≤ N) (k : ℕ) :
    e n k ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * β ^ (n - k) +
        (n : ℝ) * δ * β ^ (n - 1) * (1 + α) ^ (n - 1) := by
  have hmax : max 1 β = β := max_eq_right hβ
  have hres := le_parareal_binomial_of_general_init hα (zero_le_one.trans hβ) hγ₀ hδ
    (fun k ↦ h0 (k + 1)) (fun m hm ↦ (hk0 m hm).trans_eq (by rw [hmax])) hstep hn k
  simpa only [hmax] using hres

/-- Tight linear-in-`n` forcing upper bound `(α + β) ^ (n - 1) * δ` on
`pararealRecurrence α β γ δ n k` when `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, and `0 ≤ δ`. -/
theorem pararealRecurrence_le_add_pow {α β γ δ : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) (n k : ℕ) :
    pararealRecurrence α β γ δ n k ≤
      (n.choose (k + 1) : ℝ) * γ * α ^ k * β ^ (n - k - 1) +
        (n : ℝ) * (α + β) ^ (n - 1) * δ := by
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hαβ1 : 1 ≤ α + β := by linarith
  have hαβ0 : 0 ≤ α + β := zero_le_one.trans hαβ1
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero =>
      rw [pararealRecurrence_succ_zero]
      rcases m with _ | m
      · simp only [pararealRecurrence_zero_left, mul_zero, add_zero, zero_add, Nat.choose_self,
          Nat.cast_one, one_mul, pow_zero, mul_one, tsub_self]
        exact le_add_of_nonneg_right hδ
      · have hγ_part : γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1)) ≤
            ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) := by
          simp only [Nat.choose_one_right, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
          have hβ_pow : 1 ≤ β ^ (m + 1) := one_le_pow₀ hβ
          calc γ + β * ((m + 1 : ℝ) * γ * β ^ m)
              = γ * 1 + (m + 1 : ℝ) * γ * (β * β ^ m) := by ring
            _ ≤ γ * β ^ (m + 1) + (m + 1 : ℝ) * γ * β ^ (m + 1) := by
                rw [← pow_succ']; gcongr
            _ = (m + 2 : ℝ) * γ * β ^ (m + 1) := by ring
        have hδ_part : β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ) ≤
            ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * δ := by
          have hβ_le : β ≤ α + β := by linarith
          have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (m + 1)
          calc β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ)
              ≤ (α + β) * (((m + 2 : ℕ) : ℝ) * (α + β) ^ m * δ) := by
                refine mul_le_mul hβ_le ?_ (by positivity) hαβ0
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hm_le (pow_nonneg hαβ0 m)) hδ
            _ = ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * δ := by rw [pow_succ']; ring
        have hih := ih 0
        simp only [Nat.add_sub_cancel] at hih
        calc γ + β * pararealRecurrence α β γ δ (m + 1) 0
            ≤ γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1) +
                ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ) := by gcongr
          _ = (γ + β * (((m + 1).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 1 - 0 - 1))) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ) := by ring
          _ ≤ ((m + 2).choose 1 : ℝ) * γ * α ^ 0 * β ^ (m + 2 - 0 - 1) +
                ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * δ := add_le_add hγ_part hδ_part
    | succ j =>
      rw [pararealRecurrence_succ_succ]
      have hγ_part :
          α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
            β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1)) ≤
            ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) := by
        rcases lt_trichotomy m (j + 1) with hm_lt | rfl | hm_gt
        · rw [Nat.choose_eq_zero_of_lt hm_lt, Nat.choose_eq_zero_of_lt (by omega)]
          simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]; positivity
        · rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, mul_zero, add_zero,
            show j + 1 - j - 1 = 0 by omega, show j + 1 + 1 - (j + 1) - 1 = 0 by omega,
            pow_zero, mul_one]
          rw [pow_succ']; linarith
        · have hpow_β : β * β ^ (m - (j + 1) - 1) = β ^ (m - j - 1) := by
            rw [← pow_succ', show m - (j + 1) - 1 + 1 = m - j - 1 by omega]
          rw [show m + 1 - (j + 1) - 1 = m - j - 1 by omega]
          refine le_of_eq ?_
          calc α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))
              = (m.choose (j + 1) : ℝ) * γ * (α * α ^ j) * β ^ (m - j - 1) +
                  (m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) *
                    (β * β ^ (m - (j + 1) - 1)) := by ring
            _ = ((m.choose (j + 1) + m.choose (j + 2) : ℕ) : ℝ) * γ * α ^ (j + 1) *
                  β ^ (m - j - 1) := by rw [← pow_succ', hpow_β, Nat.cast_add]; ring
            _ = ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - j - 1) := by
                rw [Nat.choose_succ_succ m (j + 1)]
      have hδ_part :
          α * ((m : ℝ) * (α + β) ^ (m - 1) * δ) +
            β * ((m : ℝ) * (α + β) ^ (m - 1) * δ) + δ ≤
            ((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ := by
        rcases m with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]
          have hpow1 : 1 ≤ (α + β) ^ (m + 1) := one_le_pow₀ hαβ1
          have hid : ((m + 1 + 1 : ℕ) : ℝ) * (α + β) ^ (m + 1) * δ -
              (α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * δ) + δ) =
              ((α + β) ^ (m + 1) - 1) * δ := by
            push_cast; rw [pow_succ']; ring
          linarith [mul_nonneg (sub_nonneg.mpr hpow1) hδ]
      calc α * pararealRecurrence α β γ δ m j + β * pararealRecurrence α β γ δ m (j + 1) + δ
          ≤ α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1) +
                (m : ℝ) * (α + β) ^ (m - 1) * δ) +
              β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1) +
                (m : ℝ) * (α + β) ^ (m - 1) * δ) + δ := by
            gcongr
            · exact ih j
            · exact ih (j + 1)
        _ = (α * ((m.choose (j + 1) : ℝ) * γ * α ^ j * β ^ (m - j - 1)) +
                β * ((m.choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m - (j + 1) - 1))) +
              (α * ((m : ℝ) * (α + β) ^ (m - 1) * δ) +
                β * ((m : ℝ) * (α + β) ^ (m - 1) * δ) + δ) := by ring
        _ ≤ ((m + 1).choose (j + 2) : ℝ) * γ * α ^ (j + 1) * β ^ (m + 1 - (j + 1) - 1) +
              ((m + 1 : ℕ) : ℝ) * (α + β) ^ (m + 1 - 1) * δ := by
            simpa only [Nat.add_sub_cancel] using add_le_add hγ_part hδ_part

/-- Subdiagonal (`n ≤ k`) forcing bound for any `(k, n)`-indexed recurrence with `e k 0 = 0`,
`0 ≤ α, β, γ`, and `1 ≤ α + β`, independent of the initial sweep `k = 0`. -/
theorem le_pararealRecurrence_subdiag_add_pow {e : ℕ → ℕ → ℝ} {α β γ : ℝ}
    (he0 : ∀ k, e k 0 = 0)
    (hstep : ∀ k n, e (k + 1) (n + 1) ≤ α * e (k + 1) n + β * e k n + γ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hαβ : 1 ≤ α + β)
    {k n : ℕ} (hnk : n ≤ k) :
    e k n ≤ (n : ℝ) * (α + β) ^ (n - 1) * γ := by
  induction n generalizing k with
  | zero =>
    rw [he0 k]
    simp
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have hmj : m ≤ j := Nat.le_of_succ_le_succ hnk
      have ih1 := ih (Nat.le_succ_of_le hmj)
      have ih2 := ih hmj
      have hrec := hstep j m
      rcases m with _ | m
      · have h0 : e (j + 1) 1 ≤ γ := by simpa [he0 (j + 1), he0 j] using hrec
        have hrhs : ((0 + 1 : ℕ) : ℝ) * (α + β) ^ (0 + 1 - 1) * γ = γ := by simp
        rwa [hrhs]
      · simp only [Nat.add_sub_cancel] at ih1 ih2 ⊢
        have hpow_ge1 : 1 ≤ (α + β) ^ (m + 1) := one_le_pow₀ hαβ
        have hid : ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ -
            (α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
              β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ) =
            ((α + β) ^ (m + 1) - 1) * γ := by
          push_cast; rw [pow_succ']; ring
        calc e (j + 1) (m + 2)
            ≤ α * e (j + 1) (m + 1) + β * e j (m + 1) + γ := hrec
          _ ≤ α * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) +
                β * (((m + 1 : ℕ) : ℝ) * (α + β) ^ m * γ) + γ := by gcongr
          _ ≤ ((m + 2 : ℕ) : ℝ) * (α + β) ^ (m + 1) * γ := by
              linarith [mul_nonneg (sub_nonneg.mpr hpow_ge1) hγ]

end GeneratingFunctions

/-! ### Closed-Form Binomial Kernels and Envelope Identities -/

section ClosedFormAndEnvelopes

/-- Closed-form homogeneous parareal binomial kernel
`γ * A^k * ∑ l ∈ range (i - k), (l+k).choose l * B^l`. -/
@[expose] def pararealHomog (A B γ : ℝ) (k i : ℕ) : ℝ :=
  γ * A ^ k * ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l

/-- Definitional unfolding of `pararealHomog`. -/
lemma pararealHomog_def (A B γ : ℝ) (k i : ℕ) :
    pararealHomog A B γ k i =
      γ * A ^ k * ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l := rfl

@[simp, grind =] lemma pararealHomog_zero_right (A B γ : ℝ) (k : ℕ) :
    pararealHomog A B γ k 0 = 0 := by
  simp [pararealHomog_def]

@[grind =] lemma pararealHomog_of_le (A B γ : ℝ) {k i : ℕ} (hik : i ≤ k) :
    pararealHomog A B γ k i = 0 := by
  rw [pararealHomog_def, Nat.sub_eq_zero_of_le hik, Finset.range_zero, Finset.sum_empty, mul_zero]

lemma pararealHomog_zero_left (A B γ : ℝ) (i : ℕ) :
    pararealHomog A B γ 0 i = γ * ∑ l ∈ Finset.range i, B ^ l := by
  rw [pararealHomog_def, pow_zero, mul_one, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ by rw [add_zero, Nat.choose_self, Nat.cast_one, one_mul]

@[simp, grind =] lemma pararealHomog_zero_left_succ (A B γ : ℝ) (i : ℕ) :
    pararealHomog A B γ 0 (i + 1) = B * pararealHomog A B γ 0 i + γ := by
  rw [pararealHomog_zero_left, pararealHomog_zero_left, Finset.sum_range_succ', pow_zero]
  have hsum : ∑ x ∈ Finset.range i, B ^ (x + 1) = B * ∑ x ∈ Finset.range i, B ^ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ pow_succ' B x
  rw [hsum]; ring

private lemma binomial_power_step (B : ℝ) (k d : ℕ) :
    B * (∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
        ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l =
      ∑ l ∈ Finset.range (d + 1), ((l + (k + 1)).choose l : ℝ) * B ^ l := by
  rw [Finset.sum_range_succ' _ d, Finset.sum_range_succ' _ d, zero_add, zero_add,
    Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Finset.mul_sum]
  have hmerge :
      (∑ x ∈ Finset.range d, B * (((x + (k + 1)).choose x : ℝ) * B ^ x)) +
          ∑ x ∈ Finset.range d, (((x + 1 + k).choose (x + 1) : ℝ) * B ^ (x + 1)) =
        ∑ x ∈ Finset.range d, (((x + 1 + (k + 1)).choose (x + 1) : ℝ) * B ^ (x + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hchoose : (l + k + 1).choose l + (l + k + 1).choose (l + 1) =
        (l + 1 + (k + 1)).choose (l + 1) := by
      have hp := (Nat.choose_succ_succ (l + k + 1) l).symm
      have hidx : (l + k + 1).succ = l + 1 + (k + 1) := by omega
      rwa [hidx] at hp
    have hidx' : l + (k + 1) = l + k + 1 := by omega
    have hidx'' : l + 1 + k = l + k + 1 := by omega
    rw [hidx', hidx'', ← hchoose, Nat.cast_add]; ring
  linarith [hmerge]

@[simp, grind =] lemma pararealHomog_succ_succ (A B γ : ℝ) (k i : ℕ) :
    pararealHomog A B γ (k + 1) (i + 1) =
      B * pararealHomog A B γ (k + 1) i + A * pararealHomog A B γ k i := by
  by_cases hik : i ≤ k
  · rw [pararealHomog_of_le A B γ (Nat.succ_le_succ hik),
      pararealHomog_of_le A B γ (Nat.le_succ_of_le hik), pararealHomog_of_le A B γ hik]; ring
  · set d := i - (k + 1)
    have hsub1 : (i + 1) - (k + 1) = d + 1 := by omega
    have hsub2 : i - k = d + 1 := by omega
    have hsub3 : i - (k + 1) = d := rfl
    rw [pararealHomog_def, pararealHomog_def, pararealHomog_def, hsub1, hsub2, hsub3, pow_succ' A k]
    calc γ * (A * A ^ k) * ∑ l ∈ Finset.range (d + 1), ((l + (k + 1)).choose l : ℝ) * B ^ l
        = γ * (A * A ^ k) *
            (B * (∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
              ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l) := by
          rw [binomial_power_step]
      _ = B * (γ * (A * A ^ k) * ∑ l ∈ Finset.range d, ((l + (k + 1)).choose l : ℝ) * B ^ l) +
            A * (γ * A ^ k * ∑ l ∈ Finset.range (d + 1), ((l + k).choose l : ℝ) * B ^ l) := by
          ring

/-- Closed-form inhomogeneous parareal binomial kernel. -/
@[expose] def pararealInhomog (A B γ Λ : ℝ) (k i : ℕ) : ℝ :=
  pararealHomog A B γ k i +
    Λ * ∑ j ∈ Finset.range k, A ^ j * ∑ l ∈ Finset.range (i - j), ((l + j).choose l : ℝ) * B ^ l

lemma pararealInhomog_def (A B γ Λ : ℝ) (k i : ℕ) :
    pararealInhomog A B γ Λ k i =
      pararealHomog A B γ k i +
        Λ * ∑ j ∈ Finset.range k,
          A ^ j * ∑ l ∈ Finset.range (i - j), ((l + j).choose l : ℝ) * B ^ l := rfl

lemma pararealInhomog_eq_add_sum_homog (A B γ Λ : ℝ) (k i : ℕ) :
    pararealInhomog A B γ Λ k i =
      pararealHomog A B γ k i + ∑ j ∈ Finset.range k, pararealHomog A B Λ j i := by
  rw [pararealInhomog_def, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pararealHomog_def, mul_assoc]

@[simp, grind =] lemma pararealInhomog_zero_right (A B γ Λ : ℝ) (k : ℕ) :
    pararealInhomog A B γ Λ k 0 = 0 := by
  rw [pararealInhomog_eq_add_sum_homog, pararealHomog_zero_right, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ pararealHomog_zero_right A B Λ j

lemma pararealInhomog_zero_left (A B γ Λ : ℝ) (i : ℕ) :
    pararealInhomog A B γ Λ 0 i = pararealHomog A B γ 0 i := by
  rw [pararealInhomog_def, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]

@[simp, grind =] lemma pararealInhomog_zero_left_succ (A B γ Λ : ℝ) (i : ℕ) :
    pararealInhomog A B γ Λ 0 (i + 1) = B * pararealInhomog A B γ Λ 0 i + γ := by
  rw [pararealInhomog_zero_left, pararealInhomog_zero_left, pararealHomog_zero_left_succ]

@[simp, grind =] lemma pararealInhomog_succ_succ (A B γ Λ : ℝ) (k i : ℕ) :
    pararealInhomog A B γ Λ (k + 1) (i + 1) =
      B * pararealInhomog A B γ Λ (k + 1) i + A * pararealInhomog A B γ Λ k i + Λ := by
  rw [pararealInhomog_eq_add_sum_homog A B γ Λ (k + 1) (i + 1),
    pararealInhomog_eq_add_sum_homog A B γ Λ (k + 1) i,
    pararealInhomog_eq_add_sum_homog A B γ Λ k i,
    pararealHomog_succ_succ, Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k,
    pararealHomog_zero_left_succ]
  have hsum :
      ∑ j ∈ Finset.range k, pararealHomog A B Λ (j + 1) (i + 1) =
        B * (∑ j ∈ Finset.range k, pararealHomog A B Λ (j + 1) i) +
          A * (∑ j ∈ Finset.range k, pararealHomog A B Λ j i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ pararealHomog_succ_succ A B Λ j i
  linarith [hsum]

/-- Exact closed-form equality `pararealRecurrence A B γ Λ n k = pararealInhomog A B γ Λ k n`
for arbitrary parameters `A B γ Λ : ℝ` and `n k : ℕ`. -/
theorem pararealRecurrence_eq_pararealInhomog (A B γ Λ : ℝ) (n k : ℕ) :
    pararealRecurrence A B γ Λ n k = pararealInhomog A B γ Λ k n := by
  induction n generalizing k with
  | zero => rw [pararealRecurrence_zero_left, pararealInhomog_zero_right]
  | succ n ih =>
    cases k with
    | zero =>
      rw [pararealRecurrence_succ_zero, ih 0, pararealInhomog_zero_left_succ]; ring
    | succ k =>
      rw [pararealRecurrence_succ_succ, ih k, ih (k + 1), pararealInhomog_succ_succ]; ring

/-- Homogeneous specialization (`δ = 0`) of `pararealRecurrence` in closed binomial form. -/
theorem pararealRecurrence_zero_delta (A B γ : ℝ) (n k : ℕ) :
    pararealRecurrence A B γ 0 n k = pararealHomog A B γ k n := by
  rw [pararealRecurrence_eq_pararealInhomog, pararealInhomog_def, zero_mul, add_zero]

/-- Hockey-stick binomial summation identity
`∑ l ∈ range m, (l + k).choose l = (m + k).choose (k + 1)`. -/
theorem sum_range_choose_add_eq (m k : ℕ) :
    ∑ l ∈ Finset.range m, ((l + k).choose l : ℝ) = ((m + k).choose (k + 1) : ℝ) := by
  induction m with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.cast_add]
    congr 1
    have hsymm : (m + k).choose m = (m + k).choose k := Nat.choose_symm_add
    have hpasc : (m + k).choose k + (m + k).choose (k + 1) = (m + 1 + k).choose (k + 1) := by
      have hp := (Nat.choose_succ_succ (m + k) k).symm
      have hidx : (m + k).succ = m + 1 + k := by omega
      rwa [hidx] at hp
    omega

/-- At unit amplification `B = 1`, `pararealHomog` simplifies to
`γ * A ^ k * (i.choose (k + 1))`. -/
theorem pararealHomog_one_right (A γ : ℝ) (k i : ℕ) :
    pararealHomog A 1 γ k i = γ * A ^ k * (i.choose (k + 1) : ℝ) := by
  by_cases hik : i ≤ k
  · rw [pararealHomog_of_le A 1 γ hik,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero]
  · rw [pararealHomog_def]
    congr 1
    have h1 : ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * (1 : ℝ) ^ l =
        ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]
    rw [h1, sum_range_choose_add_eq, Nat.sub_add_cancel (Nat.le_of_not_ge hik)]

/-- Power-envelope upper bound on `pararealHomog`: when `A, B, γ ≥ 0`,
`pararealHomog A B γ k i ≤ γ * A ^ k * (i.choose (k + 1)) * (max 1 B) ^ (i - k - 1)`. -/
theorem pararealHomog_le_choose_mul_max_pow {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (k i : ℕ) :
    pararealHomog A B γ k i ≤
      γ * A ^ k * (i.choose (k + 1) : ℝ) * (max 1 B) ^ (i - k - 1) := by
  by_cases hik : i ≤ k
  · rw [pararealHomog_of_le A B γ hik,
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hik), Nat.cast_zero, mul_zero, zero_mul]
  · rw [pararealHomog_def, mul_assoc (γ * A ^ k)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ (pow_nonneg hA k))
    calc ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B ^ l
        ≤ ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * (max 1 B) ^ (i - k - 1) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < i - k := Finset.mem_range.mp hl
          have hpow1 : B ^ l ≤ (max 1 B) ^ l := pow_le_pow_left₀ hB (le_max_right 1 B) l
          have hpow2 : (max 1 B) ^ l ≤ (max 1 B) ^ (i - k - 1) :=
            pow_le_pow_right₀ (le_max_left 1 B) (by omega)
          exact mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Nat.cast_nonneg _)
      _ = (∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ)) * (max 1 B) ^ (i - k - 1) := by
          rw [← Finset.sum_mul]
      _ = (i.choose (k + 1) : ℝ) * (max 1 B) ^ (i - k - 1) := by
          rw [sum_range_choose_add_eq, Nat.sub_add_cancel (Nat.le_of_not_ge hik)]

/-- Nonnegativity of `pararealHomog` for `0 ≤ A, B, γ`. -/
theorem pararealHomog_nonneg {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k i : ℕ) :
    0 ≤ pararealHomog A B γ k i := by
  rw [pararealHomog_def]
  exact mul_nonneg (mul_nonneg hγ (pow_nonneg hA k))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB l))

/-- Nonnegativity of `pararealInhomog` for `0 ≤ A, B, γ, Λ`. -/
theorem pararealInhomog_nonneg {A B γ Λ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hΛ : 0 ≤ Λ) (k i : ℕ) :
    0 ≤ pararealInhomog A B γ Λ k i := by
  rw [pararealInhomog_eq_add_sum_homog]
  exact add_nonneg (pararealHomog_nonneg hA hB hγ k i)
    (Finset.sum_nonneg fun j _ ↦ pararealHomog_nonneg hA hB hΛ j i)

/-- Joint parameter monotonicity of `pararealHomog` in `(A, B, γ)` on `[0, ∞)^3`. -/
theorem pararealHomog_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (k i : ℕ) :
    pararealHomog A₁ B₁ γ₁ k i ≤ pararealHomog A₂ B₂ γ₂ k i := by
  rw [pararealHomog_def, pararealHomog_def]
  have hA₂ : 0 ≤ A₂ := hA₁.trans hA
  have hγA : γ₁ * A₁ ^ k ≤ γ₂ * A₂ ^ k :=
    mul_le_mul hγ (pow_le_pow_left₀ hA₁ hA k) (pow_nonneg hA₁ k) (hγ₁.trans hγ)
  have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₁ ^ l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB₁ l)
  have hsum_le :
      ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₁ ^ l ≤
        ∑ l ∈ Finset.range (i - k), ((l + k).choose l : ℝ) * B₂ ^ l :=
    Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB₁ hB l) (Nat.cast_nonneg _)
  exact mul_le_mul hγA hsum_le hsum_nonneg (mul_nonneg (hγ₁.trans hγ) (pow_nonneg hA₂ k))

/-- Joint parameter monotonicity of `pararealInhomog` in `(A, B, γ, Λ)` on `[0, ∞)^4`. -/
theorem pararealInhomog_mono_params {A₁ A₂ B₁ B₂ γ₁ γ₂ Λ₁ Λ₂ : ℝ} (hA₁ : 0 ≤ A₁)
    (hA : A₁ ≤ A₂) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (hΛ₁ : 0 ≤ Λ₁) (hΛ : Λ₁ ≤ Λ₂) (k i : ℕ) :
    pararealInhomog A₁ B₁ γ₁ Λ₁ k i ≤ pararealInhomog A₂ B₂ γ₂ Λ₂ k i := by
  rw [pararealInhomog_eq_add_sum_homog, pararealInhomog_eq_add_sum_homog]
  exact add_le_add (pararealHomog_mono_params hA₁ hA hB₁ hB hγ₁ hγ k i)
    (Finset.sum_le_sum fun j _ ↦ pararealHomog_mono_params hA₁ hA hB₁ hB hΛ₁ hΛ j i)

/-- Slice-index monotonicity of `pararealHomog` when `0 ≤ A, B, γ`. -/
theorem pararealHomog_mono_right {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (k : ℕ)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealHomog A B γ k i₁ ≤ pararealHomog A B γ k i₂ := by
  rw [pararealHomog_def, pararealHomog_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ (pow_nonneg hA k))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le_sub_right hi k))
    fun l _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB l)

/-- Slice-index monotonicity of `pararealInhomog` when `0 ≤ A, B, γ, Λ`. -/
theorem pararealInhomog_mono_right {A B γ Λ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hΛ : 0 ≤ Λ) (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    pararealInhomog A B γ Λ k i₁ ≤ pararealInhomog A B γ Λ k i₂ := by
  rw [pararealInhomog_eq_add_sum_homog, pararealInhomog_eq_add_sum_homog]
  exact add_le_add (pararealHomog_mono_right hA hB hγ k hi)
    (Finset.sum_le_sum fun j _ ↦ pararealHomog_mono_right hA hB hΛ j hi)

end ClosedFormAndEnvelopes

end NumericalAnalysis.Parareal
