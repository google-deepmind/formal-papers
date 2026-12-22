/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Impulsive Linear Differential Inequalities and Harmonic-Exponential Kernel Sums

Reusable theory of impulsive partition grids, one-sided jump comparison inequalities of Grönwall
type, universal exponential-rate invariance for harmonic-exponential kernel sums, and concrete
grid and trajectory benchmarks under standard Lean axioms.

## Main declarations

* **Impulsive partition grids & step index**: `ODE.IsImpulsiveGrid`, `ODE.isImpulsiveGrid_def`,
  `ODE.isImpulsiveGrid_iff`, `ODE.IsImpulsiveGrid.zero`, `ODE.IsImpulsiveGrid.strictMono`,
  `ODE.IsImpulsiveGrid.tendsto_atTop`, `ODE.IsImpulsiveGrid.monotone`,
  `ODE.IsImpulsiveGrid.nonneg`, `ODE.IsImpulsiveGrid.lt_succ`,
  `ODE.IsImpulsiveGrid.existsUnique_mem_Ico`, `ODE.stepIndex`, `ODE.stepIndex_of_not`,
  `ODE.stepIndex_of_neg`, `ODE.mem_Ico_stepIndex`, `ODE.stepIndex_eq_iff`, `ODE.stepIndex_grid`,
  `ODE.monotoneOn_stepIndex`, `ODE.tendsto_stepIndex_atTop`, `ODE.summable_indicator_Ico_mul`,
  `ODE.tsum_indicator_Ico_eq_stepIndex`.
* **Left-hand limits & jumps**: `ODE.leftLimAt`, `ODE.leftLimAt_def`, `ODE.jumpAt`,
  `ODE.jumpAt_def`, `ODE.leftLimAt_eq_of_tendsto`, `ODE.jumpAt_eq_of_tendsto`,
  `ODE.leftLimAt_add_jumpAt`.
* **Single-interval & global upper impulsive Grönwall**: `ODE.antitoneOn_exp_mul_of_deriv_le`,
  `ODE.le_mul_exp_of_deriv_le_Ico`, `ODE.tendsto_leftLimAt_of_nonneg_deriv_le`,
  `ODE.le_mul_exp_of_deriv_le_tendsto_nhdsLT`, `ODE.impulsive_gronwall_le_grid_of_tendsto`,
  `ODE.impulsive_gronwall_le_grid`, `ODE.impulsive_gronwall_le_of_mem_Ico`,
  `ODE.tendsto_zero_of_impulsive_gronwall`, `ODE.impulsive_gronwall_le_grid_of_abs_jump`,
  `ODE.impulsive_gronwall_le_of_mem_Ico_of_abs_jump`,
  `ODE.tendsto_zero_of_impulsive_gronwall_of_abs_jump`.
* **Lower impulsive Grönwall (from `0` and tail `N₀`)**: `ODE.monotoneOn_exp_mul_of_le_deriv`,
  `ODE.mul_exp_le_of_le_deriv_Ico`, `ODE.mul_exp_le_of_le_deriv_tendsto_nhdsLT`,
  `ODE.impulsive_gronwall_ge_grid_from`, `ODE.impulsive_gronwall_ge_of_mem_Ico_from`,
  `ODE.impulsive_gronwall_ge_grid`, `ODE.impulsive_gronwall_ge_of_mem_Ico`.
* **Harmonic-exponential kernel sums & rate invariance**: `ODE.harmonicExpSum`,
  `ODE.harmonicExpSum_def`, `ODE.harmonicExpSum_zero`, `ODE.harmonicExpSum_nonneg`,
  `ODE.harmonicExpSum_antitone_lam`, `ODE.harmonicExpSum_split`,
  `ODE.tendsto_harmonicExpSum_head_zero`, `ODE.tendsto_harmonicExpSum_zero_iff`,
  `ODE.pos_limsup_ereal_harmonicExpSum_iff_not_tendsto_zero`,
  `ODE.pos_limsup_ereal_harmonicExpSum_iff`.
* **Concrete witnesses**: `ODE.isImpulsiveGrid_natCast`, `ODE.tendsto_harmonicExpSum_natCast`,
  `ODE.isImpulsiveGrid_log_add_one`, `ODE.one_half_le_harmonicExpSum_log_add_one`,
  `ODE.not_tendsto_harmonicExpSum_log_add_one`, `ODE.impulsive_gronwall_decay_witness`,
  `ODE.not_tendsto_zero_impulsive_gronwall_zero_rate`.

## References

* Ioannis Markou, *A simple consensus model for an increasing population of agents with i.i.d
  incoming opinions*, arXiv:2311.11774 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace ODE

/-! ### 1. Impulsive Partition Grids and Step-Index Map -/

section ImpulsiveGrid

/-- An impulsive partition grid is a sequence `t : ℕ → ℝ` starting at `t 0 = 0` that is strictly
increasing and diverges to `+∞`. -/
def IsImpulsiveGrid (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop

/-- Definitional unfolding of `ODE.IsImpulsiveGrid`. -/
theorem isImpulsiveGrid_def (t : ℕ → ℝ) :
    IsImpulsiveGrid t = (t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop) := rfl

@[simp, grind =]
theorem isImpulsiveGrid_iff {t : ℕ → ℝ} :
    IsImpulsiveGrid t ↔ t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop := Iff.rfl

/-- An impulsive grid starts at `0`. -/
theorem IsImpulsiveGrid.zero {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) : t 0 = 0 := ht.1

/-- An impulsive grid is strictly increasing. -/
theorem IsImpulsiveGrid.strictMono {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) : StrictMono t := ht.2.1

/-- An impulsive grid diverges to `+∞`. -/
theorem IsImpulsiveGrid.tendsto_atTop {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) :
    Tendsto t atTop atTop := ht.2.2

/-- An impulsive grid is monotone nondecreasing. -/
theorem IsImpulsiveGrid.monotone {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) : Monotone t :=
  ht.strictMono.monotone

/-- Every node of an impulsive grid is nonnegative. -/
theorem IsImpulsiveGrid.nonneg {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) (n : ℕ) : 0 ≤ t n := by
  rw [← ht.zero]; exact ht.monotone (Nat.zero_le n)

/-- Consecutive nodes of an impulsive grid satisfy `t n < t (n + 1)`. -/
theorem IsImpulsiveGrid.lt_succ {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) (n : ℕ) :
    t n < t (n + 1) :=
  ht.strictMono (Nat.lt_succ_self n)

/-- Every `s ≥ 0` belongs to a unique half-open grid interval `[t n, t (n + 1))`. -/
theorem IsImpulsiveGrid.existsUnique_mem_Ico {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) {s : ℝ}
    (hs : 0 ≤ s) : ∃! n : ℕ, s ∈ Set.Ico (t n) (t (n + 1)) := by
  classical
  have hex : ∃ k : ℕ, s < t k := (ht.tendsto_atTop.eventually (eventually_gt_atTop s)).exists
  let m : ℕ := Nat.find hex
  have hm_spec : s < t m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun hm0 ↦ not_lt_of_ge hs (by simpa [hm0, ht.zero] using hm_spec)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have htn_le : t n ≤ s := not_lt.mp (Nat.find_min hex (by omega))
  have htn1_gt : s < t (n + 1) := by simpa [hn, Nat.succ_eq_add_one] using hm_spec
  refine ⟨n, ⟨htn_le, htn1_gt⟩, fun k hk ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [ht.monotone hlt, hk.2]
  · linarith [ht.monotone hgt, hk.1]

/-- The unique grid step index `n` with `s ∈ [t n, t (n + 1))` when `IsImpulsiveGrid t` and
`0 ≤ s`, defaulting to `0` outside the grid domain. -/
noncomputable def stepIndex (t : ℕ → ℝ) (s : ℝ) : ℕ :=
  @dite ℕ (IsImpulsiveGrid t ∧ 0 ≤ s) (Classical.propDecidable _)
    (fun h ↦ (h.1.existsUnique_mem_Ico h.2).choose) (fun _ ↦ 0)

/-- Outside the domain `IsImpulsiveGrid t ∧ 0 ≤ s`, `stepIndex t s` defaults to `0`. -/
theorem stepIndex_of_not {t : ℕ → ℝ} {s : ℝ} (h : ¬ (IsImpulsiveGrid t ∧ 0 ≤ s)) :
    stepIndex t s = 0 := by
  rw [stepIndex, dite_eq_right_of_eq_false (eq_false h)]

/-- For negative `s < 0`, `stepIndex t s = 0`. -/
theorem stepIndex_of_neg {t : ℕ → ℝ} {s : ℝ} (hs : s < 0) : stepIndex t s = 0 :=
  stepIndex_of_not fun h ↦ not_lt_of_ge h.2 hs

/-- For `ht : IsImpulsiveGrid t` and `0 ≤ s`,
`s` lies in `[t (stepIndex t s), t (stepIndex t s + 1))`. -/
theorem mem_Ico_stepIndex {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) {s : ℝ} (hs : 0 ≤ s) :
    s ∈ Set.Ico (t (stepIndex t s)) (t (stepIndex t s + 1)) := by
  have h : IsImpulsiveGrid t ∧ 0 ≤ s := ⟨ht, hs⟩
  rw [stepIndex, dite_eq_left_of_eq_true (eq_true h)]
  exact (h.1.existsUnique_mem_Ico h.2).choose_spec.1

/-- Characterization of `stepIndex t s = n` for `s ≥ 0` on an impulsive grid. -/
theorem stepIndex_eq_iff {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) {s : ℝ} (hs : 0 ≤ s) {n : ℕ} :
    stepIndex t s = n ↔ s ∈ Set.Ico (t n) (t (n + 1)) :=
  ⟨fun h ↦ h ▸ mem_Ico_stepIndex ht hs,
   fun hn ↦ (ht.existsUnique_mem_Ico hs).unique (mem_Ico_stepIndex ht hs) hn⟩

/-- Evaluating `stepIndex t` at the grid node `t n` recovers `n`. -/
theorem stepIndex_grid {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) (n : ℕ) :
    stepIndex t (t n) = n :=
  (stepIndex_eq_iff ht (ht.nonneg n)).mpr ⟨le_rfl, ht.lt_succ n⟩

/-- `stepIndex t` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_stepIndex {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) :
    MonotoneOn (stepIndex t) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hsle
  by_contra! hlt
  linarith [(mem_Ico_stepIndex ht hs₁).1, (mem_Ico_stepIndex ht hs₂).2, ht.monotone hlt]

/-- `stepIndex t` diverges to `+∞` as `s → +∞`. -/
theorem tendsto_stepIndex_atTop {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) :
    Tendsto (stepIndex t) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N ↦ ⟨t N, fun s hs ↦ ?_⟩
  rw [← stepIndex_grid ht N]
  exact monotoneOn_stepIndex ht (ht.nonneg N) ((ht.nonneg N).trans hs) hs

/-- For every impulsive grid `t` and real `s`, the indicator series
`j ↦ [t j, t (j + 1)).indicator (fun _ ↦ j) s` has finite support and is therefore summable. -/
theorem summable_indicator_Ico_mul {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) (s : ℝ) :
    Summable fun j : ℕ ↦ (Set.Ico (t j) (t (j + 1))).indicator (fun _ ↦ j) s := by
  by_cases hs : 0 ≤ s
  · refine summable_of_ne_finset_zero (s := {stepIndex t s}) fun j hj ↦ ?_
    have hnot : s ∉ Set.Ico (t j) (t (j + 1)) := fun hmem ↦
      (by simpa using hj : j ≠ stepIndex t s) ((stepIndex_eq_iff ht hs).mpr hmem).symm
    simp [hnot]
  · refine summable_of_ne_finset_zero (s := ∅) fun j _ ↦ ?_
    simp [show s ∉ Set.Ico (t j) (t (j + 1)) from fun hmem ↦ hs ((ht.nonneg j).trans hmem.1)]

/-- On `0 ≤ s`, the infinite indicator series `∑' j, [t j, t (j + 1)).indicator (fun _ ↦ j) s`
equals `stepIndex t s`. -/
theorem tsum_indicator_Ico_eq_stepIndex {t : ℕ → ℝ} (ht : IsImpulsiveGrid t) {s : ℝ}
    (hs : 0 ≤ s) :
    ∑' j : ℕ, (Set.Ico (t j) (t (j + 1))).indicator (fun _ ↦ j) s = stepIndex t s := by
  have hsum : HasSum (fun j : ℕ ↦ (Set.Ico (t j) (t (j + 1))).indicator (fun _ ↦ j) s)
      (stepIndex t s) := by
    convert hasSum_single (stepIndex t s) fun j hj ↦ ?_ using 1
    · exact (Set.indicator_of_mem (mem_Ico_stepIndex ht hs) _).symm
    · exact Set.indicator_of_notMem
        (fun hmem ↦ hj ((stepIndex_eq_iff ht hs).mpr hmem).symm) _
  exact hsum.tsum_eq

end ImpulsiveGrid

/-! ### 2. Left-Hand Limits and Jump Operator -/

section LeftLimAndJump

/-- Left-hand limit of `y : ℝ → ℝ` at `a : ℝ`, defined as `Filter.limUnder (𝓝[<] a) y`. -/
noncomputable def leftLimAt (y : ℝ → ℝ) (a : ℝ) : ℝ := limUnder (𝓝[<] a) y

/-- Jump discontinuity `y a - leftLimAt y a` of `y : ℝ → ℝ` at `a : ℝ`. -/
noncomputable def jumpAt (y : ℝ → ℝ) (a : ℝ) : ℝ := y a - leftLimAt y a

/-- Definitional unfolding of `ODE.leftLimAt`. -/
theorem leftLimAt_def (y : ℝ → ℝ) (a : ℝ) : leftLimAt y a = limUnder (𝓝[<] a) y := rfl

/-- Definitional unfolding of `ODE.jumpAt`. -/
theorem jumpAt_def (y : ℝ → ℝ) (a : ℝ) : jumpAt y a = y a - leftLimAt y a := rfl

/-- Guarded evaluation of `ODE.leftLimAt` when `y` tends to `L` along `𝓝[<] a`. -/
theorem leftLimAt_eq_of_tendsto {y : ℝ → ℝ} {a L : ℝ} (h : Tendsto y (𝓝[<] a) (𝓝 L)) :
    leftLimAt y a = L := h.limUnder_eq

/-- Guarded evaluation of `ODE.jumpAt` when `y` tends to `L` along `𝓝[<] a`. -/
theorem jumpAt_eq_of_tendsto {y : ℝ → ℝ} {a L : ℝ} (h : Tendsto y (𝓝[<] a) (𝓝 L)) :
    jumpAt y a = y a - L := by rw [jumpAt_def, leftLimAt_eq_of_tendsto h]

/-- Decomposition `leftLimAt y a + jumpAt y a = y a`. -/
theorem leftLimAt_add_jumpAt (y : ℝ → ℝ) (a : ℝ) : leftLimAt y a + jumpAt y a = y a := by
  rw [jumpAt_def]; ring

end LeftLimAndJump

/-! ### 3. Single-Interval and Global Upper Impulsive Grönwall Comparison -/

section UpperGronwall

private lemma exp_neg_mul_sub (lam a b c : ℝ) :
    Real.exp (-lam * b) * (Real.exp (lam * a) * c) = c * Real.exp (-lam * (b - a)) := by
  rw [mul_comm (Real.exp (lam * a)) c, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma gronwall_rhs_step (t g : ℕ → ℝ) (y₀ lam t₀ : ℝ) (a b : ℕ) (s u : ℝ) :
    (y₀ * Real.exp (-lam * (u - t₀)) +
      ∑ k ∈ Finset.Icc b a, g k * Real.exp (-lam * (u - t k))) * Real.exp (-lam * (s - u)) =
      y₀ * Real.exp (-lam * (s - t₀)) +
        ∑ k ∈ Finset.Icc b a, g k * Real.exp (-lam * (s - t k)) := by
  rw [add_mul, Finset.sum_mul, mul_assoc, ← Real.exp_add]
  have hexp0 : -lam * (u - t₀) + -lam * (s - u) = -lam * (s - t₀) := by ring
  rw [hexp0]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- On any interval `a ≤ b`, if `y` is right-continuous at `a` and satisfies `y' ≤ -lam * y` on
`(a, b)`, then `s ↦ Real.exp (lam * s) * y s` is antitone on `[a, b)`. -/
theorem antitoneOn_exp_mul_of_deriv_le {y : ℝ → ℝ} {a b lam : ℝ}
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s) :
    AntitoneOn (fun s ↦ Real.exp (lam * s) * y s) (Set.Ico a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico a b) ?_ ?_ ?_
  · have hy_cont : ContinuousOn y (Set.Ico a b) := fun s hs ↦ by
      rcases hs.1.eq_or_lt with rfl | has
      · exact hcont.mono Set.Ico_subset_Ici_self
      · exact (hderiv s ⟨has, hs.2⟩).1.continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy_cont
  · rw [interior_Ico]
    exact fun s hs ↦
      (((differentiableAt_id.const_mul lam).exp).mul (hderiv s hs).1).differentiableWithinAt
  · rw [interior_Ico]
    intro s hs
    have hde : HasDerivAt (fun x ↦ Real.exp (lam * x)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    have hprod := hde.mul (hderiv s hs).1.hasDerivAt
    rw [show deriv (fun s ↦ Real.exp (lam * s) * y s) s =
        deriv ((fun x ↦ Real.exp (lam * x)) * y) s from rfl, hprod.deriv]
    nlinarith [(hderiv s hs).2, (Real.exp_pos (lam * s)).le]

/-- Single-interval upper Grönwall bound on `[a, b)`: `y s ≤ y a * Real.exp (-lam * (s - a))`. -/
theorem le_mul_exp_of_deriv_le_Ico {y : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    {s : ℝ} (hs : s ∈ Set.Ico a b) :
    y s ≤ y a * Real.exp (-lam * (s - a)) := by
  have hle := antitoneOn_exp_mul_of_deriv_le hcont hderiv ⟨le_rfl, hab⟩ hs hs.1
  calc y s = Real.exp (-lam * s) * (Real.exp (lam * s) * y s) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam * s) * (Real.exp (lam * a) * y a) := by gcongr
    _ = y a * Real.exp (-lam * (s - a)) := exp_neg_mul_sub lam a s (y a)

/-- If `y` is nonnegative on `(a, b)` in addition to `y' ≤ -lam * y`, then `leftLimAt y b`
exists automatically and satisfies `0 ≤ leftLimAt y b ≤ y a * Real.exp (-lam * (b - a))`. -/
theorem tendsto_leftLimAt_of_nonneg_deriv_le {y : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hy_nn : ∀ s ∈ Set.Ioo a b, 0 ≤ y s) :
    Tendsto y (𝓝[<] b) (𝓝 (leftLimAt y b)) ∧
      0 ≤ leftLimAt y b ∧ leftLimAt y b ≤ y a * Real.exp (-lam * (b - a)) := by
  let z : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * y s
  have hanti : AntitoneOn z (Set.Ico a b) := antitoneOn_exp_mul_of_deriv_le hcont hderiv
  have hbdd : BddBelow (z '' Set.Ioo a b) := ⟨0, by
    rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg (Real.exp_pos _).le (hy_nn s hs)⟩
  have hz_tendsto : Tendsto z (𝓝[<] b) (𝓝 (sInf (z '' Set.Ioo a b))) :=
    (hanti.mono Set.Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left (Set.nonempty_Ioo.mpr hab) hbdd
  have hexp_tendsto : Tendsto (fun s ↦ Real.exp (-lam * s)) (𝓝[<] b) (𝓝 (Real.exp (-lam * b))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.tendsto
  have hy_tendsto : Tendsto y (𝓝[<] b) (𝓝 (Real.exp (-lam * b) * sInf (z '' Set.Ioo a b))) := by
    refine (hexp_tendsto.mul hz_tendsto).congr fun s ↦ ?_
    simp only [z, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hlim_eq : leftLimAt y b = Real.exp (-lam * b) * sInf (z '' Set.Ioo a b) :=
    leftLimAt_eq_of_tendsto hy_tendsto
  have hLz_nn : 0 ≤ sInf (z '' Set.Ioo a b) := le_csInf ((Set.nonempty_Ioo.mpr hab).image z)
    fun _ ⟨s, hs, hx⟩ ↦ hx ▸ mul_nonneg (Real.exp_pos _).le (hy_nn s hs)
  have hLz_le : sInf (z '' Set.Ioo a b) ≤ z a := by
    obtain ⟨m, hm⟩ := Set.nonempty_Ioo.mpr hab
    exact (csInf_le hbdd (Set.mem_image_of_mem z hm)).trans
      (hanti ⟨le_rfl, hab⟩ (Set.Ioo_subset_Ico_self hm) hm.1.le)
  refine ⟨hlim_eq ▸ hy_tendsto, hlim_eq ▸ mul_nonneg (Real.exp_pos _).le hLz_nn, ?_⟩
  rw [hlim_eq]
  calc Real.exp (-lam * b) * sInf (z '' Set.Ioo a b)
      ≤ Real.exp (-lam * b) * (Real.exp (lam * a) * y a) := by gcongr
    _ = y a * Real.exp (-lam * (b - a)) := exp_neg_mul_sub lam a b (y a)

/-- Single-interval upper endpoint comparison when `Tendsto y (𝓝[<] b) (𝓝 L)` holds. -/
theorem le_mul_exp_of_deriv_le_tendsto_nhdsLT {y : ℝ → ℝ} {a b lam L : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hL : Tendsto y (𝓝[<] b) (𝓝 L)) :
    L ≤ y a * Real.exp (-lam * (b - a)) := by
  have hanti := antitoneOn_exp_mul_of_deriv_le hcont hderiv
  have hexp_tendsto :
      Tendsto (fun s ↦ Real.exp (lam * s) * y s) (𝓝[<] b) (𝓝 (Real.exp (lam * b) * L)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt.tendsto).mul
      hL
  have hev : ∀ᶠ s in 𝓝[<] b, Real.exp (lam * s) * y s ≤ Real.exp (lam * a) * y a := by
    filter_upwards [Ico_mem_nhdsLT hab] with s hs; exact hanti ⟨le_rfl, hab⟩ hs hs.1
  have hle := le_of_tendsto hexp_tendsto hev
  calc L = Real.exp (-lam * b) * (Real.exp (lam * b) * L) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-lam * b) * (Real.exp (lam * a) * y a) := by gcongr
    _ = y a * Real.exp (-lam * (b - a)) := exp_neg_mul_sub lam a b (y a)

/-- Global upper impulsive Grönwall bound at grid nodes assuming existence of left limits. -/
theorem impulsive_gronwall_le_grid_of_tendsto {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n : ℕ, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, jumpAt y (t n) ≤ g n) (n : ℕ) :
    y (t n) ≤ y 0 * Real.exp (-lam * (t n - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)) := by
  induction n with
  | zero => simp [ht.zero]
  | succ n ih =>
    obtain ⟨L, hL⟩ := hlim n
    have hL_le := le_mul_exp_of_deriv_le_tendsto_nhdsLT (ht.lt_succ n) (hcont n) (hderiv n) hL
    have hy_step : y (t (n + 1)) ≤ g (n + 1) + y (t n) * Real.exp (-lam * (t (n + 1) - t n)) := by
      have hj := hjump (n + 1) (Nat.le_add_left 1 n)
      rw [jumpAt_eq_of_tendsto hL] at hj
      linarith
    have hexp_nn : 0 ≤ Real.exp (-lam * (t (n + 1) - t n)) := (Real.exp_pos _).le
    calc y (t (n + 1))
        ≤ g (n + 1) + y (t n) * Real.exp (-lam * (t (n + 1) - t n)) := hy_step
      _ ≤ g (n + 1) +
            (y 0 * Real.exp (-lam * (t n - t 0)) +
              ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k))) *
              Real.exp (-lam * (t (n + 1) - t n)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right ih hexp_nn) _
      _ = y 0 * Real.exp (-lam * (t (n + 1) - t 0)) +
            ∑ k ∈ Finset.Icc 1 (n + 1), g k * Real.exp (-lam * (t (n + 1) - t k)) := by
          rw [gronwall_rhs_step t g (y 0) lam (t 0) n 1 (t (n + 1)) (t n),
            Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), sub_self, mul_zero, Real.exp_zero,
            mul_one]
          ring

/-- **Upper Impulsive Grönwall Theorem (grid-node bound).**
For a nonnegative trajectory `y` on `[0, ∞)` satisfying `y' ≤ -lam * y` on each `(t n, t (n + 1))`
with right continuity at `t n` and jumps `jumpAt y (t n) ≤ g n` for `n ≥ 1`,
`y (t n) ≤ y 0 * exp (-lam * (t n - t 0)) + ∑ k ∈ Icc 1 n, g k * exp (-lam * (t n - t k))`. -/
theorem impulsive_gronwall_le_grid {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, jumpAt y (t n) ≤ g n) (n : ℕ) :
    y (t n) ≤ y 0 * Real.exp (-lam * (t n - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)) :=
  impulsive_gronwall_le_grid_of_tendsto ht hcont
    (fun m ↦ ⟨leftLimAt y (t (m + 1)),
      (tendsto_leftLimAt_of_nonneg_deriv_le (ht.lt_succ m) (hcont m) (hderiv m)
        fun _ hs ↦ hy_nn _ ((ht.nonneg m).trans hs.1.le)).1⟩)
    hderiv hjump n

/-- **Upper Impulsive Grönwall Theorem (pointwise bound on `[t n, t (n + 1))`).** -/
theorem impulsive_gronwall_le_of_mem_Ico {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, jumpAt y (t n) ≤ g n) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t n) (t (n + 1))) :
    y s ≤ y 0 * Real.exp (-lam * (s - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (s - t k)) := by
  have hs_le := le_mul_exp_of_deriv_le_Ico (ht.lt_succ n) (hcont n) (hderiv n) hs
  have hgrid := impulsive_gronwall_le_grid ht hy_nn hcont hderiv hjump n
  have hexp_nn : 0 ≤ Real.exp (-lam * (s - t n)) := (Real.exp_pos _).le
  calc y s ≤ (y 0 * Real.exp (-lam * (t n - t 0)) +
            ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k))) *
            Real.exp (-lam * (s - t n)) := hs_le.trans (mul_le_mul_of_nonneg_right hgrid hexp_nn)
    _ = y 0 * Real.exp (-lam * (s - t 0)) +
          ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (s - t k)) :=
        gronwall_rhs_step t g (y 0) lam (t 0) n 1 s (t n)

/-- **Global vanishing via Upper Impulsive Grönwall.**
If `0 < lam` and the impulsive forcing sum `∑ k ∈ Finset.Icc 1 n, g k * exp (-lam * (t n - t k))`
tends to `0` as `n → ∞`, then `y s → 0` as `s → +∞`. -/
theorem tendsto_zero_of_impulsive_gronwall {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hlam : 0 < lam) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, jumpAt y (t n) ≤ g n)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)))
      atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  let H : ℕ → ℝ := fun n ↦
    y 0 * Real.exp (-lam * (t n - t 0)) + ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k))
  have hexp_zero : Tendsto (fun n ↦ y 0 * Real.exp (-lam * (t n - t 0))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ t n - t 0) atTop atTop := by
      simpa [sub_eq_add_neg] using ht.tendsto_atTop.atTop_add (tendsto_const_nhds (x := -t 0))
    have harg : Tendsto (fun n ↦ lam * (t n - t 0)) atTop atTop := hsub.const_mul_atTop hlam
    simpa [neg_mul] using
      (tendsto_const_nhds (x := y 0)).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)
  have hH_zero : Tendsto H atTop (𝓝 0) := by
    simpa only [add_zero] using hexp_zero.add hsum
  have hH_step : Tendsto (fun s ↦ H (stepIndex t s)) atTop (𝓝 0) :=
    hH_zero.comp (tendsto_stepIndex_atTop ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_step
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ hy_nn s hs) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hmem := mem_Ico_stepIndex ht hs
  have hy_s := le_mul_exp_of_deriv_le_Ico (ht.lt_succ (stepIndex t s))
    (hcont (stepIndex t s)) (hderiv (stepIndex t s)) hmem
  have hexp_le : Real.exp (-lam * (s - t (stepIndex t s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (sub_nonneg.mpr hmem.1))
  calc y s ≤ y (t (stepIndex t s)) * Real.exp (-lam * (s - t (stepIndex t s))) := hy_s
    _ ≤ y (t (stepIndex t s)) * 1 := mul_le_mul_of_nonneg_left hexp_le (hy_nn _ (ht.nonneg _))
    _ = y (t (stepIndex t s)) := mul_one _
    _ ≤ H (stepIndex t s) := impulsive_gronwall_le_grid ht hy_nn hcont hderiv hjump (stepIndex t s)

/-- Grid-node upper impulsive Grönwall bound under `|jumpAt y (t n)| ≤ g n`. -/
theorem impulsive_gronwall_le_grid_of_abs_jump {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, |jumpAt y (t n)| ≤ g n) (n : ℕ) :
    y (t n) ≤ y 0 * Real.exp (-lam * (t n - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)) :=
  impulsive_gronwall_le_grid ht hy_nn hcont hderiv
    (fun k hk ↦ (le_abs_self _).trans (hjump k hk)) n

/-- Pointwise upper impulsive Grönwall bound on `[t n, t (n + 1))` under
`|jumpAt y (t n)| ≤ g n`. -/
theorem impulsive_gronwall_le_of_mem_Ico_of_abs_jump {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, |jumpAt y (t n)| ≤ g n) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t n) (t (n + 1))) :
    y s ≤ y 0 * Real.exp (-lam * (s - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (s - t k)) :=
  impulsive_gronwall_le_of_mem_Ico ht hy_nn hcont hderiv
    (fun k hk ↦ (le_abs_self _).trans (hjump k hk)) hs

/-- Global vanishing via Upper Impulsive Grönwall under `|jumpAt y (t n)| ≤ g n`. -/
theorem tendsto_zero_of_impulsive_gronwall_of_abs_jump {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hlam : 0 < lam) (hy_nn : ∀ s ≥ 0, 0 ≤ y s)
    (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -lam * y s)
    (hjump : ∀ n ≥ 1, |jumpAt y (t n)| ≤ g n)
    (hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)))
      atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) :=
  tendsto_zero_of_impulsive_gronwall ht hlam hy_nn hcont hderiv
    (fun k hk ↦ (le_abs_self _).trans (hjump k hk)) hsum

end UpperGronwall

/-! ### 4. Lower Impulsive Grönwall Comparison (from `0` and from Tail `N₀`) -/

section LowerGronwall

private lemma neg_deriv_le {y : ℝ → ℝ} {a b lam : ℝ}
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s) :
    ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (fun x ↦ -y x) s ∧
      deriv (fun x ↦ -y x) s ≤ -lam * (-y s) := by
  intro s hs
  refine ⟨(hderiv s hs).1.neg, ?_⟩
  rw [show deriv (fun x ↦ -y x) s = deriv (-y) s from rfl, ((hderiv s hs).1.hasDerivAt.neg).deriv]
  linarith [(hderiv s hs).2]

/-- On any interval `a ≤ b`, if `y` is right-continuous at `a` and satisfies `-lam * y ≤ y'` on
`(a, b)`, then `s ↦ Real.exp (lam * s) * y s` is monotone nondecreasing on `[a, b)`. -/
theorem monotoneOn_exp_mul_of_le_deriv {y : ℝ → ℝ} {a b lam : ℝ}
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s) :
    MonotoneOn (fun s ↦ Real.exp (lam * s) * y s) (Set.Ico a b) := by
  have hanti := antitoneOn_exp_mul_of_deriv_le (y := fun x ↦ -y x) (lam := lam)
    hcont.neg (neg_deriv_le hderiv)
  intro s hs t ht hst
  have h := hanti hs ht hst
  dsimp only at h
  linarith

/-- Reverse single-interval Grönwall bound on `[a, b)`:
`y a * Real.exp (-lam * (s - a)) ≤ y s`. -/
theorem mul_exp_le_of_le_deriv_Ico {y : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    {s : ℝ} (hs : s ∈ Set.Ico a b) :
    y a * Real.exp (-lam * (s - a)) ≤ y s := by
  have h := le_mul_exp_of_deriv_le_Ico (y := fun x ↦ -y x) (lam := lam)
    hab hcont.neg (neg_deriv_le hderiv) hs
  linarith

/-- Reverse single-interval endpoint comparison at `b` given `Tendsto y (𝓝[<] b) (𝓝 L)`. -/
theorem mul_exp_le_of_le_deriv_tendsto_nhdsLT {y : ℝ → ℝ} {a b lam L : ℝ} (hab : a < b)
    (hcont : ContinuousWithinAt y (Set.Ici a) a)
    (hderiv : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hL : Tendsto y (𝓝[<] b) (𝓝 L)) :
    y a * Real.exp (-lam * (b - a)) ≤ L := by
  have h := le_mul_exp_of_deriv_le_tendsto_nhdsLT (y := fun x ↦ -y x) (lam := lam)
    hab hcont.neg (neg_deriv_le hderiv) hL.neg
  linarith

/-- **Lower Impulsive Grönwall Theorem from tail index `N₀` (grid nodes).**
For all `n ≥ N₀`,
`y (t N₀) * exp (-lam * (t n - t N₀)) + ∑ k ∈ Icc (N₀ + 1) n, g k * exp (-lam * (t n - t k))`
is bounded above by `y (t n)`. -/
theorem impulsive_gronwall_ge_grid_from {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ} {N₀ : ℕ}
    (ht : IsImpulsiveGrid t) (hcont : ∀ n ≥ N₀, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n ≥ N₀, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n ≥ N₀, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hjump : ∀ k ≥ N₀ + 1, g k ≤ jumpAt y (t k)) {n : ℕ} (hn : N₀ ≤ n) :
    y (t N₀) * Real.exp (-lam * (t n - t N₀)) +
      ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (t n - t k)) ≤ y (t n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨L, hL⟩ := hlim n hn
    have hL_ge := mul_exp_le_of_le_deriv_tendsto_nhdsLT (ht.lt_succ n)
      (hcont n hn) (hderiv n hn) hL
    have hy_step : g (n + 1) + y (t n) * Real.exp (-lam * (t (n + 1) - t n)) ≤ y (t (n + 1)) := by
      have hj := hjump (n + 1) (Nat.add_le_add_right hn 1)
      rw [jumpAt_eq_of_tendsto hL] at hj
      linarith
    have hexp_nn : 0 ≤ Real.exp (-lam * (t (n + 1) - t n)) := (Real.exp_pos _).le
    calc y (t N₀) * Real.exp (-lam * (t (n + 1) - t N₀)) +
          ∑ k ∈ Finset.Icc (N₀ + 1) (n + 1), g k * Real.exp (-lam * (t (n + 1) - t k))
        = g (n + 1) +
            (y (t N₀) * Real.exp (-lam * (t n - t N₀)) +
              ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (t n - t k))) *
              Real.exp (-lam * (t (n + 1) - t n)) := by
          rw [gronwall_rhs_step t g (y (t N₀)) lam (t N₀) n (N₀ + 1) (t (n + 1)) (t n),
            Finset.sum_Icc_succ_top (Nat.add_le_add_right hn 1), sub_self, mul_zero,
            Real.exp_zero, mul_one]
          ring
      _ ≤ g (n + 1) + y (t n) * Real.exp (-lam * (t (n + 1) - t n)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right ih hexp_nn) _
      _ ≤ y (t (n + 1)) := hy_step

/-- **Lower Impulsive Grönwall Theorem from tail index `N₀`
(pointwise on `[t n, t (n + 1))`).** -/
theorem impulsive_gronwall_ge_of_mem_Ico_from {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ} {N₀ : ℕ}
    (ht : IsImpulsiveGrid t) (hcont : ∀ n ≥ N₀, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n ≥ N₀, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n ≥ N₀, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hjump : ∀ k ≥ N₀ + 1, g k ≤ jumpAt y (t k)) {n : ℕ} (hn : N₀ ≤ n) {s : ℝ}
    (hs : s ∈ Set.Ico (t n) (t (n + 1))) :
    y (t N₀) * Real.exp (-lam * (s - t N₀)) +
      ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (s - t k)) ≤ y s := by
  have hs_ge := mul_exp_le_of_le_deriv_Ico (ht.lt_succ n) (hcont n hn) (hderiv n hn) hs
  have hgrid := impulsive_gronwall_ge_grid_from ht hcont hlim hderiv hjump hn
  have hexp_nn : 0 ≤ Real.exp (-lam * (s - t n)) := (Real.exp_pos _).le
  calc y (t N₀) * Real.exp (-lam * (s - t N₀)) +
        ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (s - t k))
      = (y (t N₀) * Real.exp (-lam * (t n - t N₀)) +
          ∑ k ∈ Finset.Icc (N₀ + 1) n, g k * Real.exp (-lam * (t n - t k))) *
          Real.exp (-lam * (s - t n)) :=
        (gronwall_rhs_step t g (y (t N₀)) lam (t N₀) n (N₀ + 1) s (t n)).symm
    _ ≤ y (t n) * Real.exp (-lam * (s - t n)) := mul_le_mul_of_nonneg_right hgrid hexp_nn
    _ ≤ y s := hs_ge

/-- **Lower Impulsive Grönwall Theorem from `n = 0` (grid-node bound).** -/
theorem impulsive_gronwall_ge_grid {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n : ℕ, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hjump : ∀ k ≥ 1, g k ≤ jumpAt y (t k)) (n : ℕ) :
    y 0 * Real.exp (-lam * (t n - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (t n - t k)) ≤ y (t n) := by
  simpa [ht.zero] using
    impulsive_gronwall_ge_grid_from (N₀ := 0) ht (fun m _ ↦ hcont m) (fun m _ ↦ hlim m)
      (fun m _ ↦ hderiv m) hjump (Nat.zero_le n)

/-- **Lower Impulsive Grönwall Theorem from `n = 0` (pointwise on `[t n, t (n + 1))`).** -/
theorem impulsive_gronwall_ge_of_mem_Ico {t g : ℕ → ℝ} {y : ℝ → ℝ} {lam : ℝ}
    (ht : IsImpulsiveGrid t) (hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n))
    (hlim : ∀ n : ℕ, ∃ L, Tendsto y (𝓝[<] (t (n + 1))) (𝓝 L))
    (hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ -lam * y s ≤ deriv y s)
    (hjump : ∀ k ≥ 1, g k ≤ jumpAt y (t k)) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (t n) (t (n + 1))) :
    y 0 * Real.exp (-lam * (s - t 0)) +
      ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-lam * (s - t k)) ≤ y s := by
  simpa [ht.zero] using
    impulsive_gronwall_ge_of_mem_Ico_from (N₀ := 0) ht (fun m _ ↦ hcont m) (fun m _ ↦ hlim m)
      (fun m _ ↦ hderiv m) hjump (Nat.zero_le n) hs

end LowerGronwall

/-! ### 5. Harmonic-Exponential Kernel Sums and Universal Rate Invariance -/

section HarmonicExpSum

/-- The harmonic-exponential kernel sum at rate `lam : ℝ` over sequence `t : ℕ → ℝ`:
`∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k))`. -/
noncomputable def harmonicExpSum (lam : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k))

/-- Definitional unfolding of `ODE.harmonicExpSum`. -/
theorem harmonicExpSum_def (lam : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    harmonicExpSum lam t n =
      ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k)) := rfl

@[simp]
theorem harmonicExpSum_zero (lam : ℝ) (t : ℕ → ℝ) : harmonicExpSum lam t 0 = 0 := by
  simp [harmonicExpSum_def]

/-- `harmonicExpSum lam t n` is always nonnegative. -/
theorem harmonicExpSum_nonneg (lam : ℝ) (t : ℕ → ℝ) (n : ℕ) : 0 ≤ harmonicExpSum lam t n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For any monotone sequence `t`, `harmonicExpSum lam t n` is antitone in `lam`. -/
theorem harmonicExpSum_antitone_lam {t : ℕ → ℝ} (ht : Monotone t) {lam₁ lam₂ : ℝ}
    (hlam : lam₁ ≤ lam₂) (n : ℕ) :
    harmonicExpSum lam₂ t n ≤ harmonicExpSum lam₁ t n := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hdiff : 0 ≤ t n - t k := sub_nonneg.mpr (ht (Finset.mem_Icc.mp hk).2)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlam) hdiff)

/-- Splitting `harmonicExpSum` at an index `N₀ ≤ n` into a fixed-length head and tail. -/
theorem harmonicExpSum_split {lam : ℝ} {t : ℕ → ℝ} {N₀ n : ℕ} (hn : N₀ ≤ n) :
    harmonicExpSum lam t n =
      (∑ k ∈ Finset.Icc 1 N₀, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k))) +
        ∑ k ∈ Finset.Icc (N₀ + 1) n, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k)) := by
  rw [harmonicExpSum_def, ← Finset.sum_union]
  · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  · exact Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega

private lemma tendsto_sum_atTop_zero (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ k ∈ s, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ s, f k n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    simpa only [zero_add] using
      (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Any fixed finite head of `harmonicExpSum lam t n` tends to `0` when `0 < lam` and
`Tendsto t atTop atTop`. -/
theorem tendsto_harmonicExpSum_head_zero {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht_top : Tendsto t atTop atTop) (N₀ : ℕ) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 N₀, (1 / (k : ℝ)) * Real.exp (-lam * (t n - t k)))
      atTop (𝓝 0) := by
  refine tendsto_sum_atTop_zero _ _ fun k _ ↦ ?_
  have hsub : Tendsto (fun n ↦ t n - t k) atTop atTop := by
    simpa [sub_eq_add_neg] using ht_top.atTop_add (tendsto_const_nhds (x := -(t k)))
  have harg : Tendsto (fun n ↦ lam * (t n - t k)) atTop atTop := hsub.const_mul_atTop hlam
  simpa [neg_mul] using
    (tendsto_const_nhds (x := 1 / (k : ℝ))).mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg)

private lemma shell_inv_sum_le_one (u : ℕ) :
    ∑ k ∈ Finset.Ioc (u / 2) u, (1 / (k : ℝ)) ≤ 1 := by
  let S := Finset.Ioc (u / 2) u
  have hle : ∀ k ∈ S, (1 / (k : ℝ)) ≤ 1 / ((u / 2 + 1 : ℕ) : ℝ) := fun k hk ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
  have hcard : S.card ≤ u / 2 + 1 := by rw [Nat.card_Ioc]; omega
  calc ∑ k ∈ S, (1 / (k : ℝ))
      ≤ ∑ _ ∈ S, (1 / ((u / 2 + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hle
    _ = (S.card : ℝ) * (1 / ((u / 2 + 1 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((u / 2 + 1 : ℕ) : ℝ) * (1 / ((u / 2 + 1 : ℕ) : ℝ)) := by gcongr
    _ = 1 := mul_one_div_cancel (by positivity)

private lemma geom_half_sum_le_two (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r ≤ 2 := by
  have hexact : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hexact]
  linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ R by positivity]

private lemma harmonicExpSum_doubling_bound {a W : ℕ → ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hW_def : ∀ n, W n = ∑ k ∈ Finset.Icc 1 n, a k ^ 2 / (k : ℝ))
    (hM₀_half : ∀ m, M₀ ≤ m → 2 * W m ≤ a m ^ 2) :
    ∀ k n : ℕ, M₀ ≤ k → k ≤ n → W k ≤ ((k : ℝ) / (n : ℝ)) ^ 2 * W n := by
  let ratio : ℕ → ℝ := fun m ↦ W m / (((m : ℝ) - 1) * (m : ℝ))
  have hW_nn : ∀ n, 0 ≤ W n := fun n ↦ by
    rw [hW_def]; exact Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)
  have hW_step : ∀ m : ℕ, M₀ + 1 ≤ m → ratio (m - 1) ≤ ratio m := fun m hm ↦ by
    have hm4 : 4 ≤ m := (Nat.add_le_add_right hM₀ 1).trans hm
    have hsub : W m - W (m - 1) = a m ^ 2 / (m : ℝ) := by
      have hsucc : m = (m - 1) + 1 := by omega
      nth_rw 1 [hsucc]
      rw [hW_def ((m - 1) + 1), Finset.sum_Icc_succ_top (by omega), ← hW_def (m - 1), ← hsucc]
      ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    have hW_pred : W (m - 1) ≤ ((m : ℝ) - 2) / (m : ℝ) * W m := by
      have hdiv : 2 * W m / (m : ℝ) ≤ a m ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right (hM₀_half m (by omega)) hm_pos.le
      have hid : ((m : ℝ) - 2) / (m : ℝ) * W m = W m - 2 * W m / (m : ℝ) := by field_simp
      linarith
    have hd1 : 0 < ((m : ℝ) - 2) * ((m : ℝ) - 1) := by nlinarith
    have hd2 : 0 < ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
    have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simp only [ratio, hcast_m1]
    rw [show (m : ℝ) - 1 - 1 = (m : ℝ) - 2 by ring, div_le_div_iff₀ hd1 hd2]
    calc W (m - 1) * (((m : ℝ) - 1) * (m : ℝ))
        ≤ ((m : ℝ) - 2) / (m : ℝ) * W m * (((m : ℝ) - 1) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hW_pred hd2.le
      _ = W m * (((m : ℝ) - 2) * ((m : ℝ) - 1)) := by field_simp
  have hW_ratio : ∀ k n : ℕ, M₀ ≤ k → k ≤ n → ratio k ≤ ratio n := fun k n hk hkn ↦ by
    induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hkn ih => exact ih.trans (by simpa using hW_step (n + 1) (by omega))
  intro k n hk hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hWk_le : W k ≤ (((k : ℝ) - 1) * (k : ℝ)) / (((n : ℝ) - 1) * (n : ℝ)) * W n := by
    have hr := hW_ratio k n hk hkn
    simp only [ratio] at hr
    rw [div_le_iff₀ (mul_pos (by linarith) hk_pos)] at hr
    calc W k ≤ W n / (((n : ℝ) - 1) * (n : ℝ)) * (((k : ℝ) - 1) * (k : ℝ)) := hr
      _ = (((k : ℝ) - 1) * (k : ℝ)) / (((n : ℝ) - 1) * (n : ℝ)) * W n := by ring
  have hfrac_le : (((k : ℝ) - 1) * (k : ℝ)) / (((n : ℝ) - 1) * (n : ℝ)) ≤
      ((k : ℝ) / (n : ℝ)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (mul_pos (by linarith) hn_pos) (sq_pos_of_pos hn_pos)]
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    nlinarith [mul_nonneg (mul_nonneg hk_pos.le hn_pos.le) (sub_nonneg.mpr hkn_r)]
  exact hWk_le.trans (mul_le_mul_of_nonneg_right hfrac_le (hW_nn n))

private lemma harmonicExpSum_dyadic_shell_sum {a W : ℕ → ℝ} {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (hW_def : ∀ n, W n = ∑ k ∈ Finset.Icc 1 n, a k ^ 2 / (k : ℝ))
    (hW_bound : ∀ k n : ℕ, M₀ ≤ k → k ≤ n → W k ≤ ((k : ℝ) / (n : ℝ)) ^ 2 * W n)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc M₀ n, a k / (k : ℝ) ≤ 2 * √(W n) := by
  have hW_nn : 0 ≤ W n := by
    rw [hW_def]; exact Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)
  rcases lt_or_ge n M₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (not_le_of_gt hlt), Finset.sum_empty]; positivity
  let R : ℕ := Nat.clog 2 (n + 1) + 1
  let B : ℕ → Finset ℕ := fun r ↦
    (Finset.Icc M₀ n).filter fun k ↦ n / 2 ^ (r + 1) < k ∧ k ≤ n / 2 ^ r
  have hdisj : Set.PairwiseDisjoint (Finset.range R : Set ℕ) B := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [B, Finset.mem_filter] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.div_le_div_left (a := n)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : r₁ + 1 ≤ r₂))
        (Nat.pow_pos Nat.zero_lt_two)
      omega
    · have := Nat.div_le_div_left (a := n)
        (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : r₂ + 1 ≤ r₁))
        (Nat.pow_pos Nat.zero_lt_two)
      omega
  have hpart : (Finset.range R).biUnion B = Finset.Icc M₀ n := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ ?_⟩
    have hpow : n < 2 ^ Nat.clog 2 (n + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_pow_clog (by decide) (n + 1))
    have hex : ∃ r : ℕ, n / 2 ^ r < k :=
      ⟨Nat.clog 2 (n + 1), by rw [Nat.div_eq_of_lt hpow]; omega⟩
    classical
    let r₀ := Nat.find hex
    have hr₀_spec : n / 2 ^ r₀ < k := Nat.find_spec hex
    have hr₀_le : r₀ ≤ Nat.clog 2 (n + 1) :=
      Nat.find_min' hex (by rw [Nat.div_eq_of_lt hpow]; omega)
    have hr₀_ne : r₀ ≠ 0 := fun hr0 ↦ by rw [hr0, pow_zero, Nat.div_one] at hr₀_spec; omega
    refine ⟨r₀ - 1, by omega, hk, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr₀_ne)]
    · exact not_lt.mp (Nat.find_min hex (Nat.pred_lt hr₀_ne))
  have hshell : ∀ r ∈ Finset.range R, ∑ k ∈ B r, a k / (k : ℝ) ≤ (1 / 2 : ℝ) ^ r * √(W n) := by
    intro r _
    by_cases hne : (B r).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hk₀
      let u : ℕ := n / 2 ^ r
      have hu_ge : M₀ ≤ u := hk₀.1.1.trans hk₀.2.2
      have hB_u : B r ⊆ Finset.Icc 1 u := fun k hk ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_Icc] at hk
        exact Finset.mem_Icc.mpr ⟨by omega, hk.2.2⟩
      have hB_Ioc : B r ⊆ Finset.Ioc (u / 2) u := fun k hk ↦ by
        simp only [B, Finset.mem_filter] at hk
        have hdiv : n / 2 ^ (r + 1) = u / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Finset.mem_Ioc.mpr ⟨hdiv ▸ hk.2.1, hk.2.2⟩
      have hcs : ∑ k ∈ B r, a k / (k : ℝ) ≤
          √(∑ k ∈ B r, a k ^ 2 / (k : ℝ)) * √(∑ k ∈ B r, (1 / (k : ℝ))) := by
        have h1 : ∑ k ∈ B r, a k / (k : ℝ) = ∑ k ∈ B r, (a k / √(k : ℝ)) * (1 / √(k : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (Nat.cast_nonneg k)]
        have h2 : ∑ k ∈ B r, (a k / √(k : ℝ)) ^ 2 = ∑ k ∈ B r, a k ^ 2 / (k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        have h3 : ∑ k ∈ B r, (1 / √(k : ℝ)) ^ 2 = ∑ k ∈ B r, (1 / (k : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
        rw [h1, ← h2, ← h3]
        exact Real.sum_mul_le_sqrt_mul_sqrt (B r) _ _
      have h_inv_le : ∑ k ∈ B r, (1 / (k : ℝ)) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hB_Ioc fun _ _ _ ↦ by positivity).trans
          (shell_inv_sum_le_one u)
      have h_W_le : ∑ k ∈ B r, a k ^ 2 / (k : ℝ) ≤ ((1 / 2 : ℝ) ^ r) ^ 2 * W n := by
        have hsub : ∑ k ∈ B r, a k ^ 2 / (k : ℝ) ≤ W u := by
          rw [hW_def u]
          exact Finset.sum_le_sum_of_subset_of_nonneg hB_u fun _ _ _ ↦
            div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hu_frac : (u : ℝ) / (n : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
          have hu_mul : (u : ℝ) * (2 : ℝ) ^ r ≤ (n : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self n (2 ^ r)
          rw [one_div_pow, div_le_div_iff₀ hn_pos (by positivity)]
          simpa only [one_mul] using hu_mul
        exact hsub.trans ((hW_bound u n hu_ge (Nat.div_le_self n (2 ^ r))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu_frac 2) hW_nn))
      have hsqrt1 : √(∑ k ∈ B r, a k ^ 2 / (k : ℝ)) ≤ (1 / 2 : ℝ) ^ r * √(W n) :=
        (Real.sqrt_le_sqrt h_W_le).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
      have hsqrt2 : √(∑ k ∈ B r, (1 / (k : ℝ))) ≤ 1 := by simpa using Real.sqrt_le_sqrt h_inv_le
      calc ∑ k ∈ B r, a k / (k : ℝ)
          ≤ √(∑ k ∈ B r, a k ^ 2 / (k : ℝ)) * √(∑ k ∈ B r, (1 / (k : ℝ))) := hcs
        _ ≤ ((1 / 2 : ℝ) ^ r * √(W n)) * 1 :=
            mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ r * √(W n) := mul_one _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
  calc ∑ k ∈ Finset.Icc M₀ n, a k / (k : ℝ)
      = ∑ k ∈ (Finset.range R).biUnion B, a k / (k : ℝ) := by rw [hpart]
    _ = ∑ r ∈ Finset.range R, ∑ k ∈ B r, a k / (k : ℝ) := Finset.sum_biUnion hdisj
    _ ≤ ∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r * √(W n) := Finset.sum_le_sum hshell
    _ = (∑ r ∈ Finset.range R, (1 / 2 : ℝ) ^ r) * √(W n) := (Finset.sum_mul ..).symm
    _ ≤ 2 * √(W n) := mul_le_mul_of_nonneg_right (geom_half_sum_le_two R) (Real.sqrt_nonneg _)

private lemma tendsto_harmonicExpSum_half {lam : ℝ} (hlam : 0 < lam) {t : ℕ → ℝ}
    (ht_top : Tendsto t atTop atTop) (h2 : Tendsto (harmonicExpSum (2 * lam) t) atTop (𝓝 0)) :
    Tendsto (harmonicExpSum lam t) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ Real.exp (lam * t k)
  let W : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k ^ 2 / (k : ℝ)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ Real.exp_pos _
  have ha_top : Tendsto a atTop atTop :=
    Real.tendsto_exp_atTop.comp (ht_top.const_mul_atTop hlam)
  have hW_nn : ∀ n : ℕ, 0 ≤ W n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg k)
  have h_double_eq : ∀ n : ℕ, harmonicExpSum (2 * lam) t n = W n / a n ^ 2 := fun n ↦ by
    rw [harmonicExpSum_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (-(2 * lam) * (t n - t k)) = a k ^ 2 / a n ^ 2 := by
      simp only [a, sq, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    ring
  have h_single_eq : ∀ n : ℕ,
      harmonicExpSum lam t n = (∑ k ∈ Finset.Icc 1 n, a k / (k : ℝ)) / a n := fun n ↦ by
    rw [harmonicExpSum_def, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (-lam * (t n - t k)) = a k / a n := by
      simp only [a, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    ring
  have hev_half : ∀ᶠ m in atTop, W m / a m ^ 2 < 1 / 2 :=
    (tendsto_order.1 (by simpa only [← h_double_eq] using h2)).2 (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_half
  let M₀ : ℕ := max N₀ 3
  have hM₀_half : ∀ m : ℕ, M₀ ≤ m → 2 * W m ≤ a m ^ 2 := fun m hm ↦ by
    have hlt := (hN₀ m ((le_max_left N₀ 3).trans hm)).le
    rw [div_le_iff₀ (sq_pos_of_pos (ha_pos m))] at hlt
    linarith
  have hW_bound := harmonicExpSum_doubling_bound (le_max_right N₀ 3) (fun _ ↦ rfl) hM₀_half
  have htail_bound := harmonicExpSum_dyadic_shell_sum
    ((by decide : 1 ≤ 3).trans (le_max_right N₀ 3)) (fun _ ↦ rfl) hW_bound
  let C : ℝ := ∑ k ∈ Finset.Icc 1 (M₀ - 1), a k / (k : ℝ)
  have h_upper : ∀ n : ℕ,
      harmonicExpSum lam t n ≤ C / a n + 2 * √(harmonicExpSum (2 * lam) t n) := fun n ↦ by
    have hdisj : Disjoint (Finset.Icc 1 (M₀ - 1)) (Finset.Icc M₀ n) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (M₀ - 1) ∪ Finset.Icc M₀ n := fun k hk ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
    have hsplit : ∑ k ∈ Finset.Icc 1 n, a k / (k : ℝ) ≤
        C + ∑ k ∈ Finset.Icc M₀ n, a k / (k : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 n, a k / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 (M₀ - 1) ∪ Finset.Icc M₀ n, a k / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              div_nonneg (ha_pos _).le (Nat.cast_nonneg _)
        _ = C + ∑ k ∈ Finset.Icc M₀ n, a k / (k : ℝ) := Finset.sum_union hdisj
    have hdiv : harmonicExpSum lam t n ≤ (C + 2 * √(W n)) / a n := by
      rw [h_single_eq]
      exact div_le_div_of_nonneg_right (hsplit.trans (add_le_add_right (htail_bound n) C))
        (ha_pos n).le
    have hsqrt_div : √(W n) / a n = √(harmonicExpSum (2 * lam) t n) := by
      rw [h_double_eq, Real.sqrt_div (hW_nn n), Real.sqrt_sq (ha_pos n).le]
    calc harmonicExpSum lam t n ≤ (C + 2 * √(W n)) / a n := hdiv
      _ = C / a n + 2 * (√(W n) / a n) := by ring
      _ = C / a n + 2 * √(harmonicExpSum (2 * lam) t n) := by rw [hsqrt_div]
  have hlim_rhs : Tendsto (fun n ↦ C / a n + 2 * √(harmonicExpSum (2 * lam) t n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C / a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha_top
    have h2' : Tendsto (fun n ↦ 2 * √(harmonicExpSum (2 * lam) t n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp h2)
    simpa only [add_zero] using h1.add h2'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun n ↦ harmonicExpSum_nonneg lam t n) (Eventually.of_forall h_upper)

/-- **Universal Rate-Invariance Theorem for harmonic-exponential kernel sums.**
For any nondecreasing sequence `t : ℕ → ℝ` diverging to `+∞` and any positive rates `lam₁, lam₂`,
`harmonicExpSum lam₁ t n → 0` if and only if `harmonicExpSum lam₂ t n → 0`. -/
theorem tendsto_harmonicExpSum_zero_iff {t : ℕ → ℝ} (ht : Monotone t)
    (ht_top : Tendsto t atTop atTop) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    Tendsto (harmonicExpSum lam₁ t) atTop (𝓝 0) ↔
      Tendsto (harmonicExpSum lam₂ t) atTop (𝓝 0) := by
  have h_imp : ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → 0 < μ₂ →
      Tendsto (harmonicExpSum μ₁ t) atTop (𝓝 0) →
      Tendsto (harmonicExpSum μ₂ t) atTop (𝓝 0) := by
    intro μ₁ μ₂ hμ₁ hμ₂ hlim₁
    have h_div_two_pow : ∀ r : ℕ, Tendsto (harmonicExpSum (μ₁ / 2 ^ r) t) atTop (𝓝 0) := by
      intro r
      induction r with
      | zero => simpa using hlim₁
      | succ r ih =>
        refine tendsto_harmonicExpSum_half (by positivity) ht_top ?_
        convert ih using 2
        ring
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos hμ₂ hμ₁) (by norm_num : (1 / 2 : ℝ) < 1)
    have hle : μ₁ / 2 ^ r ≤ μ₂ := by
      rw [one_div_pow, lt_div_iff₀ hμ₁, one_div, inv_mul_eq_div] at hr
      exact hr.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h_div_two_pow r)
      (Eventually.of_forall fun n ↦ harmonicExpSum_nonneg μ₂ t n)
      (Eventually.of_forall fun n ↦ harmonicExpSum_antitone_lam ht hle n)
  exact ⟨h_imp hlam₁ hlam₂, h_imp hlam₂ hlam₁⟩

/-- `EReal` `limsup` characterization of non-vanishing for `harmonicExpSum`:
`0 < limsup (harmonicExpSum lam t n : EReal)` iff `harmonicExpSum lam t` does not vanish. -/
theorem pos_limsup_ereal_harmonicExpSum_iff_not_tendsto_zero (lam : ℝ) (t : ℕ → ℝ) :
    (0 : EReal) < Filter.limsup (fun n ↦ (harmonicExpSum lam t n : EReal)) atTop ↔
      ¬ Tendsto (harmonicExpSum lam t) atTop (𝓝 0) := by
  let u : ℕ → EReal := fun n ↦ (harmonicExpSum lam t n : EReal)
  constructor
  · intro hpos hlim
    have hlim_e : Tendsto u atTop (𝓝 (0 : EReal)) := EReal.tendsto_coe.mpr hlim
    rw [hlim_e.limsup_eq] at hpos
    exact lt_irrefl _ hpos
  · intro hnot
    by_contra hle
    have hle0 : Filter.limsup u atTop ≤ 0 := not_lt.mp hle
    apply hnot
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ n in atTop, u n < (ε : EReal) :=
      eventually_lt_of_limsup_lt (hle0.trans_lt (EReal.coe_pos.mpr hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (harmonicExpSum_nonneg lam t n)]
    exact EReal.coe_lt_coe_iff.mp (hN n hn)

/-- **Rate invariance of the `EReal` `limsup` positivity condition.**
For `0 < lam₁`, `0 < lam₂`, `Monotone t`, and `Tendsto t atTop atTop`,
`0 < limsup (harmonicExpSum lam₁ t n : EReal)` iff
`0 < limsup (harmonicExpSum lam₂ t n : EReal)`. -/
theorem pos_limsup_ereal_harmonicExpSum_iff {t : ℕ → ℝ} (ht : Monotone t)
    (ht_top : Tendsto t atTop atTop) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (0 : EReal) < Filter.limsup (fun n ↦ (harmonicExpSum lam₁ t n : EReal)) atTop ↔
      (0 : EReal) < Filter.limsup (fun n ↦ (harmonicExpSum lam₂ t n : EReal)) atTop := by
  rw [pos_limsup_ereal_harmonicExpSum_iff_not_tendsto_zero,
    pos_limsup_ereal_harmonicExpSum_iff_not_tendsto_zero]
  exact not_congr (tendsto_harmonicExpSum_zero_iff ht ht_top hlam₁ hlam₂)

end HarmonicExpSum

/-! ### 6. Concrete Benchmark Witnesses and Sharpness -/

section Witnesses

/-- Positive grid witness: the linear grid `t n = n` is an impulsive grid. -/
theorem isImpulsiveGrid_natCast : IsImpulsiveGrid (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨Nat.cast_zero, Nat.strictMono_cast, tendsto_natCast_atTop_atTop⟩

private lemma exp_half_lower {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc x ^ 2 / 4 = (x / 2) ^ 2 := by ring
    _ ≤ Real.exp (x / 2) ^ 2 := h2
    _ = Real.exp x := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- Positive harmonic-exponential witness: on the linear grid `t n = n`,
`harmonicExpSum 1 (fun n : ℕ ↦ (n : ℝ))` tends to `0` (with explicit `O(1 / n)` rate). -/
theorem tendsto_harmonicExpSum_natCast :
    Tendsto (harmonicExpSum 1 (fun n : ℕ ↦ (n : ℝ))) atTop (𝓝 0) := by
  let C : ℝ := 16 + 2 / (1 - Real.exp (-1))
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hbound : ∀ n : ℕ, 1 ≤ n → harmonicExpSum 1 (fun k : ℕ ↦ (k : ℝ)) n ≤ C / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let S₁ := (Finset.Icc 1 n).filter (· ≤ n / 2)
    let S₂ := (Finset.Icc 1 n).filter (n / 2 < ·)
    have hpart : Finset.Icc 1 n = S₁ ∪ S₂ := by
      ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; omega
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [S₁, S₂, Finset.mem_filter] at hk1 hk2; omega
    have hS₁_le : ∑ k ∈ S₁, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k)) ≤ 16 / (n : ℝ) := by
      have hterm : ∀ k ∈ S₁,
          (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k)) ≤ 16 / (n : ℝ) ^ 2 := fun k hk ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
        have hdiff : (n : ℝ) / 2 ≤ (n : ℝ) - (k : ℝ) := by
          have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
          linarith
        have h2 : (n : ℝ) ^ 2 / 16 ≤ Real.exp ((n : ℝ) / 2) := by
          linarith [exp_half_lower (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)]
        have hexp1 : Real.exp (-1 * ((n : ℝ) - k)) ≤ Real.exp (-((n : ℝ) / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp2 : Real.exp (-((n : ℝ) / 2)) ≤ 16 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hn_pos)]
          linarith
        calc (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k))
            ≤ 1 * (16 / (n : ℝ) ^ 2) := mul_le_mul (div_le_one_of_le₀ hk1 (by positivity))
              (hexp1.trans hexp2) (Real.exp_pos _).le zero_le_one
          _ = 16 / (n : ℝ) ^ 2 := one_mul _
      have hcard : S₁.card ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (by rw [Nat.card_Icc]; omega)
      calc ∑ k ∈ S₁, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k))
          ≤ ∑ _ ∈ S₁, (16 / (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (S₁.card : ℝ) * (16 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (16 / (n : ℝ) ^ 2) := by gcongr
        _ = 16 / (n : ℝ) := by field_simp
    have hS₂_le : ∑ k ∈ S₂, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k)) ≤
        (2 / (1 - Real.exp (-1))) / (n : ℝ) := by
      have hk_inv : ∀ k ∈ S₂, (1 / (k : ℝ)) ≤ 2 / (n : ℝ) := fun k hk ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1.1
        have h2k : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
        rw [div_le_div_iff₀ hk_pos hn_pos]
        linarith
      have hexp_sum : ∑ k ∈ S₂, Real.exp (-1 * ((n : ℝ) - k)) ≤ 1 / (1 - Real.exp (-1)) := by
        have hmap : ∑ k ∈ S₂, Real.exp (-1 * ((n : ℝ) - k)) =
            ∑ k ∈ S₂, (Real.exp (-1)) ^ (n - k) := Finset.sum_congr rfl fun k hk ↦ by
          have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          rw [← Real.exp_natCast_mul]; congr 1; rw [Nat.cast_sub hkn]; ring
        rw [hmap]
        have himg : ∑ k ∈ S₂, (Real.exp (-1)) ^ (n - k) =
            ∑ j ∈ S₂.image (fun k ↦ n - k), (Real.exp (-1)) ^ j := by
          refine (Finset.sum_image (f := fun j ↦ (Real.exp (-1)) ^ j)
            fun k₁ hk₁ k₂ hk₂ heq ↦ ?_).symm
          have h1 : k₁ ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
          have h2 : k₂ ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2
          omega
        have hsub : S₂.image (fun k ↦ n - k) ⊆ Finset.range (n + 1) := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          exact Finset.mem_range.mpr (by omega)
        have hgeom : ∑ j ∈ Finset.range (n + 1), (Real.exp (-1)) ^ j ≤ 1 / (1 - Real.exp (-1)) := by
          rw [geom_sum_eq (Real.exp_lt_one_iff.mpr (by norm_num)).ne]
          have hsub_le : 1 - Real.exp (-1) ^ (n + 1) ≤ 1 := by
            linarith [pow_nonneg (Real.exp_pos (-1)).le (n + 1)]
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          exact div_le_div_of_nonneg_right hsub_le h1e_pos.le
        rw [himg]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          pow_nonneg (Real.exp_pos _).le _).trans hgeom
      calc ∑ k ∈ S₂, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k))
          ≤ ∑ k ∈ S₂, (2 / (n : ℝ)) * Real.exp (-1 * ((n : ℝ) - k)) := Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hk_inv k hk) (Real.exp_pos _).le
        _ = (2 / (n : ℝ)) * ∑ k ∈ S₂, Real.exp (-1 * ((n : ℝ) - k)) := (Finset.mul_sum ..).symm
        _ ≤ (2 / (n : ℝ)) * (1 / (1 - Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left hexp_sum (by positivity)
        _ = (2 / (1 - Real.exp (-1))) / (n : ℝ) := by ring
    rw [harmonicExpSum_def, hpart, Finset.sum_union hdisj]
    calc (∑ k ∈ S₁, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k))) +
          ∑ k ∈ S₂, (1 / (k : ℝ)) * Real.exp (-1 * ((n : ℝ) - k))
        ≤ 16 / (n : ℝ) + (2 / (1 - Real.exp (-1))) / (n : ℝ) := add_le_add hS₁_le hS₂_le
      _ = C / (n : ℝ) := by simp only [C]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat C)
    (Eventually.of_forall fun n ↦ harmonicExpSum_nonneg 1 _ n) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn using hbound n hn

/-- Negative-sharpness grid witness: `t n = Real.log (n + 1)` is an impulsive grid. -/
theorem isImpulsiveGrid_log_add_one : IsImpulsiveGrid (fun n : ℕ ↦ Real.log (n + 1)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro m n hmn
    exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  · exact Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- On the logarithmic grid `t n = Real.log (n + 1)`, every `n ≥ 1` satisfies
`1 / 2 ≤ harmonicExpSum 1 t n`. -/
theorem one_half_le_harmonicExpSum_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    1 / 2 ≤ harmonicExpSum 1 (fun k : ℕ ↦ Real.log (k + 1)) n := by
  rw [harmonicExpSum_def]
  have hterm : ∀ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((n : ℝ) + 1) ≤
      (1 / (k : ℝ)) * Real.exp (-1 * (Real.log (n + 1) - Real.log (k + 1))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hlog_eq : Real.exp (-1 * (Real.log (n + 1) - Real.log (k + 1))) =
        ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [neg_one_mul, neg_sub, Real.exp_sub, Real.exp_log (by positivity),
        Real.exp_log (by positivity)]
    rw [hlog_eq]
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) = (1 / (k : ℝ)) * ((k : ℝ) / ((n : ℝ) + 1)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by positivity)
  have hsum : (n : ℝ) / ((n : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 n,
        (1 / (k : ℝ)) * Real.exp (-1 * (Real.log (n + 1) - Real.log (k + 1))) := by
    calc (n : ℝ) / ((n : ℝ) + 1)
        = ∑ _ ∈ Finset.Icc 1 n, ((1 : ℝ) / ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
      _ ≤ ∑ k ∈ Finset.Icc 1 n,
            (1 / (k : ℝ)) * Real.exp (-1 * (Real.log (n + 1) - Real.log (k + 1))) :=
          Finset.sum_le_sum hterm
  have hhalf : (1 : ℝ) / 2 ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact hhalf.trans hsum

/-- Negative harmonic-exponential witness: on the logarithmic grid `t n = Real.log (n + 1)`,
`harmonicExpSum 1 t` does not converge to `0`. -/
theorem not_tendsto_harmonicExpSum_log_add_one :
    ¬ Tendsto (harmonicExpSum 1 (fun k : ℕ ↦ Real.log (k + 1))) atTop (𝓝 0) := by
  intro hlim
  have hle : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      ((eventually_ge_atTop 1).mono fun n hn ↦ one_half_le_harmonicExpSum_log_add_one hn)
  linarith

/-- Non-vacuity witness for the Upper Impulsive Grönwall Theorem: the piecewise-exponential
trajectory `y s = (1 / (⌊s⌋₊ + 1 : ℝ)) * Real.exp (-(s - ↑⌊s⌋₊))` on the linear grid `t n = n`
satisfies all hypotheses of `ODE.impulsive_gronwall_le_grid` and
`ODE.tendsto_zero_of_impulsive_gronwall` with `lam = 1`, `g n = 1 / (n : ℝ)`, and vanishes. -/
theorem impulsive_gronwall_decay_witness :
    let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let y : ℝ → ℝ := fun s ↦ (1 / ((Nat.floor s : ℝ) + 1)) * Real.exp (-(s - (Nat.floor s : ℝ)))
    let g : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
    IsImpulsiveGrid t ∧
      (∀ s ≥ 0, 0 ≤ y s) ∧
      (∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n)) ∧
      (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), DifferentiableAt ℝ y s ∧ deriv y s ≤ -1 * y s) ∧
      (∀ n ≥ 1, jumpAt y (t n) ≤ g n) ∧
      (∀ n : ℕ, y (t n) ≤ y 0 * Real.exp (-1 * (t n - t 0)) +
        ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-1 * (t n - t k))) ∧
      Tendsto y atTop (𝓝 0) := by
  intro t y g
  have hfloor_eq : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) → Nat.floor s = n :=
    fun n s hs ↦ Nat.floor_eq_iff (Nat.cast_nonneg n |>.trans hs.1) |>.mpr
      ⟨hs.1, by simpa using hs.2⟩
  have hy_nn : ∀ s ≥ 0, 0 ≤ y s := fun s _ ↦ by positivity
  have hcont : ∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n) := fun n ↦ by
    have hlt_n : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hev : ∀ᶠ s in 𝓝[Set.Ici (n : ℝ)] (n : ℝ),
        y s = (1 / ((n : ℝ) + 1)) * Real.exp (-(s - (n : ℝ))) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt_n), self_mem_nhdsWithin]
        with s hs_lt hs_ge
      simp only [y, hfloor_eq n ⟨hs_ge, hs_lt⟩]
    have hc : ContinuousAt (fun s ↦ (1 / ((n : ℝ) + 1)) * Real.exp (-(s - (n : ℝ)))) (n : ℝ) := by
      fun_prop
    refine ContinuousWithinAt.congr_of_eventuallyEq hc.continuousWithinAt hev ?_
    simp [y, t]
  have hderiv : ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)),
      DifferentiableAt ℝ y s ∧ deriv y s ≤ -1 * y s := fun n s hs ↦ by
    have hev : ∀ᶠ x in 𝓝 s, y x = (1 / ((n : ℝ) + 1)) * Real.exp (-(x - (n : ℝ))) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
      simp only [y, hfloor_eq n ⟨hx.1.le, by simpa [t] using hx.2⟩]
    have hfl_s := hfloor_eq n ⟨hs.1.le, by simpa [t] using hs.2⟩
    have hd : HasDerivAt (fun x ↦ (1 / ((n : ℝ) + 1)) * Real.exp (-(x - (n : ℝ))))
        (-1 * ((1 / ((n : ℝ) + 1)) * Real.exp (-(s - (n : ℝ))))) s := by
      have hsub : HasDerivAt (fun x ↦ -(x - (n : ℝ))) (-1) s := ((hasDerivAt_id s).sub_const _).neg
      simpa [mul_comm, mul_assoc] using (hsub.exp.const_mul (1 / ((n : ℝ) + 1)))
    have hd_y : HasDerivAt y (-1 * y s) s :=
      (hd.congr_of_eventuallyEq hev).congr_deriv (by simp [y, hfl_s])
    exact ⟨hd_y.differentiableAt, hd_y.deriv.le⟩
  have hjump : ∀ n ≥ 1, jumpAt y (t n) ≤ g n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlt_m : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have htend : Tendsto y (𝓝[<] (t (m + 1)))
        (𝓝 ((1 / ((m : ℝ) + 1)) * Real.exp (-1))) := by
      have hev : y =ᶠ[𝓝[<] ((m + 1 : ℕ) : ℝ)]
          fun s ↦ (1 / ((m : ℝ) + 1)) * Real.exp (-(s - (m : ℝ))) := by
        filter_upwards [Ioo_mem_nhdsLT hlt_m] with s hs
        simp only [y, hfloor_eq m ⟨hs.1.le, hs.2⟩]
      have hcont_f : Continuous fun s : ℝ ↦ (1 / ((m : ℝ) + 1)) * Real.exp (-(s - (m : ℝ))) := by
        fun_prop
      have hc : Tendsto (fun s ↦ (1 / ((m : ℝ) + 1)) * Real.exp (-(s - (m : ℝ))))
          (𝓝[<] ((m + 1 : ℕ) : ℝ)) (𝓝 ((1 / ((m : ℝ) + 1)) * Real.exp (-1))) := by
        have h_eq : (1 / ((m : ℝ) + 1)) * Real.exp (-(((m + 1 : ℕ) : ℝ) - (m : ℝ))) =
            (1 / ((m : ℝ) + 1)) * Real.exp (-1) := by
          push_cast
          ring_nf
        rw [← h_eq]
        exact (hcont_f.tendsto ((m + 1 : ℕ) : ℝ)).mono_left nhdsWithin_le_nhds
      exact hc.congr' hev.symm
    rw [jumpAt_eq_of_tendsto htend]
    have hfl_m : Nat.floor (t (m + 1)) = m + 1 := Nat.floor_natCast (m + 1)
    have hym : y (t (m + 1)) = 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      simp only [y, hfl_m, t, sub_self, neg_zero, Real.exp_zero, mul_one]
    have hle_g : y (t (m + 1)) ≤ g (m + 1) := by
      rw [hym]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith [show (0 : ℝ) ≤ (1 / ((m : ℝ) + 1)) * Real.exp (-1) by positivity]
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-1 * (t n - t k)))
      atTop (𝓝 0) := by
    convert tendsto_harmonicExpSum_natCast using 1
    ext n
    simp [g, t, harmonicExpSum_def]
  exact ⟨isImpulsiveGrid_natCast, hy_nn, hcont, hderiv, hjump,
    impulsive_gronwall_le_grid isImpulsiveGrid_natCast hy_nn hcont hderiv hjump,
    tendsto_zero_of_impulsive_gronwall isImpulsiveGrid_natCast one_pos hy_nn hcont hderiv
      hjump hsum⟩

/-- Sharpness witness showing `0 < lam` cannot be dropped in `tendsto_zero_of_impulsive_gronwall`:
for `lam = 0`, `y ≡ 1`, `g ≡ 0`, and `t n = n`, all comparison hypotheses and vanishing of the
kernel sum hold, yet `y` does not tend to `0`. -/
theorem not_tendsto_zero_impulsive_gronwall_zero_rate :
    let t : ℕ → ℝ := fun n ↦ (n : ℝ)
    let y : ℝ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 0
    IsImpulsiveGrid t ∧
      (∀ s ≥ 0, 0 ≤ y s) ∧
      (∀ n : ℕ, ContinuousWithinAt y (Set.Ici (t n)) (t n)) ∧
      (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), DifferentiableAt ℝ y s ∧ deriv y s ≤ -0 * y s) ∧
      (∀ n ≥ 1, jumpAt y (t n) ≤ g n) ∧
      Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k * Real.exp (-0 * (t n - t k))) atTop (𝓝 0) ∧
      ¬ Tendsto y atTop (𝓝 0) := by
  intro t y g
  refine ⟨isImpulsiveGrid_natCast, fun _ _ ↦ zero_le_one, fun _ ↦ continuousWithinAt_const,
    fun _ _ _ ↦ ⟨differentiableAt_const 1, by simp [y]⟩, fun n _ ↦ ?_, ?_, ?_⟩
  · rw [jumpAt_eq_of_tendsto (tendsto_const_nhds : Tendsto y (𝓝[<] (t n)) (𝓝 1))]
    simp [g]
  · simp [g]
  · intro hlim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Witnesses

end ODE
