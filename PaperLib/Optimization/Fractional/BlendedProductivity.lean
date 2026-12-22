module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blended Fractional Productivity and Prefix Optimization

This module develops discrete and continuous single-ratio fractional optimization for blended
productivity objectives combining a variable-length prefix of ordered marginal contributions with
a fixed baseline block of size `m > 0` and total output `W : ℝ`.

In the discrete setting, given a tuple `w : Fin n → ℝ`, we define the prefix average
`Optimization.prefixAverage w p` and the blended productivity
`Optimization.blendedAverage w m W p = (TauCeti.prefixSum p w + W) / (p + m)`, establish forward
and backward finite-difference identities, prove that for antitone marginal weights `w` a prefix
length `p ≤ n` maximizes `blendedAverage w m W` over `{0, ..., n}` if and only if every included
weight satisfies `blendedAverage w m W p ≤ w p'` and the first excluded weight (when `p < n`)
satisfies `w p ≤ blendedAverage w m W p`, and deduce sufficient stationarity and existence of a
discrete maximizer.

In the continuous setting, given a marginal productivity density `f : ℝ → ℝ`, we define
`Optimization.continuousBlendedAverage f m W p = ((∫ x in 0..p, f x) + W) / (p + m)`, compute its
quotient-rule derivative via the Fundamental Theorem of Calculus, prove that its derivative vanishes
if and only if marginal productivity equals blended average productivity
`f p = continuousBlendedAverage f m W p`, establish global optimality on `[0, b]` (and uniqueness
under `StrictAntiOn f (Set.Icc 0 b)`) via the Mean Value Theorem, prove existence of an optimal
stationary point via the Intermediate Value Theorem, and exhibit an explicit closed-form witness.

## Main declarations

- **Discrete prefix averages**: `Optimization.prefixAverage`, `Optimization.prefixAverage_def`,
  `Optimization.prefixAverage_zero`, `Optimization.prefixAverage_one`,
  `Optimization.prefixAverage_succ`, `Optimization.le_prefixAverage_of_antitone`,
  `Optimization.prefixAverage_succ_le_of_antitone`, `Optimization.prefixAverage_antitoneOn`.
- **Discrete blended objective & identities**: `Optimization.blendedAverage`,
  `Optimization.blendedAverage_def`, `Optimization.blendedAverage_zero`,
  `Optimization.blendedAverage_eq_weighted_prefixAverage`,
  `Optimization.blendedAverage_eq_prefixAverage_append_left`,
  `Optimization.blendedAverage_full_eq_prefixAverage_append`,
  `Optimization.blendedAverage_succ_sub_left`, `Optimization.blendedAverage_succ_sub_right`.
- **Discrete optimality**: `Optimization.isMaxOn_blendedAverage_iff_crossing`,
  `Optimization.isMaxOn_blendedAverage_of_eq`, `Optimization.exists_isMaxOn_blendedAverage`,
  `Optimization.discrete_blendedAverage_max_witness`.
- **Continuous blended objective & calculus**: `Optimization.continuousBlendedAverage`,
  `Optimization.continuousBlendedAverage_def`, `Optimization.continuousBlendedAverage_zero`,
  `Optimization.continuousOn_continuousBlendedAverage`,
  `Optimization.hasDerivAt_continuousBlendedAverage`,
  `Optimization.hasDerivAt_continuousBlendedAverage_of_continuousOn`,
  `Optimization.deriv_continuousBlendedAverage`,
  `Optimization.deriv_continuousBlendedAverage_of_continuousOn`,
  `Optimization.deriv_continuousBlendedAverage_eq_zero_iff`.
- **Continuous global optimality, IVT existence & witnesses**:
  `Optimization.isMaxOn_continuousBlendedAverage_of_stationary`,
  `Optimization.strict_lt_continuousBlendedAverage_of_stationary`,
  `Optimization.eq_of_isMaxOn_continuousBlendedAverage`,
  `Optimization.exists_stationary_max_continuousBlendedAverage`,
  `Optimization.linear_blendedAverage_stationary_closed_form`,
  `Optimization.linear_blendedAverage_max_witness`.

## Formalization notes

None.

## References

* Vikram Govindan, Wei Xie, *On the Stratification of Product Portfolios*, arXiv:2106.02917
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open scoped Topology
open Filter MeasureTheory intervalIntegral

/-! ### Discrete Prefix Averages -/

section PrefixAverage

/-- The prefix average `(∑_{i < p} w_i) / p` of the first `p` coordinates of `w : Fin n → ℝ`,
taking the value `0` at `p = 0`. -/
noncomputable def prefixAverage {n : ℕ} (w : Fin n → ℝ) (p : ℕ) : ℝ :=
  TauCeti.prefixSum p w / (p : ℝ)

/-- Defining formula for `prefixAverage`. -/
theorem prefixAverage_def {n : ℕ} (w : Fin n → ℝ) (p : ℕ) :
    prefixAverage w p = TauCeti.prefixSum p w / (p : ℝ) := by
  rw [prefixAverage]

/-- At `p = 0`, the prefix average vanishes. -/
@[simp]
theorem prefixAverage_zero {n : ℕ} (w : Fin n → ℝ) : prefixAverage w 0 = 0 := by
  simp [prefixAverage]

/-- At `p = 1` (for `0 < n`), the prefix average equals the initial coordinate `w 0`. -/
theorem prefixAverage_one {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    prefixAverage w 1 = w ⟨0, hn⟩ := by
  simp [prefixAverage, TauCeti.prefixSum_succ hn]

/-- Recurrence expressing `prefixAverage w (p + 1)` as a weighted average of `prefixAverage w p`
and the marginal entry `w ⟨p, hp⟩`. -/
theorem prefixAverage_succ {n : ℕ} {p : ℕ} (hp : p < n) (w : Fin n → ℝ) :
    prefixAverage w (p + 1) = ((p : ℝ) * prefixAverage w p + w ⟨p, hp⟩) / ((p : ℝ) + 1) := by
  rw [prefixAverage_def, prefixAverage_def, TauCeti.prefixSum_succ hp, Nat.cast_add, Nat.cast_one]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    rw [mul_div_cancel₀ _ hne]

private lemma mul_le_prefixSum_of_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {p : ℕ} (hp0 : 0 < p) (hpn : p ≤ n) :
    (p : ℝ) * w ⟨p - 1, by omega⟩ ≤ TauCeti.prefixSum p w := by
  rw [TauCeti.prefixSum_eq_sum_castLE hpn]
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin p)),
      w ⟨p - 1, by omega⟩ ≤ w (Fin.castLE hpn j) := by
    intro j _
    apply hw
    simp only [Fin.le_def, Fin.val_castLE]
    omega
  calc
    (p : ℝ) * w ⟨p - 1, by omega⟩ = ∑ _j : Fin p, w ⟨p - 1, by omega⟩ := by simp
    _ ≤ ∑ j : Fin p, w (Fin.castLE hpn j) := Finset.sum_le_sum hle

/-- For an antitone tuple `w` and `0 < p ≤ n`, the last included entry `w (p - 1)` is at most
`prefixAverage w p`. -/
theorem le_prefixAverage_of_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {p : ℕ} (hp0 : 0 < p) (hpn : p ≤ n) :
    w ⟨p - 1, by omega⟩ ≤ prefixAverage w p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  rw [prefixAverage_def, le_div_iff₀ hp_pos, mul_comm]
  exact mul_le_prefixSum_of_antitone hw hp0 hpn

/-- If `w` is antitone, adding a further element at index `p` (`0 < p < n`) does not increase
the prefix average. -/
theorem prefixAverage_succ_le_of_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {p : ℕ} (hp0 : 0 < p) (hpn : p < n) :
    prefixAverage w (p + 1) ≤ prefixAverage w p := by
  have hstep : w ⟨p, hpn⟩ ≤ prefixAverage w p := by
    have h1 : w ⟨p, hpn⟩ ≤ w ⟨p - 1, by omega⟩ := hw (by simp only [Fin.le_def]; omega)
    exact h1.trans (le_prefixAverage_of_antitone hw hp0 hpn.le)
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  rw [prefixAverage_succ hpn, div_le_iff₀ hp1_pos]
  nlinarith

/-- For an antitone tuple `w : Fin n → ℝ`, the prefix average `p ↦ prefixAverage w p` is antitone
on `{1, ..., n}`. -/
theorem prefixAverage_antitoneOn {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w) :
    AntitoneOn (prefixAverage w) (Set.Icc 1 n) := by
  intro p hp q hq hpq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hq_le : p + k ≤ n := hq.2
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk_le : p + k ≤ n := by omega
    have hpk_lt : p + k < n := by omega
    have hpk_pos : 0 < p + k := by have := hp.1; omega
    calc
      prefixAverage w (p + (k + 1)) = prefixAverage w (p + k + 1) := by ring_nf
      _ ≤ prefixAverage w (p + k) := prefixAverage_succ_le_of_antitone hw hpk_pos hpk_lt
      _ ≤ prefixAverage w p :=
        ih ⟨hp.1.trans (Nat.le_add_right p k), hpk_le⟩ (Nat.le_add_right p k) hpk_le

end PrefixAverage

/-! ### Discrete Blended Productivity and Finite Differences -/

section BlendedAverage

/-- The discrete blended productivity `(∑_{i < p} w_i + W) / (p + m)` combining the first `p`
coordinates of `w : Fin n → ℝ` with a secondary block of size `m : ℕ` and total output `W : ℝ`. -/
noncomputable def blendedAverage {n : ℕ} (w : Fin n → ℝ) (m : ℕ) (W : ℝ) (p : ℕ) : ℝ :=
  (TauCeti.prefixSum p w + W) / ((p : ℝ) + (m : ℝ))

/-- Defining formula for `blendedAverage`. -/
theorem blendedAverage_def {n : ℕ} (w : Fin n → ℝ) (m : ℕ) (W : ℝ) (p : ℕ) :
    blendedAverage w m W p = (TauCeti.prefixSum p w + W) / ((p : ℝ) + (m : ℝ)) := by
  rw [blendedAverage]

/-- At `p = 0`, the blended productivity reduces to the baseline average `W / m`. -/
@[simp]
theorem blendedAverage_zero {n : ℕ} (w : Fin n → ℝ) (m : ℕ) (W : ℝ) :
    blendedAverage w m W 0 = W / (m : ℝ) := by
  simp [blendedAverage]

/-- For `0 < m`, `blendedAverage w m W p` is the size-weighted convex combination of
`prefixAverage w p` and the baseline average `W / m`. -/
theorem blendedAverage_eq_weighted_prefixAverage {n : ℕ} (w : Fin n → ℝ) {m : ℕ} (hm : 0 < m)
    (W : ℝ) (p : ℕ) :
    blendedAverage w m W p =
      ((p : ℝ) * prefixAverage w p + (m : ℝ) * (W / (m : ℝ))) / ((p : ℝ) + (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [blendedAverage_def, prefixAverage_def, mul_div_cancel₀ _ hm_ne]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    rw [mul_div_cancel₀ _ hp_ne]

private lemma prefixSum_append_left {n m : ℕ} (w : Fin n → ℝ) (v : Fin m → ℝ)
    {p : ℕ} (hp : p ≤ n) :
    TauCeti.prefixSum (m + p) (Fin.append v w) = (∑ j : Fin m, v j) + TauCeti.prefixSum p w := by
  have hmp : m + p ≤ m + n := Nat.add_le_add_left hp m
  rw [TauCeti.prefixSum_eq_sum_castLE hmp, Fin.sum_univ_add, TauCeti.prefixSum_eq_sum_castLE hp]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : Fin.castLE hmp (Fin.castAdd p j) = Fin.castAdd n j := by ext; rfl
    rw [hidx, Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : Fin.castLE hmp (Fin.natAdd m i) = Fin.natAdd m (Fin.castLE hp i) := by ext; rfl
    rw [hidx, Fin.append_right]

/-- Prepending a secondary tuple `v : Fin m → ℝ` before `w : Fin n → ℝ` identifies
`blendedAverage w m (∑ j, v j) p` with the prefix average of length `m + p` of `Fin.append v w`
for all `p ≤ n`. -/
theorem blendedAverage_eq_prefixAverage_append_left {n m : ℕ} (w : Fin n → ℝ) (v : Fin m → ℝ)
    {p : ℕ} (hp : p ≤ n) :
    blendedAverage w m (∑ j, v j) p = prefixAverage (Fin.append v w) (m + p) := by
  rw [blendedAverage_def, prefixAverage_def, prefixSum_append_left w v hp, Nat.cast_add]
  ring

/-- At full length `p = n`, `blendedAverage w m (∑ j, v j) n` equals the full prefix average of
`Fin.append w v` of length `n + m`. -/
theorem blendedAverage_full_eq_prefixAverage_append {n m : ℕ} (w : Fin n → ℝ) (v : Fin m → ℝ) :
    blendedAverage w m (∑ j, v j) n = prefixAverage (Fin.append w v) (n + m) := by
  rw [blendedAverage_def, prefixAverage_def, TauCeti.prefixSum_of_le le_rfl,
    TauCeti.prefixSum_of_le le_rfl, Fin.sum_univ_add, Nat.cast_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Forward finite-difference identity for `blendedAverage` relative to the current average
`blendedAverage w m W p`. -/
theorem blendedAverage_succ_sub_left {n : ℕ} (w : Fin n → ℝ) {m : ℕ} (hm : 0 < m) (W : ℝ)
    {p : ℕ} (hp : p < n) :
    blendedAverage w m W (p + 1) - blendedAverage w m W p =
      (w ⟨p, hp⟩ - blendedAverage w m W p) / ((p : ℝ) + (m : ℝ) + 1) := by
  have hpm_ne : (p : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hpm1_ne : (p : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  rw [blendedAverage_def, blendedAverage_def, TauCeti.prefixSum_succ hp, Nat.cast_add, Nat.cast_one]
  field_simp [hpm_ne, hpm1_ne]
  ring

/-- Backward finite-difference identity for `blendedAverage` relative to the updated average
`blendedAverage w m W (p + 1)`. -/
theorem blendedAverage_succ_sub_right {n : ℕ} (w : Fin n → ℝ) {m : ℕ} (hm : 0 < m) (W : ℝ)
    {p : ℕ} (hp : p < n) :
    blendedAverage w m W (p + 1) - blendedAverage w m W p =
      (w ⟨p, hp⟩ - blendedAverage w m W (p + 1)) / ((p : ℝ) + (m : ℝ)) := by
  have hpm_ne : (p : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hpm1_ne : (p : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
  rw [blendedAverage_def, blendedAverage_def, TauCeti.prefixSum_succ hp, Nat.cast_add, Nat.cast_one]
  field_simp [hpm_ne, hpm1_ne]
  ring

private lemma blendedAverage_le_of_crossing_right {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {m : ℕ} (hm : 0 < m) (W : ℝ) {p : ℕ}
    (hright : ∀ hp : p < n, w ⟨p, hp⟩ ≤ blendedAverage w m W p) :
    ∀ k : ℕ, p + k ≤ n → blendedAverage w m W (p + k) ≤ blendedAverage w m W p := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hpk1
    have hpk_lt : p + k < n := by omega
    have h_ih : blendedAverage w m W (p + k) ≤ blendedAverage w m W p := ih hpk_lt.le
    have hp_lt : p < n := by omega
    have hw_le : w ⟨p + k, hpk_lt⟩ ≤ blendedAverage w m W p :=
      (hw (by simp only [Fin.le_def]; omega)).trans (hright hp_lt)
    have hdiff := blendedAverage_succ_sub_left w hm W hpk_lt
    have hden_ge_one : (1 : ℝ) ≤ ((p + k : ℕ) : ℝ) + (m : ℝ) + 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      linarith [Nat.cast_nonneg (α := ℝ) (p + k)]
    have hnum_le : w ⟨p + k, hpk_lt⟩ - blendedAverage w m W (p + k) ≤
        blendedAverage w m W p - blendedAverage w m W (p + k) := by linarith
    have hstep : blendedAverage w m W (p + k + 1) - blendedAverage w m W (p + k) ≤
        blendedAverage w m W p - blendedAverage w m W (p + k) := by
      rw [hdiff]
      exact (div_le_div_of_nonneg_right hnum_le (by linarith)).trans
        (div_le_self (by linarith) hden_ge_one)
    have heq : p + (k + 1) = p + k + 1 := by omega
    rw [heq]
    linarith

private lemma blendedAverage_le_of_crossing_left {n : ℕ} {w : Fin n → ℝ}
    {m : ℕ} (hm : 0 < m) (W : ℝ) {p : ℕ} (hpn : p ≤ n)
    (hleft : ∀ (p' : ℕ) (_hp' : p' < p) (hp'n : p' < n),
      blendedAverage w m W p ≤ w ⟨p', hp'n⟩) :
    ∀ d : ℕ, d ≤ p → blendedAverage w m W (p - d) ≤ blendedAverage w m W p := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hdp
    have hd_le : d ≤ p := by omega
    have h_ih : blendedAverage w m W (p - d) ≤ blendedAverage w m W p := ih hd_le
    set r : ℕ := p - (d + 1)
    have hr_succ : r + 1 = p - d := by omega
    have hr_lt_p : r < p := by omega
    have hr_lt_n : r < n := by omega
    have hw_ge : blendedAverage w m W (r + 1) ≤ w ⟨r, hr_lt_n⟩ := by
      rw [hr_succ]
      exact h_ih.trans (hleft r hr_lt_p hr_lt_n)
    have hdiff := blendedAverage_succ_sub_right w hm W hr_lt_n
    have hden_pos : (0 : ℝ) < (r : ℝ) + (m : ℝ) := by positivity
    have hstep : 0 ≤ blendedAverage w m W (r + 1) - blendedAverage w m W r := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hw_ge) hden_pos.le
    rw [hr_succ] at hstep
    linarith

/-- **Discrete Crossing Optimality Characterization**: for an antitone marginal weight tuple
`w : Fin n → ℝ` and `0 < m`, a prefix length `p ≤ n` globally maximizes `blendedAverage w m W`
over `Set.Iic n` if and only if every included entry (`p' < p`) satisfies
`blendedAverage w m W p ≤ w ⟨p', hp'⟩` and, whenever `p < n`, the first excluded entry satisfies
`w ⟨p, hp⟩ ≤ blendedAverage w m W p`. -/
theorem isMaxOn_blendedAverage_iff_crossing {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {m : ℕ} (hm : 0 < m) (W : ℝ) {p : ℕ} (hpn : p ≤ n) :
    IsMaxOn (blendedAverage w m W) (Set.Iic n) p ↔
      (∀ hp : p < n, w ⟨p, hp⟩ ≤ blendedAverage w m W p) ∧
      (∀ (p' : ℕ) (_hp' : p' < p) (hp'n : p' < n),
        blendedAverage w m W p ≤ w ⟨p', hp'n⟩) := by
  constructor
  · intro hmax
    refine ⟨?_, ?_⟩
    · intro hp
      have hle : blendedAverage w m W (p + 1) ≤ blendedAverage w m W p :=
        hmax (show p + 1 ≤ n by omega)
      have hdiff := blendedAverage_succ_sub_left w hm W hp
      have hden_pos : (0 : ℝ) < (p : ℝ) + (m : ℝ) + 1 := by positivity
      have hdiv_nonpos : (w ⟨p, hp⟩ - blendedAverage w m W p) / ((p : ℝ) + (m : ℝ) + 1) ≤ 0 := by
        rw [← hdiff]
        linarith
      have hnum_nonpos : w ⟨p, hp⟩ - blendedAverage w m W p ≤ 0 :=
        ((div_nonpos_iff.mp hdiv_nonpos).resolve_left fun h ↦ by linarith [h.2]).1
      exact sub_nonpos.mp hnum_nonpos
    · intro p' hp' hp'n
      have hp_pos : 0 < p := by omega
      have hpm1_le : p - 1 ≤ n := by omega
      have hle : blendedAverage w m W (p - 1) ≤ blendedAverage w m W p := hmax hpm1_le
      have hpm1_lt : p - 1 < n := by omega
      have hdiff := blendedAverage_succ_sub_right w hm W hpm1_lt
      have hsucc : p - 1 + 1 = p := by omega
      rw [hsucc] at hdiff
      have hden_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) + (m : ℝ) := by positivity
      have hdiv_nonneg :
          0 ≤ (w ⟨p - 1, hpm1_lt⟩ - blendedAverage w m W p) / (((p - 1 : ℕ) : ℝ) + (m : ℝ)) := by
        rw [← hdiff]
        linarith
      have hnum_nonneg : 0 ≤ w ⟨p - 1, hpm1_lt⟩ - blendedAverage w m W p :=
        ((div_nonneg_iff.mp hdiv_nonneg).resolve_right fun h ↦ by linarith [h.2]).1
      have hb_le_last : blendedAverage w m W p ≤ w ⟨p - 1, hpm1_lt⟩ := sub_nonneg.mp hnum_nonneg
      have hlast_le : w ⟨p - 1, hpm1_lt⟩ ≤ w ⟨p', hp'n⟩ :=
        hw (by simp only [Fin.le_def]; omega)
      exact hb_le_last.trans hlast_le
  · rintro ⟨hright, hleft⟩ q hq
    rcases le_total p q with hpq | hqp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
      exact blendedAverage_le_of_crossing_right hw hm W hright k hq
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqp
      have hq_eq : q = p - d := by omega
      rw [hq_eq]
      exact blendedAverage_le_of_crossing_left hm W hpn hleft d (by omega)

/-- Sufficient discrete stationarity: if `w` is antitone, `0 < m`, `p < n`, and
`w ⟨p, hp⟩ = blendedAverage w m W p`, then `p` globally maximizes `blendedAverage w m W` on
`Set.Iic n`. -/
theorem isMaxOn_blendedAverage_of_eq {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w)
    {m : ℕ} (hm : 0 < m) (W : ℝ) {p : ℕ} (hp : p < n)
    (heq : w ⟨p, hp⟩ = blendedAverage w m W p) :
    IsMaxOn (blendedAverage w m W) (Set.Iic n) p := by
  rw [isMaxOn_blendedAverage_iff_crossing hw hm W hp.le]
  refine ⟨fun _ ↦ heq.le, fun p' hp' hp'n ↦ ?_⟩
  rw [← heq]
  exact hw (by simp only [Fin.le_def]; omega)

/-- Every finite discrete blended productivity problem attains its global maximum on `Set.Iic n`. -/
theorem exists_isMaxOn_blendedAverage {n : ℕ} (w : Fin n → ℝ) (m : ℕ) (W : ℝ) :
    ∃ p ∈ Set.Iic n, IsMaxOn (blendedAverage w m W) (Set.Iic n) p := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.Iic n) (blendedAverage w m W)
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩
  exact ⟨p, Finset.mem_Iic.mp hp, fun q hq ↦ hmax q (Finset.mem_Iic.mpr hq)⟩

/-- Non-degenerate discrete witness: for `w = ![10, 2]`, `m = 1`, `W = 4`, the prefix length `p = 1`
attains the global maximum `blendedAverage w 1 4 1 = 7` over `{0, 1, 2}`. -/
theorem discrete_blendedAverage_max_witness :
    let w : Fin 2 → ℝ := ![10, 2]
    IsMaxOn (blendedAverage w 1 4) (Set.Iic 2) 1 ∧ blendedAverage w 1 4 1 = 7 := by
  dsimp only
  have hw : Antitone (![10, 2] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num
  have hval : blendedAverage (![10, 2] : Fin 2 → ℝ) 1 4 1 = 7 := by
    rw [blendedAverage_def, TauCeti.prefixSum_succ (by decide : 0 < 2)]
    norm_num
  refine ⟨?_, hval⟩
  rw [isMaxOn_blendedAverage_iff_crossing hw (by decide : 0 < 1) 4 (by decide : 1 ≤ 2), hval]
  refine ⟨fun _ ↦ by norm_num, fun p' hp' _ ↦ ?_⟩
  have hp0 : p' = 0 := by omega
  subst hp0
  norm_num

end BlendedAverage

/-! ### Continuous Blended Fractional Productivity -/

section ContinuousBlendedAverage

/-- The continuous blended fractional objective `p ↦ ((∫ x in 0..p, f x) + W) / (p + m)`
averaging a marginal productivity density `f : ℝ → ℝ` over `[0, p]` together with a baseline
block of size `m : ℝ` and total output `W : ℝ`. -/
noncomputable def continuousBlendedAverage (f : ℝ → ℝ) (m W p : ℝ) : ℝ :=
  ((∫ x in (0 : ℝ)..p, f x) + W) / (p + m)

/-- Defining formula for `continuousBlendedAverage`. -/
theorem continuousBlendedAverage_def (f : ℝ → ℝ) (m W p : ℝ) :
    continuousBlendedAverage f m W p = ((∫ x in (0 : ℝ)..p, f x) + W) / (p + m) := by
  rw [continuousBlendedAverage]

/-- At `p = 0`, the continuous blended objective evaluates to `W / m`. -/
@[simp]
theorem continuousBlendedAverage_zero (f : ℝ → ℝ) (m W : ℝ) :
    continuousBlendedAverage f m W 0 = W / m := by
  simp [continuousBlendedAverage]

private lemma continuousOn_integral_zero_right {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    ContinuousOn (fun p ↦ ∫ x in (0 : ℝ)..p, f x) (Set.Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · simp [Set.Icc_eq_empty_of_lt hb]
  · let g : ℝ → ℝ := fun x ↦ f (Set.projIcc 0 b hb x)
    have hg : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
    have hint_cont : Continuous (fun p ↦ ∫ x in (0 : ℝ)..p, g x) :=
      continuous_iff_continuousAt.mpr fun p ↦
        (hg.integral_hasStrictDerivAt 0 p).hasDerivAt.continuousAt
    refine hint_cont.continuousOn.congr fun p hp ↦ ?_
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hp.1] at hx
    have hxb : x ∈ Set.Icc 0 b := ⟨hx.1, hx.2.trans hp.2⟩
    simp [g, Set.projIcc_of_mem hb hxb]

/-- If `f` is continuous on `[0, b]` and `0 < m`, then `continuousBlendedAverage f m W` is
continuous on `[0, b]`. -/
theorem continuousOn_continuousBlendedAverage {f : ℝ → ℝ} {b m : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hm : 0 < m) (W : ℝ) :
    ContinuousOn (continuousBlendedAverage f m W) (Set.Icc 0 b) := by
  refine ((continuousOn_integral_zero_right hf).add continuousOn_const).div
    (continuousOn_id.add continuousOn_const) fun p hp ↦ ?_
  have hp0 : 0 ≤ p := hp.1
  linarith

/-- Quotient-rule derivative of `continuousBlendedAverage f m W` at `p`. -/
theorem hasDerivAt_continuousBlendedAverage {f : ℝ → ℝ} {m W p : ℝ}
    (hint : IntervalIntegrable f volume 0 p)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 p))
    (hcont : ContinuousAt f p) (hpm : p + m ≠ 0) :
    HasDerivAt (continuousBlendedAverage f m W)
      (((p + m) * f p - ((∫ x in (0 : ℝ)..p, f x) + W)) / (p + m) ^ 2) p := by
  have hnum : HasDerivAt (fun u ↦ (∫ x in (0 : ℝ)..u, f x) + W) (f p) p :=
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).add_const W
  have hden : HasDerivAt (fun u ↦ u + m) 1 p := (hasDerivAt_id p).add_const m
  have hdiv : HasDerivAt ((fun u ↦ (∫ x in (0 : ℝ)..u, f x) + W) / (fun u ↦ u + m))
      ((f p * (p + m) - ((∫ x in (0 : ℝ)..p, f x) + W) * 1) / (p + m) ^ 2) p :=
    hnum.div hden hpm
  have hfun : ((fun u ↦ (∫ x in (0 : ℝ)..u, f x) + W) / (fun u ↦ u + m)) =
      continuousBlendedAverage f m W := by
    funext u
    rfl
  rw [hfun] at hdiv
  convert hdiv using 1
  ring

/-- Quotient-rule derivative of `continuousBlendedAverage f m W` at an interior point
`p ∈ Set.Ioo 0 b` for `f` continuous on `[0, b]` and `0 < m`. -/
theorem hasDerivAt_continuousBlendedAverage_of_continuousOn {f : ℝ → ℝ} {b m p : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hm : 0 < m) (W : ℝ) (hp : p ∈ Set.Ioo 0 b) :
    HasDerivAt (continuousBlendedAverage f m W)
      (((p + m) * f p - ((∫ x in (0 : ℝ)..p, f x) + W)) / (p + m) ^ 2) p := by
  have hint : IntervalIntegrable f volume 0 p :=
    (hf.mono (Set.Icc_subset_Icc_right hp.2.le)).intervalIntegrable_of_Icc hp.1.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 p) :=
    (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo p hp
  have hcont : ContinuousAt f p := hf.continuousAt (Icc_mem_nhds hp.1 hp.2)
  have hpm : p + m ≠ 0 := by linarith [hp.1]
  exact hasDerivAt_continuousBlendedAverage hint hmeas hcont hpm

/-- Explicit `deriv` formula for `continuousBlendedAverage f m W` at `p`. -/
theorem deriv_continuousBlendedAverage {f : ℝ → ℝ} {m W p : ℝ}
    (hint : IntervalIntegrable f volume 0 p)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 p))
    (hcont : ContinuousAt f p) (hpm : p + m ≠ 0) :
    deriv (continuousBlendedAverage f m W) p =
      ((p + m) * f p - ((∫ x in (0 : ℝ)..p, f x) + W)) / (p + m) ^ 2 :=
  (hasDerivAt_continuousBlendedAverage hint hmeas hcont hpm).deriv

/-- Explicit `deriv` formula for `continuousBlendedAverage f m W` on `Set.Ioo 0 b` when `f` is
continuous on `[0, b]` and `0 < m`. -/
theorem deriv_continuousBlendedAverage_of_continuousOn {f : ℝ → ℝ} {b m p : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hm : 0 < m) (W : ℝ) (hp : p ∈ Set.Ioo 0 b) :
    deriv (continuousBlendedAverage f m W) p =
      ((p + m) * f p - ((∫ x in (0 : ℝ)..p, f x) + W)) / (p + m) ^ 2 :=
  (hasDerivAt_continuousBlendedAverage_of_continuousOn hf hm W hp).deriv

/-- First-order stationarity equivalence: at a point `p` with `p + m ≠ 0`, the derivative of
`continuousBlendedAverage f m W` vanishes if and only if marginal productivity equals the blended
average productivity `f p = continuousBlendedAverage f m W p`. -/
theorem deriv_continuousBlendedAverage_eq_zero_iff {f : ℝ → ℝ} {m W p : ℝ}
    (hint : IntervalIntegrable f volume 0 p)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 p))
    (hcont : ContinuousAt f p) (hpm : p + m ≠ 0) :
    deriv (continuousBlendedAverage f m W) p = 0 ↔
      f p = continuousBlendedAverage f m W p := by
  rw [deriv_continuousBlendedAverage hint hmeas hcont hpm, continuousBlendedAverage_def,
    div_eq_zero_iff]
  have hsq : (p + m) ^ 2 ≠ 0 := pow_ne_zero 2 hpm
  simp only [hsq, or_false, sub_eq_zero]
  constructor
  · intro h
    exact eq_div_of_mul_eq hpm (by linarith)
  · intro h
    have hmul : f p * (p + m) = (∫ x in (0 : ℝ)..p, f x) + W := (eq_div_iff hpm).mp h
    linarith

private lemma integral_add_W_le_of_antitoneOn {f : ℝ → ℝ} {b m W pStar x : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hant : AntitoneOn f (Set.Icc 0 b))
    (hm : 0 < m) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : f pStar = continuousBlendedAverage f m W pStar)
    (hx0 : 0 ≤ x) (hxp : x ≤ pStar) :
    (∫ t in (0 : ℝ)..x, f t) + W ≤ (x + m) * f pStar := by
  have hint_0x : IntervalIntegrable f volume 0 x :=
    (hf.mono (Set.Icc_subset_Icc_right (hxp.trans hpStar.2))).intervalIntegrable_of_Icc hx0
  have hint_xp : IntervalIntegrable f volume x pStar :=
    (hf.mono (Set.Icc_subset_Icc hx0 hpStar.2)).intervalIntegrable_of_Icc hxp
  have hsplit : (∫ t in (0 : ℝ)..pStar, f t) =
      (∫ t in (0 : ℝ)..x, f t) + (∫ t in x..pStar, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0x hint_xp).symm
  have hmono : (pStar - x) * f pStar ≤ ∫ t in x..pStar, f t := by
    have hconst : (∫ _t in x..pStar, f pStar) = (pStar - x) * f pStar := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hxp intervalIntegrable_const hint_xp fun t ht ↦ ?_
    exact hant ⟨hx0.trans ht.1, ht.2.trans hpStar.2⟩ hpStar ht.2
  have hpm_pos : 0 < pStar + m := by linarith [hpStar.1]
  have hstat_mul : (∫ t in (0 : ℝ)..pStar, f t) + W = (pStar + m) * f pStar := by
    rw [continuousBlendedAverage_def] at hstat
    have h1 := (eq_div_iff hpm_pos.ne').mp hstat
    linarith
  nlinarith

private lemma integral_add_W_ge_of_antitoneOn {f : ℝ → ℝ} {b m W pStar x : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hant : AntitoneOn f (Set.Icc 0 b))
    (hm : 0 < m) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : f pStar = continuousBlendedAverage f m W pStar)
    (hpx : pStar ≤ x) (hxb : x ≤ b) :
    (x - pStar) * f x + (pStar + m) * f pStar ≤ (∫ t in (0 : ℝ)..x, f t) + W := by
  have hint_0p : IntervalIntegrable f volume 0 pStar :=
    (hf.mono (Set.Icc_subset_Icc_right hpStar.2)).intervalIntegrable_of_Icc hpStar.1
  have hint_px : IntervalIntegrable f volume pStar x :=
    (hf.mono (Set.Icc_subset_Icc hpStar.1 hxb)).intervalIntegrable_of_Icc hpx
  have hsplit : (∫ t in (0 : ℝ)..x, f t) =
      (∫ t in (0 : ℝ)..pStar, f t) + (∫ t in pStar..x, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0p hint_px).symm
  have hmono : (x - pStar) * f x ≤ ∫ t in pStar..x, f t := by
    have hconst : (∫ _t in pStar..x, f x) = (x - pStar) * f x := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hpx intervalIntegrable_const hint_px fun t ht ↦ ?_
    exact hant ⟨hpStar.1.trans ht.1, ht.2.trans hxb⟩ ⟨hpStar.1.trans hpx, hxb⟩ ht.2
  have hpm_pos : 0 < pStar + m := by linarith [hpStar.1]
  have hstat_mul : (∫ t in (0 : ℝ)..pStar, f t) + W = (pStar + m) * f pStar := by
    rw [continuousBlendedAverage_def] at hstat
    have h1 := (eq_div_iff hpm_pos.ne').mp hstat
    linarith
  linarith

/-- **Global Optimality of Stationary Points on `[0, b]`**: if `f` is continuous and antitone on
`[0, b]`, `0 < m`, and `pStar ∈ [0, b]` satisfies the stationarity equation
`f pStar = continuousBlendedAverage f m W pStar`, then `pStar` is a global maximizer of
`continuousBlendedAverage f m W` on `[0, b]`. -/
theorem isMaxOn_continuousBlendedAverage_of_stationary {f : ℝ → ℝ} {b m W pStar : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hant : AntitoneOn f (Set.Icc 0 b))
    (hm : 0 < m) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : f pStar = continuousBlendedAverage f m W pStar) :
    IsMaxOn (continuousBlendedAverage f m W) (Set.Icc 0 b) pStar := by
  have hcontB := continuousOn_continuousBlendedAverage hf hm W
  have hleft_mono : MonotoneOn (continuousBlendedAverage f m W) (Set.Icc 0 pStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 pStar)
      (hcontB.mono (Set.Icc_subset_Icc_right hpStar.2)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans_le hpStar.2⟩
      exact (hasDerivAt_continuousBlendedAverage_of_continuousOn
        hf hm W hxb).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans_le hpStar.2⟩
      rw [deriv_continuousBlendedAverage_of_continuousOn hf hm W hxb]
      have hnum1 := integral_add_W_le_of_antitoneOn hf hant hm hpStar hstat hx.1.le hx.2.le
      have hf_ge : f pStar ≤ f x := hant ⟨hx.1.le, hx.2.le.trans hpStar.2⟩ hpStar hx.2.le
      have hxm_pos : 0 < x + m := by linarith [hx.1]
      have hnum2 : (x + m) * f pStar ≤ (x + m) * f x := mul_le_mul_of_nonneg_left hf_ge hxm_pos.le
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hright_anti : AntitoneOn (continuousBlendedAverage f m W) (Set.Icc pStar b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc pStar b)
      (hcontB.mono (Set.Icc_subset_Icc_left hpStar.1)) ?_ ?_
    · rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hpStar.1.trans_lt hx.1, hx.2⟩
      exact (hasDerivAt_continuousBlendedAverage_of_continuousOn
        hf hm W hxb).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hpStar.1.trans_lt hx.1, hx.2⟩
      rw [deriv_continuousBlendedAverage_of_continuousOn hf hm W hxb]
      have hnum1 := integral_add_W_ge_of_antitoneOn hf hant hm hpStar hstat hx.1.le hx.2.le
      have hf_le : f x ≤ f pStar := hant hpStar ⟨hpStar.1.trans hx.1.le, hx.2.le⟩ hx.1.le
      have hpm_pos : 0 < pStar + m := by linarith [hpStar.1]
      have hnum2 : (pStar + m) * f x ≤ (pStar + m) * f pStar :=
        mul_le_mul_of_nonneg_left hf_le hpm_pos.le
      have hxm_eq : (x + m) * f x = (x - pStar) * f x + (pStar + m) * f x := by ring
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  intro p hp
  rcases le_total p pStar with hle | hge
  · exact hleft_mono ⟨hp.1, hle⟩ ⟨hpStar.1, le_rfl⟩ hle
  · exact hright_anti ⟨le_rfl, hpStar.2⟩ ⟨hge, hp.2⟩ hge

/-- **Strict Suboptimality Away from a Stationary Point**: if `f` is continuous and strictly
antitone on `[0, b]`, `0 < m`, and `pStar ∈ [0, b]` satisfies
`f pStar = continuousBlendedAverage f m W pStar`, then every `p ∈ [0, b]` with `p ≠ pStar` has
strictly smaller blended average than `pStar`. -/
theorem strict_lt_continuousBlendedAverage_of_stationary {f : ℝ → ℝ} {b m W pStar p : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hstrict : StrictAntiOn f (Set.Icc 0 b))
    (hm : 0 < m) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : f pStar = continuousBlendedAverage f m W pStar)
    (hp : p ∈ Set.Icc 0 b) (hne : p ≠ pStar) :
    continuousBlendedAverage f m W p < continuousBlendedAverage f m W pStar := by
  have hant : AntitoneOn f (Set.Icc 0 b) := hstrict.antitoneOn
  have hcontB := continuousOn_continuousBlendedAverage hf hm W
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hleft_smono : StrictMonoOn (continuousBlendedAverage f m W) (Set.Icc 0 pStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 pStar)
        (hcontB.mono (Set.Icc_subset_Icc_right hpStar.2)) ?_
      rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans_le hpStar.2⟩
      rw [deriv_continuousBlendedAverage_of_continuousOn hf hm W hxb]
      have hnum1 := integral_add_W_le_of_antitoneOn hf hant hm hpStar hstat hx.1.le hx.2.le
      have hf_gt : f pStar < f x := hstrict ⟨hx.1.le, hx.2.le.trans hpStar.2⟩ hpStar hx.2
      have hxm_pos : 0 < x + m := by linarith [hx.1]
      have hnum2 : (x + m) * f pStar < (x + m) * f x := mul_lt_mul_of_pos_left hf_gt hxm_pos
      exact div_pos (by linarith) (sq_pos_of_pos hxm_pos)
    exact hleft_smono ⟨hp.1, hlt.le⟩ ⟨hpStar.1, le_rfl⟩ hlt
  · have hright_santi : StrictAntiOn (continuousBlendedAverage f m W) (Set.Icc pStar b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc pStar b)
        (hcontB.mono (Set.Icc_subset_Icc_left hpStar.1)) ?_
      rw [interior_Icc]
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hpStar.1.trans_lt hx.1, hx.2⟩
      rw [deriv_continuousBlendedAverage_of_continuousOn hf hm W hxb]
      have hnum1 := integral_add_W_ge_of_antitoneOn hf hant hm hpStar hstat hx.1.le hx.2.le
      have hf_lt : f x < f pStar := hstrict hpStar ⟨hpStar.1.trans hx.1.le, hx.2.le⟩ hx.1
      have hpm_pos : 0 < pStar + m := by linarith [hpStar.1]
      have hxm_pos : 0 < x + m := by linarith [hpStar.1, hx.1]
      have hnum2 : (pStar + m) * f x < (pStar + m) * f pStar := mul_lt_mul_of_pos_left hf_lt hpm_pos
      have hxm_eq : (x + m) * f x = (x - pStar) * f x + (pStar + m) * f x := by ring
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hxm_pos)
    exact hright_santi ⟨le_rfl, hpStar.2⟩ ⟨hgt.le, hp.2⟩ hgt

/-- **Uniqueness of the Global Maximizer**: under `StrictAntiOn f (Set.Icc 0 b)`, any maximizer
`p ∈ [0, b]` of `continuousBlendedAverage f m W` equals the stationary point `pStar`. -/
theorem eq_of_isMaxOn_continuousBlendedAverage {f : ℝ → ℝ} {b m W pStar p : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hstrict : StrictAntiOn f (Set.Icc 0 b))
    (hm : 0 < m) (hpStar : pStar ∈ Set.Icc 0 b)
    (hstat : f pStar = continuousBlendedAverage f m W pStar)
    (hp : p ∈ Set.Icc 0 b)
    (hmax : IsMaxOn (continuousBlendedAverage f m W) (Set.Icc 0 b) p) :
    p = pStar := by
  by_contra hne
  have hlt := strict_lt_continuousBlendedAverage_of_stationary hf hstrict hm hpStar hstat hp hne
  exact not_lt_of_ge (hmax hpStar) hlt

/-- **IVT Existence of an Optimal Stationary Point**: if `0 ≤ b`, `0 < m`, `f` is continuous and
antitone on `[0, b]`, `W / m ≤ f 0`, and `f b ≤ continuousBlendedAverage f m W b`, then there
exists `pStar ∈ [0, b]` satisfying both `f pStar = continuousBlendedAverage f m W pStar` and
`IsMaxOn (continuousBlendedAverage f m W) (Set.Icc 0 b) pStar`. -/
theorem exists_stationary_max_continuousBlendedAverage {f : ℝ → ℝ} {b m W : ℝ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Set.Icc 0 b)) (hant : AntitoneOn f (Set.Icc 0 b))
    (hm : 0 < m) (h0 : W / m ≤ f 0) (hb_end : f b ≤ continuousBlendedAverage f m W b) :
    ∃ pStar ∈ Set.Icc 0 b,
      f pStar = continuousBlendedAverage f m W pStar ∧
      IsMaxOn (continuousBlendedAverage f m W) (Set.Icc 0 b) pStar := by
  let g : ℝ → ℝ := fun p ↦ continuousBlendedAverage f m W p - f p
  have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
    (continuousOn_continuousBlendedAverage hf hm W).sub hf
  have hg0 : g 0 ≤ 0 := by
    simp only [g, continuousBlendedAverage_zero]
    linarith
  have hgb : 0 ≤ g b := by
    simp only [g]
    linarith
  obtain ⟨pStar, hpStar, hgp⟩ := intermediate_value_Icc hb hg_cont ⟨hg0, hgb⟩
  have hstat : f pStar = continuousBlendedAverage f m W pStar := by
    simp only [g] at hgp
    linarith
  exact ⟨pStar, hpStar, hstat,
    isMaxOn_continuousBlendedAverage_of_stationary hf hant hm hpStar hstat⟩

private lemma integral_linear_zero (a c p : ℝ) :
    (∫ x in (0 : ℝ)..p, (a - c * x)) = a * p - c * (p ^ 2 / 2) := by
  have hint_a : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 p := intervalIntegrable_const
  have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 p :=
    continuous_id.intervalIntegrable 0 p
  have hint_cx : IntervalIntegrable (fun x : ℝ ↦ c * x) volume 0 p := hint_id.const_mul c
  rw [intervalIntegral.integral_sub hint_a hint_cx, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  have hid : (∫ x in (0 : ℝ)..p, x) = p ^ 2 / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) p, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      intro x _
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_id
  rw [hid]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Closed-form stationary global maximizer for a linearly declining marginal productivity
`f(x) = a - c x` (`0 < c`, `0 < m`, `W ≤ a m`): the point
`pStar = √(m² + 2(a m - W)/c) - m` is the unique global maximizer on `[0, b]` whenever
`pStar ≤ b`. -/
theorem linear_blendedAverage_stationary_closed_form {a c m W b : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hW : W ≤ a * m)
    (hb : Real.sqrt (m ^ 2 + 2 * (a * m - W) / c) - m ≤ b) :
    let f : ℝ → ℝ := fun x ↦ a - c * x
    let pStar : ℝ := Real.sqrt (m ^ 2 + 2 * (a * m - W) / c) - m
    pStar ∈ Set.Icc 0 b ∧
      f pStar = continuousBlendedAverage f m W pStar ∧
      IsMaxOn (continuousBlendedAverage f m W) (Set.Icc 0 b) pStar := by
  dsimp only
  set R : ℝ := m ^ 2 + 2 * (a * m - W) / c
  set pStar : ℝ := Real.sqrt R - m
  have hR_ge : m ^ 2 ≤ R := by
    have hnonneg : 0 ≤ 2 * (a * m - W) / c := div_nonneg (by linarith) hc.le
    linarith [show R = m ^ 2 + 2 * (a * m - W) / c from rfl]
  have hR_nonneg : 0 ≤ R := (sq_nonneg m).trans hR_ge
  have hsqrt_ge : m ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq hm.le]
    exact Real.sqrt_le_sqrt hR_ge
  have hp0 : 0 ≤ pStar := sub_nonneg.mpr hsqrt_ge
  have hpStar_mem : pStar ∈ Set.Icc 0 b := ⟨hp0, hb⟩
  have hpm_pos : 0 < pStar + m := by linarith
  have hsq : (pStar + m) ^ 2 = R := by
    have heq : pStar + m = Real.sqrt R := by simp [pStar]
    rw [heq, Real.sq_sqrt hR_nonneg]
  have hstat : a - c * pStar = continuousBlendedAverage (fun x ↦ a - c * x) m W pStar := by
    rw [continuousBlendedAverage_def, integral_linear_zero, eq_div_iff hpm_pos.ne']
    have hR_clear : c * (pStar + m) ^ 2 = c * m ^ 2 + 2 * (a * m - W) := by
      rw [hsq]
      dsimp only [R]
      field_simp [hc.ne']
    linarith [show (a - c * pStar) * (pStar + m) =
        a * pStar + a * m - c * (pStar + m) ^ 2 + c * m * pStar + c * m ^ 2 by ring,
      show a * pStar - c * (pStar ^ 2 / 2) + W =
        a * pStar + W - c * ((pStar + m) ^ 2 - 2 * m * pStar - m ^ 2) / 2 by ring]
  have hf_cont : ContinuousOn (fun x ↦ a - c * x) (Set.Icc 0 b) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hf_anti : AntitoneOn (fun x ↦ a - c * x) (Set.Icc 0 b) := by
    intro x _ y _ hxy
    dsimp only
    nlinarith
  exact ⟨hpStar_mem, hstat,
    isMaxOn_continuousBlendedAverage_of_stationary hf_cont hf_anti hm hpStar_mem hstat⟩

/-- Concrete rational closed-form witness: for `f(x) = 4 - 2 x`, `m = 1`, `W = 1`, and `b = 2`,
the point `pStar = 1` is the unique global maximizer of `continuousBlendedAverage f 1 1` on
`[0, 2]`, attaining the maximum value `2`. -/
theorem linear_blendedAverage_max_witness :
    let f : ℝ → ℝ := fun x ↦ 4 - 2 * x
    IsMaxOn (continuousBlendedAverage f 1 1) (Set.Icc 0 2) 1 ∧
      continuousBlendedAverage f 1 1 1 = 2 ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 2,
        IsMaxOn (continuousBlendedAverage f 1 1) (Set.Icc 0 2) p → p = 1 := by
  dsimp only
  have hf_cont : ContinuousOn (fun x : ℝ ↦ 4 - 2 * x) (Set.Icc 0 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hf_strict : StrictAntiOn (fun x : ℝ ↦ 4 - 2 * x) (Set.Icc 0 2) := by
    intro x _ y _ hxy
    dsimp only
    linarith
  have hval : continuousBlendedAverage (fun x : ℝ ↦ 4 - 2 * x) 1 1 1 = 2 := by
    rw [continuousBlendedAverage_def, integral_linear_zero]
    norm_num
  have hstat : (4 : ℝ) - 2 * 1 = continuousBlendedAverage (fun x : ℝ ↦ 4 - 2 * x) 1 1 1 := by
    rw [hval]
    norm_num
  have hp1 : (1 : ℝ) ∈ Set.Icc 0 2 := ⟨by norm_num, by norm_num⟩
  refine ⟨isMaxOn_continuousBlendedAverage_of_stationary hf_cont hf_strict.antitoneOn
    zero_lt_one hp1 hstat, hval, fun p hp hmax ↦ ?_⟩
  exact eq_of_isMaxOn_continuousBlendedAverage hf_cont hf_strict zero_lt_one hp1 hstat hp hmax

end ContinuousBlendedAverage

end Optimization
