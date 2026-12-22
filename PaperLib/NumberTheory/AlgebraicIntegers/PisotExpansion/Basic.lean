module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General Greedy Base-`β` Expansions and Eventual Tail Periodicity

This module develops the general greedy base-`β` expansion on `ℝ` (`β > 1`) together with
eventual sequence periodicity, minimal tail period, and cyclic-shift invariance under tail
agreement and tail shifts.

## Main declarations

* `PisotExpansion.greedyStep`, `PisotExpansion.greedyDigitStep`, `PisotExpansion.greedyStartExp`,
  `PisotExpansion.greedyRemAt`, `PisotExpansion.greedyDigitAt`: one-step greedy map and indexed
  remainder and digit streams for base-`β` expansions.
* `PisotExpansion.greedyRemAt_sub_sum_range`, `PisotExpansion.hasSum_greedyRemAt`,
  `PisotExpansion.greedyExpansion_partial_eq`, `PisotExpansion.hasSum_greedyExpansion`: exact
  finite-prefix remainder decompositions and infinite-series convergence to `α > 0`.
* `PisotExpansion.IsEventuallyPeriodic`, `PisotExpansion.HasTailPeriod`,
  `PisotExpansion.minimalTailPeriod`, `PisotExpansion.minimalTailStart`,
  `PisotExpansion.minimalBasePeriod`, `PisotExpansion.periodSeq`: eventual periodicity, canonical
  minimal positive tail period, and periodic tail sequence with shift and agreement invariance.

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset

namespace PisotExpansion

/-! ### 1. General Greedy Base-`β` Expansion -/

section GreedyExpansion

/-- One step of the greedy base-`β` remainder map `x ↦ Int.fract (β * x)`. -/
noncomputable def greedyStep (β x : ℝ) : ℝ := Int.fract (β * x)

/-- Definitional unfolding of `PisotExpansion.greedyStep`. -/
theorem greedyStep_def (β x : ℝ) : greedyStep β x = Int.fract (β * x) := rfl

/-- Evaluating `greedyStep` at `0` on the right yields `0`. -/
@[simp, grind =]
theorem greedyStep_zero_right (β : ℝ) : greedyStep β 0 = 0 := by simp [greedyStep]

/-- Evaluating `greedyStep` at `0` on the left yields `0`. -/
@[simp, grind =]
theorem greedyStep_zero_left (x : ℝ) : greedyStep 0 x = 0 := by simp [greedyStep]

/-- Every value of `greedyStep` lies in `[0, 1)`. -/
theorem greedyStep_mem_Ico (β x : ℝ) : greedyStep β x ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- One step of the greedy base-`β` digit map `x ↦ ⌊β * x⌋`. -/
noncomputable def greedyDigitStep (β x : ℝ) : ℤ := ⌊β * x⌋

/-- Definitional unfolding of `PisotExpansion.greedyDigitStep`. -/
theorem greedyDigitStep_def (β x : ℝ) : greedyDigitStep β x = ⌊β * x⌋ := rfl

/-- Evaluating `greedyDigitStep` at `0` on the right yields `0`. -/
@[simp, grind =]
theorem greedyDigitStep_zero_right (β : ℝ) : greedyDigitStep β 0 = 0 := by simp [greedyDigitStep]

/-- Evaluating `greedyDigitStep` at `0` on the left yields `0`. -/
@[simp, grind =]
theorem greedyDigitStep_zero_left (x : ℝ) : greedyDigitStep 0 x = 0 := by simp [greedyDigitStep]

/-- Fundamental identity relating `greedyDigitStep` and `greedyStep`. -/
theorem greedyDigitStep_add_greedyStep (β x : ℝ) :
    (greedyDigitStep β x : ℝ) + greedyStep β x = β * x := by
  rw [greedyDigitStep_def, greedyStep_def, add_comm]; exact Int.fract_add_floor (β * x)

/-- If `0 ≤ β` and `0 ≤ x`, then `0 ≤ greedyDigitStep β x`. -/
theorem greedyDigitStep_nonneg {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) : 0 ≤ greedyDigitStep β x :=
  Int.floor_nonneg.mpr (mul_nonneg hβ hx)

/-- If `0 ≤ β` and `x ∈ [0, 1)`, then `greedyDigitStep β x ≤ ⌊β⌋`. -/
theorem greedyDigitStep_le_floor {β x : ℝ} (hβ : 0 ≤ β) (hx : x ∈ Set.Ico 0 1) :
    greedyDigitStep β x ≤ ⌊β⌋ := Int.floor_mono (mul_le_of_le_one_right hβ hx.2.le)

/-- The leading exponent `⌊Real.log α / Real.log β⌋` of the greedy base-`β` expansion of `α`. -/
noncomputable def greedyStartExp (β α : ℝ) : ℤ := ⌊Real.log α / Real.log β⌋

/-- Definitional unfolding of `PisotExpansion.greedyStartExp`. -/
theorem greedyStartExp_def (β α : ℝ) : greedyStartExp β α = ⌊Real.log α / Real.log β⌋ := rfl

/-- For `1 < β` and `0 < α`, `β ^ greedyStartExp β α ≤ α`. -/
theorem zpow_greedyStartExp_le {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    β ^ greedyStartExp β α ≤ α := by
  rw [← Real.log_le_log_iff (zpow_pos (zero_lt_one.trans hβ) _) hα, Real.log_zpow]
  exact (le_div_iff₀ (Real.log_pos hβ)).mp (Int.floor_le _)

/-- For `1 < β` and `0 < α`, `α < β ^ (greedyStartExp β α + 1)`. -/
theorem lt_zpow_greedyStartExp_add_one {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    α < β ^ (greedyStartExp β α + 1) := by
  rw [← Real.log_lt_log_iff hα (zpow_pos (zero_lt_one.trans hβ) _), Real.log_zpow, Int.cast_add,
    Int.cast_one]
  exact (div_lt_iff₀ (Real.log_pos hβ)).mp (Int.lt_floor_add_one _)

/-- If `1 < β` and `β ^ k ≤ α < β ^ (k + 1)`, then `greedyStartExp β α = k`. -/
theorem greedyStartExp_eq_of_zpow_le_lt {β α : ℝ} {k : ℤ} (hβ : 1 < β)
    (hk₁ : β ^ k ≤ α) (hk₂ : α < β ^ (k + 1)) : greedyStartExp β α = k := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hα : 0 < α := lt_of_lt_of_le (zpow_pos hβpos _) hk₁
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  rw [greedyStartExp_def, Int.floor_eq_iff, le_div_iff₀ hlogβ, div_lt_iff₀ hlogβ]
  refine ⟨?_, ?_⟩
  · rw [← Real.log_zpow]; exact (Real.log_le_log_iff (zpow_pos hβpos _) hα).mpr hk₁
  · rw [← Int.cast_one, ← Int.cast_add, ← Real.log_zpow]
    exact (Real.log_lt_log_iff hα (zpow_pos hβpos _)).mpr hk₂

/-- Multiplying `α > 0` by `β > 1` increases `greedyStartExp` by `1`. -/
@[simp, grind =]
theorem greedyStartExp_mul_self {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    greedyStartExp β (β * α) = greedyStartExp β α + 1 := by
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  rw [greedyStartExp_def, Real.log_mul (zero_lt_one.trans hβ).ne' hα.ne', add_div,
    div_self hlogβ.ne', add_comm, Int.floor_add_one, greedyStartExp_def]

/-- Scaling `α > 0` by `β ^ s` shifts `greedyStartExp` by `s`. -/
theorem greedyStartExp_zpow_mul {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (s : ℤ) :
    greedyStartExp β (β ^ s * α) = greedyStartExp β α + s := by
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  rw [greedyStartExp_def, Real.log_mul (zpow_pos (zero_lt_one.trans hβ) s).ne' hα.ne',
    Real.log_zpow, add_div, mul_div_cancel_right₀ _ hlogβ.ne', add_comm, Int.floor_add_intCast,
    greedyStartExp_def]

/-- The greedy base-`β` remainder of `α` at exponent `k : ℤ`. For `k > greedyStartExp β α` it is
`α / β ^ k`; for `k ≤ greedyStartExp β α` it iterates `greedyStep β` downward from
`greedyStartExp β α + 1`. -/
noncomputable def greedyRemAt (β α : ℝ) (k : ℤ) : ℝ :=
  if greedyStartExp β α < k then α / β ^ k
  else (greedyStep β)^[(greedyStartExp β α + 1 - k).toNat]
    (α / β ^ (greedyStartExp β α + 1))

/-- Definitional unfolding of `PisotExpansion.greedyRemAt`. -/
theorem greedyRemAt_def (β α : ℝ) (k : ℤ) :
    greedyRemAt β α k = if greedyStartExp β α < k then α / β ^ k
      else (greedyStep β)^[(greedyStartExp β α + 1 - k).toNat]
        (α / β ^ (greedyStartExp β α + 1)) := rfl

/-- For `k > greedyStartExp β α`, `greedyRemAt β α k = α / β ^ k`. -/
theorem greedyRemAt_of_greedyStartExp_lt {β α : ℝ} {k : ℤ} (hk : greedyStartExp β α < k) :
    greedyRemAt β α k = α / β ^ k := by simp [greedyRemAt_def, hk]

/-- For `1 < β` and `0 < α`, every remainder `greedyRemAt β α k` lies in `[0, 1)`. -/
theorem greedyRemAt_mem_Ico {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    greedyRemAt β α k ∈ Set.Ico 0 1 := by
  by_cases hk : greedyStartExp β α < k
  · rw [greedyRemAt_of_greedyStartExp_lt hk]
    have hβpos : 0 < β := zero_lt_one.trans hβ
    have hpow := zpow_le_zpow_right₀ hβ.le (by omega : greedyStartExp β α + 1 ≤ k)
    exact ⟨div_nonneg hα.le (zpow_pos hβpos k).le,
      (div_lt_one (zpow_pos hβpos k)).mpr ((lt_zpow_greedyStartExp_add_one hβ hα).trans_le hpow)⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (by omega : (greedyStartExp β α + 1 - k).toNat ≠ 0)
    simp only [greedyRemAt_def, hk, ↓reduceIte, hn, Function.iterate_succ_apply']
    exact greedyStep_mem_Ico β _

/-- For `1 < β` and `0 < α`, `greedyRemAt β α (k - 1) = Int.fract (β * greedyRemAt β α k)`. -/
theorem greedyRemAt_sub_one {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    greedyRemAt β α (k - 1) = Int.fract (β * greedyRemAt β α k) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  by_cases hk1 : greedyStartExp β α < k - 1
  · rw [greedyRemAt_of_greedyStartExp_lt hk1, greedyRemAt_of_greedyStartExp_lt (by omega)]
    have hmul : β * (α / β ^ k) = α / β ^ (k - 1) := by
      rw [mul_div_assoc', sub_eq_add_neg, zpow_add₀ hβpos.ne', zpow_neg_one]; field_simp [hβpos.ne']
    have hmem := greedyRemAt_mem_Ico hβ hα (k - 1)
    rw [greedyRemAt_of_greedyStartExp_lt hk1] at hmem
    rw [hmul, Int.fract_eq_self.mpr hmem]
  · by_cases hk : greedyStartExp β α < k
    · have hkeq : k = greedyStartExp β α + 1 := by omega
      subst hkeq
      simp [greedyRemAt_def, hk, greedyStep_def]
    · have hn : (greedyStartExp β α + 1 - (k - 1)).toNat =
          (greedyStartExp β α + 1 - k).toNat + 1 := by omega
      simp [greedyRemAt_def, hk1, hk, hn, Function.iterate_succ_apply', greedyStep_def]

/-- Scaling `α > 0` by `β ^ s` shifts `greedyRemAt` by `s`. -/
theorem greedyRemAt_zpow_mul {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (s k : ℤ) :
    greedyRemAt β (β ^ s * α) (k + s) = greedyRemAt β α k := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  rw [greedyRemAt_def, greedyRemAt_def, greedyStartExp_zpow_mul hβ hα s]
  simp only [add_lt_add_iff_right]
  split_ifs with hk
  · rw [zpow_add₀ hβpos.ne']; field_simp [hβpos.ne']
  · have hpow : (β ^ s * α) / β ^ (greedyStartExp β α + s + 1) =
        α / β ^ (greedyStartExp β α + 1) := by
      rw [show greedyStartExp β α + s + 1 = s + (greedyStartExp β α + 1) by omega,
        zpow_add₀ hβpos.ne']; field_simp [hβpos.ne']
    rw [hpow, show greedyStartExp β α + s + 1 - (k + s) = greedyStartExp β α + 1 - k by omega]

/-- Scaling `α > 0` by `β > 1` shifts the remainder sequence `greedyRemAt` by `+1`. -/
theorem greedyRemAt_mul_self {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    greedyRemAt β (β * α) (k + 1) = greedyRemAt β α k := by
  simpa using greedyRemAt_zpow_mul hβ hα 1 k

/-- The greedy base-`β` digit of `α` at exponent `k : ℤ`, defined as
`⌊β * greedyRemAt β α (k + 1)⌋`. -/
noncomputable def greedyDigitAt (β α : ℝ) (k : ℤ) : ℤ :=
  greedyDigitStep β (greedyRemAt β α (k + 1))

/-- Definitional unfolding of `PisotExpansion.greedyDigitAt`. -/
theorem greedyDigitAt_def (β α : ℝ) (k : ℤ) :
    greedyDigitAt β α k = greedyDigitStep β (greedyRemAt β α (k + 1)) := rfl

/-- The digit at index `k - 1` equals `⌊β * greedyRemAt β α k⌋`. -/
theorem greedyDigitAt_sub_one (β α : ℝ) (k : ℤ) :
    greedyDigitAt β α (k - 1) = ⌊β * greedyRemAt β α k⌋ := by
  rw [greedyDigitAt_def, sub_add_cancel, greedyDigitStep_def]

/-- For `1 < β` and `0 < α`, every digit `greedyDigitAt β α k` with `k > greedyStartExp β α`
vanishes. -/
theorem greedyDigitAt_eq_zero_of_greedyStartExp_lt {β α : ℝ} (hβ : 1 < β) (hα : 0 < α)
    {k : ℤ} (hk : greedyStartExp β α < k) : greedyDigitAt β α k = 0 := by
  rw [greedyDigitAt_def, greedyDigitStep_def, greedyRemAt_of_greedyStartExp_lt (by omega)]
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hmul : β * (α / β ^ (k + 1)) = α / β ^ k := by
    rw [zpow_add₀ hβpos.ne', zpow_one]; field_simp [hβpos.ne']
  have hmem := greedyRemAt_mem_Ico hβ hα k
  rw [greedyRemAt_of_greedyStartExp_lt hk] at hmem
  rw [hmul, Int.floor_eq_zero_iff]; exact hmem

/-- For `1 < β` and `0 < α`, every digit `greedyDigitAt β α k` is nonnegative. -/
theorem greedyDigitAt_nonneg {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    0 ≤ greedyDigitAt β α k :=
  greedyDigitStep_nonneg (zero_le_one.trans hβ.le) (greedyRemAt_mem_Ico hβ hα (k + 1)).1

/-- For `1 < β` and `0 < α`, every digit `greedyDigitAt β α k` is at most `⌊β⌋`. -/
theorem greedyDigitAt_le_floor {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    greedyDigitAt β α k ≤ ⌊β⌋ :=
  greedyDigitStep_le_floor (zero_le_one.trans hβ.le) (greedyRemAt_mem_Ico hβ hα (k + 1))

/-- Scaling `α > 0` by `β ^ s` shifts `greedyDigitAt` by `s`. -/
theorem greedyDigitAt_zpow_mul {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (s k : ℤ) :
    greedyDigitAt β (β ^ s * α) (k + s) = greedyDigitAt β α k := by
  rw [greedyDigitAt_def, greedyDigitAt_def, add_right_comm, greedyRemAt_zpow_mul hβ hα]

/-- Scaling `α > 0` by `β > 1` shifts `greedyDigitAt` by `+1`. -/
theorem greedyDigitAt_mul_self {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    greedyDigitAt β (β * α) (k + 1) = greedyDigitAt β α k := by
  simpa using greedyDigitAt_zpow_mul hβ hα 1 k

/-- One-step remainder identity `(d_{k-1} : ℝ) + r_{k-1} = β * r_k`. -/
theorem greedyDigitAt_add_greedyRemAt {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (k : ℤ) :
    (greedyDigitAt β α (k - 1) : ℝ) + greedyRemAt β α (k - 1) = β * greedyRemAt β α k := by
  rw [greedyDigitAt_sub_one, greedyRemAt_sub_one hβ hα k, add_comm]
  exact Int.fract_add_floor (β * greedyRemAt β α k)

/-- Exact finite-prefix formula for `greedyRemAt β α K`. -/
theorem greedyRemAt_sub_sum_range {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (K : ℤ) (N : ℕ) :
    greedyRemAt β α K -
        ∑ n ∈ Finset.range N, (greedyDigitAt β α (K - 1 - n) : ℝ) * β ^ (-(n + 1 : ℤ)) =
      β ^ (-(N : ℤ)) * greedyRemAt β α (K - N) := by
  have hβne : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hstep := greedyDigitAt_add_greedyRemAt hβ hα (K - N)
    have hpow : β ^ (-(N : ℤ)) = β ^ (-(N + 1 : ℤ)) * β := by
      rw [show (-(N : ℤ)) = (-(N + 1 : ℤ)) + 1 by omega, zpow_add₀ hβne, zpow_one]
    calc β ^ (-(N : ℤ)) * greedyRemAt β α (K - N) -
          (greedyDigitAt β α (K - 1 - N) : ℝ) * β ^ (-(N + 1 : ℤ))
        = β ^ (-(N + 1 : ℤ)) * (β * greedyRemAt β α (K - N)) -
          (greedyDigitAt β α (K - N - 1) : ℝ) * β ^ (-(N + 1 : ℤ)) := by
          rw [hpow, mul_assoc]; ring_nf
      _ = β ^ (-((N + 1 : ℕ) : ℤ)) * greedyRemAt β α (K - ((N + 1 : ℕ) : ℤ)) := by
          rw [← hstep, Nat.cast_succ, show K - (N + 1 : ℤ) = K - N - 1 by omega]; ring

/-- Infinite tail expansion converging to `greedyRemAt β α K`. -/
theorem hasSum_greedyRemAt {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (K : ℤ) :
    HasSum (fun n : ℕ ↦ (greedyDigitAt β α (K - 1 - n) : ℝ) * β ^ (-(n + 1 : ℤ)))
      (greedyRemAt β α K) := by
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hnonneg : ∀ n : ℕ, 0 ≤ (greedyDigitAt β α (K - 1 - n) : ℝ) * β ^ (-(n + 1 : ℤ)) :=
    fun n ↦ mul_nonneg (by exact_mod_cast greedyDigitAt_nonneg hβ hα _) (zpow_nonneg hβpos.le _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpow_lim := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le)
    (inv_lt_one_of_one_lt₀ hβ)
  have htail_lim : Tendsto (fun N : ℕ ↦ β ^ (-(N : ℤ)) * greedyRemAt β α (K - N))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun N ↦ mul_nonneg (zpow_nonneg hβpos.le _) (greedyRemAt_mem_Ico hβ hα _).1) fun N ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hβpos.le) N)
      (greedyRemAt_mem_Ico hβ hα _).2.le
  refine (by simpa using tendsto_const_nhds.sub htail_lim :
    Tendsto (fun N : ℕ ↦ greedyRemAt β α K - β ^ (-(N : ℤ)) * greedyRemAt β α (K - N))
      atTop (nhds (greedyRemAt β α K))).congr fun N ↦ ?_
  linarith [greedyRemAt_sub_sum_range hβ hα K N]

/-- Finite prefix decomposition `α = ∑ j ∈ Ico K (K₀ + 1), d_j β^j + β^K r_K` for any
`K : ℤ`. -/
theorem greedyExpansion_partial_eq {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) (K : ℤ) :
    α = (∑ j ∈ Finset.Ico K (greedyStartExp β α + 1), (greedyDigitAt β α j : ℝ) * β ^ j) +
      β ^ K * greedyRemAt β α K := by
  have hβne : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  set K₀ := greedyStartExp β α
  by_cases hK : K₀ + 1 < K
  · rw [Finset.Ico_eq_empty_of_le hK.le, Finset.sum_empty, zero_add,
      greedyRemAt_of_greedyStartExp_lt (by omega)]
    exact (mul_div_cancel₀ α (zpow_ne_zero K hβne)).symm
  · set N := (K₀ + 1 - K).toNat
    have hpref := greedyRemAt_sub_sum_range hβ hα (K₀ + 1) N
    rw [greedyRemAt_of_greedyStartExp_lt (by omega : K₀ < K₀ + 1)] at hpref
    have hmul := congrArg (· * β ^ (K₀ + 1 : ℤ)) hpref
    have hL : (α / β ^ (K₀ + 1 : ℤ)) * β ^ (K₀ + 1 : ℤ) = α :=
      div_mul_cancel₀ α (zpow_ne_zero _ hβne)
    have hR : β ^ (-(N : ℤ)) * greedyRemAt β α (K₀ + 1 - N) * β ^ (K₀ + 1 : ℤ) =
        β ^ K * greedyRemAt β α K := by
      rw [show K₀ + 1 - (N : ℤ) = K by omega, mul_right_comm, ← zpow_add₀ hβne,
        show -(N : ℤ) + (K₀ + 1) = K by omega]
    have hsum : (∑ n ∈ Finset.range N, (greedyDigitAt β α (K₀ + 1 - 1 - n) : ℝ) *
          β ^ (-(n + 1 : ℤ))) * β ^ (K₀ + 1 : ℤ) =
        ∑ j ∈ Finset.Ico K (K₀ + 1), (greedyDigitAt β α j : ℝ) * β ^ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun n _ ↦ K₀ - (n : ℤ))
        (fun n hn ↦ by rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact ⟨(K₀ - j).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun n _ ↦ by
          rw [mul_assoc, ← zpow_add₀ hβne, show K₀ + 1 - 1 - (n : ℤ) = K₀ - n by omega,
            show -(n + 1 : ℤ) + (K₀ + 1) = K₀ - n by omega])
    rw [sub_mul, hL, hR, hsum] at hmul; linarith

/-- The greedy base-`β` series of `α > 0` converges to `α`. -/
theorem hasSum_greedyExpansion {β α : ℝ} (hβ : 1 < β) (hα : 0 < α) :
    HasSum (fun n : ℕ ↦ (greedyDigitAt β α (greedyStartExp β α - n) : ℝ) *
      β ^ (greedyStartExp β α - n : ℤ)) α := by
  have hβne : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  set K₀ := greedyStartExp β α
  have hrem := (hasSum_greedyRemAt hβ hα (K₀ + 1)).mul_right (β ^ (K₀ + 1 : ℤ))
  rw [greedyRemAt_of_greedyStartExp_lt (by omega : K₀ < K₀ + 1),
    div_mul_cancel₀ α (zpow_ne_zero _ hβne)] at hrem
  refine hrem.congr_fun fun n ↦ ?_
  rw [mul_assoc, ← zpow_add₀ hβne, show K₀ + 1 - 1 - (n : ℤ) = K₀ - n by omega,
    show -(n + 1 : ℤ) + (K₀ + 1) = K₀ - n by omega]

end GreedyExpansion

/-! ### 2. Eventually Periodic Tail Sequences -/

section EventuallyPeriodic

/-- Predicate stating that `f : ℕ → α` is eventually periodic from some index `N` with positive
period `P`. -/
def IsEventuallyPeriodic {α : Type*} (f : ℕ → α) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, f (n + P) = f n

/-- Definitional unfolding of `PisotExpansion.IsEventuallyPeriodic`. -/
theorem isEventuallyPeriodic_def {α : Type*} (f : ℕ → α) :
    IsEventuallyPeriodic f ↔ ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, f (n + P) = f n := Iff.rfl

/-- Characterization of `PisotExpansion.IsEventuallyPeriodic`. -/
@[simp, grind =]
theorem isEventuallyPeriodic_iff {α : Type*} {f : ℕ → α} :
    IsEventuallyPeriodic f ↔ ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, f (n + P) = f n := Iff.rfl

/-- Predicate stating that `P > 0` is an eventual period of `f : ℕ → α`. -/
def HasTailPeriod {α : Type*} (f : ℕ → α) (P : ℕ) : Prop :=
  0 < P ∧ ∃ N : ℕ, ∀ n ≥ N, f (n + P) = f n

/-- Definitional unfolding of `PisotExpansion.HasTailPeriod`. -/
theorem hasTailPeriod_def {α : Type*} (f : ℕ → α) (P : ℕ) :
    HasTailPeriod f P ↔ 0 < P ∧ ∃ N : ℕ, ∀ n ≥ N, f (n + P) = f n := Iff.rfl

/-- Characterization of `PisotExpansion.HasTailPeriod`. -/
@[simp, grind =]
theorem hasTailPeriod_iff {α : Type*} {f : ℕ → α} {P : ℕ} :
    HasTailPeriod f P ↔ 0 < P ∧ ∃ N : ℕ, ∀ n ≥ N, f (n + P) = f n := Iff.rfl

private lemma isEventuallyPeriodic_iff_exists_hasTailPeriod {α : Type*} {f : ℕ → α} :
    IsEventuallyPeriodic f ↔ ∃ P : ℕ, HasTailPeriod f P :=
  ⟨fun ⟨N, P, hP, h⟩ ↦ ⟨P, hP, N, h⟩, fun ⟨P, hP, N, h⟩ ↦ ⟨N, P, hP, h⟩⟩

/-- The minimal positive eventual period of `f : ℕ → α` (`0` if `f` is not eventually
periodic). -/
noncomputable def minimalTailPeriod {α : Type*} (f : ℕ → α) : ℕ := by
  classical exact if h : ∃ P : ℕ, HasTailPeriod f P then Nat.find h else 0

/-- Definitional unfolding of `PisotExpansion.minimalTailPeriod`. -/
theorem minimalTailPeriod_def {α : Type*} (f : ℕ → α) :
    minimalTailPeriod f =
      @dite ℕ (∃ P : ℕ, HasTailPeriod f P) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by classical rfl

/-- If `f` is eventually periodic, then `0 < minimalTailPeriod f`. -/
theorem minimalTailPeriod_pos {α : Type*} {f : ℕ → α} (hf : IsEventuallyPeriodic f) :
    0 < minimalTailPeriod f := by
  classical
  have hex := isEventuallyPeriodic_iff_exists_hasTailPeriod.mp hf
  simpa only [minimalTailPeriod, hex, ↓reduceDIte] using (Nat.find_spec hex).1

/-- If `f` is eventually periodic, then `minimalTailPeriod f` is a tail period of `f`. -/
theorem hasTailPeriod_minimalTailPeriod {α : Type*} {f : ℕ → α} (hf : IsEventuallyPeriodic f) :
    HasTailPeriod f (minimalTailPeriod f) := by
  classical
  have hex := isEventuallyPeriodic_iff_exists_hasTailPeriod.mp hf
  simpa only [minimalTailPeriod, hex, ↓reduceDIte] using Nat.find_spec hex

/-- Any tail period `P` of `f` satisfies `minimalTailPeriod f ≤ P`. -/
theorem minimalTailPeriod_le {α : Type*} {f : ℕ → α} {P : ℕ} (hP : HasTailPeriod f P) :
    minimalTailPeriod f ≤ P := by
  classical
  have hex : ∃ Q : ℕ, HasTailPeriod f Q := ⟨P, hP⟩
  simpa only [minimalTailPeriod, hex, ↓reduceDIte] using Nat.find_min' hex hP

private lemma add_mul_eq_of_tail_period {α : Type*} {f : ℕ → α} {N P : ℕ}
    (h : ∀ n ≥ N, f (n + P) = f n) (k n : ℕ) (hn : N ≤ n) : f (n + k * P) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- Every tail period `P` of `f` is a multiple of `minimalTailPeriod f`. -/
theorem minimalTailPeriod_dvd {α : Type*} {f : ℕ → α} {P : ℕ} (hP : HasTailPeriod f P) :
    minimalTailPeriod f ∣ P := by
  classical
  obtain ⟨hP₀_pos, N₀, hN₀⟩ := hasTailPeriod_minimalTailPeriod
    (isEventuallyPeriodic_iff_exists_hasTailPeriod.mpr ⟨P, hP⟩)
  obtain ⟨_, N₁, hN₁⟩ := hP; set P₀ := minimalTailPeriod f; by_contra hdvd
  have htail_r : HasTailPeriod f (P % P₀) := by
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0), max N₀ N₁, fun n hn ↦ ?_⟩
    have hdiv : P % P₀ + (P / P₀) * P₀ = P := by rw [add_comm, mul_comm, Nat.div_add_mod]
    calc f (n + P % P₀) = f (n + P % P₀ + (P / P₀) * P₀) :=
          (add_mul_eq_of_tail_period hN₀ (P / P₀) (n + P % P₀) (by omega)).symm
      _ = f (n + P) := by rw [Nat.add_assoc, hdiv]
      _ = f n := hN₁ n (le_trans (le_max_right _ _) hn)
  exact (not_lt_of_ge (minimalTailPeriod_le htail_r)) (Nat.mod_lt P hP₀_pos)

/-- For an eventually periodic sequence `f`, `P` is a tail period iff `0 < P` and
`minimalTailPeriod f ∣ P`. -/
theorem hasTailPeriod_iff_pos_and_minimalTailPeriod_dvd {α : Type*} {f : ℕ → α}
    (hf : IsEventuallyPeriodic f) (P : ℕ) :
    HasTailPeriod f P ↔ 0 < P ∧ minimalTailPeriod f ∣ P := by
  refine ⟨fun h ↦ ⟨h.1, minimalTailPeriod_dvd h⟩, fun ⟨hP, hdvd⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hdvd; obtain ⟨_, N, hN⟩ := hasTailPeriod_minimalTailPeriod hf
  exact ⟨hP, N, fun n hn ↦ by simpa [mul_comm] using add_mul_eq_of_tail_period hN k n hn⟩

/-- Sequences related by an eventual index shift `g n = f (n + s)` have the same
`minimalTailPeriod`. -/
theorem minimalTailPeriod_eq_of_eventually_shift {α : Type*} {f g : ℕ → α}
    (hshift : ∃ N₀ s : ℕ, ∀ n ≥ N₀, g n = f (n + s)) :
    minimalTailPeriod f = minimalTailPeriod g := by
  classical
  obtain ⟨N₀, s, hfg⟩ := hshift
  have hiff : ∀ P, HasTailPeriod f P ↔ HasTailPeriod g P := fun P ↦
    ⟨fun ⟨hP, N, hN⟩ ↦ ⟨hP, max N₀ N, fun n hn ↦ by
      rw [hfg _ (by omega), hfg _ (by omega), Nat.add_right_comm, hN (n + s) (by omega)]⟩,
    fun ⟨hP, N, hN⟩ ↦ ⟨hP, max N₀ N + s, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show k + (max N₀ N + s) = (k + max N₀ N) + s by omega, ← hfg (k + max N₀ N) (by omega),
        show k + max N₀ N + s + P = k + max N₀ N + P + s by omega,
        ← hfg (k + max N₀ N + P) (by omega), hN (k + max N₀ N) (by omega)]⟩⟩
  by_cases hf : ∃ P, HasTailPeriod f P
  · have hg : ∃ P, HasTailPeriod g P := let ⟨P, hP⟩ := hf; ⟨P, (hiff P).mp hP⟩
    simp only [minimalTailPeriod, hf, hg, ↓reduceDIte]
    exact le_antisymm (Nat.find_min' _ ((hiff _).mpr (Nat.find_spec hg)))
      (Nat.find_min' _ ((hiff _).mp (Nat.find_spec hf)))
  · have hg : ¬ ∃ P, HasTailPeriod g P := fun ⟨P, hP⟩ ↦ hf ⟨P, (hiff P).mpr hP⟩
    simp only [minimalTailPeriod, hf, hg, ↓reduceDIte]

/-- Sequences that agree from some index onward have the same `minimalTailPeriod`. -/
theorem minimalTailPeriod_eq_of_eventually_eq {α : Type*} {f g : ℕ → α}
    (heq : ∃ N₀ : ℕ, ∀ n ≥ N₀, f n = g n) : minimalTailPeriod f = minimalTailPeriod g :=
  let ⟨N₀, hfg⟩ := heq; minimalTailPeriod_eq_of_eventually_shift ⟨N₀, 0, fun n hn ↦ (hfg n hn).symm⟩

/-- The least index `N` from which `f` is periodic with period `minimalTailPeriod f`. -/
noncomputable def minimalTailStart {α : Type*} (f : ℕ → α) : ℕ := by
  classical
  exact if h : IsEventuallyPeriodic f then Nat.find (hasTailPeriod_minimalTailPeriod h).2 else 0

/-- From `minimalTailStart f` onward, an eventually periodic sequence `f` is periodic with period
`minimalTailPeriod f`. -/
theorem minimalTailStart_spec {α : Type*} {f : ℕ → α} (hf : IsEventuallyPeriodic f)
    {n : ℕ} (hn : minimalTailStart f ≤ n) : f (n + minimalTailPeriod f) = f n := by
  classical
  simp only [minimalTailStart, hf, ↓reduceDIte] at hn
  exact Nat.find_spec (hasTailPeriod_minimalTailPeriod hf).2 n hn

/-- The minimal positive period of the eventual tail of `n ↦ greedyDigitAt β α (-n : ℤ)`. -/
noncomputable def minimalBasePeriod (β α : ℝ) : ℕ :=
  minimalTailPeriod (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ))

/-- Definitional unfolding of `PisotExpansion.minimalBasePeriod`. -/
theorem minimalBasePeriod_def (β α : ℝ) :
    minimalBasePeriod β α = minimalTailPeriod (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)) := rfl

/-- If `n ↦ greedyDigitAt β α (-n : ℤ)` is eventually periodic, then `0 < minimalBasePeriod β α`. -/
theorem minimalBasePeriod_pos {β α : ℝ}
    (h : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ))) :
    0 < minimalBasePeriod β α := minimalTailPeriod_pos h

/-- If `n ↦ greedyDigitAt β α (-n : ℤ)` is eventually periodic, then `minimalBasePeriod β α` is
a tail period of that stream. -/
theorem hasTailPeriod_minimalBasePeriod {β α : ℝ}
    (h : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ))) :
    HasTailPeriod (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)) (minimalBasePeriod β α) :=
  hasTailPeriod_minimalTailPeriod h

/-- Any tail period `P` of `n ↦ greedyDigitAt β α (-n : ℤ)` is a multiple of
`minimalBasePeriod β α`. -/
theorem minimalBasePeriod_dvd {β α : ℝ} {P : ℕ}
    (hP : HasTailPeriod (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)) P) :
    minimalBasePeriod β α ∣ P := minimalTailPeriod_dvd hP

/-- If `α` and `γ` have eventually shifted greedy digit tails, then
`minimalBasePeriod β α = minimalBasePeriod β γ`. -/
theorem minimalBasePeriod_eq_of_eventually_shift {β α γ : ℝ}
    (hshift : ∃ K s : ℤ, ∀ k ≤ K, greedyDigitAt β γ k = greedyDigitAt β α (k + s)) :
    minimalBasePeriod β α = minimalBasePeriod β γ := by
  obtain ⟨K, s, hK⟩ := hshift
  rcases le_or_gt 0 s with hs | hs
  · refine (minimalTailPeriod_eq_of_eventually_shift
      ⟨(-K).toNat + s.toNat, s.toNat, fun n hn ↦ ?_⟩).symm
    rw [show -((n + s.toNat : ℕ) : ℤ) = (-(n : ℤ) - s) by omega,
      hK (-(n : ℤ) - s) (by omega), show -(n : ℤ) - s + s = -(n : ℤ) by omega]
  · refine minimalTailPeriod_eq_of_eventually_shift ⟨(-K).toNat, (-s).toNat, fun n hn ↦ ?_⟩
    rw [hK (-n : ℤ) (by omega)]; congr 1; omega

/-- If `α` and `γ` have eventually equal greedy digit tails, then
`minimalBasePeriod β α = minimalBasePeriod β γ`. -/
theorem minimalBasePeriod_eq_of_eventually_eq {β α γ : ℝ}
    (heq : ∃ K : ℤ, ∀ k ≤ K, greedyDigitAt β α k = greedyDigitAt β γ k) :
    minimalBasePeriod β α = minimalBasePeriod β γ :=
  let ⟨K, hK⟩ := heq
  minimalBasePeriod_eq_of_eventually_shift ⟨K, 0, fun k hk ↦ by simpa using (hK k hk).symm⟩

/-- Canonical periodic tail digit sequence `ℕ → ℤ` of the greedy base-`β` expansion of `α`,
starting at `minimalTailStart`. -/
noncomputable def periodSeq (β α : ℝ) (i : ℕ) : ℤ :=
  greedyDigitAt β α (-(minimalTailStart (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)) + i : ℤ))

/-- Definitional unfolding of `PisotExpansion.periodSeq`. -/
theorem periodSeq_def (β α : ℝ) (i : ℕ) :
    periodSeq β α i = greedyDigitAt β α
      (-(minimalTailStart (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)) + i : ℤ)) := rfl

/-- `periodSeq β α` is purely periodic with period `minimalBasePeriod β α`. -/
theorem periodSeq_add_minimalBasePeriod {β α : ℝ}
    (h : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ))) (i : ℕ) :
    periodSeq β α (i + minimalBasePeriod β α) = periodSeq β α i := by
  rw [periodSeq_def, periodSeq_def, minimalBasePeriod_def]
  set f : ℕ → ℤ := fun n ↦ greedyDigitAt β α (-n : ℤ)
  simpa [f, Nat.add_assoc] using minimalTailStart_spec h (n := minimalTailStart f + i) (by omega)

/-- `periodSeq β α` reduces modulo `minimalBasePeriod β α`. -/
theorem periodSeq_mod_minimalBasePeriod {β α : ℝ}
    (h : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ))) (i : ℕ) :
    periodSeq β α (i % minimalBasePeriod β α) = periodSeq β α i := by
  have hmul : ∀ k j : ℕ, periodSeq β α (j + k * minimalBasePeriod β α) = periodSeq β α j := by
    intro k j; induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, periodSeq_add_minimalBasePeriod h, ih]
  have hdiv : i % minimalBasePeriod β α + i / minimalBasePeriod β α * minimalBasePeriod β α = i :=
    by rw [mul_comm, Nat.mod_add_div]
  conv_rhs => rw [← hdiv]
  exact (hmul (i / minimalBasePeriod β α) (i % minimalBasePeriod β α)).symm

/-- If `γ` has eventually shifted greedy digits relative to `α` and `α` is eventually periodic,
then `periodSeq β γ` is a cyclic shift of `periodSeq β α`. -/
theorem periodSeq_cyclic_shift_of_eventually_shift {β α γ : ℝ}
    (hα : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)))
    (hshift : ∃ K t : ℤ, ∀ k ≤ K, greedyDigitAt β γ k = greedyDigitAt β α (k + t)) :
    ∃ s < minimalBasePeriod β α,
      ∀ i : ℕ, periodSeq β γ i = periodSeq β α ((i + s) % minimalBasePeriod β α) := by
  obtain ⟨K, t, hK⟩ := hshift
  set f : ℕ → ℤ := fun n ↦ greedyDigitAt β α (-n : ℤ)
  set g : ℕ → ℤ := fun n ↦ greedyDigitAt β γ (-n : ℤ)
  have hPeq : minimalBasePeriod β α = minimalBasePeriod β γ :=
    minimalBasePeriod_eq_of_eventually_shift ⟨K, t, hK⟩
  have hPpos : 0 < minimalBasePeriod β α := minimalBasePeriod_pos hα
  have hγ : IsEventuallyPeriodic g := by
    obtain ⟨N, P, hP, hN⟩ := hα
    refine ⟨max (N + t.toNat) (-K).toNat, P, hP, fun n hn ↦ ?_⟩
    dsimp only [g]
    rw [show -((n + P : ℕ) : ℤ) = -(n + P : ℤ) by omega, hK (-n : ℤ) (by omega),
      hK (-(n + P : ℤ)) (by omega),
      show (-n : ℤ) + t = -(((n : ℤ) - t).toNat : ℤ) by omega,
      show -(n + P : ℤ) + t = -((((n : ℤ) - t).toNat + P : ℕ) : ℤ) by omega]
    exact hN ((n : ℤ) - t).toNat (by omega)
  let N_f := minimalTailStart f; let N_g := minimalTailStart g
  let k := max (N_f + t.toNat) (-K).toNat
  have hk_mul : k ≤ k * minimalBasePeriod β γ := Nat.le_mul_of_pos_right k (hPeq ▸ hPpos)
  let n₀ := N_g + k * minimalBasePeriod β γ
  let s_raw := ((n₀ : ℤ) - t).toNat - N_f
  refine ⟨s_raw % minimalBasePeriod β α, Nat.mod_lt _ hPpos, fun i ↦ ?_⟩
  rw [periodSeq_mod_minimalBasePeriod hα]
  have h1 : periodSeq β γ i = g (N_g + i) := by rw [periodSeq_def]; rfl
  have h2 : g (N_g + i) = g (n₀ + i) := by
    rw [show n₀ + i = N_g + i + k * minimalBasePeriod β γ by dsimp only [n₀]; omega]
    exact (add_mul_eq_of_tail_period (fun n hn ↦ minimalTailStart_spec hγ hn) k
      (N_g + i) (by omega)).symm
  have h3 : g (n₀ + i) = f (((n₀ : ℤ) - t).toNat + i) := by
    dsimp only [f, g]; rw [hK (-((n₀ + i : ℕ) : ℤ)) (by dsimp only [n₀]; omega)]; congr 1; omega
  have h4 : f (((n₀ : ℤ) - t).toNat + i) = periodSeq β α (i + s_raw) := by
    rw [periodSeq_def]; change f (((n₀ : ℤ) - t).toNat + i) = f (N_f + (i + s_raw))
    rw [show N_f + (i + s_raw) = ((n₀ : ℤ) - t).toNat + i by dsimp only [n₀, s_raw]; omega]
  have h5 : periodSeq β α (i + s_raw) = periodSeq β α (i + s_raw % minimalBasePeriod β α) := by
    rw [← periodSeq_mod_minimalBasePeriod hα (i + s_raw),
      ← periodSeq_mod_minimalBasePeriod hα (i + s_raw % minimalBasePeriod β α), Nat.add_mod_mod]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- If `α` and `γ` have eventually equal greedy digit tails and `α` is eventually periodic, then
`periodSeq β γ` is a cyclic shift of `periodSeq β α`. -/
theorem periodSeq_cyclic_shift_of_eventually_eq {β α γ : ℝ}
    (hα : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt β α (-n : ℤ)))
    (heq : ∃ K : ℤ, ∀ k ≤ K, greedyDigitAt β α k = greedyDigitAt β γ k) :
    ∃ s < minimalBasePeriod β α,
      ∀ i : ℕ, periodSeq β γ i = periodSeq β α ((i + s) % minimalBasePeriod β α) :=
  let ⟨K, hK⟩ := heq
  periodSeq_cyclic_shift_of_eventually_shift hα
    ⟨K, 0, fun k hk ↦ by simpa using (hK k hk).symm⟩

end EventuallyPeriodic

end PisotExpansion
