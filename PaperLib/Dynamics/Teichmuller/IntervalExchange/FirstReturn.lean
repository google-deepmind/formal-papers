module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Induction

import Mathlib.MeasureTheory.Measure.Real

/-!
# Rauzy–Veech First-Return Realization, Rokhlin Towers, and Invariant Measures

Realizes one-step Rauzy–Veech induction as the Poincaré first-return map to the shortened interval
`J(λ') = [0, |λ'|)` with return times `r_{J'}(x) ∈ {1, 2}` and Rokhlin tower heights
`h_β = ∑_α B(π, λ)_{α, β}`. Establishes the one-step Rokhlin tower partition of `J(λ)`, Kac–Rokhlin
induced measure preservation on `J(λ')`, and the finite invariant measure transition identity
`v = B(π, λ) v'`.

## Main declarations

* `Dynamics.rauzyFirstReturnTime`, `Dynamics.rauzyFirstReturnTime_mem_pair`,
  `Dynamics.iterate_rauzyFirstReturnTime_mem`, `Dynamics.rauzyFirstReturnTime_le_of_iterate_mem`,
  `Dynamics.iterate_rauzyFirstReturnTime_eq_ietMap`: first-return time and Poincaré realization.
* `Dynamics.rauzyTowerHeight`, `Dynamics.sum_col_rauzyVeechMatrix`,
  `Dynamics.rauzyFirstReturnTime_eq_rauzyTowerHeight`, `Dynamics.bijOn_ietMap_returnTwo_diff`:
  Rokhlin column heights and return-time-2 bijection onto `J(λ) \ J(λ')`.
* `Dynamics.exists_Ico_rokhlinTowerLevel`, `Dynamics.pairwise_disjoint_rokhlinTowerLevel`,
  `Dynamics.iUnion_rokhlinTowerLevel`: Rokhlin tower interval floors and partition of `J(λ)`.
* `Dynamics.ietMap_rauzyVeechStep_measure_preimage`,
  `Dynamics.measurePreserving_restrict_rauzyVeechStep`,
  `Dynamics.rauzyVeechMatrix_mulVec_measureReal`: induced measure preservation and measure-vector
  transition.

## References

* Przemysław Berk, Frank Trujillo, *Rigidity for piece-wise smooth circle maps and certain
  GIETs*, arXiv:2210.14886 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped Matrix

namespace Dynamics

section FirstReturn
variable {𝒜 : Type*} [Fintype 𝒜]

private lemma ietTopSubinterval_eq_Ico (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopSubinterval π ℓ α = Set.Ico (ietTopLeft π ℓ α) (ietTopRight π ℓ α) := by
  rw [ietTopSubinterval_def, ietTopLeft_def, ietTopRight_def]

variable [Nonempty 𝒜]

private lemma bot_lt_botRight {π : PermPair 𝒜} {α : 𝒜} (h : α ≠ botRightLabel π) :
    π.bot α < π.bot (botRightLabel π) := by
  rw [Fin.lt_def, coe_bot_botRightLabel]; exact bot_lt_card_sub_one_iff.mpr h

/-- First-return time `r_{J'}(x) ∈ {1, 2}` of `x` to the shortened Rauzy–Veech interval
`J' = ietInterval (rauzyVeechStep π ℓ).2`: equal to `1` if `ietMap π ℓ x ∈ J'` and `2` otherwise. -/
noncomputable def rauzyFirstReturnTime (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) : ℕ :=
  let := Classical.propDecidable
  if ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2 then 1 else 2

/-- Definitional formula for `Dynamics.rauzyFirstReturnTime`. -/
lemma rauzyFirstReturnTime_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) :
    rauzyFirstReturnTime π ℓ x = (let := Classical.propDecidable
      if ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2 then 1 else 2) := rfl

/-- The first-return time is `1` when `ietMap π ℓ x` already lands in the shortened interval. -/
lemma rauzyFirstReturnTime_of_mem {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {x : ℝ}
    (h : ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2) : rauzyFirstReturnTime π ℓ x = 1 := by
  classical
  rw [rauzyFirstReturnTime_def]; dsimp only; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

/-- The first-return time is `2` when `ietMap π ℓ x` lands outside the shortened interval. -/
lemma rauzyFirstReturnTime_of_notMem {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {x : ℝ}
    (h : ietMap π ℓ x ∉ ietInterval (rauzyVeechStep π ℓ).2) : rauzyFirstReturnTime π ℓ x = 2 := by
  classical
  rw [rauzyFirstReturnTime_def]; dsimp only; exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim

/-- Every point has `rauzyFirstReturnTime π ℓ x ∈ {1, 2}`. -/
theorem rauzyFirstReturnTime_mem_pair (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) :
    rauzyFirstReturnTime π ℓ x ∈ ({1, 2} : Set ℕ) := by
  by_cases h : ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2 <;>
    simp [rauzyFirstReturnTime_of_mem, rauzyFirstReturnTime_of_notMem, h]

/-- Every point has positive first-return time `1 ≤ rauzyFirstReturnTime π ℓ x`. -/
lemma rauzyFirstReturnTime_pos (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (x : ℝ) :
    1 ≤ rauzyFirstReturnTime π ℓ x := by
  rcases rauzyFirstReturnTime_mem_pair π ℓ x with h | h <;> simp_all

/-- Height `h_β ∈ {1, 2}` of the Rokhlin tower column over `I_β^t(π', λ')` in one Rauzy–Veech step,
equal to `∑_α B(π, λ)_{α, β}`. -/
noncomputable def rauzyTowerHeight (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) : ℕ :=
  let := Classical.propDecidable
  if (ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = botRightLabel π) ∨
      (¬ ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = topRightLabel π) then 2 else 1

/-- Definitional formula for `Dynamics.rauzyTowerHeight`. -/
lemma rauzyTowerHeight_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) :
    rauzyTowerHeight π ℓ β = (let := Classical.propDecidable
      if (ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = botRightLabel π) ∨
        (¬ ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = topRightLabel π) then 2 else 1) := rfl

/-- The Rokhlin tower height is `2` for the losing rightmost label in a Rauzy–Veech step. -/
lemma rauzyTowerHeight_eq_two {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {β : 𝒜}
    (h : (ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = botRightLabel π) ∨
      (¬ ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = topRightLabel π)) :
    rauzyTowerHeight π ℓ β = 2 := by rw [rauzyTowerHeight_def]; dsimp only; split_ifs; tauto

/-- The Rokhlin tower height is `1` for every label other than the losing rightmost label. -/
lemma rauzyTowerHeight_eq_one {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {β : 𝒜}
    (h : ¬ ((ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = botRightLabel π) ∨
      (¬ ℓ (botRightLabel π) < ℓ (topRightLabel π) ∧ β = topRightLabel π))) :
    rauzyTowerHeight π ℓ β = 1 := by rw [rauzyTowerHeight_def]; dsimp only; split_ifs; tauto

/-- Every Rokhlin tower height satisfies `1 ≤ rauzyTowerHeight π ℓ β`. -/
lemma rauzyTowerHeight_pos (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) :
    1 ≤ rauzyTowerHeight π ℓ β := by rw [rauzyTowerHeight_def]; dsimp only; split_ifs <;> omega

/-- Every Rokhlin tower height satisfies `rauzyTowerHeight π ℓ β ≤ 2`. -/
lemma rauzyTowerHeight_le_two (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) :
    rauzyTowerHeight π ℓ β ≤ 2 := by rw [rauzyTowerHeight_def]; dsimp only; split_ifs <;> omega

/-- Column sum of `rauzyVeechMatrix π ℓ` equals `(rauzyTowerHeight π ℓ β : ℤ)`. -/
theorem sum_col_rauzyVeechMatrix (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) :
    (∑ α : 𝒜, rauzyVeechMatrix π ℓ α β) = (rauzyTowerHeight π ℓ β : ℤ) := by
  classical
  have hcol : ∀ i j : 𝒜, (∑ α : 𝒜, elemAddMat i j α β) = if β = j then 2 else 1 := fun i j ↦ by
    simp only [elemAddMat_apply, Finset.sum_add_distrib]; by_cases hβ : β = j <;> simp [hβ]
  rw [rauzyVeechMatrix_def, rauzyTowerHeight_def]; dsimp only
  by_cases hlt : ℓ (botRightLabel π) < ℓ (topRightLabel π) <;> simp only [hlt, not_true_eq_false,
    not_false_eq_true, true_and, false_and, or_false, false_or, ↓reduceIte, hcol]
  · by_cases hβ : β = botRightLabel π <;> simp [hβ]
  · by_cases hβ : β = topRightLabel π <;> simp [hβ]

/-- The shortened Rauzy–Veech interval `J' = [0, |λ'|)` is contained in `J = [0, |λ|)`. -/
theorem ietInterval_rauzyVeechStep_subset {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    ietInterval (rauzyVeechStep π ℓ).2 ⊆ ietInterval ℓ := fun _ hx ↦ by
  rw [mem_ietInterval_iff] at hx ⊢; rw [ietTotalLength_rauzyVeechStep hne] at hx
  exact ⟨hx.1, by linarith [lt_min (hℓ (topRightLabel π)) (hℓ (botRightLabel π))]⟩

private lemma ietTopLeft_rauzyTypeZero {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (β : 𝒜) :
    ietTopLeft (rvZeroPerm π) (rvZeroLen π ℓ) β = ietTopLeft π ℓ β := by
  simp only [ietTopLeft_def, rvZeroPerm_top]
  refine Finset.sum_congr rfl fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ
  rintro rfl; have := (π.top β).isLt; rw [coe_top_topRightLabel] at hγ; omega

private lemma ietTopSubinterval_rauzyTypeZero_of_ne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {β : 𝒜}
    (hβ : β ≠ topRightLabel π) :
    ietTopSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) β = ietTopSubinterval π ℓ β := by
  simp [ietTopSubinterval_eq_Ico, ietTopRight_eq_add, ietTopLeft_rauzyTypeZero,
    rvZeroLen_of_ne π ℓ hβ]

private lemma ietTopSubinterval_rauzyTypeZero_topRightLabel {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    ietTopSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) (topRightLabel π) = Set.Ico
      (ietTotalLength ℓ - ℓ (topRightLabel π)) (ietTotalLength ℓ - ℓ (botRightLabel π)) := by
  simp only [ietTopSubinterval_eq_Ico, ietTopRight_eq_add, ietTopLeft_rauzyTypeZero,
    ietTopLeft_topRightLabel, rvZeroLen_topRightLabel]; congr 1; ring

private lemma ietTranslationVec_rauzyTypeZero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} :
    (∀ β ≠ botRightLabel π, ietTranslationVec (rvZeroPerm π) (rvZeroLen π ℓ) β =
      ietTranslationVec π ℓ β) ∧
      ietTranslationVec (rvZeroPerm π) (rvZeroLen π ℓ) (botRightLabel π) =
        ietTranslationVec π ℓ (botRightLabel π) + ietTranslationVec π ℓ (topRightLabel π) := by
  have hmap : ∀ A B : Matrix 𝒜 𝒜 ℤ,
      (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
    fun A B ↦ by ext α β; simp [Matrix.mul_apply]
  have htr : (elemAddMat (topRightLabel π) (botRightLabel π))ᵀ =
      elemAddMat (botRightLabel π) (topRightLabel π) := by
    ext α β; simp only [Matrix.transpose_apply, elemAddMat_apply]; congr 1 <;> split_ifs <;> tauto
  classical
  have hlen : (elemAddMat (topRightLabel π) (botRightLabel π)).map (Int.cast : ℤ → ℝ) *ᵥ
      rvZeroLen π ℓ = ℓ := by
    ext α; rw [elemAddMat_mulVec]
    by_cases hα : α = topRightLabel π
    · subst hα; simp [rvZeroLen_of_ne π ℓ (hπ.topRightLabel_ne_botRightLabel hm).symm]
    · simp [hα, rvZeroLen_of_ne π ℓ hα]
  have hcong : (elemAddMat (topRightLabel π) (botRightLabel π))ᵀ * ietIntersectionMatrix π *
      elemAddMat (topRightLabel π) (botRightLabel π) = ietIntersectionMatrix (rvZeroPerm π) := by
    let ℓ₀ : 𝒜 → ℝ := fun α ↦ if α = topRightLabel π then 2 else 1
    have hgt₀ : ℓ₀ (botRightLabel π) < ℓ₀ (topRightLabel π) := by
      simp [ℓ₀, (hπ.topRightLabel_ne_botRightLabel hm).symm]
    have h := transpose_rauzyVeechMatrix_mul_ietIntersectionMatrix hπ hm (ne_of_gt hgt₀)
    rwa [rauzyVeechMatrix_of_typeZero hgt₀, rauzyVeechStep_of_typeZero hgt₀] at h
  have hmul : ietTranslationVec (rvZeroPerm π) (rvZeroLen π ℓ) =
      (elemAddMat (botRightLabel π) (topRightLabel π)).map (Int.cast : ℤ → ℝ) *ᵥ
        ietTranslationVec π ℓ := by
    rw [ietTranslationVec_def, ← hcong, htr, hmap, hmap,
      ← Matrix.mulVec_mulVec, hlen, ← Matrix.mulVec_mulVec, ietTranslationVec_def]
  exact ⟨fun β hβ ↦ by
      rw [hmul, elemAddMat_mulVec, ite_eq_right_iff.mpr fun h ↦ (hβ h).elim, add_zero],
    by rw [hmul, elemAddMat_mulVec, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]⟩

/-- The complement `J(λ) \ J(λ') = [|λ'|, |λ|)` is mapped inside `J(λ')` by `ietMap π ℓ`. -/
theorem image_ietMap_diff_subset {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    ietMap π ℓ '' (ietInterval ℓ \ ietInterval (rauzyVeechStep π ℓ).2) ⊆
      ietInterval (rauzyVeechStep π ℓ).2 := by
  rintro y ⟨x, ⟨hxJ, hxNotJ'⟩, rfl⟩
  rw [mem_ietInterval_iff] at hxJ hxNotJ' ⊢
  have hge := not_lt.mp (not_and.mp hxNotJ' hxJ.1)
  have hlt_bot := bot_lt_botRight (hπ.topRightLabel_ne_botRightLabel hm)
  have hright_le := ietTopRight_le_ietTopLeft_of_lt (π := π.swap) hℓ.nonneg hlt_bot
  have hleft_b := ietTopLeft_swap_botRightLabel π ℓ
  have hx_top : x ∈ ietTopSubinterval π ℓ (topRightLabel π) := by
    rw [mem_ietTopSubinterval_iff, ietTopLeft_topRightLabel, ietTopRight_topRightLabel]
    rw [ietTotalLength_rauzyVeechStep hne] at hge
    exact ⟨by linarith [min_le_left (ℓ (topRightLabel π)) (ℓ (botRightLabel π))], hxJ.2⟩
  have hy_bot := ietMap_mem_ietBotSubinterval hℓ.nonneg hx_top
  rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff] at hy_bot
  rw [ietTotalLength_rauzyVeechStep hne]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]; exact ⟨(ietTopLeft_nonneg hℓ.nonneg _).trans hy_bot.1, by linarith⟩
  · rw [min_eq_right hgt.le]; exact ⟨(ietTopLeft_nonneg hℓ.nonneg _).trans hy_bot.1, by linarith⟩

/-- Every `x ∈ J'` returns to `J'` at `rauzyFirstReturnTime π ℓ x ∈ {1, 2}`. -/
theorem iterate_rauzyFirstReturnTime_mem {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π))
    {x : ℝ} (hx : x ∈ ietInterval (rauzyVeechStep π ℓ).2) :
    (ietMap π ℓ)^[rauzyFirstReturnTime π ℓ x] x ∈ ietInterval (rauzyVeechStep π ℓ).2 := by
  by_cases h1 : ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2
  · rwa [rauzyFirstReturnTime_of_mem h1, Function.iterate_one]
  · rw [rauzyFirstReturnTime_of_notMem h1, Function.iterate_succ_apply', Function.iterate_one]
    exact image_ietMap_diff_subset hπ hm hℓ hne ⟨ietMap π ℓ x,
      ⟨(bijOn_ietMap π hℓ.nonneg).mapsTo (ietInterval_rauzyVeechStep_subset hℓ hne hx), h1⟩, rfl⟩

/-- Minimality of `rauzyFirstReturnTime`: any `n ≥ 1` with `T^n(x) ∈ J'` satisfies
`rauzyFirstReturnTime π ℓ x ≤ n`. -/
theorem rauzyFirstReturnTime_le_of_iterate_mem {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {x : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hmem : (ietMap π ℓ)^[n] x ∈ ietInterval (rauzyVeechStep π ℓ).2) :
    rauzyFirstReturnTime π ℓ x ≤ n := by
  by_cases h1 : ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2
  · rw [rauzyFirstReturnTime_of_mem h1]; exact hn
  · rw [rauzyFirstReturnTime_of_notMem h1]
    rcases eq_or_ne n 1 with rfl | _; · exact (h1 hmem).elim
    · omega

private lemma typeZero_return_and_height {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hgt : ℓ (botRightLabel π) < ℓ (topRightLabel π)) {β : 𝒜} {x : ℝ}
    (hxβ' : x ∈ ietTopSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) β) :
    rauzyFirstReturnTime π ℓ x = rauzyTowerHeight π ℓ β ∧
      (ietMap π ℓ)^[rauzyFirstReturnTime π ℓ x] x =
        ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 x := by
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hℓ' : IsPosLengthVec (rvZeroLen π ℓ) := by
    have := isPosLengthVec_rauzyVeechStep hℓ (ne_of_gt hgt)
    rwa [rauzyVeechStep_of_typeZero hgt] at this
  by_cases hβb : β = botRightLabel π
  · subst hβb
    have hxβ : x ∈ ietTopSubinterval π ℓ (botRightLabel π) := by
      rwa [ietTopSubinterval_rauzyTypeZero_of_ne hab.symm] at hxβ'
    have hTx_bot := ietMap_mem_ietBotSubinterval hℓ.nonneg hxβ
    have hnot : ietMap π ℓ x ∉ ietInterval (rauzyVeechStep π ℓ).2 := by
      rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff,
        ietTopLeft_swap_botRightLabel] at hTx_bot
      rw [mem_ietInterval_iff, ietTotalLength_rauzyVeechStep (ne_of_gt hgt), min_eq_right hgt.le]
      exact fun hc ↦ by linarith [hTx_bot.1, hc.2]
    have hr := rauzyFirstReturnTime_of_notMem hnot
    have hTx_top_a : ietMap π ℓ x ∈ ietTopSubinterval π ℓ (topRightLabel π) := by
      rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff, ietTopLeft_swap_botRightLabel,
        ietTopRight_swap_botRightLabel] at hTx_bot
      rw [mem_ietTopSubinterval_iff, ietTopLeft_topRightLabel, ietTopRight_topRightLabel]
      exact ⟨by linarith, hTx_bot.2⟩
    refine ⟨hr.trans (rauzyTowerHeight_eq_two (Or.inl ⟨hgt, rfl⟩)).symm, ?_⟩
    rw [hr, Function.iterate_succ_apply', Function.iterate_one,
      ietMap_of_mem_ietTopSubinterval hℓ.nonneg hTx_top_a,
      ietMap_of_mem_ietTopSubinterval hℓ.nonneg hxβ, rauzyVeechStep_of_typeZero hgt,
      ietMap_of_mem_ietTopSubinterval hℓ'.nonneg hxβ',
      (ietTranslationVec_rauzyTypeZero hπ hm).2]; ring
  · have hxβ : x ∈ ietTopSubinterval π ℓ β := by
      by_cases hβa : β = topRightLabel π
      · subst hβa; rw [ietTopSubinterval_rauzyTypeZero_topRightLabel, mem_Ico] at hxβ'
        rw [mem_ietTopSubinterval_iff, ietTopLeft_topRightLabel, ietTopRight_topRightLabel]
        exact ⟨hxβ'.1, by linarith [hℓ (botRightLabel π)]⟩
      · rwa [ietTopSubinterval_rauzyTypeZero_of_ne hβa] at hxβ'
    have hy := ietMap_mem_ietBotSubinterval hℓ.nonneg hxβ
    have hlt_bot := bot_lt_botRight hβb
    have hright := ietTopRight_le_ietTopLeft_of_lt (π := π.swap) hℓ.nonneg hlt_bot
    have hmem : ietMap π ℓ x ∈ ietInterval (rauzyVeechStep π ℓ).2 := by
      rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff] at hy
      rw [mem_ietInterval_iff, ietTotalLength_rauzyVeechStep (ne_of_gt hgt), min_eq_right hgt.le]
      exact ⟨(ietTopLeft_nonneg hℓ.nonneg _).trans hy.1,
        by linarith [ietTopLeft_swap_botRightLabel π ℓ]⟩
    have hr := rauzyFirstReturnTime_of_mem hmem
    refine ⟨hr.trans (rauzyTowerHeight_eq_one
      (fun hc ↦ hc.elim (fun h ↦ hβb h.2) (fun h ↦ h.1 hgt))).symm, ?_⟩
    rw [hr, Function.iterate_one, ietMap_of_mem_ietTopSubinterval hℓ.nonneg hxβ,
      rauzyVeechStep_of_typeZero hgt, ietMap_of_mem_ietTopSubinterval hℓ'.nonneg hxβ',
      (ietTranslationVec_rauzyTypeZero hπ hm).1 β hβb]

private lemma return_and_height_aux {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {β : 𝒜} {x : ℝ}
    (hx : x ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β) :
    rauzyFirstReturnTime π ℓ x = rauzyTowerHeight π ℓ β ∧
      (ietMap π ℓ)^[rauzyFirstReturnTime π ℓ x] x =
        ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 x := by
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hswap : ℓ (botRightLabel π.swap) < ℓ (topRightLabel π.swap) := by simpa using hlt
    let y := ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 x
    have hy_bot' : y ∈ ietBotSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β :=
      ietMap_mem_ietBotSubinterval hℓ'.nonneg hx
    have hy_top : y ∈ ietTopSubinterval (rvZeroPerm π.swap) (rvZeroLen π.swap ℓ) β := by
      have hb := hy_bot'; rw [rauzyVeechStep_of_typeOne hlt] at hb; exact hb
    obtain ⟨hry, hrety⟩ := typeZero_return_and_height hπ.swap hm hℓ hswap hy_top
    rw [rauzyVeechStep_swap hne, ietMap_swap_ietMap _ hℓ'.nonneg x] at hrety
    have hht_eq : rauzyTowerHeight π.swap ℓ β = rauzyTowerHeight π ℓ β := by
      have hn1 := not_lt.mpr hlt.le; by_cases hβa : β = topRightLabel π
      · subst hβa
        have hh_s : rauzyTowerHeight π.swap ℓ (topRightLabel π) = 2 :=
          rauzyTowerHeight_eq_two (π := π.swap) (Or.inl ⟨hswap, rfl⟩)
        rw [hh_s, rauzyTowerHeight_eq_two (π := π) (Or.inr ⟨hn1, rfl⟩)]
      · rw [rauzyTowerHeight_eq_one (π := π.swap) fun hc ↦ hc.elim (hβa ·.2) (·.1 hswap),
          rauzyTowerHeight_eq_one (π := π) fun hc ↦ hc.elim (hn1 ·.1) (hβa ·.2)]
    rcases rauzyFirstReturnTime_mem_pair π.swap ℓ y with hr1 | hr2
    · rw [hr1, Function.iterate_one] at hrety
      have hTx : ietMap π ℓ x = y := by rw [← hrety, ietMap_ietMap_swap π hℓ.nonneg]
      have hr_x := rauzyFirstReturnTime_of_mem
        (hTx ▸ ietBotSubinterval_subset_ietInterval _ hℓ'.nonneg _ hy_bot')
      exact ⟨by omega, by rw [hr_x, Function.iterate_one, hTx]⟩
    · simp only [mem_singleton_iff] at hr2
      have hnot1 : ietMap π.swap ℓ y ∉ ietInterval (rauzyVeechStep π ℓ).2 := fun hc ↦ by
        have hcm : ietMap π.swap ℓ y ∈ ietInterval (rauzyVeechStep π.swap ℓ).2 := by
          rwa [rauzyVeechStep_swap hne]
        have := rauzyFirstReturnTime_of_mem hcm; omega
      rw [hr2, Function.iterate_succ_apply', Function.iterate_one] at hrety
      have hTx : ietMap π ℓ x = ietMap π.swap ℓ y := by
        rw [← hrety, ietMap_ietMap_swap π hℓ.nonneg]
      have hr_x := rauzyFirstReturnTime_of_notMem (hTx ▸ hnot1)
      exact ⟨by omega, by rw [hr_x, Function.iterate_succ_apply', Function.iterate_one, hTx,
        ietMap_ietMap_swap π hℓ.nonneg]⟩
  · rw [rauzyVeechStep_of_typeZero hgt] at hx; exact typeZero_return_and_height hπ hm hℓ hgt hx

/-- On `ietTopSubinterval π' λ' β`, `rauzyFirstReturnTime π ℓ` equals `rauzyTowerHeight π ℓ β`. -/
theorem rauzyFirstReturnTime_eq_rauzyTowerHeight {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {β : 𝒜} {x : ℝ}
    (hx : x ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β) :
    rauzyFirstReturnTime π ℓ x = rauzyTowerHeight π ℓ β :=
  (return_and_height_aux hπ hm hℓ hne hx).1

/-- First-return realization: on `J' = [0, |λ'|)`, `T^{r_{J'}(x)}(x) = ietMap π' λ' x`. -/
theorem iterate_rauzyFirstReturnTime_eq_ietMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {x : ℝ}
    (hx : x ∈ ietInterval (rauzyVeechStep π ℓ).2) :
    (ietMap π ℓ)^[rauzyFirstReturnTime π ℓ x] x =
      ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 x := by
  rw [← iUnion_ietTopSubinterval (rauzyVeechStep π ℓ).1
    (isPosLengthVec_rauzyVeechStep hℓ hne).nonneg, mem_iUnion] at hx
  rcases hx with ⟨β, hxβ⟩; exact (return_and_height_aux hπ hm hℓ hne hxβ).2

/-- `ietMap π ℓ` maps `{x ∈ J' | rauzyFirstReturnTime π ℓ x = 2}` bijectively onto `J \ J'`. -/
theorem bijOn_ietMap_returnTwo_diff {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) : Set.BijOn (ietMap π ℓ)
      {x ∈ ietInterval (rauzyVeechStep π ℓ).2 | rauzyFirstReturnTime π ℓ x = 2}
      (ietInterval ℓ \ ietInterval (rauzyVeechStep π ℓ).2) := by
  have hbij := bijOn_ietMap π hℓ.nonneg
  refine ⟨fun x ⟨hxJ', hr2⟩ ↦ ⟨hbij.mapsTo (ietInterval_rauzyVeechStep_subset hℓ hne hxJ'),
      fun hm' ↦ by have := rauzyFirstReturnTime_of_mem hm'; omega⟩,
    fun x₁ ⟨hx₁, _⟩ x₂ ⟨hx₂, _⟩ ↦ hbij.injOn (ietInterval_rauzyVeechStep_subset hℓ hne hx₁)
      (ietInterval_rauzyVeechStep_subset hℓ hne hx₂), fun y ⟨hyJ, hyNotJ'⟩ ↦ ?_⟩
  have hTx := ietMap_ietMap_swap π hℓ.nonneg y
  have hd := image_ietMap_diff_subset hπ.swap hm hℓ (by simpa [ne_comm] using hne)
  rw [rauzyVeechStep_swap hne] at hd
  exact ⟨ietMap π.swap ℓ y, ⟨hd ⟨y, ⟨hyJ, hyNotJ'⟩, rfl⟩,
    rauzyFirstReturnTime_of_notMem (hTx.symm ▸ hyNotJ')⟩, hTx⟩

/-- Each Rokhlin tower floor `(ietMap π ℓ)^[j] '' I_β^t(π', λ')` is `[a, a + λ'_β)`. -/
theorem exists_Ico_rokhlinTowerLevel {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) (β : 𝒜) {j : ℕ}
    (hj : j < rauzyTowerHeight π ℓ β) : ∃ a : ℝ, (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β =
        Set.Ico a (a + (rauzyVeechStep π ℓ).2 β) := by
  have hj_le := rauzyTowerHeight_le_two π ℓ β
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact ⟨ietTopLeft (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β, by
      simp [ietTopSubinterval_eq_Ico, ietTopRight_eq_add]⟩
  · have hh2 : rauzyTowerHeight π ℓ β = 2 := by omega
    rw [Function.iterate_one]; have hab := hπ.topRightLabel_ne_botRightLabel hm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hβa : β = topRightLabel π := by
        by_contra hne_a
        have := rauzyTowerHeight_eq_one (π := π) (ℓ := ℓ) (β := β)
          (fun hc ↦ hc.elim (fun h ↦ not_lt.mpr hlt.le h.1) (fun h ↦ hne_a h.2)); omega
      subst hβa; have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
      have himg : ietMap π ℓ '' ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2
          (topRightLabel π) = ietMap π.swap ℓ '' ietBotSubinterval (rauzyVeechStep π ℓ).1
            (rauzyVeechStep π ℓ).2 (topRightLabel π) := by
        rw [← image_ietMap_ietTopSubinterval _ hℓ'.nonneg, ← Set.image_comp]
        refine Set.image_congr ?_
        intro x hx; dsimp only [Function.comp_apply]
        have hr2 := (rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hx).trans hh2
        have hret := iterate_rauzyFirstReturnTime_eq_ietMap hπ hm hℓ hne
          (ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg _ hx)
        rw [hr2, Function.iterate_succ_apply', Function.iterate_one] at hret
        rw [← hret, ietMap_swap_ietMap π hℓ.nonneg]
      have hsub_s : ietBotSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2
          (topRightLabel π) = ietTopSubinterval π.swap ℓ (topRightLabel π) := by
        rw [rauzyVeechStep_of_typeOne hlt]
        exact ietTopSubinterval_rauzyTypeZero_of_ne (π := π.swap) hab
      have hlen' : (rauzyVeechStep π ℓ).2 (topRightLabel π) = ℓ (topRightLabel π) := by
        rw [rauzyVeechStep_of_typeOne hlt]; exact rvZeroLen_of_ne π.swap ℓ hab
      rw [himg, hsub_s, image_ietMap_ietTopSubinterval π.swap hℓ.nonneg, ietBotSubinterval_swap,
        hlen', ietTopSubinterval_eq_Ico, ietTopRight_eq_add]; exact ⟨_, rfl⟩
    · have hβb : β = botRightLabel π := by
        by_contra hne_b
        have := rauzyTowerHeight_eq_one (π := π) (ℓ := ℓ) (β := β)
          (fun hc ↦ hc.elim (fun h ↦ hne_b h.2) (fun h ↦ h.1 hgt)); omega
      subst hβb
      have hsub_eq : ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2
          (botRightLabel π) = ietTopSubinterval π ℓ (botRightLabel π) := by
        rw [rauzyVeechStep_of_typeZero hgt]; exact ietTopSubinterval_rauzyTypeZero_of_ne hab.symm
      have hlen' : (rauzyVeechStep π ℓ).2 (botRightLabel π) = ℓ (botRightLabel π) := by
        rw [rauzyVeechStep_of_typeZero hgt]; exact rvZeroLen_of_ne π ℓ hab.symm
      rw [hsub_eq, image_ietMap_ietTopSubinterval π hℓ.nonneg, hlen', ← ietTopSubinterval_swap,
        ietTopSubinterval_eq_Ico, ietTopRight_eq_add]; exact ⟨_, rfl⟩

/-- One-step Rokhlin tower partition of `J(λ)` into pairwise disjoint levels
`(ietMap π ℓ)^[j] '' ietTopSubinterval π' λ' β` (`0 ≤ j < rauzyTowerHeight π ℓ β`). -/
theorem pairwise_disjoint_rokhlinTowerLevel {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    Pairwise (Disjoint on fun p : Σ β : 𝒜, Fin (rauzyTowerHeight π ℓ β) ↦
      (ietMap π ℓ)^[(p.2 : ℕ)] ''
        ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 p.1) := by
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  rintro ⟨β₁, j₁⟩ ⟨β₂, j₂⟩ hne_p; rw [Function.onFun, Set.disjoint_left]; dsimp only
  rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
  have hlev : ∀ {β : 𝒜} {x : ℝ},
      x ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β →
      rauzyTowerHeight π ℓ β = 2 → ietMap π ℓ x ∉ ietInterval (rauzyVeechStep π ℓ).2 :=
    fun hx hh2 hm' ↦ by
      have := rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hx
      have := rauzyFirstReturnTime_of_mem hm'; omega
  have hsame : ∀ {u₁ u₂ : ℝ}, u₁ = u₂ → (j₁ : ℕ) = (j₂ : ℕ) →
      u₁ ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β₁ →
      u₂ ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β₂ → False := by
    rintro u _ rfl hjeq hu₁ hu₂
    obtain rfl : β₁ = β₂ := by
      by_contra hn
      exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval _ hℓ'.nonneg hn) hu₁ hu₂
    exact hne_p (Sigma.ext rfl (heq_of_eq (Fin.ext hjeq)))
  have hj₁c : (j₁ : ℕ) = 0 ∨ (j₁ : ℕ) = 1 := by
    have := j₁.isLt; have := rauzyTowerHeight_le_two π ℓ β₁; omega
  have hj₂c : (j₂ : ℕ) = 0 ∨ (j₂ : ℕ) = 1 := by
    have := j₂.isLt; have := rauzyTowerHeight_le_two π ℓ β₂; omega
  have hx₁J' := ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg β₁ hx₁
  have hx₂J' := ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg β₂ hx₂
  rcases hj₁c with hj₁0 | hj₁1 <;> rcases hj₂c with hj₂0 | hj₂1
  · rw [hj₁0, hj₂0, Function.iterate_zero, id_eq] at hz
    exact hsame hz.symm (hj₁0.trans hj₂0.symm) hx₁ hx₂
  · rw [hj₁0, hj₂1, Function.iterate_zero, Function.iterate_one, id_eq] at hz
    exact hlev hx₂ (by have := j₂.isLt; have := rauzyTowerHeight_le_two π ℓ β₂; omega) (hz ▸ hx₁J')
  · rw [hj₁1, hj₂0, Function.iterate_one, Function.iterate_zero, id_eq] at hz
    exact hlev hx₁ (by have := j₁.isLt; have := rauzyTowerHeight_le_two π ℓ β₁; omega)
      (hz.symm ▸ hx₂J')
  · rw [hj₁1, hj₂1, Function.iterate_one] at hz
    exact hsame ((bijOn_ietMap π hℓ.nonneg).injOn (ietInterval_rauzyVeechStep_subset hℓ hne hx₁J')
      (ietInterval_rauzyVeechStep_subset hℓ hne hx₂J') hz.symm) (hj₁1.trans hj₂1.symm) hx₁ hx₂

/-- Union of all one-step Rokhlin tower levels equals `ietInterval ℓ`. -/
theorem iUnion_rokhlinTowerLevel {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    (⋃ (β : 𝒜) (j : Fin (rauzyTowerHeight π ℓ β)),
      (ietMap π ℓ)^[(j : ℕ)] ''
        ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β) = ietInterval ℓ := by
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  refine Subset.antisymm (iUnion_subset fun β ↦ iUnion_subset fun j ↦ ?_) fun z hz ↦ ?_
  · rintro z ⟨x, hx, rfl⟩
    have hxJ := ietInterval_rauzyVeechStep_subset hℓ hne
      (ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg β hx)
    clear hx; induction (j : ℕ) with
    | zero => exact hxJ
    | succ n ih => rw [Function.iterate_succ_apply']; exact (bijOn_ietMap π hℓ.nonneg).mapsTo ih
  · by_cases hzJ' : z ∈ ietInterval (rauzyVeechStep π ℓ).2
    · rw [← iUnion_ietTopSubinterval (rauzyVeechStep π ℓ).1 hℓ'.nonneg, mem_iUnion] at hzJ'
      rcases hzJ' with ⟨β, hzβ⟩
      exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨0, rauzyTowerHeight_pos π ℓ β⟩, z, hzβ, rfl⟩⟩
    · obtain ⟨x, ⟨hxJ', hr2⟩, rfl⟩ := (bijOn_ietMap_returnTwo_diff hπ hm hℓ hne).surjOn ⟨hz, hzJ'⟩
      rw [← iUnion_ietTopSubinterval (rauzyVeechStep π ℓ).1 hℓ'.nonneg, mem_iUnion] at hxJ'
      rcases hxJ' with ⟨β, hxβ⟩
      have hh2 : rauzyTowerHeight π ℓ β = 2 := by
        rw [← rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hxβ, hr2]
      exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨⟨1, by omega⟩, x, hxβ, rfl⟩⟩

/-- Kac–Rokhlin induced invariance of `μ` for `ietMap π' λ'` on `ietInterval λ'`. -/
theorem ietMap_rauzyVeechStep_measure_preimage {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {μ : Measure ℝ}
    (hinv : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E)
    {E : Set ℝ} (hE_sub : E ⊆ ietInterval (rauzyVeechStep π ℓ).2) (hE_meas : MeasurableSet E) :
    μ (ietInterval (rauzyVeechStep π ℓ).2 ∩
        ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 ⁻¹' E) = μ E := by
  let J := ietInterval ℓ; let J' := ietInterval (rauzyVeechStep π ℓ).2
  let T := ietMap π ℓ; let T' := ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2
  have hJ'_sub : J' ⊆ J := ietInterval_rauzyVeechStep_subset hℓ hne
  have hTm : Measurable T := measurable_ietMap π hℓ.nonneg
  let A₁ := J' ∩ T ⁻¹' E; let B₁ := (J \ J') ∩ T ⁻¹' E
  have hB₁m : MeasurableSet B₁ :=
    ((measurableSet_ietInterval _).diff (measurableSet_ietInterval _)).inter (hE_meas.preimage hTm)
  have hdisj₁ : Disjoint A₁ B₁ := Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB.1.2 hxA.1
  have hun₁ : A₁ ∪ B₁ = J ∩ T ⁻¹' E := by
    ext x; by_cases hxJ' : x ∈ J'
    · simp [A₁, B₁, hxJ', hJ'_sub hxJ']
    · simp [A₁, B₁, hxJ']
  have hpre_B₁ : J ∩ T ⁻¹' B₁ = {x ∈ J' | T x ∉ J' ∧ T (T x) ∈ E} := by
    ext x; simp only [B₁, mem_inter_iff, mem_preimage, mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxJ, ⟨_, hTxN⟩, hT2⟩ ↦ ⟨by
        by_contra hn; exact hTxN (image_ietMap_diff_subset hπ hm hℓ hne ⟨x, ⟨hxJ, hn⟩, rfl⟩),
      hTxN, hT2⟩, fun ⟨hxJ', hTxN, hT2⟩ ↦
        ⟨hJ'_sub hxJ', ⟨(bijOn_ietMap π hℓ.nonneg).mapsTo (hJ'_sub hxJ'), hTxN⟩, hT2⟩⟩
  have hdisj₂ : Disjoint A₁ (J ∩ T ⁻¹' B₁) := by
    rw [hpre_B₁, Set.disjoint_left]; exact fun _ ⟨_, hTxE⟩ ⟨_, hTxN, _⟩ ↦ hTxN (hE_sub hTxE)
  have hun₂ : J' ∩ T' ⁻¹' E = A₁ ∪ (J ∩ T ⁻¹' B₁) := by
    rw [hpre_B₁]; ext x; simp only [A₁, mem_inter_iff, mem_preimage, mem_union, Set.mem_ofPred_eq]
    by_cases hxJ' : x ∈ J'
    · have hret := iterate_rauzyFirstReturnTime_eq_ietMap hπ hm hℓ hne hxJ'
      change T^[rauzyFirstReturnTime π ℓ x] x = T' x at hret; rw [← hret]
      by_cases hTxJ' : T x ∈ J'
      · rw [rauzyFirstReturnTime_of_mem hTxJ', Function.iterate_one]; simp [hxJ', hTxJ']
      · rw [rauzyFirstReturnTime_of_notMem hTxJ', Function.iterate_succ_apply',
          Function.iterate_one]; simp [hxJ', hTxJ', show T x ∉ E from fun hc ↦ hTxJ' (hE_sub hc)]
    · simp [hxJ']
  rw [hun₂, measure_union hdisj₂ ((measurableSet_ietInterval _).inter (hB₁m.preimage hTm)),
    hinv B₁ (fun _ hx ↦ hx.1.1) hB₁m, ← measure_union hdisj₁ hB₁m, hun₁,
    hinv E (hE_sub.trans hJ'_sub) hE_meas]

/-- `MeasurePreserving` formulation of one-step Rauzy–Veech invariant measure restriction. -/
theorem measurePreserving_restrict_rauzyVeechStep {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {μ : Measure ℝ}
    (hinv : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E) :
    MeasurePreserving (ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2)
      (μ.restrict (ietInterval (rauzyVeechStep π ℓ).2))
      (μ.restrict (ietInterval (rauzyVeechStep π ℓ).2)) := by
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  have hm' := measurable_ietMap (rauzyVeechStep π ℓ).1 hℓ'.nonneg
  refine ⟨hm', Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm' hs, Measure.restrict_apply (hs.preimage hm'), Measure.restrict_apply hs]
  have hpre : ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 ⁻¹' s ∩
      ietInterval (rauzyVeechStep π ℓ).2 = ietInterval (rauzyVeechStep π ℓ).2 ∩
        ietMap (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 ⁻¹'
          (s ∩ ietInterval (rauzyVeechStep π ℓ).2) := by
    ext x; exact ⟨fun ⟨hxs, hxJ'⟩ ↦ ⟨hxJ', hxs, (bijOn_ietMap _ hℓ'.nonneg).mapsTo hxJ'⟩,
      fun ⟨hxJ', hxs, _⟩ ↦ ⟨hxs, hxJ'⟩⟩
  rw [hpre]; exact ietMap_rauzyVeechStep_measure_preimage hπ hm hℓ hne hinv inter_subset_right
    (hs.inter (measurableSet_ietInterval _))

/-- One-step Rokhlin measure-vector transition `v = B(π, ℓ) v'` for `μ.real` on top subintervals. -/
theorem rauzyVeechMatrix_mulVec_measureReal {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hinv : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E) :
    (fun α ↦ μ.real (ietTopSubinterval π ℓ α)) =
      (rauzyVeechMatrix π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun α ↦ μ.real (ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 α)) := by
  classical
  have hbt : ∀ (π₀ : PermPair 𝒜) (ℓ₀ : 𝒜 → ℝ), IsPosLengthVec ℓ₀ →
      (∀ E ⊆ ietInterval ℓ₀, MeasurableSet E → μ (ietInterval ℓ₀ ∩ ietMap π₀ ℓ₀ ⁻¹' E) = μ E) →
      ∀ γ : 𝒜, μ.real (ietBotSubinterval π₀ ℓ₀ γ) = μ.real (ietTopSubinterval π₀ ℓ₀ γ) := by
    intro π₀ ℓ₀ hℓ₀ hinv₀ γ
    have hpre : ietInterval ℓ₀ ∩ ietMap π₀ ℓ₀ ⁻¹' ietBotSubinterval π₀ ℓ₀ γ =
        ietTopSubinterval π₀ ℓ₀ γ := by
      ext x; simp only [mem_inter_iff, mem_preimage]; refine ⟨fun ⟨hxJ, hTx⟩ ↦ ?_,
        fun hxγ ↦ ⟨ietTopSubinterval_subset_ietInterval π₀ hℓ₀.nonneg γ hxγ,
          ietMap_mem_ietBotSubinterval hℓ₀.nonneg hxγ⟩⟩
      rw [← iUnion_ietTopSubinterval π₀ hℓ₀.nonneg, mem_iUnion] at hxJ; rcases hxJ with ⟨δ, hxδ⟩
      obtain rfl : δ = γ := by
        by_contra hn; exact Set.disjoint_left.mp
          (pairwise_disjoint_ietBotSubinterval π₀ hℓ₀.nonneg hn)
          (ietMap_mem_ietBotSubinterval hℓ₀.nonneg hxδ) hTx
      exact hxδ
    simp only [Measure.real, ← hinv₀ _ (ietBotSubinterval_subset_ietInterval π₀ hℓ₀.nonneg γ)
      (measurableSet_ietBotSubinterval π₀ ℓ₀ γ), hpre]
  have htype0 : ∀ (π₀ : PermPair 𝒜), IsIrreduciblePermPair π₀ →
      ℓ (botRightLabel π₀) < ℓ (topRightLabel π₀) →
      (∀ γ, μ.real (ietBotSubinterval π₀ ℓ γ) = μ.real (ietTopSubinterval π₀ ℓ γ)) →
      (fun α ↦ μ.real (ietTopSubinterval π₀ ℓ α)) =
        (elemAddMat (topRightLabel π₀) (botRightLabel π₀)).map (Int.cast : ℤ → ℝ) *ᵥ
          (fun α ↦ μ.real (ietTopSubinterval (rvZeroPerm π₀) (rvZeroLen π₀ ℓ) α)) := by
    intro π₀ hπ₀ hgt hbt₀; ext α; rw [elemAddMat_mulVec]; by_cases hαa : α = topRightLabel π₀
    · subst hαa; simp only [↓reduceIte, ietTopSubinterval_rauzyTypeZero_topRightLabel,
        ietTopSubinterval_rauzyTypeZero_of_ne (hπ₀.topRightLabel_ne_botRightLabel hm).symm,
        ← hbt₀ (botRightLabel π₀)]
      have hsp : ietTopSubinterval π₀ ℓ (topRightLabel π₀) = Set.Ico
          (ietTotalLength ℓ - ℓ (topRightLabel π₀)) (ietTotalLength ℓ - ℓ (botRightLabel π₀)) ∪
          ietBotSubinterval π₀ ℓ (botRightLabel π₀) := by
        simp only [← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico, ietTopLeft_topRightLabel,
          ietTopRight_topRightLabel, ietTopLeft_swap_botRightLabel, ietTopRight_swap_botRightLabel]
        exact (Ico_union_Ico_eq_Ico (by linarith) (by linarith [hℓ (botRightLabel π₀)])).symm
      rw [hsp, measureReal_union _ (measurableSet_ietBotSubinterval π₀ ℓ _)]
      rw [← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico, ietTopLeft_swap_botRightLabel,
        Set.disjoint_left]
      exact fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    · simp [hαa, ietTopSubinterval_rauzyTypeZero_of_ne hαa]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 := htype0 π.swap hπ.swap (by simpa using hlt) fun γ ↦ (hbt π ℓ hℓ hinv γ).symm
    have htop_eq : (fun α ↦ μ.real (ietTopSubinterval π.swap ℓ α)) =
        fun α ↦ μ.real (ietTopSubinterval π ℓ α) := funext (hbt π ℓ hℓ hinv)
    have hbot'_eq : (fun α ↦ μ.real (ietTopSubinterval (rvZeroPerm π.swap) (rvZeroLen π.swap ℓ) α))
        = fun α ↦ μ.real (ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 α) := by
      ext γ; rw [← hbt _ _ (isPosLengthVec_rauzyVeechStep hℓ hne)
        (fun E hEs hEm ↦ ietMap_rauzyVeechStep_measure_preimage hπ hm hℓ hne hinv hEs hEm) γ,
        rauzyVeechStep_of_typeOne hlt]; rfl
    rw [rauzyVeechMatrix_of_typeOne hlt, ← htop_eq, h0, ← hbot'_eq]; rfl
  · rw [rauzyVeechMatrix_of_typeZero hgt, rauzyVeechStep_of_typeZero hgt]
    exact htype0 π hπ hgt (hbt π ℓ hℓ hinv)

end FirstReturn

end Dynamics
