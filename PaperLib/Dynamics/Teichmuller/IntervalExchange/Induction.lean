module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Basic

/-!
# One-Step Rauzy–Veech Induction and Symplectic Congruence

Formalizes one-step Rauzy–Veech induction (`rauzyVeechStep`) and its elementary transition matrix
`rauzyVeechMatrix` on combinatorial permutation pairs and positive length vectors, establishing
swap symmetry, positivity and length transition (`B(π, λ) λ' = λ`), unit determinant, total-length
contraction, preservation of irreducibility, and symplectic congruence `Bᵀ Ω^π B = Ω^{π'}`.

## Main declarations

* `Dynamics.rvZeroPerm`, `Dynamics.rvZeroLen`, `Dynamics.rauzyVeechStep`,
  `Dynamics.rauzyVeechStep_swap`: Type-0 and `swap`-conjugate Type-1 Rauzy–Veech step.
* `Dynamics.rauzyVeechMatrix`, `Dynamics.rauzyVeechMatrix_swap`,
  `Dynamics.det_rauzyVeechMatrix_of_decidableEq`, `Dynamics.det_rauzyVeechMatrix`:
  elementary `SL(ℤ^𝒜)` transition matrix `B(π, λ)`.
* `Dynamics.isPosLengthVec_rauzyVeechStep`, `Dynamics.rauzyVeechMatrix_mulVec_lengths`,
  `Dynamics.ietTotalLength_rauzyVeechStep`: length positivity, linear transition, and contraction.
* `Dynamics.isIrreduciblePermPair_rvZeroPerm`, `Dynamics.isIrreduciblePermPair_rauzyVeechStep`,
  `Dynamics.transpose_rauzyVeechMatrix_mul_ietIntersectionMatrix`: irreducibility preservation and
  symplectic congruence `B(π, λ)ᵀ Ω^π B(π, λ) = Ω^{π'}`.

## References

* Przemysław Berk, Frank Trujillo, *Rigidity for piece-wise smooth circle maps and certain
  GIETs*, arXiv:2210.14886 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Dynamics

section RauzyVeech
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
/-- Type-0 combinatorial update `π' = (π_t, rvCycle(π_b(α_t)) ∘ π_b)` of a permutation pair. -/
def rvZeroPerm (π : PermPair 𝒜) : PermPair 𝒜 :=
  ⟨π.top, π.bot.trans (rvCycle (π.bot (topRightLabel π)))⟩

/-- Definitional formula for `Dynamics.rvZeroPerm`. -/
lemma rvZeroPerm_def (π : PermPair 𝒜) :
    rvZeroPerm π = ⟨π.top, π.bot.trans (rvCycle (π.bot (topRightLabel π)))⟩ := rfl

/-- Type-0 Rauzy–Veech induction leaves the top bijection unchanged. -/
@[simp, grind =] lemma rvZeroPerm_top (π : PermPair 𝒜) :
    (rvZeroPerm π).top = π.top := rfl

/-- Evaluation of the updated bottom bijection `(rvZeroPerm π).bot` on a label `α`. -/
@[simp, grind =] lemma rvZeroPerm_bot_apply (π : PermPair 𝒜) (α : 𝒜) :
    (rvZeroPerm π).bot α = rvCycle (π.bot (topRightLabel π)) (π.bot α) := rfl

/-- Type-0 length update `λ'_{α_t} = λ_{α_t} - λ_{α_b}`, `λ'_β = λ_β` (`β ≠ α_t`). -/
noncomputable def rvZeroLen (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : 𝒜 → ℝ :=
  let := Classical.typeDecidableEq 𝒜
  Function.update ℓ (topRightLabel π) (ℓ (topRightLabel π) - ℓ (botRightLabel π))

/-- Definitional formula for `Dynamics.rvZeroLen`. -/
lemma rvZeroLen_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : rvZeroLen π ℓ =
    (let := Classical.typeDecidableEq 𝒜
     Function.update ℓ (topRightLabel π) (ℓ (topRightLabel π) - ℓ (botRightLabel π))) := rfl

/-- Value of `rvZeroLen π ℓ` at the rightmost top label `topRightLabel π`. -/
@[simp, grind =] lemma rvZeroLen_topRightLabel (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvZeroLen π ℓ (topRightLabel π) = ℓ (topRightLabel π) - ℓ (botRightLabel π) := by
  simp [rvZeroLen]

/-- Value of `rvZeroLen π ℓ` at any label other than `topRightLabel π`. -/
lemma rvZeroLen_of_ne (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {α : 𝒜} (hα : α ≠ topRightLabel π) :
    rvZeroLen π ℓ α = ℓ α := by simp [rvZeroLen, hα]

/-- One step `ℛ(π, λ) = (π', λ')` of Rauzy–Veech induction (Type 0 or `swap`-conjugate Type 1). -/
noncomputable def rauzyVeechStep (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : PermPair 𝒜 × (𝒜 → ℝ) :=
  let := Classical.propDecidable
  if ℓ (botRightLabel π) < ℓ (topRightLabel π) then (rvZeroPerm π, rvZeroLen π ℓ)
  else ((rvZeroPerm π.swap).swap, rvZeroLen π.swap ℓ)

/-- Definitional formula for `Dynamics.rauzyVeechStep`. -/
lemma rauzyVeechStep_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : rauzyVeechStep π ℓ =
    (let := Classical.propDecidable; if ℓ (botRightLabel π) < ℓ (topRightLabel π) then
       (rvZeroPerm π, rvZeroLen π ℓ) else ((rvZeroPerm π.swap).swap, rvZeroLen π.swap ℓ)) := rfl

/-- Evaluation of `rauzyVeechStep π ℓ` in the Type-0 case
`ℓ (botRightLabel π) < ℓ (topRightLabel π)`. -/
lemma rauzyVeechStep_of_typeZero {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (botRightLabel π) < ℓ (topRightLabel π)) :
    rauzyVeechStep π ℓ = (rvZeroPerm π, rvZeroLen π ℓ) := by
  rw [rauzyVeechStep_def]; dsimp only; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

/-- Evaluation of `rauzyVeechStep π ℓ` in the Type-1 case
`ℓ (topRightLabel π) < ℓ (botRightLabel π)`. -/
lemma rauzyVeechStep_of_typeOne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (topRightLabel π) < ℓ (botRightLabel π)) :
    rauzyVeechStep π ℓ = ((rvZeroPerm π.swap).swap, rvZeroLen π.swap ℓ) := by
  rw [rauzyVeechStep_def]; dsimp only; exact ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h.le hc).elim

/-- Swap symmetry of `rauzyVeechStep` when `λ_{α_t} ≠ λ_{α_b}`. -/
theorem rauzyVeechStep_swap {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    rauzyVeechStep π.swap ℓ = ((rauzyVeechStep π ℓ).1.swap, (rauzyVeechStep π ℓ).2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechStep_of_typeZero (by simpa using hlt), rauzyVeechStep_of_typeOne hlt]; simp
  · rw [rauzyVeechStep_of_typeOne (by simpa using hgt), rauzyVeechStep_of_typeZero hgt]; simp

/-- Rauzy–Veech elementary transition matrix `B(π, λ) ∈ SL(ℤ^𝒜)` (`I + E_{α_t, α_b}` or Type 1). -/
noncomputable def rauzyVeechMatrix (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : Matrix 𝒜 𝒜 ℤ :=
  let := Classical.propDecidable
  if ℓ (botRightLabel π) < ℓ (topRightLabel π) then elemAddMat (topRightLabel π) (botRightLabel π)
  else elemAddMat (botRightLabel π) (topRightLabel π)

/-- Definitional formula for `Dynamics.rauzyVeechMatrix`. -/
lemma rauzyVeechMatrix_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : rauzyVeechMatrix π ℓ =
    (let := Classical.propDecidable; if ℓ (botRightLabel π) < ℓ (topRightLabel π) then
       elemAddMat (topRightLabel π) (botRightLabel π)
     else elemAddMat (botRightLabel π) (topRightLabel π)) := rfl

/-- Evaluation of `rauzyVeechMatrix π ℓ` in the Type-0 case
`ℓ (botRightLabel π) < ℓ (topRightLabel π)`. -/
lemma rauzyVeechMatrix_of_typeZero {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (botRightLabel π) < ℓ (topRightLabel π)) :
    rauzyVeechMatrix π ℓ = elemAddMat (topRightLabel π) (botRightLabel π) := by
  rw [rauzyVeechMatrix_def]; dsimp only; exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim

/-- Evaluation of `rauzyVeechMatrix π ℓ` in the Type-1 case
`ℓ (topRightLabel π) < ℓ (botRightLabel π)`. -/
lemma rauzyVeechMatrix_of_typeOne {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (h : ℓ (topRightLabel π) < ℓ (botRightLabel π)) :
    rauzyVeechMatrix π ℓ = elemAddMat (botRightLabel π) (topRightLabel π) := by
  rw [rauzyVeechMatrix_def]; dsimp only
  exact ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h.le hc).elim

/-- Swap invariance of `rauzyVeechMatrix` when `λ_{α_t} ≠ λ_{α_b}`. -/
theorem rauzyVeechMatrix_swap {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    rauzyVeechMatrix π.swap ℓ = rauzyVeechMatrix π ℓ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechMatrix_of_typeZero (by simpa using hlt), rauzyVeechMatrix_of_typeOne hlt]; rfl
  · rw [rauzyVeechMatrix_of_typeOne (by simpa using hgt), rauzyVeechMatrix_of_typeZero hgt]; rfl

/-- Every entry of the Rauzy–Veech transition matrix `rauzyVeechMatrix π ℓ` is nonnegative. -/
lemma rauzyVeechMatrix_entry_nonneg (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α β : 𝒜) :
    0 ≤ rauzyVeechMatrix π ℓ α β := by
  rw [rauzyVeechMatrix_def]; dsimp only
  split_ifs <;> simp only [elemAddMat_apply] <;> split_ifs <;> omega

/-- Every diagonal entry of `rauzyVeechMatrix π ℓ` equals `1` for irreducible `π` with `2 ≤ |𝒜|`. -/
lemma rauzyVeechMatrix_diag_eq_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : rauzyVeechMatrix π ℓ α α = 1 := by
  classical
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  rw [rauzyVeechMatrix_def]; dsimp only; split_ifs <;> rw [elemAddMat_apply]
  · simp [show ¬ (α = topRightLabel π ∧ α = botRightLabel π) from fun h ↦ hne (h.1 ▸ h.2)]
  · simp [show ¬ (α = botRightLabel π ∧ α = topRightLabel π) from fun h ↦ hne (h.2 ▸ h.1)]

/-- Positivity of the updated length vector `λ'` under a Rauzy–Veech step. -/
theorem isPosLengthVec_rauzyVeechStep {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    IsPosLengthVec (rauzyVeechStep π ℓ).2 := by
  have haux : ∀ π₀ : PermPair 𝒜, ℓ (botRightLabel π₀) < ℓ (topRightLabel π₀) →
      IsPosLengthVec (rvZeroLen π₀ ℓ) := fun π₀ hgt α ↦ by
    by_cases hα : α = topRightLabel π₀
    · rw [hα, rvZeroLen_topRightLabel]; linarith
    · rw [rvZeroLen_of_ne π₀ ℓ hα]; exact hℓ α
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechStep_of_typeOne hlt]; exact haux π.swap (by simpa using hlt)
  · rw [rauzyVeechStep_of_typeZero hgt]; exact haux π hgt

/-- Length transition identity `B(π, λ) λ' = λ`. -/
theorem rauzyVeechMatrix_mulVec_lengths {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    (rauzyVeechMatrix π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ (rauzyVeechStep π ℓ).2 = ℓ := by
  have haux : ∀ π₀ : PermPair 𝒜, IsIrreduciblePermPair π₀ →
      ℓ (botRightLabel π₀) < ℓ (topRightLabel π₀) →
      (rauzyVeechMatrix π₀ ℓ).map (Int.cast : ℤ → ℝ) *ᵥ (rauzyVeechStep π₀ ℓ).2 = ℓ := by
    intro π₀ hπ₀ hgt; classical
    rw [rauzyVeechMatrix_of_typeZero hgt, rauzyVeechStep_of_typeZero hgt]; ext α
    rw [elemAddMat_mulVec]; dsimp only; by_cases hα : α = topRightLabel π₀
    · subst hα; simp [rvZeroLen_of_ne π₀ ℓ (hπ₀.topRightLabel_ne_botRightLabel hm).symm]
    · simp [hα, rvZeroLen_of_ne π₀ ℓ hα]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq := haux π.swap hπ.swap (by simpa using hlt)
    rwa [rauzyVeechMatrix_swap hne, rauzyVeechStep_swap hne] at heq
  · exact haux π hπ hgt

/-- Version of `det_rauzyVeechMatrix` when `[DecidableEq 𝒜]` is in scope. -/
@[simp, grind =] theorem det_rauzyVeechMatrix_of_decidableEq [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) :
    (rauzyVeechMatrix π ℓ).det = 1 := by
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  rw [rauzyVeechMatrix_def]; dsimp only; split_ifs
  · rw [elemAddMat_eq_transvection]; exact Matrix.det_transvection_of_ne _ _ hne 1
  · rw [elemAddMat_eq_transvection]; exact Matrix.det_transvection_of_ne _ _ hne.symm 1

/-- `det B(π, λ) = 1` for an irreducible permutation pair `π` when `2 ≤ Fintype.card 𝒜`. -/
theorem det_rauzyVeechMatrix {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) :
    (let := Classical.typeDecidableEq 𝒜; (rauzyVeechMatrix π ℓ).det) = 1 := by
  classical exact det_rauzyVeechMatrix_of_decidableEq hπ hm ℓ

/-- Total length contraction `|λ'| = |λ| - min(λ_{α_t}, λ_{α_b})`. -/
theorem ietTotalLength_rauzyVeechStep {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    ietTotalLength (rauzyVeechStep π ℓ).2 =
      ietTotalLength ℓ - min (ℓ (topRightLabel π)) (ℓ (botRightLabel π)) := by
  classical
  have haux : ∀ π₀ : PermPair 𝒜,
      ietTotalLength (rvZeroLen π₀ ℓ) = ietTotalLength ℓ - ℓ (botRightLabel π₀) := fun π₀ ↦ by
    have h1 := Finset.add_sum_erase .univ (rvZeroLen π₀ ℓ) (Finset.mem_univ (topRightLabel π₀))
    have h2 := Finset.add_sum_erase .univ ℓ (Finset.mem_univ (topRightLabel π₀))
    rw [ietTotalLength_apply, ← h1, Finset.sum_congr rfl fun x hx ↦
      rvZeroLen_of_ne π₀ ℓ (Finset.ne_of_mem_erase hx), rvZeroLen_topRightLabel,
      ietTotalLength_apply, ← h2]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechStep_of_typeOne hlt, haux π.swap, min_eq_left hlt.le]; rfl
  · rw [rauzyVeechStep_of_typeZero hgt, haux π, min_eq_right hgt.le]

/-- Type-0 Rauzy–Veech induction preserves irreducibility of combinatorial permutation pairs. -/
theorem isIrreduciblePermPair_rvZeroPerm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) : IsIrreduciblePermPair (rvZeroPerm π) := by
  rw [isIrreduciblePermPair_iff]; intro r hr1 hrm hS
  have hkm := bot_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm)
  have ha_not : topRightLabel π ∉ {α : 𝒜 | ((rvZeroPerm π).top α : ℕ) < r} := by
    simp only [Set.mem_ofPred_eq, rvZeroPerm_top, coe_top_topRightLabel]; omega
  have ha_nb : ¬ ((rvZeroPerm π).bot (topRightLabel π) : ℕ) < r := fun hlt ↦ ha_not (hS.symm ▸ hlt)
  have hka : ((rvZeroPerm π).bot (topRightLabel π) : ℕ) = (π.bot (topRightLabel π) : ℕ) := by
    rw [rvZeroPerm_bot_apply]; exact coe_rvCycle_of_le le_rfl
  refine isIrreduciblePermPair_iff.mp hπ r hr1 hrm ?_
  rw [show {α : 𝒜 | (π.top α : ℕ) < r} = {α : 𝒜 | ((rvZeroPerm π).top α : ℕ) < r} from rfl, hS]
  ext α; simp only [Set.mem_ofPred_eq, rvZeroPerm_bot_apply]
  by_cases hle : (π.bot α : ℕ) ≤ (π.bot (topRightLabel π) : ℕ)
  · rw [coe_rvCycle_of_le hle]
  · by_cases hltm : (π.bot α : ℕ) + 1 < Fintype.card 𝒜
    · rw [coe_rvCycle_of_gt_of_lt (by omega) hltm]; omega
    · rw [coe_rvCycle_last (by omega) (by have := (π.bot α).isLt; omega)]; omega

/-- Irreducibility of `(rauzyVeechStep π ℓ).1`. -/
theorem isIrreduciblePermPair_rauzyVeechStep {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    IsIrreduciblePermPair (rauzyVeechStep π ℓ).1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechStep_of_typeOne hlt]; exact (isIrreduciblePermPair_rvZeroPerm hπ.swap hm).swap
  · rw [rauzyVeechStep_of_typeZero hgt]; exact isIrreduciblePermPair_rvZeroPerm hπ hm

private lemma top_lt_topRight {π : PermPair 𝒜} {α : 𝒜} (h : α ≠ topRightLabel π) :
    π.top α < π.top (topRightLabel π) := by
  rw [Fin.lt_def, coe_top_topRightLabel]; exact top_lt_card_sub_one_iff.mpr h

private lemma bot_lt_botRight {π : PermPair 𝒜} {α : 𝒜} (h : α ≠ botRightLabel π) :
    π.bot α < π.bot (botRightLabel π) := by
  rw [Fin.lt_def, coe_bot_botRightLabel]; exact bot_lt_card_sub_one_iff.mpr h

private lemma rvZeroPerm_bot_botRightLabel {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ((rvZeroPerm π).bot (botRightLabel π) : ℕ) = (π.bot (topRightLabel π) : ℕ) + 1 := by
  have := bot_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm)
  rw [rvZeroPerm_bot_apply]; exact coe_rvCycle_last (by omega) (coe_bot_botRightLabel π)

private lemma rvZeroPerm_bot_lt_iff_of_ne {π : PermPair 𝒜} {γ δ : 𝒜}
    (hγb : γ ≠ botRightLabel π) (hδb : δ ≠ botRightLabel π) :
    (rvZeroPerm π).bot γ < (rvZeroPerm π).bot δ ↔ π.bot γ < π.bot δ := by
  have hγ := bot_lt_card_sub_one_iff.mpr hγb; have hδ := bot_lt_card_sub_one_iff.mpr hδb
  simp only [Fin.lt_def, rvZeroPerm_bot_apply]
  by_cases h1 : (π.bot γ : ℕ) ≤ (π.bot (topRightLabel π) : ℕ) <;>
    by_cases h2 : (π.bot δ : ℕ) ≤ (π.bot (topRightLabel π) : ℕ)
  · rw [coe_rvCycle_of_le h1, coe_rvCycle_of_le h2]
  · rw [coe_rvCycle_of_le h1, coe_rvCycle_of_gt_of_lt (by omega) (by omega)]; omega
  · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega), coe_rvCycle_of_le h2]; omega
  · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega),
      coe_rvCycle_of_gt_of_lt (by omega) (by omega)]; omega

private lemma rvZeroPerm_bot_botRightLabel_lt_iff {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {δ : 𝒜} (hδb : δ ≠ botRightLabel π) :
    (rvZeroPerm π).bot (botRightLabel π) < (rvZeroPerm π).bot δ ↔
      π.bot (topRightLabel π) < π.bot δ := by
  have hδ := bot_lt_card_sub_one_iff.mpr hδb
  rw [Fin.lt_def, Fin.lt_def, rvZeroPerm_bot_botRightLabel hπ hm, rvZeroPerm_bot_apply]
  by_cases h2 : (π.bot δ : ℕ) ≤ (π.bot (topRightLabel π) : ℕ)
  · rw [coe_rvCycle_of_le h2]; omega
  · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega)]; omega

private lemma rvZeroPerm_bot_lt_botRightLabel_iff {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {δ : 𝒜} (hδb : δ ≠ botRightLabel π) :
    (rvZeroPerm π).bot δ < (rvZeroPerm π).bot (botRightLabel π) ↔
      π.bot δ ≤ π.bot (topRightLabel π) := by
  have hiff := rvZeroPerm_bot_botRightLabel_lt_iff hπ hm hδb
  have hne : (rvZeroPerm π).bot δ ≠ (rvZeroPerm π).bot (botRightLabel π) :=
    fun h ↦ hδb ((rvZeroPerm π).bot.injective h)
  exact ⟨fun h ↦ not_lt.mp (fun hc ↦ not_lt.mpr h.le (hiff.mpr hc)),
    fun h ↦ lt_of_le_of_ne (not_lt.mp fun hc ↦ not_lt.mpr h (hiff.mp hc)) hne⟩

private lemma symplectic_congruence_typeZero {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    (elemAddMat (topRightLabel π) (botRightLabel π))ᵀ * ietIntersectionMatrix π *
        elemAddMat (topRightLabel π) (botRightLabel π) = ietIntersectionMatrix (rvZeroPerm π) := by
  classical
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hB : ∀ γ δ : 𝒜, ((elemAddMat (topRightLabel π) (botRightLabel π))ᵀ *
      ietIntersectionMatrix π * elemAddMat (topRightLabel π) (botRightLabel π)) γ δ =
        ietIntersectionMatrix π γ δ +
          (if γ = botRightLabel π then ietIntersectionMatrix π (topRightLabel π) δ else 0) +
          (if δ = botRightLabel π then ietIntersectionMatrix π γ (topRightLabel π) else 0) := by
    have htr : (Matrix.transvection (topRightLabel π) (botRightLabel π) (1 : ℤ))ᵀ =
        Matrix.transvection (botRightLabel π) (topRightLabel π) 1 := by
      ext u v; simp only [Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]; congr 1 <;> split_ifs <;> simp_all
    have hm1 : ∀ u v : 𝒜, (Matrix.transvection (botRightLabel π) (topRightLabel π) (1 : ℤ) *
        ietIntersectionMatrix π) u v = ietIntersectionMatrix π u v +
          (if u = botRightLabel π then ietIntersectionMatrix π (topRightLabel π) v else 0) := by
      intro u v; by_cases hu : u = botRightLabel π
      · subst hu; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hu, hu]
    intro γ δ; rw [elemAddMat_eq_transvection, htr]
    by_cases hδ : δ = botRightLabel π
    · subst hδ; rw [Matrix.mul_transvection_apply_same, hm1 γ, hm1 γ]
      by_cases hγ : γ = botRightLabel π <;> simp [hγ]
    · simp [Matrix.mul_transvection_apply_of_ne _ _ _ _ hδ, hm1 γ, hδ]
  have hrow_b : ∀ δ : 𝒜, ((elemAddMat (topRightLabel π) (botRightLabel π))ᵀ *
      ietIntersectionMatrix π * elemAddMat (topRightLabel π) (botRightLabel π))
        (botRightLabel π) δ = ietIntersectionMatrix (rvZeroPerm π) (botRightLabel π) δ := by
    intro δ; by_cases hδb : δ = botRightLabel π
    · subst hδb; rw [hB]; simp only [↓reduceIte, ietIntersectionMatrix_diag, zero_add]
      have hba := congrArg (· (topRightLabel π) (botRightLabel π))
        (ietIntersectionMatrix_transpose π)
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hba; omega
    · rw [hB, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_right_iff.mpr fun h ↦ (hδb h).elim, add_zero]
      by_cases hδa : δ = topRightLabel π
      · subst hδa; rw [ietIntersectionMatrix_diag, add_zero]
        have htop_ba := top_lt_topRight hab.symm; have hbot_ab := bot_lt_botRight hab
        have hbot'_ab := (rvZeroPerm_bot_lt_botRightLabel_iff hπ hm hab).mpr le_rfl
        rw [ietIntersectionMatrix_apply, ietIntersectionMatrix_apply, rvZeroPerm_top]
        simp only [htop_ba, not_lt.mpr htop_ba.le, hbot_ab, hbot'_ab, and_self, false_and,
          ↓reduceIte]
      · have htop_δa := top_lt_topRight hδa; have hbot_δb := bot_lt_botRight hδb
        simp only [ietIntersectionMatrix_apply, rvZeroPerm_top,
          rvZeroPerm_bot_botRightLabel_lt_iff hπ hm hδb,
          rvZeroPerm_bot_lt_botRightLabel_iff hπ hm hδb]
        rcases lt_or_gt_of_ne (fun h ↦ hδb (π.top.injective h).symm) with ht | ht <;>
          rcases lt_or_gt_of_ne (fun h ↦ hδa (π.bot.injective h).symm) with hb | hb <;>
          simp [ht, not_lt.mpr ht.le, hb, hb.le, not_lt.mpr hb.le, not_le.mpr hb,
            htop_δa, not_lt.mpr htop_δa.le, hbot_δb, not_lt.mpr hbot_δb.le]
  ext γ δ; by_cases hγb : γ = botRightLabel π
  · subst hγb; exact hrow_b δ
  · by_cases hδb : δ = botRightLabel π
    · subst hδb; let M := elemAddMat (topRightLabel π) (botRightLabel π)
      have htr : (Mᵀ * ietIntersectionMatrix π * M)ᵀ = -(Mᵀ * ietIntersectionMatrix π * M) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ietIntersectionMatrix_transpose]; simp [Matrix.mul_assoc]
      have hs1 := congrArg (· (botRightLabel π) γ) htr
      have hs2 := congrArg (· (botRightLabel π) γ) (ietIntersectionMatrix_transpose (rvZeroPerm π))
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs1 hs2; rw [hs1, hs2, hrow_b γ]
    · rw [hB, ite_eq_right_iff.mpr fun h ↦ (hγb h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hδb h).elim, add_zero, add_zero]
      simp only [ietIntersectionMatrix_apply, rvZeroPerm_top,
        rvZeroPerm_bot_lt_iff_of_ne hγb hδb, rvZeroPerm_bot_lt_iff_of_ne hδb hγb]

/-- Symplectic congruence `B(π, λ)ᵀ Ω^π B(π, λ) = Ω^{π'}` under Rauzy–Veech induction. -/
theorem transpose_rauzyVeechMatrix_mul_ietIntersectionMatrix {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) :
    (rauzyVeechMatrix π ℓ)ᵀ * ietIntersectionMatrix π * rauzyVeechMatrix π ℓ =
      ietIntersectionMatrix (rauzyVeechStep π ℓ).1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← rauzyVeechMatrix_swap hne, rauzyVeechMatrix_of_typeZero (by simpa using hlt),
      rauzyVeechStep_of_typeOne hlt, ietIntersectionMatrix_swap]
    have h0 := symplectic_congruence_typeZero hπ.swap hm
    rw [ietIntersectionMatrix_swap] at h0
    simp only [Matrix.mul_neg, Matrix.neg_mul] at h0; exact neg_eq_iff_eq_neg.mp h0
  · rw [rauzyVeechMatrix_of_typeZero hgt, rauzyVeechStep_of_typeZero hgt]
    exact symplectic_congruence_typeZero hπ hm

end RauzyVeech

end Dynamics
