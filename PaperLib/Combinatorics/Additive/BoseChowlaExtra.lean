module

public import PaperLib.Combinatorics.Additive.BoseChowla

/-!
# Concrete Witnesses and Hypothesis Sharpness for Modular Bose–Chowla and $B_h$ Sets

This module re-exports the modular Bose–Chowla theorem and signed-sum avoidance bridges from
`PaperLib.Combinatorics.Additive.BoseChowla` and records concrete non-vacuity witnesses and
hypothesis-sharpness counterexamples in `ZMod 7` and `ℤ` for `2 ≤ k`, the $B_h[1]$ hypothesis,
zero membership `0 ∈ S`, and the cardinality bound `I.card ≤ h + 1`.

## Main declarations

* `ZMod.isAddSidonOfOrder_boseChowla_seven`, `ZMod.sum_signed_ne_zero_boseChowla_seven`,
  `ZMod.not_isAddSidonOfOrder_seven`, `ZMod.exists_sum_signed_eq_zero_not_sidon`,
  `ZMod.not_exists_boseChowla_finset_one`, `Int.exists_sum_signed_eq_zero_of_zero_notMem`,
  `Int.exists_sum_signed_eq_zero_of_card_eq_add_two`: concrete witnesses in `ZMod 7` and
  `ℤ`, and hypothesis-sharpness counterexamples for `2 ≤ k`, the $B_h[1]$ assumption, `0 ∈ S`,
  and `I.card ≤ h + 1`.

## References

* Avital Boruchovsky, Ohad Elishco, Ryan Gabrys, Anina Gruica, Itzhak Tamo, et al., *Making It
  to First: The Random Access Problem in DNA Storage*, arXiv:2501.12274 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Finset

namespace ZMod

section Witnesses

/-- Concrete Bose–Chowla $B_2[1]$ witness in `ZMod 7` (`q = 2, k = 3`): `{0, 1, 3}` is an
additive $B_2[1]$ set. -/
theorem isAddSidonOfOrder_boseChowla_seven :
    Set.IsAddSidonOfOrder ({0, 1, 3} : Set (ZMod 7)) 2 1 := by
  have h : Set.IsAddSidonOfOrder (({0, 1, 3} : Finset (ZMod 7)) : Set (ZMod 7)) 2 1 := by
    decide
  simpa using h

/-- Joint non-vacuity witness for `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: on the
Bose–Chowla $B_2[1]$ set `{0, 1, 3} ⊆ ZMod 7`, any `±1`-weighting with both signs has nonzero sum;
here `0 + 1 - 3 ≠ 0`. -/
theorem sum_signed_ne_zero_boseChowla_seven :
    ∑ x ∈ ({0, 1, 3} : Finset (ZMod 7)), (if x = 3 then (-1 : ℤ) else 1) • x ≠ 0 := by
  refine isAddSidonOfOrder_boseChowla_seven.sum_signed_ne_zero (by simp)
    (by simp) (by decide) (fun x ↦ if x = 3 then -1 else 1)
    (fun x _ ↦ by split_ifs <;> simp) ⟨1, by decide, by decide⟩ ⟨3, by decide, by decide⟩

/-- Concrete non-$B_2[1]$ witness in `ZMod 7`: `{0, 1, 2}` fails `Set.IsAddSidonOfOrder · 2 1`
(since `0 + 2 = 1 + 1`). -/
theorem not_isAddSidonOfOrder_seven :
    ¬ Set.IsAddSidonOfOrder ({0, 1, 2} : Set (ZMod 7)) 2 1 := by
  have h : ¬ Set.IsAddSidonOfOrder (({0, 1, 2} : Finset (ZMod 7)) : Set (ZMod 7)) 2 1 := by
    decide
  simpa using h

/-- Hypothesis sharpness for `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: on
`S = {0, 1, 2, 3} ⊆ ZMod 7` (which contains `0` but is not $B_2[1]$), the subset `I = {1, 2, 3}`
satisfies `I.card ≤ 2 + 1` and admits a nontrivial `±1`-signed sum `1 + 2 - 3 = 0`. -/
theorem exists_sum_signed_eq_zero_not_sidon :
    ∃ (S : Set (ZMod 7)) (I : Finset (ZMod 7)) (ε : ZMod 7 → ℤ),
      (0 : ZMod 7) ∈ S ∧ (I : Set (ZMod 7)) ⊆ S ∧ I.card ≤ 2 + 1 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 ∧ ¬ Set.IsAddSidonOfOrder S 2 1 := by
  let S : Finset (ZMod 7) := {0, 1, 2, 3}
  let I : Finset (ZMod 7) := {1, 2, 3}
  let ε : ZMod 7 → ℤ := fun x ↦ if x = 3 then -1 else 1
  refine ⟨(S : Set (ZMod 7)), I, ε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · simp [S, I]
  · decide
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · decide
  · decide

/-- Hypothesis sharpness for `2 ≤ k` in `FiniteField.exists_boseChowla_finset` and
`ZMod.exists_boseChowla_finset_of_isPrimePow`: for `k = 1` and every `q ≥ 2`, `ZMod (q ^ 1 - 1)`
has cardinality `q - 1 < q + 1`, so no subset of size `q + 1` can exist. -/
theorem not_exists_boseChowla_finset_one {q : ℕ} (hq : 2 ≤ q) :
    ¬ ∃ S : Finset (ZMod (q ^ 1 - 1)), S.card = q + 1 := by
  rintro ⟨S, hcard⟩
  have hne : NeZero (q ^ 1 - 1) := ⟨by simp; omega⟩
  have hle : S.card ≤ q - 1 := by
    calc
      S.card ≤ Fintype.card (ZMod (q ^ 1 - 1)) := Finset.card_le_univ S
      _ = q ^ 1 - 1 := ZMod.card (q ^ 1 - 1)
      _ = q - 1 := by rw [pow_one]
  omega

end Witnesses

end ZMod

namespace Int

section SharpnessWitnesses

/-- Hypothesis sharpness for `0 ∈ S` in `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: in `ℤ`, the
set `S = {1, 4, 5}` is an additive $B_2[1]$ set with `0 ∉ S`, yet `1 + 4 - 5 = 0`. -/
theorem exists_sum_signed_eq_zero_of_zero_notMem :
    ∃ (S : Set ℤ) (I : Finset ℤ) (ε : ℤ → ℤ),
      (0 : ℤ) ∉ S ∧ Set.IsAddSidonOfOrder S 2 1 ∧ (I : Set ℤ) ⊆ S ∧ I.card ≤ 2 + 1 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 := by
  let S : Finset ℤ := {1, 4, 5}
  let ε : ℤ → ℤ := fun x ↦ if x = 5 then -1 else 1
  refine ⟨(S : Set ℤ), S, ε, by decide, by decide, Set.Subset.rfl, by decide, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · decide

/-- Hypothesis sharpness for `I.card ≤ h + 1` in `Set.IsAddSidonOfOrder.sum_signed_ne_zero`: in
`ℤ`, `S = {0, 1, 3, 8, 12}` is an additive $B_2[1]$ set with `0 ∈ S`, yet `I = {1, 3, 8, 12}` of
cardinality `4 = 2 + 2` satisfies `1 + 3 + 8 - 12 = 0`. -/
theorem exists_sum_signed_eq_zero_of_card_eq_add_two :
    ∃ (S : Set ℤ) (I : Finset ℤ) (ε : ℤ → ℤ),
      (0 : ℤ) ∈ S ∧ Set.IsAddSidonOfOrder S 2 1 ∧ (I : Set ℤ) ⊆ S ∧ I.card = 2 + 2 ∧
      (∀ x ∈ I, ε x = 1 ∨ ε x = -1) ∧ (∃ x ∈ I, ε x = 1) ∧ (∃ y ∈ I, ε y = -1) ∧
      ∑ x ∈ I, ε x • x = 0 := by
  let S : Finset ℤ := {0, 1, 3, 8, 12}
  let I : Finset ℤ := {1, 3, 8, 12}
  let ε : ℤ → ℤ := fun x ↦ if x = 12 then -1 else 1
  refine ⟨(S : Set ℤ), I, ε, by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · simp [S, I]
  · intro x hx
    simp only [ε]
    split_ifs <;> simp
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨12, by decide, by decide⟩
  · decide

end SharpnessWitnesses

end Int
