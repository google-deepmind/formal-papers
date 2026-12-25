/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Set.Subsingleton
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Small facts about indices

Positions on a hole are counted modulo its length, and the paths of a prism are indexed by
`Fin 3`. This file collects the index arithmetic for both.

## Main results

* `fin3_pairs`: a property of pairs from `Fin 3` that holds for three pairs holds for all
* `succ_mod_eq`: the next position on a hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- To prove a symmetric statement for all pairs of distinct indices in `Fin 3`, it is enough to
prove it for the pairs `01`, `02` and `12`. -/
theorem fin3_pairs {motive : Fin 3 → Fin 3 → Prop}
    (hsymm : ∀ i j : Fin 3, motive i j → motive j i)
    (h01 : motive 0 1) (h02 : motive 0 2) (h12 : motive 1 2) :
    ∀ i j : Fin 3, i ≠ j → motive i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact hsymm _ _ h01
      | exact hsymm _ _ h02
      | exact hsymm _ _ h12

/-- For `i < n`, the cyclic successor `(i + 1) % n` is `0` if `i + 1 = n` and `i + 1` otherwise. -/
theorem succ_mod_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 = n then 0 else i + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Every index in `Fin 3` differs from two other indices. -/
theorem fin3_exists_others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

/-- If a property holds for two of three indices, then these are `0, 1` or `0, 2` or `1, 2`. -/
theorem fin3_cases_of_nontrivial {p : Fin 3 → Prop} (h : {i | p i}.Nontrivial) :
    p 0 ∧ p 1 ∨ p 0 ∧ p 2 ∨ p 1 ∧ p 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  exact fin3_pairs (motive := fun i j => p i → p j → p 0 ∧ p 1 ∨ p 0 ∧ p 2 ∨ p 1 ∧ p 2)
    (fun _ _ h hj hi => h hi hj) (fun h0 h1 => Or.inl ⟨h0, h1⟩)
    (fun h0 h2 => Or.inr (Or.inl ⟨h0, h2⟩)) (fun h1 h2 => Or.inr (Or.inr ⟨h1, h2⟩)) i j hij hi hj

end PaperLib.PerfectGraph
