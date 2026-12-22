/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Data.EReal.Operations

import TauCeti.Data.EReal.Quantale

/-!
# Additive Quantale Residuation Calculus on `EReal`

This module develops the algebraic and complete-lattice calculus of additive quantale residuation
`AddQuantale.rightAddResiduation` and `AddQuantale.leftAddResiduation` on `EReal`.

## Main results

* `EReal.leftAddResiduation_eq_rightAddResiduation`, `EReal.leftAddResiduation_eq`: coincidence of
  left and right additive residuation on commutative `EReal` and explicit `if`-formula.
* `EReal.add_rightAddResiduation_le`, `EReal.le_rightAddResiduation_add`: counit and unit
  inequalities of the addition-residuation adjunction.
* `EReal.rightAddResiduation_zero_left`, `EReal.rightAddResiduation_coe_left`,
  `EReal.rightAddResiduation_top_left_of_ne_top`, `EReal.rightAddResiduation_self`: boundary and
  diagonal evaluations of `AddQuantale.rightAddResiduation`.
* `EReal.rightAddResiduation_add_coe_right`, `EReal.rightAddResiduation_sub_coe_right`,
  `EReal.rightAddResiduation_add_left`, `EReal.rightAddResiduation_left_comm`: real-shift laws in
  the second argument, iterated currying law, and left-argument commutativity.
* `EReal.rightAddResiduation_mono_right`, `EReal.rightAddResiduation_anti_left`,
  `EReal.rightAddResiduation_iSup_left`, `EReal.rightAddResiduation_sSup_left`,
  `EReal.rightAddResiduation_sSup_image_left`, `EReal.rightAddResiduation_iInf_right`,
  `EReal.rightAddResiduation_sInf_right`, `EReal.rightAddResiduation_sInf_image_right`: variance
  and complete-lattice interaction laws sending suprema on the left and infima on the right to
  infima (both bounded and image forms).

## References

* Morgan Ward and R. P. Dilworth, *Residuated Lattices*, in *The Dilworth Theorems: Selected Papers
  of Robert P. Dilworth*, Birkhäuser Boston, 1938, `doi:10.1007/978-1-4899-3558-8_32`.
* Nikolaos Galatos, Peter Jipsen, Tomasz Kowalski, and Hiroakira Ono, *Residuated Lattices: An
  Algebraic Glimpse at Substructural Logics*, Elsevier, 2007,
  `doi:10.1016/s0049-237x(07)x8002-9`.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley], 2nd ed.,
  Cambridge University Press, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`,
  MR1902334.
* Cailu Wang, Yuegang Tao, *A Note on Global Optimization for Max-Plus Linear Systems*,
  arXiv:2103.15271 (2021) (source licensed under CC BY 4.0).

## Tags

EReal, quantale, residuation, adjunction, complete lattice
-/

public section

namespace EReal

section AdjunctionAndFormula

/-- Left and right additive residuation coincide on `EReal` by commutativity of addition. -/
theorem leftAddResiduation_eq_rightAddResiduation (a c : EReal) :
    AddQuantale.leftAddResiduation a c = AddQuantale.rightAddResiduation a c := by
  apply eq_of_forall_le_iff
  intro b
  rw [AddQuantale.leftAddResiduation_le_iff_add_le,
    AddQuantale.rightAddResiduation_le_iff_add_le, add_comm]

/-- Explicit piecewise subtraction formula for left additive residuation on `EReal`. -/
theorem leftAddResiduation_eq (a c : EReal) :
    AddQuantale.leftAddResiduation a c = if c = ⊤ ∨ a = ⊥ then ⊤ else c - a := by
  rw [leftAddResiduation_eq_rightAddResiduation, rightAddResiduation_eq]

/-- Counit inequality `a + (a ⇨ᵣ c) ≤ c` for additive residuation on `EReal`. -/
theorem add_rightAddResiduation_le (a c : EReal) :
    a + AddQuantale.rightAddResiduation a c ≤ c :=
  AddQuantale.rightAddResiduation_le_iff_add_le.1 le_rfl

/-- Unit inequality `b ≤ a ⇨ᵣ (a + b)` for additive residuation on `EReal`. -/
theorem le_rightAddResiduation_add (a b : EReal) :
    b ≤ AddQuantale.rightAddResiduation a (a + b) :=
  AddQuantale.rightAddResiduation_le_iff_add_le.2 le_rfl

end AdjunctionAndFormula

section EvaluationsAndShifts

/-- Residuating by `0` on the left is the identity on `EReal`. -/
@[simp, grind =]
theorem rightAddResiduation_zero_left (c : EReal) :
    AddQuantale.rightAddResiduation (0 : EReal) c = c := by
  apply eq_of_forall_le_iff
  intro b
  rw [AddQuantale.rightAddResiduation_le_iff_add_le, zero_add]

/-- Residuating by a finite real number `r` on the left agrees unconditionally with `c - r`. -/
@[simp, grind =]
theorem rightAddResiduation_coe_left (r : ℝ) (c : EReal) :
    AddQuantale.rightAddResiduation (r : EReal) c = c - (r : EReal) := by
  simpa only [zero_add, rightAddResiduation_zero_left] using
    rightAddResiduation_add_coe (0 : EReal) c r

/-- Residuating a non-`⊤` target `c` by `⊤` on the left yields `⊥`. -/
@[simp]
theorem rightAddResiduation_top_left_of_ne_top {c : EReal} (hc : c ≠ ⊤) :
    AddQuantale.rightAddResiduation (⊤ : EReal) c = ⊥ := by
  rw [rightAddResiduation_eq, ite_eq_right (not_or.2 ⟨hc, top_ne_bot⟩), sub_top]

/-- Diagonal evaluation of additive residuation: `⊤` at `⊤` and `⊥`, and `0` at finite values. -/
@[simp]
theorem rightAddResiduation_self (a : EReal) :
    AddQuantale.rightAddResiduation a a = if a = ⊤ ∨ a = ⊥ then ⊤ else 0 := by
  rw [rightAddResiduation_eq]
  split_ifs with h
  · rfl
  · exact EReal.sub_self (not_or.1 h).1 (not_or.1 h).2

/-- Subtracting a finite real constant from the target shifts the residual by the same constant. -/
theorem rightAddResiduation_sub_coe_right (a c : EReal) (r : ℝ) :
    AddQuantale.rightAddResiduation a (c - (r : EReal)) =
      AddQuantale.rightAddResiduation a c - (r : EReal) := by
  apply eq_of_forall_le_iff
  intro b
  rw [AddQuantale.rightAddResiduation_le_iff_add_le,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    AddQuantale.rightAddResiduation_le_iff_add_le, add_assoc]

/-- Adding a finite real constant to the target shifts the residual by the same constant. -/
theorem rightAddResiduation_add_coe_right (a c : EReal) (r : ℝ) :
    AddQuantale.rightAddResiduation a (c + (r : EReal)) =
      AddQuantale.rightAddResiduation a c + (r : EReal) := by
  simpa only [sub_eq_add_neg, EReal.coe_neg, neg_neg] using
    rightAddResiduation_sub_coe_right a c (-r)

/-- Currying law `(a + b) ⇨ᵣ c = b ⇨ᵣ (a ⇨ᵣ c)` for additive residuation on `EReal`. -/
theorem rightAddResiduation_add_left (a b c : EReal) :
    AddQuantale.rightAddResiduation (a + b) c =
      AddQuantale.rightAddResiduation b (AddQuantale.rightAddResiduation a c) := by
  apply eq_of_forall_le_iff
  intro d
  rw [AddQuantale.rightAddResiduation_le_iff_add_le,
    AddQuantale.rightAddResiduation_le_iff_add_le,
    AddQuantale.rightAddResiduation_le_iff_add_le, add_assoc]

/-- Left-argument commutativity `a ⇨ᵣ (b ⇨ᵣ c) = b ⇨ᵣ (a ⇨ᵣ c)` for additive residuation on
`EReal`. -/
theorem rightAddResiduation_left_comm (a b c : EReal) :
    AddQuantale.rightAddResiduation a (AddQuantale.rightAddResiduation b c) =
      AddQuantale.rightAddResiduation b (AddQuantale.rightAddResiduation a c) := by
  rw [← rightAddResiduation_add_left, add_comm, rightAddResiduation_add_left]

end EvaluationsAndShifts

section OrderAndLatticeLaws

/-- Additive residuation on `EReal` is monotone in its right argument. -/
theorem rightAddResiduation_mono_right {a c₁ c₂ : EReal} (hc : c₁ ≤ c₂) :
    AddQuantale.rightAddResiduation a c₁ ≤ AddQuantale.rightAddResiduation a c₂ :=
  AddQuantale.rightAddResiduation_le_iff_add_le.2
    ((add_rightAddResiduation_le a c₁).trans hc)

/-- Additive residuation on `EReal` is antitone in its left argument. -/
theorem rightAddResiduation_anti_left {a₁ a₂ c : EReal} (ha : a₁ ≤ a₂) :
    AddQuantale.rightAddResiduation a₂ c ≤ AddQuantale.rightAddResiduation a₁ c :=
  AddQuantale.rightAddResiduation_le_iff_add_le.2
    ((add_le_add ha le_rfl).trans (add_rightAddResiduation_le a₂ c))

/-- Additive residuation on `EReal` turns arbitrary indexed suprema on the left into infima. -/
theorem rightAddResiduation_iSup_left {ι : Sort*} (f : ι → EReal) (c : EReal) :
    AddQuantale.rightAddResiduation (⨆ i, f i) c =
      ⨅ i, AddQuantale.rightAddResiduation (f i) c := by
  apply eq_of_forall_le_iff
  intro b
  rw [AddQuantale.rightAddResiduation_le_iff_add_le, iSup, sSup_add_distrib, iSup₂_le_iff,
    le_iInf_iff]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    AddQuantale.rightAddResiduation_le_iff_add_le]

/-- Additive residuation on `EReal` turns set suprema on the left into bounded infima. -/
theorem rightAddResiduation_sSup_left (s : Set EReal) (c : EReal) :
    AddQuantale.rightAddResiduation (sSup s) c =
      ⨅ a ∈ s, AddQuantale.rightAddResiduation a c := by
  simp only [sSup_eq_iSup, rightAddResiduation_iSup_left]

/-- Image-set form `(sSup s) ⇨ᵣ c = sInf ((· ⇨ᵣ c) '' s)` for additive residuation on `EReal`. -/
theorem rightAddResiduation_sSup_image_left (s : Set EReal) (c : EReal) :
    AddQuantale.rightAddResiduation (sSup s) c =
      sInf ((fun a ↦ AddQuantale.rightAddResiduation a c) '' s) := by
  rw [rightAddResiduation_sSup_left, sInf_image]

/-- Additive residuation on `EReal` preserves arbitrary indexed infima in its right argument. -/
theorem rightAddResiduation_iInf_right {ι : Sort*} (a : EReal) (f : ι → EReal) :
    AddQuantale.rightAddResiduation a (⨅ i, f i) =
      ⨅ i, AddQuantale.rightAddResiduation a (f i) := by
  apply eq_of_forall_le_iff
  intro b
  simp only [AddQuantale.rightAddResiduation_le_iff_add_le, le_iInf_iff]

/-- Additive residuation on `EReal` carries set infima on the right to bounded infima. -/
theorem rightAddResiduation_sInf_right (a : EReal) (s : Set EReal) :
    AddQuantale.rightAddResiduation a (sInf s) =
      ⨅ c ∈ s, AddQuantale.rightAddResiduation a c := by
  simp only [sInf_eq_iInf, rightAddResiduation_iInf_right]

/-- Image-set form `a ⇨ᵣ (sInf s) = sInf ((a ⇨ᵣ ·) '' s)` for additive residuation on `EReal`. -/
theorem rightAddResiduation_sInf_image_right (a : EReal) (s : Set EReal) :
    AddQuantale.rightAddResiduation a (sInf s) =
      sInf ((fun c ↦ AddQuantale.rightAddResiduation a c) '' s) := by
  rw [rightAddResiduation_sInf_right, sInf_image]

end OrderAndLatticeLaws

end EReal

end
