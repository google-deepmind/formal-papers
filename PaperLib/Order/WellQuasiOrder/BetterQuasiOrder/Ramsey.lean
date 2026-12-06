/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Basic
import PaperLib.SetTheory.Descriptive.GalvinPrikry

/-!
# Clopen Ramsey theorem and closure properties of better-quasi-orders

We derive the Nash-Williams / Galvin–Prikry partition theorem for clopen (locally constant)
colourings of `PaperLib.Order.BQO.InfSeq` from the Galvin–Prikry theorem already in PaperLib
(`MeasurableSet.exists_infSubCube_subset_or_subset_compl`), and deduce the standard closure
properties of better-quasi-orders: finite reflexive relations are bqo, and bqo is closed under
disjoint sums and products.

## Main declarations

- `PaperLib.Order.BQO.clopen_ramsey`: every locally constant `Bool`-colouring of `InfSeq` is
  constant on `{X.trans w}` for some `w`.
- `PaperLib.Order.BQO.finite_ramsey`: the same for finitely many colours.
- `PaperLib.Order.BQO.isBQO_of_finite`, `PaperLib.Order.BQO.IsBQO.sum`,
  `PaperLib.Order.BQO.IsBQO.prod`: closure properties.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39.
- F. Galvin and K. Prikry, *Borel sets and Ramsey's theorem*, J. Symbolic Logic 38 (1973),
  193–198.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

namespace PaperLib.Order.BQO

variable {α : Type*} {β : Type*}

open _root_.Descriptive in
/-- Clopen Ramsey theorem (Nash-Williams; Galvin–Prikry for clopen sets): a locally constant
`Bool`-colouring of `InfSeq` is constant on all `X.trans w` for some `w`. This is the special
case of open sets of the Galvin–Prikry theorem
`MeasurableSet.exists_infSubCube_subset_or_subset_compl`, transported along
`PaperLib.Order.BQO.toInfSubNat`. -/
theorem clopen_ramsey (c : InfSeq → Bool) (hc : LocConst c) :
    ∃ w : InfSeq, ∃ b : Bool, ∀ X : InfSeq, c (X.trans w) = b := by
  let φ : InfSubNat → Bool := c ∘ ofInfSubNat
  have hcomp : φ ∘ toInfSubNat = c := by
    funext X
    simp [φ]
  have hopen : ∀ b, IsOpen (φ ⁻¹' {b}) :=
    (locConst_comp_toInfSubNat_iff φ).1 (hcomp ▸ hc)
  obtain ⟨Z, -, hZ⟩ :=
    (hopen true).measurableSet.exists_infSubCube_subset_or_subset_compl InfSubNat.univ
  have hsub : ∀ X : InfSeq, toInfSubNat (X.trans (ofInfSubNat Z)) ∈ infSubCube Z := by
    rintro X n ⟨k, rfl⟩
    exact Z.enum_mem (X k)
  have hval : ∀ X : InfSeq, φ (toInfSubNat (X.trans (ofInfSubNat Z))) =
      c (X.trans (ofInfSubNat Z)) := fun X ↦ congrFun hcomp _
  refine ⟨ofInfSubNat Z, ?_⟩
  rcases hZ with h | h
  · exact ⟨true, fun X ↦ (hval X).symm.trans (h (hsub X))⟩
  · refine ⟨false, fun X ↦ ?_⟩
    have h' : φ (toInfSubNat (X.trans (ofInfSubNat Z))) ≠ true := h (hsub X)
    rw [hval X] at h'
    simpa using h'

/-- Clopen Ramsey theorem with finitely many colours. -/
theorem finite_ramsey {β : Type*} [Finite β] (c : InfSeq → β) (hc : LocConst c) :
    ∃ w : InfSeq, ∃ b : β, ∀ X : InfSeq, c (X.trans w) = b := by
  classical
  have : Fintype β := Fintype.ofFinite β
  suffices H : ∀ S : Finset β, ∀ c : InfSeq → β, LocConst c → (∀ X, c X ∈ S) →
      ∃ w : InfSeq, ∃ b : β, ∀ X : InfSeq, c (X.trans w) = b from
    H Finset.univ c hc (fun _ ↦ Finset.mem_univ _)
  intro S
  induction S using Finset.induction_on with
  | empty => intro c _ hS; exact absurd (hS (RelEmbedding.refl _)) (Finset.notMem_empty _)
  | insert a S _ ih =>
    intro c hc hS
    obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X ↦ decide (c X = a)) (hc.comp (fun x ↦ decide (x = a)))
    cases b with
    | true => exact ⟨w, a, fun X ↦ of_decide_eq_true (hb X)⟩
    | false =>
      obtain ⟨w', b', hb'⟩ := ih (fun X ↦ c (X.trans w)) (hc.restrict w) fun X ↦ by
        have h1 := of_decide_eq_false (hb X)
        rcases Finset.mem_insert.mp (hS (X.trans w)) with h | h
        · exact absurd h h1
        · exact h
      exact ⟨w'.trans w, b', fun X ↦ hb' X⟩

/-- Finite reflexive relations are bqo. -/
theorem isBQO_of_finite [Finite α] (r : α → α → Prop) [Std.Refl r] : IsBQO r := by
  intro f hf
  obtain ⟨w, b, hb⟩ := finite_ramsey f hf
  refine ⟨w, ?_⟩
  have h1 : f w = b := hb (RelEmbedding.refl _)
  have h2 : f (shift w) = b := hb (shift (RelEmbedding.refl _))
  rw [h1, h2]
  exact refl_of r b

/-- Disjoint sums of bqo relations are bqo. -/
theorem IsBQO.sum {r : α → α → Prop} {s : β → β → Prop} (hr : IsBQO r) (hs : IsBQO s) :
    IsBQO (Sum.LiftRel r s) := by
  intro f hf
  obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X ↦ (f X).isLeft) (hf.comp Sum.isLeft)
  cases b with
  | true =>
    obtain ⟨a0, ha0⟩ : ∃ a0, f ((RelEmbedding.refl _).trans w) = Sum.inl a0 :=
      Sum.isLeft_iff.mp (hb _)
    have hval : ∀ X : InfSeq,
        f (X.trans w) = Sum.inl (Sum.elim id (fun _ ↦ a0) (f (X.trans w))) := by
      intro X
      obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp (hb X)
      rw [ha]; rfl
    obtain ⟨X, hX⟩ := hr (fun X : InfSeq ↦ Sum.elim id (fun _ ↦ a0) (f (X.trans w)))
      ((hf.restrict w).comp _)
    refine ⟨X.trans w, ?_⟩
    rw [hval X, shift_trans, hval (shift X)]
    exact Sum.LiftRel.inl hX
  | false =>
    obtain ⟨b0, hb0⟩ : ∃ b0, f ((RelEmbedding.refl _).trans w) = Sum.inr b0 :=
      Sum.isRight_iff.mp (by simpa using hb ((RelEmbedding.refl _)))
    have hval : ∀ X : InfSeq,
        f (X.trans w) = Sum.inr (Sum.elim (fun _ ↦ b0) id (f (X.trans w))) := by
      intro X
      obtain ⟨a, ha⟩ := Sum.isRight_iff.mp (by simpa using hb X)
      rw [ha]; rfl
    obtain ⟨X, hX⟩ := hs (fun X : InfSeq ↦ Sum.elim (fun _ ↦ b0) id (f (X.trans w)))
      ((hf.restrict w).comp _)
    refine ⟨X.trans w, ?_⟩
    rw [hval X, shift_trans, hval (shift X)]
    exact Sum.LiftRel.inr hX

/-- Products of bqo relations are bqo. -/
theorem IsBQO.prod {r : α → α → Prop} {s : β → β → Prop} (hr : IsBQO r) (hs : IsBQO s) :
    IsBQO (fun p q : α × β ↦ r p.1 q.1 ∧ s p.2 q.2) := by
  classical
  intro f hf
  obtain ⟨w, b, hb⟩ := clopen_ramsey (fun X ↦ decide (r (f X).1 (f (shift X)).1))
    ((hf.prod hf.shift).comp (fun p : (α × β) × (α × β) ↦ decide (r p.1.1 p.2.1)))
  cases b with
  | false =>
    obtain ⟨X, hX⟩ := hr (fun X : InfSeq ↦ (f (X.trans w)).1) ((hf.restrict w).comp _)
    exact absurd hX (of_decide_eq_false (hb X))
  | true =>
    obtain ⟨X, hX⟩ := hs (fun X : InfSeq ↦ (f (X.trans w)).2) ((hf.restrict w).comp _)
    exact ⟨X.trans w, of_decide_eq_true (hb X), hX⟩

/-- Disjoint sums of bqo preorders are bqo. -/
theorem BetterQuasiOrderedLE.sum [Preorder α] [Preorder β] (h₁ : BetterQuasiOrderedLE α)
    (h₂ : BetterQuasiOrderedLE β) : BetterQuasiOrderedLE (α ⊕ β) :=
  (IsBQO.sum h₁ h₂).mono fun _ _ h ↦ Sum.le_def.mpr h

/-- Products of bqo preorders are bqo. -/
theorem BetterQuasiOrderedLE.prod [Preorder α] [Preorder β] (h₁ : BetterQuasiOrderedLE α)
    (h₂ : BetterQuasiOrderedLE β) : BetterQuasiOrderedLE (α × β) :=
  (IsBQO.prod h₁ h₂).mono fun _ _ h ↦ Prod.mk_le_mk.mpr h

end PaperLib.Order.BQO
