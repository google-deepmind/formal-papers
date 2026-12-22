module

public import PaperLib.SetTheory.Game.Surreal

import Mathlib.Basic.Finite.Sum

/-!
# Ordinal Sums of Pre-Games, Equivalence Modulo Domination, and McKay's Theorem

This module develops Conway's ordinal sum operation on combinatorial pre-games, proves the Colon
Principle and closure of shortness and numericity, lifts ordinal sums to `SetTheory.Game` and
`SetTheory.Surreal`, and develops equivalence modulo domination (`EquivModDom`), Clow's congruence
theorem, and McKay's canonical-base theorem:

1. **Ordinal sums and iterated list ordinal sums**: recursive definition
   `SetTheory.PGame.ordinalSum` on the subordinate pre-game together with disjoint-union move
   equivalences and the finite list fold `SetTheory.PGame.listOrdinalSum`.
2. **Structural relabellings**: canonical `Relabelling`s for right/left `0` identities,
   associativity, negation distributivity, and congruence, plus Conway-equivalence corollaries.
3. **Colon Principle and Strict Colon Principle**: preservation and reflection of `≤`, `LF`, `<`,
   `Equiv`, and `Fuzzy` in the subordinate argument of `ordinalSum`.
4. **Closure under `IsShort` and `IsNumeric` and quotient lifts**: exact `iff` closure
   characterizations for `IsShort` and `IsNumeric` under `ordinalSum` and `listOrdinalSum`, and
   order embeddings `Game.ordinalSumOrderEmbedding` and `Surreal.ordinalSumOrderEmbedding`.
5. **Equivalence modulo domination, Clow's theorem, and McKay's theorem**: `EquivModDom` defined
   via second-player winning responses in the opposite summand of `g + -h`, option-domination
   characterization `equivModDom_iff`, dominated-option elimination, Clow's congruence theorem in
   both arguments of `ordinalSum`, non-reversible options `HasNoReversibleOptions`, McKay's
   theorem, and concrete separation witnesses between `Equiv` and `EquivModDom`.

## Main declarations

- `SetTheory.PGame.ordinalSum`, `SetTheory.PGame.toLeftMovesOrdinalSum`,
  `SetTheory.PGame.toRightMovesOrdinalSum`, `SetTheory.PGame.listOrdinalSum`: ordinal sum of
  pre-games, move-index equivalences, and iterated list ordinal sum.
- `SetTheory.PGame.Relabelling.ordinalSumZero`, `SetTheory.PGame.Relabelling.zeroOrdinalSum`,
  `SetTheory.PGame.Relabelling.ordinalSumAssoc`, `SetTheory.PGame.neg_ordinalSum`,
  `SetTheory.PGame.Relabelling.negOrdinalSum`, `SetTheory.PGame.Relabelling.ordinalSumCongr`:
  structural relabellings and exact negation distributivity for `ordinalSum`.
- `SetTheory.PGame.ordinalSum_le_ordinalSum_right`,
  `SetTheory.PGame.ordinalSum_lf_ordinalSum_right`,
  `SetTheory.PGame.ordinalSum_lt_ordinalSum_right`, `SetTheory.PGame.Equiv.ordinalSum_right`,
  `SetTheory.PGame.ordinalSum_le_ordinalSum_iff_right`,
  `SetTheory.PGame.ordinalSum_lt_ordinalSum_iff_right`,
  `SetTheory.PGame.ordinalSum_equiv_ordinalSum_iff_right`: Colon Principle, Strict Colon
  Principle, and right-argument order reflection.
- `SetTheory.PGame.instIsShortOrdinalSum`, `SetTheory.PGame.instIsNumericOrdinalSum`,
  `SetTheory.PGame.isShort_listOrdinalSum`, `SetTheory.PGame.isNumeric_listOrdinalSum`,
  `SetTheory.Game.ordinalSum`, `SetTheory.Game.ordinalSumOrderEmbedding`,
  `SetTheory.Surreal.ordinalSum`, `SetTheory.Surreal.ordinalSumOrderEmbedding`: closure of
  shortness and numericity and descended quotient order embeddings.
- `SetTheory.PGame.EquivModDom`, `SetTheory.PGame.equivModDom_iff`,
  `SetTheory.PGame.equivModDomSetoid`, `SetTheory.PGame.EquivModDom.equiv`,
  `SetTheory.PGame.EquivModDom.neg`, `SetTheory.PGame.EquivModDom.add_congr`,
  `SetTheory.PGame.insertLeft_equivModDom_of_le_moveLeft`,
  `SetTheory.PGame.insertRight_equivModDom_of_moveRight_le`,
  `SetTheory.PGame.subtype_equivModDom`, `SetTheory.PGame.EquivModDom.ordinalSum_left`,
  `SetTheory.PGame.EquivModDom.ordinalSum_right`, `SetTheory.PGame.HasReversibleLeft`,
  `SetTheory.PGame.HasReversibleRight`, `SetTheory.PGame.HasNoReversibleOptions`,
  `SetTheory.PGame.equivModDom_of_hasNoReversibleOptions`,
  `SetTheory.PGame.ordinalSum_equiv_of_hasNoReversibleOptions`: equivalence modulo domination,
  Clow's theorem, and McKay's theorem.

## References

* Alexander Clow, Neil McKay, *Ordinal Sums of Numbers*, arXiv:2305.16516 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

universe u

namespace SetTheory.PGame

/-! ### 1. Ordinal sums of pre-games and iterated list ordinal sums -/

/-- The ordinal sum `g.ordinalSum h` (`g : h`) of a base pre-game `g` and a subordinate pre-game
`h`, defined by structural recursion on `h` so that moves in `g` terminate the `h`-tree while moves
in `h` keep the base `g`. -/
def ordinalSum (g h : PGame.{u}) : PGame.{u} :=
  PGame.rec (motive := fun _ ↦ PGame.{u})
    (fun hl hr _ _ ihL ihR ↦
      mk (g.LeftMoves ⊕ hl) (g.RightMoves ⊕ hr)
        (Sum.elim g.moveLeft ihL) (Sum.elim g.moveRight ihR)) h

/-- Definitional unfolding of `g.ordinalSum h` in terms of `LeftMoves`, `RightMoves`, `moveLeft`,
and `moveRight`. -/
theorem ordinalSum_def (g h : PGame.{u}) :
    g.ordinalSum h =
      mk (g.LeftMoves ⊕ h.LeftMoves) (g.RightMoves ⊕ h.RightMoves)
        (Sum.elim g.moveLeft (fun i ↦ g.ordinalSum (h.moveLeft i)))
        (Sum.elim g.moveRight (fun j ↦ g.ordinalSum (h.moveRight j))) := by
  cases h; rfl

/-- Constructor-level unfolding of `g.ordinalSum (mk hl hr hL hR)`. -/
@[simp, grind =]
theorem ordinalSum_mk (g : PGame.{u}) (hl hr : Type u)
    (hL : hl → PGame.{u}) (hR : hr → PGame.{u}) :
    g.ordinalSum (mk hl hr hL hR) =
      mk (g.LeftMoves ⊕ hl) (g.RightMoves ⊕ hr)
        (Sum.elim g.moveLeft (fun i ↦ g.ordinalSum (hL i)))
        (Sum.elim g.moveRight (fun j ↦ g.ordinalSum (hR j))) := rfl

/-- Canonical equivalence identifying Left moves of `g.ordinalSum h` with
`g.LeftMoves ⊕ h.LeftMoves`. -/
def toLeftMovesOrdinalSum {g h : PGame.{u}} :
    (g.ordinalSum h).LeftMoves ≃ g.LeftMoves ⊕ h.LeftMoves := by
  cases h; exact _root_.Equiv.refl _

/-- Canonical equivalence identifying Right moves of `g.ordinalSum h` with
`g.RightMoves ⊕ h.RightMoves`. -/
def toRightMovesOrdinalSum {g h : PGame.{u}} :
    (g.ordinalSum h).RightMoves ≃ g.RightMoves ⊕ h.RightMoves := by
  cases h; exact _root_.Equiv.refl _

/-- On explicit subordinate constructors, `toLeftMovesOrdinalSum` is the identity equivalence. -/
theorem toLeftMovesOrdinalSum_mk {g : PGame.{u}} {hl hr : Type u}
    {hL : hl → PGame.{u}} {hR : hr → PGame.{u}} :
    @toLeftMovesOrdinalSum g (mk hl hr hL hR) = _root_.Equiv.refl (g.LeftMoves ⊕ hl) := rfl

/-- On explicit subordinate constructors, `toRightMovesOrdinalSum` is the identity equivalence. -/
theorem toRightMovesOrdinalSum_mk {g : PGame.{u}} {hl hr : Type u}
    {hL : hl → PGame.{u}} {hR : hr → PGame.{u}} :
    @toRightMovesOrdinalSum g (mk hl hr hL hR) = _root_.Equiv.refl (g.RightMoves ⊕ hr) := rfl

@[simp, grind =]
theorem ordinalSum_moveLeft_inl {g : PGame.{u}} (h : PGame.{u}) (i : g.LeftMoves) :
    (g.ordinalSum h).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inl i)) = g.moveLeft i := by
  cases h; rfl

@[simp, grind =]
theorem ordinalSum_moveLeft_inr (g : PGame.{u}) {h : PGame.{u}} (i : h.LeftMoves) :
    (g.ordinalSum h).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inr i)) =
      g.ordinalSum (h.moveLeft i) := by
  cases h; rfl

@[simp, grind =]
theorem ordinalSum_moveRight_inl {g : PGame.{u}} (h : PGame.{u}) (j : g.RightMoves) :
    (g.ordinalSum h).moveRight (toRightMovesOrdinalSum.symm (Sum.inl j)) = g.moveRight j := by
  cases h; rfl

@[simp, grind =]
theorem ordinalSum_moveRight_inr (g : PGame.{u}) {h : PGame.{u}} (j : h.RightMoves) :
    (g.ordinalSum h).moveRight (toRightMovesOrdinalSum.symm (Sum.inr j)) =
      g.ordinalSum (h.moveRight j) := by
  cases h; rfl

theorem forall_leftMoves_ordinalSum {g h : PGame.{u}}
    {P : (g.ordinalSum h).LeftMoves → Prop} :
    (∀ k : (g.ordinalSum h).LeftMoves, P k) ↔
      (∀ i : g.LeftMoves, P (toLeftMovesOrdinalSum.symm (Sum.inl i))) ∧
      (∀ i' : h.LeftMoves, P (toLeftMovesOrdinalSum.symm (Sum.inr i'))) := by
  refine ⟨fun hk ↦ ⟨fun i ↦ hk _, fun i' ↦ hk _⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨s, rfl⟩ := toLeftMovesOrdinalSum.symm.surjective k
  cases s with
  | inl i => exact h₁ i
  | inr i' => exact h₂ i'

theorem forall_rightMoves_ordinalSum {g h : PGame.{u}}
    {P : (g.ordinalSum h).RightMoves → Prop} :
    (∀ k : (g.ordinalSum h).RightMoves, P k) ↔
      (∀ j : g.RightMoves, P (toRightMovesOrdinalSum.symm (Sum.inl j))) ∧
      (∀ j' : h.RightMoves, P (toRightMovesOrdinalSum.symm (Sum.inr j'))) := by
  refine ⟨fun hk ↦ ⟨fun j ↦ hk _, fun j' ↦ hk _⟩, fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨s, rfl⟩ := toRightMovesOrdinalSum.symm.surjective k
  cases s with
  | inl j => exact h₁ j
  | inr j' => exact h₂ j'

theorem exists_leftMoves_ordinalSum {g h : PGame.{u}}
    {P : (g.ordinalSum h).LeftMoves → Prop} :
    (∃ k : (g.ordinalSum h).LeftMoves, P k) ↔
      (∃ i : g.LeftMoves, P (toLeftMovesOrdinalSum.symm (Sum.inl i))) ∨
      (∃ i' : h.LeftMoves, P (toLeftMovesOrdinalSum.symm (Sum.inr i'))) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := toLeftMovesOrdinalSum.symm.surjective k
    cases s with
    | inl i => exact Or.inl ⟨i, hk⟩
    | inr i' => exact Or.inr ⟨i', hk⟩
  · rintro (⟨i, hi⟩ | ⟨i', hi'⟩)
    · exact ⟨_, hi⟩
    · exact ⟨_, hi'⟩

theorem exists_rightMoves_ordinalSum {g h : PGame.{u}}
    {P : (g.ordinalSum h).RightMoves → Prop} :
    (∃ k : (g.ordinalSum h).RightMoves, P k) ↔
      (∃ j : g.RightMoves, P (toRightMovesOrdinalSum.symm (Sum.inl j))) ∨
      (∃ j' : h.RightMoves, P (toRightMovesOrdinalSum.symm (Sum.inr j'))) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := toRightMovesOrdinalSum.symm.surjective k
    cases s with
    | inl j => exact Or.inl ⟨j, hk⟩
    | inr j' => exact Or.inr ⟨j', hk⟩
  · rintro (⟨j, hj⟩ | ⟨j', hj'⟩)
    · exact ⟨_, hj⟩
    · exact ⟨_, hj'⟩

/-- Iterated right-associated ordinal sum of a finite list of pre-games, sending `[]` to `0`, `[g]`
to `g`, and `g :: h :: rest` to `g.ordinalSum (listOrdinalSum (h :: rest))`. -/
def listOrdinalSum : List PGame.{u} → PGame.{u}
  | [] => 0
  | [g] => g
  | g :: h :: rest => g.ordinalSum (listOrdinalSum (h :: rest))

/-- The iterated ordinal sum of the empty list is `0`. -/
@[simp, grind =]
theorem listOrdinalSum_nil : listOrdinalSum ([] : List PGame.{u}) = 0 := rfl

/-- The iterated ordinal sum of a singleton list `[g]` is `g`. -/
@[simp, grind =]
theorem listOrdinalSum_singleton (g : PGame.{u}) : listOrdinalSum [g] = g := rfl

/-- Recursive unfolding of `listOrdinalSum` on a list of length at least `2`. -/
@[simp, grind =]
theorem listOrdinalSum_cons_cons (g h : PGame.{u}) (rest : List PGame.{u}) :
    listOrdinalSum (g :: h :: rest) = g.ordinalSum (listOrdinalSum (h :: rest)) := rfl

/-! ### 2. Structural relabellings and exact negation distributivity -/

namespace Relabelling

/-- Canonical structural relabelling identifying `g.ordinalSum 0` with `g`. -/
def ordinalSumZero : ∀ g : PGame.{u}, Relabelling (g.ordinalSum 0) g
  | PGame.mk gl gr gL gR =>
    mk (_root_.Equiv.sumEmpty gl PEmpty) (_root_.Equiv.sumEmpty gr PEmpty)
      (fun | Sum.inl i => refl (gL i) | Sum.inr e => e.elim)
      (fun j ↦ refl (gR j))

/-- Canonical structural relabelling identifying `(0 : PGame).ordinalSum h` with `h`. -/
def zeroOrdinalSum : ∀ h : PGame.{u}, Relabelling ((0 : PGame.{u}).ordinalSum h) h
  | PGame.mk hl hr hL hR =>
    mk (_root_.Equiv.emptySum PEmpty hl) (_root_.Equiv.emptySum PEmpty hr)
      (fun | Sum.inl e => e.elim | Sum.inr i => zeroOrdinalSum (hL i))
      (fun j ↦ zeroOrdinalSum (hR j))

/-- Canonical structural relabelling witnessing associativity of `ordinalSum`. -/
def ordinalSumAssoc :
    ∀ g h k : PGame.{u}, Relabelling ((g.ordinalSum h).ordinalSum k) (g.ordinalSum (h.ordinalSum k))
  | PGame.mk gl gr gL gR, PGame.mk hl hr hL hR, k =>
    let gg := PGame.mk gl gr gL gR
    let hh := PGame.mk hl hr hL hR
    PGame.rec
      (motive := fun z ↦
        Relabelling ((gg.ordinalSum hh).ordinalSum z) (gg.ordinalSum (hh.ordinalSum z)))
      (fun kl kr _ _ khL khR ↦
        mk (_root_.Equiv.sumAssoc gl hl kl) (_root_.Equiv.sumAssoc gr hr kr)
          (fun
            | Sum.inl (Sum.inl i) => refl (gL i)
            | Sum.inl (Sum.inr i') => refl (gg.ordinalSum (hL i'))
            | Sum.inr i'' => khL i'')
          (fun
            | Sum.inl j => refl (gR j)
            | Sum.inr (Sum.inl j') => refl (gg.ordinalSum (hR j'))
            | Sum.inr (Sum.inr j'') => khR j'')) k

end Relabelling

/-- Exact tree distributivity of negation over ordinal sum:
`-(g.ordinalSum h) = (-g).ordinalSum (-h)`. -/
@[simp, grind =]
theorem neg_ordinalSum (g h : PGame.{u}) : -(g.ordinalSum h) = (-g).ordinalSum (-h) := by
  cases g with | mk gl gr gL gR =>
  induction h with
  | mk hl hr hL hR ihL ihR =>
    simp only [ordinalSum_mk, neg_mk]
    congr <;> funext k <;> cases k
    · rfl
    · exact ihR _
    · rfl
    · exact ihL _

namespace Relabelling

/-- Canonical structural relabelling identifying `-(g.ordinalSum h)` with `(-g).ordinalSum (-h)`.
-/
def negOrdinalSum (g h : PGame.{u}) : Relabelling (-(g.ordinalSum h)) ((-g).ordinalSum (-h)) :=
  neg_ordinalSum g h ▸ refl _

/-- Congruence of structural relabelling in both arguments of `ordinalSum`. -/
def ordinalSumCongr {g₁ g₂ h₁ h₂ : PGame.{u}}
    (rg : Relabelling g₁ g₂) (rh : Relabelling h₁ h₂) :
    Relabelling (g₁.ordinalSum h₁) (g₂.ordinalSum h₂) :=
  Relabelling.rec
    (motive := fun {h₁ h₂} _ ↦ Relabelling (g₁.ordinalSum h₁) (g₂.ordinalSum h₂))
    (fun {h₁ h₂} Lh Rh _ _ ihLh ihRh ↦
      let L := toLeftMovesOrdinalSum.trans
        ((_root_.Equiv.sumCongr rg.equivLeft Lh).trans toLeftMovesOrdinalSum.symm)
      let R := toRightMovesOrdinalSum.trans
        ((_root_.Equiv.sumCongr rg.equivRight Rh).trans toRightMovesOrdinalSum.symm)
      have hL_aux : ∀ s : g₁.LeftMoves ⊕ h₁.LeftMoves,
          Relabelling ((g₁.ordinalSum h₁).moveLeft (toLeftMovesOrdinalSum.symm s))
            ((g₂.ordinalSum h₂).moveLeft (L (toLeftMovesOrdinalSum.symm s))) := fun s ↦ by
        cases s with
        | inl i => simpa [L] using rg.moveLeft i
        | inr i' => simpa [L] using ihLh i'
      have hR_aux : ∀ s : g₂.RightMoves ⊕ h₂.RightMoves,
          Relabelling ((g₁.ordinalSum h₁).moveRight (R.symm (toRightMovesOrdinalSum.symm s)))
            ((g₂.ordinalSum h₂).moveRight (toRightMovesOrdinalSum.symm s)) := fun s ↦ by
        cases s with
        | inl j => simpa [R] using rg.moveRight j
        | inr j' => simpa [R] using ihRh j'
      mk L R
        (fun k ↦ by simpa using hL_aux (toLeftMovesOrdinalSum k))
        (fun k ↦ by simpa using hR_aux (toRightMovesOrdinalSum k))) rh

/-- Structural relabelling identifying `listOrdinalSum (g :: gs)` with
`g.ordinalSum (listOrdinalSum gs)`. -/
def listOrdinalSumCons (g : PGame.{u}) :
    ∀ gs : List PGame.{u}, Relabelling (listOrdinalSum (g :: gs)) (g.ordinalSum (listOrdinalSum gs))
  | [] => (ordinalSumZero g).symm
  | _ :: _ => refl _

/-- Structural relabelling identifying `listOrdinalSum (xs ++ ys)` with
`(listOrdinalSum xs).ordinalSum (listOrdinalSum ys)`. -/
def listOrdinalSumAppend :
    ∀ xs ys : List PGame.{u},
      Relabelling (listOrdinalSum (xs ++ ys)) ((listOrdinalSum xs).ordinalSum (listOrdinalSum ys))
  | [], ys => (zeroOrdinalSum (listOrdinalSum ys)).symm
  | [x], ys => listOrdinalSumCons x ys
  | x :: y :: rest, ys =>
    ((refl x).ordinalSumCongr (listOrdinalSumAppend (y :: rest) ys)).trans
      (ordinalSumAssoc x (listOrdinalSum (y :: rest)) (listOrdinalSum ys)).symm

end Relabelling

/-- Right zero identity for ordinal sum up to Conway equivalence. -/
theorem ordinalSum_zero_equiv (g : PGame.{u}) : (g.ordinalSum 0).Equiv g :=
  (Relabelling.ordinalSumZero g).equiv

/-- Left zero identity for ordinal sum up to Conway equivalence. -/
theorem zero_ordinalSum_equiv (h : PGame.{u}) : ((0 : PGame.{u}).ordinalSum h).Equiv h :=
  (Relabelling.zeroOrdinalSum h).equiv

/-- Associativity of ordinal sum up to Conway equivalence. -/
theorem ordinalSum_assoc_equiv (g h k : PGame.{u}) :
    ((g.ordinalSum h).ordinalSum k).Equiv (g.ordinalSum (h.ordinalSum k)) :=
  (Relabelling.ordinalSumAssoc g h k).equiv

/-- Negation distributivity for ordinal sum up to Conway equivalence. -/
theorem neg_ordinalSum_equiv (g h : PGame.{u}) :
    (-(g.ordinalSum h)).Equiv ((-g).ordinalSum (-h)) :=
  (Relabelling.negOrdinalSum g h).equiv

/-- Conway equivalence relating `listOrdinalSum (g :: gs)` and `g.ordinalSum (listOrdinalSum gs)`.
-/
theorem listOrdinalSum_cons_equiv (g : PGame.{u}) (gs : List PGame.{u}) :
    (listOrdinalSum (g :: gs)).Equiv (g.ordinalSum (listOrdinalSum gs)) :=
  (Relabelling.listOrdinalSumCons g gs).equiv

/-- Conway equivalence relating `listOrdinalSum (xs ++ ys)` and
`(listOrdinalSum xs).ordinalSum (listOrdinalSum ys)`. -/
theorem listOrdinalSum_append_equiv (xs ys : List PGame.{u}) :
    (listOrdinalSum (xs ++ ys)).Equiv ((listOrdinalSum xs).ordinalSum (listOrdinalSum ys)) :=
  (Relabelling.listOrdinalSumAppend xs ys).equiv

/-! ### 3. Colon Principle and Strict Colon Principle -/

/-- **Colon Principle.** For any base pre-game `g`, `h₁ ≤ h₂` implies
`g.ordinalSum h₁ ≤ g.ordinalSum h₂`. -/
theorem ordinalSum_le_ordinalSum_right (g : PGame.{u}) {h₁ h₂ : PGame.{u}} (h : h₁ ≤ h₂) :
    g.ordinalSum h₁ ≤ g.ordinalSum h₂ := by
  suffices ∀ a b : PGame.{u}, a ≤ b → g.ordinalSum a ≤ g.ordinalSum b from this h₁ h₂ h
  intro a
  refine Subsequent.induction a fun a iha b ↦ ?_
  refine Subsequent.induction b fun b ihb hab ↦ ?_
  rw [le_iff_forall_lf, forall_leftMoves_ordinalSum, forall_rightMoves_ordinalSum]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [ordinalSum_moveLeft_inl]
    exact lf_of_le_moveLeft (y := g.ordinalSum b)
      (i := toLeftMovesOrdinalSum.symm (Sum.inl i)) (by rw [ordinalSum_moveLeft_inl])
  · rw [ordinalSum_moveLeft_inr]
    rcases lf_iff_exists_le.mp (moveLeft_lf_of_le hab i) with ⟨i', hi'⟩ | ⟨j, hj⟩
    · have hle := iha _ (Subsequent.moveLeft a i) (b.moveLeft i') hi'
      rw [← ordinalSum_moveLeft_inr g i'] at hle
      exact lf_of_le_moveLeft hle
    · have hsub := (Subsequent.moveRight _ j).trans (Subsequent.moveLeft a i)
      have hle := iha _ hsub b hj
      rw [← ordinalSum_moveRight_inr g j] at hle
      exact lf_of_moveRight_le hle
  · rw [ordinalSum_moveRight_inl]
    exact lf_of_moveRight_le (x := g.ordinalSum a)
      (j := toRightMovesOrdinalSum.symm (Sum.inl j)) (by rw [ordinalSum_moveRight_inl])
  · rw [ordinalSum_moveRight_inr]
    rcases lf_iff_exists_le.mp (lf_moveRight_of_le hab j) with ⟨i', hi'⟩ | ⟨j₀, hj₀⟩
    · have hsub := (Subsequent.moveLeft _ i').trans (Subsequent.moveRight b j)
      have hle := ihb _ hsub hi'
      rw [← ordinalSum_moveLeft_inr g i'] at hle
      exact lf_of_le_moveLeft hle
    · have hle := iha _ (Subsequent.moveRight a j₀) (b.moveRight j) hj₀
      rw [← ordinalSum_moveRight_inr g j₀] at hle
      exact lf_of_moveRight_le hle

/-- **Strict Colon Principle (`LF`).** For any base pre-game `g`, `LF h₁ h₂` implies
`LF (g.ordinalSum h₁) (g.ordinalSum h₂)`. -/
theorem ordinalSum_lf_ordinalSum_right (g : PGame.{u}) {h₁ h₂ : PGame.{u}} (h : LF h₁ h₂) :
    LF (g.ordinalSum h₁) (g.ordinalSum h₂) := by
  rcases lf_iff_exists_le.mp h with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hle := ordinalSum_le_ordinalSum_right g hi
    rw [← ordinalSum_moveLeft_inr g i] at hle
    exact lf_of_le_moveLeft hle
  · have hle := ordinalSum_le_ordinalSum_right g hj
    rw [← ordinalSum_moveRight_inr g j] at hle
    exact lf_of_moveRight_le hle

/-- Right order cancellation and monotonicity for `ordinalSum`:
`g.ordinalSum h₁ ≤ g.ordinalSum h₂ ↔ h₁ ≤ h₂`. -/
@[simp, grind =]
theorem ordinalSum_le_ordinalSum_iff_right (g h₁ h₂ : PGame.{u}) :
    g.ordinalSum h₁ ≤ g.ordinalSum h₂ ↔ h₁ ≤ h₂ :=
  ⟨fun h ↦ not_not.mp fun hnot ↦
      ordinalSum_lf_ordinalSum_right g (lf_iff_not_ge.mpr hnot) h,
    ordinalSum_le_ordinalSum_right g⟩

/-- Bidirectional `LF` preservation and reflection for `ordinalSum` in its subordinate argument. -/
@[simp, grind =]
theorem ordinalSum_lf_ordinalSum_iff_right (g h₁ h₂ : PGame.{u}) :
    LF (g.ordinalSum h₁) (g.ordinalSum h₂) ↔ LF h₁ h₂ := by
  rw [lf_iff_not_ge, lf_iff_not_ge, ordinalSum_le_ordinalSum_iff_right]

/-- **Strict Colon Principle (`<`).** For any base pre-game `g`, `h₁ < h₂` implies
`g.ordinalSum h₁ < g.ordinalSum h₂`. -/
theorem ordinalSum_lt_ordinalSum_right (g : PGame.{u}) {h₁ h₂ : PGame.{u}} (h : h₁ < h₂) :
    g.ordinalSum h₁ < g.ordinalSum h₂ :=
  lt_iff_le_and_lf.mpr
    ⟨ordinalSum_le_ordinalSum_right g h.le,
      ordinalSum_lf_ordinalSum_right g (lt_iff_le_and_lf.mp h).2⟩

/-- Bidirectional strict order preservation and reflection for `ordinalSum` in its subordinate
argument. -/
@[simp, grind =]
theorem ordinalSum_lt_ordinalSum_iff_right (g h₁ h₂ : PGame.{u}) :
    g.ordinalSum h₁ < g.ordinalSum h₂ ↔ h₁ < h₂ := by
  rw [lt_iff_le_and_lf, lt_iff_le_and_lf,
    ordinalSum_le_ordinalSum_iff_right, ordinalSum_lf_ordinalSum_iff_right]

/-- Conway equivalence congruence in the subordinate argument of `ordinalSum`. -/
theorem Equiv.ordinalSum_right (g : PGame.{u}) {h₁ h₂ : PGame.{u}} (h : h₁.Equiv h₂) :
    (g.ordinalSum h₁).Equiv (g.ordinalSum h₂) :=
  ⟨ordinalSum_le_ordinalSum_right g h.le, ordinalSum_le_ordinalSum_right g h.ge⟩

/-- Bidirectional Conway equivalence preservation and reflection in the subordinate argument of
`ordinalSum`. -/
@[simp, grind =]
theorem ordinalSum_equiv_ordinalSum_iff_right (g h₁ h₂ : PGame.{u}) :
    (g.ordinalSum h₁).Equiv (g.ordinalSum h₂) ↔ h₁.Equiv h₂ := by
  rw [equiv_iff_le_and_ge, equiv_iff_le_and_ge,
    ordinalSum_le_ordinalSum_iff_right, ordinalSum_le_ordinalSum_iff_right]

/-- Bidirectional fuzziness preservation and reflection in the subordinate argument of `ordinalSum`.
-/
@[simp, grind =]
theorem ordinalSum_fuzzy_ordinalSum_iff_right (g h₁ h₂ : PGame.{u}) :
    (g.ordinalSum h₁).Fuzzy (g.ordinalSum h₂) ↔ h₁.Fuzzy h₂ := by
  rw [fuzzy_iff_lf_and_lf, fuzzy_iff_lf_and_lf,
    ordinalSum_lf_ordinalSum_iff_right, ordinalSum_lf_ordinalSum_iff_right]

/-! ### 4. Closure of shortness and numericity; quotient lifts -/

/-- Ordinal sum preserves shortness (`IsShort`) of pre-games. -/
instance instIsShortOrdinalSum (g h : PGame.{u}) [IsShort g] [hh : IsShort h] :
    IsShort (g.ordinalSum h) := by
  induction hh with
  | @mk h _ _ _ _ ihL ihR =>
    have : Finite (g.ordinalSum h).LeftMoves :=
      Finite.of_equiv (g.LeftMoves ⊕ h.LeftMoves) toLeftMovesOrdinalSum.symm
    have : Finite (g.ordinalSum h).RightMoves :=
      Finite.of_equiv (g.RightMoves ⊕ h.RightMoves) toRightMovesOrdinalSum.symm
    refine IsShort.mk (forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩)
      (forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩)
    · rw [ordinalSum_moveLeft_inl]; exact IsShort.moveLeft g i
    · rw [ordinalSum_moveLeft_inr]; exact ihL i'
    · rw [ordinalSum_moveRight_inl]; exact IsShort.moveRight g j
    · rw [ordinalSum_moveRight_inr]; exact ihR j'

/-- If `g.ordinalSum h` is short, then the base `g` is short. -/
theorem isShort_ordinalSum_left {g h : PGame.{u}} [hs : IsShort (g.ordinalSum h)] :
    IsShort g := by
  have : Finite g.LeftMoves :=
    Finite.of_injective (fun i ↦ (@toLeftMovesOrdinalSum g h).symm (Sum.inl i))
      ((@toLeftMovesOrdinalSum g h).symm.injective.comp Sum.inl_injective)
  have : Finite g.RightMoves :=
    Finite.of_injective (fun j ↦ (@toRightMovesOrdinalSum g h).symm (Sum.inl j))
      ((@toRightMovesOrdinalSum g h).symm.injective.comp Sum.inl_injective)
  refine IsShort.mk (fun i ↦ ?_) (fun j ↦ ?_)
  · have hsi : IsShort ((g.ordinalSum h).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inl i))) :=
      @IsShort.moveLeft _ hs _
    rwa [ordinalSum_moveLeft_inl] at hsi
  · have hsj : IsShort ((g.ordinalSum h).moveRight (toRightMovesOrdinalSum.symm (Sum.inl j))) :=
      @IsShort.moveRight _ hs _
    rwa [ordinalSum_moveRight_inl] at hsj

/-- If `g.ordinalSum h` is short, then the subordinate `h` is short. -/
theorem isShort_ordinalSum_right {g h : PGame.{u}} [hs : IsShort (g.ordinalSum h)] :
    IsShort h := by
  suffices ∀ b : PGame.{u}, IsShort (g.ordinalSum b) → IsShort b from this h hs
  intro b
  refine Subsequent.induction b fun b ihb hb ↦ ?_
  have : Finite b.LeftMoves :=
    Finite.of_injective (fun i' ↦ (@toLeftMovesOrdinalSum g b).symm (Sum.inr i'))
      ((@toLeftMovesOrdinalSum g b).symm.injective.comp Sum.inr_injective)
  have : Finite b.RightMoves :=
    Finite.of_injective (fun j' ↦ (@toRightMovesOrdinalSum g b).symm (Sum.inr j'))
      ((@toRightMovesOrdinalSum g b).symm.injective.comp Sum.inr_injective)
  refine IsShort.mk (fun i' ↦ ?_) (fun j' ↦ ?_)
  · have hsi : IsShort ((g.ordinalSum b).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inr i'))) :=
      @IsShort.moveLeft _ hb _
    rw [ordinalSum_moveLeft_inr] at hsi
    exact ihb _ (Subsequent.moveLeft b i') hsi
  · have hsj : IsShort ((g.ordinalSum b).moveRight (toRightMovesOrdinalSum.symm (Sum.inr j'))) :=
      @IsShort.moveRight _ hb _
    rw [ordinalSum_moveRight_inr] at hsj
    exact ihb _ (Subsequent.moveRight b j') hsj

/-- `g.ordinalSum h` is short if and only if both `g` and `h` are short. -/
@[simp, grind =]
theorem isShort_ordinalSum_iff {g h : PGame.{u}} :
    IsShort (g.ordinalSum h) ↔ IsShort g ∧ IsShort h :=
  ⟨fun hs ↦ ⟨@isShort_ordinalSum_left g h hs, @isShort_ordinalSum_right g h hs⟩,
    fun ⟨hg, hh⟩ ↦ @instIsShortOrdinalSum g h hg hh⟩

/-- Iterated list ordinal sum preserves shortness (`IsShort`). -/
theorem isShort_listOrdinalSum {gs : List PGame.{u}} (h : ∀ g ∈ gs, IsShort g) :
    IsShort (listOrdinalSum gs) := by
  match gs with
  | [] => rw [listOrdinalSum_nil]; infer_instance
  | [g] => rw [listOrdinalSum_singleton]; exact h g (by simp)
  | g :: k :: rest =>
    rw [listOrdinalSum_cons_cons]
    have hg : IsShort g := h g (by simp)
    have hkr : IsShort (listOrdinalSum (k :: rest)) :=
      isShort_listOrdinalSum fun x hx ↦ h x (by simp [hx])
    exact @instIsShortOrdinalSum g _ hg hkr

/-- `listOrdinalSum gs` is short if and only if every element of `gs` is short. -/
theorem isShort_listOrdinalSum_iff {gs : List PGame.{u}} :
    IsShort (listOrdinalSum gs) ↔ ∀ g ∈ gs, IsShort g := by
  refine ⟨fun hs ↦ ?_, isShort_listOrdinalSum⟩
  match gs with
  | [] => intro g hg; simp at hg
  | [g] =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simpa only [listOrdinalSum_singleton] using hs
  | g :: k :: rest =>
    rw [listOrdinalSum_cons_cons, isShort_ordinalSum_iff] at hs
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hs.1
    · exact isShort_listOrdinalSum_iff.mp hs.2 x hx'

/-- Ordinal sum preserves numericity (`IsNumeric`) of pre-games. -/
instance instIsNumericOrdinalSum (g h : PGame.{u}) [hg : IsNumeric g] [hh : IsNumeric h] :
    IsNumeric (g.ordinalSum h) := by
  induction hh with
  | @mk h hLR _ _ ihL ihR =>
    refine IsNumeric.mk
      (forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_,
          fun j' ↦ ?_⟩,
        fun i' ↦ forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩⟩)
      (forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_⟩)
      (forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ ?_, fun j' ↦ ?_⟩)
    · rw [ordinalSum_moveLeft_inl, ordinalSum_moveRight_inl]
      exact IsNumeric.moveLeft_lt_moveRight g i j
    · rw [ordinalSum_moveLeft_inl, ordinalSum_moveRight_inr]
      have hnum := ihR j'
      simpa only [ordinalSum_moveLeft_inl] using
        @IsNumeric.moveLeft_lt (g.ordinalSum (h.moveRight j')) hnum
          (toLeftMovesOrdinalSum.symm (Sum.inl i))
    · rw [ordinalSum_moveLeft_inr, ordinalSum_moveRight_inl]
      have hnum := ihL i'
      simpa only [ordinalSum_moveRight_inl] using
        @IsNumeric.lt_moveRight (g.ordinalSum (h.moveLeft i')) hnum
          (toRightMovesOrdinalSum.symm (Sum.inl j))
    · rw [ordinalSum_moveLeft_inr, ordinalSum_moveRight_inr]
      exact ordinalSum_lt_ordinalSum_right g (hLR i' j')
    · rw [ordinalSum_moveLeft_inl]; exact IsNumeric.moveLeft g i
    · rw [ordinalSum_moveLeft_inr]; exact ihL i'
    · rw [ordinalSum_moveRight_inl]; exact IsNumeric.moveRight g j
    · rw [ordinalSum_moveRight_inr]; exact ihR j'

/-- If `g.ordinalSum h` is numeric, then the base `g` is numeric. -/
theorem isNumeric_ordinalSum_left {g h : PGame.{u}} [hn : IsNumeric (g.ordinalSum h)] :
    IsNumeric g := by
  refine IsNumeric.mk (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_)
  · have hlt := @IsNumeric.moveLeft_lt_moveRight (g.ordinalSum h) hn
      (toLeftMovesOrdinalSum.symm (Sum.inl i)) (toRightMovesOrdinalSum.symm (Sum.inl j))
    simpa only [ordinalSum_moveLeft_inl, ordinalSum_moveRight_inl] using hlt
  · have hni : IsNumeric ((g.ordinalSum h).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inl i))) :=
      @IsNumeric.moveLeft _ hn _
    rwa [ordinalSum_moveLeft_inl] at hni
  · have hnj : IsNumeric ((g.ordinalSum h).moveRight (toRightMovesOrdinalSum.symm (Sum.inl j))) :=
      @IsNumeric.moveRight _ hn _
    rwa [ordinalSum_moveRight_inl] at hnj

/-- If `g.ordinalSum h` is numeric, then the subordinate `h` is numeric. -/
theorem isNumeric_ordinalSum_right {g h : PGame.{u}} [hn : IsNumeric (g.ordinalSum h)] :
    IsNumeric h := by
  suffices ∀ b : PGame.{u}, IsNumeric (g.ordinalSum b) → IsNumeric b from this h hn
  intro b
  refine Subsequent.induction b fun b ihb hb ↦ ?_
  refine IsNumeric.mk (fun i' j' ↦ ?_) (fun i' ↦ ?_) (fun j' ↦ ?_)
  · have hlt := @IsNumeric.moveLeft_lt_moveRight (g.ordinalSum b) hb
      (toLeftMovesOrdinalSum.symm (Sum.inr i')) (toRightMovesOrdinalSum.symm (Sum.inr j'))
    rw [ordinalSum_moveLeft_inr, ordinalSum_moveRight_inr,
      ordinalSum_lt_ordinalSum_iff_right] at hlt
    exact hlt
  · have hni : IsNumeric ((g.ordinalSum b).moveLeft (toLeftMovesOrdinalSum.symm (Sum.inr i'))) :=
      @IsNumeric.moveLeft _ hb _
    rw [ordinalSum_moveLeft_inr] at hni
    exact ihb _ (Subsequent.moveLeft b i') hni
  · have hnj : IsNumeric ((g.ordinalSum b).moveRight (toRightMovesOrdinalSum.symm (Sum.inr j'))) :=
      @IsNumeric.moveRight _ hb _
    rw [ordinalSum_moveRight_inr] at hnj
    exact ihb _ (Subsequent.moveRight b j') hnj

/-- `g.ordinalSum h` is numeric if and only if both `g` and `h` are numeric. -/
@[simp, grind =]
theorem isNumeric_ordinalSum_iff {g h : PGame.{u}} :
    IsNumeric (g.ordinalSum h) ↔ IsNumeric g ∧ IsNumeric h :=
  ⟨fun hn ↦ ⟨@isNumeric_ordinalSum_left g h hn, @isNumeric_ordinalSum_right g h hn⟩,
    fun ⟨hg, hh⟩ ↦ @instIsNumericOrdinalSum g h hg hh⟩

/-- Iterated list ordinal sum preserves numericity (`IsNumeric`). -/
theorem isNumeric_listOrdinalSum {gs : List PGame.{u}} (h : ∀ g ∈ gs, IsNumeric g) :
    IsNumeric (listOrdinalSum gs) := by
  match gs with
  | [] => rw [listOrdinalSum_nil]; infer_instance
  | [g] => rw [listOrdinalSum_singleton]; exact h g (by simp)
  | g :: k :: rest =>
    rw [listOrdinalSum_cons_cons]
    have hg : IsNumeric g := h g (by simp)
    have hkr : IsNumeric (listOrdinalSum (k :: rest)) :=
      isNumeric_listOrdinalSum fun x hx ↦ h x (by simp [hx])
    exact @instIsNumericOrdinalSum g _ hg hkr

/-- `listOrdinalSum gs` is numeric if and only if every element of `gs` is numeric. -/
theorem isNumeric_listOrdinalSum_iff {gs : List PGame.{u}} :
    IsNumeric (listOrdinalSum gs) ↔ ∀ g ∈ gs, IsNumeric g := by
  refine ⟨fun hn ↦ ?_, isNumeric_listOrdinalSum⟩
  match gs with
  | [] => intro g hg; simp at hg
  | [g] =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simpa only [listOrdinalSum_singleton] using hn
  | g :: k :: rest =>
    rw [listOrdinalSum_cons_cons, isNumeric_ordinalSum_iff] at hn
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hn.1
    · exact isNumeric_listOrdinalSum_iff.mp hn.2 x hx'

end SetTheory.PGame

namespace SetTheory.Game

/-- Descended ordinal sum `x ↦ [g : h]` on `Game.{u}` for a fixed base pre-game `g`. -/
def ordinalSum (g : PGame.{u}) : Game.{u} → Game.{u} :=
  Quotient.lift (fun h ↦ mk (g.ordinalSum h)) fun _ _ hh ↦
    mk_eq_mk.mpr (PGame.Equiv.ordinalSum_right g hh)

/-- `Game.ordinalSum g` maps `Game.mk h` to `Game.mk (g.ordinalSum h)`. -/
@[simp, grind =]
theorem ordinalSum_mk (g h : PGame.{u}) : ordinalSum g (mk h) = mk (g.ordinalSum h) := rfl

/-- `Game.ordinalSum g 0` equals `Game.mk g`. -/
@[simp, grind =]
theorem ordinalSum_zero (g : PGame.{u}) : ordinalSum g 0 = mk g := by
  rw [← mk_zero, ordinalSum_mk, mk_eq_mk]
  exact PGame.ordinalSum_zero_equiv g

/-- `Game.ordinalSum 0` is the identity map on `Game.{u}`. -/
@[simp, grind =]
theorem zero_ordinalSum (x : Game.{u}) : ordinalSum (0 : PGame.{u}) x = x := by
  induction x using ind with | h h =>
  rw [ordinalSum_mk, mk_eq_mk]
  exact PGame.zero_ordinalSum_equiv h

/-- Associativity of `Game.ordinalSum` with pre-game bases. -/
theorem ordinalSum_assoc (g h : PGame.{u}) (x : Game.{u}) :
    ordinalSum (g.ordinalSum h) x = ordinalSum g (ordinalSum h x) := by
  induction x using ind with | h k =>
  rw [ordinalSum_mk, ordinalSum_mk, ordinalSum_mk, mk_eq_mk]
  exact PGame.ordinalSum_assoc_equiv g h k

/-- Negation distributes over `Game.ordinalSum`. -/
theorem neg_ordinalSum (g : PGame.{u}) (x : Game.{u}) :
    -ordinalSum g x = ordinalSum (-g) (-x) := by
  induction x using ind with | h h =>
  rw [ordinalSum_mk, ← mk_neg, ← mk_neg, ordinalSum_mk, mk_eq_mk]
  exact PGame.neg_ordinalSum_equiv g h

/-- `Game.ordinalSum g` preserves and reflects `≤`. -/
@[simp, grind =]
theorem ordinalSum_le_ordinalSum_iff (g : PGame.{u}) {x y : Game.{u}} :
    ordinalSum g x ≤ ordinalSum g y ↔ x ≤ y := by
  induction x using ind with | h h₁ =>
  induction y using ind with | h h₂ =>
  simp only [ordinalSum_mk, mk_le_mk, PGame.ordinalSum_le_ordinalSum_iff_right]

/-- `Game.ordinalSum g` preserves and reflects `<`. -/
@[simp, grind =]
theorem ordinalSum_lt_ordinalSum_iff (g : PGame.{u}) {x y : Game.{u}} :
    ordinalSum g x < ordinalSum g y ↔ x < y := by
  induction x using ind with | h h₁ =>
  induction y using ind with | h h₂ =>
  simp only [ordinalSum_mk, mk_lt_mk, PGame.ordinalSum_lt_ordinalSum_iff_right]

/-- `Game.ordinalSum g` is injective for every base pre-game `g`. -/
theorem ordinalSum_injective (g : PGame.{u}) : Function.Injective (ordinalSum g) := by
  intro x y h
  exact le_antisymm
    ((ordinalSum_le_ordinalSum_iff g).mp h.le) ((ordinalSum_le_ordinalSum_iff g).mp h.ge)

/-- Injectivity equivalence for `Game.ordinalSum g`. -/
@[simp, grind =]
theorem ordinalSum_inj (g : PGame.{u}) {x y : Game.{u}} :
    ordinalSum g x = ordinalSum g y ↔ x = y :=
  (ordinalSum_injective g).eq_iff

/-- Bundled order embedding `Game.{u} ↪o Game.{u}` induced by `Game.ordinalSum g`. -/
def ordinalSumOrderEmbedding (g : PGame.{u}) : Game.{u} ↪o Game.{u} where
  toFun := ordinalSum g
  inj' := ordinalSum_injective g
  map_rel_iff' := ordinalSum_le_ordinalSum_iff g

/-- The underlying function of `Game.ordinalSumOrderEmbedding g` is `Game.ordinalSum g`. -/
@[simp, grind =]
theorem coe_ordinalSumOrderEmbedding (g : PGame.{u}) :
    (ordinalSumOrderEmbedding g : Game.{u} → Game.{u}) = ordinalSum g := rfl

/-- Pointwise evaluation of `Game.ordinalSumOrderEmbedding g`. -/
@[grind =]
theorem ordinalSumOrderEmbedding_apply (g : PGame.{u}) (x : Game.{u}) :
    ordinalSumOrderEmbedding g x = ordinalSum g x := rfl

end SetTheory.Game

namespace SetTheory.Surreal

/-- Descended ordinal sum `s ↦ [g : h]` on `Surreal.{u}` for a fixed numeric base pre-game `g`.
-/
def ordinalSum (g : PGame.{u}) [PGame.IsNumeric g] : Surreal.{u} → Surreal.{u} :=
  Quotient.lift
    (fun a ↦ @mk (g.ordinalSum a.val)
        (@PGame.instIsNumericOrdinalSum g a.val inferInstance a.property))
    fun _ _ hh ↦ Quotient.sound (PGame.numericSetoid_r.mpr (PGame.Equiv.ordinalSum_right g hh))

/-- `Surreal.ordinalSum g` maps `Surreal.mk h` to `Surreal.mk (g.ordinalSum h)`. -/
@[simp, grind =]
theorem ordinalSum_mk (g h : PGame.{u}) [PGame.IsNumeric g] [PGame.IsNumeric h] :
    ordinalSum g (mk h) = mk (g.ordinalSum h) := rfl

/-- `Surreal.ordinalSum g 0` equals `Surreal.mk g`. -/
@[simp, grind =]
theorem ordinalSum_zero (g : PGame.{u}) [PGame.IsNumeric g] : ordinalSum g 0 = mk g := by
  rw [← mk_zero, ordinalSum_mk, mk_eq_mk]
  exact PGame.ordinalSum_zero_equiv g

/-- `Surreal.ordinalSum 0` is the identity map on `Surreal.{u}`. -/
@[simp, grind =]
theorem zero_ordinalSum (s : Surreal.{u}) : ordinalSum (0 : PGame.{u}) s = s := by
  induction s using ind with | h h =>
  rw [ordinalSum_mk, mk_eq_mk]
  exact PGame.zero_ordinalSum_equiv h

/-- Associativity of `Surreal.ordinalSum` with numeric pre-game bases. -/
theorem ordinalSum_assoc (g h : PGame.{u}) [PGame.IsNumeric g] [PGame.IsNumeric h]
    (s : Surreal.{u}) :
    ordinalSum (g.ordinalSum h) s = ordinalSum g (ordinalSum h s) := by
  induction s using ind with | h k =>
  rw [ordinalSum_mk, ordinalSum_mk, ordinalSum_mk, mk_eq_mk]
  exact PGame.ordinalSum_assoc_equiv g h k

/-- Negation distributes over `Surreal.ordinalSum`. -/
theorem neg_ordinalSum (g : PGame.{u}) [PGame.IsNumeric g] (s : Surreal.{u}) :
    -ordinalSum g s = ordinalSum (-g) (-s) := by
  induction s using ind with | h h =>
  rw [ordinalSum_mk, ← mk_neg, ← mk_neg, ordinalSum_mk, mk_eq_mk]
  exact PGame.neg_ordinalSum_equiv g h

/-- Compatibility of `Surreal.ordinalSum` with the embedding `Surreal.toGame`. -/
@[simp, grind =]
theorem toGame_ordinalSum (g : PGame.{u}) [PGame.IsNumeric g] (s : Surreal.{u}) :
    toGame (ordinalSum g s) = Game.ordinalSum g (toGame s) := by
  induction s using ind with | h h => rfl

/-- `Surreal.ordinalSum g` preserves and reflects `≤`. -/
@[simp, grind =]
theorem ordinalSum_le_ordinalSum_iff (g : PGame.{u}) [PGame.IsNumeric g] {s t : Surreal.{u}} :
    ordinalSum g s ≤ ordinalSum g t ↔ s ≤ t := by
  induction s using ind with | h h₁ =>
  induction t using ind with | h h₂ =>
  simp only [ordinalSum_mk, mk_le_mk, PGame.ordinalSum_le_ordinalSum_iff_right]

/-- `Surreal.ordinalSum g` preserves and reflects `<`. -/
@[simp, grind =]
theorem ordinalSum_lt_ordinalSum_iff (g : PGame.{u}) [PGame.IsNumeric g] {s t : Surreal.{u}} :
    ordinalSum g s < ordinalSum g t ↔ s < t := by
  induction s using ind with | h h₁ =>
  induction t using ind with | h h₂ =>
  simp only [ordinalSum_mk, mk_lt_mk, PGame.ordinalSum_lt_ordinalSum_iff_right]

/-- `Surreal.ordinalSum g` is injective for every numeric base pre-game `g`. -/
theorem ordinalSum_injective (g : PGame.{u}) [PGame.IsNumeric g] :
    Function.Injective (ordinalSum g) := by
  intro s t h
  exact le_antisymm
    ((ordinalSum_le_ordinalSum_iff g).mp h.le) ((ordinalSum_le_ordinalSum_iff g).mp h.ge)

/-- Injectivity equivalence for `Surreal.ordinalSum g`. -/
@[simp, grind =]
theorem ordinalSum_inj (g : PGame.{u}) [PGame.IsNumeric g] {s t : Surreal.{u}} :
    ordinalSum g s = ordinalSum g t ↔ s = t :=
  (ordinalSum_injective g).eq_iff

/-- Bundled order embedding `Surreal.{u} ↪o Surreal.{u}` induced by `Surreal.ordinalSum g`. -/
def ordinalSumOrderEmbedding (g : PGame.{u}) [PGame.IsNumeric g] :
    Surreal.{u} ↪o Surreal.{u} where
  toFun := ordinalSum g
  inj' := ordinalSum_injective g
  map_rel_iff' := ordinalSum_le_ordinalSum_iff g

/-- The underlying function of `Surreal.ordinalSumOrderEmbedding g` is `Surreal.ordinalSum g`. -/
@[simp, grind =]
theorem coe_ordinalSumOrderEmbedding (g : PGame.{u}) [PGame.IsNumeric g] :
    (ordinalSumOrderEmbedding g : Surreal.{u} → Surreal.{u}) = ordinalSum g := rfl

/-- Pointwise evaluation of `Surreal.ordinalSumOrderEmbedding g`. -/
@[grind =]
theorem ordinalSumOrderEmbedding_apply (g : PGame.{u}) [PGame.IsNumeric g] (s : Surreal.{u}) :
    ordinalSumOrderEmbedding g s = ordinalSum g s := rfl

end SetTheory.Surreal

/-! ### 5. Equivalence modulo domination, Clow's theorem, and McKay's theorem -/

namespace SetTheory.PGame

/-- Two pre-games `g` and `h` are *equivalent modulo domination* (`EquivModDom g h`) if in the
disjunctive difference `g + -h`, every opening move in either summand has a second-player winning
response in the opposite summand. -/
def EquivModDom (g h : PGame.{u}) : Prop :=
  (∀ i : g.LeftMoves, ∃ r : (-h).RightMoves, g.moveLeft i + (-h).moveRight r ≤ 0) ∧
  (∀ r : (-h).RightMoves, ∃ i : g.LeftMoves, 0 ≤ g.moveLeft i + (-h).moveRight r) ∧
  (∀ j : g.RightMoves, ∃ l : (-h).LeftMoves, 0 ≤ g.moveRight j + (-h).moveLeft l) ∧
  (∀ l : (-h).LeftMoves, ∃ j : g.RightMoves, g.moveRight j + (-h).moveLeft l ≤ 0)

/-- Definitional unfolding of `EquivModDom`. -/
theorem equivModDom_def {g h : PGame.{u}} :
    g.EquivModDom h =
      ((∀ i : g.LeftMoves, ∃ r : (-h).RightMoves, g.moveLeft i + (-h).moveRight r ≤ 0) ∧
      (∀ r : (-h).RightMoves, ∃ i : g.LeftMoves, 0 ≤ g.moveLeft i + (-h).moveRight r) ∧
      (∀ j : g.RightMoves, ∃ l : (-h).LeftMoves, 0 ≤ g.moveRight j + (-h).moveLeft l) ∧
      (∀ l : (-h).LeftMoves, ∃ j : g.RightMoves, g.moveRight j + (-h).moveLeft l ≤ 0)) := rfl

/-- Option-domination characterization of `EquivModDom`: every Left option of `g` is dominated by
a Left option of `h` and vice versa, and every Right option of `g` dominates a Right option of `h`
and vice versa. -/
theorem equivModDom_iff {g h : PGame.{u}} :
    g.EquivModDom h ↔
      (∀ i, ∃ i', g.moveLeft i ≤ h.moveLeft i') ∧
      (∀ i', ∃ i, h.moveLeft i' ≤ g.moveLeft i) ∧
      (∀ j, ∃ j', h.moveRight j' ≤ g.moveRight j) ∧
      (∀ j', ∃ j, g.moveRight j ≤ h.moveRight j') := by
  simp only [equivModDom_def, exists_rightMoves_neg, forall_rightMoves_neg,
    exists_leftMoves_neg, forall_leftMoves_neg, moveRight_neg, moveLeft_neg,
    ← sub_eq_add_neg, sub_le_zero_iff, zero_le_sub_iff]

/-- Reflexivity of equivalence modulo domination. -/
@[refl]
theorem EquivModDom.refl (g : PGame.{u}) : g.EquivModDom g :=
  equivModDom_iff.mpr
    ⟨fun i ↦ ⟨i, le_rfl⟩, fun i ↦ ⟨i, le_rfl⟩, fun j ↦ ⟨j, le_rfl⟩, fun j ↦ ⟨j, le_rfl⟩⟩

/-- Symmetry of equivalence modulo domination. -/
@[symm]
theorem EquivModDom.symm {g h : PGame.{u}} (hgh : g.EquivModDom h) : h.EquivModDom g := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := equivModDom_iff.mp hgh
  exact equivModDom_iff.mpr ⟨h₂, h₁, h₄, h₃⟩

/-- Transitivity of equivalence modulo domination. -/
@[trans]
theorem EquivModDom.trans {g h k : PGame.{u}}
    (hgh : g.EquivModDom h) (hhk : h.EquivModDom k) : g.EquivModDom k := by
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := equivModDom_iff.mp hgh
  obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := equivModDom_iff.mp hhk
  refine equivModDom_iff.mpr ⟨fun i ↦ ?_, fun i'' ↦ ?_, fun j ↦ ?_, fun j'' ↦ ?_⟩
  · obtain ⟨i', hi'⟩ := hg₁ i
    obtain ⟨i'', hi''⟩ := hk₁ i'
    exact ⟨i'', hi'.trans hi''⟩
  · obtain ⟨i', hi'⟩ := hk₂ i''
    obtain ⟨i, hi⟩ := hg₂ i'
    exact ⟨i, hi'.trans hi⟩
  · obtain ⟨j', hj'⟩ := hg₃ j
    obtain ⟨j'', hj''⟩ := hk₃ j'
    exact ⟨j'', hj''.trans hj'⟩
  · obtain ⟨j', hj'⟩ := hk₄ j''
    obtain ⟨j, hj⟩ := hg₄ j'
    exact ⟨j, hj.trans hj'⟩

/-- The setoid on `PGame.{u}` induced by equivalence modulo domination `EquivModDom`. -/
def equivModDomSetoid : Setoid PGame.{u} :=
  ⟨EquivModDom, ⟨EquivModDom.refl, EquivModDom.symm, EquivModDom.trans⟩⟩

@[simp, grind =]
theorem equivModDomSetoid_r {g h : PGame.{u}} : equivModDomSetoid g h ↔ g.EquivModDom h := Iff.rfl

/-- Equivalence modulo domination implies `g ≤ h`. -/
theorem EquivModDom.le {g h : PGame.{u}} (hgh : g.EquivModDom h) : g ≤ h := by
  obtain ⟨h₁, _, _, h₄⟩ := equivModDom_iff.mp hgh
  refine le_of_forall_lf (fun i ↦ ?_) (fun j' ↦ ?_)
  · obtain ⟨i', hi'⟩ := h₁ i
    exact lf_of_le_moveLeft hi'
  · obtain ⟨j, hj⟩ := h₄ j'
    exact lf_of_moveRight_le hj

/-- Equivalence modulo domination implies `h ≤ g`. -/
theorem EquivModDom.ge {g h : PGame.{u}} (hgh : g.EquivModDom h) : h ≤ g := hgh.symm.le

/-- Equivalence modulo domination refines Conway equivalence: `g.EquivModDom h → g.Equiv h`. -/
theorem EquivModDom.equiv {g h : PGame.{u}} (hgh : g.EquivModDom h) : g.Equiv h :=
  ⟨hgh.le, hgh.ge⟩

/-- Negation preserves equivalence modulo domination. -/
theorem EquivModDom.neg {g h : PGame.{u}} (hgh : g.EquivModDom h) :
    (-g).EquivModDom (-h) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := equivModDom_iff.mp hgh
  refine equivModDom_iff.mpr
    ⟨forall_leftMoves_neg.mpr fun j ↦ exists_leftMoves_neg.mpr ?_,
     forall_leftMoves_neg.mpr fun j' ↦ exists_leftMoves_neg.mpr ?_,
     forall_rightMoves_neg.mpr fun i ↦ exists_rightMoves_neg.mpr ?_,
     forall_rightMoves_neg.mpr fun i' ↦ exists_rightMoves_neg.mpr ?_⟩
  · obtain ⟨j', hj'⟩ := h₃ j
    exact ⟨j', by rw [moveLeft_neg, moveLeft_neg, neg_le_neg_iff]; exact hj'⟩
  · obtain ⟨j, hj⟩ := h₄ j'
    exact ⟨j, by rw [moveLeft_neg, moveLeft_neg, neg_le_neg_iff]; exact hj⟩
  · obtain ⟨i', hi'⟩ := h₁ i
    exact ⟨i', by rw [moveRight_neg, moveRight_neg, neg_le_neg_iff]; exact hi'⟩
  · obtain ⟨i, hi⟩ := h₂ i'
    exact ⟨i, by rw [moveRight_neg, moveRight_neg, neg_le_neg_iff]; exact hi⟩

/-- Negation equivalence for `EquivModDom`. -/
@[simp, grind =]
theorem neg_equivModDom_neg_iff {g h : PGame.{u}} :
    (-g).EquivModDom (-h) ↔ g.EquivModDom h :=
  ⟨fun hneg ↦ by simpa only [neg_neg] using hneg.neg, EquivModDom.neg⟩

/-- Disjunctive sum preserves equivalence modulo domination in both arguments. -/
theorem EquivModDom.add_congr {g₁ g₂ h₁ h₂ : PGame.{u}}
    (hg : g₁.EquivModDom g₂) (hh : h₁.EquivModDom h₂) :
    (g₁ + h₁).EquivModDom (g₂ + h₂) := by
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := equivModDom_iff.mp hg
  obtain ⟨hh₁, hh₂, hh₃, hh₄⟩ := equivModDom_iff.mp hh
  refine equivModDom_iff.mpr
    ⟨forall_leftMoves_add.mpr ⟨fun i ↦ exists_leftMoves_add.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_add.mpr (Or.inr ?_)⟩,
     forall_leftMoves_add.mpr ⟨fun i ↦ exists_leftMoves_add.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_add.mpr (Or.inr ?_)⟩,
     forall_rightMoves_add.mpr ⟨fun j ↦ exists_rightMoves_add.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_add.mpr (Or.inr ?_)⟩,
     forall_rightMoves_add.mpr ⟨fun j ↦ exists_rightMoves_add.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_add.mpr (Or.inr ?_)⟩⟩
  · obtain ⟨i₂, hi₂⟩ := hg₁ i
    exact ⟨i₂, by rw [add_moveLeft_inl, add_moveLeft_inl]; exact add_le_add hi₂ hh.le⟩
  · obtain ⟨i₂', hi₂'⟩ := hh₁ i'
    exact ⟨i₂', by rw [add_moveLeft_inr, add_moveLeft_inr]; exact add_le_add hg.le hi₂'⟩
  · obtain ⟨i₁, hi₁⟩ := hg₂ i
    exact ⟨i₁, by rw [add_moveLeft_inl, add_moveLeft_inl]; exact add_le_add hi₁ hh.ge⟩
  · obtain ⟨i₁', hi₁'⟩ := hh₂ i'
    exact ⟨i₁', by rw [add_moveLeft_inr, add_moveLeft_inr]; exact add_le_add hg.ge hi₁'⟩
  · obtain ⟨j₂, hj₂⟩ := hg₃ j
    exact ⟨j₂, by rw [add_moveRight_inl, add_moveRight_inl]; exact add_le_add hj₂ hh.ge⟩
  · obtain ⟨j₂', hj₂'⟩ := hh₃ j'
    exact ⟨j₂', by rw [add_moveRight_inr, add_moveRight_inr]; exact add_le_add hg.ge hj₂'⟩
  · obtain ⟨j₁, hj₁⟩ := hg₄ j
    exact ⟨j₁, by rw [add_moveRight_inl, add_moveRight_inl]; exact add_le_add hj₁ hh.le⟩
  · obtain ⟨j₁', hj₁'⟩ := hh₄ j'
    exact ⟨j₁', by rw [add_moveRight_inr, add_moveRight_inr]; exact add_le_add hg.le hj₁'⟩

/-- Subtraction preserves equivalence modulo domination in both arguments. -/
theorem EquivModDom.sub_congr {g₁ g₂ h₁ h₂ : PGame.{u}}
    (hg : g₁.EquivModDom g₂) (hh : h₁.EquivModDom h₂) :
    (g₁ - h₁).EquivModDom (g₂ - h₂) :=
  hg.add_congr hh.neg

/-- Every structural relabelling implies equivalence modulo domination. -/
theorem Relabelling.equivModDom {g h : PGame.{u}} (r : Relabelling g h) : g.EquivModDom h := by
  refine equivModDom_iff.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_, fun j ↦ ?_, fun j' ↦ ?_⟩
  · exact ⟨r.equivLeft i, (r.moveLeft i).le⟩
  · exact ⟨r.equivLeft.symm i', (r.moveLeftSymm i').symm.le⟩
  · exact ⟨r.equivRight j, (r.moveRightSymm j).symm.le⟩
  · exact ⟨r.equivRight.symm j', (r.moveRight j').le⟩

/-- Adjoining a dominated Left option preserves equivalence modulo domination. -/
theorem insertLeft_equivModDom_of_le_moveLeft {g g' : PGame.{u}} (i : g.LeftMoves)
    (h : g' ≤ g.moveLeft i) : (g.insertLeft g').EquivModDom g := by
  refine equivModDom_iff.mpr ⟨fun o ↦ ?_, fun k ↦ ⟨some k, ?_⟩,
    fun j ↦ ⟨j, le_rfl⟩, fun j ↦ ⟨j, le_rfl⟩⟩
  · cases o with
    | none => exact ⟨i, by simpa only [moveLeft_insertLeft_none] using h⟩
    | some k => exact ⟨k, by rw [moveLeft_insertLeft_some]⟩
  · rw [moveLeft_insertLeft_some]

/-- Adjoining a dominated Right option preserves equivalence modulo domination. -/
theorem insertRight_equivModDom_of_moveRight_le {g g'' : PGame.{u}} (j : g.RightMoves)
    (h : g.moveRight j ≤ g'') : (g.insertRight g'').EquivModDom g := by
  refine equivModDom_iff.mpr ⟨fun i ↦ ⟨i, le_rfl⟩, fun i ↦ ⟨i, le_rfl⟩,
    fun o ↦ ?_, fun k ↦ ⟨some k, ?_⟩⟩
  · cases o with
    | none => exact ⟨j, by simpa only [moveRight_insertRight_none] using h⟩
    | some k => exact ⟨k, by rw [moveRight_insertRight_some]⟩
  · rw [moveRight_insertRight_some]

/-- Restricting Left and Right move index types to subtypes retaining dominating Left options and
dominating Right options yields a pre-game equivalent modulo domination to `g`. -/
theorem subtype_equivModDom (g : PGame.{u}) {pL : g.LeftMoves → Prop} {pR : g.RightMoves → Prop}
    (hpL : ∀ i, ∃ i', pL i' ∧ g.moveLeft i ≤ g.moveLeft i')
    (hpR : ∀ j, ∃ j', pR j' ∧ g.moveRight j' ≤ g.moveRight j) :
    (mk {i // pL i} {j // pR j}
      (fun i ↦ g.moveLeft i.val) (fun j ↦ g.moveRight j.val)).EquivModDom g := by
  refine equivModDom_iff.mpr ⟨fun i ↦ ⟨i.val, le_rfl⟩, fun i ↦ ?_, fun j ↦ ⟨j.val, le_rfl⟩, fun j
      ↦ ?_⟩
  · obtain ⟨i', hi', hle⟩ := hpL i
    exact ⟨⟨i', hi'⟩, hle⟩
  · obtain ⟨j', hj', hle⟩ := hpR j
    exact ⟨⟨j', hj'⟩, hle⟩

/-- **Clow's Theorem (base congruence).** Equivalence modulo domination is preserved by ordinal sum
in the base (left) argument. -/
theorem EquivModDom.ordinalSum_left {g h : PGame.{u}} (hgh : g.EquivModDom h) (k : PGame.{u}) :
    (g.ordinalSum k).EquivModDom (h.ordinalSum k) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := equivModDom_iff.mp hgh
  refine Subsequent.induction k fun k ihk ↦ ?_
  refine equivModDom_iff.mpr
    ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ?_)⟩⟩
  · obtain ⟨i', hi'⟩ := h₁ i
    exact ⟨i', by rw [ordinalSum_moveLeft_inl, ordinalSum_moveLeft_inl]; exact hi'⟩
  · exact ⟨i', by
      rw [ordinalSum_moveLeft_inr, ordinalSum_moveLeft_inr]
      exact (ihk _ (Subsequent.moveLeft k i')).le⟩
  · obtain ⟨i₀, hi₀⟩ := h₂ i
    exact ⟨i₀, by rw [ordinalSum_moveLeft_inl, ordinalSum_moveLeft_inl]; exact hi₀⟩
  · exact ⟨i', by
      rw [ordinalSum_moveLeft_inr, ordinalSum_moveLeft_inr]
      exact (ihk _ (Subsequent.moveLeft k i')).ge⟩
  · obtain ⟨j', hj'⟩ := h₃ j
    exact ⟨j', by rw [ordinalSum_moveRight_inl, ordinalSum_moveRight_inl]; exact hj'⟩
  · exact ⟨j', by
      rw [ordinalSum_moveRight_inr, ordinalSum_moveRight_inr]
      exact (ihk _ (Subsequent.moveRight k j')).ge⟩
  · obtain ⟨j₀, hj₀⟩ := h₄ j
    exact ⟨j₀, by rw [ordinalSum_moveRight_inl, ordinalSum_moveRight_inl]; exact hj₀⟩
  · exact ⟨j', by
      rw [ordinalSum_moveRight_inr, ordinalSum_moveRight_inr]
      exact (ihk _ (Subsequent.moveRight k j')).le⟩

/-- **Clow's Theorem (subordinate congruence).** Equivalence modulo domination is preserved by
ordinal sum in the subordinate (right) argument. -/
theorem EquivModDom.ordinalSum_right {g h : PGame.{u}} (hgh : g.EquivModDom h) (k : PGame.{u}) :
    (k.ordinalSum g).EquivModDom (k.ordinalSum h) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := equivModDom_iff.mp hgh
  refine equivModDom_iff.mpr
    ⟨forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_leftMoves_ordinalSum.mpr ⟨fun i ↦ exists_leftMoves_ordinalSum.mpr (Or.inl ?_),
        fun i' ↦ exists_leftMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ?_)⟩,
     forall_rightMoves_ordinalSum.mpr ⟨fun j ↦ exists_rightMoves_ordinalSum.mpr (Or.inl ?_),
        fun j' ↦ exists_rightMoves_ordinalSum.mpr (Or.inr ?_)⟩⟩
  · exact ⟨i, by rw [ordinalSum_moveLeft_inl, ordinalSum_moveLeft_inl]⟩
  · obtain ⟨i'', hi''⟩ := h₁ i'
    exact ⟨i'', by
      rw [ordinalSum_moveLeft_inr, ordinalSum_moveLeft_inr]
      exact ordinalSum_le_ordinalSum_right k hi''⟩
  · exact ⟨i, by rw [ordinalSum_moveLeft_inl, ordinalSum_moveLeft_inl]⟩
  · obtain ⟨i₀, hi₀⟩ := h₂ i'
    exact ⟨i₀, by
      rw [ordinalSum_moveLeft_inr, ordinalSum_moveLeft_inr]
      exact ordinalSum_le_ordinalSum_right k hi₀⟩
  · exact ⟨j, by rw [ordinalSum_moveRight_inl, ordinalSum_moveRight_inl]⟩
  · obtain ⟨j'', hj''⟩ := h₃ j'
    exact ⟨j'', by
      rw [ordinalSum_moveRight_inr, ordinalSum_moveRight_inr]
      exact ordinalSum_le_ordinalSum_right k hj''⟩
  · exact ⟨j, by rw [ordinalSum_moveRight_inl, ordinalSum_moveRight_inl]⟩
  · obtain ⟨j₀, hj₀⟩ := h₄ j'
    exact ⟨j₀, by
      rw [ordinalSum_moveRight_inr, ordinalSum_moveRight_inr]
      exact ordinalSum_le_ordinalSum_right k hj₀⟩

/-- Congruence of `EquivModDom` in both arguments of `ordinalSum`. -/
theorem EquivModDom.ordinalSum_congr {g₁ g₂ h₁ h₂ : PGame.{u}}
    (hg : g₁.EquivModDom g₂) (hh : h₁.EquivModDom h₂) :
    (g₁.ordinalSum h₁).EquivModDom (g₂.ordinalSum h₂) :=
  (hg.ordinalSum_left h₁).trans (hh.ordinalSum_right g₂)

/-- `listOrdinalSum` preserves pairwise equivalence modulo domination. -/
theorem EquivModDom.listOrdinalSum {gs hs : List PGame.{u}} (h : List.Forall₂ EquivModDom gs hs) :
    (listOrdinalSum gs).EquivModDom (listOrdinalSum hs) := by
  induction h with
  | nil => exact EquivModDom.refl 0
  | @cons g h gs hs hgh _ ih =>
    exact (Relabelling.listOrdinalSumCons g gs).equivModDom.trans
      ((hgh.ordinalSum_congr ih).trans (Relabelling.listOrdinalSumCons h hs).symm.equivModDom)

/-- A pre-game `g` has a *reversible Left option* if some Left option `g.moveLeft i` admits a
Right option `(g.moveLeft i).moveRight j ≤ g`. -/
def HasReversibleLeft (g : PGame.{u}) : Prop :=
  ∃ (i : g.LeftMoves) (j : (g.moveLeft i).RightMoves), (g.moveLeft i).moveRight j ≤ g

/-- Definitional unfolding of `HasReversibleLeft`. -/
theorem hasReversibleLeft_def {g : PGame.{u}} :
    g.HasReversibleLeft =
      (∃ (i : g.LeftMoves) (j : (g.moveLeft i).RightMoves), (g.moveLeft i).moveRight j ≤ g) :=
  rfl

/-- Logical equivalence unfolding `HasReversibleLeft`. -/
theorem hasReversibleLeft_iff {g : PGame.{u}} :
    g.HasReversibleLeft ↔
      ∃ (i : g.LeftMoves) (j : (g.moveLeft i).RightMoves), (g.moveLeft i).moveRight j ≤ g :=
  Iff.rfl

/-- A pre-game `g` has a *reversible Right option* if some Right option `g.moveRight j` admits a
Left option `(g.moveRight j).moveLeft i ≥ g`. -/
def HasReversibleRight (g : PGame.{u}) : Prop :=
  ∃ (j : g.RightMoves) (i : (g.moveRight j).LeftMoves), g ≤ (g.moveRight j).moveLeft i

/-- Definitional unfolding of `HasReversibleRight`. -/
theorem hasReversibleRight_def {g : PGame.{u}} :
    g.HasReversibleRight =
      (∃ (j : g.RightMoves) (i : (g.moveRight j).LeftMoves), g ≤ (g.moveRight j).moveLeft i) :=
  rfl

/-- Logical equivalence unfolding `HasReversibleRight`. -/
theorem hasReversibleRight_iff {g : PGame.{u}} :
    g.HasReversibleRight ↔
      ∃ (j : g.RightMoves) (i : (g.moveRight j).LeftMoves), g ≤ (g.moveRight j).moveLeft i :=
  Iff.rfl

/-- A pre-game `g` has *no reversible options* if it has neither a reversible Left option nor a
reversible Right option. -/
def HasNoReversibleOptions (g : PGame.{u}) : Prop :=
  ¬ g.HasReversibleLeft ∧ ¬ g.HasReversibleRight

/-- Definitional unfolding of `HasNoReversibleOptions`. -/
theorem hasNoReversibleOptions_def {g : PGame.{u}} :
    g.HasNoReversibleOptions = (¬ g.HasReversibleLeft ∧ ¬ g.HasReversibleRight) := rfl

/-- Logical equivalence unfolding `HasNoReversibleOptions`. -/
theorem hasNoReversibleOptions_iff {g : PGame.{u}} :
    g.HasNoReversibleOptions ↔ ¬ g.HasReversibleLeft ∧ ¬ g.HasReversibleRight := Iff.rfl

/-- Universal characterization of `HasNoReversibleOptions` via `LF` on second-level options. -/
theorem hasNoReversibleOptions_iff_forall {g : PGame.{u}} :
    g.HasNoReversibleOptions ↔
      (∀ (i : g.LeftMoves) (j : (g.moveLeft i).RightMoves),
        LF g ((g.moveLeft i).moveRight j)) ∧
      (∀ (j : g.RightMoves) (i : (g.moveRight j).LeftMoves),
        LF ((g.moveRight j).moveLeft i) g) := by
  simp only [hasNoReversibleOptions_iff, hasReversibleLeft_iff, hasReversibleRight_iff,
    not_exists, lf_iff_not_ge]

/-- `0` has no reversible options. -/
theorem hasNoReversibleOptions_zero : (0 : PGame.{u}).HasNoReversibleOptions :=
  ⟨fun ⟨i, _⟩ ↦ i.elim, fun ⟨j, _⟩ ↦ j.elim⟩

/-- `1` has no reversible options. -/
theorem hasNoReversibleOptions_one : (1 : PGame.{u}).HasNoReversibleOptions :=
  ⟨fun ⟨i, j, _⟩ ↦ by rw [one_moveLeft] at j; exact j.elim, fun ⟨j, _⟩ ↦ j.elim⟩

/-- `star` has no reversible options. -/
theorem hasNoReversibleOptions_star : (star : PGame.{u}).HasNoReversibleOptions :=
  ⟨fun ⟨i, j, _⟩ ↦ by rw [star_moveLeft] at j; exact j.elim,
    fun ⟨j, i, _⟩ ↦ by rw [star_moveRight] at i; exact i.elim⟩

/-- `half = {0 | 1}` has no reversible options. -/
theorem hasNoReversibleOptions_half : (half : PGame.{u}).HasNoReversibleOptions := by
  refine ⟨fun ⟨i, j, _⟩ ↦ by rw [half_moveLeft] at j; exact j.elim, fun ⟨j, i, h⟩ ↦ ?_⟩
  revert i h
  rw [half_moveRight]
  intro i h
  rw [one_moveLeft] at h
  exact lt_irrefl (half : PGame.{u}) (h.trans_lt zero_lt_half)

/-- Structural relabelling preserves `HasNoReversibleOptions`. -/
theorem Relabelling.hasNoReversibleOptions_iff {g h : PGame.{u}} (r : Relabelling g h) :
    g.HasNoReversibleOptions ↔ h.HasNoReversibleOptions := by
  rw [hasNoReversibleOptions_iff_forall, hasNoReversibleOptions_iff_forall]
  refine and_congr ⟨fun hg i j ↦ ?_, fun hh i j ↦ ?_⟩ ⟨fun hg j i ↦ ?_, fun hh j i ↦ ?_⟩
  · have hi := r.moveLeftSymm i
    have hlf := hg (r.equivLeft.symm i) (hi.equivRight.symm j)
    exact (r.equiv.lf_congr (hi.moveRight j).equiv).mp hlf
  · have hi := r.moveLeft i
    have hlf := hh (r.equivLeft i) (hi.equivRight j)
    exact (r.equiv.lf_congr (hi.moveRightSymm j).equiv).mpr hlf
  · have hj := r.moveRight j
    have hlf := hg (r.equivRight.symm j) (hj.equivLeft.symm i)
    exact ((hj.moveLeftSymm i).equiv.lf_congr r.equiv).mp hlf
  · have hj := r.moveRightSymm j
    have hlf := hh (r.equivRight j) (hj.equivLeft i)
    exact ((hj.moveLeft i).equiv.lf_congr r.equiv).mpr hlf

/-- Negation preserves `HasNoReversibleOptions`. -/
@[simp, grind =]
theorem hasNoReversibleOptions_neg_iff {g : PGame.{u}} :
    (-g).HasNoReversibleOptions ↔ g.HasNoReversibleOptions := by
  rw [hasNoReversibleOptions_iff_forall, hasNoReversibleOptions_iff_forall]
  have hL :
      (∀ (j : (-g).LeftMoves) (i : ((-g).moveLeft j).RightMoves),
        LF (-g) (((-g).moveLeft j).moveRight i)) ↔
      (∀ (j : g.RightMoves) (i : (g.moveRight j).LeftMoves),
        LF ((g.moveRight j).moveLeft i) g) := by
    rw [forall_leftMoves_neg]
    refine forall_congr' fun j ↦ ?_
    have hmv : (-g).moveLeft (toLeftMovesNeg.symm j) = -(g.moveRight j) := moveLeft_neg g j
    rw [hmv, forall_rightMoves_neg]
    refine forall_congr' fun i ↦ ?_
    rw [moveRight_neg, lf_neg_iff]
  have hR :
      (∀ (i : (-g).RightMoves) (j : ((-g).moveRight i).LeftMoves),
        LF (((-g).moveRight i).moveLeft j) (-g)) ↔
      (∀ (i : g.LeftMoves) (j : (g.moveLeft i).RightMoves),
        LF g ((g.moveLeft i).moveRight j)) := by
    rw [forall_rightMoves_neg]
    refine forall_congr' fun i ↦ ?_
    have hmv : (-g).moveRight (toRightMovesNeg.symm i) = -(g.moveLeft i) := moveRight_neg g i
    rw [hmv, forall_leftMoves_neg]
    refine forall_congr' fun j ↦ ?_
    rw [moveLeft_neg, lf_neg_iff]
  exact (and_congr hL hR).trans and_comm

/-- **McKay's Theorem.** Two Conway-equivalent pre-games having no reversible options are
equivalent modulo domination. -/
theorem equivModDom_of_hasNoReversibleOptions {g k : PGame.{u}}
    (hg : g.HasNoReversibleOptions) (hk : k.HasNoReversibleOptions) (heq : g.Equiv k) :
    g.EquivModDom k := by
  rw [hasNoReversibleOptions_iff_forall] at hg hk
  refine equivModDom_iff.mpr ⟨fun i ↦ ?_, fun i' ↦ ?_, fun j ↦ ?_, fun j' ↦ ?_⟩
  · rcases lf_iff_exists_le.mp (moveLeft_lf_of_le heq.le i) with ⟨i', hi'⟩ | ⟨j, hj⟩
    · exact ⟨i', hi'⟩
    · exact False.elim (hg.1 i j (hj.trans heq.ge))
  · rcases lf_iff_exists_le.mp (moveLeft_lf_of_le heq.ge i') with ⟨i, hi⟩ | ⟨j', hj'⟩
    · exact ⟨i, hi⟩
    · exact False.elim (hk.1 i' j' (hj'.trans heq.le))
  · rcases lf_iff_exists_le.mp (lf_moveRight_of_le heq.ge j) with ⟨i, hi⟩ | ⟨j', hj'⟩
    · exact False.elim (hg.2 j i (heq.le.trans hi))
    · exact ⟨j', hj'⟩
  · rcases lf_iff_exists_le.mp (lf_moveRight_of_le heq.le j') with ⟨i', hi'⟩ | ⟨j, hj⟩
    · exact False.elim (hk.2 j' i' (heq.ge.trans hi'))
    · exact ⟨j, hj⟩

/-- **McKay's Congruence Corollary.** If `g` and `k` are Conway-equivalent pre-games with no
reversible options, then `g.ordinalSum h` and `k.ordinalSum h` are Conway-equivalent for every
subordinate pre-game `h`. -/
theorem ordinalSum_equiv_of_hasNoReversibleOptions {g k : PGame.{u}}
    (hg : g.HasNoReversibleOptions) (hk : k.HasNoReversibleOptions) (heq : g.Equiv k)
    (h : PGame.{u}) :
    (g.ordinalSum h).Equiv (k.ordinalSum h) :=
  ((equivModDom_of_hasNoReversibleOptions hg hk heq).ordinalSum_left h).equiv

/-- Concrete non-vacuity witness for dominated Left-option insertion on `1`:
`((1 : PGame).insertLeft (-1)).EquivModDom 1`. -/
theorem insertLeft_one_neg_one_equivModDom :
    ((1 : PGame.{u}).insertLeft (-1)).EquivModDom 1 :=
  insertLeft_equivModDom_of_le_moveLeft default (by rw [one_moveLeft]; exact neg_one_lt_zero.le)

/-- Concrete non-vacuity witness for dominated Left-option insertion on `star`:
`(star.insertLeft (-1)).EquivModDom star`. -/
theorem insertLeft_star_neg_one_equivModDom :
    (star.insertLeft (-1 : PGame.{u})).EquivModDom star :=
  insertLeft_equivModDom_of_le_moveLeft default (by rw [star_moveLeft]; exact neg_one_lt_zero.le)

/-- `{-1 | 1}` is Conway-equivalent to `0`. -/
theorem mk_neg_one_one_equiv_zero :
    (mk PUnit PUnit (fun _ ↦ (-1 : PGame.{u})) (fun _ ↦ (1 : PGame.{u}))).Equiv 0 := by
  rw [equiv_zero_iff]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · change LF (-1 : PGame.{u}) 0
    exact IsNumeric.lf_iff_lt.mpr neg_one_lt_zero
  · change LF (0 : PGame.{u}) 1
    exact IsNumeric.lf_iff_lt.mpr zero_lt_one

/-- `{-1 | 1}` is not equivalent modulo domination to `0`. -/
theorem not_mk_neg_one_one_equivModDom_zero :
    ¬ (mk PUnit PUnit (fun _ ↦ (-1 : PGame.{u})) (fun _ ↦ (1 : PGame.{u}))).EquivModDom 0 := by
  intro h
  obtain ⟨i', -⟩ := (equivModDom_iff.mp h).1 PUnit.unit
  exact i'.elim

/-- Even though `{-1 | 1}.Equiv 0`, `({-1 | 1}).ordinalSum 1` is not Conway-equivalent to
`0.ordinalSum 1`. -/
theorem not_ordinalSum_mk_neg_one_one_equiv :
    ¬ ((mk PUnit PUnit (fun _ ↦ (-1 : PGame.{u})) (fun _ ↦ (1 : PGame.{u}))).ordinalSum 1).Equiv
      ((0 : PGame.{u}).ordinalSum 1) := by
  intro heq
  let g : PGame.{u} := mk PUnit PUnit (fun _ ↦ (-1 : PGame.{u})) (fun _ ↦ (1 : PGame.{u}))
  have hle : (1 : PGame.{u}) ≤ g.ordinalSum 1 :=
    (zero_ordinalSum_equiv (1 : PGame.{u})).symm.le.trans heq.ge
  let j₀ : g.RightMoves := PUnit.unit
  have hlf : LF (g.ordinalSum 1) 1 := by
    have h := lf_moveRight (g.ordinalSum 1) (toRightMovesOrdinalSum.symm (Sum.inl j₀))
    rw [ordinalSum_moveRight_inl] at h
    exact h
  exact hlf hle

/-- Separation witness showing that Conway equivalence `Equiv` strictly coarsens equivalence
modulo domination `EquivModDom`. -/
theorem exists_equiv_not_equivModDom :
    ∃ g h : PGame.{u}, g.Equiv h ∧ ¬ g.EquivModDom h :=
  ⟨mk PUnit PUnit (fun _ ↦ -1) (fun _ ↦ 1), 0,
    mk_neg_one_one_equiv_zero, not_mk_neg_one_one_equivModDom_zero⟩

/-- Non-vacuity witness that pre-games with no reversible options exist. -/
theorem exists_hasNoReversibleOptions : ∃ g : PGame.{u}, g.HasNoReversibleOptions :=
  ⟨1, hasNoReversibleOptions_one⟩

/-- Witness that not every pre-game satisfies `HasNoReversibleOptions`. -/
theorem exists_not_hasNoReversibleOptions : ∃ g : PGame.{u}, ¬ g.HasNoReversibleOptions := by
  let g : PGame.{u} := mk PUnit PUnit (fun _ ↦ (-1 : PGame.{u})) (fun _ ↦ (1 : PGame.{u}))
  let i₀ : g.LeftMoves := PUnit.unit
  let j₀ : (g.moveLeft i₀).RightMoves :=
    toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves)
  refine ⟨g, fun h ↦ h.1 ⟨i₀, j₀, ?_⟩⟩
  change (-1 : PGame.{u}).moveRight (toRightMovesNeg.symm (default : (1 : PGame.{u}).LeftMoves)) ≤ g
  rw [moveRight_neg, one_moveLeft, neg_zero]
  exact mk_neg_one_one_equiv_zero.ge

end SetTheory.PGame
