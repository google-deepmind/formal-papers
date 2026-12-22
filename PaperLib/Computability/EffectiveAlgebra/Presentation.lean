module

public import PaperLib.Computability.EffectiveAlgebra.Congruence
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup

import PaperLib.Computability.Halting.CreativeProductive
import PaperLib.Computability.Simple.Hypersimple
import TauCeti.Computability.RE

/-!
# Effective Free Groups, Group Presentations, and the Word Problem

Canonical reduced-word effective encoding of free groups `FreeGroup α`, effective universal
property of `FreeGroup.lift`, the McKinsey--Rabin--Mal'cev four-way characterization of solvable
word problems on `PresentedGroup rels`, one-one degree realization via generator relators on
`FreeGroup ℕ`, and existence of computably enumerable group presentations whose word problems are
$\Sigma^0_1$ one-one complete or strictly intermediate (unsolvable yet not many-one complete).

## Main declarations

- Effective free groups: `FreeGroup.primReduce`, `FreeGroup.primToWord`,
  `FreeGroup.equivReducedWords`, `FreeGroup.primrec_primReduce`,
  `FreeGroup.primrecPred_isReduced_presentation`, `FreeGroup.instPrimcodable`,
  `FreeGroup.primrec_primToWord`, `FreeGroup.primrec_toWord`,
  `FreeGroup.primrec_mk`, `FreeGroup.primrec_of`, `FreeGroup.primrec_invRev_presentation`,
  `FreeGroup.primrec₂_mul`, `FreeGroup.primrec_inv`, `FreeGroup.instIsComputableGroup`,
  `FreeGroup.computable_lift`, `FreeGroup.computable_lift_iff`, `FreeGroup.computable_map`.
- Word problem & McKinsey--Rabin--Mal'cev characterization:
  `PresentedGroup.HasSolvableWordProblem`, `PresentedGroup.hasSolvableWordProblem_iff`,
  `PresentedGroup.hasSolvableWordProblem_iff_computablePred_normalClosure`,
  `PresentedGroup.rePred_mk_eq_one`, `PresentedGroup.rePred_mk_eq_one_of_finite`,
  `PresentedGroup.rePred_mk_eq_mk`, `PresentedGroup.computablePred_mk_eq_mk_iff`,
  `PresentedGroup.hasSolvableWordProblem_of_computable_factor`,
  `PresentedGroup.tfae_hasSolvableWordProblem`,
  `PresentedGroup.hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv`,
  `PresentedGroup.hasSolvableWordProblem_iff_exists_primcodable_factor`.
- Degree realization, complete & intermediate word problems:
  `PresentedGroup.natGenRelators`, `PresentedGroup.mk_natGenRelators_of_eq_one_iff`,
  `PresentedGroup.oneOneReducible_natGenRelators`,
  `PresentedGroup.rePred_mk_natGenRelators_eq_one_iff`,
  `PresentedGroup.hasSolvableWordProblem_natGenRelators_iff`,
  `PresentedGroup.isOneOneComplete_mk_natGenRelators_diagonalHaltingSet`,
  `PresentedGroup.exists_rePred_isOneOneComplete_wordProblem`,
  `PresentedGroup.exists_rePred_unsolvable_not_isManyOneComplete_wordProblem`,
  `PresentedGroup.exists_finite_nontrivial_hasSolvableWordProblem`.
-/

public section

open Encodable

universe u

/-! ### Effective Free Groups and Universal Property -/

namespace FreeGroup

section EffectiveEncoding

variable {α : Type*} [Primcodable α]

/-- Maximal signed-word reduction on `List (α × Bool)` over `[Primcodable α]`, defined using
`Encodable.decidableEqOfEncodable α` so no `[DecidableEq α]` binder is needed. -/
def primReduce (w : List (α × Bool)) : List (α × Bool) :=
  @FreeGroup.reduce α (Encodable.decidableEqOfEncodable α) w

/-- Definitional unfolding of `FreeGroup.primReduce`. -/
theorem primReduce_def (w : List (α × Bool)) :
    primReduce w = @FreeGroup.reduce α (Encodable.decidableEqOfEncodable α) w := (rfl)

/-- Under any `[DecidableEq α]`, `primReduce` agrees with `FreeGroup.reduce`. -/
@[simp, grind =] theorem primReduce_eq_reduce [DecidableEq α] (w : List (α × Bool)) :
    primReduce w = FreeGroup.reduce w := by
  rw [primReduce_def]; congr! 1

/-- Reducing the empty signed word yields the empty word. -/
@[simp, grind =] theorem primReduce_nil : primReduce ([] : List (α × Bool)) = [] := (rfl)

/-- Reducing a single signed letter leaves it unchanged. -/
@[simp, grind =] theorem primReduce_singleton (a : α × Bool) : primReduce [a] = [a] := (rfl)

/-- Recursive step equation for `FreeGroup.primReduce`. -/
theorem primReduce_cons (a : α × Bool) (w : List (α × Bool)) :
    primReduce (a :: w) =
      match primReduce w with
      | [] => [a]
      | b :: tl => if (encode a.1 == encode b.1) && (a.2 == !b.2) then tl else a :: b :: tl := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primReduce_eq_reduce, primReduce_eq_reduce, reduce.cons]
  cases reduce w with
  | nil => rfl
  | cons b tl =>
    dsimp only
    by_cases h : a.1 = b.1 ∧ a.2 = !b.2
    · simp [h]
    · have hf : ((encode a.1 == encode b.1) && (a.2 == !b.2)) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
          encode_injective.ne_iff]
        tauto
      simp [h, hf]

/-- Idempotence of `FreeGroup.primReduce`. -/
@[simp, grind =] theorem primReduce_idem (w : List (α × Bool)) :
    primReduce (primReduce w) = primReduce w :=
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  by simp

/-- Every `primReduce w` is a reduced signed word (`FreeGroup.IsReduced`). -/
theorem isReduced_primReduce (w : List (α × Bool)) : IsReduced (primReduce w) := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primReduce_eq_reduce, isReduced_iff_reduce_eq]
  exact reduce.idem

/-- A signed word `w` is reduced iff `primReduce w = w`. -/
theorem isReduced_iff_primReduce_eq {w : List (α × Bool)} :
    IsReduced w ↔ primReduce w = w := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primReduce_eq_reduce, isReduced_iff_reduce_eq]

/-- Two signed words have the same maximal reduction iff they represent the same element of
`FreeGroup α`. -/
theorem primReduce_eq_iff_mk_eq {v w : List (α × Bool)} :
    primReduce v = primReduce w ↔ mk v = mk w := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primReduce_eq_reduce, primReduce_eq_reduce]
  exact ⟨reduce.exact, reduce.sound⟩

/-- `mk (primReduce w) = mk w` for every signed word `w`. -/
@[simp, grind =] theorem mk_primReduce (w : List (α × Bool)) : mk (primReduce w) = mk w := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primReduce_eq_reduce]; exact reduce.self

/-- Canonical reduced-word representative of an element `x : FreeGroup α` on `[Primcodable α]`,
without requiring `[DecidableEq α]`. -/
def primToWord (x : FreeGroup α) : List (α × Bool) :=
  @FreeGroup.toWord α (Encodable.decidableEqOfEncodable α) x

/-- Definitional unfolding of `FreeGroup.primToWord`. -/
theorem primToWord_def (x : FreeGroup α) :
    x.primToWord = @FreeGroup.toWord α (Encodable.decidableEqOfEncodable α) x := (rfl)

/-- Under any `[DecidableEq α]`, `primToWord` agrees with `FreeGroup.toWord`. -/
@[simp, grind =] theorem primToWord_eq_toWord [DecidableEq α] (x : FreeGroup α) :
    x.primToWord = x.toWord := by
  rw [primToWord_def]; congr! 1

/-- The reduced word of `FreeGroup.mk w` is `primReduce w`. -/
@[simp, grind =] theorem primToWord_mk (w : List (α × Bool)) :
    (mk w).primToWord = primReduce w := (rfl)

/-- Re-quotienting `x.primToWord` recovers `x`. -/
@[simp, grind =] theorem mk_primToWord (x : FreeGroup α) : mk x.primToWord = x := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primToWord_eq_toWord]; exact mk_toWord

/-- `FreeGroup.primToWord` is injective. -/
theorem primToWord_injective :
    Function.Injective (primToWord : FreeGroup α → List (α × Bool)) :=
  Function.LeftInverse.injective mk_primToWord

/-- Two elements of `FreeGroup α` are equal iff their reduced words coincide. -/
@[simp, grind =] theorem primToWord_inj {x y : FreeGroup α} :
    x.primToWord = y.primToWord ↔ x = y := primToWord_injective.eq_iff

/-- The reduced word of the identity element `1 : FreeGroup α` is empty. -/
@[simp, grind =] theorem primToWord_one : (1 : FreeGroup α).primToWord = [] := (rfl)

/-- An element of `FreeGroup α` has empty reduced word iff it is `1`. -/
@[simp, grind =] theorem primToWord_eq_nil_iff {x : FreeGroup α} :
    x.primToWord = [] ↔ x = 1 := primToWord_injective.eq_iff' primToWord_one

/-- The reduced word of a generator `of a` is `[(a, true)]`. -/
@[simp, grind =] theorem primToWord_of (a : α) : (of a).primToWord = [(a, true)] := (rfl)

/-- Every `x.primToWord` is reduced (`FreeGroup.IsReduced`). -/
theorem isReduced_primToWord (x : FreeGroup α) : IsReduced x.primToWord := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  rw [primToWord_eq_toWord]; exact isReduced_toWord

/-- Applying `primReduce` to `x.primToWord` leaves it unchanged. -/
@[simp, grind =] theorem primReduce_primToWord (x : FreeGroup α) :
    primReduce x.primToWord = x.primToWord :=
  isReduced_iff_primReduce_eq.mp (isReduced_primToWord x)

/-- Group multiplication on `FreeGroup α` in reduced-word coordinates. -/
theorem primToWord_mul (x y : FreeGroup α) :
    (x * y).primToWord = primReduce (x.primToWord ++ y.primToWord) := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  simp [toWord_mul]

/-- Group inversion on `FreeGroup α` in reduced-word coordinates. -/
@[simp, grind =] theorem primToWord_inv (x : FreeGroup α) :
    x⁻¹.primToWord = invRev x.primToWord := by
  let _ : DecidableEq α := Encodable.decidableEqOfEncodable α
  simp [toWord_inv]

end EffectiveEncoding

/-- Canonical equivalence between `FreeGroup α` and `{w : List (α × Bool) // IsReduced w}`. -/
def equivReducedWords (α : Type*) [Primcodable α] :
    FreeGroup α ≃ {w : List (α × Bool) // IsReduced w} :=
  ⟨fun x ↦ ⟨x.primToWord, isReduced_primToWord x⟩, fun w ↦ mk w.val, mk_primToWord,
    fun w ↦ Subtype.ext ((primToWord_mk w.val).trans (isReduced_iff_primReduce_eq.mp w.property))⟩

/-- Definitional unfolding of `FreeGroup.equivReducedWords`. -/
theorem equivReducedWords_def (α : Type*) [Primcodable α] :
    equivReducedWords α =
      ⟨fun x ↦ ⟨x.primToWord, isReduced_primToWord x⟩, fun w ↦ mk w.val, mk_primToWord,
        fun w ↦ Subtype.ext ((primToWord_mk w.val).trans
            (isReduced_iff_primReduce_eq.mp w.property))⟩ :=
  (rfl)

section EffectiveEncodingOps

variable {α : Type*} [Primcodable α]

/-- Forward evaluation of `FreeGroup.equivReducedWords`. -/
theorem equivReducedWords_apply (x : FreeGroup α) :
    equivReducedWords α x = ⟨x.primToWord, isReduced_primToWord x⟩ := (rfl)

/-- The underlying reduced list of `equivReducedWords α x` is `x.primToWord`. -/
@[simp, grind =] theorem coe_equivReducedWords (x : FreeGroup α) :
    ((equivReducedWords α x) : List (α × Bool)) = x.primToWord := (rfl)

/-- Inverse evaluation of `FreeGroup.equivReducedWords` maps a reduced word `w` to `mk w.1`. -/
@[simp, grind =] theorem equivReducedWords_symm_apply
    (w : {w : List (α × Bool) // IsReduced w}) :
    (equivReducedWords α).symm w = mk w.val := (rfl)

private def reduceStep (hd1 : α × Bool) (ih : List (α × Bool)) : List (α × Bool) :=
  match ih with
  | [] => [hd1]
  | hd2 :: tl2 =>
    if (encode hd1.1 == encode hd2.1) && (hd1.2 == !hd2.2) then tl2 else hd1 :: hd2 :: tl2

/-- Maximal signed-word reduction `primReduce : List (α × Bool) → List (α × Bool)` is primitive
recursive on `[Primcodable α]`. -/
theorem primrec_primReduce : Primrec (primReduce : List (α × Bool) → List (α × Bool)) := by
  have hcond : Primrec fun q : (α × Bool) × ((α × Bool) × List (α × Bool)) ↦
      (encode q.1.1 == encode q.2.1.1) && (q.1.2 == !q.2.1.2) :=
    Primrec.and.comp
      (Primrec.beq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.encode.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.beq.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hcons : Primrec fun q : (α × Bool) × ((α × Bool) × List (α × Bool)) ↦
      if (encode q.1.1 == encode q.2.1.1) && (q.1.2 == !q.2.1.2) then q.2.2
      else q.1 :: q.2.1 :: q.2.2 :=
    (Primrec.cond hcond (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp Primrec.fst
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))).of_eq fun q ↦ by
      cases (encode q.1.1 == encode q.2.1.1) && (q.1.2 == !q.2.1.2) <;> rfl
  have hstep : Primrec fun p : List (α × Bool) × ((α × Bool) × List (α × Bool)) ↦
      reduceStep p.2.1 p.2.2 :=
    (Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
      (hcons.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂).of_eq
      fun p ↦ by rcases p with ⟨_, hd1, _ | ⟨hd2, tl2⟩⟩ <;> rfl
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) hstep.to₂).of_eq fun w ↦ ?_
  change List.foldr reduceStep [] w = primReduce w
  induction w with
  | nil => rfl
  | cons hd1 tl1 ih => rw [List.foldr_cons, ih, primReduce_cons]; rfl

/-- Computability of `FreeGroup.primReduce`. -/
theorem computable_primReduce : Computable (primReduce : List (α × Bool) → List (α × Bool)) :=
  primrec_primReduce.to_comp

/-- Under `[DecidableEq α]`, `FreeGroup.reduce` is primitive recursive. -/
theorem primrec_reduce_presentation [DecidableEq α] :
    Primrec (FreeGroup.reduce : List (α × Bool) → List (α × Bool)) :=
  primrec_primReduce.of_eq primReduce_eq_reduce

/-- The reduced-word predicate `FreeGroup.IsReduced` is primitive recursive on
`List (α × Bool)`. -/
theorem primrecPred_isReduced_presentation : PrimrecPred (IsReduced : List (α × Bool) → Prop) :=
  (Primrec.eq.comp primrec_primReduce Primrec.id).of_eq fun _ ↦ isReduced_iff_primReduce_eq.symm

/-- Constructive decidability of `FreeGroup.IsReduced` on `[Primcodable α]` via `primReduce`. -/
instance instDecidablePredIsReduced : DecidablePred (IsReduced : List (α × Bool) → Prop) :=
  fun w ↦ @decidable_of_iff' (IsReduced w) (primReduce w = w) isReduced_iff_primReduce_eq
    (@Encodable.decidableEqOfEncodable (List (α × Bool)) _ (primReduce w) w)

/-- Canonical `Primcodable` instance on reduced signed words `{w // IsReduced w}`. -/
instance instPrimcodableReducedWords : Primcodable {w : List (α × Bool) // IsReduced w} :=
  Primcodable.subtype primrecPred_isReduced_presentation

/-- Canonical `Primcodable` encoding of `FreeGroup α` via reduced signed words. -/
instance instPrimcodable : Primcodable (FreeGroup α) :=
  Primcodable.ofEquiv {w : List (α × Bool) // IsReduced w} (equivReducedWords α)

/-- Extracting the reduced-word representative `primToWord : FreeGroup α → List (α × Bool)` is
primitive recursive. -/
theorem primrec_primToWord : Primrec (primToWord : FreeGroup α → List (α × Bool)) :=
  (Primrec.subtypeVal.comp (Primrec.of_equiv (e := equivReducedWords α))).of_eq
    coe_equivReducedWords

/-- Computability of `FreeGroup.primToWord`. -/
theorem computable_primToWord : Computable (primToWord : FreeGroup α → List (α × Bool)) :=
  primrec_primToWord.to_comp

/-- Under `[DecidableEq α]`, `FreeGroup.toWord` is primitive recursive. -/
theorem primrec_toWord [DecidableEq α] : Primrec (toWord : FreeGroup α → List (α × Bool)) :=
  primrec_primToWord.of_eq primToWord_eq_toWord

/-- The word quotient map `FreeGroup.mk : List (α × Bool) → FreeGroup α` is primitive recursive. -/
theorem primrec_mk : Primrec (mk : List (α × Bool) → FreeGroup α) :=
  ((Primrec.of_equiv_symm (e := equivReducedWords α)).comp
    (Primrec.subtype_mk (h := isReduced_primReduce) primrec_primReduce)).of_eq mk_primReduce

/-- Computability of `FreeGroup.mk`. -/
theorem computable_mk : Computable (mk : List (α × Bool) → FreeGroup α) := primrec_mk.to_comp

/-- The generator insertion `FreeGroup.of : α → FreeGroup α` is primitive recursive. -/
theorem primrec_of : Primrec (of : α → FreeGroup α) :=
  primrec_mk.comp (Primrec.list_cons.comp (Primrec.id.pair (Primrec.const true))
    (Primrec.const []))

/-- Computability of `FreeGroup.of`. -/
theorem computable_of : Computable (of : α → FreeGroup α) := primrec_of.to_comp

/-- Formal word inversion `FreeGroup.invRev` is primitive recursive. -/
theorem primrec_invRev_presentation : Primrec (invRev : List (α × Bool) → List (α × Bool)) :=
  Primrec.list_reverse.comp
    (Primrec.list_map Primrec.id
      ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)

/-- Group multiplication on `FreeGroup α` is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ ((· * ·) : FreeGroup α → FreeGroup α → FreeGroup α) :=
  Primrec₂.mk <| (primrec_mk.comp (Primrec.list_append.comp
    (primrec_primToWord.comp Primrec.fst) (primrec_primToWord.comp Primrec.snd))).of_eq
    fun ⟨x, y⟩ ↦ by rw [← mul_mk, mk_primToWord, mk_primToWord]

/-- Group inversion on `FreeGroup α` is primitive recursive. -/
theorem primrec_inv : Primrec (Inv.inv : FreeGroup α → FreeGroup α) :=
  (primrec_mk.comp (primrec_invRev_presentation.comp primrec_primToWord)).of_eq fun x ↦ by
    rw [← inv_mk, mk_primToWord]

/-- For every `Primcodable` generator set `α`, `FreeGroup α` is a computable group. -/
instance instIsComputableGroup : IsComputableGroup (FreeGroup α) :=
  { computable_mul := primrec₂_mul.to_comp, computable_inv := primrec_inv.to_comp }

end EffectiveEncodingOps

section UniversalProperty

variable {α G : Type*} [Primcodable α] [Primcodable G] [Group G] [IsComputableGroup G]

/-- **Effective Universal Property of Free Groups**: for any computable group `G` and computable
generator map `f : α → G`, the induced homomorphism `FreeGroup.lift f : FreeGroup α →* G` is
computable. -/
theorem computable_lift {f : α → G} (hf : Computable f) : Computable (FreeGroup.lift f) := by
  have hletter : Computable₂ fun (_ : FreeGroup α) (p : α × Bool) ↦
      cond p.2 (f p.1) (f p.1)⁻¹ :=
    Computable.to₂ <| Computable.cond (Primrec.snd.to_comp.comp Computable.snd)
      (hf.comp (Primrec.fst.to_comp.comp Computable.snd))
      ((hf.comp (Primrec.fst.to_comp.comp Computable.snd)).inv)
  refine (Computable.list_prod (Computable.list_map computable_primToWord hletter)).of_eq
    fun x ↦ ?_
  conv_rhs => rw [← mk_primToWord x]
  rw [lift_mk]

/-- `FreeGroup.lift f : FreeGroup α →* G` is computable if and only if `f : α → G` is computable. -/
@[simp, grind =] theorem computable_lift_iff {f : α → G} :
    Computable (FreeGroup.lift f) ↔ Computable f :=
  ⟨fun h ↦ (h.comp computable_of).of_eq fun _ ↦ lift_apply_of, computable_lift⟩

/-- Functorial pushforward `FreeGroup.map g : FreeGroup α →* FreeGroup β` is computable whenever
`g : α → β` is computable. -/
theorem computable_map {β : Type*} [Primcodable β] {g : α → β} (hg : Computable g) :
    Computable (FreeGroup.map g) := by
  rw [map_eq_lift]; exact computable_lift (computable_of.comp hg)

end UniversalProperty

end FreeGroup

/-! ### Group Presentations, Word Problems, and McKinsey--Rabin--Mal'cev Characterization -/

namespace PresentedGroup

section General

variable {α : Type*} [Primcodable α]

/-- A group presentation `⟨α | rels⟩` (`PresentedGroup rels`) has **solvable word problem** if the
triviality predicate `w ↦ PresentedGroup.mk rels w = 1` is computable on `FreeGroup α`. -/
def HasSolvableWordProblem (rels : Set (FreeGroup α)) : Prop :=
  ComputablePred fun w : FreeGroup α ↦ mk rels w = 1

/-- Definitional unfolding of `PresentedGroup.HasSolvableWordProblem`. -/
theorem hasSolvableWordProblem_def (rels : Set (FreeGroup α)) :
    HasSolvableWordProblem rels = ComputablePred fun w : FreeGroup α ↦ mk rels w = 1 := (rfl)

/-- `HasSolvableWordProblem rels` unfolds to computability of `w ↦ mk rels w = 1`. -/
@[simp, grind =] theorem hasSolvableWordProblem_iff {rels : Set (FreeGroup α)} :
    HasSolvableWordProblem rels ↔ ComputablePred fun w : FreeGroup α ↦ mk rels w = 1 := Iff.rfl

/-- `HasSolvableWordProblem rels` holds iff membership in `Subgroup.normalClosure rels` is
computable on `FreeGroup α`. -/
theorem hasSolvableWordProblem_iff_computablePred_normalClosure {rels : Set (FreeGroup α)} :
    HasSolvableWordProblem rels ↔ ComputablePred (· ∈ Subgroup.normalClosure rels) :=
  ⟨fun h ↦ h.of_eq fun _ ↦ mk_eq_one_iff, fun h ↦ h.of_eq fun _ ↦ mk_eq_one_iff.symm⟩

/-- In any c.e.-presented group (`REPred (· ∈ rels)`), the word problem `{w | mk rels w = 1}` is
computably enumerable. -/
theorem rePred_mk_eq_one {rels : Set (FreeGroup α)} (hrels : REPred (· ∈ rels)) :
    REPred fun w : FreeGroup α ↦ mk rels w = 1 :=
  (Subgroup.rePred_normalClosure hrels).of_eq fun _ ↦ mk_eq_one_iff.symm

/-- Every finitely related group presentation over a `Primcodable` generator type has computably
enumerable word problem. -/
theorem rePred_mk_eq_one_of_finite {rels : Set (FreeGroup α)} (hrels : rels.Finite) :
    REPred fun w : FreeGroup α ↦ mk rels w = 1 :=
  rePred_mk_eq_one (PaperLib.REPred.finite hrels)

/-- Word equivalence `(u, v) ↦ mk rels u = mk rels v` is c.e. whenever `rels` is c.e. -/
theorem rePred_mk_eq_mk {rels : Set (FreeGroup α)} (hrels : REPred (· ∈ rels)) :
    REPred fun p : FreeGroup α × FreeGroup α ↦ mk rels p.1 = mk rels p.2 :=
  ((Subgroup.normalClosure rels).rePred_leftRel_iff.mpr
    (Subgroup.rePred_normalClosure hrels)).of_eq fun p ↦ by
    rw [QuotientGroup.leftRel_apply, ← mk_eq_one_iff (rels := rels), map_mul, map_inv,
      inv_mul_eq_one, eq_comm]

/-- Word equivalence `(u, v) ↦ mk rels u = mk rels v` is computable iff `rels` has solvable word
problem. -/
theorem computablePred_mk_eq_mk_iff {rels : Set (FreeGroup α)} :
    (ComputablePred fun p : FreeGroup α × FreeGroup α ↦ mk rels p.1 = mk rels p.2) ↔
      HasSolvableWordProblem rels := by
  have heq : ∀ p : FreeGroup α × FreeGroup α,
      (mk rels p.1 = mk rels p.2) ↔ (QuotientGroup.leftRel (Subgroup.normalClosure rels)) p.1 p.2 :=
    fun p ↦ by
      rw [QuotientGroup.leftRel_apply, ← mk_eq_one_iff, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  exact ⟨fun h ↦ hasSolvableWordProblem_iff_computablePred_normalClosure.mpr
      ((Subgroup.normalClosure rels).computablePred_leftRel_iff.mp (h.of_eq heq)),
    fun h ↦ ((Subgroup.normalClosure rels).computablePred_leftRel_iff.mpr
      (hasSolvableWordProblem_iff_computablePred_normalClosure.mp h)).of_eq fun p ↦ (heq p).symm⟩

/-- Universe-polymorphic converse obstruction: if `mk rels` factors injectively on classes through
any computable map `ψ : FreeGroup α → Q` into `[Primcodable Q]`, then `rels` has solvable word
problem. -/
theorem hasSolvableWordProblem_of_computable_factor {Q : Type*} [Primcodable Q]
    {rels : Set (FreeGroup α)} {ψ : FreeGroup α → Q} (hψ : Computable ψ)
    (hiff : ∀ u v, ψ u = ψ v ↔ mk rels u = mk rels v) : HasSolvableWordProblem rels :=
  computablePred_mk_eq_mk_iff.mp (computablePred_of_computable_quotient_factor hψ hiff)

end General

section Characterization

variable {α : Type u} [Primcodable α] (rels : Set (FreeGroup α))

/-- **McKinsey--Rabin--Mal'cev Word Problem Equivalence Theorem**: for any presentation
`rels : Set (FreeGroup α)` over `[Primcodable α]`, the following four conditions are equivalent:
1. `HasSolvableWordProblem rels` (`{w | mk rels w = 1}` is computable);
2. word equivalence `{(u, v) | mk rels u = mk rels v}` is computable on `FreeGroup α × FreeGroup α`;
3. `PresentedGroup rels` is isomorphic via some `Φ : PresentedGroup rels ≃* G` to a computable
   group `G : Type u` such that `Φ ∘ mk rels` is computable;
4. there exist a `Primcodable` carrier `Q : Type u` and a computable map `ψ : FreeGroup α → Q`
   satisfying `ψ u = ψ v ↔ mk rels u = mk rels v` for all `u, v`. -/
theorem tfae_hasSolvableWordProblem :
    [HasSolvableWordProblem rels,
     ComputablePred fun p : FreeGroup α × FreeGroup α ↦ mk rels p.1 = mk rels p.2,
     ∃ (G : Type u) (_ : Primcodable G) (_ : Group G) (_ : IsComputableGroup G)
       (Φ : PresentedGroup rels ≃* G), Computable (Φ ∘ mk rels),
     ∃ (Q : Type u) (_ : Primcodable Q) (ψ : FreeGroup α → Q),
       Computable ψ ∧ ∀ u v, ψ u = ψ v ↔ mk rels u = mk rels v].TFAE := by
  tfae_have 1 ↔ 2 := computablePred_mk_eq_mk_iff.symm
  tfae_have 1 → 3 := fun hsolv ↦ by
    have hN : ComputablePred (· ∈ Subgroup.normalClosure rels) :=
      hasSolvableWordProblem_iff_computablePred_normalClosure.mp hsolv
    let instP : Primcodable (PresentedGroup rels) :=
      (Subgroup.normalClosure rels).malcevPrimcodable hN
    have hCG : @IsComputableGroup (PresentedGroup rels) instP _ :=
      (Subgroup.normalClosure rels).isComputableGroup_quotient hN
    have hmk : @Computable _ _ _ instP (mk rels) :=
      (Subgroup.normalClosure rels).computable_mk'_malcevPrimcodable hN
    exact ⟨PresentedGroup rels, instP, inferInstance, hCG, MulEquiv.refl _, hmk⟩
  tfae_have 3 → 4 := fun ⟨G, instPG, _, _, Φ, hcomp⟩ ↦
    ⟨G, instPG, Φ ∘ mk rels, hcomp, fun _ _ ↦ Φ.injective.eq_iff⟩
  tfae_have 4 → 1 := fun ⟨_, _, _, hψ, hiff⟩ ↦ hasSolvableWordProblem_of_computable_factor hψ hiff
  tfae_finish

/-- Solvability of the word problem iff `PresentedGroup rels` admits a computable-group realization
with computable canonical projection. -/
theorem hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv :
    HasSolvableWordProblem rels ↔
      ∃ (G : Type u) (_ : Primcodable G) (_ : Group G) (_ : IsComputableGroup G)
        (Φ : PresentedGroup rels ≃* G), Computable (Φ ∘ mk rels) :=
  (tfae_hasSolvableWordProblem rels).out 1 3

/-- Solvability of the word problem iff `mk rels` admits a computable classifying map into a
`Primcodable` type. -/
theorem hasSolvableWordProblem_iff_exists_primcodable_factor :
    HasSolvableWordProblem rels ↔
      ∃ (Q : Type u) (_ : Primcodable Q) (ψ : FreeGroup α → Q),
        Computable ψ ∧ ∀ u v, ψ u = ψ v ↔ mk rels u = mk rels v :=
  (tfae_hasSolvableWordProblem rels).out 1 4

end Characterization

/-! ### One-One Degree Realization, Complete and Intermediate Unsolvable Word Problems -/

section DegreeRealization

/-- Canonical generator-relator set `R_A := {FreeGroup.of n | n ∈ A} ⊆ FreeGroup ℕ` encoding a
subset `A ⊆ ℕ` into a group presentation on `ℕ`. -/
def natGenRelators (A : Set ℕ) : Set (FreeGroup ℕ) := FreeGroup.of '' A

/-- Definitional unfolding of `PresentedGroup.natGenRelators`. -/
theorem natGenRelators_def (A : Set ℕ) : natGenRelators A = FreeGroup.of '' A := (rfl)

/-- Membership in `natGenRelators A` holds iff `w = FreeGroup.of n` for some `n ∈ A`. -/
@[grind =] theorem mem_natGenRelators_iff {A : Set ℕ} {w : FreeGroup ℕ} :
    w ∈ natGenRelators A ↔ ∃ n ∈ A, FreeGroup.of n = w := Iff.rfl

/-- A generator `FreeGroup.of n` belongs to `natGenRelators A` iff `n ∈ A`. -/
@[simp, grind =] theorem of_mem_natGenRelators_iff {A : Set ℕ} {n : ℕ} :
    FreeGroup.of n ∈ natGenRelators A ↔ n ∈ A := FreeGroup.of_injective.mem_set_image

private noncomputable def eraseGenHom (A : Set ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  let dec := Classical.decPred (· ∈ A)
  FreeGroup.lift fun n ↦ @ite _ (n ∈ A) (dec n) 1 (FreeGroup.of n)

private lemma eraseGenHom_of_mem {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    eraseGenHom A (.of n) = 1 := by
  classical dsimp only [eraseGenHom]; rw [FreeGroup.lift_apply_of]
  exact @ite_eq_left_iff _ _ (Classical.decPred _ n) _ _ |>.mpr fun h ↦ (h hn).elim

private lemma eraseGenHom_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    eraseGenHom A (.of n) = .of n := by
  classical dsimp only [eraseGenHom]; rw [FreeGroup.lift_apply_of]
  exact @ite_eq_right_iff _ _ (Classical.decPred _ n) _ _ |>.mpr fun h ↦ (hn h).elim

private lemma mk_eraseGenHom_eq_mk (A : Set ℕ) (w : FreeGroup ℕ) :
    mk (natGenRelators A) (eraseGenHom A w) = mk (natGenRelators A) w := by
  refine FreeGroup.induction_on w (by simp) (fun n ↦ ?_) (fun n ih ↦ by simp [ih])
    (fun x y ihx ihy ↦ by simp [ihx, ihy])
  by_cases hn : n ∈ A
  · rw [eraseGenHom_of_mem hn, map_one, eq_comm]
    exact one_of_mem (of_mem_natGenRelators_iff.mpr hn)
  · rw [eraseGenHom_of_notMem hn]

private lemma normalClosure_natGenRelators_eq_ker (A : Set ℕ) :
    Subgroup.normalClosure (natGenRelators A) = (eraseGenHom A).ker := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨n, hn, rfl⟩
    exact MonoidHom.mem_ker.mpr (eraseGenHom_of_mem hn)
  · intro w hw
    rw [← mk_eq_one_iff, ← mk_eraseGenHom_eq_mk A w, MonoidHom.mem_ker.mp hw, map_one]

/-- A generator `FreeGroup.of n` vanishes in `PresentedGroup (natGenRelators A)` iff `n ∈ A`. -/
@[simp, grind =] theorem mk_natGenRelators_of_eq_one_iff {A : Set ℕ} {n : ℕ} :
    mk (natGenRelators A) (FreeGroup.of n) = 1 ↔ n ∈ A := by
  rw [mk_eq_one_iff, normalClosure_natGenRelators_eq_ker, MonoidHom.mem_ker]
  by_cases hn : n ∈ A
  · simp [eraseGenHom_of_mem hn, hn]
  · simp [eraseGenHom_of_notMem hn, hn, FreeGroup.of_ne_one]

/-- Every subset `A ⊆ ℕ` is one-one reducible to the word problem of `natGenRelators A` via
`FreeGroup.of`. -/
theorem oneOneReducible_natGenRelators (A : Set ℕ) :
    OneOneReducible (· ∈ A) (fun w : FreeGroup ℕ ↦ mk (natGenRelators A) w = 1) :=
  ⟨FreeGroup.of, FreeGroup.computable_of, FreeGroup.of_injective,
    fun _ ↦ mk_natGenRelators_of_eq_one_iff.symm⟩

/-- `natGenRelators A` is c.e. in `FreeGroup ℕ` if and only if `A` is c.e. in `ℕ`. -/
@[simp, grind =] theorem rePred_natGenRelators_iff {A : Set ℕ} :
    REPred (· ∈ natGenRelators A) ↔ REPred (· ∈ A) :=
  ⟨fun h ↦ (PaperLib.REPred.preimage FreeGroup.computable_of h).of_eq
      fun _ ↦ of_mem_natGenRelators_iff,
   fun h ↦ PaperLib.REPred.image h FreeGroup.computable_of⟩

/-- The word problem of `PresentedGroup (natGenRelators A)` is c.e. if and only if `A` is c.e. -/
theorem rePred_mk_natGenRelators_eq_one_iff {A : Set ℕ} :
    (REPred fun w : FreeGroup ℕ ↦ mk (natGenRelators A) w = 1) ↔ REPred (· ∈ A) :=
  ⟨fun h ↦ h.of_oneOneReducible (oneOneReducible_natGenRelators A),
   fun h ↦ rePred_mk_eq_one (rePred_natGenRelators_iff.mpr h)⟩

/-- `PresentedGroup (natGenRelators A)` has solvable word problem if and only if `A` is
computable. -/
theorem hasSolvableWordProblem_natGenRelators_iff {A : Set ℕ} :
    HasSolvableWordProblem (natGenRelators A) ↔ ComputablePred (· ∈ A) := by
  refine ⟨fun h ↦ ComputablePred.computable_of_oneOneReducible
    (oneOneReducible_natGenRelators A) h, fun hA ↦ ?_⟩
  let decA := hA.choose
  have hdec : Computable fun n : ℕ ↦ @decide (n ∈ A) (decA n) := hA.choose_spec
  let g : ℕ → FreeGroup ℕ := fun n ↦ if @decide (n ∈ A) (decA n) then 1 else FreeGroup.of n
  have hg : Computable g :=
    (Computable.cond hdec (Computable.const 1) FreeGroup.computable_of).of_eq fun n ↦ by
      dsimp only [g]; cases @decide (n ∈ A) (decA n) <;> rfl
  have heq : FreeGroup.lift g = eraseGenHom A := by
    ext n; simp only [FreeGroup.lift_apply_of, g]
    by_cases hn : n ∈ A
    · rw [eraseGenHom_of_mem hn]; simp [hn]
    · rw [eraseGenHom_of_notMem hn]; simp [hn]
  have hker : ComputablePred (· ∈ Subgroup.normalClosure (natGenRelators A)) := by
    rw [normalClosure_natGenRelators_eq_ker, ← heq]
    exact (FreeGroup.lift g).computablePred_mem_ker (FreeGroup.computable_lift hg)
  exact hasSolvableWordProblem_iff_computablePred_normalClosure.mpr hker

/-- **$\Sigma^0_1$ One-One Complete Word Problem**: for the diagonal halting set
`K = Nat.Partrec.diagonalHaltingSet`, `natGenRelators K` is c.e. and its word problem is
$\Sigma^0_1$ one-one complete (hence c.e. and unsolvable). -/
theorem isOneOneComplete_mk_natGenRelators_diagonalHaltingSet :
    REPred.IsOneOneComplete
      (fun w : FreeGroup ℕ ↦ mk (natGenRelators Nat.Partrec.diagonalHaltingSet) w = 1) :=
  REPred.isOneOneComplete_iff.mpr
    ⟨rePred_mk_natGenRelators_eq_one_iff.mpr PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet,
     fun _ hp ↦ (Nat.Partrec.isOneOneComplete_diagonalHaltingSet.oneOneReducible hp).trans
       (oneOneReducible_natGenRelators Nat.Partrec.diagonalHaltingSet)⟩

/-- Existence of a c.e.-presented group on `ℕ` whose word problem is c.e., unsolvable, and
$\Sigma^0_1$ one-one complete. -/
theorem exists_rePred_isOneOneComplete_wordProblem :
    ∃ R : Set (FreeGroup ℕ),
      REPred (· ∈ R) ∧ (REPred fun w : FreeGroup ℕ ↦ mk R w = 1) ∧
      ¬ HasSolvableWordProblem R ∧
      REPred.IsOneOneComplete (fun w : FreeGroup ℕ ↦ mk R w = 1) :=
  ⟨natGenRelators Nat.Partrec.diagonalHaltingSet,
   rePred_natGenRelators_iff.mpr PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet,
   isOneOneComplete_mk_natGenRelators_diagonalHaltingSet.rePred,
   isOneOneComplete_mk_natGenRelators_diagonalHaltingSet.isManyOneComplete.not_computablePred,
   isOneOneComplete_mk_natGenRelators_diagonalHaltingSet⟩

private def sublistsAux : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: L => sublistsAux L ++ (sublistsAux L).map (a :: ·)

private lemma mem_sublistsAux_filter (L : List ℕ) (p : ℕ → Bool) :
    L.filter p ∈ sublistsAux L := by
  induction L with
  | nil => simp [sublistsAux]
  | cons a L ih =>
    simp only [List.filter_cons, sublistsAux, List.mem_append, List.mem_map]
    cases p a
    · exact Or.inl ih
    · exact Or.inr ⟨L.filter p, ih, rfl⟩

private lemma primrec_sublistsAux : Primrec sublistsAux := by
  let step : List ℕ × (ℕ × List (List ℕ)) → List (List ℕ) :=
    fun q ↦ q.2.2 ++ q.2.2.map (q.2.1 :: ·)
  have hmap : Primrec fun p : ℕ × List (List ℕ) ↦ p.2.map (p.1 :: ·) :=
    Primrec.list_map Primrec.snd
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec step :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (hmap.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) hstep.to₂).of_eq fun L ↦ ?_
  change List.foldr (fun b s ↦ s ++ s.map (b :: ·)) [[]] L = sublistsAux L
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, ih]; rfl

private lemma eraseGenHom_eq_on_toWord {A B : Set ℕ} {w : FreeGroup ℕ}
    (hAB : ∀ p ∈ w.toWord, (p.1 ∈ A ↔ p.1 ∈ B)) :
    eraseGenHom A w = eraseGenHom B w := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  dsimp only [eraseGenHom]
  rw [FreeGroup.lift_mk, FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  by_cases hpA : p.1 ∈ A
  · have hpB : p.1 ∈ B := (hAB p hp).mp hpA
    simp [hpA, hpB]
  · have hpB : p.1 ∉ B := mt (hAB p hp).mpr hpA
    simp [hpA, hpB]

private lemma mem_normalClosure_natGenRelators_iff_sublistsAux {A : Set ℕ} (w : FreeGroup ℕ) :
    w ∈ Subgroup.normalClosure (natGenRelators A) ↔
      ∃ F ∈ sublistsAux (w.toWord.map Prod.fst),
        FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) w = 1 ∧
        ∀ n ∈ F, n ∈ A := by
  constructor
  · intro hw
    classical
    let F : List ℕ := (w.toWord.map Prod.fst).filter (fun n ↦ decide (n ∈ A))
    have hsub : F ∈ sublistsAux (w.toWord.map Prod.fst) := mem_sublistsAux_filter _ _
    have hEq : FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) w =
        eraseGenHom A w := by
      have h1 : FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) =
          eraseGenHom {n | n ∈ F} := by
        ext n; simp only [FreeGroup.lift_apply_of]
        by_cases h : n ∈ F
        · rw [eraseGenHom_of_mem h]; simp [h]
        · rw [eraseGenHom_of_notMem h]; simp [h]
      rw [h1]
      refine eraseGenHom_eq_on_toWord fun p hp ↦ ?_
      have hmem : p.1 ∈ w.toWord.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hp
      exact ⟨fun hF ↦ by simpa [F] using (List.mem_filter.mp hF).2,
        fun hpA ↦ List.mem_filter.mpr ⟨hmem, decide_eq_true hpA⟩⟩
    refine ⟨F, hsub, ?_, fun n hn ↦ by simpa [F] using (List.mem_filter.mp hn).2⟩
    rw [hEq]
    exact MonoidHom.mem_ker.mp (normalClosure_natGenRelators_eq_ker A ▸ hw)
  · rintro ⟨F, -, hlift, hFA⟩
    have hmono : Subgroup.normalClosure (natGenRelators {n | n ∈ F}) ≤
        Subgroup.normalClosure (natGenRelators A) :=
      Subgroup.normalClosure_mono (Set.image_mono hFA)
    refine hmono ?_
    rw [normalClosure_natGenRelators_eq_ker, MonoidHom.mem_ker]
    have h1 : eraseGenHom {n | n ∈ F} =
        FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) := by
      ext n; simp only [FreeGroup.lift_apply_of]
      by_cases h : n ∈ F
      · rw [eraseGenHom_of_mem h]; simp [h]
      · rw [eraseGenHom_of_notMem h]; simp [h]
    rw [h1]; exact hlift

private lemma exists_semirecursive_selectors_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (σ_or σ_and : ℕ → ℕ → ℕ), Computable₂ σ_or ∧ Computable₂ σ_and ∧
      (∀ a b, (a ∈ TauCeti.dekkerDeficiency f ∨ b ∈ TauCeti.dekkerDeficiency f) ↔
        σ_or a b ∈ TauCeti.dekkerDeficiency f) ∧
      (∀ a b, (a ∈ TauCeti.dekkerDeficiency f ∧ b ∈ TauCeti.dekkerDeficiency f) ↔
        σ_and a b ∈ TauCeti.dekkerDeficiency f) := by
  classical
  have hrel : ComputablePred fun p : ℕ × ℕ ↦ p.1 < p.2 ∧ f p.2 < f p.1 :=
    Primrec.nat_lt.computablePred.and
      ((Primrec.nat_lt.decide.to_comp.comp
        (hf.comp Computable.snd) (hf.comp Computable.fst)).computablePred)
  have hex : ComputablePred fun p : ℕ × ℕ ↦ ∃ m < p.2 + 1, p.1 < m ∧ f m < f p.1 :=
    ((ComputablePred.exists_lt (p := fun a m ↦ a < m ∧ f m < f a) hrel).decide.comp
      (Computable.fst.pair (Primrec.succ.to_comp.comp Computable.snd))).computablePred
  let stepOr : ℕ → ℕ → ℕ := fun a b ↦ if ∃ m < b + 1, a < m ∧ f m < f a then a else b
  let stepAnd : ℕ → ℕ → ℕ := fun a b ↦ if ∃ m < b + 1, a < m ∧ f m < f a then b else a
  have hstepOr : Computable₂ stepOr :=
    Computable₂.mk <| (Computable.cond hex.decide Computable.fst Computable.snd).of_eq
      fun ⟨a, b⟩ ↦ by
        change (bif @decide (∃ m < b + 1, a < m ∧ f m < f a) _ then a else b) = stepOr a b
        dsimp only [stepOr]; by_cases h : ∃ m < b + 1, a < m ∧ f m < f a
        · rw [decide_eq_true h, Bool.cond_true, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        · rw [decide_eq_false h, Bool.cond_false, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
  have hstepAnd : Computable₂ stepAnd :=
    Computable₂.mk <| (Computable.cond hex.decide Computable.snd Computable.fst).of_eq
      fun ⟨a, b⟩ ↦ by
        change (bif @decide (∃ m < b + 1, a < m ∧ f m < f a) _ then b else a) = stepAnd a b
        dsimp only [stepAnd]; by_cases h : ∃ m < b + 1, a < m ∧ f m < f a
        · rw [decide_eq_true h, Bool.cond_true, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        · rw [decide_eq_false h, Bool.cond_false, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
  let σ_or : ℕ → ℕ → ℕ := fun a b ↦ if a ≤ b then stepOr a b else stepOr b a
  let σ_and : ℕ → ℕ → ℕ := fun a b ↦ if a ≤ b then stepAnd a b else stepAnd b a
  have hle : Computable fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2) := Primrec.nat_le.decide.to_comp
  have hσ_or : Computable₂ σ_or := Computable₂.mk <|
    (Computable.cond hle (hstepOr.comp Computable.fst Computable.snd)
      (hstepOr.comp Computable.snd Computable.fst)).of_eq fun ⟨a, b⟩ ↦ by
        change (bif decide (a ≤ b) then stepOr a b else stepOr b a) = σ_or a b
        dsimp only [σ_or]; by_cases h : a ≤ b
        · rw [decide_eq_true h, Bool.cond_true, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        · rw [decide_eq_false h, Bool.cond_false, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
  have hσ_and : Computable₂ σ_and := Computable₂.mk <|
    (Computable.cond hle (hstepAnd.comp Computable.fst Computable.snd)
      (hstepAnd.comp Computable.snd Computable.fst)).of_eq fun ⟨a, b⟩ ↦ by
        change (bif decide (a ≤ b) then stepAnd a b else stepAnd b a) = σ_and a b
        dsimp only [σ_and]; by_cases h : a ≤ b
        · rw [decide_eq_true h, Bool.cond_true, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        · rw [decide_eq_false h, Bool.cond_false, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
  have hordered : ∀ {a b : ℕ}, a ≤ b →
      ((a ∈ TauCeti.dekkerDeficiency f ∨ b ∈ TauCeti.dekkerDeficiency f) ↔
        stepOr a b ∈ TauCeti.dekkerDeficiency f) ∧
      ((a ∈ TauCeti.dekkerDeficiency f ∧ b ∈ TauCeti.dekkerDeficiency f) ↔
        stepAnd a b ∈ TauCeti.dekkerDeficiency f) := by
    intro a b hab
    by_cases htest : ∃ m < b + 1, a < m ∧ f m < f a
    · have haD : a ∈ TauCeti.dekkerDeficiency f :=
        let ⟨m, _, ham, hfma⟩ := htest; TauCeti.mem_dekkerDeficiency.mpr ⟨m, ham, hfma⟩
      have hor_eq : stepOr a b = a := ite_eq_left_iff.mpr fun h ↦ (h htest).elim
      have hand_eq : stepAnd a b = b := ite_eq_left_iff.mpr fun h ↦ (h htest).elim
      rw [hor_eq, hand_eq]
      exact ⟨⟨fun _ ↦ haD, Or.inl⟩, ⟨fun h ↦ h.2, fun hb ↦ ⟨haD, hb⟩⟩⟩
    · have himp : a ∈ TauCeti.dekkerDeficiency f → b ∈ TauCeti.dekkerDeficiency f := fun ha ↦ by
        obtain ⟨m, ham, hfma⟩ := TauCeti.mem_dekkerDeficiency.mp ha
        have hbm : b < m := by by_contra hle'; exact htest ⟨m, by omega, ham, hfma⟩
        have hfab : f a ≤ f b := by
          rcases hab.eq_or_lt with rfl | hlt
          · exact le_rfl
          · by_contra hlt'; exact htest ⟨b, by omega, hlt, not_le.mp hlt'⟩
        exact TauCeti.mem_dekkerDeficiency.mpr ⟨m, hbm, hfma.trans_le hfab⟩
      have hor_eq : stepOr a b = b := ite_eq_right_iff.mpr fun h ↦ (htest h).elim
      have hand_eq : stepAnd a b = a := ite_eq_right_iff.mpr fun h ↦ (htest h).elim
      rw [hor_eq, hand_eq]
      exact ⟨⟨fun h ↦ h.elim himp id, Or.inr⟩, ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, himp ha⟩⟩⟩
  refine ⟨σ_or, σ_and, hσ_or, hσ_and, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · by_cases hab : a ≤ b
    · simpa [σ_or, hab] using (hordered hab).1
    · simpa [σ_or, hab, or_comm] using (hordered (le_of_not_ge hab)).1
  · by_cases hab : a ≤ b
    · simpa [σ_and, hab] using (hordered hab).2
    · simpa [σ_and, hab, and_comm] using (hordered (le_of_not_ge hab)).2

private lemma computable_eraseListLift :
    Computable₂ (fun (F : List ℕ) (w : FreeGroup ℕ) ↦
      FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else FreeGroup.of n) w) := by
  have hmem : PrimrecRel fun (F : List ℕ) (n : ℕ) ↦ n ∈ F :=
    (PrimrecRel.exists_mem_list Primrec.eq.primrecRel).of_eq fun _ _ ↦ by simp [eq_comm]
  have hgen : Computable₂ fun (F : List ℕ) (n : ℕ) ↦
      if n ∈ F then (1 : FreeGroup ℕ) else FreeGroup.of n :=
    Computable₂.mk <| (Computable.cond hmem.decide.to_comp (Computable.const 1)
      (FreeGroup.computable_of.comp Computable.snd)).of_eq fun ⟨F, n⟩ ↦ by
      by_cases h : n ∈ F <;> simp [h]
  have hletter : Computable₂ fun (q : List ℕ × FreeGroup ℕ) (p : ℕ × Bool) ↦
      cond p.2 (if p.1 ∈ q.1 then (1 : FreeGroup ℕ) else FreeGroup.of p.1)
        (if p.1 ∈ q.1 then (1 : FreeGroup ℕ) else FreeGroup.of p.1)⁻¹ := by
    have hval : Computable fun r : (List ℕ × FreeGroup ℕ) × (ℕ × Bool) ↦
        if r.2.1 ∈ r.1.1 then (1 : FreeGroup ℕ) else FreeGroup.of r.2.1 :=
      hgen.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
    exact Computable.to₂ <| Computable.cond (Primrec.snd.to_comp.comp Computable.snd) hval hval.inv
  refine Computable₂.mk <| (Computable.list_prod
    (Computable.list_map (FreeGroup.primrec_toWord.to_comp.comp Computable.snd) hletter)).of_eq
    fun ⟨F, w⟩ ↦ ?_
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]

private lemma manyOneReducible_wordProblem_dekkerDeficiency {f : ℕ → ℕ} (hf : Computable f)
    (d₁ d₀ : ℕ) (hd₁ : d₁ ∈ TauCeti.dekkerDeficiency f)
    (hd₀ : d₀ ∉ TauCeti.dekkerDeficiency f) :
    (fun w : FreeGroup ℕ ↦ mk (natGenRelators (TauCeti.dekkerDeficiency f)) w = 1) ≤₀
      (· ∈ TauCeti.dekkerDeficiency f) := by
  obtain ⟨σ_or, σ_and, hσ_or, hσ_and, hor_iff, hand_iff⟩ :=
    exists_semirecursive_selectors_dekkerDeficiency hf
  let conjList : List ℕ → ℕ := fun F ↦ F.foldr σ_and d₁
  have hconj_comp : Computable conjList := Computable.list_foldr hσ_and d₁
  have hconj_iff : ∀ F : List ℕ,
      conjList F ∈ TauCeti.dekkerDeficiency f ↔ ∀ n ∈ F, n ∈ TauCeti.dekkerDeficiency f := by
    intro F; induction F with
    | nil => simp [conjList, hd₁]
    | cons a F ih => simp [conjList, ← hand_iff, ih]
  let clauseCode : FreeGroup ℕ → List ℕ → ℕ := fun w F ↦
    if FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) w = 1
    then conjList F else d₀
  have hclause_comp : Computable₂ clauseCode := by
    have heq1 : ComputablePred fun p : FreeGroup ℕ × List ℕ ↦
        FreeGroup.lift (fun n : ℕ ↦ if n ∈ p.2 then (1 : FreeGroup ℕ) else .of n) p.1 = 1 :=
      (computable_eraseListLift.comp Computable.snd Computable.fst).computablePred_eq
        (Computable.const 1)
    exact Computable₂.mk <| (Computable.cond heq1.decide
      (hconj_comp.comp Computable.snd) (Computable.const d₀)).of_eq fun ⟨w, F⟩ ↦ by
      dsimp only [clauseCode]
      by_cases h :
          FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) w = 1 <;>
        simp [h]
  have hclause_iff : ∀ (w : FreeGroup ℕ) (F : List ℕ),
      clauseCode w F ∈ TauCeti.dekkerDeficiency f ↔
        (FreeGroup.lift (fun n : ℕ ↦ if n ∈ F then (1 : FreeGroup ℕ) else .of n) w = 1 ∧
          ∀ n ∈ F, n ∈ TauCeti.dekkerDeficiency f) := by
    intro w F; dsimp only [clauseCode]
    split_ifs with h
    · simp [h, hconj_iff]
    · simp [h, hd₀]
  let candSublists : FreeGroup ℕ → List (List ℕ) :=
    fun w ↦ sublistsAux (w.toWord.map Prod.fst)
  have hcand_comp : Computable candSublists :=
    (primrec_sublistsAux.comp
      (Primrec.list_map FreeGroup.primrec_toWord
        (Primrec.fst.comp Primrec.snd).to₂)).to_comp
  let disjList : List ℕ → ℕ := fun L ↦ L.foldr σ_or d₀
  have hdisj_comp : Computable disjList := Computable.list_foldr hσ_or d₀
  have hdisj_iff : ∀ L : List ℕ,
      disjList L ∈ TauCeti.dekkerDeficiency f ↔ ∃ x ∈ L, x ∈ TauCeti.dekkerDeficiency f := by
    intro L; induction L with
    | nil => simp [disjList, hd₀]
    | cons a L ih => simp [disjList, ← hor_iff, ih]
  let ρ : FreeGroup ℕ → ℕ := fun w ↦ disjList ((candSublists w).map (clauseCode w))
  have hρ_comp : Computable ρ := hdisj_comp.comp (Computable.list_map hcand_comp hclause_comp)
  refine ⟨ρ, hρ_comp, fun w ↦ ?_⟩
  change mk (natGenRelators (TauCeti.dekkerDeficiency f)) w = 1 ↔ ρ w ∈ TauCeti.dekkerDeficiency f
  rw [mk_eq_one_iff, mem_normalClosure_natGenRelators_iff_sublistsAux]
  dsimp only [ρ]
  rw [hdisj_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨F, hF, h1, h2⟩
    exact ⟨clauseCode w F, ⟨F, hF, rfl⟩, (hclause_iff w F).mpr ⟨h1, h2⟩⟩
  · rintro ⟨_, ⟨F, hF, rfl⟩, hmem⟩
    exact ⟨F, hF, ((hclause_iff w F).mp hmem).1, ((hclause_iff w F).mp hmem).2⟩

/-- **Intermediate Unsolvable Word Problem**: there exists a c.e.-presented group on `ℕ` whose word
problem is computably enumerable and unsolvable, yet not many-one complete (in particular, the
diagonal halting set `Nat.Partrec.diagonalHaltingSet` is not many-one reducible to it). -/
theorem exists_rePred_unsolvable_not_isManyOneComplete_wordProblem :
    ∃ R : Set (FreeGroup ℕ),
      REPred (· ∈ R) ∧
      (REPred fun w : FreeGroup ℕ ↦ mk R w = 1) ∧
      ¬ HasSolvableWordProblem R ∧
      ¬ REPred.IsManyOneComplete (fun w : FreeGroup ℕ ↦ mk R w = 1) ∧
      ¬ ((· ∈ Nat.Partrec.diagonalHaltingSet) ≤₀ (fun w : FreeGroup ℕ ↦ mk R w = 1)) := by
  have hPostInf : TauCeti.postSimpleSet.Infinite := fun hfin ↦
    TauCeti.simple_postSimpleSet.not_computablePred (PaperLib.ComputablePred.finite hfin)
  obtain ⟨f, hfComp, hfInj, hfRange⟩ :=
    hPostInf.exists_injective_computable_range_eq TauCeti.rePred_mem_postSimpleSet
  let D : Set ℕ := TauCeti.dekkerDeficiency f
  have hD_simple : D.Simple := TauCeti.simple_dekkerDeficiency hfComp hfInj
    (hfRange.symm ▸ TauCeti.simple_postSimpleSet.not_computablePred)
  have hD_inf : D.Infinite :=
    fun hfin ↦ hD_simple.not_computablePred (PaperLib.ComputablePred.finite hfin)
  obtain ⟨d₁, hd₁⟩ := hD_inf.nonempty
  obtain ⟨d₀, hd₀⟩ := hD_simple.infinite_compl.nonempty
  have hred : (fun w : FreeGroup ℕ ↦ mk (natGenRelators D) w = 1) ≤₀ (· ∈ D) :=
    manyOneReducible_wordProblem_dekkerDeficiency hfComp d₁ d₀ hd₁ hd₀
  have hnot_K_D : ¬ ((· ∈ Nat.Partrec.diagonalHaltingSet) ≤₀ (· ∈ D)) := fun hKD ↦
    hD_simple.not_isManyOneComplete (REPred.isManyOneComplete_iff.mpr ⟨hD_simple.rePred, fun _ hp ↦
      (Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.manyOneReducible hp).trans
        hKD⟩)
  have hnot_K_W : ¬ ((· ∈ Nat.Partrec.diagonalHaltingSet) ≤₀
      (fun w : FreeGroup ℕ ↦ mk (natGenRelators D) w = 1)) :=
    fun hKW ↦ hnot_K_D (hKW.trans hred)
  refine ⟨natGenRelators D, rePred_natGenRelators_iff.mpr hD_simple.rePred,
    rePred_mk_natGenRelators_eq_one_iff.mpr hD_simple.rePred,
    mt hasSolvableWordProblem_natGenRelators_iff.mp hD_simple.not_computablePred,
    fun hcomp ↦
      hnot_K_W (hcomp.manyOneReducible PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet),
    hnot_K_W⟩

/-- Positive non-vacuity witness: `natGenRelators {0} ⊆ FreeGroup ℕ` is a finite, nonempty relator
set whose presented group `PresentedGroup (natGenRelators {0})` is `[Nontrivial]` and has solvable
word problem. -/
theorem exists_finite_nontrivial_hasSolvableWordProblem :
    ∃ R : Set (FreeGroup ℕ),
      R.Finite ∧ R.Nonempty ∧ Nontrivial (PresentedGroup R) ∧ HasSolvableWordProblem R := by
  let R : Set (FreeGroup ℕ) := natGenRelators {0}
  have hfin : R.Finite := (Set.finite_singleton 0).image FreeGroup.of
  have hsolv : HasSolvableWordProblem R :=
    hasSolvableWordProblem_natGenRelators_iff.mpr
      (PaperLib.ComputablePred.finite (Set.finite_singleton 0))
  have hne : mk R (FreeGroup.of 1) ≠ 1 := by
    change mk (natGenRelators {0}) (FreeGroup.of 1) ≠ 1
    rw [ne_eq, mk_natGenRelators_of_eq_one_iff]; simp
  exact ⟨R, hfin, ⟨FreeGroup.of 0, of_mem_natGenRelators_iff.mpr rfl⟩,
    ⟨⟨mk R (FreeGroup.of 1), 1, hne⟩⟩, hsolv⟩

end DegreeRealization

end PresentedGroup

end
