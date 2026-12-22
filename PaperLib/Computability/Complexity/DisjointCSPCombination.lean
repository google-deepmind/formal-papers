module

public import PaperLib.Computability.Complexity.ConstraintSatisfaction
public import PaperLib.Computability.Complexity.KarpReduction.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Reductions and Disjoint Theory Combinations for CSPs

This module establishes polynomial-time tractability and reduction theorems for infinite-domain
constraint satisfaction problems (`PaperLib.CSP.StructureCSP` and `PaperLib.CSP.TheoryCSP`) in
`Computability.InP`:

1. **Primitive-positive reductions** (`polyTimeReducible_of_ppDef`): if every relation symbol of a
   finite relational signature `L₁` is primitively positively definable in `(L₂, M)`, then
   `StructureCSP L₁ M` reduces in polynomial time (`PolyTimeManyOneReducible`) to
   `StructureCSP L₂ M`.
2. **Constant endomorphisms** (`structureCSP_mem_P_of_hasConstantEndomorphism`): any
   finite-signature structure admitting a constant endomorphism has `StructureCSP` in
   `Computability.InP`.
3. **Disjoint theory combinations** (`theoryCSP_union_mem_P`): a strengthened Nelson–Oppen
   combination algorithm showing that if two cardinality-compatible theories over finite, disjoint
   relational signatures have CSPs in `Computability.InP`, disequality independence, and
   existential positive definitions of `≠`, then the CSP of their disjoint union lies in
   `Computability.InP`.

## Main results

* `PaperLib.CSP.polyTimeReducible_of_ppDef`: primitive-positive definitions yield native
  polynomial-time reductions between `StructureCSP`s.
* `PaperLib.CSP.structureCSP_mem_P_of_hasConstantEndomorphism`: a constant endomorphism puts
  `StructureCSP` in `Computability.InP`.
* `PaperLib.CSP.theoryCSP_union_mem_P`: polynomial-time tractability of `TheoryCSP` for disjoint
  cardinality-compatible theory combinations via variable-identification fixed-point iteration.

## References

* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
* G. Nelson and D. C. Oppen, "Simplification by cooperating decision procedures", *ACM Transactions
  on Programming Languages and Systems* 1(2):245–257, 1979.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language _root_.Computability
open PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe w

/-! ### Self-contained `MultiTapePolyTime` Combinators and CSP Primitives -/

section CSPPolyToolkit
private def encOpt {α : Type} (eA : α ↪ List Bool) : Option α ↪ List Bool where
  toFun | none => [false] | some a => true :: eA a
  inj' a b h := by
    cases a with
    | none => cases b with | none => rfl | some _ => cases h
    | some x => cases b with
      | none => cases h | some y => exact congrArg some (eA.injective (List.cons.inj h).2)
private theorem encOpt_none {α : Type} (eA : α ↪ List Bool) : encOpt eA none = [false] := rfl
private theorem encOpt_some {α : Type} (eA : α ↪ List Bool) (a : α) :
    encOpt eA (some a) = true :: eA a := rfl
private theorem ptFrameBits_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  have hblk : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ => [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  exact (papp ((plen (computableInPolyTime_id _)).build_flatMap_bool hblk)
    (pconst [false])).of_eq fun w => by
      simp only [frameBits, id_eq]; congr 1
      induction w with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih
private theorem ptToRaw {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {f : α → β}
    (hf : MultiTapePolyTime f eA eB) :
    ComputableInPolyTime eA (id : List Bool → List Bool) (fun x => eB (f x)) :=
  computableInPolyTime_of_encode_eq hf fun _ => rfl
private theorem ptFst {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.fst : α × β → α) (encPair eA eB) eA :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp pfst
private theorem ptSnd {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.snd : α × β → β) (encPair eA eB) eB :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp psnd
private theorem ptProd {α β γ : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {eC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : MultiTapePolyTime f eA eB) (hg : MultiTapePolyTime g eA eC) :
    MultiTapePolyTime (fun x => (f x, g x)) eA (encPair eB eC) :=
  (hf.prodMk hg).comp
    (instHasCslibEncodingProd (ea := fun b => eB b) (eb := fun c => eC c)).to_cslib
private theorem ptConst {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} (b : β) :
    MultiTapePolyTime (fun _ : α => b) eA eB := pconst b
private theorem ptIte {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {c : α → Bool} {t e : α → β} (hc : MultiTapePolyTime c eA encBool)
    (ht : MultiTapePolyTime t eA eB) (he : MultiTapePolyTime e eA eB) :
    MultiTapePolyTime (fun x => if c x then t x else e x) eA eB :=
  ComputableInPolyTime.ite (hc.comp instHasCslibEncodingBool.of_cslib) ht he
private theorem ptBitsEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) := by
  have hbit : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ => (f q.1).getD q.2 false == (g q.1).getD q.2 false) :=
    (pget_d (pfst.comp hf) psnd).beq_bool (pget_d (pfst.comp hg) psnd)
  exact ((peq (plen hf) (plen hg)).and ((plen hf).forall_lt hbit)).of_eq fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hlen, hb⟩; refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have h := hb i hi₁; rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    · intro h; rw [h]; exact ⟨rfl, fun _ _ => rfl⟩
private theorem ptDecideEq {α β : Type} [DecidableEq β] {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : MultiTapePolyTime f eA eB) (hg : MultiTapePolyTime g eA eB) :
    MultiTapePolyTime (fun x => decide (f x = g x)) eA encBool :=
  ((ptBitsEq (ptToRaw hf) (ptToRaw hg)).of_eq fun x => by
    simp [eB.injective.eq_iff]).comp instHasCslibEncodingBool.to_cslib
private theorem ptBeq {α β : Type} [DecidableEq β] {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : MultiTapePolyTime f eA eB) (hg : MultiTapePolyTime g eA eB) :
    MultiTapePolyTime (fun x => f x == g x) eA encBool :=
  (ptDecideEq hf hg).of_eq fun x => by by_cases h : f x = g x <;> simp [h]
private theorem ptBoolNot : MultiTapePolyTime (fun b : Bool => !b) encBool encBool :=
  instHasCslibEncodingBool.of_cslib.not.comp instHasCslibEncodingBool.to_cslib
private theorem ptBoolAnd {α : Type} {eA : α ↪ List Bool} {f g : α → Bool}
    (hf : MultiTapePolyTime f eA encBool) (hg : MultiTapePolyTime g eA encBool) :
    MultiTapePolyTime (fun x => f x && g x) eA encBool :=
  ((hf.comp instHasCslibEncodingBool.of_cslib).and
    (hg.comp instHasCslibEncodingBool.of_cslib)).comp instHasCslibEncodingBool.to_cslib
private theorem ptBoolOr {α : Type} {eA : α ↪ List Bool} {f g : α → Bool}
    (hf : MultiTapePolyTime f eA encBool) (hg : MultiTapePolyTime g eA encBool) :
    MultiTapePolyTime (fun x => f x || g x) eA encBool :=
  ((hf.comp instHasCslibEncodingBool.of_cslib).or
    (hg.comp instHasCslibEncodingBool.of_cslib)).comp instHasCslibEncodingBool.to_cslib
private theorem ptBinAdd {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encNat) (hg : MultiTapePolyTime g eA encNat) :
    MultiTapePolyTime (fun x => f x + g x) eA encNat :=
  computableInPolyTime_of_encode_eq
    (((computableInPolyTime_of_encode_eq hf fun _ => (encNat_apply _).symm).prodMk
      (computableInPolyTime_of_encode_eq hg fun _ => (encNat_apply _).symm)).comp
      computableInPolyTime_binaryNat_add) fun _ => encNat_apply _
private theorem ptBinMul {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encNat) (hg : MultiTapePolyTime g eA encNat) :
    MultiTapePolyTime (fun x => f x * g x) eA encNat :=
  computableInPolyTime_of_encode_eq
    (((computableInPolyTime_of_encode_eq hf fun _ => (encNat_apply _).symm).prodMk
      (computableInPolyTime_of_encode_eq hg fun _ => (encNat_apply _).symm)).comp
      computableInPolyTime_binaryNat_mul) fun _ => encNat_apply _
private theorem ptBinLt {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : MultiTapePolyTime f eA encNat) (hg : MultiTapePolyTime g eA encNat) :
    MultiTapePolyTime (fun x => decide (f x < g x)) eA encBool :=
  (((computableInPolyTime_of_encode_eq hf fun _ => (encNat_apply _).symm).prodMk
    (computableInPolyTime_of_encode_eq hg fun _ => (encNat_apply _).symm)).comp
    computableInPolyTime_binaryNat_lt).comp instHasCslibEncodingBool.to_cslib
private theorem ptUnaryToBin : MultiTapePolyTime (id : ℕ → ℕ) encUnary encNat :=
  computableInPolyTime_of_encode_eq
    (instHasCslibEncodingUnary.of_cslib.comp computableInPolyTime_unaryUnit_to_binaryNat)
    fun _ => encNat_apply _
private theorem ptFiniteCases {α β ι : Type} [Finite ι]
    {eIn : α ↪ List Bool} {eI : ι ↪ List Bool} {eOut : β ↪ List Bool}
    {tag : α → ι} (htag : MultiTapePolyTime tag eIn eI)
    (branch : ι → α → β) (dOut : β) (hbr : ∀ s : ι, MultiTapePolyTime (branch s) eIn eOut) :
    MultiTapePolyTime (fun x => branch (tag x) x) eIn eOut := by
  classical
  let _ := Fintype.ofFinite ι
  have hAux : ∀ l : List ι, ∃ g : α → β, MultiTapePolyTime g eIn eOut ∧
      ∀ x, tag x ∈ l → g x = branch (tag x) x := fun l => by
    induction l with
    | nil => exact ⟨fun _ => dOut, ptConst dOut, fun _ h => nomatch h⟩
    | cons s ss ih =>
      obtain ⟨g, hg, hspec⟩ := ih
      refine ⟨fun x => if decide (tag x = s) then branch s x else g x,
        ptIte (ptDecideEq htag (ptConst s)) (hbr s) hg, fun x hx => ?_⟩
      by_cases h : tag x = s
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hspec x ((List.mem_cons.mp hx).resolve_left h)
  obtain ⟨g, hg, hspec⟩ := hAux (Finset.univ : Finset ι).toList
  exact hg.of_eq fun x => hspec x (Finset.mem_toList.mpr (Finset.mem_univ _))
private theorem listBridge {α : Type} (eA : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α => encodeFramedBoolLists (xs.map eA)) (encList eA) :=
  HasCslibEncoding.of_framedList fun xs => by simp [encodeFramedBoolLists_def, List.flatMap_map]
private theorem ptListLen {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (List.length : List α → ℕ) (encList eA) encUnary :=
  ((listBridge eA).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map eA) (fun _ => rfl) fun xs => by simp)).comp instHasCslibEncodingUnary.to_cslib
private theorem ptListGetD {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {i : γ → ℕ}
    (hL : MultiTapePolyTime L eIn (encList eA)) (hi : MultiTapePolyTime i eIn encUnary) (d : α) :
    MultiTapePolyTime (fun x => (L x).getD (i x) d) eIn eA := by
  have hF : ComputableInPolyTime eIn encodeFramedBoolLists (fun x => (L x).map eA) :=
    computableInPolyTime_of_encode_eq (hL.comp (listBridge eA).of_cslib) fun _ => rfl
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite (plt (hi.comp instHasCslibEncodingUnary.of_cslib)
        ((hL.comp (ptListLen eA)).comp instHasCslibEncodingUnary.of_cslib))
      ((hF.prodMk (hi.comp instHasCslibEncodingUnary.of_cslib)).comp
        computableInPolyTime_framedBoolLists_getD) (pconst (eA d))) fun x => by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : i x < (L x).length <;> simp [h, List.getD_eq_getElem?_getD]
private theorem ptListIdx {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} (hL : MultiTapePolyTime L eIn (encList eA)) (d : α) :
    ComputableInPolyTime (encodeProdList eIn unaryUnit) (encPair eIn eA)
      (fun q : γ × ℕ => (q.1, (L q.1).getD q.2 d)) :=
  (instHasCslibEncodingProd (ea := fun x => eIn x) (eb := unaryUnit)).to_cslib.comp
    (ptProd (ptFst eIn encUnary) (ptListGetD ((ptFst eIn encUnary).comp hL) (ptSnd eIn encUnary) d))
private theorem ptListAppend {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (fun p : List α × List α => p.1 ++ p.2)
      (encPair (encList eA) (encList eA)) (encList eA) :=
  computableInPolyTime_of_encode_eq
    (papp (ptToRaw (ptFst (encList eA) (encList eA)))
      (ptToRaw (ptSnd (encList eA) (encList eA)))) fun ⟨l₁, l₂⟩ => by
        dsimp only [id_eq]; induction l₁ with
        | nil => simp [encList_nil] | cons a as ih => simp [encList_cons, ih, List.append_assoc]
private theorem ptListCons {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (fun p : α × List α => p.1 :: p.2)
      (encPair eA (encList eA)) (encList eA) :=
  computableInPolyTime_of_encode_eq
    (papp ((ptToRaw (ptFst eA (encList eA))).comp ptFrameBits_raw)
      (ptToRaw (ptSnd eA (encList eA)))) fun ⟨a, l⟩ => by simp [encList_cons]
private theorem ptListZipIdx {α : Type} (eA : α ↪ List Bool) :
    MultiTapePolyTime (fun l : List α => l.zipIdx)
      (encList eA) (encList (encPair eA encUnary)) := by
  have hF : ComputableInPolyTime (encList eA) encodeFramedBoolLists (fun l : List α => l.map eA) :=
    computableInPolyTime_of_encode_eq (listBridge eA).of_cslib fun _ => rfl
  have hG := ((pfst.comp hF).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD
  have hIdx : ComputableInPolyTime (encodeProdList (encList eA) unaryUnit)
      (id : List Bool → List Bool) (fun q : List α × ℕ => encUnary q.2) :=
    psnd.comp (computableInPolyTime_of_encode_eq instHasCslibEncodingUnary.to_cslib fun _ => rfl)
  exact (computableInPolyTime_of_encode_eq
    (computableInPolyTime_framedBoolLists_build
      ((ptListLen eA).comp instHasCslibEncodingUnary.of_cslib)
      (papp (hG.comp ptFrameBits_raw) hIdx))
    (ec := fun xs : List (α × ℕ) => encodeFramedBoolLists (xs.map (encPair eA encUnary)))
    fun l => by
      congr 1; refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
      simp only [List.length_map, List.length_zipIdx] at hi₁
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, encPair_apply]).comp
    (listBridge (encPair eA encUnary)).to_cslib
private theorem ptListMap {γ α β : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {L : γ → List α} {f : γ × α → β}
    (hL : MultiTapePolyTime L eIn (encList eA)) (hf : MultiTapePolyTime f (encPair eIn eA) eB) :
    MultiTapePolyTime (fun x => (L x).map fun a => f (x, a)) eIn (encList eB) := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨d⟩
    exact (computableInPolyTime_of_encode_eq
      (computableInPolyTime_framedBoolLists_build
        ((hL.comp (ptListLen eA)).comp instHasCslibEncodingUnary.of_cslib)
        ((ptListIdx hL d).comp (ptToRaw hf)))
      (ec := fun xs : List β => encodeFramedBoolLists (xs.map eB)) fun x => by
        congr 1; refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
        simp only [List.length_map] at hi₁
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]).comp
      (listBridge eB).to_cslib
  · exact (ptConst ([] : List β)).of_eq fun x => by
      cases L x with | nil => rfl | cons a _ => exact (hα ⟨a⟩).elim
private theorem ptListFlatMap {γ α β : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {L : γ → List α} {f : γ × α → List β}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hf : MultiTapePolyTime f (encPair eIn eA) (encList eB)) :
    MultiTapePolyTime (fun x => (L x).flatMap fun a => f (x, a)) eIn (encList eB) := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨d⟩
    exact computableInPolyTime_of_encode_eq
      (((hL.comp (ptListLen eA)).comp instHasCslibEncodingUnary.of_cslib).build_flatMap_bool
        ((ptListIdx hL d).comp (ptToRaw hf))) fun x => by
      dsimp only [Function.comp_apply, id_eq]
      have hApp : ∀ l₁ l₂ : List β, encList eB (l₁ ++ l₂) = encList eB l₁ ++ encList eB l₂ := by
        intro l₁ l₂; induction l₁ with
        | nil => simp [encList_nil] | cons b bs ih => simp [encList_cons, ih, List.append_assoc]
      have hAux : ∀ (l : List α) (g : α → List β), encList eB (l.flatMap g) =
          (List.range l.length).flatMap fun i => encList eB (g (l.getD i d)) := fun l g => by
        induction l with
        | nil => simp [encList_nil]
        | cons a as ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
            List.flatMap_map, hApp, ih]; rfl
      exact hAux (L x) (fun a => f (x, a))
  · exact (ptConst ([] : List β)).of_eq fun x => by
      cases L x with | nil => rfl | cons a _ => exact (hα ⟨a⟩).elim
private theorem ptListAll {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {p : γ × α → Bool}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hp : MultiTapePolyTime p (encPair eIn eA) encBool) :
    MultiTapePolyTime (fun x => (L x).all fun a => p (x, a)) eIn encBool := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨d⟩
    exact ((((hL.comp (ptListLen eA)).comp instHasCslibEncodingUnary.of_cslib).forall_lt
        (((ptListIdx hL d).comp hp).comp instHasCslibEncodingBool.of_cslib)).of_eq fun x => by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Function.comp_apply, id_eq]
      constructor
      · intro h a ha; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'
      · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)).comp
      instHasCslibEncodingBool.to_cslib
  · exact (ptConst true).of_eq fun x => by
      cases L x with | nil => rfl | cons a _ => exact (hα ⟨a⟩).elim
private theorem ptListFind {γ α : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {L : γ → List α} {p : γ × α → Bool}
    (hL : MultiTapePolyTime L eIn (encList eA))
    (hp : MultiTapePolyTime p (encPair eIn eA) encBool) :
    MultiTapePolyTime (fun x => (L x).find? fun a => p (x, a)) eIn (encOpt eA) := by
  have hFlt : MultiTapePolyTime (fun x => (L x).filter fun a => p (x, a)) eIn (encList eA) :=
    (ptListFlatMap hL (ptIte hp
      ((ptProd (ptSnd eIn eA) (ptConst ([] : List α))).comp (ptListCons eA)) (ptConst []))).of_eq
      fun x => by
        dsimp only [Function.comp_apply]
        induction L x with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, List.filter_cons]; cases p (x, a) <;> simp [ih]
  have hF : ComputableInPolyTime eIn encodeFramedBoolLists
      (fun x => ((L x).filter fun a => p (x, a)).map eA) :=
    computableInPolyTime_of_encode_eq (hFlt.comp (listBridge eA).of_cslib) fun _ => rfl
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite
      (plt (pconst 0) ((hFlt.comp (ptListLen eA)).comp instHasCslibEncodingUnary.of_cslib))
      (polyTime_list_cons (pconst true)
        ((hF.prodMk (pconst 0)).comp computableInPolyTime_framedBoolLists_getD))
      (pconst [false])) fun x => by
        dsimp only [Function.comp_apply, id_eq]
        have hAux : ∀ (l : List α) (q : α → Bool), (l.filter q).head? = l.find? q := fun l q => by
          induction l with | nil => rfl | cons a as ih => cases hq : q a <;> simp [hq, ih]
        rw [← hAux]
        have hHead : ∀ ys : List α, encOpt eA ys.head? =
            if decide (0 < ys.length) = true then true :: (ys.map eA).getD 0 [] else [false] :=
          fun ys => by cases ys <;> simp [encOpt_none, encOpt_some]
        exact hHead _
private theorem ptOptElim {γ α β : Type} {eIn : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {o : γ → Option α} {fNone : γ → β} {fSome : γ × α → β}
    (ho : MultiTapePolyTime o eIn (encOpt eA))
    (hNone : MultiTapePolyTime fNone eIn eB) (hSome : MultiTapePolyTime fSome (encPair eIn eA) eB) :
    MultiTapePolyTime (fun x => match o x with | none => fNone x | some a => fSome (x, a))
      eIn eB := by
  by_cases hα : Nonempty α
  · rcases hα with ⟨d⟩
    have hIsSome := (ptToRaw ho).comp computableInPolyTime_list_headD
    have hVal : MultiTapePolyTime (fun x => (o x).getD d) eIn eA :=
      computableInPolyTime_of_encode_eq
        (ComputableInPolyTime.ite hIsSome ((ptToRaw ho).comp computableInPolyTime_list_tail)
          (pconst (eA d))) fun x => by
          dsimp only [Function.comp_apply, id_eq]
          have hAux : ∀ ov : Option α, eA (ov.getD d) =
              if (encOpt eA ov).headD false = true then (encOpt eA ov).tail else eA d :=
            fun ov => by cases ov <;> simp [encOpt_none, encOpt_some]
          exact hAux (o x)
    exact (ComputableInPolyTime.ite hIsSome
      ((ptProd (computableInPolyTime_id _) hVal).comp hSome) hNone).of_eq fun x => by
        dsimp only [Function.comp_apply, id_eq]
        have hAux : ∀ ov : Option α,
            (if (encOpt eA ov).headD false = true then fSome (x, ov.getD d) else fNone x) =
              match ov with | none => fNone x | some a => fSome (x, a) :=
          fun ov => by cases ov <;> simp [encOpt_none, encOpt_some]
        exact hAux (o x)
  · exact hNone.of_eq fun x => by cases o x with | none => rfl | some a => exact (hα ⟨a⟩).elim
private theorem ptAnyConst {γ ι : Type} {eIn : γ ↪ List Bool} (l : List ι) {f : ι → γ → Bool}
    (hf : ∀ a ∈ l, MultiTapePolyTime (f a) eIn encBool) :
    MultiTapePolyTime (fun x => l.any fun a => f a x) eIn encBool := by
  induction l with
  | nil => exact ptConst false
  | cons a as ih =>
    exact ptBoolOr (hf a List.mem_cons_self) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
private theorem encConstraint_mk_pt {γ Rel V : Type} {eIn : γ ↪ List Bool}
    {encRel : Rel ↪ List Bool} {encV : V ↪ List Bool} {r : γ → Rel} {sc : γ → List V}
    (hr : MultiTapePolyTime r eIn encRel) (hsc : MultiTapePolyTime sc eIn (encList encV)) :
    MultiTapePolyTime (fun x => (⟨r x, sc x⟩ : Constraint Rel V)) eIn (encConstraint encRel encV) :=
  computableInPolyTime_of_encode_eq (ptProd hr hsc) fun _ => encConstraint_apply _ _ _
private theorem encConstraint_rel_pt {γ Rel V : Type} {eIn : γ ↪ List Bool}
    {encRel : Rel ↪ List Bool} {encV : V ↪ List Bool} {f : γ → Constraint Rel V}
    (hf : MultiTapePolyTime f eIn (encConstraint encRel encV)) :
    MultiTapePolyTime (fun x => (f x).rel) eIn encRel :=
  (computableInPolyTime_of_encode_eq hf (ec := encPair encRel (encList encV))
    (g := fun x => ((f x).rel, (f x).scope)) fun _ => (encConstraint_apply _ _ _).symm).comp
    (ptFst encRel (encList encV))
private theorem encConstraint_scope_pt {γ Rel V : Type} {eIn : γ ↪ List Bool}
    {encRel : Rel ↪ List Bool} {encV : V ↪ List Bool} {f : γ → Constraint Rel V}
    (hf : MultiTapePolyTime f eIn (encConstraint encRel encV)) :
    MultiTapePolyTime (fun x => (f x).scope) eIn (encList encV) :=
  (computableInPolyTime_of_encode_eq hf (ec := encPair encRel (encList encV))
    (g := fun x => ((f x).rel, (f x).scope)) fun _ => (encConstraint_apply _ _ _).symm).comp
    (ptSnd encRel (encList encV))
private def cspValidArity {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)
private theorem cspValidArity_eq_true_iff {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) :
    cspValidArity arity F = true ↔ F.WellFormed arity := by simp [cspValidArity, CSP.WellFormed]
private theorem computableInPolyTime_cspValidArity {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) :
    MultiTapePolyTime (cspValidArity arity (V := ℕ)) (encCSP encRel encNat) encBool :=
  ptListAll (computableInPolyTime_id _)
    (ptDecideEq ((encConstraint_scope_pt (ptSnd _ _)).comp (ptListLen encNat))
      (ptFiniteCases (encConstraint_rel_pt (ptSnd _ _)) (fun s _ => arity s) 0
        fun s => ptConst (arity s)))
private def rawDecodeList (L : List Bool) : List (List Bool) :=
  (List.range (rawDelimCount L (L.length / 2))).map (rawExtractBits L)
private theorem rawDecodeList_encodeFramedBoolLists (ls : List (List Bool)) :
    rawDecodeList (encodeFramedBoolLists ls) = ls := by
  have hD : ∀ L k, rawDelimCount L k = framedDelimCount L k := fun L k => by
    rw [rawDelimCount_def, framedDelimCount_def]
  have hE : ∀ L idx, rawExtractBits L idx = (List.range (L.length / 2)).flatMap fun p =>
      if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then
        [L.getD (2 * p + 1) false] else [] := fun L idx => by
    simp only [rawExtractBits_def, hD]
  rw [rawDecodeList, hD, framedDelimCount_encodeFramedBoolLists_half_len]
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_map, List.length_range] at hi₁
  rw [List.getElem_map, List.getElem_range, hE, framedGetD_encodeFramedBoolLists,
    List.getD_eq_getElem _ _ hi₁]
private theorem computableInPolyTime_rawDecodeList :
    ComputableInPolyTime (id : List Bool → List Bool) encodeFramedBoolLists rawDecodeList :=
  computableInPolyTime_of_encode_eq
    (computableInPolyTime_framedBoolLists_build
      (((computableInPolyTime_id _).prodMk
        (pdiv (plen (computableInPolyTime_id _)) (pconst 2))).comp
        computableInPolyTime_rawDelimCount)
      computableInPolyTime_rawExtractBits) fun _ => rfl
private theorem ptRawMap {α : Type} {eA : α ↪ List Bool} {f : List Bool → α}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) eA f) :
    ComputableInPolyTime (id : List Bool → List Bool) (encList eA)
      (fun bs => (rawDecodeList bs).map f) := by
  have hP := computableInPolyTime_rawDecodeList
  have hEl : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
      (fun q : List Bool × ℕ => eA (f ((rawDecodeList q.1).getD q.2 []))) :=
    computableInPolyTime_of_encode_eq
      ((((pfst.comp hP).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD).comp hf)
      (ec := (id : List Bool → List Bool)) fun _ => rfl
  exact (computableInPolyTime_of_encode_eq
    (computableInPolyTime_framedBoolLists_build
      (hP.comp computableInPolyTime_framedBoolLists_length) hEl)
    (ec := fun xs : List α => encodeFramedBoolLists (xs.map eA)) fun bs => by
      congr 1; refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map] at hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]).comp
    (listBridge eA).to_cslib
end CSPPolyToolkit

section PPCompilationAndTractability

private theorem computableInPolyTime_singletonConstraint {α Rel : Type}
    {encIn : α ↪ List Bool} (encRel : Rel ↪ List Bool) (r : Rel)
    {scope : α → List ℕ} (hscope : MultiTapePolyTime scope encIn (encList encNat)) :
    MultiTapePolyTime (fun x => ([⟨r, scope x⟩] : CSP Rel ℕ)) encIn (encCSP encRel encNat) := by
  unfold encCSP
  exact (ptProd (encConstraint_mk_pt (ptConst r) hscope)
    (ptConst ([] : List (Constraint Rel ℕ)))).comp (ptListCons (encConstraint encRel encNat))

/-- **Primitive-positive reductions between `StructureCSP`s.** If `L₁` has finite relational
signature and every relation symbol of `L₁` has a primitive positive definition in `(L₂, M)`, then
`StructureCSP L₁ M` is polynomial-time reducible to `StructureCSP L₂ M`. -/
theorem polyTimeReducible_of_ppDef {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    {M : Type w} [Nonempty M] [Language.Structure L₁ M] [Language.Structure L₂ M]
    (hdef : ∀ (k : ℕ) (r : L₁.Relations k),
      ∃ φ : PPFormula L₂ (Fin k), ∀ x : Fin k → M, Structure.RelMap r x ↔ φ.Realize M x) :
    PolyTimeManyOneReducible (encCSP enc₁ encNat) (encCSP enc₂ encNat)
      (StructureCSP L₁ M) (StructureCSP L₂ M) := by
  classical
  let _ : Fintype (AtomSym L₁) := Fintype.ofFinite (AtomSym L₁)
  choose ppDef hppDef using hdef
  let stepSize : ℕ := 1 + Finset.univ.sup fun s : AtomSym L₁ =>
    match s with
    | .falsum => 0
    | .eq => 0
    | .rel k r => (ppDef k r).numQuant
  have hstep_ge : ∀ (k : ℕ) (r : L₁.Relations k), (ppDef k r).numQuant < stepSize := by
    intro k r
    have hle : (ppDef k r).numQuant ≤ Finset.univ.sup fun s : AtomSym L₁ =>
        match s with
        | .falsum => 0
        | .eq => 0
        | .rel k r => (ppDef k r).numQuant :=
      Finset.le_sup (f := fun s : AtomSym L₁ =>
        match s with
        | .falsum => 0
        | .eq => 0
        | .rel k r => (ppDef k r).numQuant) (Finset.mem_univ (.rel k r))
    omega
  let compileOne (base : ℕ) (c : Constraint (AtomSym L₁) ℕ) : CSP (AtomSym L₂) ℕ :=
    match c.rel with
    | .falsum => [⟨.falsum, []⟩]
    | .eq => [⟨.eq, c.scope⟩]
    | .rel k r => instPPFormula (ppDef k r) c.scope base
  let compile (F : CSP (AtomSym L₁) ℕ) : CSP (AtomSym L₂) ℕ :=
    let B := maxVar F + 1
    F.zipIdx.flatMap fun ci => compileOne (B + ci.2 * stepSize) ci.1
  let reject : CSP (AtomSym L₂) ℕ := [⟨.falsum, []⟩]
  have hreject : reject ∉ StructureCSP L₂ M := fun ⟨_, σ, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hcompile_poly : MultiTapePolyTime compile (encCSP enc₁ encNat) (encCSP enc₂ encNat) := by
    have hB : MultiTapePolyTime (fun F : CSP (AtomSym L₁) ℕ => maxVar F + 1)
        (encCSP enc₁ encNat) encNat :=
      ptBinAdd (computableInPolyTime_maxVar enc₁) (ptConst 1)
    have hzip : MultiTapePolyTime (fun F : CSP (AtomSym L₁) ℕ => F.zipIdx)
        (encCSP enc₁ encNat) (encList (encPair (encConstraint enc₁ encNat) encUnary)) :=
      ptListZipIdx (encConstraint enc₁ encNat)
    have hbody : MultiTapePolyTime
        (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) =>
          compileOne ((maxVar p.1 + 1) + p.2.2 * stepSize) p.2.1)
        (encPair (encCSP enc₁ encNat) (encPair (encConstraint enc₁ encNat) encUnary))
        (encCSP enc₂ encNat) := by
      let encP := encPair (encCSP enc₁ encNat) (encPair (encConstraint enc₁ encNat) encUnary)
      have htag : MultiTapePolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.1.rel) encP enc₁ :=
        encConstraint_rel_pt ((ptSnd (encCSP enc₁ encNat) _).comp (ptFst _ _))
      have hscope : MultiTapePolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.1.scope)
          encP (encList encNat) :=
        encConstraint_scope_pt ((ptSnd (encCSP enc₁ encNat) _).comp (ptFst _ _))
      have hidx_bin : MultiTapePolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) => p.2.2) encP encNat :=
        ((ptSnd (encCSP enc₁ encNat) _).comp (ptSnd _ _)).comp ptUnaryToBin
      have hbase : MultiTapePolyTime
          (fun p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ) =>
            (maxVar p.1 + 1) + p.2.2 * stepSize) encP encNat :=
        ptBinAdd ((ptFst (encCSP enc₁ encNat) _).comp hB) (ptBinMul hidx_bin (ptConst stepSize))
      have hfin := ptFiniteCases (eOut := encCSP enc₂ encNat) htag
        (fun (s : AtomSym L₁) (p : CSP (AtomSym L₁) ℕ × (Constraint (AtomSym L₁) ℕ × ℕ)) =>
          (match s with
          | .falsum => [⟨.falsum, []⟩]
          | .eq => [⟨.eq, p.2.1.scope⟩]
          | .rel k r => instPPFormula (ppDef k r) p.2.1.scope
              ((maxVar p.1 + 1) + p.2.2 * stepSize) : CSP (AtomSym L₂) ℕ)) []
        fun s => by
          cases s with
          | falsum => exact ptConst ([⟨.falsum, []⟩] : CSP (AtomSym L₂) ℕ)
          | eq => exact computableInPolyTime_singletonConstraint enc₂ .eq hscope
          | rel k r => exact computableInPolyTime_instPPFormula enc₂ (ppDef k r) hscope hbase
      exact hfin.of_eq fun _ => rfl
    exact ptListFlatMap hzip hbody
  rw [polyTimeManyOneReducible_iff]
  refine ⟨fun F => if cspValidArity atomArity F then compile F else reject,
    ptIte (computableInPolyTime_cspValidArity enc₁ atomArity) hcompile_poly (ptConst reject),
    fun F => ?_⟩
  suffices hiff :
      F ∈ StructureCSP L₁ M ↔ cspValidArity atomArity F = true ∧ compile F ∈ StructureCSP L₂ M by
    rw [hiff]; cases h : cspValidArity atomArity F <;> simp [h, hreject]
  rw [cspValidArity_eq_true_iff]
  constructor
  · rintro ⟨hWF, σ, hσ⟩
    refine ⟨hWF, ?_, ?_⟩
    · intro c hc
      obtain ⟨⟨c₁, idx⟩, hci, hc_in⟩ := List.mem_flatMap.mp hc
      have hc₁ : c₁ ∈ F := List.mem_of_getElem? ((List.mem_zipIdx_iff_getElem? (l := F)).mp hci)
      dsimp only [compileOne] at hc_in
      cases hr : c₁.rel with
      | falsum => simp only [hr, List.mem_singleton] at hc_in; subst hc_in; rfl
      | eq =>
        simp only [hr, List.mem_singleton] at hc_in; subst hc_in
        simpa [hr] using hWF c₁ hc₁
      | rel k r =>
        simp only [hr] at hc_in
        exact wellFormed_instPPFormula (ppDef k r) c₁.scope _ c hc_in
    · have hex_wit : ∀ idx : Fin F.length,
          ∃ w : ℕ → M,
            ∀ c ∈ compileOne ((maxVar F + 1) + idx.val * stepSize) F[idx.val],
              ConstraintHolds (fun v => if v < maxVar F + 1 then σ v
                else w (v - (maxVar F + 1) - idx.val * stepSize)) c := by
        intro idx
        have hcF : F[idx.val] ∈ F := List.getElem_mem idx.isLt
        have hsat := hσ F[idx.val] hcF
        cases hr : F[idx.val].rel with
        | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
        | eq =>
          obtain ⟨hlen, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
          refine ⟨fun _ => Classical.arbitrary M, fun c hc => ?_⟩
          simp only [compileOne, hr, List.mem_singleton] at hc; subst hc
          refine ⟨hlen, ?_⟩
          have h0 : F[idx.val].scope[0]'(by omega) < maxVar F + 1 :=
            lt_maxVar_add_one hcF (List.getElem_mem _)
          have h1 : F[idx.val].scope[1]'(by omega) < maxVar F + 1 :=
            lt_maxVar_add_one hcF (List.getElem_mem _)
          simp only [h0, h1, ↓reduceIte]; exact heq
        | rel k r =>
          obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
          obtain ⟨ys, hys⟩ := (hppDef k r _).mp hrel
          let w : ℕ → M := fun j => if hj : j < (ppDef k r).numQuant then ys ⟨j, hj⟩ else
            Classical.arbitrary M
          refine ⟨w, ?_⟩
          simp only [compileOne, hr]
          let τ : ℕ → M := fun v => if v < maxVar F + 1 then σ v else
            w (v - (maxVar F + 1) - idx.val * stepSize)
          change InstanceSatisfied τ (instPPFormula (ppDef k r) F[idx.val].scope
            ((maxVar F + 1) + idx.val * stepSize))
          rw [instanceSatisfied_instPPFormula_iff (ppDef k r) F[idx.val].scope hlen]
          refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hys
          ext x
          cases x with
          | inl i =>
            dsimp only [Sum.elim_inl]
            have hi : i.val < F[idx.val].scope.length := by omega
            have hlt : F[idx.val].scope[i.val]'hi < maxVar F + 1 :=
              lt_maxVar_add_one hcF (List.getElem_mem hi)
            simp only [τ, hlt, ↓reduceIte]
          | inr j =>
            dsimp only [Sum.elim_inr]
            have hge : ¬((maxVar F + 1) + idx.val * stepSize + j.val < maxVar F + 1) := by omega
            have hsub : (maxVar F + 1) + idx.val * stepSize + j.val - (maxVar F + 1) -
                idx.val * stepSize = j.val := by omega
            simp only [τ, hge, ↓reduceIte, hsub, w, j.isLt, ↓reduceDIte]
      choose wit hwit using hex_wit
      let B := maxVar F + 1
      let τ : ℕ → M := fun v =>
        if v < B then σ v
        else
          let idx := (v - B) / stepSize
          if hidx : idx < F.length then wit ⟨idx, hidx⟩ ((v - B) % stepSize)
          else Classical.arbitrary M
      refine ⟨τ, fun c hc => ?_⟩
      obtain ⟨⟨c₁, idx⟩, hci, hc_in⟩ := List.mem_flatMap.mp hc
      have hget := (List.mem_zipIdx_iff_getElem? (l := F)).mp hci
      have hidx_lt : idx < F.length := by
        rcases hq : F[idx]? with _ | val
        · simp [hq] at hget
        · exact (List.getElem?_eq_some_iff.mp hq).1
      have hc₁_eq : F[idx] = c₁ := Option.some.inj
        (by simpa [List.getElem?_eq_getElem hidx_lt] using hget)
      subst hc₁_eq
      have hhold := hwit ⟨idx, hidx_lt⟩ c hc_in
      refine (ConstraintHolds.congr ?_).mp hhold
      intro v hv
      by_cases hvB : v < B
      · simp only [τ, B, hvB, ↓reduceIte]
      · simp only [τ, B, hvB, ↓reduceIte]
        have hcF : F[idx] ∈ F := List.getElem_mem hidx_lt
        cases hr : F[idx].rel with
        | falsum =>
          simp only [compileOne, hr, List.mem_singleton] at hc_in; subst hc_in
          simp at hv
        | eq =>
          simp only [compileOne, hr, List.mem_singleton] at hc_in; subst hc_in
          exact absurd (lt_maxVar_add_one hcF hv) hvB
        | rel k r =>
          simp only [compileOne, hr] at hc_in
          have hmem_v : v ∈ (instPPFormula (ppDef k r) F[idx].scope (B + idx * stepSize)).vars :=
            List.mem_flatMap.mpr ⟨c, hc_in, hv⟩
          rcases mem_vars_instPPFormula_lt (ppDef k r) F[idx].scope
            (B + idx * stepSize) v hmem_v with (hva | hv0) | ⟨hlo, hhi⟩
          · exact absurd (lt_maxVar_add_one hcF hva) hvB
          · exact absurd (by omega : v < B) hvB
          · have hstep_pos : 0 < stepSize := by omega
            have hrem_lt : v - B - idx * stepSize < stepSize := by
              have := hstep_ge k r; omega
            have hmul : idx * stepSize = stepSize * idx := Nat.mul_comm _ _
            have hv_eq : v - B = (v - B - idx * stepSize) + stepSize * idx := by omega
            have hdiv : (v - B) / stepSize = idx := by
              rw [hv_eq, Nat.add_mul_div_left _ _ hstep_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
            have hmod : (v - B) % stepSize = v - B - idx * stepSize :=
              calc (v - B) % stepSize
                  = (v - B - idx * stepSize + stepSize * idx) % stepSize :=
                      congrArg (· % stepSize) hv_eq
                _ = (v - B - idx * stepSize) % stepSize := Nat.add_mul_mod_self_left _ _ _
                _ = v - B - idx * stepSize := Nat.mod_eq_of_lt hrem_lt
            change wit ⟨idx, hidx_lt⟩ (v - B - idx * stepSize) =
              if h : (v - B) / stepSize < F.length then
                wit ⟨(v - B) / stepSize, h⟩ ((v - B) % stepSize)
              else Classical.arbitrary M
            rw [dite_eq_left_of_eq_true (eq_true (hdiv.symm ▸ hidx_lt))]
            congr 1
            · exact Fin.ext hdiv.symm
            · exact hmod.symm
  · rintro ⟨hWF, _, τ, hτ⟩
    refine ⟨hWF, τ, fun c hc => ?_⟩
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hc
    have hzip_mem : (F[idx], idx) ∈ F.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hidx_lt]
    have hpart : InstanceSatisfied τ (compileOne ((maxVar F + 1) + idx * stepSize) F[idx]) :=
      fun c' hc' => hτ c' (List.mem_flatMap.mpr ⟨(F[idx], idx), hzip_mem, hc'⟩)
    cases hr : F[idx].rel with
    | falsum =>
      exact False.elim (hpart ⟨.falsum, []⟩ (by simp [compileOne, hr]))
    | eq =>
      have h1 := hpart ⟨.eq, F[idx].scope⟩ (by simp [compileOne, hr])
      rw [constraintHolds_eq_iff] at h1
      exact (constraintHolds_of_rel_eq hr).mpr h1
    | rel k r =>
      have hlen : F[idx].scope.length = k := by
        simpa [hr] using hWF F[idx] (List.getElem_mem hidx_lt)
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen, (hppDef k r _).mpr ?_⟩
      simp only [compileOne, hr] at hpart
      have hall := (instanceSatisfied_instPPFormula_iff (ppDef k r) F[idx].scope hlen
        ((maxVar F + 1) + idx * stepSize) τ).mp hpart
      exact ⟨fun j => τ ((maxVar F + 1) + idx * stepSize + j.val), hall⟩

/-- Every finite-signature relational structure with a constant endomorphism has `StructureCSP` in
`Computability.InP`. -/
theorem structureCSP_mem_P_of_hasConstantEndomorphism {L : Language.{0, 0}}
    [Finite (AtomSym L)] (enc : AtomSym L ↪ List Bool)
    {M : Type w} [L.Structure M] (hconst : HasConstantEndomorphism L M) :
    InP (encCSP enc encNat) (StructureCSP L M) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hconst
  let okSym : AtomSym L → Bool
    | .falsum => false
    | .eq => true
    | .rel k r => decide (Structure.RelMap r (fun _ : Fin k => c₀))
  let dec (F : CSP (AtomSym L) ℕ) : Bool :=
    cspValidArity atomArity F && F.all fun c => okSym c.rel
  rw [inP_iff]
  refine ⟨dec, fun F => ?_, ?_⟩
  · rw [mem_structureCSP_iff]
    simp only [dec, Bool.and_eq_true, cspValidArity_eq_true_iff, List.all_eq_true]
    refine and_congr_right fun hWF => ⟨?_, ?_⟩
    · rintro ⟨σ, hσ⟩ c hc
      cases hr : c.rel with
      | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp (hσ c hc))
      | eq => rfl
      | rel k r =>
        obtain ⟨hlen, hrel⟩ := (constraintHolds_of_rel_rel hr).mp (hσ c hc)
        have hconst_rel : Structure.RelMap r (fun _ : Fin k => c₀) :=
          hc₀.2 r (fun _ => fun i => σ (c.scope[i.val]'(hlen ▸ i.isLt))) (fun _ => hrel)
        simp only [okSym, decide_eq_true_eq]
        exact hconst_rel
    · intro hall
      refine ⟨fun _ => c₀, fun c hc => ?_⟩
      have hlen := hWF c hc
      have hcok := hall c hc
      cases hr : c.rel with
      | falsum => simp [okSym, hr] at hcok
      | eq =>
        rw [constraintHolds_of_rel_eq hr]; exact ⟨by simpa [hr] using hlen, rfl⟩
      | rel k r =>
        simp only [okSym, hr, decide_eq_true_eq] at hcok
        rw [constraintHolds_of_rel_rel hr]
        exact ⟨by simpa [hr] using hlen, hcok⟩
  · have hok : MultiTapePolyTime (fun p : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ =>
        okSym p.2.rel) (encPair (encCSP enc encNat) (encConstraint enc encNat)) encBool :=
      ptFiniteCases (encConstraint_rel_pt (ptSnd _ _)) (fun s _ => okSym s) false
        fun s => ptConst (okSym s)
    have hall : MultiTapePolyTime (fun F : CSP (AtomSym L) ℕ => F.all fun c => okSym c.rel)
        (encCSP enc encNat) encBool :=
      ptListAll (computableInPolyTime_id _) hok
    exact (ptBoolAnd (computableInPolyTime_cspValidArity enc atomArity) hall).comp
      instHasCslibEncodingBool.of_cslib

/-- Helper: given a finite set `V` and two maps `g, h : ℕ → M` that are both injective on `V`,
there is a permutation `π : Equiv.Perm M` satisfying `∀ v ∈ V, π (g v) = h v`. -/
theorem exists_perm_agree_on_finset {M : Type*} (V : Finset ℕ) (g h : ℕ → M)
    (hg : Set.InjOn g V) (hh : Set.InjOn h V) :
    ∃ π : Equiv.Perm M, ∀ v ∈ V, π (g v) = h v := by
  classical
  induction V using Finset.induction with
  | empty => exact ⟨Equiv.refl M, fun _ h => nomatch h⟩
  | insert a V ha ih =>
    have hsub : (V : Set ℕ) ⊆ (insert a V : Finset ℕ) := by simp
    obtain ⟨π, hπ⟩ := ih (hg.mono hsub) (hh.mono hsub)
    let x := π (g a)
    let y := h a
    refine ⟨π.trans (Equiv.swap x y), fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp [x, y]
    · have hne_x : π (g v) ≠ x := fun heq => by
        have hga : g v = g a := π.injective heq
        exact ha (hg (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V) hga ▸ hv')
      have hne_y : π (g v) ≠ y := fun heq => by
        have hhv : h v = h a := (hπ v hv').symm.trans heq
        exact ha (hh (Finset.mem_insert_of_mem hv') (Finset.mem_insert_self a V) hhv ▸ hv')
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y, hπ v hv']

private theorem length_encodeBinaryNat_mono {a b : ℕ} (h : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha0 : 0 < a := Nat.pos_of_ne_zero ha
    have hb0 : 0 < b := lt_of_lt_of_le ha0 h
    rw [length_encodeBinaryNat_of_pos ha0, length_encodeBinaryNat_of_pos hb0]
    exact Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Helper: compiling an ep-definition of `≠` for all pairs in `plist` into an atomic CSP
extension of `projG` preserves satisfiability and enforces injectivity on `V`. -/
private theorem ep_diseq_extension {L : Language.{0, 0}} {T : L.Theory}
    {ds : List (PPFormula L (Fin 2))}
    (hds : ∀ (M : Type) [Nonempty M] [L.Structure M],
      M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b])
    {projG : CSP (AtomSym L) ℕ} (hWF : projG.WellFormed (atomArity (L := L)))
    (V : Finset ℕ) (BG : ℕ)
    (hBG_proj : ∀ v ∈ projG.vars, v < BG) (hBG_V : ∀ v ∈ V, v < BG)
    (A : Type) [Nonempty A] [L.Structure A] (hTA : A ⊨ T)
    (σA : ℕ → A) (hσA_sat : InstanceSatisfied σA projG)
    (hσA_inj : Set.InjOn σA V) :
    ∃ G' : CSP (AtomSym L) ℕ,
      G' ∈ TheoryCSP L T ∧
      ∀ (M : Type) [Nonempty M] [L.Structure M], M ⊨ T →
        ∀ s : ℕ → M, InstanceSatisfied s G' →
          InstanceSatisfied s projG ∧ Set.InjOn s V := by
  classical
  let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
  let plist : List (ℕ × ℕ) := P.val.toList
  have hex_disj : ∀ p ∈ plist, ∃ φ ∈ ds, φ.Realize A ![σA p.1, σA p.2] := by
    intro p hp
    obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hp)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hVV
    exact (hds A hTA (σA p.1) (σA p.2)).mp fun heq => hlt.ne (hσA_inj h1 h2 heq)
  let pick (p : ℕ × ℕ) : PPFormula L (Fin 2) :=
    if h : p ∈ plist then (hex_disj p h).choose else ⟨0, []⟩
  have hstep_le : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a (pick x).numQuant) acc ∧
      ∀ x ∈ l, (pick x).numQuant ≤ l.foldl (fun a x => max a (pick x).numQuant) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a l ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (pick a).numQuant)
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  let step : ℕ := 1 + plist.foldl (fun acc p => max acc (pick p).numQuant) 0
  let G' : CSP (AtomSym L) ℕ :=
    projG ++ plist.zipIdx.flatMap fun pi =>
      instPPFormula (pick pi.1) [pi.1.1, pi.1.2] (BG + pi.2 * step)
  refine ⟨G', ?_, ?_⟩
  · have hWF' : G'.WellFormed atomArity := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hWF c h1
      · obtain ⟨⟨p, idx⟩, _, hc_in⟩ := List.mem_flatMap.mp h2
        exact wellFormed_instPPFormula (pick p) [p.1, p.2] _ c hc_in
    have hex_y : ∀ idx : Fin plist.length, ∃ ys : Fin (pick plist[idx.val]).numQuant → A,
        ∀ at_ : PPAtom L (Fin 2 ⊕ Fin (pick plist[idx.val]).numQuant),
          at_ ∈ (pick plist[idx.val]).atoms →
          at_.Realize A (Sum.elim ![σA plist[idx.val].1, σA plist[idx.val].2] ys) := by
      intro idx
      have hmem : plist[idx.val] ∈ plist := List.getElem_mem idx.isLt
      have hpick : pick plist[idx.val] = (hex_disj plist[idx.val] hmem).choose :=
        dite_eq_left_of_eq_true (eq_true hmem)
      rw [hpick]
      exact (hex_disj plist[idx.val] hmem).choose_spec.2
    choose y hy using hex_y
    let τ : ℕ → A := fun w =>
      if w < BG then σA w
      else
        let idx := (w - BG) / step
        if hidx : idx < plist.length then
          let r := (w - BG) % step
          if hr : r < (pick plist[idx]).numQuant then y ⟨idx, hidx⟩ ⟨r, hr⟩ else σA w
        else σA w
    refine mem_theoryCSP_of_model hWF' τ ?_
    rw [InstanceSatisfied.append_iff]
    refine ⟨(InstanceSatisfied.congr fun w hw => by simp [τ, hBG_proj w hw]).mpr hσA_sat, ?_⟩
    intro c hc
    obtain ⟨⟨p, idx⟩, hpi, hc_in⟩ := List.mem_flatMap.mp hc
    have hget := (List.mem_zipIdx_iff_getElem? (l := plist)).mp hpi
    have hidx_lt : idx < plist.length := by
      rcases hq : plist[idx]? with _ | val
      · simp [hq] at hget
      · exact (List.getElem?_eq_some_iff.mp hq).1
    have hp_eq : plist[idx] = p :=
      Option.some.inj (by simpa [List.getElem?_eq_getElem hidx_lt] using hget)
    subst hp_eq
    have hp_inP : plist[idx] ∈ P := Multiset.mem_toList.mp (List.getElem_mem hidx_lt)
    obtain ⟨hVV, _⟩ := Finset.mem_filter.mp hp_inP
    obtain ⟨h1V, h2V⟩ := Finset.mem_product.mp hVV
    have hlt1 : plist[idx].1 < BG := hBG_V _ h1V
    have hlt2 : plist[idx].2 < BG := hBG_V _ h2V
    have hstep_pos : 0 < step := by omega
    have hbound_ev : (pick plist[idx]).numQuant < step := by
      have := (hstep_le plist 0).2 plist[idx] (List.getElem_mem hidx_lt)
      omega
    have hall : InstanceSatisfied τ (instPPFormula (pick plist[idx]) [plist[idx].1, plist[idx].2]
        (BG + idx * step)) := by
      have hlen2 : [plist[idx].1, plist[idx].2].length = 2 := rfl
      rw [instanceSatisfied_instPPFormula_iff (pick plist[idx]) [plist[idx].1, plist[idx].2] hlen2]
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize A at_) ?_)).mpr
        (hy ⟨idx, hidx_lt⟩)
      ext x
      cases x with
      | inl i => fin_cases i <;> simp [τ, hlt1, hlt2]
      | inr j =>
        dsimp only [Sum.elim_inr]
        have hge : ¬(BG + idx * step + j.val < BG) := by omega
        have hmul : idx * step = step * idx := Nat.mul_comm _ _
        have hsub : BG + idx * step + j.val - BG = j.val + step * idx := by omega
        have hj_lt : j.val < step := lt_trans j.isLt hbound_ev
        have hdiv : (BG + idx * step + j.val - BG) / step = idx :=
          calc (BG + idx * step + j.val - BG) / step
              = (j.val + step * idx) / step := by rw [hsub]
            _ = j.val / step + idx := Nat.add_mul_div_left _ _ hstep_pos
            _ = idx := by rw [Nat.div_eq_of_lt hj_lt, zero_add]
        have hmod : (BG + idx * step + j.val - BG) % step = j.val :=
          calc (BG + idx * step + j.val - BG) % step
              = (j.val + step * idx) % step := by rw [hsub]
            _ = j.val % step := Nat.add_mul_mod_self_left _ _ _
            _ = j.val := Nat.mod_eq_of_lt hj_lt
        simp only [τ, hge, ↓reduceIte]
        have hdiv_lt : (BG + idx * step + j.val - BG) / step < plist.length :=
          hdiv.symm ▸ hidx_lt
        rw [dite_eq_left_of_eq_true (eq_true hdiv_lt)]
        have hget_eq :
            plist[(BG + idx * step + j.val - BG) / step]'hdiv_lt = plist[idx]'hidx_lt := by
          congr 1
        have hr_lt : (BG + idx * step + j.val - BG) % step <
            (pick (plist[(BG + idx * step + j.val - BG) / step]'hdiv_lt)).numQuant := by
          rw [hget_eq, hmod]; exact j.isLt
        rw [dite_eq_left_of_eq_true (eq_true hr_lt)]
        have hcast : ∀ (k : ℕ) (hk : k < plist.length) (r : ℕ)
            (hr : r < (pick plist[k]).numQuant),
            k = idx → r = j.val → y ⟨k, hk⟩ ⟨r, hr⟩ = y ⟨idx, hidx_lt⟩ j := by
          intro k hk r hr rfl rfl; rfl
        exact hcast _ _ _ _ hdiv hmod
    exact hall c hc_in
  · intro M _ _ hMT s hs
    rw [InstanceSatisfied.append_iff] at hs
    refine ⟨hs.1, fun x hx y hy hxy => ?_⟩
    have hpair_ne : ∀ a b, a ∈ V → b ∈ V → a < b → s a ≠ s b := by
      intro a b ha hb hlt
      have hp_inP : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hlt⟩
      have hp_inL : (a, b) ∈ plist := Multiset.mem_toList.mpr hp_inP
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_inL
      have hzip_mem : ((a, b), idx) ∈ plist.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hpart : InstanceSatisfied s (instPPFormula (pick (a, b)) [a, b] (BG + idx * step)) :=
        fun c hc => hs.2 c (List.mem_flatMap.mpr ⟨((a, b), idx), hzip_mem, hc⟩)
      have hlen2 : [a, b].length = 2 := rfl
      have hall := (instanceSatisfied_instPPFormula_iff _ _ hlen2 _ s).mp hpart
      apply (hds M hMT (s a) (s b)).mpr
      refine ⟨pick (a, b), by simpa [pick, hp_inL] using (hex_disj (a, b) hp_inL).choose_spec.1,
        fun j => s (BG + idx * step + j.val), ?_⟩
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hall
      ext w
      cases w with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hpair_ne x y hx hy hlt)
    · exact heq
    · exact absurd hxy.symm (hpair_ne y x hy hx hgt)

private theorem finite_atomSym_sum {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)] : Finite (AtomSym (L₁.sum L₂)) := by
  let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂
    | .falsum => Sum.inl .falsum | .eq => Sum.inl .eq
    | .rel k (Sum.inl r) => Sum.inl (.rel k r) | .rel k (Sum.inr r) => Sum.inr (.rel k r)
  refine Finite.of_injective f fun a b hab => ?_
  rcases a with _ | _ | ⟨_, r1 | r1⟩ <;> rcases b with _ | _ | ⟨_, r2 | r2⟩ <;>
    simp only [f, Sum.inl.injEq, Sum.inr.injEq, AtomSym.rel.injEq, reduceCtorEq] at hab
  · rfl
  · rfl
  · rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
  · rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl

private theorem computableInPolyTime_projectSum {L₁ L₂ L' : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc' : AtomSym L' ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    (proj : CSP (AtomSym (L₁.sum L₂)) ℕ → CSP (AtomSym L') ℕ)
    (mapSym : AtomSym (L₁.sum L₂) → Option (AtomSym L'))
    (hnil : proj [] = [])
    (hcons : ∀ c F, proj (c :: F) = (match mapSym c.rel with
      | some r => [⟨r, c.scope⟩] | none => []) ++ proj F) :
    MultiTapePolyTime proj (encCSP enc₁₂ encNat) (encCSP enc' encNat) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  have hsc := encConstraint_scope_pt (ptSnd (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat))
  have hbody := ptFiniteCases (eOut := encCSP enc' encNat)
    (encConstraint_rel_pt (ptSnd (encCSP enc₁₂ encNat) (encConstraint enc₁₂ encNat)))
    (fun s (p : CSP (AtomSym (L₁.sum L₂)) ℕ × Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
      match mapSym s with | some r => [⟨r, p.2.scope⟩] | none => ([] : CSP (AtomSym L') ℕ)) []
    fun s => by
      cases mapSym s with
      | none => exact ptConst []
      | some r => exact computableInPolyTime_singletonConstraint enc' r hsc
  refine (ptListFlatMap (computableInPolyTime_id _) hbody).of_eq fun F => ?_
  dsimp only [id_eq]
  induction F with
  | nil => exact hnil.symm
  | cons c F ih => rw [List.flatMap_cons, hcons, ih]

private theorem computableInPolyTime_projectLeft {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    MultiTapePolyTime (projectLeft (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₁ encNat) :=
  computableInPolyTime_projectSum enc₁ enc₁₂ projectLeft
    (fun | .falsum => some .falsum | .eq => some .eq
         | .rel k (Sum.inl r) => some (.rel k r) | .rel _ (Sum.inr _) => none)
    rfl fun c F => by rw [projectLeft_cons]; cases hr : c.rel with
      | falsum | eq => rfl | rel _ r => rcases r with _ | _ <;> rfl

private theorem computableInPolyTime_projectRight {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₂ : AtomSym L₂ ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    MultiTapePolyTime (projectRight (L₁ := L₁) (L₂ := L₂))
      (encCSP enc₁₂ encNat) (encCSP enc₂ encNat) :=
  computableInPolyTime_projectSum enc₂ enc₁₂ projectRight
    (fun | .falsum => some .falsum | .eq => some .eq
         | .rel _ (Sum.inl _) => none | .rel k (Sum.inr r) => some (.rel k r))
    rfl fun c F => by rw [projectRight_cons]; cases hr : c.rel with
      | falsum | eq => rfl | rel _ r => rcases r with _ | _ <;> rfl

/-- **Polynomial-time tractability of disjoint theory combinations (weakened Nelson–Oppen).**
Let `T₁` and `T₂` be cardinality-compatible theories over finite, disjoint relational signatures
`L₁` and `L₂` whose CSPs lie in `Computability.InP`. If `≠` is independent from both `T₁` and `T₂`
and has an existential positive definition in both `T₁` and `T₂`, then `TheoryCSP (L₁.sum L₂)
(unionOfTheories T₁ T₂)` lies in `Computability.InP`. -/
theorem theoryCSP_union_mem_P {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hcompat : AreCardinalityCompatible T₁ T₂)
    (hP₁ : InP (encCSP enc₁ encNat) (TheoryCSP L₁ T₁))
    (hP₂ : InP (encCSP enc₂ encNat) (TheoryCSP L₂ T₂))
    (hind₁ : IsDiseqIndependent L₁ T₁) (hind₂ : IsDiseqIndependent L₂ T₂)
    (hep₁ : HasEPDefOfNe L₁ T₁) (hep₂ : HasEPDefOfNe L₂ T₂) :
    InP (encCSP enc₁₂ encNat) (TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let _ : Fintype (AtomSym (L₁.sum L₂)) := Fintype.ofFinite _
  obtain ⟨dec₁, hdec₁_spec, hdec₁_poly0⟩ := inP_iff.mp hP₁
  obtain ⟨dec₂, hdec₂_spec, hdec₂_poly0⟩ := inP_iff.mp hP₂
  have hdec₁_poly : MultiTapePolyTime dec₁ (encCSP enc₁ encNat) encBool :=
    hdec₁_poly0.comp instHasCslibEncodingBool.to_cslib
  have hdec₂_poly : MultiTapePolyTime dec₂ (encCSP enc₂ encNat) encBool :=
    hdec₂_poly0.comp instHasCslibEncodingBool.to_cslib
  obtain ⟨ds₁, hds₁⟩ := hep₁
  obtain ⟨ds₂, hds₂⟩ := hep₂
  let canBeNeq₁ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₁.any fun φ => dec₁ (projectLeft F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let canBeNeq₂ (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (u v : ℕ) : Bool :=
    ds₂.any fun φ => dec₂ (projectRight F ++ instPPFormula φ [u, v] (maxVar F + 1))
  let mustMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (p : ℕ × ℕ) : Bool :=
    decide (p.1 < p.2) && (!canBeNeq₁ F p.1 p.2 || !canBeNeq₂ F p.1 p.2)
  let varPairs (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : List (ℕ × ℕ) :=
    F.vars.flatMap fun u => F.vars.map fun v => (u, v)
  let findMerge (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Option (ℕ × ℕ) :=
    (varPairs F).find? (mustMerge F)
  let mergeStep (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : CSP (AtomSym (L₁.sum L₂)) ℕ :=
    match findMerge F with
    | none => F
    | some (u, v) => F.relabel fun w => if w == v then u else w
  let dec (F : CSP (AtomSym (L₁.sum L₂)) ℕ) : Bool :=
    cspValidArity atomArity F &&
      let G := mergeStep^[F.vars.length] F
      dec₁ (projectLeft G) && dec₂ (projectRight G)
  have hprojL := computableInPolyTime_projectLeft (L₁ := L₁) (L₂ := L₂) enc₁ enc₁₂
  have hprojR := computableInPolyTime_projectRight (L₁ := L₁) (L₂ := L₂) enc₂ enc₁₂
  have hmerge_poly :
      MultiTapePolyTime mergeStep (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) := by
    let encF := encCSP enc₁₂ encNat
    let encFP := encPair encF (encPair encNat encNat)
    have hvarsF := computableInPolyTime_cspVars enc₁₂
    have hmaxF := computableInPolyTime_maxVar enc₁₂
    have hpairList : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => [p.2.1, p.2.2])
        encFP (encList encNat) :=
      (ptProd ((ptSnd encF _).comp (ptFst encNat encNat))
        ((ptProd ((ptSnd encF _).comp (ptSnd encNat encNat)) (ptConst ([] : List ℕ))).comp
          (ptListCons encNat))).comp (ptListCons encNat)
    have hbaseP : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => maxVar p.1 + 1) encFP encNat :=
      ptBinAdd ((ptFst encF _).comp hmaxF) (ptConst 1)
    have hcan1 : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₁ p.1 p.2.1 p.2.2)
        encFP encBool :=
      ptAnyConst ds₁ fun φ _ =>
        ((ptProd ((ptFst encF _).comp hprojL)
          (computableInPolyTime_instPPFormula enc₁ φ hpairList hbaseP)).comp
          (ptListAppend (encConstraint enc₁ encNat))).comp hdec₁_poly
    have hcan2 : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => canBeNeq₂ p.1 p.2.1 p.2.2)
        encFP encBool :=
      ptAnyConst ds₂ fun φ _ =>
        ((ptProd ((ptFst encF _).comp hprojR)
          (computableInPolyTime_instPPFormula enc₂ φ hpairList hbaseP)).comp
          (ptListAppend (encConstraint enc₂ encNat))).comp hdec₂_poly
    have hmust : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) => mustMerge p.1 p.2) encFP encBool :=
      ptBoolAnd (ptBinLt ((ptSnd encF _).comp (ptFst encNat encNat))
        ((ptSnd encF _).comp (ptSnd encNat encNat)))
        (ptBoolOr (hcan1.comp ptBoolNot) (hcan2.comp ptBoolNot))
    have hpairs : MultiTapePolyTime varPairs encF (encList (encPair encNat encNat)) :=
      ptListFlatMap hvarsF (ptListMap ((ptFst encF encNat).comp hvarsF)
        (ptProd ((ptFst (encPair encF encNat) encNat).comp (ptSnd encF encNat))
          (ptSnd (encPair encF encNat) encNat)))
    have hfind : MultiTapePolyTime findMerge encF (encOpt (encPair encNat encNat)) :=
      ptListFind hpairs hmust
    have hrelabel : MultiTapePolyTime
        (fun p : CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ) =>
          p.1.relabel fun w => if w == p.2.2 then p.2.1 else w) encFP encF := by
      let eC := encPair encFP (encConstraint enc₁₂ encNat)
      have hP := (ptFst eC encNat).comp ((ptFst encFP _).comp (ptSnd encF _))
      have hSc : MultiTapePolyTime
          (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × (ℕ × ℕ)) × Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            q.2.scope.map fun w => if w == q.1.2.2 then q.1.2.1 else w) eC (encList encNat) :=
        ptListMap (encConstraint_scope_pt (ptSnd encFP _))
          (ptIte (ptBeq (ptSnd eC encNat) (hP.comp (ptSnd encNat encNat)))
            (hP.comp (ptFst encNat encNat)) (ptSnd eC encNat))
      exact (ptListMap (ptFst encF _)
        (encConstraint_mk_pt (encConstraint_rel_pt (ptSnd encFP _)) hSc)).of_eq fun _ => rfl
    exact (ptOptElim hfind (computableInPolyTime_id _) hrelabel).of_eq fun F => by
      dsimp only [mergeStep]; cases findMerge F <;> rfl
  let encCSPRaw : CSP (AtomSym (L₁.sum L₂)) ℕ → List Bool := fun F =>
    encodeFramedBoolLists (F.map fun c =>
      encodeFramedBoolLists [enc₁₂ c.rel, encodeBinaryNatList c.scope])
  let decSymRaw : List Bool → AtomSym (L₁.sum L₂) := fun bs =>
    match (Finset.univ : Finset (AtomSym (L₁.sum L₂))).toList.find?
        (fun s => decide (bs = enc₁₂ s)) with
    | some s => s | none => .falsum
  have hdecSym_enc : ∀ s, decSymRaw (enc₁₂ s) = s := fun s => by
    dsimp only [decSymRaw]
    cases h : (Finset.univ : Finset (AtomSym (L₁.sum L₂))).toList.find?
        (fun t => decide (enc₁₂ s = enc₁₂ t)) with
    | none =>
      exact absurd (List.find?_eq_none.mp h s (Finset.mem_toList.mpr (Finset.mem_univ s))) (by simp)
    | some t =>
      have ht := List.find?_some h; simp only [decide_eq_true_eq] at ht
      exact (enc₁₂.injective ht).symm
  let decCSPRaw : List Bool → CSP (AtomSym (L₁.sum L₂)) ℕ := fun bs =>
    (rawDecodeList bs).map fun cbs =>
      let ps := rawDecodeList cbs
      ⟨decSymRaw (ps.getD 0 []), decodeBinaryNatList (ps.getD 1 [])⟩
  have hdecCSP_enc : ∀ F, decCSPRaw (encCSPRaw F) = F := fun F => by
    dsimp only [decCSPRaw, encCSPRaw]; rw [rawDecodeList_encodeFramedBoolLists, List.map_map]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map] at hi
    simp only [List.getElem_map, Function.comp_apply, rawDecodeList_encodeFramedBoolLists,
      List.getD_cons_zero, List.getD_cons_succ, hdecSym_enc,
      decodeBinaryNatList_encodeBinaryNatList]
  have hScB : HasCslibEncoding encodeBinaryNatList (encList encNat) :=
    HasCslibEncoding.of_framedList fun xs => by simp [encodeBinaryNatList_def, encNat_apply]
  have hEncRaw :
      ComputableInPolyTime (encCSP enc₁₂ encNat) (id : List Bool → List Bool) encCSPRaw := by
    have hL := (ptListLen (encConstraint enc₁₂ encNat)).comp instHasCslibEncodingUnary.of_cslib
    have hIdx := ptListIdx (computableInPolyTime_id (encCSP enc₁₂ encNat))
      (⟨.falsum, []⟩ : Constraint _ ℕ)
    have hR := hIdx.comp (ptToRaw (encConstraint_rel_pt (ptSnd _ _)))
    have hS : ComputableInPolyTime (encodeProdList (encCSP enc₁₂ encNat) unaryUnit)
        (id : List Bool → List Bool)
        (fun q : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ =>
          encodeBinaryNatList (q.1.getD q.2 ⟨.falsum, []⟩).scope) :=
      computableInPolyTime_of_encode_eq
        ((hIdx.comp (encConstraint_scope_pt (ptSnd _ _))).comp hScB.of_cslib) fun _ => rfl
    have hCell : ComputableInPolyTime (encodeProdList (encCSP enc₁₂ encNat) unaryUnit)
        (id : List Bool → List Bool)
        (fun q : CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ =>
          encodeFramedBoolLists [enc₁₂ (q.1.getD q.2 ⟨.falsum, []⟩).rel,
            encodeBinaryNatList (q.1.getD q.2 ⟨.falsum, []⟩).scope]) :=
      computableInPolyTime_of_encode_eq
        ((hR.prodMk ((hS.prodMk (pconst ([] : List (List Bool)))).comp
          computableInPolyTime_framedBoolLists_cons)).comp
          computableInPolyTime_framedBoolLists_cons) fun _ => rfl
    exact (computableInPolyTime_framedBoolLists_build hL hCell).of_eq fun F => by
      dsimp only [encCSPRaw]; congr 1; refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range, Function.comp_apply, id_eq] at hi
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  have hDecRaw :
      ComputableInPolyTime (id : List Bool → List Bool) (encCSP enc₁₂ encNat) decCSPRaw := by
    have hParts := computableInPolyTime_rawDecodeList
    have hDecSym : ComputableInPolyTime (id : List Bool → List Bool) enc₁₂ decSymRaw := by
      have hAux : ∀ l : List (AtomSym (L₁.sum L₂)),
          ComputableInPolyTime (id : List Bool → List Bool) enc₁₂
            (fun bs => match l.find? (fun s => decide (bs = enc₁₂ s)) with
              | some s => s | none => AtomSym.falsum) := fun l => by
        induction l with
        | nil => exact pconst AtomSym.falsum
        | cons s ss ih =>
          exact (ComputableInPolyTime.ite (ptBitsEq (computableInPolyTime_id _) (pconst (enc₁₂ s)))
            (pconst s) ih).of_eq fun bs => by
              simp only [List.find?_cons]; by_cases h : bs = enc₁₂ s <;> simp [h]
      exact hAux _
    exact ptRawMap (encConstraint_mk_pt (eIn := encBits)
      (((hParts.prodMk (pconst 0)).comp computableInPolyTime_framedBoolLists_getD).comp hDecSym)
      ((((hParts.prodMk (pconst 1)).comp computableInPolyTime_framedBoolLists_getD).comp
        computableInPolyTime_decodeBinaryNatList).comp hScB.to_cslib))
  have hmerge_len : ∀ F, (encCSPRaw (mergeStep F)).length ≤ (encCSPRaw F).length := by
    intro F; dsimp only [mergeStep]
    cases hf : findMerge F with
    | none => exact le_rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      have huv_lt : u < v := by
        have hm := List.find?_some hf; simp only [mustMerge, Bool.and_eq_true,
          decide_eq_true_eq] at hm; exact hm.1
      have hRelLen : ∀ (f : ℕ → ℕ), (∀ w, f w ≤ w) →
          (encCSPRaw (F.relabel f)).length ≤ (encCSPRaw F).length := by
        intro f hf_le
        have hScLen : ∀ sc : List ℕ, (encodeBinaryNatList (sc.map f)).length ≤
            (encodeBinaryNatList sc).length := fun sc => by
          have hE : ∀ l : List ℕ, encodeBinaryNatList l =
              encodeFramedBoolLists (l.map encodeBinaryNat) := fun l => by
            simp [encodeBinaryNatList_def, encodeFramedBoolLists_def, List.flatMap_map]
          rw [hE, hE]; induction sc with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, length_encodeFramedBoolLists, List.sum_cons,
              List.length_cons] at ih ⊢
            have ha := length_encodeBinaryNat_mono (hf_le a); omega
        have hFL : ∀ xs : CSP (AtomSym (L₁.sum L₂)) ℕ,
            (encCSPRaw (xs.relabel f)).length ≤ (encCSPRaw xs).length := fun xs => by
          induction xs with
          | nil => simp [encCSPRaw, CSP.relabel]
          | cons c cs ih =>
            dsimp only [encCSPRaw, CSP.relabel] at ih ⊢
            simp only [List.map_cons, Constraint.relabel, length_encodeFramedBoolLists,
              List.sum_cons, List.length_cons, List.map_nil, List.sum_nil, List.length_nil,
              add_zero] at ih ⊢
            have hsc := hScLen c.scope; omega
        exact hFL F
      refine hRelLen _ fun w => ?_; by_cases hw : w = v
      · subst hw; simp [huv_lt.le]
      · simp [hw]
  have hloop_poly : MultiTapePolyTime
      (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => mergeStep^[F.vars.length] F)
      (encCSP enc₁₂ encNat) (encCSP enc₁₂ encNat) := by
    let stepRaw : (CSP (AtomSym (L₁.sum L₂)) ℕ × ℕ) × List Bool → List Bool :=
      fun q => encCSPRaw (mergeStep (decCSPRaw q.2))
    have hStepRaw : ComputableInPolyTime
        (encodeProdList (encodeProdList (encCSP enc₁₂ encNat) unaryUnit)
          (id : List Bool → List Bool)) (id : List Bool → List Bool) stepRaw :=
      ((computableInPolyTime_snd (encodeProdList (encCSP enc₁₂ encNat) unaryUnit)
        (id : List Bool → List Bool)).comp (hDecRaw.comp hmerge_poly)).comp hEncRaw
    have hIterEq : ∀ F k, iterUnary stepRaw encCSPRaw F k = encCSPRaw (mergeStep^[k] F) := by
      intro F k; induction k with
      | zero => simp [iterUnary_zero]
      | succ k ih =>
        rw [iterUnary_succ, ih, Function.iterate_succ_apply']; simp [stepRaw, hdecCSP_enc]
    have hIterLen : ∀ F k, (encCSPRaw (mergeStep^[k] F)).length ≤ (encCSPRaw F).length := by
      intro F k; induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hmerge_len _).trans ih
    rcases hEncRaw.exists_output_length_poly with ⟨S, hS⟩
    have hCnt : ComputableInPolyTime (encCSP enc₁₂ encNat) unaryUnit
        (fun F : CSP (AtomSym (L₁.sum L₂)) ℕ => F.vars.length) :=
      ((computableInPolyTime_cspVars enc₁₂).comp (ptListLen encNat)).comp
        instHasCslibEncodingUnary.of_cslib
    have hIter := hCnt.iterate_unary hEncRaw hStepRaw S fun F j _ => by
      rw [hIterEq F j]; exact (hIterLen F j).trans (hS F)
    exact (hIter.comp hDecRaw).of_eq fun F => by
      dsimp only [Function.comp_apply]; rw [hIterEq F F.vars.length, hdecCSP_enc]
  rw [inP_iff]
  refine ⟨dec, ?_, (ptBoolAnd (computableInPolyTime_cspValidArity enc₁₂ atomArity)
    (ptBoolAnd ((hloop_poly.comp hprojL).comp hdec₁_poly)
      ((hloop_poly.comp hprojR).comp hdec₂_poly))).comp instHasCslibEncodingBool.of_cslib⟩
  have hcan_iff : ∀ {L : Language.{0, 0}} {T : L.Theory} {decL : CSP (AtomSym L) ℕ → Bool}
      {ds : List (PPFormula L (Fin 2))},
      (∀ G, G ∈ TheoryCSP L T ↔ decL G = true) →
      (∀ (M : Type) [Nonempty M] [L.Structure M],
        M ⊨ T → ∀ a b : M, a ≠ b ↔ ∃ φ ∈ ds, φ.Realize M ![a, b]) →
      ∀ (projG : CSP (AtomSym L) ℕ) (B u v : ℕ),
        projG.WellFormed atomArity → (∀ w ∈ projG.vars, w < B) → u < B → v < B →
        ((ds.any fun φ => decL (projG ++ instPPFormula φ [u, v] B)) = true ↔
          ∃ (M : Type) (_ : Nonempty M) (_ : L.Structure M),
            M ⊨ T ∧ ∃ σ : ℕ → M, InstanceSatisfied σ projG ∧ σ u ≠ σ v) := by
    intro L T decL ds hdec_spec hds_spec projG B u v hWF hB_proj huB hvB
    simp only [List.any_eq_true]; constructor
    · rintro ⟨φ, hφ, ht⟩
      obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP ((hdec_spec _).mpr ht)
      rw [InstanceSatisfied.append_iff] at hσ
      refine ⟨M, hne, hst, hMT, σ, hσ.1,
        (hds_spec M hMT (σ u) (σ v)).mpr ⟨φ, hφ, fun j => σ (B + j.val), ?_⟩⟩
      have hall := (instanceSatisfied_instPPFormula_iff φ [u, v] rfl B σ).mp hσ.2
      have heq_vec : (fun i : Fin 2 => σ ([u, v][i.val]'i.isLt)) = ![σ u, σ v] := by
        ext i; fin_cases i <;> rfl
      rwa [← heq_vec]
    · rintro ⟨M, hne, hst, hMT, σ, hσ_proj, huv_ne⟩
      obtain ⟨φ, hφ, ys, hys⟩ := (hds_spec M hMT (σ u) (σ v)).mp huv_ne
      refine ⟨φ, hφ, (hdec_spec _).mp ?_⟩
      let σ' : ℕ → M := fun w =>
        if w < B then σ w else if h : w - B < φ.numQuant then ys ⟨w - B, h⟩ else σ w
      have hWF' : (projG ++ instPPFormula φ [u, v] B).WellFormed atomArity := fun c hc =>
        (List.mem_append.mp hc).elim (hWF c) (wellFormed_instPPFormula φ [u, v] B c)
      refine mem_theoryCSP_of_model hWF' σ' (InstanceSatisfied.append_iff.mpr
        ⟨(InstanceSatisfied.congr fun w hw => by simp [σ', hB_proj w hw]).mpr hσ_proj, ?_⟩)
      rw [instanceSatisfied_instPPFormula_iff φ [u, v] rfl B σ']
      refine (forall₂_congr fun at_ _ => iff_of_eq (congrArg (PPAtom.Realize M at_) ?_)).mpr hys
      ext x; cases x with | inl i => fin_cases i <;> simp [σ', huB, hvB] | inr j => simp [σ']
  have hstep_wf : ∀ F, F.WellFormed atomArity → (mergeStep F).WellFormed atomArity := by
    intro F hWF; dsimp only [mergeStep]; cases findMerge F with
    | none => exact hWF
    | some uv =>
      intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      simpa [Constraint.relabel] using hWF c₀ hc₀
  have hstep_sat : ∀ F, F.WellFormed atomArity →
      (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
        mergeStep F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := fun F hWF => by
    dsimp only [mergeStep]; cases hf : findMerge F with
    | none => rfl
    | some uv =>
      rcases uv with ⟨u, v⟩
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have hmust_uv : mustMerge F (u, v) = true := List.find?_some hf
      simp only [mustMerge, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hmust_uv
      constructor
      · intro hFmem
        obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hFmem
        have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) T₁ :=
          (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl
            (LHom.isExpansionOn_reduct LHom.sumInl M) T₁).mp (Theory.model_union_iff.mp hMT).1
        have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) T₂ :=
          (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr
            (LHom.isExpansionOn_reduct LHom.sumInr M) T₂).mp (Theory.model_union_iff.mp hMT).2
        rcases (instanceSatisfied_sum_iff σ F).mp hσ with ⟨hsat1, hsat2⟩
        have hσ_eq : σ u = σ v := by
          by_contra hne_uv; rcases hmust_uv.2 with h1 | h2
          · have ht := (hcan_iff hdec₁_spec hds₁ (projectLeft F) (maxVar F + 1) u v
              (wellFormed_projectLeft hWF)
              (fun _ hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, leftReduct L₁ L₂ M, hM1, σ, hsat1, hne_uv⟩
            exact Bool.false_ne_true (h1 ▸ ht)
          · have ht := (hcan_iff hdec₂_spec hds₂ (projectRight F) (maxVar F + 1) u v
              (wellFormed_projectRight hWF)
              (fun _ hw =>
                Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hu))
              (Nat.lt_succ_of_le (le_maxVar_of_mem_vars hv))).mpr
                ⟨M, hne, rightReduct L₁ L₂ M, hM2, σ, hsat2, hne_uv⟩
            exact Bool.false_ne_true (h2 ▸ ht)
        have hWF' : (F.relabel fun w => if w == v then u else w).WellFormed atomArity := by
          intro c hc; obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
          simpa [Constraint.relabel] using hWF c₀ hc₀
        refine mem_theoryCSP_of_model hWF' σ ((InstanceSatisfied.relabel_iff _ _ _).mpr
          ((InstanceSatisfied.congr fun w _ => ?_).mpr hσ))
        by_cases hw : w = v
        · subst hw; simp [hσ_eq]
        · simp [hw]
      · intro hGmem
        obtain ⟨M, _, _, _, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
        exact mem_theoryCSP_of_model hWF _ ((InstanceSatisfied.relabel_iff _ _ _).mp hσ)
  have hstep_card : ∀ F, (findMerge F).isSome →
      (mergeStep F).vars.toFinset.card < F.vars.toFinset.card := fun F hsome => by
    dsimp only [mergeStep]; cases hf : findMerge F with
    | none => simp [hf] at hsome
    | some uv =>
      rcases uv with ⟨u, v⟩
      obtain ⟨u', hu', hmap⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
      obtain ⟨v', hv', heq_uv⟩ := List.mem_map.mp hmap
      have hu : u ∈ F.vars := (Prod.mk.inj heq_uv).1 ▸ hu'
      have hv : v ∈ F.vars := (Prod.mk.inj heq_uv).2 ▸ hv'
      have huv_ne : u ≠ v := by
        have hm := List.find?_some hf; simp only [mustMerge, Bool.and_eq_true,
          decide_eq_true_eq] at hm; exact hm.1.ne
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩)
      · obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hwc
        by_cases h0 : w₀ = v
        · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact List.mem_toFinset.mpr hu
        · simp only [beq_iff_eq, h0, ↓reduceIte]
          exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c₀, hc₀, hw₀⟩)
      · obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp
          (List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hv))
        obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc; obtain ⟨w₀, _, hw₀⟩ := List.mem_map.mp hvc
        by_cases h0 : w₀ = v
        · simp only [h0, beq_self_eq_true, ↓reduceIte] at hw₀; exact huv_ne hw₀
        · simp only [beq_iff_eq, h0, ↓reduceIte] at hw₀
  have hfix : ∀ (k : ℕ) (G : CSP (AtomSym (L₁.sum L₂)) ℕ), G.vars.toFinset.card ≤ k →
      findMerge (mergeStep^[k] G) = none := fun k => by
    induction k with
    | zero =>
      intro G hk
      have hemp : G.vars.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hvars_nil : G.vars = [] := by
        cases hv : G.vars with
        | nil => rfl
        | cons x _ =>
          exact absurd (List.mem_toFinset.mpr (hv ▸ List.mem_cons_self))
            (hemp ▸ Finset.notMem_empty x)
      simp [findMerge, varPairs, hvars_nil]
    | succ k ih =>
      intro G hk; rw [Function.iterate_succ_apply]
      cases hf : findMerge G with
      | none =>
        have hm : mergeStep G = G := by simp [mergeStep, hf]
        have hfix_all : ∀ n, mergeStep^[n] G = G := fun n => by
          induction n with | zero => rfl | succ n ihn => rw [Function.iterate_succ_apply', ihn, hm]
        rw [hm, hfix_all k, hf]
      | some uv => have hlt := hstep_card G (by simp [hf]); exact ih (mergeStep G) (by omega)
  intro F; simp only [dec, Bool.and_eq_true, cspValidArity_eq_true_iff]
  have hiter_wf_sat : ∀ n, F.WellFormed atomArity →
      (mergeStep^[n] F).WellFormed atomArity ∧
        (F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ↔
          mergeStep^[n] F ∈ TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := fun n hWF => by
    induction n with
    | zero => exact ⟨hWF, Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact ⟨hstep_wf _ ih.1, ih.2.trans (hstep_sat _ ih.1)⟩
  constructor
  · intro hFmem
    have hWF := hFmem.1
    have hGmem := (hiter_wf_sat F.vars.length hWF).2.mp hFmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hGmem
    have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) T₁ :=
      (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl
        (LHom.isExpansionOn_reduct LHom.sumInl M) T₁).mp (Theory.model_union_iff.mp hMT).1
    have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) T₂ :=
      (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr
        (LHom.isExpansionOn_reduct LHom.sumInr M) T₂).mp (Theory.model_union_iff.mp hMT).2
    rcases (instanceSatisfied_sum_iff σ _).mp hσ with ⟨hsat1, hsat2⟩
    exact ⟨hWF,
      (hdec₁_spec _).mp (@mem_theoryCSP_of_model L₁ T₁ M hne (leftReduct L₁ L₂ M) hM1 _
        (wellFormed_projectLeft hGmem.1) σ hsat1),
      (hdec₂_spec _).mp (@mem_theoryCSP_of_model L₂ T₂ M hne (rightReduct L₁ L₂ M) hM2 _
        (wellFormed_projectRight hGmem.1) σ hsat2)⟩
  · rintro ⟨hWF, h1_t, h2_t⟩
    obtain ⟨hG_WF, hFG_iff⟩ := hiter_wf_sat F.vars.length hWF; rw [hFG_iff]
    let G := mergeStep^[F.vars.length] F
    have hG_fix : findMerge G = none := hfix F.vars.length F (List.toFinset_card_le F.vars)
    let V : Finset ℕ := G.vars.toFinset
    let P : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun p => p.1 < p.2
    have hpair_ok : ∀ p ∈ P, canBeNeq₁ G p.1 p.2 = true ∧ canBeNeq₂ G p.1 p.2 = true := by
      intro p hp
      obtain ⟨hVV, hlt⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hVV
      have hp_mem : p ∈ varPairs G := List.mem_flatMap.mpr ⟨p.1, List.mem_toFinset.mp hp1,
        List.mem_map.mpr ⟨p.2, List.mem_toFinset.mp hp2, rfl⟩⟩
      have hfalse : mustMerge G p = false :=
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp hG_fix p hp_mem)
      simp only [mustMerge, hlt, decide_true, Bool.true_and, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hfalse; exact hfalse
    obtain ⟨A₁, hneA₁, hstA₁, hTA₁, σA₁, hσA₁_sat, hσA₁_ne⟩ :=
      hind₁ (projectLeft G) ((hdec₁_spec _).mpr h1_t) P fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact (hcan_iff hdec₁_spec hds₁ (projectLeft G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectLeft hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).1
    obtain ⟨A₂, hneA₂, hstA₂, hTA₂, σA₂, hσA₂_sat, hσA₂_ne⟩ :=
      hind₂ (projectRight G) ((hdec₂_spec _).mpr h2_t) P fun p hp => by
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        exact (hcan_iff hdec₂_spec hds₂ (projectRight G) (maxVar G + 1) p.1 p.2
          (wellFormed_projectRight hG_WF)
          (fun w hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp1)))
          (Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hp2)))).mp
            (hpair_ok p hp).2
    have hInjOfNe : ∀ {A : Type} (σA : ℕ → A),
        (∀ p ∈ P, σA p.1 ≠ σA p.2) → Set.InjOn σA V := fun σA hne x hx y hy hxy => by
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy (hne (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩))
      · exact heq
      · exact absurd hxy.symm
          (hne (y, x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hx⟩, hgt⟩))
    obtain ⟨G₁', hG₁'_mem, hG₁'_spec⟩ := ep_diseq_extension hds₁ (wellFormed_projectLeft hG_WF)
      V (maxVar G + 1)
      (fun _ hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectLeft hw)))
      (fun _ hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₁ hTA₁ σA₁ hσA₁_sat (hInjOfNe σA₁ hσA₁_ne)
    obtain ⟨G₂', hG₂'_mem, hG₂'_spec⟩ := ep_diseq_extension hds₂ (wellFormed_projectRight hG_WF)
      V (maxVar G + 1)
      (fun _ hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (mem_vars_of_mem_projectRight hw)))
      (fun _ hw => Nat.lt_succ_of_le (le_maxVar_of_mem_vars (List.mem_toFinset.mp hw)))
      A₂ hTA₂ σA₂ hσA₂_sat (hInjOfNe σA₂ hσA₂_ne)
    obtain ⟨M₁, M₂, hne1, hne2, hst1, hst2, ⟨e⟩, hM1, hM2, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
      hcompat G₁' G₂' hG₁'_mem hG₂'_mem
    obtain ⟨hs₁_sat, hs₁_inj⟩ := hG₁'_spec M₁ hM1 s₁ hs₁
    obtain ⟨hs₂_sat, hs₂_inj⟩ := hG₂'_spec M₂ hM2 s₂ hs₂
    obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset V (e ∘ s₁) s₂
      (fun x hx y hy hxy => hs₁_inj hx hy (e.injective hxy)) hs₂_inj
    let f : M₁ ≃ M₂ := e.trans π
    let st2On1 : L₂.Structure M₁ :=
      { funMap := fun {n} fn xs => f.symm (Structure.funMap fn (f ∘ xs))
        RelMap := fun {n} r xs => Structure.RelMap r (f ∘ xs) }
    let e2 : @FirstOrder.Language.Equiv L₂ M₁ M₂ st2On1 hst2 :=
      { toEquiv := f, map_fun' := fun fn xs => by simp [st2On1], map_rel' := fun _ _ => Iff.rfl }
    let stSum : (L₁.sum L₂).Structure M₁ := @PaperLib.ModelTheory.sumStructure L₁ L₂ M₁ hst1 st2On1
    have hM1_union : @Theory.Model (L₁.sum L₂) M₁ stSum (unionOfTheories T₁ T₂) :=
      model_unionOfTheories_iff.mpr
        ⟨(@LHom.onTheory_model L₁ (L₁.sum L₂) M₁ hst1 stSum LHom.sumInl
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl } T₁).mpr hM1,
         (@LHom.onTheory_model L₂ (L₁.sum L₂) M₁ st2On1 stSum LHom.sumInr
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl } T₂).mpr
            ((e2.toElementaryEmbedding.elementarilyEquivalent.theory_model_iff).mpr hM2)⟩
    refine @mem_theoryCSP_of_model (L₁.sum L₂) (unionOfTheories T₁ T₂) M₁ hne1 stSum hM1_union
      G hG_WF s₁ ((@instanceSatisfied_sum_iff L₁ L₂ M₁ stSum s₁ G).mpr ⟨hs₁_sat, ?_⟩)
    change @InstanceSatisfied L₂ M₁ st2On1 s₁ (projectRight G)
    rw [← @InstanceSatisfied.map_equiv L₂ M₁ M₂ st2On1 hst2 e2 s₁ (projectRight G)]
    exact (InstanceSatisfied.congr fun v hv =>
      hπ v (List.mem_toFinset.mpr (mem_vars_of_mem_projectRight hv))).mpr hs₂_sat
end PPCompilationAndTractability
end PaperLib.CSP
