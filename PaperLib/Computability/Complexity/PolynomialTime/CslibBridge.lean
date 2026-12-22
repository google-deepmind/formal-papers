/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Bridges to Binary Prefix-Free Encodings

This module connects `PaperLib`'s multi-stack polynomial-time predicate
`Computability.ComputableInPolyTime` (over finite-alphabet list encodings such as
`Computability.unaryUnit`, `Computability.encodeBool`, `id : List Bool → List Bool`, and
`Computability.encodeProdList`) with injective binary prefix-free embeddings (`encBits`, `encBool`,
`encUnary`, `encPair`, `encList`) and binary multi-tape polynomial-time certificates
(`MultiTapePolyTime`). All theorems are proved under standard Lean axioms.

It also centralizes general re-encoding transfer, framed-list and unary-token list encoding
bridges, constant-width list-flattening lemmas, and implicit-encoding curried combinators under
`PaperLib.Computability.PolyCombinators`.

## Main definitions

- `PaperLib.Computability.frameBits`, `PaperLib.Computability.encBits`,
  `PaperLib.Computability.encBool`, `PaperLib.Computability.encUnary`,
  `PaperLib.Computability.encPair`, `PaperLib.Computability.encList`: self-contained injective
  binary prefix-free encodings.
- `PaperLib.Computability.MultiTapePolyTime`: binary polynomial-time computability between
  injective binary embeddings.
- `PaperLib.Computability.HasCslibEncoding`: typeclass witnessing a bidirectional polynomial-time
  encoding bridge between a finite-alphabet encoding `ea : α → List αΓ` and an injective binary
  embedding `enc : α ↪ List Bool`.

## Main results

- `PaperLib.Computability.computableInPolyTime_of_multiTape`: transfers a binary polynomial-time
  certificate directly to `Computability.ComputableInPolyTime`.
- `PaperLib.Computability.computableInPolyTime_of_cslib`: transfers a binary polynomial-time
  certificate along `HasCslibEncoding` instances.
- `PaperLib.Computability.computableInPolyTime_of_multiTape_word`: word-level transfer for
  arbitrary (not necessarily injective) binary word encodings.
- `PaperLib.Computability.computableInPolyTime_reencode_along`,
  `PaperLib.Computability.computableInPolyTime_of_encode_eq`: general and output-only re-encoding
  transfer lemmas.
- `PaperLib.Computability.HasCslibEncoding.of_framedList`,
  `PaperLib.Computability.HasCslibEncoding.of_unaryTokenList`: reusable list-encoding bridges to
  `PaperLib.Computability.encList`.
- `PaperLib.Computability.getElem?_flatMap_const`,
  `PaperLib.Computability.length_flatMap_const`,
  `PaperLib.Computability.getD_flatMap_const`,
  `PaperLib.Computability.length_filter_range_lt`,
  `PaperLib.Computability.flatMap_finRange_eq_range`,
  `PaperLib.Computability.getD_map_finRange`,
  `PaperLib.Computability.getD_map_range_lt`,
  `PaperLib.Computability.encodeProdList_injective`: shared list-indexing and product-encoding
  lemmas for polynomial-time reductions.
- `PaperLib.Computability.PolyCombinators`: implicit-encoding curried closure combinators
  (`pfst`..`papp`) scoped in a dedicated sub-namespace to avoid polluting `PaperLib.Computability`.

## References

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge
  University Press (2009), DOI `10.1017/CBO9780511804090`, ISBN `978-0-521-42426-4`.
- Michael Sipser, *Introduction to the Theory of Computation*, 2nd ed., Thomson Course Technology
  (2006), ISBN `978-0-619-21764-8`.

## Tags

polynomial time, Turing machine, multi-tape, encoding bridge
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### 0. Self-Contained Prefix-Free Binary Embeddings -/

/-- Prefix-free binary framing: each payload bit `b` is encoded as `[true, b]`, terminated by
`[false]`. -/
@[expose] def frameBits (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false]

@[simp]
theorem frameBits_nil : frameBits [] = [false] := rfl

@[simp]
theorem frameBits_cons (b : Bool) (w : List Bool) :
    frameBits (b :: w) = true :: b :: frameBits w := rfl

private theorem frameBits_append_inj :
    ∀ {u₁ u₂ v₁ v₂ : List Bool},
      frameBits u₁ ++ v₁ = frameBits u₂ ++ v₂ → u₁ = u₂ ∧ v₁ = v₂
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b₁ :: u₁, b₂ :: u₂, v₁, v₂, h => by
    simp only [frameBits_cons, List.cons_append, List.cons.injEq, true_and] at h
    rcases frameBits_append_inj h.2 with ⟨hu, hv⟩
    exact ⟨by rw [h.1, hu], hv⟩

/-- Identity embedding of raw bit strings. -/
@[expose] def encBits : List Bool ↪ List Bool :=
  Function.Embedding.refl _

/-- Single-bit embedding of Booleans. -/
@[expose] def encBool : Bool ↪ List Bool where
  toFun b := [b]
  inj' _ _ h := (List.cons.inj h).1

/-- Unary binary embedding `n ↦ List.replicate n true`. -/
@[expose] def encUnary : ℕ ↪ List Bool where
  toFun n := List.replicate n true
  inj' _ _ h := by simpa using congrArg List.length h

@[simp]
theorem encUnary_apply (n : ℕ) : encUnary n = List.replicate n true := rfl

/-- Prefix-free pair embedding `frameBits (encA p.1) ++ encB p.2`. -/
def encPair {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    α × β ↪ List Bool where
  toFun p := frameBits (encA p.1) ++ encB p.2
  inj' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases frameBits_append_inj h with ⟨ha, hb⟩
    exact Prod.ext (encA.injective ha) (encB.injective hb)

@[simp]
theorem encPair_apply {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (p : α × β) :
    encPair encA encB p = frameBits (encA p.1) ++ encB p.2 := by rfl

private theorem encList_inj_aux {α : Type} (enc : α ↪ List Bool) :
    ∀ {xs ys : List α},
      xs.flatMap (fun x ↦ frameBits (enc x)) = ys.flatMap (fun y ↦ frameBits (enc y)) →
      xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    have hpos : 0 < (frameBits (enc y) ++ ys.flatMap (fun z ↦ frameBits (enc z))).length := by
      simp [frameBits]
    rw [← h] at hpos
    simp at hpos
  | x :: xs, [], h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    have hpos : 0 < (frameBits (enc x) ++ xs.flatMap (fun z ↦ frameBits (enc z))).length := by
      simp [frameBits]
    rw [h] at hpos
    simp at hpos
  | x :: xs, y :: ys, h => by
    simp only [List.flatMap_cons] at h
    rcases frameBits_append_inj h with ⟨hxy, hrest⟩
    exact congrArg₂ List.cons (enc.injective hxy) (encList_inj_aux enc hrest)

/-- Prefix-free list embedding concatenating `frameBits (enc x)` for each element. -/
def encList {α : Type} (enc : α ↪ List Bool) : List α ↪ List Bool where
  toFun xs := xs.flatMap fun x ↦ frameBits (enc x)
  inj' _ _ h := encList_inj_aux enc h

@[simp]
theorem encList_nil {α : Type} (enc : α ↪ List Bool) : encList enc [] = [] := by rfl

@[simp]
theorem encList_cons {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    encList enc (x :: xs) = frameBits (enc x) ++ encList enc xs := by rfl

/-- Binary polynomial-time computability between injective binary embeddings. -/
@[expose] def MultiTapePolyTime {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  _root_.Computability.ComputableInPolyTime encIn encOut f

/-! ### 1. Multi-Tape to Multi-Stack Transfer and Encoding Bridges -/

/-- Transfer a binary polynomial-time certificate directly to `Computability.ComputableInPolyTime`
under the same injective binary embeddings. -/
theorem computableInPolyTime_of_multiTape {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (h : MultiTapePolyTime f encIn encOut) :
    _root_.Computability.ComputableInPolyTime encIn encOut f :=
  h

/-- Word-level transfer from binary polynomial-time computability to arbitrary (not necessarily
injective) binary word encodings `ea : α → List Bool` and `eb : β → List Bool`. -/
theorem computableInPolyTime_of_multiTape_word {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {g : List Bool → List Bool}
    (hg : MultiTapePolyTime g encBits encBits)
    (heq : ∀ x, eb (f x) = g (ea x)) :
    _root_.Computability.ComputableInPolyTime ea eb f :=
  (computableInPolyTime_of_multiTape hg).reencode heq

/-- General re-encoding transfer along a map `ι : α' → α` preserving both input and output word
encodings. -/
theorem computableInPolyTime_reencode_along {α β α' β' αΓ βΓ : Type}
    {ea : α → List αΓ} {ea' : α' → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {f' : α' → β'}
    (h : _root_.Computability.ComputableInPolyTime ea eb f)
    (ι : α' → α) (ha : ∀ x, ea' x = ea (ι x)) (hb : ∀ x, eb' (f' x) = eb (f (ι x))) :
    _root_.Computability.ComputableInPolyTime ea' eb' f' := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm
       inputAlphabet := M.inputAlphabet
       outputAlphabet := M.outputAlphabet
       time := M.time
       outputsFun := fun x ↦ by
         have hm := M.outputsFun (ι x)
         rwa [← ha x, ← hb x] at hm }⟩

/-- Output-only re-encoding transfer when two functions produce identical output words. -/
theorem computableInPolyTime_of_encode_eq {α β γ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : _root_.Computability.ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    _root_.Computability.ComputableInPolyTime ea ec g :=
  computableInPolyTime_reencode_along hf id (fun _ ↦ rfl) heq

/-- Bidirectional polynomial-time encoding bridge between a finite-alphabet encoding
`ea : α → List αΓ` and an injective binary embedding `enc : α ↪ List Bool`. -/
class HasCslibEncoding {α αΓ : Type} (ea : α → List αΓ) (enc : outParam (α ↪ List Bool)) :
    Prop where
  /-- Polynomial-time translation from `ea` to `enc`. -/
  to_cslib : _root_.Computability.ComputableInPolyTime ea enc id
  /-- Polynomial-time translation from `enc` back to `ea`. -/
  of_cslib : _root_.Computability.ComputableInPolyTime enc ea id

/-- Construct a `HasCslibEncoding` instance whenever `ea` agrees pointwise with `enc`. -/
theorem HasCslibEncoding.of_eq {α : Type} {ea : α → List Bool} {enc : α ↪ List Bool}
    (h : ∀ a, ea a = enc a) : HasCslibEncoding ea enc where
  to_cslib := (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun a ↦ (h a).symm
  of_cslib := (computableInPolyTime_id (id : List Bool → List Bool)).reencode h

/-- Every injective binary embedding bridges trivially to itself. -/
instance instHasCslibEncodingEmb {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun a ↦ enc a) enc :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- Raw bit strings (`id : List Bool → List Bool`) bridge directly to `encBits`. -/
instance instHasCslibEncodingBits :
    HasCslibEncoding (id : List Bool → List Bool) encBits :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- `Computability.encodeBool` bridges directly to `encBool`. -/
instance instHasCslibEncodingBool :
    HasCslibEncoding encodeBool encBool :=
  HasCslibEncoding.of_eq fun _ ↦ rfl

/-- Unit-alphabet unary encoding `unaryUnit` bridges to binary unary encoding `encUnary`. -/
instance instHasCslibEncodingUnary : HasCslibEncoding unaryUnit encUnary where
  to_cslib := (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun n ↦ by
    rw [encUnary_apply, unaryUnit_def, List.map_replicate]; rfl
  of_cslib := (computableInPolyTime_map (fun _ : Bool ↦ ())).reencode fun n ↦ by
    rw [unaryUnit_def, encUnary_apply, List.map_replicate]; rfl

private theorem flatMap_range_getD {α β : Type*} (w : List α) (d : α) (f : α → List β) :
    (List.range w.length).flatMap (fun i ↦ f (w.getD i d)) = w.flatMap f := by
  induction w with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simpa using congrArg (f a ++ ·) ih

private theorem length_flatMap_pair (u : List Bool) :
    (u.flatMap (fun b ↦ [true, b])).length = 2 * u.length := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

private theorem computableInPolyTime_frameBits :
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  let hf : _root_.Computability.ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  have hbody := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hf
  exact (polyTime_list_append hbody (computableInPolyTime_const _ id [false])).of_eq fun w ↦ by
    simp only [frameBits, id_eq]
    rw [flatMap_range_getD w false (fun b ↦ [true, b])]

private def unframeFstStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  if p.2.headD false then p.2
  else if p.1.1.getD (2 * p.1.2) false then
    false :: p.1.1.getD (2 * p.1.2 + 1) false :: p.2.tail
  else
    true :: p.2.tail

private theorem iterUnary_unframeFstStep (u v : List Bool) (k : ℕ) :
    iterUnary unframeFstStep (fun _ ↦ [false]) (frameBits u ++ v) k =
      if k ≤ u.length then false :: (u.take k).reverse else true :: u.reverse := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, ih]
    by_cases hk : k < u.length
    · have hk' : k ≤ u.length := Nat.le_of_lt hk
      have hk1 : k + 1 ≤ u.length := hk
      simp only [hk', hk1, ↓reduceIte]
      have hget0 : (frameBits u ++ v).getD (2 * k) false = true := by
        have hlen : 2 * k < (u.flatMap (fun b ↦ [true, b])).length := by
          rw [length_flatMap_pair]; omega
        rw [frameBits, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlen]
        have hget : ∀ (w : List Bool) (j : ℕ), j < w.length →
            (w.flatMap (fun b ↦ [true, b]))[2 * j]? = some true := by
          intro w
          induction w with
          | nil => intro _ h; simp at h
          | cons b bs ihw =>
            intro j hj
            cases j with
            | zero => simp
            | succ j =>
              have hj' : j < bs.length := by simpa using hj
              simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega] using ihw j hj'
        rw [hget u k hk]; rfl
      have hget1 : (frameBits u ++ v).getD (2 * k + 1) false = u[k]'hk := by
        have hlen : 2 * k + 1 < (u.flatMap (fun b ↦ [true, b])).length := by
          rw [length_flatMap_pair]; omega
        rw [frameBits, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlen]
        have hget : ∀ (w : List Bool) (j : ℕ) (hj : j < w.length),
            (w.flatMap (fun b ↦ [true, b]))[2 * j + 1]? = some (w[j]'hj) := by
          intro w
          induction w with
          | nil => intro _ h; simp at h
          | cons b bs ihw =>
            intro j hj
            cases j with
            | zero => simp
            | succ j =>
              have hj' : j < bs.length := by simpa using hj
              simpa [List.flatMap_cons, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using
                ihw j hj'
        rw [hget u k hk]; rfl
      simp only [unframeFstStep, List.headD_cons, Bool.false_eq_true, ↓reduceIte, hget0, hget1,
        List.tail_cons, List.take_succ_eq_append_getElem hk, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    · by_cases heq : k = u.length
      · subst heq
        have hnot : ¬ u.length + 1 ≤ u.length := by omega
        simp only [le_refl, hnot, ↓reduceIte]
        have hget0 : (frameBits u ++ v).getD (2 * u.length) false = false := by
          have hlen : (u.flatMap (fun b ↦ [true, b])).length = 2 * u.length :=
            length_flatMap_pair u
          rw [frameBits, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hlen, Nat.sub_self]
          simp
        simp only [unframeFstStep, List.headD_cons, Bool.false_eq_true, ↓reduceIte, hget0,
          List.tail_cons, List.take_length]
      · have hgt : ¬ k ≤ u.length := by omega
        have hgt' : ¬ k + 1 ≤ u.length := by omega
        simp only [hgt, hgt', ↓reduceIte, unframeFstStep, List.headD_cons]

private theorem length_iterUnary_unframeFstStep (bs : List Bool) (k : ℕ) :
    (iterUnary unframeFstStep (fun _ ↦ [false]) bs k).length ≤ k + 1 := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    simp only [unframeFstStep]
    split_ifs
    · omega
    · simp only [List.length_cons, List.length_tail]; omega
    · simp only [List.length_cons, List.length_tail]; omega

private theorem computableInPolyTime_unframeFst :
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id
      (fun bs : List Bool ↦ (iterUnary unframeFstStep (fun _ ↦ [false]) bs bs.length).tail.reverse)
        := by
  let hfst := computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  let hsnd := computableInPolyTime_snd (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  let hbs := hfst.comp (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
  let hk := hfst.comp (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
  let h2k := polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hk
  let h2k1 := polyTime_add h2k (computableInPolyTime_const _ unaryUnit 1)
  let hdone := hsnd.comp computableInPolyTime_list_headD
  let htail := hsnd.comp computableInPolyTime_list_tail
  let hstep : _root_.Computability.ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) unframeFstStep :=
    ComputableInPolyTime.ite hdone hsnd
      (ComputableInPolyTime.ite (polyTime_list_getD hbs h2k)
        (polyTime_list_cons (computableInPolyTime_const _ encodeBool false)
          (polyTime_list_cons (polyTime_list_getD hbs h2k1) htail))
        (polyTime_list_cons (computableInPolyTime_const _ encodeBool true) htail))
  have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
    (computableInPolyTime_const _ id [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun bs j hj ↦ by
      have h1 := length_iterUnary_unframeFstStep bs j
      simp only [id_eq] at hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
      omega
  exact (hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse

private theorem unframeFst_eq (u v : List Bool) :
    (iterUnary unframeFstStep (fun _ ↦ [false]) (frameBits u ++ v)
      (frameBits u ++ v).length).tail.reverse = u := by
  have hlen : ¬ (frameBits u ++ v).length ≤ u.length := by
    simp only [frameBits, List.length_append, length_flatMap_pair, List.length_singleton]
    omega
  rw [iterUnary_unframeFstStep u v (frameBits u ++ v).length]
  simp only [hlen, ↓reduceIte, List.tail_cons, List.reverse_reverse]

/-- Disjoint-sum product encoding `encodeProdList ea eb` bridges to framed pair encoding
`encPair encA encB` whenever `ea` and `eb` bridge to `encA` and `encB`. -/
instance instHasCslibEncodingProd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    [ha : HasCslibEncoding ea encA] [hb : HasCslibEncoding eb encB] :
    HasCslibEncoding (encodeProdList ea eb) (encPair encA encB) where
  to_cslib := by
    have hfst : _root_.Computability.ComputableInPolyTime (encodeProdList ea eb)
        (id : List Bool → List Bool) (fun p ↦ frameBits (encA p.fst)) :=
      ((computableInPolyTime_fst ea eb).comp ha.to_cslib).comp
        (computableInPolyTime_reencode_along computableInPolyTime_frameBits encA
          (fun _ ↦ rfl) (fun _ ↦ rfl))
    have hsnd : _root_.Computability.ComputableInPolyTime (encodeProdList ea eb)
        (id : List Bool → List Bool) (fun p ↦ encB p.snd) :=
      ((computableInPolyTime_snd ea eb).comp hb.to_cslib).comp
        (computableInPolyTime_reencode_along (computableInPolyTime_id (id : List Bool → List Bool))
          encB (fun _ ↦ rfl) (fun _ ↦ rfl))
    exact computableInPolyTime_of_encode_eq
      ((hfst.prodMk hsnd).comp computableInPolyTime_list_append) fun p ↦ by simp [encPair_apply]
  of_cslib := by
    have hfstRaw : _root_.Computability.ComputableInPolyTime (encPair encA encB) encA Prod.fst :=
      computableInPolyTime_unframeFst.reencode fun p ↦ (unframeFst_eq (encA p.1) (encB p.2)).symm
    have hfst : _root_.Computability.ComputableInPolyTime (encPair encA encB) ea Prod.fst :=
      hfstRaw.comp ha.of_cslib
    have hdrop : _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id
        (fun bs : List Bool ↦
          bs.drop (2 * (iterUnary unframeFstStep (fun _ ↦ [false]) bs
            bs.length).tail.reverse.length + 1)) :=
      polyTime_list_drop (computableInPolyTime_id _)
        (polyTime_add
          (polyTime_mul (computableInPolyTime_const _ unaryUnit 2)
            (computableInPolyTime_unframeFst.comp (computableInPolyTime_length _)))
          (computableInPolyTime_const _ unaryUnit 1))
    have hsndRaw : _root_.Computability.ComputableInPolyTime (encPair encA encB) encB Prod.snd :=
      hdrop.reencode fun p ↦ by
        simp only [encPair_apply, unframeFst_eq]
        have hlen : (frameBits (encA p.1)).length = 2 * (encA p.1).length + 1 := by
          simp only [frameBits, List.length_append, length_flatMap_pair, List.length_singleton]
        rw [← hlen, List.drop_left]
    have hsnd : _root_.Computability.ComputableInPolyTime (encPair encA encB) eb Prod.snd :=
      hsndRaw.comp hb.of_cslib
    exact (hfst.prodMk hsnd).of_eq fun _ ↦ rfl

/-- Transfer any binary polynomial-time certificate to `Computability.ComputableInPolyTime`
along synthesized `HasCslibEncoding` bridges. -/
theorem computableInPolyTime_of_cslib {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    [ha : HasCslibEncoding ea encA] [hb : HasCslibEncoding eb encB]
    (hf : MultiTapePolyTime f encA encB) :
    _root_.Computability.ComputableInPolyTime ea eb f :=
  (ha.to_cslib.comp (computableInPolyTime_of_multiTape hf)).comp hb.of_cslib

private def unpadPairChunk (bs : List Bool) (i : ℕ) : List Bool :=
  if bs.getD (2 * i) false then [true, bs.getD (2 * i + 1) false] else [false]

private theorem unpadPairs_append (u v : List Bool) (hu : Even u.length) :
    (List.range ((u ++ v).length / 2)).flatMap (unpadPairChunk (u ++ v)) =
      (List.range (u.length / 2)).flatMap (unpadPairChunk u) ++
        (List.range (v.length / 2)).flatMap (unpadPairChunk v) := by
  rcases hu with ⟨m, hm⟩
  have hlen : (u ++ v).length / 2 = m + v.length / 2 := by
    rw [List.length_append, hm]; omega
  rw [hlen, show u.length / 2 = m by omega, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m := List.mem_range.mp hi
    simp only [unpadPairChunk, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show 2 * i < u.length by omega),
      List.getElem?_append_left (show 2 * i + 1 < u.length by omega)]
  · refine List.flatMap_congr fun i _ ↦ ?_
    simp only [unpadPairChunk, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show u.length ≤ 2 * (m + i) by omega),
      List.getElem?_append_right (show u.length ≤ 2 * (m + i) + 1 by omega),
      show 2 * (m + i) - u.length = 2 * i by omega,
      show 2 * (m + i) + 1 - u.length = 2 * i + 1 by omega]

private theorem unpadPairs_block (w : List Bool) :
    let blk := w.flatMap (fun b ↦ [true, b]) ++ [false, false]
    (List.range (blk.length / 2)).flatMap (unpadPairChunk blk) = frameBits w := by
  induction w with
  | nil => simp [unpadPairChunk, frameBits]
  | cons b w ih =>
    have hcons : (b :: w).flatMap (fun b ↦ [true, b]) ++ [false, false] =
        [true, b] ++ (w.flatMap (fun b ↦ [true, b]) ++ [false, false]) := by simp
    dsimp only at ih ⊢
    rw [hcons, unpadPairs_append [true, b] _ ⟨1, rfl⟩, ih]
    simp [unpadPairChunk, frameBits_cons]

private theorem unpadPairs_framedList {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    let s := xs.flatMap fun x ↦ (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]
    (List.range (s.length / 2)).flatMap (unpadPairChunk s) = encList enc xs := by
  induction xs with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    have heven : Even ((enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]).length := by
      refine ⟨(enc x).length + 1, ?_⟩
      simp only [List.length_append, length_flatMap_pair, List.length_cons, List.length_nil]
      omega
    dsimp only at ih ⊢
    rw [List.flatMap_cons, unpadPairs_append _ _ heven, unpadPairs_block, ih, encList_cons]

private def padFramedStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD p.1.2 false
  if p.2.headD false then
    false :: b :: p.2.tail
  else if b then
    true :: true :: p.2.tail
  else
    false :: false :: false :: p.2.tail

private theorem iterUnary_padFramedStep_prefix (u v : List Bool) (init : List Bool)
    {k : ℕ} (hk : k ≤ u.length) :
    iterUnary padFramedStep (fun _ ↦ init) (u ++ v) k =
      iterUnary padFramedStep (fun _ ↦ init) u k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, iterUnary_succ, ih (by omega)]
    simp only [padFramedStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show k < u.length by omega)]

private theorem iterUnary_padFramedStep_append (u v : List Bool) (init : List Bool) (k : ℕ) :
    iterUnary padFramedStep (fun _ ↦ init) (u ++ v) (u.length + k) =
      iterUnary padFramedStep
        (fun _ ↦ iterUnary padFramedStep (fun _ ↦ init) u u.length) v k := by
  induction k with
  | zero => simpa using iterUnary_padFramedStep_prefix u v init le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, iterUnary_succ, ih, iterUnary_succ]
    simp only [padFramedStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right u.length k), Nat.add_sub_cancel_left]

private theorem iterUnary_padFramedStep_frame (w acc : List Bool) :
    iterUnary padFramedStep (fun _ ↦ false :: acc) (frameBits w) (frameBits w).length =
      false :: ((w.flatMap (fun b ↦ [true, b]) ++ [false, false]).reverse ++ acc) := by
  induction w generalizing acc with
  | nil => simp [frameBits, iterUnary_succ, iterUnary_zero, padFramedStep]
  | cons b w ih =>
    have hEq : frameBits (b :: w) = [true, b] ++ frameBits w := rfl
    rw [hEq, List.length_append, iterUnary_padFramedStep_append [true, b] (frameBits w)]
    have h2 : iterUnary padFramedStep (fun _ ↦ false :: acc) [true, b] ([true,
      b] : List Bool).length =
        false :: (b :: true :: acc) := by
      simp [iterUnary_succ, iterUnary_zero, padFramedStep]
    rw [h2, ih (b :: true :: acc)]
    simp [List.append_assoc]

private theorem iterUnary_padFramedStep_list {α : Type} (enc : α ↪ List Bool)
    (xs : List α) (acc : List Bool) :
    iterUnary padFramedStep (fun _ ↦ false :: acc) (encList enc xs) (encList enc xs).length =
      false ::
        ((xs.flatMap fun x ↦ (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]).reverse
          ++ acc) := by
  induction xs generalizing acc with
  | nil => simp [iterUnary_zero]
  | cons x xs ih =>
    rw [encList_cons, List.length_append,
      iterUnary_padFramedStep_append (frameBits (enc x)) (encList enc xs),
      iterUnary_padFramedStep_frame (enc x) acc, ih]
    simp [List.append_assoc]

private theorem length_iterUnary_padFramedStep (bs : List Bool) (k : ℕ) :
    (iterUnary padFramedStep (fun _ ↦ [false]) bs k).length ≤ 2 * k + 1 := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    simp only [padFramedStep]
    split_ifs <;> simp <;> omega

/-- Bridge any doubly-terminated framed binary list encoding (`[true, b]` per bit followed by
`[false, false]`, such as `encodeBinaryNatList`, `encodeBinaryIntList`, or `encodeFramedBoolLists`)
to `PaperLib.Computability.encList enc`. -/
theorem HasCslibEncoding.of_framedList {α : Type} {eList : List α → List Bool}
    {enc : α ↪ List Bool}
    (heq : ∀ xs,
      eList xs = xs.flatMap fun x ↦ (enc x).flatMap (fun b ↦ [true, b]) ++ [false, false]) :
    HasCslibEncoding eList (encList enc) where
  to_cslib := by
    let hbs := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
    let hi := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
    let h2i := polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hi
    let h2i1 := polyTime_add h2i (computableInPolyTime_const _ unaryUnit 1)
    let hchunk : _root_.Computability.ComputableInPolyTime
        (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
        (fun p : List Bool × ℕ ↦ unpadPairChunk p.1 p.2) :=
      ComputableInPolyTime.ite (polyTime_list_getD hbs h2i)
        (polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
          (polyTime_list_cons (polyTime_list_getD hbs h2i1) (computableInPolyTime_const _ id [])))
        (computableInPolyTime_const _ id [false])
    let hhalf : _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
        (fun bs : List Bool ↦ bs.length / 2) :=
      ((computableInPolyTime_length (id : List Bool → List Bool)).prodMk
        (computableInPolyTime_const _ unaryUnit 2)).comp computableInPolyTime_div_unary
    have hbuild := hhalf.build_flatMap_bool hchunk
    exact hbuild.reencode fun xs ↦ by
      simp only [id_eq, heq xs, unpadPairs_framedList]
  of_cslib := by
    let hfst := computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    let hsnd := computableInPolyTime_snd (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    let hbs := hfst.comp (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
    let hi := hfst.comp (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
    let hb := polyTime_list_getD hbs hi
    let htail := hsnd.comp computableInPolyTime_list_tail
    let hstep : _root_.Computability.ComputableInPolyTime
        (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
          (id : List Bool → List Bool))
        (id : List Bool → List Bool) padFramedStep :=
      ComputableInPolyTime.ite (hsnd.comp computableInPolyTime_list_headD)
        (polyTime_list_cons (computableInPolyTime_const _ encodeBool false)
          (polyTime_list_cons hb htail))
        (ComputableInPolyTime.ite hb
          (polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
            (polyTime_list_cons (computableInPolyTime_const _ encodeBool true) htail))
          (polyTime_list_cons (computableInPolyTime_const _ encodeBool false)
            (polyTime_list_cons (computableInPolyTime_const _ encodeBool false)
              (polyTime_list_cons (computableInPolyTime_const _ encodeBool false) htail))))
    have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
      (computableInPolyTime_const _ id [false]) hstep
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun bs j hj ↦ by
        have h1 := length_iterUnary_padFramedStep bs j
        simp only [id_eq] at hj
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, id_eq]
        omega
    exact ((hiter.comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_reverse).reencode fun xs ↦ by
        simp only [id_eq, Function.comp_apply, iterUnary_padFramedStep_list enc xs [],
          List.append_nil, List.tail_cons, List.reverse_reverse, heq xs]

private def unframeUnaryStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD p.1.2 false
  if p.2.headD false then
    false :: p.2.tail
  else if b then
    true :: true :: p.2.tail
  else
    false :: false :: p.2.tail

private theorem iterUnary_unframeUnaryStep_prefix (u v : List Bool) (init : List Bool)
    {k : ℕ} (hk : k ≤ u.length) :
    iterUnary unframeUnaryStep (fun _ ↦ init) (u ++ v) k =
      iterUnary unframeUnaryStep (fun _ ↦ init) u k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, iterUnary_succ, ih (by omega)]
    simp only [unframeUnaryStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show k < u.length by omega)]

private theorem iterUnary_unframeUnaryStep_append (u v : List Bool) (init : List Bool) (k : ℕ) :
    iterUnary unframeUnaryStep (fun _ ↦ init) (u ++ v) (u.length + k) =
      iterUnary unframeUnaryStep
        (fun _ ↦ iterUnary unframeUnaryStep (fun _ ↦ init) u u.length) v k := by
  induction k with
  | zero => simpa using iterUnary_unframeUnaryStep_prefix u v init le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, iterUnary_succ, ih, iterUnary_succ]
    simp only [unframeUnaryStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right u.length k), Nat.add_sub_cancel_left]

private theorem iterUnary_unframeUnaryStep_frame (d : ℕ) (acc : List Bool) :
    iterUnary unframeUnaryStep (fun _ ↦ false :: acc) (frameBits (encUnary d))
        (frameBits (encUnary d)).length =
      false :: ((List.replicate d true ++ [false]).reverse ++ acc) := by
  induction d generalizing acc with
  | zero => simp [encUnary_apply, frameBits, iterUnary_succ, iterUnary_zero, unframeUnaryStep]
  | succ d ih =>
    have hEq : frameBits (encUnary (d + 1)) = [true, true] ++ frameBits (encUnary d) := by
      simp [encUnary_apply, List.replicate_succ]
    rw [hEq, List.length_append,
      iterUnary_unframeUnaryStep_append [true, true] (frameBits (encUnary d))]
    have h2 : iterUnary unframeUnaryStep (fun _ ↦ false :: acc) [true, true]
        ([true, true] : List Bool).length = false :: (true :: acc) := by
      simp [iterUnary_succ, iterUnary_zero, unframeUnaryStep]
    rw [h2, ih (true :: acc)]
    simp [List.replicate_succ, List.append_assoc]

private theorem iterUnary_unframeUnaryStep_list (xs : List ℕ) (acc : List Bool) :
    iterUnary unframeUnaryStep (fun _ ↦ false :: acc) (encList encUnary xs)
        (encList encUnary xs).length =
      false :: ((xs.flatMap fun d ↦ List.replicate d true ++ [false]).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp [iterUnary_zero]
  | cons d xs ih =>
    rw [encList_cons, List.length_append,
      iterUnary_unframeUnaryStep_append (frameBits (encUnary d)) (encList encUnary xs),
      iterUnary_unframeUnaryStep_frame d acc, ih]
    simp [List.append_assoc]

private theorem length_iterUnary_unframeUnaryStep (bs : List Bool) (k : ℕ) :
    (iterUnary unframeUnaryStep (fun _ ↦ [false]) bs k).length ≤ k + 1 := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    simp only [unframeUnaryStep]
    split_ifs <;> simp <;> omega

/-- Bridge any `0`-terminated unary-token list encoding
(`xs.flatMap (fun d ↦ List.replicate d true ++ [false])`) to `encList encUnary`. -/
theorem HasCslibEncoding.of_unaryTokenList {eList : List ℕ → List Bool}
    (heq : ∀ xs, eList xs = xs.flatMap fun d ↦ List.replicate d true ++ [false]) :
    HasCslibEncoding eList (encList encUnary) where
  to_cslib := by
    let hbs := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
    let hi := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
    let hchunk : _root_.Computability.ComputableInPolyTime
        (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
        (fun p : List Bool × ℕ ↦ if p.1.getD p.2 false then [true, true] else [false]) :=
      ComputableInPolyTime.ite (polyTime_list_getD hbs hi)
        (computableInPolyTime_const _ id [true, true])
        (computableInPolyTime_const _ id [false])
    have hmap := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool
      hchunk
    refine hmap.reencode fun xs ↦ ?_
    dsimp only [id_eq]
    rw [flatMap_range_getD _ false (fun b ↦ if b then [true, true] else [false]),
      heq xs, List.flatMap_assoc]
    induction xs with
    | nil => simp
    | cons d xs ih =>
      rw [List.flatMap_cons, encList_cons, ih]
      congr 1
      rw [List.flatMap_append, frameBits, encUnary_apply]
      simp [List.flatMap_replicate]
  of_cslib := by
    let hfst := computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    let hsnd := computableInPolyTime_snd (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    let hbs := hfst.comp (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)
    let hi := hfst.comp (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit)
    let hb := polyTime_list_getD hbs hi
    let htail := hsnd.comp computableInPolyTime_list_tail
    let hstep : _root_.Computability.ComputableInPolyTime
        (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
          (id : List Bool → List Bool))
        (id : List Bool → List Bool) unframeUnaryStep :=
      ComputableInPolyTime.ite (hsnd.comp computableInPolyTime_list_headD)
        (polyTime_list_cons (computableInPolyTime_const _ encodeBool false) htail)
        (ComputableInPolyTime.ite hb
          (polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
            (polyTime_list_cons (computableInPolyTime_const _ encodeBool true) htail))
          (polyTime_list_cons (computableInPolyTime_const _ encodeBool false)
            (polyTime_list_cons (computableInPolyTime_const _ encodeBool false) htail)))
    have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
      (computableInPolyTime_const _ id [false]) hstep (Polynomial.X + Polynomial.C 1)
      fun bs j hj ↦ by
        have h1 := length_iterUnary_unframeUnaryStep bs j
        simp only [id_eq] at hj
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, id_eq]
        omega
    exact ((hiter.comp computableInPolyTime_list_tail).comp
      computableInPolyTime_list_reverse).reencode fun xs ↦ by
        simp only [id_eq, Function.comp_apply, iterUnary_unframeUnaryStep_list xs [],
          List.append_nil, List.tail_cons, List.reverse_reverse, heq xs]

/-! ### 2. Shared List-Indexing and Product-Encoding Lemmas -/

/-- Constant-width `List.flatMap` indexing: if every block `f a` has length `m`, then for `j < m`
the `(k * m + j)`-th element of `L.flatMap f` is the `j`-th element of the `k`-th block. -/
theorem getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons,
      List.getElem?_append_right (by rw [hf, Nat.add_one_mul]; omega)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

/-- Length of `L.flatMap f` when every block `f a` has constant length `m`. -/
theorem length_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hf a, ih, Nat.succ_mul, Nat.add_comm]

/-- Constant-width `List.flatMap` indexing via `List.getD`. -/
theorem getD_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) (d : β) {k j : ℕ} (hk : k < L.length) (hj : j < m) :
    (L.flatMap f).getD (k * m + j) d = (f (L[k]'hk)).getD j d := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const hf L k j hj,
    List.getElem?_eq_getElem hk, Option.bind_some, List.getD_eq_getElem?_getD]

/-- Filtering `List.range n` by `k < d` (for `d ≤ n`) leaves exactly `d` elements. -/
theorem length_filter_range_lt (n d : ℕ) (hdn : d ≤ n) :
    ((List.range n).filter (fun k ↦ decide (k < d))).length = d := by
  have h : (List.range n).filter (fun k ↦ decide (k < d)) = List.range d := by
    rw [← Nat.add_sub_of_le hdn, List.range_add, List.filter_append,
      List.filter_eq_self.mpr (fun _ hi ↦ by simp [List.mem_range.mp hi]),
      List.filter_eq_nil_iff.mpr (fun _ hi ↦ by
        rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp),
      List.append_nil]
  rw [h, List.length_range]

/-- Grid flattening over `List.finRange`: concatenating row blocks `[i * m, ..., i * m + m - 1]`
over `i : Fin n` yields `List.range (n * m)`. -/
theorem flatMap_finRange_eq_range (n m : ℕ) :
    (List.finRange n).flatMap (fun i ↦ (List.finRange m).map fun j ↦ i.val * m + j.val) =
      List.range (n * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, List.range_add]
    congr 1
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    simp

/-- `List.getD` lookup on `(List.finRange n).map f` at any in-bounds index `i < n`. -/
theorem getD_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.finRange n).map f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_finRange]
  rfl

/-- `List.getD` lookup on `(List.range n).map f` at any in-bounds index `k < n`. -/
theorem getD_map_range_lt {α : Type*} {n : ℕ} (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]

private theorem filterMap_const_none {γ δ : Type*} :
    ∀ l : List γ, l.filterMap (fun _ ↦ (none : Option δ)) = []
  | [] => rfl
  | _ :: l => filterMap_const_none l

/-- Disjoint-sum product list encoding preserves injectivity. -/
theorem encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (List.filterMap Sum.getLeft?) h
  have h2 := congrArg (List.filterMap Sum.getRight?) h
  simp only [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
    Function.comp_def, Sum.getLeft?_inl, Sum.getLeft?_inr, Sum.getRight?_inl, Sum.getRight?_inr,
    List.filterMap_some, filterMap_const_none, List.append_nil, List.nil_append] at h1 h2
  exact Prod.ext (ha h1) (hb h2)

/-! ### 3. Scoped Implicit-Encoding Curried Combinators -/

namespace PolyCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

/-- First projection for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem pfst [Finite αΓ] [Finite βΓ] :
    _root_.Computability.ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

/-- Second projection for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem psnd [Finite αΓ] [Finite βΓ] :
    _root_.Computability.ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

/-- Constant map for `ComputableInPolyTime` with implicit encodings `ea`, `eb`. -/
theorem pconst [Finite αΓ] (b : β) :
    _root_.Computability.ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-- Curried unary addition for `ComputableInPolyTime`. -/
theorem padd {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

/-- Curried unary subtraction for `ComputableInPolyTime`. -/
theorem psub {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

/-- Curried unary multiplication for `ComputableInPolyTime`. -/
theorem pmul {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

/-- Curried unary division for `ComputableInPolyTime`. -/
theorem pdiv {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

/-- Curried unary remainder for `ComputableInPolyTime`. -/
theorem pmod {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

/-- Curried unary strict comparison for `ComputableInPolyTime`. -/
theorem plt {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

/-- Curried unary weak comparison for `ComputableInPolyTime`. -/
theorem ple {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

/-- Curried unary equality test for `ComputableInPolyTime`. -/
theorem peq {f g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-- Curried Boolean-list indexed lookup for `ComputableInPolyTime`. -/
theorem pget_d {f : α → List Bool} {g : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea id f)
    (hg : _root_.Computability.ComputableInPolyTime ea unaryUnit g) :
    _root_.Computability.ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

/-- Curried Boolean-list length in unary for `ComputableInPolyTime`. -/
theorem plen {f : α → List Bool} (hf : _root_.Computability.ComputableInPolyTime ea id f) :
    _root_.Computability.ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

/-- Curried Boolean-list concatenation for `ComputableInPolyTime`. -/
theorem papp {f g : α → List Bool}
    (hf : _root_.Computability.ComputableInPolyTime ea id f)
    (hg : _root_.Computability.ComputableInPolyTime ea id g) :
    _root_.Computability.ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end PolyCombinators

/-! ### 4. End-to-End Checked Polynomial-Time Witness -/

example :
    _root_.Computability.ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.fst + p.snd < p.fst * p.snd + 1)) :=
  PolyCombinators.plt
    (PolyCombinators.padd PolyCombinators.pfst PolyCombinators.psnd)
    (PolyCombinators.padd
      (PolyCombinators.pmul PolyCombinators.pfst PolyCombinators.psnd)
      (PolyCombinators.pconst 1))

end PaperLib.Computability
