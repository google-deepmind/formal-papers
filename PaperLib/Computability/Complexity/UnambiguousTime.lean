/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import Mathlib.Data.Fin.Tuple.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Unambiguous Polynomial-Time Membership from Unique Witness Relations

This module establishes unambiguous witness-relation criteria for membership in the complexity
classes `UP`, `coUP`, and `UP ∩ coUP` (`PaperLib.Complexity.UP`, `PaperLib.Complexity.coUP`) under
standard Lean axioms.

Given an encoded witness type `β` with a polynomial-time decoder `D : WitnessDecoder encW` and a
polynomial-time Boolean predicate `check : α × β → Bool`, the canonical unambiguous verifier
`PaperLib.Complexity.unambiguousWitnessVerifier` accepts a certificate `w` of prescribed polynomial
length `(2 * p + 1).eval |enc a|` if and only if `w` splits as `frame (encW b) ++ false^k` for a
witness `b` satisfying `check (a, b) = true`. Fixing all padding bits to `false` guarantees that
each valid witness `b` admits at most one accepted certificate of any fixed length, so uniqueness
of `b` directly yields `acceptCount ≤ 1` and places the language in `UP` (and, when a unique
total witness decides both acceptance and rejection, in `UP ∩ coUP` and hence `NPClass ∩ coNP`).

## Main definitions

* `PaperLib.Complexity.WitnessDecoder`: polynomial-time decoder inverting an injective binary
encoding.
* `PaperLib.Complexity.acceptCount`, `PaperLib.Complexity.UP`, `PaperLib.Complexity.coUP`,
  `PaperLib.Complexity.NPClass`, `PaperLib.Complexity.coNP`: unambiguous and nondeterministic
  polynomial-time complexity classes.
* `PaperLib.Complexity.unambiguousWitnessVerifier`: canonical zero-padded framed-witness verifier
  accepting at most one padded bit-string per decoded witness.

## Main results

* `PaperLib.Complexity.unambiguousWitnessVerifier_eq_true_iff`: exact characterization of accepted
  certificates as `frame (encW b) ++ List.replicate k false` with `check (a, b) = true`.
* `PaperLib.Complexity.computableInPolyTime_unambiguousWitnessVerifier`: polynomial-time
  computability of `unambiguousWitnessVerifier`.
* `PaperLib.Complexity.acceptCount_unambiguousWitnessVerifier_le_one`: when `check (a, ·)` accepts
  at most one witness `b`, at most one certificate of any length `n` is accepted.
* `PaperLib.Complexity.mem_UP_of_uniqueWitness`: a sound, complete, polynomial-time check with at
  most one valid witness per instance and polynomial witness length places a language in `UP`.
* `PaperLib.Complexity.mem_UP_inter_coUP_of_totalUniqueWitness`: a polynomial-time check admitting
  a unique polynomially bounded witness for every instance, together with a polynomial-time
  decision predicate on that witness, places a language in `UP ∩ coUP`.
* `PaperLib.Complexity.mem_NP_inter_coNP_of_totalUniqueWitness`: corollary placing any language
  with a total unique polynomial-time witness scheme in `NPClass ∩ coNP`.

## References

* L. G. Valiant, *Relative complexity of checking and evaluating*, Information Processing Letters
  5(1) (1976), 20–23, doi:10.1016/0020-0190(76)90097-1.
* C. H. Papadimitriou, *Computational Complexity*, Addison-Wesley, 1994, ISBN 978-0-201-53082-7,
  Section 12.1.
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability

/-! ### Self-Delimiting Framing and List Equality in Polynomial Time -/

/-- Self-delimiting bit-string framing: `b ↦ [true, b]`, terminated by `false`. -/
@[expose] def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Decode the leading framed bit-string prefix from `w`. -/
@[expose] def unframe : List Bool → List Bool
  | true :: b :: rest => b :: unframe rest
  | _ => []

/-- Drop the leading framed bit-string prefix from `w`. -/
@[expose] def dropFrame : List Bool → List Bool
  | true :: _ :: rest => dropFrame rest
  | false :: rest => rest
  | _ => []

@[simp] theorem length_frame (w : List Bool) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [frame, ih]; omega

@[simp] theorem unframe_frame_append (w rest : List Bool) :
    unframe (frame w ++ rest) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [frame, unframe, ih]

@[simp] theorem dropFrame_frame_append (w rest : List Bool) :
    dropFrame (frame w ++ rest) = rest := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [frame, dropFrame, ih]

private theorem length_dropFrame_le (w : List Bool) : (dropFrame w).length ≤ w.length := by
  match w with
  | [] | [false] | [true] => simp [dropFrame]
  | false :: rest => simp [dropFrame]
  | true :: _ :: rest =>
    have ih := length_dropFrame_le rest
    simp only [dropFrame, List.length_cons]; omega

private theorem frame_eq_flatMap (w : List Bool) :
    frame w = (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [frame, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.cons_append, List.cons_append]
    simp

private theorem unframe_eq_map_range (w : List Bool) :
    unframe w =
      (List.range ((w.length - (dropFrame w).length) / 2)).map (fun i ↦ w.getD (2 * i + 1) false) :=
  by
  match w with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: rest => simp [unframe, dropFrame]
  | true :: b :: rest =>
    have hle := length_dropFrame_le rest
    have ih := unframe_eq_map_range rest
    have hdiv : ((true :: b :: rest).length - (dropFrame (true :: b :: rest)).length) / 2 =
        (rest.length - (dropFrame rest).length) / 2 + 1 := by
      simp only [dropFrame, List.length_cons]; omega
    rw [unframe, hdiv, List.range_succ_eq_map, List.map_cons, List.map_map, ih]
    refine congrArg (b :: ·) (List.map_congr_left fun i _ ↦ ?_)
    have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
    simp only [Function.comp_def, hidx]
    rfl

private def dropFrameStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let st := p.2
  if st.getD 0 false then st
  else if decide (st.length ≤ 1) then [true]
  else if st.getD 1 false then
    if decide (st.length ≤ 2) then [true] else false :: st.drop 3
  else true :: st.drop 2

private lemma length_dropFrameStep_le (p : (List Bool × ℕ) × List Bool) :
    (dropFrameStep p).length ≤ max p.2.length 1 := by
  dsimp only [dropFrameStep]
  split_ifs with h0 h1 h2 h3
  · exact le_max_left _ _
  · simp
  · simp
  · simp only [List.length_cons, List.length_drop]; omega
  · simp only [decide_eq_true_eq] at h1
    simp only [List.length_cons, List.length_drop]; omega

private lemma iterUnary_dropFrameStep_true (x w : List Bool) (k : ℕ) :
    iterUnary dropFrameStep (fun π ↦ false :: π) x k = true :: w →
      ∀ m, iterUnary dropFrameStep (fun π ↦ false :: π) x (k + m) = true :: w := by
  intro hk m
  induction m with
  | zero => exact hk
  | succ m ih => rw [← Nat.add_assoc, iterUnary_succ, ih]; simp [dropFrameStep]

private lemma dropFrameStep_false_step (x : List Bool) (k : ℕ) (w : List Bool) :
    dropFrameStep ((x, k), false :: w) =
      match w with
      | [] => [true]
      | false :: rest => true :: rest
      | [true] => [true]
      | true :: _ :: rest => false :: rest := by
  cases w with
  | nil => rfl
  | cons b rest => cases b with | false => rfl | true => cases rest <;> rfl

private lemma iterUnary_dropFrameStep_aux (x : List Bool) :
    ∀ (n : ℕ) (w : List Bool), w.length ≤ n →
      ∀ (s : ℕ),
        iterUnary dropFrameStep (fun π ↦ false :: π) x s = false :: w →
        iterUnary dropFrameStep (fun π ↦ false :: π) x (s + (n + 1)) = true :: dropFrame w := by
  intro n
  induction n with
  | zero =>
    intro w hw s hs
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    rw [show s + (0 + 1) = s + 1 by omega, iterUnary_succ, hs, dropFrameStep_false_step]; rfl
  | succ n ih =>
    intro w hw s hs
    match w with
    | [] | [false] | [true] =>
      have h1 : iterUnary dropFrameStep (fun π ↦ false :: π) x (s + 1) = true :: [] := by
        rw [iterUnary_succ, hs, dropFrameStep_false_step]
      simpa only [show s + 1 + (n + 1) = s + (n + 1 + 1) by omega, dropFrame] using
        iterUnary_dropFrameStep_true x [] (s + 1) h1 (n + 1)
    | false :: a :: rest =>
      have h1 : iterUnary dropFrameStep (fun π ↦ false :: π) x (s + 1) = true :: a :: rest := by
        rw [iterUnary_succ, hs, dropFrameStep_false_step]
      simpa only [show s + 1 + (n + 1) = s + (n + 1 + 1) by omega, dropFrame] using
        iterUnary_dropFrameStep_true x (a :: rest) (s + 1) h1 (n + 1)
    | true :: _ :: rest =>
      have h1 : iterUnary dropFrameStep (fun π ↦ false :: π) x (s + 1) = false :: rest := by
        rw [iterUnary_succ, hs, dropFrameStep_false_step]
      have hrest : rest.length ≤ n := by simp only [List.length_cons] at hw; omega
      simpa only [show s + 1 + (n + 1) = s + (n + 1 + 1) by omega, dropFrame] using
        ih rest hrest (s + 1) h1

private theorem computableInPolyTime_dropFrame :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) dropFrame := by
  let eIn := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  have hstep : ComputableInPolyTime eIn (id : List Bool → List Bool) dropFrameStep := by
    let hst := computableInPolyTime_snd
      (encodeProdList (id : List Bool → List Bool) unaryUnit) (id : List Bool → List Bool)
    let hlen := hst.comp (computableInPolyTime_length (id : List Bool → List Bool))
    exact ComputableInPolyTime.ite
      (polyTime_list_getD hst (computableInPolyTime_const eIn unaryUnit 0)) hst
      (ComputableInPolyTime.ite
        (polyTime_le hlen (computableInPolyTime_const eIn unaryUnit 1))
        (computableInPolyTime_const eIn id [true])
        (ComputableInPolyTime.ite
          (polyTime_list_getD hst (computableInPolyTime_const eIn unaryUnit 1))
          (ComputableInPolyTime.ite
            (polyTime_le hlen (computableInPolyTime_const eIn unaryUnit 2))
            (computableInPolyTime_const eIn id [true])
            (polyTime_list_cons (computableInPolyTime_const eIn encodeBool false)
              (polyTime_list_drop hst (computableInPolyTime_const eIn unaryUnit 3))))
          (polyTime_list_cons (computableInPolyTime_const eIn encodeBool true)
            (polyTime_list_drop hst (computableInPolyTime_const eIn unaryUnit 2)))))
  have hbound : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun π : List Bool ↦ π.length + 1) :=
    polyTime_add (computableInPolyTime_length id) (computableInPolyTime_const id unaryUnit 1)
  have hinit : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun π : List Bool ↦ false :: π) :=
    polyTime_list_cons (computableInPolyTime_const id encodeBool false) (computableInPolyTime_id id)
  have hiter := ComputableInPolyTime.iterate_unary hbound hinit hstep (Polynomial.X + 1)
    (fun π j _ ↦ by
      induction j with
      | zero => simp [iterUnary_zero]
      | succ j ih =>
        rw [iterUnary_succ]
        have h := length_dropFrameStep_le ((π, j), iterUnary dropFrameStep (fun π ↦ false :: π) π j)
        dsimp only at h
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, id_eq] at ih ⊢
        omega)
  refine (polyTime_list_drop hiter (computableInPolyTime_const id unaryUnit 1)).of_eq fun π ↦ ?_
  have h := iterUnary_dropFrameStep_aux π π.length π le_rfl 0 (iterUnary_zero _ _ _)
  simp only [Nat.zero_add] at h
  rw [h]; rfl

private theorem computableInPolyTime_frame :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) frame := by
  let ePair := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hitem : ComputableInPolyTime ePair (id : List Bool → List Bool)
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const ePair encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst id unaryUnit)
          (computableInPolyTime_snd id unaryUnit))
        (computableInPolyTime_const ePair id []))
  have hflat := ComputableInPolyTime.build_flatMap_bool (computableInPolyTime_length id) hitem
  exact (polyTime_list_append hflat (computableInPolyTime_const id id [false])).of_eq fun w ↦
    (frame_eq_flatMap w).symm

private theorem computableInPolyTime_unframe :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) unframe := by
  have hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun w : List Bool ↦ (w.length - (dropFrame w).length) / 2) :=
    polyTime_div
      (polyTime_sub (computableInPolyTime_length id)
        (computableInPolyTime_dropFrame.comp (computableInPolyTime_length id)))
      (computableInPolyTime_const id unaryUnit 2)
  let ePair := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbit : ComputableInPolyTime ePair encodeBool
      (fun p : List Bool × ℕ ↦ p.1.getD (2 * p.2 + 1) false) :=
    polyTime_list_getD (computableInPolyTime_fst id unaryUnit)
      (polyTime_add
        (polyTime_mul (computableInPolyTime_const ePair unaryUnit 2)
          (computableInPolyTime_snd id unaryUnit))
        (computableInPolyTime_const ePair unaryUnit 1))
  exact (ComputableInPolyTime.build_bool_list hlen hbit).of_eq fun w ↦
    (unframe_eq_map_range w).symm

private theorem computableInPolyTime_decide_eq_bits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) := by
  have hlen : ComputableInPolyTime ea encodeBool (fun x ↦ decide ((f x).length = (g x).length)) :=
    polyTime_eq (hf.comp (computableInPolyTime_length id))
      (hg.comp (computableInPolyTime_length id))
  let ePair := encodeProdList ea unaryUnit
  have hcell : ComputableInPolyTime ePair encodeBool
      (fun p : α × ℕ ↦ (f p.1).getD p.2 false == (g p.1).getD p.2 false) :=
    ComputableInPolyTime.beq_bool
      (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hf)
        (computableInPolyTime_snd ea unaryUnit))
      (polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hg)
        (computableInPolyTime_snd ea unaryUnit))
  have hall := ComputableInPolyTime.forall_lt (hf.comp (computableInPolyTime_length id)) hcell
  refine (hlen.and hall).of_eq fun x ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hl, hall'⟩
    refine List.ext_getElem hl fun i hi1 hi2 ↦ ?_
    have h := hall' i hi1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] at h
    exact h
  · rintro heq
    exact ⟨congrArg List.length heq, fun i _ ↦ by rw [heq]⟩

private theorem computableInPolyTime_reencode_out {α β γ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ}
    {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
       time := M.time
       outputsFun := fun x ↦ by rw [heq x]; exact M.outputsFun x }⟩

/-! ### Decoders and Complexity Classes `UP`, `coUP`, `NPClass`, `coNP` -/

/-- A polynomial-time decoder inverting an injective binary encoding `encW : β ↪ List Bool`. -/
structure WitnessDecoder {β : Type} (encW : β ↪ List Bool) where
  /-- Decoding map from arbitrary bit-strings to `β`. -/
  decode : List Bool → β
  /-- Left-inverse property on valid encodings. -/
  decode_enc : ∀ b : β, decode (encW b) = b
  /-- Polynomial-time computability of `decode`. -/
  computable : ComputableInPolyTime (id : List Bool → List Bool) encW decode

/-- Canonical binary encoding of `Bool`. -/
def encBool : Bool ↪ List Bool :=
  ⟨encodeBool, fun a b h ↦ by cases a <;> cases b <;> simp [encodeBool] at h ⊢⟩

/-- Canonical polynomial-time decoder for `encBool`. -/
def WitnessDecoder.bool : WitnessDecoder encBool where
  decode w := w.getD 0 false
  decode_enc b := by cases b <;> rfl
  computable :=
    computableInPolyTime_reencode_out
      (polyTime_list_getD (computableInPolyTime_id id)
        (computableInPolyTime_const id unaryUnit 0))
      (fun _ ↦ rfl)

/-- Number of length-`n` binary certificates accepted by verifier `V` on input `a`. -/
@[expose] def acceptCount {α : Type} (V : α × List Bool → Bool) (a : α) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Bool ↦ V (a, List.ofFn f) = true).card

private theorem acceptCount_pos_iff {α : Type} (V : α × List Bool → Bool) (a : α) (n : ℕ) :
    0 < acceptCount V a n ↔ ∃ w : List Bool, w.length = n ∧ V (a, w) = true := by
  simp only [acceptCount, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn f, List.length_ofFn, hf⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨fun i ↦ w[i.val]'i.isLt, by simpa only [List.ofFn_getElem] using hw⟩

/-- Unambiguous polynomial time (`UP enc`): languages decided by a polynomial-time verifier with at
most one accepting certificate of exact polynomial length `p.eval |enc a|` per instance. -/
def UP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList enc (id : List Bool → List Bool)) encodeBool V ∧
    (∀ a, acceptCount V a (p.eval (enc a).length) ≤ 1) ∧
    (∀ a, a ∈ A ↔ acceptCount V a (p.eval (enc a).length) = 1)}

/-- Co-unambiguous polynomial time (`coUP enc`). -/
def coUP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ UP enc}

/-- Nondeterministic polynomial time (`NPClass enc`). -/
def NPClass {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | InNP enc A}

/-- Co-nondeterministic polynomial time (`coNP enc`). -/
def coNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | InNP enc Aᶜ}

theorem mem_UP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ UP enc ↔
      ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList enc (id : List Bool → List Bool)) encodeBool V ∧
        (∀ a, acceptCount V a (p.eval (enc a).length) ≤ 1) ∧
        (∀ a, a ∈ A ↔ acceptCount V a (p.eval (enc a).length) = 1) :=
  Iff.rfl

theorem mem_coUP {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ coUP enc ↔ Aᶜ ∈ UP enc :=
  Iff.rfl

theorem UP_subset_NP {α : Type} {enc : α ↪ List Bool} : UP enc ⊆ NPClass enc := by
  intro A hA
  obtain ⟨p, V, hV, hle, hiff⟩ := hA
  change InNP enc A
  rw [inNP_iff]
  refine ⟨p, fun x ↦ decide (x.2.length = p.eval (enc x.1).length) && V x, ?_, fun a ↦ ?_⟩
  · have hlenW : ComputableInPolyTime (encodeProdList enc id) unaryUnit
        (fun x : α × List Bool ↦ x.2.length) :=
      (computableInPolyTime_snd enc (id : List Bool → List Bool)).comp
        (computableInPolyTime_length id)
    have hpLen : ComputableInPolyTime (encodeProdList enc id) unaryUnit
        (fun x : α × List Bool ↦ p.eval (enc x.1).length) :=
      (computableInPolyTime_fst enc (id : List Bool → List Bool)).comp
        (computableInPolyTime_evalPoly_unary enc p)
    exact (polyTime_eq hlenW hpLen).and hV
  · rw [hiff a]
    have hpos : acceptCount V a (p.eval (enc a).length) = 1 ↔
        0 < acceptCount V a (p.eval (enc a).length) := by
      have := hle a; omega
    rw [hpos, acceptCount_pos_iff]
    constructor
    · rintro ⟨w, hwlen, hVw⟩
      exact ⟨w, hwlen.le, by simp [hwlen, hVw]⟩
    · rintro ⟨w, _, hw⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨w, hw.1, hw.2⟩

theorem coUP_subset_coNP {α : Type} {enc : α ↪ List Bool} : coUP enc ⊆ coNP enc :=
  fun _ hA ↦ UP_subset_NP hA

section Verifier

variable {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}

/-- Canonical zero-padded verifier for an unambiguous witness relation decided by `check`. On input
`(a, w)`, it decodes the framed prefix `unframe w` via `D`, verifies that `w` consists of
`frame (encW b)` followed solely by `false` padding bits, and evaluates `check (a, b)`. -/
def unambiguousWitnessVerifier (D : WitnessDecoder encW) (check : α × β → Bool)
    (x : α × List Bool) : Bool :=
  decide (frame (encW (D.decode (unframe x.2))) ++
      List.replicate (dropFrame x.2).length false = x.2) &&
    check (x.1, D.decode (unframe x.2))

/-- `unambiguousWitnessVerifier D check` accepts `(a, w)` if and only if `w` is the framed encoding
of a witness `b` accepted by `check (a, ·)`, padded with `false` bits. -/
theorem unambiguousWitnessVerifier_eq_true_iff {D : WitnessDecoder encW} {check : α × β → Bool}
    {a : α} {w : List Bool} :
    unambiguousWitnessVerifier D check (a, w) = true ↔
      ∃ (b : β) (k : ℕ),
        w = frame (encW b) ++ List.replicate k false ∧ check (a, b) = true := by
  simp only [unambiguousWitnessVerifier, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hcheck⟩
    exact ⟨D.decode (unframe w), (dropFrame w).length, hw.symm, hcheck⟩
  · rintro ⟨b, k, rfl, hcheck⟩
    simpa only [unframe_frame_append, D.decode_enc, dropFrame_frame_append,
      List.length_replicate, true_and] using hcheck

/-- Evaluating `unambiguousWitnessVerifier` on a framed witness followed by `false` padding reduces
to `check`. -/
@[simp]
theorem unambiguousWitnessVerifier_frame_append_replicate (D : WitnessDecoder encW)
    (check : α × β → Bool) (a : α) (b : β) (k : ℕ) :
    unambiguousWitnessVerifier D check (a, frame (encW b) ++ List.replicate k false) =
      check (a, b) := by
  simp only [unambiguousWitnessVerifier, unframe_frame_append, D.decode_enc,
    dropFrame_frame_append, List.length_replicate, decide_true, Bool.true_and]

/-- Two equal-length certificates accepted by `unambiguousWitnessVerifier` are identical whenever
`check (a, ·)` accepts at most one witness. -/
theorem eq_of_unambiguousWitnessVerifier_eq_true {D : WitnessDecoder encW} {check : α × β → Bool}
    {a : α} (huniq : ∀ b₁ b₂, check (a, b₁) = true → check (a, b₂) = true → b₁ = b₂)
    {w₁ w₂ : List Bool} (hlen : w₁.length = w₂.length)
    (h₁ : unambiguousWitnessVerifier D check (a, w₁) = true)
    (h₂ : unambiguousWitnessVerifier D check (a, w₂) = true) :
    w₁ = w₂ := by
  obtain ⟨b₁, k₁, rfl, hc₁⟩ := unambiguousWitnessVerifier_eq_true_iff.mp h₁
  obtain ⟨b₂, k₂, rfl, hc₂⟩ := unambiguousWitnessVerifier_eq_true_iff.mp h₂
  obtain rfl := huniq b₁ b₂ hc₁ hc₂
  have hk : k₁ = k₂ := by
    simp only [List.length_append, List.length_replicate] at hlen
    omega
  rw [hk]

/-- If `check (a, ·)` accepts at most one witness, then `unambiguousWitnessVerifier D check`
accepts at most one certificate of any given length `n`. -/
theorem acceptCount_unambiguousWitnessVerifier_le_one {D : WitnessDecoder encW} {check : α × β →
  Bool}
    {a : α} (huniq : ∀ b₁ b₂, check (a, b₁) = true → check (a, b₂) = true → b₁ = b₂) (n : ℕ) :
    acceptCount (unambiguousWitnessVerifier D check) a n ≤ 1 := by
  rw [acceptCount, Finset.card_le_one_iff]
  intro f₁ f₂ hf₁ hf₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
  apply List.ofFn_injective
  exact eq_of_unambiguousWitnessVerifier_eq_true huniq (by simp only [List.length_ofFn]) hf₁ hf₂

/-- If `check` is computable in polynomial time and `encW` has a decoder `D`, then
`unambiguousWitnessVerifier D check` is computable in polynomial time. -/
theorem computableInPolyTime_unambiguousWitnessVerifier (D : WitnessDecoder encW) {check : α × β →
  Bool}
    (hcheck : ComputableInPolyTime (encodeProdList enc encW) encodeBool check) :
    ComputableInPolyTime (encodeProdList enc (id : List Bool → List Bool)) encodeBool
      (unambiguousWitnessVerifier D check) := by
  let eIn := encodeProdList enc (id : List Bool → List Bool)
  have hsnd : ComputableInPolyTime eIn (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd enc (id : List Bool → List Bool)
  have hdecode : ComputableInPolyTime eIn encW (fun x : α × List Bool ↦ D.decode (unframe x.2)) :=
    (hsnd.comp computableInPolyTime_unframe).comp D.computable
  have hframed : ComputableInPolyTime eIn (id : List Bool → List Bool)
      (fun x : α × List Bool ↦ frame (encW (D.decode (unframe x.2)))) :=
    (computableInPolyTime_reencode_out (ec := (id : List Bool → List Bool))
      (g := fun x : α × List Bool ↦ encW (D.decode (unframe x.2)))
      hdecode (fun _ ↦ rfl)).comp computableInPolyTime_frame
  have hpad : ComputableInPolyTime eIn (id : List Bool → List Bool)
      (fun x : α × List Bool ↦ List.replicate (dropFrame x.2).length false) :=
    polyTime_list_replicate
      ((hsnd.comp computableInPolyTime_dropFrame).comp (computableInPolyTime_length id))
      (computableInPolyTime_const eIn encodeBool false)
  have hfmt := computableInPolyTime_decide_eq_bits (polyTime_list_append hframed hpad) hsnd
  have hchk := ((computableInPolyTime_fst enc id).prodMk hdecode).comp hcheck
  exact hfmt.and hchk

/-- **Unambiguous polynomial-time membership from a unique witness relation.** If `check` runs in
polynomial time, accepts at most one witness per instance, accepts only for members of `A`, and
admits a witness of encoded length at most `p.eval |enc a|` for every `a ∈ A`, then `A ∈ UP enc`. -/
theorem mem_UP_of_uniqueWitness (D : WitnessDecoder encW) {p : Polynomial ℕ} {check : α × β → Bool}
    {A : Set α} (hcheck : ComputableInPolyTime (encodeProdList enc encW) encodeBool check)
    (huniq : ∀ a b₁ b₂, check (a, b₁) = true → check (a, b₂) = true → b₁ = b₂)
    (hsound : ∀ a b, check (a, b) = true → a ∈ A)
    (hcomplete : ∀ a ∈ A, ∃ b, check (a, b) = true ∧ (encW b).length ≤ p.eval (enc a).length) :
    A ∈ UP enc := by
  refine mem_UP.mpr ⟨2 * p + 1, unambiguousWitnessVerifier D check,
    computableInPolyTime_unambiguousWitnessVerifier D hcheck,
    fun a ↦ acceptCount_unambiguousWitnessVerifier_le_one (huniq a) _, fun a ↦ ?_⟩
  have hle := acceptCount_unambiguousWitnessVerifier_le_one (D := D) (huniq a)
    ((2 * p + 1).eval (enc a).length)
  have hone_iff :
      acceptCount (unambiguousWitnessVerifier D check) a ((2 * p + 1).eval (enc a).length) = 1 ↔
        0 < acceptCount (unambiguousWitnessVerifier D check) a
          ((2 * p + 1).eval (enc a).length) := by
    omega
  rw [hone_iff, acceptCount_pos_iff]
  constructor
  · intro ha
    obtain ⟨b, hb, hblen⟩ := hcomplete a ha
    have hflen : (frame (encW b)).length ≤ (2 * p + 1).eval (enc a).length := by
      simp only [length_frame, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega
    refine ⟨frame (encW b) ++ List.replicate ((2 * p + 1).eval (enc a).length -
        (frame (encW b)).length) false, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hflen]
    · rwa [unambiguousWitnessVerifier_frame_append_replicate]
  · rintro ⟨w, -, hw⟩
    obtain ⟨b, -, -, hb⟩ := unambiguousWitnessVerifier_eq_true_iff.mp hw
    exact hsound a b hb

/-- **`UP ∩ coUP` membership from a total unique witness scheme.** If every instance `a : α` admits
a unique witness `b : β` passing a polynomial-time test `isWitness (a, b)` with encoded length at
most `p.eval |enc a|`, and membership `a ∈ A` is determined from `(a, b)` by a polynomial-time
predicate `accept (a, b)`, then `A ∈ UP enc ∩ coUP enc`. -/
theorem mem_UP_inter_coUP_of_totalUniqueWitness (D : WitnessDecoder encW) {p : Polynomial ℕ}
    {isWitness accept : α × β → Bool} {A : Set α}
    (hwit : ComputableInPolyTime (encodeProdList enc encW) encodeBool isWitness)
    (hacc : ComputableInPolyTime (encodeProdList enc encW) encodeBool accept)
    (huniq : ∀ a b₁ b₂, isWitness (a, b₁) = true → isWitness (a, b₂) = true → b₁ = b₂)
    (htotal : ∀ a, ∃ b, isWitness (a, b) = true ∧ (encW b).length ≤ p.eval (enc a).length)
    (hdecide : ∀ a b, isWitness (a, b) = true → (a ∈ A ↔ accept (a, b) = true)) :
    A ∈ UP enc ∩ coUP enc := by
  refine ⟨?_, ?_⟩
  · refine mem_UP_of_uniqueWitness D (p := p) (check := fun x ↦ isWitness x && accept x)
      (hwit.and hacc)
      (fun a b₁ b₂ h₁ h₂ ↦ by
        simp only [Bool.and_eq_true] at h₁ h₂
        exact huniq a b₁ b₂ h₁.1 h₂.1)
      (fun a b h ↦ by
        simp only [Bool.and_eq_true] at h
        exact (hdecide a b h.1).mpr h.2)
      (fun a ha ↦ by
        obtain ⟨b, hb, hlen⟩ := htotal a
        exact ⟨b, Bool.and_eq_true_iff.mpr ⟨hb, (hdecide a b hb).mp ha⟩, hlen⟩)
  · rw [mem_coUP]
    refine mem_UP_of_uniqueWitness D (p := p) (check := fun x ↦ isWitness x && !accept x)
      (hwit.and hacc.not)
      (fun a b₁ b₂ h₁ h₂ ↦ by
        simp only [Bool.and_eq_true] at h₁ h₂
        exact huniq a b₁ b₂ h₁.1 h₂.1)
      (fun a b h ↦ by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [Set.mem_compl_iff, hdecide a b h.1, h.2]
        exact Bool.false_ne_true)
      (fun a ha ↦ by
        obtain ⟨b, hb, hlen⟩ := htotal a
        have hfalse : accept (a, b) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ ha ((hdecide a b hb).mpr ht)
        exact ⟨b, by simp only [hb, hfalse, Bool.not_false, Bool.and_self], hlen⟩)

/-- Any language with a total unique polynomial-time witness scheme lies in `NPClass ∩ coNP`. -/
theorem mem_NP_inter_coNP_of_totalUniqueWitness (D : WitnessDecoder encW) {p : Polynomial ℕ}
    {isWitness accept : α × β → Bool} {A : Set α}
    (hwit : ComputableInPolyTime (encodeProdList enc encW) encodeBool isWitness)
    (hacc : ComputableInPolyTime (encodeProdList enc encW) encodeBool accept)
    (huniq : ∀ a b₁ b₂, isWitness (a, b₁) = true → isWitness (a, b₂) = true → b₁ = b₂)
    (htotal : ∀ a, ∃ b, isWitness (a, b) = true ∧ (encW b).length ≤ p.eval (enc a).length)
    (hdecide : ∀ a b, isWitness (a, b) = true → (a ∈ A ↔ accept (a, b) = true)) :
    A ∈ NPClass enc ∩ coNP enc := by
  obtain ⟨hUP, hcoUP⟩ :=
    mem_UP_inter_coUP_of_totalUniqueWitness D (p := p) hwit hacc huniq htotal hdecide
  exact ⟨UP_subset_NP hUP, coUP_subset_coNP hcoUP⟩

/-- Concrete non-vacuity check: the singleton language `{true}` on `Bool` lies in
`UP encBool ∩ coUP encBool` via the identity bit witness. -/
private example : ({true} : Set Bool) ∈ UP encBool ∩ coUP encBool := by
  have heq : ComputableInPolyTime (encodeProdList encBool encBool) encodeBool
      (fun x : Bool × Bool ↦ decide (x.2 = x.1)) :=
    (ComputableInPolyTime.beq_bool
      (computableInPolyTime_reencode_out (computableInPolyTime_snd encBool encBool) fun _ ↦ rfl)
      (computableInPolyTime_reencode_out (computableInPolyTime_fst encBool encBool)
        fun _ ↦ rfl)).of_eq fun ⟨a, b⟩ ↦ by
        cases a <;> cases b <;> rfl
  have hacc : ComputableInPolyTime (encodeProdList encBool encBool) encodeBool
      (fun x : Bool × Bool ↦ x.2) :=
    computableInPolyTime_reencode_out (computableInPolyTime_snd encBool encBool) fun _ ↦ rfl
  exact mem_UP_inter_coUP_of_totalUniqueWitness
    (D := WitnessDecoder.bool) (p := 1)
    (isWitness := fun x : Bool × Bool ↦ decide (x.2 = x.1))
    (accept := fun x : Bool × Bool ↦ x.2)
    heq hacc
    (fun _ _ _ h₁ h₂ ↦ by
      simp only [decide_eq_true_eq] at h₁ h₂
      exact h₁.trans h₂.symm)
    (fun a ↦ ⟨a, by simp only [decide_true], by
      change (encodeBool a).length ≤ Polynomial.eval (encodeBool a).length 1
      cases a <;> simp [encodeBool]⟩)
    (fun a b hb ↦ by
      simp only [decide_eq_true_eq] at hb
      simp only [Set.mem_singleton_iff, hb])

end Verifier

end PaperLib.Complexity
