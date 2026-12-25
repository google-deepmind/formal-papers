module

public import PaperLib.Computability.Complexity.CookLevin.ParsimoniousPolyTime
public import PaperLib.Computability.Complexity.OracleComposition
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.SharpThreeSAT

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.OracleSimulation
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Modular Counting Classes `#_M P`, Transitive Counting Reductions, and `FP^#P`

Formalizes the modular counting complexity classes `#_M P` (`PaperLib.Complexity.SharpModP`),
general decoded oracle substitution and transitivity of polynomial-time counting and functional
Turing reductions over `OracleFinTM2`, `#_M P`-completeness of modular `#SAT` and `#3SAT` for all
moduli `M : ℕ`, and `FP^#P` (`PaperLib.Complexity.FPWithSharpPOracle`) with batch reduction
combinators and completeness criteria, under standard Lean axioms.

## References

* L. G. Valiant, *The complexity of computing the permanent*, Theoret. Comput. Sci. 8 (1979),
  189–201.
* C. H. Papadimitriou and S. K. Zachos, *Two remarks on the power of counting*, LNCS 145 (1983),
  269–276.
* J. Faben, *The complexity of counting solutions to generalized satisfiability problems modulo
  k*, CoRR abs/0809.1836 (2008).
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009.
-/

public section

namespace PaperLib
namespace Complexity

open _root_.Computability PaperLib.Computability Turing

/-! ### 0. Even-Aligned Prefix-Free Encodings, Decoders, and Batch Oracle Machine -/
/-- Even-aligned binary framing: `[true, b]` per bit terminated by `[false, false]`. -/
@[expose] def frame2 (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]
private lemma length_flatMap_pair_b (w : List Bool) :
    (w.flatMap (fun b ↦ [true, b])).length = 2 * w.length := by simp [Nat.mul_comm]
private lemma length_frame2 (w : List Bool) : (frame2 w).length = 2 * w.length + 2 := by
  simp [frame2]; omega
private lemma frame2_append_getD (u v : List Bool) :
    (∀ p < u.length, (frame2 u ++ v).getD (2 * p) false = true ∧
      (frame2 u ++ v).getD (2 * p + 1) false = u.getD p false) ∧
    (frame2 u ++ v).getD (2 * u.length) false = false ∧
    (∀ q, (frame2 u ++ v).getD (2 * (u.length + 1 + q)) false = v.getD (2 * q) false ∧
      (frame2 u ++ v).getD (2 * (u.length + 1 + q) + 1) false = v.getD (2 * q + 1) false) := by
  have hbits : ∀ (w : List Bool) (p : ℕ), p < w.length →
      (w.flatMap (fun b ↦ [true, b])).getD (2 * p) false = true ∧
      (w.flatMap (fun b ↦ [true, b])).getD (2 * p + 1) false = w.getD p false := by
    intro w; induction w with
    | nil => intro _ h; simp at h
    | cons _ w ih =>
      intro p hp; cases p with
      | zero => simp
      | succ p => simpa [List.flatMap_cons, show 2 * (p + 1) = 2 * p + 2 by omega,
          show 2 * (p + 1) + 1 = 2 * p + 1 + 2 by omega] using ih p (by simpa using hp)
  refine ⟨fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · have h1 : 2 * p < (u.flatMap (fun b ↦ [true, b])).length := by
      rw [length_flatMap_pair_b]; omega
    have h2 : 2 * p + 1 < (u.flatMap (fun b ↦ [true, b])).length := by
      rw [length_flatMap_pair_b]; omega
    rw [frame2, List.append_assoc]
    exact ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
        ← List.getD_eq_getElem?_getD]; exact (hbits u p hp).1,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
        ← List.getD_eq_getElem?_getD]; exact (hbits u p hp).2⟩
  · rw [frame2, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [length_flatMap_pair_b]), length_flatMap_pair_b,
      Nat.sub_self]; simp
  · have hlen := length_frame2 u
    exact ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show 2 * (u.length + 1 + q) - (frame2 u).length = 2 * q by omega,
        ← List.getD_eq_getElem?_getD],
      by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show 2 * (u.length + 1 + q) + 1 - (frame2 u).length = 2 * q + 1 by omega,
        ← List.getD_eq_getElem?_getD]⟩
private lemma rawDelimCount_frame2_append (u v : List Bool) :
    (∀ p ≤ u.length, rawDelimCount (frame2 u ++ v) p = 0) ∧
    (∀ q, rawDelimCount (frame2 u ++ v) (u.length + 1 + q) = 1 + rawDelimCount v q) := by
  have hp := frame2_append_getD u v
  refine ⟨fun p hpu ↦ ?_, fun q ↦ ?_⟩
  · rw [rawDelimCount_def, List.filter_eq_nil_iff.mpr fun j hj ↦ by
      rw [(hp.1 j ((List.mem_range.mp hj).trans_le hpu)).1]; decide]; rfl
  · rw [rawDelimCount_def, List.range_add, List.filter_append, List.length_append,
      List.range_succ, List.filter_append, List.length_append]
    have h0 : ((List.range u.length).filter fun j ↦
        !(frame2 u ++ v).getD (2 * j) false).length = 0 := by
      rw [List.filter_eq_nil_iff.mpr fun j hj ↦ by
        rw [(hp.1 j (List.mem_range.mp hj)).1]; decide]; rfl
    have h1 : ([u.length].filter fun j ↦ !(frame2 u ++ v).getD (2 * j) false).length = 1 := by
      rw [List.filter_cons, hp.2.1]; rfl
    have h2 : (((List.range q).map (u.length + 1 + ·)).filter fun j ↦
        !(frame2 u ++ v).getD (2 * j) false).length = rawDelimCount v q := by
      rw [List.filter_map, List.length_map, rawDelimCount_def]
      congr 1; exact List.filter_congr fun j _ ↦ by
        simp only [Function.comp_apply, (hp.2.2 j).1]
    omega
private lemma rawExtractBits_frame2_append (u v : List Bool) :
    rawExtractBits (frame2 u ++ v) 0 = u ∧
    ∀ k, rawExtractBits (frame2 u ++ v) (k + 1) = rawExtractBits v k := by
  have hp := frame2_append_getD u v
  have hd := rawDelimCount_frame2_append u v
  have hhalf : (frame2 u ++ v).length / 2 = u.length + 1 + v.length / 2 := by
    rw [List.length_append, length_frame2]; omega
  have hsplit : ∀ k, rawExtractBits (frame2 u ++ v) k =
      ((List.range u.length).flatMap fun p ↦
        if (frame2 u ++ v).getD (2 * p) false && decide (rawDelimCount (frame2 u ++ v) p = k)
        then [(frame2 u ++ v).getD (2 * p + 1) false] else []) ++
      ((List.range (v.length / 2)).flatMap fun q ↦
        if (frame2 u ++ v).getD (2 * (u.length + 1 + q)) false &&
          decide (rawDelimCount (frame2 u ++ v) (u.length + 1 + q) = k)
        then [(frame2 u ++ v).getD (2 * (u.length + 1 + q) + 1) false] else []) := fun k ↦ by
    rw [rawExtractBits_def, hhalf, List.range_add, List.flatMap_append, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map, hp.2.1]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hsplit 0]
    have hL : ((List.range u.length).flatMap fun p ↦
        if (frame2 u ++ v).getD (2 * p) false && decide (rawDelimCount (frame2 u ++ v) p = 0)
        then [(frame2 u ++ v).getD (2 * p + 1) false] else []) = u := by
      have h1 : ∀ p ∈ List.range u.length,
          (if (frame2 u ++ v).getD (2 * p) false && decide (rawDelimCount (frame2 u ++ v) p = 0)
           then [(frame2 u ++ v).getD (2 * p + 1) false] else []) = [u.getD p false] := by
        intro p hpr; have hlt := List.mem_range.mp hpr
        rw [(hp.1 p hlt).1, (hp.1 p hlt).2, hd.1 p (Nat.le_of_lt hlt)]; rfl
      rw [List.flatMap_congr h1]
      have hfm : ∀ l : List ℕ, l.flatMap (fun p ↦ [u.getD p false]) =
          l.map (fun p ↦ u.getD p false) := fun l ↦ by
        induction l with
        | nil => rfl
        | cons _ _ ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl
      rw [hfm]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.getElem_map, List.getElem_range]
        exact List.getD_eq_getElem _ _ (by simpa using hi)
    have hR : ((List.range (v.length / 2)).flatMap fun q ↦
        if (frame2 u ++ v).getD (2 * (u.length + 1 + q)) false &&
          decide (rawDelimCount (frame2 u ++ v) (u.length + 1 + q) = 0)
        then [(frame2 u ++ v).getD (2 * (u.length + 1 + q) + 1) false] else []) = [] :=
      List.flatMap_eq_nil_iff.2 fun q _ ↦ by rw [hd.2 q]; simp
    rw [hL, hR, List.append_nil]
  · rw [hsplit (k + 1)]
    have hL : ((List.range u.length).flatMap fun p ↦
        if (frame2 u ++ v).getD (2 * p) false && decide (rawDelimCount (frame2 u ++ v) p = k + 1)
        then [(frame2 u ++ v).getD (2 * p + 1) false] else []) = [] :=
      List.flatMap_eq_nil_iff.2 fun p hpr ↦ by
        rw [hd.1 p (Nat.le_of_lt (List.mem_range.mp hpr))]; simp
    rw [hL, List.nil_append, rawExtractBits_def]
    refine List.flatMap_congr fun q _ ↦ ?_
    rw [(hp.2.2 q).1, (hp.2.2 q).2, hd.2 q, Nat.add_comm 1]; simp
private lemma frame2_append_inj {u₁ u₂ v₁ v₂ : List Bool}
    (h : frame2 u₁ ++ v₁ = frame2 u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hu : u₁ = u₂ := by
    have h0 := congrArg (fun w ↦ rawExtractBits w 0) h
    simpa [(rawExtractBits_frame2_append u₁ v₁).1,
      (rawExtractBits_frame2_append u₂ v₂).1] using h0
  subst hu; exact ⟨rfl, List.append_cancel_left h⟩
/-- Binary embedding of natural numbers via `Computability.encodeBinaryNat`. -/
@[expose] def sharpModEncNat : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
/-- Even-aligned prefix-free pair embedding `frame2 (encA p.1) ++ encB p.2`. -/
@[expose] def encPair2 {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    α × β ↪ List Bool where
  toFun p := frame2 (encA p.1) ++ encB p.2
  inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    obtain ⟨ha, hb⟩ := frame2_append_inj h
    exact Prod.ext (encA.injective ha) (encB.injective hb)
@[simp] theorem encPair2_apply {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (p : α × β) : encPair2 encA encB p = frame2 (encA p.1) ++ encB p.2 := rfl
/-- Even-aligned prefix-free list embedding concatenating `frame2 (enc x)` per element. -/
@[expose] def encList2 {α : Type} (enc : α ↪ List Bool) : List α ↪ List Bool where
  toFun xs := xs.flatMap fun x ↦ frame2 (enc x)
  inj' := by
    intro xs ys h
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => have := congrArg List.length h; simp [frame2] at this
    | cons x xs ih =>
      cases ys with
      | nil => have := congrArg List.length h; simp [frame2] at this
      | cons y ys =>
        simp only [List.flatMap_cons] at h
        obtain ⟨hxy, hrest⟩ := frame2_append_inj h
        exact congrArg₂ List.cons (enc.injective hxy) (ih hrest)
@[simp] theorem encList2_nil {α : Type} (enc : α ↪ List Bool) : encList2 enc [] = [] := rfl
@[simp] theorem encList2_cons {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    encList2 enc (x :: xs) = frame2 (enc x) ++ encList2 enc xs := rfl
private lemma encList2_append {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    encList2 enc (l₁ ++ l₂) = encList2 enc l₁ ++ encList2 enc l₂ := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [encList2_cons, ih, List.append_assoc]
private lemma rawDelimCount_encList2 {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    rawDelimCount (encList2 enc xs) ((encList2 enc xs).length / 2) = xs.length := by
  induction xs with
  | nil => simp [rawDelimCount_def]
  | cons x xs ih =>
    rw [encList2_cons, show (frame2 (enc x) ++ encList2 enc xs).length / 2 =
      (enc x).length + 1 + (encList2 enc xs).length / 2 by
      rw [List.length_append, length_frame2]; omega,
      (rawDelimCount_frame2_append (enc x) (encList2 enc xs)).2, ih, List.length_cons]
    omega
private lemma rawExtractBits_encList2 {α : Type} (enc : α ↪ List Bool) (xs : List α) (k : ℕ) :
    rawExtractBits (encList2 enc xs) k = (xs.map enc).getD k [] := by
  induction xs generalizing k with
  | nil => simp [encList2, rawExtractBits_def]
  | cons x xs ih =>
    cases k with
    | zero => simpa [encList2_cons] using (rawExtractBits_frame2_append (enc x) (encList2 enc xs)).1
    | succ k =>
      simpa [encList2_cons, ih k] using (rawExtractBits_frame2_append (enc x) (encList2 enc xs)).2 k
private lemma poly_frame2 : ComputableInPolyTime (id : List Bool → List Bool) id frame2 := by
  let hf : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  exact (polyTime_list_append
    ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hf)
    (computableInPolyTime_const _ id [false, false])).of_eq fun w ↦ by
      simp only [frame2, id_eq]
      induction w with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simpa using congrArg ([true, b] ++ ·) ih
private lemma poly_list_beq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p : List Bool × List Bool ↦ decide (p.1 = p.2)) := by
  let h1 := computableInPolyTime_fst (id : List Bool → List Bool) (id : List Bool → List Bool)
  let h2 := computableInPolyTime_snd (id : List Bool → List Bool) (id : List Bool → List Bool)
  let hl1 := h1.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let hl2 := h2.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let hp := computableInPolyTime_fst
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) unaryUnit
  let hi := computableInPolyTime_snd
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)) unaryUnit
  let hbit := (polyTime_list_getD (hp.comp h1) hi).beq_bool (polyTime_list_getD (hp.comp h2) hi)
  exact ((polyTime_eq hl1 hl2).and (hl1.forall_lt hbit)).of_eq fun ⟨u, v⟩ ↦ by
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, id_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, beq_iff_eq]
    refine ⟨fun ⟨hlen, hall⟩ ↦ List.ext_getElem hlen fun i hi _ ↦ ?_,
      fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩⟩
    have h := hall i hi
    rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen ▸ hi)] at h
private lemma poly_list_take :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.take p.2) := by
  let hw := computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit
  let hk := computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit
  let hlen := hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let hmin : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ min p.1.length p.2) :=
    (ComputableInPolyTime.ite (polyTime_le hlen hk) hlen hk).of_eq fun ⟨w, k⟩ ↦ by
      simp only [Function.comp_apply, id_eq]
      by_cases h : w.length ≤ k
      · simp [h]
      · simp [h]; omega
  let hwk := computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit)
    unaryUnit
  let hi := computableInPolyTime_snd (encodeProdList (id : List Bool → List Bool) unaryUnit)
    unaryUnit
  exact (hmin.build_bool_list (polyTime_list_getD (hwk.comp hw) hi)).of_eq fun ⟨w, k⟩ ↦ by
    refine List.ext_getElem (by simp [min_comm]) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact List.getD_eq_getElem _ _
      (lt_of_lt_of_le (by simpa using hi) (Nat.min_le_left _ _))
private lemma poly_unary_to_bin : ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ encodeBinaryNat (evalBits p.2 + 1)) :=
    ((computableInPolyTime_snd _ _).comp (computableInPolyTime_of_raw
        computableInPolyTime_normBits normBits_eq_encodeBinaryNat) |>.prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      (computableInPolyTime_add_binNat.comp (computableInPolyTime_encode_raw encodeBinaryNat))
  have hinv : ∀ n k, iterUnary (fun p : (ℕ × ℕ) × List Bool ↦ encodeBinaryNat (evalBits p.2 + 1))
      (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp [encodeBinaryNat_zero]
    | succ k ih => rw [iterUnary_succ, ih, evalBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const _ (id : List Bool → List Bool) []) hstep
    (Polynomial.X + Polynomial.C 1) fun n j hj ↦ by
      rw [hinv n j]
      have hlen : (encodeBinaryNat j).length ≤ j :=
        length_encodeBinaryNat_le_of_lt_two_pow j j Nat.lt_two_pow_self
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, length_unaryUnit,
        id_eq] at hj ⊢; omega
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n
private lemma poly_unary_to_encNat : ComputableInPolyTime unaryUnit sharpModEncNat id :=
  poly_unary_to_bin
private lemma poly_min_unary_bin :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) unaryUnit
      (fun p ↦ min p.1 p.2) := by
  let hp := computableInPolyTime_fst (encodeProdList unaryUnit encodeBinaryNat) unaryUnit
  let hk := computableInPolyTime_snd (encodeProdList unaryUnit encodeBinaryNat) unaryUnit
  let hlt := ((hk.comp poly_unary_to_bin).prodMk
    (hp.comp (computableInPolyTime_snd unaryUnit encodeBinaryNat))).comp
    computableInPolyTime_lt_binNat
  exact ((computableInPolyTime_fst unaryUnit encodeBinaryNat).count_lt hlt).of_eq fun ⟨a, b⟩ ↦ by
    simp only [Function.comp_apply, id_eq]
    have hle : min a b ≤ a := Nat.min_le_left a b
    rw [← length_filter_range_lt a (min a b) hle]
    congr 1; refine List.filter_congr fun k hk ↦ ?_
    have hka := List.mem_range.mp hk
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
private lemma poly_rawExtract0 :
    ComputableInPolyTime (id : List Bool → List Bool) id (fun w ↦ rawExtractBits w 0) :=
  ((computableInPolyTime_id _).prodMk (computableInPolyTime_const _ unaryUnit 0)).comp
    computableInPolyTime_rawExtractBits
private lemma poly_dropFrame2 :
    ComputableInPolyTime (id : List Bool → List Bool) id
      (fun w ↦ w.drop (2 * (rawExtractBits w 0).length + 2)) :=
  polyTime_list_drop (computableInPolyTime_id _)
    (polyTime_add (polyTime_mul (computableInPolyTime_const _ unaryUnit 2)
        (poly_rawExtract0.comp (computableInPolyTime_length _)))
      (computableInPolyTime_const _ unaryUnit 2))
private lemma poly_encPair2_fst {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (encPair2 encA encB) encA Prod.fst :=
  poly_rawExtract0.reencode fun p ↦ ((rawExtractBits_frame2_append (encA p.1) (encB p.2)).1).symm
private lemma poly_encPair2_snd {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (encPair2 encA encB) encB Prod.snd :=
  poly_dropFrame2.reencode fun p ↦ by
    rw [encPair2_apply, (rawExtractBits_frame2_append (encA p.1) (encB p.2)).1,
      ← length_frame2 (encA p.1), List.drop_left]
private lemma poly_encPair2_mk {γ α β αΓ : Type} [Finite αΓ] {ea : γ → List αΓ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime ea encA f) (hg : ComputableInPolyTime ea encB g) :
    ComputableInPolyTime ea (encPair2 encA encB) (fun x ↦ (f x, g x)) :=
  computableInPolyTime_of_raw
    (polyTime_list_append ((hf.comp (computableInPolyTime_encode_raw encA)).comp poly_frame2)
      (hg.comp (computableInPolyTime_encode_raw encB))) fun _ ↦ rfl
private lemma poly_encList2_len {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList2 enc) unaryUnit List.length := by
  let hraw := computableInPolyTime_encode_raw (encList2 enc)
  let hhalf := polyTime_div (hraw.comp (computableInPolyTime_length _))
    (computableInPolyTime_const _ unaryUnit 2)
  exact ((hraw.prodMk hhalf).comp computableInPolyTime_rawDelimCount).of_eq
    (rawDelimCount_encList2 enc)
private lemma poly_encList2_getD {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList2 enc) unaryUnit) enc
      (fun p ↦ p.1.getD p.2 d) := by
  let hxs := computableInPolyTime_fst (encList2 enc) unaryUnit
  let hi := computableInPolyTime_snd (encList2 enc) unaryUnit
  let hraw := ((hxs.comp (computableInPolyTime_encode_raw (encList2 enc))).prodMk hi).comp
    computableInPolyTime_rawExtractBits
  exact computableInPolyTime_of_raw
    (ComputableInPolyTime.ite (polyTime_lt hi (hxs.comp (poly_encList2_len enc)))
      hraw (computableInPolyTime_const _ (id : List Bool → List Bool) (enc d)))
    fun ⟨xs, i⟩ ↦ by
      simp only [Function.comp_apply]; rw [rawExtractBits_encList2]
      by_cases hi' : i < xs.length
      · simp only [hi', decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hi',
          List.getD_eq_getElem _ _ (by simp [hi'] : i < (xs.map enc).length), List.getElem_map]
      · simp [hi']
/-- Total polynomial-time left-inverse decoder for an injective bit-string encoding `enc`. -/
structure Decoder {α : Type} (enc : α ↪ List Bool) where
  /-- Total decoding function from raw bit strings into `α`. -/
  decode : List Bool → α
  /-- Left-inverse property on valid encodings. -/
  decode_enc : ∀ a, decode (enc a) = a
  /-- Polynomial-time computability of `decode` from raw bits into `enc`. -/
  computableInPolyTime : MultiTapePolyTime decode encBits enc

namespace Decoder

/-- Identity decoder for raw bit strings `encBits`. -/
def bits : Decoder encBits where
  decode := id
  decode_enc _ := rfl
  computableInPolyTime := computableInPolyTime_id id
/-- Total polynomial-time decoder for `encBool`. -/
def bool : Decoder encBool where
  decode w := w.headD false
  decode_enc _ := rfl
  computableInPolyTime := computableInPolyTime_list_headD
/-- Total polynomial-time decoder for `sharpModEncNat`. -/
def nat : Decoder sharpModEncNat where
  decode := evalBits
  decode_enc := evalBits_encodeBinaryNat
  computableInPolyTime :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
/-- Total polynomial-time decoder for `encPair2 encA encB`. -/
def pair {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (DA : Decoder encA) (DB : Decoder encB) : Decoder (encPair2 encA encB) where
  decode w :=
    (DA.decode (rawExtractBits w 0), DB.decode (w.drop (2 * (rawExtractBits w 0).length + 2)))
  decode_enc p := by
    rw [encPair2_apply, (rawExtractBits_frame2_append (encA p.1) (encB p.2)).1,
      ← length_frame2 (encA p.1), List.drop_left, DA.decode_enc, DB.decode_enc]
  computableInPolyTime :=
    poly_encPair2_mk (poly_rawExtract0.comp DA.computableInPolyTime)
      (poly_dropFrame2.comp DB.computableInPolyTime)
/-- Total polynomial-time decoder for `encList2 enc`. -/
def list {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) : Decoder (encList2 enc) where
  decode w := (List.range (min (rawDelimCount w (w.length / 2)) w.length)).map fun k ↦
    D.decode (rawExtractBits w k)
  decode_enc xs := by
    have hle : xs.length ≤ (encList2 enc xs).length := by
      induction xs with
      | nil => simp
      | cons _ _ ih => simp only [encList2_cons, List.length_append, length_frame2,
          List.length_cons]; omega
    simp only [rawDelimCount_encList2, min_eq_left hle]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < xs.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, rawExtractBits_encList2]
    rw [List.getD_eq_getElem _ _ (by simp [hi'] : i < (xs.map enc).length), List.getElem_map,
      D.decode_enc]
  computableInPolyTime := by
    let hcnt := ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
      (polyTime_div (computableInPolyTime_length _)
        (computableInPolyTime_const _ unaryUnit 2))).comp computableInPolyTime_rawDelimCount
    let hlen := computableInPolyTime_length (id : List Bool → List Bool)
    let hmin : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
        (fun w ↦ min (rawDelimCount w (w.length / 2)) w.length) :=
      (ComputableInPolyTime.ite (polyTime_le hcnt hlen) hcnt hlen).of_eq fun w ↦ by
        simp only [Function.comp_apply, id_eq]
        by_cases h : rawDelimCount w (w.length / 2) ≤ w.length
        · simp [h]
        · simp [h]; omega
    let hchunk := (computableInPolyTime_rawExtractBits.comp D.computableInPolyTime).comp
      ((computableInPolyTime_encode_raw enc).comp poly_frame2)
    exact computableInPolyTime_of_raw (hmin.build_flatMap_bool hchunk) fun w ↦ by
      simp [encList2, List.flatMap_map]
/-- Map a decoder across an encoding-preserving bijection. -/
def map {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (D : Decoder encA) (toB : α → β) (toA : β → α)
    (hleft : ∀ b, toB (toA b) = b) (henc : ∀ a, encB (toB a) = encA a) : Decoder encB where
  decode w := toB (D.decode w)
  decode_enc b := by
    have h : encB b = encA (toA b) := by rw [← henc (toA b), hleft b]
    rw [h, D.decode_enc, hleft]
  computableInPolyTime :=
    computableInPolyTime_of_encode_eq D.computableInPolyTime fun w ↦ henc (D.decode w)

end Decoder

/-- Single-bit oracle function associated with a binary language `A : Set (List Bool)`. -/
@[expose] noncomputable def sharpModLanguageOracle (A : Set (List Bool)) : List Bool → List Bool :=
  fun w ↦ by classical exact [decide (w ∈ A)]
section BatchOracleMachine
private def batchQueryProg : Fin 5 → TM2.Stmt (fun _ : Fin 5 ↦ Bool) (Fin 5) (Option Bool) ⊕ Fin 5
  | 0 => .inl (.pop 0 (fun _ o ↦ o) (.branch (fun s ↦ s.isSome)
      (.branch (fun s ↦ s.getD false)
        (.pop 0 (fun _ o ↦ o) (.push 4 (fun s ↦ s.getD false)
          (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
        (.pop 0 (fun _ _ ↦ none) (.goto fun _ ↦ 1)))
      (.load (fun _ ↦ none) .halt)))
  | 1 => .inl (.pop 4 (fun _ o ↦ o) (.branch (fun s ↦ s.isSome)
      (.push 2 (fun s ↦ s.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
  | 2 => .inr 3
  | 3 => .inl (.pop 3 (fun _ o ↦ o) (.push 1 (fun s ↦ s.getD false)
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4))))
  | 4 => .inl (.pop 3 (fun _ o ↦ o) (.branch (fun s ↦ s.isSome)
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
private abbrev batchQueryTM : OracleFinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  kQuery := 2
  kAns := 3
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m := batchQueryProg
private def mkBatchStk (s0 s1 s2 s3 s4 : List Bool) : Fin 5 → List Bool
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4
private abbrev mkBatchCfg (l : Option (Fin 5)) (v : Option Bool)
    (s0 s1 s2 s3 s4 : List Bool) : TM2.Cfg (fun _ : Fin 5 ↦ Bool) (Fin 5) (Option Bool) :=
  ⟨l, v, mkBatchStk s0 s1 s2 s3 s4⟩
private lemma batchStep_ex (orc : List Bool → List Bool) {c₁ c₂ : batchQueryTM.Cfg} {cost : ℕ}
    (h : batchQueryTM.step orc c₁ = some (c₂, cost)) :
    ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s] (some c₁) = some c₂ ∧
      batchQueryTM.runCost orc s c₁ ≤ cost := by
  refine ⟨1, ?_, ?_⟩
  · change Option.bind (some c₁) (batchQueryTM.stepCfg orc) = some c₂
    simp only [Option.bind_some, OracleFinTM2.stepCfg_def, h, Option.map_some]
  · rw [OracleFinTM2.runCost_succ, h]; simp [OracleFinTM2.runCost_zero]
private lemma batchChain (orc : List Bool → List Bool) {c₁ c₂ c₃ : batchQueryTM.Cfg} {m₁ m₂ : ℕ}
    (h₁ : ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s] (some c₁) = some c₂ ∧
      batchQueryTM.runCost orc s c₁ ≤ m₁)
    (h₂ : ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s] (some c₂) = some c₃ ∧
      batchQueryTM.runCost orc s c₂ ≤ m₂) :
    ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s] (some c₁) = some c₃ ∧
      batchQueryTM.runCost orc s c₁ ≤ m₁ + m₂ := by
  obtain ⟨s₁, hs₁, hc₁⟩ := h₁; obtain ⟨s₂, hs₂, hc₂⟩ := h₂
  have happ : ∀ (t : ℕ) (a b : batchQueryTM.Cfg),
      (flip bind (batchQueryTM.stepCfg orc))^[t] (some a) = some b →
      (flip bind (batchQueryTM.stepCfg orc))^[s₂ + t] (some a) =
        (flip bind (batchQueryTM.stepCfg orc))^[s₂] (some b) ∧
      batchQueryTM.runCost orc (s₂ + t) a =
        batchQueryTM.runCost orc t a + batchQueryTM.runCost orc s₂ b := by
    intro t; induction t with
    | zero => intro a b h; obtain rfl := Option.some.inj h; simp [OracleFinTM2.runCost_zero]
    | succ t ih =>
      intro a b h
      rcases hst : batchQueryTM.step orc a with _ | ⟨a', cost⟩
      · rw [Function.iterate_succ_apply] at h
        change (flip bind (batchQueryTM.stepCfg orc))^[t] (batchQueryTM.stepCfg orc a) = some b at h
        have hnone : batchQueryTM.stepCfg orc a = none := by
          rw [OracleFinTM2.stepCfg_def, hst]; rfl
        rw [hnone] at h
        have : ∀ n, (flip bind (batchQueryTM.stepCfg orc))^[n] none = none := fun n ↦ by
          induction n with | zero => rfl | succ _ ih' => rw [Function.iterate_succ_apply]; exact ih'
        rw [this] at h; cases h
      · have hcfg : batchQueryTM.stepCfg orc a = some a' := by
          rw [OracleFinTM2.stepCfg_def, hst]; rfl
        rw [Function.iterate_succ_apply] at h
        change (flip bind (batchQueryTM.stepCfg orc))^[t] (batchQueryTM.stepCfg orc a) = some b at h
        rw [hcfg] at h
        obtain ⟨h1, h2⟩ := ih a' b h
        refine ⟨?_, ?_⟩
        · rw [Nat.add_succ, Function.iterate_succ_apply]
          change (flip bind (batchQueryTM.stepCfg orc))^[s₂ + t] (batchQueryTM.stepCfg orc a) = _
          rw [hcfg]; exact h1
        · rw [Nat.add_succ, OracleFinTM2.runCost_step_some _ _ _ hst,
            OracleFinTM2.runCost_step_some _ _ _ hst, h2, Nat.add_assoc]
  obtain ⟨heq, hcost⟩ := happ s₁ c₁ c₂ hs₁
  exact ⟨s₂ + s₁, heq.trans hs₂, by omega⟩
private lemma batch_readBits (orc : List Bool → List Bool) (w rest acc rev : List Bool) :
    ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s]
        (some (mkBatchCfg (some 0) none (w.flatMap (fun b ↦ [true, b]) ++ rest) acc [] [] rev)) =
        some (mkBatchCfg (some 0) none rest acc [] [] (w.reverse ++ rev)) ∧
      batchQueryTM.runCost orc s
        (mkBatchCfg (some 0) none (w.flatMap (fun b ↦ [true, b]) ++ rest) acc [] [] rev) ≤
        w.length := by
  induction w generalizing rev with
  | nil => exact ⟨0, rfl, le_rfl⟩
  | cons b w ih =>
    have h1 := batchStep_ex orc (show batchQueryTM.step orc
        (mkBatchCfg (some 0) none (true :: b :: (w.flatMap (fun x ↦ [true, x]) ++ rest))
          acc [] [] rev) = some (mkBatchCfg (some 0) none
          (w.flatMap (fun x ↦ [true, x]) ++ rest) acc [] [] (b :: rev), 1) from by
      rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg, TM2.stepAux]
      simp only [mkBatchStk, List.head?_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
      congr 2; congr 1; funext k; fin_cases k <;> rfl)
    simpa [List.flatMap_cons, List.append_assoc, Nat.add_comm] using
      batchChain orc h1 (ih (b :: rev))
private lemma batch_revToQuery (orc : List Bool → List Bool) (rest acc q rev : List Bool) :
    ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s]
        (some (mkBatchCfg (some 1) none rest acc q [] rev)) =
        some (mkBatchCfg (some 2) none rest acc (rev.reverse ++ q) [] []) ∧
      batchQueryTM.runCost orc s (mkBatchCfg (some 1) none rest acc q [] rev) ≤
        rev.length + 1 := by
  induction rev generalizing q with
  | nil =>
    exact batchStep_ex orc (show batchQueryTM.step orc (mkBatchCfg (some 1) none rest acc q [] []) =
        some (mkBatchCfg (some 2) none rest acc q [] [], 1) from by
      rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg, TM2.stepAux]
      simp only [mkBatchStk, List.head?_nil, Option.isSome_none, Bool.cond_false]
      congr 2; congr 1; funext k; fin_cases k <;> rfl)
  | cons b rev ih =>
    have h1 := batchStep_ex orc (show batchQueryTM.step orc
        (mkBatchCfg (some 1) none rest acc q [] (b :: rev)) =
        some (mkBatchCfg (some 1) none rest acc (b :: q) [] rev, 1) from by
      rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg, TM2.stepAux]
      simp only [mkBatchStk, List.head?_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
      congr 2; congr 1; funext k; fin_cases k <;> rfl)
    simpa [List.append_assoc, Nat.add_comm, Nat.add_left_comm] using batchChain orc h1 (ih (b :: q))
private theorem computableInPolyTimeWithOracle_queryWords (A : Set (List Bool)) :
    ComputableInPolyTimeWithOracle (encList2 encBits) (id : List Bool → List Bool)
      (sharpModLanguageOracle A)
      (fun ws ↦ ws.map fun w ↦ @decide (w ∈ A) (Classical.propDecidable _)) := by
  classical
  have hrev : ComputableInPolyTimeWithOracle (encList2 encBits) (id : List Bool → List Bool)
      (sharpModLanguageOracle A)
      (fun ws ↦ (ws.map fun w ↦ decide (w ∈ A)).reverse) := by
    refine ⟨⟨batchQueryTM, Equiv.refl Bool, Equiv.refl Bool, Equiv.refl Bool, Equiv.refl Bool,
      Polynomial.C 3 * Polynomial.X + Polynomial.C 1, fun ws ↦ ?_⟩⟩
    let orc : List Bool → List Bool := sharpModLanguageOracle A
    have hloop : ∀ (l : List (List Bool)) (acc : List Bool),
        ∃ s, (flip bind (batchQueryTM.stepCfg orc))^[s]
            (some (mkBatchCfg (some 0) none (encList2 encBits l) acc [] [] [])) =
            some (mkBatchCfg (some 0) none []
              ((l.map fun w ↦ decide (w ∈ A)).reverse ++ acc) [] [] []) ∧
          batchQueryTM.runCost orc s
            (mkBatchCfg (some 0) none (encList2 encBits l) acc [] [] []) ≤
            3 * (encList2 encBits l).length := by
      intro l; induction l with
      | nil => intro acc; exact ⟨0, rfl, by simp [OracleFinTM2.runCost_zero]⟩
      | cons w l ih =>
        intro acc; rw [encList2_cons, frame2, List.append_assoc]
        have hbw : encBits w = w := rfl
        rw [hbw]
        have h1 := batch_readBits orc w ([false, false] ++ encList2 encBits l) acc []
        simp only [List.append_nil] at h1
        have h2 := batchStep_ex orc (show batchQueryTM.step orc
            (mkBatchCfg (some 0) none (false :: false :: encList2 encBits l) acc [] [] w.reverse) =
            some (mkBatchCfg (some 1) none (encList2 encBits l) acc [] [] w.reverse, 1) from by
          rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg,
            TM2.stepAux]
          simp only [mkBatchStk, List.head?_cons, Option.isSome_some, Option.getD_some,
            Bool.cond_true, Bool.cond_false]
          congr 2; congr 1; funext k; fin_cases k <;> rfl)
        have h3 := batch_revToQuery orc (encList2 encBits l) acc [] w.reverse
        simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3
        have h4 := batchStep_ex orc (show batchQueryTM.step orc
            (mkBatchCfg (some 2) none (encList2 encBits l) acc w [] []) =
            some (mkBatchCfg (some 3) none (encList2 encBits l) acc [] [decide (w ∈ A)] [], 2) from
          by rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg, orc,
              sharpModLanguageOracle]; congr 2; congr 1; funext k; fin_cases k <;> rfl)
        have h5 := batchStep_ex orc (show batchQueryTM.step orc
            (mkBatchCfg (some 3) none (encList2 encBits l) acc [] [decide (w ∈ A)] []) =
            some (mkBatchCfg (some 4) none (encList2 encBits l) (decide (w ∈ A) :: acc)
              [] [] [], 1) from by
          rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg,
            TM2.stepAux]; congr 2; congr 1; funext k; fin_cases k <;> rfl)
        have h6 := batchStep_ex orc (show batchQueryTM.step orc
            (mkBatchCfg (some 4) none (encList2 encBits l) (decide (w ∈ A) :: acc) [] [] []) =
            some (mkBatchCfg (some 0) none (encList2 encBits l) (decide (w ∈ A) :: acc)
              [] [] [], 1) from by
          rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg,
            TM2.stepAux]
          simp only [mkBatchStk, List.head?_nil, Option.isSome_none, Bool.cond_false]
          congr 2; congr 1; funext k; fin_cases k <;> rfl)
        obtain ⟨s, heq, hcost⟩ := batchChain orc h1 (batchChain orc h2 (batchChain orc h3
          (batchChain orc h4 (batchChain orc h5 (batchChain orc h6 (ih (decide (w ∈ A) :: acc)))))))
        refine ⟨s, by simpa [List.map_cons, List.reverse_cons, List.append_assoc,
            List.cons_append, List.nil_append] using heq, hcost.trans ?_⟩
        simp only [List.length_append, length_flatMap_pair_b, List.length_cons,
          List.length_nil]; omega
    have hF := batchStep_ex orc (show batchQueryTM.step orc
        (mkBatchCfg (some 0) none [] (ws.map fun w ↦ decide (w ∈ A)).reverse [] [] []) =
        some (mkBatchCfg none none [] (ws.map fun w ↦ decide (w ∈ A)).reverse [] [] [], 1) from by
      rw [OracleFinTM2.step_def]; dsimp only [batchQueryTM, batchQueryProg, mkBatchCfg, TM2.stepAux]
      simp only [mkBatchStk, List.head?_nil, Option.isSome_none, Bool.cond_false]
      congr 2; congr 1; funext k; fin_cases k <;> rfl)
    have hex := batchChain orc (by simpa using hloop ws []) hF
    have hinit : batchQueryTM.initList ((encList2 encBits ws).map (Equiv.refl Bool).invFun) =
        mkBatchCfg (some 0) none (encList2 encBits ws) [] [] [] [] := by
      dsimp only [OracleFinTM2.initList, batchQueryTM, mkBatchCfg]; congr 1
      funext k; fin_cases k <;> simp [mkBatchStk]
    have hhalt : batchQueryTM.haltList
        (((ws.map fun w ↦ decide (w ∈ A)).reverse).map (Equiv.refl Bool).invFun) =
        mkBatchCfg none none [] (ws.map fun w ↦ decide (w ∈ A)).reverse [] [] [] := by
      dsimp only [OracleFinTM2.haltList, batchQueryTM, mkBatchCfg]; congr 1
      funext k; fin_cases k <;> simp [mkBatchStk]
    have horc : (fun q ↦ (sharpModLanguageOracle A (q.map (Equiv.refl Bool))).map
        (Equiv.refl Bool).invFun) = orc := funext fun q ↦ by simp [orc]
    refine ⟨Classical.choose hex, ?_, ?_⟩
    · simp only [Option.map_some, id_eq]; rw [horc, hinit, hhalt]
      exact (Classical.choose_spec hex).1
    · rw [horc, hinit]; have hcost := (Classical.choose_spec hex).2
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; omega
  exact (hrev.comp_poly_right computableInPolyTime_list_reverse).of_eq fun ws ↦ by
    simp [Function.comp_apply]

end BatchOracleMachine

/-! ### 1. Decoded Oracle Substitution and Transitivity of Counting Turing Reductions -/
section OracleSubstitution
/-- Polynomial-time oracle program over admissible binary oracle languages `Admissible`. -/
@[expose] def PolyTimeOracleProgram {α γ : Type} (encA : α ↪ List Bool) (encγ : γ ↪ List Bool)
    (Admissible : Set (List Bool) → Prop) (Spec : (α → γ) → Prop) : Prop :=
  ∀ A, Admissible A → ∃ f : α → γ, Spec f ∧
    ComputableInPolyTimeWithOracle encA encγ (sharpModLanguageOracle A) f
/-- Oracle language `A` answers the binary bits of `g : β → ℕ`. -/
@[expose] def AnswersBits {β : Type} (encB : β ↪ List Bool) (g : β → ℕ)
    (A : Set (List Bool)) : Prop :=
  ∀ (b : β) (i : ℕ), encPair2 encB sharpModEncNat (b, i) ∈ A ↔ (g b).testBit i = true
/-- Canonical bit-graph language of a counting function `g : β → ℕ`. -/
@[expose] def bitGraph {β : Type} (encB : β ↪ List Bool) (g : β → ℕ) : Set (List Bool) :=
  encPair2 encB sharpModEncNat '' {q | (g q.1).testBit q.2 = true}
/-- `bitGraph` satisfies `AnswersBits`. -/
theorem answersBits_bitGraph {β : Type} (encB : β ↪ List Bool) (g : β → ℕ) :
    AnswersBits encB g (bitGraph encB g) := fun _ _ ↦
  (encPair2 encB sharpModEncNat).injective.mem_set_image
/-- Polynomial-time counting Turing reducibility `f ≤_T^#P g`. -/
@[expose] def CountingTuringReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  PolyTimeOracleProgram encA sharpModEncNat (AnswersBits encB g) (· = f)
/-- Uniform decoded oracle substitution: if `f : α → γ` is computed in polynomial time relative to
a fixed oracle language `B`, and membership in `B` is decided by a `PolyTimeOracleProgram` across
all `Admissible` oracles, then `f` is computed by a `PolyTimeOracleProgram` across all `Admissible`
oracles. -/
theorem PolyTimeOracleProgram.trans_language {α γ : Type}
    {encA : α ↪ List Bool} {output : γ ↪ List Bool} (_D : Decoder output)
    {B : Set (List Bool)} {Admissible : Set (List Bool) → Prop} {f : α → γ}
    (hf : ComputableInPolyTimeWithOracle encA output (sharpModLanguageOracle B) f)
    (hB : PolyTimeOracleProgram encBits encBool Admissible
      (fun d ↦ ∀ w, d w = @decide (w ∈ B) (Classical.propDecidable _))) :
    PolyTimeOracleProgram encA output Admissible (· = f) := by
  classical
  intro A hA
  obtain ⟨d, hd_spec, hd_comp⟩ := hB A hA
  have hB_orc : ComputableInPolyTimeWithOracle (id : List Bool → List Bool)
      (id : List Bool → List Bool) (sharpModLanguageOracle A) (sharpModLanguageOracle B) := by
    have h1 : ComputableInPolyTimeWithOracle (id : List Bool → List Bool)
        (id : List Bool → List Bool) (sharpModLanguageOracle A) (fun w ↦ [d w]) :=
      hd_comp.comp_poly_right computableInPolyTime_list_encodeBool_to_list
    exact h1.of_eq fun w ↦ by simp [sharpModLanguageOracle, hd_spec w]
  exact ⟨f, rfl, hf.comp_oracle hB_orc⟩
private lemma getD_encNat_eq_testBit (n i : ℕ) : (sharpModEncNat n).getD i false = n.testBit i := by
  rw [sharpModEncNat, Function.Embedding.coeFn_mk, encodeBinaryNat_def, List.getD_eq_getElem?_getD]
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm]
    cases i with
    | zero => simp
    | succ j => rw [List.getElem?_cons_succ, ih j, Nat.testBit_bit_succ]
/-- Uniformly deciding `bitGraph encB g` from any oracle answering the bits of `h` whenever
`CountingTuringReducible encB encC g h` and `encB` has a polynomial-time decoder. -/
theorem bitGraph_polyTimeOracleProgram {β γ : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ} (hgh : CountingTuringReducible encB encC g h) :
    PolyTimeOracleProgram encBits encBool (AnswersBits encC h)
      (fun d ↦ ∀ w, d w = @decide (w ∈ bitGraph encB g) (Classical.propDecidable _)) := by
  classical
  intro A hA
  obtain ⟨g', rfl, hg⟩ := hgh A hA
  let D' := D.pair Decoder.nat
  have hdec : ComputableInPolyTime (id : List Bool → List Bool) (encPair2 encB sharpModEncNat)
    D'.decode :=
    D'.computableInPolyTime
  have hgVal : ComputableInPolyTimeWithOracle (id : List Bool → List Bool) sharpModEncNat
      (sharpModLanguageOracle A) (fun w ↦ g' (D'.decode w).1) :=
    hg.comp_poly_left (hdec.comp (poly_encPair2_fst encB sharpModEncNat))
  have hpair : ComputableInPolyTimeWithOracle (id : List Bool → List Bool)
      (encodeProdList (id : List Bool → List Bool) sharpModEncNat) (sharpModLanguageOracle A)
      (fun w ↦ (w, g' (D'.decode w).1)) :=
    ((computableInPolyTime_id id).computableInPolyTimeWithOracle _).prodMk hgVal
  let hw := computableInPolyTime_fst (id : List Bool → List Bool) sharpModEncNat
  let hval := computableInPolyTime_snd (id : List Bool → List Bool) sharpModEncNat
  let hvalRaw := hval.comp (computableInPolyTime_encode_raw sharpModEncNat)
  let hidx := (hw.comp hdec).comp (poly_encPair2_snd encB sharpModEncNat)
  let hminIdx :=
    ((hvalRaw.comp (computableInPolyTime_length _)).prodMk hidx).comp poly_min_unary_bin
  let hbit := polyTime_list_getD hvalRaw hminIdx
  let hchk := (((hw.comp hdec).comp (computableInPolyTime_encode_raw (encPair2 encB
    sharpModEncNat))).prodMk
    hw).comp poly_list_beq
  let hpost := hchk.and hbit
  refine ⟨fun w ↦ @decide (w ∈ bitGraph encB g') (Classical.propDecidable _), fun _ ↦ rfl, ?_⟩
  refine (hpair.comp_poly_right hpost).of_eq fun w ↦ ?_
  simp only [Function.comp_apply, id_eq]
  have hmin : (sharpModEncNat (g' (D'.decode w).1)).getD
      (min (sharpModEncNat (g' (D'.decode w).1)).length (D'.decode w).2) false =
      (g' (D'.decode w).1).testBit (D'.decode w).2 := by
    rw [← getD_encNat_eq_testBit]
    rcases le_total (D'.decode w).2 (sharpModEncNat (g' (D'.decode w).1)).length with hle | hle
    · rw [min_eq_right hle]
    · rw [min_eq_left hle, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ hle]
  rw [hmin]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, bitGraph, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hw', hb⟩ ↦ ⟨D'.decode w, hb, hw'⟩,
    fun ⟨x, hb, hw'⟩ ↦ by subst hw'; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩
/-- **Transitivity of `CountingTuringReducible`**: if `f ≤_T^#P g`, `g ≤_T^#P h`, and `encB`
admits a total polynomial-time decoder, then `f ≤_T^#P h`. -/
theorem countingTuringReducible_trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (D : Decoder encB) {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : CountingTuringReducible encA encB f g)
    (hgh : CountingTuringReducible encB encC g h) :
    CountingTuringReducible encA encC f h := by
  obtain ⟨f', rfl, hf'⟩ := hfg (bitGraph encB g) (answersBits_bitGraph encB g)
  exact PolyTimeOracleProgram.trans_language Decoder.nat hf'
    (bitGraph_polyTimeOracleProgram D hgh)

end OracleSubstitution

/-! ### 2. Modular Counting Complexity Classes `#_M P` -/
section SharpModP
/-- The `#P` function class relative to an injective binary encoding `enc`. -/
@[expose] def SharpPClass {α : Type} (enc : α ↪ List Bool) : Set (α → ℕ) := {f | InSharpP enc f}
private lemma zero_mem_SharpP {α : Type} (enc : α ↪ List Bool) : (0 : α → ℕ) ∈ SharpPClass enc :=
  ⟨0, fun _ ↦ false, computableInPolyTime_const _ encodeBool false, fun _ ↦ by simp⟩
/-- The modular counting function class `#_M P` relative to encoding `enc`: functions `f : α → ℕ`
obtained by reducing a `#P` function modulo `M` (`f a = g a % M`). -/
@[expose] def SharpModP {α : Type} (M : ℕ) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ g ∈ SharpPClass enc, ∀ a, f a = g a % M}
/-- Membership characterization for `PaperLib.Complexity.SharpModP`. -/
theorem mem_SharpModP_iff {α : Type} {M : ℕ} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP M enc ↔ ∃ g ∈ SharpPClass enc, ∀ a, f a = g a % M := Iff.rfl
/-- Extensional congruence for `PaperLib.Complexity.SharpModP`. -/
theorem SharpModP.of_eq {α : Type} {M : ℕ} {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (h : f₁ ∈ SharpModP M enc) (heq : ∀ a, f₁ a = f₂ a) : f₂ ∈ SharpModP M enc :=
  let ⟨g, hg, hmod⟩ := h; ⟨g, hg, fun a ↦ (heq a).symm.trans (hmod a)⟩
/-- Reducing any `#P` function modulo `M` yields a function in `SharpModP M enc`. -/
theorem mod_mem_SharpModP {α : Type} {enc : α ↪ List Bool} {g : α → ℕ}
    (hg : g ∈ SharpPClass enc) (M : ℕ) : (fun a ↦ g a % M) ∈ SharpModP M enc :=
  ⟨g, hg, fun _ ↦ rfl⟩
/-- `#_0 P` coincides with `#P`. -/
@[simp] theorem SharpModP_zero {α : Type} (enc : α ↪ List Bool) :
    SharpModP 0 enc = SharpPClass enc := by
  ext f
  refine ⟨fun ⟨g, hg, hmod⟩ ↦ ?_, fun hf ↦ ⟨f, hf, fun _ ↦ by simp⟩⟩
  have hfg : g = f := funext fun a ↦ by simpa using (hmod a).symm
  rwa [← hfg]
/-- `#_1 P` consists solely of the identically zero function. -/
theorem mem_SharpModP_one {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP 1 enc ↔ f = 0 := by
  refine ⟨fun ⟨_, _, hmod⟩ ↦ funext fun a ↦ by rw [hmod a, Nat.mod_one]; rfl, ?_⟩
  rintro rfl; exact ⟨0, zero_mem_SharpP enc, fun _ ↦ by simp⟩
/-- Reduction modulo any divisor `d ∣ M` maps `SharpModP M enc` into `SharpModP d enc`. -/
theorem SharpModP.mod_dvd {α : Type} {M d : ℕ} (hd : d ∣ M) {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : f ∈ SharpModP M enc) : (fun a ↦ f a % d) ∈ SharpModP d enc := by
  rcases hf with ⟨g, hg, hmod⟩
  exact ⟨g, hg, fun a ↦ by dsimp only; rw [hmod a, Nat.mod_mod_of_dvd _ hd]⟩
/-- A function `g : β → ℕ` is `#_M P`-hard under polynomial-time counting Turing reductions. -/
@[expose] def SharpModPHard {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpModP M encA → CountingTuringReducible encA encB f g
/-- A function `g : β → ℕ` is `#_M P`-complete when `g ∈ SharpModP M encB` and is `#_M P`-hard. -/
@[expose] def SharpModPComplete {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpModP M encB ∧ SharpModPHard M encB g
/-- Transfer `#_M P`-hardness across a counting Turing reduction when `encB` has a decoder. -/
theorem SharpModPHard.trans {β γ : Type} {M : ℕ}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ}
    (hg : SharpModPHard M encB g) (hgh : CountingTuringReducible encB encC g h) :
    SharpModPHard M encC h := fun _ encA f hf ↦
  countingTuringReducible_trans D (hg encA f hf) hgh
/-- Single-query counting Turing reduction builder via `batchQueryTM`. -/
theorem countingTuringReducible_of_singleQuery {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (r : α → β) (bound : α → ℕ)
    (hr : ComputableInPolyTime encA encB r)
    (hbound : ComputableInPolyTime encA unaryUnit bound)
    (hsize : ∀ a, (sharpModEncNat (g (r a))).length ≤ bound a)
    (hspec : ∀ a, g (r a) = f a) :
    CountingTuringReducible encA encB f g := by
  classical
  intro A hA
  let ha := computableInPolyTime_fst encA unaryUnit
  let hi := computableInPolyTime_snd encA unaryUnit
  let hqWord : ComputableInPolyTime (encodeProdList encA unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ frame2 (encPair2 encB sharpModEncNat (r p.1, p.2))) :=
    (((poly_encPair2_mk (ha.comp hr) (hi.comp poly_unary_to_encNat)).comp
      (computableInPolyTime_encode_raw (encPair2 encB sharpModEncNat))).comp poly_frame2).of_eq
      fun _ ↦ rfl
  let hqList : ComputableInPolyTime encA (encList2 encBits)
      (fun a ↦ (List.range (bound a)).map fun i ↦ encPair2 encB sharpModEncNat (r a, i)) :=
    computableInPolyTime_of_raw (hbound.build_flatMap_bool hqWord) fun a ↦ by
      simp only [encList2, Function.Embedding.coeFn_mk, List.flatMap_map, encBits,
        Function.Embedding.refl_apply]
  have hbits := (computableInPolyTimeWithOracle_queryWords A).comp_poly_left hqList
  have hnorm : ComputableInPolyTime (id : List Bool → List Bool) sharpModEncNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  refine ⟨f, rfl, (hbits.comp_poly_right hnorm).of_eq fun a ↦ ?_⟩
  simp only [Function.comp_apply, List.map_map]
  have hmap : ((List.range (bound a)).map fun i ↦
        (fun w ↦ decide (w ∈ A)) (encPair2 encB sharpModEncNat (r a, i))) =
      (List.range (bound a)).map fun i ↦ (g (r a)).testBit i :=
    List.map_congr_left fun i _ ↦ Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, hA (r a) i])
  change evalBits ((List.range (bound a)).map fun i ↦
    (fun w ↦ decide (w ∈ A)) (encPair2 encB sharpModEncNat (r a, i))) = f a
  rw [hmap]
  have heval : evalBits ((List.range (bound a)).map fun i ↦ (g (r a)).testBit i) = g (r a) := by
    have hpre : (List.range (bound a)).map (fun i ↦ (g (r a)).testBit i) =
        sharpModEncNat (g (r a)) ++ List.replicate (bound a - (sharpModEncNat (g (r a))).length)
          false := by
      refine List.ext_getElem (by simp; have := hsize a; omega) fun i hi _ ↦ ?_
      have hi' : i < bound a := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < (sharpModEncNat (g (r a))).length
      · rw [List.getElem_append_left hlt, ← List.getD_eq_getElem _ false hlt,
          getD_encNat_eq_testBit]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]
        rw [← getD_encNat_eq_testBit, List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    rw [hpre]
    have htrail : ∀ (u : List Bool) (k : ℕ),
        evalBits (u ++ List.replicate k false) = evalBits u := by
      intro u k; induction u with
      | nil =>
        simp only [List.nil_append]
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, evalBits_cons, ih]
      | cons b u ih => simp [evalBits_cons, ih]
    rw [htrail, sharpModEncNat, Function.Embedding.coeFn_mk, evalBits_encodeBinaryNat]
  rw [heval, hspec a]
/-- Injective binary embedding of `ThreeSATInstance` via `encodeThreeSAT`. -/
@[expose] def encThreeSAT : ThreeSATInstance ↪ List Bool :=
  ⟨encodeThreeSAT, encodeThreeSAT_injective⟩
/-- General propositional CNF formula with explicit variable count `numVars`. -/
@[ext] structure CNFInstance where
  /-- Number of Boolean variables `0, …, numVars - 1`. -/
  numVars : ℕ
  /-- List of disjunctive clauses (lists of `(var, polarity)` literals). -/
  clauses : List (List (ℕ × Bool))
  deriving DecidableEq
/-- Injective binary embedding of `CNFInstance`. -/
@[expose] def encCNF : CNFInstance ↪ List Bool :=
  (⟨fun Φ ↦ (Φ.numVars, Φ.clauses), fun x y h ↦ by cases x; cases y; simp_all⟩ :
    CNFInstance ↪ ℕ × List (List (ℕ × Bool))).trans
    (encPair2 encUnary (encList2 (encList2 (encPair2 sharpModEncNat encBool))))
/-- Total polynomial-time decoder for `encCNF`. -/
def cnfDecoder : Decoder encCNF :=
  let D_un : Decoder encUnary :=
    ⟨List.length, fun n ↦ by simp [encUnary_apply],
      computableInPolyTime_of_raw (eb := encUnary)
        (polyTime_list_replicate (computableInPolyTime_length (id : List Bool → List Bool))
          (computableInPolyTime_const _ encodeBool true))
        fun _ ↦ rfl⟩
  (D_un.pair (Decoder.list (Decoder.list (Decoder.nat.pair Decoder.bool)))).map
    (fun p ↦ CNFInstance.mk p.1 p.2) (fun Φ ↦ (Φ.numVars, Φ.clauses))
    (fun Φ ↦ by cases Φ; rfl) (fun _ ↦ rfl)
/-- Solution-counting function `#SAT` on `CNFInstance`. -/
@[expose] def SharpSAT (Φ : CNFInstance) : ℕ :=
  (Finset.univ.filter fun τ : Fin Φ.numVars → Bool ↦
    ∀ c ∈ Φ.clauses, ∃ l ∈ c, ∃ h : l.1 < Φ.numVars, τ ⟨l.1, h⟩ = l.2).card
/-- Canonical parsimonious embedding of `ThreeSATInstance` into `CNFInstance`. -/
@[expose] def threeSATToCNF (Φ : ThreeSATInstance) : CNFInstance :=
  ⟨Φ.numVars, Φ.clauses.map fun c ↦
    [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)]⟩
private lemma sharpSAT_threeSATToCNF (Φ : ThreeSATInstance) :
    SharpSAT (threeSATToCNF Φ) = threeSATCount Φ := by
  rcases Φ with ⟨n, cs⟩
  dsimp only [threeSATToCNF]
  rw [SharpSAT, threeSATCount_def]
  refine congrArg Finset.card (Finset.ext fun τ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ThreeSATClause.satisfies_iff]
  constructor
  · intro h c hc
    obtain ⟨l, hl, hlt, hτ⟩ := h _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inl hτ
    · exact Or.inr (Or.inl hτ)
    · exact Or.inr (Or.inr hτ)
  · intro h _ hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    rcases h c hc with h1 | h2 | h3
    · exact ⟨(c.1.1.val, c.1.2), by simp, c.1.1.isLt, h1⟩
    · exact ⟨(c.2.1.1.val, c.2.1.2), by simp, c.2.1.1.isLt, h2⟩
    · exact ⟨(c.2.2.1.val, c.2.2.2), by simp, c.2.2.1.isLt, h3⟩
private lemma poly_threeSATToCNF : ComputableInPolyTime encThreeSAT encCNF threeSATToCNF := by
  let hnv := computableInPolyTime_numVars_threeSAT
  let hnc := computableInPolyTime_numClauses_threeSAT
  let encL := encPair2 sharpModEncNat encBool
  let mkLit {fV : ThreeSATInstance × ℕ → ℕ} {fP : ThreeSATInstance × ℕ → Bool}
      (hV : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit fV)
      (hP : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool fP) :=
    ((poly_encPair2_mk (hV.comp poly_unary_to_encNat) hP).comp
      (computableInPolyTime_encode_raw encL)).comp poly_frame2
  let hL1 := mkLit computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol
  let hL2 := mkLit computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol
  let hL3 := mkLit computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol
  let hC := (polyTime_list_append hL1 (polyTime_list_append hL2 hL3)).comp poly_frame2
  let hClauses : ComputableInPolyTime encodeThreeSAT (encList2 (encList2 encL))
      (fun Φ ↦ (threeSATToCNF Φ).clauses) :=
    computableInPolyTime_of_raw (hnc.build_flatMap_bool hC) fun Φ ↦ by
      simp only [threeSATToCNF, encList2, Function.Embedding.coeFn_mk, Function.comp_apply, id_eq]
      have h1 : ∀ j ∈ List.range Φ.clauses.length,
          frame2 (frame2 (encL (clauseLit1Var Φ j, clauseLit1Pol Φ j)) ++
            (frame2 (encL (clauseLit2Var Φ j, clauseLit2Pol Φ j)) ++
              frame2 (encL (clauseLit3Var Φ j, clauseLit3Pol Φ j)))) =
          frame2 (match Φ.clauses[j]? with
            | none => []
            | some c => [(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2),
                (c.2.2.1.val, c.2.2.2)].flatMap fun x ↦ frame2 (encL x)) := by
        intro j hj; have hj' := List.mem_range.mp hj
        simp [clauseLit1Var_def, clauseLit1Pol_def, clauseLit2Var_def, clauseLit2Pol_def,
          clauseLit3Var_def, clauseLit3Pol_def, List.getElem?_eq_getElem hj']
      rw [List.flatMap_congr h1]
      generalize Φ.clauses = cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.map_cons, List.flatMap_cons]
        simpa using congrArg (frame2 ([(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2),
          (c.2.2.1.val, c.2.2.2)].flatMap fun x ↦ frame2 (encL x)) ++ ·) ih
  exact computableInPolyTime_of_encode_eq (poly_encPair2_mk
    (hnv.comp (computableInPolyTime_of_raw (eb := encUnary)
      (polyTime_list_replicate (computableInPolyTime_id unaryUnit)
        (computableInPolyTime_const _ encodeBool true)) fun _ ↦ rfl)) hClauses) fun _ ↦ rfl
private lemma sharpSAT_mem_SharpP : SharpSAT ∈ SharpPClass encCNF := by
  let encL := encPair2 sharpModEncNat encBool
  let encCls := encList2 (encList2 encL)
  let hΦ := computableInPolyTime_fst encCNF (id : List Bool → List Bool)
  let hw := computableInPolyTime_snd encCNF (id : List Bool → List Bool)
  let hnv : ComputableInPolyTime encCNF unaryUnit CNFInstance.numVars :=
    ((computableInPolyTime_reencode_along (poly_encPair2_fst encUnary encCls)
      (fun Φ : CNFInstance ↦ (Φ.numVars, Φ.clauses)) (fun _ ↦ rfl) (fun _ ↦ rfl)).comp
      (computableInPolyTime_length encUnary)).of_eq fun Φ ↦ by simp [encUnary_apply]
  let hcls : ComputableInPolyTime encCNF encCls CNFInstance.clauses :=
    computableInPolyTime_reencode_along (poly_encPair2_snd encUnary encCls)
      (fun Φ : CNFInstance ↦ (Φ.numVars, Φ.clauses)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let hp1 := computableInPolyTime_fst (encodeProdList encCNF (id : List Bool → List Bool)) unaryUnit
  let hj := computableInPolyTime_snd (encodeProdList encCNF (id : List Bool → List Bool)) unaryUnit
  let hclause :=
    ((hp1.comp (hΦ.comp hcls)).prodMk hj).comp (poly_encList2_getD (encList2 encL) [])
  let hp2 := computableInPolyTime_fst
    (encodeProdList (encodeProdList encCNF (id : List Bool → List Bool)) unaryUnit) unaryUnit
  let hk := computableInPolyTime_snd
    (encodeProdList (encodeProdList encCNF (id : List Bool → List Bool)) unaryUnit) unaryUnit
  let hlit := ((hp2.comp hclause).prodMk hk).comp (poly_encList2_getD encL (0, false))
  let hvar := hlit.comp (poly_encPair2_fst sharpModEncNat encBool)
  let hpol := hlit.comp (poly_encPair2_snd sharpModEncNat encBool)
  let hnv2 := (hp2.comp (hp1.comp (hΦ.comp hnv)))
  let hlt := (hvar.prodMk (hnv2.comp poly_unary_to_bin)).comp computableInPolyTime_lt_binNat
  let hminV := (hnv2.prodMk hvar).comp poly_min_unary_bin
  let hbit := polyTime_list_getD (hp2.comp (hp1.comp hw)) hminV
  let hlitSat := hlt.and (hbit.beq_bool hpol)
  let hclsSat := (hclause.comp (poly_encList2_len encL)).exists_lt hlitSat
  let hallSat := ((hΦ.comp hcls).comp (poly_encList2_len (encList2 encL))).forall_lt hclsSat
  let hlenEq := polyTime_eq (hw.comp (computableInPolyTime_length _)) (hΦ.comp hnv)
  refine ⟨Polynomial.X, _, hlenEq.and hallSat, fun Φ ↦ ?_⟩
  have hnvLe : Φ.numVars ≤ (encCNF Φ).length := by
    change Φ.numVars ≤ (frame2 (encUnary Φ.numVars) ++ encCls Φ.clauses).length
    rw [List.length_append, length_frame2, encUnary_apply, List.length_replicate]; omega
  rw [countP_allBoolListsLe_eq_natCard, SharpSAT]
  rw [show (Finset.univ.filter fun τ : Fin Φ.numVars → Bool ↦
      ∀ c ∈ Φ.clauses, ∃ l ∈ c, ∃ h : l.1 < Φ.numVars, τ ⟨l.1, h⟩ = l.2).card =
    Nat.card {τ : Fin Φ.numVars → Bool //
      ∀ c ∈ Φ.clauses, ∃ l ∈ c, ∃ h : l.1 < Φ.numVars, τ ⟨l.1, h⟩ = l.2} from
    (Nat.subtype_card _ fun _ ↦ by simp).symm]
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun τ : {τ : Fin Φ.numVars → Bool //
        ∀ c ∈ Φ.clauses, ∃ l ∈ c, ∃ h : l.1 < Φ.numVars, τ ⟨l.1, h⟩ = l.2} ↦
      ⟨List.ofFn τ.val, by
        refine ⟨by simp [hnvLe], ?_⟩
        simp only [Function.comp_apply, id_eq, Bool.and_eq_true, decide_eq_true_eq,
          List.length_ofFn, true_and, List.all_eq_true, List.mem_range, List.any_eq_true,
          beq_iff_eq]
        intro j hj
        obtain ⟨l, hl, hlt', hτ⟩ := τ.property Φ.clauses[j] (List.getElem_mem hj)
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
        refine ⟨k, by rwa [List.getD_eq_getElem _ _ hj],
          by rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk], ?_⟩
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk,
          min_eq_right (Nat.le_of_lt hlt'), List.getD_eq_getElem _ _ (by simp [hlt']),
          List.getElem_ofFn]; exact hτ⟩)
    ⟨fun a b h ↦ Subtype.ext (funext fun i ↦ by
        have := congrArg (fun x ↦ x.val[i.val]?) h; simpa [i.isLt] using this),
     fun ⟨w, hwLe, hwAcc⟩ ↦ by
      simp only [Function.comp_apply, id_eq, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at hwAcc
      obtain ⟨hwLen, hclauses⟩ := hwAcc
      refine ⟨⟨fun i ↦ w[i.val]'(hwLen.symm ▸ i.isLt), fun c hc ↦ ?_⟩, Subtype.ext ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨k, hk, hlt', hbit'⟩ := hclauses j hj
        rw [List.getD_eq_getElem _ _ hj] at hk hlt' hbit'
        rw [List.getD_eq_getElem _ _ hk] at hlt' hbit'
        refine ⟨Φ.clauses[j][k], List.getElem_mem hk, hlt', ?_⟩
        rw [min_eq_right (Nat.le_of_lt hlt'), List.getD_eq_getElem _ _ (hwLen.symm ▸ hlt')] at hbit'
        exact hbit'
      · exact List.ext_getElem (by simp [hwLen]) fun i hi _ ↦ by simp⟩
private lemma length_encNat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (sharpModEncNat n).length ≤ k := by
  rw [sharpModEncNat, Function.Embedding.coeFn_mk]
  exact length_encodeBinaryNat_le_of_lt_two_pow n k h
private lemma sharpThreeSAT_len_le (Φ : ThreeSATInstance) (M : ℕ) :
    (sharpModEncNat (threeSATCount Φ % M)).length ≤ Φ.numVars + 1 := by
  refine length_encNat_le_of_lt_two_pow ((Nat.mod_le _ _).trans_lt ?_)
  have hle : threeSATCount Φ ≤ 2 ^ Φ.numVars := by
    rw [threeSATCount_def]
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin Φ.numVars → Bool)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ Φ.numVars := by simp
  exact hle.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
/-- For every modulus `M : ℕ`, `#_M 3SAT` (`fun Φ ↦ threeSATCount Φ % M`) is `#_M P`-complete. -/
theorem sharpThreeSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encThreeSAT (fun Φ ↦ threeSATCount Φ % M) := by
  refine ⟨mod_mem_SharpModP threeSATCount_inSharpP M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hh
  have hbound : ComputableInPolyTime encA unaryUnit (fun a ↦ (r a).numVars + 1) :=
    polyTime_add (hr.comp computableInPolyTime_numVars_threeSAT)
      (computableInPolyTime_const _ unaryUnit 1)
  exact countingTuringReducible_of_singleQuery r (fun a ↦ (r a).numVars + 1) hr hbound
    (fun a ↦ sharpThreeSAT_len_le (r a) M)
    (fun a ↦ by rw [threeSATCount_eq_natCard, ← hpar a, ← hmod a])
/-- For every modulus `M : ℕ`, `#_M SAT` (`fun Φ ↦ SharpSAT Φ % M`) is `#_M P`-complete. -/
theorem sharpSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encCNF (fun Φ ↦ SharpSAT Φ % M) := by
  refine ⟨mod_mem_SharpModP sharpSAT_mem_SharpP M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hh
  have hbound : ComputableInPolyTime encA unaryUnit (fun a ↦ (r a).numVars + 1) :=
    polyTime_add (hr.comp computableInPolyTime_numVars_threeSAT)
      (computableInPolyTime_const _ unaryUnit 1)
  exact countingTuringReducible_of_singleQuery (threeSATToCNF ∘ r) (fun a ↦ (r a).numVars + 1)
    (hr.comp poly_threeSATToCNF) hbound
    (fun a ↦ by
      change (sharpModEncNat (SharpSAT (threeSATToCNF (r a)) % M)).length ≤ (r a).numVars + 1
      rw [sharpSAT_threeSATToCNF]; exact sharpThreeSAT_len_le (r a) M)
    (fun a ↦ by
      change SharpSAT (threeSATToCNF (r a)) % M = f a
      rw [sharpSAT_threeSATToCNF, threeSATCount_eq_natCard, ← hpar a, ← hmod a])

end SharpModP

/-! ### 3. Functional Turing Reductions and the Oracle Function Class `FP^#P` -/
section FPWithSharpP
/-- An oracle language `A` **answers the encoded bits and length** of `g : β → δ`. -/
@[expose] def AnswersEncodedBits {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) (A : Set (List Bool)) : Prop :=
  ∀ (b : β) (isBit : Bool) (i : ℕ),
    encPair2 encB (encPair2 encBool sharpModEncNat) (b, (isBit, i)) ∈ A ↔
      (if isBit then (encδ (g b)).getD i false else decide (i < (encδ (g b)).length)) = true
/-- Canonical encoded bit-and-length graph of `g : β → δ`. -/
@[expose] def encodedBitGraph {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Set (List Bool) :=
  encPair2 encB (encPair2 encBool sharpModEncNat) ''
    {q | (if q.2.1 then (encδ (g q.1)).getD q.2.2 false
          else decide (q.2.2 < (encδ (g q.1)).length)) = true}
/-- `encodedBitGraph` satisfies `AnswersEncodedBits`. -/
theorem answersEncodedBits_encodedBitGraph {β δ : Type}
    (encB : β ↪ List Bool) (encδ : δ ↪ List Bool) (g : β → δ) :
    AnswersEncodedBits encB encδ g (encodedBitGraph encB encδ g) := fun _ _ _ ↦
  (encPair2 encB (encPair2 encBool sharpModEncNat)).injective.mem_set_image
/-- Polynomial-time functional Turing reduction from `f : α → γ` to `g : β → δ`. -/
@[expose] def PolyTimeFuncTuringReducible {α γ β δ : Type}
    (encA : α ↪ List Bool) (encγ : γ ↪ List Bool)
    (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (f : α → γ) (g : β → δ) : Prop :=
  PolyTimeOracleProgram encA encγ (AnswersEncodedBits encB encδ g) (· = f)
private def reconstructWord (K : ℕ) (chunk : List Bool) : List Bool :=
  let lenFlags := chunk.take K
  let bitVals := (chunk.drop K).take K
  bitVals.take (lenFlags.count true)
private lemma reconstructWord_spec (w : List Bool) (K : ℕ) (hK : w.length ≤ K) :
    reconstructWord K
      (((List.range K).map fun i ↦ decide (i < w.length)) ++
       ((List.range K).map fun i ↦ w.getD i false)) = w := by
  unfold reconstructWord; dsimp only
  have h1 : ((List.range K).map fun i ↦ decide (i < w.length)).length = K := by simp
  have h2 : ((List.range K).map fun i ↦ w.getD i false).length = K := by simp
  rw [List.take_left' h1, List.drop_left' h1, List.take_of_length_le h2.le]
  have hcnt : ((List.range K).map fun i ↦ decide (i < w.length)).count true = w.length := by
    rw [List.count_eq_length_filter, List.filter_map]
    have hfilt : (List.range K).filter ((· == true) ∘ fun i ↦ decide (i < w.length)) =
        List.range w.length := by
      have hsp : List.range K = List.range w.length ++
          (List.range (K - w.length)).map (w.length + ·) := by
        simpa [Nat.add_sub_of_le hK] using (@List.range_add w.length (K - w.length))
      rw [hsp, List.filter_append, List.filter_eq_self.mpr (fun i hi ↦ by
          simp [List.mem_range.mp hi]),
        List.filter_eq_nil_iff.mpr (fun i hi ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; simp),
        List.append_nil]
    rw [hfilt, List.length_map, List.length_range]
  rw [hcnt, ← List.map_take, List.take_range, min_eq_left hK]
  exact List.ext_getElem (by simp) fun i _ hi2 ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi2)]
private lemma drop_take_flatMap_two {γ : Type} (l : List γ) (f : γ → List Bool) (M : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = M) {j : ℕ} (hj : j < l.length) :
    ((l.flatMap f).drop (j * M)).take M = f l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simpa using List.take_left' (hlen a (List.mem_cons_self ..))
    | succ j =>
      rw [List.flatMap_cons, show (j + 1) * M = M + j * M by ring, ← List.drop_drop,
        List.drop_left' (hlen a (List.mem_cons_self ..)), List.getElem_cons_succ]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_succ_lt_succ hj)
/-- **Batch constructor for `PolyTimeFuncTuringReducible`**. -/
theorem PolyTimeFuncTuringReducible.of_batchQueries {α γ β δ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    (Dδ : Decoder encδ) {f : α → γ} {g : β → δ}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List δ → γ)
    (hqueries : ComputableInPolyTime encA (encList2 encB) queries)
    (hbound : ComputableInPolyTime encA unaryUnit bound)
    (hcombine : ComputableInPolyTime (encodeProdList encA (encList2 encδ)) encγ combine)
    (hsize : ∀ a, ∀ b ∈ queries a, (encδ (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    PolyTimeFuncTuringReducible encA encγ encB encδ f g := by
  classical
  intro A hA
  let hqLen := hqueries.comp (poly_encList2_len encB)
  let h2K := polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hbound
  let htot := polyTime_mul hqLen h2K
  let ha := computableInPolyTime_fst encA unaryUnit
  let ht := computableInPolyTime_snd encA unaryUnit
  let hK := ha.comp hbound
  let h2Kt := ha.comp h2K
  let hj := polyTime_div ht h2Kt
  let hrem := (ht.prodMk h2Kt).comp computableInPolyTime_mod_unary
  let hisBit := polyTime_le hK hrem
  let hi := ComputableInPolyTime.ite hisBit (polyTime_sub hrem hK) hrem
  by_cases hne : Nonempty β
  · let b₀ : β := Classical.choice hne
    let hb := ((ha.comp hqueries).prodMk hj).comp (poly_encList2_getD encB b₀)
    let hqItem : ComputableInPolyTime (encodeProdList encA unaryUnit) (id : List Bool → List Bool)
        (fun p ↦ frame2 (encPair2 encB (encPair2 encBool sharpModEncNat)
          ((queries p.1).getD (p.2 / (2 * bound p.1)) b₀,
            (decide (bound p.1 ≤ p.2 % (2 * bound p.1)),
              if decide (bound p.1 ≤ p.2 % (2 * bound p.1)) then
                p.2 % (2 * bound p.1) - bound p.1
              else p.2 % (2 * bound p.1))))) :=
      (((poly_encPair2_mk hb (poly_encPair2_mk hisBit (hi.comp poly_unary_to_encNat))).comp
        (computableInPolyTime_encode_raw (encPair2 encB (encPair2 encBool sharpModEncNat)))).comp
        poly_frame2).of_eq fun _ ↦ rfl
    let qList (a : α) : List (List Bool) :=
      (List.range ((queries a).length * (2 * bound a))).map fun t ↦
        encPair2 encB (encPair2 encBool sharpModEncNat)
          ((queries a).getD (t / (2 * bound a)) b₀,
            (decide (bound a ≤ t % (2 * bound a)),
              if decide (bound a ≤ t % (2 * bound a)) then t % (2 * bound a) - bound a
              else t % (2 * bound a)))
    have hqList : ComputableInPolyTime encA (encList2 encBits) qList :=
      computableInPolyTime_of_raw (htot.build_flatMap_bool hqItem) fun a ↦ by
        simp only [qList, encList2, Function.Embedding.coeFn_mk, List.flatMap_map, encBits,
          Function.Embedding.refl_apply, Function.comp_apply]
    have hbits := (computableInPolyTimeWithOracle_queryWords A).comp_poly_left hqList
    have hpair : ComputableInPolyTimeWithOracle encA
        (encodeProdList encA (id : List Bool → List Bool)) (sharpModLanguageOracle A)
        (fun a ↦ (a, (qList a).map fun w ↦ decide (w ∈ A))) :=
      ((computableInPolyTime_id encA).computableInPolyTimeWithOracle _).prodMk hbits
    let hpA := computableInPolyTime_fst encA (id : List Bool → List Bool)
    let hpBits := computableInPolyTime_snd encA (id : List Bool → List Bool)
    let hpa := computableInPolyTime_fst (encodeProdList encA (id : List Bool → List Bool)) unaryUnit
    let hpj := computableInPolyTime_snd (encodeProdList encA (id : List Bool → List Bool)) unaryUnit
    let hpK := (hpa.comp hpA).comp hbound
    let hp2K := (hpa.comp hpA).comp h2K
    let hchunk := ((polyTime_list_drop (hpa.comp hpBits) (polyTime_mul hpj hp2K)).prodMk hp2K).comp
      poly_list_take
    let hlenFlags := (hchunk.prodMk hpK).comp poly_list_take
    let hbitVals := ((polyTime_list_drop hchunk hpK).prodMk hpK).comp poly_list_take
    let hcnt := hpK.count_lt (polyTime_list_getD
      ((computableInPolyTime_fst _ unaryUnit).comp hlenFlags)
      (computableInPolyTime_snd _ unaryUnit))
    let hrecWord := (hbitVals.prodMk hcnt).comp poly_list_take
    let hdecFrame := ((hrecWord.comp Dδ.computableInPolyTime).comp
      (computableInPolyTime_encode_raw encδ)).comp poly_frame2
    let hdecList : ComputableInPolyTime (encodeProdList encA (id : List Bool → List Bool))
        (encList2 encδ) (fun p ↦ (List.range (queries p.1).length).map fun j ↦
          Dδ.decode (reconstructWord (bound p.1)
            ((p.2.drop (j * (2 * bound p.1))).take (2 * bound p.1)))) :=
      computableInPolyTime_of_raw ((hpA.comp hqLen).build_flatMap_bool hdecFrame) fun ⟨a, bits⟩ ↦ by
        simp only [encList2, Function.Embedding.coeFn_mk, List.flatMap_map, Function.comp_apply,
          reconstructWord]
        refine List.flatMap_congr fun j _ ↦ ?_
        congr 3
        set u := ((bits.drop (j * (2 * bound a))).take (2 * bound a)).take (bound a)
        have hc : ((List.range (bound a)).filter fun i ↦ u.getD i false).length = u.count true := by
          have huLen : u.length ≤ bound a := List.length_take_le _ _
          rw [List.count_eq_length_filter]
          have hsp : List.range (bound a) = List.range u.length ++
              (List.range (bound a - u.length)).map (u.length + ·) := by
            simpa [Nat.add_sub_of_le huLen] using (@List.range_add u.length (bound a - u.length))
          rw [hsp, List.filter_append, List.length_append]
          have hnil : (((List.range (bound a - u.length)).map (u.length + ·)).filter
              fun i ↦ u.getD i false).length = 0 := by
            rw [List.filter_eq_nil_iff.mpr fun i hi ↦ by
              obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
              rw [List.getD_eq_default _ _ (by omega)]; decide]; rfl
          rw [hnil, Nat.add_zero]
          have hmap : (List.range u.length).map (fun i ↦ u.getD i false) = u :=
            List.ext_getElem (by simp) fun i hi _ ↦ by
              simp only [List.getElem_map, List.getElem_range]
              exact List.getD_eq_getElem _ _ (by simpa using hi)
          conv_rhs => rw [← hmap, List.filter_map, List.length_map]
          congr 1
        rw [hc]
    have hpost : ComputableInPolyTime (encodeProdList encA (id : List Bool → List Bool)) encγ
        (fun p ↦ combine (p.1, (List.range (queries p.1).length).map fun j ↦
          Dδ.decode (reconstructWord (bound p.1)
            ((p.2.drop (j * (2 * bound p.1))).take (2 * bound p.1))))) :=
      (hpA.prodMk hdecList).comp hcombine
    refine ⟨f, rfl, (hpair.comp_poly_right hpost).of_eq fun a ↦ ?_⟩
    simp only [Function.comp_apply]
    let perWord (b : β) : List Bool :=
      ((List.range (bound a)).map fun i ↦ decide (i < (encδ (g b)).length)) ++
      ((List.range (bound a)).map fun i ↦ (encδ (g b)).getD i false)
    have hperLen : ∀ b : β, (perWord b).length = 2 * bound a := fun b ↦ by simp [perWord]; omega
    have hflat : ((qList a).map fun w ↦ decide (w ∈ A)) = (queries a).flatMap perWord := by
      have hlenR : ((queries a).flatMap perWord).length = (queries a).length * (2 * bound a) :=
        length_flatMap_const hperLen (queries a)
      refine List.ext_getElem (by simp [qList, hlenR]) fun t ht1 ht2 ↦ ?_
      have ht' : t < (queries a).length * (2 * bound a) := by simpa [qList] using ht1
      have h2Kpos : 0 < 2 * bound a := by
        by_contra h0; push Not at h0
        have : (queries a).length * (2 * bound a) = 0 := by simp [Nat.le_zero.mp h0]
        omega
      have hjLt : t / (2 * bound a) < (queries a).length := Nat.div_lt_of_lt_mul (by linarith)
      have hremLt : t % (2 * bound a) < 2 * bound a := Nat.mod_lt t h2Kpos
      have htEq : t = (t / (2 * bound a)) * (2 * bound a) + t % (2 * bound a) := by
        have := Nat.div_add_mod t (2 * bound a); linarith
      conv_rhs =>
        rw [← List.getD_eq_getElem _ false ht2, htEq,
          getD_flatMap_const hperLen (queries a) false hjLt hremLt]
      simp only [qList, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hjLt]
      apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_iff, hA]
      by_cases hr : bound a ≤ t % (2 * bound a)
      · simp only [hr, decide_true, ↓reduceIte, perWord]
        conv_rhs => rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp
      · simp only [hr, decide_false, perWord]
        conv_rhs => rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        simp
    rw [hflat]
    have hdec : ((List.range (queries a).length).map fun j ↦
        Dδ.decode (reconstructWord (bound a)
          ((((queries a).flatMap perWord).drop (j * (2 * bound a))).take (2 * bound a)))) =
        (queries a).map g := by
      refine List.ext_getElem (by simp) fun j _ hj2 ↦ ?_
      have hj' : j < (queries a).length := by simpa using hj2
      simp only [List.getElem_map, List.getElem_range]
      rw [drop_take_flatMap_two (queries a) perWord (2 * bound a)
        (fun b _ ↦ by simp [perWord]; omega) hj']
      dsimp only [perWord]
      rw [reconstructWord_spec _ _ (hsize a _ (List.getElem_mem hj')), Dδ.decode_enc]
    rw [hdec, hspec a]
  · have hqNil : ∀ a, queries a = [] := fun a ↦ by
      cases hq : queries a with | nil => rfl | cons b _ => exact (hne ⟨b⟩).elim
    refine ⟨f, rfl, (((computableInPolyTime_id encA).prodMk
        (computableInPolyTime_const _ (encList2 encδ) [])).comp hcombine |>.of_eq fun a ↦ by
          have := hspec a; rw [hqNil a] at this; exact this).computableInPolyTimeWithOracle _⟩
private theorem encodedBitGraph_polyTimeOracleProgram {β δ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool} (DB : Decoder encB)
    {Admissible : Set (List Bool) → Prop} {g : β → δ}
    (hg : PolyTimeOracleProgram encB encδ Admissible (· = g)) :
    PolyTimeOracleProgram encBits encBool Admissible
      (fun d ↦ ∀ w,
        d w = @decide (w ∈ encodedBitGraph encB encδ g) (Classical.propDecidable _)) := by
  classical
  intro A hA
  obtain ⟨g', rfl, hg'⟩ := hg A hA
  let D' := DB.pair (Decoder.bool.pair Decoder.nat)
  have hdec : ComputableInPolyTime (id : List Bool → List Bool)
      (encPair2 encB (encPair2 encBool sharpModEncNat)) D'.decode := D'.computableInPolyTime
  have hgVal : ComputableInPolyTimeWithOracle (id : List Bool → List Bool) encδ
      (sharpModLanguageOracle A) (fun w ↦ g' (D'.decode w).1) :=
    hg'.comp_poly_left (hdec.comp (poly_encPair2_fst encB (encPair2 encBool sharpModEncNat)))
  have hpair : ComputableInPolyTimeWithOracle (id : List Bool → List Bool)
      (encodeProdList (id : List Bool → List Bool) encδ) (sharpModLanguageOracle A)
      (fun w ↦ (w, g' (D'.decode w).1)) :=
    ((computableInPolyTime_id id).computableInPolyTimeWithOracle _).prodMk hgVal
  let hw := computableInPolyTime_fst (id : List Bool → List Bool) encδ
  let hval := computableInPolyTime_snd (id : List Bool → List Bool) encδ
  let hwords := hval.comp (computableInPolyTime_encode_raw encδ)
  let hlen := hwords.comp (computableInPolyTime_length _)
  let hd2 := (hw.comp hdec).comp (poly_encPair2_snd encB (encPair2 encBool sharpModEncNat))
  let hisBit := hd2.comp (poly_encPair2_fst encBool sharpModEncNat)
  let hidx := hd2.comp (poly_encPair2_snd encBool sharpModEncNat)
  let hminIdx := (hlen.prodMk hidx).comp poly_min_unary_bin
  let hgetBit := polyTime_list_getD hwords hminIdx
  let hltChk := (hidx.prodMk (hlen.comp poly_unary_to_bin)).comp computableInPolyTime_lt_binNat
  let hcond := ComputableInPolyTime.ite hisBit hgetBit hltChk
  let hchk := (((hw.comp hdec).comp
    (computableInPolyTime_encode_raw (encPair2 encB (encPair2 encBool sharpModEncNat)))).prodMk
      hw).comp
    poly_list_beq
  refine ⟨fun w ↦ @decide (w ∈ encodedBitGraph encB encδ g') (Classical.propDecidable _),
    fun _ ↦ rfl, (hpair.comp_poly_right (hchk.and hcond)).of_eq fun w ↦ ?_⟩
  simp only [Function.comp_apply, id_eq]
  have hmin : (encδ (g' (D'.decode w).1)).getD
      (min (encδ (g' (D'.decode w).1)).length (D'.decode w).2.2) false =
      (encδ (g' (D'.decode w).1)).getD (D'.decode w).2.2 false := by
    rcases le_total (D'.decode w).2.2 (encδ (g' (D'.decode w).1)).length with hle | hle
    · rw [min_eq_right hle]
    · rw [min_eq_left hle, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ hle]
  rw [hmin]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, encodedBitGraph, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hw', hb⟩ ↦ ⟨D'.decode w, hb, hw'⟩,
    fun ⟨x, hb, hw'⟩ ↦ by subst hw'; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩
/-- **Transitivity of `PolyTimeFuncTuringReducible`**. -/
theorem PolyTimeFuncTuringReducible.trans {α γ β δ ε ζ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    {encE : ε ↪ List Bool} {encζ : ζ ↪ List Bool}
    (Dγ : Decoder encγ) (DB : Decoder encB)
    {f : α → γ} {g : β → δ} {h : ε → ζ}
    (hfg : PolyTimeFuncTuringReducible encA encγ encB encδ f g)
    (hgh : PolyTimeFuncTuringReducible encB encδ encE encζ g h) :
    PolyTimeFuncTuringReducible encA encγ encE encζ f h := by
  obtain ⟨f', rfl, hf'⟩ :=
    hfg (encodedBitGraph encB encδ g) (answersEncodedBits_encodedBitGraph _ _ g)
  exact PolyTimeOracleProgram.trans_language Dγ hf' (encodedBitGraph_polyTimeOracleProgram DB hgh)
/-- The function complexity class `FP^#P` (`FPWithSharpPOracle encIn encOut`). -/
@[expose] def FPWithSharpPOracle {α γ : Type} (encIn : α ↪ List Bool) (encOut : γ ↪ List Bool) :
    Set (α → γ) :=
  {h | ∃ (β : Type) (encβ : β ↪ List Bool) (f : β → ℕ), f ∈ SharpPClass encβ ∧
    PolyTimeOracleProgram encIn encOut (AnswersBits encβ f) (· = h)}
/-- Downward closure of `FP^#P` under `PolyTimeFuncTuringReducible`. -/
theorem FPWithSharpPOracle.of_funcTuringReducible {α γ β δ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    (Dγ : Decoder encγ) (DB : Decoder encB)
    {f : α → γ} {g : β → δ}
    (hfg : PolyTimeFuncTuringReducible encA encγ encB encδ f g)
    (hg : g ∈ FPWithSharpPOracle encB encδ) :
    f ∈ FPWithSharpPOracle encA encγ := by
  obtain ⟨ε, encε, h, hh, hprog⟩ := hg
  obtain ⟨f', rfl, hf'⟩ :=
    hfg (encodedBitGraph encB encδ g) (answersEncodedBits_encodedBitGraph _ _ g)
  exact ⟨ε, encε, h, hh,
    PolyTimeOracleProgram.trans_language Dγ hf' (encodedBitGraph_polyTimeOracleProgram DB hprog)⟩
/-- A function `g : β → δ` is `FP^#P`-hard when every function in `FP^#P` (with a decoder for its
output encoding) functionally Turing reduces to `g`. -/
@[expose] def FPWithSharpPHard {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Prop :=
  ∀ ⦃α γ : Type⦄ (encA : α ↪ List Bool) (encγ : γ ↪ List Bool) (_ : Decoder encγ) (f : α → γ),
    f ∈ FPWithSharpPOracle encA encγ → PolyTimeFuncTuringReducible encA encγ encB encδ f g
/-- A function `g : β → δ` is `FP^#P`-complete when `g ∈ FP^#P` and `g` is `FP^#P`-hard. -/
@[expose] def FPWithSharpPComplete {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Prop :=
  g ∈ FPWithSharpPOracle encB encδ ∧ FPWithSharpPHard encB encδ g
/-- Transfer `FP^#P`-hardness across a functional Turing reduction when `encB` has a decoder. -/
theorem FPWithSharpPHard.trans {β δ ε ζ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    {encE : ε ↪ List Bool} {encζ : ζ ↪ List Bool}
    (DB : Decoder encB) {g : β → δ} {h : ε → ζ}
    (hg : FPWithSharpPHard encB encδ g)
    (hgh : PolyTimeFuncTuringReducible encB encδ encE encζ g h) :
    FPWithSharpPHard encE encζ h := fun _ _ encA encγ Dγ f hf ↦
  (hg encA encγ Dγ f hf).trans Dγ DB hgh
/-- **`#SAT` is `FP^#P`-hard**: any `g` to which `SharpSAT` functionally Turing reduces is
`FP^#P`-hard. -/
theorem FPWithSharpPHard.of_sharpSAT_reducible {β δ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool} {g : β → δ}
    (hred : PolyTimeFuncTuringReducible encCNF sharpModEncNat encB encδ SharpSAT g) :
    FPWithSharpPHard encB encδ g := by
  classical
  intro α γ encA encγ Dγ f ⟨β₀, encβ₀, h, ⟨q, V, hV, hh⟩, hprog⟩
  let Q : List Bool × List Bool → Prop := fun p ↦ p.1 ∈ Set.range encβ₀
  let fSub : {p : List Bool × List Bool // Q p} → Bool := fun p ↦ V (p.property.choose, p.val.2)
  have hfSub : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id ∘ Subtype.val)
      encodeBool fSub :=
    computableInPolyTime_reencode_along hV (fun p : {p : List Bool × List Bool // Q p} ↦
      (p.property.choose, p.val.2))
      (fun ⟨⟨u, w⟩, hp⟩ ↦ by simp [encodeProdList_apply, hp.choose_spec]) (fun _ ↦ rfl)
  obtain ⟨Vraw, hVraw, hVraw_eq⟩ := hfSub.exists_total_bool_of_subtype
  let hraw : List Bool → ℕ := fun u ↦ (allBoolListsLe (q.eval u.length)).countP fun w ↦ Vraw (u, w)
  have hhraw : InSharpP (id : List Bool → List Bool) hraw := ⟨q, Vraw, hVraw, fun _ ↦ rfl⟩
  have hhraw_eq : ∀ b : β₀, hraw (encβ₀ b) = h b := fun b ↦ by
    rw [hh b]; dsimp only [hraw]
    refine List.countP_congr fun w _ ↦ ?_
    have hmem : Q (encβ₀ b, w) := ⟨b, rfl⟩
    rw [hVraw_eq (encβ₀ b, w) hmem]
    dsimp only [fSub]; rw [encβ₀.injective hmem.choose_spec]
  obtain ⟨r3, hr3, hpar⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hhraw
  let r : List Bool → CNFInstance := threeSATToCNF ∘ r3
  have hr : ComputableInPolyTime (id : List Bool → List Bool) encCNF r :=
    hr3.comp poly_threeSATToCNF
  let Dpair := Decoder.bits.pair Decoder.nat
  let A₀ : Set (List Bool) := {w | (SharpSAT (r (Dpair.decode w).1)).testBit (Dpair.decode w).2}
  have hAns₀ : AnswersBits encβ₀ h A₀ := fun b i ↦ by
    change (SharpSAT (r (Dpair.decode (encPair2 encβ₀ sharpModEncNat (b, i))).1)).testBit
      (Dpair.decode (encPair2 encβ₀ sharpModEncNat (b, i))).2 = true ↔ (h b).testBit i = true
    have henc : encPair2 encβ₀ sharpModEncNat (b, i) = encPair2 encBits sharpModEncNat (encβ₀ b, i)
      := rfl
    rw [henc, Dpair.decode_enc]; dsimp only [r, Function.comp_apply]
    rw [sharpSAT_threeSATToCNF, threeSATCount_eq_natCard, ← hpar (encβ₀ b), hhraw_eq b]
  obtain ⟨f', rfl, hf'⟩ := hprog A₀ hAns₀
  have hdecPair := Dpair.computableInPolyTime
  have hreq : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun w ↦ encPair2 encCNF (encPair2 encBool sharpModEncNat)
        (r (Dpair.decode w).1, (true, (Dpair.decode w).2))) :=
    (poly_encPair2_mk
      ((hdecPair.comp (poly_encPair2_fst encBits sharpModEncNat)).comp hr)
      (poly_encPair2_mk (computableInPolyTime_const _ encBool true)
        (hdecPair.comp (poly_encPair2_snd encBits sharpModEncNat)))).comp
      (computableInPolyTime_encode_raw (encPair2 encCNF (encPair2 encBool sharpModEncNat)))
  have hA₀ : PolyTimeOracleProgram encBits encBool (AnswersEncodedBits encCNF sharpModEncNat
    SharpSAT)
      (fun d ↦ ∀ w, d w = @decide (w ∈ A₀) (Classical.propDecidable _)) := by
    intro A hA
    have hq := ComputableInPolyTimeWithOracle.query_of_poly_bound (sharpModLanguageOracle A) _ hreq
      ⟨Polynomial.C 1, fun w ↦ by simp [sharpModLanguageOracle]⟩
    refine ⟨fun w ↦ @decide (w ∈ A₀) (Classical.propDecidable _), fun _ ↦ rfl,
      (hq.comp_poly_right computableInPolyTime_list_headD).of_eq fun w ↦ ?_⟩
    simp only [Function.comp_apply, sharpModLanguageOracle, List.headD_cons]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, @decide_eq_true_iff (w ∈ A₀) (Classical.propDecidable _),
      hA _ true _, ite_eq_left rfl, getD_encNat_eq_testBit]; rfl
  have hf_sat : PolyTimeFuncTuringReducible encA encγ encCNF sharpModEncNat f' SharpSAT :=
    PolyTimeOracleProgram.trans_language Dγ hf' hA₀
  exact hf_sat.trans Dγ cnfDecoder hred

end FPWithSharpP

end Complexity
end PaperLib
