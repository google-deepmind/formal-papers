module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Data.List.Sublists
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# The Longest Common Subsequence Problem and Its `NP`-Completeness

An instance of the *Longest Common Subsequence* (`LCS`) decision problem consists of a finite list
of strings `T₁, …, T_r` over `ℕ` together with a target length `ℓ`, asking whether there exists a
string `s` of length at least `ℓ` that is a subsequence (`List.Sublist`) of every `T_i` (Maier
1978; Bodlaender, Downey, Fellows, and Wareham 1995). Under standard Lean axioms, we formalize
`LCSInstance` and `LongestCommonSubsequence`, give a linear-scan subsequence test `isSubseqBool`,
and prove `NP`-membership and `NP`-completeness via a polynomial-time reduction from
`Computability.independentSetLanguage`.

## Main definitions

* `PaperLib.Complexity.LCSInstance`: an instance `(strings, targetLen)` of Longest Common
  Subsequence.
* `PaperLib.Complexity.encLCSInstance`: canonical binary encoding of `LCSInstance`.
* `PaperLib.Complexity.LongestCommonSubsequence`: the language of satisfiable `LCS` instances.
* `PaperLib.Complexity.subseqMatchedPrefix`, `PaperLib.Complexity.isSubseqBool`: greedy
  left-to-right Boolean test for `List.Sublist`.
* `PaperLib.Complexity.indepSetToLCS`: polynomial-time reduction from `independentSetLanguage` to
  `LongestCommonSubsequence`.

## Main results

* `PaperLib.Complexity.isSubseqBool_eq_true_iff`: `isSubseqBool s t = true ↔ s <+ t`.
* `PaperLib.Complexity.LongestCommonSubsequence_mem_NP`: `LongestCommonSubsequence ∈ InNP`.
* `PaperLib.Complexity.polyTimeReducible_IndependentSet_LCS`: `independentSetLanguage` reduces in
  polynomial time to `LongestCommonSubsequence`.
* `PaperLib.Complexity.LongestCommonSubsequence_npHard`,
  `PaperLib.Complexity.LongestCommonSubsequence_npComplete`: `LongestCommonSubsequence` is
  `NP`-complete (Maier 1978).

## References

* D. Maier, *The complexity of some problems on subsequences and supersequences*, Journal of the
  ACM 25(2):322–336, 1978, `doi:10.1145/322063.322075`.
* H. L. Bodlaender, R. G. Downey, M. R. Fellows, and H. T. Wareham, *The parameterized complexity
  of sequence alignment and consensus*, Theoretical Computer Science 147(1–2):31–54, 1995,
  `doi:10.1016/0304-3975(94)00251-D`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open _root_.Computability PaperLib.Computability
open scoped List

/-! ### Problem definition and binary encoding -/

/-- An instance of the *Longest Common Subsequence* decision problem: a finite list of strings
`strings` over alphabet `ℕ` and a target subsequence length `targetLen`. -/
@[ext]
structure LCSInstance where
  /-- The input strings `T₁, …, T_r`. -/
  strings : List (List ℕ)
  /-- The minimum length `ℓ` required of a common subsequence. -/
  targetLen : ℕ
  deriving DecidableEq

instance instInhabitedLCSInstance : Inhabited LCSInstance :=
  ⟨⟨[], 0⟩⟩

/-- Canonical binary embedding of natural numbers. -/
@[expose] def encNat : ℕ ↪ List Bool :=
  ⟨encodeBinaryNat, encodeBinaryNat_injective⟩

/-- Canonical binary embedding of lists of natural numbers. -/
@[expose] def encNatList : List ℕ ↪ List Bool :=
  ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩

/-- Binary encoding of a list of `ℕ`-strings. -/
abbrev encStringList : List (List ℕ) ↪ List Bool :=
  encList encNatList

/-- Canonical binary encoding of `LCSInstance` as `(strings, targetLen)`. -/
def encLCSInstance : LCSInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encStringList encNat (x.strings, x.targetLen), fun x y h ↦ by
    have h' := (encPair encStringList encNat).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encLCSInstance_apply (x : LCSInstance) :
    encLCSInstance x = encPair encStringList encNat (x.strings, x.targetLen) := by
  rfl

/-! ### Internal encoding combinators for framed string lists -/

private def frameDouble (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ [true, b]) ++ [false, false]

private def encodeFramedStringList (ss : List (List ℕ)) : List Bool :=
  ss.flatMap fun s ↦ frameDouble (encodeBinaryNatList s)

private theorem hasCslibEncoding_framedStrings :
    HasCslibEncoding encodeFramedStringList encStringList :=
  HasCslibEncoding.of_framedList fun _ ↦ rfl

private theorem length_frameDouble (w : List Bool) :
    (frameDouble w).length = 2 * w.length + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  simp [frameDouble, hfm]

private theorem frameDouble_props (w rest : List Bool) :
    let m := w.length
    let L := frameDouble w ++ rest
    L.length / 2 = m + 1 + rest.length / 2 ∧
      (∀ q < m, L.getD (2 * q) false = true ∧ L.getD (2 * q + 1) false = w.getD q false) ∧
      L.getD (2 * m) false = false ∧
      (∀ q, L.getD (2 * (m + 1 + q)) false = rest.getD (2 * q) false ∧
        L.getD (2 * (m + 1 + q) + 1) false = rest.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  have hfd : (frameDouble w).length = 2 * w.length + 2 := length_frameDouble w
  refine ⟨by rw [List.length_append, hfd]; omega, ?_, ?_, ?_⟩
  · intro q hq
    have hlt0 : 2 * q < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hlt1 : 2 * q + 1 < (w.flatMap fun b ↦ [true, b]).length := by rw [hfm]; omega
    have hget : ∀ (bs : List Bool) (j : ℕ), j < bs.length →
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j) false = true ∧
        (bs.flatMap fun b ↦ [true, b]).getD (2 * j + 1) false = bs.getD j false := by
      intro bs
      induction bs with
      | nil => intro _ hj; simp at hj
      | cons b bs ih =>
        intro j hj
        cases j with
        | zero => simp
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          simpa [List.flatMap_cons, show 2 * (j + 1) = 2 * j + 2 by omega,
            show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using ih j hj'
    simp only [frameDouble, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt0, List.getElem?_append_left hlt1]
    simpa [List.getD_eq_getElem?_getD] using hget w q hq
  · rw [frameDouble, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hfm]), hfm, Nat.sub_self]
    simp
  · intro q
    have h0 : (frameDouble w).length ≤ 2 * (w.length + 1 + q) := by rw [hfd]; omega
    have h1 : (frameDouble w).length ≤ 2 * (w.length + 1 + q) + 1 := by rw [hfd]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h0,
      List.getElem?_append_right h1, hfd]
    rw [show 2 * (w.length + 1 + q) - (2 * w.length + 2) = 2 * q by omega,
      show 2 * (w.length + 1 + q) + 1 - (2 * w.length + 2) = 2 * q + 1 by omega]
    exact ⟨rfl, rfl⟩

private theorem list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private theorem rawDelimCount_framedStrings (ss : List (List ℕ)) :
    rawDelimCount (encodeFramedStringList ss) ((encodeFramedStringList ss).length / 2) =
      ss.length := by
  induction ss with
  | nil => simp [encodeFramedStringList, rawDelimCount]
  | cons s ss ih =>
    have hcons : encodeFramedStringList (s :: ss) =
        frameDouble (encodeBinaryNatList s) ++ encodeFramedStringList ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDouble_props (encodeBinaryNatList s) (encodeFramedStringList ss)
    set m := (encodeBinaryNatList s).length
    set L := encodeFramedStringList (s :: ss)
    have hpre : ((List.range m).filter fun q ↦ !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [hcons, (hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q ↦ !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl
    have hpost : (((List.range ((encodeFramedStringList ss).length / 2)).map (m + 1 + ·)).filter
        fun q ↦ !(L.getD (2 * q) false)).length = ss.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ ↦ by rw [Function.comp_apply, hcons, (hrest q).1]
    simp only [rawDelimCount]
    rw [show L.length / 2 = m + 1 + (encodeFramedStringList ss).length / 2 from hcons ▸ hdiv,
      list_range_add_eq (m + 1), List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]
    omega

private theorem rawExtractBits_framedStrings (ss : List (List ℕ)) (k : ℕ) :
    rawExtractBits (encodeFramedStringList ss) k = encodeBinaryNatList (ss.getD k []) := by
  induction ss generalizing k with
  | nil => simp [encodeFramedStringList, rawExtractBits, encodeBinaryNatList_def]
  | cons s ss ih =>
    have hcons : encodeFramedStringList (s :: ss) =
        frameDouble (encodeBinaryNatList s) ++ encodeFramedStringList ss := rfl
    obtain ⟨hdiv, hbit, hdel, hrest⟩ :=
      frameDouble_props (encodeBinaryNatList s) (encodeFramedStringList ss)
    set m := (encodeBinaryNatList s).length
    set L := encodeFramedStringList (s :: ss)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp ↦ by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      rw [hcons, (hbit q (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeFramedStringList ss) q := fun q ↦ by
      simp only [rawDelimCount]
      rw [list_range_add_eq (m + 1), List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h1 : ((List.range m).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 :=
        hdc_pre m le_rfl
      have h2 : ([m].filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hcons, hdel]; rfl
      have h3 : (((List.range q).map (m + 1 + ·)).filter fun r ↦ !(L.getD (2 * r) false)).length =
          ((List.range q).filter
            fun r ↦ !((encodeFramedStringList ss).getD (2 * r) false)).length := by
        rw [List.filter_map, List.length_map]
        exact congrArg List.length
          (List.filter_congr fun r _ ↦ by rw [Function.comp_apply, hcons, (hrest r).1])
      rw [h1, h2, h3]
    simp only [rawExtractBits]
    rw [show L.length / 2 = m + 1 + (encodeFramedStringList ss).length / 2 from hcons ▸ hdiv,
      list_range_add_eq (m + 1), List.range_succ, List.flatMap_append, List.flatMap_append]
    have hmid : ([m].flatMap fun p ↦
        if L.getD (2 * p) false && decide (rawDelimCount L p = k) then [L.getD (2 * p + 1) false]
        else []) = [] := by
      rw [List.flatMap_cons, List.flatMap_nil, hcons, hdel]; rfl
    rw [hmid, List.append_nil]
    cases k with
    | zero =>
      have hpost_nil :
          ((List.range ((encodeFramedStringList ss).length / 2)).map (m + 1 + ·)).flatMap
            (fun p ↦ if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
              [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
        rw [hdc_post q]; simp
      rw [hpost_nil, List.append_nil]
      have hpre_eq : (List.range m).flatMap (fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNatList s := by
        have hfm : (List.range m).flatMap (fun p ↦ [(encodeBinaryNatList s).getD p false]) =
            encodeBinaryNatList s := by
          refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
          · simp [List.length_flatMap, List.map_const', m]
          · have him : i < m := by simpa [List.length_flatMap, List.map_const'] using hi₁
            have hget := getD_flatMap_const (f := fun p ↦ [(encodeBinaryNatList s).getD p false])
              (m := 1) (fun _ ↦ rfl) (List.range m) false (k := i) (j := 0) (by simpa using him)
              (by decide)
            rw [Nat.mul_one, Nat.add_zero, List.getElem_range, List.getD_cons_zero,
              List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hget
            exact hget
        rw [← hfm]
        refine List.flatMap_congr fun p hp ↦ ?_
        have hpm : p < m := List.mem_range.mp hp
        rw [hdc_pre p hpm.le, hcons, (hbit p hpm).1, (hbit p hpm).2]; simp
      simpa using hpre_eq
    | succ k =>
      have hpre_nil : (List.range m).flatMap (fun p ↦
          if L.getD (2 * p) false && decide (rawDelimCount L p = k + 1) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [hdc_pre p (List.mem_range.mp hp).le]; simp
      rw [hpre_nil, List.nil_append, List.flatMap_map]
      have hpost_eq : (List.range ((encodeFramedStringList ss).length / 2)).flatMap
          (fun q ↦ if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k + 1)
            then [L.getD (2 * (m + 1 + q) + 1) false] else []) =
          rawExtractBits (encodeFramedStringList ss) k := by
        rw [rawExtractBits_def]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdc_post q, hcons, (hrest q).1, (hrest q).2]
        have heq : decide (1 + rawDelimCount (encodeFramedStringList ss) q = k + 1) =
            decide (rawDelimCount (encodeFramedStringList ss) q = k) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        rw [heq]
      simpa only [Function.comp_apply, List.getD_cons_succ] using hpost_eq.trans (ih k)

private theorem computableInPolyTime_frameDouble :
    ComputableInPolyTime (id : List Bool → List Bool) id frameDouble := by
  let hbody : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    polyTime_list_cons (computableInPolyTime_const _ encodeBool true)
      (polyTime_list_cons
        (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
        (computableInPolyTime_const _ id []))
  have hbuild := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hbody
  refine (polyTime_list_append hbuild (computableInPolyTime_const _ id [false, false])).of_eq
    fun w ↦ ?_
  have hflat : (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := by
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg ([true, b] ++ ·) ih
  simp only [frameDouble, id_eq, hflat]

private theorem computableInPolyTime_length_stringList :
    ComputableInPolyTime encStringList unaryUnit (fun ss : List (List ℕ) ↦ ss.length) := by
  have hhalf : ComputableInPolyTime encodeFramedStringList unaryUnit
      (fun ss : List (List ℕ) ↦ (encodeFramedStringList ss).length / 2) :=
    polyTime_div (computableInPolyTime_length encodeFramedStringList)
      (computableInPolyTime_const _ unaryUnit 2)
  have hraw := ((computableInPolyTime_encode_raw encodeFramedStringList).prodMk hhalf).comp
    computableInPolyTime_rawDelimCount
  exact hasCslibEncoding_framedStrings.of_cslib.comp
    (hraw.of_eq fun ss ↦ rawDelimCount_framedStrings ss)

private theorem computableInPolyTime_getD_stringList :
    ComputableInPolyTime (encodeProdList encStringList unaryUnit) encodeBinaryNatList
      (fun p : List (List ℕ) × ℕ ↦ p.1.getD p.2 []) := by
  have hto : ComputableInPolyTime (encodeProdList encStringList unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List (List ℕ) × ℕ ↦ (encodeFramedStringList p.1, p.2)) :=
    ((computableInPolyTime_fst encStringList unaryUnit).comp
      (hasCslibEncoding_framedStrings.of_cslib.comp
        (computableInPolyTime_encode_raw encodeFramedStringList))).prodMk
      (computableInPolyTime_snd encStringList unaryUnit)
  exact computableInPolyTime_of_raw (hto.comp computableInPolyTime_rawExtractBits)
    fun p ↦ rawExtractBits_framedStrings p.1 p.2

private theorem computableInPolyTime_build_stringList {γ αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} {bound : γ → ℕ} {item : γ × ℕ → List ℕ}
    (hb : ComputableInPolyTime ea unaryUnit bound)
    (hi : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNatList item) :
    ComputableInPolyTime ea encStringList
      (fun x ↦ (List.range (bound x)).map fun i ↦ item (x, i)) := by
  have hchunk : ComputableInPolyTime (encodeProdList ea unaryUnit) id
      (fun p : γ × ℕ ↦ frameDouble (encodeBinaryNatList (item p))) :=
    (hi.comp computableInPolyTime_encodeBinaryNatList_raw).comp computableInPolyTime_frameDouble
  have hframed : ComputableInPolyTime ea encodeFramedStringList
      (fun x ↦ (List.range (bound x)).map fun i ↦ item (x, i)) :=
    computableInPolyTime_of_raw (hb.build_flatMap_bool hchunk) fun x ↦ by
      simp [encodeFramedStringList, List.flatMap_map]
  exact hframed.comp hasCslibEncoding_framedStrings.to_cslib

private theorem computableInPolyTime_unary_to_binNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.2 + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n

/-- Projecting `LCSInstance.strings` is computable in polynomial time. -/
theorem computableInPolyTime_lcs_strings {γ αΓ : Type} {encIn : γ → List αΓ}
    {f : γ → LCSInstance} (hf : ComputableInPolyTime encIn encLCSInstance f) :
    ComputableInPolyTime encIn encStringList (fun a ↦ (f a).strings) := by
  have hpair : ComputableInPolyTime encLCSInstance (encPair encStringList encNat)
      (fun x : LCSInstance ↦ (x.strings, x.targetLen)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encLCSInstance) fun _ ↦ rfl
  have hbridge : HasCslibEncoding (encodeProdList encStringList encNat)
      (encPair encStringList encNat) := inferInstance
  exact ((hf.comp hpair).comp hbridge.of_cslib).comp (computableInPolyTime_fst encStringList encNat)

/-- Projecting `LCSInstance.targetLen` is computable in polynomial time. -/
theorem computableInPolyTime_lcs_targetLen {γ αΓ : Type} {encIn : γ → List αΓ}
    {f : γ → LCSInstance} (hf : ComputableInPolyTime encIn encLCSInstance f) :
    ComputableInPolyTime encIn encNat (fun a ↦ (f a).targetLen) := by
  have hpair : ComputableInPolyTime encLCSInstance (encPair encStringList encNat)
      (fun x : LCSInstance ↦ (x.strings, x.targetLen)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encLCSInstance) fun _ ↦ rfl
  have hbridge : HasCslibEncoding (encodeProdList encStringList encNat)
      (encPair encStringList encNat) := inferInstance
  exact ((hf.comp hpair).comp hbridge.of_cslib).comp (computableInPolyTime_snd encStringList encNat)

/-- Constructing an `LCSInstance` is computable in polynomial time. -/
theorem computableInPolyTime_lcs_mk {γ αΓ : Type} {encIn : γ → List αΓ}
    {s : γ → List (List ℕ)} {t : γ → ℕ}
    (hs : ComputableInPolyTime encIn encStringList s)
    (ht : ComputableInPolyTime encIn encNat t) :
    ComputableInPolyTime encIn encLCSInstance (fun a ↦ (⟨s a, t a⟩ : LCSInstance)) := by
  have hbridge : HasCslibEncoding (encodeProdList encStringList encNat)
      (encPair encStringList encNat) := inferInstance
  exact computableInPolyTime_of_encode_eq ((hs.prodMk ht).comp hbridge.to_cslib) fun _ ↦ rfl

/-- **The Longest Common Subsequence problem**: instances `(strings, targetLen)` admitting a string
`s` of length at least `targetLen` that is a subsequence of every `t ∈ strings`. -/
def LongestCommonSubsequence : Set LCSInstance :=
  {x | ∃ s : List ℕ, x.targetLen ≤ s.length ∧ ∀ t ∈ x.strings, s <+ t}

/-- Membership characterization for `LongestCommonSubsequence`. -/
theorem mem_LongestCommonSubsequence_iff {x : LCSInstance} :
    x ∈ LongestCommonSubsequence ↔
      ∃ s : List ℕ, x.targetLen ≤ s.length ∧ ∀ t ∈ x.strings, s <+ t :=
  Iff.rfl

/-! ### Greedy polynomial-time subsequence test -/

private def stepSubseqMatch (s : List ℕ) (m c : ℕ) : ℕ :=
  if decide (m < s.length) && (s.getD m 0 == c) then m + 1 else m

/-- Length of the longest prefix of `s` matched greedily left-to-right in `t`. -/
def subseqMatchedPrefix (s t : List ℕ) : ℕ :=
  t.foldl (stepSubseqMatch s) 0

/-- Executable Boolean test checking whether `s` is a subsequence (`List.Sublist`) of `t`. -/
def isSubseqBool (s t : List ℕ) : Bool :=
  decide (subseqMatchedPrefix s t = s.length)

private theorem foldl_stepSubseqMatch_eq_iff (s t : List ℕ) {m : ℕ} (hm : m ≤ s.length) :
    t.foldl (stepSubseqMatch s) m = s.length ↔ s.drop m <+ t := by
  induction t generalizing m with
  | nil =>
    simp only [List.foldl_nil, List.sublist_nil, List.drop_eq_nil_iff]
    omega
  | cons c ts ih =>
    simp only [List.foldl_cons, stepSubseqMatch]
    by_cases hlt : m < s.length
    · have hdrop : s.drop m = s[m] :: s.drop (m + 1) := List.drop_eq_getElem_cons hlt
      have hget : s.getD m 0 = s[m] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      by_cases heq : s[m] = c
      · subst heq
        simp only [decide_eq_true hlt, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [ih (by omega), hdrop, List.cons_sublist_cons]
      · simp only [decide_eq_true hlt, beq_false_of_ne heq, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, ih hm]
        rw [hdrop]
        exact ⟨fun h ↦ h.cons _, fun h ↦ h.of_cons_of_ne heq⟩
    · have hmeq : m = s.length := by omega
      subst hmeq
      simp only [lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        ih le_rfl, List.drop_length, List.nil_sublist]

/-- **`isSubseqBool` decides `List.Sublist`**. -/
theorem isSubseqBool_eq_true_iff (s t : List ℕ) : isSubseqBool s t = true ↔ s <+ t := by
  unfold isSubseqBool subseqMatchedPrefix
  rw [decide_eq_true_eq]
  simpa using foldl_stepSubseqMatch_eq_iff s t (Nat.zero_le s.length)

private def subseqStepBits (p : ((List ℕ × List ℕ) × ℕ) × List Bool) : List Bool :=
  let s := p.1.1.1
  let t := p.1.1.2
  let j := p.1.2
  let m := p.2.length
  if decide (m < s.length) && decide (s.getD m 0 = t.getD j 0) then true :: p.2 else p.2

private theorem length_iterUnary_subseqStepBits (s t : List ℕ) (k : ℕ) (hk : k ≤ t.length) :
    (iterUnary subseqStepBits (fun _ ↦ []) (s, t) k).length =
      (t.take k).foldl (stepSubseqMatch s) 0 := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    have hlt : k < t.length := hk
    rw [iterUnary_succ, List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← ih hlt.le]
    simp only [subseqStepBits, stepSubseqMatch, List.getD_eq_getElem _ _ hlt, beq_eq_decide]
    split_ifs <;> simp

private theorem length_iterUnary_subseqStepBits_le (p : List ℕ × List ℕ) (k : ℕ) :
    (iterUnary subseqStepBits (fun _ ↦ []) p k).length ≤ k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ]
    simp only [subseqStepBits]
    split_ifs
    · simp only [List.length_cons]; omega
    · omega

/-- `subseqMatchedPrefix` is computable in polynomial time with unary output. -/
theorem computableInPolyTime_subseqMatchedPrefix :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList) unaryUnit
      (fun p : List ℕ × List ℕ ↦ subseqMatchedPrefix p.1 p.2) := by
  let eP := encodeProdList encodeBinaryNatList encodeBinaryNatList
  let eIdx := encodeProdList eP unaryUnit
  let eState := encodeProdList eIdx (id : List Bool → List Bool)
  have hst := computableInPolyTime_fst eIdx (id : List Bool → List Bool)
  have hacc := computableInPolyTime_snd eIdx (id : List Bool → List Bool)
  have hp := hst.comp (computableInPolyTime_fst eP unaryUnit)
  have hj := hst.comp (computableInPolyTime_snd eP unaryUnit)
  have hs := hp.comp (computableInPolyTime_fst encodeBinaryNatList encodeBinaryNatList)
  have ht := hp.comp (computableInPolyTime_snd encodeBinaryNatList encodeBinaryNatList)
  have hm := hacc.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hslen := hs.comp computableInPolyTime_length_binNatList
  have hcond : ComputableInPolyTime eState encodeBool
      (fun p : ((List ℕ × List ℕ) × ℕ) × List Bool ↦
        decide (p.2.length < p.1.1.1.length) &&
          decide (p.1.1.1.getD p.2.length 0 = p.1.1.2.getD p.1.2 0)) :=
    (polyTime_lt hm hslen).and
      ((((hs.prodMk hm).comp computableInPolyTime_getD_binNatList).prodMk
        ((ht.prodMk hj).comp computableInPolyTime_getD_binNatList)).comp
        computableInPolyTime_eq_binNat)
  have hstep : ComputableInPolyTime eState (id : List Bool → List Bool) subseqStepBits :=
    ComputableInPolyTime.ite hcond
      (polyTime_list_cons (computableInPolyTime_const eState encodeBool true) hacc) hacc
  have htlen : ComputableInPolyTime eP unaryUnit (fun p : List ℕ × List ℕ ↦ p.2.length) :=
    (computableInPolyTime_snd encodeBinaryNatList encodeBinaryNatList).comp
      computableInPolyTime_length_binNatList
  have hiter := htlen.iterate_unary (computableInPolyTime_const eP id []) hstep Polynomial.X
    fun p j hj ↦ by
      have h1 := length_iterUnary_subseqStepBits_le p j
      have h2 : p.2.length ≤ (encodeBinaryNatList p.2).length := by
        rw [← rawDelimCount_encodeBinaryNatList_length p.2, rawDelimCount]
        exact (List.length_filter_le _ _).trans (by simp; omega)
      have h3 : (encodeBinaryNatList p.2).length ≤ (eP p).length := by
        simp [eP, length_encodeProdList]
      simp only [Polynomial.eval_X]
      omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨s, t⟩ ↦ by
    simp only [Function.comp_apply, id_eq, length_iterUnary_subseqStepBits s t t.length le_rfl,
      List.take_length, subseqMatchedPrefix]

/-- `isSubseqBool` is computable in polynomial time. -/
theorem computableInPolyTime_isSubseqBool {γ αΓ : Type} {encIn : γ → List αΓ}
    {s t : γ → List ℕ}
    (hs : ComputableInPolyTime encIn encodeBinaryNatList s)
    (ht : ComputableInPolyTime encIn encodeBinaryNatList t) :
    ComputableInPolyTime encIn encodeBool (fun a ↦ isSubseqBool (s a) (t a)) :=
  polyTime_eq ((hs.prodMk ht).comp computableInPolyTime_subseqMatchedPrefix)
    (hs.comp computableInPolyTime_length_binNatList)

/-! ### Membership in `NP` -/

private theorem length_encodeBinaryNatList_sublist {s t : List ℕ} (h : s <+ t) :
    (encodeBinaryNatList s).length ≤ (encodeBinaryNatList t).length := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    omega
  | cons_cons a _ ih =>
    rw [encodeBinaryNatList_cons, encodeBinaryNatList_cons, List.length_append, List.length_append,
      List.length_append, List.length_append]
    omega

private theorem length_le_encPair_left {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (e₁ p.1).length ≤ (encPair e₁ e₂ p).length := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  simp only [encPair_apply, frameBits, List.length_append, hfm, List.length_singleton]
  omega

private theorem length_head_le_encStringList (t₀ : List ℕ) (rest : List (List ℕ)) :
    (encodeBinaryNatList t₀).length ≤ (encStringList (t₀ :: rest)).length := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ _ ih => simp; omega
  simp only [encStringList, encList_cons, frameBits, encNatList, Function.Embedding.coeFn_mk,
    List.length_append, hfm, List.length_singleton]
  omega

/-- **`LongestCommonSubsequence ∈ InNP`**. -/
theorem LongestCommonSubsequence_mem_NP : InNP encLCSInstance LongestCommonSubsequence := by
  let V : LCSInstance × List Bool → Bool := fun p ↦
    let s := decodeBinaryNatList p.2
    decide (p.1.strings.length = 0) ||
      (decide (p.1.targetLen ≤ s.length) &&
        (List.range p.1.strings.length).all fun i ↦ isSubseqBool s (p.1.strings.getD i []))
  refine inNP_iff.mpr ⟨Polynomial.X, V, ?_, fun x ↦ ?_⟩
  · let eP := encodeProdList encLCSInstance (id : List Bool → List Bool)
    have hx := computableInPolyTime_fst encLCSInstance (id : List Bool → List Bool)
    have hw := computableInPolyTime_snd encLCSInstance (id : List Bool → List Bool)
    have hs := hw.comp computableInPolyTime_decodeBinaryNatList
    have hstrs := computableInPolyTime_lcs_strings hx
    have htgt := computableInPolyTime_lcs_targetLen hx
    have hlenStrs := hstrs.comp computableInPolyTime_length_stringList
    have hemp := polyTime_eq hlenStrs (computableInPolyTime_const eP unaryUnit 0)
    have hslenBin := (hs.comp computableInPolyTime_length_binNatList).comp
      computableInPolyTime_unary_to_binNat
    have hle := (htgt.prodMk hslenBin).comp computableInPolyTime_le_binNat
    have hinner : ComputableInPolyTime (encodeProdList eP unaryUnit) encodeBool
        (fun q : (LCSInstance × List Bool) × ℕ ↦
          isSubseqBool (decodeBinaryNatList q.1.2) (q.1.1.strings.getD q.2 [])) :=
      computableInPolyTime_isSubseqBool
        ((computableInPolyTime_fst eP unaryUnit).comp hs)
        ((((computableInPolyTime_fst eP unaryUnit).comp hstrs).prodMk
          (computableInPolyTime_snd eP unaryUnit)).comp computableInPolyTime_getD_stringList)
    exact hemp.or (hle.and (hlenStrs.forall_lt hinner))
  · constructor
    · rintro ⟨s, hlen, hall⟩
      rcases hx : x.strings with _ | ⟨t₀, rest⟩
      · refine ⟨[], by simp, ?_⟩
        simp [V, hx]
      · refine ⟨encodeBinaryNatList s, ?_, ?_⟩
        · simp only [Polynomial.eval_X]
          have hsub₀ : s <+ t₀ := hall t₀ (hx ▸ List.mem_cons_self)
          exact (length_encodeBinaryNatList_sublist hsub₀).trans
            ((length_head_le_encStringList t₀ rest).trans
              (hx ▸ length_le_encPair_left encStringList encNat (x.strings, x.targetLen)))
        · simp only [V, decodeBinaryNatList_encodeBinaryNatList, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, List.all_eq_true, List.mem_range, isSubseqBool_eq_true_iff]
          refine Or.inr ⟨hlen, fun i hi ↦ ?_⟩
          rw [List.getD_eq_getElem _ _ hi]
          exact hall _ (List.getElem_mem hi)
    · rintro ⟨w, -, hV⟩
      simp only [V, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, isSubseqBool_eq_true_iff] at hV
      rcases hV with hemp | ⟨hlen, hall⟩
      · refine ⟨List.replicate x.targetLen 0, by simp, fun t ht ↦ ?_⟩
        rw [List.length_eq_zero_iff.mp hemp] at ht
        simp at ht
      · refine ⟨decodeBinaryNatList w, hlen, fun t ht ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        have hsub := hall i hi
        rwa [List.getD_eq_getElem _ _ hi] at hsub

/-! ### `NP`-hardness and `NP`-completeness via `independentSetLanguage` -/

private theorem sublist_filter_of_forall {l s : List ℕ} (hs : s <+ l) (p : ℕ → Bool)
    (hp : ∀ x ∈ s, p x = true) : s <+ l.filter p := by
  induction hs with
  | slnil => simp
  | cons a _ ih =>
    rw [List.filter_cons]
    split_ifs
    · exact (ih hp).cons a
    · exact ih hp
  | cons_cons a _ ih =>
    have ha : p a = true := hp a List.mem_cons_self
    simp only [List.filter_cons, ha, ↓reduceIte]
    exact (ih fun x hx ↦ hp x (List.mem_cons_of_mem a hx)).cons_cons a

/-- String for an edge `(i, j)` (`i < j < n`): `(V \ {i}) ++ (V \ {j})`, which contains every
strictly increasing vertex sequence except those containing both `i` and `j`. -/
private def edgeForbidString (n i j : ℕ) : List ℕ :=
  ((List.range n).filter fun v ↦ v != i) ++ ((List.range n).filter fun v ↦ v != j)

private theorem sublist_edgeForbidString_iff {n i j : ℕ} (hij : i < j) {s : List ℕ}
    (hs : s <+ List.range n) :
    s <+ edgeForbidString n i j ↔ ¬(i ∈ s ∧ j ∈ s) := by
  unfold edgeForbidString
  constructor
  · intro hsub ⟨hi, hj⟩
    have hpair : s.Pairwise (· < ·) := List.pairwise_lt_range.sublist hs
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨b, hb, hjb⟩ := List.getElem_of_mem hj
    have hab : a < b := by
      rcases lt_or_ge a b with hlt | hge
      · exact hlt
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := List.pairwise_iff_getElem.1 hpair b a hb ha hgt
          omega
    have h2 : [s[a], s[b]] <+ s := by
      have hsplit : List.take (a + 1) s ++ List.drop (a + 1) s = s := List.take_append_drop _ _
      have h1 : [s[a]] <+ s.take (a + 1) := by
        rw [List.take_succ_eq_append_getElem ha]
        exact List.sublist_append_right _ _
      have h2' : [s[b]] <+ s.drop (a + 1) := by
        rw [List.singleton_sublist]
        have : s[b] = (s.drop (a + 1))[b - (a + 1)]'(by simp; omega) := by
          simp [Nat.add_sub_of_le hab]
        rw [this]
        exact List.getElem_mem _
      have hcomb_sub : [s[a], s[b]] <+ List.take (a + 1) s ++ List.drop (a + 1) s :=
        h1.append h2'
      rwa [hsplit] at hcomb_sub
    rw [hjb] at h2
    have hcomb := h2.trans hsub
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := List.sublist_append_iff.1 hcomb
    rcases u₁ with _ | ⟨x, _ | ⟨y, u₁'⟩⟩
    · simp only [List.nil_append] at hu
      subst hu
      have hj_mem : j ∈ (List.range n).filter (fun v ↦ v != j) := hu₂.subset (by simp)
      simp at hj_mem
    · simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, _⟩ := hu
      have hi_mem : s[a] ∈ (List.range n).filter (fun v ↦ v != s[a]) := hu₁.subset (by simp)
      simp at hi_mem
    · simp only [List.cons_append, List.cons.injEq] at hu
      obtain ⟨rfl, _⟩ := hu
      have hi_mem : s[a] ∈ (List.range n).filter (fun v ↦ v != s[a]) := hu₁.subset (by simp)
      simp at hi_mem
  · intro hnot
    by_cases hi : i ∈ s
    · have hj : j ∉ s := fun hj ↦ hnot ⟨hi, hj⟩
      have hsub : s <+ (List.range n).filter (fun v ↦ v != j) :=
        sublist_filter_of_forall hs _ fun v hv ↦ bne_iff_ne.2 fun h ↦ hj (h ▸ hv)
      exact hsub.trans (List.sublist_append_right _ _)
    · have hsub : s <+ (List.range n).filter (fun v ↦ v != i) :=
        sublist_filter_of_forall hs _ fun v hv ↦ bne_iff_ne.2 fun h ↦ hi (h ▸ hv)
      exact hsub.trans (List.sublist_append_left _ _)

private noncomputable def indepSetStringAt (G : SimpleGraph.FinGraph) (idx : ℕ) : List ℕ :=
  let n := G.1
  if idx = 0 then List.range n
  else
    let e := idx - 1
    let i := e / n
    let j := e % n
    if decide (i < j) && (SimpleGraph.encodeFinGraph G).getD e false then
      edgeForbidString n i j
    else List.range n

private noncomputable def indepSetStrings (G : SimpleGraph.FinGraph) : List (List ℕ) :=
  (List.range (1 + G.1 * G.1)).map (indepSetStringAt G)

/-- **Polynomial-time reduction from `independentSetLanguage` to `LongestCommonSubsequence`**. -/
noncomputable def indepSetToLCS (x : IndependentSetInstance) : LCSInstance :=
  if decide (x.2 ≤ x.1.1) then ⟨indepSetStrings x.1, x.2⟩ else ⟨[[0], [1]], 1⟩

private theorem noLCSInstance_notMem :
    (⟨[[0], [1]], 1⟩ : LCSInstance) ∉ LongestCommonSubsequence := by
  rintro ⟨s, hlen, hall⟩
  have h0 : s <+ [0] := hall [0] (by simp)
  have h1 : s <+ [1] := hall [1] (by simp)
  rcases List.sublist_singleton.1 h0 with rfl | rfl
  · simp at hlen
  · have : (0 : ℕ) ∈ ([1] : List ℕ) := h1.subset (by simp)
    simp at this

private theorem encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

/-- Correctness of `indepSetToLCS`. -/
theorem indepSetToLCS_mem_iff (x : IndependentSetInstance) :
    indepSetToLCS x ∈ LongestCommonSubsequence ↔ x ∈ independentSetLanguage := by
  classical
  rcases x with ⟨⟨n, G⟩, k⟩
  unfold indepSetToLCS
  by_cases hkn : k ≤ n
  · simp only [decide_eq_true hkn, ↓reduceIte, mem_LongestCommonSubsequence_iff,
      mem_independentSetLanguage_iff]
    constructor
    · rintro ⟨s, hslen, hall⟩
      have hs0 : s <+ List.range n := hall (List.range n) <| by
        refine List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), ?_⟩
        simp [indepSetStringAt]
      let s' := s.take k
      have hs'_sub : s' <+ s := List.take_sublist k s
      have hs'_len : s'.length = k := List.length_take_of_le hslen
      have hs'_range : s' <+ List.range n := hs'_sub.trans hs0
      have hs'_nodup : s'.Nodup := List.nodup_range.sublist hs'_range
      let T : Finset (Fin n) := Finset.univ.filter fun v ↦ v.val ∈ s'
      have hcardT : T.card = k := by
        have hbij : T.card = s'.toFinset.card := by
          refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_) (fun u _ v _ h ↦ Fin.ext h)
            (fun a ha ↦ ?_)
          · exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
          · have ha_lt : a < n := List.mem_range.mp (hs'_range.subset (List.mem_toFinset.mp ha))
            exact ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp ha⟩,
              rfl⟩
        rw [hbij, List.toFinset_card_of_nodup hs'_nodup, hs'_len]
      refine ⟨T, ?_, hcardT⟩
      intro u hu v hv huv hadj
      have hu_mem : u.val ∈ s' := (Finset.mem_filter.mp hu).2
      have hv_mem : v.val ∈ s' := (Finset.mem_filter.mp hv).2
      have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u.val * n + v.val) false = true := by
          rw [encodeFinGraph_getD_entry ⟨n, G⟩ u v]
          simpa using hadj
        have he_lt : u.val * n + v.val < n * n := by nlinarith [u.isLt, v.isLt]
        have hmem_e : edgeForbidString n u.val v.val ∈ indepSetStrings ⟨n, G⟩ := by
          refine List.mem_map.mpr ⟨u.val * n + v.val + 1, List.mem_range.mpr (by dsimp only; omega),
            ?_⟩
          have hdiv : (u.val * n + v.val) / n = u.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt v.isLt, Nat.zero_add]
          have hmod : (u.val * n + v.val) % n = v.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
          simp only [indepSetStringAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hdiv, hmod, decide_eq_true hlt, hbit, Bool.and_self]
        exact (sublist_edgeForbidString_iff hlt hs'_range).1 (hs'_sub.trans (hall _ hmem_e))
          ⟨hu_mem, hv_mem⟩
      · have hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (v.val * n + u.val) false = true := by
          rw [encodeFinGraph_getD_entry ⟨n, G⟩ v u]
          simpa using hadj.symm
        have he_lt : v.val * n + u.val < n * n := by nlinarith [u.isLt, v.isLt]
        have hmem_e : edgeForbidString n v.val u.val ∈ indepSetStrings ⟨n, G⟩ := by
          refine List.mem_map.mpr ⟨v.val * n + u.val + 1, List.mem_range.mpr (by dsimp only; omega),
            ?_⟩
          have hdiv : (v.val * n + u.val) / n = v.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt u.isLt, Nat.zero_add]
          have hmod : (v.val * n + u.val) % n = u.val := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
          simp only [indepSetStringAt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hdiv, hmod, decide_eq_true hgt, hbit, Bool.and_self]
        exact (sublist_edgeForbidString_iff hgt hs'_range).1 (hs'_sub.trans (hall _ hmem_e))
          ⟨hv_mem, hu_mem⟩
    · rintro ⟨T, hIndep⟩
      let s : List ℕ :=
        (List.range n).filter fun i ↦ if h : i < n then decide (⟨i, h⟩ ∈ T) else false
      have hs_sub : s <+ List.range n := List.filter_sublist
      have hs_nodup : s.Nodup := List.nodup_range.sublist hs_sub
      have hs_len : s.length = k := by
        rw [← List.toFinset_card_of_nodup hs_nodup, ← hIndep.card_eq]
        refine Finset.card_bij (fun a ha ↦ ⟨a, List.mem_range.mp (hs_sub.subset
          (List.mem_toFinset.mp ha))⟩) (fun a ha ↦ ?_) (fun a _ b _ h ↦ congrArg Fin.val h)
          (fun v hv ↦ ?_)
        · have ha' := List.mem_filter.mp (List.mem_toFinset.mp ha)
          have halt : a < n := List.mem_range.mp ha'.1
          simpa [halt] using ha'.2
        · refine ⟨v.val, List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, ?_⟩), rfl⟩
          simp [v.isLt, hv]
      refine ⟨s, hs_len.ge, fun t ht ↦ ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp ht
      have hidx_lt : idx < 1 + n * n := List.mem_range.mp hidx
      unfold indepSetStringAt
      by_cases h0 : idx = 0
      · simp [h0, hs_sub]
      · simp only [h0, ↓reduceIte]
        by_cases hcond :
            (decide ((idx - 1) / n < (idx - 1) % n) &&
              (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (idx - 1) false) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          set e := idx - 1
          have he_lt : e < n * n := by omega
          have hn_pos : 0 < n := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · simp at he_lt
            · exact hp
          have hi_lt : e / n < n := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using he_lt)
          have hj_lt : e % n < n := Nat.mod_lt e hn_pos
          rw [sublist_edgeForbidString_iff hcond.1 hs_sub]
          rintro ⟨hi_s, hj_s⟩
          have hiT : ⟨e / n, hi_lt⟩ ∈ T := by
            simpa [s, hi_lt] using (List.mem_filter.mp hi_s).2
          have hjT : ⟨e % n, hj_lt⟩ ∈ T := by
            simpa [s, hj_lt] using (List.mem_filter.mp hj_s).2
          have hbit := encodeFinGraph_getD_entry ⟨n, G⟩ ⟨e / n, hi_lt⟩ ⟨e % n, hj_lt⟩
          have heq_e : e / n * n + e % n = e := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod e n
          rw [heq_e] at hbit
          have hadj : G.Adj ⟨e / n, hi_lt⟩ ⟨e % n, hj_lt⟩ := by
            have := hbit.symm.trans hcond.2
            simpa using this
          exact hIndep.isIndepSet hiT hjT hadj.ne hadj
        · rw [Bool.eq_false_iff.mpr hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hs_sub
  · simp only [decide_eq_false hkn, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false noLCSInstance_notMem fun hind ↦ ?_
    obtain ⟨T, hIndep⟩ := mem_independentSetLanguage_iff.1 hind
    have hcard : T.card ≤ n := by
      simpa using Finset.card_le_univ T
    rw [hIndep.card_eq] at hcard
    omega

private theorem encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  induction l₁ with
  | nil => simp [encodeBinaryNatList_def]
  | cons a l₁ ih =>
    rw [List.cons_append, encodeBinaryNatList_cons, encodeBinaryNatList_cons, ih]
    simp [List.append_assoc]

private theorem encodeBinaryNatList_filter_range_ne (n i : ℕ) :
    encodeBinaryNatList ((List.range n).filter fun v ↦ v != i) =
      (List.range n).flatMap fun v ↦ if decide (v = i) then [] else encodeBinaryNatList [v] := by
  have hgen : ∀ l : List ℕ,
      encodeBinaryNatList (l.filter fun v ↦ v != i) =
        l.flatMap fun v ↦ if decide (v = i) then [] else encodeBinaryNatList [v] := by
    intro l
    induction l with
    | nil => simp [encodeBinaryNatList_def]
    | cons a l ih =>
      rw [List.filter_cons, List.flatMap_cons]
      by_cases h : a = i
      · subst h; simp [ih]
      · simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte,
          decide_false, Bool.false_eq_true]
        rw [show a :: List.filter (fun v ↦ v != i) l = [a] ++ List.filter (fun v ↦ v != i) l
          from rfl, encodeBinaryNatList_append, ih]
  exact hgen (List.range n)

private theorem computableInPolyTime_filterRangeNe {γ αΓ : Type} [Finite αΓ]
    {ea : γ → List αΓ} {fn fi : γ → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNatList
      (fun x ↦ (List.range (fn x)).filter fun v ↦ v != fi x) := by
  let eIdx := encodeProdList ea unaryUnit
  have hx := computableInPolyTime_fst ea unaryUnit
  have hv := computableInPolyTime_snd ea unaryUnit
  have hsingle : ComputableInPolyTime eIdx id (fun p : γ × ℕ ↦ encodeBinaryNatList [p.2]) :=
    ((hv.comp computableInPolyTime_unary_to_binNat).comp
      computableInPolyTime_singleton_binNatList).comp computableInPolyTime_encodeBinaryNatList_raw
  have hchunk : ComputableInPolyTime eIdx id
      (fun p : γ × ℕ ↦ if decide (p.2 = fi p.1) then [] else encodeBinaryNatList [p.2]) :=
    ComputableInPolyTime.ite (polyTime_eq hv (hx.comp hi))
      (computableInPolyTime_const eIdx id []) hsingle
  exact computableInPolyTime_of_raw (hn.build_flatMap_bool hchunk) fun x ↦
    (encodeBinaryNatList_filter_range_ne (fn x) (fi x)).symm

/-- `indepSetToLCS` is computable in polynomial time. -/
theorem computableInPolyTime_indepSetToLCS :
    ComputableInPolyTime encodeIndependentSet encLCSInstance indepSetToLCS := by
  have hG : ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph Prod.fst :=
    computableInPolyTime_graph_independentSet
  have hk : ComputableInPolyTime encodeIndependentSet unaryUnit Prod.snd :=
    computableInPolyTime_target_independentSet
  have hn : ComputableInPolyTime encodeIndependentSet unaryUnit (fun x ↦ x.1.1) :=
    computableInPolyTime_numVertices_independentSet
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun x ↦ SimpleGraph.encodeFinGraph x.1) :=
    hG.comp (computableInPolyTime_encode_raw SimpleGraph.encodeFinGraph)
  have hcond : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun x : IndependentSetInstance ↦ decide (x.2 ≤ x.1.1)) :=
    polyTime_le hk hn
  have hbound : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun x : IndependentSetInstance ↦ 1 + x.1.1 * x.1.1) :=
    polyTime_add (computableInPolyTime_const encodeIndependentSet unaryUnit 1) (polyTime_mul hn hn)
  let eIdx := encodeProdList encodeIndependentSet unaryUnit
  have hx := computableInPolyTime_fst encodeIndependentSet unaryUnit
  have hidx := computableInPolyTime_snd encodeIndependentSet unaryUnit
  have hn1 := hx.comp hn
  have hbits1 := hx.comp hbits
  have he := polyTime_sub hidx (computableInPolyTime_const eIdx unaryUnit 1)
  have hi := polyTime_div he hn1
  have hj := (he.prodMk hn1).comp computableInPolyTime_mod_unary
  have hrange : ComputableInPolyTime eIdx encodeBinaryNatList
      (fun p : IndependentSetInstance × ℕ ↦ List.range p.1.1.1) :=
    (computableInPolyTime_build_binNatList hn1
      ((computableInPolyTime_snd eIdx unaryUnit).comp computableInPolyTime_unary_to_binNat)).of_eq
      fun p ↦ by simp
  have hforbid : ComputableInPolyTime eIdx encodeBinaryNatList
      (fun p : IndependentSetInstance × ℕ ↦ edgeForbidString p.1.1.1 ((p.2 - 1) / p.1.1.1)
        ((p.2 - 1) % p.1.1.1)) :=
    ((computableInPolyTime_filterRangeNe hn1 hi).prodMk
      (computableInPolyTime_filterRangeNe hn1 hj)).comp computableInPolyTime_append_binNatList
  have hitem : ComputableInPolyTime eIdx encodeBinaryNatList
      (fun p : IndependentSetInstance × ℕ ↦ indepSetStringAt p.1.1 p.2) :=
    (ComputableInPolyTime.ite (polyTime_eq hidx (computableInPolyTime_const eIdx unaryUnit 0))
      hrange
      (ComputableInPolyTime.ite ((polyTime_lt hi hj).and (polyTime_list_getD hbits1 he))
        hforbid hrange)).of_eq fun p ↦ by simp [indepSetStringAt]
  have hstrs : ComputableInPolyTime encodeIndependentSet encStringList
      (fun x : IndependentSetInstance ↦ indepSetStrings x.1) :=
    computableInPolyTime_build_stringList hbound hitem
  have hkBin : ComputableInPolyTime encodeIndependentSet encNat (fun x ↦ x.2) :=
    hk.comp computableInPolyTime_unary_to_binNat
  exact ComputableInPolyTime.ite hcond (computableInPolyTime_lcs_mk hstrs hkBin)
    (computableInPolyTime_const encodeIndependentSet encLCSInstance ⟨[[0], [1]], 1⟩)

/-- `independentSetLanguage` is polynomial-time reducible to `LongestCommonSubsequence`. -/
theorem polyTimeReducible_IndependentSet_LCS :
    PolyTimeManyOneReducible encodeIndependentSet encLCSInstance
      independentSetLanguage LongestCommonSubsequence :=
  polyTimeManyOneReducible_iff.mpr
    ⟨indepSetToLCS, computableInPolyTime_indepSetToLCS, fun x ↦ (indepSetToLCS_mem_iff x).symm⟩

/-- **`LongestCommonSubsequence` is `NP`-hard** (Maier 1978). -/
theorem LongestCommonSubsequence_npHard :
    IsNPHard encLCSInstance LongestCommonSubsequence :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans polyTimeReducible_IndependentSet_LCS)

/-- **`LongestCommonSubsequence` is `NP`-complete** (Maier 1978). -/
theorem LongestCommonSubsequence_npComplete :
    IsNPComplete encLCSInstance LongestCommonSubsequence :=
  isNPComplete_iff.mpr ⟨LongestCommonSubsequence_mem_NP, LongestCommonSubsequence_npHard⟩

-- Non-vacuity benchmark: common subsequence `[1, 3]` of length `2` across three strings.
example : (⟨[[0, 1, 2, 3], [1, 4, 3, 0], [5, 1, 3]], 2⟩ : LCSInstance) ∈
    LongestCommonSubsequence :=
  ⟨[1, 3], by decide, fun t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (isSubseqBool_eq_true_iff [1, 3] [0, 1, 2, 3]).1 (by decide)
    · exact (isSubseqBool_eq_true_iff [1, 3] [1, 4, 3, 0]).1 (by decide)
    · exact (isSubseqBool_eq_true_iff [1, 3] [5, 1, 3]).1 (by decide)⟩

end Complexity

end PaperLib
