/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
public import PaperLib.Computability.Complexity.SharpP

import Mathlib.Basic.Finite.Sum
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# GapP and #P Closure Properties

This module defines the gap-counting complexity class $\mathrm{GapP}$
(`PaperLib.Computability.InGapP`) as differences of two $\#\mathrm{P}$ counting functions
(`Computability.InSharpP`), proves polynomial bit-length bounds on $\mathrm{GapP}$ outputs under
`Computability.encodeSignedBinaryInt`, establishes the inclusions
$\mathrm{FP} \subseteq \#\mathrm{P} \subseteq \mathrm{GapP}$, proves closure of $\#\mathrm{P}$ and
$\mathrm{GapP}$ under arithmetic operations, polynomial-time substitutions, and exponential-range
sums, and establishes fixed-length normal-form padding for unary $\#\mathrm{P}_1$ functions under
standard Lean axioms.

## Main definitions

- `PaperLib.Computability.InGapP`: gap-counting complexity class $\mathrm{GapP}_{e_\alpha}$
  defined as differences of two `#P` counting functions.

## Main results

- **Basic API & bit-length bounds**: `PaperLib.Computability.inGapP_def`,
  `PaperLib.Computability.inGapP_iff`, `PaperLib.Computability.InGapP.of_eq`,
  `PaperLib.Computability.InGapP.exists_length_encodeSignedBinaryInt_le_poly`,
  `PaperLib.Computability.inGapP_const`.
- **Inclusions `FP ⊆ #P ⊆ GapP`**: `PaperLib.Computability.InSharpP.inGapP`,
  `PaperLib.Computability.ComputableInPolyTime.inSharpP`,
  `PaperLib.Computability.ComputableInPolyTime.inGapP`.
- **Closure of `#P` and `GapP`**: `PaperLib.Computability.InSharpP.add`,
  `PaperLib.Computability.InSharpP.mul`, `PaperLib.Computability.InSharpP.comp_polyTime`,
  `PaperLib.Computability.InGapP.neg`, `PaperLib.Computability.InGapP.add`,
  `PaperLib.Computability.InGapP.sub`, `PaperLib.Computability.InGapP.mul`,
  `PaperLib.Computability.InGapP.comp_polyTime`, `PaperLib.Computability.InSharpP.sum_range_pow`,
  `PaperLib.Computability.InGapP.sum_range_pow`.
- **Unary `#P₁` normal-form padding**:
  `PaperLib.Computability.InSharpP.exists_fixedLen_of_not_computableInPolyTime`.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN `978-0-521-42426-4`.
- P. Clote and J. Krajíček (eds.), *Arithmetic, Proof Theory, and Computational Complexity*, Oxford
  University Press, 1993, `doi:10.1093/oso/9780198536901.001.0001`.
- S. A. Fenner, L. J. Fortnow, and S. A. Kurtz, *Gap-definable counting classes*, Journal of
  Computer and System Sciences 48 (1994), no. 1, 116–148.
- L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8 (1979),
  no. 2, 189–201, `doi:10.1016/0304-3975(79)90044-6`.
* Aras Bacho, Svetlana Selivanova, Martin Ziegler, *What is a POLYNOMIAL-TIME Computable
  L2-Function?*, arXiv:2601.17078 (2026) (source licensed under CC BY 4.0).
-/

public section

open Computability

namespace PaperLib.Computability

/-! ### Private Combinator and Witness-Encoding Helpers -/

private abbrev idB : List Bool → List Bool := id

section CombHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma paddU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psubU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pleU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peqU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end CombHelpers

private lemma finite_of_verifier {α αΓ : Type} {ea : α → List αΓ}
    {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime (encodeProdList ea id) encodeBool V) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp hV with ⟨M⟩
  let instΓ := M.tm.Γk₀Fin
  let instSum : Finite (αΓ ⊕ Bool) := Finite.of_equiv _ M.inputAlphabet
  exact Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective

private lemma inSharpP_zero {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    InSharpP ea (fun _ ↦ 0) := by
  refine inSharpP_iff.mpr ⟨0, fun _ ↦ false,
    computableInPolyTime_const (encodeProdList ea id) encodeBool false, fun x ↦ ?_⟩
  simp

private lemma countP_allBoolListsLe_filter_le (B₁ B : ℕ) (hB : B₁ ≤ B) (P : List Bool → Bool) :
    (allBoolListsLe B).countP (fun u ↦ decide (u.length ≤ B₁) && P u) =
      (allBoolListsLe B₁).countP P := by
  rw [countP_allBoolListsLe_eq_natCard, countP_allBoolListsLe_eq_natCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.trans hB, h1, h2⟩⟩

private def takeBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, n => decide (n % 2 = 1) :: takeBits m (n / 2)

@[simp]
private lemma length_takeBits (m n : ℕ) : (takeBits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [takeBits, ih]

private lemma ofBinaryBits_lt_two_pow : ∀ L : List Bool, ofBinaryBits L < 2 ^ L.length
  | [] => by simp
  | b :: bs => by
    have ih := ofBinaryBits_lt_two_pow bs
    simp only [ofBinaryBits_cons, List.length_cons, pow_succ']
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
    · simp only [↓reduceIte]; omega

private lemma finite_subtype_length_le (B : ℕ) (P : List Bool → Bool) :
    Finite {u : List Bool // u.length ≤ B ∧ P u = true} :=
  Finite.of_injective
    (fun u ↦ (⟨u.val, mem_allBoolListsLe.mpr u.property.1⟩ : {v // v ∈ allBoolListsLe B}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma ofBinaryBits_takeBits (m n : ℕ) : ofBinaryBits (takeBits m n) = n % 2 ^ m := by
  induction m generalizing n with
  | zero => simp [takeBits, Nat.mod_one]
  | succ m ih =>
    simp only [takeBits, ofBinaryBits_cons, ih, pow_succ', Nat.mod_mul]
    by_cases h : n % 2 = 1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]; omega

private lemma takeBits_ofBinaryBits : ∀ w : List Bool, takeBits w.length (ofBinaryBits w) = w
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, takeBits, ofBinaryBits_cons]
    cases b <;> simp [takeBits_ofBinaryBits bs,
      show (1 + 2 * ofBinaryBits bs) % 2 = 1 by omega,
      show (1 + 2 * ofBinaryBits bs) / 2 = ofBinaryBits bs by omega]

private def padBits (B : ℕ) (u : List Bool) : List Bool :=
  u ++ true :: List.replicate (B - u.length) false

private def unpadBits (v : List Bool) : List Bool :=
  (normalizeBinaryBits v).reverse.tail.reverse

private lemma length_padBits {B : ℕ} {u : List Bool} (hu : u.length ≤ B) :
    (padBits B u).length = B + 1 := by
  simp only [padBits, List.length_append, List.length_cons, List.length_replicate]; omega

private lemma ofBinaryBits_replicate_false (k : ℕ) :
    ofBinaryBits (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma ofBinaryBits_append (xs ys : List Bool) :
    ofBinaryBits (xs ++ ys) = ofBinaryBits xs + 2 ^ xs.length * ofBinaryBits ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, ofBinaryBits_cons, List.length_cons, ih, pow_succ']
    ring

private lemma encodeBinaryNat_ofBinaryBits_append_true (u : List Bool) :
    encodeBinaryNat (ofBinaryBits (u ++ [true])) = u ++ [true] := by
  have hpos : ofBinaryBits (u ++ [true]) ≠ 0 := by rw [ofBinaryBits_append]; simp
  rw [encodeBinaryNat_def]
  induction u with
  | nil => simp [Nat.one_bits]
  | cons a u' ih =>
    have hpos' : ofBinaryBits (u' ++ [true]) ≠ 0 := by rw [ofBinaryBits_append]; simp
    cases a
    · simp only [List.cons_append, ofBinaryBits_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Nat.bit0_bits _ hpos', ih hpos']
    · simp only [List.cons_append, ofBinaryBits_cons, ↓reduceIte]
      have hcomm : 1 + 2 * ofBinaryBits (u' ++ [true]) = 2 * ofBinaryBits (u' ++ [true]) + 1 := by
        omega
      rw [hcomm, Nat.bit1_bits, ih hpos']

private lemma normalizeBinaryBits_append_true_replicate (u : List Bool) (k : ℕ) :
    normalizeBinaryBits (u ++ true :: List.replicate k false) = u ++ [true] := by
  rw [normalizeBinaryBits_eq_encodeBinaryNat, ofBinaryBits_append, ofBinaryBits_cons,
    ofBinaryBits_replicate_false]
  simpa [ofBinaryBits_append] using encodeBinaryNat_ofBinaryBits_append_true u

private lemma normalizeBinaryBits_padBits (B : ℕ) (u : List Bool) :
    normalizeBinaryBits (padBits B u) = u ++ [true] :=
  normalizeBinaryBits_append_true_replicate u (B - u.length)

private lemma unpadBits_append_true_replicate (u : List Bool) (k : ℕ) :
    unpadBits (u ++ true :: List.replicate k false) = u := by
  simp [unpadBits, normalizeBinaryBits_append_true_replicate]

private lemma unpadBits_padBits (B : ℕ) (u : List Bool) :
    unpadBits (padBits B u) = u := unpadBits_append_true_replicate u (B - u.length)

private lemma exists_unpadBits_eq_of_normalize_ne_nil (v : List Bool)
    (hne : (normalizeBinaryBits v).length ≠ 0) :
    (unpadBits v).length + 1 ≤ v.length ∧
      v = unpadBits v ++ true :: List.replicate (v.length - ((unpadBits v).length + 1)) false := by
  induction v using List.reverseRecOn with
  | nil =>
    simp [normalizeBinaryBits_eq_encodeBinaryNat, encodeBinaryNat_def] at hne
  | append_singleton u b ih =>
    cases b
    · have hnorm : normalizeBinaryBits (u ++ [false]) = normalizeBinaryBits u := by
        simp [normalizeBinaryBits_eq_encodeBinaryNat, ofBinaryBits_append]
      have hunpad : unpadBits (u ++ [false]) = unpadBits u := by
        simp [unpadBits, hnorm]
      rw [hnorm] at hne
      obtain ⟨hu1, hu2⟩ := ih hne
      refine ⟨by simp only [hunpad, List.length_append, List.length_singleton]; omega, ?_⟩
      rw [hunpad]
      conv_lhs => rw [hu2]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.cons_append,
        show u.length + 1 - ((unpadBits u).length + 1) =
          (u.length - ((unpadBits u).length + 1)) + 1 by omega, List.replicate_succ']
    · have hnorm : normalizeBinaryBits (u ++ [true]) = u ++ [true] := by
        simpa using normalizeBinaryBits_append_true_replicate u 0
      have hunpad : unpadBits (u ++ [true]) = u := by
        simp [unpadBits, hnorm]
      refine ⟨by simp [hunpad], ?_⟩
      simp [hunpad]

private lemma padBits_unpadBits_eq {B : ℕ} {v : List Bool}
    (hlen : v.length = B + 1) (hne : (normalizeBinaryBits v).length ≠ 0) :
    (unpadBits v).length ≤ B ∧ padBits B (unpadBits v) = v := by
  obtain ⟨hu1, hu2⟩ := exists_unpadBits_eq_of_normalize_ne_nil v hne
  refine ⟨by omega, ?_⟩
  conv_rhs => rw [hu2]
  simp only [padBits, hlen, Nat.add_sub_add_right]

private lemma padBits_append_replicate (B k : ℕ) (u : List Bool) :
    padBits B u ++ List.replicate k false =
      u ++ true :: List.replicate (B - u.length + k) false := by
  simp only [padBits, List.append_assoc, List.cons_append, ← List.replicate_add]

private lemma computableInPolyTime_list_take :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.take p.2) := by
  have hlen := (pfst (ea := (id : List Bool → List Bool)) (eb := unaryUnit)).comp
    (computableInPolyTime_length _)
  have hmin : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit (fun p : List Bool × ℕ ↦ min p.1.length p.2) :=
    (ComputableInPolyTime.ite (pleU hlen psnd) hlen psnd).of_eq fun ⟨L, k⟩ ↦ by
      by_cases h : L.length ≤ k
      · simp [h]
      · simp only [Function.comp_apply, id_eq, decide_eq_true_eq, h, ↓reduceIte]; omega
  refine (hmin.build_bool_list (pgetD (pfst.comp pfst) psnd)).of_eq fun ⟨L, k⟩ ↦ ?_
  refine List.ext_getElem
    (by simp only [List.length_map, List.length_range, List.length_take]; omega) fun i h1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, show i < L.length by omega]

private lemma computableInPolyTime_list_drop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.drop p.2) := by
  have hlen := (pfst (ea := (id : List Bool → List Bool)) (eb := unaryUnit)).comp
    (computableInPolyTime_length _)
  have hcnt := psubU hlen psnd
  refine (hcnt.build_bool_list (pgetD (pfst.comp pfst) (paddU (pfst.comp psnd) psnd))).of_eq
    fun ⟨L, k⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp only [List.length_map, List.length_range, Function.comp_apply, id_eq] at h1
  simp [List.getD_eq_getElem?_getD, show k + i < L.length by omega]

private lemma computableInPolyTime_unpadBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) unpadBits :=
  ((computableInPolyTime_normalizeBinaryBits.comp computableInPolyTime_list_reverse).comp
    computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse

/-! ### Section 1: Definition and Fundamental Bounds of `GapP` (`PaperLib.Computability.InGapP`) -/

/-- Gap-counting complexity class $\mathrm{GapP}$ relative to encoding `ea : α → List αΓ`:
`f : α → ℤ` belongs to `InGapP ea` if there exist `#P` functions `g₁, g₂ : α → ℕ` in `InSharpP ea`
such that `f x = (g₁ x : ℤ) - (g₂ x : ℤ)` for all `x : α`. -/
@[expose]
def InGapP {α αΓ : Type} (ea : α → List αΓ) (f : α → ℤ) : Prop :=
  ∃ g₁ g₂ : α → ℕ, InSharpP ea g₁ ∧ InSharpP ea g₂ ∧ ∀ x, f x = (g₁ x : ℤ) - (g₂ x : ℤ)

/-- Definitional unfolding of `PaperLib.Computability.InGapP`. -/
lemma inGapP_def {α αΓ : Type} (ea : α → List αΓ) (f : α → ℤ) :
    InGapP ea f =
      (∃ g₁ g₂ : α → ℕ, InSharpP ea g₁ ∧ InSharpP ea g₂ ∧ ∀ x, f x = (g₁ x : ℤ) - (g₂ x : ℤ)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Computability.InGapP`. -/
@[grind =]
lemma inGapP_iff {α αΓ : Type} {ea : α → List αΓ} {f : α → ℤ} :
    InGapP ea f ↔
      ∃ g₁ g₂ : α → ℕ, InSharpP ea g₁ ∧ InSharpP ea g₂ ∧ ∀ x, f x = (g₁ x : ℤ) - (g₂ x : ℤ) :=
  Iff.rfl

/-- Extensionality for `InGapP`. -/
theorem InGapP.of_eq {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℤ}
    (hf : InGapP ea f₁) (h : ∀ x, f₁ x = f₂ x) : InGapP ea f₂ := by
  have hfg : f₁ = f₂ := funext h
  rwa [← hfg]

/-- Polynomial bit-length bound: every function `f` in `InGapP ea` has signed binary encoding
length `(encodeSignedBinaryInt (f x)).length` bounded by a polynomial in `(ea x).length`. -/
theorem InGapP.exists_length_encodeSignedBinaryInt_le_poly {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℤ} (hf : InGapP ea f) :
    ∃ B : Polynomial ℕ, ∀ x, (encodeSignedBinaryInt (f x)).length ≤ B.eval (ea x).length := by
  rcases hf with ⟨g₁, g₂, hg₁, hg₂, hsub⟩
  rcases hg₁.le_two_pow_poly with ⟨p₁, hp₁⟩
  rcases hg₂.le_two_pow_poly with ⟨p₂, hp₂⟩
  refine ⟨p₁ + p₂ + Polynomial.C 3, fun x ↦ ?_⟩
  set n := (ea x).length with hn
  have habs_le : (f x).natAbs ≤ g₁ x + g₂ x := by
    rw [hsub x]
    omega
  have hpow1 : 2 ^ p₁.eval n ≤ 2 ^ (p₁.eval n + p₂.eval n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ p₂.eval n ≤ 2 ^ (p₁.eval n + p₂.eval n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsum_le : g₁ x + g₂ x ≤ 2 ^ (p₁.eval n + p₂.eval n + 1) := by
    have h1 : g₁ x ≤ 2 ^ p₁.eval n := by simpa [hn] using hp₁ x
    have h2 : g₂ x ≤ 2 ^ p₂.eval n := by simpa [hn] using hp₂ x
    rw [pow_succ']
    omega
  have hlog : Nat.log 2 (f x).natAbs ≤ p₁.eval n + p₂.eval n + 1 := by
    rcases eq_or_ne (f x).natAbs 0 with h0 | _
    · simp [h0]
    · exact (Nat.log_mono_right (habs_le.trans hsum_le)).trans_eq (Nat.log_pow (by decide) _)
  have hlen := length_encodeSignedBinaryInt_le (f x)
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

/-! ### Section 2: Inclusions $\mathrm{FP} \subseteq \#\mathrm{P} \subseteq \mathrm{GapP}$ -/

/-- Every `#P` counting function `f : α → ℕ` embeds into `GapP` via `x ↦ (f x : ℤ)`. -/
theorem InSharpP.inGapP {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} (hf : InSharpP ea f) :
    InGapP ea (fun x ↦ (f x : ℤ)) := by
  rcases inSharpP_iff.mp hf with ⟨_, _, hV, _⟩
  let instFin : Finite αΓ := finite_of_verifier hV
  exact ⟨f, fun _ ↦ 0, hf, inSharpP_zero ea, fun x ↦ by simp⟩

/-- Every polynomial-time computable function `f : α → ℕ` (under `encodeBinaryNat`) lies in
`InSharpP ea`. -/
theorem ComputableInPolyTime.inSharpP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f) : InSharpP ea f := by
  rcases hf.exists_output_length_poly with ⟨B, hB⟩
  let pf := pfst (ea := ea) (eb := idB)
  let ps := psnd (ea := ea) (eb := idB)
  let V : α × List Bool → Bool := fun p ↦
    decide (p.2.length = B.eval (ea p.1).length) && decide (ofBinaryBits p.2 < f p.1)
  have hlenW := ps.comp (computableInPolyTime_length idB)
  have hlenB := pf.comp (computableInPolyTime_evalPoly_unary ea B)
  have hvalW := ps.comp computableInPolyTime_ofBinaryBits
  have hvalF := pf.comp hf
  have hV : ComputableInPolyTime (encodeProdList ea idB) encodeBool V :=
    (peqU hlenW hlenB).and ((hvalW.prodMk hvalF).comp computableInPolyTime_lt_nat_binary)
  refine inSharpP_iff.mpr ⟨B, V, hV, fun x ↦ ?_⟩
  rw [countP_allBoolListsLe_eq_natCard]
  set m := B.eval (ea x).length with hm
  have hflt : f x < 2 ^ m := by
    have h1 : f x < 2 ^ (encodeBinaryNat (f x)).length := by
      simpa using ofBinaryBits_lt_two_pow (encodeBinaryNat (f x))
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (hB x))
  have heq : Nat.card {w : List Bool // w.length ≤ m ∧ V (x, w) = true} =
      Nat.card (Fin (f x)) := by
    refine Nat.card_congr
      { toFun := fun ⟨w, _, hw⟩ ↦ by
          simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
          exact ⟨ofBinaryBits w, hw.2⟩
        invFun := fun ⟨i, hi⟩ ↦
          ⟨takeBits m i, by simp, by
            have hmod : i % 2 ^ m = i := Nat.mod_eq_of_lt (lt_trans hi hflt)
            simp [V, ← hm, ofBinaryBits_takeBits, hmod, hi]⟩
        left_inv := fun ⟨w, _, hw⟩ ↦ by
          simp only [V, Bool.and_eq_true, decide_eq_true_eq, ← hm] at hw
          ext1; dsimp only; rw [← hw.1]; exact takeBits_ofBinaryBits w
        right_inv := fun ⟨i, hi⟩ ↦ by
          ext; dsimp only
          rw [ofBinaryBits_takeBits]
          exact Nat.mod_eq_of_lt (lt_trans hi hflt) }
  simpa using heq.symm

/-- Every polynomial-time computable signed integer function `f : α → ℤ` (under
`encodeSignedBinaryInt`) lies in `InGapP ea`. -/
theorem ComputableInPolyTime.inGapP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℤ}
    (hf : ComputableInPolyTime ea encodeSignedBinaryInt f) : InGapP ea f := by
  refine ⟨fun x ↦ (f x).toNat, fun x ↦ (-f x).toNat,
    ComputableInPolyTime.inSharpP (hf.comp computableInPolyTime_toNat_int),
    ComputableInPolyTime.inSharpP
      ((hf.comp computableInPolyTime_neg_int).comp computableInPolyTime_toNat_int),
    fun x ↦ ?_⟩
  dsimp only
  omega

/-- Every constant integer function belongs to `InGapP ea` over any finite input alphabet. -/
theorem inGapP_const {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (c : ℤ) :
    InGapP ea (fun _ ↦ c) :=
  ComputableInPolyTime.inGapP (computableInPolyTime_const ea encodeSignedBinaryInt c)

/-! ### Section 3: Arithmetic and Substitution Closure of `#P` and `GapP` -/

/-- Closure of `#P` under pointwise addition. -/
theorem InSharpP.add {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℕ}
    (hf₁ : InSharpP ea f₁) (hf₂ : InSharpP ea f₂) :
    InSharpP ea (fun x ↦ f₁ x + f₂ x) := by
  rcases inSharpP_iff.mp hf₁ with ⟨q₁, V₁, hV₁, hc₁⟩
  rcases inSharpP_iff.mp hf₂ with ⟨q₂, V₂, hV₂, hc₂⟩
  have : Finite αΓ := finite_of_verifier hV₁
  let pf := pfst (ea := ea) (eb := idB)
  let ps := psnd (ea := ea) (eb := idB)
  let V : α × List Bool → Bool := fun p ↦
    if decide (p.2.length = 0) then false
    else if p.2.headD false then
      decide (p.2.tail.length ≤ q₂.eval (ea p.1).length) && V₂ (p.1, p.2.tail)
    else
      decide (p.2.tail.length ≤ q₁.eval (ea p.1).length) && V₁ (p.1, p.2.tail)
  have hlenW := ps.comp (computableInPolyTime_length idB)
  have htail := ps.comp computableInPolyTime_list_tail
  have htailLen := htail.comp (computableInPolyTime_length idB)
  have hq₁ := pf.comp (computableInPolyTime_evalPoly_unary ea q₁)
  have hq₂ := pf.comp (computableInPolyTime_evalPoly_unary ea q₂)
  have hbranch2 := (pleU htailLen hq₂).and ((pf.prodMk htail).comp hV₂)
  have hbranch1 := (pleU htailLen hq₁).and ((pf.prodMk htail).comp hV₁)
  have hV : ComputableInPolyTime (encodeProdList ea idB) encodeBool V :=
    ComputableInPolyTime.ite (peqU hlenW (pconst 0)) (pconst false)
      (ComputableInPolyTime.ite (ps.comp computableInPolyTime_list_headD) hbranch2 hbranch1)
  refine inSharpP_iff.mpr ⟨q₁ + q₂ + Polynomial.C 1, V, hV, fun x ↦ ?_⟩
  set B₁ := q₁.eval (ea x).length with hB₁
  set B₂ := q₂.eval (ea x).length with hB₂
  have hqeval : (q₁ + q₂ + Polynomial.C 1).eval (ea x).length = (B₁ + B₂) + 1 := by
    simp [B₁, B₂]
  rw [hqeval, allBoolListsLe_succ, List.countP_cons, List.countP_append,
    List.countP_map, List.countP_map]
  have hnil : V (x, []) = false := by simp [V]
  have hfalse : ∀ u : List Bool, V (x, false :: u) = (decide (u.length ≤ B₁) && V₁ (x, u)) := by
    intro u; simp [V, B₁]
  have htrue : ∀ u : List Bool, V (x, true :: u) = (decide (u.length ≤ B₂) && V₂ (x, u)) := by
    intro u; simp [V, B₂]
  simp only [hnil, Bool.false_eq_true, ↓reduceIte, Function.comp_def, hfalse, htrue]
  rw [countP_allBoolListsLe_filter_le B₁ (B₁ + B₂) (by omega),
    countP_allBoolListsLe_filter_le B₂ (B₁ + B₂) (by omega), hc₁ x, hc₂ x, ← hB₁, ← hB₂]
  omega

/-- Closure of `#P` under pointwise multiplication. -/
theorem InSharpP.mul {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℕ}
    (hf₁ : InSharpP ea f₁) (hf₂ : InSharpP ea f₂) :
    InSharpP ea (fun x ↦ f₁ x * f₂ x) := by
  rcases inSharpP_iff.mp hf₁ with ⟨q₁, V₁, hV₁, hc₁⟩
  rcases inSharpP_iff.mp hf₂ with ⟨q₂, V₂, hV₂, hc₂⟩
  -- Step 1: Build the verifier decoding two `padBits`-delimited witness blocks via `unpadBits`.
  let instFin : Finite αΓ := finite_of_verifier hV₁
  let pf := pfst (ea := ea) (eb := idB)
  let ps := psnd (ea := ea) (eb := idB)
  let V : α × List Bool → Bool := fun p ↦
    let B₁ := q₁.eval (ea p.1).length
    let B₂ := q₂.eval (ea p.1).length
    let v₁ := p.2.take (B₁ + 1)
    let v₂ := p.2.drop (B₁ + 1)
    decide (p.2.length = B₁ + B₂ + 2) &&
      decide ((normalizeBinaryBits v₁).length ≠ 0) &&
      decide ((normalizeBinaryBits v₂).length ≠ 0) &&
      V₁ (p.1, unpadBits v₁) && V₂ (p.1, unpadBits v₂)
  have hB₁ := pf.comp (computableInPolyTime_evalPoly_unary ea q₁)
  have hB₂ := pf.comp (computableInPolyTime_evalPoly_unary ea q₂)
  have hB₁1 := paddU hB₁ (pconst 1)
  have htotLen := paddU (paddU hB₁ hB₂) (pconst 2)
  have hlenW := ps.comp (computableInPolyTime_length idB)
  have hv₁ := (ps.prodMk hB₁1).comp computableInPolyTime_list_take
  have hv₂ := (ps.prodMk hB₁1).comp computableInPolyTime_list_drop
  have hn₁ := (peqU ((hv₁.comp computableInPolyTime_normalizeBinaryBits).comp
    (computableInPolyTime_length idB)) (pconst 0)).not
  have hn₂ := (peqU ((hv₂.comp computableInPolyTime_normalizeBinaryBits).comp
    (computableInPolyTime_length idB)) (pconst 0)).not
  have hu₁ := hv₁.comp computableInPolyTime_unpadBits
  have hu₂ := hv₂.comp computableInPolyTime_unpadBits
  have hV : ComputableInPolyTime (encodeProdList ea idB) encodeBool V :=
    ((((peqU hlenW htotLen).and hn₁).and hn₂).and ((pf.prodMk hu₁).comp hV₁)).and
      ((pf.prodMk hu₂).comp hV₂)
  -- Step 2: Biject accepted witnesses of `V` with pairs of accepted witnesses for `V₁` and `V₂`.
  refine inSharpP_iff.mpr ⟨q₁ + q₂ + Polynomial.C 2, V, hV, fun x ↦ ?_⟩
  rw [countP_allBoolListsLe_eq_natCard, hc₁ x, hc₂ x, countP_allBoolListsLe_eq_natCard,
    countP_allBoolListsLe_eq_natCard, ← Nat.card_prod]
  set B₁ := q₁.eval (ea x).length with hB₁
  set B₂ := q₂.eval (ea x).length with hB₂
  have hqeval : (q₁ + q₂ + Polynomial.C 2).eval (ea x).length = B₁ + B₂ + 2 := by simp [B₁, B₂]
  rw [hqeval]
  refine (Nat.card_congr
    { toFun := fun ⟨w, _, hw⟩ ↦ by
        simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨hlen, hn1⟩, hn2⟩, hv1⟩, hv2⟩ := hw
        have htake_len : (w.take (B₁ + 1)).length = B₁ + 1 := List.length_take_of_le (by omega)
        have hdrop_len : (w.drop (B₁ + 1)).length = B₂ + 1 := by
          simp only [List.length_drop]; omega
        exact (⟨unpadBits (w.take (B₁ + 1)), (padBits_unpadBits_eq htake_len hn1).1, hv1⟩,
          ⟨unpadBits (w.drop (B₁ + 1)), (padBits_unpadBits_eq hdrop_len hn2).1, hv2⟩)
      invFun := fun ⟨p₁, p₂⟩ ↦ by
        let w := padBits B₁ p₁.val ++ padBits B₂ p₂.val
        have hl1 : (padBits B₁ p₁.val).length = B₁ + 1 := length_padBits p₁.property.1
        have hl2 : (padBits B₂ p₂.val).length = B₂ + 1 := length_padBits p₂.property.1
        have hwt : w.take (B₁ + 1) = padBits B₁ p₁.val := by simp [w, ← hl1]
        have hwd : w.drop (B₁ + 1) = padBits B₂ p₂.val := by simp [w, ← hl1]
        have hwlen : w.length = B₁ + B₂ + 2 := by
          dsimp only [w]; simp only [List.length_append, hl1, hl2]; omega
        refine ⟨w, by omega, ?_⟩
        dsimp only [V]
        simp [← hB₁, ← hB₂, hwt, hwd, normalizeBinaryBits_padBits, unpadBits_padBits,
          p₁.property.2, p₂.property.2, hwlen]
      left_inv := fun ⟨w, _, hw⟩ ↦ by
        simp only [V, Bool.and_eq_true, decide_eq_true_eq, ← hB₁, ← hB₂] at hw
        obtain ⟨⟨⟨⟨hlen, hn1⟩, hn2⟩, _⟩, _⟩ := hw
        have htake_len : (w.take (B₁ + 1)).length = B₁ + 1 := List.length_take_of_le (by omega)
        have hdrop_len : (w.drop (B₁ + 1)).length = B₂ + 1 := by
          simp only [List.length_drop]; omega
        ext1; dsimp only
        rw [(padBits_unpadBits_eq htake_len hn1).2, (padBits_unpadBits_eq hdrop_len hn2).2,
          List.take_append_drop]
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        have hl1 : (padBits B₁ p₁.val).length = B₁ + 1 := length_padBits p₁.property.1
        ext1
        · ext1; dsimp only
          have hwt : (padBits B₁ p₁.val ++ padBits B₂ p₂.val).take (B₁ + 1) =
              padBits B₁ p₁.val := by
            simp [← hl1]
          rw [hwt, unpadBits_padBits]
        · ext1; dsimp only
          have hwd : (padBits B₁ p₁.val ++ padBits B₂ p₂.val).drop (B₁ + 1) =
              padBits B₂ p₂.val := by
            simp [← hl1]
          rw [hwd, unpadBits_padBits] }).symm

/-- Precomposition of a `#P` counting function `g : β → ℕ` with a polynomial-time computable
reduction `f : α → β` remains in `#P`. -/
theorem InSharpP.comp_polyTime {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {g : β → ℕ} {f : α → β}
    (hg : InSharpP eb g) (hf : ComputableInPolyTime ea eb f) :
    InSharpP ea (g ∘ f) := by
  rcases inSharpP_iff.mp hg with ⟨q, V, hV, hc⟩
  let instFin : Finite βΓ := finite_of_verifier hV
  rcases hf.exists_output_length_poly with ⟨B, hB⟩
  let pf := pfst (ea := ea) (eb := idB)
  let ps := psnd (ea := ea) (eb := idB)
  let V' : α × List Bool → Bool := fun p ↦
    decide (p.2.length ≤ q.eval (eb (f p.1)).length) && V (f p.1, p.2)
  have hlenW := ps.comp (computableInPolyTime_length idB)
  have hlenQ := (pf.comp hf).comp (computableInPolyTime_evalPoly_unary eb q)
  have hV' : ComputableInPolyTime (encodeProdList ea idB) encodeBool V' :=
    (pleU hlenW hlenQ).and (((pf.comp hf).prodMk ps).comp hV)
  refine inSharpP_iff.mpr ⟨q.comp B, V', hV', fun x ↦ ?_⟩
  have hle : q.eval (eb (f x)).length ≤ (q.comp B).eval (ea x).length := by
    rw [Polynomial.eval_comp]
    exact q.monotone_eval_nat (hB x)
  dsimp only [V', Function.comp_apply]
  rw [countP_allBoolListsLe_filter_le _ _ hle, hc (f x)]

/-- Closure of `GapP` under pointwise negation `x ↦ -f x`. -/
theorem InGapP.neg {α αΓ : Type} {ea : α → List αΓ} {f : α → ℤ} (hf : InGapP ea f) :
    InGapP ea (fun x ↦ -f x) := by
  rcases hf with ⟨g₁, g₂, hg₁, hg₂, hsub⟩
  exact ⟨g₂, g₁, hg₂, hg₁, fun x ↦ by simp [hsub x]⟩

/-- Closure of `GapP` under pointwise addition `x ↦ f₁ x + f₂ x`. -/
theorem InGapP.add {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℤ}
    (hf₁ : InGapP ea f₁) (hf₂ : InGapP ea f₂) :
    InGapP ea (fun x ↦ f₁ x + f₂ x) := by
  rcases hf₁ with ⟨a₁, b₁, ha₁, hb₁, h1⟩
  rcases hf₂ with ⟨a₂, b₂, ha₂, hb₂, h2⟩
  refine ⟨fun x ↦ a₁ x + a₂ x, fun x ↦ b₁ x + b₂ x,
    InSharpP.add ha₁ ha₂, InSharpP.add hb₁ hb₂, fun x ↦ ?_⟩
  simp only [h1 x, h2 x, Nat.cast_add]
  ring

/-- Closure of `GapP` under pointwise subtraction `x ↦ f₁ x - f₂ x`. -/
theorem InGapP.sub {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℤ}
    (hf₁ : InGapP ea f₁) (hf₂ : InGapP ea f₂) :
    InGapP ea (fun x ↦ f₁ x - f₂ x) :=
  (hf₁.add hf₂.neg).of_eq fun x ↦ (sub_eq_add_neg (f₁ x) (f₂ x)).symm

/-- Closure of `GapP` under pointwise multiplication `x ↦ f₁ x * f₂ x`. -/
theorem InGapP.mul {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ : α → ℤ}
    (hf₁ : InGapP ea f₁) (hf₂ : InGapP ea f₂) :
    InGapP ea (fun x ↦ f₁ x * f₂ x) := by
  rcases hf₁ with ⟨a₁, b₁, ha₁, hb₁, h1⟩
  rcases hf₂ with ⟨a₂, b₂, ha₂, hb₂, h2⟩
  refine ⟨fun x ↦ a₁ x * a₂ x + b₁ x * b₂ x, fun x ↦ a₁ x * b₂ x + b₁ x * a₂ x,
    InSharpP.add (InSharpP.mul ha₁ ha₂) (InSharpP.mul hb₁ hb₂),
    InSharpP.add (InSharpP.mul ha₁ hb₂) (InSharpP.mul hb₁ ha₂), fun x ↦ ?_⟩
  simp only [h1 x, h2 x, Nat.cast_add, Nat.cast_mul]
  ring

/-- Precomposition of a `GapP` function `g : β → ℤ` with a polynomial-time computable reduction
`f : α → β` remains in `GapP`. -/
theorem InGapP.comp_polyTime {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {g : β → ℤ} {f : α → β}
    (hg : InGapP eb g) (hf : ComputableInPolyTime ea eb f) :
    InGapP ea (g ∘ f) := by
  rcases hg with ⟨g₁, g₂, hg₁, hg₂, hsub⟩
  exact ⟨g₁ ∘ f, g₂ ∘ f,
    InSharpP.comp_polyTime hg₁ hf, InSharpP.comp_polyTime hg₂ hf, fun x ↦ hsub (f x)⟩

/-! ### Section 4: Closure of `#P` and `GapP` Under Exponential-Range Sums -/

/-- Closure of `#P` under exponential-range summation `x ↦ ∑ i ∈ Finset.range (bound x), g (x, i)`
whenever `bound x ≤ 2 ^ r.eval (ea x).length` and `bound` is computable in polynomial time under
`encodeBinaryNat`. -/
theorem InSharpP.sum_range_pow {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : Polynomial ℕ} {bound : α → ℕ} {g : α × ℕ → ℕ}
    (hbound_le : ∀ x, bound x ≤ 2 ^ r.eval (ea x).length)
    (hbound_fp : ComputableInPolyTime ea encodeBinaryNat bound)
    (hg : InSharpP (encodeProdList ea encodeBinaryNat) g) :
    InSharpP ea (fun x ↦ ∑ i ∈ Finset.range (bound x), g (x, i)) := by
  rcases inSharpP_iff.mp hg with ⟨q, V, hV, hc⟩
  -- Step 1: Build the verifier splitting a witness into an `R`-bit index `i < bound x` and `u`.
  let pf := pfst (ea := ea) (eb := idB)
  let ps := psnd (ea := ea) (eb := idB)
  let q' : Polynomial ℕ := q.comp (Polynomial.X + r)
  let Q : Polynomial ℕ := r + q'
  let V' : α × List Bool → Bool := fun p ↦
    let R := r.eval (ea p.1).length
    let i := ofBinaryBits (p.2.take R)
    let u := p.2.drop R
    decide (R ≤ p.2.length) &&
      decide (i < bound p.1) &&
      decide (u.length ≤ q.eval ((ea p.1).length + (encodeBinaryNat i).length)) &&
      V ((p.1, i), u)
  have hR := pf.comp (computableInPolyTime_evalPoly_unary ea r)
  have hlenW := ps.comp (computableInPolyTime_length idB)
  have hi := ((ps.prodMk hR).comp computableInPolyTime_list_take).comp
    computableInPolyTime_ofBinaryBits
  have hu := (ps.prodMk hR).comp computableInPolyTime_list_drop
  have hlenPair := paddU (pf.comp (computableInPolyTime_length ea))
    (hi.comp computableInPolyTime_binary_bitLength)
  have hqUnary : ComputableInPolyTime unaryUnit unaryUnit (fun n : ℕ ↦ q.eval n) :=
    (computableInPolyTime_evalPoly_unary unaryUnit q).of_eq fun _ ↦ by simp [length_unaryUnit]
  have hqPair := hlenPair.comp hqUnary
  have huLen := hu.comp (computableInPolyTime_length idB)
  have hV' : ComputableInPolyTime (encodeProdList ea idB) encodeBool V' :=
    (((pleU hR hlenW).and ((hi.prodMk (pf.comp hbound_fp)).comp
      computableInPolyTime_lt_nat_binary)).and
      (pleU huLen hqPair)).and (((pf.prodMk hi).prodMk hu).comp hV)
  -- Step 2: Uniformly bound inner witness lengths by `q'.eval (ea x).length`.
  refine inSharpP_iff.mpr ⟨Q, V', hV', fun x ↦ ?_⟩
  set R := r.eval (ea x).length
  have hlen_i : ∀ i < bound x, (encodeBinaryNat i).length ≤ R := by
    intro i hi_lt
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have hlog : Nat.log 2 i < R :=
        (Nat.log_lt_iff_lt_pow (by decide) hi0).mpr (lt_of_lt_of_le hi_lt (hbound_le x))
      have h1 := length_encodeBinaryNat_le i
      omega
  have hq_i : ∀ i < bound x,
      q.eval ((ea x).length + (encodeBinaryNat i).length) ≤ q'.eval (ea x).length := by
    intro i hi_lt
    dsimp only [q']
    rw [Polynomial.eval_comp]
    refine q.monotone_eval_nat ?_
    have := hlen_i i hi_lt
    simp only [Polynomial.eval_add, Polynomial.eval_X, R] at this ⊢
    omega
  -- Step 3: Biject accepted witnesses of `V'` with the sigma type over `i < bound x`.
  rw [countP_allBoolListsLe_eq_natCard]
  let instFin (i : Fin (bound x)) :
      Finite {u : List Bool // u.length ≤ q.eval ((ea x).length + (encodeBinaryNat i.val).length) ∧
        V ((x, i.val), u) = true} := finite_subtype_length_le _ _
  have hsum_card : (∑ i ∈ Finset.range (bound x), g (x, i)) =
      Nat.card (Σ i : Fin (bound x),
        {u : List Bool // u.length ≤ q.eval ((ea x).length + (encodeBinaryNat i.val).length) ∧
          V ((x, i.val), u) = true}) := by
    rw [Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun i ↦ Nat.card
      {u : List Bool // u.length ≤ q.eval ((ea x).length + (encodeBinaryNat i).length) ∧
        V ((x, i), u) = true}) (bound x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc (x, i), countP_allBoolListsLe_eq_natCard]
    simp
  rw [hsum_card]
  refine (Nat.card_congr
    { toFun := fun ⟨w, _, hw⟩ ↦ by
        simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ⟨⟨ofBinaryBits (w.take R), hw.1.1.2⟩, ⟨w.drop R, hw.1.2, hw.2⟩⟩
      invFun := fun ⟨⟨i, hi_lt⟩, ⟨u, hu_le, hVu⟩⟩ ↦ by
        let w := takeBits R i ++ u
        have hwt : w.take R = takeBits R i := by
          dsimp only [w]
          conv_lhs => arg 1; rw [← length_takeBits R i]
          exact List.take_left
        have hwd : w.drop R = u := by
          dsimp only [w]
          conv_lhs => arg 1; rw [← length_takeBits R i]
          exact List.drop_left
        have hmod : i % 2 ^ R = i :=
          Nat.mod_eq_of_lt (lt_of_lt_of_le hi_lt (hbound_le x))
        have hqi := hq_i i hi_lt
        refine ⟨w, ?_, ?_⟩
        · dsimp only [Q, q', w] at hqi ⊢
          simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
            List.length_append, length_takeBits, R] at hqi hu_le ⊢
          omega
        · change decide (R ≤ w.length) && decide (ofBinaryBits (w.take R) < bound x) &&
            decide ((w.drop R).length ≤
              q.eval ((ea x).length + (encodeBinaryNat (ofBinaryBits (w.take R))).length)) &&
            V ((x, ofBinaryBits (w.take R)), w.drop R) = true
          rw [hwt, hwd, ofBinaryBits_takeBits, hmod]
          simp only [Bool.and_eq_true, decide_eq_true_eq, hi_lt, hu_le, hVu, and_true]
          dsimp only [w]
          rw [List.length_append, length_takeBits]
          exact Nat.le_add_right R u.length
      left_inv := fun ⟨w, _, hw⟩ ↦ by
        simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨hRw, _⟩, _⟩, _⟩ := hw
        ext1; dsimp only
        have htb : takeBits R (ofBinaryBits (w.take R)) = w.take R := by
          have h1 := takeBits_ofBinaryBits (w.take R)
          rwa [List.length_take_of_le hRw] at h1
        rw [htb, List.take_append_drop]
      right_inv := fun ⟨⟨i, hi_lt⟩, ⟨u, _, _⟩⟩ ↦ by
        have hmod : i % 2 ^ R = i :=
          Nat.mod_eq_of_lt (lt_of_lt_of_le hi_lt (hbound_le x))
        ext
        · dsimp only
          have hwt : (takeBits R i ++ u).take R = takeBits R i := by
            conv_lhs => arg 1; rw [← length_takeBits R i]
            exact List.take_left
          rw [hwt, ofBinaryBits_takeBits, hmod]
        · dsimp only
          have hwd : (takeBits R i ++ u).drop R = u := by
            conv_lhs => arg 1; rw [← length_takeBits R i]
            exact List.drop_left
          rw [hwd] }).symm

/-- Closure of `GapP` under exponential-range summation `x ↦ ∑ i ∈ Finset.range (bound x), g (x, i)`
whenever `bound x ≤ 2 ^ r.eval (ea x).length` and `bound` is computable in polynomial time under
`encodeBinaryNat`. -/
theorem InGapP.sum_range_pow {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {r : Polynomial ℕ} {bound : α → ℕ} {g : α × ℕ → ℤ}
    (hbound_le : ∀ x, bound x ≤ 2 ^ r.eval (ea x).length)
    (hbound_fp : ComputableInPolyTime ea encodeBinaryNat bound)
    (hg : InGapP (encodeProdList ea encodeBinaryNat) g) :
    InGapP ea (fun x ↦ ∑ i ∈ Finset.range (bound x), g (x, i)) := by
  rcases hg with ⟨g₁, g₂, hg₁, hg₂, hsub⟩
  refine ⟨fun x ↦ ∑ i ∈ Finset.range (bound x), g₁ (x, i),
    fun x ↦ ∑ i ∈ Finset.range (bound x), g₂ (x, i),
    InSharpP.sum_range_pow hbound_le hbound_fp hg₁,
    InSharpP.sum_range_pow hbound_le hbound_fp hg₂, fun x ↦ ?_⟩
  simp only [hsub, Finset.sum_sub_distrib, Nat.cast_sum]

/-! ### Section 5: Fixed-Length Witness Normal Form for Unary `#P₁` -/

private lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, decide_eq_false (by omega : ¬ n < k)]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Fixed-length normal-form padding for unary `#P₁`: if `φ : ℕ → ℕ` belongs to `InSharpP unaryUnit`
and is not polynomial-time computable (`¬ ComputableInPolyTime unaryUnit encodeBinaryNat φ`), then
there exist a polynomial `r : Polynomial ℕ` and a polynomial-time predicate `P : List Bool → Bool`
such that `ψ (m : ℕ) := (allBoolListsLe m).countP (fun u ↦ decide (u.length = m) && P u)` belongs
to `InSharpP unaryUnit`, is not polynomial-time computable, and satisfies `∀ k, φ k = ψ (r.eval k)`.
-/
theorem InSharpP.exists_fixedLen_of_not_computableInPolyTime {φ : ℕ → ℕ}
    (hφ : InSharpP unaryUnit φ)
    (hnotFP : ¬ ComputableInPolyTime unaryUnit encodeBinaryNat φ) :
    ∃ (r : Polynomial ℕ) (P : List Bool → Bool),
      ComputableInPolyTime (id : List Bool → List Bool) encodeBool P ∧
      let ψ : ℕ → ℕ := fun m ↦ (allBoolListsLe m).countP (fun u ↦ decide (u.length = m) && P u)
      InSharpP unaryUnit ψ ∧
      ¬ ComputableInPolyTime unaryUnit encodeBinaryNat ψ ∧
      ∀ k, φ k = ψ (r.eval k) := by
  rcases inSharpP_iff.mp hφ with ⟨q, V, hV, hc⟩
  -- Step 1: Define the strictly monotone padding polynomial `r` and polynomial-time `recoverK`.
  let r : Polynomial ℕ :=
    Polynomial.X * Polynomial.X + Polynomial.C 2 * Polynomial.X + q + Polynomial.C 2
  have hr_eval : ∀ k, r.eval k = k * k + 2 * k + q.eval k + 2 := fun k ↦ by
    simp [r]
  have hr_strictMono : StrictMono (fun k ↦ r.eval k) := by
    intro a b hab
    have hq_le : q.eval a ≤ q.eval b := q.monotone_eval_nat (le_of_lt hab)
    dsimp only
    rw [hr_eval a, hr_eval b]
    nlinarith
  let recoverK : ℕ → ℕ :=
    fun m ↦ ((List.range (m + 1)).filter (fun k ↦ decide (r.eval k < m))).length
  have hrEvalFP : ComputableInPolyTime unaryUnit unaryUnit (fun k ↦ r.eval k) :=
    (computableInPolyTime_evalPoly_unary unaryUnit r).of_eq fun _ ↦ by simp [length_unaryUnit]
  have hqEvalFP : ComputableInPolyTime unaryUnit unaryUnit (fun k ↦ q.eval k) :=
    (computableInPolyTime_evalPoly_unary unaryUnit q).of_eq fun _ ↦ by simp [length_unaryUnit]
  have hrecoverK_fp : ComputableInPolyTime unaryUnit unaryUnit recoverK :=
    computableInPolyTime_succ_unary.count_lt
      (((psnd.comp hrEvalFP).prodMk pfst).comp computableInPolyTime_lt_unary)
  have hrecoverK_eval : ∀ k, recoverK (r.eval k) = k := by
    intro k
    dsimp only [recoverK]
    have hpred : (fun j ↦ decide (r.eval j < r.eval k)) = (fun j ↦ decide (j < k)) :=
      funext fun j ↦ decide_eq_decide.mpr hr_strictMono.lt_iff_lt
    rw [hpred]
    exact count_range_lt_eq (r.eval k + 1) k (by rw [hr_eval]; omega)
  -- Step 2: Construct the fixed-length polynomial-time predicate `P` and verify `ψ ∈ #P₁`.
  let P : List Bool → Bool := fun u ↦
    let k := recoverK u.length
    decide (r.eval k = u.length) &&
      decide ((normalizeBinaryBits u).length ≠ 0) &&
      decide ((unpadBits u).length ≤ q.eval k) &&
      V (k, unpadBits u)
  have huLen := computableInPolyTime_length idB
  have hk := huLen.comp hrecoverK_fp
  have hnormNe := (peqU (computableInPolyTime_normalizeBinaryBits.comp
    (computableInPolyTime_length idB)) (pconst 0)).not
  have hunpad := computableInPolyTime_unpadBits
  have hunpadLen := hunpad.comp (computableInPolyTime_length idB)
  have hP : ComputableInPolyTime idB encodeBool P :=
    (((peqU (hk.comp hrEvalFP) huLen).and hnormNe).and (pleU hunpadLen (hk.comp hqEvalFP))).and
      ((hk.prodMk hunpad).comp hV)
  let ψ : ℕ → ℕ := fun m ↦ (allBoolListsLe m).countP (fun u ↦ decide (u.length = m) && P u)
  have hψ_sharpP : InSharpP unaryUnit ψ := by
    let encU := encodeProdList unaryUnit idB
    let Vψ : ℕ × List Bool → Bool := fun p ↦ decide (p.2.length = p.1) && P p.2
    have hVψ : ComputableInPolyTime encU encodeBool Vψ :=
      (peqU (psnd.comp (computableInPolyTime_length idB)) pfst).and (psnd.comp hP)
    refine inSharpP_iff.mpr ⟨Polynomial.X, Vψ, hVψ, fun m ↦ ?_⟩
    simp [ψ, Vψ]
  -- Step 3: Biject `φ k` witnesses with fixed-length `P`-accepted strings and deduce `ψ ∉ FP₁`.
  have hφ_eq : ∀ k, φ k = ψ (r.eval k) := by
    intro k
    dsimp only [ψ]
    rw [hc k, countP_allBoolListsLe_eq_natCard, countP_allBoolListsLe_eq_natCard]
    simp only [length_unaryUnit]
    refine Nat.card_congr
      { toFun := fun ⟨w, hw_le, hVw⟩ ↦ by
          let u := padBits (q.eval k) w ++ List.replicate (r.eval k - (q.eval k + 1)) false
          have hq_lt : q.eval k + 1 ≤ r.eval k := by rw [hr_eval]; omega
          have hu_len : u.length = r.eval k := by
            simp only [u, List.length_append, length_padBits hw_le, List.length_replicate]
            omega
          have hu_eq := padBits_append_replicate (q.eval k) (r.eval k - (q.eval k + 1)) w
          have hu_norm : normalizeBinaryBits u = w ++ [true] := by
            dsimp only [u]; rw [hu_eq, normalizeBinaryBits_append_true_replicate]
          have hu_unpad : unpadBits u = w := by
            dsimp only [u]; rw [hu_eq, unpadBits_append_true_replicate]
          refine ⟨u, le_of_eq hu_len, ?_⟩
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, hu_len, hrecoverK_eval, hu_norm,
            hu_unpad, List.length_append, List.length_singleton, hw_le, hVw, and_true, true_and]
          omega
        invFun := fun ⟨u, _, hu⟩ ↦ by
          simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hu
          have hw_le := hu.2.1.2
          have hVu := hu.2.2
          rw [hu.1, hrecoverK_eval] at hw_le hVu
          exact ⟨unpadBits u, hw_le, hVu⟩
        left_inv := fun ⟨w, _, _⟩ ↦ by
          ext1; dsimp only
          rw [padBits_append_replicate, unpadBits_append_true_replicate]
        right_inv := fun ⟨u, _, hu⟩ ↦ by
          simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hu
          have hnorm := hu.2.1.1.2
          have hw_le := hu.2.1.2
          rw [hu.1, hrecoverK_eval] at hw_le
          obtain ⟨_, heq⟩ := exists_unpadBits_eq_of_normalize_ne_nil u hnorm
          ext1; dsimp only
          have hsplit : u.length - ((unpadBits u).length + 1) =
              (q.eval k - (unpadBits u).length) + (r.eval k - (q.eval k + 1)) := by
            rw [hu.1]
            have hq_lt : q.eval k + 1 ≤ r.eval k := by rw [hr_eval]; omega
            omega
          conv_rhs => rw [heq, hsplit, ← padBits_append_replicate] }
  have hψ_notFP : ¬ ComputableInPolyTime unaryUnit encodeBinaryNat ψ := by
    intro hψFP
    apply hnotFP
    exact (hrEvalFP.comp hψFP).of_eq fun k ↦ (hφ_eq k).symm
  exact ⟨r, P, hP, hψ_sharpP, hψ_notFP, hφ_eq⟩

-- Non-vacuity witness: `GapP` contains genuinely negative-valued signed functions.
example : InGapP encodeBinaryNat (fun n : ℕ ↦ (n : ℤ) - 1) :=
  (InSharpP.inGapP (ComputableInPolyTime.inSharpP (computableInPolyTime_id encodeBinaryNat))).sub
    (inGapP_const encodeBinaryNat 1)

end PaperLib.Computability
