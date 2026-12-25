module

public import Mathlib.Data.Finset.Sort
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.SharpP

import Mathlib.Basic.Finite.Sum
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Enumeration Problems and Parsimonious Reductions

An *enumeration problem* `P : α → Finset σ` assigns to every instance `a : α` a finite set of
solutions `P a`. A *parsimonious reduction* between enumeration problems `P₁` and `P₂` consists of
a polynomial-time instance transformation `f : α → β` and a polynomial-time solution-recovery map
`g : α × τ → σ` such that for every instance `a : α`, `y ↦ g (a, y)` maps `P₂ (f a)` bijectively
onto `P₁ a`.

This module develops the preorder and equivalence theory of parsimonious enumeration reductions on
finite-alphabet multi-stack Turing machines (`PaperLib.Computability.MultiTapePolyTime`), connects
them to counting parsimonious reductions, and provides canonical sorted-list encodings
`encFinsetNat` and `encFinsetPairNat` for finite-set solution spaces with polynomial-time sorting
and deduplication certificates. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Complexity.EnumerationProblem`: an enumeration problem `α → Finset σ` assigning a finite
  solution set to each instance.
- `PaperLib.Complexity.ParsimoniousReducible`: parsimonious counting reducibility between
  counting functions `f : α → ℕ` and `g : β → ℕ`.
- `PaperLib.Complexity.EnumParsimoniousReducible`: parsimonious polynomial-time reducibility between
  enumeration problems via `(f, g)` with `Set.BijOn (fun y ↦ g (a, y)) (P₂ (f a)) (P₁ a)`.
- `PaperLib.Complexity.EnumParsimoniousEquiv`: mutual parsimonious reducibility between enumeration
  problems.
- `PaperLib.Complexity.encFinsetNat`, `PaperLib.Complexity.lexNatPair`,
  `PaperLib.Complexity.encFinsetPairNat`: canonical sorted-list binary encodings for `Finset ℕ` and
  `Finset (ℕ × ℕ)`.

## Main results

- `PaperLib.Complexity.EnumParsimoniousReducible.refl`,
  `PaperLib.Complexity.EnumParsimoniousReducible.trans`: parsimonious enumeration reducibility is a
  preorder.
- `PaperLib.Complexity.EnumParsimoniousEquiv.refl`,
  `PaperLib.Complexity.EnumParsimoniousEquiv.symm`,
  `PaperLib.Complexity.EnumParsimoniousEquiv.trans`: parsimonious equivalence is an equivalence
  relation.
- `PaperLib.Complexity.EnumParsimoniousReducible.exists_card_eq`,
  `PaperLib.Complexity.EnumParsimoniousReducible.parsimoniousReducible_card`: parsimonious
  enumeration reductions preserve solution counts and induce counting `ParsimoniousReducible`
  reductions.
- `PaperLib.Complexity.computableInPolyTime_finsetNat_sort`,
  `PaperLib.Complexity.computableInPolyTime_toFinsetNat`,
  `PaperLib.Complexity.computableInPolyTime_finsetPairNat_sort`,
  `PaperLib.Complexity.computableInPolyTime_toFinsetPairNat`: polynomial-time encoding and decoding
  between lists and canonically encoded `Finset`s.

## References

- F. Capelli and Y. Strozecki, *Incremental delay enumeration: Space and time*, Discrete Applied
  Mathematics 268 (2019), 179–190, doi:10.1016/j.dam.2018.06.038.
- N. Creignou, M. Kröll, R. Pichler, S. Skritek, and H. Vollmer, *A complexity theory for hard
  enumeration problems*, Discrete Applied Mathematics 268 (2019), 191–209,
  doi:10.1016/j.dam.2019.02.025.

## Tags

enumeration complexity, parsimonious reduction, output-polynomial enumeration, finite set encoding
-/

public section

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

namespace PaperLib.Complexity

/-- Canonical LSB-first binary embedding of natural numbers. -/
def parsimEncNat : ℕ ↪ List Bool where
  toFun := encodeBinaryNat
  inj' := encodeBinaryNat_injective

@[simp]
theorem parsimEncNat_apply (n : ℕ) : parsimEncNat n = encodeBinaryNat n := by rfl

private theorem pairFst {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.fst : α × β → α) (encPair eA eB) eA :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp pfst

private theorem pairSnd {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) :
    MultiTapePolyTime (Prod.snd : α × β → β) (encPair eA eB) eB :=
  (instHasCslibEncodingProd (ea := fun a => eA a) (eb := fun b => eB b)).of_cslib.comp psnd

private theorem pairMk {α β γ : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {eC : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hf : MultiTapePolyTime f eA eB) (hg : MultiTapePolyTime g eA eC) :
    MultiTapePolyTime (fun x => (f x, g x)) eA (encPair eB eC) :=
  (hf.prodMk hg).comp
    (instHasCslibEncodingProd (ea := fun b => eB b) (eb := fun c => eC c)).to_cslib

section Reductions

/-- An *enumeration problem* assigns to every input instance `a : α` a finite set of solutions in
`σ`. -/
abbrev EnumerationProblem (α σ : Type*) : Type _ := α → Finset σ

/-- Counting parsimonious reducibility: `f` reduces parsimoniously to `g` via a polynomial-time
map `r : α → β` satisfying `f a = g (r a)` for all `a`. -/
@[expose] def ParsimoniousReducible {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ r : α → β, MultiTapePolyTime r encA encB ∧ ∀ a : α, f a = g (r a)

/-- **Parsimonious reduction between enumeration problems.** `P₁` reduces parsimoniously to `P₂`
when there exist polynomial-time computable maps `f : α → β` and `g : α × τ → σ` such that for
every instance `a : α`, `y ↦ g (a, y)` is a bijection from `P₂ (f a)` onto `P₁ a`. -/
@[expose] def EnumParsimoniousReducible {α β σ τ : Type}
    (encA : α ↪ List Bool) (encSA : σ ↪ List Bool)
    (encB : β ↪ List Bool) (encSB : τ ↪ List Bool)
    (P₁ : EnumerationProblem α σ) (P₂ : EnumerationProblem β τ) : Prop :=
  ∃ (f : α → β) (g : α × τ → σ),
    MultiTapePolyTime f encA encB ∧
    MultiTapePolyTime g (encPair encA encSB) encSA ∧
    ∀ a : α, Set.BijOn (fun y ↦ g (a, y)) (P₂ (f a) : Set τ) (P₁ a : Set σ)

/-- **Parsimonious equivalence** between two enumeration problems: mutual parsimonious
reducibility in both directions. -/
@[expose] def EnumParsimoniousEquiv {α β σ τ : Type}
    (encA : α ↪ List Bool) (encSA : σ ↪ List Bool)
    (encB : β ↪ List Bool) (encSB : τ ↪ List Bool)
    (P₁ : EnumerationProblem α σ) (P₂ : EnumerationProblem β τ) : Prop :=
  EnumParsimoniousReducible encA encSA encB encSB P₁ P₂ ∧
  EnumParsimoniousReducible encB encSB encA encSA P₂ P₁

variable {α β γ σ τ ω : Type}
  {encA : α ↪ List Bool} {encSA : σ ↪ List Bool}
  {encB : β ↪ List Bool} {encSB : τ ↪ List Bool}
  {encC : γ ↪ List Bool} {encSC : ω ↪ List Bool}
  {P₁ : EnumerationProblem α σ} {P₂ : EnumerationProblem β τ} {P₃ : EnumerationProblem γ ω}

/-- Every enumeration problem reduces parsimoniously to itself via the identity map and second
projection. -/
@[refl]
theorem EnumParsimoniousReducible.refl (encA : α ↪ List Bool) (encSA : σ ↪ List Bool)
    (P₁ : EnumerationProblem α σ) :
    EnumParsimoniousReducible encA encSA encA encSA P₁ P₁ :=
  ⟨id, Prod.snd, computableInPolyTime_id encA, pairSnd encA encSA, fun _ ↦ Set.bijOn_id _⟩

/-- **Parsimonious enumeration reductions compose.** -/
@[trans]
theorem EnumParsimoniousReducible.trans
    (h₁₂ : EnumParsimoniousReducible encA encSA encB encSB P₁ P₂)
    (h₂₃ : EnumParsimoniousReducible encB encSB encC encSC P₂ P₃) :
    EnumParsimoniousReducible encA encSA encC encSC P₁ P₃ := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hbij₁⟩ := h₁₂
  obtain ⟨f₂, g₂, hf₂, hg₂, hbij₃⟩ := h₂₃
  refine ⟨f₂ ∘ f₁, fun p ↦ g₁ (p.1, g₂ (f₁ p.1, p.2)), hf₁.comp hf₂, ?_, fun a ↦ ?_⟩
  · have hfst := pairFst encA encSC
    have hsnd := pairSnd encA encSC
    exact (pairMk hfst ((pairMk (hfst.comp hf₁) hsnd).comp hg₂)).comp hg₁
  · exact (hbij₁ a).comp (hbij₃ (f₁ a))

/-- A parsimonious enumeration reduction preserves exact solution cardinalities on every instance.
-/
theorem EnumParsimoniousReducible.exists_card_eq
    (h : EnumParsimoniousReducible encA encSA encB encSB P₁ P₂) :
    ∃ f : α → β, MultiTapePolyTime f encA encB ∧ ∀ a : α, (P₁ a).card = (P₂ (f a)).card := by
  obtain ⟨f, g, hf, -, hbij⟩ := h
  refine ⟨f, hf, fun a ↦ ?_⟩
  exact (Finset.card_bij (fun y _ ↦ g (a, y))
    (fun y hy ↦ (hbij a).mapsTo hy)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ (hbij a).injOn hy₁ hy₂ heq)
    (fun x hx ↦ let ⟨y, hy, hyx⟩ := (hbij a).surjOn hx; ⟨y, hy, hyx⟩)).symm

/-- Every parsimonious enumeration reduction induces a counting `ParsimoniousReducible` reduction on
solution cardinalities. -/
theorem EnumParsimoniousReducible.parsimoniousReducible_card
    (h : EnumParsimoniousReducible encA encSA encB encSB P₁ P₂) :
    ParsimoniousReducible encA encB (fun a ↦ (P₁ a).card) (fun b ↦ (P₂ b).card) := by
  obtain ⟨f, hf, hcard⟩ := h.exists_card_eq
  exact ⟨f, hf, hcard⟩

/-- Reflexivity of `EnumParsimoniousEquiv`. -/
@[refl]
theorem EnumParsimoniousEquiv.refl (encA : α ↪ List Bool) (encSA : σ ↪ List Bool)
    (P₁ : EnumerationProblem α σ) :
    EnumParsimoniousEquiv encA encSA encA encSA P₁ P₁ :=
  ⟨.refl encA encSA P₁, .refl encA encSA P₁⟩

/-- Symmetry of `EnumParsimoniousEquiv`. -/
@[symm]
theorem EnumParsimoniousEquiv.symm
    (h : EnumParsimoniousEquiv encA encSA encB encSB P₁ P₂) :
    EnumParsimoniousEquiv encB encSB encA encSA P₂ P₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `EnumParsimoniousEquiv`. -/
@[trans]
theorem EnumParsimoniousEquiv.trans
    (h₁₂ : EnumParsimoniousEquiv encA encSA encB encSB P₁ P₂)
    (h₂₃ : EnumParsimoniousEquiv encB encSB encC encSC P₂ P₃) :
    EnumParsimoniousEquiv encA encSA encC encSC P₁ P₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end Reductions

/-! ### Internal Framed-List Deduplication and Rank-Sorting Engine -/

section FramedListSort

private def encodeFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) : List Bool :=
  xs.flatMap fun x => (enc x).flatMap (fun b => [true, b]) ++ [false, false]

private theorem encodeFramed_cons {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    encodeFramed enc (x :: xs) =
      ((enc x).flatMap (fun b => [true, b]) ++ [false, false]) ++ encodeFramed enc xs := by
  simp [encodeFramed]

private theorem length_pairFlatMap (w : List Bool) :
    (w.flatMap fun b => [true, b]).length = 2 * w.length := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ => rfl
  simp [length_flatMap_const h2, Nat.mul_comm]

private theorem pairFlatMap_getD (w : List Bool) {q : ℕ} (hq : q < w.length) :
    (w.flatMap fun b => [true, b]).getD (2 * q) false = true ∧
    (w.flatMap fun b => [true, b]).getD (2 * q + 1) false = w[q]'hq := by
  have h2 : ∀ b : Bool, ([true, b] : List Bool).length = 2 := fun _ => rfl
  have h0 := getD_flatMap_const h2 w false hq (j := 0) (by omega)
  have h1 := getD_flatMap_const h2 w false hq (j := 1) (by omega)
  simpa [Nat.mul_comm] using And.intro h0 h1

private theorem encodeFramed_pair_props {α : Type} (enc : α ↪ List Bool) (x : α) (xs : List α) :
    let m := (enc x).length
    let L := encodeFramed enc (x :: xs)
    (encodeFramed enc xs).length % 2 = 0 ∧
    L.length / 2 = m + 1 + (encodeFramed enc xs).length / 2 ∧
    (∀ (q : ℕ) (hq : q < m), L.getD (2 * q) false = true ∧
      L.getD (2 * q + 1) false = (enc x)[q]'hq) ∧
    L.getD (2 * m) false = false ∧
    (∀ q, L.getD (2 * (m + 1 + q)) false = (encodeFramed enc xs).getD (2 * q) false ∧
          L.getD (2 * (m + 1 + q) + 1) false = (encodeFramed enc xs).getD (2 * q + 1) false) := by
  have heven : ∀ (ys : List α), (encodeFramed enc ys).length % 2 = 0 := by
    intro ys; induction ys with
    | nil => simp [encodeFramed]
    | cons y ys ih =>
      simp only [encodeFramed_cons, List.length_append, length_pairFlatMap, List.length_cons,
        List.length_nil]
      omega
  have hblk_len : ((enc x).flatMap (fun b => [true, b]) ++ [false, false]).length =
      2 * (enc x).length + 2 := by
    rw [List.length_append, length_pairFlatMap]; rfl
  refine ⟨heven xs, ?_, ?_, ?_, ?_⟩
  · simp only [encodeFramed_cons, List.length_append, hblk_len]; have := heven xs; omega
  · intro q hq
    have hlt : 2 * q + 1 < ((enc x).flatMap fun b => [true, b]).length := by
      rw [length_pairFlatMap]; omega
    rcases pairFlatMap_getD (enc x) hq with ⟨h0, h1⟩
    have hL : encodeFramed enc (x :: xs) =
        (enc x).flatMap (fun b => [true, b]) ++ ([false, false] ++ encodeFramed enc xs) := by
      simp [encodeFramed_cons, List.append_assoc]
    rw [hL]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, h0]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD, h1]
  · have hL : encodeFramed enc (x :: xs) =
        (enc x).flatMap (fun b => [true, b]) ++ ([false, false] ++ encodeFramed enc xs) := by
      simp [encodeFramed_cons, List.append_assoc]
    rw [hL, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [length_pairFlatMap]), length_pairFlatMap, Nat.sub_self]
    rfl
  · intro q
    rw [encodeFramed_cons]
    constructor
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hblk_len]; omega), hblk_len,
        show 2 * ((enc x).length + 1 + q) - (2 * (enc x).length + 2) = 2 * q by omega]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hblk_len]; omega), hblk_len,
        show 2 * ((enc x).length + 1 + q) + 1 - (2 * (enc x).length + 2) = 2 * q + 1 by omega]

private theorem rawDelimCount_encodeFramed_length {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    rawDelimCount (encodeFramed enc xs) ((encodeFramed enc xs).length / 2) = xs.length := by
  induction xs with
  | nil => simp [encodeFramed, rawDelimCount]
  | cons x xs ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := encodeFramed_pair_props enc x xs
    set m := (enc x).length
    set L := encodeFramed enc (x :: xs)
    have hpre : ((List.range m).filter fun q => !(L.getD (2 * q) false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [(hbit q (List.mem_range.mp hq)).1]; decide
    have hmid : ([m].filter fun q => !(L.getD (2 * q) false)).length = 1 := by
      rw [List.filter_cons, List.filter_nil, hdel]; rfl
    have hpost : (((List.range ((encodeFramed enc xs).length / 2)).map (m + 1 + ·)).filter
        fun q => !(L.getD (2 * q) false)).length = xs.length := by
      rw [List.filter_map, List.length_map, ← ih]; congr 1
      exact List.filter_congr fun q _ => by rw [Function.comp_apply, (hrest q).1]
    simp only [rawDelimCount]
    rw [hdiv, List.range_add, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append, hpre, hmid, hpost, List.length_cons]
    omega

private theorem rawExtractBits_encodeFramed {α : Type} (enc : α ↪ List Bool) (xs : List α) (k : ℕ) :
    rawExtractBits (encodeFramed enc xs) k =
      match xs[k]? with | some x => enc x | none => [] := by
  induction xs generalizing k with
  | nil => simp [encodeFramed, rawExtractBits]
  | cons x xs ih =>
    obtain ⟨_, hdiv, hbit, hdel, hrest⟩ := encodeFramed_pair_props enc x xs
    set m := (enc x).length
    set L := encodeFramed enc (x :: xs)
    have hdc_pre : ∀ p ≤ m, rawDelimCount L p = 0 := fun p hp => by
      rw [rawDelimCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq; rw [(hbit q (lt_of_lt_of_le (List.mem_range.mp hq) hp)).1]; decide
    have hdc_post : ∀ q, rawDelimCount L (m + 1 + q) =
        1 + rawDelimCount (encodeFramed enc xs) q := fun q => by
      simp only [rawDelimCount]
      rw [List.range_add, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have h0 : ((List.range m).filter fun r => !(L.getD (2 * r) false)).length = 0 := by
        simpa [rawDelimCount] using hdc_pre m le_rfl
      have h1 : ([m].filter fun r => !(L.getD (2 * r) false)).length = 1 := by
        rw [List.filter_cons, List.filter_nil, hdel]; rfl
      have h2 : (((List.range q).map (m + 1 + ·)).filter
          fun r => !(L.getD (2 * r) false)).length = rawDelimCount (encodeFramed enc xs) q := by
        rw [List.filter_map, List.length_map]; simp only [rawDelimCount]; congr 1
        exact List.filter_congr fun r _ => by rw [Function.comp_apply, (hrest r).1]
      rw [h0, h1, h2, Nat.zero_add]; rfl
    rw [rawExtractBits, hdiv, List.range_add, List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    have hmid : (if L.getD (2 * m) false && decide (rawDelimCount L m = k) then
        [L.getD (2 * m + 1) false] else []) = [] := by rw [hdel]; simp
    rw [hmid, List.append_nil]
    cases k with
    | zero =>
      have hpre : ((List.range m).flatMap fun p =>
          if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
            [L.getD (2 * p + 1) false] else []) = enc x := by
        have hmap : ∀ p ∈ List.range m,
            (if L.getD (2 * p) false && decide (rawDelimCount L p = 0) then
              [L.getD (2 * p + 1) false] else []) = [(enc x).getD p false] := by
          intro p hp
          have hpm : p < m := List.mem_range.mp hp
          rcases hbit p hpm with ⟨hb0, hb1⟩
          rw [hb0, hdc_pre p hpm.le, hb1, List.getD_eq_getElem _ _ hpm]; rfl
        rw [List.flatMap_congr hmap]
        have hrec : ∀ w : List Bool,
            (List.range w.length).flatMap (fun p => [w.getD p false]) = w := by
          intro w; induction w with
          | nil => simp
          | cons b bs ihw =>
            rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
            simpa using ihw
        exact hrec (enc x)
      have hpost : ((List.range ((encodeFramed enc xs).length / 2)).flatMap fun q =>
          if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = 0) then
            [L.getD (2 * (m + 1 + q) + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro q _; rw [hdc_post q]; simp
      rw [hpre, hpost, List.append_nil]; rfl
    | succ k' =>
      have hpre : ((List.range m).flatMap fun p =>
          if L.getD (2 * p) false && decide (rawDelimCount L p = k' + 1) then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdc_pre p (Nat.le_of_lt (List.mem_range.mp hp))]; simp
      have hpost : ((List.range ((encodeFramed enc xs).length / 2)).flatMap fun q =>
          if L.getD (2 * (m + 1 + q)) false && decide (rawDelimCount L (m + 1 + q) = k' + 1) then
            [L.getD (2 * (m + 1 + q) + 1) false] else []) =
          rawExtractBits (encodeFramed enc xs) k' := by
        rw [rawExtractBits]
        refine List.flatMap_congr fun q _ => ?_
        rw [(hrest q).1, (hrest q).2, hdc_post q]
        have hpred : (1 + rawDelimCount (encodeFramed enc xs) q = k' + 1) ↔
            (rawDelimCount (encodeFramed enc xs) q = k') := by omega
        simp [hpred]
      rw [hpre, hpost, List.nil_append, ih k']; rfl

private theorem encList_eq_flatMap {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    encList enc xs = xs.flatMap fun x => frameBits (enc x) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [encList_cons, ih]

private theorem computableInPolyTime_frameBits_raw :
    ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  have hblk : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun q : List Bool × ℕ => [true, q.1.getD q.2 false]) :=
    polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst []))
  have hbuild := (plen (computableInPolyTime_id _)).build_flatMap_bool hblk
  exact (papp hbuild (pconst [false])).of_eq fun w => by
    simp only [frameBits, id_eq]
    congr 1
    induction w with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg ([true, b] ++ ·) ih

private theorem encList_length_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length := by
  have hbr : HasCslibEncoding (encodeFramed enc) (encList enc) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have hraw : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool => rawDelimCount L (L.length / 2)) :=
    ((computableInPolyTime_id _).prodMk
      (pdiv (plen (computableInPolyTime_id _)) (pconst 2))).comp computableInPolyTime_rawDelimCount
  exact hbr.of_cslib.comp
    (computableInPolyTime_reencode_along hraw (encodeFramed enc) (fun _ => rfl)
      fun xs => congrArg unaryUnit (rawDelimCount_encodeFramed_length enc xs).symm)

private theorem encList_getD_poly {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ => p.1.getD p.2 d) := by
  have hbr : HasCslibEncoding (encodeFramed enc) (encList enc) :=
    HasCslibEncoding.of_framedList fun _ => rfl
  have hpair : ComputableInPolyTime (encodeProdList (encList enc) unaryUnit)
      (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (fun p : List α × ℕ => (encodeFramed enc p.1, p.2)) :=
    (pfst.comp (hbr.of_cslib.comp (computableInPolyTime_encode_raw _))).prodMk psnd
  have hcond : ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) encodeBool
      (fun p : List α × ℕ => decide (p.2 < p.1.length)) :=
    plt psnd (pfst.comp (encList_length_poly enc))
  have hite := ComputableInPolyTime.ite hcond (hpair.comp computableInPolyTime_rawExtractBits)
    (pconst (enc d))
  exact computableInPolyTime_of_encode_eq hite fun p => by
    dsimp only [Function.comp_apply, id_eq]
    by_cases h : p.2 < p.1.length
    · simp only [h, decide_true, ↓reduceIte, rawExtractBits_encodeFramed,
        List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]

private theorem flatMap_ite_unique {α β : Type*} {L : List α} (hnd : L.Nodup)
    (P : α → Bool) (f : α → List β) {i₀ : α} (hi₀ : i₀ ∈ L)
    (huniq : ∀ i ∈ L, P i = true ↔ i = i₀) :
    L.flatMap (fun i => if P i then f i else []) = f i₀ := by
  induction L with
  | nil => exact absurd hi₀ List.not_mem_nil
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    by_cases ha : a = i₀
    · subst ha
      have hPa : P a = true := (huniq a List.mem_cons_self).mpr rfl
      have hrest : L.flatMap (fun i => if P i then f i else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro i hi
        have hne : i ≠ a := fun heq => hnd.1 (heq ▸ hi)
        have hPf : P i = false := Bool.eq_false_iff.mpr fun ht =>
          hne ((huniq i (List.mem_cons_of_mem a hi)).mp ht)
        simp [hPf]
      simp [hPa, hrest]
    · have hPa : P a = false := Bool.eq_false_iff.mpr fun ht =>
        ha ((huniq a List.mem_cons_self).mp ht)
      have hi₀' : i₀ ∈ L := (List.mem_cons.mp hi₀).resolve_left (Ne.symm ha)
      simp only [hPa, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih hnd.2 hi₀' fun i hi => huniq i (List.mem_cons_of_mem a hi)

private theorem computableInPolyTime_toFinset_sort {α γ : Type} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    {encIn : γ ↪ List Bool} {enc : α ↪ List Bool} (d : α) {l : γ → List α}
    (hl : MultiTapePolyTime l encIn (encList enc))
    (hEq : ComputableInPolyTime (encodeProdList enc enc) encodeBool (fun p => decide (p.1 = p.2)))
    (hRel : ComputableInPolyTime (encodeProdList enc enc) encodeBool (fun p => decide (r p.1 p.2)))
      :
    MultiTapePolyTime (fun x => (l x).toFinset.sort r) encIn (encList enc) := by
  let isFirst (xs : List α) (i : ℕ) : Bool :=
    (List.range i).all fun j => !decide (xs.getD j d = xs.getD i d)
  let strictLt (a b : α) : Bool := decide (r a b) && !decide (a = b)
  let rank (xs : List α) (i : ℕ) : ℕ :=
    ((List.range xs.length).filter fun j =>
      isFirst xs j && strictLt (xs.getD j d) (xs.getD i d)).length
  let numDist (xs : List α) : ℕ := ((List.range xs.length).filter fun i => isFirst xs i).length
  let emitK (xs : List α) (k : ℕ) : List Bool :=
    (List.range xs.length).flatMap fun i =>
      if isFirst xs i && decide (rank xs i = k) then frameBits (enc (xs.getD i d)) else []
  let sortRaw (xs : List α) : List Bool := (List.range (numDist xs)).flatMap fun k => emitK xs k
  have hLen : ComputableInPolyTime encIn unaryUnit (fun x => (l x).length) :=
    hl.comp (encList_length_poly enc)
  have hGet : ComputableInPolyTime (encodeProdList encIn unaryUnit) enc
      (fun q : γ × ℕ => (l q.1).getD q.2 d) :=
    ((pfst.comp hl).prodMk psnd).comp (encList_getD_poly enc d)
  have hStrict : ComputableInPolyTime (encodeProdList enc enc) encodeBool
      (fun p => strictLt p.1 p.2) := hRel.and hEq.not
  have hIsFirst : ComputableInPolyTime (encodeProdList encIn unaryUnit) encodeBool
      (fun q : γ × ℕ => isFirst (l q.1) q.2) :=
    psnd.forall_lt
      ((((pfst.comp pfst).prodMk psnd).comp hGet |>.prodMk (pfst.comp hGet)).comp hEq.not)
  have hRank : ComputableInPolyTime (encodeProdList encIn unaryUnit) unaryUnit
      (fun q : γ × ℕ => rank (l q.1) q.2) :=
    (pfst.comp hLen).count_lt
      (((((pfst.comp pfst).prodMk psnd).comp hIsFirst)).and
        ((((pfst.comp pfst).prodMk psnd).comp hGet |>.prodMk (pfst.comp hGet)).comp hStrict))
  have hNumDist : ComputableInPolyTime encIn unaryUnit (fun x => numDist (l x)) :=
    hLen.count_lt hIsFirst
  let eK := encodeProdList encIn unaryUnit
  let eKI := encodeProdList eK unaryUnit
  have hEmitBody : ComputableInPolyTime eKI (id : List Bool → List Bool)
      (fun q : (γ × ℕ) × ℕ =>
        if isFirst (l q.1.1) q.2 && decide (rank (l q.1.1) q.2 = q.1.2) then
          frameBits (enc ((l q.1.1).getD q.2 d))
        else []) :=
    ComputableInPolyTime.ite
      ((((pfst.comp pfst).prodMk psnd).comp hIsFirst).and
        (peq (((pfst.comp pfst).prodMk psnd).comp hRank) (pfst.comp psnd)))
      ((((pfst.comp pfst).prodMk psnd).comp hGet).comp
        ((computableInPolyTime_encode_raw enc).comp computableInPolyTime_frameBits_raw))
      (pconst [])
  have hEmitK : ComputableInPolyTime eK (id : List Bool → List Bool)
      (fun q : γ × ℕ => emitK (l q.1) q.2) :=
    (pfst.comp hLen).build_flatMap_bool hEmitBody
  have hSortRaw : ComputableInPolyTime encIn (id : List Bool → List Bool)
      (fun x => sortRaw (l x)) :=
    hNumDist.build_flatMap_bool hEmitK
  refine computableInPolyTime_of_encode_eq hSortRaw fun x => ?_
  dsimp only [id_eq]
  symm
  set xs := l x
  set s := xs.toFinset.sort r
  let I : Finset ℕ := (Finset.range xs.length).filter fun i => isFirst xs i = true
  have hI_mem : ∀ i, i ∈ I ↔ i < xs.length ∧ ∀ j < i, xs.getD j d ≠ xs.getD i d := fun i => by
    simp only [I, Finset.mem_filter, Finset.mem_range, isFirst, List.all_eq_true, List.mem_range,
      Bool.not_eq_true', decide_eq_false_iff_not]
  have hI_inj : ∀ i₁ ∈ I, ∀ i₂ ∈ I, xs.getD i₁ d = xs.getD i₂ d → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (((hI_mem i₂).mp hi₂).2 i₁ hlt)
    · rfl
    · exact absurd heq.symm (((hI_mem i₁).mp hi₁).2 i₂ hgt)
  have hI_surj : ∀ a ∈ xs.toFinset, ∃ i ∈ I, xs.getD i d = a := by
    intro a ha
    have hex : ∃ i, i < xs.length ∧ xs.getD i d = a := by
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp ha) with ⟨i, hi, rfl⟩
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
    classical
    refine ⟨Nat.find hex, (hI_mem _).mpr ⟨(Nat.find_spec hex).1, fun j hj heq => ?_⟩,
      (Nat.find_spec hex).2⟩
    exact Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, heq.trans (Nat.find_spec hex).2⟩
  have hI_maps : ∀ i ∈ I, xs.getD i d ∈ xs.toFinset := by
    intro i hi
    have hlt := ((hI_mem i).mp hi).1
    rw [List.mem_toFinset, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  have hNumDist_eq : numDist xs = s.length := by
    have h1 : numDist xs = I.card := by
      dsimp only [numDist]
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext i; simp [I]
    have h2 : I.card = xs.toFinset.card :=
      Finset.card_bij (fun i _ => xs.getD i d) hI_maps hI_inj fun a ha =>
        let ⟨i, hi, hia⟩ := hI_surj a ha; ⟨i, hi, hia⟩
    rw [h1, h2, Finset.length_sort]
  have hRank_eq : ∀ i ∈ I,
      rank xs i = (xs.toFinset.filter fun b => r b (xs.getD i d) ∧ b ≠ xs.getD i d).card := by
    intro i hi
    have h1 : rank xs i = (I.filter fun j => strictLt (xs.getD j d) (xs.getD i d) = true).card := by
      dsimp only [rank]
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
        Finset.mem_filter, Finset.mem_range, I]
      tauto
    rw [h1]
    refine Finset.card_bij (fun j _ => xs.getD j d) (fun j hj => ?_)
      (fun j₁ hj₁ j₂ hj₂ heq => hI_inj j₁ (Finset.mem_filter.mp hj₁).1
        j₂ (Finset.mem_filter.mp hj₂).1 heq) (fun b hb => ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hjI, hlt⟩
      simp only [strictLt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hlt
      exact Finset.mem_filter.mpr ⟨hI_maps j hjI, hlt⟩
    · rcases Finset.mem_filter.mp hb with ⟨hbmem, hrb, hbne⟩
      rcases hI_surj b hbmem with ⟨j, hjI, hjb⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨hjI, ?_⟩, hjb⟩
      simp only [strictLt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, hjb]
      exact ⟨hrb, hbne⟩
  have hSort_lt_card : ∀ k (hk : k < s.length),
      (xs.toFinset.filter fun b => r b (s[k]'hk) ∧ b ≠ s[k]'hk).card = k := by
    intro k hk
    have hpw := List.pairwise_iff_getElem.mp (xs.toFinset.pairwise_sort r)
    have hnd := List.nodup_iff_injective_getElem.mp (xs.toFinset.sort_nodup r)
    have hbij : (Finset.range k).card =
        (xs.toFinset.filter fun b => r b (s[k]'hk) ∧ b ≠ s[k]'hk).card := by
      refine Finset.card_bij (fun j hj => s[j]'(lt_trans (Finset.mem_range.mp hj) hk))
        (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ heq => ?_) (fun b hb => ?_)
      · have hjk : j < k := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨(Finset.mem_sort r).mp (List.getElem_mem _),
          hpw j k (lt_trans hjk hk) hk hjk, fun heq => ?_⟩
        have := Fin.mk.inj (hnd (a₁ := ⟨j, lt_trans hjk hk⟩) (a₂ := ⟨k, hk⟩) heq)
        omega
      · exact Fin.mk.inj (hnd (a₁ := ⟨j₁, lt_trans (Finset.mem_range.mp hj₁) hk⟩)
          (a₂ := ⟨j₂, lt_trans (Finset.mem_range.mp hj₂) hk⟩) heq)
      · rcases Finset.mem_filter.mp hb with ⟨hbmem, hrb, hbne⟩
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort r).mpr hbmem) with ⟨j, hj, rfl⟩
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        by_contra hge
        have hkj : k < j := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
          · exact absurd rfl hbne
          · exact hlt
        exact hbne (Std.Antisymm.antisymm _ _ hrb (hpw k j hk hj hkj))
    simpa using hbij.symm
  have hEmit_eq : ∀ k (hk : k < s.length), emitK xs k = frameBits (enc (s[k]'hk)) := by
    intro k hk
    have hmem : s[k]'hk ∈ xs.toFinset := (Finset.mem_sort r).mp (List.getElem_mem hk)
    rcases hI_surj _ hmem with ⟨i₀, hi₀I, hi₀eq⟩
    have hi₀_mem : i₀ ∈ List.range xs.length := List.mem_range.mpr ((hI_mem i₀).mp hi₀I).1
    have huniq : ∀ i ∈ List.range xs.length,
        (isFirst xs i && decide (rank xs i = k)) = true ↔ i = i₀ := by
      intro i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hf, hrk⟩
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.mem_range.mp hi), hf⟩
        have hi_mem : xs.getD i d ∈ s := (Finset.mem_sort r).mpr (hI_maps i hiI)
        rcases List.mem_iff_getElem.mp hi_mem with ⟨k', hk', hk'eq⟩
        have hrk' : rank xs i = k' := by
          rw [hRank_eq i hiI, ← hk'eq]; exact hSort_lt_card k' hk'
        have hkk' : k' = k := hrk'.symm.trans hrk
        subst hkk'
        exact hI_inj i hiI i₀ hi₀I (hk'eq.symm.trans hi₀eq.symm)
      · intro heq; subst heq
        refine ⟨(Finset.mem_filter.mp hi₀I).2, ?_⟩
        rw [hRank_eq i hi₀I, hi₀eq]
        exact hSort_lt_card k hk
    have hfl := flatMap_ite_unique List.nodup_range
      (fun i => isFirst xs i && decide (rank xs i = k))
      (fun i => frameBits (enc (xs.getD i d))) hi₀_mem huniq
    change (List.range xs.length).flatMap
      (fun i => if isFirst xs i && decide (rank xs i = k) then frameBits (enc (xs.getD i d))
        else []) = frameBits (enc (s[k]'hk))
    rw [hfl, hi₀eq]
  rw [show sortRaw xs = (List.range s.length).flatMap fun k => emitK xs k by
    simp only [sortRaw, hNumDist_eq]]
  rw [encList_eq_flatMap]
  have hrec : ∀ (ys : List α),
      (List.range ys.length).flatMap (fun k => frameBits (enc (ys.getD k d))) =
        ys.flatMap fun a => frameBits (enc a) := by
    intro ys
    induction ys with
    | nil => simp
    | cons a ys ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simpa using congrArg (frameBits (enc a) ++ ·) ih
  rw [← hrec s]
  refine List.flatMap_congr fun k hk => ?_
  have hk' : k < s.length := List.mem_range.mp hk
  rw [hEmit_eq k hk', List.getD_eq_getElem _ _ hk']

end FramedListSort

section FinsetEncodings

/-- Canonical binary encoding of a finite set `T : Finset ℕ` as the framed list of its elements
sorted in increasing order. -/
def encFinsetNat : Finset ℕ ↪ List Bool where
  toFun T := encList parsimEncNat (T.sort (· ≤ ·))
  inj' T₁ T₂ h := by
    have hsort := (encList parsimEncNat).injective h
    have h₁ : (T₁.sort (· ≤ ·)).toFinset = T₁ := T₁.sort_toFinset (· ≤ ·)
    have h₂ : (T₂.sort (· ≤ ·)).toFinset = T₂ := T₂.sort_toFinset (· ≤ ·)
    rw [← h₁, ← h₂, hsort]

/-- Evaluating `encFinsetNat` produces the encoded sorted list of `T`. -/
@[simp]
theorem encFinsetNat_apply (T : Finset ℕ) :
    encFinsetNat T = encList parsimEncNat (T.sort (· ≤ ·)) := by rfl

/-- Reading a `Finset ℕ` as its sorted list `T.sort (· ≤ ·)` is polynomial-time. -/
theorem computableInPolyTime_finsetNat_sort :
    MultiTapePolyTime (fun T : Finset ℕ ↦ T.sort (· ≤ ·)) encFinsetNat (encList parsimEncNat) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Converting a polynomial-time computed `List ℕ` into its `Finset ℕ` under `encFinsetNat` is
polynomial-time. -/
theorem computableInPolyTime_toFinsetNat {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} (hl : MultiTapePolyTime l encIn (encList parsimEncNat)) :
    MultiTapePolyTime (fun x ↦ (l x).toFinset) encIn encFinsetNat :=
  computableInPolyTime_of_encode_eq
    (computableInPolyTime_toFinset_sort (· ≤ ·) (0 : ℕ) hl
      computableInPolyTime_eq_binNat computableInPolyTime_le_binNat)
    fun _ ↦ rfl

/-- Lexicographic linear order on `ℕ × ℕ` used to sort finite sets of attribute pairs. -/
def lexNatPair (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance instDecidableRelLexNatPair : DecidableRel lexNatPair :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

instance instIsTransLexNatPair : IsTrans (ℕ × ℕ) lexNatPair where
  trans _ _ _ h₁ h₂ := by
    unfold lexNatPair at h₁ h₂ ⊢
    omega

instance instAntisymmLexNatPair : Std.Antisymm lexNatPair where
  antisymm p q h₁ h₂ := by
    unfold lexNatPair at h₁ h₂
    exact Prod.ext (by omega) (by omega)

instance instTotalLexNatPair : Std.Total lexNatPair where
  total p q := by
    unfold lexNatPair
    omega

/-- Canonical binary encoding of a finite set `G : Finset (ℕ × ℕ)` as the framed list of its pairs
sorted in lexicographic order `lexNatPair`. -/
def encFinsetPairNat : Finset (ℕ × ℕ) ↪ List Bool where
  toFun G := encList (encPair parsimEncNat parsimEncNat) (G.sort lexNatPair)
  inj' G₁ G₂ h := by
    have hsort := (encList (encPair parsimEncNat parsimEncNat)).injective h
    have h₁ : (G₁.sort lexNatPair).toFinset = G₁ := G₁.sort_toFinset lexNatPair
    have h₂ : (G₂.sort lexNatPair).toFinset = G₂ := G₂.sort_toFinset lexNatPair
    rw [← h₁, ← h₂, hsort]

/-- Evaluating `encFinsetPairNat` produces the encoded `lexNatPair`-sorted list of `G`. -/
@[simp]
theorem encFinsetPairNat_apply (G : Finset (ℕ × ℕ)) :
    encFinsetPairNat G = encList (encPair parsimEncNat parsimEncNat) (G.sort lexNatPair) := by rfl

/-- Reading a `Finset (ℕ × ℕ)` as its `lexNatPair`-sorted list is polynomial-time. -/
theorem computableInPolyTime_finsetPairNat_sort :
    MultiTapePolyTime (fun G : Finset (ℕ × ℕ) ↦ G.sort lexNatPair)
      encFinsetPairNat (encList (encPair parsimEncNat parsimEncNat)) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private theorem decide_lexNatPair_eq (p q : ℕ × ℕ) :
    decide (lexNatPair p q) =
      (decide (p.1 < q.1) || (decide (p.1 = q.1) && decide (p.2 ≤ q.2))) := by
  by_cases h : lexNatPair p q
  · rw [decide_eq_true h]
    unfold lexNatPair at h
    rcases h with hlt | ⟨heq, hle⟩
    · simp [hlt]
    · simp [heq, hle]
  · rw [decide_eq_false h]
    unfold lexNatPair at h
    symm
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun hlt => h (Or.inl hlt),
      if heq : p.1 = q.1 then Or.inr fun hle => h (Or.inr ⟨heq, hle⟩) else Or.inl heq⟩

/-- Converting a polynomial-time computed `List (ℕ × ℕ)` into its `Finset (ℕ × ℕ)` under
`encFinsetPairNat` is polynomial-time. -/
theorem computableInPolyTime_toFinsetPairNat {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List (ℕ × ℕ)}
    (hl : MultiTapePolyTime l encIn (encList (encPair parsimEncNat parsimEncNat))) :
    MultiTapePolyTime (fun x ↦ (l x).toFinset) encIn encFinsetPairNat := by
  let eP := encodeProdList (encPair parsimEncNat parsimEncNat) (encPair parsimEncNat parsimEncNat)
  have h11 : ComputableInPolyTime eP parsimEncNat (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1) :=
    pfst.comp (pairFst parsimEncNat parsimEncNat)
  have h12 : ComputableInPolyTime eP parsimEncNat (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) :=
    pfst.comp (pairSnd parsimEncNat parsimEncNat)
  have h21 : ComputableInPolyTime eP parsimEncNat (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) :=
    psnd.comp (pairFst parsimEncNat parsimEncNat)
  have h22 : ComputableInPolyTime eP parsimEncNat (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) :=
    psnd.comp (pairSnd parsimEncNat parsimEncNat)
  have hEqPair : ComputableInPolyTime eP encodeBool
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (q.1 = q.2)) :=
    (((h11.prodMk h21).comp computableInPolyTime_eq_binNat).and
      ((h12.prodMk h22).comp computableInPolyTime_eq_binNat)).of_eq fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
        by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
  have hRelPair : ComputableInPolyTime eP encodeBool
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (lexNatPair q.1 q.2)) :=
    (((h11.prodMk h21).comp computableInPolyTime_lt_binNat).or
      (((h11.prodMk h21).comp computableInPolyTime_eq_binNat).and
        ((h12.prodMk h22).comp computableInPolyTime_le_binNat))).of_eq fun ⟨p, q⟩ =>
      (decide_lexNatPair_eq p q).symm
  exact computableInPolyTime_of_encode_eq
    (computableInPolyTime_toFinset_sort lexNatPair (0, 0) hl hEqPair hRelPair)
    fun _ ↦ rfl

end FinsetEncodings

end PaperLib.Complexity
