module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Delimited Bit-Chunk Lists, Option Bit Encodings, and Finite-Alphabet Bit Serialization

Reusable polynomial-time list and serialization primitives for `Computability.ComputableInPolyTime`
on `List (List Bool)`, `Option α`, and lists over arbitrary finite alphabets `[Finite Γ]`:

- Prefix-free 2-bit-delimited encoding `Computability.encodeBitChunks` on `List (List Bool)`
  (encoding each bit `b` as `[true, b]` and terminating each chunk with `[false, false]`),
  with injectivity, parity, and length bounds.
- Polynomial-time operations on `List (List Bool)` under `encodeBitChunks`: `List.length`,
  `List.getD _ _ []`, `List.cons`, `List.append`, `List.set`, inserting a unary `false`-padding
  chunk between head and tail, indexed map builder
  `Computability.ComputableInPolyTime.build_bitChunks`, and indexed `List.flatMap` builder
  `Computability.ComputableInPolyTime.build_flatMap_bitChunks`.
- Tag-bit `Option α` encoding `Computability.encodeOptionBits` (`none ↦ [false]`,
  `some a ↦ true :: ea a`), with injectivity, length bounds, and polynomial-time `Option.isSome`,
  `Option.getD`, `Option.some`, and `Option.elim`.
- Polynomial-time `List Bool` equality, fixed-width finite-alphabet bit encoding
  `Computability.encodeFiniteSymbolBits` / `Computability.encodeListToBits`, polynomial-time
  serialization `Computability.computableInPolyTime_encodeListToBits`, and generic equality
  decidability `Computability.computableInPolyTime_eq_of_injective` for any injective finite-
  alphabet encoding.

## Main declarations

- **Bit-chunk list encoding**: `Computability.encodeBitChunks`, `Computability.encodeBitChunks_def`,
  `Computability.encodeBitChunks_nil`, `Computability.encodeBitChunks_cons`,
  `Computability.encodeBitChunks_append`, `Computability.encodeBitChunks_flatMap`,
  `Computability.encodeBitChunks_injective`, `Computability.length_encodeBitChunks_cons`,
  `Computability.length_encodeBitChunks`, `Computability.length_encodeBitChunks_even`,
  `Computability.length_le_length_encodeBitChunks`,
  `Computability.sum_length_le_length_encodeBitChunks`,
  `Computability.length_encodeBitChunks_le`.
- **Poly-time bit-chunk operations**: `Computability.computableInPolyTime_bitChunks_length`,
  `Computability.computableInPolyTime_bitChunks_getD`,
  `Computability.computableInPolyTime_bitChunks_cons`,
  `Computability.computableInPolyTime_bitChunks_append`,
  `Computability.ComputableInPolyTime.build_bitChunks`,
  `Computability.computableInPolyTime_bitChunks_set`,
  `Computability.computableInPolyTime_bitChunks_insert_replicate_false`,
  `Computability.ComputableInPolyTime.build_flatMap_bitChunks`.
- **Option bit encodings**: `Computability.encodeOptionBits`, `Computability.encodeOptionBits_def`,
  `Computability.encodeOptionBits_none`, `Computability.encodeOptionBits_some`,
  `Computability.encodeOptionBits_injective`, `Computability.length_encodeOptionBits`,
  `Computability.length_encodeOptionBits_le`, `Computability.length_encodeOptionBits_le_of_le`,
  `Computability.computableInPolyTime_optionBits_isSome`,
  `Computability.computableInPolyTime_optionBits_getD`,
  `Computability.computableInPolyTime_optionBits_getD_pair`,
  `Computability.computableInPolyTime_optionBits_some`,
  `Computability.computableInPolyTime_optionBits_elim`.
- **Finite-alphabet serialization & equality**: `Computability.computableInPolyTime_list_eq_bool`,
  `Computability.finiteSymbolBitWidth`, `Computability.finiteSymbolBitWidth_def`,
  `Computability.pos_finiteSymbolBitWidth`, `Computability.encodeFiniteSymbolBits`,
  `Computability.encodeFiniteSymbolBits_def`, `Computability.length_encodeFiniteSymbolBits`,
  `Computability.encodeFiniteSymbolBits_injective`, `Computability.encodeListToBits`,
  `Computability.encodeListToBits_def`, `Computability.encodeListToBits_nil`,
  `Computability.encodeListToBits_cons`, `Computability.encodeListToBits_append`,
  `Computability.length_encodeListToBits`, `Computability.length_le_length_encodeListToBits`,
  `Computability.encodeListToBits_injective`,
  `Computability.computableInPolyTime_encodeListToBits`,
  `Computability.computableInPolyTime_eq_of_injective`.

## References

* Andrey Nechesov, *Functional variant of Polynomial Analogue of Gandy's Fixed Point Theorem*,
  arXiv:2407.02515 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Prefix-Free 2-Bit-Delimited `List (List Bool)` Encoding -/

/-- Prefix-free 2-bit-delimited binary encoding of `List (List Bool)`, mapping each bit `b` to
`[true, b]` and terminating each chunk with `[false, false]`. -/
def encodeBitChunks (xss : List (List Bool)) : List Bool :=
  xss.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

/-- Definitional unfolding of `Computability.encodeBitChunks`. -/
lemma encodeBitChunks_def (xss : List (List Bool)) :
    encodeBitChunks xss =
      xss.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  rfl

@[simp, grind =] lemma encodeBitChunks_nil : encodeBitChunks [] = [] := by rfl

@[simp, grind =] lemma encodeBitChunks_cons (bs : List Bool) (xss : List (List Bool)) :
    encodeBitChunks (bs :: xss) =
      bs.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ encodeBitChunks xss := by
  simp [encodeBitChunks_def, List.append_assoc]

@[simp, grind =] theorem encodeBitChunks_append (xss yss : List (List Bool)) :
    encodeBitChunks (xss ++ yss) = encodeBitChunks xss ++ encodeBitChunks yss := by
  simp [encodeBitChunks_def, List.flatMap_append]

/-- `encodeBitChunks` commutes with `List.flatMap`. -/
theorem encodeBitChunks_flatMap {β : Type*} (L : List β) (f : β → List (List Bool)) :
    encodeBitChunks (L.flatMap f) = L.flatMap fun b ↦ encodeBitChunks (f b) := by
  induction L with
  | nil => simp
  | cons b bs ih => simp [ih]

/-- Prefix-freeness and injectivity of `encodeBitChunks`. -/
theorem encodeBitChunks_injective : Function.Injective encodeBitChunks := by
  have htok : ∀ {bs₁ bs₂ r₁ r₂ : List Bool},
      bs₁.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₁ =
        bs₂.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₂ → bs₁ = bs₂ ∧ r₁ = r₂ := by
    intro bs₁; induction bs₁ with
    | nil =>
      intro bs₂ _ _ h; cases bs₂ with
      | nil => simpa using h
      | cons _ _ => simp at h
    | cons b₁ bs₁ ih =>
      intro bs₂ _ _ h; cases bs₂ with
      | nil => simp at h
      | cons b₂ bs₂ =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
          true_and] at h
        obtain ⟨rfl, ht⟩ := h; obtain ⟨hbs, hr⟩ := ih ht; exact ⟨congrArg (b₁ :: ·) hbs, hr⟩
  intro xss₁ xss₂ h; induction xss₁ generalizing xss₂ with
  | nil =>
    cases xss₂ with
    | nil => rfl
    | cons _ _ => have := congrArg List.length h; simp at this
  | cons bs₁ xss₁ ih =>
    cases xss₂ with
    | nil => have := congrArg List.length h; simp at this
    | cons bs₂ xss₂ =>
      rw [encodeBitChunks_cons, encodeBitChunks_cons] at h
      obtain ⟨hbs, hr⟩ := htok h; rw [hbs, ih hr]

private lemma length_doubleBits (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

/-- Length recurrence for `encodeBitChunks (bs :: xss)`. -/
theorem length_encodeBitChunks_cons (bs : List Bool) (xss : List (List Bool)) :
    (encodeBitChunks (bs :: xss)).length =
      2 * bs.length + 2 + (encodeBitChunks xss).length := by
  rw [encodeBitChunks_cons, List.length_append, List.length_append, length_doubleBits]
  simp only [List.length_cons, List.length_nil]

/-- Exact bit-length formula `(encodeBitChunks xss).length = 2 * sum + 2 * len`. -/
theorem length_encodeBitChunks (xss : List (List Bool)) :
    (encodeBitChunks xss).length = 2 * (xss.map List.length).sum + 2 * xss.length := by
  induction xss with
  | nil => simp
  | cons bs xss ih =>
    rw [length_encodeBitChunks_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Every `encodeBitChunks xss` bit list has even length. -/
theorem length_encodeBitChunks_even (xss : List (List Bool)) :
    Even (encodeBitChunks xss).length := by
  rw [length_encodeBitChunks]
  exact ⟨(xss.map List.length).sum + xss.length, by omega⟩

/-- The chunk count `xss.length` is bounded above by `(encodeBitChunks xss).length`. -/
theorem length_le_length_encodeBitChunks (xss : List (List Bool)) :
    xss.length ≤ (encodeBitChunks xss).length := by
  rw [length_encodeBitChunks]; omega

/-- The total payload bit count `(xss.map List.length).sum` is at most
`(encodeBitChunks xss).length`. -/
theorem sum_length_le_length_encodeBitChunks (xss : List (List Bool)) :
    (xss.map List.length).sum ≤ (encodeBitChunks xss).length := by
  rw [length_encodeBitChunks]; omega

/-- Linear upper bound on the encoded length of `encodeBitChunks xss`. -/
theorem length_encodeBitChunks_le (xss : List (List Bool)) :
    (encodeBitChunks xss).length ≤ 2 * (xss.map List.length).sum + 2 * xss.length :=
  (length_encodeBitChunks xss).le

/-! ### Section 2: Polynomial-Time `List (List Bool)` Operations -/

section BitChunkHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBitChunksPoly :
    ComputableInPolyTime encodeBitChunks (id : List Bool → List Bool) encodeBitChunks :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma enc_len_props (xss : List (List Bool)) :
    (encodeBitChunks xss).length % 2 = 0 ∧
    ∀ bs, (encodeBitChunks (bs :: xss)).length / 2 =
      bs.length + 1 + (encodeBitChunks xss).length / 2 := by
  have hev : ∀ l, (encodeBitChunks l).length % 2 = 0 := fun l ↦
    Nat.even_iff.mp (length_encodeBitChunks_even l)
  exact ⟨hev xss, fun bs ↦ by
    have := hev xss
    rw [length_encodeBitChunks_cons]
    omega⟩

private lemma getD_enc_cons (bs : List Bool) (xss : List (List Bool)) (p : ℕ) :
    (p < bs.length →
      (encodeBitChunks (bs :: xss)).getD (2 * p) false = true ∧
      (encodeBitChunks (bs :: xss)).getD (2 * p + 1) false = bs.getD p false) ∧
    (encodeBitChunks (bs :: xss)).getD (2 * bs.length) false = false ∧
    (encodeBitChunks (bs :: xss)).getD (2 * bs.length + 1) false = false ∧
    ((encodeBitChunks (bs :: xss)).getD (2 * (bs.length + 1 + p)) false =
      (encodeBitChunks xss).getD (2 * p) false) ∧
    ((encodeBitChunks (bs :: xss)).getD (2 * (bs.length + 1 + p) + 1) false =
      (encodeBitChunks xss).getD (2 * p + 1) false) := by
  have haux : ∀ (u r : List Bool) (q : ℕ),
      (q < u.length → (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = u.getD q false) ∧
      (u.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * u.length + q) false = r.getD q false := by
    intro u r; induction u with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b u ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (u.length + 1) + q = (2 * u.length + q) + 2 by omega] using (ih q).2
  rw [encodeBitChunks_cons, List.append_assoc]
  have h0 := (haux bs ([false, false] ++ encodeBitChunks xss) 0).2
  have h1 := (haux bs ([false, false] ++ encodeBitChunks xss) 1).2
  have hr1 := (haux bs ([false, false] ++ encodeBitChunks xss) (2 * p + 2)).2
  have hr2 := (haux bs ([false, false] ++ encodeBitChunks xss) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * (bs.length + 1 + p) = 2 * bs.length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * (bs.length + 1 + p) + 1 = 2 * bs.length + (2 * p + 3) by omega] using hr2⟩

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma list_range_succ_eq (n : ℕ) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 2) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = 0 :: (List.range n).map (· + 1) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range n ++ [n]).map (· + 1) := by simp
      _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ]

private def elemIdx (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private lemma elemIdx_cons_lt (bs : List Bool) (xss : List (List Bool)) (p : ℕ)
    (hp : p ≤ bs.length) : elemIdx (encodeBitChunks (bs :: xss)) p = 0 := by
  rw [elemIdx, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq; rw [((getD_enc_cons bs xss q).1 (by have := List.mem_range.mp hq; omega)).1]; simp

private lemma elemIdx_cons_shift (bs : List Bool) (xss : List (List Bool)) (q : ℕ) :
    elemIdx (encodeBitChunks (bs :: xss)) (bs.length + 1 + q) =
      1 + elemIdx (encodeBitChunks xss) q := by
  let m := bs.length
  let f (r : ℕ) := !((encodeBitChunks (bs :: xss)).getD (2 * r) false)
  have h1 : ((List.range m).filter f).length = 0 := elemIdx_cons_lt bs xss m le_rfl
  have h2 : ([m].filter f).length = 1 := by
    simp only [List.filter_cons, List.filter_nil, f, m, (getD_enc_cons bs xss 0).2.1,
      Bool.not_false]; rfl
  have h3 : (((List.range q).map (m + 1 + ·)).filter f).length =
      elemIdx (encodeBitChunks xss) q := by
    rw [elemIdx, List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by
      dsimp only [Function.comp_def, f, m]; rw [(getD_enc_cons bs xss r).2.2.2.1]
  change ((List.range (m + 1 + q)).filter f).length = _
  rw [list_range_add (m + 1), List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append, h1, h2, h3]

private lemma half_len_bitChunks :
    ComputableInPolyTime encodeBitChunks unaryUnit
      (fun xss ↦ (encodeBitChunks xss).length / 2) :=
  ((encBitChunksPoly.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
    (pconst 2)).comp computableInPolyTime_div_unary

private lemma packBitChunkPoly :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun q : List Bool × ℕ ↦ [true, q.1.getD q.2 false]) :=
    ((pconst true).prodMk
      (computableInPolyTime_list_getD.comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_cons
  have hdouble : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap fun b ↦ [true, b]) := by
    refine ((computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool
      hpair).of_eq fun bs ↦ ?_; dsimp only [id_eq]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, list_range_succ_eq, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [ih]; rfl
  exact (hdouble.prodMk (pconst [false, false])).comp computableInPolyTime_list_append

end BitChunkHelpers

/-- Computing list length `List.length : List (List Bool) → ℕ` under `encodeBitChunks` is
computable in polynomial time. -/
theorem computableInPolyTime_bitChunks_length :
    ComputableInPolyTime encodeBitChunks unaryUnit List.length := by
  refine (half_len_bitChunks.count_lt
    (pgetD (pfst.comp encBitChunksPoly) (pmul (pconst 2) psnd)).not).of_eq fun xss ↦ ?_
  change elemIdx (encodeBitChunks xss) ((encodeBitChunks xss).length / 2) = xss.length
  induction xss with
  | nil => simp [elemIdx]
  | cons bs xss ih => rw [(enc_len_props xss).2 bs, elemIdx_cons_shift, ih, List.length_cons]; omega

/-- Indexed read `(xss, i) ↦ xss.getD i []` under `encodeBitChunks` is computable in polynomial
time. -/
theorem computableInPolyTime_bitChunks_getD :
    ComputableInPolyTime (encodeProdList encodeBitChunks unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ p.1.getD p.2 []) := by
  let enc := encodeProdList encodeBitChunks unaryUnit
  let encP := encodeProdList enc unaryUnit
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p : List (List Bool) × ℕ ↦ (encodeBitChunks p.1).length / 2) :=
    pfst.comp half_len_bitChunks
  have hL : ComputableInPolyTime encP id
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ encodeBitChunks q.1.1) :=
    (pfst.comp pfst).comp encBitChunksPoly
  have helemIdx : ComputableInPolyTime encP unaryUnit
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ elemIdx (encodeBitChunks q.1.1) q.2) :=
    psnd.count_lt (pgetD (pfst.comp hL) (pmul (pconst 2) psnd)).not
  have hcond := (pgetD hL (pmul (pconst 2) psnd)).and (peq helemIdx (pfst.comp psnd))
  have hbit := pgetD hL (padd (pmul (pconst 2) psnd) (pconst 1))
  let pickPair (L : List Bool) (idx p : ℕ) : List Bool :=
    if L.getD (2 * p) false && decide (elemIdx L p = idx) then [L.getD (2 * p + 1) false] else []
  have hpoly := hB.build_flatMap_bool
    (ComputableInPolyTime.ite hcond (hbit.comp computableInPolyTime_list_encodeBool_to_list)
      (pconst []))
  refine hpoly.of_eq fun ⟨xss, idx⟩ ↦ ?_; dsimp only
  change (List.range ((encodeBitChunks xss).length / 2)).flatMap
      (pickPair (encodeBitChunks xss) idx) = xss.getD idx []
  induction xss generalizing idx with
  | nil => simp
  | cons bs xss ih =>
    let m := bs.length; let B := (encodeBitChunks xss).length / 2
    let L := encodeBitChunks (bs :: xss)
    rw [(enc_len_props xss).2 bs, list_range_add (m + 1), List.range_succ,
      List.flatMap_append, List.flatMap_append]
    have hmid : [m].flatMap (pickPair L idx) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pickPair, L, m,
        (getD_enc_cons bs xss 0).2.1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases idx with
    | zero =>
      have hpre : (List.range m).flatMap (pickPair L 0) = bs := by
        have hrb : bs = (List.range m).map fun p ↦ bs.getD p false :=
          List.ext_getElem (by simp [m]) fun p hp _ ↦ by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [m] using hp)]
        have h1 : (List.range m).flatMap (pickPair L 0) =
            (List.range m).flatMap fun p ↦ [bs.getD p false] :=
          List.flatMap_congr fun p hp ↦ by
            have hpm : p < m := List.mem_range.mp hp
            simp only [pickPair, L, ((getD_enc_cons bs xss p).1 hpm).1,
              elemIdx_cons_lt bs xss p (by omega), decide_true, Bool.and_self, ↓reduceIte,
              ((getD_enc_cons bs xss p).1 hpm).2]
        have h2 : ∀ l : List ℕ, l.flatMap (fun p ↦ [bs.getD p false]) =
            l.map fun p ↦ bs.getD p false := fun l ↦ by
          induction l with | nil => rfl | cons _ _ ihx =>
            simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ihx]
        exact h1.trans ((h2 (List.range m)).trans hrb.symm)
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L 0) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]; intro q _
        dsimp only [Function.comp_def, pickPair, L, m]; rw [elemIdx_cons_shift]; simp
      rw [hpre, hmid, hpost, List.append_nil, List.append_nil]; rfl
    | succ idx' =>
      have hpre : (List.range m).flatMap (pickPair L (idx' + 1)) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro p hp
        have hpm : p < m := List.mem_range.mp hp
        dsimp only [pickPair, L]; rw [elemIdx_cons_lt bs xss p (by omega)]; simp
      have hpost : ((List.range B).map (m + 1 + ·)).flatMap (pickPair L (idx' + 1)) =
          (List.range B).flatMap (pickPair (encodeBitChunks xss) idx') := by
        rw [List.flatMap_map]; refine List.flatMap_congr fun q _ ↦ ?_
        dsimp only [Function.comp_def, pickPair, L, m]
        rw [(getD_enc_cons bs xss q).2.2.2.1, (getD_enc_cons bs xss q).2.2.2.2, elemIdx_cons_shift]
        simp [show (1 + elemIdx (encodeBitChunks xss) q = idx' + 1) ↔
          (elemIdx (encodeBitChunks xss) q = idx') by omega]
      rw [hpre, hmid, hpost, List.nil_append, List.nil_append, ih idx']; rfl

/-- Chunk prepending `(bs, xss) ↦ bs :: xss` under `encodeBitChunks` is computable in polynomial
time. -/
theorem computableInPolyTime_bitChunks_cons :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) encodeBitChunks)
      encodeBitChunks (fun p ↦ p.1 :: p.2) := by
  refine reencode_target (((pfst.comp packBitChunkPoly).prodMk
    (psnd.comp encBitChunksPoly)).comp computableInPolyTime_list_append) fun ⟨bs, xss⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBitChunks_cons]

/-- Chunk-list concatenation `(xss, yss) ↦ xss ++ yss` under `encodeBitChunks` is computable in
polynomial time. -/
theorem computableInPolyTime_bitChunks_append :
    ComputableInPolyTime (encodeProdList encodeBitChunks encodeBitChunks) encodeBitChunks
      (fun p ↦ p.1 ++ p.2) := by
  refine reencode_target (((pfst.comp encBitChunksPoly).prodMk
    (psnd.comp encBitChunksPoly)).comp computableInPolyTime_list_append) fun ⟨xss, yss⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBitChunks_append]

/-- Building `(List.range (bound x)).map (fun i ↦ elem (x, i))` under `encodeBitChunks` from a
polynomial-time unary bound and polynomial-time chunk map. -/
theorem ComputableInPolyTime.build_bitChunks {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool) elem) :
    ComputableInPolyTime ea encodeBitChunks
      (fun x ↦ (List.range (bound x)).map (fun i ↦ elem (x, i))) := by
  refine reencode_target (hbound.build_flatMap_bool (helem.comp packBitChunkPoly)) fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBitChunks_def, List.flatMap_map]

/-- Indexed write `((xss, i), bs) ↦ xss.set i bs` under `encodeBitChunks` is computable in
polynomial time. -/
theorem computableInPolyTime_bitChunks_set :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBitChunks unaryUnit) (id : List Bool → List Bool))
      encodeBitChunks (fun p ↦ p.1.1.set p.1.2 p.2) := by
  let enc0 :=
    encodeProdList (encodeProdList encodeBitChunks unaryUnit) (id : List Bool → List Bool)
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : (List (List Bool) × ℕ) × List Bool ↦ p.1.1.length) :=
    (pfst.comp pfst).comp computableInPolyTime_bitChunks_length
  have helem : ComputableInPolyTime (encodeProdList enc0 unaryUnit) (id : List Bool → List Bool)
      (fun q : ((List (List Bool) × ℕ) × List Bool) × ℕ ↦
        if decide (q.2 = q.1.1.2) then q.1.2 else q.1.1.1.getD q.2 []) :=
    ComputableInPolyTime.ite
      ((psnd.prodMk ((pfst.comp pfst).comp psnd)).comp computableInPolyTime_eq_unary)
      (pfst.comp psnd)
      ((((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_bitChunks_getD)
  refine (hbound.build_bitChunks helem).of_eq fun ⟨⟨xss, i⟩, bs⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun j h _ ↦ ?_
  simp only [List.length_map, List.length_range] at h
  simp only [List.getElem_map, List.getElem_range, List.getElem_set]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, show i ≠ j from Ne.symm hji, List.getElem?_eq_getElem h]

/-- Inserting a unary padding chunk `List.replicate p.2 false` between the head chunk and tail of
a `List (List Bool)` under `encodeBitChunks` is computable in polynomial time. -/
theorem computableInPolyTime_bitChunks_insert_replicate_false :
    ComputableInPolyTime (encodeProdList encodeBitChunks unaryUnit) encodeBitChunks
      (fun p : List (List Bool) × ℕ ↦ p.1.headD [] :: List.replicate p.2 false :: p.1.tail) := by
  let enc := encodeProdList encodeBitChunks unaryUnit
  have hhead : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.headD []) := by
    refine (((computableInPolyTime_fst encodeBitChunks unaryUnit).prodMk
      (computableInPolyTime_const enc unaryUnit 0)).comp
      computableInPolyTime_bitChunks_getD).of_eq fun p ↦ ?_
    rcases p with ⟨_ | ⟨hd, tl⟩, m⟩ <;> rfl
  have hbound : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length - 1) :=
    (((computableInPolyTime_fst encodeBitChunks unaryUnit).comp
      computableInPolyTime_bitChunks_length).prodMk
      (computableInPolyTime_const enc unaryUnit 1)).comp computableInPolyTime_sub_unary
  have helem : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.1.getD (q.2 + 1) []) :=
    ((((computableInPolyTime_fst enc unaryUnit).comp
      (computableInPolyTime_fst encodeBitChunks unaryUnit)).prodMk
      ((computableInPolyTime_snd enc unaryUnit).comp computableInPolyTime_succ_unary)).comp
      computableInPolyTime_bitChunks_getD)
  have htail : ComputableInPolyTime enc encodeBitChunks (fun p ↦ p.1.tail) := by
    refine (hbound.build_bitChunks helem).of_eq fun ⟨xss, m⟩ ↦ ?_
    cases xss with
    | nil => simp
    | cons hd tl =>
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_map, List.length_range, List.length_cons, Nat.add_sub_cancel] at hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hpad : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.2 false) :=
    ((computableInPolyTime_snd encodeBitChunks unaryUnit).prodMk
      (computableInPolyTime_const enc encodeBool false)).comp computableInPolyTime_list_replicate
  exact (hhead.prodMk ((hpad.prodMk htail).comp computableInPolyTime_bitChunks_cons)).comp
    computableInPolyTime_bitChunks_cons

/-- Building `(List.range (bound x)).flatMap (fun i ↦ elem (x, i))` under `encodeBitChunks` from
a polynomial-time unary bound and polynomial-time chunk-list map. -/
theorem ComputableInPolyTime.build_flatMap_bitChunks {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {elem : α × ℕ → List (List Bool)}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBitChunks elem) :
    ComputableInPolyTime ea encodeBitChunks
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ elem (x, i))) := by
  refine reencode_target (hbound.build_flatMap_bool (helem.comp encBitChunksPoly)) fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeBitChunks_flatMap]

/-! ### Section 3: Option Encodings, Finite-Alphabet Bits, and Injective Equality -/

/-- Tag-bit encoding of `Option α` from `ea : α → List Bool`, mapping `none` to `[false]` and
`some a` to `true :: ea a`. -/
def encodeOptionBits {α : Type*} (ea : α → List Bool) : Option α → List Bool
  | none => [false]
  | some a => true :: ea a

/-- Definitional unfolding of `Computability.encodeOptionBits`. -/
lemma encodeOptionBits_def {α : Type*} (ea : α → List Bool) (o : Option α) :
    encodeOptionBits ea o = match o with | none => [false] | some a => true :: ea a := by
  cases o <;> rfl

@[simp, grind =] lemma encodeOptionBits_none {α : Type*} (ea : α → List Bool) :
    encodeOptionBits ea none = [false] := by
  rfl

@[simp, grind =] lemma encodeOptionBits_some {α : Type*} (ea : α → List Bool) (a : α) :
    encodeOptionBits ea (some a) = true :: ea a := by
  rfl

/-- `encodeOptionBits ea` is injective whenever `ea` is injective. -/
theorem encodeOptionBits_injective {α : Type*} {ea : α → List Bool}
    (hea : Function.Injective ea) : Function.Injective (encodeOptionBits ea) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂ <;> simp_all [hea.eq_iff]

/-- Exact bit-length of `encodeOptionBits ea o`. -/
theorem length_encodeOptionBits {α : Type*} (ea : α → List Bool) (o : Option α) :
    (encodeOptionBits ea o).length = o.elim 1 (fun a ↦ (ea a).length + 1) := by
  cases o <;> simp

/-- Upper bound on the bit-length of `encodeOptionBits ea o`. -/
theorem length_encodeOptionBits_le {α : Type*} (ea : α → List Bool) (o : Option α) :
    (encodeOptionBits ea o).length ≤ o.elim 0 (fun a ↦ (ea a).length) + 1 := by
  cases o <;> simp

/-- Uniform bit-length upper bound for `encodeOptionBits ea o` from a bound on `ea a`. -/
theorem length_encodeOptionBits_le_of_le {α : Type*} (ea : α → List Bool) (o : Option α)
    {B : ℕ} (hB : ∀ a ∈ o, (ea a).length ≤ B) : (encodeOptionBits ea o).length ≤ B + 1 := by
  cases o with
  | none => simp
  | some a => simpa using Nat.add_le_add_right (hB a rfl) 1

/-- Testing `Option.isSome` under `encodeOptionBits ea` is computable in polynomial time. -/
theorem computableInPolyTime_optionBits_isSome {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime (encodeOptionBits ea) encodeBool Option.isSome := by
  have h : ComputableInPolyTime (encodeOptionBits ea) (id : List Bool → List Bool)
      (encodeOptionBits ea) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact (h.comp computableInPolyTime_list_headD).of_eq fun o ↦ by cases o <;> rfl

/-- Extracting `o.getD d` with fixed default `d : α` under `encodeOptionBits ea` is computable
in polynomial time. -/
theorem computableInPolyTime_optionBits_getD {α : Type} (ea : α → List Bool) (d : α) :
    ComputableInPolyTime (encodeOptionBits ea) ea (fun o ↦ o.getD d) := by
  have hraw : ComputableInPolyTime (encodeOptionBits ea) (id : List Bool → List Bool)
      (encodeOptionBits ea) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have htail := hraw.comp computableInPolyTime_list_tail
  have hite := ComputableInPolyTime.ite (computableInPolyTime_optionBits_isSome ea) htail
    (pconst (ea d))
  exact reencode_target hite fun o ↦ by cases o <;> rfl

/-- Extracting `p.1.getD p.2` for a dynamic default pair `(o, d)` under
`encodeProdList (encodeOptionBits ea) ea` is computable in polynomial time. -/
theorem computableInPolyTime_optionBits_getD_pair {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime (encodeProdList (encodeOptionBits ea) ea) ea (fun p ↦ p.1.getD p.2) := by
  have hraw : ComputableInPolyTime (encodeOptionBits ea) (id : List Bool → List Bool)
      (encodeOptionBits ea) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hsnd : ComputableInPolyTime (encodeProdList (encodeOptionBits ea) ea)
      (id : List Bool → List Bool) (fun p : Option α × α ↦ ea p.2) :=
    psnd.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hite := ComputableInPolyTime.ite (pfst.comp (computableInPolyTime_optionBits_isSome ea))
    ((pfst.comp hraw).comp computableInPolyTime_list_tail) hsnd
  exact reencode_target hite fun ⟨o, d⟩ ↦ by cases o <;> rfl

/-- Wrapping `Option.some : α → Option α` into `encodeOptionBits ea` is computable in polynomial
time. -/
theorem computableInPolyTime_optionBits_some {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime ea (encodeOptionBits ea) Option.some := by
  have hraw : ComputableInPolyTime ea (id : List Bool → List Bool) ea :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact reencode_target (((pconst true).prodMk hraw).comp computableInPolyTime_list_cons)
    fun _ ↦ rfl

/-- Eliminating `Option α` via `Option.elim · b₀ f` under `encodeOptionBits ea` is computable in
polynomial time whenever `f` is computable in polynomial time. -/
theorem computableInPolyTime_optionBits_elim {α β βΓ : Type} [Finite βΓ] {ea : α → List Bool}
    {eb : β → List βΓ} (b₀ : β) {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime (encodeOptionBits ea) eb (fun o ↦ Option.elim o b₀ f) := by
  by_cases hne : Nonempty α
  · obtain ⟨d⟩ := hne
    refine (ComputableInPolyTime.ite (computableInPolyTime_optionBits_isSome ea)
      ((computableInPolyTime_optionBits_getD ea d).comp hf) (pconst b₀)).of_eq fun o ↦ ?_
    cases o <;> rfl
  · refine (pconst b₀).of_eq fun o ↦ ?_
    cases o with
    | none => rfl
    | some a => exact (hne ⟨a⟩).elim

/-- Equality testing `(L₁, L₂) ↦ decide (L₁ = L₂)` on `List Bool × List Bool` is computable in
polynomial time. -/
theorem computableInPolyTime_list_eq_bool :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ decide (p.1 = p.2)) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  have hlen2 : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  have hlenEq : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × List Bool ↦ decide (p.1.length = p.2.length)) :=
    (hlen1.prodMk hlen2).comp computableInPolyTime_eq_unary
  have hbitEq : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        q.1.1.getD q.2 false == q.1.2.getD q.2 false) :=
    (pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd)
  have hallEq : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × List Bool ↦
        (List.range p.1.length).all fun i ↦ p.1.getD i false == p.2.getD i false) :=
    hlen1.forall_lt hbitEq
  refine (hlenEq.and hallEq).of_eq fun ⟨L₁, L₂⟩ ↦ ?_
  by_cases h : L₁ = L₂
  · subst h; simp
  · rw [decide_eq_false h]
    by_contra hcon
    have htrue : (decide (L₁.length = L₂.length) &&
        (List.range L₁.length).all fun i ↦ L₁.getD i false == L₂.getD i false) = true :=
      Bool.eq_true_of_not_eq_false hcon
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at htrue
    obtain ⟨hL, hget⟩ := htrue
    apply h
    refine List.ext_getElem hL fun i hi _ ↦ ?_
    have hi2 : i < L₂.length := hL ▸ hi
    have hgi := hget i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi2] using hgi

/-- Positive fixed bit-width `max 1 (Fintype.card Γ).size` used to encode symbols of a finite
alphabet `Γ` as equal-length bit strings. -/
noncomputable def finiteSymbolBitWidth (Γ : Type*) [Finite Γ] : ℕ :=
  let _ := Fintype.ofFinite Γ
  max 1 (Fintype.card Γ).size

/-- Definitional unfolding of `Computability.finiteSymbolBitWidth`. -/
lemma finiteSymbolBitWidth_def (Γ : Type*) [Finite Γ] :
    finiteSymbolBitWidth Γ =
      (let _ := Fintype.ofFinite Γ; max 1 (Fintype.card Γ).size) := by
  rfl

/-- The fixed symbol bit-width `finiteSymbolBitWidth Γ` is strictly positive for every finite
alphabet `Γ`. -/
theorem pos_finiteSymbolBitWidth (Γ : Type*) [Finite Γ] : 0 < finiteSymbolBitWidth Γ := by
  rw [finiteSymbolBitWidth_def]; dsimp only
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Fixed-width bit encoding of symbols of a finite alphabet `Γ` via `Fintype.equivFin`. -/
noncomputable def encodeFiniteSymbolBits {Γ : Type*} [Finite Γ] (x : Γ) : List Bool :=
  let _ := Fintype.ofFinite Γ
  (List.range (finiteSymbolBitWidth Γ)).map fun j ↦ (Fintype.equivFin Γ x).val.testBit j

/-- Definitional unfolding of `Computability.encodeFiniteSymbolBits`. -/
lemma encodeFiniteSymbolBits_def {Γ : Type*} [Finite Γ] (x : Γ) :
    encodeFiniteSymbolBits x =
      (let _ := Fintype.ofFinite Γ
      (List.range (finiteSymbolBitWidth Γ)).map fun j ↦ (Fintype.equivFin Γ x).val.testBit j) := by
  rfl

/-- Every symbol encoding `encodeFiniteSymbolBits x` has exact length `finiteSymbolBitWidth Γ`. -/
theorem length_encodeFiniteSymbolBits {Γ : Type*} [Finite Γ] (x : Γ) :
    (encodeFiniteSymbolBits x).length = finiteSymbolBitWidth Γ := by
  rw [encodeFiniteSymbolBits_def]; simp

/-- Fixed-width bit encoding `encodeFiniteSymbolBits` is injective on every finite alphabet `Γ`. -/
theorem encodeFiniteSymbolBits_injective {Γ : Type*} [Finite Γ] :
    Function.Injective (encodeFiniteSymbolBits (Γ := Γ)) := by
  let _ := Fintype.ofFinite Γ
  intro x y h
  let w := finiteSymbolBitWidth Γ
  have hw : (Fintype.card Γ).size ≤ w := by
    dsimp only [w]; rw [finiteSymbolBitWidth_def]; exact le_max_right _ _
  have hpow : Fintype.card Γ < 2 ^ w :=
    (Nat.lt_size_self (Fintype.card Γ)).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hkx : (Fintype.equivFin Γ x).val < 2 ^ w := (Fintype.equivFin Γ x).isLt.trans hpow
  have hky : (Fintype.equivFin Γ y).val < 2 ^ w := (Fintype.equivFin Γ y).isLt.trans hpow
  have hbit : ∀ j, (Fintype.equivFin Γ x).val.testBit j = (Fintype.equivFin Γ y).val.testBit j := by
    intro j
    by_cases hj : j < w
    · have hget := congrArg (fun L ↦ L.getD j false) h
      rw [encodeFiniteSymbolBits_def, encodeFiniteSymbolBits_def] at hget
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, w] using hget
    · have hle : w ≤ j := by omega
      have h2j : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hle
      rw [Nat.testBit_lt_two_pow (hkx.trans_le h2j), Nat.testBit_lt_two_pow (hky.trans_le h2j)]
  exact (Fintype.equivFin Γ).injective (Fin.ext (Nat.eq_of_testBit_eq hbit))

/-- Fixed-width bit-list serialization `L.flatMap encodeFiniteSymbolBits` of lists over a finite
alphabet `Γ`. -/
noncomputable def encodeListToBits {Γ : Type*} [Finite Γ] (L : List Γ) : List Bool :=
  L.flatMap encodeFiniteSymbolBits

/-- Definitional unfolding of `Computability.encodeListToBits`. -/
lemma encodeListToBits_def {Γ : Type*} [Finite Γ] (L : List Γ) :
    encodeListToBits L = L.flatMap encodeFiniteSymbolBits := by
  rfl

@[simp, grind =] lemma encodeListToBits_nil {Γ : Type*} [Finite Γ] :
    encodeListToBits ([] : List Γ) = [] := by
  rfl

@[simp, grind =] lemma encodeListToBits_cons {Γ : Type*} [Finite Γ] (x : Γ) (xs : List Γ) :
    encodeListToBits (x :: xs) = encodeFiniteSymbolBits x ++ encodeListToBits xs := by
  rfl

@[simp, grind =] theorem encodeListToBits_append {Γ : Type*} [Finite Γ] (L₁ L₂ : List Γ) :
    encodeListToBits (L₁ ++ L₂) = encodeListToBits L₁ ++ encodeListToBits L₂ := by
  simp [encodeListToBits_def, List.flatMap_append]

/-- Exact bit-length formula for `encodeListToBits`. -/
theorem length_encodeListToBits {Γ : Type*} [Finite Γ] (L : List Γ) :
    (encodeListToBits L).length = L.length * finiteSymbolBitWidth Γ := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [encodeListToBits_cons, List.length_append, length_encodeFiniteSymbolBits, ih,
      List.length_cons, Nat.add_one_mul, add_comm]

/-- Symbol length `L.length` is at most `(encodeListToBits L).length`. -/
theorem length_le_length_encodeListToBits {Γ : Type*} [Finite Γ] (L : List Γ) :
    L.length ≤ (encodeListToBits L).length := by
  rw [length_encodeListToBits]
  exact Nat.le_mul_of_pos_right L.length (pos_finiteSymbolBitWidth Γ)

/-- `encodeListToBits` is injective on `List Γ` for every finite alphabet `Γ`. -/
theorem encodeListToBits_injective {Γ : Type*} [Finite Γ] :
    Function.Injective (encodeListToBits (Γ := Γ)) := by
  intro L₁ L₂ h
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ ys =>
      have hlen := congrArg List.length h
      simp only [encodeListToBits_nil, List.length_nil, length_encodeListToBits,
        List.length_cons] at hlen
      have hpos : 0 < (ys.length + 1) * finiteSymbolBitWidth Γ :=
        Nat.mul_pos (Nat.succ_pos ys.length) (pos_finiteSymbolBitWidth Γ)
      omega
  | cons x₁ xs₁ ih =>
    cases L₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [encodeListToBits_nil, List.length_nil, length_encodeListToBits,
        List.length_cons] at hlen
      have hpos : 0 < (xs₁.length + 1) * finiteSymbolBitWidth Γ :=
        Nat.mul_pos (Nat.succ_pos xs₁.length) (pos_finiteSymbolBitWidth Γ)
      omega
    | cons x₂ xs₂ =>
      rw [encodeListToBits_cons, encodeListToBits_cons] at h
      have hlen : (encodeFiniteSymbolBits x₁).length = (encodeFiniteSymbolBits x₂).length := by
        rw [length_encodeFiniteSymbolBits, length_encodeFiniteSymbolBits]
      obtain ⟨hx, hxs⟩ := List.append_inj h hlen
      rw [encodeFiniteSymbolBits_injective hx, ih hxs]

/-- Fixed-width bit serialization `encodeListToBits : List Γ → List Bool` is computable in
polynomial time for every finite alphabet `Γ`. -/
theorem computableInPolyTime_encodeListToBits {Γ : Type} [Finite Γ] :
    ComputableInPolyTime (id : List Γ → List Γ) (id : List Bool → List Bool)
      encodeListToBits := by
  let _ := Fintype.ofFinite Γ
  let w := finiteSymbolBitWidth Γ
  let bitAt (j : ℕ) (x : Γ) : Bool := (encodeFiniteSymbolBits x).getD j false
  let chunkPrefix (k : ℕ) (q : List Γ × ℕ) : List Bool :=
    (List.range k).map fun j ↦ (q.1.map (bitAt j)).getD q.2 false
  have hpref : ∀ k : ℕ,
      ComputableInPolyTime (encodeProdList (id : List Γ → List Γ) unaryUnit)
        (id : List Bool → List Bool) (chunkPrefix k) := by
    intro k; induction k with
    | zero => exact pconst []
    | succ k ih =>
      have hbit : ComputableInPolyTime (encodeProdList (id : List Γ → List Γ) unaryUnit)
          encodeBool (fun q : List Γ × ℕ ↦ (q.1.map (bitAt k)).getD q.2 false) :=
        ((pfst.comp (computableInPolyTime_map (bitAt k))).prodMk psnd).comp
          computableInPolyTime_list_getD
      refine (ih.prodMk (hbit.comp computableInPolyTime_list_encodeBool_to_list)).comp
        computableInPolyTime_list_append |>.of_eq fun ⟨L, i⟩ ↦ ?_
      simp only [Function.comp_apply, chunkPrefix, List.range_succ, List.map_append,
        List.map_cons, List.map_nil]
  have hflat := (computableInPolyTime_length (id : List Γ → List Γ)).build_flatMap_bool (hpref w)
  refine hflat.of_eq fun L ↦ ?_
  dsimp only [id_eq]
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, list_range_succ_eq, List.flatMap_cons, List.flatMap_map,
      encodeListToBits_cons]
    have hhead : chunkPrefix w (x :: xs, 0) = encodeFiniteSymbolBits x := by
      refine List.ext_getElem (by simp [chunkPrefix, length_encodeFiniteSymbolBits, w])
        fun j hj _ ↦ ?_
      have hjw : j < (encodeFiniteSymbolBits x).length := by
        simpa [chunkPrefix, length_encodeFiniteSymbolBits, w] using hj
      simp [chunkPrefix, bitAt, hjw]
    have htail : (List.range xs.length).flatMap (fun i ↦ chunkPrefix w (x :: xs, i + 1)) =
        encodeListToBits xs := by
      rw [← ih]
      refine List.flatMap_congr fun i _ ↦ ?_
      simp [chunkPrefix]
    change chunkPrefix w (x :: xs, 0) ++
      (List.range xs.length).flatMap (fun i ↦ chunkPrefix w (x :: xs, i + 1)) = _
    rw [hhead, htail]

/-- Generic polynomial-time equality testing `(a, b) ↦ decide (a = b)` under `encodeProdList ea ea`
for any injective encoding `ea : α → List αΓ` into a finite alphabet `αΓ`. -/
theorem computableInPolyTime_eq_of_injective {α αΓ : Type} [Finite αΓ] [DecidableEq α]
    {ea : α → List αΓ} (hea : Function.Injective ea) :
    ComputableInPolyTime (encodeProdList ea ea) encodeBool (fun p ↦ decide (p.1 = p.2)) := by
  have henc : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ encodeListToBits (ea a)) :=
    ((computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl).comp
      computableInPolyTime_encodeListToBits
  refine ((pfst.comp henc).prodMk (psnd.comp henc)).comp
    computableInPolyTime_list_eq_bool |>.of_eq fun ⟨a, b⟩ ↦ ?_
  simp only [Function.comp_apply, encodeListToBits_injective.eq_iff, hea.eq_iff]

/-! ### Section 4: Non-Vacuity Witness -/

private theorem bitChunkList_witness :
    encodeBitChunks [] = [] ∧
    encodeBitChunks [[true, false], [], [true]] =
      [true, true, true, false, false, false, false, false, true, true, false, false] ∧
    (encodeBitChunks [[true, false], [], [true]]).length = 12 ∧
    ([[true, false], [], [true]] : List (List Bool)).getD 0 [] = [true, false] ∧
    ([[true, false], [], [true]] : List (List Bool)).getD 2 [] = [true] ∧
    ([[true, false], [false]] : List (List Bool)).set 1 [true, true] =
      [[true, false], [true, true]] ∧
    encodeOptionBits (id : List Bool → List Bool) none = [false] ∧
    encodeOptionBits (id : List Bool → List Bool) (some [true, false]) = [true, true, false] ∧
    (some [true, false] : Option (List Bool)).isSome = true ∧
    (none : Option (List Bool)).getD [true] = [true] ∧
    encodeFiniteSymbolBits true ≠ encodeFiniteSymbolBits false ∧
    [true, false, true].length ≤ (encodeListToBits [true, false, true]).length := by
  refine ⟨rfl, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    encodeFiniteSymbolBits_injective.ne (by decide),
    length_le_length_encodeListToBits [true, false, true]⟩

end Computability
