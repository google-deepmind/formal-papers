module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat

/-!
# Framed Bitstring Lists and Canonical Signed Binary Integer Encodings

Combinatorial encoding and bit-vector layer building on `Computability.encodeBinaryNat`,
`Computability.evalBits`, and `Computability.encodeBinaryNatList`
(`PaperLib.Computability.Complexity.Partition`,
`PaperLib.Computability.Complexity.PolynomialTime.BinaryNat`):

- Prefix-free 2-bit delimiter encoding `Computability.encodeFramedBoolLists` for arbitrary lists of
  bitstrings (`List (List Bool)`), generalizing `encodeBinaryNatList`, together with pair-block
  indexing (`framedDelimCount`, `framedGetD_encodeFramedBoolLists`).
- Bit-level, LSB-first evaluation (`trimTrailingFalse`), and logarithmic length lemmas
  for `Computability.encodeBinaryNat`.
- Canonical sign-magnitude binary encoding `Computability.encodeBinaryInt` (`evalIntBits`) for `ℤ`
  and framed list encoding `Computability.encodeBinaryIntList` for `List ℤ`, with injectivity,
  exact/logarithmic length bounds, list sum/product envelopes, and concrete witnesses under
  standard Lean axioms.

## Main declarations

- `Computability.encodeFramedBoolLists`, `encodeFramedBoolLists_def`,
  `encodeFramedBoolLists_nil`, `encodeFramedBoolLists_cons`, `encodeFramedBoolLists_append`,
  `encodeFramedBoolLists_injective`, `length_encodeFramedBoolLists`,
  `encodeBinaryNatList_eq_encodeFramedBoolLists`, `framedDelimCount`,
  `framedDelimCount_encodeFramedBoolLists_half_len`, `framedGetD_encodeFramedBoolLists`.
- `Computability.encodeBinaryNat_eq_cons`, `Computability.getD_encodeBinaryNat`,
  `Computability.length_encodeBinaryNat_eq_zero_iff`,
  `Computability.length_encodeBinaryNat_of_pos`, `Computability.length_encodeBinaryNat_le_self`,
  `Computability.length_encodeBinaryNat_mul_le`, `Computability.encodeBinaryNat_mul_two_pow`.
- `Computability.effBitLenAux`, `Computability.trimTrailingFalse`,
  `trimTrailingFalse_eq_encodeBinaryNat`, `evalBits_mod_two_pow_succ`,
  `evalBits_lt_iff_exists_msb_diff`.
- `Computability.encodeBinaryInt`, `encodeBinaryInt_def`, `encodeBinaryInt_zero`,
  `encodeBinaryInt_ofNat`, `encodeBinaryInt_negSucc`, `encodeBinaryInt_injective`,
  `length_encodeBinaryInt`, `length_encodeBinaryInt_le`, `evalIntBits`,
  `evalIntBits_encodeBinaryInt`.
- `Computability.encodeBinaryIntList`, `encodeBinaryIntList_def`, `encodeBinaryIntList_nil`,
  `encodeBinaryIntList_cons`, `encodeBinaryIntList_append`, `encodeBinaryIntList_injective`,
  `length_le_length_encodeBinaryIntList`.
- Concrete witnesses: `encodeBinaryInt_five`, `encodeBinaryInt_neg_six`,
  `encodeFramedBoolLists_example`, `encodeBinaryIntList_example`.

## References

* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Framed List-of-Bitstrings Encoding (`encodeFramedBoolLists`) -/

/-- Prefix-free 2-bit delimiter encoding of `List (List Bool)`: each bit `b` of each element is
escaped as `[true, b]` and each element is terminated by `[false, false]`. -/
def encodeFramedBoolLists (ls : List (List Bool)) : List Bool :=
  ls.flatMap fun l ↦ l.flatMap (fun b ↦ [true, b]) ++ [false, false]

lemma encodeFramedBoolLists_def (ls : List (List Bool)) :
    encodeFramedBoolLists ls =
      ls.flatMap fun l ↦ l.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  rfl

@[simp, grind =] lemma encodeFramedBoolLists_nil : encodeFramedBoolLists [] = [] := by rfl

@[simp, grind =] lemma encodeFramedBoolLists_cons (l : List Bool) (ls : List (List Bool)) :
    encodeFramedBoolLists (l :: ls) =
      l.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ encodeFramedBoolLists ls := by
  simp [encodeFramedBoolLists_def, List.append_assoc]

@[simp, grind =] lemma encodeFramedBoolLists_append (ls₁ ls₂ : List (List Bool)) :
    encodeFramedBoolLists (ls₁ ++ ls₂) =
      encodeFramedBoolLists ls₁ ++ encodeFramedBoolLists ls₂ := by
  simp [encodeFramedBoolLists_def, List.flatMap_append]

private lemma framed_token_inj {bs₁ bs₂ r₁ r₂ : List Bool}
    (h : bs₁.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₁ =
      bs₂.flatMap (fun b ↦ [true, b]) ++ [false, false] ++ r₂) :
    bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil => simpa using h
    | cons _ _ => simp at h
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at h
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨hbs, hr⟩ := ih ht
      exact ⟨congrArg (b₁ :: ·) hbs, hr⟩

/-- `encodeFramedBoolLists` is injective on `List (List Bool)`. -/
theorem encodeFramedBoolLists_injective : Function.Injective encodeFramedBoolLists := by
  intro ls₁ ls₂ h
  induction ls₁ generalizing ls₂ with
  | nil =>
    cases ls₂ with
    | nil => rfl
    | cons _ _ =>
      have hlen := congrArg List.length h
      simp at hlen
  | cons l₁ ls₁ ih =>
    cases ls₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | cons l₂ ls₂ =>
      rw [encodeFramedBoolLists_cons, encodeFramedBoolLists_cons] at h
      obtain ⟨hl, hr⟩ := framed_token_inj h
      rw [hl, ih hr]

private lemma length_flatMap_escape (l : List Bool) :
    (l.flatMap fun b ↦ [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

/-- Exact encoded bit length of `encodeFramedBoolLists ls`. -/
lemma length_encodeFramedBoolLists (ls : List (List Bool)) :
    (encodeFramedBoolLists ls).length = 2 * (ls.map List.length).sum + 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [encodeFramedBoolLists_cons, List.length_append, List.length_append,
      length_flatMap_escape, ih]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.sum_cons]
    omega

/-- The number of elements in `ls` is bounded by the bit length of `encodeFramedBoolLists ls`. -/
lemma length_le_length_encodeFramedBoolLists (ls : List (List Bool)) :
    ls.length ≤ (encodeFramedBoolLists ls).length := by
  rw [length_encodeFramedBoolLists]
  omega

/-- `encodeBinaryNatList` is the specialization of `encodeFramedBoolLists` to `encodeBinaryNat`. -/
lemma encodeBinaryNatList_eq_encodeFramedBoolLists (ds : List ℕ) :
    encodeBinaryNatList ds = encodeFramedBoolLists (ds.map encodeBinaryNat) := by
  rw [encodeBinaryNatList_def, encodeFramedBoolLists_def, List.flatMap_map]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma list_map_range_getD (l : List Bool) :
    (List.range l.length).map (fun i ↦ l.getD i false) = l := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_framed_cons (l : List Bool) (ls : List (List Bool)) (p : ℕ) :
    (p < l.length →
      (encodeFramedBoolLists (l :: ls)).getD (2 * p) false = true ∧
      (encodeFramedBoolLists (l :: ls)).getD (2 * p + 1) false = l.getD p false) ∧
    (encodeFramedBoolLists (l :: ls)).getD (2 * l.length) false = false ∧
    (encodeFramedBoolLists (l :: ls)).getD (2 * l.length + 1) false = false ∧
    (encodeFramedBoolLists (l :: ls)).getD (2 * (l.length + 1 + p)) false =
      (encodeFramedBoolLists ls).getD (2 * p) false ∧
    (encodeFramedBoolLists (l :: ls)).getD (2 * (l.length + 1 + p) + 1) false =
      (encodeFramedBoolLists ls).getD (2 * p + 1) false := by
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r
    induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q
      refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  rw [encodeFramedBoolLists_cons, List.append_assoc]
  have h0 := (haux l ([false, false] ++ encodeFramedBoolLists ls) 0).2
  have h1 := (haux l ([false, false] ++ encodeFramedBoolLists ls) 1).2
  have hr1 := (haux l ([false, false] ++ encodeFramedBoolLists ls) (2 * p + 2)).2
  have hr2 := (haux l ([false, false] ++ encodeFramedBoolLists ls) (2 * p + 3)).2
  refine ⟨(haux _ _ p).1, by simpa using h0, by simpa using h1,
    by simpa [show 2 * (l.length + 1 + p) = 2 * l.length + (2 * p + 2) by omega] using hr1,
    by simpa [show 2 * (l.length + 1 + p) + 1 = 2 * l.length + (2 * p + 3) by omega] using hr2⟩

/-- Number of framed-list delimiter pairs `(false, _)` occurring strictly before pair index `k`. -/
def framedDelimCount (L : List Bool) (k : ℕ) : ℕ :=
  ((List.range k).filter fun q ↦ !(L.getD (2 * q) false)).length

lemma framedDelimCount_def (L : List Bool) (k : ℕ) :
    framedDelimCount L k = ((List.range k).filter fun q ↦ !(L.getD (2 * q) false)).length := by
  rfl

private lemma framedDelimCount_cons (l : List Bool) (ls : List (List Bool)) :
    (∀ p ≤ l.length, framedDelimCount (encodeFramedBoolLists (l :: ls)) p = 0) ∧
    (∀ q, framedDelimCount (encodeFramedBoolLists (l :: ls)) (l.length + 1 + q) =
      1 + framedDelimCount (encodeFramedBoolLists ls) q) := by
  have h0 : ∀ p ≤ l.length, framedDelimCount (encodeFramedBoolLists (l :: ls)) p = 0 :=
    fun p hp ↦ by
      simp only [framedDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff,
        List.mem_range]
      intro q hq
      rw [((getD_framed_cons l ls q).1 (by omega)).1]
      decide
  refine ⟨h0, fun q ↦ ?_⟩
  simp only [framedDelimCount_def]
  rw [show l.length + 1 + q = (l.length + 1) + q by omega, list_range_add, List.range_succ,
    List.filter_append, List.filter_append, List.length_append, List.length_append]
  have hz : ((List.range l.length).filter
      fun r ↦ !((encodeFramedBoolLists (l :: ls)).getD (2 * r) false)).length = 0 :=
    h0 l.length le_rfl
  have hm : ([l.length].filter
      fun r ↦ !((encodeFramedBoolLists (l :: ls)).getD (2 * r) false)).length = 1 := by
    simp only [List.filter_cons, List.filter_nil]
    rw [(getD_framed_cons l ls 0).2.1]
    rfl
  have ht : (((List.range q).map (l.length + 1 + ·)).filter
      fun r ↦ !((encodeFramedBoolLists (l :: ls)).getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦ !((encodeFramedBoolLists ls).getD (2 * r) false)).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun r _ ↦ ?_
    simp only [Function.comp_apply, (getD_framed_cons l ls r).2.2.2.1]
  omega

/-- Counting delimiters across all pairs of `encodeFramedBoolLists ls` recovers `ls.length`. -/
lemma framedDelimCount_encodeFramedBoolLists_half_len (ls : List (List Bool)) :
    framedDelimCount (encodeFramedBoolLists ls) ((encodeFramedBoolLists ls).length / 2) =
      ls.length := by
  induction ls with
  | nil => simp [framedDelimCount_def]
  | cons l ls ih =>
    have hhalf : (encodeFramedBoolLists (l :: ls)).length / 2 =
        l.length + 1 + (encodeFramedBoolLists ls).length / 2 := by
      simp only [length_encodeFramedBoolLists, List.map_cons, List.sum_cons, List.length_cons]
      omega
    rw [hhalf, (framedDelimCount_cons l ls).2, ih, List.length_cons]
    omega

/-- Pair-scan decoding identity recovering `ls.getD idx []` from `encodeFramedBoolLists ls`. -/
lemma framedGetD_encodeFramedBoolLists (ls : List (List Bool)) (idx : ℕ) :
    ((List.range ((encodeFramedBoolLists ls).length / 2)).flatMap fun p ↦
      if (encodeFramedBoolLists ls).getD (2 * p) false &&
          decide (framedDelimCount (encodeFramedBoolLists ls) p = idx) then
        [(encodeFramedBoolLists ls).getD (2 * p + 1) false]
      else []) = ls.getD idx [] := by
  induction ls generalizing idx with
  | nil => simp
  | cons l ls ih =>
    set L := encodeFramedBoolLists (l :: ls)
    have hhalf : L.length / 2 = l.length + 1 + (encodeFramedBoolLists ls).length / 2 := by
      simp only [L, length_encodeFramedBoolLists, List.map_cons, List.sum_cons, List.length_cons]
      omega
    rw [hhalf, show l.length + 1 + (encodeFramedBoolLists ls).length / 2 =
        (l.length + 1) + (encodeFramedBoolLists ls).length / 2 by omega,
      list_range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
    have hmid : ([l.length].flatMap fun p ↦
        if L.getD (2 * p) false && decide (framedDelimCount L p = idx) then
          [L.getD (2 * p + 1) false]
        else []) = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show L.getD (2 * l.length) false = false from (getD_framed_cons l ls 0).2.1]
      rfl
    rw [hmid, List.append_nil]
    cases idx with
    | zero =>
      have hhead : ((List.range l.length).flatMap fun p ↦
          if L.getD (2 * p) false && decide (framedDelimCount L p = 0) then
            [L.getD (2 * p + 1) false]
          else []) = l := by
        have hcongr : ((List.range l.length).flatMap fun p ↦
            if L.getD (2 * p) false && decide (framedDelimCount L p = 0) then
              [L.getD (2 * p + 1) false]
            else []) = (List.range l.length).flatMap fun p ↦ [l.getD p false] := by
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpl : p < l.length := List.mem_range.mp hp
          have hg := (getD_framed_cons l ls p).1 hpl
          have hd := (framedDelimCount_cons l ls).1 p (by omega)
          rw [show L.getD (2 * p) false = true from hg.1,
            show L.getD (2 * p + 1) false = l.getD p false from hg.2,
            show framedDelimCount L p = 0 from hd]
          rfl
        rw [hcongr]
        have h := congrArg (fun xs : List Bool ↦ xs.flatMap fun b ↦ [b]) (list_map_range_getD l)
        simpa [List.flatMap_map] using h
      have htail : (((List.range ((encodeFramedBoolLists ls).length / 2)).map
          (l.length + 1 + ·)).flatMap fun p ↦
          if L.getD (2 * p) false && decide (framedDelimCount L p = 0) then
            [L.getD (2 * p + 1) false]
          else []) = [] := by
        rw [List.flatMap_map, List.flatMap_eq_nil_iff]
        intro q _
        rw [show framedDelimCount L (l.length + 1 + q) =
            1 + framedDelimCount (encodeFramedBoolLists ls) q from (framedDelimCount_cons l ls).2 q]
        simp
      rw [hhead, htail, List.append_nil, List.getD_cons_zero]
    | succ idx' =>
      have hhead : ((List.range l.length).flatMap fun p ↦
          if L.getD (2 * p) false && decide (framedDelimCount L p = idx' + 1) then
            [L.getD (2 * p + 1) false]
          else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [show framedDelimCount L p = 0 from
          (framedDelimCount_cons l ls).1 p (by have := List.mem_range.mp hp; omega)]
        simp
      have htail : (((List.range ((encodeFramedBoolLists ls).length / 2)).map
          (l.length + 1 + ·)).flatMap fun p ↦
          if L.getD (2 * p) false && decide (framedDelimCount L p = idx' + 1) then
            [L.getD (2 * p + 1) false]
          else []) = ls.getD idx' [] := by
        rw [List.flatMap_map, ← ih idx']
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [show L.getD (2 * (l.length + 1 + q)) false =
            (encodeFramedBoolLists ls).getD (2 * q) false from (getD_framed_cons l ls q).2.2.2.1,
          show L.getD (2 * (l.length + 1 + q) + 1) false =
            (encodeFramedBoolLists ls).getD (2 * q + 1) false from
              (getD_framed_cons l ls q).2.2.2.2,
          show framedDelimCount L (l.length + 1 + q) =
            1 + framedDelimCount (encodeFramedBoolLists ls) q from (framedDelimCount_cons l ls).2 q]
        simp only [show (1 + framedDelimCount (encodeFramedBoolLists ls) q = idx' + 1) ↔
          (framedDelimCount (encodeFramedBoolLists ls) q = idx') by omega]
      rw [hhead, List.nil_append, htail, List.getD_cons_succ]

/-! ### Section 2: Bit-Level, Evaluation, and Logarithmic Lemmas for `encodeBinaryNat` -/

/-- Recursive cons decomposition of `encodeBinaryNat n` for nonzero `n`. -/
lemma encodeBinaryNat_eq_cons {n : ℕ} (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

/-- Bit lookup `(encodeBinaryNat n).getD i false` coincides with `n.testBit i` for all `i`. -/
lemma getD_encodeBinaryNat (n i : ℕ) : (encodeBinaryNat n).getD i false = n.testBit i := by
  induction i generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons hn, List.getD_cons_zero, Nat.testBit_zero]
  | succ i ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons hn, List.getD_cons_succ, ih (n / 2), Nat.testBit_succ]

/-- `encodeBinaryNat n = []` if and only if `n = 0`. -/
@[simp, grind =] lemma encodeBinaryNat_eq_nil_iff (n : ℕ) :
    encodeBinaryNat n = [] ↔ n = 0 :=
  ⟨fun h ↦ encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm), fun h ↦ by simp [h]⟩

/-- `(encodeBinaryNat n).length = 0` if and only if `n = 0`. -/
@[grind =] lemma length_encodeBinaryNat_eq_zero_iff (n : ℕ) :
    (encodeBinaryNat n).length = 0 ↔ n = 0 := by
  rw [List.length_eq_zero_iff, encodeBinaryNat_eq_nil_iff]

/-- For every positive natural number `n`, `(encodeBinaryNat n).length = Nat.log 2 n + 1`. -/
lemma length_encodeBinaryNat_of_pos {n : ℕ} (hn : 0 < n) :
    (encodeBinaryNat n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      simp [encodeBinaryNat_def, Nat.one_bits]
    · rw [encodeBinaryNat_eq_cons (by omega), List.length_cons,
        Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ n),
        ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)]

/-- Binary bit length never exceeds the value itself: `(encodeBinaryNat n).length ≤ n`. -/
lemma length_encodeBinaryNat_le_self (n : ℕ) : (encodeBinaryNat n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases h1 : n = 1
      · subst h1; simp [encodeBinaryNat_def, Nat.one_bits]
      · rw [encodeBinaryNat_eq_cons hn, List.length_cons]
        have := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
        omega

/-- Subadditivity of binary bit length under multiplication. -/
lemma length_encodeBinaryNat_mul_le (a b : ℕ) :
    (encodeBinaryNat (a * b)).length ≤ (encodeBinaryNat a).length + (encodeBinaryNat b).length := by
  refine length_encodeBinaryNat_le_of_lt_two_pow _ _ ?_
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_length_encodeBinaryNat a)
    (lt_two_pow_length_encodeBinaryNat b)

/-- Left-shifting a nonzero natural number by `k` prepends `k` zero bits in LSB-first encoding. -/
lemma encodeBinaryNat_mul_two_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    encodeBinaryNat (n * 2 ^ k) = List.replicate k false ++ encodeBinaryNat n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : n * 2 ^ (k + 1) ≠ 0 := by positivity
    rw [encodeBinaryNat_eq_cons hne]
    have hmod : n * 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ, ← mul_assoc]; omega
    have hdiv : n * 2 ^ (k + 1) / 2 = n * 2 ^ k := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
    rw [hmod, hdiv, ih]
    simp [List.replicate_succ]

private lemma testBit_eq_decide_div_mod (n k : ℕ) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  induction k generalizing n with
  | zero => simp [Nat.testBit_zero]
  | succ k ih =>
    rw [Nat.testBit_succ, ih (n / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma mod_two_pow_succ (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + if n.testBit k then 2 ^ k else 0 := by
  rw [testBit_eq_decide_div_mod]
  have h1 := Nat.div_add_mod' n (2 ^ k)
  have h2 := Nat.div_add_mod (n / 2 ^ k) 2
  have hr := Nat.mod_lt n (show 0 < 2 ^ k by positivity)
  have hq : (n / 2 ^ k) % 2 ≤ 1 := by omega
  have hqmul : (n / 2 ^ k) % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hq
  have hlt : (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ']; omega
  have heq : n = (n / 2 ^ k / 2) * 2 ^ (k + 1) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by
    rw [pow_succ']
    calc n = (n / 2 ^ k) * 2 ^ k + n % 2 ^ k := h1.symm
      _ = (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) * 2 ^ k + n % 2 ^ k := by rw [h2]
      _ = (n / 2 ^ k / 2) * (2 * 2 ^ k) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by ring
  have hmod : n % 2 ^ (k + 1) = (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k := by
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  by_cases h : (n / 2 ^ k) % 2 = 1
  · simp [h]; omega
  · have hz : (n / 2 ^ k) % 2 = 0 := by omega
    simp [hz]

/-- Bit-extraction recurrence for `n / 2 ^ k` using `(encodeBinaryNat n).getD k false`. -/
lemma div_two_pow_eq_encodeBinaryNat (n k : ℕ) :
    n / 2 ^ k = 2 * (n / 2 ^ (k + 1)) + if (encodeBinaryNat n).getD k false then 1 else 0 := by
  rw [getD_encodeBinaryNat, testBit_eq_decide_div_mod, pow_succ, ← Nat.div_div_eq_div_mul]
  have h := Nat.div_add_mod (n / 2 ^ k) 2
  by_cases hm : (n / 2 ^ k) % 2 = 1 <;> simp [hm] <;> omega

/-- Every bit `L.getD i false` equals `(evalBits L).testBit i`. -/
lemma getD_eq_testBit_evalBits (L : List Bool) (i : ℕ) :
    L.getD i false = (evalBits L).testBit i := by
  induction i generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons b bs =>
      simp only [List.getD_cons_zero, evalBits_cons, Nat.testBit_zero]
      cases b <;> simp
  | succ i ih =>
    cases L with
    | nil => simp
    | cons b bs =>
      simp only [List.getD_cons_succ, evalBits_cons, Nat.testBit_succ]
      rw [ih bs]
      congr 1
      cases b <;> simp; omega

/-- Appending LSB-first bitstrings adds the shifted upper part. -/
lemma evalBits_append (L₁ L₂ : List Bool) :
    evalBits (L₁ ++ L₂) = evalBits L₁ + evalBits L₂ * 2 ^ L₁.length := by
  induction L₁ with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, evalBits_cons, ih, List.length_cons, pow_succ']
    ring

/-- Prepending `k` false bits multiplies `evalBits L` by `2 ^ k`. -/
lemma evalBits_replicate_false_append (k : ℕ) (L : List Bool) :
    evalBits (List.replicate k false ++ L) = evalBits L * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, evalBits_cons, ih, pow_succ',
      Bool.false_eq_true, ↓reduceIte, zero_add]
    ring

/-- Step identity for `evalBits L % 2 ^ (k + 1)` in terms of `L.getD k false`. -/
lemma evalBits_mod_two_pow_succ (L : List Bool) (k : ℕ) :
    evalBits L % 2 ^ (k + 1) = evalBits L % 2 ^ k + if L.getD k false then 2 ^ k else 0 := by
  rw [mod_two_pow_succ, ← getD_eq_testBit_evalBits]

private lemma lt_iff_exists_msb_diff {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    a < b ↔ ∃ i < L, a.testBit i = false ∧ b.testBit i = true ∧
      ∀ j < L, i < j → a.testBit j = b.testBit j := by
  induction L generalizing a b with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    have hb0 : b = 0 := by simpa using hb
    subst ha0 hb0; simp
  | succ L ih =>
    have hma : a = a % 2 ^ L + if a.testBit L then 2 ^ L else 0 := by
      rw [← mod_two_pow_succ, Nat.mod_eq_of_lt ha]
    have hmb : b = b % 2 ^ L + if b.testBit L then 2 ^ L else 0 := by
      rw [← mod_two_pow_succ, Nat.mod_eq_of_lt hb]
    have hra : a % 2 ^ L < 2 ^ L := Nat.mod_lt a (by positivity)
    have hrb : b % 2 ^ L < 2 ^ L := Nat.mod_lt b (by positivity)
    have hsame : a.testBit L = b.testBit L →
        (a < b ↔ ∃ i < L + 1, a.testBit i = false ∧ b.testBit i = true ∧
          ∀ j < L + 1, i < j → a.testBit j = b.testBit j) := fun hteq ↦ by
      have hrec := ih hra hrb
      have hlt_eq : a < b ↔ a % 2 ^ L < b % 2 ^ L := by
        rw [hteq] at hma; omega
      rw [hlt_eq, hrec]
      refine ⟨fun ⟨i, hi, h1, h2, h3⟩ ↦ ⟨i, by omega, ?_, ?_, fun j hj hij ↦ ?_⟩,
        fun ⟨i, hi, h1, h2, h3⟩ ↦ ?_⟩
      · rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at h1
      · rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at h2
      · by_cases hjL : j < L
        · have := h3 j hjL hij
          rwa [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hjL,
            Bool.true_and, Bool.true_and] at this
        · obtain rfl : j = L := by omega
          exact hteq
      · have hiL : i < L := by
          by_contra hge
          obtain rfl : i = L := by omega
          rw [h1, h2] at hteq; cases hteq
        refine ⟨i, hiL, ?_, ?_, fun j hj hij ↦ ?_⟩
        · rw [Nat.testBit_mod_two_pow, decide_eq_true hiL, Bool.true_and]; exact h1
        · rw [Nat.testBit_mod_two_pow, decide_eq_true hiL, Bool.true_and]; exact h2
        · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj,
            Bool.true_and, Bool.true_and]
          exact h3 j (by omega) hij
    cases hta : a.testBit L <;> cases htb : b.testBit L
    · exact hsame (hta.trans htb.symm)
    · simp only [hta, htb, Bool.false_eq_true, ↓reduceIte, add_zero] at hma hmb
      exact ⟨fun _ ↦ ⟨L, Nat.lt_succ_self L, hta, htb, fun j hj hij ↦ by omega⟩, fun _ ↦ by omega⟩
    · simp only [hta, htb, Bool.false_eq_true, ↓reduceIte, add_zero] at hma hmb
      refine ⟨fun h ↦ by omega, fun ⟨i, hi, h1, _, h3⟩ ↦ ?_⟩
      by_cases hiL : i = L
      · subst hiL; rw [hta] at h1; cases h1
      · have := h3 L (Nat.lt_succ_self L) (by omega)
        rw [hta, htb] at this; cases this
    · exact hsame (hta.trans htb.symm)

/-- MSB-difference characterization of strict comparison `evalBits A < evalBits B`. -/
lemma evalBits_lt_iff_exists_msb_diff (A B : List Bool) :
    evalBits A < evalBits B ↔
      ∃ i < A.length + B.length, A.getD i false = false ∧ B.getD i false = true ∧
        ∀ j < A.length + B.length, i < j → A.getD j false = B.getD j false := by
  have ha : evalBits A < 2 ^ (A.length + B.length) :=
    lt_of_lt_of_le (evalBits_lt_two_pow A) (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : evalBits B < 2 ^ (A.length + B.length) :=
    lt_of_lt_of_le (evalBits_lt_two_pow B) (Nat.pow_le_pow_right (by decide) (by omega))
  simpa only [getD_eq_testBit_evalBits] using lt_iff_exists_msb_diff ha hb

/-- Effective bit-length prefix scan: largest `j + 1 ≤ k` with `L.getD j false = true`, or `0`. -/
def effBitLenAux (L : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if L.getD k false then k + 1 else effBitLenAux L k

lemma effBitLenAux_def (L : List Bool) (k : ℕ) :
    effBitLenAux L k =
      match k with | 0 => 0 | j + 1 => if L.getD j false then j + 1 else effBitLenAux L j := by
  cases k <;> rfl

@[simp, grind =] lemma effBitLenAux_zero (L : List Bool) : effBitLenAux L 0 = 0 := by rfl

@[simp, grind =] lemma effBitLenAux_succ (L : List Bool) (k : ℕ) :
    effBitLenAux L (k + 1) = if L.getD k false then k + 1 else effBitLenAux L k := by rfl

/-- `effBitLenAux L k ≤ k`. -/
lemma effBitLenAux_le (L : List Bool) (k : ℕ) : effBitLenAux L k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [effBitLenAux_succ]; split_ifs <;> omega

private lemma effBitLenAux_spec (L : List Bool) (k : ℕ) :
    (∀ j, effBitLenAux L k ≤ j → j < k → L.getD j false = false) ∧
    (effBitLenAux L k ≠ 0 → L.getD (effBitLenAux L k - 1) false = true) := by
  induction k with
  | zero => exact ⟨fun _ _ h ↦ by omega, fun h ↦ by simp at h⟩
  | succ k ih =>
    rw [effBitLenAux_succ]
    cases hk : L.getD k false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun j h1 h2 ↦ ?_, ih.2⟩
      by_cases hjk : j = k
      · subst hjk; exact hk
      · exact ih.1 j h1 (by omega)
    · simp only [↓reduceIte]
      exact ⟨fun j h1 h2 ↦ by omega, fun _ ↦ by simpa using hk⟩

/-- Canonicalization trimming trailing `false` bits from an LSB-first bitstring. -/
def trimTrailingFalse (L : List Bool) : List Bool :=
  (List.range (effBitLenAux L L.length)).map (fun i ↦ L.getD i false)

lemma trimTrailingFalse_def (L : List Bool) :
    trimTrailingFalse L = (List.range (effBitLenAux L L.length)).map (fun i ↦ L.getD i false) := by
  rfl

/-- Trimming trailing `false` bits from any `L : List Bool` produces
`encodeBinaryNat (evalBits L)`. -/
lemma trimTrailingFalse_eq_encodeBinaryNat (L : List Bool) :
    trimTrailingFalse L = encodeBinaryNat (evalBits L) := by
  set n := evalBits L
  have hbit : ∀ i, L.getD i false = n.testBit i := getD_eq_testBit_evalBits L
  have hlen : effBitLenAux L L.length = (encodeBinaryNat n).length := by
    rcases eq_or_ne n 0 with hn0 | hn
    · by_contra hne
      have hne0 : effBitLenAux L L.length ≠ 0 := by simpa [hn0] using hne
      have ht := (effBitLenAux_spec L L.length).2 hne0
      rw [hbit, hn0] at ht
      simp at ht
    · set m := (encodeBinaryNat n).length
      have hm_pos : 0 < m := by
        by_contra hm0
        exact hn ((length_encodeBinaryNat_eq_zero_iff n).mp (by omega))
      have hmsb : n.testBit (m - 1) = true := by
        rw [testBit_eq_decide_div_mod, decide_eq_true_eq]
        have h1 : m = Nat.log 2 n + 1 := length_encodeBinaryNat_of_pos (Nat.pos_of_ne_zero hn)
        have hlo : 2 ^ (m - 1) ≤ n := by
          rw [show m - 1 = Nat.log 2 n by omega]
          exact Nat.pow_log_le_self 2 hn
        have hhi : n < 2 ^ m := lt_two_pow_length_encodeBinaryNat n
        have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have hge : 1 ≤ n / 2 ^ (m - 1) :=
          (Nat.le_div_iff_mul_le (show 0 < 2 ^ (m - 1) by positivity)).mpr (by omega)
        have hlt : n / 2 ^ (m - 1) < 2 :=
          (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ (m - 1) by positivity)).mpr (by omega)
        omega
      have hm_lt : m - 1 < L.length := by
        by_contra hge
        have hf : L.getD (m - 1) false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hbit, hmsb] at hf; cases hf
      have hge_m : m ≤ effBitLenAux L L.length := by
        by_contra hlt
        have hf := (effBitLenAux_spec L L.length).1 (m - 1) (by omega) hm_lt
        rw [hbit, hmsb] at hf; cases hf
      have hle_m : effBitLenAux L L.length ≤ m := by
        by_contra hgt
        have ht := (effBitLenAux_spec L L.length).2 (by omega)
        rw [hbit, testBit_eq_decide_div_mod] at ht
        have hlt : n < 2 ^ (effBitLenAux L L.length - 1) := lt_of_lt_of_le
          (lt_two_pow_length_encodeBinaryNat n) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt] at ht
        simp at ht
      omega
  refine List.ext_getElem (by simp [trimTrailingFalse_def, hlen]) fun i hi _ ↦ ?_
  have hi' : i < (encodeBinaryNat n).length := by simpa [trimTrailingFalse_def, hlen] using hi
  simp only [trimTrailingFalse_def, List.getElem_map, List.getElem_range]
  rw [hbit i, ← getD_encodeBinaryNat n i, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-! ### Section 3: Canonical Signed Binary Integers (`encodeBinaryInt`, `encodeBinaryIntList`) -/

/-- Canonical sign-magnitude binary encoding of an integer `z : ℤ`: the leading sign bit is
`decide (z < 0)` (`false` for `z ≥ 0`, `true` for `z < 0`), followed by `encodeBinaryNat z.natAbs`.
In particular `0` encodes as `[false]`. -/
def encodeBinaryInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeBinaryNat z.natAbs

lemma encodeBinaryInt_def (z : ℤ) :
    encodeBinaryInt z = decide (z < 0) :: encodeBinaryNat z.natAbs := by
  rfl

@[simp, grind =] lemma encodeBinaryInt_zero : encodeBinaryInt 0 = [false] := by
  simp [encodeBinaryInt_def]

@[simp, grind =] lemma encodeBinaryInt_ofNat (n : ℕ) :
    encodeBinaryInt (n : ℤ) = false :: encodeBinaryNat n := by
  simp [encodeBinaryInt_def]

@[simp, grind =] lemma encodeBinaryInt_negSucc (n : ℕ) :
    encodeBinaryInt (Int.negSucc n) = true :: encodeBinaryNat (n + 1) := by
  simp [encodeBinaryInt_def, Int.negSucc_lt_zero]

/-- `encodeBinaryInt` is injective on `ℤ`. -/
theorem encodeBinaryInt_injective : Function.Injective encodeBinaryInt := by
  intro z₁ z₂ h
  simp only [encodeBinaryInt_def, List.cons.injEq] at h
  obtain ⟨hs, hm⟩ := h
  have habs : z₁.natAbs = z₂.natAbs := encodeBinaryNat_injective hm
  have hlt : z₁ < 0 ↔ z₂ < 0 := by
    have := congrArg (· = true) hs
    simpa using this
  omega

/-- Exact bit length of `encodeBinaryInt z`. -/
@[simp, grind =] lemma length_encodeBinaryInt (z : ℤ) :
    (encodeBinaryInt z).length = (encodeBinaryNat z.natAbs).length + 1 := by
  simp [encodeBinaryInt_def]

/-- Logarithmic upper bound on the bit length of `encodeBinaryInt z`. -/
lemma length_encodeBinaryInt_le (z : ℤ) :
    (encodeBinaryInt z).length ≤ Nat.log 2 z.natAbs + 2 := by
  rw [length_encodeBinaryInt]
  have := length_encodeBinaryNat_le z.natAbs
  omega

/-- Signed bit-vector evaluation decoding a sign-magnitude bitstring into `ℤ`. -/
def evalIntBits (Z : List Bool) : ℤ :=
  if Z.headD false then -(evalBits Z.tail : ℤ) else (evalBits Z.tail : ℤ)

lemma evalIntBits_def (Z : List Bool) :
    evalIntBits Z = if Z.headD false then -(evalBits Z.tail : ℤ) else (evalBits Z.tail : ℤ) := by
  rfl

/-- `evalIntBits` is a left inverse to `encodeBinaryInt`. -/
@[simp, grind =] lemma evalIntBits_encodeBinaryInt (z : ℤ) :
    evalIntBits (encodeBinaryInt z) = z := by
  cases z with
  | ofNat n => simp [evalIntBits_def, encodeBinaryInt_ofNat]
  | negSucc n =>
    rw [evalIntBits_def, encodeBinaryInt_negSucc]
    simp [Int.negSucc_eq]

/-- The magnitude of `evalIntBits Z` is `evalBits Z.tail`. -/
@[simp, grind =] lemma natAbs_evalIntBits (Z : List Bool) :
    (evalIntBits Z).natAbs = evalBits Z.tail := by
  rw [evalIntBits_def]
  cases Z.headD false <;> simp

/-- Prefix-free 2-bit delimiter binary encoding of `List ℤ`. -/
def encodeBinaryIntList (zs : List ℤ) : List Bool :=
  encodeFramedBoolLists (zs.map encodeBinaryInt)

lemma encodeBinaryIntList_def (zs : List ℤ) :
    encodeBinaryIntList zs = encodeFramedBoolLists (zs.map encodeBinaryInt) := by
  rfl

@[simp, grind =] lemma encodeBinaryIntList_nil : encodeBinaryIntList [] = [] := by rfl

@[simp, grind =] lemma encodeBinaryIntList_cons (z : ℤ) (zs : List ℤ) :
    encodeBinaryIntList (z :: zs) =
      (encodeBinaryInt z).flatMap (fun b ↦ [true, b]) ++ [false, false] ++
        encodeBinaryIntList zs := by
  simp [encodeBinaryIntList_def]

@[simp, grind =] lemma encodeBinaryIntList_append (zs₁ zs₂ : List ℤ) :
    encodeBinaryIntList (zs₁ ++ zs₂) =
      encodeBinaryIntList zs₁ ++ encodeBinaryIntList zs₂ := by
  simp [encodeBinaryIntList_def]

/-- `encodeBinaryIntList` is injective on `List ℤ`. -/
theorem encodeBinaryIntList_injective : Function.Injective encodeBinaryIntList :=
  encodeFramedBoolLists_injective.comp (List.map_injective_iff.mpr encodeBinaryInt_injective)

/-- The length of a list of integers is bounded by the bit length of `encodeBinaryIntList zs`. -/
theorem length_le_length_encodeBinaryIntList (zs : List ℤ) :
    zs.length ≤ (encodeBinaryIntList zs).length := by
  rw [encodeBinaryIntList_def]
  simpa using length_le_length_encodeFramedBoolLists (zs.map encodeBinaryInt)

/-- Power-of-two upper bound for `List.sum` in terms of `encodeBinaryNatList` bit length. -/
lemma natList_sum_lt_two_pow (ds : List ℕ) : ds.sum < 2 ^ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.sum_cons, encodeBinaryNatList_eq_encodeFramedBoolLists, List.map_cons,
      length_encodeFramedBoolLists]
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_map, List.length_map]
    have hd := lt_two_pow_length_encodeBinaryNat d
    have hb : (encodeBinaryNatList ds).length =
        2 * (ds.map (List.length ∘ encodeBinaryNat)).sum + 2 * ds.length := by
      rw [encodeBinaryNatList_eq_encodeFramedBoolLists, length_encodeFramedBoolLists, List.map_map,
        List.length_map]
    set a := (encodeBinaryNat d).length
    set b := (encodeBinaryNatList ds).length
    rw [show 2 * (a + (ds.map (List.length ∘ encodeBinaryNat)).sum) + 2 * (ds.length + 1) =
        2 * a + 2 + b by omega]
    have h1 : 2 ^ a ≤ 2 ^ (2 * a + 1 + b) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ b ≤ 2 ^ (2 * a + 1 + b) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (2 * a + 2 + b) = 2 ^ (2 * a + 1 + b) + 2 ^ (2 * a + 1 + b) := by
      rw [show 2 * a + 2 + b = (2 * a + 1 + b) + 1 by omega, pow_succ']; omega
    omega

/-- Bit length of `ds.prod` is bounded by the sum of element bit lengths plus `1`. -/
lemma length_encodeBinaryNat_prod_le (ds : List ℕ) :
    (encodeBinaryNat ds.prod).length ≤ (ds.map fun d ↦ (encodeBinaryNat d).length).sum + 1 := by
  induction ds with
  | nil => simp [encodeBinaryNat_def, Nat.one_bits]
  | cons d ds ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    have := length_encodeBinaryNat_mul_le d ds.prod
    omega

/-- Power-of-two upper bound for the sum of magnitudes in terms of `encodeBinaryIntList` length. -/
lemma intList_abs_sum_lt_two_pow (zs : List ℤ) :
    (zs.map Int.natAbs).sum < 2 ^ (encodeBinaryIntList zs).length := by
  have hle :
      (encodeBinaryNatList (zs.map Int.natAbs)).length ≤ (encodeBinaryIntList zs).length := by
    rw [encodeBinaryNatList_eq_encodeFramedBoolLists, encodeBinaryIntList_def,
      length_encodeFramedBoolLists, length_encodeFramedBoolLists]
    simp only [List.map_map, List.length_map]
    have hsum : (zs.map (List.length ∘ encodeBinaryNat ∘ Int.natAbs)).sum ≤
        (zs.map (List.length ∘ encodeBinaryInt)).sum := by
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, length_encodeBinaryInt]
        omega
    omega
  exact lt_of_lt_of_le (natList_sum_lt_two_pow (zs.map Int.natAbs))
    (Nat.pow_le_pow_right (by decide) hle)

/-! ### Section 4: Concrete Encoding Witnesses -/

/-- Concrete evaluation witness: `5` encodes as `[false, true, false, true]` (positive, LSB-first
`101₂`). -/
theorem encodeBinaryInt_five : encodeBinaryInt 5 = [false, true, false, true] := by
  rw [encodeBinaryInt_def, encodeBinaryNat_def]
  decide

/-- Concrete evaluation witness: `-6` encodes as `[true, false, true, true]` (negative, LSB-first
`011₂`). -/
theorem encodeBinaryInt_neg_six : encodeBinaryInt (-6) = [true, false, true, true] := by
  rw [encodeBinaryInt_def, encodeBinaryNat_def]
  decide

/-- Concrete evaluation witness for `encodeFramedBoolLists` on a 3-element list including `[]`. -/
theorem encodeFramedBoolLists_example :
    encodeFramedBoolLists [[true], [], [false, true]] =
      [true, true, false, false, false, false, true, false, true, true, false, false] := by
  decide

/-- Concrete evaluation witness for `encodeBinaryIntList` on `[0, 5, -6]`. -/
theorem encodeBinaryIntList_example :
    encodeBinaryIntList [0, 5, -6] =
      encodeFramedBoolLists [[false], [false, true, false, true], [true, false, true, true]] := by
  simp only [encodeBinaryIntList_def, List.map_cons, List.map_nil, encodeBinaryInt_zero,
    encodeBinaryInt_five, encodeBinaryInt_neg_six]

end Computability
