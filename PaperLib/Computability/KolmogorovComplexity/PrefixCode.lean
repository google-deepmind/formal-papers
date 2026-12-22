module

public import Mathlib.Computability.Partrec
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.InformationTheory.Coding.Kraft

/-!
# Binary Word Encodings, Prefix-Free Codes, Kraft's Inequality, and Additive Asymptotics

This module develops the discrete coding, binary word enumeration, Kraft-sum, self-delimiting
encoding, binary bit-decoding, and additive asymptotic infrastructure underlying plain and
prefix-free Kolmogorov complexity over binary words `List Bool`:

- Unary representations `Computability.natAsString` (`0^n`), fixed-length and bounded-length binary
  word levels (`Computability.stringsOfLength`, `Computability.wordsOfLength`,
  `Computability.stringsLengthLt`), and maximum word length (`Computability.maxLenList`).
- Basic prefix-freeness criteria, non-vacuity and non-tautology witnesses, Kraft's inequality in
  `ℝ` and `ℝ≥0∞` for finite and arbitrary prefix-free sets of binary strings, cumulative
  `Finset.Icc` partial sum bounds, and the bounded-length cardinality bound
  `Nat.card {σ ∈ S | |σ| ≤ r} ≤ 2^r` extending Mathlib's `InformationTheory.IsPrefixFree`.
- Self-delimiting unary index prefixing `Computability.encodeWithIndex` (`0^e 1 p`) and its
  primitive recursive parser `Computability.decodeWithIndex`, self-delimiting word pairing
  `Computability.pairStrings` (`0^{|x|} 1 x y`), self-delimiting word encoding
  `Computability.selfDelim` (`0^{|s|} 1 s`) and its prefix-free parser
  `Computability.decodeSelfDelim`, and least-significant-bit binary decoding `Computability.ofBits`.
- Asymptotic inequality (`Computability.AsymptoticLe`, `≤⁺`) and asymptotic equality
  (`Computability.AsymptoticEq`, `=⁺`) up to an additive constant, together with preorder,
  equivalence, pointwise-addition, `ℕ`-to-`ℝ` cast, and nontrivial separation properties.

## Main declarations

- `Computability.natAsString`, `Computability.stringsOfLength`, `Computability.wordsOfLength`,
  `Computability.maxLenList`, `Computability.stringsLengthLt`: unary binary words and finite sets
  and duplicate-free lists of binary words of prescribed or bounded length.
- `InformationTheory.isPrefixFree_empty`, `InformationTheory.isPrefixFree_singleton`,
  `InformationTheory.IsPrefixFree.of_length_eq`,
  `InformationTheory.IsPrefixFree.sum_two_inv_pow_length_le_one`,
  `InformationTheory.IsPrefixFree.sum_ennreal_two_inv_pow_length_le_one`,
  `InformationTheory.IsPrefixFree.summable_two_inv_pow_length`,
  `InformationTheory.IsPrefixFree.tsum_two_inv_pow_length_le_one`,
  `InformationTheory.IsPrefixFree.tsum_ennreal_two_inv_pow_length_le_one`,
  `InformationTheory.IsPrefixFree.sum_Icc_two_inv_pow_length_le_one`,
  `InformationTheory.IsPrefixFree.natCard_length_le`: prefix-freeness criteria, Kraft's inequality
  in `ℝ` and `ℝ≥0∞`, and prefix-free bounded-length cardinality bounds.
- `Computability.encodeWithIndex`, `Computability.decodeWithIndex`, `Computability.pairStrings`,
  `Computability.selfDelim`, `Computability.decodeSelfDelim`, `Computability.ofBits`:
  self-delimiting index, pair, and word encodings with primitive recursive parsers and binary
  bit-list evaluation.
- `Computability.AsymptoticLe`, `Computability.AsymptoticEq`: additive-constant asymptotic
  preorder and equivalence relations with scoped notations `≤⁺` and `=⁺` in `KolmogorovComplexity`.

## References

* Ryosuke Sugiura, Yutaka Kamamoto, Takehiro Moriya, *General Form of Almost Instantaneous
  Fixed-to-Variable-Length Codes*, arXiv:2203.08437 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

section UnaryAndWordLevels

/-- The unary binary word $0^n$ (`List.replicate n false`) representing $n \in \mathbb{N}$. -/
def natAsString (n : ℕ) : List Bool := List.replicate n false

/-- Definitional characterization of `Computability.natAsString` as `List.replicate n false`. -/
lemma natAsString_def (n : ℕ) : natAsString n = List.replicate n false := rfl

/-- `Computability.natAsString` at `0` is the empty binary word `[]`. -/
@[simp, grind =] lemma natAsString_zero : natAsString 0 = [] := rfl

/-- `Computability.natAsString` at `n + 1` prepends `false` to `Computability.natAsString n`. -/
@[simp, grind =]
lemma natAsString_succ (n : ℕ) : natAsString (n + 1) = false :: natAsString n := rfl

/-- The length of `Computability.natAsString n` equals `n`. -/
@[simp, grind =] lemma length_natAsString (n : ℕ) : (natAsString n).length = n :=
  List.length_replicate

/-- The unary word encoding `Computability.natAsString` is injective. -/
lemma natAsString_injective : Function.Injective natAsString :=
  fun _ _ h ↦ by simpa using congr_arg List.length h

/-- Two unary words `Computability.natAsString m` and `Computability.natAsString n` are equal if
and only if `m = n`. -/
@[simp, grind =] lemma natAsString_inj {m n : ℕ} : natAsString m = natAsString n ↔ m = n :=
  natAsString_injective.eq_iff

/-- The unary word map `Computability.natAsString` is primitive recursive. -/
lemma primrec_natAsString : Primrec natAsString := by
  have h : Primrec (Nat.rec ([] : List Bool) (fun _ l ↦ false :: l)) :=
    Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂
  refine h.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The unary word map `Computability.natAsString` is computable. -/
lemma computable_natAsString : Computable natAsString := primrec_natAsString.to_comp

/-- The finite set of all binary words in `List Bool` of exact length `n`. -/
def stringsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 =>
    (stringsOfLength n).map ⟨List.cons false, List.cons_injective⟩ ∪
      (stringsOfLength n).map ⟨List.cons true, List.cons_injective⟩

/-- `Computability.stringsOfLength` at `0` is the singleton `{[]}`. -/
@[simp, grind =] lemma stringsOfLength_zero : stringsOfLength 0 = {[]} := rfl

/-- Recursive step decomposing `Computability.stringsOfLength (n + 1)` into `false`-prefixed and
`true`-prefixed binary words of length `n`. -/
lemma stringsOfLength_succ (n : ℕ) :
    stringsOfLength (n + 1) =
      (stringsOfLength n).map ⟨List.cons false, List.cons_injective⟩ ∪
        (stringsOfLength n).map ⟨List.cons true, List.cons_injective⟩ := rfl

/-- A binary word `σ` belongs to `Computability.stringsOfLength n` if and only if
`σ.length = n`. -/
@[simp, grind =] lemma mem_stringsOfLength {σ : List Bool} {n : ℕ} :
    σ ∈ stringsOfLength n ↔ σ.length = n := by
  induction n generalizing σ with
  | zero => simp [stringsOfLength]
  | succ n ih =>
    cases σ with
    | nil => simp [stringsOfLength]
    | cons b τ => cases b <;> simp [stringsOfLength, ih]

/-- The finite set `Computability.stringsOfLength n` has cardinality `2 ^ n`. -/
@[simp, grind =] lemma card_stringsOfLength (n : ℕ) : (stringsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stringsOfLength_succ, Finset.card_union_of_disjoint]
    · simp [ih, Nat.pow_succ, mul_two]
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩
      simp at h

/-- Duplicate-free lexicographic list enumeration of all binary words of length `n`. -/
def wordsOfLength : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).map (List.cons false) ++ (wordsOfLength n).map (List.cons true)

/-- `Computability.wordsOfLength` at `0` is the singleton list `[[]]`. -/
@[simp, grind =] lemma wordsOfLength_zero : wordsOfLength 0 = [[]] := rfl

/-- `Computability.wordsOfLength` at `n + 1` concatenates the `false`-prefixed and `true`-prefixed
words of length `n`. -/
@[simp, grind =] lemma wordsOfLength_succ (n : ℕ) :
    wordsOfLength (n + 1) =
      (wordsOfLength n).map (List.cons false) ++ (wordsOfLength n).map (List.cons true) := rfl

/-- The list enumeration `Computability.wordsOfLength` is primitive recursive. -/
theorem primrec_wordsOfLength : Primrec wordsOfLength := by
  have hstep : Primrec (fun L : List (List Bool) ↦
      L.map (List.cons false) ++ L.map (List.cons true)) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂)
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  have h := Primrec.nat_iterate Primrec.id (Primrec.const [[]]) (hstep.comp Primrec.snd).to₂
  refine h.of_eq fun n ↦ ?_
  dsimp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- A binary word `w` belongs to `Computability.wordsOfLength n` if and only if `w.length = n`. -/
@[simp, grind =] lemma mem_wordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [wordsOfLength_succ, List.mem_append, List.mem_map]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · cases w with
      | nil => simp at hw
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        cases b
        · exact Or.inl ⟨u, ih.mpr hw, rfl⟩
        · exact Or.inr ⟨u, ih.mpr hw, rfl⟩

/-- For every `n : ℕ`, the list `Computability.wordsOfLength n` has no duplicate elements. -/
theorem nodup_wordsOfLength (n : ℕ) : (wordsOfLength n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton []
  | succ n ih =>
    rw [wordsOfLength_succ, List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, fun u hu v hv huv ↦ ?_⟩
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩
    rcases hv with ⟨_, _, rfl⟩
    simp at huv

/-- Converting `Computability.wordsOfLength n` to a `Finset` recovers
`Computability.stringsOfLength n`. -/
@[simp, grind =] lemma toFinset_wordsOfLength (n : ℕ) :
    (wordsOfLength n).toFinset = stringsOfLength n := by ext w; simp [mem_stringsOfLength]

/-- Maximum word length among the elements of a finite list `L` of words over an alphabet `A`
(equal to `0` on `[]`). -/
def maxLenList {A : Type*} (L : List (List A)) : ℕ := L.foldr (fun x m ↦ max x.length m) 0

/-- Definitional characterization of `Computability.maxLenList` as a right list fold. -/
lemma maxLenList_def {A : Type*} (L : List (List A)) :
    maxLenList L = L.foldr (fun x m ↦ max x.length m) 0 := rfl

/-- `Computability.maxLenList` on the empty list of words over `A` equals `0`. -/
@[simp, grind =] lemma maxLenList_nil {A : Type*} : maxLenList ([] : List (List A)) = 0 := rfl

/-- `Computability.maxLenList` on `x :: L` is `max x.length (maxLenList L)`. -/
@[simp, grind =] lemma maxLenList_cons {A : Type*} (x : List A) (L : List (List A)) :
    maxLenList (x :: L) = max x.length (maxLenList L) := rfl

/-- Over any `Primcodable` alphabet `A`, `Computability.maxLenList` is primitive recursive. -/
theorem primrec_maxLenList {A : Type*} [Primcodable A] : Primrec (maxLenList (A := A)) :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- Every word `x` belonging to a list of words `L` over `A` has length at most
`Computability.maxLenList L`. -/
theorem length_le_maxLenList {A : Type*} {L : List (List A)} {x : List A} (hx : x ∈ L) :
    x.length ≤ maxLenList L := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    rw [maxLenList_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-- For any Boolean predicate `p : α → Bool` and prefix bound `k : ℕ`, filtering `L.take k` yields
a list no longer than `L.filter p`. -/
theorem length_filter_take_le {α : Type*} (p : α → Bool) (k : ℕ) (L : List α) :
    ((L.take k).filter p).length ≤ (L.filter p).length := by
  have h : (L.filter p).length =
      ((L.take k).filter p).length + ((L.drop k).filter p).length := by
    conv_lhs => rw [← List.take_append_drop k L, List.filter_append, List.length_append]
  omega

/-- The finite set of all binary words in `List Bool` of length strictly less than `r`. -/
def stringsLengthLt (r : ℕ) : Finset (List Bool) := (Finset.range r).biUnion stringsOfLength

/-- Definitional characterization of `Computability.stringsLengthLt r` as the union of
`Computability.stringsOfLength k` for `k ∈ Finset.range r`. -/
lemma stringsLengthLt_def (r : ℕ) :
    stringsLengthLt r = (Finset.range r).biUnion stringsOfLength := rfl

/-- A binary word `σ` belongs to `Computability.stringsLengthLt r` if and only if
`σ.length < r`. -/
@[simp, grind =] lemma mem_stringsLengthLt {σ : List Bool} {r : ℕ} :
    σ ∈ stringsLengthLt r ↔ σ.length < r := by simp [stringsLengthLt]

/-- For every `r : ℕ`, `Computability.stringsLengthLt r` has cardinality `2 ^ r - 1` (including
`r = 0`, where `stringsLengthLt 0 = ∅` and `2 ^ 0 - 1 = 0`). -/
@[simp, grind =] lemma card_stringsLengthLt (r : ℕ) : (stringsLengthLt r).card = 2 ^ r - 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hdisj : Disjoint (stringsLengthLt r) (stringsOfLength r) := by
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      rw [mem_stringsLengthLt] at h₁; rw [mem_stringsOfLength] at h₂; omega
    have heq : stringsLengthLt (r + 1) = stringsLengthLt r ∪ stringsOfLength r := by
      ext σ; simp only [mem_stringsLengthLt, Finset.mem_union, mem_stringsOfLength]; omega
    rw [heq, Finset.card_union_of_disjoint hdisj, ih, card_stringsOfLength]
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega

/-- The set `{σ : List Bool | σ.length = n}` of binary words of length `n` is finite. -/
theorem finite_length_eq (n : ℕ) : {σ : List Bool | σ.length = n}.Finite :=
  (stringsOfLength n).finite_toSet.subset fun _ hσ ↦ by simpa using hσ

/-- The set `{σ : List Bool | σ.length < r}` of binary words of length strictly less than `r` is
finite. -/
lemma finite_length_lt (r : ℕ) : {σ : List Bool | σ.length < r}.Finite :=
  (stringsLengthLt r).finite_toSet.subset fun _ hσ ↦ by simpa using hσ

/-- For every `r : ℕ`, the finite set `{σ : List Bool | σ.length < r}` has `Nat.card` equal to
`2 ^ r - 1` (with `2 ^ 0 - 1 = 0` at `r = 0`). -/
theorem natCard_length_lt (r : ℕ) : Nat.card {σ : List Bool | σ.length < r} = 2 ^ r - 1 := by
  have heq : {σ : List Bool | σ.length < r} = (stringsLengthLt r : Set (List Bool)) := by
    ext σ; simp
  rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_stringsLengthLt]

/-- For any set `S : Set (List Bool)` and bound `r : ℕ`, the bounded-length subset
`{σ : List Bool | σ ∈ S ∧ σ.length ≤ r}` is finite. -/
lemma finite_mem_and_length_le (S : Set (List Bool)) (r : ℕ) :
    {σ : List Bool | σ ∈ S ∧ σ.length ≤ r}.Finite := by
  refine (finite_length_lt (r + 1)).subset fun σ hσ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hσ ⊢
  omega

end UnaryAndWordLevels

end Computability

namespace InformationTheory

open scoped ENNReal

section PrefixFreeKraft

/-- The empty set of lists over any alphabet `α` is prefix-free. -/
@[simp] theorem isPrefixFree_empty {α : Type*} : IsPrefixFree (∅ : Set (List α)) := by rintro _ ⟨⟩

/-- Every singleton set of lists over any alphabet `α` is prefix-free. -/
@[simp] theorem isPrefixFree_singleton {α : Type*} (x : List α) :
    IsPrefixFree ({x} : Set (List α)) := by rintro _ rfl _ rfl _; rfl

/-- Any set `S` of lists over `α` all of whose elements have common length `n` is prefix-free. -/
lemma IsPrefixFree.of_length_eq {α : Type*} {S : Set (List α)} (n : ℕ)
    (h : ∀ x ∈ S, x.length = n) : IsPrefixFree S := by
  intro p hp q hq ⟨r, hr⟩
  obtain rfl : r = [] := List.eq_nil_of_length_eq_zero <| by
    have hlen := congr_arg List.length hr
    rw [List.length_append, h p hp, h q hq] at hlen; omega
  simpa using hr

/-- Non-vacuity witness: there exists a nontrivial prefix-free set of binary strings. -/
theorem exists_isPrefixFree_nontrivial : ∃ S : Set (List Bool), S.Nontrivial ∧ IsPrefixFree S := by
  refine ⟨{[false], [true]}, ⟨[false], by simp, [true], by simp, by decide⟩, ?_⟩
  refine IsPrefixFree.of_length_eq 1 ?_
  rintro x (rfl | rfl) <;> rfl

/-- Non-tautology witness: there exists a set of binary strings that is not prefix-free. -/
theorem exists_not_isPrefixFree : ∃ S : Set (List Bool), ¬ IsPrefixFree S := by
  refine ⟨{[], [false]}, fun h ↦ ?_⟩
  have h1 : ([] : List Bool) = [false] := h [] (by simp) [false] (by simp) List.nil_prefix
  simp at h1

/-- Kraft's inequality in `ℝ` for a finite prefix-free set `F` of binary strings:
`∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length ≤ 1`. -/
lemma IsPrefixFree.sum_two_inv_pow_length_le_one {F : Finset (List Bool)}
    (hF : IsPrefixFree (F : Set (List Bool))) : ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length ≤ 1 := by
  simpa [one_div] using hF.finsetSum_one_div_card_pow_length_le_one

/-- Kraft's inequality in `ℝ≥0∞` for a finite prefix-free set `F` of binary strings:
`∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.length ≤ 1`. -/
lemma IsPrefixFree.sum_ennreal_two_inv_pow_length_le_one {F : Finset (List Bool)}
    (hF : IsPrefixFree (F : Set (List Bool))) : ∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.length ≤ 1 := by
  have hEq : (∑ σ ∈ F, (2 : ℝ≥0∞)⁻¹ ^ σ.length) =
      ENNReal.ofReal (∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hEq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hF.sum_two_inv_pow_length_le_one

/-- For any prefix-free set `S` of binary strings, the Kraft family `σ ↦ (2 : ℝ)⁻¹ ^ σ.1.length`
on `S` is summable in `ℝ`. -/
theorem IsPrefixFree.summable_two_inv_pow_length {S : Set (List Bool)} (hS : IsPrefixFree S) :
    Summable (fun σ : S ↦ (2 : ℝ)⁻¹ ^ σ.val.length) := by
  simpa [one_div] using hS.summable_one_div_card_pow_length

/-- Kraft's inequality in `ℝ` for an arbitrary prefix-free set `S` of binary strings (whose Kraft
series is summable by `InformationTheory.IsPrefixFree.summable_two_inv_pow_length`). -/
theorem IsPrefixFree.tsum_two_inv_pow_length_le_one {S : Set (List Bool)} (hS : IsPrefixFree S) :
    ∑' σ : S, (2 : ℝ)⁻¹ ^ σ.val.length ≤ 1 := by
  simpa [one_div] using hS.tsum_one_div_card_pow_length_le_one

/-- Kraft's inequality in `ℝ≥0∞` for an arbitrary prefix-free set `S` of binary strings. -/
theorem IsPrefixFree.tsum_ennreal_two_inv_pow_length_le_one {S : Set (List Bool)}
    (hS : IsPrefixFree S) : ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hsub : ((F.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (List Bool)) :
      Set (List Bool)) ⊆ S := by
    intro _ hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
  simpa using (hS.anti hsub).sum_ennreal_two_inv_pow_length_le_one

/-- For any injective sequence `f : ℕ → List Bool` whose range is prefix-free and any `n : ℕ`, the
cumulative partial sum over `Finset.Icc 1 n` satisfies
`∑ k ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (f k).length ≤ 1`. -/
lemma IsPrefixFree.sum_Icc_two_inv_pow_length_le_one {f : ℕ → List Bool}
    (hf : IsPrefixFree (Set.range f)) (hinj : Function.Injective f) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (f k).length ≤ 1 := by
  have hsub : (((Finset.Icc 1 n).map ⟨f, hinj⟩ : Finset (List Bool)) :
      Set (List Bool)) ⊆ Set.range f := by
    intro _ hx; rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  simpa using (hf.anti hsub).sum_two_inv_pow_length_le_one

/-- In any prefix-free set `S` of binary strings, the finite subset `{σ ∈ S | σ.length ≤ r}`
(`Computability.finite_mem_and_length_le`) has cardinality at most `2 ^ r`. -/
theorem IsPrefixFree.natCard_length_le {S : Set (List Bool)} (hS : IsPrefixFree S) (r : ℕ) :
    Nat.card {σ : List Bool | σ ∈ S ∧ σ.length ≤ r} ≤ 2 ^ r := by
  have hfin := Computability.finite_mem_and_length_le S r
  let F := hfin.toFinset
  have hFS : (F : Set (List Bool)) ⊆ S := fun σ hσ ↦ (hfin.mem_toFinset.mp hσ).1
  have hkraft := (hS.anti hFS).sum_two_inv_pow_length_le_one
  have hle : (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r ≤ ∑ σ ∈ F, (2 : ℝ)⁻¹ ^ σ.length := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ hσ ↦
      pow_le_pow_of_le_one (by positivity) (by norm_num) (hfin.mem_toFinset.mp hσ).2
  have hcardR : (F.card : ℝ) ≤ (2 : ℝ) ^ r := by
    have h1 : (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r ≤ 1 := hle.trans hkraft
    have hpos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    calc (F.card : ℝ) = (F.card : ℝ) * (2 : ℝ)⁻¹ ^ r * (2 : ℝ) ^ r := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      _ ≤ 1 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = (2 : ℝ) ^ r := one_mul _
  have hcardN : F.card ≤ 2 ^ r := by exact_mod_cast hcardR
  have hncard : Nat.card {σ : List Bool | σ ∈ S ∧ σ.length ≤ r} = F.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  omega

end PrefixFreeKraft

end InformationTheory

namespace Computability

section SelfDelimiting

open InformationTheory

/-- Self-delimiting unary index encoding $0^e 1 p$ of `e : ℕ` and `p : List Bool`. -/
def encodeWithIndex (e : ℕ) (p : List Bool) : List Bool := natAsString e ++ true :: p

/-- Definitional characterization of `Computability.encodeWithIndex e p`. -/
lemma encodeWithIndex_def (e : ℕ) (p : List Bool) :
    encodeWithIndex e p = natAsString e ++ true :: p := rfl

/-- Appending `p` to `Computability.encodeWithIndex e []` yields
`Computability.encodeWithIndex e p`. -/
@[simp, grind =] lemma encodeWithIndex_nil_append (e : ℕ) (p : List Bool) :
    encodeWithIndex e [] ++ p = encodeWithIndex e p := by simp [encodeWithIndex]

/-- The length of `Computability.encodeWithIndex e p` equals `e + 1 + p.length`. -/
@[simp, grind =] lemma length_encodeWithIndex (e : ℕ) (p : List Bool) :
    (encodeWithIndex e p).length = e + 1 + p.length := by
  simp only [encodeWithIndex, List.length_append, length_natAsString, List.length_cons]; omega

/-- The uncurried self-delimiting index encoder `(e, p) ↦ Computability.encodeWithIndex e p` is
primitive recursive on `ℕ × List Bool`. -/
lemma primrec_encodeWithIndex :
    Primrec (fun ep : ℕ × List Bool ↦ encodeWithIndex ep.1 ep.2) :=
  Primrec.list_append.comp (primrec_natAsString.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)

/-- Partial parser for `Computability.encodeWithIndex`, splitting `u : List Bool` at its first
`true` bit into `(e, p)` where `e` counts the leading `false` bits. -/
def decodeWithIndex (u : List Bool) : Option (ℕ × List Bool) :=
  match u.dropWhile (fun b ↦ !b) with
  | [] => none
  | _ :: p => some ((u.takeWhile (fun b ↦ !b)).length, p)

/-- Definitional characterization of `Computability.decodeWithIndex` via `List.dropWhile` and
`List.takeWhile` on leading `false` bits. -/
lemma decodeWithIndex_def (u : List Bool) :
    decodeWithIndex u =
      match u.dropWhile (fun b ↦ !b) with
      | [] => none
      | _ :: p => some ((u.takeWhile (fun b ↦ !b)).length, p) := rfl

/-- `Computability.decodeWithIndex` on `[]` returns `none`. -/
@[simp, grind =] lemma decodeWithIndex_nil : decodeWithIndex [] = none := rfl

/-- `Computability.decodeWithIndex` on `true :: p` returns `some (0, p)`. -/
@[simp, grind =] lemma decodeWithIndex_true_cons (p : List Bool) :
    decodeWithIndex (true :: p) = some (0, p) := rfl

/-- Dropping leading `false` bits from `Computability.encodeWithIndex e p` leaves `true :: p`. -/
@[simp, grind =] lemma dropWhile_encodeWithIndex (e : ℕ) (p : List Bool) :
    (encodeWithIndex e p).dropWhile (fun b ↦ !b) = true :: p := by
  induction e with
  | zero => rfl
  | succ _ ih => exact ih

/-- Taking leading `false` bits from `Computability.encodeWithIndex e p` recovers
`Computability.natAsString e`. -/
@[simp, grind =] lemma takeWhile_encodeWithIndex (e : ℕ) (p : List Bool) :
    (encodeWithIndex e p).takeWhile (fun b ↦ !b) = natAsString e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [encodeWithIndex, natAsString_succ, List.cons_append] at ih ⊢
    rw [List.takeWhile_cons_of_pos (by decide), ih]

/-- Parsing `Computability.encodeWithIndex e p` via `Computability.decodeWithIndex` recovers
`some (e, p)`. -/
@[simp, grind =] lemma decodeWithIndex_encodeWithIndex (e : ℕ) (p : List Bool) :
    decodeWithIndex (encodeWithIndex e p) = some (e, p) := by simp [decodeWithIndex]

/-- `Computability.decodeWithIndex u` equals `some (e, p)` if and only if
`u = Computability.encodeWithIndex e p`. -/
lemma decodeWithIndex_eq_some_iff {u : List Bool} {e : ℕ} {p : List Bool} :
    decodeWithIndex u = some (e, p) ↔ u = encodeWithIndex e p := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact decodeWithIndex_encodeWithIndex e p⟩
  induction u generalizing e with
  | nil => simp [decodeWithIndex] at h
  | cons b q ih =>
    cases b
    · simp only [decodeWithIndex, Bool.not_false, List.dropWhile_cons_of_pos,
        List.takeWhile_cons_of_pos, List.length_cons] at h
      rcases hq : q.dropWhile (fun b ↦ !b) with _ | ⟨_, _⟩
      · simp [hq] at h
      · simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact congr_arg (List.cons false) (ih (by simp [decodeWithIndex, hq]))
    · simp only [decodeWithIndex, Bool.not_true, Bool.false_eq_true, not_false_eq_true,
        List.dropWhile_cons_of_neg, List.takeWhile_cons_of_neg, List.length_nil,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl

/-- `Computability.encodeWithIndex e₁ p₁` is a prefix of `Computability.encodeWithIndex e₂ p₂` if
and only if `e₁ = e₂` and `p₁ <+: p₂`. -/
lemma encodeWithIndex_isPrefix_iff {e₁ e₂ : ℕ} {p₁ p₂ : List Bool} :
    encodeWithIndex e₁ p₁ <+: encodeWithIndex e₂ p₂ ↔ e₁ = e₂ ∧ p₁ <+: p₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, r, hr⟩ ↦ ⟨r, by simp [encodeWithIndex, ← hr]⟩⟩
  induction e₁ generalizing e₂ with
  | zero =>
    cases e₂ with
    | zero => simpa [encodeWithIndex] using h
    | succ _ => simp [encodeWithIndex] at h
  | succ e₁ ih =>
    cases e₂ with
    | zero => simp [encodeWithIndex] at h
    | succ _ =>
      simp only [encodeWithIndex, natAsString_succ, List.cons_append, List.cons_prefix_cons,
        true_and] at h
      rcases ih h with ⟨rfl, hp⟩; exact ⟨rfl, hp⟩

/-- The self-delimiting unary index map `e ↦ Computability.encodeWithIndex e []` ($0^e 1$) is
injective. -/
lemma encodeWithIndex_nil_injective : Function.Injective (fun e ↦ encodeWithIndex e []) :=
  fun _ _ h ↦ (encodeWithIndex_isPrefix_iff.mp ⟨[], by simpa using h⟩).1

/-- The range of `e ↦ Computability.encodeWithIndex e []` ($0^e 1$) is a prefix-free set of binary
words. -/
lemma isPrefixFree_range_encodeWithIndex_nil :
    IsPrefixFree (Set.range fun e ↦ encodeWithIndex e []) := by
  rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hpref
  rw [(encodeWithIndex_isPrefix_iff.mp hpref).1]

/-- For every `n : ℕ`, the cumulative Kraft sum of `Computability.encodeWithIndex k []` over
`1 ≤ k ≤ n` satisfies `∑ k ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (encodeWithIndex k []).length ≤ 1`. -/
theorem sum_Icc_two_inv_pow_length_encodeWithIndex_le_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ (encodeWithIndex k []).length ≤ 1 :=
  isPrefixFree_range_encodeWithIndex_nil.sum_Icc_two_inv_pow_length_le_one
    encodeWithIndex_nil_injective n

/-- The partial parser `Computability.decodeWithIndex` is primitive recursive. -/
lemma primrec_decodeWithIndex : Primrec decodeWithIndex := by
  have hdrop : Primrec (List.dropWhile (fun b : Bool ↦ !b)) := Primrec.list_dropWhile Primrec.not
  have htake : Primrec (fun u : List Bool ↦ (u.takeWhile (fun b ↦ !b)).length) :=
    Primrec.list_length.comp (Primrec.list_takeWhile Primrec.not)
  have hres : Primrec (fun u : List Bool ↦
      if u.dropWhile (fun b ↦ !b) = [] then none
      else some ((u.takeWhile (fun b ↦ !b)).length, (u.dropWhile (fun b ↦ !b)).tail)) :=
    Primrec.ite (Primrec.eq.comp hdrop (Primrec.const [])) (Primrec.const none)
      (Primrec.option_some.comp (htake.pair (Primrec.list_tail.comp hdrop)))
  refine hres.of_eq fun u ↦ ?_
  simp only [decodeWithIndex]
  rcases u.dropWhile (fun b ↦ !b) <;> simp

/-- Self-delimiting pairing $0^{|x|} 1 x y$ of two binary words `x y : List Bool`. -/
def pairStrings (x y : List Bool) : List Bool := encodeWithIndex x.length (x ++ y)

/-- Definitional characterization of `Computability.pairStrings x y`. -/
lemma pairStrings_def (x y : List Bool) :
    pairStrings x y = encodeWithIndex x.length (x ++ y) := rfl

/-- The length of `Computability.pairStrings x y` equals `2 * x.length + y.length + 1`. -/
@[simp, grind =] lemma length_pairStrings (x y : List Bool) :
    (pairStrings x y).length = 2 * x.length + y.length + 1 := by
  simp only [pairStrings, length_encodeWithIndex, List.length_append]; omega

/-- The uncurried self-delimiting pairing map `Function.uncurry Computability.pairStrings` is
injective on `List Bool × List Bool`. -/
lemma pairStrings_uncurry_injective : Function.Injective (Function.uncurry pairStrings) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have hd := congr_arg decodeWithIndex h
  simp only [Function.uncurry_apply_pair, pairStrings, decodeWithIndex_encodeWithIndex,
    Option.some.injEq, Prod.mk.injEq] at hd
  rcases List.append_inj hd.2 hd.1 with ⟨rfl, rfl⟩; rfl

/-- Two self-delimiting pairs `Computability.pairStrings x₁ y₁` and
`Computability.pairStrings x₂ y₂` are equal if and only if `x₁ = x₂` and `y₁ = y₂`. -/
@[simp, grind =] lemma pairStrings_inj {x₁ x₂ y₁ y₂ : List Bool} :
    pairStrings x₁ y₁ = pairStrings x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simpa [Prod.mk.injEq] using
    (pairStrings_uncurry_injective.eq_iff (a := (x₁, y₁)) (b := (x₂, y₂)))

/-- Equal self-delimiting pairs under `Computability.pairStrings` have equal first components. -/
lemma eq_left_of_pairStrings_eq {x₁ x₂ y₁ y₂ : List Bool}
    (h : pairStrings x₁ y₁ = pairStrings x₂ y₂) : x₁ = x₂ :=
  (pairStrings_inj.mp h).1

/-- Equal self-delimiting pairs under `Computability.pairStrings` have equal second components. -/
lemma eq_right_of_pairStrings_eq {x₁ x₂ y₁ y₂ : List Bool}
    (h : pairStrings x₁ y₁ = pairStrings x₂ y₂) : y₁ = y₂ :=
  (pairStrings_inj.mp h).2

/-- The uncurried self-delimiting pairing map `(x, y) ↦ Computability.pairStrings x y` is primitive
recursive on `List Bool × List Bool`. -/
lemma primrec_pairStrings : Primrec (fun xy : List Bool × List Bool ↦ pairStrings xy.1 xy.2) :=
  primrec_encodeWithIndex.comp
    (Primrec.pair (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_append.comp Primrec.fst Primrec.snd))

/-- Self-delimiting encoding $0^{|s|} 1 s$ of a binary word `s : List Bool`. -/
def selfDelim (s : List Bool) : List Bool := encodeWithIndex s.length s

/-- Definitional characterization of `Computability.selfDelim s`. -/
lemma selfDelim_def (s : List Bool) : selfDelim s = encodeWithIndex s.length s := rfl

/-- The length of `Computability.selfDelim s` equals `2 * s.length + 1`. -/
@[simp, grind =] lemma length_selfDelim (s : List Bool) :
    (selfDelim s).length = 2 * s.length + 1 := by
  simp only [selfDelim, length_encodeWithIndex]; omega

/-- The self-delimiting word encoding `Computability.selfDelim` is primitive recursive. -/
lemma primrec_selfDelim : Primrec selfDelim :=
  primrec_encodeWithIndex.comp (Primrec.pair Primrec.list_length Primrec.id)

/-- Partial parser for `Computability.selfDelim`: parses `u` via `Computability.decodeWithIndex`
into `(n, s)` and verifies `s.length = n`. -/
def decodeSelfDelim (u : List Bool) : Option (List Bool) :=
  match decodeWithIndex u with
  | none => none
  | some (n, s) => if s.length = n then some s else none

/-- Definitional characterization of `Computability.decodeSelfDelim`. -/
lemma decodeSelfDelim_def (u : List Bool) :
    decodeSelfDelim u =
      match decodeWithIndex u with
      | none => none
      | some (n, s) => if s.length = n then some s else none := rfl

/-- Parsing `Computability.selfDelim s` via `Computability.decodeSelfDelim` recovers `some s`. -/
@[simp, grind =] lemma decodeSelfDelim_selfDelim (s : List Bool) :
    decodeSelfDelim (selfDelim s) = some s := by simp [decodeSelfDelim, selfDelim]

/-- `Computability.decodeSelfDelim u` equals `some s` if and only if
`u = Computability.selfDelim s`. -/
lemma decodeSelfDelim_eq_some_iff {u s : List Bool} :
    decodeSelfDelim u = some s ↔ u = selfDelim s := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact decodeSelfDelim_selfDelim s⟩
  simp only [decodeSelfDelim] at h
  rcases hd : decodeWithIndex u with _ | ⟨n, p⟩
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hlen
    simp only [Option.some.injEq] at h
    subst h; subst hlen
    exact decodeWithIndex_eq_some_iff.mp hd

/-- The range of `Computability.selfDelim` is a prefix-free set of binary words. -/
lemma isPrefixFree_range_selfDelim : IsPrefixFree (Set.range selfDelim) := by
  rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hpref
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨hlen, t, ht⟩
  have hlen_t : t = [] := by
    have hsum := congr_arg List.length ht
    rw [List.length_append, hlen] at hsum
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hlen_t; rw [List.append_nil] at ht; subst ht; rfl

/-- The partial parser `Computability.decodeSelfDelim` is primitive recursive. -/
lemma primrec_decodeSelfDelim : Primrec decodeSelfDelim := by
  have h1 : Primrec (fun u : List Bool ↦ (decodeWithIndex u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeWithIndex
  have hpair : Primrec (fun u : List Bool ↦ (decodeWithIndex u).getD (0, [])) :=
    Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hn : Primrec (fun u : List Bool ↦ ((decodeWithIndex u).getD (0, [])).1) :=
    Primrec.fst.comp hpair
  have hs : Primrec (fun u : List Bool ↦ ((decodeWithIndex u).getD (0, [])).2) :=
    Primrec.snd.comp hpair
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeWithIndex u).isSome = true ∧
        ((decodeWithIndex u).getD (0, [])).2.length = ((decodeWithIndex u).getD (0, [])).1) :=
    (Primrec.eq.comp h1 (Primrec.const true)).and
      (Primrec.eq.comp (Primrec.list_length.comp hs) hn)
  have hres : Primrec (fun u : List Bool ↦
      if (decodeWithIndex u).isSome = true ∧
          ((decodeWithIndex u).getD (0, [])).2.length = ((decodeWithIndex u).getD (0, [])).1 then
        some ((decodeWithIndex u).getD (0, [])).2
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp hs) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  simp only [decodeSelfDelim]
  rcases decodeWithIndex u with _ | ⟨n, s⟩ <;> simp

/-- Least-significant-bit-first binary evaluation of a boolean list `s : List Bool` into `ℕ`
(matching `Nat.bits`). -/
def ofBits (s : List Bool) : ℕ := s.foldr Nat.bit 0

/-- Definitional characterization of `Computability.ofBits` as `s.foldr Nat.bit 0`. -/
lemma ofBits_def (s : List Bool) : ofBits s = s.foldr Nat.bit 0 := rfl

/-- Evaluating `Computability.ofBits` on `[]` yields `0`. -/
@[simp, grind =] lemma ofBits_nil : ofBits [] = 0 := rfl

/-- Evaluating `Computability.ofBits` on `b :: s` applies `Nat.bit b` to
`Computability.ofBits s`. -/
@[simp, grind =]
lemma ofBits_cons (b : Bool) (s : List Bool) : ofBits (b :: s) = Nat.bit b (ofBits s) := rfl

/-- `Computability.ofBits` is a left inverse to `Nat.bits` on all `n : ℕ`. -/
@[simp, grind =] lemma ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h ih => rw [Nat.bits_append_bit m b h, ofBits_cons, ih]

/-- The binary bit-list decoding `Computability.ofBits` is primitive recursive. -/
lemma primrec_ofBits : Primrec ofBits := by
  have hbit : Primrec (fun bs : Bool × ℕ ↦ Nat.bit bs.1 bs.2) := by
    have hmul : Primrec (fun bs : Bool × ℕ ↦ 2 * bs.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
    exact (Primrec.cond Primrec.fst
      (Primrec.nat_add.comp hmul (Primrec.const 1)) hmul).of_eq fun ⟨b, _⟩ ↦ by
      cases b <;> rfl
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) (hbit.comp Primrec.snd).to₂

/-- For every `n : ℕ`, the binary expansion `n.bits` has length at most `Nat.log2 n + 1` (under the
standard convention `Nat.log2 0 = 0`, where `(0 : ℕ).bits = []` has length `0 ≤ 0 + 1`). -/
lemma length_bits_le_log2_add_one (n : ℕ) : n.bits.length ≤ Nat.log2 n + 1 := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp
  | one => simp
  | bit b m hm ih =>
    have hshift : (Nat.bit b m) >>> 1 ≠ 0 := by simpa using hm
    rw [Nat.bits_append_bit m b (by simp [hm]), List.length_cons,
      Nat.log2_eq_succ_log2_shiftRight hshift, Nat.bit_shiftRight_one]
    omega

/-- For every `n : ℕ`, four times the bit-length `n.bits.length` is bounded above by `n + 8`. -/
lemma four_mul_length_bits_le (n : ℕ) : 4 * n.bits.length ≤ n + 8 := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, List.length_cons]
    have hbit : 2 * m ≤ Nat.bit b m := by cases b <;> simp [Nat.bit]
    rcases m with _ | _ | _ | _ | m
    · cases b <;> revert h <;> decide
    · cases b <;> decide
    · cases b <;> decide
    · cases b <;> decide
    · omega

end SelfDelimiting

section Asymptotics

/-- Asymptotic inequality up to an additive constant (`f ≤⁺ g`): for functions `f g : α → β` into a
type `β` equipped with `Add` and `LE`, there exists `c : β` such that `f x ≤ g x + c` for all
`x : α`. -/
def AsymptoticLe {α β : Type*} [Add β] [LE β] (f g : α → β) : Prop :=
  ∃ c : β, ∀ x : α, f x ≤ g x + c

/-- Definitional equality for `Computability.AsymptoticLe`. -/
lemma asymptoticLe_def {α β : Type*} [Add β] [LE β] (f g : α → β) :
    AsymptoticLe f g = (∃ c : β, ∀ x : α, f x ≤ g x + c) := rfl

/-- Logical characterization of `Computability.AsymptoticLe f g` by uniform boundedness up to an
additive constant `c : β`. -/
@[simp, grind =] lemma asymptoticLe_iff {α β : Type*} [Add β] [LE β] {f g : α → β} :
    AsymptoticLe f g ↔ ∃ c : β, ∀ x : α, f x ≤ g x + c := Iff.rfl

/-- Asymptotic equality up to an additive constant (`f =⁺ g`): mutual `Computability.AsymptoticLe`
bounds `AsymptoticLe f g ∧ AsymptoticLe g f`. -/
def AsymptoticEq {α β : Type*} [Add β] [LE β] (f g : α → β) : Prop :=
  AsymptoticLe f g ∧ AsymptoticLe g f

/-- Definitional equality for `Computability.AsymptoticEq`. -/
lemma asymptoticEq_def {α β : Type*} [Add β] [LE β] (f g : α → β) :
    AsymptoticEq f g = (AsymptoticLe f g ∧ AsymptoticLe g f) := rfl

/-- Logical characterization of `Computability.AsymptoticEq f g` as mutual
`Computability.AsymptoticLe` bounds. -/
@[simp, grind =] lemma asymptoticEq_iff {α β : Type*} [Add β] [LE β] {f g : α → β} :
    AsymptoticEq f g ↔ AsymptoticLe f g ∧ AsymptoticLe g f := Iff.rfl

/-- Scoped notation `f ≤⁺ g` for `Computability.AsymptoticLe f g` in `KolmogorovComplexity`. -/
scoped[KolmogorovComplexity] infix:50 " ≤⁺ " => Computability.AsymptoticLe

/-- Scoped notation `f =⁺ g` for `Computability.AsymptoticEq f g` in `KolmogorovComplexity`. -/
scoped[KolmogorovComplexity] infix:50 " =⁺ " => Computability.AsymptoticEq

/-- `Computability.AsymptoticLe` is reflexive on functions into any preordered type `β` equipped
with `AddZeroClass`. -/
@[refl] lemma AsymptoticLe.refl {α β : Type*} [AddZeroClass β] [Preorder β] (f : α → β) :
    AsymptoticLe f f :=
  ⟨0, fun x ↦ by simp⟩

/-- `Computability.AsymptoticLe` is transitive on functions into any preordered additive semigroup
`β` with right-monotone addition (`AddRightMono β`). -/
lemma AsymptoticLe.trans {α β : Type*} [AddSemigroup β] [Preorder β] [AddRightMono β]
    {f g h : α → β} (hfg : AsymptoticLe f g) (hgh : AsymptoticLe g h) :
    AsymptoticLe f h := by
  rcases hfg with ⟨c₁, hc₁⟩
  rcases hgh with ⟨c₂, hc₂⟩
  exact ⟨c₂ + c₁, fun x ↦
    (hc₁ x).trans ((add_le_add_left (hc₂ x) c₁).trans_eq (add_assoc (h x) c₂ c₁))⟩

/-- `Computability.AsymptoticLe` is preserved under pointwise addition on functions into any
preordered commutative additive semigroup `β` with bi-monotone addition. -/
lemma AsymptoticLe.add {α β : Type*} [AddCommSemigroup β] [Preorder β]
    [AddLeftMono β] [AddRightMono β] {f₁ g₁ f₂ g₂ : α → β}
    (h₁ : AsymptoticLe f₁ g₁) (h₂ : AsymptoticLe f₂ g₂) :
    AsymptoticLe (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  exact ⟨c₁ + c₂, fun x ↦
    (add_le_add (hc₁ x) (hc₂ x)).trans_eq (add_add_add_comm (g₁ x) c₁ (g₂ x) c₂)⟩

/-- `Computability.AsymptoticEq` is reflexive on functions into any preordered type `β` equipped
with `AddZeroClass`. -/
@[refl] lemma AsymptoticEq.refl {α β : Type*} [AddZeroClass β] [Preorder β] (f : α → β) :
    AsymptoticEq f f :=
  ⟨AsymptoticLe.refl f, AsymptoticLe.refl f⟩

/-- `Computability.AsymptoticEq` is symmetric on functions into any type `β` with `Add` and `LE`. -/
@[symm] lemma AsymptoticEq.symm {α β : Type*} [Add β] [LE β] {f g : α → β} (h : AsymptoticEq f g) :
    AsymptoticEq g f :=
  ⟨h.2, h.1⟩

/-- `Computability.AsymptoticEq` is transitive on functions into any preordered additive semigroup
`β` with right-monotone addition (`AddRightMono β`). -/
lemma AsymptoticEq.trans {α β : Type*} [AddSemigroup β] [Preorder β] [AddRightMono β]
    {f g h : α → β} (hfg : AsymptoticEq f g) (hgh : AsymptoticEq g h) : AsymptoticEq f h :=
  ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Adding a constant `k : ℕ` to `f : α → ℕ` yields a function `Computability.AsymptoticEq` to
`f`. -/
lemma asymptoticEq_add_const {α : Type*} (f : α → ℕ) (k : ℕ) :
    AsymptoticEq (fun x ↦ f x + k) f :=
  ⟨⟨k, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by dsimp only; omega⟩⟩

/-- Casting `ℕ`-valued functions `f g : α → ℕ` to `ℝ` preserves and reflects
`Computability.AsymptoticLe`. -/
lemma asymptoticLe_natCast_iff {α : Type*} {f g : α → ℕ} :
    AsymptoticLe (fun x ↦ (f x : ℝ)) (fun x ↦ (g x : ℝ)) ↔ AsymptoticLe f g := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨Nat.ceil (max c 0), fun x ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨(c : ℝ), fun x ↦ by dsimp only; exact_mod_cast hc x⟩⟩
  have h1 : (f x : ℝ) ≤ (g x : ℝ) + (Nat.ceil (max c 0) : ℝ) :=
    (hc x).trans (add_le_add le_rfl ((le_max_left c 0).trans (Nat.le_ceil (max c 0))))
  exact_mod_cast h1

/-- Non-vacuity witness for `Computability.AsymptoticLe`: there exist distinct functions
`f g : ℕ → ℕ` satisfying `AsymptoticLe f g`. -/
lemma exists_asymptoticLe_ne : ∃ f g : ℕ → ℕ, f ≠ g ∧ AsymptoticLe f g := by
  refine ⟨fun n ↦ n + 1, id, fun h ↦ ?_, ⟨1, fun _ ↦ le_rfl⟩⟩
  have h0 := congr_fun h 0
  simp at h0

/-- `n ↦ 2 * n` is not bounded above by `id : ℕ → ℕ` under `Computability.AsymptoticLe`. -/
lemma not_asymptoticLe_two_mul : ¬ AsymptoticLe (fun n : ℕ ↦ 2 * n) id := by
  rintro ⟨c, hc⟩
  have h := hc (c + 1)
  simp only [id_eq] at h
  omega

/-- Non-tautology witness for `Computability.AsymptoticLe`: there exist functions `f g : ℕ → ℕ`
failing `AsymptoticLe f g`. -/
lemma exists_not_asymptoticLe : ∃ f g : ℕ → ℕ, ¬ AsymptoticLe f g :=
  ⟨fun n ↦ 2 * n, id, not_asymptoticLe_two_mul⟩

/-- Non-vacuity witness for `Computability.AsymptoticEq`: there exist distinct functions
`f g : ℕ → ℕ` satisfying `AsymptoticEq f g`. -/
lemma exists_asymptoticEq_ne : ∃ f g : ℕ → ℕ, f ≠ g ∧ AsymptoticEq f g := by
  refine ⟨fun n ↦ n + 1, id, fun h ↦ ?_, asymptoticEq_add_const id 1⟩
  have h0 := congr_fun h 0
  simp at h0

/-- `n ↦ 2 * n` is not equivalent to `id : ℕ → ℕ` under `Computability.AsymptoticEq`. -/
lemma not_asymptoticEq_two_mul : ¬ AsymptoticEq (fun n : ℕ ↦ 2 * n) id :=
  fun h ↦ not_asymptoticLe_two_mul h.1

/-- Non-tautology witness for `Computability.AsymptoticEq`: there exist functions `f g : ℕ → ℕ`
failing `AsymptoticEq f g`. -/
lemma exists_not_asymptoticEq : ∃ f g : ℕ → ℕ, ¬ AsymptoticEq f g :=
  ⟨fun n ↦ 2 * n, id, not_asymptoticEq_two_mul⟩

end Asymptotics

end Computability

end
