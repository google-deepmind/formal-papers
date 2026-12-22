module

public import PaperLib.Logic.ReverseMathematics.Defs
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.WellFounded
public import TauCeti.Computability.TuringDegree

import Mathlib.Tactic.FinCases

/-!
# First-Order Arithmetical Formulas, Parameter Packing, and $\mathsf{ACA}_0$ $\omega$-Models

This module formalizes Cantor-pair sequence coding, first-order arithmetical terms and formulas with
finite set parameters, Tarskian satisfaction and absoluteness over $\mathbb{N}$, syntactic
substitutions and parameter packing, and $\mathsf{ACA}_0$ $\omega$-models:
- Cantor-pair sequence coding `encodeSeq` and `decodeSeq` (`seqEquivNat : List ℕ ≃ ℕ`), bridged to
  `Encodable.encode`, `Denumerable.ofNat`, and `encodeNatPrefix`, with code operations (`seqCons`,
  `seqLength`, `seqGet`, `seqTake`, `seqLast`, `seqAppend`);
- first-order arithmetical terms `ArithTerm m` with evaluation `ArithTerm.eval`, renaming, lifting,
  simultaneous substitution, and injective Gödel coding `ArithTerm.encode`;
- first-order arithmetical formulas `ArithFormula m k` with satisfaction `ArithFormula.Holds`,
  derived connectives/bounded quantifiers, variable substitution, parameter shifting,
  single-parameter packing (`packParams`, `ArithFormula.packToSingleParam`), and injective Gödel
  coding `ArithFormula.encode`;
- comprehension sets `ArithFormula.comprehensionSet`, Cantor sections `cantorSection`,
  `IsACA0Model`, absoluteness, boolean/section/packing/`Set.turingJoin`/intersection closure, and
  nontrivial positive and negative witnesses.

## Main declarations

* `encodeSeq`, `decodeSeq`, `seqEquivNat`, `encodeSeq_eq_encode`, `decodeSeq_eq_ofNat`,
  `encodeSeq_ofFn_eq_encodeNatPrefix`, `decodeSeq_encodeNatPrefix`, `seqCons`, `seqLength`,
  `seqGet`, `seqGet_encodeSeq_ofFn`, `seqTake`, `seqLast`, `seqAppend`, `isPrefix_decodeSeq_iff`,
  `reverse_isPrefix_iff_seqGet`: Cantor-pair sequence coding, code operations, and prefix lemmas.
* `ArithTerm`, `ArithTerm.eval`, `ArithTerm.rename`, `ArithTerm.lift`, `ArithTerm.subst`,
  `ArithTerm.liftSubst`, `ArithTerm.encode`, `ArithTerm.decode`, `ArithTerm.encode_injective`:
  arithmetical number terms, evaluation, substitution, and Gödel coding.
* `ArithFormula`, `ArithFormula.Holds`, `ArithFormula.renameVars`, `ArithFormula.liftVar`,
  `ArithFormula.substVars`, `ArithFormula.specSecond`, `ArithFormula.mapParams`,
  `ArithFormula.shiftParams`, `packParams`, `ArithFormula.packToSingleParam`,
  `ArithFormula.holds_packToSingleParam_iff`, `ArithFormula.encode`, `ArithFormula.decode`,
  `ArithFormula.encode_injective`: arithmetical formulas, Tarskian semantics, parameter packing, and
  Gödel coding.
* `ArithFormula.comprehensionSet`, `cantorSection`, `IsACA0Model`, `IsACA0Model.mem_of_arith`,
  `IsACA0Model.mem_of_arith0`, `IsACA0Model.mem_of_arith1`, `IsACA0Model.mem_of_arith2`,
  `IsACA0Model.turingJoin_mem_iff`, `isACA0Model_sInter`, `isACA0Model_iInter`, `isACA0Model_univ`,
  `not_isACA0Model_empty`, `not_isACA0Model_singleton_empty`, `not_isACA0Model_singleton_univ`,
  `exists_isACA0Model_nontrivial`, `exists_not_isACA0Model_nonempty`: comprehension sets,
  $\mathsf{ACA}_0$ $\omega$-models, closure laws, and witnesses.
-/

@[expose] public section

section SequenceCoding

/-- Encodes $\sigma \in \mathrm{List}\;\mathbb{N}$ via iterated Cantor pairing. -/
def encodeSeq : List ℕ → ℕ
  | [] => 0
  | a :: σ => Nat.pair a (encodeSeq σ) + 1

/-- The empty list encodes to $0$. -/
@[simp, grind =] theorem encodeSeq_nil : encodeSeq [] = 0 := rfl

/-- Encoding $a :: \sigma$ yields $\langle a, \mathrm{encodeSeq}\;\sigma \rangle + 1$. -/
@[simp, grind =] theorem encodeSeq_cons (a : ℕ) (σ : List ℕ) :
    encodeSeq (a :: σ) = Nat.pair a (encodeSeq σ) + 1 := rfl

/-- Decodes $s \in \mathbb{N}$ into `List ℕ` inverse to `encodeSeq`. -/
def decodeSeq : ℕ → List ℕ
  | 0 => []
  | k + 1 => k.unpair.1 :: decodeSeq k.unpair.2
termination_by s => s
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le k)

/-- Decoding $0$ produces the empty list. -/
@[simp, grind =] theorem decodeSeq_zero : decodeSeq 0 = [] := by rw [decodeSeq]

/-- Decoding $k + 1$ prepends $\pi_1(k)$ to `decodeSeq` of $\pi_2(k)$. -/
@[simp, grind =] theorem decodeSeq_succ (k : ℕ) :
    decodeSeq (k + 1) = k.unpair.1 :: decodeSeq k.unpair.2 := by conv_lhs => rw [decodeSeq]

/-- Decoding the Cantor sequence code of $\sigma$ recovers $\sigma$. -/
@[simp, grind =] theorem decodeSeq_encodeSeq (σ : List ℕ) : decodeSeq (encodeSeq σ) = σ := by
  induction σ with
  | nil => exact decodeSeq_zero
  | cons a σ ih => rw [encodeSeq_cons, decodeSeq_succ, Nat.unpair_pair, ih]

/-- Encoding the decoded sequence of $s \in \mathbb{N}$ recovers $s$. -/
@[simp, grind =] theorem encodeSeq_decodeSeq (s : ℕ) : encodeSeq (decodeSeq s) = s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    cases s with
    | zero => rw [decodeSeq_zero, encodeSeq_nil]
    | succ k =>
      rw [decodeSeq_succ, encodeSeq_cons,
        ih k.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le k)), Nat.pair_unpair]

/-- `encodeSeq` is injective on `List ℕ`. -/
theorem encodeSeq_injective : Function.Injective encodeSeq :=
  Function.LeftInverse.injective decodeSeq_encodeSeq

/-- `decodeSeq` is injective on `ℕ`. -/
theorem decodeSeq_injective : Function.Injective decodeSeq :=
  Function.LeftInverse.injective encodeSeq_decodeSeq

/-- Two lists have equal `encodeSeq` codes iff they are equal. -/
@[simp, grind =] theorem encodeSeq_inj {σ τ : List ℕ} : encodeSeq σ = encodeSeq τ ↔ σ = τ :=
  encodeSeq_injective.eq_iff

/-- Two natural numbers decode to equal lists iff they are equal. -/
@[simp, grind =] theorem decodeSeq_inj {s t : ℕ} : decodeSeq s = decodeSeq t ↔ s = t :=
  decodeSeq_injective.eq_iff

/-- A list encodes to $0$ iff it is empty. -/
@[simp, grind =] theorem encodeSeq_eq_zero_iff {σ : List ℕ} : encodeSeq σ = 0 ↔ σ = [] := by
  rw [← encodeSeq_nil, encodeSeq_inj]

/-- A sequence code decodes to `[]` iff it equals $0$. -/
@[simp, grind =] theorem decodeSeq_eq_nil_iff {s : ℕ} : decodeSeq s = [] ↔ s = 0 := by
  rw [← decodeSeq_zero, decodeSeq_inj]

/-- Canonical bijection `List ℕ ≃ ℕ` given by `encodeSeq` and `decodeSeq`. -/
def seqEquivNat : List ℕ ≃ ℕ where
  toFun := encodeSeq
  invFun := decodeSeq
  left_inv := decodeSeq_encodeSeq
  right_inv := encodeSeq_decodeSeq

/-- Definitional unfolding of `seqEquivNat`. -/
theorem seqEquivNat_def :
    seqEquivNat = ⟨encodeSeq, decodeSeq, decodeSeq_encodeSeq, encodeSeq_decodeSeq⟩ := rfl

/-- Forward application of `seqEquivNat` is `encodeSeq`. -/
@[simp, grind =] theorem seqEquivNat_apply (σ : List ℕ) : seqEquivNat σ = encodeSeq σ := rfl

/-- Inverse application of `seqEquivNat` is `decodeSeq`. -/
@[simp, grind =] theorem seqEquivNat_symm_apply (s : ℕ) : seqEquivNat.symm s = decodeSeq s := rfl

/-- `encodeSeq` agrees extensionally with `Encodable.encode` on `List ℕ`. -/
@[grind =] theorem encodeSeq_eq_encode (σ : List ℕ) : encodeSeq σ = Encodable.encode σ := by
  induction σ <;> simp [*]

/-- `decodeSeq` agrees extensionally with `Denumerable.ofNat (List ℕ)`. -/
@[grind =] theorem decodeSeq_eq_ofNat (s : ℕ) : decodeSeq s = Denumerable.ofNat (List ℕ) s := by
  apply encodeSeq_injective; rw [encodeSeq_decodeSeq, encodeSeq_eq_encode, Denumerable.encode_ofNat]

/-- Encoding the length-$n$ prefix list of $g$ via `encodeSeq` equals `encodeNatPrefix g n`. -/
@[simp] theorem encodeSeq_ofFn_eq_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    encodeSeq (List.ofFn (fun i : Fin n ↦ g i)) = encodeNatPrefix g n := by
  rw [encodeSeq_eq_encode, encodeNatPrefix_def]

/-- Decoding `encodeNatPrefix g n` via `decodeSeq` recovers the length-$n$ prefix list of $g$. -/
@[simp, grind =] theorem decodeSeq_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    decodeSeq (encodeNatPrefix g n) = List.ofFn (fun i : Fin n ↦ g i) := by
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, decodeSeq_encodeSeq]

/-- Code-level cons operation prepending $a \in \mathbb{N}$ to the sequence coded by $s$. -/
def seqCons (a s : ℕ) : ℕ := Nat.pair a s + 1

/-- Definitional unfolding of `seqCons`. -/
theorem seqCons_def (a s : ℕ) : seqCons a s = Nat.pair a s + 1 := rfl

/-- Decoding `seqCons a s` prepends $a$ to `decodeSeq s`. -/
@[simp, grind =] theorem decodeSeq_seqCons (a s : ℕ) :
    decodeSeq (seqCons a s) = a :: decodeSeq s := by
  rw [seqCons_def, decodeSeq_succ, Nat.unpair_pair]

/-- Code-level cons always produces a nonzero code. -/
theorem seqCons_ne_zero (a s : ℕ) : seqCons a s ≠ 0 := Nat.succ_ne_zero _

/-- Decoded length $|\mathrm{dec}(s)|$ of a sequence code $s \in \mathbb{N}$. -/
def seqLength (s : ℕ) : ℕ := (decodeSeq s).length

/-- Definitional unfolding of `seqLength`. -/
theorem seqLength_def (s : ℕ) : seqLength s = (decodeSeq s).length := rfl

/-- The length of the empty sequence code $0$ is $0$. -/
@[simp, grind =] theorem seqLength_zero : seqLength 0 = 0 := by simp [seqLength_def]

/-- The length of `encodeSeq σ` equals `σ.length`. -/
@[simp, grind =] theorem seqLength_encodeSeq (σ : List ℕ) : seqLength (encodeSeq σ) = σ.length := by
  simp [seqLength_def]

/-- The length of the prefix code `encodeNatPrefix g n` is $n$. -/
@[simp, grind =] theorem seqLength_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    seqLength (encodeNatPrefix g n) = n := by simp [seqLength_def]

/-- Prepending an element via `seqCons` increments `seqLength` by $1$. -/
@[simp, grind =] theorem seqLength_seqCons (a s : ℕ) :
    seqLength (seqCons a s) = seqLength s + 1 := by simp [seqLength_def]

/-- Coordinate lookup $(\mathrm{dec}(s))_i$ on code $s \in \mathbb{N}$, defaulting to $0$. -/
def seqGet (s i : ℕ) : ℕ := (decodeSeq s).getD i 0

/-- Definitional unfolding of `seqGet`. -/
theorem seqGet_def (s i : ℕ) : seqGet s i = (decodeSeq s).getD i 0 := rfl

/-- Every coordinate of the empty sequence code $0$ is $0$. -/
@[simp, grind =] theorem seqGet_zero (i : ℕ) : seqGet 0 i = 0 := by simp [seqGet_def]

/-- Coordinate lookup on `encodeSeq σ` equals `σ.getD i 0`. -/
@[simp, grind =] theorem seqGet_encodeSeq (σ : List ℕ) (i : ℕ) :
    seqGet (encodeSeq σ) i = σ.getD i 0 := by simp [seqGet_def]

/-- Coordinate $i$ of `encodeNatPrefix g n` is $g(i)$ if $i < n$ and $0$ otherwise. -/
theorem seqGet_encodeNatPrefix (g : ℕ → ℕ) (n i : ℕ) :
    seqGet (encodeNatPrefix g n) i = if i < n then g i else 0 := by
  rw [seqGet_def, decodeSeq_encodeNatPrefix]
  by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]

/-- Coordinate $i < n$ of `encodeNatPrefix g n` equals $g(i)$. -/
@[simp, grind =] theorem seqGet_encodeNatPrefix_of_lt (g : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    seqGet (encodeNatPrefix g n) i = g i := by rw [seqGet_encodeNatPrefix, ite_eq_left hi]

/-- Looking up coordinates $i < m$ of `encodeSeq (List.ofFn v)` recovers `v`. -/
theorem seqGet_encodeSeq_ofFn {m : ℕ} (v : Fin m → ℕ) :
    (fun i : Fin m ↦ seqGet (encodeSeq (List.ofFn v)) i.val) = v := by
  ext i
  rw [seqGet_encodeSeq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]; rfl

/-- Prefix truncation code $\ulcorner \mathrm{dec}(s) \upharpoonright n \urcorner$. -/
def seqTake (s n : ℕ) : ℕ := encodeSeq ((decodeSeq s).take n)

/-- Definitional unfolding of `seqTake`. -/
theorem seqTake_def (s n : ℕ) : seqTake s n = encodeSeq ((decodeSeq s).take n) := rfl

/-- Decoding `seqTake s n` takes the first $n$ elements of `decodeSeq s`. -/
@[simp, grind =] theorem decodeSeq_seqTake (s n : ℕ) :
    decodeSeq (seqTake s n) = (decodeSeq s).take n := by simp [seqTake_def]

/-- Truncating the empty sequence code $0$ yields $0$. -/
@[simp, grind =] theorem seqTake_zero_left (n : ℕ) : seqTake 0 n = 0 := by simp [seqTake_def]

/-- Truncating any sequence code to length $0$ yields $0$. -/
@[simp, grind =] theorem seqTake_zero_right (s : ℕ) : seqTake s 0 = 0 := by simp [seqTake_def]

/-- Truncating `encodeSeq σ` to length $n$ yields `encodeSeq (σ.take n)`. -/
@[simp, grind =] theorem seqTake_encodeSeq (σ : List ℕ) (n : ℕ) :
    seqTake (encodeSeq σ) n = encodeSeq (σ.take n) := by simp [seqTake_def]

/-- Truncating `encodeNatPrefix g m` to length $n \le m$ yields `encodeNatPrefix g n`. -/
theorem seqTake_encodeNatPrefix (g : ℕ → ℕ) {n m : ℕ} (hnm : n ≤ m) :
    seqTake (encodeNatPrefix g m) n = encodeNatPrefix g n := by
  rw [seqTake_def, decodeSeq_encodeNatPrefix, List.take_ofFn_of_le g hnm,
    encodeSeq_ofFn_eq_encodeNatPrefix]

/-- Final-entry lookup on a sequence code $s \in \mathbb{N}$, returning $0$ on code $0$. -/
def seqLast (s : ℕ) : ℕ := (decodeSeq s).getLastD 0

/-- Definitional unfolding of `seqLast`. -/
theorem seqLast_def (s : ℕ) : seqLast s = (decodeSeq s).getLastD 0 := rfl

/-- The final entry of the empty sequence code $0$ defaults to $0$. -/
@[simp, grind =] theorem seqLast_zero : seqLast 0 = 0 := by simp [seqLast_def]

/-- The final entry of `encodeSeq σ` equals `σ.getLastD 0`. -/
@[simp, grind =] theorem seqLast_encodeSeq (σ : List ℕ) :
    seqLast (encodeSeq σ) = σ.getLastD 0 := by simp [seqLast_def]

/-- The final entry of `encodeSeq (σ ++ [a])` equals $a$. -/
@[grind =] theorem seqLast_encodeSeq_append_singleton (σ : List ℕ) (a : ℕ) :
    seqLast (encodeSeq (σ ++ [a])) = a := by simp [seqLast_def]

/-- The final entry of `encodeNatPrefix g (n + 1)` equals $g(n)$. -/
@[simp, grind =] theorem seqLast_encodeNatPrefix_succ (g : ℕ → ℕ) (n : ℕ) :
    seqLast (encodeNatPrefix g (n + 1)) = g n := by
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, List.ofFn_succ_last,
    seqLast_encodeSeq_append_singleton]; rfl

/-- Concatenation $\ulcorner \mathrm{dec}(s) \smallfrown \mathrm{dec}(t) \urcorner$ on codes. -/
def seqAppend (s t : ℕ) : ℕ := encodeSeq (decodeSeq s ++ decodeSeq t)

/-- Definitional unfolding of `seqAppend`. -/
theorem seqAppend_def (s t : ℕ) : seqAppend s t = encodeSeq (decodeSeq s ++ decodeSeq t) := rfl

/-- Decoding `seqAppend s t` concatenates `decodeSeq s` and `decodeSeq t`. -/
@[simp, grind =] theorem decodeSeq_seqAppend (s t : ℕ) :
    decodeSeq (seqAppend s t) = decodeSeq s ++ decodeSeq t := by simp [seqAppend_def]

/-- Left identity for `seqAppend`: appending $0$ on the left leaves $t$ unchanged. -/
@[simp, grind =] theorem seqAppend_zero_left (t : ℕ) : seqAppend 0 t = t := by simp [seqAppend_def]

/-- Right identity for `seqAppend`: appending $0$ on the right leaves $s$ unchanged. -/
@[simp, grind =] theorem seqAppend_zero_right (s : ℕ) : seqAppend s 0 = s := by simp [seqAppend_def]

/-- Concatenating `encodeSeq σ` and `encodeSeq τ` encodes `σ ++ τ`. -/
@[simp, grind =] theorem seqAppend_encodeSeq (σ τ : List ℕ) :
    seqAppend (encodeSeq σ) (encodeSeq τ) = encodeSeq (σ ++ τ) := by simp [seqAppend_def]

/-- Appending `encodeSeq [g n]` to `encodeNatPrefix g n` yields `encodeNatPrefix g (n + 1)`. -/
theorem seqAppend_singleton_encodeNatPrefix (g : ℕ → ℕ) (n : ℕ) :
    seqAppend (encodeNatPrefix g n) (encodeSeq [g n]) = encodeNatPrefix g (n + 1) := by
  rw [seqAppend_def, decodeSeq_encodeNatPrefix, decodeSeq_encodeSeq,
    ← encodeSeq_ofFn_eq_encodeNatPrefix, List.ofFn_succ_last]; rfl

/-- `decodeSeq w` is a prefix of `decodeSeq s` iff `seqLength w ≤ seqLength s` and
`seqTake s (seqLength w) = w`. -/
theorem isPrefix_decodeSeq_iff (w s : ℕ) :
    decodeSeq w <+: decodeSeq s ↔ seqLength w ≤ seqLength s ∧ seqTake s (seqLength w) = w := by
  refine ⟨fun ⟨_, hu⟩ ↦ ⟨by simp [seqLength_def, ← hu], decodeSeq_injective ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [decodeSeq_seqTake, ← hu, seqLength_def, List.take_left]
  · exact (decodeSeq_seqTake s (seqLength w) ▸ congrArg decodeSeq h) ▸
      (decodeSeq s).take_prefix (seqLength w)

/-- `(decodeSeq r).reverse` is a prefix of `decodeSeq u` iff `seqLength r ≤ seqLength u` and
`seqGet u i = seqGet r (seqLength r - 1 - i)` for all $i < |\mathrm{dec}(r)|$. -/
theorem reverse_isPrefix_iff_seqGet {r u : ℕ} :
    (decodeSeq r).reverse <+: decodeSeq u ↔
      seqLength r ≤ seqLength u ∧
        ∀ i < seqLength r, seqGet u i = seqGet r (seqLength r - 1 - i) := by
  rw [seqLength_def, seqLength_def]; constructor
  · rintro ⟨w, hw⟩
    refine ⟨by have h := congrArg List.length hw; simp at h; omega, fun i hi ↦ ?_⟩
    rw [seqGet_def, seqGet_def, ← hw, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rwa [List.length_reverse]),
      List.getElem?_reverse hi, List.getD_eq_getElem?_getD]
  · rintro ⟨hlen, hget⟩
    refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_)
    rw [List.length_reverse] at hi₁; have h := hget i hi₁
    rw [seqGet_def, seqGet_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (lt_of_lt_of_le hi₁ hlen),
      List.getElem?_eq_getElem (by omega)] at h
    simp only [Option.getD_some] at h; rw [List.getElem_take, List.getElem_reverse]; exact h.symm

end SequenceCoding

section ArithmeticalTerms

/-- First-order arithmetical number terms in $m$ free number variables `Fin m`. -/
inductive ArithTerm (m : ℕ) : Type
  /-- Free number variable $x_i$ ($i < m$). -/
  | var (i : Fin m) : ArithTerm m
  /-- Natural-number constant $c \in \mathbb{N}$. -/
  | const (c : ℕ) : ArithTerm m
  /-- Successor $t + 1$. -/
  | succ (t : ArithTerm m) : ArithTerm m
  /-- Truncated predecessor $t - 1$. -/
  | pred (t : ArithTerm m) : ArithTerm m
  /-- Doubling $2 t$. -/
  | double (t : ArithTerm m) : ArithTerm m
  /-- Euclidean halving $\lfloor t / 2 \rfloor$. -/
  | half (t : ArithTerm m) : ArithTerm m
  /-- Left Cantor projection $\pi_1(t)$. -/
  | unpair1 (t : ArithTerm m) : ArithTerm m
  /-- Right Cantor projection $\pi_2(t)$. -/
  | unpair2 (t : ArithTerm m) : ArithTerm m
  /-- Decoded sequence length $|\mathrm{dec}(t)|$. -/
  | seqLength (t : ArithTerm m) : ArithTerm m
  /-- Final entry of decoded sequence $\mathrm{dec}(t)$, defaulting to $0$. -/
  | seqLast (t : ArithTerm m) : ArithTerm m
  /-- Addition $t_1 + t_2$. -/
  | add (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Truncated subtraction $t_1 - t_2$. -/
  | sub (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Multiplication $t_1 \cdot t_2$. -/
  | mul (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Euclidean quotient $\lfloor t_1 / t_2 \rfloor$ (`0` when $t_2 = 0$). -/
  | div (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Euclidean remainder $t_1 \bmod t_2$. -/
  | mod (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Cantor pairing $\langle t_1, t_2 \rangle$. -/
  | pair (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Sequence-code prepending `seqCons`. -/
  | seqCons (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Sequence-code coordinate lookup `seqGet`. -/
  | seqGet (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Sequence-code prefix truncation `seqTake`. -/
  | seqTake (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- Sequence-code concatenation `seqAppend`. -/
  | seqAppend (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- $\{0, 1\}$-valued equality indicator $[t_1 = t_2]$. -/
  | eqInd (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- $\{0, 1\}$-valued strict order indicator $[t_1 < t_2]$. -/
  | ltInd (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- $\{0, 1\}$-valued weak order indicator $[t_1 \le t_2]$. -/
  | leInd (t₁ t₂ : ArithTerm m) : ArithTerm m
  /-- $\{0, 1\}$-valued Kleene–Brouwer indicator on decoded sequences. -/
  | kbLtInd (t₁ t₂ : ArithTerm m) : ArithTerm m
  deriving DecidableEq

namespace ArithTerm

/-- Default arithmetical term `const 0`. -/
instance instInhabited (m : ℕ) : Inhabited (ArithTerm m) := ⟨.const 0⟩

/-- `ArithTerm m` is nontrivial, witnessed by `const 0` and `const 1`. -/
instance instNontrivial (m : ℕ) : Nontrivial (ArithTerm m) :=
  ⟨⟨.const 0, .const 1, fun h ↦ by injection h with h'; exact Nat.zero_ne_one h'⟩⟩

/-- Evaluates $t \in \mathrm{ArithTerm}\;m$ at $v : \mathrm{Fin}\;m \to \mathbb{N}$. -/
def eval {m : ℕ} (t : ArithTerm m) (v : Fin m → ℕ) : ℕ :=
  match t with
  | .var i => v i
  | .const c => c
  | .succ t => t.eval v + 1
  | .pred t => t.eval v - 1
  | .double t => 2 * t.eval v
  | .half t => t.eval v / 2
  | .unpair1 t => (t.eval v).unpair.1
  | .unpair2 t => (t.eval v).unpair.2
  | .seqLength t => _root_.seqLength (t.eval v)
  | .seqLast t => _root_.seqLast (t.eval v)
  | .add t₁ t₂ => t₁.eval v + t₂.eval v
  | .sub t₁ t₂ => t₁.eval v - t₂.eval v
  | .mul t₁ t₂ => t₁.eval v * t₂.eval v
  | .div t₁ t₂ => t₁.eval v / t₂.eval v
  | .mod t₁ t₂ => t₁.eval v % t₂.eval v
  | .pair t₁ t₂ => Nat.pair (t₁.eval v) (t₂.eval v)
  | .seqCons t₁ t₂ => _root_.seqCons (t₁.eval v) (t₂.eval v)
  | .seqGet t₁ t₂ => _root_.seqGet (t₁.eval v) (t₂.eval v)
  | .seqTake t₁ t₂ => _root_.seqTake (t₁.eval v) (t₂.eval v)
  | .seqAppend t₁ t₂ => _root_.seqAppend (t₁.eval v) (t₂.eval v)
  | .eqInd t₁ t₂ => if t₁.eval v = t₂.eval v then 1 else 0
  | .ltInd t₁ t₂ => if t₁.eval v < t₂.eval v then 1 else 0
  | .leInd t₁ t₂ => if t₁.eval v ≤ t₂.eval v then 1 else 0
  | .kbLtInd t₁ t₂ =>
      if List.kleeneBrouwerLT (decodeSeq (t₁.eval v)) (decodeSeq (t₂.eval v)) then 1 else 0

section EvalSimp
variable {m : ℕ} (t t₁ t₂ : ArithTerm m) (v : Fin m → ℕ)
/-- Evaluation of a variable term `var i` returns `v i`. -/
@[simp, grind =] theorem eval_var (i : Fin m) : (var i).eval v = v i := rfl

/-- Evaluation of a constant term `const c` returns `c`. -/
@[simp, grind =] theorem eval_const (c : ℕ) : (const c).eval v = c := rfl

/-- Evaluation of `t.succ` adds $1$ to `t.eval v`. -/
@[simp, grind =] theorem eval_succ : t.succ.eval v = t.eval v + 1 := rfl

/-- Evaluation of `t.pred` subtracts $1$ (truncated) from `t.eval v`. -/
@[simp, grind =] theorem eval_pred : t.pred.eval v = t.eval v - 1 := rfl

/-- Evaluation of `t.double` doubles `t.eval v`. -/
@[simp, grind =] theorem eval_double : t.double.eval v = 2 * t.eval v := rfl

/-- Evaluation of `t.half` halves `t.eval v` via natural division. -/
@[simp, grind =] theorem eval_half : t.half.eval v = t.eval v / 2 := rfl

/-- Evaluation of `t.unpair1` returns the first Cantor projection of `t.eval v`. -/
@[simp, grind =] theorem eval_unpair1 : t.unpair1.eval v = (t.eval v).unpair.1 := rfl

/-- Evaluation of `t.unpair2` returns the second Cantor projection of `t.eval v`. -/
@[simp, grind =] theorem eval_unpair2 : t.unpair2.eval v = (t.eval v).unpair.2 := rfl

/-- Evaluation of `t.seqLength` returns `seqLength (t.eval v)`. -/
@[simp, grind =] theorem eval_seqLength : t.seqLength.eval v = _root_.seqLength (t.eval v) := rfl

/-- Evaluation of `t.seqLast` returns `seqLast (t.eval v)`. -/
@[simp, grind =] theorem eval_seqLast : t.seqLast.eval v = _root_.seqLast (t.eval v) := rfl

/-- Evaluation of `add t₁ t₂` sums `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_add : (add t₁ t₂).eval v = t₁.eval v + t₂.eval v := rfl

/-- Evaluation of `sub t₁ t₂` computes truncated subtraction of `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_sub : (sub t₁ t₂).eval v = t₁.eval v - t₂.eval v := rfl

/-- Evaluation of `mul t₁ t₂` multiplies `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_mul : (mul t₁ t₂).eval v = t₁.eval v * t₂.eval v := rfl

/-- Evaluation of `div t₁ t₂` computes natural division of `t₁.eval v` by `t₂.eval v`. -/
@[simp, grind =] theorem eval_div : (div t₁ t₂).eval v = t₁.eval v / t₂.eval v := rfl

/-- Evaluation of `mod t₁ t₂` computes natural remainder of `t₁.eval v` modulo `t₂.eval v`. -/
@[simp, grind =] theorem eval_mod : (mod t₁ t₂).eval v = t₁.eval v % t₂.eval v := rfl

/-- Evaluation of `pair t₁ t₂` computes Cantor pairing of `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_pair : (pair t₁ t₂).eval v = Nat.pair (t₁.eval v) (t₂.eval v) := rfl

/-- Evaluation of `seqCons t₁ t₂` applies `seqCons` to `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_seqCons :
    (seqCons t₁ t₂).eval v = _root_.seqCons (t₁.eval v) (t₂.eval v) := rfl

/-- Evaluation of `seqGet t₁ t₂` applies `seqGet` to `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_seqGet :
    (seqGet t₁ t₂).eval v = _root_.seqGet (t₁.eval v) (t₂.eval v) := rfl

/-- Evaluation of `seqTake t₁ t₂` applies `seqTake` to `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_seqTake :
    (seqTake t₁ t₂).eval v = _root_.seqTake (t₁.eval v) (t₂.eval v) := rfl

/-- Evaluation of `seqAppend t₁ t₂` applies `seqAppend` to `t₁.eval v` and `t₂.eval v`. -/
@[simp, grind =] theorem eval_seqAppend :
    (seqAppend t₁ t₂).eval v = _root_.seqAppend (t₁.eval v) (t₂.eval v) := rfl

/-- Evaluation of `eqInd t₁ t₂` returns the $0$/$1$ indicator of `t₁.eval v = t₂.eval v`. -/
@[simp, grind =] theorem eval_eqInd :
    (eqInd t₁ t₂).eval v = if t₁.eval v = t₂.eval v then 1 else 0 := rfl

/-- Evaluation of `ltInd t₁ t₂` returns the $0$/$1$ indicator of `t₁.eval v < t₂.eval v`. -/
@[simp, grind =] theorem eval_ltInd :
    (ltInd t₁ t₂).eval v = if t₁.eval v < t₂.eval v then 1 else 0 := rfl

/-- Evaluation of `leInd t₁ t₂` returns the $0$/$1$ indicator of `t₁.eval v ≤ t₂.eval v`. -/
@[simp, grind =] theorem eval_leInd :
    (leInd t₁ t₂).eval v = if t₁.eval v ≤ t₂.eval v then 1 else 0 := rfl

/-- Evaluation of `kbLtInd t₁ t₂` returns the $0$/$1$ Kleene–Brouwer comparison indicator. -/
@[simp, grind =] theorem eval_kbLtInd :
    (kbLtInd t₁ t₂).eval v =
      if List.kleeneBrouwerLT (decodeSeq (t₁.eval v)) (decodeSeq (t₂.eval v)) then 1 else 0 := rfl
end EvalSimp

/-- Term evaluation depends only on the pointwise values of $v$. -/
theorem eval_congr {m : ℕ} (t : ArithTerm m) {v₁ v₂ : Fin m → ℕ}
    (hv : ∀ j : Fin m, v₁ j = v₂ j) : t.eval v₁ = t.eval v₂ := by rw [funext hv]

/-- Simultaneous variable substitution replacing each variable $i$ by $\sigma(i)$. -/
def subst {m m' : ℕ} (σ : Fin m → ArithTerm m') : ArithTerm m → ArithTerm m'
  | .var i => σ i
  | .const c => .const c
  | .succ t => .succ (t.subst σ)
  | .pred t => .pred (t.subst σ)
  | .double t => .double (t.subst σ)
  | .half t => .half (t.subst σ)
  | .unpair1 t => .unpair1 (t.subst σ)
  | .unpair2 t => .unpair2 (t.subst σ)
  | .seqLength t => .seqLength (t.subst σ)
  | .seqLast t => .seqLast (t.subst σ)
  | .add t₁ t₂ => .add (t₁.subst σ) (t₂.subst σ)
  | .sub t₁ t₂ => .sub (t₁.subst σ) (t₂.subst σ)
  | .mul t₁ t₂ => .mul (t₁.subst σ) (t₂.subst σ)
  | .div t₁ t₂ => .div (t₁.subst σ) (t₂.subst σ)
  | .mod t₁ t₂ => .mod (t₁.subst σ) (t₂.subst σ)
  | .pair t₁ t₂ => .pair (t₁.subst σ) (t₂.subst σ)
  | .seqCons t₁ t₂ => .seqCons (t₁.subst σ) (t₂.subst σ)
  | .seqGet t₁ t₂ => .seqGet (t₁.subst σ) (t₂.subst σ)
  | .seqTake t₁ t₂ => .seqTake (t₁.subst σ) (t₂.subst σ)
  | .seqAppend t₁ t₂ => .seqAppend (t₁.subst σ) (t₂.subst σ)
  | .eqInd t₁ t₂ => .eqInd (t₁.subst σ) (t₂.subst σ)
  | .ltInd t₁ t₂ => .ltInd (t₁.subst σ) (t₂.subst σ)
  | .leInd t₁ t₂ => .leInd (t₁.subst σ) (t₂.subst σ)
  | .kbLtInd t₁ t₂ => .kbLtInd (t₁.subst σ) (t₂.subst σ)

/-- Evaluation commutes with simultaneous term substitution. -/
@[simp, grind =] theorem eval_subst {m m' : ℕ} (σ : Fin m → ArithTerm m') (t : ArithTerm m)
    (v : Fin m' → ℕ) : (t.subst σ).eval v = t.eval (fun i ↦ (σ i).eval v) := by
  induction t <;> simp [subst, *]

/-- Substituting each variable by itself leaves an arithmetical term unchanged. -/
@[simp, grind =] theorem subst_var {m : ℕ} (t : ArithTerm m) : t.subst var = t := by
  induction t <;> simp [subst, *]

/-- Renames free number variables in $t$ along $\rho : \mathrm{Fin}\;m \to \mathrm{Fin}\;m'$. -/
def rename {m m' : ℕ} (ρ : Fin m → Fin m') (t : ArithTerm m) : ArithTerm m' :=
  t.subst (fun i ↦ .var (ρ i))

/-- Definitional unfolding of `ArithTerm.rename`. -/
theorem rename_def {m m' : ℕ} (ρ : Fin m → Fin m') (t : ArithTerm m) :
    t.rename ρ = t.subst (fun i ↦ .var (ρ i)) := rfl

/-- Evaluation of a renamed term composes the valuation with the renaming map. -/
@[simp, grind =] theorem eval_rename {m m' : ℕ} (ρ : Fin m → Fin m') (t : ArithTerm m)
    (v : Fin m' → ℕ) : (t.rename ρ).eval v = t.eval (v ∘ ρ) := by rw [rename_def, eval_subst]; rfl

/-- Renaming variables by `id` leaves an arithmetical term unchanged. -/
@[simp, grind =] theorem rename_id {m : ℕ} (t : ArithTerm m) : t.rename id = t := subst_var t

/-- Composition law for sequential term substitutions. -/
theorem subst_comp {m m' m'' : ℕ} (σ₂ : Fin m' → ArithTerm m'') (σ₁ : Fin m → ArithTerm m')
    (t : ArithTerm m) : (t.subst σ₁).subst σ₂ = t.subst (fun i ↦ (σ₁ i).subst σ₂) := by
  induction t <;> simp [subst, *]

/-- Composition law for sequential variable renamings on terms. -/
theorem rename_comp {m m' m'' : ℕ} (ρ₂ : Fin m' → Fin m'') (ρ₁ : Fin m → Fin m')
    (t : ArithTerm m) : (t.rename ρ₁).rename ρ₂ = t.rename (ρ₂ ∘ ρ₁) := subst_comp _ _ t

/-- Lifts $t \in \mathrm{ArithTerm}\;m$ across a bound variable at index $0$ via `Fin.succ`. -/
def lift {m : ℕ} (t : ArithTerm m) : ArithTerm (m + 1) := t.rename Fin.succ

/-- Definitional unfolding of `ArithTerm.lift`. -/
theorem lift_def {m : ℕ} (t : ArithTerm m) : t.lift = t.rename Fin.succ := rfl

/-- Evaluating a lifted term under `Fin.cons x v` ignores $x$ and evaluates at $v$. -/
@[simp, grind =] theorem eval_lift {m : ℕ} (t : ArithTerm m) (x : ℕ) (v : Fin m → ℕ) :
    t.lift.eval (Fin.cons x v) = t.eval v := by rw [lift_def, eval_rename]; rfl

/-- Evaluating a lifted term under `Matrix.vecCons x v` ignores $x$ and evaluates at $v$. -/
@[simp, grind =] theorem eval_lift_vecCons {m : ℕ} (t : ArithTerm m) (x : ℕ) (v : Fin m → ℕ) :
    t.lift.eval (Matrix.vecCons x v) = t.eval v := by rw [lift_def, eval_rename]; rfl

/-- Lifts a term substitution $\sigma$ under a bound variable at index $0$. -/
def liftSubst {m m' : ℕ} (σ : Fin m → ArithTerm m') : Fin (m + 1) → ArithTerm (m' + 1) :=
  Fin.cases (.var 0) (fun i ↦ (σ i).lift)

/-- Definitional unfolding of `ArithTerm.liftSubst`. -/
theorem liftSubst_def {m m' : ℕ} (σ : Fin m → ArithTerm m') :
    liftSubst σ = Fin.cases (.var 0) (fun i ↦ (σ i).lift) := rfl

/-- At index $0$, a lifted substitution fixes variable $0$. -/
@[simp, grind =] theorem liftSubst_zero {m m' : ℕ} (σ : Fin m → ArithTerm m') :
    liftSubst σ 0 = .var 0 := rfl

/-- At successor index `i.succ`, a lifted substitution returns `(σ i).lift`. -/
@[simp, grind =] theorem liftSubst_succ {m m' : ℕ} (σ : Fin m → ArithTerm m') (i : Fin m) :
    liftSubst σ i.succ = (σ i).lift := rfl

/-- Pointwise evaluation of `liftSubst σ` under `Fin.cons x v`. -/
theorem eval_liftSubst {m m' : ℕ} (σ : Fin m → ArithTerm m') (x : ℕ) (v : Fin m' → ℕ) :
    (fun j ↦ (liftSubst σ j).eval (Fin.cons x v)) = Fin.cons x (fun i ↦ (σ i).eval v) := by
  ext j; cases j using Fin.cases <;> simp

/-- Explicit Gödel numbering of `ArithTerm m` into $\mathbb{N}$. -/
def encode {m : ℕ} : ArithTerm m → ℕ
  | .var i => Nat.pair 0 i.val + 1
  | .const c => Nat.pair 1 c + 1
  | .succ t => Nat.pair 2 t.encode + 1
  | .pred t => Nat.pair 3 t.encode + 1
  | .double t => Nat.pair 4 t.encode + 1
  | .half t => Nat.pair 5 t.encode + 1
  | .unpair1 t => Nat.pair 6 t.encode + 1
  | .unpair2 t => Nat.pair 7 t.encode + 1
  | .seqLength t => Nat.pair 8 t.encode + 1
  | .seqLast t => Nat.pair 9 t.encode + 1
  | .add t₁ t₂ => Nat.pair 10 (Nat.pair t₁.encode t₂.encode) + 1
  | .sub t₁ t₂ => Nat.pair 11 (Nat.pair t₁.encode t₂.encode) + 1
  | .mul t₁ t₂ => Nat.pair 12 (Nat.pair t₁.encode t₂.encode) + 1
  | .div t₁ t₂ => Nat.pair 13 (Nat.pair t₁.encode t₂.encode) + 1
  | .mod t₁ t₂ => Nat.pair 14 (Nat.pair t₁.encode t₂.encode) + 1
  | .pair t₁ t₂ => Nat.pair 15 (Nat.pair t₁.encode t₂.encode) + 1
  | .seqCons t₁ t₂ => Nat.pair 16 (Nat.pair t₁.encode t₂.encode) + 1
  | .seqGet t₁ t₂ => Nat.pair 17 (Nat.pair t₁.encode t₂.encode) + 1
  | .seqTake t₁ t₂ => Nat.pair 18 (Nat.pair t₁.encode t₂.encode) + 1
  | .seqAppend t₁ t₂ => Nat.pair 19 (Nat.pair t₁.encode t₂.encode) + 1
  | .eqInd t₁ t₂ => Nat.pair 20 (Nat.pair t₁.encode t₂.encode) + 1
  | .ltInd t₁ t₂ => Nat.pair 21 (Nat.pair t₁.encode t₂.encode) + 1
  | .leInd t₁ t₂ => Nat.pair 22 (Nat.pair t₁.encode t₂.encode) + 1
  | .kbLtInd t₁ t₂ => Nat.pair 23 (Nat.pair t₁.encode t₂.encode) + 1

/-- Partial inverse decoding of Gödel codes into `Option (ArithTerm m)`. -/
def decode (m c : ℕ) : Option (ArithTerm m) :=
  match c with
  | 0 => none
  | n + 1 =>
    match n.unpair.1 with
    | 0 => if h : n.unpair.2 < m then some (.var ⟨n.unpair.2, h⟩) else none
    | 1 => some (.const n.unpair.2)
    | 2 => (decode m n.unpair.2).map .succ
    | 3 => (decode m n.unpair.2).map .pred
    | 4 => (decode m n.unpair.2).map .double
    | 5 => (decode m n.unpair.2).map .half
    | 6 => (decode m n.unpair.2).map .unpair1
    | 7 => (decode m n.unpair.2).map .unpair2
    | 8 => (decode m n.unpair.2).map .seqLength
    | 9 => (decode m n.unpair.2).map .seqLast
    | 10 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .add)
    | 11 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .sub)
    | 12 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .mul)
    | 13 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .div)
    | 14 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .mod)
    | 15 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .pair)
    | 16 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .seqCons)
    | 17 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .seqGet)
    | 18 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .seqTake)
    | 19 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .seqAppend)
    | 20 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .eqInd)
    | 21 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .ltInd)
    | 22 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .leInd)
    | 23 => (decode m n.unpair.2.unpair.1).bind ((decode m n.unpair.2.unpair.2).map ∘ .kbLtInd)
    | _ => none
termination_by c
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))

/-- Decoding the Gödel code of $t \in \mathrm{ArithTerm}\;m$ recovers `some t`. -/
@[simp, grind =] theorem decode_encode {m : ℕ} (t : ArithTerm m) : decode m t.encode = some t := by
  induction t <;> simp [encode, decode, *]

/-- Gödel coding `ArithTerm.encode` is injective for every arity $m$. -/
theorem encode_injective {m : ℕ} : Function.Injective (encode (m := m)) :=
  fun t₁ t₂ h ↦ Option.some.inj (by rw [← decode_encode t₁, ← decode_encode t₂, h])

/-- Two arithmetical terms have equal Gödel codes iff they are equal. -/
@[simp, grind =] theorem encode_inj {m : ℕ} {t₁ t₂ : ArithTerm m} :
    t₁.encode = t₂.encode ↔ t₁ = t₂ := encode_injective.eq_iff

/-- Countability of `ArithTerm m` via `ArithTerm.encode`. -/
instance instCountable (m : ℕ) : Countable (ArithTerm m) := encode_injective.countable

end ArithTerm

end ArithmeticalTerms

section ArithmeticalFormulas

/-- First-order arithmetical formulas in $m$ free number variables and $k$ set parameters. -/
inductive ArithFormula : ℕ → ℕ → Type
  /-- Propositional falsity $\bot$. -/
  | bot {m k : ℕ} : ArithFormula m k
  /-- Equality $t_1 = t_2$ of number terms. -/
  | eq {m k : ℕ} (t₁ t₂ : ArithTerm m) : ArithFormula m k
  /-- Membership $t \in Y_i$ in the $i$-th set parameter ($i < k$). -/
  | mem {m k : ℕ} (i : Fin k) (t : ArithTerm m) : ArithFormula m k
  /-- Propositional negation $\neg \varphi$. -/
  | not {m k : ℕ} (φ : ArithFormula m k) : ArithFormula m k
  /-- Conjunction $\varphi \land \psi$. -/
  | and {m k : ℕ} (φ ψ : ArithFormula m k) : ArithFormula m k
  /-- Disjunction $\varphi \lor \psi$. -/
  | or {m k : ℕ} (φ ψ : ArithFormula m k) : ArithFormula m k
  /-- Implication $\varphi \to \psi$. -/
  | imp {m k : ℕ} (φ ψ : ArithFormula m k) : ArithFormula m k
  /-- Universal number quantification $\forall x \in \mathbb{N}$ binding variable $0$. -/
  | all {m k : ℕ} (φ : ArithFormula (m + 1) k) : ArithFormula m k
  /-- Existential number quantification $\exists x \in \mathbb{N}$ binding variable $0$. -/
  | ex {m k : ℕ} (φ : ArithFormula (m + 1) k) : ArithFormula m k
  deriving DecidableEq

/-- Packs $k$ set parameters $Y$ into $\{\langle i, n \rangle \mid i < k \land n \in Y_i\}$. -/
def packParams {k : ℕ} (Y : Fin k → Set ℕ) : Set ℕ :=
  {p : ℕ | ∃ i : Fin k, ∃ n ∈ Y i, p = Nat.pair i.val n}

/-- Definitional unfolding of `packParams`. -/
theorem packParams_def {k : ℕ} (Y : Fin k → Set ℕ) :
    packParams Y = {p : ℕ | ∃ i : Fin k, ∃ n ∈ Y i, p = Nat.pair i.val n} := rfl

/-- A Cantor pair $\langle i, n \rangle$ belongs to `packParams Y` iff $n \in Y_i$. -/
@[simp, grind =] theorem pair_mem_packParams_iff {k : ℕ} {Y : Fin k → Set ℕ} (i : Fin k) (n : ℕ) :
    Nat.pair i.val n ∈ packParams Y ↔ n ∈ Y i := by
  refine ⟨?_, fun hn ↦ ⟨i, n, hn, rfl⟩⟩
  rintro ⟨j, m, hm, heq⟩; rcases Nat.pair_eq_pair.mp heq with ⟨hij, rfl⟩
  cases Fin.ext hij.symm; exact hm

/-- Unpaired membership characterization of `packParams Y`. -/
theorem mem_packParams_iff {k : ℕ} {Y : Fin k → Set ℕ} {p : ℕ} :
    p ∈ packParams Y ↔ ∃ h : p.unpair.1 < k, p.unpair.2 ∈ Y ⟨p.unpair.1, h⟩ :=
  ⟨fun ⟨i, _, hn, hp⟩ ↦ hp ▸ (Nat.unpair_pair i.val _).symm ▸ ⟨i.isLt, hn⟩,
    fun ⟨h, hp⟩ ↦ ⟨⟨p.unpair.1, h⟩, p.unpair.2, hp, (Nat.pair_unpair p).symm⟩⟩

/-- Packing zero set parameters yields the empty set. -/
@[simp, grind =] theorem packParams_zero (Y : Fin 0 → Set ℕ) : packParams Y = ∅ := by
  ext p; simp [mem_packParams_iff]

namespace ArithFormula

/-- Default arithmetical formula `bot`. -/
instance instInhabited (m k : ℕ) : Inhabited (ArithFormula m k) := ⟨.bot⟩

/-- `ArithFormula m k` is nontrivial, witnessed by `bot` and `not bot`. -/
instance instNontrivial (m k : ℕ) : Nontrivial (ArithFormula m k) :=
  ⟨⟨.bot, .not .bot, fun h ↦ by nomatch h⟩⟩

/-- Derived truth constant $\top \coloneqq \neg \bot$. -/
def top {m k : ℕ} : ArithFormula m k := .not .bot

/-- Definitional unfolding of `ArithFormula.top`. -/
theorem top_def {m k : ℕ} : (top : ArithFormula m k) = .not .bot := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi$. -/
def iff {m k : ℕ} (φ ψ : ArithFormula m k) : ArithFormula m k := .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional unfolding of `ArithFormula.iff`. -/
theorem iff_def {m k : ℕ} (φ ψ : ArithFormula m k) : iff φ ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Derived inequality $t_1 \ne t_2$. -/
def ne {m k : ℕ} (t₁ t₂ : ArithTerm m) : ArithFormula m k := .not (.eq t₁ t₂)

/-- Definitional unfolding of `ArithFormula.ne`. -/
theorem ne_def {m k : ℕ} (t₁ t₂ : ArithTerm m) :
    (ne t₁ t₂ : ArithFormula m k) = .not (.eq t₁ t₂) := rfl

/-- Derived strict inequality $t_1 < t_2$. -/
def lt {m k : ℕ} (t₁ t₂ : ArithTerm m) : ArithFormula m k := .eq (.ltInd t₁ t₂) (.const 1)

/-- Definitional unfolding of `ArithFormula.lt`. -/
theorem lt_def {m k : ℕ} (t₁ t₂ : ArithTerm m) :
    (lt t₁ t₂ : ArithFormula m k) = .eq (.ltInd t₁ t₂) (.const 1) := rfl

/-- Derived weak inequality $t_1 \le t_2$. -/
def le {m k : ℕ} (t₁ t₂ : ArithTerm m) : ArithFormula m k := .eq (.leInd t₁ t₂) (.const 1)

/-- Definitional unfolding of `ArithFormula.le`. -/
theorem le_def {m k : ℕ} (t₁ t₂ : ArithTerm m) :
    (le t₁ t₂ : ArithFormula m k) = .eq (.leInd t₁ t₂) (.const 1) := rfl

/-- Derived strict Kleene–Brouwer comparison on decoded sequences. -/
def kbLt {m k : ℕ} (t₁ t₂ : ArithTerm m) : ArithFormula m k := .eq (.kbLtInd t₁ t₂) (.const 1)

/-- Definitional unfolding of `ArithFormula.kbLt`. -/
theorem kbLt_def {m k : ℕ} (t₁ t₂ : ArithTerm m) :
    (kbLt t₁ t₂ : ArithFormula m k) = .eq (.kbLtInd t₁ t₂) (.const 1) := rfl

/-- Bounded universal quantifier $\forall x < b,\; \varphi(x, \dots)$. -/
def ball {m k : ℕ} (b : ArithTerm m) (φ : ArithFormula (m + 1) k) : ArithFormula m k :=
  .all (.imp (lt (.var 0) b.lift) φ)

/-- Definitional unfolding of `ArithFormula.ball`. -/
theorem ball_def {m k : ℕ} (b : ArithTerm m) (φ : ArithFormula (m + 1) k) :
    ball b φ = .all (.imp (lt (.var 0) b.lift) φ) := rfl

/-- Bounded existential quantifier $\exists x < b,\; \varphi(x, \dots)$. -/
def bex {m k : ℕ} (b : ArithTerm m) (φ : ArithFormula (m + 1) k) : ArithFormula m k :=
  .ex (.and (lt (.var 0) b.lift) φ)

/-- Definitional unfolding of `ArithFormula.bex`. -/
theorem bex_def {m k : ℕ} (b : ArithTerm m) (φ : ArithFormula (m + 1) k) :
    bex b φ = .ex (.and (lt (.var 0) b.lift) φ) := rfl

/-- Tarskian satisfaction $\mathbb{N} \vDash \varphi[v, Y]$ over the standard natural numbers. -/
def Holds {m k : ℕ} (φ : ArithFormula m k) (v : Fin m → ℕ) (Y : Fin k → Set ℕ) : Prop :=
  match φ with
  | .bot => False
  | .eq t₁ t₂ => t₁.eval v = t₂.eval v
  | .mem i t => t.eval v ∈ Y i
  | .not φ => ¬ φ.Holds v Y
  | .and φ ψ => φ.Holds v Y ∧ ψ.Holds v Y
  | .or φ ψ => φ.Holds v Y ∨ ψ.Holds v Y
  | .imp φ ψ => φ.Holds v Y → ψ.Holds v Y
  | .all φ => ∀ x : ℕ, φ.Holds (Fin.cons x v) Y
  | .ex φ => ∃ x : ℕ, φ.Holds (Fin.cons x v) Y

section HoldsSimp
variable {m k : ℕ} (φ ψ : ArithFormula m k) (t₁ t₂ : ArithTerm m)
  (v : Fin m → ℕ) (Y : Fin k → Set ℕ)
/-- Satisfaction of `bot` is `False`. -/
@[simp, grind =] theorem holds_bot : (bot : ArithFormula m k).Holds v Y ↔ False := Iff.rfl

/-- Satisfaction of `eq t₁ t₂` is `t₁.eval v = t₂.eval v`. -/
@[simp, grind =] theorem holds_eq : (eq t₁ t₂).Holds v Y ↔ t₁.eval v = t₂.eval v := Iff.rfl

/-- Satisfaction of `mem i t` is `t.eval v ∈ Y i`. -/
@[simp, grind =] theorem holds_mem (i : Fin k) (t : ArithTerm m) :
    (mem i t).Holds v Y ↔ t.eval v ∈ Y i := Iff.rfl

/-- Satisfaction of `φ.not` is `¬ φ.Holds v Y`. -/
@[simp, grind =] theorem holds_not : φ.not.Holds v Y ↔ ¬ φ.Holds v Y := Iff.rfl

/-- Satisfaction of `and φ ψ` is `φ.Holds v Y ∧ ψ.Holds v Y`. -/
@[simp, grind =] theorem holds_and : (and φ ψ).Holds v Y ↔ φ.Holds v Y ∧ ψ.Holds v Y := Iff.rfl

/-- Satisfaction of `or φ ψ` is `φ.Holds v Y ∨ ψ.Holds v Y`. -/
@[simp, grind =] theorem holds_or : (or φ ψ).Holds v Y ↔ φ.Holds v Y ∨ ψ.Holds v Y := Iff.rfl

/-- Satisfaction of `imp φ ψ` is `φ.Holds v Y → ψ.Holds v Y`. -/
@[simp, grind =] theorem holds_imp : (imp φ ψ).Holds v Y ↔ (φ.Holds v Y → ψ.Holds v Y) := Iff.rfl

/-- Satisfaction of `χ.all` universally quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_all (χ : ArithFormula (m + 1) k) :
    χ.all.Holds v Y ↔ ∀ x : ℕ, χ.Holds (Fin.cons x v) Y := Iff.rfl

/-- Satisfaction of `χ.ex` existentially quantifies over `ℕ` in variable $0$. -/
@[simp, grind =] theorem holds_ex (χ : ArithFormula (m + 1) k) :
    χ.ex.Holds v Y ↔ ∃ x : ℕ, χ.Holds (Fin.cons x v) Y := Iff.rfl

/-- Satisfaction of `top` is `True`. -/
@[simp, grind =] theorem holds_top : (top : ArithFormula m k).Holds v Y ↔ True := by simp [top_def]

/-- Satisfaction of `iff φ ψ` is `φ.Holds v Y ↔ ψ.Holds v Y`. -/
@[simp, grind =] theorem holds_iff : (iff φ ψ).Holds v Y ↔ (φ.Holds v Y ↔ ψ.Holds v Y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Satisfaction of `ne t₁ t₂` is `t₁.eval v ≠ t₂.eval v`. -/
@[simp, grind =] theorem holds_ne : (ne t₁ t₂).Holds v Y ↔ t₁.eval v ≠ t₂.eval v := Iff.rfl

/-- Satisfaction of `lt t₁ t₂` is `t₁.eval v < t₂.eval v`. -/
@[simp, grind =] theorem holds_lt : (lt t₁ t₂).Holds v Y ↔ t₁.eval v < t₂.eval v := by simp [lt_def]

/-- Satisfaction of `le t₁ t₂` is `t₁.eval v ≤ t₂.eval v`. -/
@[simp, grind =] theorem holds_le : (le t₁ t₂).Holds v Y ↔ t₁.eval v ≤ t₂.eval v := by simp [le_def]

/-- Satisfaction of `kbLt t₁ t₂` is strict Kleene–Brouwer comparison of decoded sequences. -/
@[simp, grind =] theorem holds_kbLt :
    (kbLt t₁ t₂).Holds v Y ↔
      List.kleeneBrouwerLT (decodeSeq (t₁.eval v)) (decodeSeq (t₂.eval v)) := by
  simp [kbLt_def]

/-- Satisfaction of `ball b χ` universally quantifies over `x < b.eval v`. -/
@[simp, grind =] theorem holds_ball (b : ArithTerm m) (χ : ArithFormula (m + 1) k) :
    (ball b χ).Holds v Y ↔ ∀ x < b.eval v, χ.Holds (Fin.cons x v) Y := by simp [ball_def]

/-- Satisfaction of `bex b χ` existentially quantifies over `x < b.eval v`. -/
@[simp, grind =] theorem holds_bex (b : ArithTerm m) (χ : ArithFormula (m + 1) k) :
    (bex b χ).Holds v Y ↔ ∃ x < b.eval v, χ.Holds (Fin.cons x v) Y := by simp [bex_def]
end HoldsSimp

/-- **Absoluteness**: satisfaction depends only on $v$ and $Y$, independent of $\mathcal{M}$. -/
theorem holds_congr {m k : ℕ} (φ : ArithFormula m k) {v₁ v₂ : Fin m → ℕ} {Y₁ Y₂ : Fin k → Set ℕ}
    (hv : ∀ j : Fin m, v₁ j = v₂ j) (hY : ∀ i : Fin k, Y₁ i = Y₂ i) :
    φ.Holds v₁ Y₁ ↔ φ.Holds v₂ Y₂ := by rw [funext hv, funext hY]

/-- Simultaneous substitution of arithmetical terms for free number variables in $\varphi$. -/
def substVars {m m' k : ℕ} (σ : Fin m → ArithTerm m') : ArithFormula m k → ArithFormula m' k
  | .bot => .bot
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .mem i t => .mem i (t.subst σ)
  | .not φ => .not (φ.substVars σ)
  | .and φ ψ => .and (φ.substVars σ) (ψ.substVars σ)
  | .or φ ψ => .or (φ.substVars σ) (ψ.substVars σ)
  | .imp φ ψ => .imp (φ.substVars σ) (ψ.substVars σ)
  | .all φ => .all (φ.substVars (ArithTerm.liftSubst σ))
  | .ex φ => .ex (φ.substVars (ArithTerm.liftSubst σ))

/-- Satisfaction commutes with simultaneous term substitution across all connectives/quantifiers. -/
@[simp, grind =] theorem holds_substVars {m m' k : ℕ} (σ : Fin m → ArithTerm m')
    (φ : ArithFormula m k) (v : Fin m' → ℕ) (Y : Fin k → Set ℕ) :
    (φ.substVars σ).Holds v Y ↔ φ.Holds (fun i ↦ (σ i).eval v) Y := by
  induction φ generalizing m' <;> simp [substVars, ArithTerm.eval_liftSubst, *]

/-- Renames free variables in $\varphi$ along $\rho : \mathrm{Fin}\;m \to \mathrm{Fin}\;m'$. -/
def renameVars {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : ArithFormula m k) : ArithFormula m' k :=
  φ.substVars (fun i ↦ .var (ρ i))

/-- Definitional unfolding of `ArithFormula.renameVars`. -/
theorem renameVars_def {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : ArithFormula m k) :
    φ.renameVars ρ = φ.substVars (fun i ↦ .var (ρ i)) := rfl

/-- Satisfaction of a variable-renamed formula composes the valuation with $\rho$. -/
@[simp, grind =] theorem holds_renameVars {m m' k : ℕ} (ρ : Fin m → Fin m') (φ : ArithFormula m k)
    (v : Fin m' → ℕ) (Y : Fin k → Set ℕ) : (φ.renameVars ρ).Holds v Y ↔ φ.Holds (v ∘ ρ) Y := by
  rw [renameVars_def, holds_substVars]; rfl

/-- Lifts $\varphi \in \mathrm{ArithFormula}\;m\;k$ across a bound variable at index $0$. -/
def liftVar {m k : ℕ} (φ : ArithFormula m k) : ArithFormula (m + 1) k := φ.renameVars Fin.succ

/-- Definitional unfolding of `ArithFormula.liftVar`. -/
theorem liftVar_def {m k : ℕ} (φ : ArithFormula m k) : φ.liftVar = φ.renameVars Fin.succ := rfl

/-- Satisfaction of `φ.liftVar` under `Fin.cons x v` ignores $x$ and evaluates at $v$. -/
@[simp, grind =] theorem holds_liftVar {m k : ℕ} (φ : ArithFormula m k) (x : ℕ) (v : Fin m → ℕ)
    (Y : Fin k → Set ℕ) : φ.liftVar.Holds (Fin.cons x v) Y ↔ φ.Holds v Y := by
  rw [liftVar_def, holds_renameVars]; rfl

/-- Specializes the second free variable of $\varphi(x_0, x_1; Y)$ to $b \in \mathbb{N}$. -/
def specSecond {k : ℕ} (φ : ArithFormula 2 k) (b : ℕ) : ArithFormula 1 k :=
  φ.substVars ![.var 0, .const b]

/-- Definitional unfolding of `ArithFormula.specSecond`. -/
theorem specSecond_def {k : ℕ} (φ : ArithFormula 2 k) (b : ℕ) :
    φ.specSecond b = φ.substVars ![.var 0, .const b] := rfl

/-- Satisfaction of `φ.specSecond b` evaluates $\varphi$ at `![v 0, b]`. -/
@[simp, grind =] theorem holds_specSecond {k : ℕ} (φ : ArithFormula 2 k) (b : ℕ) (v : Fin 1 → ℕ)
    (Y : Fin k → Set ℕ) : (φ.specSecond b).Holds v Y ↔ φ.Holds ![v 0, b] Y := by
  rw [specSecond_def, holds_substVars]
  exact holds_congr φ (fun j ↦ by fin_cases j <;> rfl) (fun _ ↦ rfl)

/-- Reindexes set parameters in $\varphi$ along $\pi : \mathrm{Fin}\;k \to \mathrm{Fin}\;k'$. -/
def mapParams {m k k' : ℕ} (π : Fin k → Fin k') : ArithFormula m k → ArithFormula m k'
  | .bot => .bot
  | .eq t₁ t₂ => .eq t₁ t₂
  | .mem i t => .mem (π i) t
  | .not φ => .not (φ.mapParams π)
  | .and φ ψ => .and (φ.mapParams π) (ψ.mapParams π)
  | .or φ ψ => .or (φ.mapParams π) (ψ.mapParams π)
  | .imp φ ψ => .imp (φ.mapParams π) (ψ.mapParams π)
  | .all φ => .all (φ.mapParams π)
  | .ex φ => .ex (φ.mapParams π)

/-- Satisfaction of `φ.mapParams π` composes the set-parameter tuple with $\pi$. -/
@[simp, grind =] theorem holds_mapParams {m k k' : ℕ} (π : Fin k → Fin k') (φ : ArithFormula m k)
    (v : Fin m → ℕ) (Y : Fin k' → Set ℕ) :
    (φ.mapParams π).Holds v Y ↔ φ.Holds v (Y ∘ π) := by induction φ <;> simp [mapParams, *]

/-- Shifts set-parameter indices in $\varphi$ by $j \mapsto j + 1$ so parameter $0$ is ignored. -/
def shiftParams {m k : ℕ} (φ : ArithFormula m k) : ArithFormula m (k + 1) := φ.mapParams Fin.succ

/-- Definitional unfolding of `ArithFormula.shiftParams`. -/
theorem shiftParams_def {m k : ℕ} (φ : ArithFormula m k) :
    φ.shiftParams = φ.mapParams Fin.succ := rfl

/-- Satisfaction of `φ.shiftParams` under `Fin.cons Y₀ Y` ignores $Y_0$. -/
@[simp, grind =] theorem holds_shiftParams {m k : ℕ} (φ : ArithFormula m k) (v : Fin m → ℕ)
    (Y₀ : Set ℕ) (Y : Fin k → Set ℕ) : φ.shiftParams.Holds v (Fin.cons Y₀ Y) ↔ φ.Holds v Y := by
  rw [shiftParams_def, holds_mapParams]; rfl

/-- Satisfaction of `φ.shiftParams` under `Matrix.vecCons Y₀ Y` ignores $Y_0$. -/
@[simp, grind =] theorem holds_shiftParams_vecCons {m k : ℕ} (φ : ArithFormula m k)
    (v : Fin m → ℕ) (Y₀ : Set ℕ) (Y : Fin k → Set ℕ) :
    φ.shiftParams.Holds v (Matrix.vecCons Y₀ Y) ↔ φ.Holds v Y := by
  rw [shiftParams_def, holds_mapParams]; rfl

/-- Compiles $\varphi \in \mathrm{ArithFormula}\;m\;k$ to one parameter querying `packParams Y`. -/
def packToSingleParam {m k : ℕ} : ArithFormula m k → ArithFormula m 1
  | .bot => .bot
  | .eq t₁ t₂ => .eq t₁ t₂
  | .mem i t => .mem 0 (.pair (.const i.val) t)
  | .not φ => .not φ.packToSingleParam
  | .and φ ψ => .and φ.packToSingleParam ψ.packToSingleParam
  | .or φ ψ => .or φ.packToSingleParam ψ.packToSingleParam
  | .imp φ ψ => .imp φ.packToSingleParam ψ.packToSingleParam
  | .all φ => .all φ.packToSingleParam
  | .ex φ => .ex φ.packToSingleParam

/-- `φ.packToSingleParam` holds over `![packParams Y]` iff `φ` holds over `Y`. -/
@[simp, grind =] theorem holds_packToSingleParam_iff {m k : ℕ} (φ : ArithFormula m k)
    (v : Fin m → ℕ) (Y : Fin k → Set ℕ) :
    φ.packToSingleParam.Holds v ![packParams Y] ↔ φ.Holds v Y := by
  induction φ <;> simp [packToSingleParam, *]

/-- Explicit Gödel numbering of `ArithFormula m k` into $\mathbb{N}$. -/
def encode {m k : ℕ} : ArithFormula m k → ℕ
  | .bot => Nat.pair 0 0 + 1
  | .eq t₁ t₂ => Nat.pair 1 (Nat.pair t₁.encode t₂.encode) + 1
  | .mem i t => Nat.pair 2 (Nat.pair i.val t.encode) + 1
  | .not φ => Nat.pair 3 φ.encode + 1
  | .and φ ψ => Nat.pair 4 (Nat.pair φ.encode ψ.encode) + 1
  | .or φ ψ => Nat.pair 5 (Nat.pair φ.encode ψ.encode) + 1
  | .imp φ ψ => Nat.pair 6 (Nat.pair φ.encode ψ.encode) + 1
  | .all φ => Nat.pair 7 φ.encode + 1
  | .ex φ => Nat.pair 8 φ.encode + 1

/-- Partial inverse decoding of Gödel codes into `Option (ArithFormula m k)`. -/
def decode (m k c : ℕ) : Option (ArithFormula m k) :=
  match c with
  | 0 => none
  | n + 1 =>
    match n.unpair.1 with
    | 0 => some .bot
    | 1 => (ArithTerm.decode m n.unpair.2.unpair.1).bind
            ((ArithTerm.decode m n.unpair.2.unpair.2).map ∘ .eq)
    | 2 => if h : n.unpair.2.unpair.1 < k then
            (ArithTerm.decode m n.unpair.2.unpair.2).map (.mem ⟨n.unpair.2.unpair.1, h⟩)
          else none
    | 3 => (decode m k n.unpair.2).map .not
    | 4 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .and)
    | 5 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .or)
    | 6 => (decode m k n.unpair.2.unpair.1).bind ((decode m k n.unpair.2.unpair.2).map ∘ .imp)
    | 7 => (decode (m + 1) k n.unpair.2).map .all
    | 8 => (decode (m + 1) k n.unpair.2).map .ex
    | _ => none
termination_by c
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le _))

/-- Decoding the Gödel code of $\varphi \in \mathrm{ArithFormula}\;m\;k$ recovers `some φ`. -/
@[simp, grind =] theorem decode_encode {m k : ℕ} (φ : ArithFormula m k) :
    decode m k φ.encode = some φ := by induction φ <;> simp [encode, decode, *]

/-- Gödel coding `ArithFormula.encode` is injective for all $m, k \in \mathbb{N}$. -/
theorem encode_injective {m k : ℕ} : Function.Injective (ArithFormula.encode (m := m) (k := k)) :=
  fun φ₁ φ₂ h ↦ Option.some.inj (by rw [← decode_encode φ₁, ← decode_encode φ₂, h])

/-- Two arithmetical formulas have equal Gödel codes iff they are equal. -/
@[simp, grind =] theorem encode_inj {m k : ℕ} {φ₁ φ₂ : ArithFormula m k} :
    φ₁.encode = φ₂.encode ↔ φ₁ = φ₂ := encode_injective.eq_iff

/-- Countability of `ArithFormula m k` via `ArithFormula.encode`. -/
instance instCountable (m k : ℕ) : Countable (ArithFormula m k) := encode_injective.countable

/-- Comprehension set $\{n \in \mathbb{N} \mid \mathbb{N} \vDash \varphi[n, Y]\}$. -/
def comprehensionSet {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → Set ℕ) : Set ℕ :=
  {n : ℕ | φ.Holds ![n] Y}

/-- Definitional unfolding of `ArithFormula.comprehensionSet`. -/
theorem comprehensionSet_def {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → Set ℕ) :
    φ.comprehensionSet Y = {n : ℕ | φ.Holds ![n] Y} := rfl

/-- Membership characterization of `φ.comprehensionSet Y`. -/
@[simp, grind =] theorem mem_comprehensionSet_iff {k : ℕ} (φ : ArithFormula 1 k)
    (Y : Fin k → Set ℕ) (n : ℕ) : n ∈ φ.comprehensionSet Y ↔ φ.Holds ![n] Y := Iff.rfl

/-- Comprehension sets depend only on the pointwise values of the set parameters. -/
theorem comprehensionSet_congr {k : ℕ} (φ : ArithFormula 1 k) {Y₁ Y₂ : Fin k → Set ℕ}
    (hY : ∀ i : Fin k, Y₁ i = Y₂ i) : φ.comprehensionSet Y₁ = φ.comprehensionSet Y₂ := by
  ext n; exact holds_congr φ (fun _ ↦ rfl) hY

end ArithFormula

end ArithmeticalFormulas

section ACA0Models

/-- Cantor pair section $(A)_x \coloneqq \{y \in \mathbb{N} \mid \langle x, y \rangle \in A\}$. -/
def cantorSection (A : Set ℕ) (x : ℕ) : Set ℕ := {y : ℕ | Nat.pair x y ∈ A}

/-- Definitional unfolding of `cantorSection`. -/
theorem cantorSection_def (A : Set ℕ) (x : ℕ) :
    cantorSection A x = {y : ℕ | Nat.pair x y ∈ A} := rfl

/-- Membership characterization of `cantorSection A x`. -/
@[simp, grind =] theorem mem_cantorSection_iff {A : Set ℕ} {x y : ℕ} :
    y ∈ cantorSection A x ↔ Nat.pair x y ∈ A := Iff.rfl

/-- Every Cantor section of the empty set is empty. -/
@[simp, grind =] theorem cantorSection_empty (x : ℕ) : cantorSection ∅ x = ∅ := rfl

/-- Every Cantor section of `Set.univ` is `Set.univ`. -/
@[simp, grind =] theorem cantorSection_univ (x : ℕ) : cantorSection Set.univ x = Set.univ := rfl

/-- $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ satisfies $\mathsf{ACA}_0$ if $\emptyset \in
\mathcal{M}$ and $\mathcal{M}$ is closed under `ArithFormula.comprehensionSet`. -/
def IsACA0Model (M : Set (Set ℕ)) : Prop :=
  ∅ ∈ M ∧ ∀ {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → Set ℕ),
    (∀ i, Y i ∈ M) → φ.comprehensionSet Y ∈ M

/-- Definitional unfolding of `IsACA0Model`. -/
theorem isACA0Model_def (M : Set (Set ℕ)) :
    IsACA0Model M = (∅ ∈ M ∧ ∀ {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ M) → φ.comprehensionSet Y ∈ M) := rfl

/-- Equivalence characterization of `IsACA0Model`. -/
@[simp, grind =] theorem isACA0Model_iff {M : Set (Set ℕ)} :
    IsACA0Model M ↔ ∅ ∈ M ∧ ∀ {k : ℕ} (φ : ArithFormula 1 k) (Y : Fin k → Set ℕ),
      (∀ i, Y i ∈ M) → φ.comprehensionSet Y ∈ M := Iff.rfl

namespace IsACA0Model

section Closure
variable {M : Set (Set ℕ)} (hM : IsACA0Model M)
include hM

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains $\emptyset$. -/
theorem empty_mem : ∅ ∈ M := hM.1

/-- Every $\mathsf{ACA}_0$ $\omega$-model is nonempty, witnessed by $\emptyset$. -/
theorem nonempty : M.Nonempty := ⟨∅, hM.empty_mem⟩

/-- Comprehension closure for `φ.comprehensionSet Y` in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem comprehensionSet_mem {k : ℕ} (φ : ArithFormula 1 k) {Y : Fin k → Set ℕ}
    (hY : ∀ i, Y i ∈ M) : φ.comprehensionSet Y ∈ M := hM.2 φ Y hY

/-- Pointwise arithmetical comprehension over $k$ set parameters in $\mathcal{M}$. -/
theorem mem_of_arith {S : Set ℕ} {k : ℕ} (φ : ArithFormula 1 k) {Y : Fin k → Set ℕ}
    (hY : ∀ i, Y i ∈ M) (hS : ∀ n : ℕ, n ∈ S ↔ φ.Holds ![n] Y) : S ∈ M := by
  have hEq : S = φ.comprehensionSet Y := Set.ext hS; exact hEq ▸ hM.comprehensionSet_mem φ hY

/-- Parameter-free arithmetical comprehension in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_arith0 {S : Set ℕ} (φ : ArithFormula 1 0)
    (hS : ∀ n : ℕ, n ∈ S ↔ φ.Holds ![n] ![]) : S ∈ M :=
  hM.mem_of_arith φ (fun i ↦ Fin.elim0 i) hS

/-- Single-parameter arithmetical comprehension in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_arith1 {S A : Set ℕ} (hA : A ∈ M) (φ : ArithFormula 1 1)
    (hS : ∀ n : ℕ, n ∈ S ↔ φ.Holds ![n] ![A]) : S ∈ M :=
  hM.mem_of_arith φ (fun i ↦ by fin_cases i; exact hA) hS

/-- Two-parameter arithmetical comprehension in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_arith2 {S A B : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) (φ : ArithFormula 1 2)
    (hS : ∀ n : ℕ, n ∈ S ↔ φ.Holds ![n] ![A, B]) : S ∈ M :=
  hM.mem_of_arith φ (fun i ↦ by fin_cases i <;> assumption) hS

/-- Three-parameter arithmetical comprehension in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_arith3 {S A B C : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) (hC : C ∈ M)
    (φ : ArithFormula 1 3) (hS : ∀ n : ℕ, n ∈ S ↔ φ.Holds ![n] ![A, B, C]) : S ∈ M :=
  hM.mem_of_arith φ (fun i ↦ by fin_cases i <;> assumption) hS

/-- Every $\mathsf{ACA}_0$ $\omega$-model contains $\mathbb{N} = \mathrm{Set.univ}$. -/
theorem univ_mem : Set.univ ∈ M := hM.mem_of_arith0 .top (fun _ ↦ by simp)

/-- Every $\mathsf{ACA}_0$ $\omega$-model has at least two distinct elements. -/
theorem nontrivial : M.Nontrivial :=
  ⟨∅, hM.empty_mem, Set.univ, hM.univ_mem, Set.empty_ne_univ⟩

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under set complement $A^c$. -/
theorem compl_mem {A : Set ℕ} (hA : A ∈ M) : Aᶜ ∈ M :=
  hM.mem_of_arith1 hA (.not (.mem 0 (.var 0))) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under binary union $A \cup B$. -/
theorem union_mem {A B : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) : A ∪ B ∈ M :=
  hM.mem_of_arith2 hA hB (.or (.mem 0 (.var 0)) (.mem 1 (.var 0))) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under binary intersection $A \cap B$. -/
theorem inter_mem {A B : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) : A ∩ B ∈ M :=
  hM.mem_of_arith2 hA hB (.and (.mem 0 (.var 0)) (.mem 1 (.var 0))) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under set difference $A \setminus B$. -/
theorem diff_mem {A B : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) : A \ B ∈ M :=
  hM.mem_of_arith2 hA hB (.and (.mem 0 (.var 0)) (.not (.mem 1 (.var 0)))) (fun _ ↦ by simp)

/-- Every singleton $\{a\} \subseteq \mathbb{N}$ belongs to any $\mathsf{ACA}_0$ $\omega$-model. -/
theorem singleton_mem (a : ℕ) : {a} ∈ M :=
  hM.mem_of_arith0 (.eq (.var 0) (.const a)) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under finite indexed unions over `Fin k`. -/
theorem iUnion_fin_mem {k : ℕ} {F : Fin k → Set ℕ} (hF : ∀ i, F i ∈ M) :
    (⋃ i : Fin k, F i) ∈ M := by
  induction k with
  | zero => simpa using hM.empty_mem
  | succ k ih =>
    have hSplit : (⋃ i : Fin (k + 1), F i) = F 0 ∪ ⋃ i : Fin k, F i.succ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_union]; exact Fin.exists_fin_succ
    rw [hSplit]; exact hM.union_mem (hF 0) (ih fun i ↦ hF i.succ)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under Cantor pair sections $(A)_x$. -/
theorem cantorSection_mem {A : Set ℕ} (hA : A ∈ M) (x : ℕ) : cantorSection A x ∈ M :=
  hM.mem_of_arith1 hA (.mem 0 (.pair (.const x) (.var 0))) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under finite parameter packing `packParams Y`. -/
theorem packParams_mem {k : ℕ} {Y : Fin k → Set ℕ} (hY : ∀ i, Y i ∈ M) : packParams Y ∈ M := by
  have hEq : packParams Y = ⋃ i : Fin k, {p : ℕ | p.unpair.1 = i.val ∧ p.unpair.2 ∈ Y i} := by
    ext p; simp only [mem_packParams_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h, hp⟩ ↦ ⟨⟨p.unpair.1, h⟩, rfl, hp⟩, fun ⟨i, hi, hp⟩ ↦ ⟨hi ▸ i.isLt, ?_⟩⟩
    exact (Fin.ext hi : (⟨p.unpair.1, hi ▸ i.isLt⟩ : Fin k) = i).symm ▸ hp
  rw [hEq]
  exact hM.iUnion_fin_mem fun i ↦ hM.mem_of_arith1 (hY i)
    (.and (.eq (.unpair1 (.var 0)) (.const i.val)) (.mem 0 (.unpair2 (.var 0)))) (fun _ ↦ by simp)

/-- Closure of $\mathsf{ACA}_0$ $\omega$-models under the recursive parity join `Set.turingJoin`. -/
theorem turingJoin_mem {A B : Set ℕ} (hA : A ∈ M) (hB : B ∈ M) : A.turingJoin B ∈ M := by
  refine hM.mem_of_arith2 hA hB
    (.or (.and (.eq (.mod (.var 0) (.const 2)) (.const 0)) (.mem 0 (.half (.var 0))))
         (.and (.eq (.mod (.var 0) (.const 2)) (.const 1)) (.mem 1 (.half (.var 0))))) fun n ↦ ?_
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp
  · simp [show (2 * m + 1) / 2 = m by omega]

/-- Left projection from `A.turingJoin B ∈ M` in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_turingJoin_mem_left {A B : Set ℕ} (hAB : A.turingJoin B ∈ M) : A ∈ M :=
  hM.mem_of_arith1 hAB (.mem 0 (.double (.var 0))) (fun _ ↦ by simp)

/-- Right projection from `A.turingJoin B ∈ M` in an $\mathsf{ACA}_0$ $\omega$-model. -/
theorem mem_of_turingJoin_mem_right {A B : Set ℕ} (hAB : A.turingJoin B ∈ M) : B ∈ M :=
  hM.mem_of_arith1 hAB (.mem 0 (.succ (.double (.var 0)))) (fun _ ↦ by simp)

/-- Over $\mathsf{ACA}_0$, $A \oplus B \in \mathcal{M}$ iff $A, B \in \mathcal{M}$. -/
@[grind =] theorem turingJoin_mem_iff {A B : Set ℕ} : A.turingJoin B ∈ M ↔ A ∈ M ∧ B ∈ M :=
  ⟨fun h ↦ ⟨hM.mem_of_turingJoin_mem_left h, hM.mem_of_turingJoin_mem_right h⟩,
    fun ⟨hA, hB⟩ ↦ hM.turingJoin_mem hA hB⟩
end Closure

/-- Binary intersection of $\mathsf{ACA}_0$ $\omega$-models satisfies $\mathsf{ACA}_0$. -/
theorem inter {M₁ M₂ : Set (Set ℕ)} (h₁ : IsACA0Model M₁) (h₂ : IsACA0Model M₂) :
    IsACA0Model (M₁ ∩ M₂) :=
  ⟨⟨h₁.empty_mem, h₂.empty_mem⟩, fun φ _ hY ↦
    ⟨h₁.comprehensionSet_mem φ fun i ↦ (hY i).1, h₂.comprehensionSet_mem φ fun i ↦ (hY i).2⟩⟩

end IsACA0Model

/-- Arbitrary intersection $\bigcap \mathcal{S}$ of $\mathsf{ACA}_0$ $\omega$-models satisfies
$\mathsf{ACA}_0$. -/
theorem isACA0Model_sInter {S : Set (Set (Set ℕ))} (hS : ∀ M ∈ S, IsACA0Model M) :
    IsACA0Model (⋂₀ S) :=
  ⟨fun M hM ↦ (hS M hM).empty_mem, fun φ _ hY M hM ↦
    (hS M hM).comprehensionSet_mem φ fun i ↦ hY i M hM⟩

/-- Indexed intersection $\bigcap_i \mathcal{F}_i$ of $\mathsf{ACA}_0$ $\omega$-models satisfies
$\mathsf{ACA}_0$. -/
theorem isACA0Model_iInter {ι : Sort*} {F : ι → Set (Set ℕ)} (hF : ∀ i, IsACA0Model (F i)) :
    IsACA0Model (⋂ i, F i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (hF i).empty_mem, fun φ _ hY ↦
    Set.mem_iInter.mpr fun i ↦ (hF i).comprehensionSet_mem φ fun j ↦ Set.mem_iInter.mp (hY j) i⟩

/-- The full power set $\mathcal{P}(\mathbb{N}) = \mathrm{Set.univ}$ satisfies $\mathsf{ACA}_0$. -/
theorem isACA0Model_univ : IsACA0Model Set.univ := ⟨Set.mem_univ ∅, fun _ _ _ ↦ Set.mem_univ _⟩

/-- The empty collection $\emptyset \subseteq \mathcal{P}(\mathbb{N})$ fails $\mathsf{ACA}_0$. -/
theorem not_isACA0Model_empty : ¬ IsACA0Model ∅ := fun h ↦ h.empty_mem

/-- The singleton $\{\emptyset\}$ fails $\mathsf{ACA}_0$ since it omits $\mathbb{N}$. -/
theorem not_isACA0Model_singleton_empty : ¬ IsACA0Model {∅} :=
  fun h ↦ Set.empty_ne_univ (Set.mem_singleton_iff.mp h.univ_mem).symm

/-- The singleton $\{\mathbb{N}\}$ fails $\mathsf{ACA}_0$ since it omits $\emptyset$. -/
theorem not_isACA0Model_singleton_univ : ¬ IsACA0Model {Set.univ} :=
  fun h ↦ Set.empty_ne_univ (Set.mem_singleton_iff.mp h.empty_mem)

/-- Nontrivial positive witness: there exists a nontrivial $\mathsf{ACA}_0$ $\omega$-model. -/
theorem exists_isACA0Model_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ IsACA0Model M :=
  ⟨Set.univ, isACA0Model_univ.nontrivial, isACA0Model_univ⟩

/-- Nonempty negative witness: there exists a nonempty $\omega$-model failing $\mathsf{ACA}_0$. -/
theorem exists_not_isACA0Model_nonempty : ∃ M : Set (Set ℕ), M.Nonempty ∧ ¬ IsACA0Model M :=
  ⟨{∅}, ⟨∅, Set.mem_singleton ∅⟩, not_isACA0Model_singleton_empty⟩

/-- Nontrivial negative witness: `{∅, {0}}` is a two-element model failing $\mathsf{ACA}_0$. -/
theorem exists_not_isACA0Model_nontrivial : ∃ M : Set (Set ℕ), M.Nontrivial ∧ ¬ IsACA0Model M := by
  refine ⟨{∅, {0}}, ⟨∅, by simp, {0}, by simp,
    (Set.singleton_nonempty 0).ne_empty.symm⟩, fun hM ↦ ?_⟩
  rcases hM.univ_mem with h | h
  · exact Set.empty_ne_univ h.symm
  · exact Nat.one_ne_zero (Set.mem_singleton_iff.mp (Set.mem_singleton_iff.mp h ▸ Set.mem_univ 1))

end ACA0Models
