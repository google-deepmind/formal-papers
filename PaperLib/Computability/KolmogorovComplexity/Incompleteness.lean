module

public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import Mathlib.Computability.RE

/-!
# Chaitin's Incompleteness Theorem and Uncomputability of Kolmogorov Complexity

This module establishes prefix-free incompressibility at every binary word length, conditioning
monotonicity under computable auxiliary transformations, the effective Berry stage-search
construction and parameter-free universal Berry machines, Chaitin's Incompleteness Theorem
(Chaitin 1975) in both quantitative Kleene-code form and computably enumerable relation form,
uniform boundedness of every computable lower bound on plain or prefix-free Kolmogorov complexity,
and the uncomputability of Kolmogorov complexity and optimal program selection (Kolmogorov 1965):

- Prefix-free incompressibility (`Computability.prefixComplexityCond_pos`,
  `Computability.exists_length_eq_and_le_prefixComplexityCond`,
  `Computability.exists_length_eq_and_le_prefixComplexity`), unboundedness of plain and prefix-free
  complexity (`Computability.exists_gt_plainComplexityCond`,
  `Computability.exists_gt_plainComplexity`, `Computability.exists_gt_prefixComplexityCond`,
  `Computability.exists_gt_prefixComplexity`), and conditioning monotonicity under computable maps
  (`Computability.plainComplexityCond_le_map_cond`,
  `Computability.prefixComplexityCond_le_map_cond`).
- Kleene-code binary encodings `Computability.codeToString` and `Computability.stringToCode`,
  Berry candidate extraction `Computability.berryCandidate`, stage evaluation
  `Computability.berryStage`, least-stage search `Computability.berrySearch`, and parameter-free
  universal Berry machines `Computability.univBerryPlainMachine` ($M_{\mathrm{B}}^C$) and
  `Computability.univBerryPrefixMachine` ($M_{\mathrm{B}}^K$).
- Chaitin's Incompleteness Theorem for Kleene codes
  (`Computability.exists_plain_chaitin_bound_code`,
  `Computability.exists_plain_chaitin_bound_code_uncond`,
  `Computability.exists_prefix_chaitin_bound_code`,
  `Computability.exists_prefix_chaitin_bound_code_uncond`), for computably enumerable relations
  (`Computability.exists_chaitin_bound_of_rePred_lt_plainComplexityCond`,
  `Computability.exists_chaitin_bound_of_rePred_lt_plainComplexity`,
  `Computability.exists_chaitin_bound_of_rePred_lt_prefixComplexityCond`,
  `Computability.exists_chaitin_bound_of_rePred_lt_prefixComplexity`), and finite-threshold
  non-vacuity (`Computability.exists_rePred_sound_plain_prefix_witness`).
- Uniform boundedness of computable lower bounds
  (`Computability.exists_bound_of_computable_le_plainComplexityCond`,
  `Computability.exists_bound_of_computable_le_plainComplexity`,
  `Computability.exists_bound_of_computable_le_prefixComplexityCond`,
  `Computability.exists_bound_of_computable_le_prefixComplexity`), uncomputability of plain and
  prefix-free Kolmogorov complexity (`Computability.not_computable_plainComplexityCond_of_chaitin`,
  `Computability.not_computable_plainComplexity_of_chaitin`,
  `Computability.not_computable_prefixComplexityCond_of_chaitin`,
  `Computability.not_computable_prefixComplexity_of_chaitin`,
  `Computability.not_partrec_plainComplexity`,
  `Computability.not_partrec_prefixComplexity`), and uncomputability of optimal program selection
  (`Computability.not_computable_of_length_eq_plainComplexityCond`,
  `Computability.not_computable_of_length_eq_plainComplexity`,
  `Computability.not_computable_of_length_eq_prefixComplexityCond`,
  `Computability.not_computable_of_length_eq_prefixComplexity`).

## Main declarations

- `Computability.exists_length_eq_and_le_prefixComplexityCond`,
  `Computability.exists_length_eq_and_le_prefixComplexity`,
  `Computability.plainComplexityCond_le_map_cond`,
  `Computability.prefixComplexityCond_le_map_cond`: prefix-free incompressible words of every length
  and conditioning monotonicity under computable maps on the auxiliary input.
- `Computability.codeToString`, `Computability.stringToCode`, `Computability.berryCandidate`,
  `Computability.berryStage`, `Computability.berrySearch`, `Computability.univBerryPlainMachine`,
  `Computability.univBerryPrefixMachine`: effective Berry search and parameter-free universal Berry
  plain and prefix-free machines.
- `Computability.exists_plain_chaitin_bound_code`, `Computability.exists_prefix_chaitin_bound_code`,
  `Computability.exists_chaitin_bound_of_rePred_lt_plainComplexityCond`,
  `Computability.exists_chaitin_bound_of_rePred_lt_prefixComplexityCond`: Chaitin's Incompleteness
  Theorem in quantitative Kleene-code and c.e. relation forms.
- `Computability.exists_bound_of_computable_le_plainComplexityCond`,
  `Computability.exists_bound_of_computable_le_prefixComplexityCond`,
  `Computability.not_computable_plainComplexity_of_chaitin`,
  `Computability.not_computable_prefixComplexity_of_chaitin`,
  `Computability.not_computable_of_length_eq_plainComplexity`,
  `Computability.not_computable_of_length_eq_prefixComplexity`: boundedness of computable lower
  bounds and uncomputability of Kolmogorov complexity and optimal program selection.

## References

* Zhangchi Liu, *An Algorithmic Information-Theoretic Perspective on the Symbol Grounding
  Problem*, arXiv:2510.05153 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable InformationTheory

section PrefixIncompressibleAndConditioning

/-- Because `Computability.univPrefixMachine` is length-normalized and diverges on `[]`, every
binary word `x` has conditional prefix-free Kolmogorov complexity `1 ≤ prefixComplexityCond x y`. -/
theorem prefixComplexityCond_pos (x y : List Bool) : 1 ≤ prefixComplexityCond x y := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  have hne : p ≠ [] := ne_nil_of_mem_univPrefixMachine hx
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  omega

/-- Existence of conditionally prefix-free incompressible binary words of every length: for every
`n : ℕ` and auxiliary input `y : List Bool`, some binary word `x` of length `n` satisfies
`n ≤ prefixComplexityCond x y`. -/
theorem exists_length_eq_and_le_prefixComplexityCond (n : ℕ) (y : List Bool) :
    ∃ x : List Bool, x.length = n ∧ n ≤ prefixComplexityCond x y := by
  cases n with
  | zero => exact ⟨[], rfl, Nat.zero_le _⟩
  | succ r =>
    by_contra h
    have hle_r : ∀ x : List Bool, x.length = r + 1 → prefixComplexityCond x y ≤ r := by
      intro x hx
      have hlt : prefixComplexityCond x y < r + 1 :=
        Nat.lt_of_not_ge fun hge ↦ h ⟨x, hx, hge⟩
      omega
    have : Finite {x : List Bool | prefixComplexityCond x y ≤ r} :=
      (finite_prefixComplexityCond_le y r).to_subtype
    let f : {x : List Bool // x ∈ stringsOfLength (r + 1)} →
        {x : List Bool | prefixComplexityCond x y ≤ r} :=
      fun x ↦ ⟨x.val, hle_r x.val (mem_stringsOfLength.mp x.property)⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ hxy
      have hval : (f x₁).val = (f x₂).val := congr_arg Subtype.val hxy
      exact Subtype.ext hval
    have hcard : Nat.card {x : List Bool // x ∈ stringsOfLength (r + 1)} ≤ 2 ^ r :=
      (Nat.card_le_card_of_injective f hinj).trans (card_prefixComplexityCond_le y r)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_stringsOfLength, Nat.pow_succ] at hcard
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

/-- Existence of unconditionally prefix-free incompressible binary words of every length: for every
`n : ℕ`, some binary word `x` of length `n` satisfies `n ≤ prefixComplexity x`. -/
theorem exists_length_eq_and_le_prefixComplexity (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ n ≤ prefixComplexity x :=
  exists_length_eq_and_le_prefixComplexityCond n []

/-- Conditional plain Kolmogorov complexity is unbounded above for every auxiliary word `y`: for
every `L : ℕ`, some binary word `x` satisfies `L < plainComplexityCond x y`. -/
theorem exists_gt_plainComplexityCond (L : ℕ) (y : List Bool) :
    ∃ x : List Bool, L < plainComplexityCond x y := by
  obtain ⟨x, -, hle⟩ := exists_length_eq_and_le_plainComplexityCond (L + 1) y
  exact ⟨x, hle⟩

/-- Unconditional plain Kolmogorov complexity is unbounded above: for every `L : ℕ`, some binary
word `x` satisfies `L < plainComplexity x`. -/
theorem exists_gt_plainComplexity (L : ℕ) : ∃ x : List Bool, L < plainComplexity x :=
  exists_gt_plainComplexityCond L []

/-- Conditional prefix-free Kolmogorov complexity is unbounded above for every auxiliary word `y`:
for every `L : ℕ`, some binary word `x` satisfies `L < prefixComplexityCond x y`. -/
theorem exists_gt_prefixComplexityCond (L : ℕ) (y : List Bool) :
    ∃ x : List Bool, L < prefixComplexityCond x y := by
  obtain ⟨x, -, hle⟩ := exists_length_eq_and_le_prefixComplexityCond (L + 1) y
  exact ⟨x, hle⟩

/-- Unconditional prefix-free Kolmogorov complexity is unbounded above: for every `L : ℕ`, some
binary word `x` satisfies `L < prefixComplexity x`. -/
theorem exists_gt_prefixComplexity (L : ℕ) : ∃ x : List Bool, L < prefixComplexity x :=
  exists_gt_prefixComplexityCond L []

/-- Conditioning monotonicity (information non-growth in the conditioning variable) for plain
Kolmogorov complexity: for every computable total map `f : List Bool → List Bool`, there exists a
uniform constant `c : ℕ` such that `plainComplexityCond x y ≤ plainComplexityCond x (f y) + c` for
all binary words `x` and `y`. -/
theorem plainComplexityCond_le_map_cond {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexityCond x y ≤ plainComplexityCond x (f y) + c := by
  have hM : IsPlainMachine (fun p y ↦ univPlainMachine p (f y)) :=
    isPlainMachine_iff.mpr
      (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        Computable.fst (hf.comp Computable.snd))
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x (f y)
  exact (hc p x y hx).trans (by omega)

/-- Conditioning monotonicity (information non-growth in the conditioning variable) for prefix-free
Kolmogorov complexity: for every computable total map `f : List Bool → List Bool`, there exists a
uniform constant `c : ℕ` such that `prefixComplexityCond x y ≤ prefixComplexityCond x (f y) + c` for
all binary words `x` and `y`. -/
theorem prefixComplexityCond_le_map_cond {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexityCond x y ≤ prefixComplexityCond x (f y) + c := by
  have hM : IsPrefixFreeMachine (fun p y ↦ univPrefixMachine p (f y)) :=
    isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
          Computable.fst (hf.comp Computable.snd)),
        fun y ↦ isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom (f y)⟩
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x (f y)
  exact (hc p x y hx).trans (by omega)

end PrefixIncompressibleAndConditioning

section BerrySearchAndUniversalMachines

/-- Binary bit-list encoding `(encode c).bits` of a Kleene partial-recursive code
`c : Nat.Partrec.Code`. -/
def codeToString (c : Nat.Partrec.Code) : List Bool := (encode c).bits

/-- Definitional characterization of `Computability.codeToString`. -/
lemma codeToString_def (c : Nat.Partrec.Code) : codeToString c = (encode c).bits := rfl

/-- Decoder mapping a binary word `s : List Bool` to a Kleene code `Nat.Partrec.Code` via
`ofNat Nat.Partrec.Code (ofBits s)`. -/
def stringToCode (s : List Bool) : Nat.Partrec.Code :=
  ofNat Nat.Partrec.Code (ofBits s)

/-- Definitional characterization of `Computability.stringToCode`. -/
lemma stringToCode_def (s : List Bool) :
    stringToCode s = ofNat Nat.Partrec.Code (ofBits s) := rfl

/-- `Computability.stringToCode` is a left inverse to `Computability.codeToString`. -/
@[simp, grind =]
lemma stringToCode_codeToString (c : Nat.Partrec.Code) :
    stringToCode (codeToString c) = c := by
  simp [stringToCode, codeToString]

/-- The binary Kleene-code decoder `Computability.stringToCode` is computable. -/
theorem computable_stringToCode : Computable stringToCode :=
  (Computable.ofNat Nat.Partrec.Code).comp primrec_ofBits.to_comp

/-- Candidate `(x, m) : List Bool × ℕ` decoded from the second Cantor-unpaired component
`s.unpair.2` of a stage number `s : ℕ`, defaulting to `([], 0)`. -/
def berryCandidate (s : ℕ) : List Bool × ℕ :=
  (decode (α := List Bool × ℕ) s.unpair.2).getD ([], 0)

/-- Definitional characterization of `Computability.berryCandidate`. -/
lemma berryCandidate_def (s : ℕ) :
    berryCandidate s = (decode (α := List Bool × ℕ) s.unpair.2).getD ([], 0) := rfl

/-- Extracting `Computability.berryCandidate` from `Nat.pair k (encode (x, m))` recovers
`(x, m)`. -/
@[grind =]
lemma berryCandidate_pair_encode (k : ℕ) (x : List Bool) (m : ℕ) :
    berryCandidate (Nat.pair k (encode (x, m))) = (x, m) := by
  simp [berryCandidate]

/-- Candidate pair extraction `Computability.berryCandidate` is primitive recursive. -/
theorem primrec_berryCandidate : Primrec berryCandidate :=
  Primrec.option_getD.comp
    (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
    (Primrec.const ([], 0))

/-- Stage `s` of the Berry search for Kleene code `c` at threshold `L : ℕ`: returns
`some (berryCandidate s).1` if `L ≤ (berryCandidate s).2` and `c.evaln s.unpair.1` halts on
`encode (berryCandidate s)`, and `none` otherwise. -/
def berryStage (c : Nat.Partrec.Code) (L s : ℕ) : Option (List Bool) :=
  if L ≤ (berryCandidate s).2 ∧
      (c.evaln s.unpair.1 (encode (berryCandidate s))).isSome = true then
    some (berryCandidate s).1
  else
    none

/-- Definitional characterization of `Computability.berryStage`. -/
lemma berryStage_def (c : Nat.Partrec.Code) (L s : ℕ) :
    berryStage c L s =
      if L ≤ (berryCandidate s).2 ∧
          (c.evaln s.unpair.1 (encode (berryCandidate s))).isSome = true then
        some (berryCandidate s).1
      else
        none := rfl

/-- `berryStage c L s` equals `some x` if and only if `L ≤ (berryCandidate s).2`, `c.evaln` halts in
`s.unpair.1` steps on `encode (berryCandidate s)`, and `(berryCandidate s).1 = x`. -/
@[simp, grind =]
lemma berryStage_eq_some_iff {c : Nat.Partrec.Code} {L s : ℕ} {x : List Bool} :
    berryStage c L s = some x ↔
      (L ≤ (berryCandidate s).2 ∧
        (c.evaln s.unpair.1 (encode (berryCandidate s))).isSome = true) ∧
      (berryCandidate s).1 = x := by
  simp [berryStage]

/-- Membership characterization for `Computability.berryStage`. -/
@[grind =]
lemma mem_berryStage_iff {c : Nat.Partrec.Code} {L s : ℕ} {x : List Bool} :
    x ∈ berryStage c L s ↔
      (L ≤ (berryCandidate s).2 ∧
        (c.evaln s.unpair.1 (encode (berryCandidate s))).isSome = true) ∧
      (berryCandidate s).1 = x := by
  simp only [Option.mem_def, berryStage_eq_some_iff]

/-- The Berry stage evaluator `Computability.berryStage` is primitive recursive jointly in
`((c, L), s)`. -/
theorem primrec_berryStage :
    Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ ↦ berryStage a.1.1 a.1.2 a.2) := by
  have hcand : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ ↦ berryCandidate a.2) :=
    primrec_berryCandidate.comp Primrec.snd
  have hle : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ ↦
      a.1.2 ≤ (berryCandidate a.2).2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp hcand)
  have hevaln : Primrec (fun a : (Nat.Partrec.Code × ℕ) × ℕ ↦
      a.1.1.evaln a.2.unpair.1 (encode (berryCandidate a.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.encode.comp hcand)
  have hisSome : PrimrecPred (fun a : (Nat.Partrec.Code × ℕ) × ℕ ↦
      (a.1.1.evaln a.2.unpair.1 (encode (berryCandidate a.2))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hevaln) (Primrec.const true)
  exact Primrec.ite (hle.and hisSome)
    (Primrec.option_some.comp (Primrec.fst.comp hcand)) (Primrec.const none)

/-- Berry least-stage search `Nat.rfindOpt (berryStage c L)`, returning the first binary word `x`
certified at some threshold `m ≥ L` by Kleene code `c`. -/
def berrySearch (c : Nat.Partrec.Code) (L : ℕ) : Part (List Bool) :=
  Nat.rfindOpt (berryStage c L)

/-- Definitional characterization of `Computability.berrySearch`. -/
lemma berrySearch_def (c : Nat.Partrec.Code) (L : ℕ) :
    berrySearch c L = Nat.rfindOpt (berryStage c L) := rfl

/-- The Berry search `Computability.berrySearch` is partial recursive jointly in `(c, L)`. -/
theorem partrec_berrySearch :
    Partrec (fun cL : Nat.Partrec.Code × ℕ ↦ berrySearch cL.1 cL.2) :=
  Partrec.rfindOpt primrec_berryStage.to_comp.to₂

/-- Whenever `x ∈ berrySearch c L`, there exists `m ≥ L` such that `c.eval (encode (x, m))`
halts. -/
theorem exists_ge_and_dom_of_mem_berrySearch {c : Nat.Partrec.Code} {L : ℕ} {x : List Bool}
    (hx : x ∈ berrySearch c L) :
    ∃ m : ℕ, L ≤ m ∧ (c.eval (encode (x, m))).Dom := by
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hx
  rcases mem_berryStage_iff.mp hs with ⟨⟨hle, hsome⟩, hfst⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
  refine ⟨(berryCandidate s).2, hle, ?_⟩
  have hpair : (x, (berryCandidate s).2) = berryCandidate s := by
    rw [← hfst, Prod.mk.eta]
  rw [hpair]
  exact Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩

/-- `berrySearch c L` halts if and only if there exist `x : List Bool` and `m ≥ L` such that
`c.eval (encode (x, m))` halts. -/
theorem dom_berrySearch_iff {c : Nat.Partrec.Code} {L : ℕ} :
    (berrySearch c L).Dom ↔
      ∃ (x : List Bool) (m : ℕ), L ≤ m ∧ (c.eval (encode (x, m))).Dom := by
  refine ⟨fun hdom ↦ ?_, fun ⟨x, m, hle, hdom⟩ ↦ ?_⟩
  · obtain ⟨m, hle, hm⟩ := exists_ge_and_dom_of_mem_berrySearch (Part.get_mem hdom)
    exact ⟨(berrySearch c L).get hdom, m, hle, hm⟩
  · rcases Part.dom_iff_mem.mp hdom with ⟨v, hv⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hv with ⟨k, hk⟩
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair k (encode (x, m)), x, ?_⟩
    rw [mem_berryStage_iff, berryCandidate_pair_encode, Nat.unpair_pair]
    exact ⟨⟨hle, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩, rfl⟩

/-- Parameter-free universal plain Berry machine $M_{\mathrm{B}}^C$: parses `u` via
`Computability.decodeWithIndex` into `(d, q)`, runs `Computability.univPlainMachine q y` to produce
`sc`, and searches `Computability.berrySearch (stringToCode sc) (q.length + 2 * d)`. -/
def univBerryPlainMachine (u y : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeWithIndex u)).bind fun dq ↦
    (univPlainMachine dq.2 y).bind fun sc ↦
      berrySearch (stringToCode sc) (dq.2.length + 2 * dq.1)

/-- Definitional characterization of `Computability.univBerryPlainMachine`. -/
lemma univBerryPlainMachine_def (u y : List Bool) :
    univBerryPlainMachine u y =
      (Part.ofOption (decodeWithIndex u)).bind fun dq ↦
        (univPlainMachine dq.2 y).bind fun sc ↦
          berrySearch (stringToCode sc) (dq.2.length + 2 * dq.1) := rfl

/-- Evaluating `Computability.univBerryPlainMachine` on `Computability.encodeWithIndex d q` binds
`univPlainMachine q y` into `sc ↦ berrySearch (stringToCode sc) (q.length + 2 * d)`. -/
@[simp, grind =]
lemma univBerryPlainMachine_encodeWithIndex (d : ℕ) (q y : List Bool) :
    univBerryPlainMachine (encodeWithIndex d q) y =
      (univPlainMachine q y).bind fun sc ↦
        berrySearch (stringToCode sc) (q.length + 2 * d) := by
  simp [univBerryPlainMachine]

private lemma primrec_berryThreshold :
    Primrec (fun dq : ℕ × List Bool ↦ dq.2.length + 2 * dq.1) :=
  Primrec.nat_add.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)

/-- The universal plain Berry machine `Computability.univBerryPlainMachine` is a plain machine. -/
theorem isPlainMachine_univBerryPlainMachine : IsPlainMachine univBerryPlainMachine := by
  have hparse : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (decodeWithIndex uy.1)) :=
    (primrec_decodeWithIndex.to_comp.comp fst).ofOption
  have hU : Partrec (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦
      univPlainMachine a.2.2 a.1.2) :=
    Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
      (snd.comp snd) (snd.comp fst)
  have hsearch : Partrec (fun b : ((List Bool × List Bool) × (ℕ × List Bool)) × List Bool ↦
      berrySearch (stringToCode b.2) (b.1.2.2.length + 2 * b.1.2.1)) :=
    Partrec₂.comp partrec_berrySearch
      (computable_stringToCode.comp snd)
      (primrec_berryThreshold.to_comp.comp (snd.comp fst))
  exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hU hsearch.to₂).to₂)

/-- Parameter-free universal prefix-free Berry machine $M_{\mathrm{B}}^K$: parses `u` via
`Computability.decodeWithIndex` into `(d, q)`, runs `Computability.univPrefixMachine q y` to produce
`sc`, and searches `Computability.berrySearch (stringToCode sc) (q.length + 2 * d)`. -/
def univBerryPrefixMachine (u y : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeWithIndex u)).bind fun dq ↦
    (univPrefixMachine dq.2 y).bind fun sc ↦
      berrySearch (stringToCode sc) (dq.2.length + 2 * dq.1)

/-- Definitional characterization of `Computability.univBerryPrefixMachine`. -/
lemma univBerryPrefixMachine_def (u y : List Bool) :
    univBerryPrefixMachine u y =
      (Part.ofOption (decodeWithIndex u)).bind fun dq ↦
        (univPrefixMachine dq.2 y).bind fun sc ↦
          berrySearch (stringToCode sc) (dq.2.length + 2 * dq.1) := rfl

/-- Evaluating `Computability.univBerryPrefixMachine` on `Computability.encodeWithIndex d q` binds
`univPrefixMachine q y` into `sc ↦ berrySearch (stringToCode sc) (q.length + 2 * d)`. -/
@[simp, grind =]
lemma univBerryPrefixMachine_encodeWithIndex (d : ℕ) (q y : List Bool) :
    univBerryPrefixMachine (encodeWithIndex d q) y =
      (univPrefixMachine q y).bind fun sc ↦
        berrySearch (stringToCode sc) (q.length + 2 * d) := by
  simp [univBerryPrefixMachine]

/-- The universal prefix-free Berry machine `Computability.univBerryPrefixMachine` is a plain
machine. -/
theorem isPlainMachine_univBerryPrefixMachine : IsPlainMachine univBerryPrefixMachine := by
  have hparse : Partrec (fun uy : List Bool × List Bool ↦ Part.ofOption (decodeWithIndex uy.1)) :=
    (primrec_decodeWithIndex.to_comp.comp fst).ofOption
  have hU : Partrec (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦
      univPrefixMachine a.2.2 a.1.2) :=
    Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
      (snd.comp snd) (snd.comp fst)
  have hsearch : Partrec (fun b : ((List Bool × List Bool) × (ℕ × List Bool)) × List Bool ↦
      berrySearch (stringToCode b.2) (b.1.2.2.length + 2 * b.1.2.1)) :=
    Partrec₂.comp partrec_berrySearch
      (computable_stringToCode.comp snd)
      (primrec_berryThreshold.to_comp.comp (snd.comp fst))
  exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hU hsearch.to₂).to₂)

/-- The universal prefix-free Berry machine `Computability.univBerryPrefixMachine` is a prefix-free
machine. -/
theorem isPrefixFreeMachine_univBerryPrefixMachine :
    IsPrefixFreeMachine univBerryPrefixMachine := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_univBerryPrefixMachine, fun y u₁ hu₁ u₂ hu₂ hpref ↦ ?_⟩
  simp only [univBerryPrefixMachine, Set.mem_ofPred_eq, Part.bind_dom, Part.ofOption_dom,
    Option.isSome_iff_exists] at hu₁ hu₂
  rcases hu₁ with ⟨⟨⟨d₁, q₁⟩, hd₁⟩, hdom₁, -⟩
  rcases hu₂ with ⟨⟨⟨d₂, q₂⟩, hd₂⟩, hdom₂, -⟩
  simp only [hd₁, Part.coe_some, Part.get_some] at hdom₁
  simp only [hd₂, Part.coe_some, Part.get_some] at hdom₂
  rw [decodeWithIndex_eq_some_iff.mp hd₁, decodeWithIndex_eq_some_iff.mp hd₂] at hpref ⊢
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨rfl, hq⟩
  rw [isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y q₁ hdom₁ q₂ hdom₂ hq]

end BerrySearchAndUniversalMachines

section ChaitinIncompleteness

/-- Quantitative Chaitin Incompleteness Theorem for conditional plain Kolmogorov complexity: there
exists a universal constant `c₀ : ℕ` such that for every Kleene code `c : Nat.Partrec.Code` and
auxiliary word `y : List Bool`, if every halting judgment `(c.eval (encode (x, m))).Dom` satisfies
`m < plainComplexityCond x y`, then `c` never halts on `encode (x, m)` for any `x : List Bool` and
`m ≥ plainComplexityCond (codeToString c) y + c₀`. -/
theorem exists_plain_chaitin_bound_code :
    ∃ c₀ : ℕ, ∀ (c : Nat.Partrec.Code) (y : List Bool),
      (∀ (x : List Bool) (m : ℕ), (c.eval (encode (x, m))).Dom → m < plainComplexityCond x y) →
      ∀ (x : List Bool) (m : ℕ),
        plainComplexityCond (codeToString c) y + c₀ ≤ m → ¬ (c.eval (encode (x, m))).Dom := by
  obtain ⟨b, hb⟩ := plainComplexityCond_le_of_isPlainMachine isPlainMachine_univBerryPlainMachine
  refine ⟨2 * b + 2, fun c y hsound x m hm hdom ↦ ?_⟩
  let q := minPlainProg (codeToString c) y
  let L := q.length + 2 * (b + 1)
  have hqlen : q.length = plainComplexityCond (codeToString c) y := length_minPlainProg _ _
  have hL_le_m : L ≤ m := by omega
  have hb_dom : (berrySearch c L).Dom := dom_berrySearch_iff.mpr ⟨x, m, hL_le_m, hdom⟩
  let x₀ := (berrySearch c L).get hb_dom
  have hx₀_mem : x₀ ∈ berrySearch c L := Part.get_mem hb_dom
  obtain ⟨m₀, hm₀_ge, hm₀_dom⟩ := exists_ge_and_dom_of_mem_berrySearch hx₀_mem
  have hmem_berry : x₀ ∈ univBerryPlainMachine (encodeWithIndex (b + 1) q) y := by
    rw [univBerryPlainMachine_encodeWithIndex, Part.mem_bind_iff]
    refine ⟨codeToString c, mem_univPlainMachine_minPlainProg (codeToString c) y, ?_⟩
    simpa [L] using hx₀_mem
  have hcompl_le : plainComplexityCond x₀ y ≤ (encodeWithIndex (b + 1) q).length + b :=
    hb (encodeWithIndex (b + 1) q) x₀ y hmem_berry
  rw [length_encodeWithIndex] at hcompl_le
  have hlt : m₀ < plainComplexityCond x₀ y := hsound x₀ m₀ hm₀_dom
  omega

/-- Quantitative Chaitin Incompleteness Theorem for unconditional plain Kolmogorov complexity: there
exists a universal constant `c₀ : ℕ` such that for every Kleene code `c : Nat.Partrec.Code` that is
sound for `m < plainComplexity x`, `c` never halts on `encode (x, m)` for any `x : List Bool` and
`m ≥ plainComplexity (codeToString c) + c₀`. -/
theorem exists_plain_chaitin_bound_code_uncond :
    ∃ c₀ : ℕ, ∀ c : Nat.Partrec.Code,
      (∀ (x : List Bool) (m : ℕ), (c.eval (encode (x, m))).Dom → m < plainComplexity x) →
      ∀ (x : List Bool) (m : ℕ),
        plainComplexity (codeToString c) + c₀ ≤ m → ¬ (c.eval (encode (x, m))).Dom := by
  obtain ⟨c₀, hc₀⟩ := exists_plain_chaitin_bound_code
  exact ⟨c₀, fun c hsound x m hm ↦ hc₀ c [] hsound x m hm⟩

/-- Quantitative Chaitin Incompleteness Theorem for conditional prefix-free Kolmogorov complexity:
there exists a universal constant `c₀ : ℕ` such that for every Kleene code `c : Nat.Partrec.Code`
and auxiliary word `y : List Bool`, if every halting judgment `(c.eval (encode (x, m))).Dom`
satisfies `m < prefixComplexityCond x y`, then `c` never halts on `encode (x, m)` for any
`x : List Bool` and `m ≥ prefixComplexityCond (codeToString c) y + c₀`. -/
theorem exists_prefix_chaitin_bound_code :
    ∃ c₀ : ℕ, ∀ (c : Nat.Partrec.Code) (y : List Bool),
      (∀ (x : List Bool) (m : ℕ), (c.eval (encode (x, m))).Dom → m < prefixComplexityCond x y) →
      ∀ (x : List Bool) (m : ℕ),
        prefixComplexityCond (codeToString c) y + c₀ ≤ m → ¬ (c.eval (encode (x, m))).Dom := by
  obtain ⟨b, hb⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_univBerryPrefixMachine
  refine ⟨2 * b + 2, fun c y hsound x m hm hdom ↦ ?_⟩
  let q := minPrefixProg (codeToString c) y
  let L := q.length + 2 * (b + 1)
  have hqlen : q.length = prefixComplexityCond (codeToString c) y := length_minPrefixProg _ _
  have hL_le_m : L ≤ m := by omega
  have hb_dom : (berrySearch c L).Dom := dom_berrySearch_iff.mpr ⟨x, m, hL_le_m, hdom⟩
  let x₀ := (berrySearch c L).get hb_dom
  have hx₀_mem : x₀ ∈ berrySearch c L := Part.get_mem hb_dom
  obtain ⟨m₀, hm₀_ge, hm₀_dom⟩ := exists_ge_and_dom_of_mem_berrySearch hx₀_mem
  have hmem_berry : x₀ ∈ univBerryPrefixMachine (encodeWithIndex (b + 1) q) y := by
    rw [univBerryPrefixMachine_encodeWithIndex, Part.mem_bind_iff]
    refine ⟨codeToString c, mem_univPrefixMachine_minPrefixProg (codeToString c) y, ?_⟩
    simpa [L] using hx₀_mem
  have hcompl_le : prefixComplexityCond x₀ y ≤ (encodeWithIndex (b + 1) q).length + b :=
    hb (encodeWithIndex (b + 1) q) x₀ y hmem_berry
  rw [length_encodeWithIndex] at hcompl_le
  have hlt : m₀ < prefixComplexityCond x₀ y := hsound x₀ m₀ hm₀_dom
  omega

/-- Quantitative Chaitin Incompleteness Theorem for unconditional prefix-free Kolmogorov complexity:
there exists a universal constant `c₀ : ℕ` such that for every Kleene code `c : Nat.Partrec.Code`
that is sound for `m < prefixComplexity x`, `c` never halts on `encode (x, m)` for any
`x : List Bool` and `m ≥ prefixComplexity (codeToString c) + c₀`. -/
theorem exists_prefix_chaitin_bound_code_uncond :
    ∃ c₀ : ℕ, ∀ c : Nat.Partrec.Code,
      (∀ (x : List Bool) (m : ℕ), (c.eval (encode (x, m))).Dom → m < prefixComplexity x) →
      ∀ (x : List Bool) (m : ℕ),
        prefixComplexity (codeToString c) + c₀ ≤ m → ¬ (c.eval (encode (x, m))).Dom := by
  obtain ⟨c₀, hc₀⟩ := exists_prefix_chaitin_bound_code
  exact ⟨c₀, fun c hsound x m hm ↦ hc₀ c [] hsound x m hm⟩

/-- Chaitin's Incompleteness Theorem for computably enumerable conditional plain complexity lower
bounds: for every c.e. relation `R : List Bool × ℕ → Prop` and auxiliary word `y : List Bool`, if
`R (x, m) → m < plainComplexityCond x y` for all `x` and `m`, then there exists a complexity bound
`L : ℕ` such that `¬ R (x, m)` for all `x : List Bool` and `m ≥ L`. -/
theorem exists_chaitin_bound_of_rePred_lt_plainComplexityCond
    {R : List Bool × ℕ → Prop} (hR : REPred R) (y : List Bool)
    (hsound : ∀ (x : List Bool) (m : ℕ), R (x, m) → m < plainComplexityCond x y) :
    ∃ L : ℕ, ∀ (x : List Bool) (m : ℕ), L ≤ m → ¬ R (x, m) := by
  obtain ⟨c₀, hc₀⟩ := exists_plain_chaitin_bound_code
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hdom_iff : ∀ (x : List Bool) (m : ℕ), R (x, m) ↔ (c.eval (encode (x, m))).Dom := by
    intro x m
    have h := congr_fun hc (encode (x, m))
    simp only [encodek] at h
    rw [h, Part.dom_iff_mem]
    simp
  refine ⟨plainComplexityCond (codeToString c) y + c₀, fun x m hm hRxm ↦ ?_⟩
  exact hc₀ c y (fun u k hk ↦ hsound u k ((hdom_iff u k).mpr hk)) x m hm
    ((hdom_iff x m).mp hRxm)

/-- Chaitin's Incompleteness Theorem for computably enumerable unconditional plain complexity lower
bounds: for every c.e. relation `R : List Bool × ℕ → Prop`, if `R (x, m) → m < plainComplexity x`
for all `x` and `m`, then there exists `L : ℕ` such that `¬ R (x, m)` for all `x : List Bool` and
`m ≥ L`. -/
theorem exists_chaitin_bound_of_rePred_lt_plainComplexity
    {R : List Bool × ℕ → Prop} (hR : REPred R)
    (hsound : ∀ (x : List Bool) (m : ℕ), R (x, m) → m < plainComplexity x) :
    ∃ L : ℕ, ∀ (x : List Bool) (m : ℕ), L ≤ m → ¬ R (x, m) :=
  exists_chaitin_bound_of_rePred_lt_plainComplexityCond hR [] hsound

/-- Chaitin's Incompleteness Theorem for computably enumerable conditional prefix-free complexity
lower bounds: for every c.e. relation `R : List Bool × ℕ → Prop` and auxiliary word `y : List Bool`,
if `R (x, m) → m < prefixComplexityCond x y` for all `x` and `m`, then there exists `L : ℕ` such
that `¬ R (x, m)` for all `x : List Bool` and `m ≥ L`. -/
theorem exists_chaitin_bound_of_rePred_lt_prefixComplexityCond
    {R : List Bool × ℕ → Prop} (hR : REPred R) (y : List Bool)
    (hsound : ∀ (x : List Bool) (m : ℕ), R (x, m) → m < prefixComplexityCond x y) :
    ∃ L : ℕ, ∀ (x : List Bool) (m : ℕ), L ≤ m → ¬ R (x, m) := by
  obtain ⟨c₀, hc₀⟩ := exists_prefix_chaitin_bound_code
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  have hdom_iff : ∀ (x : List Bool) (m : ℕ), R (x, m) ↔ (c.eval (encode (x, m))).Dom := by
    intro x m
    have h := congr_fun hc (encode (x, m))
    simp only [encodek] at h
    rw [h, Part.dom_iff_mem]
    simp
  refine ⟨prefixComplexityCond (codeToString c) y + c₀, fun x m hm hRxm ↦ ?_⟩
  exact hc₀ c y (fun u k hk ↦ hsound u k ((hdom_iff u k).mpr hk)) x m hm
    ((hdom_iff x m).mp hRxm)

/-- Chaitin's Incompleteness Theorem for computably enumerable unconditional prefix-free complexity
lower bounds: for every c.e. relation `R : List Bool × ℕ → Prop`, if
`R (x, m) → m < prefixComplexity x` for all `x` and `m`, then there exists `L : ℕ` such that
`¬ R (x, m)` for all `x : List Bool` and `m ≥ L`. -/
theorem exists_chaitin_bound_of_rePred_lt_prefixComplexity
    {R : List Bool × ℕ → Prop} (hR : REPred R)
    (hsound : ∀ (x : List Bool) (m : ℕ), R (x, m) → m < prefixComplexity x) :
    ∃ L : ℕ, ∀ (x : List Bool) (m : ℕ), L ≤ m → ¬ R (x, m) :=
  exists_chaitin_bound_of_rePred_lt_prefixComplexityCond hR [] hsound

/-- Non-vacuity at any fixed finite threshold: for every target threshold `L : ℕ`, there exists a
computably enumerable relation `R : List Bool × ℕ → Prop` that is simultaneously sound for both
`m < plainComplexity x` and `m < prefixComplexity x` and certifies `R (x₀, L)` for some binary word
`x₀ : List Bool`. -/
theorem exists_rePred_sound_plain_prefix_witness (L : ℕ) :
    ∃ (R : List Bool × ℕ → Prop) (x₀ : List Bool),
      REPred R ∧
      (∀ (x : List Bool) (m : ℕ), R (x, m) → m < plainComplexity x ∧ m < prefixComplexity x) ∧
      R (x₀, L) := by
  obtain ⟨c, hc⟩ := plainComplexity_le_prefixComplexity
  obtain ⟨x₀, -, hplain⟩ := exists_length_eq_and_le_plainComplexity (L + c + 1)
  have hCK := hc x₀
  have hcomp : ComputablePred (fun xm : List Bool × ℕ ↦ xm = (x₀, L)) :=
    Computable.computablePred
      (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const (x₀, L)))
  refine ⟨fun xm ↦ xm = (x₀, L), x₀, hcomp.to_re, ?_, rfl⟩
  intro x m hEq
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact ⟨by omega, by omega⟩

end ChaitinIncompleteness

section UncomputabilityOfComplexity

/-- Every computable lower bound `f : List Bool → ℕ` on conditional plain Kolmogorov complexity
`plainComplexityCond · y` is uniformly bounded above by a constant `L : ℕ`. -/
theorem exists_bound_of_computable_le_plainComplexityCond
    {f : List Bool → ℕ} (hf : Computable f) (y : List Bool)
    (hle : ∀ x : List Bool, f x ≤ plainComplexityCond x y) :
    ∃ L : ℕ, ∀ x : List Bool, f x ≤ L := by
  have hR_comp : ComputablePred (fun xm : List Bool × ℕ ↦ xm.2 + 1 ≤ f xm.1) :=
    Computable.computablePred
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.succ.to_comp.comp Computable.snd) (hf.comp Computable.fst))
  obtain ⟨L, hL⟩ := exists_chaitin_bound_of_rePred_lt_plainComplexityCond hR_comp.to_re y
    (fun x m hlt ↦ Nat.lt_of_lt_of_le hlt (hle x))
  refine ⟨L, fun x ↦ ?_⟩
  have hnot := hL x L (le_refl L)
  dsimp only at hnot
  omega

/-- Every computable lower bound `f : List Bool → ℕ` on unconditional plain Kolmogorov complexity
`plainComplexity` is uniformly bounded above by a constant `L : ℕ`. -/
theorem exists_bound_of_computable_le_plainComplexity
    {f : List Bool → ℕ} (hf : Computable f)
    (hle : ∀ x : List Bool, f x ≤ plainComplexity x) :
    ∃ L : ℕ, ∀ x : List Bool, f x ≤ L :=
  exists_bound_of_computable_le_plainComplexityCond hf [] hle

/-- Every computable lower bound `f : List Bool → ℕ` on conditional prefix-free Kolmogorov
complexity `prefixComplexityCond · y` is uniformly bounded above by a constant `L : ℕ`. -/
theorem exists_bound_of_computable_le_prefixComplexityCond
    {f : List Bool → ℕ} (hf : Computable f) (y : List Bool)
    (hle : ∀ x : List Bool, f x ≤ prefixComplexityCond x y) :
    ∃ L : ℕ, ∀ x : List Bool, f x ≤ L := by
  have hR_comp : ComputablePred (fun xm : List Bool × ℕ ↦ xm.2 + 1 ≤ f xm.1) :=
    Computable.computablePred
      (Primrec.nat_le.decide.to_comp.comp
        (Primrec.succ.to_comp.comp Computable.snd) (hf.comp Computable.fst))
  obtain ⟨L, hL⟩ := exists_chaitin_bound_of_rePred_lt_prefixComplexityCond hR_comp.to_re y
    (fun x m hlt ↦ Nat.lt_of_lt_of_le hlt (hle x))
  refine ⟨L, fun x ↦ ?_⟩
  have hnot := hL x L (le_refl L)
  dsimp only at hnot
  omega

/-- Every computable lower bound `f : List Bool → ℕ` on unconditional prefix-free Kolmogorov
complexity `prefixComplexity` is uniformly bounded above by a constant `L : ℕ`. -/
theorem exists_bound_of_computable_le_prefixComplexity
    {f : List Bool → ℕ} (hf : Computable f)
    (hle : ∀ x : List Bool, f x ≤ prefixComplexity x) :
    ∃ L : ℕ, ∀ x : List Bool, f x ≤ L :=
  exists_bound_of_computable_le_prefixComplexityCond hf [] hle

/-- Conditional plain Kolmogorov complexity `x ↦ plainComplexityCond x y` is not computable for any
auxiliary word `y : List Bool` (via Chaitin's incompleteness theorem). -/
theorem not_computable_plainComplexityCond_of_chaitin (y : List Bool) :
    ¬ Computable (fun x : List Bool ↦ plainComplexityCond x y) := by
  intro hcomp
  obtain ⟨L, hL⟩ := exists_bound_of_computable_le_plainComplexityCond hcomp y (fun _ ↦ le_rfl)
  obtain ⟨x, hx⟩ := exists_gt_plainComplexityCond L y
  exact Nat.not_lt.mpr (hL x) hx

/-- Unconditional plain Kolmogorov complexity `Computability.plainComplexity` is not computable
(via Chaitin's incompleteness theorem). -/
theorem not_computable_plainComplexity_of_chaitin : ¬ Computable plainComplexity :=
  not_computable_plainComplexityCond_of_chaitin []

/-- Conditional prefix-free Kolmogorov complexity `x ↦ prefixComplexityCond x y` is not computable
for any auxiliary word `y : List Bool` (via Chaitin's incompleteness theorem). -/
theorem not_computable_prefixComplexityCond_of_chaitin (y : List Bool) :
    ¬ Computable (fun x : List Bool ↦ prefixComplexityCond x y) := by
  intro hcomp
  obtain ⟨L, hL⟩ := exists_bound_of_computable_le_prefixComplexityCond hcomp y (fun _ ↦ le_rfl)
  obtain ⟨x, hx⟩ := exists_gt_prefixComplexityCond L y
  exact Nat.not_lt.mpr (hL x) hx

/-- Unconditional prefix-free Kolmogorov complexity `Computability.prefixComplexity` is not
computable (via Chaitin's incompleteness theorem). -/
theorem not_computable_prefixComplexity_of_chaitin : ¬ Computable prefixComplexity :=
  not_computable_prefixComplexityCond_of_chaitin []

/-- Unconditional plain Kolmogorov complexity `Computability.plainComplexity` is not partial
recursive as a total partial function `List Bool →. ℕ`. -/
theorem not_partrec_plainComplexity :
    ¬ Partrec (fun x : List Bool ↦ (plainComplexity x : Part ℕ)) :=
  not_computable_plainComplexity_of_chaitin

/-- Unconditional prefix-free Kolmogorov complexity `Computability.prefixComplexity` is not partial
recursive as a total partial function `List Bool →. ℕ`. -/
theorem not_partrec_prefixComplexity :
    ¬ Partrec (fun x : List Bool ↦ (prefixComplexity x : Part ℕ)) :=
  not_computable_prefixComplexity_of_chaitin

/-- No computable map `A : List Bool → List Bool` produces for every word `x` a program of minimal
conditional plain length `(A x).length = plainComplexityCond x y`. -/
theorem not_computable_of_length_eq_plainComplexityCond
    {A : List Bool → List Bool} (y : List Bool)
    (hA : ∀ x : List Bool, (A x).length = plainComplexityCond x y) :
    ¬ Computable A := by
  intro hcomp
  exact not_computable_plainComplexityCond_of_chaitin y
    ((Primrec.list_length.to_comp.comp hcomp).of_eq fun x ↦ hA x)

/-- No computable map `A : List Bool → List Bool` produces for every word `x` a program of minimal
unconditional plain length `(A x).length = plainComplexity x`. -/
theorem not_computable_of_length_eq_plainComplexity
    {A : List Bool → List Bool}
    (hA : ∀ x : List Bool, (A x).length = plainComplexity x) :
    ¬ Computable A :=
  not_computable_of_length_eq_plainComplexityCond [] hA

/-- No computable map `A : List Bool → List Bool` produces for every word `x` a program of minimal
conditional prefix-free length `(A x).length = prefixComplexityCond x y`. -/
theorem not_computable_of_length_eq_prefixComplexityCond
    {A : List Bool → List Bool} (y : List Bool)
    (hA : ∀ x : List Bool, (A x).length = prefixComplexityCond x y) :
    ¬ Computable A := by
  intro hcomp
  exact not_computable_prefixComplexityCond_of_chaitin y
    ((Primrec.list_length.to_comp.comp hcomp).of_eq fun x ↦ hA x)

/-- No computable map `A : List Bool → List Bool` produces for every word `x` a program of minimal
unconditional prefix-free length `(A x).length = prefixComplexity x`. -/
theorem not_computable_of_length_eq_prefixComplexity
    {A : List Bool → List Bool}
    (hA : ∀ x : List Bool, (A x).length = prefixComplexity x) :
    ¬ Computable A :=
  not_computable_of_length_eq_prefixComplexityCond [] hA

end UncomputabilityOfComplexity

end Computability

end
