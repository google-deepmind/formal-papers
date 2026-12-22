module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.TuringDegree

import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Relativized Oracle C.e. Open Sets and Universal Oracle Martin-Löf Tests

This module develops c.e. and oracle-c.e. open subsets and uniform families on binary Cantor space
`ℕ → Bool`, relativized Martin-Löf randomness with respect to an arbitrary binary sequence oracle
`Z : ℕ → Bool`, and the stage-trimmed universal oracle Martin-Löf test under standard Lean axioms:

- Binary sequence oracle sets `Computability.boolSeqSet` embedding `Z : ℕ → Bool` into `Set ℕ`,
  with bridges between `Computable`, `ComputablePred`, `ComputableIn`, and `TuringReducible` on
  `Set.oracle`.
- Effectively open (`Σ⁰₁`) subsets `Computability.IsCEOpenSet` of `ℕ → Bool` and their
  characterization via primitive-recursive prefix-monotone stage lists, together with oracle-c.e.
  open sets `Computability.IsOracleCEOpenSet`, uniform oracle-c.e. open families
  `Computability.IsUniformOracleCEOpenFamily` (with canonical universal enumeration
  `Computability.universalOracleCEOpenFamily`), and uniform `Z`-c.e. open sequences
  `Computability.IsUniformOracleCEOpenSeq`.
- Relativized Martin-Löf tests `Computability.IsOracleMartinLofTest` and relativized Martin-Löf
  randomness `Computability.IsOracleMartinLofRandom`, establishing unrelativized recovery at the
  empty oracle `fun _ ↦ false`, anti-monotonicity under `TuringReducible`, non-randomness of
  oracle-computable sequences (and `¬ IsOracleMartinLofRandom X X`), and full `fairCoinMeasure`.
- Stage-trimmed oracle enumerations `Computability.oracleTrimmedStageList`, trimmed open sets
  `Computability.oracleTrimmedOpenSet`, and the universal oracle Martin-Löf test
  `Computability.universalOracleMLTest` dominating every `Z`-Martin-Löf test up to an additive
  index shift.

## Main declarations

- `Computability.boolSeqSet`, `Computability.computable_iff_computablePred_mem_boolSeqSet`,
  `Computability.turingReducible_boolSeqSet_iff_computableIn`: set-oracle representation of binary
  sequences and Turing-reducibility bridges.
- `Computability.IsCEOpenSet`, `Computability.isCEOpenSet_iff_exists_primrec_stageList`,
  `Computability.IsOracleCEOpenSet`, `Computability.IsUniformOracleCEOpenFamily`,
  `Computability.universalOracleCEOpenFamily`, `Computability.IsUniformOracleCEOpenSeq`:
  unrelativized and oracle-relativized c.e. open sets, families, and sequences in `ℕ → Bool`.
- `Computability.IsOracleMartinLofTest`, `Computability.IsOracleMartinLofRandom`,
  `Computability.IsOracleMartinLofRandom.mono_turingReducible`,
  `Computability.not_isOracleMartinLofRandom_self`, `Computability.ae_isOracleMartinLofRandom`:
  relativized Martin-Löf tests, degree anti-monotonicity, non-self-randomness, and full measure.
- `Computability.oracleTrimmedStageList`, `Computability.oracleTrimmedOpenSet`,
  `Computability.universalOracleMLTest`,
  `Computability.isOracleMartinLofTest_universalOracleMLTest`,
  `Computability.subset_universalOracleMLTest_of_isOracleMartinLofTest`,
  `Computability.isOracleMartinLofRandom_iff_not_mem_universalOracleMLTest`: stage-trimmed
  universal oracle Martin-Löf test and single-test characterization of oracle randomness.

## References

* Antonio Montalban, Theodore A. Slaman, *K-trivials are NCR*, arXiv:0812.1600 (2008) (source
  licensed under CC-PDDC).
-/

public section

namespace Computability

open PaperLib.Computability
open scoped ENNReal

section BinarySeqOracle

/-- Support set `{n : ℕ | Z n = true}` representing an infinite binary sequence `Z : ℕ → Bool` as
an oracle subset of `ℕ`. -/
def boolSeqSet (Z : ℕ → Bool) : Set ℕ := {n : ℕ | Z n = true}

/-- Definitional characterization of `Computability.boolSeqSet`. -/
lemma boolSeqSet_def (Z : ℕ → Bool) : boolSeqSet Z = {n : ℕ | Z n = true} := by rfl

@[simp, grind =]
lemma mem_boolSeqSet_iff {Z : ℕ → Bool} {n : ℕ} : n ∈ boolSeqSet Z ↔ Z n = true := Iff.rfl

/-- The all-`false` binary sequence corresponds to the empty subset `∅ : Set ℕ`. -/
@[simp, grind =]
lemma boolSeqSet_false : boolSeqSet (fun _ ↦ false) = ∅ := by ext n; simp

/-- The all-`true` binary sequence corresponds to `Set.univ : Set ℕ`. -/
@[simp, grind =]
lemma boolSeqSet_true : boolSeqSet (fun _ ↦ true) = Set.univ := by ext n; simp

/-- `Computability.boolSeqSet` is injective on `ℕ → Bool`. -/
@[simp, grind =]
lemma boolSeqSet_inj {X Z : ℕ → Bool} : boolSeqSet X = boolSeqSet Z ↔ X = Z := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hn := Set.ext_iff.mp h n
  rw [mem_boolSeqSet_iff, mem_boolSeqSet_iff] at hn
  exact Bool.eq_iff_iff.mpr hn

/-- A binary sequence `X : ℕ → Bool` is computable iff membership in `boolSeqSet X` is a
computable predicate. -/
theorem computable_iff_computablePred_mem_boolSeqSet {X : ℕ → Bool} :
    Computable X ↔ ComputablePred (· ∈ boolSeqSet X) := by
  rw [ComputablePred.computable_iff]
  refine ⟨fun hX ↦ ⟨X, hX, rfl⟩, fun ⟨f, hf, hfeq⟩ ↦ hf.of_eq fun n ↦ ?_⟩
  have hn := congr_fun hfeq n
  simp only [mem_boolSeqSet_iff, eq_iff_iff] at hn
  exact Bool.eq_iff_iff.mpr hn.symm

/-- Membership in `boolSeqSet X` is `ComputablePredIn G` iff `X` is `ComputableIn G`. -/
theorem computablePredIn_mem_boolSeqSet_iff {G : Set (ℕ →. ℕ)} {X : ℕ → Bool} :
    ComputablePredIn G (· ∈ boolSeqSet X) ↔ ComputableIn G X := by
  rw [computablePredIn_iff]
  refine ⟨fun ⟨f, hf, hfeq⟩ ↦ hf.of_eq fun n ↦ Part.some_inj.mpr ?_,
    fun hX ↦ ⟨X, hX, fun _ ↦ Iff.rfl⟩⟩
  exact Bool.eq_iff_iff.mpr (hfeq n).symm

/-- Turing reducibility `(boolSeqSet X).oracle ≤ᵀ (boolSeqSet Z).oracle` holds iff `X` is
computable relative to `{(boolSeqSet Z).oracle}`. -/
theorem turingReducible_boolSeqSet_iff_computableIn {X Z : ℕ → Bool} :
    TuringReducible (boolSeqSet X).oracle (boolSeqSet Z).oracle ↔
      ComputableIn {(boolSeqSet Z).oracle} X := by
  rw [← computablePredIn_singleton_iff_turingReducible_oracle, computablePredIn_mem_boolSeqSet_iff]

/-- Every binary sequence `Z : ℕ → Bool` is computable relative to its own oracle. -/
theorem computableIn_self_boolSeqSet (Z : ℕ → Bool) :
    ComputableIn {(boolSeqSet Z).oracle} Z :=
  turingReducible_boolSeqSet_iff_computableIn.mp .rfl

/-- Extracting length-`n` initial segments `prefixWord p n` from an oracle-computable sequence `p`
is oracle-computable. -/
theorem computableIn_prefixWord {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p : ℕ → α}
    (hp : ComputableIn G p) : ComputableIn G (prefixWord p) := by
  have hp₂ : ComputableIn₂ G (fun (_ : Unit) (n : ℕ) ↦ p n) := hp.comp ComputableIn.snd
  have hmap : ComputableIn G (fun n : ℕ ↦ (List.range n).map p) :=
    hp₂.list_range_map.comp ((ComputableIn.const ()).pair ComputableIn.id)
  refine hmap.of_eq fun n ↦ Part.some_inj.mpr ?_
  exact List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
    rw [List.getElem_map, List.getElem_range, getElem_prefixWord p n i hi₂]

private lemma rePredIn_mono_turingReducible {α : Type*} [Primcodable α] {O₁ O₂ : ℕ →. ℕ}
    {p : α → Prop} (hred : TuringReducible O₁ O₂) (hp : REPredIn {O₁} p) :
    REPredIn {O₂} p := by
  rw [rePredIn_iff] at hp ⊢
  exact hp.subst (by simpa using hred)

private lemma rePredIn_boolSeqSet_false_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    REPredIn {(boolSeqSet (fun _ ↦ false)).oracle} p ↔ REPred p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ REPred.rePredIn hp⟩
  rw [rePredIn_iff, boolSeqSet_false, Set.oracle_empty] at hp
  exact hp.partrec_of_const

end BinarySeqOracle

section CEOpenSetsAndFamilies

private def untrimmedStageList (c : Nat.Partrec.Code) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := untrimmedStageList c s
    let σ := stageProg s
    if (c.evaln s.unpair.1 (Encodable.encode σ)).isSome = true then acc ++ [σ] else acc

private lemma untrimmedStageList_succ (c : Nat.Partrec.Code) (s : ℕ) :
    untrimmedStageList c (s + 1) =
      if (c.evaln s.unpair.1 (Encodable.encode (stageProg s))).isSome = true then
        untrimmedStageList c s ++ [stageProg s]
      else
        untrimmedStageList c s := rfl

private lemma primrec_untrimmedStageList (c : Nat.Partrec.Code) :
    Primrec (untrimmedStageList c) := by
  have hs : Primrec (fun p : ℕ × List (List Bool) ↦ p.1) := Primrec.fst
  have hacc : Primrec (fun p : ℕ × List (List Bool) ↦ p.2) := Primrec.snd
  have hσ := primrec_stageProg.comp hs
  have hcand := Primrec.list_append.comp hacc (Primrec.list_cons.comp hσ (Primrec.const []))
  have heval : PrimrecPred (fun p : ℕ × List (List Bool) ↦
      (c.evaln p.1.unpair.1 (Encodable.encode (stageProg p.1))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair (Primrec.const c)).pair
        (Primrec.encode.comp hσ)))) (Primrec.const true)
  refine (Primrec.nat_rec₁ [] (Primrec.ite heval hcand hacc).to₂).of_eq fun s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => rw [untrimmedStageList_succ, ← ih]

private lemma isPrefix_untrimmedStageList_of_le (c : Nat.Partrec.Code) {s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) : untrimmedStageList c s₁ <+: untrimmedStageList c s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [untrimmedStageList_succ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

private lemma exists_mem_untrimmedStageList_iff (c : Nat.Partrec.Code) (σ : List Bool) :
    (∃ s : ℕ, σ ∈ untrimmedStageList c s) ↔ (c.eval (Encodable.encode σ)).Dom := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · induction s with
    | zero => simp [untrimmedStageList] at hs
    | succ s ih =>
      rw [untrimmedStageList_succ] at hs
      split_ifs at hs with hev
      · rcases List.mem_append.mp hs with hmem | hmem
        · exact ih hmem
        · rw [List.mem_singleton] at hmem; subst hmem
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hev
          exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
      · exact ih hs
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    let s := Nat.pair k (Encodable.encode σ)
    refine ⟨s + 1, ?_⟩
    have hstage : stageProg s = σ := stageProg_pair_encode k σ
    have hev : (c.evaln s.unpair.1 (Encodable.encode (stageProg s))).isSome = true := by
      rw [hstage, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hk⟩
    rw [untrimmedStageList_succ]
    split_ifs
    rw [hstage]; exact List.mem_append_right _ (List.mem_singleton_self σ)

/-- A subset `V : Set (ℕ → Bool)` of binary Cantor space is effectively open (`Σ⁰₁` / c.e. open)
if it is the union of prefix cylinders over a computably enumerable set of finite words. -/
def IsCEOpenSet (V : Set (ℕ → Bool)) : Prop :=
  ∃ R : List Bool → Prop, REPred R ∧ V = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.IsCEOpenSet`. -/
lemma isCEOpenSet_def (V : Set (ℕ → Bool)) :
    IsCEOpenSet V =
      (∃ R : List Bool → Prop, REPred R ∧ V = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ) :=
  by rfl

@[simp, grind =]
lemma isCEOpenSet_iff {V : Set (ℕ → Bool)} :
    IsCEOpenSet V ↔
      ∃ R : List Bool → Prop, REPred R ∧ V = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ :=
  Iff.rfl

/-- Every c.e. open subset of `ℕ → Bool` is open in the product topology. -/
theorem IsCEOpenSet.isOpen {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V) : IsOpen V := by
  obtain ⟨R, -, rfl⟩ := isCEOpenSet_iff.mp hV
  exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every c.e. open subset of `ℕ → Bool` is Borel measurable. -/
theorem IsCEOpenSet.measurableSet {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V) :
    MeasurableSet V := by
  obtain ⟨R, -, rfl⟩ := isCEOpenSet_iff.mp hV
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

/-- The empty set `∅` is c.e. open in `ℕ → Bool`. -/
theorem isCEOpenSet_empty : IsCEOpenSet ∅ :=
  isCEOpenSet_iff.mpr ⟨fun _ ↦ False, rePredIn_empty_iff.mp (rePredIn_const_false ∅), by simp⟩

/-- The whole space `Set.univ` is c.e. open in `ℕ → Bool`. -/
theorem isCEOpenSet_univ : IsCEOpenSet Set.univ := by
  refine isCEOpenSet_iff.mpr ⟨fun _ ↦ True, rePredIn_empty_iff.mp (rePredIn_const_true ∅), ?_⟩
  ext X; simp only [Set.mem_univ, Set.mem_iUnion, exists_const, true_iff]
  exact ⟨[], by simp⟩

/-- Every finite-word cylinder `PiNat.wordCylinder σ` is c.e. open in `ℕ → Bool`. -/
theorem isCEOpenSet_wordCylinder (σ : List Bool) : IsCEOpenSet (PiNat.wordCylinder σ) := by
  have hR : PrimrecPred (fun τ : List Bool ↦ τ = σ) :=
    Primrec.eq.comp Primrec.id (Primrec.const σ)
  refine isCEOpenSet_iff.mpr ⟨fun τ ↦ τ = σ, hR.computablePred.to_re, ?_⟩
  ext X; simp

/-- Every slice `V m` of a uniformly c.e. open sequence `V` is a c.e. open set. -/
theorem IsUniformCEOpenSeq.isCEOpenSet {V : ℕ → Set (ℕ → Bool)} (hV : IsUniformCEOpenSeq V)
    (m : ℕ) : IsCEOpenSet (V m) := by
  obtain ⟨R, hR, hEq⟩ := isUniformCEOpenSeq_iff.mp hV
  exact isCEOpenSet_iff.mpr ⟨fun σ ↦ R (m, σ), hR.comp ((Computable.const m).pair Computable.id),
    hEq m⟩

/-- Stage-enumeration characterization of `IsCEOpenSet`: a set `V ⊆ ℕ → Bool` is c.e. open iff
`V = ⋃ s, ⋃ σ ∈ L s, PiNat.wordCylinder σ` for some primitive-recursive prefix-monotone sequence
of finite word lists `L : ℕ → List (List Bool)`. -/
theorem isCEOpenSet_iff_exists_primrec_stageList {V : Set (ℕ → Bool)} :
    IsCEOpenSet V ↔
      ∃ L : ℕ → List (List Bool), Primrec L ∧ (∀ ⦃s₁ s₂ : ℕ⦄, s₁ ≤ s₂ → L s₁ <+: L s₂) ∧
        V = ⋃ s : ℕ, ⋃ σ ∈ L s, PiNat.wordCylinder σ := by
  rw [isCEOpenSet_iff]
  refine ⟨fun ⟨R, hR, hVEq⟩ ↦ ?_, fun ⟨L, hL, _, hVEq⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
    have hdom : ∀ σ : List Bool, R σ ↔ (c.eval (Encodable.encode σ)).Dom := by
      intro σ
      have ha := congr_fun hc (Encodable.encode σ)
      simp only [Encodable.encodek] at ha
      rw [ha, Part.dom_iff_mem]; simp
    refine ⟨untrimmedStageList c, primrec_untrimmedStageList c,
      fun _ _ hle ↦ isPrefix_untrimmedStageList_of_le c hle, ?_⟩
    rw [hVEq]
    ext X
    simp only [Set.mem_iUnion, exists_prop, hdom, ← exists_mem_untrimmedStageList_iff c]
    exact ⟨fun ⟨σ, ⟨s, hs⟩, hX⟩ ↦ ⟨s, σ, hs, hX⟩, fun ⟨s, σ, hs, hX⟩ ↦ ⟨σ, ⟨s, hs⟩, hX⟩⟩
  · have hmem : PrimrecPred (fun p : List Bool × ℕ ↦ p.1 ∈ L p.2) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp (hL.comp Primrec.snd) Primrec.fst).of_eq
        fun _ ↦ by simp
    refine ⟨fun σ ↦ ∃ s : ℕ, σ ∈ L s, ComputablePred.rePred_exists hmem.computablePred, ?_⟩
    rw [hVEq]; ext X
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, σ, hs, hX⟩ ↦ ⟨σ, ⟨s, hs⟩, hX⟩, fun ⟨σ, ⟨s, hs⟩, hX⟩ ↦ ⟨s, σ, hs, hX⟩⟩

/-- A subset `U : Set (ℕ → Bool)` is c.e. open relative to a binary sequence oracle `Z : ℕ → Bool`
(`Σ⁰₁(Z)`) if its generating set of finite prefixes is computably enumerable in
`{(boolSeqSet Z).oracle}`. -/
def IsOracleCEOpenSet (Z : ℕ → Bool) (U : Set (ℕ → Bool)) : Prop :=
  ∃ R : List Bool → Prop,
    REPredIn {(boolSeqSet Z).oracle} R ∧ U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.IsOracleCEOpenSet`. -/
lemma isOracleCEOpenSet_def (Z : ℕ → Bool) (U : Set (ℕ → Bool)) :
    IsOracleCEOpenSet Z U =
      (∃ R : List Bool → Prop, REPredIn {(boolSeqSet Z).oracle} R ∧
        U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ) := by rfl

@[simp, grind =]
lemma isOracleCEOpenSet_iff {Z : ℕ → Bool} {U : Set (ℕ → Bool)} :
    IsOracleCEOpenSet Z U ↔
      ∃ R : List Bool → Prop, REPredIn {(boolSeqSet Z).oracle} R ∧
        U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ := Iff.rfl

/-- Every `Z`-c.e. open set in `ℕ → Bool` is open. -/
theorem IsOracleCEOpenSet.isOpen {Z : ℕ → Bool} {U : Set (ℕ → Bool)}
    (hU : IsOracleCEOpenSet Z U) : IsOpen U := by
  obtain ⟨R, -, rfl⟩ := isOracleCEOpenSet_iff.mp hU
  exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every `Z`-c.e. open set in `ℕ → Bool` is Borel measurable. -/
theorem IsOracleCEOpenSet.measurableSet {Z : ℕ → Bool} {U : Set (ℕ → Bool)}
    (hU : IsOracleCEOpenSet Z U) : MeasurableSet U := by
  obtain ⟨R, -, rfl⟩ := isOracleCEOpenSet_iff.mp hU
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

/-- Every unrelativized c.e. open set is `Z`-c.e. open for every binary oracle `Z : ℕ → Bool`. -/
theorem IsCEOpenSet.isOracleCEOpenSet {U : Set (ℕ → Bool)} (hU : IsCEOpenSet U)
    (Z : ℕ → Bool) : IsOracleCEOpenSet Z U := by
  obtain ⟨R, hR, hEq⟩ := isCEOpenSet_iff.mp hU
  exact isOracleCEOpenSet_iff.mpr ⟨R, REPred.rePredIn hR, hEq⟩

/-- The empty set `∅` is `Z`-c.e. open for every oracle `Z`. -/
theorem isOracleCEOpenSet_empty (Z : ℕ → Bool) : IsOracleCEOpenSet Z ∅ :=
  isCEOpenSet_empty.isOracleCEOpenSet Z

/-- `Set.univ` is `Z`-c.e. open for every oracle `Z`. -/
theorem isOracleCEOpenSet_univ (Z : ℕ → Bool) : IsOracleCEOpenSet Z Set.univ :=
  isCEOpenSet_univ.isOracleCEOpenSet Z

/-- Every finite-word cylinder `PiNat.wordCylinder σ` is `Z`-c.e. open for every oracle `Z`. -/
theorem isOracleCEOpenSet_wordCylinder (Z : ℕ → Bool) (σ : List Bool) :
    IsOracleCEOpenSet Z (PiNat.wordCylinder σ) :=
  (isCEOpenSet_wordCylinder σ).isOracleCEOpenSet Z

/-- Relative to the empty oracle `fun _ ↦ false`, `IsOracleCEOpenSet` coincides with
`IsCEOpenSet`. -/
@[grind =]
theorem isOracleCEOpenSet_false_iff {U : Set (ℕ → Bool)} :
    IsOracleCEOpenSet (fun _ ↦ false) U ↔ IsCEOpenSet U := by
  rw [isOracleCEOpenSet_iff, isCEOpenSet_iff]
  exact exists_congr fun R ↦ and_congr_left fun _ ↦ rePredIn_boolSeqSet_false_iff

/-- Monotonicity of `IsOracleCEOpenSet` along `TuringReducible` on binary sequence oracles. -/
theorem IsOracleCEOpenSet.mono_turingReducible {Z₁ Z₂ : ℕ → Bool} {U : Set (ℕ → Bool)}
    (hred : TuringReducible (boolSeqSet Z₁).oracle (boolSeqSet Z₂).oracle)
    (hU : IsOracleCEOpenSet Z₁ U) : IsOracleCEOpenSet Z₂ U := by
  obtain ⟨R, hR, hEq⟩ := isOracleCEOpenSet_iff.mp hU
  exact isOracleCEOpenSet_iff.mpr ⟨R, rePredIn_mono_turingReducible hred hR, hEq⟩

/-- Single-oracle code presentation of `IsOracleCEOpenSet Z U`. -/
theorem isOracleCEOpenSet_iff_exists_code {Z : ℕ → Bool} {U : Set (ℕ → Bool)} :
    IsOracleCEOpenSet Z U ↔
      ∃ c : TauCeti.Oracle.Single.Code,
        U = ⋃ (σ : List Bool)
          (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
            (Encodable.encode σ)).Dom), PiNat.wordCylinder σ := by
  rw [isOracleCEOpenSet_iff]
  refine ⟨fun ⟨R, hR, hEq⟩ ↦ ?_, fun ⟨c, hEq⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
    refine ⟨c, ?_⟩
    rw [hEq]; ext X; simp [hc]
  · exact ⟨_, rePredIn_singleton_iff_exists_code.mpr ⟨c, fun _ ↦ Iff.rfl⟩, hEq⟩

/-- An indexed family `U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)` of oracle-dependent open sets is a
uniform oracle-c.e. open family if a computable sequence of single-oracle codes `c : ℕ → Code`
enumerates the cylinder generators of `U e Z` uniformly across all `e` and all oracles `Z`. -/
def IsUniformOracleCEOpenFamily (U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)) : Prop :=
  ∃ c : ℕ → TauCeti.Oracle.Single.Code, Computable c ∧
    ∀ (e : ℕ) (Z : ℕ → Bool),
      U e Z = ⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle (c e)
          (Encodable.encode σ)).Dom), PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.IsUniformOracleCEOpenFamily`. -/
lemma isUniformOracleCEOpenFamily_def (U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)) :
    IsUniformOracleCEOpenFamily U =
      (∃ c : ℕ → TauCeti.Oracle.Single.Code, Computable c ∧
        ∀ (e : ℕ) (Z : ℕ → Bool),
          U e Z = ⋃ (σ : List Bool)
            (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle (c e)
              (Encodable.encode σ)).Dom), PiNat.wordCylinder σ) := by rfl

@[simp, grind =]
lemma isUniformOracleCEOpenFamily_iff {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)} :
    IsUniformOracleCEOpenFamily U ↔
      ∃ c : ℕ → TauCeti.Oracle.Single.Code, Computable c ∧
        ∀ (e : ℕ) (Z : ℕ → Bool),
          U e Z = ⋃ (σ : List Bool)
            (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle (c e)
              (Encodable.encode σ)).Dom), PiNat.wordCylinder σ := Iff.rfl

/-- Each slice `U e Z` of a uniform oracle-c.e. open family is `Z`-c.e. open. -/
theorem IsUniformOracleCEOpenFamily.isOracleCEOpenSet {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    (hU : IsUniformOracleCEOpenFamily U) (e : ℕ) (Z : ℕ → Bool) :
    IsOracleCEOpenSet Z (U e Z) := by
  obtain ⟨c, -, hEq⟩ := isUniformOracleCEOpenFamily_iff.mp hU
  exact isOracleCEOpenSet_iff_exists_code.mpr ⟨c e, hEq e Z⟩

/-- Each slice `U e Z` of a uniform oracle-c.e. open family is open in `ℕ → Bool`. -/
theorem IsUniformOracleCEOpenFamily.isOpen {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    (hU : IsUniformOracleCEOpenFamily U) (e : ℕ) (Z : ℕ → Bool) : IsOpen (U e Z) :=
  (hU.isOracleCEOpenSet e Z).isOpen

/-- Each slice `U e Z` of a uniform oracle-c.e. open family is measurable in `ℕ → Bool`. -/
theorem IsUniformOracleCEOpenFamily.measurableSet {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)}
    (hU : IsUniformOracleCEOpenFamily U) (e : ℕ) (Z : ℕ → Bool) : MeasurableSet (U e Z) :=
  (hU.isOracleCEOpenSet e Z).measurableSet

/-- Canonical universal enumeration of oracle-c.e. open sets indexed by Gödel numbers `e : ℕ` via
`Denumerable.ofNat TauCeti.Oracle.Single.Code e`. -/
def universalOracleCEOpenFamily (e : ℕ) (Z : ℕ → Bool) : Set (ℕ → Bool) :=
  ⋃ (σ : List Bool)
    (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
      (Denumerable.ofNat TauCeti.Oracle.Single.Code e) (Encodable.encode σ)).Dom),
    PiNat.wordCylinder σ

/-- Definitional characterization of `Computability.universalOracleCEOpenFamily`. -/
lemma universalOracleCEOpenFamily_def (e : ℕ) (Z : ℕ → Bool) :
    universalOracleCEOpenFamily e Z =
      ⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e) (Encodable.encode σ)).Dom),
        PiNat.wordCylinder σ := by rfl

@[simp, grind =]
lemma mem_universalOracleCEOpenFamily_iff {e : ℕ} {Z X : ℕ → Bool} :
    X ∈ universalOracleCEOpenFamily e Z ↔
      ∃ σ : List Bool,
        (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e) (Encodable.encode σ)).Dom ∧
          X ∈ PiNat.wordCylinder σ := by
  simp [universalOracleCEOpenFamily_def]

/-- `Computability.universalOracleCEOpenFamily` is a uniform oracle-c.e. open family. -/
theorem isUniformOracleCEOpenFamily_universalOracleCEOpenFamily :
    IsUniformOracleCEOpenFamily universalOracleCEOpenFamily :=
  isUniformOracleCEOpenFamily_iff.mpr
    ⟨Denumerable.ofNat TauCeti.Oracle.Single.Code, Computable.ofNat _, fun _ _ ↦ by rfl⟩

/-- Evaluating `universalOracleCEOpenFamily` at `Encodable.encode c` recovers the oracle-c.e. open
set enumerated by `c : TauCeti.Oracle.Single.Code` uniformly in `Z`. -/
@[simp, grind =]
theorem universalOracleCEOpenFamily_encode (c : TauCeti.Oracle.Single.Code) (Z : ℕ → Bool) :
    universalOracleCEOpenFamily (Encodable.encode c) Z =
      ⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
          (Encodable.encode σ)).Dom),
        PiNat.wordCylinder σ := by
  simp [universalOracleCEOpenFamily_def]

/-- Every `Z`-c.e. open set `W` occurs as `universalOracleCEOpenFamily e Z` for some `e : ℕ`. -/
theorem exists_universalOracleCEOpenFamily_eq_of_isOracleCEOpenSet {Z : ℕ → Bool}
    {W : Set (ℕ → Bool)} (hW : IsOracleCEOpenSet Z W) :
    ∃ e : ℕ, universalOracleCEOpenFamily e Z = W := by
  obtain ⟨c, hc⟩ := isOracleCEOpenSet_iff_exists_code.mp hW
  exact ⟨Encodable.encode c, (universalOracleCEOpenFamily_encode c Z).trans hc.symm⟩

/-- Every uniform oracle-c.e. open family factors through `universalOracleCEOpenFamily` via a
computable index translation `f : ℕ → ℕ`. -/
theorem IsUniformOracleCEOpenFamily.exists_computable_index
    {U : ℕ → (ℕ → Bool) → Set (ℕ → Bool)} (hU : IsUniformOracleCEOpenFamily U) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ (e : ℕ) (Z : ℕ → Bool), U e Z = universalOracleCEOpenFamily (f e) Z := by
  obtain ⟨c, hc, hEq⟩ := isUniformOracleCEOpenFamily_iff.mp hU
  refine ⟨fun e ↦ Encodable.encode (c e), Computable.encode.comp hc, fun e Z ↦ ?_⟩
  rw [hEq e Z, universalOracleCEOpenFamily_encode]

/-- A sequence `V : ℕ → Set (ℕ → Bool)` of open sets is uniformly c.e. relative to a binary
oracle `Z : ℕ → Bool` if a single relation `R : ℕ × List Bool → Prop` c.e. in
`{(boolSeqSet Z).oracle}` enumerates cylinder generators for every level `V m`. -/
def IsUniformOracleCEOpenSeq (Z : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) : Prop :=
  ∃ R : ℕ × List Bool → Prop, REPredIn {(boolSeqSet Z).oracle} R ∧
    ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.IsUniformOracleCEOpenSeq`. -/
lemma isUniformOracleCEOpenSeq_def (Z : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) :
    IsUniformOracleCEOpenSeq Z V =
      (∃ R : ℕ × List Bool → Prop, REPredIn {(boolSeqSet Z).oracle} R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ) := by rfl

@[simp, grind =]
lemma isUniformOracleCEOpenSeq_iff {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)} :
    IsUniformOracleCEOpenSeq Z V ↔
      ∃ R : ℕ × List Bool → Prop, REPredIn {(boolSeqSet Z).oracle} R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ := Iff.rfl

/-- Every level `V m` of a uniformly `Z`-c.e. open sequence is `Z`-c.e. open. -/
theorem IsUniformOracleCEOpenSeq.isOracleCEOpenSet {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformOracleCEOpenSeq Z V) (m : ℕ) : IsOracleCEOpenSet Z (V m) := by
  obtain ⟨R, hR, hEq⟩ := isUniformOracleCEOpenSeq_iff.mp hV
  exact isOracleCEOpenSet_iff.mpr
    ⟨fun σ ↦ R (m, σ), hR.preimage ((ComputableIn.const m).pair ComputableIn.id), hEq m⟩

/-- Every level `V m` of a uniformly `Z`-c.e. open sequence is open in `ℕ → Bool`. -/
theorem IsUniformOracleCEOpenSeq.isOpen {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformOracleCEOpenSeq Z V) (m : ℕ) : IsOpen (V m) :=
  (hV.isOracleCEOpenSet m).isOpen

/-- Every level `V m` of a uniformly `Z`-c.e. open sequence is measurable in `ℕ → Bool`. -/
theorem IsUniformOracleCEOpenSeq.measurableSet {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformOracleCEOpenSeq Z V) (m : ℕ) : MeasurableSet (V m) :=
  (hV.isOracleCEOpenSet m).measurableSet

/-- Every unrelativized uniformly c.e. open sequence is uniformly `Z`-c.e. open for every `Z`. -/
theorem IsUniformCEOpenSeq.isUniformOracleCEOpenSeq {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeq V) (Z : ℕ → Bool) : IsUniformOracleCEOpenSeq Z V := by
  obtain ⟨R, hR, hEq⟩ := isUniformCEOpenSeq_iff.mp hV
  exact isUniformOracleCEOpenSeq_iff.mpr ⟨R, REPred.rePredIn hR, hEq⟩

/-- At the empty oracle `fun _ ↦ false`, `IsUniformOracleCEOpenSeq` coincides with
`IsUniformCEOpenSeq`. -/
@[grind =]
theorem isUniformOracleCEOpenSeq_false_iff {V : ℕ → Set (ℕ → Bool)} :
    IsUniformOracleCEOpenSeq (fun _ ↦ false) V ↔ IsUniformCEOpenSeq V := by
  rw [isUniformOracleCEOpenSeq_iff, isUniformCEOpenSeq_iff]
  exact exists_congr fun R ↦ and_congr_left fun _ ↦ rePredIn_boolSeqSet_false_iff

/-- Monotonicity of `IsUniformOracleCEOpenSeq` along `TuringReducible` on binary sequence
oracles. -/
theorem IsUniformOracleCEOpenSeq.mono_turingReducible {Z₁ Z₂ : ℕ → Bool}
    {V : ℕ → Set (ℕ → Bool)}
    (hred : TuringReducible (boolSeqSet Z₁).oracle (boolSeqSet Z₂).oracle)
    (hV : IsUniformOracleCEOpenSeq Z₁ V) : IsUniformOracleCEOpenSeq Z₂ V := by
  obtain ⟨R, hR, hEq⟩ := isUniformOracleCEOpenSeq_iff.mp hV
  exact isUniformOracleCEOpenSeq_iff.mpr ⟨R, rePredIn_mono_turingReducible hred hR, hEq⟩

/-- Single-oracle code characterization of `IsUniformOracleCEOpenSeq Z V` via halting on
`Encodable.encode (m, σ)`. -/
theorem isUniformOracleCEOpenSeq_iff_exists_code {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)} :
    IsUniformOracleCEOpenSeq Z V ↔
      ∃ c : TauCeti.Oracle.Single.Code,
        ∀ m : ℕ, V m = ⋃ (σ : List Bool)
          (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
            (Encodable.encode (m, σ))).Dom), PiNat.wordCylinder σ := by
  rw [isUniformOracleCEOpenSeq_iff]
  refine ⟨fun ⟨R, hR, hEq⟩ ↦ ?_, fun ⟨c, hEq⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
    refine ⟨c, fun m ↦ ?_⟩
    rw [hEq m]; ext X; simp [hc (m, _)]
  · exact ⟨_, rePredIn_singleton_iff_exists_code.mpr ⟨c, fun _ ↦ Iff.rfl⟩, hEq⟩

/-- For each fixed binary oracle `Z`, there are only countably many uniformly `Z`-c.e. open
sequences. -/
theorem countable_isUniformOracleCEOpenSeq (Z : ℕ → Bool) :
    {V : ℕ → Set (ℕ → Bool) | IsUniformOracleCEOpenSeq Z V}.Countable := by
  refine (Set.countable_range (fun (c : TauCeti.Oracle.Single.Code) (m : ℕ) ↦
    ⋃ (σ : List Bool)
      (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
        (Encodable.encode (m, σ))).Dom), PiNat.wordCylinder σ)).mono ?_
  rintro V hV
  obtain ⟨c, hc⟩ := isUniformOracleCEOpenSeq_iff_exists_code.mp hV
  exact ⟨c, funext fun m ↦ (hc m).symm⟩

end CEOpenSetsAndFamilies

section OracleMartinLofRandomness

private lemma eq_zero_of_forall_le_two_inv_pow {x : ℝ≥0∞}
    (h : ∀ m : ℕ, x ≤ (2 : ℝ≥0∞)⁻¹ ^ m) : x = 0 := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ m) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' ht h)

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is an oracle Martin-Löf test relative to `Z : ℕ → Bool`
if `V` is uniformly `Z`-c.e. open and `fairCoinMeasure (V m) ≤ 2⁻¹ ^ m` for every `m : ℕ`. -/
def IsOracleMartinLofTest (Z : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) : Prop :=
  IsUniformOracleCEOpenSeq Z V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional equality unfolding `Computability.IsOracleMartinLofTest`. -/
lemma isOracleMartinLofTest_def (Z : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) :
    IsOracleMartinLofTest Z V =
      (IsUniformOracleCEOpenSeq Z V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := by rfl

@[simp, grind =]
lemma isOracleMartinLofTest_iff {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)} :
    IsOracleMartinLofTest Z V ↔
      IsUniformOracleCEOpenSeq Z V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := Iff.rfl

lemma IsOracleMartinLofTest.isUniformOracleCEOpenSeq {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) : IsUniformOracleCEOpenSeq Z V :=
  (isOracleMartinLofTest_iff.mp hV).1

lemma IsOracleMartinLofTest.measure_le {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) (m : ℕ) : fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
  (isOracleMartinLofTest_iff.mp hV).2 m

lemma IsOracleMartinLofTest.isOracleCEOpenSet {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) (m : ℕ) : IsOracleCEOpenSet Z (V m) :=
  hV.isUniformOracleCEOpenSeq.isOracleCEOpenSet m

lemma IsOracleMartinLofTest.isOpen {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) (m : ℕ) : IsOpen (V m) :=
  hV.isUniformOracleCEOpenSeq.isOpen m

lemma IsOracleMartinLofTest.measurableSet {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) (m : ℕ) : MeasurableSet (V m) :=
  hV.isUniformOracleCEOpenSeq.measurableSet m

/-- Every `Z`-Martin-Löf test captures a null set `fairCoinMeasure (⋂ m, V m) = 0`. -/
theorem IsOracleMartinLofTest.measure_iInter_eq_zero {Z : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsOracleMartinLofTest Z V) : fairCoinMeasure (⋂ m : ℕ, V m) = 0 :=
  eq_zero_of_forall_le_two_inv_pow fun m ↦
    (MeasureTheory.measure_mono (Set.iInter_subset V m)).trans (hV.measure_le m)

/-- Every unrelativized Martin-Löf test is a `Z`-Martin-Löf test for every oracle `Z`. -/
theorem IsMartinLofTest.isOracleMartinLofTest {V : ℕ → Set (ℕ → Bool)} (hV : IsMartinLofTest V)
    (Z : ℕ → Bool) : IsOracleMartinLofTest Z V :=
  isOracleMartinLofTest_iff.mpr ⟨hV.isUniformCEOpenSeq.isUniformOracleCEOpenSeq Z, hV.measure_le⟩

/-- At the empty oracle `fun _ ↦ false`, `IsOracleMartinLofTest` coincides with
`IsMartinLofTest`. -/
@[grind =]
theorem isOracleMartinLofTest_false_iff {V : ℕ → Set (ℕ → Bool)} :
    IsOracleMartinLofTest (fun _ ↦ false) V ↔ IsMartinLofTest V := by
  rw [isOracleMartinLofTest_iff, isMartinLofTest_iff, isUniformOracleCEOpenSeq_false_iff]

/-- Monotonicity of `IsOracleMartinLofTest` along `TuringReducible` on binary sequence oracles. -/
theorem IsOracleMartinLofTest.mono_turingReducible {Z₁ Z₂ : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hred : TuringReducible (boolSeqSet Z₁).oracle (boolSeqSet Z₂).oracle)
    (hV : IsOracleMartinLofTest Z₁ V) : IsOracleMartinLofTest Z₂ V :=
  isOracleMartinLofTest_iff.mpr
    ⟨hV.isUniformOracleCEOpenSeq.mono_turingReducible hred, hV.measure_le⟩

/-- For each fixed binary oracle `Z`, the collection of `Z`-Martin-Löf tests is countable. -/
theorem countable_isOracleMartinLofTest (Z : ℕ → Bool) :
    {V : ℕ → Set (ℕ → Bool) | IsOracleMartinLofTest Z V}.Countable :=
  (countable_isUniformOracleCEOpenSeq Z).mono fun _ hV ↦ hV.isUniformOracleCEOpenSeq

/-- An infinite binary sequence `X : ℕ → Bool` is Martin-Löf random relative to `Z : ℕ → Bool`
(`1`-random in `Z`) if `X ∉ ⋂ m, V m` for every `Z`-Martin-Löf test `V`. -/
def IsOracleMartinLofRandom (Z X : ℕ → Bool) : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsOracleMartinLofTest Z V → X ∉ ⋂ m : ℕ, V m

/-- Definitional equality unfolding `Computability.IsOracleMartinLofRandom`. -/
lemma isOracleMartinLofRandom_def (Z X : ℕ → Bool) :
    IsOracleMartinLofRandom Z X =
      (∀ V : ℕ → Set (ℕ → Bool), IsOracleMartinLofTest Z V → X ∉ ⋂ m : ℕ, V m) := by rfl

@[simp, grind =]
lemma isOracleMartinLofRandom_iff {Z X : ℕ → Bool} :
    IsOracleMartinLofRandom Z X ↔
      ∀ V : ℕ → Set (ℕ → Bool), IsOracleMartinLofTest Z V → X ∉ ⋂ m : ℕ, V m := Iff.rfl

/-- `X` fails to be `Z`-Martin-Löf random iff some `Z`-Martin-Löf test `V` captures `X`. -/
theorem not_isOracleMartinLofRandom_iff {Z X : ℕ → Bool} :
    ¬ IsOracleMartinLofRandom Z X ↔
      ∃ V : ℕ → Set (ℕ → Bool), IsOracleMartinLofTest Z V ∧ X ∈ ⋂ m : ℕ, V m := by
  rw [isOracleMartinLofRandom_iff]; push Not; rfl

/-- Every `Z`-Martin-Löf random sequence is unrelativized Martin-Löf random. -/
theorem IsOracleMartinLofRandom.isMartinLofRandom {Z X : ℕ → Bool}
    (hX : IsOracleMartinLofRandom Z X) : IsMartinLofRandom X :=
  isMartinLofRandom_iff.mpr fun V hV ↦
    isOracleMartinLofRandom_iff.mp hX V (hV.isOracleMartinLofTest Z)

/-- Relative to `fun _ ↦ false`, `IsOracleMartinLofRandom` coincides with `IsMartinLofRandom`. -/
@[grind =]
theorem isOracleMartinLofRandom_false_iff {X : ℕ → Bool} :
    IsOracleMartinLofRandom (fun _ ↦ false) X ↔ IsMartinLofRandom X := by
  simp only [isOracleMartinLofRandom_iff, isMartinLofRandom_iff, isOracleMartinLofTest_false_iff]

/-- Anti-monotonicity of relativized Martin-Löf randomness under `TuringReducible`: if
`Z₁ ≤ᵀ Z₂` and `X` is `Z₂`-Martin-Löf random, then `X` is `Z₁`-Martin-Löf random. -/
theorem IsOracleMartinLofRandom.mono_turingReducible {Z₁ Z₂ X : ℕ → Bool}
    (hred : TuringReducible (boolSeqSet Z₁).oracle (boolSeqSet Z₂).oracle)
    (hX : IsOracleMartinLofRandom Z₂ X) : IsOracleMartinLofRandom Z₁ X :=
  isOracleMartinLofRandom_iff.mpr fun V hV ↦
    isOracleMartinLofRandom_iff.mp hX V (hV.mono_turingReducible hred)

private lemma isOracleMartinLofTest_prefixWord {Z X : ℕ → Bool}
    (hX : ComputableIn {(boolSeqSet Z).oracle} X) :
    IsOracleMartinLofTest Z (fun m : ℕ ↦ PiNat.wordCylinder (prefixWord X m)) := by
  have hdec : ComputableIn {(boolSeqSet Z).oracle}
      (fun p : ℕ × List Bool ↦ decide (p.2 = prefixWord X p.1)) :=
    Primrec.eq.decide.computableIn.comp
      (ComputableIn.snd.pair ((computableIn_prefixWord hX).comp ComputableIn.fst))
  have hcp : ComputablePredIn {(boolSeqSet Z).oracle}
      (fun p : ℕ × List Bool ↦ p.2 = prefixWord X p.1) :=
    computablePredIn_iff.mpr ⟨_, hdec, fun _ ↦ decide_eq_true_iff.symm⟩
  refine isOracleMartinLofTest_iff.mpr
    ⟨isUniformOracleCEOpenSeq_iff.mpr ⟨_, hcp.rePredIn, fun m ↦ ?_⟩, fun m ↦ by simp⟩
  ext Y; simp [mem_wordCylinder_iff_prefixWord]

/-- No binary sequence `X` computable in `{(boolSeqSet Z).oracle}` is `Z`-Martin-Löf random. -/
theorem not_isOracleMartinLofRandom_of_computableIn {Z X : ℕ → Bool}
    (hX : ComputableIn {(boolSeqSet Z).oracle} X) : ¬ IsOracleMartinLofRandom Z X :=
  not_isOracleMartinLofRandom_iff.mpr
    ⟨fun m ↦ PiNat.wordCylinder (prefixWord X m), isOracleMartinLofTest_prefixWord hX, by simp⟩

/-- If `(boolSeqSet X).oracle ≤ᵀ (boolSeqSet Z).oracle`, then `X` is not `Z`-Martin-Löf random. -/
theorem not_isOracleMartinLofRandom_of_turingReducible {Z X : ℕ → Bool}
    (h : TuringReducible (boolSeqSet X).oracle (boolSeqSet Z).oracle) :
    ¬ IsOracleMartinLofRandom Z X :=
  not_isOracleMartinLofRandom_of_computableIn (turingReducible_boolSeqSet_iff_computableIn.mp h)

/-- No binary sequence `X : ℕ → Bool` is Martin-Löf random relative to itself. -/
theorem not_isOracleMartinLofRandom_self (X : ℕ → Bool) : ¬ IsOracleMartinLofRandom X X :=
  not_isOracleMartinLofRandom_of_turingReducible .rfl

private lemma setOf_not_isOracleMartinLofRandom_eq (Z : ℕ → Bool) :
    {X : ℕ → Bool | ¬ IsOracleMartinLofRandom Z X} =
      ⋃ V ∈ {V : ℕ → Set (ℕ → Bool) | IsOracleMartinLofTest Z V}, ⋂ m : ℕ, V m := by
  ext X; simp only [Set.mem_ofPred_eq, not_isOracleMartinLofRandom_iff, Set.mem_iUnion, exists_prop]

private lemma compl_setOf_isOracleMartinLofRandom (Z : ℕ → Bool) :
    {X : ℕ → Bool | IsOracleMartinLofRandom Z X}ᶜ =
      {X : ℕ → Bool | ¬ IsOracleMartinLofRandom Z X} := by
  ext X; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- For every oracle `Z`, `{X | ¬ IsOracleMartinLofRandom Z X}` is Borel measurable. -/
theorem measurableSet_not_isOracleMartinLofRandom (Z : ℕ → Bool) :
    MeasurableSet {X : ℕ → Bool | ¬ IsOracleMartinLofRandom Z X} := by
  rw [setOf_not_isOracleMartinLofRandom_eq Z]
  exact MeasurableSet.biUnion (countable_isOracleMartinLofTest Z) fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- For every oracle `Z`, `{X | IsOracleMartinLofRandom Z X}` is Borel measurable. -/
theorem measurableSet_isOracleMartinLofRandom (Z : ℕ → Bool) :
    MeasurableSet {X : ℕ → Bool | IsOracleMartinLofRandom Z X} := by
  rw [← compl_compl {X : ℕ → Bool | IsOracleMartinLofRandom Z X},
    compl_setOf_isOracleMartinLofRandom Z]
  exact (measurableSet_not_isOracleMartinLofRandom Z).compl

/-- For every oracle `Z`, the set of non-`Z`-Martin-Löf-random sequences has fair-coin measure
`0`. -/
theorem fairCoinMeasure_not_isOracleMartinLofRandom (Z : ℕ → Bool) :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsOracleMartinLofRandom Z X} = 0 := by
  rw [setOf_not_isOracleMartinLofRandom_eq Z,
    MeasureTheory.measure_biUnion_null_iff (countable_isOracleMartinLofTest Z)]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- For every fixed binary oracle `Z`, `fairCoinMeasure`-almost every `X : ℕ → Bool` is
`Z`-Martin-Löf random. -/
theorem ae_isOracleMartinLofRandom (Z : ℕ → Bool) :
    ∀ᵐ X ∂fairCoinMeasure, IsOracleMartinLofRandom Z X :=
  MeasureTheory.mem_ae_iff.mpr
    ((compl_setOf_isOracleMartinLofRandom Z).symm ▸ fairCoinMeasure_not_isOracleMartinLofRandom Z)

/-- For every oracle `Z`, `{X | IsOracleMartinLofRandom Z X}` has fair-coin measure `1`. -/
theorem fairCoinMeasure_isOracleMartinLofRandom (Z : ℕ → Bool) :
    fairCoinMeasure {X : ℕ → Bool | IsOracleMartinLofRandom Z X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_isOracleMartinLofRandom Z)).mp
    ((compl_setOf_isOracleMartinLofRandom Z).symm ▸ fairCoinMeasure_not_isOracleMartinLofRandom Z)

/-- Existence witness: for every binary oracle `Z : ℕ → Bool`, there exists a `Z`-Martin-Löf
random sequence `X : ℕ → Bool`. -/
theorem exists_isOracleMartinLofRandom (Z : ℕ → Bool) :
    ∃ X : ℕ → Bool, IsOracleMartinLofRandom Z X :=
  (ae_isOracleMartinLofRandom Z).exists

end OracleMartinLofRandomness

section UniversalOracleMartinLofTest

private lemma tsum_two_inv_pow_eq_two : (∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    apply ENNReal.sub_eq_of_eq_add (by norm_num)
    rw [ENNReal.inv_two_add_inv_two]
  rw [hsub, inv_inv]

private def boolListAnswers (ζ : List Bool) : List ℕ :=
  ζ.map (fun b ↦ bif b then 1 else 0)

private lemma primrec_boolListAnswers : Primrec boolListAnswers :=
  Primrec.list_map Primrec.id (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0))

private lemma eqOn_boolListAnswers_prefixWord (Z : ℕ → Bool) (N : ℕ) :
    Set.EqOn (fun z ↦ (boolListAnswers (prefixWord Z N))[z]?)
      (TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z)) (Set.Iio N) := by
  intro z hz
  rw [Set.mem_Iio] at hz
  have hlt' : z < (prefixWord Z N).length := by simpa [length_prefixWord] using hz
  have hlt : z < (boolListAnswers (prefixWord Z N)).length := by simpa [boolListAnswers] using hlt'
  dsimp only
  rw [List.getElem?_eq_getElem hlt, TauCeti.Oracle.Single.Code.setAnswers_apply]
  have hget : (boolListAnswers (prefixWord Z N))[z]'hlt = bif Z z then 1 else 0 := by
    simp [boolListAnswers, getElem_prefixWord Z N z hlt']
  rw [hget]
  cases hZ : Z z <;> simp [hZ]

private lemma evaln_boolListAnswers_prefixWord_eq (Z : ℕ → Bool) {N k : ℕ} (hk : k ≤ N)
    (c : TauCeti.Oracle.Single.Code) (n : ℕ) :
    TauCeti.Oracle.Single.Code.evaln (fun z ↦ (boolListAnswers (prefixWord Z N))[z]?) k c n =
      TauCeti.Oracle.Single.Code.evaln
        (TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z)) k c n := by
  have heq := eqOn_boolListAnswers_prefixWord Z N
  refine Option.ext fun d ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have huse : Set.Iio d.use ⊆ Set.Iio N :=
      fun _ hz ↦ lt_of_lt_of_le hz ((TauCeti.Oracle.Single.Code.evaln_use_le hd).trans hk)
    exact TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd (heq.mono huse)
  · have huse : Set.Iio d.use ⊆ Set.Iio N :=
      fun _ hz ↦ lt_of_lt_of_le hz ((TauCeti.Oracle.Single.Code.evaln_use_le hd).trans hk)
    exact TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd (heq.symm.mono huse)

private def oracleTrimmedStageListAux (ζ : List Bool) (e r : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := oracleTrimmedStageListAux ζ e r s
    let σ := stageProg s
    if (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (boolListAnswers ζ)[z]?) s.unpair.1
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
          (Encodable.encode (r, σ))).isSome = true ∧
        finCylinderMeasureLeTwoPowInv (acc ++ [σ]) r = true then
      acc ++ [σ]
    else
      acc

private lemma oracleTrimmedStageListAux_succ (ζ : List Bool) (e r s : ℕ) :
    oracleTrimmedStageListAux ζ e r (s + 1) =
      if (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (boolListAnswers ζ)[z]?) s.unpair.1
            (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
            (Encodable.encode (r, stageProg s))).isSome = true ∧
          finCylinderMeasureLeTwoPowInv
            (oracleTrimmedStageListAux ζ e r s ++ [stageProg s]) r = true then
        oracleTrimmedStageListAux ζ e r s ++ [stageProg s]
      else
        oracleTrimmedStageListAux ζ e r s := rfl

private lemma primrec_oracleTrimmedStageListAux :
    Primrec (fun a : (List Bool × ℕ × ℕ) × ℕ ↦
      oracleTrimmedStageListAux a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hζ : Primrec (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      boolListAnswers q.1.1) :=
    primrec_boolListAnswers.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      Denumerable.ofNat TauCeti.Oracle.Single.Code q.1.2.1) :=
    (Primrec.ofNat TauCeti.Oracle.Single.Code).comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hr : Primrec (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦ q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hσ := primrec_stageProg.comp hs
  have hcand := Primrec.list_append.comp hacc (Primrec.list_cons.comp hσ (Primrec.const []))
  have heval : PrimrecPred (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (boolListAnswers q.1.1)[z]?) q.2.1.unpair.1
        (Denumerable.ofNat TauCeti.Oracle.Single.Code q.1.2.1)
        (Encodable.encode (q.1.2.2, stageProg q.2.1))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp
      (TauCeti.Oracle.Single.Code.primrec_evaln_list.comp
        (hζ.pair ((Primrec.fst.comp (Primrec.unpair.comp hs)).pair
          (he.pair (Primrec.encode.comp (hr.pair hσ))))))) (Primrec.const true)
  have hmeas : PrimrecPred (fun q : (List Bool × ℕ × ℕ) × (ℕ × List (List Bool)) ↦
      finCylinderMeasureLeTwoPowInv (q.2.2 ++ [stageProg q.2.1]) q.1.2.2 = true) :=
    Primrec.eq.comp (primrec_finCylinderMeasureLeTwoPowInv.comp hcand hr) (Primrec.const true)
  have hrec : Primrec₂ (fun (p : List Bool × ℕ × ℕ) (s : ℕ) ↦
      oracleTrimmedStageListAux p.1 p.2.1 p.2.2 s) := by
    refine (Primrec.nat_rec (Primrec.const [])
      (Primrec.ite (heval.and hmeas) hcand hacc).to₂).of_eq fun p s ↦ ?_
    induction s with
    | zero => rfl
    | succ s ih => rw [oracleTrimmedStageListAux_succ, ← ih]
  exact hrec

/-- Stage-`s` oracle-computable list of candidate cylinder prefixes enumerated by single-oracle
code index `e` at dyadic level `r` against `Z : ℕ → Bool`, appending `stageProg t` at step `t < s`
iff single-oracle code `e` halts against `setAnswers (boolSeqSet Z)` on `encode (r, stageProg t)`
within `t.unpair.1` fuel and the resulting cylinder union has fair-coin measure at most
`2⁻¹ ^ r`. -/
noncomputable def oracleTrimmedStageList (Z : ℕ → Bool) (e r : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := oracleTrimmedStageList Z e r s
    let σ := stageProg s
    if (TauCeti.Oracle.Single.Code.evaln
          (TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z))
          s.unpair.1
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
          (Encodable.encode (r, σ))).isSome = true ∧
        finCylinderMeasureLeTwoPowInv (acc ++ [σ]) r = true then
      acc ++ [σ]
    else
      acc

/-- At stage `0`, `Computability.oracleTrimmedStageList Z e r 0` is `[]`. -/
@[simp, grind =]
lemma oracleTrimmedStageList_zero (Z : ℕ → Bool) (e r : ℕ) :
    oracleTrimmedStageList Z e r 0 = [] := by rfl

/-- Single-stage transition equation for `Computability.oracleTrimmedStageList`. -/
lemma oracleTrimmedStageList_succ (Z : ℕ → Bool) (e r s : ℕ) :
    oracleTrimmedStageList Z e r (s + 1) =
      if (TauCeti.Oracle.Single.Code.evaln
            (TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z))
            s.unpair.1
            (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
            (Encodable.encode (r, stageProg s))).isSome = true ∧
          finCylinderMeasureLeTwoPowInv
            (oracleTrimmedStageList Z e r s ++ [stageProg s]) r = true then
        oracleTrimmedStageList Z e r s ++ [stageProg s]
      else
        oracleTrimmedStageList Z e r s := by rfl

private lemma oracleTrimmedStageListAux_prefixWord_eq (Z : ℕ → Bool) (e r : ℕ) {s N : ℕ}
    (hs : s ≤ N) :
    oracleTrimmedStageListAux (prefixWord Z N) e r s = oracleTrimmedStageList Z e r s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hsN : s ≤ N := Nat.le_of_succ_le hs
    have hkN : s.unpair.1 ≤ N := (Nat.unpair_left_le s).trans hsN
    rw [oracleTrimmedStageListAux_succ, oracleTrimmedStageList_succ, ih hsN,
      evaln_boolListAnswers_prefixWord_eq Z hkN]

/-- `oracleTrimmedStageList Z` is computable in `{(boolSeqSet Z).oracle}` jointly in
`((e, r), s)`. -/
theorem computableIn_oracleTrimmedStageList (Z : ℕ → Bool) :
    ComputableIn {(boolSeqSet Z).oracle}
      (fun a : (ℕ × ℕ) × ℕ ↦ oracleTrimmedStageList Z a.1.1 a.1.2 a.2) := by
  have hpref : ComputableIn {(boolSeqSet Z).oracle}
      (fun a : (ℕ × ℕ) × ℕ ↦ prefixWord Z a.2) :=
    (computableIn_prefixWord (computableIn_self_boolSeqSet Z)).comp ComputableIn.snd
  have harg : ComputableIn {(boolSeqSet Z).oracle}
      (fun a : (ℕ × ℕ) × ℕ ↦ ((prefixWord Z a.2, a.1.1, a.1.2), a.2)) :=
    (hpref.pair ComputableIn.fst).pair ComputableIn.snd
  exact (primrec_oracleTrimmedStageListAux.computableIn.comp harg).of_eq fun ⟨⟨e, r⟩, s⟩ ↦
    Part.some_inj.mpr (oracleTrimmedStageListAux_prefixWord_eq Z e r le_rfl)

/-- Stage monotonicity: if `s₁ ≤ s₂`, then `oracleTrimmedStageList Z e r s₁` is a prefix of
`oracleTrimmedStageList Z e r s₂`. -/
theorem isPrefix_oracleTrimmedStageList_of_le {Z : ℕ → Bool} {e r s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    oracleTrimmedStageList Z e r s₁ <+: oracleTrimmedStageList Z e r s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step m _ ih =>
    rw [oracleTrimmedStageList_succ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

/-- Membership monotonicity of `Computability.oracleTrimmedStageList` in the stage `s`. -/
theorem mem_oracleTrimmedStageList_of_le {Z : ℕ → Bool} {e r s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    {σ : List Bool} (hσ : σ ∈ oracleTrimmedStageList Z e r s₁) :
    σ ∈ oracleTrimmedStageList Z e r s₂ :=
  (isPrefix_oracleTrimmedStageList_of_le h).subset hσ

/-- Soundness of `oracleTrimmedStageList`: every `σ ∈ oracleTrimmedStageList Z e r s` belongs to
the halting domain of single-oracle code `e` against `(boolSeqSet Z).oracle` at `(r, σ)`. -/
theorem dom_of_mem_oracleTrimmedStageList {Z : ℕ → Bool} {e r s : ℕ} {σ : List Bool}
    (hσ : σ ∈ oracleTrimmedStageList Z e r s) :
    (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
      (Denumerable.ofNat TauCeti.Oracle.Single.Code e) (Encodable.encode (r, σ))).Dom := by
  induction s with
  | zero => simp at hσ
  | succ s ih =>
    rw [oracleTrimmedStageList_succ] at hσ
    split_ifs at hσ with hc
    · rcases List.mem_append.mp hσ with hmem | hmem
      · exact ih hmem
      · rw [List.mem_singleton] at hmem; subst hmem
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hc.1
        refine Part.dom_iff_mem.mpr ⟨d.output, TauCeti.Oracle.Single.Code.evaln_sound hd ?_⟩
        intro z _ y hy
        rw [TauCeti.Oracle.Single.Code.setAnswers_apply, Option.some.injEq] at hy
        simp [hy]
    · exact ih hσ

/-- Every finite stage `oracleTrimmedStageList Z e r s` generates a cylinder union of fair-coin
measure at most `2⁻¹ ^ r`. -/
theorem fairCoinMeasure_biUnion_oracleTrimmedStageList_le (Z : ℕ → Bool) (e r s : ℕ) :
    fairCoinMeasure (⋃ σ ∈ oracleTrimmedStageList Z e r s, PiNat.wordCylinder σ) ≤
      (2 : ℝ≥0∞)⁻¹ ^ r := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [oracleTrimmedStageList_succ]
    split_ifs with hc
    · exact finCylinderMeasureLeTwoPowInv_eq_true_iff.mp hc.2
    · exact ih

/-- Limit open set `⋃ s, ⋃ σ ∈ oracleTrimmedStageList Z e r s, PiNat.wordCylinder σ` for
single-oracle code index `e` against `Z : ℕ → Bool` at dyadic level `r`. -/
def oracleTrimmedOpenSet (Z : ℕ → Bool) (e r : ℕ) : Set (ℕ → Bool) :=
  ⋃ s : ℕ, ⋃ σ ∈ oracleTrimmedStageList Z e r s, PiNat.wordCylinder σ

/-- Definitional characterization of `Computability.oracleTrimmedOpenSet`. -/
lemma oracleTrimmedOpenSet_def (Z : ℕ → Bool) (e r : ℕ) :
    oracleTrimmedOpenSet Z e r =
      ⋃ s : ℕ, ⋃ σ ∈ oracleTrimmedStageList Z e r s, PiNat.wordCylinder σ := by rfl

@[simp, grind =]
lemma mem_oracleTrimmedOpenSet_iff {Z : ℕ → Bool} {e r : ℕ} {X : ℕ → Bool} :
    X ∈ oracleTrimmedOpenSet Z e r ↔
      ∃ (s : ℕ) (σ : List Bool),
        σ ∈ oracleTrimmedStageList Z e r s ∧ X ∈ PiNat.wordCylinder σ := by
  simp [oracleTrimmedOpenSet_def]

/-- Every `oracleTrimmedOpenSet Z e r` is `Z`-c.e. open. -/
theorem isOracleCEOpenSet_oracleTrimmedOpenSet (Z : ℕ → Bool) (e r : ℕ) :
    IsOracleCEOpenSet Z (oracleTrimmedOpenSet Z e r) := by
  have hmemPrim : PrimrecPred
      (fun q : List Bool × (List Bool × ℕ × ℕ) × ℕ ↦
        q.1 ∈ oracleTrimmedStageListAux q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp
      (primrec_oracleTrimmedStageListAux.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ by simp
  have hpref : ComputableIn {(boolSeqSet Z).oracle}
      (fun p : List Bool × ℕ ↦ prefixWord Z p.2) :=
    (computableIn_prefixWord (computableIn_self_boolSeqSet Z)).comp ComputableIn.snd
  have harg : ComputableIn {(boolSeqSet Z).oracle}
      (fun p : List Bool × ℕ ↦ (p.1, (prefixWord Z p.2, e, r), p.2)) :=
    ComputableIn.fst.pair ((hpref.pair (ComputableIn.const (e, r))).pair ComputableIn.snd)
  have hcp : ComputablePredIn {(boolSeqSet Z).oracle}
      (fun p : List Bool × ℕ ↦ p.1 ∈ oracleTrimmedStageList Z e r p.2) :=
    ((ComputablePred.computablePredIn hmemPrim.computablePred).preimage harg).of_eq fun ⟨σ, s⟩ ↦ by
      simp [oracleTrimmedStageListAux_prefixWord_eq Z e r le_rfl]
  refine isOracleCEOpenSet_iff.mpr ⟨_, hcp.rePredIn_exists_nat, ?_⟩
  ext X; simp only [oracleTrimmedOpenSet_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨s, σ, hs, hX⟩ ↦ ⟨σ, ⟨s, hs⟩, hX⟩, fun ⟨σ, ⟨s, hs⟩, hX⟩ ↦ ⟨s, σ, hs, hX⟩⟩

/-- Monotone continuity of `fairCoinMeasure` gives
`fairCoinMeasure (oracleTrimmedOpenSet Z e r) ≤ 2⁻¹ ^ r` for all `Z`, `e`, and `r`. -/
theorem fairCoinMeasure_oracleTrimmedOpenSet_le (Z : ℕ → Bool) (e r : ℕ) :
    fairCoinMeasure (oracleTrimmedOpenSet Z e r) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
  have hmono : Monotone
      (fun s : ℕ ↦ ⋃ σ ∈ oracleTrimmedStageList Z e r s, PiNat.wordCylinder σ) := by
    intro s₁ s₂ hle X hX
    rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, mem_oracleTrimmedStageList_of_le hle hσ, hXσ⟩
  rw [oracleTrimmedOpenSet_def, hmono.measure_iUnion]
  exact iSup_le (fairCoinMeasure_biUnion_oracleTrimmedStageList_le Z e r)

/-- Whenever the untrimmed `Z`-c.e. open set enumerated by single-oracle index `e` at level `r`
has fair-coin measure at most `2⁻¹ ^ r`, stage trimming rejects no enumerated word and
`oracleTrimmedOpenSet Z e r` coincides with the untrimmed open set. -/
theorem oracleTrimmedOpenSet_eq_of_measure_le {Z : ℕ → Bool} {e r : ℕ}
    (h : fairCoinMeasure
      (⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
          (Encodable.encode (r, σ))).Dom),
        PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ r) :
    oracleTrimmedOpenSet Z e r =
      ⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
          (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
          (Encodable.encode (r, σ))).Dom),
        PiNat.wordCylinder σ := by
  let W := ⋃ (σ : List Bool)
    (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle
      (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
      (Encodable.encode (r, σ))).Dom),
    PiNat.wordCylinder σ
  refine Set.Subset.antisymm ?_ fun X hX ↦ ?_
  · intro X hX
    rcases mem_oracleTrimmedOpenSet_iff.mp hX with ⟨_, σ, hσ, hXσ⟩
    exact Set.mem_iUnion₂.mpr ⟨σ, dom_of_mem_oracleTrimmedStageList hσ, hXσ⟩
  · rcases Set.mem_iUnion₂.mp hX with ⟨σ, hdom, hXσ⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    have hans : ∀ z w, w ∈ (boolSeqSet Z).oracle z →
        TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z) z = some w := by
      intro z w hw; simp at hw; simp [hw]
    obtain ⟨k, d, hd, -⟩ :=
      TauCeti.Oracle.Single.Code.exists_evaln_eq_some_of_mem_eval hans hy
    let s := Nat.pair k (Encodable.encode σ)
    have hstage : stageProg s = σ := stageProg_pair_encode k σ
    have heval : (TauCeti.Oracle.Single.Code.evaln
        (TauCeti.Oracle.Single.Code.setAnswers (boolSeqSet Z))
        s.unpair.1
        (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
        (Encodable.encode (r, stageProg s))).isSome = true := by
      rw [hstage, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨d, hd⟩
    have hsub : (⋃ τ ∈ oracleTrimmedStageList Z e r s ++ [stageProg s],
        PiNat.wordCylinder τ) ⊆ W := by
      intro Y hY
      rcases Set.mem_iUnion₂.mp hY with ⟨τ, hτ, hYτ⟩
      rcases List.mem_append.mp hτ with hτs | hτeq
      · exact Set.mem_iUnion₂.mpr ⟨τ, dom_of_mem_oracleTrimmedStageList hτs, hYτ⟩
      · rw [List.mem_singleton, hstage] at hτeq; rcases hτeq with rfl
        exact Set.mem_iUnion₂.mpr ⟨τ, hdom, hYτ⟩
    have hbound : finCylinderMeasureLeTwoPowInv
        (oracleTrimmedStageList Z e r s ++ [stageProg s]) r = true :=
      finCylinderMeasureLeTwoPowInv_eq_true_iff.mpr ((MeasureTheory.measure_mono hsub).trans h)
    have hmem_succ : σ ∈ oracleTrimmedStageList Z e r (s + 1) := by
      rw [oracleTrimmedStageList_succ]
      split_ifs with hc
      · rw [hstage]; exact List.mem_append_right _ (List.mem_singleton_self σ)
      · exact False.elim (hc ⟨heval, hbound⟩)
    exact mem_oracleTrimmedOpenSet_iff.mpr ⟨s + 1, σ, hmem_succ, hXσ⟩

/-- Relativized universal Martin-Löf test `U_m^Z = ⋃ e : ℕ, oracleTrimmedOpenSet Z e (m + e + 1)`
on `ℕ → Bool` relative to `Z : ℕ → Bool`. -/
def universalOracleMLTest (Z : ℕ → Bool) (m : ℕ) : Set (ℕ → Bool) :=
  ⋃ e : ℕ, oracleTrimmedOpenSet Z e (m + e + 1)

/-- Definitional characterization of `Computability.universalOracleMLTest`. -/
lemma universalOracleMLTest_def (Z : ℕ → Bool) (m : ℕ) :
    universalOracleMLTest Z m = ⋃ e : ℕ, oracleTrimmedOpenSet Z e (m + e + 1) := by rfl

@[simp, grind =]
lemma mem_universalOracleMLTest_iff {Z : ℕ → Bool} {m : ℕ} {X : ℕ → Bool} :
    X ∈ universalOracleMLTest Z m ↔ ∃ e : ℕ, X ∈ oracleTrimmedOpenSet Z e (m + e + 1) :=
  Set.mem_iUnion

/-- Inclusion of each index-`e` trimmed open set `oracleTrimmedOpenSet Z e (m + e + 1)` into
`universalOracleMLTest Z m`. -/
theorem oracleTrimmedOpenSet_subset_universalOracleMLTest (Z : ℕ → Bool) (m e : ℕ) :
    oracleTrimmedOpenSet Z e (m + e + 1) ⊆ universalOracleMLTest Z m := by
  rw [universalOracleMLTest_def]
  exact Set.subset_iUnion (fun e' ↦ oracleTrimmedOpenSet Z e' (m + e' + 1)) e

/-- Uniform code-level inclusion into `universalOracleMLTest Z m`: for any single-oracle code `c`,
whenever its level-`(m + encode c + 1)` cylinder union relative to `Z` has fair-coin measure at
most `2⁻¹ ^ (m + encode c + 1)`, that open set is contained in `universalOracleMLTest Z m`. -/
theorem subset_universalOracleMLTest_of_code_measure_le (c : TauCeti.Oracle.Single.Code)
    (Z : ℕ → Bool) (m : ℕ)
    (h : fairCoinMeasure
      (⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
          (Encodable.encode (m + Encodable.encode c + 1, σ))).Dom),
        PiNat.wordCylinder σ) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + Encodable.encode c + 1)) :
    (⋃ (σ : List Bool)
      (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
        (Encodable.encode (m + Encodable.encode c + 1, σ))).Dom),
      PiNat.wordCylinder σ) ⊆ universalOracleMLTest Z m := by
  let e := Encodable.encode c
  have hce : Denumerable.ofNat TauCeti.Oracle.Single.Code e = c := Denumerable.ofNat_encode c
  have htrim : oracleTrimmedOpenSet Z e (m + e + 1) =
      ⋃ (σ : List Bool)
        (_ : (TauCeti.Oracle.Single.Code.eval (boolSeqSet Z).oracle c
          (Encodable.encode (m + e + 1, σ))).Dom),
        PiNat.wordCylinder σ := by
    simpa [hce] using oracleTrimmedOpenSet_eq_of_measure_le (Z := Z) (e := e) (r := m + e + 1)
      (by simpa [hce] using h)
  exact htrim ▸ oracleTrimmedOpenSet_subset_universalOracleMLTest Z m e

/-- For every binary oracle `Z : ℕ → Bool`, `universalOracleMLTest Z` is a `Z`-Martin-Löf test. -/
theorem isOracleMartinLofTest_universalOracleMLTest (Z : ℕ → Bool) :
    IsOracleMartinLofTest Z (universalOracleMLTest Z) := by
  refine isOracleMartinLofTest_iff.mpr ⟨?_, fun m ↦ ?_⟩
  · have hmemPrim : PrimrecPred
        (fun q : List Bool × (List Bool × ℕ × ℕ) × ℕ ↦
          q.1 ∈ oracleTrimmedStageListAux q.2.1.1 q.2.1.2.1 q.2.1.2.2 q.2.2) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp
        (primrec_oracleTrimmedStageListAux.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ by simp
    have he : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hs : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hr : Primrec (fun x : (ℕ × List Bool) × ℕ ↦ x.1.1 + x.2.unpair.1 + 1) :=
      Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) he)
    have hpref : ComputableIn {(boolSeqSet Z).oracle}
        (fun x : (ℕ × List Bool) × ℕ ↦ prefixWord Z x.2.unpair.2) :=
      (computableIn_prefixWord (computableIn_self_boolSeqSet Z)).comp hs.computableIn
    have harg : ComputableIn {(boolSeqSet Z).oracle}
        (fun x : (ℕ × List Bool) × ℕ ↦
          (x.1.2, (prefixWord Z x.2.unpair.2, x.2.unpair.1, x.1.1 + x.2.unpair.1 + 1),
            x.2.unpair.2)) :=
      ((Primrec.snd.comp Primrec.fst).computableIn).pair
        ((hpref.pair (he.pair hr).computableIn).pair hs.computableIn)
    have hcp : ComputablePredIn {(boolSeqSet Z).oracle}
        (fun x : (ℕ × List Bool) × ℕ ↦
          x.1.2 ∈ oracleTrimmedStageList Z x.2.unpair.1 (x.1.1 + x.2.unpair.1 + 1)
            x.2.unpair.2) :=
      ((ComputablePred.computablePredIn hmemPrim.computablePred).preimage harg).of_eq
        fun ⟨⟨m, σ⟩, n⟩ ↦ by
          simp [oracleTrimmedStageListAux_prefixWord_eq Z n.unpair.1 (m + n.unpair.1 + 1) le_rfl]
    refine isUniformOracleCEOpenSeq_iff.mpr ⟨_, hcp.rePredIn_exists_nat, fun m ↦ ?_⟩
    ext X
    simp only [universalOracleMLTest_def, oracleTrimmedOpenSet_def, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨e, s, σ, hσ, hX⟩ ↦ ⟨σ, ⟨Nat.pair e s, by simpa using hσ⟩, hX⟩,
      fun ⟨σ, ⟨n, hn⟩, hX⟩ ↦ ⟨n.unpair.1, n.unpair.2, σ, hn, hX⟩⟩
  · rw [universalOracleMLTest_def]
    calc fairCoinMeasure (⋃ e : ℕ, oracleTrimmedOpenSet Z e (m + e + 1))
        ≤ ∑' e : ℕ, fairCoinMeasure (oracleTrimmedOpenSet Z e (m + e + 1)) :=
          MeasureTheory.measure_iUnion_le (fun e ↦ oracleTrimmedOpenSet Z e (m + e + 1))
      _ ≤ ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + e + 1) :=
          tsum_le_tsum fun e ↦ fairCoinMeasure_oracleTrimmedOpenSet_le Z e (m + e + 1)
      _ = ((2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹) * ∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e := by
          rw [← ENNReal.tsum_mul_left]; congr 1; ext e
          rw [pow_add, pow_add, pow_one, mul_right_comm]
      _ = ((2 : ℝ≥0∞)⁻¹ ^ m * (2 : ℝ≥0∞)⁻¹) * 2 := by rw [tsum_two_inv_pow_eq_two]
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
          rw [mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Additive-shift domination: for every `Z`-Martin-Löf test `V`, there exists `k : ℕ` with
`V (m + k) ⊆ universalOracleMLTest Z m` for all `m : ℕ`. -/
theorem subset_universalOracleMLTest_of_isOracleMartinLofTest {Z : ℕ → Bool}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsOracleMartinLofTest Z V) :
    ∃ k : ℕ, ∀ m : ℕ, V (m + k) ⊆ universalOracleMLTest Z m := by
  obtain ⟨c, hc⟩ := isUniformOracleCEOpenSeq_iff_exists_code.mp hV.isUniformOracleCEOpenSeq
  refine ⟨Encodable.encode c + 1, fun m ↦ ?_⟩
  have hadd : m + (Encodable.encode c + 1) = m + Encodable.encode c + 1 := by omega
  rw [hadd, hc (m + Encodable.encode c + 1)]
  exact subset_universalOracleMLTest_of_code_measure_le c Z m
    (hc (m + Encodable.encode c + 1) ▸ hV.measure_le (m + Encodable.encode c + 1))

/-- For every `Z`-Martin-Löf test `V`, `(⋂ m, V m) ⊆ ⋂ m, universalOracleMLTest Z m`. -/
theorem iInter_subset_iInter_universalOracleMLTest_of_isOracleMartinLofTest {Z : ℕ → Bool}
    {V : ℕ → Set (ℕ → Bool)} (hV : IsOracleMartinLofTest Z V) :
    (⋂ m : ℕ, V m) ⊆ ⋂ m : ℕ, universalOracleMLTest Z m := by
  obtain ⟨k, hk⟩ := subset_universalOracleMLTest_of_isOracleMartinLofTest hV
  exact fun X hX ↦ Set.mem_iInter.mpr fun m ↦ hk m (Set.mem_iInter.mp hX (m + k))

/-- **Universal Oracle Martin-Löf Test Theorem**: `X` is Martin-Löf random relative to `Z` iff
`X ∉ ⋂ m : ℕ, universalOracleMLTest Z m`. -/
@[grind =]
theorem isOracleMartinLofRandom_iff_not_mem_universalOracleMLTest {Z X : ℕ → Bool} :
    IsOracleMartinLofRandom Z X ↔ X ∉ ⋂ m : ℕ, universalOracleMLTest Z m :=
  ⟨fun hX ↦ isOracleMartinLofRandom_iff.mp hX (universalOracleMLTest Z)
      (isOracleMartinLofTest_universalOracleMLTest Z),
    fun hnot ↦ isOracleMartinLofRandom_iff.mpr fun _ hV hmem ↦
      hnot (iInter_subset_iInter_universalOracleMLTest_of_isOracleMartinLofTest hV hmem)⟩

end UniversalOracleMartinLofTest

end Computability
