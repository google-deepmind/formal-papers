module

public import TauCeti.Computability.Enumeration.Stage
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.SingleOracle.Stage

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.SingleOracle.Relative

/-!
# Oracle-Relative Stage Domains, Enumerable Predicates, and Rice's Theorem

This module develops raw fuel-bounded finite-stage domain enumerations for single-oracle programs
(`TauCeti.Oracle.Single.Code`), oracle-relative computable and c.e. predicates
(`PaperLib.Computability.ComputablePredIn`, `PaperLib.Computability.REPredIn`) over `Primcodable`
types, and relativized self-reference and Rice theorems. For oracle answers `σ : ℕ → Option ℕ`,
`PaperLib.Oracle.Single.Code.domStage σ c s` enumerates inputs halting under raw `evaln`,
converging to `{x | (eval O c x).Dom}` with primitive recursive binary finite-set codes. (For
normalized `evalStage`-based stage domains, see `TauCeti.Oracle.Single.Code.domStage`.) For total
oracles `O : ℕ → ℕ`, we prove relativized Post's theorem, selector uniformization, graph theorems,
Smullyan's uniform double recursion theorem, and Rice's theorem with halting, totality, and
equivalence undecidability corollaries.

## Main definitions

- `PaperLib.Oracle.Single.Code.domStage`: raw fuel-bounded stage halting domain of a single-oracle
  program.
- `PaperLib.Computability.ComputablePredIn`, `PaperLib.Computability.REPredIn`: oracle-relative
  computable and computably enumerable predicates on `Primcodable` types.

## Main results

- `PaperLib.Oracle.Single.Code.stageLimit_domStage`: stage limit equals `{x | (eval O c x).Dom}`.
- `PaperLib.Oracle.Single.Code.primrec_domStage`,
  `PaperLib.Oracle.Single.Code.primrec_domStage_equivBitIndices`: primitive recursiveness of
  binary finite-set codes of raw stage domains.
- `PaperLib.Computability.rePredIn_singleton_iff_exists_code`,
  `PaperLib.Computability.rePredIn_singleton_oracle_iff_isSigma_one`,
  `PaperLib.Computability.computablePredIn_singleton_oracle_iff_isSigma_zero`,
  `PaperLib.Computability.computablePredIn_singleton_iff_turingReducible_oracle`: oracle-relative
  predicate characterizations and bridges to the arithmetical hierarchy and Turing reducibility.
- `PaperLib.Computability.computablePredIn_iff_rePredIn_and_compl`,
  `PaperLib.Computability.REPredIn.exists_selector`,
  `PaperLib.Computability.recursiveIn_iff_rePredIn_graph`,
  `PaperLib.Computability.computableIn_iff_rePredIn_graph`,
  `PaperLib.Computability.rePredIn_mem_jump`,
  `PaperLib.Computability.not_computablePredIn_mem_jump`,
  `PaperLib.Computability.not_rePredIn_notMem_jump`: relativized Post, selector, and graph
  theorems, plus Turing jump separation witnesses.
- `PaperLib.Oracle.Single.Code.double_fixed_point`,
  `PaperLib.Oracle.Single.Code.exists_eval_eq_of_recursiveIn₂`,
  `PaperLib.Oracle.Single.Code.rice_in`, `PaperLib.Oracle.Single.Code.rice₂_in`,
  `PaperLib.Oracle.Single.Code.not_computablePredIn_dom_eval`,
  `PaperLib.Oracle.Single.Code.not_computablePredIn_forall_dom_eval`,
  `PaperLib.Oracle.Single.Code.not_computablePredIn_eval_eq`: Smullyan's double recursion theorem
  and relativized Rice's theorem with undecidability corollaries.

## References

- A. M. Turing, *Systems of Logic Based on Ordinals*, Proc. London Math. Soc. (2) 45 (1939),
  161–228, DOI `10.1112/plms/s2-45.1.161`.
- S. C. Kleene, *On notation for ordinal numbers*, J. Symbolic Logic 3 (1938), 150–155,
  DOI `10.2307/2267778`.
- S. C. Kleene, *Recursive Predicates and Quantifiers*, Trans. Amer. Math. Soc. 53 (1943), 41–73,
  DOI `10.1090/s0002-9947-1943-0007371-8`.
- E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316, DOI `10.1090/s0002-9904-1944-08111-1`.
- H. G. Rice, *Classes of Recursively Enumerable Sets and Their Decision Problems*, Trans. Amer.
  Math. Soc. 74 (1953), 358–366, DOI `10.1090/s0002-9947-1953-0053041-6`.
- S. C. Kleene and E. L. Post, *The Upper Semi-Lattice of Degrees of Recursive Unsolvability*,
  Ann. of Math. (2) 59 (1954), 379–407, DOI `10.2307/1969708`.
- R. M. Smullyan, *Theory of Formal Systems*, Annals of Mathematics Studies 47, Princeton
  University Press (1961), DOI `10.1515/9781400882007`.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer-Verlag, Berlin (1987),
  DOI `10.1007/978-3-662-02460-7`, ISBN `3-540-15299-7`.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Elsevier (1989), ISBN `9780444872951`.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer-Verlag, Berlin (2016),
  DOI `10.1007/978-3-642-31933-4`.
-/

public section

open Encodable Denumerable

/-! ### Oracle-relative stage domains -/

namespace PaperLib.Oracle.Single.Code

open TauCeti.Oracle.Single (Code)

section StageDomains

/-- The raw bounded stage domain $W_{c, s}^\sigma$ of a single-oracle program `c` at fuel `s`
against oracle answers `σ`: the inputs below `s` on which `evaln σ s c` halts. -/
def domStage (σ : ℕ → Option ℕ) (c : Code) (s : ℕ) : Finset ℕ :=
  (Finset.range s).filter fun x ↦ (Code.evaln σ s c x).isSome

/-- Definitional unfolding of `domStage` as a filtered initial range. -/
theorem domStage_def (σ : ℕ → Option ℕ) (c : Code) (s : ℕ) :
    domStage σ c s = (Finset.range s).filter fun x ↦ (Code.evaln σ s c x).isSome := (rfl)

/-- Membership in `domStage σ c s` holds iff raw bounded evaluation with fuel `s` succeeds; the
bound `x < s` follows from `evaln_bound`. -/
@[simp, grind =] theorem mem_domStage {σ : ℕ → Option ℕ} {c : Code} {s x : ℕ} :
    x ∈ domStage σ c s ↔ (Code.evaln σ s c x).isSome := by
  rw [domStage_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact Code.evaln_bound hd

/-- Every input enumerated into `domStage σ c s` lies strictly below `s`. -/
theorem domStage_subset_range (σ : ℕ → Option ℕ) (c : Code) (s : ℕ) :
    domStage σ c s ⊆ Finset.range s := Finset.filter_subset _ _

/-- Any input on which normalized `evalStage` succeeds belongs to the raw stage domain
`domStage σ c s`. -/
theorem mem_domStage_of_evalStage_isSome {σ : ℕ → Option ℕ} {c : Code} {s x : ℕ}
    (hx : (Code.evalStage σ s c x).isSome) : x ∈ domStage σ c s := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
  exact mem_domStage.mpr (Option.isSome_iff_exists.mpr ⟨d, (Code.evalStage_eq_some_iff.mp hd).2.1⟩)

/-- At fuel zero, no raw bounded computation halts. -/
@[simp]
theorem domStage_zero (σ : ℕ → Option ℕ) (c : Code) : domStage σ c 0 = ∅ := by simp [domStage_def]

/-- For fixed oracle answers `σ`, the raw stage domains `domStage σ c` are monotone in the fuel. -/
theorem monotone_domStage (σ : ℕ → Option ℕ) (c : Code) : Monotone (domStage σ c) := by
  intro s t hst x
  simp only [mem_domStage, Option.isSome_iff_exists]
  exact fun ⟨d, hd⟩ ↦ ⟨d, Code.evaln_mono hst hd⟩

/-- When `σ` supplies exactly the values of the partial oracle `O`, the union of `domStage σ c` is
the halting domain `{x | (eval O c x).Dom}`. -/
theorem stageLimit_domStage {O : ℕ →. ℕ} {σ : ℕ → Option ℕ}
    (hσ : ∀ z y, σ z = some y ↔ y ∈ O z) (c : Code) :
    TauCeti.Enumeration.stageLimit (domStage σ c) = {x | (Code.eval O c x).Dom} := by
  ext x
  simp only [TauCeti.Enumeration.mem_stageLimit, mem_domStage, Option.isSome_iff_exists,
    Set.mem_ofPred_eq, Part.dom_iff_mem, Code.mem_eval_iff_exists_evaln hσ]
  exact ⟨fun ⟨s, d, hd⟩ ↦ ⟨d.output, s, d, hd, rfl⟩, fun ⟨_, s, d, hd, _⟩ ↦ ⟨s, d, hd⟩⟩

/-- When `σ` presents `O`, `x` belongs to some `domStage σ c s` iff `eval O c x` halts. -/
theorem exists_mem_domStage_iff {O : ℕ →. ℕ} {σ : ℕ → Option ℕ}
    (hσ : ∀ z y, σ z = some y ↔ y ∈ O z) {c : Code} {x : ℕ} :
    (∃ s, x ∈ domStage σ c s) ↔ (Code.eval O c x).Dom := by
  rw [← TauCeti.Enumeration.mem_stageLimit, stageLimit_domStage hσ, Set.mem_ofPred_eq]

/-- The stage limit of `domStage (setAnswers Z) c` is `{x | (eval Z.oracle c x).Dom}`. -/
@[simp] theorem stageLimit_domStage_setAnswers (Z : Set ℕ) (c : Code) :
    TauCeti.Enumeration.stageLimit (domStage (Code.setAnswers Z) c) =
      {x | (Code.eval Z.oracle c x).Dom} :=
  stageLimit_domStage (by simp [eq_comm]) c

end StageDomains

section StageDomainsPrimrec

private lemma primrec_stageArgs {α : Type*} [Primcodable α] :
    Primrec fun q : (α × Code × ℕ) × ℕ ↦ (q.1.1, q.1.2.2, q.1.2.1, q.2) :=
  (Primrec.fst.comp Primrec.fst).pair <|
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair <|
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd

private lemma primrec₂_evaln_isSome {α : Type*} [Primcodable α] {σ : α → ℕ → Option ℕ}
    (hσ : Primrec₂ σ) :
    Primrec₂ fun (p : α × Code × ℕ) (x : ℕ) ↦ (Code.evaln (σ p.1) p.2.2 p.2.1 x).isSome :=
  Primrec.option_isSome.comp ((Code.primrec_evaln hσ).comp primrec_stageArgs)

/-- Membership in `domStage (σ a) c s` is primitive recursive uniformly in `(a, c, s)` and `x`. -/
theorem primrecRel_mem_domStage {α : Type*} [Primcodable α] {σ : α → ℕ → Option ℕ}
    (hσ : Primrec₂ σ) :
    PrimrecRel fun (p : α × Code × ℕ) (x : ℕ) ↦ x ∈ domStage (σ p.1) p.2.1 p.2.2 :=
  (Primrec.eq.comp (primrec₂_evaln_isSome hσ) (Primrec.const true)).of_eq fun p ↦ by simp

/-- The binary finite-set code `Finset.equivBitIndices.symm (domStage (σ a) c s)` is primitive
recursive uniformly in `(a, c, s)` whenever `σ` is primitive recursive. -/
theorem primrec_domStage {α : Type*} [Primcodable α] {σ : α → ℕ → Option ℕ} (hσ : Primrec₂ σ) :
    Primrec fun p : α × Code × ℕ ↦ Finset.equivBitIndices.symm (domStage (σ p.1) p.2.1 p.2.2) := by
  have hs : Primrec fun p : α × Code × ℕ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  refine (Primrec.nat_filterBitIndices (Primrec.equivBitIndices_symm_range.comp hs) hs
    (primrec₂_evaln_isSome hσ)).of_eq fun p ↦ ?_
  apply Finset.equivBitIndices.injective
  rw [Nat.equivBitIndices_filterBitIndices, Finset.equivBitIndices.apply_symm_apply]
  ext x; simp [domStage_def]

/-- Binary finite-set codes of `domStage` against a list oracle `l` are `Primrec` in `(l, c, s)`. -/
theorem primrec_domStage_list :
    Primrec fun p : List ℕ × Code × ℕ ↦
      Finset.equivBitIndices.symm (domStage (fun z ↦ p.1[z]?) p.2.1 p.2.2) :=
  primrec_domStage Primrec.list_getElem?

/-- Binary finite-set codes of `domStage` on `Finset.equivBitIndices m` are `Primrec`. -/
theorem primrec_domStage_equivBitIndices :
    Primrec fun p : ℕ × Code × ℕ ↦
      Finset.equivBitIndices.symm
        (domStage (Code.setAnswers (Finset.equivBitIndices p.1)) p.2.1 p.2.2) :=
  primrec_domStage Code.primrec₂_setAnswers_equivBitIndices

end StageDomainsPrimrec

end PaperLib.Oracle.Single.Code

/-! ### Oracle-relative computable and c.e. predicates -/

namespace PaperLib.Computability

/-- Monadic composition of partial functions between `Primcodable` types preserves `RecursiveIn`. -/
theorem RecursiveIn.bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {G : Set (ℕ →. ℕ)} {f : α →. β} {g : β →. γ}
    (hf : RecursiveIn G f) (hg : RecursiveIn G g) :
    RecursiveIn G (fun a ↦ (f a).bind g) := by
  refine (Nat.RecursiveIn.comp hg hf).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp
  | some a =>
    ext k
    simp only [Part.coe_some, Part.bind_eq_bind, Part.bind_some, Part.mem_bind_iff,
      Part.mem_map_iff]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, b', hb', c, hc, rfl⟩
      rw [encodek, Part.coe_some, Part.mem_some_iff] at hb'
      exact ⟨c, Part.mem_bind hb (hb' ▸ hc), rfl⟩
    · rintro ⟨c, hbc, rfl⟩
      obtain ⟨b, hb, hc⟩ := Part.mem_bind_iff.mp hbc
      exact ⟨encode b, ⟨b, hb, rfl⟩, b, by simp, c, hc, rfl⟩

/-- A predicate `p : α → Prop` on a `Primcodable` type is computable relative to an oracle set `G`
if it admits a total `G`-computable Boolean characteristic function. -/
def ComputablePredIn {α : Type*} [Primcodable α] (G : Set (ℕ →. ℕ)) (p : α → Prop) : Prop :=
  ∃ f : α → Bool, ComputableIn G f ∧ ∀ a, p a ↔ f a = true

/-- A predicate `p : α → Prop` on a `Primcodable` type is recursively enumerable (computably
enumerable) relative to an oracle set `G` if the partial unit assertion guarded by `p` is recursive
in `G`. -/
def REPredIn {α : Type*} [Primcodable α] (G : Set (ℕ →. ℕ)) (p : α → Prop) : Prop :=
  RecursiveIn G fun a ↦ Part.assert (p a) fun _ ↦ Part.some ()

section BasicAPI

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Unfolding characterization of `ComputablePredIn` via a `G`-computable Boolean decider. -/
theorem computablePredIn_iff {G : Set (ℕ →. ℕ)} {p : α → Prop} :
    ComputablePredIn G p ↔ ∃ f : α → Bool, ComputableIn G f ∧ ∀ a, p a ↔ f a = true := Iff.rfl

/-- Unfolding characterization of `REPredIn` via `RecursiveIn` of the guarded unit assertion. -/
theorem rePredIn_iff {G : Set (ℕ →. ℕ)} {p : α → Prop} :
    REPredIn G p ↔ RecursiveIn G fun a ↦ Part.assert (p a) fun _ ↦ Part.some () := Iff.rfl

/-- Relative computability in the empty oracle set coincides with `ComputablePred`. -/
@[simp, grind =] theorem computablePredIn_empty_iff {p : α → Prop} :
    ComputablePredIn ∅ p ↔ ComputablePred p := by
  rw [computablePredIn_iff, ComputablePred.computable_iff]
  refine exists_congr fun f ↦ and_congr ?_ ?_
  · exact @recursiveIn_empty_iff α Bool _ _ (fun a ↦ Part.some (f a))
  · exact ⟨fun h ↦ funext fun a ↦ propext (h a), fun h a ↦ by rw [h]⟩

/-- Relative computable enumerability in the empty oracle set coincides with `REPred`. -/
@[simp, grind =] theorem rePredIn_empty_iff {p : α → Prop} : REPredIn ∅ p ↔ REPred p :=
  @recursiveIn_empty_iff α Unit _ _ (fun a ↦ Part.assert (p a) fun _ ↦ Part.some ())

/-- Monotonicity of `ComputablePredIn` in the set of oracles. -/
theorem ComputablePredIn.mono {G₁ G₂ : Set (ℕ →. ℕ)} {p : α → Prop} (hsub : G₁ ⊆ G₂)
    (hp : ComputablePredIn G₁ p) : ComputablePredIn G₂ p :=
  let ⟨f, hf, hfp⟩ := hp; ⟨f, RecursiveIn.mono hsub hf, hfp⟩

/-- Monotonicity of `REPredIn` in the set of oracles. -/
theorem REPredIn.mono {G₁ G₂ : Set (ℕ →. ℕ)} {p : α → Prop} (hsub : G₁ ⊆ G₂)
    (hp : REPredIn G₁ p) : REPredIn G₂ p := RecursiveIn.mono hsub hp

/-- Every unrelativized computable predicate is computable in any oracle set `G`. -/
theorem ComputablePred.computablePredIn {G : Set (ℕ →. ℕ)} {p : α → Prop}
    (hp : ComputablePred p) : ComputablePredIn G p :=
  ComputablePredIn.mono (Set.empty_subset G) (computablePredIn_empty_iff.mpr hp)

/-- Every unrelativized c.e. predicate is c.e. in any oracle set `G`. -/
theorem REPred.rePredIn {G : Set (ℕ →. ℕ)} {p : α → Prop} (hp : REPred p) : REPredIn G p :=
  REPredIn.mono (Set.empty_subset G) (rePredIn_empty_iff.mpr hp)

/-- Extensionality of `ComputablePredIn` under pointwise logical equivalence. -/
theorem ComputablePredIn.of_eq {G : Set (ℕ →. ℕ)} {p q : α → Prop}
    (hp : ComputablePredIn G p) (H : ∀ a, p a ↔ q a) : ComputablePredIn G q :=
  (funext fun a ↦ propext (H a) : p = q) ▸ hp

/-- Extensionality of `REPredIn` under pointwise logical equivalence. -/
theorem REPredIn.of_eq {G : Set (ℕ →. ℕ)} {p q : α → Prop}
    (hp : REPredIn G p) (H : ∀ a, p a ↔ q a) : REPredIn G q :=
  (funext fun a ↦ propext (H a) : p = q) ▸ hp

/-- The identically true predicate is computable in every oracle set. -/
@[simp]
theorem computablePredIn_const_true (G : Set (ℕ →. ℕ)) : ComputablePredIn G (fun _ : α ↦ True) :=
  ⟨fun _ ↦ true, ComputableIn.const true, fun _ ↦ by simp⟩

/-- The identically false predicate is computable in every oracle set. -/
@[simp]
theorem computablePredIn_const_false (G : Set (ℕ →. ℕ)) : ComputablePredIn G (fun _ : α ↦ False) :=
  ⟨fun _ ↦ false, ComputableIn.const false, fun _ ↦ by simp⟩

/-- The identically true predicate is c.e. in every oracle set. -/
@[simp] theorem rePredIn_const_true (G : Set (ℕ →. ℕ)) : REPredIn G (fun _ : α ↦ True) := by
  exact (ComputableIn.const ()).recursiveIn.of_eq fun _ ↦ Part.ext fun _ ↦ by simp

/-- The identically false predicate is c.e. in every oracle set. -/
@[simp] theorem rePredIn_const_false (G : Set (ℕ →. ℕ)) : REPredIn G (fun _ : α ↦ False) := by
  exact RecursiveIn.none.of_eq fun _ ↦ Part.ext fun _ ↦ by simp

/-- The halting domain of any partial function recursive in `G` is c.e. in `G`. -/
theorem RecursiveIn.dom_rePredIn {G : Set (ℕ →. ℕ)} {f : α →. β} (hf : RecursiveIn G f) :
    REPredIn G (fun a ↦ (f a).Dom) := by
  rw [rePredIn_iff]
  refine (RecursiveIn.bind hf (ComputableIn.const ()).recursiveIn).of_eq fun a ↦ ?_
  ext ⟨⟩; simp [Part.dom_iff_mem]

/-- `REPredIn G p` holds iff `p` is the halting domain of a `G`-recursive `ℕ`-valued function. -/
theorem rePredIn_iff_exists_recursiveIn_domain {G : Set (ℕ →. ℕ)} {p : α → Prop} :
    REPredIn G p ↔ ∃ f : α →. ℕ, RecursiveIn G f ∧ ∀ a, p a ↔ (f a).Dom := by
  constructor
  · intro hp
    refine ⟨fun a ↦ (Part.assert (p a) fun _ ↦ Part.some ()).bind fun _ ↦ Part.some 0,
      RecursiveIn.bind hp (ComputableIn.const 0).recursiveIn, fun a ↦ ?_⟩
    simp [Part.assert]
  · rintro ⟨f, hf, heq⟩
    exact (RecursiveIn.dom_rePredIn hf).of_eq fun a ↦ (heq a).symm

/-- For any single partial oracle `O : ℕ →. ℕ`, `p : α → Prop` is c.e. in `{O}` iff it is the
halting domain on encoded inputs of some single-oracle program `c` relative to `O`. -/
theorem rePredIn_singleton_iff_exists_code {O : ℕ →. ℕ} {p : α → Prop} :
    REPredIn {O} p ↔
      ∃ c : TauCeti.Oracle.Single.Code,
        ∀ a, p a ↔ (TauCeti.Oracle.Single.Code.eval O c (encode a)).Dom := by
  rw [rePredIn_iff_exists_recursiveIn_domain]
  constructor
  · rintro ⟨f, hf, heq⟩
    obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_code.mp hf
    exact ⟨c, fun a ↦ by simpa [hc, encodek] using heq a⟩
  · rintro ⟨c, hc⟩
    have heval : RecursiveIn {O} (TauCeti.Oracle.Single.Code.eval O c) :=
      RecursiveIn.iff_nat.mpr (TauCeti.Oracle.Single.Code.recursiveIn_eval O c)
    have hf : RecursiveIn {O} (fun a : α ↦ TauCeti.Oracle.Single.Code.eval O c (encode a)) :=
      (RecursiveIn.bind Primrec.encode.computableIn.recursiveIn heval).of_eq fun a ↦
        Part.bind_some _ _
    exact ⟨_, hf, hc⟩

/-- Membership in `A : Set ℕ` is computable in `{O}` iff `A.oracle` is Turing reducible to `O`. -/
theorem computablePredIn_singleton_iff_turingReducible_oracle {A : Set ℕ} {O : ℕ →. ℕ} :
    ComputablePredIn {O} (· ∈ A) ↔ TuringReducible A.oracle O := by
  rw [A.turingReducible_iff_computableIn_indicator O, computablePredIn_iff]
  constructor
  · rintro ⟨f, hf, hA⟩
    have hind : Primrec fun b : Bool ↦ bif b then (1 : ℕ) else 0 :=
      Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)
    refine RecursiveIn.of_eq (hind.computableIn.comp hf) fun n ↦ congrArg Part.some ?_
    by_cases hn : n ∈ A
    · simp [hn, (hA n).mp hn]
    · simp [hn, Bool.eq_false_iff.mpr (mt (hA n).mpr hn)]
  · intro hχ
    have htest : Primrec fun m : ℕ ↦ m == 1 := Primrec.beq.comp Primrec.id (Primrec.const 1)
    refine ⟨fun n ↦ A.indicator 1 n == 1, htest.computableIn.comp hχ, fun n ↦ ?_⟩
    by_cases hn : n ∈ A <;> simp [hn]

/-- Relative to `Z.oracle`, `ComputablePredIn {Z.oracle}` coincides with `IsSigma Z 0`. -/
theorem computablePredIn_singleton_oracle_iff_isSigma_zero {Z : Set ℕ} {p : α → Prop} :
    ComputablePredIn {Z.oracle} p ↔ TauCeti.ArithmeticalHierarchy.IsSigma Z 0 p := by
  rw [computablePredIn_iff, TauCeti.ArithmeticalHierarchy.isSigma_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ Iff.comm

/-- Relative to `Z.oracle`, `REPredIn {Z.oracle}` coincides with `IsSigma Z 1`. -/
theorem rePredIn_singleton_oracle_iff_isSigma_one {Z : Set ℕ} {p : α → Prop} :
    REPredIn {Z.oracle} p ↔ TauCeti.ArithmeticalHierarchy.IsSigma Z 1 p := by
  rw [rePredIn_singleton_iff_exists_code, TauCeti.ArithmeticalHierarchy.isSigma_one_iff_exists_code]

end BasicAPI

section GeneralClosure

variable {α β : Type*} [Primcodable α] [Primcodable β] {G : Set (ℕ →. ℕ)}

/-- Oracle-computable predicates are closed under negation. -/
protected theorem ComputablePredIn.not {p : α → Prop} (hp : ComputablePredIn G p) :
    ComputablePredIn G (fun a ↦ ¬ p a) := by
  obtain ⟨f, hf, hfp⟩ := hp
  refine ⟨fun a ↦ !f a, Primrec.not.computableIn.comp hf, fun a ↦ ?_⟩
  simp only [hfp a]
  cases f a <;> simp

/-- Negating a predicate preserves `ComputablePredIn G`. -/
@[simp] theorem computablePredIn_not_iff {p : α → Prop} :
    ComputablePredIn G (fun a ↦ ¬ p a) ↔ ComputablePredIn G p := by
  classical
  exact ⟨fun h ↦ h.not.of_eq fun _ ↦ not_not, ComputablePredIn.not⟩

/-- Oracle-computable predicates are closed under conjunction. -/
protected theorem ComputablePredIn.and {p q : α → Prop} (hp : ComputablePredIn G p)
    (hq : ComputablePredIn G q) : ComputablePredIn G (fun a ↦ p a ∧ q a) :=
  let ⟨f, hf, hfp⟩ := hp; let ⟨g, hg, hgq⟩ := hq
  ⟨fun a ↦ f a && g a, Primrec.and.computableIn.comp (hf.pair hg), fun a ↦ by simp [hfp a, hgq a]⟩

/-- Oracle-computable predicates are closed under disjunction. -/
protected theorem ComputablePredIn.or {p q : α → Prop} (hp : ComputablePredIn G p)
    (hq : ComputablePredIn G q) : ComputablePredIn G (fun a ↦ p a ∨ q a) :=
  let ⟨f, hf, hfp⟩ := hp; let ⟨g, hg, hgq⟩ := hq
  ⟨fun a ↦ f a || g a, Primrec.or.computableIn.comp (hf.pair hg), fun a ↦ by simp [hfp a, hgq a]⟩

/-- Oracle-computable predicates are closed under `G`-computable preimages. -/
theorem ComputablePredIn.preimage {p : β → Prop} (hp : ComputablePredIn G p) {f : α → β}
    (hf : ComputableIn G f) : ComputablePredIn G (fun a ↦ p (f a)) :=
  let ⟨b, hb, hbp⟩ := hp; ⟨fun a ↦ b (f a), hb.comp hf, fun a ↦ hbp (f a)⟩

/-- Every predicate computable in `G` is also computably enumerable in `G`. -/
theorem ComputablePredIn.rePredIn {p : α → Prop} (hp : ComputablePredIn G p) : REPredIn G p := by
  obtain ⟨f, hf, hfp⟩ := hp
  have hg : Partrec fun b : Bool ↦ cond b (Part.some ()) Part.none :=
    Partrec.cond Computable.id (Partrec.const' (Part.some ())) Partrec.none
  rw [rePredIn_iff]
  refine (RecursiveIn.bind hf.recursiveIn hg.recursiveIn).of_eq fun a ↦ ?_
  rw [Part.bind_some, Part.ext_iff]
  rintro ⟨⟩
  cases hfa : f a <;> simp [hfp a, hfa]

private lemma recursiveIn_rfind_bool {b : α × ℕ → Bool} (hb : ComputableIn G b) :
    RecursiveIn G (fun a ↦ Nat.rfind fun n ↦ Part.some (b (a, n))) := by
  have hnot := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun n ↦ ?_
  cases e : decode (α := α) n with
  | none =>
    simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
    congr 1
    funext k
    cases b (a, k) <;> rfl

/-- Unbounded existential quantification over `ℕ` of a `G`-computable predicate is `G`-c.e. -/
theorem ComputablePredIn.rePredIn_exists_nat {p : α × ℕ → Prop} (hp : ComputablePredIn G p) :
    REPredIn G (fun a ↦ ∃ n, p (a, n)) := by
  obtain ⟨b, hb, hbp⟩ := hp
  refine (RecursiveIn.dom_rePredIn (recursiveIn_rfind_bool hb)).of_eq fun a ↦ ?_
  refine (@Nat.rfind_dom (fun n ↦ Part.some (b (a, n)))).trans ?_
  exact ⟨fun ⟨n, hn, _⟩ ↦ ⟨n, (hbp (a, n)).mpr (Part.mem_some_iff.mp hn).symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, Part.mem_some_iff.mpr ((hbp (a, n)).mp hn).symm, fun _ ↦ trivial⟩⟩

/-- Oracle-c.e. predicates are closed under conjunction for any oracle set `G`. -/
protected theorem REPredIn.and {p q : α → Prop} (hp : REPredIn G p) (hq : REPredIn G q) :
    REPredIn G (fun a ↦ p a ∧ q a) := by
  rw [rePredIn_iff] at hp hq ⊢
  refine ((Nat.RecursiveIn.pair hp hq).map_primrec (Nat.Primrec.const 0)).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp [Seq.seq]
  | some a =>
    ext k
    simp [Seq.seq, Part.mem_assert_iff, Unique.exists_iff, eq_comm, and_assoc]

/-- Oracle-c.e. predicates are closed under `G`-computable preimages for any oracle set `G`. -/
theorem REPredIn.preimage {p : β → Prop} (hp : REPredIn G p) {f : α → β}
    (hf : ComputableIn G f) : REPredIn G (fun a ↦ p (f a)) := by
  rw [rePredIn_iff] at hp ⊢
  exact (RecursiveIn.bind hf.recursiveIn hp).of_eq fun a ↦ Part.bind_some _ _

/-- The graph `(a, b) ↦ b ∈ f a` of any partial function `f` recursive in `G` is c.e. in `G`. -/
theorem RecursiveIn.rePredIn_graph {f : α →. β} (hf : RecursiveIn G f) :
    REPredIn G (fun p : α × β ↦ p.2 ∈ f p.1) := by
  have hf1 : RecursiveIn G (fun p : α × β ↦ (f p.1).map encode) :=
    (RecursiveIn.bind (RecursiveIn.bind ComputableIn.fst.recursiveIn hf)
        Primrec.encode.computableIn.recursiveIn).of_eq
      fun p ↦ (Part.bind_some_eq_map encode _).trans
        (congrArg (Part.map encode) (Part.bind_some p.1 f))
  have hf2 : RecursiveIn G (fun p : α × β ↦ Part.some (encode p.2)) :=
    (Primrec.encode.comp Primrec.snd).computableIn.recursiveIn
  have hpair : RecursiveIn G (fun p : α × β ↦ Nat.pair <$> (f p.1).map encode <*>
      Part.some (encode p.2)) := by
    refine (Nat.RecursiveIn.pair hf1 hf2).of_eq fun n ↦ ?_
    cases decode (α := α × β) n <;> simp [Seq.seq]
  have hcheck : Partrec (fun m : ℕ ↦
      cond (m.unpair.1 == m.unpair.2) (Part.some ()) Part.none) :=
    Partrec.cond
      ((Primrec.beq.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair)).to_comp)
      (Partrec.const' (Part.some ())) Partrec.none
  refine (RecursiveIn.dom_rePredIn (RecursiveIn.bind hpair hcheck.recursiveIn)).of_eq fun p ↦ ?_
  simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_map, Part.dom_iff_mem,
    Part.mem_bind_iff]
  constructor
  · rintro ⟨_, m, ⟨b, hb, hm⟩, hcond⟩
    rw [Part.mem_some_iff.mp hm, Nat.unpair_pair] at hcond
    cases hbeq : (encode b == encode p.2)
    · rw [hbeq] at hcond
      simp at hcond
    · exact encode_injective (beq_iff_eq.mp hbeq) ▸ hb
  · intro hp
    exact ⟨(), Nat.pair (encode p.2) (encode p.2), ⟨p.2, hp, Part.mem_some _⟩, by simp⟩

end GeneralClosure

section TotalSingleOracle

variable {α β : Type*} [Primcodable α] [Primcodable β] {O : ℕ → ℕ}

private lemma computableIn_evaln_single (O : ℕ → ℕ) (c : TauCeti.Oracle.Single.Code) :
    ComputableIn {(O : ℕ →. ℕ)}
      (fun p : ℕ × ℕ ↦ TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (O z)) p.2 c p.1) := by
  have hO : ComputableIn {(O : ℕ →. ℕ)} O := RecursiveIn.oracle (O : ℕ →. ℕ) rfl
  have hσ : ComputableIn₂ {(O : ℕ →. ℕ)} (fun (_ : ℕ) z ↦ O z) := hO.comp ComputableIn.snd
  have hargs : ComputableIn {(O : ℕ →. ℕ)} (fun p : ℕ × ℕ ↦ (0, p.2, c, p.1)) :=
    (ComputableIn.const 0).pair
      (ComputableIn.snd.pair ((ComputableIn.const c).pair ComputableIn.fst))
  exact (TauCeti.Oracle.Single.Code.computableIn_evaln hσ).comp hargs

/-- For `O : ℕ → ℕ`, `REPredIn {O} p` iff `p` is a `ℕ`-projection of an `O`-computable relation. -/
theorem rePredIn_singleton_coe_iff {p : α → Prop} :
    REPredIn {(O : ℕ →. ℕ)} p ↔
      ∃ q : α × ℕ → Prop, ComputablePredIn {(O : ℕ →. ℕ)} q ∧ ∀ a, p a ↔ ∃ n, q (a, n) := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hp
    let b : α × ℕ → Bool := fun p ↦
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (O z)) p.2 c (encode p.1)).isSome
    have hb : ComputableIn {(O : ℕ →. ℕ)} b :=
      Primrec.option_isSome.computableIn.comp <|
        (computableIn_evaln_single O c).comp
          ((Primrec.encode.comp Primrec.fst).computableIn.pair ComputableIn.snd)
    refine ⟨fun q ↦ b q = true, ⟨b, hb, fun _ ↦ Iff.rfl⟩, fun a ↦ ?_⟩
    have hanswers : ∀ z y, some (O z) = some y ↔ y ∈ (O : ℕ →. ℕ) z := by simp [eq_comm]
    rw [hc a, Part.dom_iff_mem]
    simp only [TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hanswers, b,
      Option.isSome_iff_exists]
    exact ⟨fun ⟨_, k, d, hd, _⟩ ↦ ⟨k, d, hd⟩, fun ⟨k, d, hd⟩ ↦ ⟨d.output, k, d, hd, rfl⟩⟩
  · rintro ⟨q, hq, heq⟩
    exact hq.rePredIn_exists_nat.of_eq fun a ↦ (heq a).symm

/-- Relative to a total oracle `O : ℕ → ℕ`, `REPredIn` is closed under `∃ n : ℕ`. -/
theorem REPredIn.exists_nat {p : α × ℕ → Prop} (hp : REPredIn {(O : ℕ →. ℕ)} p) :
    REPredIn {(O : ℕ →. ℕ)} (fun a ↦ ∃ n, p (a, n)) := by
  obtain ⟨q, hq, heq⟩ := rePredIn_singleton_coe_iff.mp hp
  have hrearr : ComputableIn {(O : ℕ →. ℕ)}
      (fun r : α × ℕ ↦ ((r.1, r.2.unpair.1), r.2.unpair.2)) :=
    (ComputableIn.fst.pair
      ((Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd)).pair
      ((Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.snd)
  refine (hq.preimage hrearr).rePredIn_exists_nat.of_eq fun a ↦ ?_
  simp only [heq]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m.unpair.1, m.unpair.2, hm⟩,
    fun ⟨n, k, hnk⟩ ↦ ⟨Nat.pair n k, by simpa using hnk⟩⟩

/-- Relative to a total oracle `O : ℕ → ℕ`, `REPredIn` is closed under finite disjunction. -/
protected theorem REPredIn.or {p q : α → Prop} (hp : REPredIn {(O : ℕ →. ℕ)} p)
    (hq : REPredIn {(O : ℕ →. ℕ)} q) : REPredIn {(O : ℕ →. ℕ)} (fun a ↦ p a ∨ q a) := by
  obtain ⟨p₀, hp₀, hep⟩ := rePredIn_singleton_coe_iff.mp hp
  obtain ⟨q₀, hq₀, heq⟩ := rePredIn_singleton_coe_iff.mp hq
  refine (hp₀.or hq₀).rePredIn_exists_nat.of_eq fun a ↦ ?_
  rw [exists_or, ← hep a, ← heq a]

/-- **Relativized Post's Theorem.** Relative to a total oracle `O : ℕ → ℕ`, a predicate is
computable in `{O}` iff both it and its complement are computably enumerable in `{O}`. -/
theorem computablePredIn_iff_rePredIn_and_compl {p : α → Prop} :
    ComputablePredIn {(O : ℕ →. ℕ)} p ↔
      REPredIn {(O : ℕ →. ℕ)} p ∧ REPredIn {(O : ℕ →. ℕ)} (fun a ↦ ¬ p a) := by
  refine ⟨fun hp ↦ ⟨hp.rePredIn, hp.not.rePredIn⟩, fun ⟨hp, hnp⟩ ↦ ?_⟩
  classical
  obtain ⟨q₁, ⟨b₁, hb₁, hq₁⟩, hep⟩ := rePredIn_singleton_coe_iff.mp hp
  obtain ⟨q₂, ⟨b₂, hb₂, hq₂⟩, henp⟩ := rePredIn_singleton_coe_iff.mp hnp
  have hex (a : α) : ∃ n, (b₁ (a, n) || b₂ (a, n)) = true := by
    by_cases ha : p a
    · obtain ⟨n, hn⟩ := (hep a).mp ha
      exact ⟨n, by simp [(hq₁ (a, n)).mp hn]⟩
    · obtain ⟨n, hn⟩ := (henp a).mp ha
      exact ⟨n, by simp [(hq₂ (a, n)).mp hn]⟩
  have hbor : ComputableIn {(O : ℕ →. ℕ)} (fun r : α × ℕ ↦ b₁ r || b₂ r) :=
    Primrec.or.computableIn.comp (hb₁.pair hb₂)
  have hfind : ComputableIn {(O : ℕ →. ℕ)} (fun a ↦ Nat.find (hex a)) := by
    refine RecursiveIn.of_eq_tot (recursiveIn_rfind_bool hbor) fun a ↦ ?_
    refine (@Nat.mem_rfind (fun n ↦ Part.some (b₁ (a, n) || b₂ (a, n))) _).mpr ?_
    refine ⟨Part.mem_some_iff.mpr (Nat.find_spec (hex a)).symm, fun {m} hm ↦ ?_⟩
    exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hex a) hm)).symm
  refine ⟨fun a ↦ b₁ (a, Nat.find (hex a)), hb₁.comp (ComputableIn.id.pair hfind), fun a ↦ ?_⟩
  constructor
  · intro ha
    rcases Bool.or_eq_true_iff.mp (Nat.find_spec (hex a)) with h₁ | h₂
    · exact h₁
    · exact absurd ha ((henp a).mpr ⟨Nat.find (hex a), (hq₂ _).mpr h₂⟩)
  · intro h₁
    exact (hep a).mpr ⟨Nat.find (hex a), (hq₁ _).mpr h₁⟩

/-- **Relativized Selector (Uniformization) Theorem.** Every relation `R : α × β → Prop` that is
c.e. in a total oracle `O : ℕ → ℕ` admits a partial selector `s : α →. β` recursive in `{O}` whose
domain is `{a | ∃ b, R (a, b)}` and whose values satisfy `R`. -/
theorem REPredIn.exists_selector {R : α × β → Prop} (hR : REPredIn {(O : ℕ →. ℕ)} R) :
    ∃ s : α →. β, RecursiveIn {(O : ℕ →. ℕ)} s ∧
      (∀ a, (s a).Dom ↔ ∃ b, R (a, b)) ∧ ∀ a b, b ∈ s a → R (a, b) := by
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
  let encPair : α × ℕ → ℕ := fun p ↦ ((decode (α := β) p.2).map fun b ↦ encode (p.1, b)).getD 0
  have hencPair : Primrec encPair :=
    Primrec.option_getD.comp
      (Primrec.option_map (Primrec.decode.comp Primrec.snd)
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂)
      (Primrec.const 0)
  let validDec : ℕ → Bool := fun n ↦ (decode (α := β) n).isSome
  have hvalidDec : Primrec validDec := Primrec.option_isSome.comp Primrec.decode
  let test : α × ℕ → Bool := fun q ↦
    validDec q.2.unpair.1 &&
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (O z)) q.2.unpair.2 c
        (encPair (q.1, q.2.unpair.1))).isSome
  have hunp₁ : ComputableIn {(O : ℕ →. ℕ)} (fun q : α × ℕ ↦ q.2.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).computableIn.comp ComputableIn.snd
  have hunp₂ : ComputableIn {(O : ℕ →. ℕ)} (fun q : α × ℕ ↦ q.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp ComputableIn.snd
  have htest : ComputableIn {(O : ℕ →. ℕ)} test :=
    Primrec.and.computableIn.comp <|
      (hvalidDec.computableIn.comp hunp₁).pair <|
        Primrec.option_isSome.computableIn.comp <|
          (computableIn_evaln_single O c).comp <|
            (hencPair.computableIn.comp (ComputableIn.fst.pair hunp₁)).pair hunp₂
  have hdecPart : Partrec (fun m : ℕ ↦ Part.ofOption (decode (α := β) m.unpair.1)) :=
    (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)).to_comp.ofOption
  let s : α →. β := fun a ↦
    (Nat.rfind fun m ↦ Part.some (test (a, m))).bind fun m : ℕ ↦
      Part.ofOption (decode (α := β) m.unpair.1)
  have hs : RecursiveIn {(O : ℕ →. ℕ)} s :=
    RecursiveIn.bind (recursiveIn_rfind_bool htest) hdecPart.recursiveIn
  have hanswers : ∀ z y, some (O z) = some y ↔ y ∈ (O : ℕ →. ℕ) z := by simp [eq_comm]
  have hmem : ∀ a b, b ∈ s a → R (a, b) := by
    intro a b hb
    obtain ⟨m, hm, hdec⟩ := Part.mem_bind_iff.mp hb
    rw [Part.mem_ofOption, Option.mem_def] at hdec
    have htm : test (a, m) = true := (Part.mem_some_iff.mp (Nat.mem_rfind.mp hm).1).symm
    have hrun := (Bool.and_eq_true_iff.mp htm).2
    simp only [encPair, hdec, Option.map_some, Option.getD_some, Option.isSome_iff_exists] at hrun
    obtain ⟨d, hd⟩ := hrun
    exact (hc (a, b)).mpr (Part.dom_iff_mem.mpr
      ⟨d.output, (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hanswers).mpr
        ⟨_, d, hd, rfl⟩⟩)
  refine ⟨s, hs, fun a ↦ ⟨fun hdom ↦ ⟨(s a).get hdom, hmem a _ (Part.get_mem hdom)⟩, ?_⟩, hmem⟩
  rintro ⟨b, hab⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc (a, b)).mp hab)
  obtain ⟨k, d, hd, -⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln hanswers).mp hy
  have hex : ∃ m, test (a, m) = true :=
    ⟨Nat.pair (encode b) k, by simp [test, validDec, encPair, Nat.unpair_pair, encodek,
      -encode_prod_val, hd]⟩
  have hrfind : (Nat.rfind fun m ↦ Part.some (test (a, m))).Dom :=
    (@Nat.rfind_dom (fun m ↦ Part.some (test (a, m)))).mpr <| by
      obtain ⟨m, hm⟩ := hex
      exact ⟨m, Part.mem_some_iff.mpr hm.symm, fun _ ↦ trivial⟩
  obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hrfind
  have htm₀ : test (a, m₀) = true := (Part.mem_some_iff.mp (Nat.mem_rfind.mp hm₀).1).symm
  obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp htm₀).1
  exact Part.dom_iff_mem.mpr ⟨b₀, Part.mem_bind hm₀ (Part.mem_ofOption.mpr hb₀)⟩

/-- **Relativized Graph Theorem (Partial Functions).** Relative to a total oracle `O : ℕ → ℕ`, a
partial function `f : α →. β` is recursive in `{O}` iff its graph `(a, b) ↦ b ∈ f a` is c.e. in
`{O}`. -/
theorem recursiveIn_iff_rePredIn_graph {f : α →. β} :
    RecursiveIn {(O : ℕ →. ℕ)} f ↔ REPredIn {(O : ℕ →. ℕ)} (fun p : α × β ↦ p.2 ∈ f p.1) := by
  refine ⟨RecursiveIn.rePredIn_graph, fun hG ↦ ?_⟩
  obtain ⟨s, hs, hdom, hmem⟩ := hG.exists_selector
  refine hs.of_eq fun a ↦ Part.ext fun b ↦ ⟨hmem a b, fun hb ↦ ?_⟩
  obtain ⟨b', hb'⟩ := Part.dom_iff_mem.mp ((hdom a).mpr ⟨b, hb⟩)
  exact Part.mem_unique (hmem a b' hb') hb ▸ hb'

/-- **Relativized Graph Theorem (Total Functions).** Relative to a total oracle `O : ℕ → ℕ`, a
total function `g : α → β` is computable in `{O}` iff its graph `(a, b) ↦ g a = b` is c.e. in
`{O}`. -/
theorem computableIn_iff_rePredIn_graph {g : α → β} :
    ComputableIn {(O : ℕ →. ℕ)} g ↔ REPredIn {(O : ℕ →. ℕ)} (fun p : α × β ↦ g p.1 = p.2) :=
  (@recursiveIn_iff_rePredIn_graph α β _ _ O (fun a ↦ Part.some (g a))).trans
    ⟨fun h ↦ h.of_eq fun p ↦ by simp [eq_comm], fun h ↦ h.of_eq fun p ↦ by simp [eq_comm]⟩

end TotalSingleOracle

section JumpWitnesses

/-- Membership in any set `Z : Set ℕ` is computable in its own oracle `{Z.oracle}`. -/
theorem computablePredIn_mem_self (Z : Set ℕ) : ComputablePredIn {Z.oracle} (· ∈ Z) :=
  computablePredIn_singleton_iff_turingReducible_oracle.mpr .rfl

/-- Membership in the relativized Turing jump `Z.jump` is c.e. in `{Z.oracle}`. -/
theorem rePredIn_mem_jump (Z : Set ℕ) : REPredIn {Z.oracle} (· ∈ Z.jump) :=
  rePredIn_singleton_oracle_iff_isSigma_one.mpr TauCeti.ArithmeticalHierarchy.isSigma_one_jump

/-- Membership in `Z.jump` is not computable in `{Z.oracle}` (`REPredIn ≠ ComputablePredIn`). -/
theorem not_computablePredIn_mem_jump (Z : Set ℕ) : ¬ ComputablePredIn {Z.oracle} (· ∈ Z.jump) :=
  computablePredIn_singleton_iff_turingReducible_oracle.not.mpr Z.not_jump_turingReducible

/-- Non-membership in `Z.jump` is not c.e. in `{Z.oracle}`. -/
theorem not_rePredIn_notMem_jump (Z : Set ℕ) : ¬ REPredIn {Z.oracle} (· ∉ Z.jump) := by
  intro hcompl
  have hZ : Z.oracle = ((Z.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := funext fun n ↦ by simp
  apply not_computablePredIn_mem_jump Z
  rw [hZ] at hcompl ⊢
  exact computablePredIn_iff_rePredIn_and_compl.mpr ⟨hZ ▸ rePredIn_mem_jump Z, hcompl⟩

end JumpWitnesses

end PaperLib.Computability

/-! ### Smullyan's double recursion theorem and relativized Rice's theorem -/

namespace PaperLib.Oracle.Single.Code

open TauCeti.Oracle.Single TauCeti.Oracle.Single.Code
open PaperLib.Computability

section DoubleRecursionAndRice

/-- **Smullyan's Uniform Double Recursion Theorem.** Given binary computable program
transformations `f` and `g`, there exist single-oracle programs `c₁` and `c₂` chosen independently
of the oracle such that for every total oracle `O : ℕ → ℕ`, `f c₁ c₂` computes the same partial
function as `c₁` and `g c₁ c₂` computes the same partial function as `c₂`. -/
theorem double_fixed_point {f g : Code → Code → Code} (hf : Computable₂ f) (hg : Computable₂ g) :
    ∃ c₁ c₂ : Code, ∀ O : ℕ → ℕ,
      eval (O : ℕ →. ℕ) (f c₁ c₂) = eval (O : ℕ →. ℕ) c₁ ∧
        eval (O : ℕ →. ℕ) (g c₁ c₂) = eval (O : ℕ →. ℕ) c₂ := by
  have hg' : Computable₂ fun (a : ℕ) (d : Code) ↦ g (ofNat Code a) d :=
    hg.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd
  obtain ⟨p, hp, hp_eq⟩ := fixed_point_param hg'
  have hf' : Computable fun c : Code ↦ f c (p (encode c)) :=
    hf.comp Computable.id (hp.to_comp.comp Computable.encode)
  obtain ⟨c₁, hc₁⟩ := fixed_point hf'
  refine ⟨c₁, p (encode c₁), fun O ↦ ⟨hc₁ O, ?_⟩⟩
  simpa [ofNat_encode] using hp_eq O (encode c₁)

/-- **Semantic Relativized Fixed-Point Theorem.** For any total oracle `O : ℕ → ℕ` and any binary
partial function `F : Code → ℕ →. ℕ` recursive in `{O}`, there exists a program `c : Code` whose
evaluation relative to `O` equals `F c`. -/
theorem exists_eval_eq_of_recursiveIn₂ {O : ℕ → ℕ} {F : Code → ℕ →. ℕ}
    (hF : RecursiveIn₂ {(O : ℕ →. ℕ)} F) :
    ∃ c : Code, eval (O : ℕ →. ℕ) c = F c := by
  obtain ⟨cF, hcF⟩ := exists_code.mp hF
  refine ⟨fixedPoint cF, funext fun x ↦ ?_⟩
  rw [eval_fixedPoint]
  have hx := congrFun hcF (encode (fixedPoint cF, x))
  simpa [encode_prod_val, encodek, Part.map_id'] using hx

/-- **Relativized Rice's Theorem (Semantic Form).** For any total oracle `O : ℕ → ℕ`, if the index
set `{c : Code | eval O c ∈ C}` of a class `C` of partial functions is computable in `{O}`, then
`C` cannot separate any two partial functions `f` and `g` that are recursive in `{O}`. -/
theorem rice_in {O : ℕ → ℕ} (C : Set (ℕ →. ℕ))
    (hC : ComputablePredIn {(O : ℕ →. ℕ)} (fun c : Code ↦ eval (O : ℕ →. ℕ) c ∈ C))
    {f g : ℕ →. ℕ} (hf : Nat.RecursiveIn {(O : ℕ →. ℕ)} f)
    (hg : Nat.RecursiveIn {(O : ℕ →. ℕ)} g) (hfC : f ∈ C) : g ∈ C := by
  obtain ⟨b, hb, hbC⟩ := computablePredIn_iff.mp hC
  let F : Code → ℕ →. ℕ := fun c x ↦ bif b c then g x else f x
  have hb_nat : ComputableIn {(O : ℕ →. ℕ)} (fun n : ℕ ↦ b (ofNat Code n.unpair.1)) :=
    hb.comp (((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).computableIn)
  have hF : RecursiveIn₂ {(O : ℕ →. ℕ)} F := by
    refine (Nat.RecursiveIn.cond hb_nat (hg.comp_primrec Nat.Primrec.right)
      (hf.comp_primrec Nat.Primrec.right)).of_eq fun n ↦ ?_
    simp [F, Part.map_id']
  obtain ⟨c, hc⟩ := exists_eval_eq_of_recursiveIn₂ hF
  cases hbc : b c
  · have hc_eq : eval (O : ℕ →. ℕ) c = f := by simpa [F, hbc] using hc
    exact absurd (hc_eq ▸ hfC) (by simp [hbC c, hbc])
  · have hc_eq : eval (O : ℕ →. ℕ) c = g := by simpa [F, hbc] using hc
    exact hc_eq ▸ (hbC c).mpr hbc

/-- **Relativized Rice's Theorem (Index-Set Form).** For any total oracle `O : ℕ → ℕ`, an
extensional set `C : Set Code` of single-oracle programs (invariant under equality of `eval O`) is
computable in `{O}` iff `C = ∅` or `C = Set.univ`. -/
theorem rice₂_in {O : ℕ → ℕ} (C : Set Code)
    (hext : ∀ c₁ c₂, eval (O : ℕ →. ℕ) c₁ = eval (O : ℕ →. ℕ) c₂ → (c₁ ∈ C ↔ c₂ ∈ C)) :
    ComputablePredIn {(O : ℕ →. ℕ)} (· ∈ C) ↔ C = ∅ ∨ C = Set.univ := by
  have himg : ∀ c : Code, c ∈ C ↔ eval (O : ℕ →. ℕ) c ∈ eval (O : ℕ →. ℕ) '' C :=
    fun c ↦ ⟨Set.mem_image_of_mem _, fun ⟨d, hdC, hcd⟩ ↦ (hext d c hcd).mp hdC⟩
  constructor
  · intro hC
    rw [or_iff_not_imp_left]
    intro hne
    obtain ⟨c₀, hc₀⟩ := Set.ne_empty_iff_nonempty.mp hne
    refine Set.eq_univ_of_forall fun c ↦ (himg c).mpr ?_
    exact rice_in (eval (O : ℕ →. ℕ) '' C) (hC.of_eq himg)
      (recursiveIn_eval (O : ℕ →. ℕ) c₀) (recursiveIn_eval (O : ℕ →. ℕ) c) ((himg c₀).mp hc₀)
  · rintro (rfl | rfl)
    · exact (computablePredIn_const_false {(O : ℕ →. ℕ)}).of_eq fun _ ↦ by simp
    · exact (computablePredIn_const_true {(O : ℕ →. ℕ)}).of_eq fun _ ↦ by simp

/-- Halting on a fixed input `x` relative to a total oracle `O : ℕ → ℕ` is c.e. in `{O}`. -/
theorem rePredIn_dom_eval (O : ℕ → ℕ) (x : ℕ) :
    REPredIn {(O : ℕ →. ℕ)} (fun c : Code ↦ (eval (O : ℕ →. ℕ) c x).Dom) := by
  have hu : RecursiveIn {(O : ℕ →. ℕ)} (fun p : Code × ℕ ↦ eval (O : ℕ →. ℕ) p.1 p.2) :=
    recursiveIn₂_eval O
  have heval : RecursiveIn {(O : ℕ →. ℕ)} (fun c : Code ↦ eval (O : ℕ →. ℕ) c x) :=
    (RecursiveIn.bind (ComputableIn.id.pair (ComputableIn.const x)).recursiveIn hu).of_eq fun c ↦
      Part.bind_some _ _
  exact RecursiveIn.dom_rePredIn heval

/-- **Undecidability of the Relativized Halting Problem.** For every total oracle `O : ℕ → ℕ` and
input `x : ℕ`, `{c : Code | (eval O c x).Dom}` is not computable in `{O}`. -/
theorem not_computablePredIn_dom_eval (O : ℕ → ℕ) (x : ℕ) :
    ¬ ComputablePredIn {(O : ℕ →. ℕ)} (fun c : Code ↦ (eval (O : ℕ →. ℕ) c x).Dom) := by
  intro h
  have hnone : Nat.RecursiveIn {(O : ℕ →. ℕ)} (fun _ : ℕ ↦ (Part.none : Part ℕ)) :=
    RecursiveIn.iff_nat.mp RecursiveIn.none
  have hdom : ((Part.none : Part ℕ)).Dom :=
    rice_in {f : ℕ →. ℕ | (f x).Dom} h Nat.RecursiveIn.zero hnone (Part.some_dom 0)
  exact Part.not_none_dom hdom

/-- For every `O : ℕ → ℕ` and `x : ℕ`, `{c : Code | ¬ (eval O c x).Dom}` is not c.e. in `{O}`. -/
theorem not_rePredIn_not_dom_eval (O : ℕ → ℕ) (x : ℕ) :
    ¬ REPredIn {(O : ℕ →. ℕ)} (fun c : Code ↦ ¬ (eval (O : ℕ →. ℕ) c x).Dom) := fun h ↦
  not_computablePredIn_dom_eval O x <|
    computablePredIn_iff_rePredIn_and_compl.mpr ⟨rePredIn_dom_eval O x, h⟩

/-- **Undecidability of Relativized Program Totality.** For every total oracle `O : ℕ → ℕ`, the set
`{c : Code | ∀ x, (eval O c x).Dom}` of `O`-total programs is not computable in `{O}`. -/
theorem not_computablePredIn_forall_dom_eval (O : ℕ → ℕ) :
    ¬ ComputablePredIn {(O : ℕ →. ℕ)} (fun c : Code ↦ ∀ x, (eval (O : ℕ →. ℕ) c x).Dom) := by
  intro h
  have hnone : Nat.RecursiveIn {(O : ℕ →. ℕ)} (fun _ : ℕ ↦ (Part.none : Part ℕ)) :=
    RecursiveIn.iff_nat.mp RecursiveIn.none
  have htot : ∀ _ : ℕ, ((Part.none : Part ℕ)).Dom :=
    rice_in {f : ℕ →. ℕ | ∀ x, (f x).Dom} h Nat.RecursiveIn.zero hnone fun _ ↦ Part.some_dom 0
  exact Part.not_none_dom (htot 0)

/-- **Undecidability of Relativized Program Equivalence.** For every total oracle `O : ℕ → ℕ` and
target program `c₀ : Code`, deciding whether `eval O c = eval O c₀` is not computable in `{O}`. -/
theorem not_computablePredIn_eval_eq (O : ℕ → ℕ) (c₀ : Code) :
    ¬ ComputablePredIn {(O : ℕ →. ℕ)}
      (fun c : Code ↦ eval (O : ℕ →. ℕ) c = eval (O : ℕ →. ℕ) c₀) := by
  intro h
  have hc₀ : Nat.RecursiveIn {(O : ℕ →. ℕ)} (eval (O : ℕ →. ℕ) c₀) :=
    recursiveIn_eval (O : ℕ →. ℕ) c₀
  by_cases h0 : eval (O : ℕ →. ℕ) c₀ 0 = Part.some 0
  · have hnone : Nat.RecursiveIn {(O : ℕ →. ℕ)} (fun _ : ℕ ↦ (Part.none : Part ℕ)) :=
      RecursiveIn.iff_nat.mp RecursiveIn.none
    have heq : (fun _ : ℕ ↦ (Part.none : Part ℕ)) = eval (O : ℕ →. ℕ) c₀ :=
      rice_in {f : ℕ →. ℕ | f = eval (O : ℕ →. ℕ) c₀} h hc₀ hnone rfl
    have hfalse := congrFun heq 0
    rw [h0] at hfalse
    simp at hfalse
  · have heq : (fun _ : ℕ ↦ Part.some 0) = eval (O : ℕ →. ℕ) c₀ :=
      rice_in {f : ℕ →. ℕ | f = eval (O : ℕ →. ℕ) c₀} h hc₀ Nat.RecursiveIn.zero rfl
    exact h0 (congrFun heq 0).symm

end DoubleRecursionAndRice

end PaperLib.Oracle.Single.Code
