module

public import PaperLib.Computability.Halting.Completeness
public import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Closure Calculus, Uniform Selection, Range Enumerations, and Canonical Domain Numbering

Closure properties of computable and computably enumerable predicates on effectively encoded
countable types, uniform partial computable selection and the Kleene--Post graph characterizations,
total, injective, and strictly increasing range enumerations, strictly increasing numerical code
reindexing, binary finite-set domain codes, the parameterized injective Kleene fixed-point theorem,
and the standard computably enumerable numbering $W_e$.

## Main declarations

- `PaperLib.ComputablePred.empty`, `PaperLib.ComputablePred.univ`, `PaperLib.ComputablePred.or`,
  `PaperLib.ComputablePred.finite`, `PaperLib.ComputablePred.congr_symmDiff_finite`: Boolean,
  finite-set, and finite-symmetric-difference closure of computable predicates.
- `PaperLib.REPred.false`, `PaperLib.REPred.true`, `PaperLib.REPred.empty`,
  `PaperLib.REPred.univ`, `PaperLib.REPred.finite`, `PaperLib.REPred.congr_symmDiff_finite`,
  `PaperLib.REPred.biInter_finset`, `PaperLib.REPred.biUnion_finset`,
  `PaperLib.REPred.forall_mem_list`, `PaperLib.REPred.exists_mem_list`,
  `PaperLib.REPred.exists_primcodable`, `PaperLib.REPred.preimage_partrec`,
  `PaperLib.REPred.preimage`, `PaperLib.REPred.image_partrec`, `PaperLib.REPred.image`:
  finite-family, bounded-list, existential-projection, preimage, and direct-image closure of
  computably enumerable predicates (extending `REPred.and`, `REPred.or`,
  `REPred.of_manyOneReducible`, and `REPred.of_oneOneReducible` from
  `PaperLib.Computability.Halting.Completeness`).
- `PaperLib.REPred.exists_partrec_selector`, `PaperLib.partrec_iff_rePred_graph`,
  `PaperLib.computable_iff_rePred_graph`: uniform witness selection and the Kleene--Post graph
  theorem for partial and total maps.
- `PaperLib.rePred_iff_exists_partrec_range`, `PaperLib.rePred_iff_exists_computable_range`,
  `PaperLib.rePred_iff_eq_empty_or_exists_computable_range`,
  `PaperLib.rePred_and_infinite_iff_exists_injective_computable_range`,
  `PaperLib.computablePred_and_infinite_iff_exists_strictMono_computable_range`,
  `PaperLib.REPred.exists_computablePred_infinite_subset`: range characterizations of c.e.,
  infinite c.e., and infinite computable sets, and infinite computable subsets of infinite c.e.
  sets.
- `PaperLib.Nat.Partrec.Code.stageLimit_domStage_eq_domSet`,
  `PaperLib.Nat.Partrec.Code.iterPad`, `PaperLib.Nat.Partrec.Code.primrec₂_iterPad`,
  `PaperLib.Nat.Partrec.Code.eval_iterPad`,
  `PaperLib.Nat.Partrec.Code.strictMono_encode_iterPad`,
  `PaperLib.Nat.Partrec.Code.exists_strictMono_encode_computable_eq_eval`,
  `PaperLib.Nat.Partrec.Code.finsetDomCode`, `PaperLib.Nat.Partrec.Code.primrec_finsetDomCode`,
  `PaperLib.Nat.Partrec.Code.computable_finsetDomCode`,
  `PaperLib.Nat.Partrec.Code.domSet_finsetDomCode`,
  `PaperLib.Nat.Partrec.Code.mem_domSet_finsetDomCode`,
  `PaperLib.Nat.Partrec.Code.exists_injective_computable_fixed_point`: strictly increasing code
  reindexing, binary finite-set domain codes, and the parameterized injective recursion theorem.
- `PaperLib.Enumeration.ceSet`, `PaperLib.Enumeration.ceSet_def`,
  `PaperLib.Enumeration.mem_ceSet`, `PaperLib.Enumeration.ceSet_encode`,
  `PaperLib.Enumeration.rePred_mem_ceSet`, `PaperLib.Enumeration.rePred_mem_ceSet_prod`,
  `PaperLib.Enumeration.rePred_iff_exists_ceSet_eq`,
  `PaperLib.Enumeration.ceSet_encode_finsetDomCode`,
  `PaperLib.Enumeration.diagonalHaltingSet_eq_setOf_mem_ceSet`,
  `PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet`,
  `PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet`,
  `PaperLib.Nat.Partrec.not_computablePred_mem_diagonalHaltingSet`: standard numbering $W_e$ of
  c.e. sets of natural numbers and bridge to `Nat.Partrec.diagonalHaltingSet`.
-/

public section

namespace PaperLib

open Encodable Denumerable Nat.Partrec

/-! ### Closure calculus for computable and c.e. predicates -/

namespace ComputablePred

section

variable {α : Type*} [Primcodable α]

/-- Membership in the empty set is a computable predicate. -/
theorem empty : ComputablePred (· ∈ (∅ : Set α)) :=
  (Computable.const false).computablePred

/-- Membership in the universal set is a computable predicate. -/
theorem univ : ComputablePred (· ∈ (Set.univ : Set α)) :=
  (Computable.const true).computablePred

/-- Computable predicates are closed under disjunction. -/
protected theorem or {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  exact Computable.computablePred <| (Primrec.or.to_comp.comp hp hq).of_eq fun a ↦ by simp

/-- Membership in any finite subset of a `Primcodable` type is a computable predicate. -/
theorem finite {s : Set α} (hs : s.Finite) : ComputablePred (· ∈ s) := by
  let u : ℕ := Finset.equivBitIndices.symm (hs.image encode).toFinset
  have hmem : ComputablePred fun a : α ↦ encode a ∈ Finset.equivBitIndices u :=
    (Primrec.mem_equivBitIndices.comp (Primrec.const u) Primrec.encode).computablePred
  refine hmem.of_eq fun a ↦ ?_
  simp [u, encode_injective.mem_set_image]

private lemma of_symmDiff_finite {A B : Set α} (h : (symmDiff A B).Finite)
    (hA : ComputablePred (· ∈ A)) : ComputablePred (· ∈ B) := by
  have h1 : (A \ B).Finite := h.subset (by rw [Set.symmDiff_def]; exact Set.subset_union_left)
  have h2 : (B \ A).Finite := h.subset (by rw [Set.symmDiff_def]; exact Set.subset_union_right)
  refine (ComputablePred.or (hA.and (finite h1).not) (finite h2)).of_eq fun a ↦ ?_
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;> simp [haA, haB]

/-- Computability of set membership is invariant under finite symmetric difference. -/
theorem congr_symmDiff_finite {A B : Set α} (h : (symmDiff A B).Finite) :
    ComputablePred (· ∈ A) ↔ ComputablePred (· ∈ B) :=
  ⟨of_symmDiff_finite h, of_symmDiff_finite (symmDiff_comm A B ▸ h)⟩

end

end ComputablePred

namespace REPred

section

variable {α β : Type*} [Primcodable α] [Primcodable β]

private lemma exists_domStage_code {R : α → Prop} (hR : REPred R) :
    ∃ c : Code, ∀ a, R a ↔ ∃ s, encode a ∈ c.domStage s := by
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp
    (show REPred fun n : ℕ ↦ (decode (α := α) n).elim False R from
      (Computable.decode.ofOption.bind (hR.comp Computable.snd).to₂).dom_re.of_eq fun n ↦ by
        cases decode (α := α) n <;> simp [Part.assert])
  refine ⟨c, fun a ↦ ?_⟩
  have h1 := hc (encode a)
  rw [encodek, Option.elim_some] at h1
  exact h1.trans c.exists_mem_domStage_iff.symm

/-- The identically false predicate is computably enumerable. -/
protected theorem false : REPred (Function.const α False) :=
  ComputablePred.empty.to_re

/-- The identically true predicate is computably enumerable. -/
protected theorem true : REPred (Function.const α True) :=
  ComputablePred.univ.to_re

/-- Membership in the empty set is computably enumerable. -/
theorem empty : REPred (· ∈ (∅ : Set α)) :=
  ComputablePred.empty.to_re

/-- Membership in the universal set is computably enumerable. -/
theorem univ : REPred (· ∈ (Set.univ : Set α)) :=
  ComputablePred.univ.to_re

/-- Membership in any finite subset of a `Primcodable` type is computably enumerable. -/
theorem finite {s : Set α} (hs : s.Finite) : REPred (· ∈ s) :=
  (ComputablePred.finite hs).to_re

private lemma of_symmDiff_finite {A B : Set α} (h : (symmDiff A B).Finite)
    (hA : REPred (· ∈ A)) : REPred (· ∈ B) := by
  have h1 : (A \ B).Finite := h.subset (by rw [Set.symmDiff_def]; exact Set.subset_union_left)
  have h2 : (B \ A).Finite := h.subset (by rw [Set.symmDiff_def]; exact Set.subset_union_right)
  refine ((hA.and (ComputablePred.finite h1).not.to_re).or (finite h2)).of_eq fun a ↦ ?_
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;> simp [haA, haB]

/-- Computable enumerability of set membership is invariant under finite symmetric difference. -/
theorem congr_symmDiff_finite {A B : Set α} (h : (symmDiff A B).Finite) :
    REPred (· ∈ A) ↔ REPred (· ∈ B) :=
  ⟨of_symmDiff_finite h, of_symmDiff_finite (symmDiff_comm A B ▸ h)⟩

/-- Computably enumerable predicates are closed under finite intersections indexed by a `Finset`. -/
theorem biInter_finset {ι : Type*} (s : Finset ι) {P : ι → α → Prop}
    (hP : ∀ i ∈ s, REPred (P i)) : REPred fun a ↦ ∀ i ∈ s, P i a := by
  classical
  induction s using Finset.induction with
  | empty => exact REPred.true.of_eq fun _ ↦ by simp
  | insert j t _ ih =>
    have hj : REPred (P j) := hP j (Finset.mem_insert_self j t)
    have ht : REPred fun a ↦ ∀ i ∈ t, P i a :=
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    exact (hj.and ht).of_eq fun a ↦ (Finset.forall_mem_insert j t fun i ↦ P i a).symm

/-- Computably enumerable predicates are closed under finite unions indexed by a `Finset`. -/
theorem biUnion_finset {ι : Type*} (s : Finset ι) {P : ι → α → Prop}
    (hP : ∀ i ∈ s, REPred (P i)) : REPred fun a ↦ ∃ i ∈ s, P i a := by
  classical
  induction s using Finset.induction with
  | empty => exact REPred.false.of_eq fun _ ↦ by simp
  | insert j t _ ih =>
    have hj : REPred (P j) := hP j (Finset.mem_insert_self j t)
    have ht : REPred fun a ↦ ∃ i ∈ t, P i a :=
      ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    exact (hj.or ht).of_eq fun a ↦ (Finset.exists_mem_insert j t fun i ↦ P i a).symm

/-- Computably enumerable relations are closed under bounded universal quantification along a
computable list-valued map. -/
theorem forall_mem_list {l : α → List β} {R : α × β → Prop} (hl : Computable l) (hR : REPred R) :
    REPred fun a ↦ ∀ b ∈ l a, R (a, b) := by
  obtain ⟨c, hc⟩ := exists_domStage_code hR
  have hmat : ComputablePred fun p : α × ℕ ↦ ∀ b ∈ l p.1, encode (p.1, b) ∈ c.domStage p.2 := by
    have hrel : PrimrecRel fun (L : List β) (p : α × ℕ) ↦
        ∀ b ∈ L, encode (p.1, b) ∈ c.domStage p.2 :=
      PrimrecRel.forall_mem_list
        (Code.primrecRel_mem_domStage.comp
          ((Primrec.const c).pair (Primrec.snd.comp Primrec.snd))
          (Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)))
    exact (hrel.decide.to_comp.comp (hl.comp Computable.fst) Computable.id).computablePred.of_eq
      fun p ↦ by simp
  refine (ComputablePred.rePred_exists
    (p := fun a s ↦ ∀ b ∈ l a, encode (a, b) ∈ c.domStage s) hmat).of_eq fun a ↦ ?_
  constructor
  · rintro ⟨s, hs⟩ b hb
    exact (hc (a, b)).mpr ⟨s, hs b hb⟩
  · intro hall
    have hlist : ∀ L : List β, (∀ b ∈ L, ∃ s, encode (a, b) ∈ c.domStage s) →
        ∃ s, ∀ b ∈ L, encode (a, b) ∈ c.domStage s := by
      intro L
      induction L with
      | nil => exact fun _ ↦ ⟨0, by simp⟩
      | cons b bs ih =>
        intro hex
        obtain ⟨s₁, hs₁⟩ := hex b List.mem_cons_self
        obtain ⟨s₂, hs₂⟩ := ih fun b' hb' ↦ hex b' (List.mem_cons_of_mem b hb')
        refine ⟨max s₁ s₂, fun b' hb' ↦ ?_⟩
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact c.monotone_domStage (le_max_left _ _) hs₁
        · exact c.monotone_domStage (le_max_right _ _) (hs₂ b' hb')
    exact hlist (l a) fun b hb ↦ (hc (a, b)).mp (hall b hb)

/-- Computably enumerable relations are closed under bounded existential quantification along a
computable list-valued map. -/
theorem exists_mem_list {l : α → List β} {R : α × β → Prop} (hl : Computable l) (hR : REPred R) :
    REPred fun a ↦ ∃ b ∈ l a, R (a, b) := by
  obtain ⟨c, hc⟩ := exists_domStage_code hR
  have hmat : ComputablePred fun p : α × ℕ ↦ ∃ b ∈ l p.1, encode (p.1, b) ∈ c.domStage p.2 := by
    have hrel : PrimrecRel fun (L : List β) (p : α × ℕ) ↦
        ∃ b ∈ L, encode (p.1, b) ∈ c.domStage p.2 :=
      PrimrecRel.exists_mem_list
        (Code.primrecRel_mem_domStage.comp
          ((Primrec.const c).pair (Primrec.snd.comp Primrec.snd))
          (Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)))
    exact (hrel.decide.to_comp.comp (hl.comp Computable.fst) Computable.id).computablePred.of_eq
      fun p ↦ by simp
  refine (ComputablePred.rePred_exists
    (p := fun a s ↦ ∃ b ∈ l a, encode (a, b) ∈ c.domStage s) hmat).of_eq fun a ↦ ?_
  constructor
  · rintro ⟨s, b, hb, hs⟩
    exact ⟨b, hb, (hc (a, b)).mpr ⟨s, hs⟩⟩
  · rintro ⟨b, hb, hRab⟩
    obtain ⟨s, hs⟩ := (hc (a, b)).mp hRab
    exact ⟨s, b, hb, hs⟩

/-- Computably enumerable relations are closed under existential projection over any `Primcodable`
type. -/
theorem exists_primcodable {R : α × β → Prop} (hR : REPred R) :
    REPred fun a ↦ ∃ b : β, R (a, b) := by
  obtain ⟨c, hc⟩ := exists_domStage_code hR
  have hmat : ComputablePred fun p : α × ℕ ↦
      ∃ b : β, decode (α := β) p.2.unpair.1 = some b ∧
        encode (p.1, b) ∈ c.domStage p.2.unpair.2 :=
    ComputablePred.exists_eq_some_and
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      ((Code.primrecRel_mem_domStage.comp
        ((Primrec.const c).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).computablePred)
  refine (ComputablePred.rePred_exists
    (p := fun a k ↦ ∃ b : β, decode (α := β) k.unpair.1 = some b ∧
      encode (a, b) ∈ c.domStage k.unpair.2) hmat).of_eq fun a ↦ ?_
  constructor
  · rintro ⟨k, b, -, hs⟩
    exact ⟨b, (hc (a, b)).mpr ⟨k.unpair.2, hs⟩⟩
  · rintro ⟨b, hRab⟩
    obtain ⟨s, hs⟩ := (hc (a, b)).mp hRab
    exact ⟨Nat.pair (encode b) s, b, by simp [encodek], by simpa using hs⟩

/-- Preimage of a computably enumerable predicate along a partial computable map is computably
enumerable. -/
theorem preimage_partrec {f : α →. β} {Q : β → Prop} (hf : Partrec f) (hQ : REPred Q) :
    REPred fun a ↦ ∃ b ∈ f a, Q b := by
  refine (hf.bind (hQ.comp Computable.snd).to₂).dom_re.of_eq fun a ↦ ?_
  simp [Part.dom_iff_mem, Part.assert]

/-- Preimage of a computably enumerable predicate along a total computable map is computably
enumerable. -/
theorem preimage {f : α → β} {Q : β → Prop} (hf : Computable f) (hQ : REPred Q) :
    REPred fun a ↦ Q (f a) :=
  hQ.comp hf

/-- Direct image of a computably enumerable predicate under a partial computable map is computably
enumerable. -/
theorem image_partrec {P : α → Prop} {f : α →. β} (hP : REPred P) (hf : Partrec f) :
    REPred fun b ↦ ∃ a, P a ∧ b ∈ f a := by
  have heq : REPred fun q : β × β ↦ encode q.1 = encode q.2 :=
    ((Primrec.eq.comp (Primrec.encode.comp Primrec.fst)
      (Primrec.encode.comp Primrec.snd)).computablePred).to_re
  have hgraph : REPred fun p : β × α ↦ p.1 ∈ f p.2 := by
    refine (preimage_partrec ((hf.comp Computable.snd).map
      ((Computable.fst.comp Computable.fst).pair Computable.snd).to₂) heq).of_eq fun ⟨b, a⟩ ↦ ?_
    simp [encode_injective.eq_iff, eq_comm]
  exact exists_primcodable ((preimage Computable.snd hP).and hgraph)

/-- Direct image of a computably enumerable predicate under a total computable map is computably
enumerable. -/
theorem image {P : α → Prop} {f : α → β} (hP : REPred P) (hf : Computable f) :
    REPred fun b ↦ ∃ a, P a ∧ f a = b :=
  (image_partrec hP hf.partrec).of_eq fun b ↦ by simp [eq_comm]

/-! ### Uniform selection and the Kleene--Post graph theorem -/

/-- Uniform selection for computably enumerable binary relations: every c.e. relation on `α × β`
admits a partial computable uniformizing selector. -/
theorem exists_partrec_selector {R : α → β → Prop}
    (hR : REPred fun p : α × β ↦ R p.1 p.2) :
    ∃ sel : α →. β, Partrec sel ∧ (∀ a b, b ∈ sel a → R a b) ∧
      ∀ a, (sel a).Dom ↔ ∃ b, R a b := by
  obtain ⟨c, hc⟩ := exists_domStage_code hR
  let check (q : (α × ℕ) × β) : Option β :=
    cond (Code.evaln q.1.2.unpair.2 c (encode (q.1.1, q.2))).isSome (some q.2) Option.none
  have hcheck : Computable₂ fun (p : α × ℕ) (b : β) ↦ check (p, b) :=
    Computable.to₂ <| Computable.cond
      (Code.primrec₂_evaln_isSome.comp
        ((Primrec.const c).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).to_comp
      (Computable.option_some.comp Computable.snd) (Computable.const Option.none)
  let step (a : α) (k : ℕ) : Option β :=
    (decode (α := β) k.unpair.1).bind fun b ↦ check ((a, k), b)
  have hstep : Computable₂ step :=
    Computable.to₂ <| Computable.option_bind
      (Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
      hcheck
  have hstep_iff : ∀ a k b, step a k = some b ↔
      decode (α := β) k.unpair.1 = some b ∧ encode (a, b) ∈ c.domStage k.unpair.2 := by
    intro a k b
    simp only [step, check, Option.bind_eq_some_iff, Code.mem_domStage]
    constructor
    · rintro ⟨b', hb', hc'⟩
      cases hsome : (Code.evaln k.unpair.2 c (encode (a, b'))).isSome <;>
        rw [hsome] at hc'
      · cases hc'
      · injection hc' with hbb
        subst hbb
        exact ⟨hb', hsome⟩
    · rintro ⟨hb, hsome⟩
      exact ⟨b, hb, by rw [hsome]; rfl⟩
  refine ⟨fun a ↦ Nat.rfindOpt (step a), Partrec.rfindOpt hstep, ?_, ?_⟩
  · intro a b hb
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
    exact (hc (a, b)).mpr ⟨k.unpair.2, ((hstep_iff a k b).mp hk).2⟩
  · intro a
    rw [Nat.rfindOpt_dom]
    constructor
    · rintro ⟨k, b, hb⟩
      exact ⟨b, (hc (a, b)).mpr ⟨k.unpair.2, ((hstep_iff a k b).mp hb).2⟩⟩
    · rintro ⟨b, hab⟩
      obtain ⟨s, hs⟩ := (hc (a, b)).mp hab
      exact ⟨Nat.pair (encode b) s, b,
        (hstep_iff a (Nat.pair (encode b) s) b).mpr
          ⟨by simp [encodek], by simpa using hs⟩⟩

end

end REPred

section GraphAndRange

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Kleene--Post graph theorem for partial functions: a partial map `f : α →. β` between
`Primcodable` types is partial computable if and only if its graph is computably enumerable. -/
theorem partrec_iff_rePred_graph {f : α →. β} :
    Partrec f ↔ REPred fun p : α × β ↦ p.2 ∈ f p.1 := by
  constructor
  · intro hf
    have heq : REPred fun q : β × β ↦ encode q.1 = encode q.2 :=
      ((Primrec.eq.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)).computablePred).to_re
    refine (REPred.preimage_partrec ((hf.comp Computable.fst).map
      (Computable.snd.pair (Computable.snd.comp Computable.fst)).to₂) heq).of_eq fun ⟨a, b⟩ ↦ ?_
    simp [encode_injective.eq_iff]
  · intro hgraph
    obtain ⟨sel, hsel, hsound, hdom⟩ :=
      REPred.exists_partrec_selector (R := fun a b ↦ b ∈ f a) hgraph
    refine hsel.of_eq fun a ↦ Part.ext fun b ↦ ⟨hsound a b, fun hb ↦ ?_⟩
    obtain ⟨b', hb'⟩ := Part.dom_iff_mem.mp ((hdom a).mpr ⟨b, hb⟩)
    exact Part.mem_unique (hsound a b' hb') hb ▸ hb'

/-- Kleene--Post graph theorem for total functions: a map `f : α → β` between `Primcodable` types is
computable if and only if its graph is computably enumerable. -/
theorem computable_iff_rePred_graph {f : α → β} :
    Computable f ↔ REPred fun p : α × β ↦ f p.1 = p.2 := by
  rw [Computable, partrec_iff_rePred_graph]
  exact ⟨fun h ↦ h.of_eq fun p ↦ by simp [eq_comm],
    fun h ↦ h.of_eq fun p ↦ by simp [eq_comm]⟩

/-! ### Range, injective, and strictly increasing enumerations -/

/-- A subset `A` of a `Primcodable` type is computably enumerable if and only if it is the range of
some partial computable map `ℕ →. α`. -/
theorem rePred_iff_exists_partrec_range {A : Set α} :
    REPred (· ∈ A) ↔ ∃ f : ℕ →. α, Partrec f ∧ {a | ∃ n, a ∈ f n} = A := by
  constructor
  · intro hA
    let f : ℕ →. α := fun n ↦
      (decode (α := α) n : Part α).bind fun a ↦
        (Part.assert (a ∈ A) fun _ ↦ Part.some ()).map fun _ ↦ a
    have hf : Partrec f :=
      Computable.decode.ofOption.bind
        ((hA.comp Computable.snd).map (Computable.snd.comp Computable.fst).to₂).to₂
    refine ⟨f, hf, Set.ext fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, f, Part.mem_bind_iff, Part.mem_coe, Option.mem_def,
      Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff]
    constructor
    · rintro ⟨_, a', -, ⟨_, ⟨ha', _⟩, rfl⟩⟩
      exact ha'
    · intro ha
      exact ⟨encode a, a, encodek a, ⟨(), ⟨ha, trivial⟩, rfl⟩⟩
  · rintro ⟨f, hf, rfl⟩
    exact (REPred.image_partrec REPred.true hf).of_eq fun a ↦ by simp

/-- A nonempty subset `A` of a `Primcodable` type is computably enumerable if and only if it is the
range of some total computable map `ℕ → α`. -/
theorem rePred_iff_exists_computable_range {A : Set α} (hA : A.Nonempty) :
    REPred (· ∈ A) ↔ ∃ g : ℕ → α, Computable g ∧ Set.range g = A := by
  constructor
  · intro hre
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨c, hc⟩ := REPred.exists_domStage_code hre
    let step : ℕ × α → α := fun p ↦
      cond (Code.evaln p.1.unpair.2 c (encode p.2)).isSome p.2 a₀
    have hstep : Computable₂ fun (k : ℕ) (a : α) ↦ step (k, a) :=
      Computable.to₂ <| Computable.cond
        ((Code.primrec₂_evaln_isSome.comp
          ((Primrec.const c).pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.encode.comp Primrec.snd)).to_comp)
        Computable.snd (Computable.const a₀)
    let g : ℕ → α := fun k ↦
      Option.casesOn (decode (α := α) k.unpair.1) a₀ fun a ↦ step (k, a)
    have hg : Computable g :=
      Computable.option_casesOn
        (Computable.decode.comp (Computable.fst.comp Computable.unpair))
        (Computable.const a₀) hstep
    refine ⟨g, hg, Set.ext fun a ↦ ?_⟩
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      cases hdec : decode (α := α) k.unpair.1 with
      | none => simpa [g, hdec] using ha₀
      | some a' =>
        cases hsome : (Code.evaln k.unpair.2 c (encode a')).isSome
        · simpa [g, step, hdec, hsome] using ha₀
        · have hval : g k = a' := by simp [g, step, hdec, hsome]
          rw [hval]
          exact (hc a').mpr ⟨k.unpair.2, c.mem_domStage.mpr hsome⟩
    · intro ha
      obtain ⟨s, hs⟩ := (hc a).mp ha
      refine ⟨Nat.pair (encode a) s, ?_⟩
      have hsome : (Code.evaln s c (encode a)).isSome = true := c.mem_domStage.mp hs
      simp [g, step, encodek, hsome]
  · rintro ⟨g, hg, rfl⟩
    exact (REPred.image REPred.true hg).of_eq fun a ↦ by simp

/-- A subset `A` of a `Primcodable` type is computably enumerable if and only if either `A = ∅` or
`A` is the range of some total computable map `ℕ → α`. -/
theorem rePred_iff_eq_empty_or_exists_computable_range {A : Set α} :
    REPred (· ∈ A) ↔ A = ∅ ∨ ∃ g : ℕ → α, Computable g ∧ Set.range g = A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [true_or, iff_true]
    exact REPred.empty
  · simp only [hA.ne_empty, false_or]
    exact rePred_iff_exists_computable_range hA

/-- A subset `A` of a `Primcodable` type is both computably enumerable and infinite if and only if
it is the range of an injective computable map `ℕ → α`. -/
theorem rePred_and_infinite_iff_exists_injective_computable_range {A : Set α} :
    (REPred (· ∈ A) ∧ A.Infinite) ↔
      ∃ g : ℕ → α, Function.Injective g ∧ Computable g ∧ Set.range g = A := by
  constructor
  · rintro ⟨hre, hinf⟩
    obtain ⟨f, hf, hrange⟩ := (rePred_iff_exists_computable_range hinf.nonempty).mp hre
    have hex : ∀ L : List ℕ, ∃ m : ℕ, encode (f m) ∉ L := by
      intro L
      by_contra! hall
      have hsub : encode '' A ⊆ (L.toFinset : Set ℕ) := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨m, rfl⟩ := hrange ▸ ha
        exact List.mem_toFinset.mpr (hall m)
      exact (hinf.image encode_injective.injOn) (L.toFinset.finite_toSet.subset hsub)
    have hmemL : ComputablePred fun p : List ℕ × ℕ ↦ encode (f p.2) ∉ p.1 := by
      have hin : PrimrecRel fun (L : List ℕ) (x : ℕ) ↦ x ∈ L :=
        (PrimrecRel.exists_mem_list Primrec.eq.primrecRel).of_eq fun L x ↦ by simp [eq_comm]
      exact ((hin.decide.to_comp.comp Computable.fst
        (Computable.encode.comp (hf.comp Computable.snd))).computablePred.of_eq
          fun p ↦ by simp).not
    let decMemL : DecidableRel (fun L : List ℕ ↦ fun m : ℕ ↦ encode (f m) ∉ L) :=
      fun L m ↦ inferInstance
    let nu : List ℕ → ℕ := fun L ↦ @Nat.find _ (decMemL L) (hex L)
    have hnu : Computable nu := @Computable.find _ _ _ decMemL hmemL hex
    let hist : ℕ → List ℕ := fun n ↦
      Nat.rec [] (fun _ L ↦ encode (f (nu L)) :: L) n
    have hhist : Computable hist :=
      Computable.nat_rec Computable.id (Computable.const [])
        (Computable.list_cons.comp
          (Computable.encode.comp (hf.comp (hnu.comp (Computable.snd.comp Computable.snd))))
          (Computable.snd.comp Computable.snd)).to₂
    let g : ℕ → α := fun n ↦ f (nu (hist n))
    have hg : Computable g := hf.comp (hnu.comp hhist)
    have hmem_hist : ∀ {i j : ℕ}, i < j → encode (g i) ∈ hist j := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => exact List.mem_cons_self
      | succ _ _ ih => exact List.mem_cons_of_mem _ ih
    have hinj : Function.Injective g := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hmemj : encode (g j) ∈ hist j := hij ▸ hmem_hist hlt
        exact False.elim ((@Nat.find_spec _ (decMemL (hist j)) (hex (hist j))) hmemj)
      · rfl
      · have hmemi : encode (g i) ∈ hist i := hij.symm ▸ hmem_hist hgt
        exact False.elim ((@Nat.find_spec _ (decMemL (hist i)) (hex (hist i))) hmemi)
    refine ⟨g, hinj, hg, Set.ext fun a ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨n, rfl⟩
      rw [← hrange]
      exact ⟨nu (hist n), rfl⟩
    · intro ha
      obtain ⟨m, rfl⟩ := hrange ▸ ha
      by_contra hnot
      have hnot_hist : ∀ n : ℕ, encode (f m) ∉ hist n := by
        intro n
        induction n with
        | zero => simp [hist]
        | succ n ih =>
          simp only [hist, List.mem_cons, encode_injective.eq_iff, not_or]
          exact ⟨fun heq ↦ hnot ⟨n, heq.symm⟩, ih⟩
      have hle : ∀ n : ℕ, nu (hist n) ≤ m := fun n ↦
        not_lt.mp fun hlt ↦ @Nat.find_min _ (decMemL (hist n)) (hex (hist n)) m hlt (hnot_hist n)
      let φ : Fin (m + 2) → Fin (m + 1) := fun i ↦ ⟨nu (hist i.val), Nat.lt_succ_of_le (hle i.val)⟩
      obtain ⟨i, j, hij, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
      exact hij (Fin.ext (hinj (congrArg f (Fin.mk.inj hφ))))
  · rintro ⟨g, hinj, hg, rfl⟩
    exact ⟨(rePred_iff_eq_empty_or_exists_computable_range (A := Set.range g)).mpr
      (Or.inr ⟨g, hg, rfl⟩), Set.infinite_range_of_injective hinj⟩

/-- A subset `A ⊆ ℕ` is both computable and infinite if and only if it is the range of a strictly
increasing computable map `ℕ → ℕ`. -/
theorem computablePred_and_infinite_iff_exists_strictMono_computable_range {A : Set ℕ} :
    (ComputablePred (· ∈ A) ∧ A.Infinite) ↔
      ∃ g : ℕ → ℕ, StrictMono g ∧ Computable g ∧ Set.range g = A := by
  constructor
  · rintro ⟨hA, hinf⟩
    let decA : DecidablePred (· ∈ A) := hA.choose
    let decRel : DecidableRel (fun b m : ℕ ↦ b ≤ m ∧ m ∈ A) :=
      fun b m ↦ @instDecidableAnd _ _ (Nat.decLe b m) (decA m)
    have hex : ∀ b : ℕ, ∃ m : ℕ, b ≤ m ∧ m ∈ A := fun b ↦
      let ⟨m, hm, hgt⟩ := hinf.exists_gt b
      ⟨m, hgt.le, hm⟩
    have hpred : ComputablePred fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ p.2 ∈ A :=
      ((Primrec.nat_le.comp Primrec.fst Primrec.snd).computablePred).and
        (ComputablePred.computable_of_manyOneReducible
          ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩ hA)
    let next : ℕ → ℕ := fun b ↦ @Nat.find _ (decRel b) (hex b)
    have hnext : Computable next := @Computable.find _ _ _ decRel hpred hex
    let g : ℕ → ℕ := fun n ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) n
    have hg_comp : Computable g :=
      Computable.nat_rec Computable.id (Computable.const (next 0))
        (hnext.comp (Computable.succ.comp (Computable.snd.comp Computable.snd))).to₂
    have hg_mono : StrictMono g :=
      strictMono_nat_of_lt_succ fun n ↦ (@Nat.find_spec _ (decRel (g n + 1)) (hex (g n + 1))).1
    have hg_mem : ∀ n, g n ∈ A := by
      intro n
      cases n <;> exact (@Nat.find_spec _ (decRel _) (hex _)).2
    refine ⟨g, hg_mono, hg_comp, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨n, rfl⟩
      exact hg_mem n
    · intro hx
      let decCov : DecidablePred (fun k : ℕ ↦ x < g k) := fun k ↦ Nat.decLt x (g k)
      have hcov : ∃ k : ℕ, x < g k :=
        ⟨x + 1, (Nat.lt_succ_self x).trans_le (hg_mono.id_le (x + 1))⟩
      have hk_spec : x < g (@Nat.find _ decCov hcov) := @Nat.find_spec _ decCov hcov
      rcases hk : @Nat.find _ decCov hcov with _ | n
      · rw [hk] at hk_spec
        exact (@Nat.find_min _ (decRel 0) (hex 0) x hk_spec ⟨Nat.zero_le x, hx⟩).elim
      · have hlt_find : n < @Nat.find _ decCov hcov := by omega
        have hmin : ¬ x < g n := @Nat.find_min _ decCov hcov n hlt_find
        rcases (not_lt.mp hmin).eq_or_lt with rfl | hlt
        · exact ⟨n, rfl⟩
        · rw [hk] at hk_spec
          exact (@Nat.find_min _ (decRel (g n + 1)) (hex (g n + 1)) x hk_spec
            ⟨Nat.succ_le_of_lt hlt, hx⟩).elim
  · rintro ⟨g, hmono, hg, rfl⟩
    refine ⟨?_, Set.infinite_range_of_injective hmono.injective⟩
    have hrel : ComputablePred fun p : ℕ × ℕ ↦ g p.2 = p.1 :=
      (Primrec.eq.decide.to_comp.comp (hg.comp Computable.snd) Computable.fst).computablePred.of_eq
        fun p ↦ by simp
    have hlt := ComputablePred.exists_lt (p := fun x n ↦ g n = x) hrel
    refine (ComputablePred.computable_of_manyOneReducible
      ⟨fun x : ℕ ↦ (x, x + 1), Computable.id.pair Computable.succ, fun _ ↦ Iff.rfl⟩ hlt).of_eq
      fun x ↦ ?_
    simp only [Set.mem_range]
    exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩,
      fun ⟨n, hn⟩ ↦ ⟨n, Nat.lt_succ_of_le (hn ▸ hmono.id_le n), hn⟩⟩

/-- Every infinite computably enumerable subset `A` of a `Primcodable` type contains an infinite
computable subset `B ⊆ A`. -/
theorem REPred.exists_computablePred_infinite_subset {A : Set α} (hA : REPred (· ∈ A))
    (hinf : A.Infinite) : ∃ B : Set α, B ⊆ A ∧ ComputablePred (· ∈ B) ∧ B.Infinite := by
  have hreE : REPred (· ∈ encode '' A) :=
    (REPred.image hA Computable.encode).of_eq fun n ↦ Iff.rfl
  have hinfE : (encode '' A).Infinite := hinf.image encode_injective.injOn
  obtain ⟨f, hf, hrange⟩ := (rePred_iff_exists_computable_range hinfE.nonempty).mp hreE
  have hex : ∀ b : ℕ, ∃ k : ℕ, b < f k := by
    intro b
    obtain ⟨y, hy, hgt⟩ := hinfE.exists_gt b
    obtain ⟨k, rfl⟩ := hrange ▸ hy
    exact ⟨k, hgt⟩
  have hpred : ComputablePred fun p : ℕ × ℕ ↦ p.1 < f p.2 :=
    (Primrec.nat_lt.decide.to_comp.comp Computable.fst
      (hf.comp Computable.snd)).computablePred.of_eq fun p ↦ by simp
  let decLtF : DecidableRel (fun b k : ℕ ↦ b < f k) := fun b k ↦ Nat.decLt b (f k)
  let tau : ℕ → ℕ := fun b ↦ f (@Nat.find _ (decLtF b) (hex b))
  have htau : Computable tau := hf.comp (@Computable.find _ _ _ decLtF hpred hex)
  let g : ℕ → ℕ := fun n ↦ Nat.rec (f 0) (fun _ prev ↦ tau prev) n
  have hg_comp : Computable g :=
    Computable.nat_rec Computable.id (hf.comp (Computable.const 0))
      (htau.comp (Computable.snd.comp Computable.snd)).to₂
  have hg_mono : StrictMono g :=
    strictMono_nat_of_lt_succ fun n ↦ @Nat.find_spec _ (decLtF (g n)) (hex (g n))
  have hg_sub : Set.range g ⊆ encode '' A := by
    rintro _ ⟨n, rfl⟩
    rw [← hrange]
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ n => exact ⟨@Nat.find _ (decLtF (g n)) (hex (g n)), rfl⟩
  have hB₀ : ComputablePred (· ∈ Set.range g) :=
    (computablePred_and_infinite_iff_exists_strictMono_computable_range.mpr
      ⟨g, hg_mono, hg_comp, rfl⟩).1
  refine ⟨encode ⁻¹' Set.range g, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', ha', heq⟩ := hg_sub ha
    exact encode_injective heq ▸ ha'
  · exact ComputablePred.computable_of_manyOneReducible
      ⟨encode, Computable.encode, fun _ ↦ Iff.rfl⟩ hB₀
  · intro hfin
    refine Set.infinite_range_of_injective hg_mono.injective
      ((hfin.image (encode (α := α))).subset fun y hy ↦ ?_)
    obtain ⟨a, _, rfl⟩ := hg_sub hy
    exact ⟨a, hy, rfl⟩

end GraphAndRange

/-! ### Canonical domain numbering, padding, finite-set codes, and injective fixed points -/

namespace Nat.Partrec.Code

open _root_.Nat.Partrec.Code

/-- The stage limit of `c.domStage` equals `c.domSet` on `ℕ`. -/
theorem stageLimit_domStage_eq_domSet (c : Code) :
    TauCeti.Enumeration.stageLimit c.domStage = c.domSet (α := ℕ) :=
  c.stageLimit_domStage.trans c.domSet_nat.symm

/-- Iterated syntactic padding `iterPad c k`, applying `Code.pad · 0` `k` times. -/
def iterPad (c : Code) : ℕ → Code
  | 0 => c
  | k + 1 => (iterPad c k).pad 0

/-- Definitional unfolding of `PaperLib.Nat.Partrec.Code.iterPad`. -/
theorem iterPad_def (c : Code) (k : ℕ) :
    iterPad c k = _root_.Nat.rec c (fun _ d ↦ d.pad 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterPad, ← ih]

/-- Zero steps of `iterPad` leave `c` unchanged. -/
@[simp, grind =]
theorem iterPad_zero (c : Code) : iterPad c 0 = c := (rfl)

/-- One additional step of `iterPad` pads the previous code with tag `0`. -/
@[simp, grind =]
theorem iterPad_succ (c : Code) (k : ℕ) : iterPad c (k + 1) = (iterPad c k).pad 0 := (rfl)

/-- Iterated syntactic padding `iterPad` is primitive recursive in both arguments. -/
theorem primrec₂_iterPad : Primrec₂ iterPad :=
  (Primrec.nat_rec' Primrec.snd Primrec.fst
    (primrec₂_pad.comp (Primrec.snd.comp Primrec.snd) (_root_.Primrec.const 0)).to₂).to₂.of_eq
    fun c k ↦ by induction k <;> simp [iterPad, *]

/-- Iterated syntactic padding preserves the evaluated partial function `eval`. -/
@[simp, grind =]
theorem eval_iterPad (c : Code) (k : ℕ) : (iterPad c k).eval = c.eval := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterPad_succ, eval_pad_eq, ih]

/-- Iterated syntactic padding strictly increases the Gödel encoding with respect to `k`. -/
theorem strictMono_encode_iterPad (c : Code) : StrictMono fun k ↦ encode (iterPad c k) :=
  strictMono_nat_of_lt_succ fun k ↦ (iterPad c k).encode_lt_encode_pad 0

/-- Every computable sequence of codes `f : ℕ → Code` admits an evaluation-equivalent computable
sequence `g : ℕ → Code` whose numerical encodings are strictly increasing. -/
theorem exists_strictMono_encode_computable_eq_eval {f : ℕ → Code} (hf : Computable f) :
    ∃ g : ℕ → Code, Computable g ∧ StrictMono (fun n ↦ encode (g n)) ∧
      ∀ n, (g n).eval = (f n).eval := by
  let g : ℕ → Code := fun n ↦
    _root_.Nat.rec (f 0) (fun m prev ↦ iterPad (f (m + 1)) (encode prev + 1)) n
  have hg : Computable g :=
    Computable.nat_rec Computable.id (hf.comp (Computable.const 0))
      (primrec₂_iterPad.to_comp.comp
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
        (Computable.succ.comp (Computable.encode.comp (Computable.snd.comp Computable.snd)))).to₂
  refine ⟨g, hg, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · have hle : encode (g n) + 1 ≤ encode (iterPad (f (n + 1)) (encode (g n) + 1)) :=
      (strictMono_encode_iterPad (f (n + 1))).id_le _
    exact (_root_.Nat.lt_succ_self (encode (g n))).trans_le hle
  · cases n with
    | zero => rfl
    | succ n => exact eval_iterPad (f (n + 1)) (encode (g n) + 1)

private lemma exists_finsetDomBaseCode :
    ∃ c₀ : Code, ∀ u x : ℕ, (c₀.eval (_root_.Nat.pair u x)).Dom ↔ x ∈ Finset.equivBitIndices u := by
  have hp : ComputablePred fun p : ℕ ↦ p.unpair.2 ∈ Finset.equivBitIndices p.unpair.1 :=
    (Primrec.mem_equivBitIndices.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).computablePred
  obtain ⟨c₀, hc₀⟩ :=
    exists_code.mp (Partrec.nat_iff.mp (hp.to_re.map (Computable.const 0).to₂))
  refine ⟨c₀, fun u x ↦ ?_⟩
  rw [hc₀]
  simp [Part.assert]

/-- Primitive recursive code constructor sending each binary finite-set code `u` to a code whose
domain on `ℕ` is `Finset.equivBitIndices u`. -/
noncomputable def finsetDomCode (u : ℕ) : Code := exists_finsetDomBaseCode.choose.curry u

/-- `finsetDomCode` is primitive recursive. -/
theorem primrec_finsetDomCode : _root_.Primrec finsetDomCode :=
  primrec₂_curry.comp (_root_.Primrec.const _) _root_.Primrec.id

/-- `finsetDomCode` is computable. -/
theorem computable_finsetDomCode : Computable finsetDomCode := primrec_finsetDomCode.to_comp

/-- Evaluation of `finsetDomCode u` halts on `x` if and only if `x ∈ Finset.equivBitIndices u`. -/
@[simp, grind =]
theorem eval_finsetDomCode_dom {u x : ℕ} :
    ((finsetDomCode u).eval x).Dom ↔ x ∈ Finset.equivBitIndices u := by
  rw [finsetDomCode, eval_curry]
  exact exists_finsetDomBaseCode.choose_spec u x

/-- Membership in `(finsetDomCode u).domSet` on `ℕ` coincides with membership in
`Finset.equivBitIndices u`. -/
@[grind =]
theorem mem_domSet_finsetDomCode {u x : ℕ} :
    x ∈ (finsetDomCode u).domSet ↔ x ∈ Finset.equivBitIndices u := by
  rw [mem_domSet]
  exact eval_finsetDomCode_dom

/-- The coded domain of `finsetDomCode u` on `ℕ` is `Finset.equivBitIndices u`. -/
@[grind =]
theorem domSet_finsetDomCode (u : ℕ) :
    (finsetDomCode u).domSet (α := ℕ) = (Finset.equivBitIndices u : Set ℕ) := by
  ext x
  exact mem_domSet_finsetDomCode

/-- Parameterized injective Kleene fixed-point theorem: every partial computable family
`F : (α × Code) → ℕ →. ℕ` over a `Primcodable` parameter type `α` admits an injective computable
code map `h : α → Code` satisfying `(h a).eval = F (a, h a)` for all `a`. -/
theorem exists_injective_computable_fixed_point {α : Type*} [Primcodable α]
    {F : α × Code → ℕ →. ℕ} (hF : Partrec fun p : (α × Code) × ℕ ↦ F p.1 p.2) :
    ∃ h : α → Code, Computable h ∧ Function.Injective h ∧ ∀ a : α, (h a).eval = F (a, h a) := by
  let step : ℕ →. ℕ := fun n ↦
    let d := n.unpair.1
    let m := n.unpair.2.unpair.1
    let z := n.unpair.2.unpair.2
    Part.bind (decode (α := α) m) fun a ↦
      F (a, ((ofNat Code d).curry d).curry m) z
  have hstep : _root_.Nat.Partrec step := by
    apply Partrec.nat_iff.mp
    have hd : _root_.Primrec fun n : ℕ ↦ n.unpair.1 :=
      _root_.Primrec.fst.comp _root_.Primrec.unpair
    have hm : _root_.Primrec fun n : ℕ ↦ n.unpair.2.unpair.1 :=
      _root_.Primrec.fst.comp
        (_root_.Primrec.unpair.comp (_root_.Primrec.snd.comp _root_.Primrec.unpair))
    have hz : _root_.Primrec fun n : ℕ ↦ n.unpair.2.unpair.2 :=
      _root_.Primrec.snd.comp
        (_root_.Primrec.unpair.comp (_root_.Primrec.snd.comp _root_.Primrec.unpair))
    have hcur : _root_.Primrec fun n : ℕ ↦ ((ofNat Code n.unpair.1).curry n.unpair.1).curry
        n.unpair.2.unpair.1 :=
      primrec₂_curry.comp
        (primrec₂_curry.comp ((_root_.Primrec.ofNat Code).comp hd) hd) hm
    refine Partrec.bind (Computable.ofOption (Computable.decode.comp hm.to_comp)) ?_
    exact (hF.comp
      ((Computable.snd.pair (hcur.to_comp.comp Computable.fst)).pair
        (hz.to_comp.comp Computable.fst))).to₂
  obtain ⟨cG, hcG⟩ := exists_code.mp hstep
  let h : α → Code := fun a ↦ (cG.curry (encode cG)).curry (encode a)
  have hh : Computable h :=
    (primrec₂_curry.comp (_root_.Primrec.const (cG.curry (encode cG)))
      _root_.Primrec.encode).to_comp
  have hinj : Function.Injective h := fun _ _ heq ↦
    encode_injective (curry_inj heq).2
  refine ⟨h, hh, hinj, fun a ↦ funext fun z ↦ ?_⟩
  simp [h, eval_curry, hcG, step, encodek]

end Nat.Partrec.Code

namespace Enumeration

open TauCeti.Enumeration

/-- The `e`-th computably enumerable set `W_e = dom φ_e` under the standard numbering of
`Nat.Partrec.Code`. -/
def ceSet (e : ℕ) : Set ℕ := (ofNat Code e).domSet

/-- Definitional unfolding of `PaperLib.Enumeration.ceSet`. -/
theorem ceSet_def (e : ℕ) : ceSet e = (ofNat Code e).domSet := (rfl)

/-- Membership in `ceSet e` is halting of the `e`-th code on the given input. -/
@[simp, grind =]
theorem mem_ceSet {e x : ℕ} : x ∈ ceSet e ↔ ((ofNat Code e).eval x).Dom := by
  simp [ceSet]

/-- Evaluating `ceSet` at the encoding of a code `c` yields `c.domSet` on `ℕ`. -/
@[simp, grind =]
theorem ceSet_encode (c : Code) : ceSet (encode c) = c.domSet (α := ℕ) := by
  simp [ceSet]

/-- Every indexed set `ceSet e` is computably enumerable. -/
theorem rePred_mem_ceSet (e : ℕ) : REPred (· ∈ ceSet e) := (ofNat Code e).rePred_mem_domSet

/-- Membership `(e, x) ↦ x ∈ ceSet e` is uniformly computably enumerable on `ℕ × ℕ`. -/
theorem rePred_mem_ceSet_prod : REPred fun p : ℕ × ℕ ↦ p.2 ∈ ceSet p.1 :=
  ((Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd).dom_re).of_eq
    fun _ ↦ mem_ceSet.symm

/-- A subset `A ⊆ ℕ` is computably enumerable if and only if `A = ceSet e` for some index `e`. -/
theorem rePred_iff_exists_ceSet_eq {A : Set ℕ} :
    REPred (· ∈ A) ↔ ∃ e, ceSet e = A := by
  rw [rePred_iff_exists_code]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨encode c, by ext x; simp [hc x]⟩
  · rintro ⟨e, rfl⟩
    exact ⟨ofNat Code e, fun _ ↦ mem_ceSet⟩

/-- `ceSet` at the code of `finsetDomCode u` recovers the finite set `Finset.equivBitIndices u`. -/
theorem ceSet_encode_finsetDomCode (u : ℕ) :
    ceSet (encode (PaperLib.Nat.Partrec.Code.finsetDomCode u)) =
      (Finset.equivBitIndices u : Set ℕ) := by
  rw [ceSet_encode, PaperLib.Nat.Partrec.Code.domSet_finsetDomCode]

/-- The diagonal halting set `Nat.Partrec.diagonalHaltingSet` coincides with `{e | e ∈ ceSet e}`. -/
theorem diagonalHaltingSet_eq_setOf_mem_ceSet :
    _root_.Nat.Partrec.diagonalHaltingSet = {e | e ∈ ceSet e} := by
  ext e
  simp

end Enumeration

namespace Nat.Partrec

/-- Membership in `Nat.Partrec.diagonalHaltingSet` is computably enumerable. -/
theorem rePred_mem_diagonalHaltingSet : REPred (· ∈ _root_.Nat.Partrec.diagonalHaltingSet) :=
  _root_.Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

/-- The complement of `Nat.Partrec.diagonalHaltingSet` is not computably enumerable. -/
theorem not_rePred_compl_diagonalHaltingSet :
    ¬ REPred (· ∈ _root_.Nat.Partrec.diagonalHaltingSetᶜ) :=
  _root_.Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_rePred_not

/-- Membership in `Nat.Partrec.diagonalHaltingSet` is not computable. -/
theorem not_computablePred_mem_diagonalHaltingSet :
    ¬ ComputablePred (· ∈ _root_.Nat.Partrec.diagonalHaltingSet) :=
  _root_.Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred

end Nat.Partrec

end PaperLib
