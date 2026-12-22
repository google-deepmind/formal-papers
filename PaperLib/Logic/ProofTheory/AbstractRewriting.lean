module

public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Diamond Property, Step-Indexed Reduction, Quotient Rewriting, and Projection Confluence

This module extends `PaperLib.Logic.ProofTheory.Rewriting` inside `namespace Relation` with
paper-independent, universe-polymorphic foundations for abstract reduction systems:

1. **Diamond property and determinism (`HasDiamond`, `HasStrongDiamond`, `IsDeterministic`)**:
   one-step diamond property for distinct reducts, strict one-step diamond, determinism
   (right-uniqueness), the diamond strip lemma, and confluence of diamond and deterministic
   reduction relations (`HasDiamond.isConfluent`, `IsDeterministic.isConfluent`).
2. **Step-indexed reduction and pointwise normalization (`NStep`, `IsWeaklyNormalizing`,
   `IsNormalizingAt`)**: exact $n$-step reduction `NStep r n a b`, equivalence with
   `Relation.ReflTransGen`, pointwise weak normalization (`∃ b, HasNormalForm r a b`), pointwise
   strong normalization via accessibility (`Acc (fun y x ↦ r x y) a`), equal-length normalization
   and normal-form uniqueness under diamond (`HasDiamond.nStep_normalForm_unique`), and equivalence
   of weak and strong normalization under diamond
   (`IsNormalizingAt.of_diamond_of_isWeaklyNormalizing`).
3. **Quotient rewriting (`QuotRel`)**: lifting a binary relation `r : α → α → Prop` along a
   `Setoid α` to `Quotient s → Quotient s → Prop`, characterization on equivalence classes, lifting
   of multi-step reductions, normal-form characterization, and termination transfer via invariant
   well-founded measures (`isTerminating_quotRel_of_invImage`).
4. **Projection-based confluence (Hardin's interpretation method)**: deducing confluence of a
   reduction relation `r` from a simulating projection `φ : α → β` into a confluent target relation
   `b` and a sound back-translation `ψ : β → α` (`isConfluent_of_retract_projection`,
   `isConfluent_of_projection`, `isConfluent_of_terminating_projection`,
   `isConfluent_of_endomorphism_projection`).
5. **Context-based observational equivalence (`ObsEquiv`)**: contextual equivalence with respect to
   pointwise strong normalization across an arbitrary family of contexts `applyCtx : C → α → α`,
   equivalence-relation properties, and invariance under coextensive characterizations of strong
   normalization (`obsEquiv_iff_of_characterization`).
6. **Non-vacuity and sharpness witnesses**: concrete finite witnesses separating diamond from
   determinism, weak normalization from pointwise strong normalization, and contextual equivalence
   from both equality and the universal relation.

All proofs use only standard Lean axioms.

## Main declarations

* `Relation.HasDiamond`, `Relation.HasStrongDiamond`, `Relation.IsDeterministic`: diamond
  properties and determinism for binary relations.
* `Relation.HasDiamond.strip`, `Relation.HasDiamond.isSemiConfluent`,
  `Relation.HasDiamond.isConfluent`, `Relation.HasStrongDiamond.isConfluent`,
  `Relation.IsDeterministic.isConfluent`: confluence from diamond and determinism.
* `Relation.NStep`, `Relation.reflTransGen_iff_exists_nStep`: step-indexed reduction and its
  equivalence with reflexive-transitive closure.
* `Relation.IsWeaklyNormalizing`, `Relation.IsNormalizingAt`,
  `Relation.HasDiamond.nStep_normalForm_unique`,
  `Relation.IsNormalizingAt.of_diamond_of_isWeaklyNormalizing`: pointwise weak and strong
  normalization and equal-length normalization under the diamond property.
* `Relation.QuotRel`, `Relation.quotRel_mk_iff`, `Relation.reflTransGen_quotRel_of_reflTransGen`,
  `Relation.isTerminating_quotRel_of_invImage`: quotient rewriting and measure-based termination.
* `Relation.isConfluent_of_retract_projection`, `Relation.isConfluent_of_projection`,
  `Relation.isConfluent_of_terminating_projection`,
  `Relation.isConfluent_of_endomorphism_projection`: Hardin's interpretation method for confluence.
* `Relation.ObsEquiv`, `Relation.obsEquiv_equivalence`,
  `Relation.obsEquiv_iff_of_characterization`: abstract contextual observational equivalence.

## References

* Lawrence C Paulson, *Ackermann's Function in Iterative Form: A Proof Assistant Experiment*,
  arXiv:2104.11157 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Relation

universe u v w

section DiamondAndDeterminism

variable {α : Type u}

/-- A reduction relation `r` has the diamond property if any two distinct one-step reducts `b ≠ c`
of a common element `a` admit a common one-step reduct `d`. -/
def HasDiamond (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → b ≠ c → ∃ d, r b d ∧ r c d

/-- Definitional expansion of `Relation.HasDiamond`. -/
theorem hasDiamond_def (r : α → α → Prop) :
    HasDiamond r = ∀ a b c, r a b → r a c → b ≠ c → ∃ d, r b d ∧ r c d := propext Iff.rfl

/-- Characterization of `Relation.HasDiamond r`. -/
@[simp, grind =]
theorem hasDiamond_iff {r : α → α → Prop} :
    HasDiamond r ↔ ∀ a b c, r a b → r a c → b ≠ c → ∃ d, r b d ∧ r c d := Iff.rfl

/-- Classical disjunctive characterization of `Relation.HasDiamond r`. -/
theorem hasDiamond_iff_eq_or_exists {r : α → α → Prop} :
    HasDiamond r ↔ ∀ a b c, r a b → r a c → b = c ∨ ∃ d, r b d ∧ r c d := by
  classical
  refine ⟨fun h a b c hab hac ↦ ?_, fun h a b c hab hac hne ↦ (h a b c hab hac).resolve_left hne⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · exact Or.inr (h a b c hab hac hbc)

/-- A reduction relation `r` has the strong (unconditional) diamond property if any two one-step
reducts `b, c` of a common element `a` admit a common one-step reduct `d`, even when `b = c`. -/
def HasStrongDiamond (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d

/-- Definitional expansion of `Relation.HasStrongDiamond`. -/
theorem hasStrongDiamond_def (r : α → α → Prop) :
    HasStrongDiamond r = ∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d := propext Iff.rfl

/-- Characterization of `Relation.HasStrongDiamond r`. -/
@[simp, grind =]
theorem hasStrongDiamond_iff {r : α → α → Prop} :
    HasStrongDiamond r ↔ ∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d := Iff.rfl

/-- Every relation with the strong diamond property has the diamond property. -/
theorem HasStrongDiamond.hasDiamond {r : α → α → Prop} (h : HasStrongDiamond r) : HasDiamond r :=
  fun a b c hab hac _ ↦ h a b c hab hac

/-- A reduction relation `r` is deterministic if every element has at most one one-step reduct. -/
def IsDeterministic (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → b = c

/-- Definitional expansion of `Relation.IsDeterministic`. -/
theorem isDeterministic_def (r : α → α → Prop) :
    IsDeterministic r = ∀ a b c, r a b → r a c → b = c := propext Iff.rfl

/-- Characterization of `Relation.IsDeterministic r`. -/
@[simp, grind =]
theorem isDeterministic_iff {r : α → α → Prop} :
    IsDeterministic r ↔ ∀ a b c, r a b → r a c → b = c := Iff.rfl

/-- Determinism is equivalent to `Relator.RightUnique`. -/
theorem isDeterministic_iff_rightUnique {r : α → α → Prop} :
    IsDeterministic r ↔ Relator.RightUnique r :=
  ⟨fun h _ _ _ hab hac ↦ h _ _ _ hab hac, fun h _ _ _ hab hac ↦ h hab hac⟩

/-- Every deterministic relation vacuously satisfies the diamond property. -/
theorem IsDeterministic.hasDiamond {r : α → α → Prop} (h : IsDeterministic r) : HasDiamond r :=
  fun a b c hab hac hne ↦ absurd (h a b c hab hac) hne

/-- One-step diamond strip lemma: under `HasDiamond r`, a single step `r a b` and a multi-step
reduction `ReflTransGen r a c` can be closed by a multi-step reduction from `b` and at most one
step (`ReflGen r`) from `c`. -/
theorem HasDiamond.strip {r : α → α → Prop} (hd : HasDiamond r) {a b c : α}
    (hab : r a b) (hac : ReflTransGen r a c) :
    ∃ d, ReflTransGen r b d ∧ ReflGen r c d := by
  classical
  induction hac generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | @tail c₁ c₂ _ hc₁c₂ ih =>
    rcases ih hab with ⟨d₁, hbd₁, hc₁d₁⟩
    cases hc₁d₁ with
    | refl => exact ⟨c₂, hbd₁.tail hc₁c₂, .refl⟩
    | single hr =>
      by_cases heq : d₁ = c₂
      · exact ⟨c₂, heq ▸ hbd₁, .refl⟩
      · rcases hd c₁ d₁ c₂ hr hc₁c₂ heq with ⟨d, hd₁d, hc₂d⟩
        exact ⟨d, hbd₁.tail hd₁d, .single hc₂d⟩

/-- Every relation with the diamond property is semi-confluent. -/
theorem HasDiamond.isSemiConfluent {r : α → α → Prop} (hd : HasDiamond r) : IsSemiConfluent r := by
  intro a b c hab hac
  rcases hd.strip hab hac with ⟨d, hbd, hcd⟩
  exact ⟨d, hbd, hcd.to_reflTransGen⟩

/-- Every relation with the diamond property is confluent. -/
theorem HasDiamond.isConfluent {r : α → α → Prop} (hd : HasDiamond r) : IsConfluent r :=
  strip_lemma hd.isSemiConfluent

/-- Every relation with the strong diamond property is confluent. -/
theorem HasStrongDiamond.isConfluent {r : α → α → Prop} (hd : HasStrongDiamond r) :
    IsConfluent r :=
  hd.hasDiamond.isConfluent

/-- Every deterministic relation is confluent. -/
theorem IsDeterministic.isConfluent {r : α → α → Prop} (hdet : IsDeterministic r) :
    IsConfluent r :=
  hdet.hasDiamond.isConfluent

end DiamondAndDeterminism

section StepIndexedAndNormalization

variable {α : Type u} {β : Type v}

/-- Exact `n`-step reduction relation `NStep r n a b`, witnessing a path of length `n` in `r`
from `a` to `b`. -/
inductive NStep (r : α → α → Prop) : ℕ → α → α → Prop
  | refl (a : α) : NStep r 0 a a
  | head {n : ℕ} {a b c : α} : r a b → NStep r n b c → NStep r (n + 1) a c

/-- Characterization of zero-step reduction as equality. -/
@[simp, grind =]
theorem nStep_zero_iff {r : α → α → Prop} {a b : α} : NStep r 0 a b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ NStep.refl a⟩
  cases h
  rfl

/-- Characterization of `(n + 1)`-step reduction by peeling off its first step. -/
@[simp, grind =]
theorem nStep_succ_iff {r : α → α → Prop} {n : ℕ} {a b : α} :
    NStep r (n + 1) a b ↔ ∃ c, r a c ∧ NStep r n c b := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hac, hcb⟩ ↦ NStep.head hac hcb⟩
  cases h with
  | head hac hcb => exact ⟨_, hac, hcb⟩

/-- A single reduction step `r a b` yields a one-step reduction `NStep r 1 a b`. -/
theorem NStep.single {r : α → α → Prop} {a b : α} (h : r a b) : NStep r 1 a b :=
  NStep.head h (NStep.refl b)

/-- Concatenation of an `m`-step reduction and an `n`-step reduction yields an `(m + n)`-step
reduction. -/
theorem NStep.trans {r : α → α → Prop} {m n : ℕ} {a b c : α}
    (hab : NStep r m a b) (hbc : NStep r n b c) : NStep r (m + n) a c := by
  induction hab with
  | refl _ => simpa only [Nat.zero_add] using hbc
  | head hxy _ ih =>
    rw [Nat.succ_add]
    exact NStep.head hxy (ih hbc)

/-- Appending a single step `r b c` to an `n`-step reduction `NStep r n a b` gives an
`(n + 1)`-step reduction `NStep r (n + 1) a c`. -/
theorem NStep.tail {r : α → α → Prop} {n : ℕ} {a b c : α}
    (hab : NStep r n a b) (hbc : r b c) : NStep r (n + 1) a c :=
  hab.trans (NStep.single hbc)

/-- Monotonicity of `NStep` with respect to relation inclusion. -/
theorem NStep.mono {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y → r₂ x y)
    {n : ℕ} {a b : α} (hab : NStep r₁ n a b) : NStep r₂ n a b := by
  induction hab with
  | refl a => exact NStep.refl a
  | head hxy _ ih => exact NStep.head (h _ _ hxy) ih

/-- Lifting `NStep` along a homomorphism of relations. -/
theorem NStep.lift {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ x y, r x y → p (f x) (f y)) {n : ℕ} {a b : α} (hab : NStep r n a b) :
    NStep p n (f a) (f b) := by
  induction hab with
  | refl a => exact NStep.refl (f a)
  | head hxy _ ih => exact NStep.head (h _ _ hxy) ih

/-- Every `n`-step reduction yields a multi-step reduction in `Relation.ReflTransGen`. -/
theorem NStep.to_reflTransGen {r : α → α → Prop} {n : ℕ} {a b : α}
    (h : NStep r n a b) : ReflTransGen r a b := by
  induction h with
  | refl _ => exact .refl
  | head hxy _ ih => exact .head hxy ih

/-- Multi-step reduction `ReflTransGen r a b` is equivalent to the existence of a step count `n`
with `NStep r n a b`. -/
theorem reflTransGen_iff_exists_nStep {r : α → α → Prop} {a b : α} :
    ReflTransGen r a b ↔ ∃ n, NStep r n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hn⟩ ↦ hn.to_reflTransGen⟩
  induction h with
  | refl => exact ⟨0, NStep.refl a⟩
  | tail _ hbc ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, hn.tail hbc⟩

/-- From a normal form `a`, the only `n`-step reduction is the zero-step identity. -/
theorem NStep.eq_of_isNormalForm {r : α → α → Prop} {n : ℕ} {a b : α}
    (hna : IsNormalForm r a) (hab : NStep r n a b) : n = 0 ∧ a = b := by
  cases hab with
  | refl _ => exact ⟨rfl, rfl⟩
  | head hxy _ => exact False.elim (hna _ hxy)

/-- An element `a : α` is weakly normalizing under `r` if it reduces to at least one normal form. -/
def IsWeaklyNormalizing (r : α → α → Prop) (a : α) : Prop :=
  ∃ b, HasNormalForm r a b

/-- Definitional expansion of `Relation.IsWeaklyNormalizing`. -/
theorem isWeaklyNormalizing_def (r : α → α → Prop) (a : α) :
    IsWeaklyNormalizing r a = ∃ b, HasNormalForm r a b := propext Iff.rfl

/-- Characterization of `Relation.IsWeaklyNormalizing r a`. -/
@[simp, grind =]
theorem isWeaklyNormalizing_iff {r : α → α → Prop} {a : α} :
    IsWeaklyNormalizing r a ↔ ∃ b, HasNormalForm r a b := Iff.rfl

/-- An element `a : α` is strongly normalizing under `r` if it is accessible under the converse
reduction relation `fun y x ↦ r x y`, ruling out infinite reduction sequences starting at `a`. -/
def IsNormalizingAt (r : α → α → Prop) (a : α) : Prop :=
  Acc (fun y x ↦ r x y) a

/-- Definitional expansion of `Relation.IsNormalizingAt`. -/
theorem isNormalizingAt_def (r : α → α → Prop) (a : α) :
    IsNormalizingAt r a = Acc (fun y x ↦ r x y) a := propext Iff.rfl

/-- Characterization of `Relation.IsNormalizingAt r a` via accessibility of the converse
relation. -/
@[simp, grind =]
theorem isNormalizingAt_iff {r : α → α → Prop} {a : α} :
    IsNormalizingAt r a ↔ Acc (fun y x ↦ r x y) a := Iff.rfl

/-- Pointwise strong normalization coincides with membership in `wellFoundedPart (flip r)`. -/
theorem isNormalizingAt_iff_mem_wellFoundedPart {r : α → α → Prop} {a : α} :
    IsNormalizingAt r a ↔ a ∈ wellFoundedPart (flip r) := Iff.rfl

/-- Inductive characterization of `IsNormalizingAt`: `a` is strongly normalizing if and only if
every one-step reduct of `a` is strongly normalizing. -/
theorem isNormalizingAt_iff_forall {r : α → α → Prop} {a : α} :
    IsNormalizingAt r a ↔ ∀ b, r a b → IsNormalizingAt r b :=
  ⟨fun h _ hab ↦ h.inv hab, fun h ↦ Acc.intro a h⟩

/-- Strong normalization is preserved along single reduction steps. -/
theorem IsNormalizingAt.of_step {r : α → α → Prop} {a b : α}
    (ha : IsNormalizingAt r a) (hab : r a b) : IsNormalizingAt r b :=
  ha.inv hab

/-- Strong normalization is preserved along multi-step reductions. -/
theorem IsNormalizingAt.of_reflTransGen {r : α → α → Prop} {a b : α}
    (ha : IsNormalizingAt r a) (hab : ReflTransGen r a b) : IsNormalizingAt r b := by
  induction hab with
  | refl => exact ha
  | tail _ hbc ih => exact ih.of_step hbc

/-- Every normal form is strongly normalizing. -/
theorem IsNormalizingAt.of_isNormalForm {r : α → α → Prop} {a : α} (ha : IsNormalForm r a) :
    IsNormalizingAt r a :=
  Acc.intro a fun _ hab ↦ False.elim (ha _ hab)

/-- Global termination is equivalent to pointwise strong normalization at every element. -/
theorem isTerminating_iff_forall_isNormalizingAt {r : α → α → Prop} :
    IsTerminating r ↔ ∀ a, IsNormalizingAt r a :=
  ⟨fun h a ↦ h.apply a, WellFounded.intro⟩

/-- Every strongly normalizing element is weakly normalizing. -/
theorem IsNormalizingAt.isWeaklyNormalizing {r : α → α → Prop} {a : α}
    (h : IsNormalizingAt r a) : IsWeaklyNormalizing r a := by
  classical
  induction h with
  | intro x _ ih =>
    by_cases hred : IsReducible r x
    · rcases hred with ⟨y, hxy⟩
      rcases ih y hxy with ⟨b, hyb, hnb⟩
      exact ⟨b, .head hxy hyb, hnb⟩
    · exact ⟨x, .refl, (isNormalForm_iff_not_isReducible r x).mpr hred⟩

/-- Step-decrement lemma under the diamond property: if `a` reaches a normal form `c` in `n` steps
and `r a b`, then `n = k + 1` for some `k` and `b` reaches `c` in `k` steps. -/
theorem HasDiamond.nStep_pred_of_step {r : α → α → Prop} (hd : HasDiamond r) :
    ∀ {n : ℕ} {a b c : α}, r a b → NStep r n a c → IsNormalForm r c →
      ∃ k, n = k + 1 ∧ NStep r k b c := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b c hab hac hnc
    rcases (nStep_zero_iff.mp hac) with rfl
    exact False.elim (hnc b hab)
  | succ k ih =>
    intro a b c hab hac hnc
    rcases (nStep_succ_iff.mp hac) with ⟨c₁, hac₁, hc₁c⟩
    by_cases hbc₁ : b = c₁
    · exact ⟨k, rfl, hbc₁ ▸ hc₁c⟩
    · rcases hd a b c₁ hab hac₁ hbc₁ with ⟨d, hbd, hc₁d⟩
      rcases ih hc₁d hc₁c hnc with ⟨j, rfl, hj⟩
      exact ⟨j + 1, rfl, NStep.head hbd hj⟩

/-- **Equal-length normalization under diamond**: in a reduction system with the diamond property,
any two reductions from `a` to normal forms `b` and `c` have identical length and identical target
normal form. -/
theorem HasDiamond.nStep_normalForm_unique {r : α → α → Prop} (hd : HasDiamond r) :
    ∀ {m n : ℕ} {a b c : α},
      NStep r m a b → IsNormalForm r b → NStep r n a c → IsNormalForm r c →
      m = n ∧ b = c := by
  intro m
  induction m with
  | zero =>
    intro n a b c hb hnb hc _
    rcases (nStep_zero_iff.mp hb) with rfl
    rcases hc.eq_of_isNormalForm hnb with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro n a b c hb hnb hc hnc
    rcases (nStep_succ_iff.mp hb) with ⟨a₁, haa₁, ha₁b⟩
    rcases hd.nStep_pred_of_step haa₁ hc hnc with ⟨j, rfl, ha₁c⟩
    rcases ih ha₁b hnb ha₁c hnc with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

private lemma isNormalizingAt_of_diamond_of_nStep_normalForm {r : α → α → Prop}
    (hd : HasDiamond r) :
    ∀ {n : ℕ} {a c : α}, NStep r n a c → IsNormalForm r c → IsNormalizingAt r a := by
  intro n
  induction n with
  | zero =>
    intro a c hac hnc
    rcases (nStep_zero_iff.mp hac) with rfl
    exact IsNormalizingAt.of_isNormalForm hnc
  | succ k ih =>
    intro a c hac hnc
    refine Acc.intro a fun b hab ↦ ?_
    rcases hd.nStep_pred_of_step hab hac hnc with ⟨j, hj, hbc⟩
    cases hj
    exact ih hbc hnc

/-- Under the diamond property, pointwise weak normalization implies pointwise strong
normalization. -/
theorem IsNormalizingAt.of_diamond_of_isWeaklyNormalizing {r : α → α → Prop}
    (hd : HasDiamond r) {a : α} (hwn : IsWeaklyNormalizing r a) : IsNormalizingAt r a := by
  rcases hwn with ⟨c, hac, hnc⟩
  rcases reflTransGen_iff_exists_nStep.mp hac with ⟨n, hn⟩
  exact isNormalizingAt_of_diamond_of_nStep_normalForm hd hn hnc

/-- Under the diamond property, pointwise strong normalization and weak normalization coincide. -/
theorem isNormalizingAt_iff_isWeaklyNormalizing_of_diamond {r : α → α → Prop}
    (hd : HasDiamond r) {a : α} : IsNormalizingAt r a ↔ IsWeaklyNormalizing r a :=
  ⟨IsNormalizingAt.isWeaklyNormalizing, IsNormalizingAt.of_diamond_of_isWeaklyNormalizing hd⟩

/-- A reduction relation with the diamond property that is weakly normalizing everywhere is
terminating. -/
theorem IsTerminating.of_diamond_of_forall_isWeaklyNormalizing {r : α → α → Prop}
    (hd : HasDiamond r) (hwn : ∀ a, IsWeaklyNormalizing r a) : IsTerminating r :=
  isTerminating_iff_forall_isNormalizingAt.mpr fun a ↦
    IsNormalizingAt.of_diamond_of_isWeaklyNormalizing hd (hwn a)

end StepIndexedAndNormalization

section QuotientRewriting

variable {α : Type u} {β : Type v}

/-- Quotient reduction relation `QuotRel s r` lifting `r : α → α → Prop` along a `Setoid α` to
`Quotient s`: two equivalence classes `x` and `y` are related if they admit representatives `a`
and `b` with `r a b`. -/
def QuotRel (s : Setoid α) (r : α → α → Prop) (x y : Quotient s) : Prop :=
  ∃ a b : α, Quotient.mk s a = x ∧ Quotient.mk s b = y ∧ r a b

/-- Definitional expansion of `Relation.QuotRel`. -/
theorem quotRel_def (s : Setoid α) (r : α → α → Prop) (x y : Quotient s) :
    QuotRel s r x y = (∃ a b : α, Quotient.mk s a = x ∧ Quotient.mk s b = y ∧ r a b) :=
  propext Iff.rfl

/-- Characterization of `Relation.QuotRel s r x y`. -/
@[simp, grind =]
theorem quotRel_iff {s : Setoid α} {r : α → α → Prop} {x y : Quotient s} :
    QuotRel s r x y ↔ ∃ a b : α, Quotient.mk s a = x ∧ Quotient.mk s b = y ∧ r a b := Iff.rfl

/-- Characterization of `QuotRel s r` on canonical quotient representatives as rewriting modulo
the equivalence relation `s`. -/
theorem quotRel_mk_iff {s : Setoid α} {r : α → α → Prop} {a b : α} :
    QuotRel s r (Quotient.mk s a) (Quotient.mk s b) ↔
      ∃ a' b' : α, s.r a a' ∧ r a' b' ∧ s.r b' b := by
  refine ⟨fun ⟨a', b', ha, hb, hr⟩ ↦ ⟨a', b', s.symm (Quotient.exact ha), hr, Quotient.exact hb⟩,
    fun ⟨a', b', ha, hr, hb⟩ ↦ ⟨a', b', Quotient.sound (s.symm ha), Quotient.sound hb, hr⟩⟩

/-- Lifting a single step `r a b` to the quotient relation `QuotRel s r`. -/
theorem quotRel_of_rel {s : Setoid α} {r : α → α → Prop} {a b : α} (h : r a b) :
    QuotRel s r (Quotient.mk s a) (Quotient.mk s b) :=
  ⟨a, b, rfl, rfl, h⟩

/-- Monotonicity of `QuotRel` with respect to relation inclusion. -/
theorem quotRel_mono {s : Setoid α} {r₁ r₂ : α → α → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    {x y : Quotient s} (hxy : QuotRel s r₁ x y) : QuotRel s r₂ x y := by
  rcases hxy with ⟨a, b, ha, hb, hr⟩
  exact ⟨a, b, ha, hb, h a b hr⟩

/-- Lifting multi-step reductions `ReflTransGen r a b` to `ReflTransGen (QuotRel s r)`. -/
theorem reflTransGen_quotRel_of_reflTransGen {s : Setoid α} {r : α → α → Prop} {a b : α}
    (h : ReflTransGen r a b) :
    ReflTransGen (QuotRel s r) (Quotient.mk s a) (Quotient.mk s b) :=
  ReflTransGen.lift (Quotient.mk s) (fun _ _ hr ↦ quotRel_of_rel hr) a b h

/-- A quotient class `Quotient.mk s a` is a normal form under `QuotRel s r` if and only if every
`s`-equivalent representative `a'` is a normal form under `r`. -/
theorem isNormalForm_quotRel_mk_iff {s : Setoid α} {r : α → α → Prop} {a : α} :
    IsNormalForm (QuotRel s r) (Quotient.mk s a) ↔ ∀ a', s.r a a' → IsNormalForm r a' := by
  refine ⟨fun h a' ha b' hr ↦ h (Quotient.mk s b') (quotRel_mk_iff.mpr ⟨a', b', ha, hr, s.refl b'⟩),
    fun h y hq ↦ ?_⟩
  rcases hq with ⟨a', b', ha, _, hr⟩
  exact h a' (s.symm (Quotient.exact ha)) b' hr

/-- Termination of `QuotRel s r` from an `s`-invariant measure `f : α → β` strictly decreasing
along `r` with respect to a well-founded relation `lt` on `β`. -/
theorem isTerminating_quotRel_of_invImage {s : Setoid α} {r : α → α → Prop}
    {lt : β → β → Prop} (hlt : WellFounded lt) (f : α → β)
    (hinv : ∀ a b, s.r a b → f a = f b)
    (hdec : ∀ a b, r a b → lt (f b) (f a)) :
    IsTerminating (QuotRel s r) := by
  let fq : Quotient s → β := Quotient.lift f hinv
  refine Subrelation.wf (r := InvImage lt fq) ?_ (InvImage.wf fq hlt)
  intro y x ⟨a, b, ha, hb, hab⟩
  subst ha
  subst hb
  exact hdec a b hab

end QuotientRewriting

section ProjectionConfluence

variable {α : Type u} {β : Type v}

/-- General projection-based confluence criterion: if `φ : α → β` simulates `r` into a confluent
relation `b`, `ψ : β → α` maps `ReflTransGen b` back to `ReflTransGen r`, and every `x : α`
reduces under `r` to `ψ (φ x)`, then `r` is confluent. -/
theorem isConfluent_of_retract_projection {r : α → α → Prop} {b : β → β → Prop}
    (φ : α → β) (ψ : β → α)
    (hproj : ∀ x, ReflTransGen r x (ψ (φ x)))
    (hsim : ∀ x y, r x y → ReflTransGen b (φ x) (φ y))
    (hconf_b : IsConfluent b)
    (hback : ∀ u v, ReflTransGen b u v → ReflTransGen r (ψ u) (ψ v)) :
    IsConfluent r := by
  intro a x y hax hay
  have hax_b : ReflTransGen b (φ a) (φ x) := ReflTransGen.lift' φ hsim a x hax
  have hay_b : ReflTransGen b (φ a) (φ y) := ReflTransGen.lift' φ hsim a y hay
  rcases hconf_b (φ a) (φ x) (φ y) hax_b hay_b with ⟨w, hxw, hyw⟩
  exact ⟨ψ w, (hproj x).trans (hback _ _ hxw), (hproj y).trans (hback _ _ hyw)⟩

/-- **Projection-based confluence (Hardin's interpretation method)**: given a subrelation `s ⊆ r`,
a confluent target relation `b` on `β`, and maps `φ : α → β`, `ψ : β → α` such that every `x`
reduces under `s` to `ψ (φ x)`, `φ` simulates `r` into `ReflTransGen b`, and `ψ` maps
`ReflTransGen b` back to `ReflTransGen r`, the relation `r` is confluent. -/
theorem isConfluent_of_projection {r s : α → α → Prop} {b : β → β → Prop}
    (φ : α → β) (ψ : β → α)
    (hsr : ∀ x y, s x y → r x y)
    (hproj : ∀ x, ReflTransGen s x (ψ (φ x)))
    (hsim : ∀ x y, r x y → ReflTransGen b (φ x) (φ y))
    (hconf_b : IsConfluent b)
    (hback : ∀ u v, ReflTransGen b u v → ReflTransGen r (ψ u) (ψ v)) :
    IsConfluent r :=
  isConfluent_of_retract_projection φ ψ (fun x ↦ ReflTransGen.mono hsr _ _ (hproj x))
    hsim hconf_b hback

/-- Hardin's interpretation method specialized to the canonical normal-form map `hterm.normalForm`
of a terminating subrelation `s ⊆ r`. -/
theorem isConfluent_of_terminating_projection {r s : α → α → Prop} {b : β → β → Prop}
    (φ : α → β) (ψ : β → α)
    (hsr : ∀ x y, s x y → r x y)
    (hterm : IsTerminating s)
    (hproj : ∀ x, ψ (φ x) = hterm.normalForm x)
    (hsim : ∀ x y, r x y → ReflTransGen b (φ x) (φ y))
    (hconf_b : IsConfluent b)
    (hback : ∀ u v, ReflTransGen b u v → ReflTransGen r (ψ u) (ψ v)) :
    IsConfluent r :=
  isConfluent_of_projection φ ψ hsr
    (fun x ↦ (hproj x).symm ▸ (hterm.hasNormalForm_normalForm x).1) hsim hconf_b hback

/-- Endomorphism specialization of `isConfluent_of_projection` with `β = α` and `ψ = id`. -/
theorem isConfluent_of_endomorphism_projection {r s b : α → α → Prop}
    (φ : α → α)
    (hsr : ∀ x y, s x y → r x y)
    (hproj : ∀ x, ReflTransGen s x (φ x))
    (hsim : ∀ x y, r x y → ReflTransGen b (φ x) (φ y))
    (hconf_b : IsConfluent b)
    (hback : ∀ u v, ReflTransGen b u v → ReflTransGen r u v) :
    IsConfluent r :=
  isConfluent_of_projection φ id hsr hproj hsim hconf_b hback

end ProjectionConfluence

section ObservationalEquivalence

variable {α : Type u} {C : Type w}

/-- Context-based observational equivalence: two elements `t, u : α` are observationally equivalent
with respect to a context application `applyCtx : C → α → α` and reduction relation `r` if
`applyCtx c t` and `applyCtx c u` have the same pointwise strong normalization behavior for every
context `c : C`. -/
def ObsEquiv (applyCtx : C → α → α) (r : α → α → Prop) (t u : α) : Prop :=
  ∀ c : C, IsNormalizingAt r (applyCtx c t) ↔ IsNormalizingAt r (applyCtx c u)

/-- Definitional expansion of `Relation.ObsEquiv`. -/
theorem obsEquiv_def (applyCtx : C → α → α) (r : α → α → Prop) (t u : α) :
    ObsEquiv applyCtx r t u =
      (∀ c : C, IsNormalizingAt r (applyCtx c t) ↔ IsNormalizingAt r (applyCtx c u)) :=
  propext Iff.rfl

/-- Characterization of `Relation.ObsEquiv applyCtx r t u`. -/
@[simp, grind =]
theorem obsEquiv_iff {applyCtx : C → α → α} {r : α → α → Prop} {t u : α} :
    ObsEquiv applyCtx r t u ↔
      ∀ c : C, IsNormalizingAt r (applyCtx c t) ↔ IsNormalizingAt r (applyCtx c u) := Iff.rfl

/-- Contextual observational equivalence is reflexive. -/
theorem obsEquiv_refl (applyCtx : C → α → α) (r : α → α → Prop) (t : α) :
    ObsEquiv applyCtx r t t :=
  fun _ ↦ Iff.rfl

/-- Contextual observational equivalence is symmetric. -/
theorem obsEquiv_symm {applyCtx : C → α → α} {r : α → α → Prop} {t u : α}
    (h : ObsEquiv applyCtx r t u) : ObsEquiv applyCtx r u t :=
  fun c ↦ (h c).symm

/-- Contextual observational equivalence is transitive. -/
theorem obsEquiv_trans {applyCtx : C → α → α} {r : α → α → Prop} {t u v : α}
    (h₁ : ObsEquiv applyCtx r t u) (h₂ : ObsEquiv applyCtx r u v) :
    ObsEquiv applyCtx r t v :=
  fun c ↦ (h₁ c).trans (h₂ c)

/-- Contextual observational equivalence is an equivalence relation on `α`. -/
theorem obsEquiv_equivalence (applyCtx : C → α → α) (r : α → α → Prop) :
    Equivalence (ObsEquiv applyCtx r) :=
  ⟨obsEquiv_refl applyCtx r, obsEquiv_symm, obsEquiv_trans⟩

/-- Two reduction relations `r₁` and `r₂` whose strongly normalizing elements are characterized by
the same predicate `P` induce the same contextual observational equivalence. -/
theorem obsEquiv_iff_of_characterization {applyCtx : C → α → α} {r₁ r₂ : α → α → Prop}
    {P : α → Prop} (h₁ : ∀ x, IsNormalizingAt r₁ x ↔ P x)
    (h₂ : ∀ x, IsNormalizingAt r₂ x ↔ P x) {t u : α} :
    ObsEquiv applyCtx r₁ t u ↔ ObsEquiv applyCtx r₂ t u := by
  simp only [obsEquiv_iff, h₁, h₂]

end ObservationalEquivalence

section Witnesses

/-- Non-vacuity and separation witness on `Fin 4`: the four-element diamond `0 → 1`, `0 → 2`,
`1 → 3`, `2 → 3` satisfies `HasDiamond` yet is not deterministic. -/
theorem exists_hasDiamond_not_isDeterministic :
    ∃ r : Fin 4 → Fin 4 → Prop, HasDiamond r ∧ ¬ IsDeterministic r := by
  let r : Fin 4 → Fin 4 → Prop := fun x y ↦
    (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ ((x = 1 ∨ x = 2) ∧ y = 3)
  have hd : HasDiamond r := by
    intro a b c hab hac hne
    rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
    · rcases hac with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
      · exact False.elim (hne rfl)
      · exact ⟨3, Or.inr ⟨Or.inl rfl, rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩⟩
      · rcases h with h | h <;> exact absurd h (by decide)
    · rcases hac with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
      · exact ⟨3, Or.inr ⟨Or.inr rfl, rfl⟩, Or.inr ⟨Or.inl rfl, rfl⟩⟩
      · exact False.elim (hne rfl)
      · rcases h with h | h <;> exact absurd h (by decide)
    · rcases hac with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact False.elim (hne rfl)
    · rcases hac with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact False.elim (hne rfl)
  refine ⟨r, hd, fun hdet ↦ ?_⟩
  have h12 : (1 : Fin 4) = 2 :=
    hdet 0 1 2 (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
  exact absurd h12 (by decide)

/-- Non-vacuity witness on `Bool`: a nontrivial deterministic relation exists. -/
theorem exists_isDeterministic :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ IsDeterministic r :=
  ⟨fun x y ↦ x = true ∧ y = false, ⟨true, false, by decide, rfl, rfl⟩,
    fun _ _ _ ⟨_, hb⟩ ⟨_, hc⟩ ↦ hb.trans hc.symm⟩

/-- Non-vacuity witness on `Bool`: a nontrivial relation satisfying `HasStrongDiamond` exists. -/
theorem exists_hasStrongDiamond :
    ∃ r : Bool → Bool → Prop, (∃ x y, x ≠ y ∧ r x y) ∧ HasStrongDiamond r :=
  ⟨fun _ _ ↦ True, ⟨true, false, by decide, trivial⟩, fun _ _ _ _ _ ↦ ⟨true, trivial, trivial⟩⟩

/-- Separation witness on `Bool`: with `true → true` and `true → false`, the element `true` is
weakly normalizing yet not strongly normalizing. -/
theorem exists_isWeaklyNormalizing_not_isNormalizingAt :
    ∃ (r : Bool → Bool → Prop) (a : Bool), IsWeaklyNormalizing r a ∧ ¬ IsNormalizingAt r a := by
  let r : Bool → Bool → Prop := fun x _ ↦ x = true
  have hwn : IsWeaklyNormalizing r true :=
    ⟨false, .single rfl, fun _ h ↦ Bool.noConfusion h⟩
  have hnot : ¬ IsNormalizingAt r true := by
    intro hacc
    have hloop : ∀ b : Bool, Acc (fun y x ↦ r x y) b → b = true → False := by
      intro b hb
      induction hb with
      | intro x _ ih => exact fun hx ↦ ih x hx hx
    exact hloop true hacc rfl
  exact ⟨r, true, hwn, hnot⟩

/-- Non-vacuity and non-tautology witness for `ObsEquiv` on `Fin 3`: distinct elements `1 ≠ 2` are
observationally equivalent while `1` is not observationally equivalent to the diverging element
`0`. -/
theorem exists_obsEquiv_distinct :
    ∃ (applyCtx : Bool → Fin 3 → Fin 3) (r : Fin 3 → Fin 3 → Prop) (t u : Fin 3),
      t ≠ u ∧ ObsEquiv applyCtx r t u ∧ ∃ v : Fin 3, ¬ ObsEquiv applyCtx r t v := by
  let applyCtx : Bool → Fin 3 → Fin 3 := fun c x ↦ if c then x else 2
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 2)
  have hn2 : IsNormalizingAt r 2 := IsNormalizingAt.of_isNormalForm fun _ h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hn1 : IsNormalizingAt r 1 := Acc.intro 1 fun y hy ↦ by
    rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩
    · exact absurd h (by decide)
    · exact hn2
  have hn0 : ¬ IsNormalizingAt r 0 := by
    intro hacc
    have hloop : ∀ x : Fin 3, Acc (fun y z ↦ r z y) x → x = 0 → False := by
      intro x hx
      induction hx with
      | intro z _ ih => exact fun hz ↦ ih 0 (Or.inl ⟨hz, rfl⟩) rfl
    exact hloop 0 hacc rfl
  refine ⟨applyCtx, r, 1, 2, by decide, fun c ↦ ?_, 0, fun h0 ↦ hn0 ((h0 true).mp hn1)⟩
  cases c
  · exact Iff.rfl
  · exact ⟨fun _ ↦ hn2, fun _ ↦ hn1⟩

end Witnesses

end Relation
