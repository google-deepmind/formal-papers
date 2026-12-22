module

public import Mathlib.Data.Set.Card
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Simple.Basic
public import TauCeti.Computability.SingleOracle.Evaln

import PaperLib.Computability.Simple.EffectiveSimple
import PaperLib.Computability.Simple.Hypersimple
import PaperLib.Computability.TuringDegree.DeltaTwo
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Relative
import TauCeti.Data.Set.Card

/-!
# Finite-to-One Reducibility, Class Immunity, Cohesive Sets, and Arithmetical Immunity

This module develops finite-to-one reducibility on `Set ℕ`, class immunity and coimmunity,
bounded-quantifier and computable-bound forward-image closure across the relativized arithmetical
hierarchy, cohesive sets, and immunity existence theorems:

1. **Bounded quantifiers, finite perturbations, and computable-bound images**: `∃ k < B x` and
   `∀ k < B x` preserve `IsSigma Z n`, `IsPi Z n`, and `IsDelta Z n` for all `Z` and `n`,
   implying closure under finite modifications and computable maps with computable fiber bounds.
2. **Finite-to-one reducibility, arithmetical classes, class immunity, and cohesiveness**: We
   develop `Set.FiniteToOneReducible`, `Set.IsFiniteToOneDownwardClosed`, `Set.infiniteDeltaClass`,
   `Set.infiniteSigmaClass`, `Set.infinitePiClass`, `Set.ClassImmune`, `Set.ClassCoimmune`, and
   `Set.IsCohesiveIn` (`Set.IsCohesiveIn.classImmune_pi_one`).
3. **Existence theorems**: Every infinite `Σ⁰ₙ(Z)` set (`1 ≤ n`) contains an infinite `Δ⁰ₙ(Z)`
   subset; relativized Post simple sets (`Computability.postSimpleSetIn`) yield `Π⁰ₙ(Z)` sets
   immune to `Δ⁰ₙ(Z)` and `Σ⁰ₙ(Z)`; a `Z'`-computable greedy construction yields an infinite
   `Δ⁰_{n+1}(Z)` set immune to `Π⁰ₙ(Z)`; and any `A ≰_T B` computes an infinite `Δ⁰₁(B)`-immune
   set.

## Main declarations

- `TauCeti.ArithmeticalHierarchy.IsSigma.exists_lt`, `IsSigma.forall_lt`, `IsPi.exists_lt`,
  `IsPi.forall_lt`, `IsDelta.exists_lt`, `IsDelta.forall_lt`,
  `IsSigma.image_of_computable_bound`, `IsPi.image_of_computable_bound`,
  `IsDelta.image_of_computable_bound`, `IsSigma.image`.
- `Set.isDelta_mem_of_finite`, `Set.isDelta_mem_Ici`,
  `Set.FiniteToOneReducible`, `Set.IsFiniteToOneDownwardClosed`, `Set.infiniteDeltaClass`,
  `Set.infiniteSigmaClass`, `Set.infinitePiClass`, `Set.ClassImmune`, `Set.ClassCoimmune`,
  `Set.IsCohesiveIn`, `Set.IsCohesiveIn.classImmune_pi_one`,
  `Set.exists_isDelta_one_subset_of_isSigma_one`, `Set.exists_isDelta_subset_of_isSigma`,
  `Set.classImmune_infiniteDeltaClass_iff_infiniteSigmaClass`,
  `Set.exists_isPi_one_and_immune`, `Set.exists_isPi_and_classImmune_delta`,
  `Set.exists_isPi_and_classImmune_sigma`, `Set.exists_isDelta_two_and_classImmune_pi_one`,
  `Set.exists_isDelta_succ_and_classImmune_pi`,
  `Set.exists_turingReducible_and_classImmune_of_not_turingReducible`.
- `Computability.postWitnessIn`, `Computability.postSimpleSetIn`.

## References

* E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316.
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapters III–V.
-/

@[expose] public section

universe u

open Encodable Denumerable

/-! ### Bounded quantifiers, finite perturbations, and computable-bound images -/

namespace TauCeti.ArithmeticalHierarchy

section OracleHelpers

private lemma computableIn_cond {O : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t f : α → β} (hc : ComputableIn O c) (ht : ComputableIn O t)
    (hf : ComputableIn O f) : ComputableIn O (fun a ↦ cond (c a) (t a) (f a)) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (ht.pair hf))

private lemma computableIn_eq_zero {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {f : α → ℕ} (hf : ComputableIn O f) : ComputableIn O (fun a ↦ decide (f a = 0)) :=
  (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).computableIn.comp hf

private lemma recursiveIn_rfind_bool {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {c : α × ℕ → Bool} (hc : ComputableIn O c) :
    RecursiveIn O (fun x ↦ Nat.rfind fun y ↦ Part.some (c (x, y))) := by
  refine (Nat.RecursiveIn.rfind (Primrec.not.computableIn.comp hc)).of_eq fun m ↦ ?_
  cases e : decode (α := α) m with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some x =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
    congr 1; funext y; cases c (x, y) <;> rfl

private lemma computableIn_find_bool {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {c : α × ℕ → Bool} (hc : ComputableIn O c) (hex : ∀ x, ∃ y, c (x, y) = true) :
    ComputableIn O (fun x ↦ Nat.find (hex x)) :=
  (recursiveIn_rfind_bool hc).of_eq_tot fun x ↦ Nat.mem_rfind.2
    ⟨by simp [Nat.find_spec (hex x)], fun {y} hy ↦
      by simp [Bool.eq_false_iff.2 (Nat.find_min (hex x) hy)]⟩

private def firstBelowStep {α : Type*} (test : α × ℕ → Bool) (a : α) (q : ℕ × ℕ) : ℕ :=
  cond (decide (q.2 = 0)) (cond (test (a, q.1)) (q.1 + 1) 0) q.2

private def firstBelow {α : Type*} (test : α × ℕ → Bool) (a : α) (bound : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun e acc ↦ firstBelowStep test a (e, acc)) bound

private lemma computableIn_firstBelow {O : Set (ℕ →. ℕ)} {α : Type*} [Primcodable α]
    {test : α × ℕ → Bool} {B : α → ℕ} (htest : ComputableIn O test) (hB : ComputableIn O B) :
    ComputableIn O (fun a ↦ firstBelow test a (B a)) :=
  ComputableIn.nat_rec hB (ComputableIn.const 0)
    (computableIn_cond (computableIn_eq_zero (ComputableIn.snd.comp ComputableIn.snd))
      (computableIn_cond (htest.comp (ComputableIn.fst.pair
        (ComputableIn.fst.comp ComputableIn.snd)))
        (Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd))
        (ComputableIn.const 0)) (ComputableIn.snd.comp ComputableIn.snd))

private lemma firstBelow_mem_of_eq_succ {α : Type*} {test : α × ℕ → Bool} {a : α} {bound e : ℕ} :
    firstBelow test a bound = e + 1 → e < bound ∧ test (a, e) = true := by
  induction bound with
  | zero => simp [firstBelow]
  | succ m ih =>
    change firstBelowStep test a (m, firstBelow test a m) = e + 1 → _
    cases h : firstBelow test a m with
    | zero =>
      simp only [firstBelowStep, decide_true, Bool.cond_true]
      cases ht : test (a, m) <;> simp only [Bool.cond_true, Bool.cond_false]
      · intro h0; cases h0
      · intro heq; obtain rfl : m = e := Nat.succ.inj heq; exact ⟨Nat.lt_succ_self m, ht⟩
    | succ k =>
      simp only [firstBelowStep]; rw [show decide (k + 1 = 0) = false from rfl, Bool.cond_false]
      intro hke; obtain ⟨hkm, htk⟩ := ih (h.trans hke); exact ⟨Nat.lt_succ_of_lt hkm, htk⟩

private lemma firstBelow_ne_zero_of_lt {α : Type*} {test : α × ℕ → Bool} {a : α} {bound e : ℕ}
    (he : e < bound) (ht : test (a, e) = true) : firstBelow test a bound ≠ 0 := by
  induction bound with
  | zero => omega
  | succ m ih =>
    change firstBelowStep test a (m, firstBelow test a m) ≠ 0
    cases h : firstBelow test a m with
    | zero =>
      simp only [firstBelowStep, decide_true, Bool.cond_true]
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with hlt | rfl
      · exact False.elim (ih hlt h)
      · simp [ht]
    | succ _ => simp [firstBelowStep]

end OracleHelpers

section FinitePerturbationsAndImages

private lemma isSigma_zero_of_computablePred {Z : Set ℕ} {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : ComputablePred p) : IsSigma Z 0 p :=
  let ⟨b, hb, h⟩ := ComputablePred.computable_iff.1 hp
  isSigma_zero_iff.2 ⟨b, hb.computableIn, fun x ↦ by rw [h]⟩

private lemma isDelta_mem_of_finite_aux {Z : Set ℕ} {α : Type*} [Primcodable α] {F : Set α}
    (hF : F.Finite) (n : ℕ) : IsDelta Z n (· ∈ F) :=
  (isDelta_zero_iff.2 (isSigma_zero_of_computablePred hF.computablePred_mem)).of_le (Nat.zero_le n)

/-- Removing a finite set preserves `IsSigma Z n`. -/
theorem IsSigma.diff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsSigma Z n (· ∈ A)) (hF : F.Finite) : IsSigma Z n (· ∈ A \ F) :=
  hA.and (isSigma_not_iff.2 (isDelta_iff.1 (isDelta_mem_of_finite_aux hF n)).2)

/-- Adjoining a finite set preserves `IsSigma Z n`. -/
theorem IsSigma.union_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsSigma Z n (· ∈ A)) (hF : F.Finite) : IsSigma Z n (· ∈ A ∪ F) :=
  hA.or (isDelta_iff.1 (isDelta_mem_of_finite_aux hF n)).1

/-- Removing a finite set preserves `IsPi Z n`. -/
theorem IsPi.diff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsPi Z n (· ∈ A)) (hF : F.Finite) : IsPi Z n (· ∈ A \ F) :=
  hA.and (isPi_not_iff.2 (isDelta_iff.1 (isDelta_mem_of_finite_aux hF n)).1)

/-- Adjoining a finite set preserves `IsPi Z n`. -/
theorem IsPi.union_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsPi Z n (· ∈ A)) (hF : F.Finite) : IsPi Z n (· ∈ A ∪ F) :=
  hA.or (isDelta_iff.1 (isDelta_mem_of_finite_aux hF n)).2

/-- Removing a finite set preserves `IsDelta Z n`. -/
theorem IsDelta.diff_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsDelta Z n (· ∈ A)) (hF : F.Finite) : IsDelta Z n (· ∈ A \ F) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hA).1.diff_finite hF, (isDelta_iff.1 hA).2.diff_finite hF⟩

/-- Adjoining a finite set preserves `IsDelta Z n`. -/
theorem IsDelta.union_finite {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {A F : Set α}
    (hA : IsDelta Z n (· ∈ A)) (hF : F.Finite) : IsDelta Z n (· ∈ A ∪ F) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hA).1.union_finite hF, (isDelta_iff.1 hA).2.union_finite hF⟩

private lemma isSigma_zero_eq_comp_snd {Z : Set ℕ} {g : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g) :
    IsSigma Z 0 (fun p : ℕ × ℕ ↦ g p.2 = p.1) :=
  isSigma_zero_iff.2 ⟨fun p ↦ decide (g p.2 = p.1),
    Primrec.eq.decide.computableIn.comp ((hg.comp ComputableIn.snd).pair ComputableIn.fst),
    fun _ ↦ by simp⟩

private lemma mem_image_iff_exists_lt_bound {A : Set ℕ} {g B : ℕ → ℕ}
    (hbound : ∀ m : ℕ, m < B (g m)) (y : ℕ) : y ∈ g '' A ↔ ∃ m < B y, g m = y ∧ m ∈ A :=
  ⟨by rintro ⟨m, hmA, rfl⟩; exact ⟨m, hbound m, rfl, hmA⟩,
   by rintro ⟨m, -, rfl, hmA⟩; exact ⟨m, hmA, rfl⟩⟩

/-- Forward images under `Z`-computable maps with a `Z`-computable fiber bound preserve
`IsSigma Z n`. -/
theorem IsSigma.image_of_computable_bound {Z : Set ℕ} {n : ℕ} {A : Set ℕ}
    (hA : IsSigma Z n (· ∈ A)) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    IsSigma Z n (· ∈ g '' A) :=
  (((isSigma_zero_eq_comp_snd hg).of_le (Nat.zero_le n)).and
    (hA.preimage ComputableIn.snd)).exists_lt hB |>.of_eq
    fun y ↦ (mem_image_iff_exists_lt_bound hbound y).symm

/-- Forward images under `Z`-computable maps with a `Z`-computable fiber bound preserve
`IsPi Z n`. -/
theorem IsPi.image_of_computable_bound {Z : Set ℕ} {n : ℕ} {A : Set ℕ}
    (hA : IsPi Z n (· ∈ A)) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    IsPi Z n (· ∈ g '' A) :=
  (((isPi_zero_iff.2 (isSigma_zero_eq_comp_snd hg)).of_le (Nat.zero_le n)).and
    (hA.preimage ComputableIn.snd)).exists_lt hB |>.of_eq
    fun y ↦ (mem_image_iff_exists_lt_bound hbound y).symm

/-- Forward images under `Z`-computable maps with a `Z`-computable fiber bound preserve
`IsDelta Z n`. -/
theorem IsDelta.image_of_computable_bound {Z : Set ℕ} {n : ℕ} {A : Set ℕ}
    (hA : IsDelta Z n (· ∈ A)) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    IsDelta Z n (· ∈ g '' A) :=
  isDelta_iff.2 ⟨(isDelta_iff.1 hA).1.image_of_computable_bound hg hB hbound,
    (isDelta_iff.1 hA).2.image_of_computable_bound hg hB hbound⟩

/-- At level `n + 1`, forward images under `Z`-computable maps preserve `IsSigma Z (n + 1)`. -/
theorem IsSigma.image {Z : Set ℕ} {n : ℕ} {A : Set ℕ} (hA : IsSigma Z (n + 1) (· ∈ A))
    {g : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g) : IsSigma Z (n + 1) (· ∈ g '' A) :=
  (((isSigma_zero_eq_comp_snd hg).of_le (Nat.zero_le (n + 1))).and
    (hA.preimage ComputableIn.snd)).exists_nat.of_eq fun _ ↦ by
    simp [Set.mem_image, eq_comm, and_comm]

end FinitePerturbationsAndImages

end TauCeti.ArithmeticalHierarchy

/-! ### Finite-to-one reducibility, arithmetical classes, class immunity, and cohesiveness -/

namespace Set

open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

section FiniteToOne

/-- `A` is **finite-to-one reducible** to `B` when a computable function `f : ℕ → ℕ` with finite
fibers translates `· ∈ A` to `· ∈ B`. -/
def FiniteToOneReducible (A B : Set ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ ∀ n : ℕ, n ∈ A ↔ f n ∈ B

/-- Definitional unfolding of `Set.FiniteToOneReducible`. -/
theorem finiteToOneReducible_def (A B : Set ℕ) : FiniteToOneReducible A B =
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ ∀ n : ℕ, n ∈ A ↔ f n ∈ B := rfl

/-- Equivalence characterization of `Set.FiniteToOneReducible`. -/
@[simp, grind =] theorem finiteToOneReducible_iff {A B : Set ℕ} : FiniteToOneReducible A B ↔
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ ∀ n : ℕ, n ∈ A ↔ f n ∈ B := Iff.rfl

/-- Reflexivity of finite-to-one reducibility. -/
@[refl] theorem FiniteToOneReducible.refl (A : Set ℕ) : FiniteToOneReducible A A :=
  ⟨id, Computable.id, fun y ↦ (Set.finite_singleton y).subset fun _ hx ↦ hx, fun _ ↦ Iff.rfl⟩

/-- Transitivity of finite-to-one reducibility. -/
@[trans] theorem FiniteToOneReducible.trans {A B C : Set ℕ} (hAB : FiniteToOneReducible A B)
    (hBC : FiniteToOneReducible B C) : FiniteToOneReducible A C :=
  let ⟨f, hf, hffib, hfiff⟩ := hAB; let ⟨g, hg, hgfib, hgiff⟩ := hBC
  ⟨g ∘ f, hg.comp hf, fun z ↦ ((hgfib z).biUnion fun y _ ↦ hffib y).subset
    fun _ hx ↦ Set.mem_biUnion hx rfl, fun n ↦ (hfiff n).trans (hgiff (f n))⟩

/-- Every finite-to-one reduction is a many-one reduction. -/
theorem FiniteToOneReducible.toManyOne {A B : Set ℕ} (h : FiniteToOneReducible A B) :
    ManyOneReducible (· ∈ A) (· ∈ B) := let ⟨f, hf, _, hiff⟩ := h; ⟨f, hf, hiff⟩

/-- Every one-one reduction gives a finite-to-one reduction. -/
theorem FiniteToOneReducible.of_oneOneReducible {A B : Set ℕ}
    (h : OneOneReducible (· ∈ A) (· ∈ B)) : FiniteToOneReducible A B :=
  let ⟨f, hf, hinj, hiff⟩ := h; ⟨f, hf, fun y ↦ (Set.finite_singleton y).preimage hinj.injOn, hiff⟩

/-- `IsSigma Z n` pulls back along finite-to-one reductions. -/
theorem FiniteToOneReducible.isSigma {Z : Set ℕ} {n : ℕ} {A B : Set ℕ}
    (hAB : FiniteToOneReducible A B) (hB : IsSigma Z n (· ∈ B)) : IsSigma Z n (· ∈ A) :=
  let ⟨_, hf, _, hiff⟩ := hAB; (hB.preimage hf.computableIn).of_eq fun k ↦ (hiff k).symm

/-- `IsPi Z n` pulls back along finite-to-one reductions. -/
theorem FiniteToOneReducible.isPi {Z : Set ℕ} {n : ℕ} {A B : Set ℕ}
    (hAB : FiniteToOneReducible A B) (hB : IsPi Z n (· ∈ B)) : IsPi Z n (· ∈ A) :=
  let ⟨_, hf, _, hiff⟩ := hAB; (hB.preimage hf.computableIn).of_eq fun k ↦ (hiff k).symm

/-- `IsDelta Z n` pulls back along finite-to-one reductions. -/
theorem FiniteToOneReducible.isDelta {Z : Set ℕ} {n : ℕ} {A B : Set ℕ}
    (hAB : FiniteToOneReducible A B) (hB : IsDelta Z n (· ∈ B)) : IsDelta Z n (· ∈ A) :=
  isDelta_iff.2 ⟨hAB.isSigma (isDelta_iff.1 hB).1, hAB.isPi (isDelta_iff.1 hB).2⟩

/-- A collection `ℬ` of sets of natural numbers is **finite-to-one downward closed** when every
member is infinite and `A.Infinite → B ∈ ℬ → FiniteToOneReducible A B → A ∈ ℬ`. -/
def IsFiniteToOneDownwardClosed (ℬ : Set (Set ℕ)) : Prop :=
  (∀ N ∈ ℬ, N.Infinite) ∧ ∀ ⦃A B : Set ℕ⦄, A.Infinite → B ∈ ℬ → FiniteToOneReducible A B → A ∈ ℬ

/-- Definitional unfolding of `Set.IsFiniteToOneDownwardClosed`. -/
theorem isFiniteToOneDownwardClosed_def (ℬ : Set (Set ℕ)) : IsFiniteToOneDownwardClosed ℬ =
    ((∀ N ∈ ℬ, N.Infinite) ∧
      ∀ ⦃A B : Set ℕ⦄, A.Infinite → B ∈ ℬ → FiniteToOneReducible A B → A ∈ ℬ) := rfl

/-- Equivalence characterization of `Set.IsFiniteToOneDownwardClosed`. -/
@[simp, grind =] theorem isFiniteToOneDownwardClosed_iff {ℬ : Set (Set ℕ)} :
    IsFiniteToOneDownwardClosed ℬ ↔ (∀ N ∈ ℬ, N.Infinite) ∧
      ∀ ⦃A B : Set ℕ⦄, A.Infinite → B ∈ ℬ → FiniteToOneReducible A B → A ∈ ℬ := Iff.rfl

end FiniteToOne

section InfiniteClasses

/-- Membership in any finite subset of a `Primcodable` type is `Δ⁰ₙ(Z)`. -/
theorem isDelta_mem_of_finite {Z : Set ℕ} {α : Type*} [Primcodable α] {F : Set α}
    (hF : F.Finite) (n : ℕ) : IsDelta Z n (· ∈ F) :=
  isDelta_mem_of_finite_aux hF n

/-- Membership in any upper interval `Set.Ici b` is `Δ⁰ₙ(Z)`. -/
theorem isDelta_mem_Ici (Z : Set ℕ) (b n : ℕ) : IsDelta Z n (· ∈ Set.Ici b) :=
  (isDelta_zero_iff.2 (isSigma_zero_iff.2 ⟨fun x ↦ decide (b ≤ x),
    (Primrec.nat_le.decide.comp (Primrec.const b) Primrec.id).computableIn,
    fun _ ↦ by simp⟩)).of_le (Nat.zero_le n)

/-- The class of infinite `Δ⁰ₙ(Z)` sets of natural numbers. -/
def infiniteDeltaClass (Z : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {N : Set ℕ | N.Infinite ∧ IsDelta Z n (· ∈ N)}

/-- The class of infinite `Σ⁰ₙ(Z)` sets of natural numbers. -/
def infiniteSigmaClass (Z : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {N : Set ℕ | N.Infinite ∧ IsSigma Z n (· ∈ N)}

/-- The class of infinite `Π⁰ₙ(Z)` sets of natural numbers. -/
def infinitePiClass (Z : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {N : Set ℕ | N.Infinite ∧ IsPi Z n (· ∈ N)}

/-- Definitional unfolding of `Set.infiniteDeltaClass`. -/
theorem infiniteDeltaClass_def (Z : Set ℕ) (n : ℕ) :
    infiniteDeltaClass Z n = {N : Set ℕ | N.Infinite ∧ IsDelta Z n (· ∈ N)} := rfl

/-- Definitional unfolding of `Set.infiniteSigmaClass`. -/
theorem infiniteSigmaClass_def (Z : Set ℕ) (n : ℕ) :
    infiniteSigmaClass Z n = {N : Set ℕ | N.Infinite ∧ IsSigma Z n (· ∈ N)} := rfl

/-- Definitional unfolding of `Set.infinitePiClass`. -/
theorem infinitePiClass_def (Z : Set ℕ) (n : ℕ) :
    infinitePiClass Z n = {N : Set ℕ | N.Infinite ∧ IsPi Z n (· ∈ N)} := rfl

/-- Membership in `Set.infiniteDeltaClass Z n`. -/
@[simp, grind =] theorem mem_infiniteDeltaClass {Z : Set ℕ} {n : ℕ} {N : Set ℕ} :
    N ∈ infiniteDeltaClass Z n ↔ N.Infinite ∧ IsDelta Z n (· ∈ N) := Iff.rfl

/-- Membership in `Set.infiniteSigmaClass Z n`. -/
@[simp, grind =] theorem mem_infiniteSigmaClass {Z : Set ℕ} {n : ℕ} {N : Set ℕ} :
    N ∈ infiniteSigmaClass Z n ↔ N.Infinite ∧ IsSigma Z n (· ∈ N) := Iff.rfl

/-- Membership in `Set.infinitePiClass Z n`. -/
@[simp, grind =] theorem mem_infinitePiClass {Z : Set ℕ} {n : ℕ} {N : Set ℕ} :
    N ∈ infinitePiClass Z n ↔ N.Infinite ∧ IsPi Z n (· ∈ N) := Iff.rfl

/-- `Set.infiniteDeltaClass Z n` is finite-to-one downward closed. -/
theorem isFiniteToOneDownwardClosed_infiniteDeltaClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteToOneDownwardClosed (infiniteDeltaClass Z n) :=
  ⟨fun _ hN ↦ hN.1, fun _ _ hA hB hAB ↦ ⟨hA, hAB.isDelta hB.2⟩⟩

/-- `Set.infiniteSigmaClass Z n` is finite-to-one downward closed. -/
theorem isFiniteToOneDownwardClosed_infiniteSigmaClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteToOneDownwardClosed (infiniteSigmaClass Z n) :=
  ⟨fun _ hN ↦ hN.1, fun _ _ hA hB hAB ↦ ⟨hA, hAB.isSigma hB.2⟩⟩

/-- `Set.infinitePiClass Z n` is finite-to-one downward closed. -/
theorem isFiniteToOneDownwardClosed_infinitePiClass (Z : Set ℕ) (n : ℕ) :
    IsFiniteToOneDownwardClosed (infinitePiClass Z n) :=
  ⟨fun _ hN ↦ hN.1, fun _ _ hA hB hAB ↦ ⟨hA, hAB.isPi hB.2⟩⟩

private lemma infinite_image_of_finite_fibers {N : Set ℕ} (hN : N.Infinite) {g : ℕ → ℕ}
    (hfib : ∀ y : ℕ, (g ⁻¹' {y}).Finite) : (g '' N).Infinite := fun himg ↦
  hN ((himg.biUnion fun y _ ↦ hfib y).subset fun _ hx ↦
    Set.mem_biUnion (Set.mem_image_of_mem g hx) rfl)

private lemma infinite_image_of_bound {N : Set ℕ} (hN : N.Infinite) {g B : ℕ → ℕ}
    (hbound : ∀ m : ℕ, m < B (g m)) : (g '' N).Infinite :=
  infinite_image_of_finite_fibers hN fun y ↦ (Set.finite_Iio (B y)).subset fun _ hm ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hm; exact hm ▸ hbound _

private lemma infinite_inter_Ici {N : Set ℕ} (hN : N.Infinite) (b : ℕ) : (N ∩ Set.Ici b).Infinite :=
  (hN.sdiff (Set.finite_Iio b)).mono fun _ hx ↦ by simpa [Set.mem_Iio, Set.mem_Ici, not_lt] using hx

/-- Removing finitely many elements preserves `Set.infiniteDeltaClass Z n`. -/
theorem infiniteDeltaClass_diff_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infiniteDeltaClass Z n) (hF : F.Finite) : N \ F ∈ infiniteDeltaClass Z n :=
  ⟨hN.1.sdiff hF, hN.2.diff_finite hF⟩

/-- Adjoining finitely many elements preserves `Set.infiniteDeltaClass Z n`. -/
theorem infiniteDeltaClass_union_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infiniteDeltaClass Z n) (hF : F.Finite) : N ∪ F ∈ infiniteDeltaClass Z n :=
  ⟨hN.1.mono Set.subset_union_left, hN.2.union_finite hF⟩

/-- Truncating to `Set.Ici b` preserves `Set.infiniteDeltaClass Z n`. -/
theorem infiniteDeltaClass_inter_Ici {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infiniteDeltaClass Z n) (b : ℕ) : N ∩ Set.Ici b ∈ infiniteDeltaClass Z n :=
  ⟨infinite_inter_Ici hN.1 b, hN.2.and (isDelta_mem_Ici Z b n)⟩

/-- Computable preimages preserving infinitude preserve `Set.infiniteDeltaClass Z n`. -/
theorem infiniteDeltaClass_preimage {Z : Set ℕ} {n : ℕ} {B : Set ℕ}
    (hB : B ∈ infiniteDeltaClass Z n) {f : ℕ → ℕ} (hf : ComputableIn {Z.oracle} f)
    (hinf : (f ⁻¹' B).Infinite) : f ⁻¹' B ∈ infiniteDeltaClass Z n := ⟨hinf, hB.2.preimage hf⟩

/-- Computably bounded forward images preserve `Set.infiniteDeltaClass Z n`. -/
theorem infiniteDeltaClass_image_of_computable_bound {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infiniteDeltaClass Z n) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    g '' N ∈ infiniteDeltaClass Z n :=
  ⟨infinite_image_of_bound hN.1 hbound, hN.2.image_of_computable_bound hg hB hbound⟩

/-- Removing finitely many elements preserves `Set.infiniteSigmaClass Z n`. -/
theorem infiniteSigmaClass_diff_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infiniteSigmaClass Z n) (hF : F.Finite) : N \ F ∈ infiniteSigmaClass Z n :=
  ⟨hN.1.sdiff hF, hN.2.diff_finite hF⟩

/-- Adjoining finitely many elements preserves `Set.infiniteSigmaClass Z n`. -/
theorem infiniteSigmaClass_union_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infiniteSigmaClass Z n) (hF : F.Finite) : N ∪ F ∈ infiniteSigmaClass Z n :=
  ⟨hN.1.mono Set.subset_union_left, hN.2.union_finite hF⟩

/-- Truncating to `Set.Ici b` preserves `Set.infiniteSigmaClass Z n`. -/
theorem infiniteSigmaClass_inter_Ici {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infiniteSigmaClass Z n) (b : ℕ) : N ∩ Set.Ici b ∈ infiniteSigmaClass Z n :=
  ⟨infinite_inter_Ici hN.1 b, hN.2.and (isDelta_iff.1 (isDelta_mem_Ici Z b n)).1⟩

/-- Computable preimages preserving infinitude preserve `Set.infiniteSigmaClass Z n`. -/
theorem infiniteSigmaClass_preimage {Z : Set ℕ} {n : ℕ} {B : Set ℕ}
    (hB : B ∈ infiniteSigmaClass Z n) {f : ℕ → ℕ} (hf : ComputableIn {Z.oracle} f)
    (hinf : (f ⁻¹' B).Infinite) : f ⁻¹' B ∈ infiniteSigmaClass Z n := ⟨hinf, hB.2.preimage hf⟩

/-- Computably bounded forward images preserve `Set.infiniteSigmaClass Z n`. -/
theorem infiniteSigmaClass_image_of_computable_bound {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infiniteSigmaClass Z n) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    g '' N ∈ infiniteSigmaClass Z n :=
  ⟨infinite_image_of_bound hN.1 hbound, hN.2.image_of_computable_bound hg hB hbound⟩

/-- At level `n + 1`, `Z`-computable finite-to-one images preserve `infiniteSigmaClass`. -/
theorem infiniteSigmaClass_image_of_finite_fibers {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infiniteSigmaClass Z (n + 1)) {g : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hfib : ∀ y : ℕ, (g ⁻¹' {y}).Finite) : g '' N ∈ infiniteSigmaClass Z (n + 1) :=
  ⟨infinite_image_of_finite_fibers hN.1 hfib, hN.2.image hg⟩

/-- Removing finitely many elements preserves `Set.infinitePiClass Z n`. -/
theorem infinitePiClass_diff_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infinitePiClass Z n) (hF : F.Finite) : N \ F ∈ infinitePiClass Z n :=
  ⟨hN.1.sdiff hF, hN.2.diff_finite hF⟩

/-- Adjoining finitely many elements preserves `Set.infinitePiClass Z n`. -/
theorem infinitePiClass_union_finite {Z : Set ℕ} {n : ℕ} {N F : Set ℕ}
    (hN : N ∈ infinitePiClass Z n) (hF : F.Finite) : N ∪ F ∈ infinitePiClass Z n :=
  ⟨hN.1.mono Set.subset_union_left, hN.2.union_finite hF⟩

/-- Truncating to `Set.Ici b` preserves `Set.infinitePiClass Z n`. -/
theorem infinitePiClass_inter_Ici {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infinitePiClass Z n) (b : ℕ) : N ∩ Set.Ici b ∈ infinitePiClass Z n :=
  ⟨infinite_inter_Ici hN.1 b, hN.2.and (isDelta_iff.1 (isDelta_mem_Ici Z b n)).2⟩

/-- Computable preimages preserving infinitude preserve `Set.infinitePiClass Z n`. -/
theorem infinitePiClass_preimage {Z : Set ℕ} {n : ℕ} {B : Set ℕ}
    (hB : B ∈ infinitePiClass Z n) {f : ℕ → ℕ} (hf : ComputableIn {Z.oracle} f)
    (hinf : (f ⁻¹' B).Infinite) : f ⁻¹' B ∈ infinitePiClass Z n := ⟨hinf, hB.2.preimage hf⟩

/-- Computably bounded forward images preserve `Set.infinitePiClass Z n`. -/
theorem infinitePiClass_image_of_computable_bound {Z : Set ℕ} {n : ℕ} {N : Set ℕ}
    (hN : N ∈ infinitePiClass Z n) {g B : ℕ → ℕ} (hg : ComputableIn {Z.oracle} g)
    (hB : ComputableIn {Z.oracle} B) (hbound : ∀ m : ℕ, m < B (g m)) :
    g '' N ∈ infinitePiClass Z n :=
  ⟨infinite_image_of_bound hN.1 hbound, hN.2.image_of_computable_bound hg hB hbound⟩

/-- `Set.infiniteDeltaClass Z n ⊆ Set.infiniteSigmaClass Z n`. -/
theorem infiniteDeltaClass_subset_infiniteSigmaClass (Z : Set ℕ) (n : ℕ) :
    infiniteDeltaClass Z n ⊆ infiniteSigmaClass Z n := fun _ hN ↦ ⟨hN.1, (isDelta_iff.1 hN.2).1⟩

/-- `Set.infiniteDeltaClass Z n ⊆ Set.infinitePiClass Z n`. -/
theorem infiniteDeltaClass_subset_infinitePiClass (Z : Set ℕ) (n : ℕ) :
    infiniteDeltaClass Z n ⊆ infinitePiClass Z n := fun _ hN ↦ ⟨hN.1, (isDelta_iff.1 hN.2).2⟩

/-- Positive witness: `Set.univ ∈ Set.infiniteDeltaClass Z n`. -/
theorem univ_mem_infiniteDeltaClass (Z : Set ℕ) (n : ℕ) : Set.univ ∈ infiniteDeltaClass Z n :=
  ⟨Set.infinite_univ, (isDelta_mem_Ici Z 0 n).of_eq fun _ ↦ by simp⟩

/-- Negative witness: `∅ ∉ Set.infiniteDeltaClass Z n`. -/
theorem not_empty_mem_infiniteDeltaClass (Z : Set ℕ) (n : ℕ) :
    (∅ : Set ℕ) ∉ infiniteDeltaClass Z n := fun h ↦ h.1 Set.finite_empty

end InfiniteClasses

section ClassImmunity

/-- A set `A : Set ℕ` is **class-immune** with respect to `ℬ : Set (Set ℕ)` when `A` is infinite
and contains no infinite member of `ℬ`. -/
def ClassImmune (ℬ : Set (Set ℕ)) (A : Set ℕ) : Prop := A.Infinite ∧ ∀ B ∈ ℬ, B.Infinite → ¬B ⊆ A

/-- Definitional unfolding of `Set.ClassImmune`. -/
theorem classImmune_def (ℬ : Set (Set ℕ)) (A : Set ℕ) :
    ClassImmune ℬ A = (A.Infinite ∧ ∀ B ∈ ℬ, B.Infinite → ¬B ⊆ A) := rfl

/-- Equivalence characterization of `Set.ClassImmune`. -/
@[simp, grind =] theorem classImmune_iff {ℬ : Set (Set ℕ)} {A : Set ℕ} :
    ClassImmune ℬ A ↔ A.Infinite ∧ ∀ B ∈ ℬ, B.Infinite → ¬B ⊆ A := Iff.rfl

/-- A set `A : Set ℕ` is **class-coimmune** with respect to `ℬ` when `Aᶜ` is `ℬ`-immune. -/
def ClassCoimmune (ℬ : Set (Set ℕ)) (A : Set ℕ) : Prop := ClassImmune ℬ Aᶜ

/-- Definitional unfolding of `Set.ClassCoimmune`. -/
theorem classCoimmune_def (ℬ : Set (Set ℕ)) (A : Set ℕ) :
    ClassCoimmune ℬ A = ClassImmune ℬ Aᶜ := rfl

/-- Equivalence characterization of `Set.ClassCoimmune`. -/
@[simp, grind =] theorem classCoimmune_iff {ℬ : Set (Set ℕ)} {A : Set ℕ} :
    ClassCoimmune ℬ A ↔ Aᶜ.Infinite ∧ ∀ B ∈ ℬ, B.Infinite → ¬B ⊆ Aᶜ := Iff.rfl

/-- An infinite subset of a `ℬ`-immune set is `ℬ`-immune. -/
theorem ClassImmune.mono {ℬ : Set (Set ℕ)} {A Y : Set ℕ} (hA : ClassImmune ℬ A) (hYA : Y ⊆ A)
    (hY : Y.Infinite) : ClassImmune ℬ Y :=
  ⟨hY, fun B hB hBinf hBY ↦ hA.2 B hB hBinf (hBY.trans hYA)⟩

/-- Class immunity is antitone in `ℬ`. -/
theorem ClassImmune.anti_class {ℬ₁ ℬ₂ : Set (Set ℕ)} {A : Set ℕ} (hsub : ℬ₁ ⊆ ℬ₂)
    (hA : ClassImmune ℬ₂ A) : ClassImmune ℬ₁ A := ⟨hA.1, fun B hB ↦ hA.2 B (hsub hB)⟩

/-- Removing finitely many elements from a `ℬ`-immune set preserves `ℬ`-immunity. -/
theorem ClassImmune.diff_finite {ℬ : Set (Set ℕ)} {A F : Set ℕ} (hA : ClassImmune ℬ A)
    (hF : F.Finite) : ClassImmune ℬ (A \ F) := hA.mono Set.sdiff_subset (hA.1.sdiff hF)

/-- Adjoining finitely many elements preserves `ℬ`-immunity when `ℬ` is closed under `\ F`. -/
theorem ClassImmune.union_finite_of_diff {ℬ : Set (Set ℕ)} {A F : Set ℕ} (hA : ClassImmune ℬ A)
    (hF : F.Finite) (hclosed : ∀ B ∈ ℬ, (B \ F).Infinite → B \ F ∈ ℬ) : ClassImmune ℬ (A ∪ F) :=
  ⟨hA.1.mono Set.subset_union_left, fun B hB hBinf hsub ↦
    let hBF := hBinf.sdiff hF
    hA.2 (B \ F) (hclosed B hB hBF) hBF fun _ hx ↦ (hsub hx.1).resolve_right hx.2⟩

/-- A `ℬ`-coimmune set meets every infinite member of `ℬ`. -/
theorem ClassCoimmune.inter_nonempty {ℬ : Set (Set ℕ)} {A B : Set ℕ} (hA : ClassCoimmune ℬ A)
    (hB : B ∈ ℬ) (hBinf : B.Infinite) : (B ∩ A).Nonempty := by
  by_contra h; exact hA.2 B hB hBinf fun _ hxB hxA ↦ h ⟨_, hxB, hxA⟩

/-- Immunity with respect to `Set.infiniteSigmaClass ∅ 1` is standard `Set.Immune`. -/
theorem classImmune_infiniteSigmaClass_empty_one_iff_immune {A : Set ℕ} :
    ClassImmune (infiniteSigmaClass ∅ 1) A ↔ A.Immune :=
  ⟨fun hA ↦ ⟨hA.1, fun W hW hWinf ↦ hA.2 W ⟨hWinf, isSigma_one_empty_iff_rePred.2 hW⟩ hWinf⟩,
    fun hA ↦ ⟨hA.infinite, fun B hB hBinf ↦
      hA.not_subset B (isSigma_one_empty_iff_rePred.1 hB.2) hBinf⟩⟩

/-- Immunity with respect to `Set.infiniteDeltaClass ∅ 1` is standard `Set.Immune`. -/
theorem classImmune_infiniteDeltaClass_empty_one_iff_immune {A : Set ℕ} :
    ClassImmune (infiniteDeltaClass ∅ 1) A ↔ A.Immune := by
  rw [Set.immune_iff_forall_computablePred]
  exact ⟨fun hA ↦ ⟨hA.1, fun C hC hCinf ↦
      hA.2 C ⟨hCinf, TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.2 hC⟩
        hCinf⟩,
    fun ⟨hAinf, hno⟩ ↦ ⟨hAinf, fun B hB hBinf ↦
      hno B (TauCeti.ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.1 hB.2) hBinf⟩⟩

end ClassImmunity

section Cohesiveness

/-- A set `C : Set ℕ` is **cohesive relative to `Z`** when `C` is infinite and every `Σ⁰₁(Z)`
set splits `C` unevenly: either `W ∩ C` or `Wᶜ ∩ C` is finite. -/
def IsCohesiveIn (Z : Set ℕ) (C : Set ℕ) : Prop :=
  C.Infinite ∧ ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → (W ∩ C).Finite ∨ (Wᶜ ∩ C).Finite

/-- Definitional unfolding of `Set.IsCohesiveIn`. -/
theorem isCohesiveIn_def (Z : Set ℕ) (C : Set ℕ) : IsCohesiveIn Z C =
    (C.Infinite ∧ ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → (W ∩ C).Finite ∨ (Wᶜ ∩ C).Finite) := rfl

/-- Equivalence characterization of `Set.IsCohesiveIn`. -/
@[simp, grind =] theorem isCohesiveIn_iff {Z C : Set ℕ} : IsCohesiveIn Z C ↔
    C.Infinite ∧ ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → (W ∩ C).Finite ∨ (Wᶜ ∩ C).Finite := Iff.rfl

/-- Every `Z`-cohesive set that is not `Π⁰₁(Z)` is `Π⁰₁(Z)`-immune. -/
theorem IsCohesiveIn.classImmune_pi_one {Z C : Set ℕ} (hC : IsCohesiveIn Z C)
    (hnotPi : ¬IsPi Z 1 (· ∈ C)) : ClassImmune (infinitePiClass Z 1) C := by
  refine ⟨hC.1, fun P hP hPinf hPC ↦ ?_⟩
  have hPcSigma : IsSigma Z 1 (· ∈ Pᶜ) := by
    simpa [Set.mem_compl_iff] using (isSigma_not_iff.2 hP.2)
  rcases hC.2 Pᶜ hPcSigma with hfin | hfin
  · have hCeq : C = P ∪ (Pᶜ ∩ C) := by
      ext x; by_cases hxP : x ∈ P <;> simp [hxP, fun h ↦ hPC h]
    exact hnotPi (hCeq ▸ hP.2.union_finite hfin)
  · exact hPinf ((by rw [compl_compl]; exact Set.inter_eq_left.2 hPC : Pᶜᶜ ∩ C = P) ▸ hfin)

/-- Negative witness: `Set.univ` is not `Z`-cohesive for any oracle `Z`. -/
theorem not_isCohesiveIn_univ (Z : Set ℕ) : ¬IsCohesiveIn Z Set.univ := by
  intro h
  obtain ⟨b, hb, hbeq⟩ := ComputablePred.computable_iff.1 <|
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).computablePred
  have hE : IsSigma Z 1 (· ∈ {x : ℕ | x % 2 = 0}) :=
    (isSigma_zero_iff.2 ⟨b, hb.computableIn, fun x ↦ by simp [← congrFun hbeq x]⟩).one_of_zero
  rcases h.2 {x : ℕ | x % 2 = 0} hE with hfin | hfin
  · rw [Set.inter_univ] at hfin
    exact (Set.infinite_of_injective_forall_mem (f := fun k ↦ 2 * k)
      (fun x y h ↦ by dsimp only at h; omega) fun k ↦ by simp) hfin
  · rw [Set.inter_univ] at hfin
    exact (Set.infinite_of_injective_forall_mem (f := fun k ↦ 2 * k + 1)
      (fun x y h ↦ by dsimp only at h; omega) fun k ↦ by simp) hfin

/-- Positive non-vacuity witness: for every oracle `Z`, there exists a `Z`-cohesive set that is
not `Π⁰₁(Z)`. -/
theorem exists_isCohesiveIn_and_not_isPi_one (Z : Set ℕ) :
    ∃ C : Set ℕ, IsCohesiveIn Z C ∧ ¬IsPi Z 1 (· ∈ C) := by
  classical
  let W : ℕ → Set ℕ := fun e ↦
    {x | (TauCeti.Oracle.Single.Code.eval Z.oracle (ofNat TauCeti.Oracle.Single.Code e) x).Dom}
  let nextB : ℕ → {A : Set ℕ // A.Infinite} → {B : Set ℕ // B.Infinite} := fun e ⟨A, hA⟩ ↦
    if h : (W e ∩ A).Infinite then ⟨W e ∩ A, h⟩ else ⟨(W e)ᶜ ∩ A, by
      by_contra hfin
      have hunion : A = (W e ∩ A) ∪ ((W e)ᶜ ∩ A) := by ext x; by_cases hx : x ∈ W e <;> simp [hx]
      exact hA (hunion ▸ (Set.not_infinite.1 h).union (Set.not_infinite.1 hfin))⟩
  let A : ℕ → {A : Set ℕ // A.Infinite} := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun e s ↦
    let B := nextB e s; let d₀ := Nat.find (B.property.exists_gt (Nat.find B.property.nonempty))
    ⟨B.val ∩ Set.Ioi d₀, (B.property.sdiff (Set.finite_Iic d₀)).mono
      fun _ hx ↦ by simpa [Set.mem_Iic, Set.mem_Ioi, not_le] using hx⟩
  have hnextB_sub : ∀ e s, (nextB e s).val ⊆ s.val := fun e ⟨_, _⟩ ↦ by
    dsimp only [nextB]; split_ifs <;> exact Set.inter_subset_right
  have hA_anti : ∀ ⦃e k⦄, e ≤ k → (A k).val ⊆ (A e).val := fun e k hek ↦ by
    induction k, hek using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact Set.inter_subset_left.trans ((hnextB_sub k (A k)).trans ih)
  let c : ℕ → ℕ := fun e ↦ Nat.find (nextB e (A e)).property.nonempty
  let d : ℕ → ℕ := fun e ↦ Nat.find ((nextB e (A e)).property.exists_gt (c e))
  have hc_mem : ∀ e, c e ∈ (nextB e (A e)).val :=
    fun e ↦ Nat.find_spec (nextB e (A e)).property.nonempty
  have hd_mem : ∀ e, d e ∈ (nextB e (A e)).val :=
    fun e ↦ (Nat.find_spec ((nextB e (A e)).property.exists_gt (c e))).1
  have hcd_lt : ∀ e, c e < d e :=
    fun e ↦ (Nat.find_spec ((nextB e (A e)).property.exists_gt (c e))).2
  have hA_gt_d : ∀ e x, x ∈ (A (e + 1)).val → d e < x := fun _ _ hx ↦ hx.2
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun e ↦
    (hcd_lt e).trans (hA_gt_d e (c (e + 1)) (hnextB_sub (e + 1) (A (e + 1)) (hc_mem (e + 1))))
  let C : Set ℕ := Set.range c
  have hc_nextB : ∀ ⦃e k⦄, e ≤ k → c k ∈ (nextB e (A e)).val := fun e k hek ↦
    hek.eq_or_lt.elim (fun h ↦ h ▸ hc_mem e)
      (fun hlt ↦ Set.inter_subset_left (hA_anti hlt (hnextB_sub k (A k) (hc_mem k))))
  refine ⟨C, ⟨Set.infinite_range_of_injective hc_strict.injective, fun V hV ↦ ?_⟩, fun hPi ↦ ?_⟩
  · obtain ⟨code, hcode⟩ := isSigma_one_iff_exists_code.1 hV; let e := encode code
    rw [show V = W e from Set.ext fun x ↦ by simpa [W, e, ofNat_encode] using hcode x]
    by_cases hinf : (W e ∩ (A e).val).Infinite
    · refine Or.inr ((Set.finite_Iio e |>.image c).subset fun x ⟨hxW, hxC⟩ ↦ ?_)
      obtain ⟨k, rfl⟩ := hxC; refine ⟨k, ?_, rfl⟩
      by_contra hle; simp only [Set.mem_Iio, not_lt] at hle
      have hkB := hc_nextB hle; simp only [nextB, hinf, ↓reduceDIte] at hkB; exact hxW hkB.1
    · refine Or.inl ((Set.finite_Iio e |>.image c).subset fun x ⟨hxW, hxC⟩ ↦ ?_)
      obtain ⟨k, rfl⟩ := hxC; refine ⟨k, ?_, rfl⟩
      by_contra hle; simp only [Set.mem_Iio, not_lt] at hle
      have hkB := hc_nextB hle; simp only [nextB, hinf, ↓reduceDIte] at hkB; exact hkB.1 hxW
  · obtain ⟨code, hcode⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 hPi)
    let e := encode code
    have hCW : C = (W e)ᶜ := Set.ext fun x ↦ by
      simpa [W, e, ofNat_encode] using (not_iff_comm.1 (hcode x)).symm
    by_cases hinf : (W e ∩ (A e).val).Infinite
    · have hcB := hc_mem e; simp only [nextB, hinf, ↓reduceDIte] at hcB
      have hce : c e ∈ C := ⟨e, rfl⟩; rw [hCW] at hce; exact hce hcB.1
    · have hdB := hd_mem e; simp only [nextB, hinf, ↓reduceDIte] at hdB
      have hde : d e ∈ C := by rw [hCW]; exact hdB.1
      obtain ⟨k, hk⟩ := hde
      rcases le_or_gt k e with hke | hek
      · have hle := hc_strict.monotone hke; have hlt := hcd_lt e; omega
      · have hlt := hA_gt_d e (c k) (hA_anti hek (hnextB_sub k (A k) (hc_mem k))); omega

end Cohesiveness

/-! ### Relativized `Δ⁰ₙ(Z)` subsets of infinite `Σ⁰ₙ(Z)` sets -/

section RelativizedDeltaSubset

open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

/-- Every infinite `Σ⁰₁(Z)` set of natural numbers contains an infinite `Δ⁰₁(Z)` subset. -/
theorem exists_isDelta_one_subset_of_isSigma_one {Z W : Set ℕ} (hWinf : W.Infinite)
    (hW : IsSigma Z 1 (· ∈ W)) : ∃ C : Set ℕ, C ⊆ W ∧ C.Infinite ∧ IsDelta Z 1 (· ∈ C) := by
  obtain ⟨b, hb, heq⟩ := isSigma_one_iff.1 hW
  let P0 : ℕ → Bool := fun m ↦ b (m.unpair.2, m.unpair.1)
  have hEx0 : ∃ m : ℕ, P0 m = true := by
    obtain ⟨x, hxW⟩ := hWinf.nonempty; obtain ⟨s, hs⟩ := (heq x).1 hxW
    exact ⟨Nat.pair s x, by simpa [P0, Nat.unpair_pair] using hs⟩
  let P : ℕ × ℕ → Bool := fun p ↦ decide (p.1 < p.2.unpair.2) && b (p.2.unpair.2, p.2.unpair.1)
  have hExStep : ∀ bound : ℕ, ∃ m : ℕ, P (bound, m) = true := fun bound ↦ by
    obtain ⟨x, hxW, hbx⟩ := hWinf.exists_gt bound; obtain ⟨s, hs⟩ := (heq x).1 hxW
    exact ⟨Nat.pair s x, by simpa [P, Nat.unpair_pair, hbx] using hs⟩
  have hPredComp : ComputableIn {Z.oracle} P := Primrec.and.computableIn.comp
    ((Primrec.nat_lt.decide.comp Primrec.fst
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).computableIn.pair
      (hb.comp ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn.pair
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).computableIn)))
  let step : ℕ → ℕ := fun bound ↦ (Nat.find (hExStep bound)).unpair.2
  have hStepComp : ComputableIn {Z.oracle} step :=
    (Primrec.snd.comp Primrec.unpair).computableIn.comp (computableIn_find_bool hPredComp hExStep)
  let g : ℕ → ℕ :=
    fun k ↦ Nat.rec (motive := fun _ ↦ ℕ) (Nat.find hEx0).unpair.2 (fun _ ih ↦ step ih) k
  have hgComp : ComputableIn {Z.oracle} g :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (Nat.find hEx0).unpair.2)
      (show ComputableIn₂ {Z.oracle} (fun (_ : ℕ) (p : ℕ × ℕ) ↦ step p.2) from
        hStepComp.comp (ComputableIn.snd.comp ComputableIn.snd))
  have hg_succ : ∀ k, g (k + 1) = step (g k) := fun _ ↦ rfl
  have hgMono : StrictMono g := strictMono_nat_of_lt_succ fun k ↦ by
    have hs : decide (g k < step (g k)) &&
        b (step (g k), (Nat.find (hExStep (g k))).unpair.1) = true := Nat.find_spec (hExStep (g k))
    rw [hg_succ k]; exact of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) hs).1
  have hgMem : ∀ k, g k ∈ W := fun k ↦ by
    cases k with
    | zero => exact (heq _).2 ⟨_, Nat.find_spec hEx0⟩
    | succ k =>
      have hs : decide (g k < step (g k)) &&
          b (step (g k), (Nat.find (hExStep (g k))).unpair.1) = true :=
        Nat.find_spec (hExStep (g k))
      rw [hg_succ k]; exact (heq _).2 ⟨_, (Eq.mp (Bool.and_eq_true _ _) hs).2⟩
  have hC0 : IsSigma Z 0 (· ∈ Set.range g) := by
    have heq0 : IsSigma Z 0 (fun p : ℕ × ℕ ↦ g p.2 = p.1) := isSigma_zero_iff.2
      ⟨fun p ↦ decide (g p.2 = p.1),
        Primrec.eq.decide.computableIn.comp ((hgComp.comp ComputableIn.snd).pair ComputableIn.fst),
        fun _ ↦ by simp⟩
    exact (heq0.exists_lt Primrec.succ.computableIn).of_eq fun _ ↦
      ⟨by rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩,
       by rintro ⟨k, rfl⟩; exact ⟨k, Nat.lt_succ_of_le (hgMono.id_le k), rfl⟩⟩
  exact ⟨Set.range g, Set.range_subset_iff.2 hgMem,
    Set.infinite_range_of_injective hgMono.injective,
    TauCeti.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero.2 hC0⟩

/-- For every `n ≥ 1`, every infinite `Σ⁰ₙ(Z)` set of natural numbers contains an infinite
`Δ⁰ₙ(Z)` subset. -/
theorem exists_isDelta_subset_of_isSigma {Z W : Set ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hWinf : W.Infinite) (hW : IsSigma Z n (· ∈ W)) :
    ∃ C : Set ℕ, C ⊆ W ∧ C.Infinite ∧ IsDelta Z n (· ∈ C) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C, hCW, hCinf, hC⟩ :=
    exists_isDelta_one_subset_of_isSigma_one hWinf (isSigma_succ_iff_isSigma_one_iterate_jump.1 hW)
  exact ⟨C, hCW, hCinf,
    isDelta_succ_iff_isSigma_zero_iterate_jump.2
      (TauCeti.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero.1 hC)⟩

/-- For every `n ≥ 1`, immunity against `Set.infiniteDeltaClass Z n` coincides with immunity against
`Set.infiniteSigmaClass Z n`. -/
theorem classImmune_infiniteDeltaClass_iff_infiniteSigmaClass {Z A : Set ℕ} {n : ℕ}
    (hn : 1 ≤ n) :
    ClassImmune (infiniteDeltaClass Z n) A ↔ ClassImmune (infiniteSigmaClass Z n) A :=
  ⟨fun hA ↦ ⟨hA.1, fun _ hW hWinf hWA ↦
      let ⟨C, hCW, hCinf, hC⟩ := exists_isDelta_subset_of_isSigma hn hWinf hW.2
      hA.2 C ⟨hCinf, hC⟩ hCinf (hCW.trans hWA)⟩,
    ClassImmune.anti_class (infiniteDeltaClass_subset_infiniteSigmaClass Z n)⟩

end RelativizedDeltaSubset

end Set

/-! ### Relativized Post simple sets -/

namespace Computability

open TauCeti.Oracle.Single TauCeti.Oracle.Single.Code TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

/-- The relativized Post witness for requirement `P_e` relative to `Z`: the first element
`x > 2 * e` found in `W_e^Z` along `Nat.pair s x`. -/
noncomputable def postWitnessIn (Z : Set ℕ) : ℕ →. ℕ := fun e ↦
  (Nat.rfind fun n ↦ Part.some (decide (2 * e < n.unpair.2) &&
    (evaln (setAnswers Z) n.unpair.1 (ofNat Code e) n.unpair.2).isSome)).map fun n ↦ n.unpair.2

/-- Definitional unfolding of `Computability.postWitnessIn`. -/
theorem postWitnessIn_def (Z : Set ℕ) (e : ℕ) : postWitnessIn Z e =
    (Nat.rfind fun n ↦ Part.some (decide (2 * e < n.unpair.2) &&
      (evaln (setAnswers Z) n.unpair.1 (ofNat Code e) n.unpair.2).isSome)).map
      fun n ↦ n.unpair.2 := rfl

private theorem computableIn_postSearchIn (Z : Set ℕ) :
    ComputableIn {Z.oracle} (fun p : ℕ × ℕ ↦ decide (2 * p.1 < p.2.unpair.2) &&
      (evaln (setAnswers Z) p.2.unpair.1 (ofNat Code p.1) p.2.unpair.2).isSome) := by
  have hσ : ComputableIn₂ {Z.oracle} (fun (_ : ℕ) z ↦ Z.indicator 1 z) :=
    Z.computableIn_indicator.comp ComputableIn.snd
  have hargs : ComputableIn {Z.oracle}
      (fun p : ℕ × ℕ ↦ (0, p.2.unpair.1, ofNat Code p.1, p.2.unpair.2)) :=
    (ComputableIn.const 0).pair <|
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).computableIn.pair <|
        ((Primrec.ofNat Code).comp Primrec.fst).computableIn.pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn
  have hevaln : ComputableIn {Z.oracle} (fun p : ℕ × ℕ ↦
      (evaln (setAnswers Z) p.2.unpair.1 (ofNat Code p.1) p.2.unpair.2).isSome) :=
    Primrec.option_isSome.computableIn.comp <| ((computableIn_evaln hσ).comp hargs).of_eq fun _ ↦
      congrArg Part.some (by dsimp only; congr 1; funext z; exact (setAnswers_apply Z z).symm)
  exact Primrec.and.computableIn.comp
    ((Primrec.nat_lt.decide.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).computableIn.pair hevaln)

/-- The relativized Post witness function is recursive in `Z.oracle`. -/
theorem recursiveIn_postWitnessIn (Z : Set ℕ) : RecursiveIn {Z.oracle} (postWitnessIn Z) :=
  RecursiveIn.iff_nat.2
    ((RecursiveIn.iff_nat.1 (recursiveIn_rfind_bool (computableIn_postSearchIn Z))).map_primrec
      (Primrec.nat_iff.1 (Primrec.snd.comp Primrec.unpair)))

/-- Witness specification for `Computability.postWitnessIn`: any output exceeds `2 * e` and lies
in `W_e^Z`. -/
theorem postWitnessIn_spec {Z : Set ℕ} {e x : ℕ} (h : x ∈ postWitnessIn Z e) :
    2 * e < x ∧ (Code.eval Z.oracle (ofNat Code e) x).Dom := by
  rw [postWitnessIn_def] at h; obtain ⟨n, hn, rfl⟩ := Part.mem_map_iff _ |>.1 h
  have htrue : (decide (2 * e < n.unpair.2) &&
      (evaln (setAnswers Z) n.unpair.1 (ofNat Code e) n.unpair.2).isSome) = true :=
    (Part.mem_some_iff.1 (Nat.mem_rfind.1 hn).1).symm
  rw [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at htrue
  obtain ⟨hlt, d, hd⟩ := htrue
  refine ⟨hlt, Part.dom_iff_mem.2 ⟨d.output, evaln_sound hd fun z _ y hy ↦ ?_⟩⟩
  rw [setAnswers_apply, Option.some.injEq] at hy; rw [Set.oracle_apply, Part.mem_some_iff, hy]

/-- `Computability.postWitnessIn Z e` is defined iff `W_e^Z` has an element greater than
`2 * e`. -/
theorem postWitnessIn_dom_iff {Z : Set ℕ} {e : ℕ} :
    (postWitnessIn Z e).Dom ↔ ∃ x, 2 * e < x ∧ (Code.eval Z.oracle (ofNat Code e) x).Dom := by
  refine ⟨fun h ↦ ⟨_, postWitnessIn_spec (Part.get_mem h)⟩, ?_⟩
  rintro ⟨x, hx, hdom⟩; obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  have hanswers : ∀ z w, setAnswers Z z = some w ↔ w ∈ Z.oracle z := fun z w ↦ by
    simp [setAnswers_apply, Set.oracle_apply, eq_comm]
  obtain ⟨k, d, hd, -⟩ := (mem_eval_iff_exists_evaln hanswers).1 hy; rw [postWitnessIn_def]
  refine Part.dom_iff_mem.2 ⟨_, Part.mem_map _ (Part.get_mem (Nat.rfind_dom'.2
    ⟨Nat.pair k x, Part.mem_some_iff.2 ?_, fun _ ↦ trivial⟩))⟩
  simp [Nat.unpair_pair, hx, hd]

/-- **Relativized Post's simple set** relative to `Z`: the range of `postWitnessIn Z`. -/
noncomputable def postSimpleSetIn (Z : Set ℕ) : Set ℕ := {x | ∃ e, x ∈ postWitnessIn Z e}

/-- Definitional unfolding of `Computability.postSimpleSetIn`. -/
theorem postSimpleSetIn_def (Z : Set ℕ) :
    postSimpleSetIn Z = {x | ∃ e, x ∈ postWitnessIn Z e} := rfl

/-- Membership in `Computability.postSimpleSetIn Z`. -/
@[simp, grind =] theorem mem_postSimpleSetIn {Z : Set ℕ} {x : ℕ} :
    x ∈ postSimpleSetIn Z ↔ ∃ e, x ∈ postWitnessIn Z e := Iff.rfl

/-- `Computability.postSimpleSetIn Z` is `Σ⁰₁(Z)`. -/
theorem isSigma_one_mem_postSimpleSetIn (Z : Set ℕ) : IsSigma Z 1 (· ∈ postSimpleSetIn Z) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (recursiveIn_postWitnessIn Z)
  have hσ : ComputableIn₂ {Z.oracle} (fun (_ : ℕ) z ↦ Z.indicator 1 z) :=
    Z.computableIn_indicator.comp ComputableIn.snd
  have hargs : ComputableIn {Z.oracle} (fun p : ℕ × ℕ ↦ (0, p.2.unpair.1, c, p.2.unpair.2)) :=
    (ComputableIn.const 0).pair <|
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).computableIn.pair <|
        (ComputableIn.const c).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).computableIn
  have hmap := (Primrec.option_map Primrec.id
    (Halt.primrec_output.comp₂ Primrec₂.right)).computableIn.comp
    ((computableIn_evaln hσ).comp hargs)
  refine isSigma_one_iff.2 ⟨_, Primrec.eq.decide.computableIn.comp
    (hmap.pair (Primrec.option_some.computableIn.comp ComputableIn.fst)), fun x ↦ ?_⟩
  have hanswers : ∀ z w, some (Z.indicator 1 z) = some w ↔ w ∈ Z.oracle z := fun z w ↦ by
    simp [Set.oracle_apply, eq_comm]
  have hce : ∀ e, postWitnessIn Z e = Code.eval Z.oracle c e := fun e ↦ by
    have h := (congrFun hc e).symm; rw [show (encode : ℕ → ℕ) = id from rfl] at h
    simpa [Part.map_id'] using h
  simp only [mem_postSimpleSetIn, hce, mem_eval_iff_exists_evaln hanswers, decide_eq_true_eq,
    Option.map_eq_some_iff]
  exact ⟨fun ⟨e, k, d, hd, hdx⟩ ↦ ⟨Nat.pair k e, d, by simpa [Nat.unpair_pair] using hd, hdx⟩,
    fun ⟨m, d, hd, hdx⟩ ↦ ⟨m.unpair.2, m.unpair.1, d, hd, hdx⟩⟩

/-- Counting invariant for `Computability.postSimpleSetIn Z`: at most `n` elements lie in
`[0, 2 * n]`. -/
theorem ncard_postSimpleSetIn_inter_Iic_le (Z : Set ℕ) (n : ℕ) :
    (postSimpleSetIn Z ∩ Set.Iic (2 * n)).ncard ≤ n := by
  classical
  let w : ℕ → ℕ := fun e ↦ if h : (postWitnessIn Z e).Dom then (postWitnessIn Z e).get h else 0
  have hsub : postSimpleSetIn Z ∩ Set.Iic (2 * n) ⊆ ((Finset.range n).image w : Set ℕ) := by
    rintro x ⟨⟨e, hx⟩, hxn⟩
    have he : e < n := by have := (postWitnessIn_spec hx).1; simp only [Set.mem_Iic] at hxn; omega
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, Finset.mem_range.2 he, ?_⟩)
    simp [w, Part.dom_iff_mem.2 ⟨x, hx⟩, Part.get_eq_of_mem hx]
  calc (postSimpleSetIn Z ∩ Set.Iic (2 * n)).ncard
      ≤ (((Finset.range n).image w : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ n := by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans (Finset.card_range n).le

/-- The complement `(Computability.postSimpleSetIn Z)ᶜ` is infinite. -/
theorem infinite_compl_postSimpleSetIn (Z : Set ℕ) : (postSimpleSetIn Z)ᶜ.Infinite :=
  Set.infinite_compl_of_ncard_inter_Iic_le fun N ↦
    ⟨N, le_rfl, ncard_postSimpleSetIn_inter_Iic_le Z N⟩

/-- `Computability.postSimpleSetIn Z` meets every infinite `Σ⁰₁(Z)` set. -/
theorem inter_postSimpleSetIn_nonempty {Z W : Set ℕ} (hWinf : W.Infinite)
    (hW : IsSigma Z 1 (· ∈ W)) : (W ∩ postSimpleSetIn Z).Nonempty := by
  obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hW
  obtain ⟨x, hxW, hx⟩ := hWinf.exists_gt (2 * encode c)
  have hdom : (postWitnessIn Z (encode c)).Dom :=
    postWitnessIn_dom_iff.2 ⟨x, hx, by simpa [ofNat_encode] using (hc x).1 hxW⟩
  have hspec := postWitnessIn_spec (Part.get_mem hdom)
  rw [ofNat_encode] at hspec; exact ⟨_, (hc _).2 hspec.2, _, Part.get_mem hdom⟩

end Computability

namespace Set

open TauCeti.ArithmeticalHierarchy PaperLib.ArithmeticalHierarchy

/-- For every oracle `Z`, there exists an infinite `Π⁰₁(Z)` set containing no infinite `Σ⁰₁(Z)`
subset. -/
theorem exists_isPi_one_and_immune (Z : Set ℕ) :
    ∃ S : Set ℕ, S.Infinite ∧ IsPi Z 1 (· ∈ S) ∧
      ∀ W : Set ℕ, IsSigma Z 1 (· ∈ W) → W.Infinite → ¬W ⊆ S := by
  refine ⟨(Computability.postSimpleSetIn Z)ᶜ, Computability.infinite_compl_postSimpleSetIn Z,
    isSigma_not_iff.1 ((Computability.isSigma_one_mem_postSimpleSetIn Z).of_eq fun _ ↦ by simp),
    fun W hW hWinf hsub ↦ ?_⟩
  obtain ⟨x, hxW, hxPost⟩ := Computability.inter_postSimpleSetIn_nonempty hWinf hW
  exact hsub hxW hxPost

/-- For every `n ≥ 1` and every oracle `Z`, there exists an infinite `Π⁰ₙ(Z)` set that is
`Δ⁰ₙ(Z)`-immune. -/
theorem exists_isPi_and_classImmune_delta (Z : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Set ℕ, S.Infinite ∧ IsPi Z n (· ∈ S) ∧ ClassImmune (infiniteDeltaClass Z n) S := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, hSinf, hSPi, hSimm⟩ := exists_isPi_one_and_immune (Set.jump^[m] Z)
  exact ⟨S, hSinf, isPi_succ_iff_isPi_one_iterate_jump.2 hSPi, hSinf, fun B hB hBinf ↦
    hSimm B (isSigma_succ_iff_isSigma_one_iterate_jump.1 (isDelta_iff.1 hB.2).1) hBinf⟩

/-- For every `n ≥ 1` and every oracle `Z`, there exists an infinite `Π⁰ₙ(Z)` set that is
`Σ⁰ₙ(Z)`-immune. -/
theorem exists_isPi_and_classImmune_sigma (Z : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Set ℕ, S.Infinite ∧ IsPi Z n (· ∈ S) ∧ ClassImmune (infiniteSigmaClass Z n) S :=
  let ⟨S, hSinf, hSPi, hSimm⟩ := exists_isPi_and_classImmune_delta Z hn
  ⟨S, hSinf, hSPi, (classImmune_infiniteDeltaClass_iff_infiniteSigmaClass hn).1 hSimm⟩

/-! ### Infinite `Δ⁰_{n+1}(Z)` sets that are `Π⁰ₙ(Z)`-immune -/

private def greedyTest (dec : ℕ × ℕ → Bool) (p : (ℕ × ℕ) × ℕ) : Bool :=
  decide (2 * p.2 < p.1.1) && !(p.1.2.testBit p.2) && !dec (p.2, p.1.1)

private def greedyChosen (dec : ℕ × ℕ → Bool) (x Fx : ℕ) : ℕ :=
  firstBelow (greedyTest dec) (x, Fx) x

private def greedyStep (dec : ℕ × ℕ → Bool) (q : ℕ × ℕ) : ℕ :=
  cond (decide (greedyChosen dec q.1 q.2 = 0)) q.2 (q.2 ||| 2 ^ (greedyChosen dec q.1 q.2 - 1))

private def greedyF (dec : ℕ × ℕ → Bool) (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ) 0 (fun n Fn ↦ greedyStep dec (n, Fn)) x

private lemma primrec_nat_hOr : Primrec₂ ((· ||| ·) : ℕ → ℕ → ℕ) := Primrec.nat_lor

private lemma computableIn_greedyTest {O : Set (ℕ →. ℕ)} {dec : ℕ × ℕ → Bool}
    (hdec : ComputableIn O dec) : ComputableIn O (greedyTest dec) :=
  Primrec.and.computableIn.comp ((Primrec.and.computableIn.comp
    ((Primrec.nat_lt.decide.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.fst.comp Primrec.fst)).computableIn.pair
      ((Primrec.not.comp (Primrec.nat_testBit.comp
        (Primrec.snd.comp Primrec.fst) Primrec.snd)).computableIn))).pair
    (Primrec.not.computableIn.comp
      (hdec.comp (ComputableIn.snd.pair (ComputableIn.fst.comp ComputableIn.fst)))))

private lemma computableIn_greedyChosen {O : Set (ℕ →. ℕ)} {dec : ℕ × ℕ → Bool}
    (hdec : ComputableIn O dec) : ComputableIn O (fun p : ℕ × ℕ ↦ greedyChosen dec p.1 p.2) :=
  computableIn_firstBelow (computableIn_greedyTest hdec) ComputableIn.fst

private lemma computableIn_greedyStep {O : Set (ℕ →. ℕ)} {dec : ℕ × ℕ → Bool}
    (hdec : ComputableIn O dec) : ComputableIn₂ O (fun (_ : ℕ) q ↦ greedyStep dec q) :=
  let hch : ComputableIn O (fun p : ℕ × (ℕ × ℕ) ↦ greedyChosen dec p.2.1 p.2.2) :=
    (computableIn_greedyChosen hdec).comp ComputableIn.snd
  let hq2 : ComputableIn O (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) := ComputableIn.snd.comp ComputableIn.snd
  computableIn_cond (computableIn_eq_zero hch) hq2
    (primrec_nat_hOr.computableIn.comp (hq2.pair (Primrec.nat_pow.computableIn.comp
      ((ComputableIn.const 2).pair
        (Primrec.nat_sub.computableIn.comp (hch.pair (ComputableIn.const 1)))))))

private lemma computableIn_greedyF_aux {O : Set (ℕ →. ℕ)} {dec : ℕ × ℕ → Bool}
    (hdec : ComputableIn O dec) : ComputableIn O (greedyF dec) :=
  ComputableIn.nat_rec (α := ℕ) (β := ℕ) (f := id) (g := fun _ ↦ 0)
    (h := fun (_ : ℕ) q ↦ greedyStep dec q)
    ComputableIn.id (ComputableIn.const 0) (computableIn_greedyStep hdec)

private lemma computableIn_greedyF {O : Set (ℕ →. ℕ)} {dec : ℕ × ℕ → Bool}
    (hdec : ComputableIn O dec) :
    ComputableIn O (fun x ↦ decide (greedyChosen dec x (greedyF dec x) = 0)) :=
  computableIn_eq_zero ((computableIn_greedyChosen hdec).comp
    (f := fun p : ℕ × ℕ ↦ greedyChosen dec p.1 p.2) (g := fun x : ℕ ↦ (x, greedyF dec x))
    (ComputableIn.id.pair (computableIn_greedyF_aux hdec)))

/-- For every oracle `Z`, there exists an infinite `Δ⁰₂(Z)` set that is `Π⁰₁(Z)`-immune. -/
theorem exists_isDelta_two_and_classImmune_pi_one (Z : Set ℕ) :
    ∃ S : Set ℕ, S.Infinite ∧ IsDelta Z 2 (· ∈ S) ∧ ClassImmune (infinitePiClass Z 1) S := by
  obtain ⟨f, hfComp, -, hfiff⟩ := Z.oneOneReducible_dom_eval_jump
  have hU0 : IsSigma Z.jump 0
      (fun p : ℕ × ℕ ↦ (TauCeti.Oracle.Single.Code.eval Z.oracle
        (ofNat TauCeti.Oracle.Single.Code p.1) p.2).Dom) :=
    ((TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.2
        (TuringReducible.refl _)).preimage
      (hfComp.comp (((Computable.ofNat TauCeti.Oracle.Single.Code).comp
        Computable.fst).pair Computable.snd)).computableIn).of_eq fun p ↦ (hfiff _).symm
  obtain ⟨dec, hdecComp, hdec⟩ := isSigma_zero_iff.1 hU0
  let inS : ℕ → Bool := fun x ↦ decide (greedyChosen dec x (greedyF dec x) = 0)
  let S : Set ℕ := {x | inS x = true}
  have hSDelta : IsDelta Z 2 (· ∈ S) := isDelta_two_iff_isSigma_zero_jump.2
    (isSigma_zero_iff.2 ⟨inS, computableIn_greedyF hdecComp, fun _ ↦ Iff.rfl⟩)
  have hbit_mono : ∀ ⦃x y e : ℕ⦄, x ≤ y →
      (greedyF dec x).testBit e = true → (greedyF dec y).testBit e = true := by
    intro x y e hxy hbit
    induction y, hxy using Nat.le_induction with
    | base => exact hbit
    | succ y _ ih =>
      change (greedyStep dec (y, greedyF dec y)).testBit e = true; dsimp only [greedyStep]
      cases hch : greedyChosen dec y (greedyF dec y) <;> simp [ih]
  have hchosen_setBit : ∀ x e : ℕ,
      greedyChosen dec x (greedyF dec x) = e + 1 → (greedyF dec (x + 1)).testBit e = true := by
    intro x e he; change (greedyStep dec (x, greedyF dec x)).testBit e = true; simp [greedyStep, he]
  have hnotS_spec : ∀ {x : ℕ}, x ∈ Sᶜ →
      ∃ e : ℕ, greedyChosen dec x (greedyF dec x) = e + 1 ∧ e < x ∧ 2 * e < x ∧
        (greedyF dec x).testBit e = false ∧ dec (e, x) = false := by
    intro x hx; obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa [S, inS] using hx)
    obtain ⟨hlt, htest⟩ := firstBelow_mem_of_eq_succ he
    simp only [greedyTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htest
    exact ⟨e, he, hlt, htest.1.1, htest.1.2, htest.2⟩
  have hcard : ∀ n : ℕ, (Sᶜ ∩ Set.Iic (2 * n)).ncard ≤ n := by
    intro n; let φ : ℕ → ℕ := fun x ↦ greedyChosen dec x (greedyF dec x) - 1
    have hinj : Set.InjOn φ (Sᶜ ∩ Set.Iic (2 * n)) := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      obtain ⟨e₁, he₁, _, _, hbit₁, _⟩ := hnotS_spec hx₁.1
      obtain ⟨e₂, he₂, _, _, hbit₂, _⟩ := hnotS_spec hx₂.1
      obtain rfl : e₁ = e₂ := by simpa [φ, he₁, he₂] using hfeq
      rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
      · exact False.elim (Bool.false_ne_true
          (hbit₂.symm.trans (hbit_mono hlt (hchosen_setBit x₁ e₁ he₁))))
      · rfl
      · exact False.elim (Bool.false_ne_true
          (hbit₁.symm.trans (hbit_mono hgt (hchosen_setBit x₂ e₁ he₂))))
    have hmaps : Set.MapsTo φ (Sᶜ ∩ Set.Iic (2 * n)) (Finset.range n : Set ℕ) := fun x hx ↦ by
      obtain ⟨e, he, _, h2e, _, _⟩ := hnotS_spec hx.1; have hxn : x ≤ 2 * n := hx.2
      simp only [Finset.mem_coe, Finset.mem_range, φ, he]; omega
    calc (Sᶜ ∩ Set.Iic (2 * n)).ncard
        ≤ (Finset.range n : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn φ hmaps hinj (Finset.finite_toSet _)
      _ = n := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hSinf : S.Infinite := by
    simpa only [compl_compl] using
      Set.infinite_compl_of_ncard_inter_Iic_le fun N ↦ ⟨N, le_rfl, hcard N⟩
  refine ⟨S, hSinf, hSDelta, hSinf, fun P hP hPinf hPS ↦ ?_⟩
  obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 (isSigma_not_iff.2 hP.2); let e : ℕ := encode c
  have hPdec : ∀ x : ℕ, x ∈ P ↔ dec (e, x) = false := fun x ↦ by
    have hUx : dec (e, x) = true ↔ x ∉ P :=
      Iff.trans (by simpa [e, ofNat_encode] using hdec (e, x)) (by simpa using (hc x).symm)
    simpa using iff_not_comm.1 hUx
  by_cases hact : ∃ y : ℕ, greedyChosen dec y (greedyF dec y) = e + 1
  · obtain ⟨y, hy⟩ := hact; obtain ⟨-, htest⟩ := firstBelow_mem_of_eq_succ hy
    simp only [greedyTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htest
    have hy0 : greedyChosen dec y (greedyF dec y) = 0 := by
      simpa [S, inS] using hPS ((hPdec y).2 htest.2)
    omega
  · have hbit0 : ∀ x : ℕ, (greedyF dec x).testBit e = false := fun x ↦ by
      induction x with
      | zero => simp [greedyF]
      | succ x ih =>
        change (greedyStep dec (x, greedyF dec x)).testBit e = false; dsimp only [greedyStep]
        cases hch : greedyChosen dec x (greedyF dec x) with
        | zero => simpa using ih
        | succ e' => have hne : e' ≠ e := fun heq ↦ hact ⟨x, heq ▸ hch⟩; simp [ih, hne]
    obtain ⟨x, hxP, hxgt⟩ := hPinf.exists_gt (2 * e)
    have hne : greedyChosen dec x (greedyF dec x) ≠ 0 :=
      firstBelow_ne_zero_of_lt (e := e) (by omega)
        (by simp [greedyTest, hxgt, hbit0 x, (hPdec x).1 hxP])
    have hx0 : greedyChosen dec x (greedyF dec x) = 0 := by simpa [S, inS] using hPS hxP
    exact hne hx0

/-- For every `n ≥ 1` and every oracle `Z`, there exists an infinite `Δ⁰_{n+1}(Z)` set that is
`Π⁰ₙ(Z)`-immune. -/
theorem exists_isDelta_succ_and_classImmune_pi (Z : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Set ℕ, S.Infinite ∧ IsDelta Z (n + 1) (· ∈ S) ∧ ClassImmune (infinitePiClass Z n) S := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨S, hSinf, hSDelta, hSimm⟩ := exists_isDelta_two_and_classImmune_pi_one (Set.jump^[m] Z)
  have hS0 : IsSigma (Set.jump^[m + 1] Z) 0 (· ∈ S) := by
    rw [Function.iterate_succ_apply']; exact isDelta_two_iff_isSigma_zero_jump.1 hSDelta
  exact ⟨S, hSinf, isDelta_succ_iff_isSigma_zero_iterate_jump.2 hS0, hSinf, fun B hB hBinf ↦
    hSimm.2 B ⟨hBinf, isPi_succ_iff_isPi_one_iterate_jump.1 hB.2⟩ hBinf⟩

/-! ### Turing-incomparability immunity lemma -/

/-- If `A` is not Turing reducible to `B`, then there exists an infinite set `S ≤_T A` that is
`Δ⁰₁(B)`-immune. -/
theorem exists_turingReducible_and_classImmune_of_not_turingReducible {A B : Set ℕ}
    (hAB : ¬TuringReducible A.oracle B.oracle) :
    ∃ S : Set ℕ, S.Infinite ∧ TuringReducible S.oracle A.oracle ∧
      ClassImmune (infiniteDeltaClass B 1) S := by
  classical
  let pref : ℕ → ℕ := fun n ↦ encode ((List.range n).map (A.indicator (1 : ℕ → ℕ)))
  have hprefInj : Function.Injective pref := fun n₁ n₂ h ↦ by
    simpa using congrArg List.length (encode_injective h)
  have hprefComp : ComputableIn {A.oracle} pref := Primrec.encode.computableIn.comp
    ((ComputableIn₂.list_range_map
      (show ComputableIn₂ {A.oracle} (fun (_ : Unit) i ↦ A.indicator (1 : ℕ → ℕ) i) from
        A.computableIn_indicator.comp ComputableIn.snd)).comp
      ((ComputableIn.const ()).pair ComputableIn.id))
  let S : Set ℕ := Set.range pref
  have hSinf : S.Infinite := Set.infinite_range_of_injective hprefInj
  let decLen : ℕ → ℕ := fun m ↦ ((decode (α := List ℕ) m).getD []).length
  have hdecLen : Primrec decLen :=
    Primrec.list_length.comp (Primrec.option_getD.comp Primrec.decode (Primrec.const []))
  have hSA : TuringReducible S.oracle A.oracle := by
    let b : ℕ → Bool := fun m ↦ decide (m = pref (decLen m))
    have hb : ComputableIn {A.oracle} b := Primrec.eq.decide.computableIn.comp
      (ComputableIn.id.pair (hprefComp.comp hdecLen.computableIn))
    refine TauCeti.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible.1
      (isSigma_zero_iff.2 ⟨b, hb, fun m ↦ ?_⟩)
    simp only [b, decide_eq_true_eq, S, Set.mem_range]
    exact ⟨fun hm ↦ ⟨decLen m, hm.symm⟩, fun ⟨n, hn⟩ ↦ by subst hn; simp [pref, decLen]⟩
  refine ⟨S, hSinf, hSA, hSinf, fun C hC hCinf hCS ↦ ?_⟩
  obtain ⟨c, hcComp, hc⟩ :=
    isSigma_zero_iff.1 (TauCeti.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero.1 hC.2)
  let test : ℕ × ℕ → Bool := fun p ↦ c p.2 && decide (p.1 < decLen p.2)
  have htestComp : ComputableIn {B.oracle} test := Primrec.and.computableIn.comp
    ((hcComp.comp ComputableIn.snd).pair (Primrec.nat_lt.decide.computableIn.comp
      (ComputableIn.fst.pair (hdecLen.computableIn.comp ComputableIn.snd))))
  have hex : ∀ n : ℕ, ∃ m : ℕ, test (n, m) = true := fun n ↦ by
    obtain ⟨m, hmC, hmF⟩ :=
      (hCinf.sdiff ((Finset.finite_toSet (Finset.range (n + 1))).image pref)).nonempty
    obtain ⟨k, rfl⟩ := hCS hmC
    have hkn : n < k := by
      by_contra! hle; exact hmF ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hle), rfl⟩
    exact ⟨pref k, by simp [test, (hc (pref k)).2 hmC, show decLen (pref k) = k by
      simp [decLen, pref], hkn]⟩
  let witness : ℕ → ℕ := fun n ↦ Nat.find (hex n)
  let indA : ℕ → ℕ := fun n ↦ ((decode (α := List ℕ) (witness n)).getD []).getD n 0
  have hindComp : ComputableIn {B.oracle} indA := (Primrec.list_getD 0).computableIn.comp
    (((Primrec.option_getD.comp Primrec.decode (Primrec.const [])).computableIn.comp
      (computableIn_find_bool htestComp hex)).pair ComputableIn.id)
  have hindEq : indA = A.indicator 1 := by
    funext n
    have hspec : c (witness n) = true ∧ n < decLen (witness n) := by
      dsimp only [witness]; simpa [test] using Nat.find_spec (hex n)
    obtain ⟨k, hk⟩ := hCS ((hc (witness n)).1 hspec.1)
    have hlen : k = decLen (witness n) := by simp [← hk, decLen, pref]
    have hdec : (decode (α := List ℕ) (witness n)).getD [] =
        (List.range k).map (A.indicator (1 : ℕ → ℕ)) := by simp [← hk, pref]
    dsimp only [indA]
    rw [hdec, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hlen ▸ hspec.2)]
    simp
  exact hAB ((A.turingReducible_iff_computableIn_indicator B.oracle).2 (hindEq ▸ hindComp))

end Set
