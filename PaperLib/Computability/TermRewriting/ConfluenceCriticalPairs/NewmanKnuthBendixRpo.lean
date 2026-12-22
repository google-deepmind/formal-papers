module

public import PaperLib.Computability.TermRewriting.AbstractRewriting
public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.ModelTheory.Syntax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.WellFounded
import TauCeti.ModelTheory.Term.Substitution

/-!
# Newman's Lemma, Hindley–Rosen, Critical Pairs, and Lexicographic Path Orders

This module develops a self-contained, universe-polymorphic theory of abstract reduction systems,
first-order term rewriting, Robinson unification, Huet–Knuth–Bendix critical pairs, and
lexicographic path orders (LPO/RPO) inside `namespace Computability.RewritingLambda`, built on
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms:

1. **Abstract reduction systems**: confluence, local confluence, semi-confluence, the
   Church–Rosser property, the diamond property, strong normalization, normal forms, joinability,
   commutation, Newman's Lemma (`newmanLemma_confluent_of_sn_local`), and the Hindley–Rosen
   commutation theorem (`hindleyRosen_commuting_union_confluent`), with finite sharpness witnesses.
2. **First-order term rewriting, contexts, and Robinson unification**: one-hole contexts
   `TermContext L V` over `FirstOrder.Language.Term`, one-step rewriting `TermRewriteStep R`,
   equivalence with context-filled root rewriting, closure under contexts and parallel
   substitutions, the occurs check, and existence of idempotent most general unifiers
   (`exists_mgu_of_unifiable`).
3. **Huet–Knuth–Bendix Critical Pair Lemma and Convergence Theorem**: variable-disjoint MGU
   critical pairs (`IsFirstOrderCriticalPair`, `AllFirstOrderCriticalPairsJoinable`), the
   bidirectional equivalence `firstOrderCriticalPairs_joinable_iff_local`, and the Knuth–Bendix
   convergence theorem `knuthBendix_confluent_iff_criticalPairs_of_sn`.
4. **Lexicographic Path Order (LPO/RPO) termination**: inductive definition `Lpo prec`,
   well-foundedness `wellFounded_lpo` for every well-founded precedence via `Acc` induction and
   `Relation.tupleLex_induction_on_wellFoundedPart`, transitivity, irreflexivity, context
   monotonicity, substitution stability, the RPO/LPO termination theorem
   `isStrongNormalizing_termRewriteStep_of_lpo`, and concrete TRS/MGU/critical-pair/LPO witnesses.

## Main declarations

* `Computability.RewritingLambda.IsConfluent`, `IsLocallyConfluent`, `IsSemiConfluent`,
  `IsChurchRosser`, `IsDiamond`, `IsStrongNormalizing`, `IsNormalForm`, `HasNormalForm`,
  `Joinable`, `Commutes`, `StronglyCommutes`: abstract reduction system predicates.
* `Computability.RewritingLambda.newmanLemma_confluent_of_sn_local`: Newman's Lemma.
* `Computability.RewritingLambda.hindleyRosen_commuting_union_confluent`: Hindley–Rosen theorem.
* `Computability.RewritingLambda.TermContext`, `TermRewriteStep`, `IsUnifier`, `IsMGU`,
  `exists_mgu_of_unifiable`: first-order contexts, rewriting, and Robinson MGU unification.
* `Computability.RewritingLambda.IsFirstOrderCriticalPair`, `AllFirstOrderCriticalPairsJoinable`,
  `firstOrderCriticalPairs_joinable_iff_local`, `knuthBendix_confluent_iff_criticalPairs_of_sn`:
  Huet–Knuth–Bendix Critical Pair Lemma and convergence theorem.
* `Computability.RewritingLambda.Lpo`, `wellFounded_lpo`, `lpo_trans`, `lpo_context`,
  `lpo_subst`, `isStrongNormalizing_termRewriteStep_of_lpo`: lexicographic path order and RPO/LPO
  termination criterion.
-/

public section

namespace Computability.RewritingLambda

universe u v w z

/-! ## Section 1: Abstract Reduction Systems -/

section AbstractReductionSystems

variable {α : Type u}

/-- Multi-step joinability of `a` and `b` under `r`. -/
def Joinable (r : α → α → Prop) (a b : α) : Prop := Relation.Joinable r a b
/-- Definitional expansion of `Joinable`. -/
theorem joinable_def (r : α → α → Prop) (a b : α) :
    Joinable r a b = Relation.Joinable r a b := by rfl
/-- Characterization of `Joinable` as existence of a common multi-step reduct. -/
@[simp] theorem joinable_iff {r : α → α → Prop} {a b : α} :
    Joinable r a b ↔ ∃ d, Relation.ReflTransGen r a d ∧ Relation.ReflTransGen r b d := Iff.rfl
/-- Joinability is reflexive. -/
theorem Joinable.refl (r : α → α → Prop) (a : α) : Joinable r a a := Relation.Joinable.refl r a
/-- Joinability is symmetric. -/
theorem Joinable.symm {r : α → α → Prop} {a b : α} (h : Joinable r a b) : Joinable r b a :=
  Relation.Joinable.symm h
/-- Multi-step reduction implies joinability. -/
theorem Joinable.of_reflTransGen_left {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Joinable r a b := Relation.Joinable.of_reflTransGen_left h

/-- Normal-form predicate: `a` has no one-step `r`-reduct. -/
def IsNormalForm (r : α → α → Prop) (a : α) : Prop := Relation.IsNormalForm r a
/-- Definitional expansion of `IsNormalForm`. -/
theorem isNormalForm_def (r : α → α → Prop) (a : α) :
    IsNormalForm r a = Relation.IsNormalForm r a := by rfl
/-- Characterization of `IsNormalForm`. -/
@[simp] theorem isNormalForm_iff {r : α → α → Prop} {a : α} :
    IsNormalForm r a ↔ ∀ b, ¬ r a b := Iff.rfl

/-- `b` is a normal form of `a` under `r`. -/
def HasNormalForm (r : α → α → Prop) (a b : α) : Prop := Relation.HasNormalForm r a b
/-- Definitional expansion of `HasNormalForm`. -/
theorem hasNormalForm_def (r : α → α → Prop) (a b : α) :
    HasNormalForm r a b = Relation.HasNormalForm r a b := by rfl
/-- Characterization of `HasNormalForm`. -/
@[simp] theorem hasNormalForm_iff {r : α → α → Prop} {a b : α} :
    HasNormalForm r a b ↔ Relation.ReflTransGen r a b ∧ ∀ c, ¬ r b c := Iff.rfl

/-- Confluence of an abstract reduction relation `r`. -/
def IsConfluent (r : α → α → Prop) : Prop := Relation.IsConfluent r
/-- Definitional expansion of `IsConfluent`. -/
theorem isConfluent_def (r : α → α → Prop) : IsConfluent r = Relation.IsConfluent r := by rfl
/-- Characterization of `IsConfluent`. -/
@[simp] theorem isConfluent_iff {r : α → α → Prop} :
    IsConfluent r ↔
      ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen r a c →
        ∃ d, Relation.ReflTransGen r b d ∧ Relation.ReflTransGen r c d := Iff.rfl

/-- Local confluence (weak Church–Rosser property) of `r`. -/
def IsLocallyConfluent (r : α → α → Prop) : Prop := Relation.IsLocallyConfluent r
/-- Definitional expansion of `IsLocallyConfluent`. -/
theorem isLocallyConfluent_def (r : α → α → Prop) :
    IsLocallyConfluent r = Relation.IsLocallyConfluent r := by rfl
/-- Characterization of `IsLocallyConfluent`. -/
@[simp] theorem isLocallyConfluent_iff {r : α → α → Prop} :
    IsLocallyConfluent r ↔
      ∀ a b c, r a b → r a c →
        ∃ d, Relation.ReflTransGen r b d ∧ Relation.ReflTransGen r c d := Iff.rfl

/-- Semi-confluence of `r`. -/
def IsSemiConfluent (r : α → α → Prop) : Prop := Relation.IsSemiConfluent r
/-- Definitional expansion of `IsSemiConfluent`. -/
theorem isSemiConfluent_def (r : α → α → Prop) :
    IsSemiConfluent r = Relation.IsSemiConfluent r := by rfl
/-- Characterization of `IsSemiConfluent`. -/
@[simp] theorem isSemiConfluent_iff {r : α → α → Prop} :
    IsSemiConfluent r ↔
      ∀ a b c, r a b → Relation.ReflTransGen r a c →
        ∃ d, Relation.ReflTransGen r b d ∧ Relation.ReflTransGen r c d := Iff.rfl

/-- Church–Rosser property of `r`. -/
def IsChurchRosser (r : α → α → Prop) : Prop := Relation.IsChurchRosser r
/-- Definitional expansion of `IsChurchRosser`. -/
theorem isChurchRosser_def (r : α → α → Prop) :
    IsChurchRosser r = Relation.IsChurchRosser r := by rfl
/-- Characterization of `IsChurchRosser`. -/
@[simp] theorem isChurchRosser_iff {r : α → α → Prop} :
    IsChurchRosser r ↔
      ∀ a b, Relation.EqvGen r a b →
        ∃ d, Relation.ReflTransGen r a d ∧ Relation.ReflTransGen r b d := Iff.rfl

/-- Diamond property of `r`. -/
def IsDiamond (r : α → α → Prop) : Prop := Relation.IsDiamond r
/-- Definitional expansion of `IsDiamond`. -/
theorem isDiamond_def (r : α → α → Prop) : IsDiamond r = Relation.IsDiamond r := by rfl
/-- Characterization of `IsDiamond`. -/
@[simp] theorem isDiamond_iff {r : α → α → Prop} :
    IsDiamond r ↔ ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂ ∨ ∃ c, r b₁ c ∧ r b₂ c :=
  Relation.isDiamond_iff

/-- Strong normalization (termination) of `r`: well-foundedness of `flip r`. -/
def IsStrongNormalizing (r : α → α → Prop) : Prop := Relation.IsTerminating r
/-- Definitional expansion of `IsStrongNormalizing`. -/
theorem isStrongNormalizing_def (r : α → α → Prop) :
    IsStrongNormalizing r = Relation.IsTerminating r := by rfl
/-- Characterization of `IsStrongNormalizing`. -/
@[simp] theorem isStrongNormalizing_iff {r : α → α → Prop} :
    IsStrongNormalizing r ↔ WellFounded (fun b a ↦ r a b) := Iff.rfl

/-- Commutation of two abstract reduction relations `r₁` and `r₂`. -/
def Commutes (r₁ r₂ : α → α → Prop) : Prop := Relation.Commutes r₁ r₂
/-- Definitional expansion of `Commutes`. -/
theorem commutes_def (r₁ r₂ : α → α → Prop) : Commutes r₁ r₂ = Relation.Commutes r₁ r₂ := by rfl
/-- Characterization of `Commutes`. -/
@[simp] theorem commutes_iff {r₁ r₂ : α → α → Prop} :
    Commutes r₁ r₂ ↔
      ∀ a b c, Relation.ReflTransGen r₁ a b → Relation.ReflTransGen r₂ a c →
        ∃ d, Relation.ReflTransGen r₂ b d ∧ Relation.ReflTransGen r₁ c d :=
  Relation.commutes_iff

/-- Strong commutation of `r₁` and `r₂`. -/
def StronglyCommutes (r₁ r₂ : α → α → Prop) : Prop := Relation.StronglyCommutes r₁ r₂
/-- Definitional expansion of `StronglyCommutes`. -/
theorem stronglyCommutes_def (r₁ r₂ : α → α → Prop) :
    StronglyCommutes r₁ r₂ = Relation.StronglyCommutes r₁ r₂ := by rfl
/-- Characterization of `StronglyCommutes`. -/
@[simp] theorem stronglyCommutes_iff {r₁ r₂ : α → α → Prop} :
    StronglyCommutes r₁ r₂ ↔
      ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ →
        ∃ c, Relation.ReflTransGen r₂ b₁ c ∧ Relation.ReflGen r₁ b₂ c :=
  Relation.stronglyCommutes_iff

/-- Every diamond relation is semi-confluent. -/
theorem IsDiamond.isSemiConfluent {r : α → α → Prop} (h : IsDiamond r) : IsSemiConfluent r :=
  Relation.IsDiamond.isSemiConfluent h
/-- Every diamond relation is confluent. -/
theorem IsDiamond.isConfluent {r : α → α → Prop} (h : IsDiamond r) : IsConfluent r :=
  Relation.IsDiamond.isConfluent h
/-- Every confluent relation is semi-confluent. -/
theorem IsConfluent.isSemiConfluent {r : α → α → Prop} (h : IsConfluent r) : IsSemiConfluent r :=
  Relation.IsConfluent.isSemiConfluent h
/-- Every semi-confluent relation is confluent (Strip Lemma). -/
theorem IsSemiConfluent.isConfluent {r : α → α → Prop} (h : IsSemiConfluent r) : IsConfluent r :=
  Relation.strip_lemma h
/-- Confluence is equivalent to semi-confluence. -/
theorem isConfluent_iff_isSemiConfluent {r : α → α → Prop} : IsConfluent r ↔ IsSemiConfluent r :=
  Relation.isConfluent_iff_isSemiConfluent
/-- Every confluent relation is locally confluent. -/
theorem IsConfluent.isLocallyConfluent {r : α → α → Prop} (h : IsConfluent r) :
    IsLocallyConfluent r := Relation.IsConfluent.isLocallyConfluent h
/-- The Church–Rosser property is equivalent to confluence. -/
theorem isChurchRosser_iff_isConfluent {r : α → α → Prop} : IsChurchRosser r ↔ IsConfluent r :=
  Relation.isChurchRosser_iff_isConfluent
/-- In a confluent reduction system, every element has at most one normal form. -/
theorem normalForm_unique_of_isConfluent {r : α → α → Prop} (hconf : IsConfluent r)
    {a b c : α} (hb : HasNormalForm r a b) (hc : HasNormalForm r a c) : b = c :=
  Relation.normalForm_unique_of_isConfluent hconf hb hc
/-- In a confluent reduction system, convertible normal forms are equal. -/
theorem eq_of_eqvGen_of_isNormalForm_of_isConfluent {r : α → α → Prop} (hconf : IsConfluent r)
    {a b : α} (hab : Relation.EqvGen r a b) (hna : IsNormalForm r a) (hnb : IsNormalForm r b) :
    a = b := Relation.eq_of_eqvGen_of_isNormalForm_of_isConfluent hconf hab hna hnb
/-- Every element in a strongly normalizing system reduces to a normal form. -/
theorem exists_hasNormalForm_of_isStrongNormalizing {r : α → α → Prop}
    (hsn : IsStrongNormalizing r) (a : α) : ∃ b, HasNormalForm r a b :=
  Relation.exists_hasNormalForm_of_isTerminating hsn a
/-- Strong normalization is antitone with respect to relation inclusion. -/
theorem IsStrongNormalizing.mono {r₁ r₂ : α → α → Prop} (h : ∀ a b, r₁ a b → r₂ a b)
    (hsn : IsStrongNormalizing r₂) : IsStrongNormalizing r₁ :=
  Subrelation.wf (fun hab ↦ h _ _ hab) hsn
/-- Commutation is symmetric. -/
theorem Commutes.symm {r₁ r₂ : α → α → Prop} (h : Commutes r₁ r₂) : Commutes r₂ r₁ :=
  Relation.Commutes.symm h
/-- Strong commutation implies commutation. -/
theorem StronglyCommutes.commutes {r₁ r₂ : α → α → Prop} (h : StronglyCommutes r₁ r₂) :
    Commutes r₁ r₂ := Relation.StronglyCommutes.commutes h

/-- **Newman's Lemma**: every strongly normalizing, locally confluent abstract reduction system is
confluent. -/
theorem newmanLemma_confluent_of_sn_local {r : α → α → Prop}
    (hsn : IsStrongNormalizing r) (hloc : IsLocallyConfluent r) : IsConfluent r :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent hsn hloc

/-- **Hindley–Rosen Commutation Theorem**: if `r₁` and `r₂` are confluent and commute, then their
union `fun a b ↦ r₁ a b ∨ r₂ a b` is confluent. -/
theorem hindleyRosen_commuting_union_confluent {r₁ r₂ : α → α → Prop}
    (h₁ : IsConfluent r₁) (h₂ : IsConfluent r₂) (hcomm : Commutes r₁ r₂) :
    IsConfluent (fun a b ↦ r₁ a b ∨ r₂ a b) := Relation.hindley_rosen h₁ h₂ hcomm

/-- Sharpness witness for Newman's Lemma: a locally confluent, non-confluent, non-terminating
abstract reduction system on `Fin 4`. -/
theorem exists_isLocallyConfluent_and_not_isConfluent_fin4 :
    ∃ r : Fin 4 → Fin 4 → Prop,
      IsLocallyConfluent r ∧ ¬ IsConfluent r ∧ ¬ IsStrongNormalizing r := by
  rcases Relation.exists_isLocallyConfluent_and_not_isConfluent_fin4 with ⟨r, hloc, hnconf⟩
  exact ⟨r, hloc, hnconf, fun hsn ↦ hnconf (newmanLemma_confluent_of_sn_local hsn hloc)⟩

/-- Sharpness witness: a strongly normalizing, non-confluent reduction system on `Fin 3`. -/
theorem exists_isStrongNormalizing_and_not_isConfluent_fin3 :
    ∃ r : Fin 3 → Fin 3 → Prop, IsStrongNormalizing r ∧ ¬ IsConfluent r := by
  rcases Relation.exists_not_isLocallyConfluent_fin3 with ⟨r, hsn, hnloc⟩
  exact ⟨r, hsn, fun hconf ↦ hnloc hconf.isLocallyConfluent⟩

/-- Non-vacuity witness: a nontrivial strongly normalizing confluent reduction system on `Bool`. -/
theorem exists_isStrongNormalizing_and_isConfluent_bool :
    ∃ r : Bool → Bool → Prop,
      (∃ x y, x ≠ y ∧ r x y) ∧ IsStrongNormalizing r ∧ IsConfluent r := by
  refine ⟨fun a b ↦ a = true ∧ b = false, ⟨true, false, by decide, rfl, rfl⟩, ?_, ?_⟩
  · refine Relation.isTerminating_of_measure (fun b ↦ if b then 1 else 0) ?_
    rintro _ _ ⟨rfl, rfl⟩; decide
  · refine IsDiamond.isConfluent ?_
    rw [isDiamond_iff]; rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact Or.inl rfl

end AbstractReductionSystems

/-! ## Section 2: First-Order Term Rewriting, Contexts, and Substitutions -/

section FirstOrderTermsAndContexts

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}} {V : Type w} {W : Type z}

/-- Predicate stating that a first-order term is a variable. -/
def IsVarTerm (t : L.Term V) : Prop := ∃ x, t = .var x
/-- Definitional expansion of `IsVarTerm`. -/
theorem isVarTerm_def (t : L.Term V) : IsVarTerm t = ∃ x, t = .var x := by rfl
/-- Characterization of `IsVarTerm`. -/
theorem isVarTerm_iff {t : L.Term V} : IsVarTerm t ↔ ∃ x, t = .var x := Iff.rfl
/-- Every variable term satisfies `IsVarTerm`. -/
@[simp] theorem isVarTerm_var (x : V) : IsVarTerm (L := L) (.var x) := ⟨x, rfl⟩
/-- No function-application term is a variable term. -/
@[simp] theorem not_isVarTerm_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    ¬ IsVarTerm (L := L) (.func f ts) := by rintro ⟨_, hx⟩; cases hx

/-- Size (number of nodes) of a first-order term. -/
def termSize : L.Term V → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)
/-- Size of a variable term is `1`. -/
@[simp] theorem termSize_var (x : V) : termSize (L := L) (.var x) = 1 := by rfl
/-- Size of a function-application term. -/
@[simp] theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    termSize (.func f ts) = 1 + ∑ i, termSize (ts i) := by rfl
/-- Every term has positive size. -/
theorem termSize_pos (t : L.Term V) : 0 < termSize t := by
  cases t with
  | var _ => simp
  | func _ _ => simp only [termSize_func]; omega
/-- Every immediate subterm has strictly smaller size than its parent. -/
theorem termSize_lt_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    termSize (ts i) < termSize (.func f ts) := by
  rw [termSize_func]
  have hle : termSize (ts i) ≤ ∑ j, termSize (ts j) :=
    Finset.single_le_sum (f := fun j ↦ termSize (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega
/-- Variable relabeling preserves term size. -/
@[simp] theorem termSize_relabel (g : V → W) (t : L.Term V) : termSize (t.relabel g) = termSize t :=
  by induction t with | var _ => rfl | func _ _ ih => simp [Term.relabel, ih]

/-- Finite set of variables occurring in a first-order term. -/
def varFinset [DecidableEq V] : L.Term V → Finset V
  | .var x => {x}
  | .func _ ts => Finset.univ.biUnion fun i ↦ varFinset (ts i)
/-- Variable set of a variable term. -/
@[simp] theorem varFinset_var [DecidableEq V] (x : V) : varFinset (L := L) (.var x) = {x} := by rfl
/-- Variable set of a function-application term. -/
@[simp] theorem varFinset_func [DecidableEq V] {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) :
    varFinset (.func f ts) = Finset.univ.biUnion fun i ↦ varFinset (ts i) := by rfl
/-- Membership in `varFinset` of a function-application term. -/
theorem mem_varFinset_func_iff [DecidableEq V] {n : ℕ} {f : L.Functions n}
    {ts : Fin n → L.Term V} {x : V} :
    x ∈ varFinset (.func f ts) ↔ ∃ i : Fin n, x ∈ varFinset (ts i) := by simp [varFinset]

/-- Variables of a relabeled term are the image of its variable set. -/
@[simp] theorem varFinset_relabel [DecidableEq V] [DecidableEq W] (g : V → W) (t : L.Term V) :
    varFinset (t.relabel g) = (varFinset t).image g := by
  induction t with
  | var _ => simp [Term.relabel]
  | func _ _ ih =>
    ext y
    simp only [Term.relabel, varFinset_func, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    exact ⟨fun ⟨i, x, hx, h⟩ ↦ ⟨x, ⟨i, hx⟩, h⟩, fun ⟨x, ⟨i, hx⟩, h⟩ ↦ ⟨i, x, hx, h⟩⟩

/-- Variables of a substituted term are the union of variables of substituted images. -/
@[simp] theorem varFinset_subst [DecidableEq V] [DecidableEq W] (t : L.Term V) (σ : V → L.Term W) :
    varFinset (t.subst σ) = (varFinset t).biUnion fun x ↦ varFinset (σ x) := by
  induction t with
  | var _ => simp [Term.subst]
  | func _ _ ih =>
    ext y
    simp only [Term.subst, varFinset_func, Finset.mem_biUnion, Finset.mem_univ, true_and, ih]
    exact ⟨fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩, fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩⟩

/-- Two substitutions agreeing on `varFinset t` produce the same substituted term. -/
theorem subst_eq_of_eq_on_varFinset [DecidableEq V] {t : L.Term V} {σ τ : V → L.Term W}
    (h : ∀ x ∈ varFinset t, σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var x => exact h x (by simp)
  | func _ _ ih =>
    simp only [Term.subst]; congr 1; funext i
    exact ih i fun x hx ↦ h x (mem_varFinset_func_iff.mpr ⟨i, hx⟩)

/-- Size monotonicity for an occurring variable under substitution. -/
theorem termSize_le_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ varFinset t) (σ : V → L.Term W) : termSize (σ x) ≤ termSize (t.subst σ) := by
  induction t with
  | var _ => simp only [varFinset_var, Finset.mem_singleton] at hx; subst hx; exact le_rfl
  | func f ts ih =>
    rcases mem_varFinset_func_iff.mp hx with ⟨i, hxi⟩
    exact le_trans (ih i hxi) (Nat.le_of_lt (termSize_lt_func f (fun j ↦ (ts j).subst σ) i))

/-- **Occurs check**: if `x ∈ varFinset t` and `t` is not a variable term, then
`termSize (σ x) < termSize (t.subst σ)`. -/
theorem termSize_lt_subst_of_mem_varFinset [DecidableEq V] {t : L.Term V} {x : V}
    (hx : x ∈ varFinset t) (hnv : ¬ IsVarTerm t) (σ : V → L.Term W) :
    termSize (σ x) < termSize (t.subst σ) := by
  cases t with
  | var y => exact absurd ⟨y, rfl⟩ hnv
  | func f ts =>
    rcases mem_varFinset_func_iff.mp hx with ⟨i, hxi⟩
    exact lt_of_le_of_lt (termSize_le_subst_of_mem_varFinset hxi σ)
      (termSize_lt_func f (fun j ↦ (ts j).subst σ) i)

/-- One-hole first-order term contexts over `L` and variable type `V`. -/
inductive TermContext (L : FirstOrder.Language.{u, v}) (V : Type w) : Type (max u w)
  | hole : TermContext L V
  | func {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V)
      (ctx : TermContext L V) : TermContext L V

/-- Plug a term `t` into the hole of a context `C`. -/
def TermContext.fill : TermContext L V → L.Term V → L.Term V
  | .hole, t => t
  | .func f i args ctx, t => .func f (Function.update args i (ctx.fill t))
/-- Filling the empty hole context returns the term itself. -/
@[simp] theorem TermContext.fill_hole (t : L.Term V) :
    (TermContext.hole (L := L)).fill t = t := by rfl
/-- Filling a function-layer context updates argument `i`. -/
@[simp] theorem TermContext.fill_func {n : ℕ} (f : L.Functions n) (i : Fin n)
    (args : Fin n → L.Term V) (ctx : TermContext L V) (t : L.Term V) :
    (TermContext.func f i args ctx).fill t =
      .func f (Function.update args i (ctx.fill t)) := by rfl

/-- Composition of two one-hole contexts. -/
def TermContext.comp : TermContext L V → TermContext L V → TermContext L V
  | .hole, D => D
  | .func f i args ctx, D => .func f i args (ctx.comp D)
/-- Left identity of context composition. -/
@[simp] theorem TermContext.comp_hole_left (D : TermContext L V) :
    TermContext.hole.comp D = D := by rfl
/-- Right identity of context composition. -/
@[simp] theorem TermContext.comp_hole_right (C : TermContext L V) : C.comp .hole = C := by
  induction C with | hole => rfl | func _ _ _ _ ih => simp [TermContext.comp, ih]
/-- Filling a composed context equals nested filling. -/
@[simp] theorem TermContext.fill_comp (C D : TermContext L V) (t : L.Term V) :
    (C.comp D).fill t = C.fill (D.fill t) := by
  induction C with | hole => rfl | func _ _ _ _ ih => simp [TermContext.comp, ih]

/-- Apply a substitution `σ` to all side-arguments of a one-hole context. -/
def TermContext.subst (σ : V → L.Term W) : TermContext L V → TermContext L W
  | .hole => .hole
  | .func f i args ctx => .func f i (fun j ↦ (args j).subst σ) (ctx.subst σ)
/-- Substituting into the empty hole context yields the hole context. -/
@[simp] theorem TermContext.subst_hole (σ : V → L.Term W) :
    (TermContext.hole (L := L)).subst σ = .hole := by rfl
/-- Substituting into a function-layer context acts pointwise on arguments and inner context. -/
@[simp] theorem TermContext.subst_func (σ : V → L.Term W) {n : ℕ} (f : L.Functions n) (i : Fin n)
    (args : Fin n → L.Term V) (ctx : TermContext L V) :
    (TermContext.func f i args ctx).subst σ =
      .func f i (fun j ↦ (args j).subst σ) (ctx.subst σ) := by rfl
/-- Substitution distributes over context filling. -/
@[simp] theorem TermContext.subst_fill (C : TermContext L V) (t : L.Term V) (σ : V → L.Term W) :
    (C.fill t).subst σ = (C.subst σ).fill (t.subst σ) := by
  induction C with
  | hole => rfl
  | func _ i _ _ ih =>
    simp only [fill_func, Term.subst, subst_func]; congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp [ih]
    · simp [hj]
/-- Substitution distributes over context composition. -/
@[simp] theorem TermContext.subst_comp (C D : TermContext L V) (σ : V → L.Term W) :
    (C.comp D).subst σ = (C.subst σ).comp (D.subst σ) := by
  induction C with | hole => rfl | func _ _ _ _ ih => simp [TermContext.comp, ih]
/-- Double substitution on a context collapses via `Term.subst_subst`. -/
theorem TermContext.subst_subst {U : Type*} (C : TermContext L V) (σ : V → L.Term W)
    (τ : W → L.Term U) : (C.subst σ).subst τ = C.subst (fun x ↦ (σ x).subst τ) := by
  induction C with
  | hole => rfl
  | func _ _ args _ ih =>
    simp only [subst_func, ih]; congr 1; funext j; exact Term.subst_subst (args j) σ τ

/-- Variables of a term plugged into a context are contained in the filled term's variables. -/
theorem varFinset_subset_varFinset_fill [DecidableEq V] (C : TermContext L V) (t : L.Term V) :
    varFinset t ⊆ varFinset (C.fill t) := by
  induction C with
  | hole => exact Finset.Subset.rfl
  | func _ i _ _ ih =>
    intro x hx; rw [TermContext.fill_func, mem_varFinset_func_iff]
    exact ⟨i, by simpa using ih hx⟩

/-- Two substitutions agreeing on `varFinset (C.fill p)` induce the same context-filling map. -/
theorem TermContext.fill_subst_eq_of_eq_on_varFinset_fill [DecidableEq V]
    {C : TermContext L V} {p : L.Term V} {σ τ : V → L.Term W}
    (h : ∀ x ∈ varFinset (C.fill p), σ x = τ x) (w : L.Term W) :
    (C.subst σ).fill w = (C.subst τ).fill w := by
  induction C with
  | hole => rfl
  | func _ i _ _ ih =>
    simp only [subst_func, fill_func]; congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      refine ih fun x hx ↦ h x ?_
      rw [TermContext.fill_func, mem_varFinset_func_iff]; exact ⟨j, by simpa using hx⟩
    · simp only [Function.update_of_ne hj]
      refine subst_eq_of_eq_on_varFinset fun x hx ↦ h x ?_
      rw [TermContext.fill_func, mem_varFinset_func_iff]; exact ⟨j, by simpa [hj] using hx⟩

/-- One-step first-order term rewriting induced by a rule relation `R : L.Term V → L.Term V → Prop`:
either a root rule instance or congruence in an immediate argument `i`. -/
inductive TermRewriteStep (R : L.Term V → L.Term V → Prop) : L.Term V → L.Term V → Prop
  | root {l r : L.Term V} (σ : V → L.Term V) :
      R l r → TermRewriteStep R (l.subst σ) (r.subst σ)
  | func {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V) {t' : L.Term V} :
      TermRewriteStep R (args i) t' →
      TermRewriteStep R (.func f args) (.func f (Function.update args i t'))

/-- One-step term rewriting is closed under plugging into any one-hole context. -/
theorem TermRewriteStep.context {R : L.Term V → L.Term V → Prop} (C : TermContext L V)
    {s t : L.Term V} (h : TermRewriteStep R s t) : TermRewriteStep R (C.fill s) (C.fill t) := by
  induction C with
  | hole => exact h
  | func f i args ctx ih =>
    simpa only [TermContext.fill_func, Function.update_idem] using
      TermRewriteStep.func f i (Function.update args i (ctx.fill s)) (by simpa using ih)

/-- Characterization of `TermRewriteStep` as a root rule instance inside a one-hole context. -/
theorem termRewriteStep_iff_exists_context {R : L.Term V → L.Term V → Prop} {s t : L.Term V} :
    TermRewriteStep R s t ↔
      ∃ (C : TermContext L V) (l r : L.Term V) (σ : V → L.Term V),
        R l r ∧ s = C.fill (l.subst σ) ∧ t = C.fill (r.subst σ) := by
  constructor
  · intro h
    induction h with
    | root σ hR => exact ⟨.hole, _, _, σ, hR, rfl, rfl⟩
    | func f i args _ ih =>
      rcases ih with ⟨C, l, r, σ, hR, hs, ht⟩
      exact ⟨.func f i args C, l, r, σ, hR, by simp [hs], by simp [ht]⟩
  · rintro ⟨C, _, _, σ, hR, rfl, rfl⟩
    exact (TermRewriteStep.root σ hR).context C

/-- One-step term rewriting is closed under substitutions. -/
theorem TermRewriteStep.subst {R : L.Term V → L.Term V → Prop} (τ : V → L.Term V)
    {s t : L.Term V} (h : TermRewriteStep R s t) :
    TermRewriteStep R (s.subst τ) (t.subst τ) := by
  rcases termRewriteStep_iff_exists_context.mp h with ⟨C, _, _, σ, hR, rfl, rfl⟩
  rw [TermContext.subst_fill, TermContext.subst_fill, Term.subst_subst, Term.subst_subst]
  exact (TermRewriteStep.root (fun x ↦ (σ x).subst τ) hR).context (C.subst τ)

/-- Multi-step term rewriting is closed under one-hole contexts. -/
theorem reflTransGen_context {R : L.Term V → L.Term V → Prop} (C : TermContext L V)
    {s t : L.Term V} (h : Relation.ReflTransGen (TermRewriteStep R) s t) :
    Relation.ReflTransGen (TermRewriteStep R) (C.fill s) (C.fill t) := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (hstep.context C)

/-- Multi-step term rewriting is closed under substitutions. -/
theorem reflTransGen_subst {R : L.Term V → L.Term V → Prop} (τ : V → L.Term V)
    {s t : L.Term V} (h : Relation.ReflTransGen (TermRewriteStep R) s t) :
    Relation.ReflTransGen (TermRewriteStep R) (s.subst τ) (t.subst τ) := by
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (hstep.subst τ)

/-- Multi-step term rewriting is closed under pointwise argument reductions. -/
theorem reflTransGen_func_of_forall {R : L.Term V → L.Term V → Prop} {n : ℕ}
    (f : L.Functions n) {ts us : Fin n → L.Term V}
    (h : ∀ i, Relation.ReflTransGen (TermRewriteStep R) (ts i) (us i)) :
    Relation.ReflTransGen (TermRewriteStep R) (.func f ts) (.func f us) := by
  suffices ∀ k, k ≤ n →
      Relation.ReflTransGen (TermRewriteStep R) (.func f ts)
        (.func f fun j ↦ if j.val < k then us j else ts j) by
    simpa only [Fin.is_lt, ↓reduceIte] using this n le_rfl
  intro k hk
  induction k with
  | zero => simp only [Nat.not_lt_zero, ↓reduceIte]; exact .refl
  | succ k ih =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    let mid : Fin n → L.Term V := fun j ↦ if j.val < k then us j else ts j
    have h2 := reflTransGen_context (.func f i mid .hole) (h i)
    have hmid_eq : (TermContext.func f i mid .hole).fill (ts i) = .func f mid := by
      simp only [TermContext.fill_func, TermContext.fill_hole]; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [mid, i]
      · simp [hj]
    have hnext_eq : (TermContext.func f i mid .hole).fill (us i) =
        .func f fun j ↦ if j.val < k + 1 then us j else ts j := by
      simp only [TermContext.fill_func, TermContext.fill_hole]; congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [i]
      · have hne : j.val ≠ k := fun heq ↦ hj (Fin.ext heq)
        have hlt : (j.val < k + 1) ↔ (j.val < k) := by omega
        simp [hj, mid, hlt]
    rw [hmid_eq, hnext_eq] at h2
    exact (ih (Nat.le_of_succ_le hk)).trans h2

/-- Parallel substitution reduction: if `σ x →* τ x` for every variable `x`, then
`t.subst σ →* t.subst τ`. -/
theorem reflTransGen_subst_of_forall {R : L.Term V → L.Term V → Prop} (t : L.Term V)
    {σ τ : V → L.Term V} (h : ∀ x, Relation.ReflTransGen (TermRewriteStep R) (σ x) (τ x)) :
    Relation.ReflTransGen (TermRewriteStep R) (t.subst σ) (t.subst τ) := by
  induction t with | var x => exact h x | func f _ ih => exact reflTransGen_func_of_forall f ih

private theorem reflTransGen_context_subst_of_forall {R : L.Term V → L.Term V → Prop}
    (C : TermContext L V) (w : L.Term V) {σ τ : V → L.Term V}
    (h : ∀ x, Relation.ReflTransGen (TermRewriteStep R) (σ x) (τ x)) :
    Relation.ReflTransGen (TermRewriteStep R) ((C.subst σ).fill w) ((C.subst τ).fill w) := by
  induction C with
  | hole => exact .refl
  | func f i args _ ih =>
    simp only [TermContext.subst_func, TermContext.fill_func]
    refine reflTransGen_func_of_forall f fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simpa using ih
    · simpa [hj] using reflTransGen_subst_of_forall (args j) h

end FirstOrderTermsAndContexts

/-! ## Section 3: First-Order Unification and Robinson MGU Existence -/

section RobinsonUnification

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- A substitution `σ` unifies a list of term equations `E` if `p.1.subst σ = p.2.subst σ` for
every pair `p ∈ E`. -/
def IsUnifier (E : List (L.Term V × L.Term V)) (σ : V → L.Term V) : Prop :=
  ∀ p ∈ E, p.1.subst σ = p.2.subst σ
/-- Definitional expansion of `IsUnifier`. -/
theorem isUnifier_def (E : List (L.Term V × L.Term V)) (σ : V → L.Term V) :
    IsUnifier E σ = ∀ p ∈ E, p.1.subst σ = p.2.subst σ := by rfl
/-- Characterization of `IsUnifier`. -/
@[simp] theorem isUnifier_iff {E : List (L.Term V × L.Term V)} {σ : V → L.Term V} :
    IsUnifier E σ ↔ ∀ p ∈ E, p.1.subst σ = p.2.subst σ := Iff.rfl

/-- An idempotent most general unifier (MGU) of `E`: `μ` unifies `E` and satisfies
`(μ x).subst σ = σ x` for every unifier `σ` of `E` and every variable `x`. -/
def IsMGU (E : List (L.Term V × L.Term V)) (μ : V → L.Term V) : Prop :=
  IsUnifier E μ ∧ ∀ σ, IsUnifier E σ → ∀ x, (μ x).subst σ = σ x
/-- Definitional expansion of `IsMGU`. -/
theorem isMGU_def (E : List (L.Term V × L.Term V)) (μ : V → L.Term V) :
    IsMGU E μ = (IsUnifier E μ ∧ ∀ σ, IsUnifier E σ → ∀ x, (μ x).subst σ = σ x) := by rfl
/-- Characterization of `IsMGU`. -/
@[simp] theorem isMGU_iff {E : List (L.Term V × L.Term V)} {μ : V → L.Term V} :
    IsMGU E μ ↔
      (∀ p ∈ E, p.1.subst μ = p.2.subst μ) ∧
      ∀ σ : V → L.Term V, (∀ p ∈ E, p.1.subst σ = p.2.subst σ) → ∀ x, (μ x).subst σ = σ x :=
  Iff.rfl

/-- Every MGU `μ` satisfies `(t.subst μ).subst σ = t.subst σ` for any unifier `σ`. -/
theorem IsMGU.subst_subst_eq {E : List (L.Term V × L.Term V)} {μ σ : V → L.Term V}
    (hμ : IsMGU E μ) (hσ : IsUnifier E σ) (t : L.Term V) :
    (t.subst μ).subst σ = t.subst σ := by
  rw [Term.subst_subst]; congr 1; funext x; exact hμ.2 σ hσ x

private def eqListVars [DecidableEq V] : List (L.Term V × L.Term V) → Finset V
  | [] => ∅
  | p :: rest => varFinset p.1 ∪ varFinset p.2 ∪ eqListVars rest
private theorem mem_eqListVars_iff [DecidableEq V] {E : List (L.Term V × L.Term V)} {x : V} :
    x ∈ eqListVars E ↔ ∃ p ∈ E, x ∈ varFinset p.1 ∨ x ∈ varFinset p.2 := by
  induction E with
  | nil => simp [eqListVars]
  | cons _ _ ih => simp only [eqListVars, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
private def eqListSize : List (L.Term V × L.Term V) → ℕ
  | [] => 0
  | p :: rest => termSize p.1 + termSize p.2 + eqListSize rest
private theorem eqListSize_append (E₁ E₂ : List (L.Term V × L.Term V)) :
    eqListSize (E₁ ++ E₂) = eqListSize E₁ + eqListSize E₂ := by
  induction E₁ with | nil => simp [eqListSize] | cons _ _ ih => simp [eqListSize, ih, Nat.add_assoc]
private def singleSubst [DecidableEq V] (x : V) (t : L.Term V) : V → L.Term V :=
  fun y ↦ if y = x then t else .var y
private theorem singleSubst_subst_eq_self [DecidableEq V] {x : V} {t : L.Term V}
    {σ : V → L.Term V} (hx : σ x = t.subst σ) (y : V) : (singleSubst x t y).subst σ = σ y := by
  by_cases hy : y = x <;> simp [singleSubst, hy, hx]
private theorem subst_singleSubst_eq_self [DecidableEq V] {x : V} {t u : L.Term V}
    (hx : x ∉ varFinset u) : u.subst (singleSubst x t) = u :=
  (subst_eq_of_eq_on_varFinset fun y hy ↦ by
    have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [singleSubst, hyx]).trans (Term.subst_var u)
private theorem varFinset_subst_singleSubst_subset [DecidableEq V] {x : V} {t u : L.Term V}
    (hx : x ∉ varFinset t) :
    varFinset (u.subst (singleSubst x t)) ⊆ (varFinset u ∪ varFinset t).erase x := by
  intro y hy; rw [varFinset_subst, Finset.mem_biUnion] at hy
  rcases hy with ⟨z, hzu, hyz⟩; rw [Finset.mem_erase, Finset.mem_union]
  by_cases hzx : z = x
  · subst hzx; simp only [singleSubst, ↓reduceIte] at hyz
    exact ⟨fun hyx ↦ hx (hyx ▸ hyz), Or.inr hyz⟩
  · simp only [singleSubst, hzx, ↓reduceIte, varFinset_var, Finset.mem_singleton] at hyz
    subst hyz; exact ⟨hzx, Or.inl hzu⟩
private theorem mgu_elim_step [DecidableEq V] {x : V} {t : L.Term V}
    {rest : List (L.Term V × L.Term V)} (hx : x ∉ varFinset t) {μ' : V → L.Term V}
    (hμ' : IsMGU (rest.map fun p ↦
      (p.1.subst (singleSubst x t), p.2.subst (singleSubst x t))) μ') :
    IsMGU ((.var x, t) :: rest) (fun y ↦ (singleSubst x t y).subst μ') := by
  let θ := singleSubst x t
  let μ : V → L.Term V := fun y ↦ (θ y).subst μ'
  have hsubst_μ : ∀ u : L.Term V, u.subst μ = (u.subst θ).subst μ' := fun u ↦
    (Term.subst_subst u θ μ').symm
  refine ⟨fun p hp ↦ ?_, fun σ hσ y ↦ ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp'
    · change (θ x).subst μ' = t.subst μ
      rw [hsubst_μ t, subst_singleSubst_eq_self hx]; simp [θ, singleSubst]
    · rw [hsubst_μ p.1, hsubst_μ p.2]; exact hμ'.1 _ (List.mem_map.mpr ⟨p, hp', rfl⟩)
  · have hσx : σ x = t.subst σ := hσ (.var x, t) (List.mem_cons_self ..)
    have hσ_rest' : IsUnifier (rest.map fun p ↦ (p.1.subst θ, p.2.subst θ)) σ := by
      intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      rw [Term.subst_subst, Term.subst_subst,
        show (fun z ↦ (θ z).subst σ) = σ from funext (singleSubst_subst_eq_self hσx)]
      exact hσ p (List.mem_cons_of_mem _ hp)
    exact (hμ'.subst_subst_eq hσ_rest' (θ y)).trans (singleSubst_subst_eq_self hσx y)
private theorem eqListVars_map_singleSubst_card_lt [DecidableEq V] {x : V} {t : L.Term V}
    {rest : List (L.Term V × L.Term V)} (hx : x ∉ varFinset t) :
    (eqListVars (rest.map fun p ↦
      (p.1.subst (singleSubst x t), p.2.subst (singleSubst x t)))).card <
      (eqListVars ((.var x, t) :: rest)).card := by
  let E' := rest.map fun p ↦ (p.1.subst (singleSubst x t), p.2.subst (singleSubst x t))
  have hsub : eqListVars E' ⊆ (eqListVars ((.var x, t) :: rest)).erase x := by
    intro y hy; rcases mem_eqListVars_iff.mp hy with ⟨q, hq, hq1 | hq2⟩
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hmem := varFinset_subst_singleSubst_subset hx hq1
      rw [Finset.mem_erase, Finset.mem_union] at hmem; rw [Finset.mem_erase, mem_eqListVars_iff]
      exact ⟨hmem.1, hmem.2.elim (fun h ↦ ⟨p, List.mem_cons_of_mem _ hp, Or.inl h⟩)
        (fun h ↦ ⟨(.var x, t), List.mem_cons_self .., Or.inr h⟩)⟩
    · rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      have hmem := varFinset_subst_singleSubst_subset hx hq2
      rw [Finset.mem_erase, Finset.mem_union] at hmem; rw [Finset.mem_erase, mem_eqListVars_iff]
      exact ⟨hmem.1, hmem.2.elim (fun h ↦ ⟨p, List.mem_cons_of_mem _ hp, Or.inr h⟩)
        (fun h ↦ ⟨(.var x, t), List.mem_cons_self .., Or.inr h⟩)⟩
  have hx_mem : x ∈ eqListVars ((.var x, t) :: rest) :=
    mem_eqListVars_iff.mpr ⟨(.var x, t), List.mem_cons_self .., Or.inl (by simp)⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hx_mem)
private theorem eqListSize_finRange_map {n : ℕ} (ts us : Fin n → L.Term V) :
    eqListSize ((List.finRange n).map fun i ↦ (ts i, us i)) =
      (∑ i : Fin n, termSize (ts i)) + ∑ i : Fin n, termSize (us i) := by
  have hgen : ∀ l : List (Fin n),
      eqListSize (l.map fun i ↦ (ts i, us i)) =
        (l.map fun i ↦ termSize (ts i) + termSize (us i)).sum := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [eqListSize, ih]
  rw [hgen, ← Finset.sum_add_distrib]
  simpa using (Fin.sum_univ_def (fun i : Fin n ↦ termSize (ts i) + termSize (us i))).symm

private theorem isMGU_swap_head {s t : L.Term V} {rest : List (L.Term V × L.Term V)}
    {μ : V → L.Term V} (h : IsMGU ((s, t) :: rest) μ) : IsMGU ((t, s) :: rest) μ := by
  refine ⟨fun p hp ↦ ?_, fun σ hσ ↦ h.2 σ fun p hp ↦ ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp'
    · exact (h.1 (s, t) (List.mem_cons_self ..)).symm
    · exact h.1 p (List.mem_cons_of_mem _ hp')
  · rcases List.mem_cons.mp hp with rfl | hp'
    · exact (hσ (t, s) (List.mem_cons_self ..)).symm
    · exact hσ p (List.mem_cons_of_mem _ hp')

/-- **Robinson's Unification Theorem**: every unifiable finite list of first-order term equations
admits an idempotent most general unifier. -/
theorem exists_mgu_of_unifiable (E : List (L.Term V × L.Term V))
    (hunif : ∃ σ, IsUnifier E σ) : ∃ μ, IsMGU E μ := by
  classical
  let measure : List (L.Term V × L.Term V) → ℕ × ℕ := fun F ↦ ((eqListVars F).card, eqListSize F)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) measure) :=
    InvImage.wf measure (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  refine hwf.induction (C := fun F ↦ (∃ σ, IsUnifier F σ) → ∃ μ, IsMGU F μ) E
    (fun F ih ⟨σ₀, hσ₀⟩ ↦ ?_) hunif
  match F with
  | [] => exact ⟨Term.var, fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ ↦ rfl⟩
  | (s, t) :: rest =>
    have hst₀ : s.subst σ₀ = t.subst σ₀ := hσ₀ (s, t) (List.mem_cons_self ..)
    have hrest₀ : IsUnifier rest σ₀ := fun p hp ↦ hσ₀ p (List.mem_cons_of_mem _ hp)
    have hvarElim : ∀ {x : V} {u : L.Term V}, x ∉ varFinset u → σ₀ x = u.subst σ₀ →
        (eqListVars ((.var x, u) :: rest)).card = (eqListVars ((s, t) :: rest)).card →
        ∃ μ, IsMGU ((.var x, u) :: rest) μ := by
      intro x u hx hxu hcardEq
      let E' := rest.map fun p ↦ (p.1.subst (singleSubst x u), p.2.subst (singleSubst x u))
      have hlt : Prod.Lex (· < ·) (· < ·) (measure E') (measure ((s, t) :: rest)) := by
        dsimp only [measure]; rw [← hcardEq]
        exact Prod.Lex.left _ _ (eqListVars_map_singleSubst_card_lt hx)
      have hσ₀' : IsUnifier E' σ₀ := by
        intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        rw [Term.subst_subst, Term.subst_subst]
        have hfun : (fun z ↦ (singleSubst x u z).subst σ₀) = σ₀ :=
          funext (singleSubst_subst_eq_self hxu)
        rw [hfun]; exact hrest₀ p hp
      rcases ih E' hlt ⟨σ₀, hσ₀'⟩ with ⟨μ', hμ'⟩
      exact ⟨_, mgu_elim_step hx hμ'⟩
    match s, t with
    | .var x, .var y =>
      by_cases hxy : x = y
      · subst hxy
        have hlt : Prod.Lex (· < ·) (· < ·) (measure rest)
            (measure ((.var x, .var x) :: rest)) := by
          have hsub : eqListVars rest ⊆ eqListVars ((.var x, .var x) :: rest) :=
            fun _ hz ↦ Finset.mem_union_right _ hz
          dsimp only [measure]
          rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hcard | hcard
          · exact Prod.Lex.left _ _ hcard
          · rw [hcard]; exact Prod.Lex.right _ (by simp [eqListSize])
        rcases ih rest hlt ⟨σ₀, hrest₀⟩ with ⟨μ, hμ⟩
        exact ⟨μ, fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ rfl) (hμ.1 p),
          fun σ hσ ↦ hμ.2 σ fun p hp ↦ hσ p (List.mem_cons_of_mem _ hp)⟩
      · exact hvarElim (by simp [hxy]) hst₀ rfl
    | .var x, .func f ts =>
      have hx : x ∉ varFinset (.func f ts) := fun hmem ↦ by
        have hlt := termSize_lt_subst_of_mem_varFinset hmem (not_isVarTerm_func f ts) σ₀
        rw [← hst₀] at hlt; exact Nat.lt_irrefl _ hlt
      exact hvarElim hx hst₀ rfl
    | .func f ts, .var x =>
      have hx : x ∉ varFinset (.func f ts) := fun hmem ↦ by
        have hlt := termSize_lt_subst_of_mem_varFinset hmem (not_isVarTerm_func f ts) σ₀
        rw [hst₀] at hlt; exact Nat.lt_irrefl _ hlt
      have hcardEq : (eqListVars ((.var x, .func f ts) :: rest)).card =
          (eqListVars ((.func f ts, .var x) :: rest)).card := by
        simp [eqListVars, Finset.union_comm]
      rcases hvarElim hx hst₀.symm hcardEq with ⟨μ, hμ⟩
      exact ⟨μ, isMGU_swap_head hμ⟩
    | .func (l := n) f ts, .func (l := m) g us =>
      simp only [Term.subst, Term.func.injEq] at hst₀
      rcases hst₀ with ⟨rfl, hfg, _⟩
      rw [heq_eq_eq] at hfg; subst hfg
      let decomp := ((List.finRange n).map fun i ↦ (ts i, us i)) ++ rest
      have hvars : eqListVars decomp = eqListVars ((.func f ts, .func f us) :: rest) := by
        ext z
        simp only [mem_eqListVars_iff, decomp, List.mem_append, List.mem_map,
          List.mem_finRange, true_and, List.mem_cons]
        constructor
        · rintro ⟨p, (⟨i, rfl⟩ | hp), hz⟩
          · refine ⟨(.func f ts, .func f us), Or.inl rfl, ?_⟩
            exact hz.elim (fun h ↦ Or.inl (mem_varFinset_func_iff.mpr ⟨i, h⟩))
              (fun h ↦ Or.inr (mem_varFinset_func_iff.mpr ⟨i, h⟩))
          · exact ⟨p, Or.inr hp, hz⟩
        · rintro ⟨p, rfl | hp, hz⟩
          · rcases hz with hz | hz
            · rcases mem_varFinset_func_iff.mp hz with ⟨i, hi⟩
              exact ⟨(ts i, us i), Or.inl ⟨i, rfl⟩, Or.inl hi⟩
            · rcases mem_varFinset_func_iff.mp hz with ⟨i, hi⟩
              exact ⟨(ts i, us i), Or.inl ⟨i, rfl⟩, Or.inr hi⟩
          · exact ⟨p, Or.inr hp, hz⟩
      have hsize : eqListSize decomp < eqListSize ((.func f ts, .func f us) :: rest) := by
        simp only [decomp, eqListSize_append, eqListSize_finRange_map, eqListSize, termSize_func]
        omega
      have hlt : Prod.Lex (· < ·) (· < ·) (measure decomp)
          (measure ((.func f ts, .func f us) :: rest)) := by
        dsimp only [measure]; rw [hvars]; exact Prod.Lex.right _ hsize
      have hunif_iff : ∀ σ, IsUnifier decomp σ ↔ IsUnifier ((.func f ts, .func f us) :: rest) σ :=
        fun σ ↦ ⟨fun h p hp ↦ (List.mem_cons.mp hp).elim
          (fun hEq ↦ hEq ▸ by
            simp only [Term.subst]; congr 1; funext i
            exact h (ts i, us i) (List.mem_append_left _
              (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
          (fun hp' ↦ h p (List.mem_append_right _ hp')),
        fun h p hp ↦ (List.mem_append.mp hp).elim
          (fun hp' ↦ by
            rcases List.mem_map.mp hp' with ⟨i, _, rfl⟩
            have hf := h (.func f ts, .func f us) (List.mem_cons_self ..)
            simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hf
            exact congrFun hf i)
          (fun hp' ↦ h p (List.mem_cons_of_mem _ hp'))⟩
      rcases ih decomp hlt ⟨σ₀, (hunif_iff σ₀).mpr hσ₀⟩ with ⟨μ, hμ⟩
      exact ⟨μ, (hunif_iff μ).mp hμ.1, fun σ hσ ↦ hμ.2 σ ((hunif_iff σ).mpr hσ)⟩

/-- Specialization of Robinson's Unification Theorem to a single pair of terms. -/
theorem exists_mgu_pair_of_unifiable {s t : L.Term V}
    (hunif : ∃ σ : V → L.Term V, s.subst σ = t.subst σ) : ∃ μ, IsMGU [(s, t)] μ := by
  apply exists_mgu_of_unifiable
  rcases hunif with ⟨σ, hσ⟩
  exact ⟨σ, fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; exact hσ⟩

end RobinsonUnification

/-! ## Section 4: Huet–Knuth–Bendix Critical Pair Lemma and Convergence -/

section CriticalPairs

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- First-order MGU critical pair `(u, v)` of a term rewriting system `R`: obtained from two rules
`R l₁ r₁` and `R l₂ r₂`, a non-variable subterm `p` of `l₁ = C.fill p`, a variable-disjoint
renaming `π : Equiv.Perm V`, and an idempotent MGU `μ` of `(p, l₂.relabel π)`. -/
def IsFirstOrderCriticalPair [DecidableEq V] (R : L.Term V → L.Term V → Prop) (u v : L.Term V) :
    Prop :=
  ∃ (l₁ r₁ l₂ r₂ p : L.Term V) (C : TermContext L V) (π : Equiv.Perm V) (μ : V → L.Term V),
    R l₁ r₁ ∧ R l₂ r₂ ∧
    l₁ = C.fill p ∧ ¬ IsVarTerm p ∧
    Disjoint (varFinset l₁ ∪ varFinset r₁) (varFinset (l₂.relabel π) ∪ varFinset (r₂.relabel π)) ∧
    IsMGU [(p, l₂.relabel π)] μ ∧
    u = r₁.subst μ ∧
    v = (C.subst μ).fill ((r₂.relabel π).subst μ)

/-- Definitional expansion of `IsFirstOrderCriticalPair`. -/
theorem isFirstOrderCriticalPair_def [DecidableEq V] (R : L.Term V → L.Term V → Prop)
    (u v : L.Term V) :
    IsFirstOrderCriticalPair R u v =
      (∃ (l₁ r₁ l₂ r₂ p : L.Term V) (C : TermContext L V) (π : Equiv.Perm V) (μ : V → L.Term V),
        R l₁ r₁ ∧ R l₂ r₂ ∧
        l₁ = C.fill p ∧ ¬ IsVarTerm p ∧
        Disjoint (varFinset l₁ ∪ varFinset r₁)
          (varFinset (l₂.relabel π) ∪ varFinset (r₂.relabel π)) ∧
        IsMGU [(p, l₂.relabel π)] μ ∧
        u = r₁.subst μ ∧
        v = (C.subst μ).fill ((r₂.relabel π).subst μ)) := by rfl

/-- All first-order MGU critical pairs of `R` are joinable under `TermRewriteStep R`. -/
def AllFirstOrderCriticalPairsJoinable [DecidableEq V] (R : L.Term V → L.Term V → Prop) : Prop :=
  ∀ u v, IsFirstOrderCriticalPair R u v → Joinable (TermRewriteStep R) u v

/-- Definitional expansion of `AllFirstOrderCriticalPairsJoinable`. -/
theorem allFirstOrderCriticalPairsJoinable_def [DecidableEq V] (R : L.Term V → L.Term V → Prop) :
    AllFirstOrderCriticalPairsJoinable R =
      ∀ u v, IsFirstOrderCriticalPair R u v → Joinable (TermRewriteStep R) u v := by rfl

private theorem exists_perm_disjoint_image [DecidableEq V] [Infinite V] (A B : Finset V) :
    ∃ π : Equiv.Perm V, Disjoint A (B.image π) := by
  suffices ∀ n (B : Finset V), (A ∩ B).card = n → ∃ π : Equiv.Perm V, Disjoint A (B.image π) from
    this (A ∩ B).card B rfl
  intro n
  induction n with
  | zero =>
    intro B hcard; refine ⟨Equiv.refl V, ?_⟩
    simpa [Finset.disjoint_iff_inter_eq_empty] using Finset.card_eq_zero.mp hcard
  | succ k ih =>
    intro B hcard
    rcases Finset.card_pos.mp (by omega : 0 < (A ∩ B).card) with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    rcases Infinite.exists_notMem_finset (A ∪ B) with ⟨y, hy⟩
    rw [Finset.mem_union, not_or] at hy
    let s : Equiv.Perm V := Equiv.swap x y
    let B' : Finset V := B.image s
    have hAB' : A ∩ B' = (A ∩ B).erase x := by
      ext z
      simp only [Finset.mem_inter, B', Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hzA, w, hwB, rfl⟩
        by_cases hwx : w = x
        · subst hwx; simp only [s, Equiv.swap_apply_left] at hzA; exact absurd hzA hy.1
        · have hsw : s w = w := Equiv.swap_apply_of_ne_of_ne hwx (fun h ↦ hy.2 (h ▸ hwB))
          rw [hsw] at hzA ⊢; exact ⟨hwx, hzA, hwB⟩
      · rintro ⟨hzx, hzA, hzB⟩
        exact ⟨hzA, z, hzB, Equiv.swap_apply_of_ne_of_ne hzx (fun h ↦ hy.2 (h ▸ hzB))⟩
    have hcard' : (A ∩ B').card = k := by
      rw [hAB', Finset.card_erase_of_mem (Finset.mem_inter.mpr hx), hcard]; rfl
    rcases ih B' hcard' with ⟨π', hπ'⟩
    refine ⟨s.trans π', ?_⟩
    have himg : B.image (s.trans π') = B'.image π' := by
      simpa only [B', Equiv.coe_trans] using (Finset.image_image (f := s) (g := π') (s := B)).symm
    rw [himg]; exact hπ'

private theorem context_fill_subst_cases {l q : L.Term V} {σ : V → L.Term V}
    {C : TermContext L V} (heq : l.subst σ = C.fill q) :
    (∃ (C₁ : TermContext L V) (p : L.Term V),
      ¬ IsVarTerm p ∧ l = C₁.fill p ∧ p.subst σ = q ∧
      ∀ w, C.fill w = (C₁.subst σ).fill w) ∨
    (∃ (x : V) (C₁ C₂ : TermContext L V),
      l = C₁.fill (.var x) ∧ σ x = C₂.fill q ∧
      ∀ w, C.fill w = ((C₁.subst σ).comp C₂).fill w) := by
  induction C generalizing l with
  | hole =>
    cases l with
    | var x => exact Or.inr ⟨x, .hole, .hole, rfl, heq, fun _ ↦ rfl⟩
    | func f ts => exact Or.inl ⟨.hole, .func f ts, not_isVarTerm_func f ts, rfl, heq, fun _ ↦ rfl⟩
  | func f i args ctx ih =>
    cases l with
    | var x => exact Or.inr ⟨x, .hole, .func f i args ctx, rfl, heq, fun _ ↦ rfl⟩
    | @func m g ts =>
      simp only [Term.subst, TermContext.fill_func, Term.func.injEq] at heq
      rcases heq with ⟨rfl, hgf, hargs⟩
      rw [heq_eq_eq] at hgf hargs; subst hgf
      have hi : (ts i).subst σ = ctx.fill q := by simpa using congrFun hargs i
      have hne : ∀ j, j ≠ i → (ts j).subst σ = args j := fun j hj ↦ by
        simpa [hj] using congrFun hargs j
      rcases ih hi with ⟨C₁', p, hnv, hts, hpq, hfill⟩ | ⟨x, C₁', C₂, hts, hσx, hfill⟩
      · refine Or.inl ⟨.func g i ts C₁', p, hnv, by simp [hts], hpq, fun w ↦ ?_⟩
        simp only [TermContext.fill_func, TermContext.subst_func]; congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp [hfill w]
        · simp [hj, hne j hj]
      · refine Or.inr ⟨x, .func g i ts C₁', C₂, by simp [hts], hσx, fun w ↦ ?_⟩
        simp only [TermContext.fill_func, TermContext.subst_func, TermContext.fill_comp]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj; simpa [TermContext.fill_comp] using hfill w
        · simp [hj, hne j hj]

private theorem joinable_root_overlap [DecidableEq V] [Infinite V]
    {R : L.Term V → L.Term V → Prop} (hcp : AllFirstOrderCriticalPairsJoinable R)
    {l₁ r₁ t₂ : L.Term V} (σ₁ : V → L.Term V) (hR₁ : R l₁ r₁)
    (h₂ : TermRewriteStep R (l₁.subst σ₁) t₂) :
    Joinable (TermRewriteStep R) (r₁.subst σ₁) t₂ := by
  rcases termRewriteStep_iff_exists_context.mp h₂ with ⟨C, l₂, r₂, σ₂, hR₂, heq, rfl⟩
  rcases context_fill_subst_cases heq with
    ⟨C₁, p, hnv, hl₁, hpq, hfill⟩ | ⟨x, C₁, C₂, hl₁, hσ₁x, hfill⟩
  · let S₁ : Finset V := varFinset l₁ ∪ varFinset r₁
    let S₂ : Finset V := varFinset l₂ ∪ varFinset r₂
    rcases exists_perm_disjoint_image S₁ S₂ with ⟨π, hdisj_img⟩
    have hdisj : Disjoint S₁ (varFinset (l₂.relabel π) ∪ varFinset (r₂.relabel π)) := by
      simpa only [S₂, varFinset_relabel, Finset.image_union] using hdisj_img
    let σ : V → L.Term V := fun y ↦ if y ∈ S₁ then σ₁ y else σ₂ (π.symm y)
    have hσ_S₁ : ∀ y ∈ S₁, σ y = σ₁ y := fun y hy ↦ by simp [σ, hy]
    have hσ_S₂ : ∀ y ∈ varFinset (l₂.relabel π) ∪ varFinset (r₂.relabel π),
        σ y = σ₂ (π.symm y) := fun y hy ↦ by
      have hnot : y ∉ S₁ := Finset.disjoint_left.mp hdisj.symm hy
      simp [σ, hnot]
    have hp_eq : p.subst σ = p.subst σ₁ :=
      subst_eq_of_eq_on_varFinset fun y hy ↦
        hσ_S₁ y (Finset.mem_union_left _ (hl₁ ▸ varFinset_subset_varFinset_fill C₁ p hy))
    have hr₁_eq : r₁.subst σ = r₁.subst σ₁ :=
      subst_eq_of_eq_on_varFinset fun y hy ↦ hσ_S₁ y (Finset.mem_union_right _ hy)
    have hl₂_eq : (l₂.relabel π).subst σ = l₂.subst σ₂ := by
      calc
        (l₂.relabel π).subst σ = (l₂.relabel π).subst (fun y ↦ σ₂ (π.symm y)) :=
          subst_eq_of_eq_on_varFinset fun y hy ↦ hσ_S₂ y (Finset.mem_union_left _ hy)
        _ = l₂.subst (fun y ↦ σ₂ (π.symm (π y))) := Term.subst_relabel l₂ π _
        _ = l₂.subst σ₂ := by simp
    have hr₂_eq : (r₂.relabel π).subst σ = r₂.subst σ₂ := by
      calc
        (r₂.relabel π).subst σ = (r₂.relabel π).subst (fun y ↦ σ₂ (π.symm y)) :=
          subst_eq_of_eq_on_varFinset fun y hy ↦ hσ_S₂ y (Finset.mem_union_right _ hy)
        _ = r₂.subst (fun y ↦ σ₂ (π.symm (π y))) := Term.subst_relabel r₂ π _
        _ = r₂.subst σ₂ := by simp
    have hC₁_eq : ∀ w, (C₁.subst σ).fill w = (C₁.subst σ₁).fill w := fun w ↦
      TermContext.fill_subst_eq_of_eq_on_varFinset_fill
        (fun y hy ↦ hσ_S₁ y (Finset.mem_union_left _ (hl₁ ▸ hy))) w
    have hunif : IsUnifier [(p, l₂.relabel π)] σ := fun q hq ↦ by
      rcases List.mem_singleton.mp hq with rfl; rw [hp_eq, hl₂_eq, hpq]
    rcases exists_mgu_of_unifiable [(p, l₂.relabel π)] ⟨σ, hunif⟩ with ⟨μ, hμ⟩
    let u := r₁.subst μ
    let v := (C₁.subst μ).fill ((r₂.relabel π).subst μ)
    rcases hcp u v ⟨l₁, r₁, l₂, r₂, p, C₁, π, μ, hR₁, hR₂, hl₁, hnv, hdisj, hμ, rfl, rfl⟩ with
      ⟨d, hud, hvd⟩
    refine ⟨d.subst σ, ?_, ?_⟩
    · have hu : u.subst σ = r₁.subst σ₁ := by rw [← hr₁_eq]; exact hμ.subst_subst_eq hunif r₁
      rw [← hu]; exact reflTransGen_subst σ hud
    · have hv : v.subst σ = C.fill (r₂.subst σ₂) := by
        rw [hfill, ← hC₁_eq, ← hr₂_eq]
        dsimp [v]
        rw [TermContext.subst_fill, TermContext.subst_subst, hμ.subst_subst_eq hunif (r₂.relabel π)]
        have hfun : (fun y ↦ (μ y).subst σ) = σ := funext (hμ.2 σ hunif)
        rw [hfun]
      rw [← hv]; exact reflTransGen_subst σ hvd
  · let τ : V → L.Term V := Function.update σ₁ x (C₂.fill (r₂.subst σ₂))
    have hστ : ∀ y, Relation.ReflTransGen (TermRewriteStep R) (σ₁ y) (τ y) := fun y ↦ by
      by_cases hy : y = x
      · subst hy; simp only [τ, Function.update_self]; rw [hσ₁x]
        exact .single ((TermRewriteStep.root σ₂ hR₂).context C₂)
      · simp only [τ, Function.update_of_ne hy]; exact .refl
    refine ⟨r₁.subst τ, reflTransGen_subst_of_forall r₁ hστ, ?_⟩
    rw [hfill, TermContext.fill_comp]
    have hstep1 := reflTransGen_context_subst_of_forall C₁ (C₂.fill (r₂.subst σ₂)) hστ
    have hfill_eq : (C₁.subst τ).fill (C₂.fill (r₂.subst σ₂)) = l₁.subst τ := by
      have hτx : τ x = C₂.fill (r₂.subst σ₂) := by simp [τ]
      rw [← hτx, hl₁, TermContext.subst_fill]; rfl
    rw [hfill_eq] at hstep1
    exact hstep1.tail (TermRewriteStep.root τ hR₁)

/-- **Huet–Knuth–Bendix Critical Pair Lemma**: over any infinite variable type with decidable
equality, a first-order term rewriting system is locally confluent if and only if all its MGU
critical pairs are joinable. -/
theorem firstOrderCriticalPairs_joinable_iff_local [DecidableEq V] [Infinite V]
    {R : L.Term V → L.Term V → Prop} :
    AllFirstOrderCriticalPairsJoinable R ↔ IsLocallyConfluent (TermRewriteStep R) := by
  constructor
  · intro hcp s t₁ t₂ h₁ h₂
    induction h₁ generalizing t₂ with
    | root σ₁ hR₁ => exact joinable_root_overlap hcp σ₁ hR₁ h₂
    | @func _ f i args t₁' h₁' ih =>
      generalize hs : Term.func f args = s₀ at h₂
      cases h₂ with
      | root σ₂ hR₂ =>
        exact (joinable_root_overlap hcp σ₂ hR₂ (hs ▸ TermRewriteStep.func f i args h₁')).symm
      | @func m g j args₂ t₂' h₂' =>
        simp only [Term.func.injEq] at hs
        rcases hs with ⟨rfl, hfg, hargs⟩
        rw [heq_eq_eq] at hfg hargs; subst hfg; subst hargs
        by_cases hij : i = j
        · subst hij
          rcases ih _ h₂' with ⟨d, hd₁, hd₂⟩
          exact ⟨.func f (Function.update args i d),
            by simpa only [TermContext.fill_func, TermContext.fill_hole] using
              reflTransGen_context (.func f i args .hole) hd₁,
            by simpa only [TermContext.fill_func, TermContext.fill_hole] using
              reflTransGen_context (.func f i args .hole) hd₂⟩
        · refine ⟨.func f (Function.update (Function.update args i t₁') j t₂'), ?_, ?_⟩
          · exact .single (TermRewriteStep.func f j (Function.update args i t₁')
              (by simpa [Ne.symm hij] using h₂'))
          · rw [Function.update_comm hij]
            exact .single (TermRewriteStep.func f i (Function.update args j t₂')
              (by simpa [hij] using h₁'))
  · intro hloc u v hcrit
    rcases hcrit with ⟨l₁, r₁, l₂, r₂, p, C, π, μ, hR₁, hR₂, hl₁, _, _, hμ, rfl, rfl⟩
    have hstep₁ : TermRewriteStep R (l₁.subst μ) (r₁.subst μ) := TermRewriteStep.root μ hR₁
    have hstep₂ : TermRewriteStep R (l₁.subst μ) ((C.subst μ).fill ((r₂.relabel π).subst μ)) := by
      have hpμ : p.subst μ = (l₂.relabel π).subst μ :=
        hμ.1 (p, l₂.relabel π) (List.mem_cons_self ..)
      rw [hl₁, TermContext.subst_fill, hpμ, Term.subst_relabel, Term.subst_relabel]
      exact (TermRewriteStep.root (μ ∘ π) hR₂).context (C.subst μ)
    exact hloc _ _ _ hstep₁ hstep₂

/-- **Knuth–Bendix Convergence Theorem**: a strongly normalizing first-order term rewriting system
is confluent if and only if all of its MGU critical pairs are joinable. -/
theorem knuthBendix_confluent_iff_criticalPairs_of_sn [DecidableEq V] [Infinite V]
    {R : L.Term V → L.Term V → Prop} (hsn : IsStrongNormalizing (TermRewriteStep R)) :
    IsConfluent (TermRewriteStep R) ↔ AllFirstOrderCriticalPairsJoinable R :=
  ⟨fun hconf ↦ firstOrderCriticalPairs_joinable_iff_local.mpr hconf.isLocallyConfluent,
   fun hcp ↦ newmanLemma_confluent_of_sn_local hsn
     (firstOrderCriticalPairs_joinable_iff_local.mp hcp)⟩

end CriticalPairs

/-! ## Section 5: Lexicographic Path Order (LPO/RPO) Termination Criterion -/

section LexicographicPathOrder

open FirstOrder FirstOrder.Language

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- Lexicographic Path Order `Lpo prec s t` (`s <_{LPO} t`) induced by a precedence `prec` on the
signature `Σ n, L.Functions n`. -/
inductive Lpo {L : FirstOrder.Language.{u, v}} {V : Type w}
    (prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop) :
    L.Term V → L.Term V → Prop
  | subterm_eq {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term V} {s : L.Term V} (i : Fin n) :
      s = ts i → Lpo prec s (.func f ts)
  | subterm_lt {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term V} {s : L.Term V} (i : Fin n) :
      Lpo prec s (ts i) → Lpo prec s (.func f ts)
  | prec_gt {m n : ℕ} {g : L.Functions m} {f : L.Functions n}
      {ss : Fin m → L.Term V} {ts : Fin n → L.Term V} :
      prec ⟨m, g⟩ ⟨n, f⟩ → (∀ j : Fin m, Lpo prec (ss j) (.func f ts)) →
      Lpo prec (.func g ss) (.func f ts)
  | lex {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term V} (i : Fin n) :
      (∀ j : Fin n, j < i → ss j = ts j) → Lpo prec (ss i) (ts i) →
      (∀ j : Fin n, Lpo prec (ss j) (.func f ts)) → Lpo prec (.func f ss) (.func f ts)

/-- Constructor for the lexicographic clause of `Lpo` directly from `Relation.TupleLex`. -/
theorem Lpo.of_tupleLex {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {n : ℕ} {f : L.Functions n} {ss ts : Fin n → L.Term V}
    (hlex : Relation.TupleLex (Lpo prec) ss ts)
    (hall : ∀ j : Fin n, Lpo prec (ss j) (.func f ts)) :
    Lpo prec (.func f ss) (.func f ts) := by
  rcases Relation.tupleLex_iff.mp hlex with ⟨i, heq, hi⟩
  exact Lpo.lex i heq hi hall

/-- No term is LPO-smaller than a variable. -/
@[simp] theorem not_lpo_var {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (s : L.Term V) (x : V) : ¬ Lpo prec s (.var x) := by intro h; cases h

/-- Immediate subterm property of `Lpo`. -/
theorem lpo_subterm {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term V) (i : Fin n) :
    Lpo prec (ts i) (.func f ts) := Lpo.subterm_eq i rfl

/-- **Well-foundedness of LPO**: for any well-founded precedence `prec` on `Σ n, L.Functions n`,
the lexicographic path order `Lpo prec` is well-founded on `L.Term V`. -/
theorem wellFounded_lpo {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hwf : WellFounded prec) : WellFounded (Lpo (V := V) prec) := by
  have hvar : ∀ x : V, Term.var (L := L) x ∈ Relation.wellFoundedPart (Lpo prec) :=
    fun x ↦ Acc.intro _ fun s hs ↦ absurd hs (not_lpo_var s x)
  have hfunc : ∀ (F : Σ n, L.Functions n) (ts : Fin F.1 → L.Term V),
      (∀ i, ts i ∈ Relation.wellFoundedPart (Lpo prec)) →
      Term.func F.2 ts ∈ Relation.wellFoundedPart (Lpo prec) := fun F ↦
    hwf.induction (C := fun F ↦ ∀ ts : Fin F.1 → L.Term V,
      (∀ i, ts i ∈ Relation.wellFoundedPart (Lpo prec)) →
      Term.func F.2 ts ∈ Relation.wellFoundedPart (Lpo prec)) F fun ⟨n, f⟩ ihF ts hts ↦
      Relation.tupleLex_induction_on_wellFoundedPart (r := Lpo prec)
        (P := fun us ↦ Term.func f us ∈ Relation.wellFoundedPart (Lpo prec))
        (fun us hus ihus ↦ Acc.intro _ fun s hs ↦ by
          induction s with
          | var x => exact hvar x
          | @func m g ss ihs =>
            cases hs with
            | subterm_eq i heq => exact heq ▸ hus i
            | subterm_lt i hlt => exact (hus i).inv hlt
            | prec_gt hprec hall => exact ihF ⟨m, g⟩ hprec ss (fun j ↦ ihs j (hall j))
            | lex i heq hi hall =>
              exact ihus ss (fun j ↦ ihs j (hall j)) (Relation.tupleLex_iff.mpr ⟨i, heq, hi⟩))
        ts hts
  refine WellFounded.intro fun t ↦ ?_
  induction t with | var x => exact hvar x | func f ts ih => exact hfunc ⟨_, f⟩ ts ih

/-- Well-foundedness of `prec` implies irreflexivity of `Lpo prec`. -/
theorem lpo_irrefl_of_wellFounded {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hwf : WellFounded prec) (t : L.Term V) : ¬ Lpo prec t t :=
  (wellFounded_lpo hwf).irrefl.irrefl t

/-- **Transitivity of LPO**: when the precedence `prec` is transitive, `Lpo prec` is transitive. -/
theorem lpo_trans {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    [IsTrans (Σ n, L.Functions n) prec]
    {s t u : L.Term V} (hst : Lpo prec s t) (htu : Lpo prec t u) : Lpo prec s u := by
  suffices ∀ N, ∀ s t u : L.Term V, termSize s + termSize t + termSize u = N →
      Lpo prec s t → Lpo prec t u → Lpo prec s u from this _ s t u rfl hst htu
  intro N
  refine Nat.strongRecOn (motive := fun N ↦ ∀ s t u : L.Term V,
    termSize s + termSize t + termSize u = N → Lpo prec s t → Lpo prec t u → Lpo prec s u)
    N fun N ih s t u hN hst htu ↦ ?_
  cases htu with
  | subterm_eq i heq => exact Lpo.subterm_lt i (heq ▸ hst)
  | @subterm_lt _ f us _ i hlt =>
    have hsz := termSize_lt_func f us i
    exact Lpo.subterm_lt i (ih _ (by omega) s t (us i) rfl hst hlt)
  | @prec_gt _ _ g f ts us hprec_tu hall_tu =>
    cases hst with
    | subterm_eq j heq => exact heq ▸ hall_tu j
    | subterm_lt j hlt =>
      have hsz := termSize_lt_func g ts j
      exact ih _ (by omega) s (ts j) (.func f us) rfl hlt (hall_tu j)
    | @prec_gt _ _ h _ ss _ hprec_st hall_st =>
      refine Lpo.prec_gt (IsTrans.trans _ _ _ hprec_st hprec_tu) fun j ↦ ?_
      have hsz := termSize_lt_func h ss j
      exact ih _ (by omega) (ss j) (.func g ts) (.func f us) rfl
        (hall_st j) (Lpo.prec_gt hprec_tu hall_tu)
    | @lex _ _ ss _ _ _ _ hall_st =>
      refine Lpo.prec_gt hprec_tu fun j ↦ ?_
      have hsz := termSize_lt_func g ss j
      exact ih _ (by omega) (ss j) (.func g ts) (.func f us) rfl
        (hall_st j) (Lpo.prec_gt hprec_tu hall_tu)
  | @lex _ f ts us i heq_tu hi_tu hall_tu =>
    cases hst with
    | subterm_eq j heq => exact heq ▸ hall_tu j
    | subterm_lt j hlt =>
      have hsz := termSize_lt_func f ts j
      exact ih _ (by omega) s (ts j) (.func f us) rfl hlt (hall_tu j)
    | @prec_gt _ _ h _ ss _ hprec_st hall_st =>
      refine Lpo.prec_gt hprec_st fun j ↦ ?_
      have hsz := termSize_lt_func h ss j
      exact ih _ (by omega) (ss j) (.func f ts) (.func f us) rfl
        (hall_st j) (Lpo.lex i heq_tu hi_tu hall_tu)
    | @lex _ _ ss _ i' heq_st hi_st hall_st =>
      have hall_su : ∀ j, Lpo prec (ss j) (.func f us) := fun j ↦ by
        have hsz := termSize_lt_func f ss j
        exact ih _ (by omega) (ss j) (.func f ts) (.func f us) rfl
          (hall_st j) (Lpo.lex i heq_tu hi_tu hall_tu)
      rcases lt_trichotomy i' i with hlt | rfl | hgt
      · refine Lpo.lex i' (fun j hj ↦ (heq_st j hj).trans (heq_tu j (lt_trans hj hlt))) ?_ hall_su
        rw [← heq_tu i' hlt]; exact hi_st
      · refine Lpo.lex i' (fun j hj ↦ (heq_st j hj).trans (heq_tu j hj)) ?_ hall_su
        have h1 := termSize_lt_func f ss i'; have h2 := termSize_lt_func f ts i'
        have h3 := termSize_lt_func f us i'
        exact ih _ (by omega) (ss i') (ts i') (us i') rfl hi_st hi_tu
      · refine Lpo.lex i (fun j hj ↦ (heq_st j (lt_trans hj hgt)).trans (heq_tu j hj)) ?_ hall_su
        rw [heq_st i hgt]; exact hi_tu

/-- Irreflexivity of `Lpo prec` for any strict-order (irreflexive and transitive) precedence. -/
theorem lpo_irrefl {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    [Std.Irrefl prec] [IsTrans (Σ n, L.Functions n) prec] (t : L.Term V) : ¬ Lpo prec t t := by
  induction t with
  | var x => exact not_lpo_var (prec := prec) (.var x) x
  | func f ts ih =>
    intro h
    cases h with
    | subterm_eq i heq =>
      have hlt := termSize_lt_func f ts i; rw [← heq] at hlt; exact Nat.lt_irrefl _ hlt
    | subterm_lt i hlt => exact ih i (lpo_trans (lpo_subterm f ts i) hlt)
    | prec_gt hprec _ => exact Std.Irrefl.irrefl _ hprec
    | lex i _ hi _ => exact ih i hi

/-- Monotonicity of `Lpo` in a single argument of a function symbol. -/
theorem lpo_func_update {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {n : ℕ} (f : L.Functions n) (i : Fin n) (args : Fin n → L.Term V) {s t : L.Term V}
    (hst : Lpo prec s t) :
    Lpo prec (.func f (Function.update args i s)) (.func f (Function.update args i t)) := by
  refine Lpo.lex i (fun j hj ↦ by simp [ne_of_lt hj]) (by simpa using hst) (fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj; exact Lpo.subterm_lt j (by simpa using hst)
  · exact Lpo.subterm_eq j (by simp [hj])

/-- **Context monotonicity of LPO**: plugging LPO-ordered terms into any one-hole context preserves
`Lpo prec`. -/
theorem lpo_context {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (C : TermContext L V) {s t : L.Term V} (hst : Lpo prec s t) :
    Lpo prec (C.fill s) (C.fill t) := by
  induction C with
  | hole => exact hst
  | func f i args _ ih => simp only [TermContext.fill_func]; exact lpo_func_update f i args ih

/-- **Substitution stability of LPO**: `Lpo prec` is closed under arbitrary substitutions. -/
theorem lpo_subst {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {W : Type z} (σ : V → L.Term W) {s t : L.Term V} (hst : Lpo prec s t) :
    Lpo prec (s.subst σ) (t.subst σ) := by
  induction hst with
  | subterm_eq i heq => exact Lpo.subterm_eq i (by simp [heq])
  | subterm_lt i _ ih => exact Lpo.subterm_lt i ih
  | prec_gt hprec _ ih => exact Lpo.prec_gt hprec ih
  | lex i heq _ _ ih_i ih_all =>
    exact Lpo.lex i (fun j hj ↦ congrArg (fun u ↦ u.subst σ) (heq j hj)) ih_i ih_all

/-- **RPO/LPO Termination Theorem**: if `prec` is well-founded and every rule `(l, r)` in `R`
satisfies `Lpo prec r l`, then `TermRewriteStep R` is strongly normalizing. -/
theorem isStrongNormalizing_termRewriteStep_of_lpo
    {prec : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hwf : WellFounded prec) {R : L.Term V → L.Term V → Prop}
    (horient : ∀ l r, R l r → Lpo prec r l) :
    IsStrongNormalizing (TermRewriteStep R) := by
  rw [isStrongNormalizing_iff]
  refine Subrelation.wf (r := Lpo prec) (fun h ↦ ?_) (wellFounded_lpo hwf)
  induction h with
  | root σ hR => exact lpo_subst σ (horient _ _ hR)
  | func f i args _ ih =>
    simpa only [Function.update_eq_self] using lpo_func_update f i args ih

end LexicographicPathOrder

/-! ## Section 6: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

open FirstOrder FirstOrder.Language

private inductive WitnessFunc : ℕ → Type
  | sym : Fin 3 → WitnessFunc 1

private def witnessLang : FirstOrder.Language.{0, 0} where
  Functions := WitnessFunc
  Relations _ := Empty

private def wfApp (k : Fin 3) (t : witnessLang.Term ℕ) : witnessLang.Term ℕ :=
  .func (l := 1) (WitnessFunc.sym k) (fun _ ↦ t)

private def witnessPrec :
    (Σ n, witnessLang.Functions n) → (Σ n, witnessLang.Functions n) → Prop
  | ⟨1, .sym a⟩, ⟨1, .sym b⟩ => a < b

private theorem wellFounded_witnessPrec : WellFounded witnessPrec := by
  let rank : (Σ n, witnessLang.Functions n) → ℕ
    | ⟨1, .sym a⟩ => a.val
  have hsub : Subrelation witnessPrec (InvImage (· < ·) rank) := by
    intro p q h; rcases p with ⟨_, ⟨a⟩⟩; rcases q with ⟨_, ⟨b⟩⟩; exact h
  exact Subrelation.wf hsub (InvImage.wf rank wellFounded_lt)

private theorem witness_lpo_subterm (k : Fin 3) (t : witnessLang.Term ℕ) :
    Lpo witnessPrec t (wfApp k t) := Lpo.subterm_eq (0 : Fin 1) rfl

private theorem witness_lpo_prec {a b : Fin 3} (hab : a < b) (t : witnessLang.Term ℕ) :
    Lpo witnessPrec (wfApp a t) (wfApp b t) :=
  Lpo.prec_gt (m := 1) (n := 1) hab fun _ ↦ witness_lpo_subterm b t

private theorem witness_lpo_comm (t : witnessLang.Term ℕ) :
    Lpo witnessPrec (wfApp 0 (wfApp 1 t)) (wfApp 1 (wfApp 0 t)) :=
  Lpo.prec_gt (m := 1) (n := 1) (by decide : (0 : Fin 3) < 1) fun _ ↦
    Lpo.lex (0 : Fin 1) (fun _ hj ↦ absurd hj (by omega))
      (witness_lpo_subterm 0 t) fun _ ↦ Lpo.subterm_lt (0 : Fin 1) (witness_lpo_subterm 0 t)

private theorem wfApp_subst (k : Fin 3) (t : witnessLang.Term ℕ) (σ : ℕ → witnessLang.Term ℕ) :
    (wfApp k t).subst σ = wfApp k (t.subst σ) := rfl

private theorem wfApp_relabel (k : Fin 3) (t : witnessLang.Term ℕ) (g : ℕ → ℕ) :
    (wfApp k t).relabel g = wfApp k (t.relabel g) := rfl

private theorem wfApp_inj {a b : Fin 3} {s t : witnessLang.Term ℕ}
    (h : wfApp a s = wfApp b t) : a = b ∧ s = t := by
  dsimp only [wfApp] at h; injection h with _ h1 h2; cases h1; exact ⟨rfl, congrFun h2 0⟩

private theorem wfApp_eq_func_fill {a k : Fin 3} {s : witnessLang.Term ℕ}
    {i : Fin 1} {args : Fin 1 → witnessLang.Term ℕ} {ctx : TermContext witnessLang ℕ}
    {p : witnessLang.Term ℕ}
    (h : wfApp a s = (TermContext.func (WitnessFunc.sym k) i args ctx).fill p) :
    a = k ∧ s = ctx.fill p := by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  dsimp only [wfApp, TermContext.fill_func] at h; injection h with _ h1 h2; cases h1
  exact ⟨rfl, by simpa using congrFun h2 0⟩

/-- Non-vacuity witness for unification: distinct first-order terms with a nontrivial MGU. -/
theorem exists_nontrivial_mgu :
    ∃ (L : FirstOrder.Language.{0, 0}) (s t : L.Term ℕ) (μ : ℕ → L.Term ℕ),
      s ≠ t ∧ IsMGU [(s, t)] μ ∧ μ 0 ≠ .var 0 := by
  let s : witnessLang.Term ℕ := wfApp 0 (.var 0)
  let t : witnessLang.Term ℕ := wfApp 0 (wfApp 1 (.var 1))
  have hunif : ∃ σ : ℕ → witnessLang.Term ℕ, s.subst σ = t.subst σ :=
    ⟨fun x ↦ if x = 0 then wfApp 1 (.var 1) else .var x, by simp [s, t, wfApp_subst]⟩
  rcases exists_mgu_pair_of_unifiable hunif with ⟨μ, hμ⟩
  refine ⟨witnessLang, s, t, μ, (fun heq ↦ by cases (wfApp_inj heq).2), hμ, fun hμ0 ↦ ?_⟩
  have h := hμ.1 (s, t) (List.mem_cons_self ..)
  simp only [s, t, wfApp_subst, Term.subst] at h
  have h2 := (wfApp_inj h).2; rw [hμ0] at h2; cases h2

/-- Concrete LPO + Knuth–Bendix convergence witness: the commuting unary system
`f₁(f₀(x)) → f₀(f₁(x))` is oriented by `Lpo`, has all critical pairs joinable, and is therefore
strongly normalizing and confluent. -/
theorem exists_lpo_terminating_confluent_trs :
    ∃ (L : FirstOrder.Language.{0, 0}) (R : L.Term ℕ → L.Term ℕ → Prop),
      (∃ s t, TermRewriteStep R s t) ∧
      IsStrongNormalizing (TermRewriteStep R) ∧
      AllFirstOrderCriticalPairsJoinable R ∧
      IsConfluent (TermRewriteStep R) := by
  let R : witnessLang.Term ℕ → witnessLang.Term ℕ → Prop :=
    fun l r ↦ l = wfApp 1 (wfApp 0 (.var 0)) ∧ r = wfApp 0 (wfApp 1 (.var 0))
  have hsn : IsStrongNormalizing (TermRewriteStep R) :=
    isStrongNormalizing_termRewriteStep_of_lpo wellFounded_witnessPrec fun _ _ ⟨hl, hr⟩ ↦
      hl ▸ hr ▸ witness_lpo_comm (.var 0)
  have hcp : AllFirstOrderCriticalPairsJoinable R := by
    intro u v hcrit
    rcases hcrit with
      ⟨_, _, _, _, p, C, π, μ, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hl₁, hnv, _, hμ, rfl, rfl⟩
    have hpμ : p.subst μ = wfApp 1 (wfApp 0 (μ (π 0))) := by
      have h := hμ.1 (p, (wfApp 1 (wfApp 0 (.var 0))).relabel π) (List.mem_cons_self ..)
      simpa only [wfApp_relabel, Term.relabel, wfApp_subst, Term.subst] using h
    cases C with
    | hole =>
      simp only [TermContext.fill_hole] at hl₁; subst hl₁
      simp only [wfApp_subst, Term.subst] at hpμ
      have h0 : μ 0 = μ (π 0) := (wfApp_inj (wfApp_inj hpμ).2).2
      have huv : (wfApp 0 (wfApp 1 (.var 0))).subst μ =
          (TermContext.hole.subst μ).fill (((wfApp 0 (wfApp 1 (.var 0))).relabel π).subst μ) := by
        simp only [TermContext.subst_hole, TermContext.fill_hole, wfApp_relabel, Term.relabel,
          wfApp_subst, Term.subst, h0]
      rw [huv]; exact Joinable.refl _ _
    | @func _ f i args ctx =>
      cases f with
      | sym k =>
        have h1 : wfApp 0 (.var 0) = ctx.fill p := (wfApp_eq_func_fill hl₁).2
        cases ctx with
        | hole =>
          simp only [TermContext.fill_hole] at h1
          rw [← h1, wfApp_subst] at hpμ
          exact absurd (wfApp_inj hpμ).1 (by decide)
        | @func _ f' i' args' ctx' =>
          cases f' with
          | sym k' =>
            have hvar : Term.var (L := witnessLang) 0 = ctx'.fill p := (wfApp_eq_func_fill h1).2
            cases ctx' with
            | hole => exact absurd ⟨0, hvar.symm⟩ hnv
            | func _ _ _ _ => cases hvar
  exact ⟨witnessLang, R,
    ⟨wfApp 1 (wfApp 0 (.var 0)), wfApp 0 (wfApp 1 (.var 0)),
      by simpa [Term.subst_var] using TermRewriteStep.root Term.var ⟨rfl, rfl⟩⟩,
    hsn, hcp, (knuthBendix_confluent_iff_criticalPairs_of_sn hsn).mpr hcp⟩

private def hasSymOne : witnessLang.Term ℕ → Prop
  | .var _ => False
  | .func (.sym k) ts => k = 1 ∨ hasSymOne (ts 0)

private theorem not_step_of_not_hasSymOne
    {R : witnessLang.Term ℕ → witnessLang.Term ℕ → Prop}
    (hR : ∀ l r, R l r → ∀ σ, hasSymOne (l.subst σ))
    {s t : witnessLang.Term ℕ} (hs : ¬ hasSymOne s) (hstep : TermRewriteStep R s t) : False := by
  induction hstep with
  | root σ h => exact hs (hR _ _ h σ)
  | @func _ f i _ _ _ ih =>
    cases f with
    | sym _ => have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact ih fun h1 ↦ hs (Or.inr h1)

/-- Sharpness witness for Huet–Knuth–Bendix: an LPO-terminating first-order TRS with an explicit
non-joinable critical pair, proving `¬ IsLocallyConfluent`. -/
theorem exists_lpo_terminating_not_locallyConfluent_trs :
    ∃ (L : FirstOrder.Language.{0, 0}) (R : L.Term ℕ → L.Term ℕ → Prop),
      IsStrongNormalizing (TermRewriteStep R) ∧
      (∃ u v, IsFirstOrderCriticalPair R u v ∧ ¬ Joinable (TermRewriteStep R) u v) ∧
      ¬ IsLocallyConfluent (TermRewriteStep R) := by
  let R : witnessLang.Term ℕ → witnessLang.Term ℕ → Prop := fun l r ↦
    (l = wfApp 2 (wfApp 1 (.var 0)) ∧ r = wfApp 2 (.var 0)) ∨
    (l = wfApp 1 (.var 0) ∧ r = wfApp 0 (.var 0))
  have hsn : IsStrongNormalizing (TermRewriteStep R) := by
    refine isStrongNormalizing_termRewriteStep_of_lpo wellFounded_witnessPrec ?_
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Lpo.lex (0 : Fin 1) (fun _ hj ↦ absurd hj (by omega))
        (witness_lpo_subterm 1 (.var 0)) fun _ ↦
          Lpo.subterm_lt (0 : Fin 1) (witness_lpo_subterm 1 (.var 0))
    · exact witness_lpo_prec (by decide : (0 : Fin 3) < 1) (.var 0)
  have hR_one : ∀ l r, R l r → ∀ σ, hasSymOne (l.subst σ) := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) _
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  let u : witnessLang.Term ℕ := wfApp 2 (.var 0)
  let v : witnessLang.Term ℕ := wfApp 2 (wfApp 0 (.var 0))
  have hnf_u : IsNormalForm (TermRewriteStep R) u := fun _ ht ↦
    not_step_of_not_hasSymOne hR_one (by simp [u, wfApp, hasSymOne]) ht
  have hnf_v : IsNormalForm (TermRewriteStep R) v := fun _ ht ↦
    not_step_of_not_hasSymOne hR_one (by simp [v, wfApp, hasSymOne]) ht
  have hnjoin : ¬ Joinable (TermRewriteStep R) u v := fun hj ↦ by
    have h := (wfApp_inj (Relation.eq_of_joinable_of_isNormalForm hj hnf_u hnf_v)).2; cases h
  let C : TermContext witnessLang ℕ :=
    .func (n := 1) (WitnessFunc.sym 2) 0 (fun _ ↦ wfApp 1 (.var 0)) .hole
  let π : Equiv.Perm ℕ := Equiv.swap 0 1
  let μ : ℕ → witnessLang.Term ℕ := fun x ↦ if x = 1 then .var 0 else .var x
  have hμ : IsMGU [(wfApp 1 (.var 0), (wfApp 1 (.var 0)).relabel π)] μ := by
    refine ⟨fun q hq ↦ ?_, fun σ hσ x ↦ ?_⟩
    · rcases List.mem_singleton.mp hq with rfl
      simp [wfApp_relabel, wfApp_subst, Term.relabel, Term.subst, π, μ]
    · have h01 : σ 0 = σ 1 := by
        have h := hσ _ (List.mem_cons_self ..)
        simp only [wfApp_relabel, wfApp_subst, Term.relabel, Term.subst, π,
          Equiv.swap_apply_left] at h
        exact (wfApp_inj h).2
      by_cases hx : x = 1
      · subst hx; simp [μ, h01]
      · simp [μ, hx]
  have hdisj : Disjoint
      (varFinset (wfApp 2 (wfApp 1 (.var 0))) ∪ varFinset (wfApp 2 (.var 0)))
      (varFinset ((wfApp 1 (.var 0)).relabel π) ∪ varFinset ((wfApp 0 (.var 0)).relabel π)) := by
    simp [wfApp, varFinset, π]
  have hcrit : IsFirstOrderCriticalPair R u v := by
    refine ⟨wfApp 2 (wfApp 1 (.var 0)), wfApp 2 (.var 0), wfApp 1 (.var 0), wfApp 0 (.var 0),
      wfApp 1 (.var 0), C, π, μ, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_,
      not_isVarTerm_func _ _, hdisj, hμ, by simp [u, wfApp_subst, Term.subst, μ], ?_⟩
    · dsimp only [C, TermContext.fill_func, TermContext.fill_hole, wfApp]
      congr 1; funext j; rw [Subsingleton.elim j 0]; simp
    · dsimp only [v, C, TermContext.subst_func, TermContext.subst_hole, TermContext.fill_func,
        TermContext.fill_hole, wfApp]
      simp only [Term.relabel, Term.subst, π, Equiv.swap_apply_left, μ, ↓reduceIte]
      congr 1; funext j; rw [Subsingleton.elim j 0]; simp
  exact ⟨witnessLang, R, hsn, ⟨u, v, hcrit, hnjoin⟩, fun hloc ↦
    hnjoin (firstOrderCriticalPairs_joinable_iff_local.mpr hloc u v hcrit)⟩

end ConcreteWitnesses

end Computability.RewritingLambda
