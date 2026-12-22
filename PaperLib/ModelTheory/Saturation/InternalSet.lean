module

public import PaperLib.ModelTheory.Saturation.SaturatedUltrapower
public import Mathlib.Order.Filter.Cofinite

import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Nonstandard Internal Application, Internal Sets, Overspill, and Hyperfinite Sets

Building on `Filter.Germ` and `Ultrafilter.starSet`, this module develops ultraproduct nonstandard
extensions in `Filter.Germ` and `Ultrafilter`: finite-product and finite-sum preservation on
constant germs, internal function application (`Ultrafilter.internalApp`), the Boolean algebra of
internal subsets (`Ultrafilter.InternalSet`) and internal membership (`Ultrafilter.InternalMem`)
bridged to `Ultrafilter.starSet`, internal vs. strictly external subsets
(`Ultrafilter.IsInternalSubset`, `Ultrafilter.IsExternalSubset`), coordinatewise existential Łoś
transfer and overspill on ^*\mathbb{N}$, and hyperfinite sets (`Ultrafilter.HyperfiniteSet`,
`Ultrafilter.IsHyperfiniteInternalSet`) together with internal cardinality, internal sums, and
internal infima over meet-semilattices (`Ultrafilter.HyperfiniteSet.inf'`).

## Main declarations

- `Filter.Germ.const_prod`, `Filter.Germ.const_sum`, `Ultrafilter.internalApp`:
  finite-product and finite-sum preservation on constant germs and internal function application.
- `Ultrafilter.InternalSet`, `Ultrafilter.InternalMem`, `Ultrafilter.InternalSet.toSet`,
  `Ultrafilter.InternalSet.toSet_const`, `Ultrafilter.IsInternalSubset`,
  `Ultrafilter.IsExternalSubset`: internal subsets, internal membership, external view bridged to
  `Ultrafilter.starSet`, and strict externality.
- `Ultrafilter.eventually_exists_iff_exists_liftRel`,
  `Ultrafilter.exists_internalMem_notMem_range_const`,
  `Ultrafilter.isExternalSubset_range_const_of_le_cofinite`: coordinatewise existential Łoś
  transfer, overspill over cofinite ultrafilters on $\mathbb{N}$, and strict externality of the
  standard natural numbers.
- `Ultrafilter.HyperfiniteSet`, `Ultrafilter.HyperfiniteSet.toInternalSet`,
  `Ultrafilter.HyperfiniteSet.card`, `Ultrafilter.HyperfiniteSet.sum`,
  `Ultrafilter.HyperfiniteSet.Nonempty`, `Ultrafilter.IsHyperfiniteInternalSet`,
  `Ultrafilter.HyperfiniteSet.inf'`: hyperfinite sets as `Finset` germs, internal bijection
  characterization, internal sums, internal infima over meet-semilattices, and non-hyperfiniteness
  of ^*\mathbb{N}$.
-/

@[expose] public section

section StarExtension

namespace Filter.Germ

/-- Coercion of standard elements to constant germs over any filter preserves finite products. -/
@[to_additive
/-- Coercion of standard elements to constant germs over any filter preserves finite sums. -/]
theorem const_prod {I : Type*} {l : Filter I} {M : Type*} [CommMonoid M] {κ : Type*}
    (s : Finset κ) (f : κ → M) :
    ((∏ k ∈ s, f k : M) : Germ l M) = ∏ k ∈ s, (f k : Germ l M) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hnotmem ih =>
    rw [Finset.prod_insert hnotmem, Finset.prod_insert hnotmem, ← ih]
    rfl

end Filter.Germ

namespace Ultrafilter

open Filter

universe u v w

variable {I : Type u} (U : Ultrafilter I) {α : Type v} {β : Type w}

/-- Internal application of an internal function $F \in (\alpha \to \beta)^I / \mathcal{U}$ to a
nonstandard element $x \in \alpha^I / \mathcal{U}$. -/
def internalApp (F : Germ U.toFilter (α → β)) (x : Germ U.toFilter α) :
    Germ U.toFilter β := Germ.map₂ (fun f a ↦ f a) F x

/-- Definitional equality for `Ultrafilter.internalApp`. -/
lemma internalApp_def (F : Germ U.toFilter (α → β)) (x : Germ U.toFilter α) :
    internalApp U F x = Germ.map₂ (fun f a ↦ f a) F x := rfl

/-- Internal application on coerced function representatives acts coordinatewise. -/
@[simp, grind =] theorem internalApp_coe (f : I → α → β) (a : I → α) :
    internalApp U (f : Germ U.toFilter (α → β)) (a : Germ U.toFilter α) =
      ((fun i ↦ f i (a i)) : Germ U.toFilter β) := rfl

/-- Applying a constant standard function internally to a germ equals `Filter.Germ.map`. -/
@[simp, grind =] theorem internalApp_const_left (f : α → β) (x : Germ U.toFilter α) :
    internalApp U (f : Germ U.toFilter (α → β)) x = x.map f :=
  Germ.inductionOn x fun _ ↦ rfl

/-- Applying a constant standard function internally to a constant standard argument yields the
constant germ of the evaluated result. -/
theorem internalApp_const (f : α → β) (x : α) :
    internalApp U (f : Germ U.toFilter (α → β)) (x : Germ U.toFilter α) =
      (f x : Germ U.toFilter β) := rfl

end Ultrafilter

end StarExtension

section InternalExternalSets

namespace Ultrafilter

open Filter

universe u v

/- `InternalSet U α` is `Filter.Germ U.toFilter (Set α)` where `I : Type u` and
`Set α : Type v`, so it inhabits the coupled universe `Type (max u v)`. -/
variable {I : Type u} (U : Ultrafilter I)

/-- An internal subset of $\alpha^I / \mathcal{U}$, defined as an element of the power-set
ultraproduct `Filter.Germ` of `Set`. -/
abbrev InternalSet (α : Type v) : Type (max u v) := Germ U.toFilter (Set α)

variable {α : Type v}

/-- Internal membership $x \in_{\mathrm{int}} A$ of a nonstandard element
$x \in \alpha^I / \mathcal{U}$ in an internal set $A \in \mathcal{P}(\alpha)^I / \mathcal{U}$,
defined by lifting set membership along the ultrafilter $\mathcal{U}$. -/
def InternalMem (x : Germ U.toFilter α) (A : InternalSet U α) : Prop :=
  Germ.LiftRel (· ∈ ·) x A

/-- The external subset of $\alpha^I / \mathcal{U}$ consisting of all internal members of an
internal set $A$. -/
def InternalSet.toSet (A : InternalSet U α) : Set (Germ U.toFilter α) := {x | InternalMem U x A}

/-- Definitional equality for `Ultrafilter.InternalSet.toSet`. -/
lemma InternalSet.toSet_def (A : InternalSet U α) :
    InternalSet.toSet U A = {x | InternalMem U x A} := rfl

/-- A subset $E \subseteq \alpha^I / \mathcal{U}$ is internal if it coincides with the external
view `Ultrafilter.InternalSet.toSet` of some internal set $A$. -/
def IsInternalSubset (E : Set (Germ U.toFilter α)) : Prop :=
  ∃ A : InternalSet U α, E = InternalSet.toSet U A

/-- A subset $E \subseteq \alpha^I / \mathcal{U}$ is strictly external if it does not arise as the
external view of any internal set in `Ultrafilter.InternalSet`. -/
def IsExternalSubset (E : Set (Germ U.toFilter α)) : Prop := ¬ IsInternalSubset U E

variable {U}

/-- Unfolding characterization of `Ultrafilter.InternalMem`. -/
@[simp, grind =] theorem internalMem_iff {x : Germ U.toFilter α} {A : InternalSet U α} :
    InternalMem U x A ↔ Germ.LiftRel (· ∈ ·) x A := Iff.rfl

/-- Characterization of internal membership on coerced function representatives. -/
@[grind =] theorem internalMem_coe {f : I → α} {S : I → Set α} :
    InternalMem U (f : Germ U.toFilter α) (S : InternalSet U α) ↔
      ∀ᶠ i in U.toFilter, f i ∈ S i := Iff.rfl

/-- Transfer for set membership on constant germs: ^*x \in_{\mathrm{int}} {}^*S \iff x \in S$. -/
@[grind =] theorem const_internalMem_const_iff {x : α} {S : Set α} :
    InternalMem U (x : Germ U.toFilter α) (S : InternalSet U α) ↔ x ∈ S :=
  Germ.liftRel_const_iff

/-- Unfolding characterization of membership in `Ultrafilter.InternalSet.toSet`. -/
@[simp, grind =] theorem InternalSet.mem_toSet_iff {A : InternalSet U α} {x : Germ U.toFilter α} :
    x ∈ InternalSet.toSet U A ↔ InternalMem U x A := Iff.rfl

variable (U) in
/-- The external view of a constant internal set ^*S$ coincides with `Ultrafilter.starSet`
applied to $S$. -/
@[simp, grind =] theorem InternalSet.toSet_const (S : Set α) :
    InternalSet.toSet U (S : InternalSet U α) = U.starSet S := by
  ext x
  refine Germ.inductionOn x fun f ↦ ?_
  rw [InternalSet.mem_toSet_iff, U.coe_mem_starSet]
  exact internalMem_coe (U := U) (f := f) (S := fun _ ↦ S)

/-- Unfolding characterization of `Ultrafilter.IsInternalSubset`. -/
@[grind =] theorem isInternalSubset_iff {E : Set (Germ U.toFilter α)} :
    IsInternalSubset U E ↔ ∃ A : InternalSet U α, E = InternalSet.toSet U A := Iff.rfl

/-- Unfolding characterization of `Ultrafilter.IsExternalSubset`. -/
@[simp, grind =] theorem isExternalSubset_iff {E : Set (Germ U.toFilter α)} :
    IsExternalSubset U E ↔ ¬ IsInternalSubset U E := Iff.rfl

/-- Two internal sets are equal if and only if they have the same internal elements. -/
@[ext] theorem InternalSet.ext {A B : InternalSet U α}
    (h : ∀ x : Germ U.toFilter α, InternalMem U x A ↔ InternalMem U x B) : A = B := by
  revert h
  refine Germ.inductionOn₂ A B fun S T h ↦ Germ.coe_eq.mpr ?_
  by_contra hne
  rw [EventuallyEq, ← Ultrafilter.eventually_not] at hne
  have hdiff : ∀ᶠ i in U.toFilter, ∃ x : α, (x ∈ S i ∧ x ∉ T i) ∨ (x ∈ T i ∧ x ∉ S i) := by
    refine hne.mono fun i hi ↦ ?_
    by_contra! hall
    apply hi
    ext x
    exact ⟨(hall x).1, (hall x).2⟩
  rcases hdiff.exists with ⟨_, x₀, _⟩
  have hex : ∀ i, ∃ x : α,
      (∃ y : α, (y ∈ S i ∧ y ∉ T i) ∨ (y ∈ T i ∧ y ∉ S i)) →
        (x ∈ S i ∧ x ∉ T i) ∨ (x ∈ T i ∧ x ∉ S i) := fun i ↦ by
    by_cases hi : ∃ y : α, (y ∈ S i ∧ y ∉ T i) ∨ (y ∈ T i ∧ y ∉ S i)
    · rcases hi with ⟨x, hx⟩
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨x₀, fun h' ↦ (hi h').elim⟩
  choose f hf using hex
  have hiff := h (f : Germ U.toFilter α)
  rw [internalMem_coe, internalMem_coe] at hiff
  have h1 : ∀ᶠ i in U.toFilter, (f i ∈ S i ∧ f i ∉ T i) ∨ (f i ∈ T i ∧ f i ∉ S i) :=
    hdiff.mono fun i hi ↦ hf i hi
  rcases Ultrafilter.eventually_or.mp h1 with hST | hTS
  · exact Ultrafilter.eventually_not.mp (hST.mono fun _ hi ↦ hi.2)
      (hiff.mp (hST.mono fun _ hi ↦ hi.1))
  · exact Ultrafilter.eventually_not.mp (hTS.mono fun _ hi ↦ hi.2)
      (hiff.mpr (hTS.mono fun _ hi ↦ hi.1))

/-- No element belongs internally to the empty internal set $\bot$. -/
theorem not_internalMem_bot (x : Germ U.toFilter α) :
    ¬ InternalMem U x (⊥ : InternalSet U α) :=
  Germ.inductionOn x fun _ h ↦ Ultrafilter.empty_notMem h

/-- Every element belongs internally to the universal internal set $\top$. -/
theorem internalMem_top (x : Germ U.toFilter α) :
    InternalMem U x (⊤ : InternalSet U α) :=
  Germ.inductionOn x fun _ ↦ Eventually.of_forall fun _ ↦ Set.mem_univ _

/-- Internal membership in the union $A \sqcup B$ of two internal sets holds if and only if the
element belongs internally to $A$ or to $B$. -/
theorem internalMem_sup_iff {x : Germ U.toFilter α} {A B : InternalSet U α} :
    InternalMem U x (A ⊔ B) ↔ InternalMem U x A ∨ InternalMem U x B :=
  Germ.inductionOn₃ x A B fun _ _ _ ↦ Ultrafilter.eventually_or

/-- Internal membership in the intersection $A \sqcap B$ of two internal sets holds if and only if
the element belongs internally to both $A$ and $B$. -/
theorem internalMem_inf_iff {x : Germ U.toFilter α} {A B : InternalSet U α} :
    InternalMem U x (A ⊓ B) ↔ InternalMem U x A ∧ InternalMem U x B :=
  Germ.inductionOn₃ x A B fun _ _ _ ↦ Filter.eventually_and

/-- The lattice order $A \le B$ on internal sets holds if and only if every internal element of $A$
is an internal element of $B$. -/
theorem le_iff_forall_internalMem {A B : InternalSet U α} :
    A ≤ B ↔ ∀ x : Germ U.toFilter α, InternalMem U x A → InternalMem U x B := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · revert h hx
    exact Germ.inductionOn₃ x A B fun _ _ _ hST hf ↦ (hf.and hST).mono fun _ ⟨hfi, hi⟩ ↦ hi hfi
  · exact inf_eq_left.mp (InternalSet.ext fun x ↦
      internalMem_inf_iff.trans (and_iff_left_of_imp (h x)))

/-- A constant internal set ^*S$ has an internal member if and only if $S$ is nonempty. -/
theorem exists_internalMem_const_iff {S : Set α} :
    (∃ x : Germ U.toFilter α, InternalMem U x (S : InternalSet U α)) ↔ S.Nonempty := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨a, const_internalMem_const_iff.mpr ha⟩⟩
  revert hx
  refine Germ.inductionOn x fun f hf ↦ ?_
  rcases hf.exists with ⟨i, hi⟩
  exact ⟨f i, hi⟩

/-- The constant internal extension of $\{a\}$ contains $x$ internally if and only if
$x = {}^*a$. -/
theorem internalMem_const_singleton_iff {x : Germ U.toFilter α} {a : α} :
    InternalMem U x (({a} : Set α) : InternalSet U α) ↔ x = (a : Germ U.toFilter α) :=
  Germ.inductionOn x fun _ ↦ Germ.coe_eq.symm

/-- The diagonal image of $S \subseteq \alpha$ is contained in the external view of the constant
internal set ^*S$. -/
theorem image_const_subset_toSet_const (S : Set α) :
    (fun a : α ↦ (a : Germ U.toFilter α)) '' S ⊆
      InternalSet.toSet U (S : InternalSet U α) := by
  rw [InternalSet.toSet_const]
  exact U.image_const_subset_starSet S

/-- The external view of any internal set is an internal subset of $\alpha^I / \mathcal{U}$. -/
theorem InternalSet.isInternalSubset_toSet (A : InternalSet U α) :
    IsInternalSubset U (InternalSet.toSet U A) := ⟨A, rfl⟩

/-- The external view of any internal set is not strictly external. -/
theorem not_isExternalSubset_toSet (A : InternalSet U α) :
    ¬ IsExternalSubset U (InternalSet.toSet U A) :=
  fun h ↦ h (InternalSet.isInternalSubset_toSet A)

/-- Pointwise Łoś transfer for existential quantification along an ultrafilter. -/
theorem eventually_exists_iff_exists_liftRel {R : I → α → Prop} :
    (∀ᶠ i in U.toFilter, ∃ a : α, R i a) ↔
      ∃ x : Germ U.toFilter α, Germ.LiftRel (fun r a ↦ r a) (Germ.ofFun R) x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · rcases h.exists with ⟨_, a₀, _⟩
    have hex : ∀ i, ∃ a : α, (∃ b : α, R i b) → R i a := fun i ↦ by
      by_cases hi : ∃ b : α, R i b
      · rcases hi with ⟨a, ha⟩
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨a₀, fun h' ↦ (hi h').elim⟩
    choose f hf using hex
    exact ⟨Germ.ofFun f, h.mono fun i hi ↦ hf i hi⟩
  · revert hx
    exact Germ.inductionOn x fun f hf ↦ hf.mono fun i hi ↦ ⟨f i, hi⟩

variable (U α) [Nontrivial α] in
/-- On any nontrivial carrier $\alpha$, the distinct internal sets $\bot \ne \top$ satisfy
$\bot \le \top$. -/
theorem exists_ne_and_le :
    ∃ (A B : InternalSet U α) (_ : A ≠ B), A ≤ B := by
  obtain ⟨a, _, _⟩ := exists_pair_ne α
  refine ⟨⊥, ⊤, fun h ↦ ?_, bot_le⟩
  have hmem := internalMem_top (U := U) (a : Germ U.toFilter α)
  rw [← h] at hmem
  exact not_internalMem_bot (a : Germ U.toFilter α) hmem

/-- Non-vacuity witness for `Ultrafilter.InternalMem` on a nontrivial carrier. -/
theorem exists_nontrivial_internalMem :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (x : Germ U₀.toFilter β) (A : InternalSet U₀ β), InternalMem U₀ x A :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ,
    ((0 : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ), ⊤, internalMem_top _⟩

/-- Non-tautology witness for `Ultrafilter.InternalMem` on a nontrivial carrier. -/
theorem exists_nontrivial_not_internalMem :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (x : Germ U₀.toFilter β) (A : InternalSet U₀ β), ¬ InternalMem U₀ x A :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ,
    ((0 : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ), ⊥, not_internalMem_bot _⟩

/-- Non-tautology witness for $\le$ on `Ultrafilter.InternalSet` over a nontrivial type. -/
theorem exists_nontrivial_not_internalSet_le :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (A B : InternalSet U₀ β), ¬ A ≤ B :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, ⊤, ⊥, fun h ↦
    not_internalMem_bot ((0 : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ)
      (le_iff_forall_internalMem.mp h _ (internalMem_top _))⟩

/-- Non-vacuity witness for `Ultrafilter.IsInternalSubset` on a nontrivial carrier. -/
theorem exists_nontrivial_isInternalSubset :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (E : Set (Germ U₀.toFilter β)) (_ : E.Nonempty), IsInternalSubset U₀ E :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, InternalSet.toSet (hyperfilter ℕ) ⊤,
    ⟨((0 : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ),
      InternalSet.mem_toSet_iff.mpr (internalMem_top (U := hyperfilter ℕ) _)⟩,
    InternalSet.isInternalSubset_toSet ⊤⟩

/-- Non-tautology witness for `Ultrafilter.IsExternalSubset` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isExternalSubset :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (E : Set (Germ U₀.toFilter β)) (_ : E.Nonempty), ¬ IsExternalSubset U₀ E :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, InternalSet.toSet (hyperfilter ℕ) ⊤,
    ⟨((0 : ℕ) : Germ (hyperfilter ℕ : Filter ℕ) ℕ),
      InternalSet.mem_toSet_iff.mpr (internalMem_top (U := hyperfilter ℕ) _)⟩,
    not_isExternalSubset_toSet ⊤⟩

end Ultrafilter

end InternalExternalSets

section Overspill

namespace Ultrafilter

open Filter

/-- Overspill principle on ^*\mathbb{N}$ over any ultrafilter $\mathcal{U}$ extending
`Filter.cofinite`: any internal set containing all constant standard natural numbers ^*n$ also
contains a nonstandard natural number outside the standard diagonal range. -/
theorem exists_internalMem_notMem_range_const {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) (A : InternalSet U ℕ)
    (hA : ∀ n : ℕ, InternalMem U (n : Germ U.toFilter ℕ) A) :
    ∃ (x : Germ U.toFilter ℕ) (_ : InternalMem U x A),
      x ∉ Set.range (fun n : ℕ ↦ (n : Germ U.toFilter ℕ)) := by
  classical
  refine Germ.inductionOn A (fun S hS ↦ ?_) hA
  let F : ℕ → Finset ℕ := fun i ↦ (Finset.range (i + 1)).filter (· ∈ S i)
  let f : ℕ → ℕ := fun i ↦ if h : (F i).Nonempty then (F i).max' h else 0
  have hf_eq : ∀ i (hne : (F i).Nonempty), f i = (F i).max' hne := fun _ hne ↦ dite_eq_left hne
  have hU' : U.toFilter ≤ atTop := Nat.cofinite_eq_atTop ▸ hU
  have hmem_F : ∀ n : ℕ, ∀ᶠ i in U.toFilter, n ∈ F i := fun n ↦
    ((Eventually.filter_mono hU' (eventually_atTop.mpr ⟨n, fun _ h ↦ h⟩)).and
      (hS n)).mono fun i ⟨hni, hSi⟩ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hni), hSi⟩
  refine ⟨Germ.ofFun f, (hmem_F 0).mono fun i hi ↦ ?_, ?_⟩
  · have hne : (F i).Nonempty := ⟨0, hi⟩
    exact (Finset.mem_filter.mp (hf_eq i hne ▸ Finset.max'_mem (F i) hne)).2
  · rintro ⟨n, hn⟩
    have heq : (fun _ : ℕ ↦ n) =ᶠ[↑U] f := Germ.coe_eq.mp hn
    have hgt : ∀ᶠ i in U.toFilter, n < f i := (hmem_F (n + 1)).mono fun i hi ↦ by
      rw [hf_eq i ⟨n + 1, hi⟩]
      exact Nat.lt_of_succ_le (Finset.le_max' (F i) (n + 1) hi)
    exact Ultrafilter.empty_notMem ((heq.and hgt).mono fun _ ⟨hi_eq, hi_gt⟩ ↦ hi_gt.ne hi_eq)

/-- Over any ultrafilter $\mathcal{U}$ on $\mathbb{N}$ extending `Filter.cofinite`, the diagonal
range of standard natural numbers is not an internal subset of ^*\mathbb{N}$. -/
theorem not_isInternalSubset_range_const_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) :
    ¬ IsInternalSubset U (Set.range (fun n : ℕ ↦ (n : Germ U.toFilter ℕ))) := by
  rintro ⟨A, hA⟩
  have hS : ∀ n : ℕ, InternalMem U (n : Germ U.toFilter ℕ) A :=
    fun n ↦ InternalSet.mem_toSet_iff.mp (hA ▸ ⟨n, rfl⟩)
  rcases exists_internalMem_notMem_range_const hU A hS with ⟨x, hxA, hx_not⟩
  exact hx_not (hA.symm ▸ hxA)

/-- Over any ultrafilter $\mathcal{U}$ on $\mathbb{N}$ extending `Filter.cofinite`, the diagonal
range of standard natural numbers is a strictly external subset of ^*\mathbb{N}$. -/
theorem isExternalSubset_range_const_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : U.toFilter ≤ Filter.cofinite) :
    IsExternalSubset U (Set.range (fun n : ℕ ↦ (n : Germ U.toFilter ℕ))) :=
  not_isInternalSubset_range_const_of_le_cofinite hU

/-- Non-tautology witness for `Ultrafilter.IsInternalSubset` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isInternalSubset :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (E : Set (Germ U₀.toFilter β)) (_ : E.Nonempty), ¬ IsInternalSubset U₀ E :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ,
    Set.range (fun n : ℕ ↦ (n : Germ (hyperfilter ℕ : Filter ℕ) ℕ)),
    ⟨(0 : Germ (hyperfilter ℕ : Filter ℕ) ℕ), 0, rfl⟩,
    not_isInternalSubset_range_const_of_le_cofinite hyperfilter_le_cofinite⟩

/-- Non-vacuity witness for `Ultrafilter.IsExternalSubset` on a nontrivial carrier. -/
theorem exists_nontrivial_isExternalSubset :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (E : Set (Germ U₀.toFilter β)) (_ : E.Nonempty), IsExternalSubset U₀ E :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ,
    Set.range (fun n : ℕ ↦ (n : Germ (hyperfilter ℕ : Filter ℕ) ℕ)),
    ⟨(0 : Germ (hyperfilter ℕ : Filter ℕ) ℕ), 0, rfl⟩,
    isExternalSubset_range_const_of_le_cofinite hyperfilter_le_cofinite⟩

end Ultrafilter

end Overspill

section HyperfiniteSets

namespace Ultrafilter

open Filter

universe u v w

/- `HyperfiniteSet U α` is `Filter.Germ U.toFilter (Finset α)`, combining index universe `u`
and element universe `v` in `Type (max u v)`. -/
variable {I : Type u}

/-- A hyperfinite subset of $\alpha^I / \mathcal{U}$, defined as an element of the ultraproduct
`Filter.Germ` of `Finset`. -/
abbrev HyperfiniteSet (U : Ultrafilter I) (α : Type v) : Type (max u v) :=
  Germ U.toFilter (Finset α)

variable {U : Ultrafilter I} {α : Type v}

/-- The canonical embedding of a hyperfinite set into `Ultrafilter.InternalSet`. -/
def HyperfiniteSet.toInternalSet (A : HyperfiniteSet U α) : InternalSet U α :=
  A.map (fun s : Finset α ↦ (s : Set α))

/-- Definitional equality for `Ultrafilter.HyperfiniteSet.toInternalSet`. -/
lemma HyperfiniteSet.toInternalSet_def (A : HyperfiniteSet U α) :
    HyperfiniteSet.toInternalSet A = A.map (fun s : Finset α ↦ (s : Set α)) := rfl

/-- Coordinatewise evaluation of `Ultrafilter.HyperfiniteSet.toInternalSet` on coerced
representatives. -/
@[simp, grind =] theorem HyperfiniteSet.toInternalSet_coe (s : I → Finset α) :
    HyperfiniteSet.toInternalSet (Germ.ofFun s : HyperfiniteSet U α) =
      Germ.ofFun (fun i ↦ (s i : Set α)) := rfl

/-- The internal cardinality of a hyperfinite set as a nonstandard natural number. -/
def HyperfiniteSet.card (A : HyperfiniteSet U α) : Germ U.toFilter ℕ := A.map Finset.card

/-- Definitional equality for `Ultrafilter.HyperfiniteSet.card`. -/
lemma HyperfiniteSet.card_def (A : HyperfiniteSet U α) :
    HyperfiniteSet.card A = A.map Finset.card := rfl

/-- Coordinatewise evaluation of `Ultrafilter.HyperfiniteSet.card` on coerced representatives. -/
@[simp, grind =] theorem HyperfiniteSet.card_coe (s : I → Finset α) :
    HyperfiniteSet.card (Germ.ofFun s : HyperfiniteSet U α) = Germ.ofFun (fun i ↦ (s i).card) := rfl

/-- The internal cardinality of a constant singleton hyperfinite set ^*\{a\}$ is $1$. -/
@[simp] theorem HyperfiniteSet.card_singleton (a : α) :
    HyperfiniteSet.card (({a} : Finset α) : HyperfiniteSet U α) = 1 := by
  rw [HyperfiniteSet.card, Germ.map_const, Finset.card_singleton]; rfl

/-- The internal sum of an internal function over a hyperfinite set. -/
def HyperfiniteSet.sum {M : Type*} [AddCommMonoid M]
    (A : HyperfiniteSet U α) (F : Germ U.toFilter (α → M)) : Germ U.toFilter M :=
  Germ.map₂ (fun s f ↦ ∑ a ∈ s, f a) A F

/-- Definitional equality for `Ultrafilter.HyperfiniteSet.sum`. -/
lemma HyperfiniteSet.sum_def {M : Type*} [AddCommMonoid M]
    (A : HyperfiniteSet U α) (F : Germ U.toFilter (α → M)) :
    HyperfiniteSet.sum A F = Germ.map₂ (fun s f ↦ ∑ a ∈ s, f a) A F := rfl

/-- Coordinatewise evaluation of `Ultrafilter.HyperfiniteSet.sum` on coerced representatives. -/
@[simp, grind =] theorem HyperfiniteSet.sum_coe {M : Type*} [AddCommMonoid M]
    (s : I → Finset α) (f : I → α → M) :
    HyperfiniteSet.sum (Germ.ofFun s : HyperfiniteSet U α) (Germ.ofFun f) =
      Germ.ofFun (fun i ↦ ∑ a ∈ s i, f i a) := rfl

/-- The internal sum of $F$ at ^*\{a\}$ equals `Ultrafilter.internalApp` at ^*a$. -/
@[simp] theorem HyperfiniteSet.sum_singleton {M : Type*} [AddCommMonoid M]
    (a : α) (F : Germ U.toFilter (α → M)) :
    HyperfiniteSet.sum (({a} : Finset α) : HyperfiniteSet U α) F =
      internalApp U F (a : Germ U.toFilter α) :=
  Germ.inductionOn F fun _ ↦ by
    simp only [HyperfiniteSet.sum, internalApp, Germ.const, Germ.map₂_coe, Finset.sum_singleton]

/-- A hyperfinite set $A$ is internally nonempty if it possesses at least one internal member. -/
def HyperfiniteSet.Nonempty (A : HyperfiniteSet U α) : Prop :=
  ∃ x : Germ U.toFilter α, InternalMem U x A.toInternalSet

/-- Unfolding characterization of `Ultrafilter.HyperfiniteSet.Nonempty`. -/
@[grind =] theorem HyperfiniteSet.nonempty_iff {A : HyperfiniteSet U α} :
    A.Nonempty ↔ ∃ x : Germ U.toFilter α, InternalMem U x A.toInternalSet := Iff.rfl

/-- A constant singleton hyperfinite set ^*\{a\}$ is internally nonempty. -/
theorem HyperfiniteSet.nonempty_singleton (a : α) :
    HyperfiniteSet.Nonempty (({a} : Finset α) : HyperfiniteSet U α) := by
  refine ⟨(a : Germ U.toFilter α), ?_⟩
  rw [HyperfiniteSet.toInternalSet, Germ.map_const, Finset.coe_singleton]
  exact const_internalMem_const_iff.mpr (Set.mem_singleton a)

/-- Non-vacuity witness for `Ultrafilter.HyperfiniteSet.Nonempty` on a nontrivial carrier. -/
theorem HyperfiniteSet.exists_nontrivial_nonempty :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (A : HyperfiniteSet U₀ β), A.Nonempty :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, (({0} : Finset ℕ) : HyperfiniteSet (hyperfilter ℕ) ℕ),
    HyperfiniteSet.nonempty_singleton (U := hyperfilter ℕ) 0⟩

variable (U α) in
/-- Over any ultrafilter and carrier, ^*\emptyset$ is not internally nonempty. -/
theorem HyperfiniteSet.exists_not_nonempty : ∃ A : HyperfiniteSet U α, ¬ A.Nonempty := by
  refine ⟨((∅ : Finset α) : HyperfiniteSet U α), fun ⟨x, hx⟩ ↦ ?_⟩
  revert hx
  refine Germ.inductionOn x fun a ha ↦ ?_
  rcases ha.exists with ⟨i, hi⟩
  exact Finset.notMem_empty (a i) hi

/-- Non-tautology witness for `Ultrafilter.HyperfiniteSet.Nonempty` on a nontrivial carrier. -/
theorem HyperfiniteSet.exists_nontrivial_not_nonempty :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (A : HyperfiniteSet U₀ β), ¬ A.Nonempty :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, HyperfiniteSet.exists_not_nonempty (hyperfilter ℕ) ℕ⟩

variable (U) in
/-- An internal set $A \in \mathcal{P}(\alpha)^I / \mathcal{U}$ is hyperfinite if there exist a
nonstandard natural number $N \in \mathbb{N}^I / \mathcal{U}$ and an internal map
$F \in (\alpha \to \mathbb{N})^I / \mathcal{U}$ that internally bijects $A$ onto the initial
segment $\{m \mid m < N\}$. -/
def IsHyperfiniteInternalSet (A : InternalSet U α) : Prop :=
  ∃ (N : Germ U.toFilter ℕ) (F : Germ U.toFilter (α → ℕ)), Germ.LiftRel
    (fun (f : α → ℕ) (p : Set α × ℕ) ↦ Set.BijOn f p.1 (Set.Iio p.2)) F (Germ.map₂ Prod.mk A N)

/-- Unfolding characterization of `Ultrafilter.IsHyperfiniteInternalSet`. -/
@[grind =] theorem isHyperfiniteInternalSet_iff {A : InternalSet U α} :
    IsHyperfiniteInternalSet U A ↔
      ∃ (N : Germ U.toFilter ℕ) (F : Germ U.toFilter (α → ℕ)), Germ.LiftRel
        (fun (f : α → ℕ) (p : Set α × ℕ) ↦ Set.BijOn f p.1 (Set.Iio p.2))
        F (Germ.map₂ Prod.mk A N) := Iff.rfl

/-- An internal set is in internal bijection with the predecessors of an element of
$\mathbb{N}^I / \mathcal{U}$ if and only if it arises from `Ultrafilter.HyperfiniteSet`. -/
theorem isHyperfiniteInternalSet_iff_exists_hyperfiniteSet {A : InternalSet U α} :
    IsHyperfiniteInternalSet U A ↔
      ∃ F : HyperfiniteSet U α, HyperfiniteSet.toInternalSet F = A := by
  classical
  refine Germ.inductionOn A fun S ↦ ⟨fun ⟨N, F, hbij⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · revert hbij
    refine Germ.inductionOn₂ N F fun n _ hbij ↦ ?_
    have hfin : ∀ᶠ i in U.toFilter, (S i).Finite := by
      refine hbij.mono fun i hi ↦ ?_
      have hIio : (Set.Iio (n i)).Finite :=
        ((Finset.range (n i)).finite_toSet).subset fun _ hm ↦ Finset.mem_range.mpr hm
      exact (hIio.subset hi.mapsTo.image_subset).of_finite_image hi.injOn
    have hex : ∀ i, ∃ s : Finset α, (S i).Finite → (s : Set α) = S i := fun i ↦ by
      by_cases hi : (S i).Finite
      · exact ⟨hi.toFinset, fun _ ↦ hi.coe_toFinset⟩
      · exact ⟨∅, fun h' ↦ (hi h').elim⟩
    choose s hs using hex
    exact ⟨Germ.ofFun s, Germ.coe_eq.mpr (hfin.mono fun i hi ↦ hs i hi)⟩
  · revert hF
    refine Germ.inductionOn F fun s hs ↦ ?_
    have hs' : (fun i ↦ (s i : Set α)) =ᶠ[↑U] S := Germ.coe_eq.mp hs
    let f : I → α → ℕ := fun i a ↦ if h : a ∈ s i then ((s i).equivFin ⟨a, h⟩).val else 0
    have hf_apply : ∀ i a (ha : a ∈ s i), f i a = ((s i).equivFin ⟨a, ha⟩).val :=
      fun _ _ ha ↦ dite_eq_left ha
    refine ⟨Germ.ofFun (fun i ↦ (s i).card), Germ.ofFun f, ?_⟩
    rw [Germ.map₂_coe, Germ.liftRel_coe]
    refine hs'.mono fun i hi ↦ ?_
    rw [← hi]
    refine ⟨fun a ha ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun k hk ↦ ?_⟩
    · rw [Set.mem_Iio, hf_apply i a ha]
      exact ((s i).equivFin ⟨a, ha⟩).isLt
    · rw [hf_apply i a₁ ha₁, hf_apply i a₂ ha₂] at heq
      exact congrArg Subtype.val (((s i).equivFin).injective (Fin.ext heq))
    · obtain ⟨⟨a, ha⟩, hka⟩ := ((s i).equivFin).surjective ⟨k, hk⟩
      exact ⟨a, ha, by rw [hf_apply i a ha, hka]⟩

/-- The image of any `Ultrafilter.HyperfiniteSet` under `Ultrafilter.HyperfiniteSet.toInternalSet`
is a hyperfinite internal set. -/
theorem HyperfiniteSet.isHyperfiniteInternalSet (F : HyperfiniteSet U α) :
    IsHyperfiniteInternalSet U F.toInternalSet :=
  isHyperfiniteInternalSet_iff_exists_hyperfiniteSet.mpr ⟨F, rfl⟩

/-- Positive non-vacuity witness for `Ultrafilter.IsHyperfiniteInternalSet` on a nontrivial
carrier. -/
theorem exists_nontrivial_isHyperfiniteInternalSet :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (A : InternalSet U₀ β), IsHyperfiniteInternalSet U₀ A :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ,
    HyperfiniteSet.toInternalSet (({0} : Finset ℕ) : HyperfiniteSet (hyperfilter ℕ) ℕ),
    HyperfiniteSet.isHyperfiniteInternalSet _⟩

/-- The internal infimum of an internal function $F \in (\alpha \to M)^I / \mathcal{U}$ over an
internally nonempty hyperfinite set $A$ with values in a meet-semilattice $M$. On indices outside
the $\mathcal{U}$-large set where the representing finite set is nonempty, the value defaults to
evaluating $F$ at an internal member of $A$, requiring no auxiliary zero element on $M$. -/
noncomputable def HyperfiniteSet.inf' {M : Type w} [SemilatticeInf M]
    (A : HyperfiniteSet U α) (hA : A.Nonempty)
    (F : Germ U.toFilter (α → M)) : Germ U.toFilter M :=
  Germ.map₂
    (fun (s : Finset α) (p : (α → M) × M) ↦ if hs : s.Nonempty then s.inf' hs p.1 else p.2)
    A (Germ.map₂ Prod.mk F (internalApp U F hA.choose))

/-- Definitional equality for `Ultrafilter.HyperfiniteSet.inf'`. -/
lemma HyperfiniteSet.inf'_def {M : Type w} [SemilatticeInf M]
    (A : HyperfiniteSet U α) (hA : A.Nonempty) (F : Germ U.toFilter (α → M)) :
    HyperfiniteSet.inf' A hA F = Germ.map₂
      (fun (s : Finset α) (p : (α → M) × M) ↦ if hs : s.Nonempty then s.inf' hs p.1 else p.2)
      A (Germ.map₂ Prod.mk F (internalApp U F hA.choose)) := rfl

/-- Along the ultrafilter $\mathcal{U}$, `Ultrafilter.HyperfiniteSet.inf'` on coerced function
representatives agrees with any indexed family matching `Finset.inf'` on nonempty fibers. -/
theorem HyperfiniteSet.inf'_ofFun_eq_of_eventually {M : Type w} [SemilatticeInf M]
    {s : I → Finset α}
    (hA : HyperfiniteSet.Nonempty (Germ.ofFun s : HyperfiniteSet U α))
    (f : I → α → M) (g : I → M)
    (hg : ∀ᶠ i in U.toFilter, ∀ hs : (s i).Nonempty, (s i).inf' hs (f i) = g i) :
    HyperfiniteSet.inf' (Germ.ofFun s : HyperfiniteSet U α) hA (Germ.ofFun f) =
      Germ.ofFun g := by
  have hne : ∀ᶠ i in U.toFilter, (s i).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    revert hx
    exact Germ.inductionOn x fun _ ha ↦ ha.mono fun _ hi ↦ ⟨_, hi⟩
  rw [HyperfiniteSet.inf'_def]
  generalize internalApp U (Germ.ofFun f) hA.choose = z
  refine Germ.inductionOn z fun _ ↦ ?_
  rw [Germ.map₂_coe, Germ.map₂_coe, Germ.coe_eq]
  exact (hne.and hg).mono fun _ ⟨hsi, hgi⟩ ↦ by
    dsimp only
    rw [dite_eq_left hsi, hgi hsi]

/-- When every fiber $s_i$ is nonempty, `Ultrafilter.HyperfiniteSet.inf'` on coerced function
representatives evaluates coordinatewise via `Finset.inf'`. -/
@[simp, grind =] theorem HyperfiniteSet.inf'_coe {M : Type w} [SemilatticeInf M]
    (s : I → Finset α) (hs : ∀ i, (s i).Nonempty) (f : I → α → M)
    (hA : HyperfiniteSet.Nonempty (Germ.ofFun s : HyperfiniteSet U α)) :
    HyperfiniteSet.inf' (Germ.ofFun s : HyperfiniteSet U α) hA (Germ.ofFun f) =
      Germ.ofFun (fun i ↦ (s i).inf' (hs i) (f i)) :=
  HyperfiniteSet.inf'_ofFun_eq_of_eventually hA f _ (Eventually.of_forall fun _ _ ↦ rfl)

/-- For an internally nonempty hyperfinite set $A$ and an internal function
$F \in (\alpha \to M)^I / \mathcal{U}$ into a meet-semilattice $M$, the internal infimum
$\inf^{\mathrm{int}}_{y \in A} F(y)$ is at most $F(x)$ for every internal member $x$ of $A$. -/
theorem HyperfiniteSet.inf'_le {M : Type w} [SemilatticeInf M]
    {A : HyperfiniteSet U α} {hA : A.Nonempty} {F : Germ U.toFilter (α → M)}
    {x : Germ U.toFilter α} (hx : InternalMem U x A.toInternalSet) :
    A.inf' hA F ≤ internalApp U F x := by
  refine Germ.inductionOn A (fun s hA hx ↦ ?_) hA hx
  refine Germ.inductionOn₂ F x (fun f a hx ↦ ?_) hx
  rw [HyperfiniteSet.inf'_ofFun_eq_of_eventually hA f
      (fun i ↦ if hs : (s i).Nonempty then (s i).inf' hs (f i) else f i (a i))
      (Eventually.of_forall fun _ hs ↦ by rw [dite_eq_left hs]),
    internalApp_coe, Germ.coe_le]
  refine hx.mono fun i hi ↦ ?_
  have hne : (s i).Nonempty := ⟨a i, hi⟩
  dsimp only
  rw [dite_eq_left hne]
  exact Finset.inf'_le (f i) hi

/-- In a linear order $M$, a nonstandard lower bound $b \in M^I / \mathcal{U}$ satisfies
$b < \inf^{\mathrm{int}}_{y \in A} F(y)$ if and only if $b < F(x)$ for every internal member $x$
of $A$. -/
theorem HyperfiniteSet.lt_inf'_iff {M : Type w} [LinearOrder M]
    {A : HyperfiniteSet U α} (hA : A.Nonempty)
    {F : Germ U.toFilter (α → M)} {b : Germ U.toFilter M} :
    b < A.inf' hA F ↔
      ∀ x : Germ U.toFilter α, InternalMem U x A.toInternalSet → b < internalApp U F x := by
  refine ⟨fun hlt x hx ↦ hlt.trans_le (HyperfiniteSet.inf'_le hx), fun hlt ↦ ?_⟩
  refine Germ.inductionOn A (fun s hA hlt ↦ ?_) hA hlt
  have ⟨x₀, hx₀⟩ := hA
  refine Germ.inductionOn₃ F b x₀ (fun f c a₀ hx₀ hlt ↦ ?_) hx₀ hlt
  rw [HyperfiniteSet.inf'_ofFun_eq_of_eventually hA f
      (fun i ↦ if hs : (s i).Nonempty then (s i).inf' hs (f i) else f i (a₀ i))
      (Eventually.of_forall fun _ hs ↦ by rw [dite_eq_left hs]),
    Germ.coe_lt]
  have hall : ∀ᶠ i in U.toFilter, ∀ a ∈ s i, c i < f i a := by
    by_contra hnot
    rw [← Ultrafilter.eventually_not] at hnot
    have hex : ∀ᶠ i in U.toFilter, ∃ a ∈ s i, f i a ≤ c i := by
      refine hnot.mono fun _ hi ↦ ?_
      push Not at hi
      exact hi
    have hch : ∀ i, ∃ a : α, (∃ d ∈ s i, f i d ≤ c i) → a ∈ s i ∧ f i a ≤ c i := fun i ↦ by
      by_cases hi : ∃ d ∈ s i, f i d ≤ c i
      · rcases hi with ⟨a, has, hfa⟩
        exact ⟨a, fun _ ↦ ⟨has, hfa⟩⟩
      · exact ⟨a₀ i, fun h' ↦ (hi h').elim⟩
    choose g hg using hch
    have hg_mem :
        InternalMem U (Germ.ofFun g) (HyperfiniteSet.toInternalSet (Germ.ofFun s)) :=
      hex.mono fun i hi ↦ (hg i hi).1
    have hg_lt := Germ.coe_lt.mp (by
      have := hlt (Germ.ofFun g) hg_mem
      rwa [internalApp_coe] at this)
    exact Ultrafilter.empty_notMem
      ((hex.and hg_lt).mono fun i ⟨hi, hlt_i⟩ ↦ not_lt_of_ge (hg i hi).2 hlt_i)
  refine (hx₀.and hall).mono fun i ⟨hxi, hall_i⟩ ↦ ?_
  have hne_i : (s i).Nonempty := ⟨a₀ i, hxi⟩
  rw [dite_eq_left hne_i, Finset.lt_inf'_iff]
  exact hall_i

/-- If an internally nonempty hyperfinite set $A$ satisfies $0 < F(x)$ for every internal member
$x$ of $A$, then $0 < \inf^{\mathrm{int}}_{y \in A} F(y)$. -/
theorem HyperfiniteSet.inf'_pos {M : Type w} [LinearOrder M] [Zero M]
    {A : HyperfiniteSet U α} (hA : A.Nonempty) {F : Germ U.toFilter (α → M)}
    (hpos : ∀ x : Germ U.toFilter α,
      InternalMem U x A.toInternalSet → 0 < internalApp U F x) :
    0 < A.inf' hA F := (HyperfiniteSet.lt_inf'_iff hA).mpr hpos

/-- For any ultrafilter on $\mathbb{N}$, the full internal extension ^*\mathbb{N}$ is not
hyperfinite. -/
theorem not_isHyperfiniteInternalSet_univ (U₀ : Ultrafilter ℕ) :
    ¬ IsHyperfiniteInternalSet U₀ ((Set.univ : Set ℕ) : InternalSet U₀ ℕ) := by
  rw [isHyperfiniteInternalSet_iff_exists_hyperfiniteSet]
  rintro ⟨F, hF⟩
  revert hF
  refine Germ.inductionOn F fun s hs ↦ ?_
  have hs' : ∀ᶠ i in U₀.toFilter, (s i : Set ℕ) = Set.univ := Germ.coe_eq.mp hs
  rcases hs'.exists with ⟨i, hi⟩
  exact Set.infinite_univ (hi ▸ (s i).finite_toSet)

/-- Non-tautology witness for `Ultrafilter.IsHyperfiniteInternalSet` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isHyperfiniteInternalSet :
    ∃ (β : Type) (_ : Nontrivial β) (J : Type) (U₀ : Ultrafilter J)
      (A : InternalSet U₀ β), ¬ IsHyperfiniteInternalSet U₀ A :=
  ⟨ℕ, inferInstance, ℕ, hyperfilter ℕ, (Set.univ : Set ℕ),
    not_isHyperfiniteInternalSet_univ (hyperfilter ℕ)⟩

end Ultrafilter

end HyperfiniteSets
