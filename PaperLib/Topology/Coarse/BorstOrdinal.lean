module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Family

/-!
# Borst's Ordinal Function for Families of Finite Sets

This module formalizes Borst's transfinite ordinal rank function $\mathrm{Ord}(M)$ on families
`M : Set (Finset L)` of finite subsets of an arbitrary type `L : Type u`, together with its
monotonicity, finite-union, map-comparison, subsequence-invariance, and countability properties,
as well as concrete witnesses at finite ranks, $\omega$, and $\infty$ (`⊤`).

Following P. Borst (*Classification of weakly infinite-dimensional spaces*, Fund. Math. 130,
1988) and T. Radul (*On transfinite extension of asymptotic dimension*, Topol. Appl. 157, 2010),
for any `M : Set (Finset L)` and `σ : Finset L` we define the derivative
$$M^\sigma := \{\tau \in \mathrm{Fin}(L) \mid \tau \cap \sigma = \varnothing \text{ and }
\tau \cup \sigma \in M\},$$
where $\mathrm{Fin}(L)$ (`Borst.nonemptyFinsets L`) is the collection of all nonempty finite
subsets of `L`. Writing $M^a$ for $M^{\{a\}}$, the inductive bound predicate
`Borst.HasOrdLE M α` holds iff either `M` contains no nonempty finset or for every `a : L` there
exists `β < α` with `Borst.HasOrdLE (Borst.deriv M {a}) β`. Defining `Borst.ord M` as the infimum
in `WithTop Ordinal.{u}` of `{α : Ordinal.{u} | Borst.HasOrdLE M α}` yields a
`CompleteLinearOrder`-valued rank capturing both ordinal values and $\infty = \top$.

## Main declarations

- `Borst.nonemptyFinsets`, `Borst.active`, `Borst.deriv`, `Borst.IsInclusive`: nonempty finset
  collection $\mathrm{Fin}(L)$, active nonempty part of a family, Borst derivative $M^\sigma$,
  and downward-closure (inclusiveness) under nonempty subsets.
- `Borst.HasOrdLE`, `Borst.ord`: well-founded inductive bound predicate and `WithTop Ordinal`-valued
  Borst ordinal rank.
- `Borst.ord_le_coe_iff`, `Borst.ord_lt_coe_iff`, `Borst.ord_eq_zero_iff`,
  `Borst.ord_eq_top_iff`, `Borst.ord_le_iff_deriv_lt`, `Borst.ord_eq_iSup_add_one`: Galois and
  inductive supremum characterizations of `Borst.ord`.
- `Borst.ord_le_nat_iff`, `Borst.ord_eq_nat_iff`, `Borst.card_le_ord`: finite-rank equivalence
  $\mathrm{Ord}(M) \le n \iff \forall \sigma \in M \cap \mathrm{Fin}(L),\; |\sigma| \le n$.
- `Borst.ord_mono`, `Borst.ord_union_le`, `Borst.ord_union`, `Borst.ord_biUnion_finset`,
  `Borst.ord_iUnion_finite`: monotonicity under inclusion and finite-union identities.
- `Borst.HasOrdLE.of_map`, `Borst.ord_le_of_map`, `Borst.ord_map_lift_le_of_map`,
  `Borst.ord_le_of_embedding`, `Borst.ord_image_of_injective`, `Borst.ord_map_embedding`:
  cardinality-preserving map monotonicity and injective-image invariance.
- `Borst.subseq`, `Borst.ord_subseq`, `Borst.ord_image_add`, `Borst.ord_image_two_pow`,
  `Borst.ord_image_pnat_val`, `Borst.ord_image_succPNat`: specializations to infinite subsets
  $K \subseteq \mathbb{N}$ via `Nat.nth`, arithmetic shifts/powers on $\mathbb{N}$, and
  $\mathbb{N}^+$.
- `Borst.ord_lt_omega_one`, `Borst.ord_eq_top_iff_exists_embedding`: Radul's countable-rank
  theorem ($\mathrm{Ord}(M) < \omega_1$ whenever `Countable L` and `Borst.ord M ≠ ⊤`) and the
  infinite-chain characterization of $\mathrm{Ord}(M) = \infty$ for inclusive families.
- `Borst.cardLeFamily`, `Borst.ord_cardLeFamily_nat`, `Borst.schreierFamily`,
  `Borst.ord_schreierFamily`, `Borst.ord_nonemptyFinsets_nat`: concrete rank evaluations at
  $n \in \mathbb{N}$, $\omega$, and $\top$.

## References

* Yan Wu, Jingming Zhu, Taras Radul, *On metric spaces with given transfinite asymptotic
  dimensions*, arXiv:2007.07416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Ordinal

universe u v w

namespace Borst

section DerivAndInclusive

variable {L : Type u} {L' : Type v}

/-- The collection $\mathrm{Fin}(L)$ of all finite, nonempty subsets of `L`. -/
def nonemptyFinsets (L : Type*) : Set (Finset L) :=
  {σ : Finset L | σ.Nonempty}

/-- Definitional unfolding of `Borst.nonemptyFinsets`. -/
theorem nonemptyFinsets_def (L : Type*) :
    nonemptyFinsets L = {σ : Finset L | σ.Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_nonemptyFinsets {σ : Finset L} :
    σ ∈ nonemptyFinsets L ↔ σ.Nonempty :=
  Iff.rfl

/-- The active nonempty part `M ∩ Borst.nonemptyFinsets L` of a finset family `M`. -/
def active (M : Set (Finset L)) : Set (Finset L) :=
  {σ ∈ M | σ.Nonempty}

/-- Definitional unfolding of `Borst.active`. -/
theorem active_def (M : Set (Finset L)) :
    active M = {σ ∈ M | σ.Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_active {M : Set (Finset L)} {σ : Finset L} :
    σ ∈ active M ↔ σ ∈ M ∧ σ.Nonempty :=
  Iff.rfl

/-- The active nonempty part of `M` is contained in `M`. -/
theorem active_subset (M : Set (Finset L)) : active M ⊆ M :=
  fun _ h ↦ h.1

/-- If every member of `M` is nonempty, then `Borst.active M = M`. -/
theorem active_eq_self {M : Set (Finset L)} (hM : ∀ σ ∈ M, σ.Nonempty) :
    active M = M :=
  Set.ext fun σ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hM σ h⟩⟩

@[simp]
theorem active_empty : active (∅ : Set (Finset L)) = ∅ := by
  ext σ; simp

@[simp]
theorem active_active (M : Set (Finset L)) : active (active M) = active M := by
  ext σ; simp

/-- `Borst.active` distributes over binary unions. -/
theorem active_union (M₁ M₂ : Set (Finset L)) :
    active (M₁ ∪ M₂) = active M₁ ∪ active M₂ := by
  ext σ
  simp only [mem_active, Set.mem_union]
  tauto

/-- Monotonicity of `Borst.active` under inclusion. -/
@[gcongr]
theorem active_mono {M₁ M₂ : Set (Finset L)} (h : M₁ ⊆ M₂) :
    active M₁ ⊆ active M₂ :=
  fun _ hσ ↦ ⟨h hσ.1, hσ.2⟩

/-- Borst's derivative `M^σ` of a family `M : Set (Finset L)` at `σ : Finset L`, consisting of all
nonempty finite sets `τ : Finset L` disjoint from `σ` whose disjoint union with `σ` lies in `M`. -/
def deriv (M : Set (Finset L)) (σ : Finset L) : Set (Finset L) :=
  {τ : Finset L | τ.Nonempty ∧ ∃ h : Disjoint τ σ, τ.disjUnion σ h ∈ M}

/-- Definitional unfolding of `Borst.deriv`. -/
theorem deriv_def (M : Set (Finset L)) (σ : Finset L) :
    deriv M σ = {τ : Finset L | τ.Nonempty ∧ ∃ h : Disjoint τ σ, τ.disjUnion σ h ∈ M} :=
  rfl

/-- Membership characterization of `Borst.deriv` without decidable equality on `L`. -/
theorem mem_deriv {M : Set (Finset L)} {σ τ : Finset L} :
    τ ∈ deriv M σ ↔ τ.Nonempty ∧ ∃ h : Disjoint τ σ, τ.disjUnion σ h ∈ M :=
  Iff.rfl

@[simp, grind =]
theorem mem_deriv_iff [DecidableEq L] {M : Set (Finset L)} {σ τ : Finset L} :
    τ ∈ deriv M σ ↔ τ.Nonempty ∧ Disjoint τ σ ∧ τ ∪ σ ∈ M := by
  simp [deriv, Finset.disjUnion_eq_union]

/-- Membership characterization of the singleton Borst derivative `Borst.deriv M {a}` without
decidable equality on `L`. -/
theorem mem_deriv_singleton {M : Set (Finset L)} {a : L} {τ : Finset L} :
    τ ∈ deriv M {a} ↔ τ.Nonempty ∧ ∃ h : a ∉ τ, τ.cons a h ∈ M := by
  constructor
  · rintro ⟨hτ, hdis, hmem⟩
    have ha : a ∉ τ := Finset.disjoint_singleton_right.mp hdis
    refine ⟨hτ, ha, ?_⟩
    rwa [← Finset.disjUnion_singleton τ a hdis]
  · rintro ⟨hτ, ha, hmem⟩
    have hdis : Disjoint τ {a} := Finset.disjoint_singleton_right.mpr ha
    refine ⟨hτ, hdis, ?_⟩
    rwa [Finset.disjUnion_singleton]

/-- Membership characterization of `Borst.deriv M {a}` under `[DecidableEq L]`. -/
theorem mem_deriv_singleton_iff [DecidableEq L] {M : Set (Finset L)} {a : L} {τ : Finset L} :
    τ ∈ deriv M {a} ↔ τ.Nonempty ∧ a ∉ τ ∧ insert a τ ∈ M := by
  rw [mem_deriv_singleton]
  simp [Finset.cons_eq_insert]

@[simp]
theorem deriv_empty_set (σ : Finset L) : deriv (∅ : Set (Finset L)) σ = ∅ := by
  ext τ; simp [deriv]

@[simp]
theorem deriv_empty (M : Set (Finset L)) : deriv M ∅ = active M := by
  ext τ
  simp [deriv, and_comm]

@[simp]
theorem deriv_active (M : Set (Finset L)) (σ : Finset L) :
    deriv (active M) σ = deriv M σ := by
  ext τ
  refine ⟨fun ⟨hτ, hdis, hmem⟩ ↦ ⟨hτ, hdis, hmem.1⟩, fun ⟨hτ, hdis, hmem⟩ ↦ ⟨hτ, hdis, hmem, ?_⟩⟩
  obtain ⟨x, hx⟩ := hτ
  exact ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩

/-- Every member of `Borst.deriv M σ` is nonempty. -/
theorem deriv_subset_nonemptyFinsets (M : Set (Finset L)) (σ : Finset L) :
    deriv M σ ⊆ nonemptyFinsets L :=
  fun _ h ↦ h.1

/-- `Borst.deriv` distributes over binary unions. -/
theorem deriv_union (M₁ M₂ : Set (Finset L)) (σ : Finset L) :
    deriv (M₁ ∪ M₂) σ = deriv M₁ σ ∪ deriv M₂ σ := by
  ext τ
  constructor
  · rintro ⟨hτ, hdis, hmem | hmem⟩
    · exact Or.inl ⟨hτ, hdis, hmem⟩
    · exact Or.inr ⟨hτ, hdis, hmem⟩
  · rintro (⟨hτ, hdis, hmem⟩ | ⟨hτ, hdis, hmem⟩)
    · exact ⟨hτ, hdis, Or.inl hmem⟩
    · exact ⟨hτ, hdis, Or.inr hmem⟩

/-- `Borst.deriv` distributes over binary intersections. -/
theorem deriv_inter (M₁ M₂ : Set (Finset L)) (σ : Finset L) :
    deriv (M₁ ∩ M₂) σ = deriv M₁ σ ∩ deriv M₂ σ := by
  ext τ
  constructor
  · rintro ⟨hτ, hdis, h₁, h₂⟩
    exact ⟨⟨hτ, hdis, h₁⟩, ⟨hτ, hdis, h₂⟩⟩
  · rintro ⟨⟨hτ, hdis, h₁⟩, ⟨_, _, h₂⟩⟩
    exact ⟨hτ, hdis, h₁, h₂⟩

/-- `Borst.deriv` distributes over arbitrary unions. -/
theorem deriv_iUnion {ι : Type*} (M : ι → Set (Finset L)) (σ : Finset L) :
    deriv (⋃ i, M i) σ = ⋃ i, deriv (M i) σ := by
  ext τ
  constructor
  · rintro ⟨hτ, hdis, hmem⟩
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact Set.mem_iUnion.mpr ⟨i, hτ, hdis, hi⟩
  · intro hmem
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hτ, hdis, hi⟩ := hmem
    exact ⟨hτ, hdis, Set.mem_iUnion.mpr ⟨i, hi⟩⟩

/-- Monotonicity of `Borst.deriv` in the family `M`. -/
@[gcongr]
theorem deriv_mono {M₁ M₂ : Set (Finset L)} (h : M₁ ⊆ M₂) (σ : Finset L) :
    deriv M₁ σ ⊆ deriv M₂ σ :=
  fun _ ⟨hτ, hdis, hmem⟩ ↦ ⟨hτ, hdis, h hmem⟩

/-- Iterating `Borst.deriv` at non-disjoint sets yields the empty family. -/
theorem deriv_deriv_eq_empty (M : Set (Finset L)) {σ₁ σ₂ : Finset L}
    (h : ¬ Disjoint σ₁ σ₂) :
    deriv (deriv M σ₁) σ₂ = ∅ := by
  ext τ
  simp only [mem_deriv, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hdis₂, _, hdis₁, _⟩
  apply h
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact Finset.disjoint_left.mp hdis₁ (Finset.mem_disjUnion.mpr (Or.inr hx₂)) hx₁

/-- Iterated Borst derivative `(M^{σ₁})^{σ₂}` equals `M^{σ₁ ⊔ σ₂}` whenever `σ₁` and `σ₂`
are disjoint. -/
theorem deriv_deriv_of_disjoint (M : Set (Finset L)) {σ₁ σ₂ : Finset L}
    (h : Disjoint σ₁ σ₂) :
    deriv (deriv M σ₁) σ₂ = deriv M (σ₁.disjUnion σ₂ h) := by
  ext τ
  constructor
  · rintro ⟨hτ, hdis₂, _, hdis₁, hmem⟩
    have hdis_all : Disjoint τ (σ₁.disjUnion σ₂ h) := by
      rw [Finset.disjoint_left]
      intro x hxτ hx
      rcases Finset.mem_disjUnion.mp hx with hx₁ | hx₂
      · exact Finset.disjoint_left.mp hdis₁ (Finset.mem_disjUnion.mpr (Or.inl hxτ)) hx₁
      · exact Finset.disjoint_left.mp hdis₂ hxτ hx₂
    refine ⟨hτ, hdis_all, ?_⟩
    have heq :
        τ.disjUnion (σ₁.disjUnion σ₂ h) hdis_all =
          (τ.disjUnion σ₂ hdis₂).disjUnion σ₁ hdis₁ := by
      ext x
      simp only [Finset.mem_disjUnion]
      tauto
    rwa [heq]
  · rintro ⟨hτ, hdis_all, hmem⟩
    have hdis₂ : Disjoint τ σ₂ := by
      rw [Finset.disjoint_left]
      intro x hxτ hx₂
      exact Finset.disjoint_left.mp hdis_all hxτ (Finset.mem_disjUnion.mpr (Or.inr hx₂))
    have hdis₁ : Disjoint (τ.disjUnion σ₂ hdis₂) σ₁ := by
      rw [Finset.disjoint_left]
      intro x hx hx₁
      rcases Finset.mem_disjUnion.mp hx with hxτ | hx₂
      · exact Finset.disjoint_left.mp hdis_all hxτ (Finset.mem_disjUnion.mpr (Or.inl hx₁))
      · exact Finset.disjoint_left.mp h hx₁ hx₂
    have hne : (τ.disjUnion σ₂ hdis₂).Nonempty := by
      obtain ⟨x, hx⟩ := hτ
      exact ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩
    have heq :
        (τ.disjUnion σ₂ hdis₂).disjUnion σ₁ hdis₁ =
          τ.disjUnion (σ₁.disjUnion σ₂ h) hdis_all := by
      ext x
      simp only [Finset.mem_disjUnion]
      tauto
    exact ⟨hτ, hdis₂, hne, hdis₁, heq ▸ hmem⟩

/-- Iterated Borst derivative `(M^{σ₁})^{σ₂}` equals `M^{σ₁ ∪ σ₂}` for disjoint sets under
`[DecidableEq L]`. -/
theorem deriv_deriv_of_disjoint' [DecidableEq L] (M : Set (Finset L)) {σ₁ σ₂ : Finset L}
    (h : Disjoint σ₁ σ₂) :
    deriv (deriv M σ₁) σ₂ = deriv M (σ₁ ∪ σ₂) := by
  rw [deriv_deriv_of_disjoint M h, Finset.disjUnion_eq_union]

@[simp]
theorem deriv_deriv_singleton_self (M : Set (Finset L)) (a : L) :
    deriv (deriv M {a}) {a} = ∅ := by
  ext τ
  simp only [mem_deriv_singleton, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, ha', _⟩
  exact ha' (Finset.mem_cons_self a τ)

/-- Singleton Borst derivatives commute: `(M^a)^b = (M^b)^a`. -/
theorem deriv_deriv_singleton_comm (M : Set (Finset L)) (a b : L) :
    deriv (deriv M {a}) {b} = deriv (deriv M {b}) {a} := by
  classical
  by_cases hab : a = b
  · subst hab; rfl
  · have h₁ : Disjoint ({a} : Finset L) {b} := Finset.disjoint_singleton.mpr hab
    have h₂ : Disjoint ({b} : Finset L) {a} := Finset.disjoint_singleton.mpr (Ne.symm hab)
    rw [deriv_deriv_of_disjoint' M h₁, deriv_deriv_of_disjoint' M h₂, Finset.union_comm]

/-- A family `M : Set (Finset L)` is **inclusive** if every nonempty subset of a member of `M`
also belongs to `M`. -/
def IsInclusive (M : Set (Finset L)) : Prop :=
  ∀ ⦃σ τ : Finset L⦄, σ ∈ M → τ.Nonempty → τ ⊆ σ → τ ∈ M

/-- Definitional unfolding of `Borst.IsInclusive`. -/
theorem isInclusive_def (M : Set (Finset L)) :
    IsInclusive M ↔ ∀ ⦃σ τ : Finset L⦄, σ ∈ M → τ.Nonempty → τ ⊆ σ → τ ∈ M :=
  Iff.rfl

@[simp]
theorem isInclusive_empty : IsInclusive (∅ : Set (Finset L)) :=
  fun _ _ h ↦ h.elim

/-- Taking a Borst derivative preserves inclusiveness. -/
theorem IsInclusive.deriv {M : Set (Finset L)} (hM : IsInclusive M) (σ : Finset L) :
    IsInclusive (Borst.deriv M σ) := by
  rintro τ ρ ⟨_, hdisτ, hτM⟩ hρ hρτ
  have hdisρ : Disjoint ρ σ := Finset.disjoint_of_subset_left hρτ hdisτ
  have hsub : ρ.disjUnion σ hdisρ ⊆ τ.disjUnion σ hdisτ := by
    intro x hx
    rcases Finset.mem_disjUnion.mp hx with hxρ | hxσ
    · exact Finset.mem_disjUnion.mpr (Or.inl (hρτ hxρ))
    · exact Finset.mem_disjUnion.mpr (Or.inr hxσ)
  have hne : (ρ.disjUnion σ hdisρ).Nonempty := by
    obtain ⟨x, hx⟩ := hρ
    exact ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩
  exact ⟨hρ, hdisρ, hM hτM hne hsub⟩

/-- For an inclusive family `M`, every derivative `Borst.deriv M σ` is a subset of `M`. -/
theorem IsInclusive.deriv_subset {M : Set (Finset L)} (hM : IsInclusive M) (σ : Finset L) :
    Borst.deriv M σ ⊆ M := by
  rintro τ ⟨hτ, hdis, hmem⟩
  refine hM hmem hτ fun x hx ↦ ?_
  exact Finset.mem_disjUnion.mpr (Or.inl hx)

/-- For an inclusive family `M`, `Borst.deriv M` is antitone in the base finset `σ`. -/
theorem IsInclusive.deriv_anti {M : Set (Finset L)} (hM : IsInclusive M) {σ₁ σ₂ : Finset L}
    (hσ : σ₁ ⊆ σ₂) : Borst.deriv M σ₂ ⊆ Borst.deriv M σ₁ := by
  rintro τ ⟨hτ, hdis₂, hmem₂⟩
  have hdis₁ : Disjoint τ σ₁ := Finset.disjoint_of_subset_right hσ hdis₂
  have hsub : τ.disjUnion σ₁ hdis₁ ⊆ τ.disjUnion σ₂ hdis₂ := by
    intro x hx
    rcases Finset.mem_disjUnion.mp hx with hxτ | hx₁
    · exact Finset.mem_disjUnion.mpr (Or.inl hxτ)
    · exact Finset.mem_disjUnion.mpr (Or.inr (hσ hx₁))
  have hne : (τ.disjUnion σ₁ hdis₁).Nonempty := by
    obtain ⟨x, hx⟩ := hτ
    exact ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩
  exact ⟨hτ, hdis₁, hM hmem₂ hne hsub⟩

/-- Binary union of inclusive families is inclusive. -/
theorem IsInclusive.union {M₁ M₂ : Set (Finset L)} (h₁ : IsInclusive M₁) (h₂ : IsInclusive M₂) :
    IsInclusive (M₁ ∪ M₂) := by
  rintro σ τ (hσ | hσ) hτ hτσ
  · exact Or.inl (h₁ hσ hτ hτσ)
  · exact Or.inr (h₂ hσ hτ hτσ)

/-- Binary intersection of inclusive families is inclusive. -/
theorem IsInclusive.inter {M₁ M₂ : Set (Finset L)} (h₁ : IsInclusive M₁) (h₂ : IsInclusive M₂) :
    IsInclusive (M₁ ∩ M₂) :=
  fun _ _ ⟨hσ₁, hσ₂⟩ hτ hτσ ↦ ⟨h₁ hσ₁ hτ hτσ, h₂ hσ₂ hτ hτσ⟩

/-- Arbitrary union of inclusive families is inclusive. -/
theorem IsInclusive.iUnion {ι : Type*} {M : ι → Set (Finset L)}
    (h : ∀ i, IsInclusive (M i)) : IsInclusive (⋃ i, M i) := by
  intro σ τ hσ hτ hτσ
  rw [Set.mem_iUnion] at hσ ⊢
  obtain ⟨i, hi⟩ := hσ
  exact ⟨i, h i hi hτ hτσ⟩

/-- Image of an inclusive family under `Finset.image φ` is inclusive. -/
theorem IsInclusive.image [DecidableEq L'] {M : Set (Finset L)} (hM : IsInclusive M)
    (φ : L → L') : IsInclusive (Finset.image φ '' M) := by
  rintro _ τ ⟨σ, hσM, rfl⟩ hτ hsub
  classical
  let ρ : Finset L := σ.filter (fun x ↦ φ x ∈ τ)
  have hρτ : ρ.image φ = τ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, ρ]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      obtain ⟨x, hxσ, rfl⟩ := Finset.mem_image.mp (hsub hy)
      exact ⟨x, ⟨hxσ, hy⟩, rfl⟩
  have hρne : ρ.Nonempty := by
    obtain ⟨y, hy⟩ := hτ
    rw [← hρτ] at hy
    obtain ⟨x, hxρ, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hxρ⟩
  refine ⟨ρ, hM hσM hρne (Finset.filter_subset _ _), hρτ⟩

end DerivAndInclusive

section HasOrdLE

variable {L : Type u} {L' : Type v}

/-- Inductive ordinal-bound predicate `Borst.HasOrdLE M α`, holding iff either `M` contains no
nonempty finset or every singleton derivative `Borst.deriv M {a}` satisfies `HasOrdLE` for some
strictly smaller ordinal `β < α`. -/
def HasOrdLE (M : Set (Finset L)) (α : Ordinal.{w}) : Prop :=
  (∀ σ ∈ M, ¬ σ.Nonempty) ∨ ∀ a : L, ∃ β : Set.Iio α, HasOrdLE (deriv M {a}) β.val
termination_by α
decreasing_by exact β.property

/-- Unfolding characterization of `Borst.HasOrdLE`. -/
theorem hasOrdLE_iff {M : Set (Finset L)} {α : Ordinal.{w}} :
    HasOrdLE M α ↔
      (∀ σ ∈ M, ¬ σ.Nonempty) ∨ ∀ a : L, ∃ β < α, HasOrdLE (deriv M {a}) β := by
  conv_lhs => unfold HasOrdLE
  simp [Set.mem_Iio]

@[simp]
theorem hasOrdLE_active_iff {M : Set (Finset L)} {α : Ordinal.{w}} :
    HasOrdLE (active M) α ↔ HasOrdLE M α := by
  induction α using WellFoundedLT.induction generalizing M with
  | ind α ih =>
    rw [hasOrdLE_iff, hasOrdLE_iff]
    simp only [mem_active, and_imp, deriv_active]
    constructor
    · rintro (h | h)
      · exact Or.inl fun σ hσ hne ↦ h σ hσ hne hne
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl fun σ hσ hne _ ↦ h σ hσ hne
      · exact Or.inr h

/-- Any family containing no nonempty finsets has Borst ordinal at most `α` for every `α`. -/
theorem hasOrdLE_of_forall_not_nonempty {M : Set (Finset L)} (hM : ∀ σ ∈ M, ¬ σ.Nonempty)
    (α : Ordinal.{w}) : HasOrdLE M α :=
  hasOrdLE_iff.mpr (Or.inl hM)

@[simp]
theorem hasOrdLE_empty (α : Ordinal.{w}) : HasOrdLE (∅ : Set (Finset L)) α :=
  hasOrdLE_of_forall_not_nonempty (fun _ h ↦ False.elim h) α

@[simp]
theorem hasOrdLE_zero_iff {M : Set (Finset L)} :
    HasOrdLE M (0 : Ordinal.{w}) ↔ ∀ σ ∈ M, ¬ σ.Nonempty := by
  rw [hasOrdLE_iff]
  constructor
  · rintro (h0 | hstep)
    · exact h0
    · intro σ hσ hσne
      obtain ⟨a, _⟩ := hσne
      obtain ⟨β, hβ, _⟩ := hstep a
      exact (not_lt_bot hβ).elim
  · exact Or.inl

/-- Monotonicity of `Borst.HasOrdLE` in the ordinal bound `α`. -/
theorem HasOrdLE.mono_ord {M : Set (Finset L)} {α γ : Ordinal.{w}}
    (h : HasOrdLE M α) (hαγ : α ≤ γ) : HasOrdLE M γ := by
  rw [hasOrdLE_iff] at h ⊢
  rcases h with h0 | hstep
  · exact Or.inl h0
  · refine Or.inr fun a ↦ ?_
    obtain ⟨β, hβα, hβ⟩ := hstep a
    exact ⟨β, hβα.trans_le hαγ, hβ⟩

/-- Antitonicity of `Borst.HasOrdLE` in the family `M`. -/
theorem HasOrdLE.anti_set {M N : Set (Finset L)} {α : Ordinal.{w}}
    (hN : HasOrdLE N α) (hMN : M ⊆ N) : HasOrdLE M α := by
  induction α using WellFoundedLT.induction generalizing M N with
  | ind α ih =>
    rw [hasOrdLE_iff] at hN ⊢
    rcases hN with h0 | hstep
    · exact Or.inl fun σ hσ ↦ h0 σ (hMN hσ)
    · refine Or.inr fun a ↦ ?_
      obtain ⟨β, hβα, hβ⟩ := hstep a
      exact ⟨β, hβα, ih β hβα hβ (deriv_mono hMN {a})⟩

/-- Extracting derivative bounds from `Borst.HasOrdLE` on an active family. -/
theorem HasOrdLE.deriv_singleton {M : Set (Finset L)} {α : Ordinal.{w}}
    (h : HasOrdLE M α) (hne : ∃ σ ∈ M, σ.Nonempty) (a : L) :
    ∃ β < α, HasOrdLE (deriv M {a}) β := by
  rw [hasOrdLE_iff] at h
  rcases h with h0 | hstep
  · obtain ⟨σ, hσ, hσne⟩ := hne
    exact absurd hσne (h0 σ hσ)
  · exact hstep a

/-- Establishing `Borst.HasOrdLE M α` from derivative bounds at all `a : L`. -/
theorem hasOrdLE_of_forall_deriv_lt {M : Set (Finset L)} {α : Ordinal.{w}}
    (h : ∀ a : L, ∃ β < α, HasOrdLE (deriv M {a}) β) : HasOrdLE M α :=
  hasOrdLE_iff.mpr (Or.inr h)

/-- Binary union preserves `Borst.HasOrdLE` with bound `max α₁ α₂`. -/
theorem HasOrdLE.union {M₁ M₂ : Set (Finset L)} {α₁ α₂ : Ordinal.{w}}
    (h₁ : HasOrdLE M₁ α₁) (h₂ : HasOrdLE M₂ α₂) :
    HasOrdLE (M₁ ∪ M₂) (max α₁ α₂) := by
  have aux : ∀ (α : Ordinal.{w}) {N₁ N₂ : Set (Finset L)} {β₁ β₂ : Ordinal.{w}},
      β₁ ≤ α → β₂ ≤ α → HasOrdLE N₁ β₁ → HasOrdLE N₂ β₂ → HasOrdLE (N₁ ∪ N₂) α := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro N₁ N₂ β₁ β₂ hβ₁α hβ₂α hN₁ hN₂
      have hN₁' := hN₁.mono_ord hβ₁α
      have hN₂' := hN₂.mono_ord hβ₂α
      rw [hasOrdLE_iff] at hN₁' hN₂'
      rcases hN₁' with h0₁ | hs₁
      · rcases hN₂' with h0₂ | hs₂
        · refine hasOrdLE_of_forall_not_nonempty (fun σ hσ ↦ ?_) α
          rcases hσ with hσ₁ | hσ₂
          · exact h0₁ σ hσ₁
          · exact h0₂ σ hσ₂
        · refine hasOrdLE_of_forall_deriv_lt fun a ↦ ?_
          obtain ⟨γ₂, hγ₂, h2⟩ := hs₂ a
          rw [deriv_union]
          refine ⟨γ₂, hγ₂, ih γ₂ hγ₂ le_rfl le_rfl (hasOrdLE_of_forall_not_nonempty ?_ γ₂) h2⟩
          rintro τ ⟨⟨x, hx⟩, _, hmem⟩
          exact (h0₁ _ hmem ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩).elim
      · rcases hN₂' with h0₂ | hs₂
        · refine hasOrdLE_of_forall_deriv_lt fun a ↦ ?_
          obtain ⟨γ₁, hγ₁, h1⟩ := hs₁ a
          rw [deriv_union]
          refine ⟨γ₁, hγ₁, ih γ₁ hγ₁ le_rfl le_rfl h1 (hasOrdLE_of_forall_not_nonempty ?_ γ₁)⟩
          rintro τ ⟨⟨x, hx⟩, _, hmem⟩
          exact (h0₂ _ hmem ⟨x, Finset.mem_disjUnion.mpr (Or.inl hx)⟩).elim
        · refine hasOrdLE_of_forall_deriv_lt fun a ↦ ?_
          obtain ⟨γ₁, hγ₁, h1⟩ := hs₁ a
          obtain ⟨γ₂, hγ₂, h2⟩ := hs₂ a
          rw [deriv_union]
          exact ⟨max γ₁ γ₂, max_lt hγ₁ hγ₂,
            ih (max γ₁ γ₂) (max_lt hγ₁ hγ₂) (le_max_left _ _) (le_max_right _ _) h1 h2⟩
  exact aux (max α₁ α₂) (le_max_left _ _) (le_max_right _ _) h₁ h₂

/-- Finite indexed union preserves `Borst.HasOrdLE`. -/
theorem HasOrdLE.biUnion_finset {ι : Type*} {s : Finset ι} {M : ι → Set (Finset L)}
    {α : Ordinal.{w}} (h : ∀ i ∈ s, HasOrdLE (M i) α) :
    HasOrdLE (⋃ i ∈ s, M i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    have hi' := h i (Finset.mem_insert_self i s)
    have hs' := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa only [max_self] using hi'.union hs'

/-- Map-monotonicity for `Borst.HasOrdLE`: any map `φ : L → L'` carrying active sets of `M` into
`N` while preserving cardinality gives `Borst.HasOrdLE N α → Borst.HasOrdLE M α`. -/
theorem HasOrdLE.of_map [DecidableEq L'] {M : Set (Finset L)} {N : Set (Finset L')}
    {α : Ordinal.{w}} (φ : L → L')
    (hφ : ∀ σ ∈ M, σ.Nonempty → σ.image φ ∈ N ∧ (σ.image φ).card = σ.card)
    (hN : HasOrdLE N α) : HasOrdLE M α := by
  induction α using WellFoundedLT.induction generalizing M N with
  | ind α ih =>
    rw [hasOrdLE_iff] at hN ⊢
    rcases hN with h0 | hstep
    · exact Or.inl fun σ hσ hσne ↦ h0 (σ.image φ) (hφ σ hσ hσne).1 (hσne.image φ)
    · refine Or.inr fun a ↦ ?_
      obtain ⟨β, hβα, hβ⟩ := hstep (φ a)
      refine ⟨β, hβα, ih β hβα ?_ hβ⟩
      intro τ hτ hτne
      rw [mem_deriv_singleton] at hτ
      obtain ⟨_, ha, hcons⟩ := hτ
      let σ : Finset L := τ.cons a ha
      have hσne : σ.Nonempty := ⟨a, Finset.mem_cons_self a τ⟩
      obtain ⟨himgN, hcard⟩ := hφ σ hcons hσne
      have hcons_img : σ.image φ = insert (φ a) (τ.image φ) := by
        classical
        dsimp [σ]
        rw [Finset.cons_eq_insert, Finset.image_insert]
      have hcard_cons : σ.card = τ.card + 1 := Finset.card_cons ha
      have hnot : φ a ∉ τ.image φ := by
        intro hmem
        have hle : (σ.image φ).card ≤ τ.card := by
          rw [hcons_img, Finset.insert_eq_of_mem hmem]
          exact Finset.card_image_le
        omega
      have hτcard : (τ.image φ).card = τ.card := by
        have := Finset.card_insert_of_notMem hnot
        rw [← hcons_img, hcard, hcard_cons] at this
        omega
      refine ⟨?_, hτcard⟩
      rw [mem_deriv_singleton]
      refine ⟨hτne.image φ, hnot, ?_⟩
      rwa [Finset.cons_eq_insert, ← hcons_img]

/-- Embedding monotonicity for `Borst.HasOrdLE` using `Finset.map` (no decidable equality
required). -/
theorem HasOrdLE.of_embedding {M : Set (Finset L)} {N : Set (Finset L')}
    {α : Ordinal.{w}} (φ : L ↪ L')
    (hφ : ∀ σ ∈ M, σ.Nonempty → σ.map φ ∈ N)
    (hN : HasOrdLE N α) : HasOrdLE M α := by
  classical
  refine hN.of_map φ fun σ hσ hσne ↦ ?_
  rw [← Finset.map_eq_image]
  exact ⟨hφ σ hσ hσne, Finset.card_map φ⟩

/-- Finite Borst rank characterization (`HasOrdLE M n`): `HasOrdLE M (n : Ordinal)` holds iff
every nonempty member of `M` has cardinality at most `n`. -/
theorem hasOrdLE_nat_iff {M : Set (Finset L)} {n : ℕ} :
    HasOrdLE M (n : Ordinal.{w}) ↔ ∀ σ ∈ M, σ.Nonempty → σ.card ≤ n := by
  induction n generalizing M with
  | zero =>
    simp only [Nat.cast_zero, hasOrdLE_zero_iff, nonpos_iff_eq_zero, Finset.card_eq_zero]
    exact ⟨fun h σ hσ hne ↦ absurd hne (h σ hσ),
      fun h σ hσ hne ↦ hne.ne_empty (h σ hσ hne)⟩
  | succ n ih =>
    constructor
    · intro h σ hσ hσne
      rw [hasOrdLE_iff] at h
      rcases h with h0 | hstep
      · exact absurd hσne (h0 σ hσ)
      · obtain ⟨a, ha⟩ := hσne
        obtain ⟨β, hβlt, hβ⟩ := hstep a
        have hβle : β ≤ (n : Ordinal.{w}) := by
          rw [Nat.cast_succ, Order.lt_add_one_iff] at hβlt
          exact hβlt
        have hn : HasOrdLE (deriv M {a}) (n : Ordinal.{w}) := hβ.mono_ord hβle
        have ih_n := (ih (M := deriv M {a})).mp hn
        classical
        let τ : Finset L := σ.erase a
        by_cases hτne : τ.Nonempty
        · have hτmem : τ ∈ deriv M {a} := by
            rw [mem_deriv_singleton_iff]
            exact ⟨hτne, Finset.notMem_erase a σ, by rwa [Finset.insert_erase ha]⟩
          have hcard := ih_n τ hτmem hτne
          have hσcard := Finset.card_erase_add_one ha
          change τ.card + 1 = σ.card at hσcard
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hτne
          have hσcard := Finset.card_erase_add_one ha
          change τ.card + 1 = σ.card at hσcard
          rw [hτne, Finset.card_empty] at hσcard
          omega
    · intro h
      refine hasOrdLE_of_forall_deriv_lt fun a ↦ ⟨(n : Ordinal.{w}), ?_, ?_⟩
      · rw [Nat.cast_succ]
        exact lt_add_one _
      · rw [ih]
        intro τ hτ _
        rw [mem_deriv_singleton] at hτ
        obtain ⟨_, ha, hcons⟩ := hτ
        have hσne : (τ.cons a ha).Nonempty := ⟨a, Finset.mem_cons_self a τ⟩
        have hle := h (τ.cons a ha) hcons hσne
        rw [Finset.card_cons] at hle
        omega

/-- Universe-lifting invariance of `Borst.HasOrdLE`. -/
@[simp]
theorem hasOrdLE_lift_iff {M : Set (Finset L)} {α : Ordinal.{w}} :
    HasOrdLE M (Ordinal.lift.{v, w} α) ↔ HasOrdLE M α := by
  induction α using WellFoundedLT.induction generalizing M with
  | ind α ih =>
    rw [hasOrdLE_iff, hasOrdLE_iff]
    constructor
    · rintro (h0 | hstep)
      · exact Or.inl h0
      · refine Or.inr fun a ↦ ?_
        obtain ⟨β, hβlt, hβ⟩ := hstep a
        obtain ⟨β', hβ'lt, rfl⟩ := Ordinal.lt_lift_iff.mp hβlt
        exact ⟨β', hβ'lt, (ih β' hβ'lt).mp hβ⟩
    · rintro (h0 | hstep)
      · exact Or.inl h0
      · refine Or.inr fun a ↦ ?_
        obtain ⟨β, hβα, hβ⟩ := hstep a
        exact ⟨Ordinal.lift.{v, w} β, Ordinal.lift_lt.mpr hβα, (ih β hβα).mpr hβ⟩

/-- Countable-base boundedness (Radul): when `L` is countable, any `HasOrdLE M α` witness can be
lowered below `ω₁`. -/
theorem HasOrdLE.exists_lt_omega_one [Countable L] {M : Set (Finset L)} {α : Ordinal.{w}}
    (h : HasOrdLE M α) : ∃ γ : Ordinal.{w}, γ < ω₁ ∧ HasOrdLE M γ := by
  induction α using WellFoundedLT.induction generalizing M with
  | ind α ih =>
    rw [hasOrdLE_iff] at h
    rcases h with h0 | hstep
    · exact ⟨0, Ordinal.omega_pos 1, hasOrdLE_of_forall_not_nonempty h0 0⟩
    · have hsub : ∀ a : L, ∃ γ : Ordinal.{w}, γ < ω₁ ∧ HasOrdLE (deriv M {a}) γ := fun a ↦ by
        obtain ⟨β, hβα, hβ⟩ := hstep a
        exact ih β hβα hβ
      classical
      choose γ hγlt hγ using hsub
      have hsucc : ∀ a : L, γ a + 1 < ω₁ := fun a ↦
        (Cardinal.isSuccLimit_omega 1).succ_lt (hγlt a)
      refine ⟨⨆ a : L, (γ a + 1), Ordinal.iSup_lt_omega_one hsucc,
        hasOrdLE_of_forall_deriv_lt fun a ↦ ?_⟩
      exact ⟨γ a, (lt_add_one (γ a)).trans_le (Ordinal.le_iSup (fun b ↦ γ b + 1) a), hγ a⟩

/-- Universe lowering for `Borst.HasOrdLE`: any `HasOrdLE M α` witness in an arbitrary
universe `Ordinal.{w}` yields a witness `γ : Ordinal.{u}` in the universe of `L : Type u`. -/
theorem HasOrdLE.exists_ordinal {M : Set (Finset L)} {α : Ordinal.{w}}
    (h : HasOrdLE M α) : ∃ γ : Ordinal.{u}, HasOrdLE M γ := by
  induction α using WellFoundedLT.induction generalizing M with
  | ind α ih =>
    rw [hasOrdLE_iff] at h
    rcases h with h0 | hstep
    · exact ⟨0, hasOrdLE_of_forall_not_nonempty h0 0⟩
    · have hsub : ∀ a : L, ∃ γ : Ordinal.{u}, HasOrdLE (deriv M {a}) γ := fun a ↦ by
        obtain ⟨β, hβα, hβ⟩ := hstep a
        exact ih β hβα hβ
      classical
      choose γ hγ using hsub
      refine ⟨⨆ a : L, (γ a + 1), hasOrdLE_of_forall_deriv_lt fun a ↦ ?_⟩
      exact ⟨γ a, (lt_add_one (γ a)).trans_le (Ordinal.le_iSup (fun b ↦ γ b + 1) a), hγ a⟩

end HasOrdLE

section Ord

variable {L : Type u} {L' : Type v}

/-- Borst's ordinal rank `Borst.ord M ∈ WithTop Ordinal.{u}` of a family `M : Set (Finset L)`,
defined as the infimum in `WithTop Ordinal.{u}` of `{α : Ordinal.{u} | Borst.HasOrdLE M α}`
(taking the value `⊤ = ∞` when no ordinal satisfies `HasOrdLE M α`). -/
noncomputable def ord (M : Set (Finset L)) : WithTop Ordinal.{u} :=
  sInf ((WithTop.some : Ordinal.{u} → WithTop Ordinal.{u}) '' {α : Ordinal.{u} | HasOrdLE M α})

/-- Definitional unfolding of `Borst.ord`. -/
theorem ord_def (M : Set (Finset L)) :
    ord M =
      sInf ((WithTop.some : Ordinal.{u} → WithTop Ordinal.{u}) ''
        {α : Ordinal.{u} | HasOrdLE M α}) :=
  rfl

@[simp]
theorem ord_active (M : Set (Finset L)) : ord (active M) = ord M := by
  simp only [ord_def, hasOrdLE_active_iff]

/-- Galois characterization of `Borst.ord`: `Borst.ord M ≤ (α : WithTop Ordinal.{u})` iff
`Borst.HasOrdLE M α`. -/
@[simp, grind =]
theorem ord_le_coe_iff {M : Set (Finset L)} {α : Ordinal.{u}} :
    ord M ≤ (α : WithTop Ordinal.{u}) ↔ HasOrdLE M α := by
  refine ⟨fun hle ↦ ?_, fun h ↦ sInf_le ⟨α, h, rfl⟩⟩
  set S : Set Ordinal.{u} := {γ : Ordinal.{u} | HasOrdLE M γ}
  by_cases hS : S.Nonempty
  · let γ₀ : Ordinal.{u} := sInf S
    have hγ₀ : HasOrdLE M γ₀ := csInf_mem hS
    have hle_ord : (γ₀ : WithTop Ordinal.{u}) ≤ ord M := le_sInf <| by
      rintro _ ⟨γ, hγ, rfl⟩
      exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) hγ)
    exact hγ₀.mono_ord (WithTop.coe_le_coe.mp (hle_ord.trans hle))
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have himg : ((WithTop.some : Ordinal.{u} → WithTop Ordinal.{u}) '' S) = ∅ := by
      simp [hS]
    have htop : ord M = ⊤ := by rw [ord_def, himg, _root_.sInf_empty]
    rw [htop] at hle
    exact ((WithTop.coe_lt_top α).not_ge hle).elim

/-- Strict upper-bound characterization of `Borst.ord` below `(α : WithTop Ordinal.{u})`. -/
@[simp, grind =]
theorem ord_lt_coe_iff {M : Set (Finset L)} {α : Ordinal.{u}} :
    ord M < (α : WithTop Ordinal.{u}) ↔ ∃ β < α, HasOrdLE M β := by
  constructor
  · intro hlt
    have hne : ord M ≠ ⊤ := hlt.ne_top
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hne
    refine ⟨β, WithTop.coe_lt_coe.mp (hβ ▸ hlt), ?_⟩
    exact ord_le_coe_iff.mp (hβ ▸ le_rfl)
  · rintro ⟨β, hβα, hβ⟩
    exact (ord_le_coe_iff.mpr hβ).trans_lt (WithTop.coe_lt_coe.mpr hβα)

/-- Characterization of infinite Borst rank: `Borst.ord M = ⊤` iff no ordinal `α` satisfies
`Borst.HasOrdLE M α`. -/
@[simp]
theorem ord_eq_top_iff {M : Set (Finset L)} :
    ord M = ⊤ ↔ ∀ α : Ordinal.{u}, ¬ HasOrdLE M α := by
  rw [ord_def, sInf_eq_top]
  exact ⟨fun h α hα ↦ WithTop.coe_ne_top (h α ⟨α, hα, rfl⟩),
    by rintro h _ ⟨α, hα, rfl⟩; exact (h α hα).elim⟩

/-- If `Borst.ord M = ⊤`, then `Borst.HasOrdLE M α` fails for every ordinal `α` in any
universe. -/
theorem not_hasOrdLE_of_ord_eq_top {M : Set (Finset L)} (hM : ord M = ⊤) (α : Ordinal.{w}) :
    ¬ HasOrdLE M α := fun hα ↦
  let ⟨γ, hγ⟩ := hα.exists_ordinal
  ord_eq_top_iff.mp hM γ hγ

/-- `Borst.ord M < ⊤` iff `M` admits some ordinal bound `Borst.HasOrdLE M α`. -/
theorem ord_lt_top_iff_exists {M : Set (Finset L)} :
    ord M < ⊤ ↔ ∃ α : Ordinal.{u}, HasOrdLE M α := by
  rw [lt_top_iff_ne_top, ne_eq, ord_eq_top_iff]
  push Not
  rfl

/-- Characterization of zero Borst rank: `Borst.ord M = 0` iff `M` contains no nonempty
finset. -/
@[simp]
theorem ord_eq_zero_iff {M : Set (Finset L)} :
    ord M = 0 ↔ ∀ σ ∈ M, ¬ σ.Nonempty := by
  rw [← nonpos_iff_eq_zero, ← WithTop.coe_zero, ord_le_coe_iff, hasOrdLE_zero_iff]

/-- For a family of nonempty finsets, `Borst.ord M = 0` iff `M = ∅`. -/
theorem ord_eq_zero_iff_eq_empty {M : Set (Finset L)} (hM : ∀ σ ∈ M, σ.Nonempty) :
    ord M = 0 ↔ M = ∅ := by
  rw [ord_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h σ hσ ↦ h σ hσ (hM σ hσ), fun h σ hσ _ ↦ h σ hσ⟩

@[simp]
theorem ord_empty : ord (∅ : Set (Finset L)) = 0 := by
  rw [ord_eq_zero_iff]
  exact fun _ h ↦ h.elim

/-- `0 < Borst.ord M` iff `M` contains at least one nonempty finset. -/
theorem ord_pos_iff {M : Set (Finset L)} :
    0 < ord M ↔ ∃ σ ∈ M, σ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, ord_eq_zero_iff]
  push Not
  rfl

/-- Inductive bound characterization for active families: when `M` has a nonempty member,
`Borst.ord M ≤ α` iff `Borst.ord (Borst.deriv M {a}) < α` for all `a : L`. -/
theorem ord_le_iff_deriv_lt {M : Set (Finset L)} (hne : ∃ σ ∈ M, σ.Nonempty)
    {α : Ordinal.{u}} :
    ord M ≤ (α : WithTop Ordinal.{u}) ↔ ∀ a : L, ord (deriv M {a}) < (α : WithTop Ordinal.{u}) := by
  simp only [ord_le_coe_iff, ord_lt_coe_iff]
  exact ⟨fun h a ↦ h.deriv_singleton hne a, fun h ↦ hasOrdLE_of_forall_deriv_lt h⟩

/-- Establishing `Borst.ord M ≤ α` from strict derivative bounds `Borst.ord (M^a) < α`. -/
theorem ord_le_of_forall_deriv_lt {M : Set (Finset L)} {α : Ordinal.{u}}
    (h : ∀ a : L, ord (deriv M {a}) < (α : WithTop Ordinal.{u})) :
    ord M ≤ (α : WithTop Ordinal.{u}) := by
  rw [ord_le_coe_iff]
  exact hasOrdLE_of_forall_deriv_lt fun a ↦ ord_lt_coe_iff.mp (h a)

/-- Every singleton derivative has strictly smaller Borst ordinal than `Borst.ord M` when `M` is
active and `Borst.ord M ≤ α`. -/
theorem ord_deriv_singleton_lt_of_le {M : Set (Finset L)} (hne : ∃ σ ∈ M, σ.Nonempty)
    {α : Ordinal.{u}} (h : ord M ≤ (α : WithTop Ordinal.{u})) (a : L) :
    ord (deriv M {a}) < (α : WithTop Ordinal.{u}) :=
  (ord_le_iff_deriv_lt hne).mp h a

/-- For an active family `M`, `Borst.ord (Borst.deriv M {a}) + 1 ≤ Borst.ord M`. -/
theorem ord_deriv_singleton_add_one_le {M : Set (Finset L)} (hne : ∃ σ ∈ M, σ.Nonempty)
    (a : L) :
    ord (deriv M {a}) + 1 ≤ ord M := by
  cases hM : ord M with
  | top => exact le_top
  | coe α =>
    have hlt : ord (deriv M {a}) < (α : WithTop Ordinal.{u}) :=
      ord_deriv_singleton_lt_of_le hne (hM ▸ le_rfl) a
    obtain ⟨β, hβα, hβ⟩ := ord_lt_coe_iff.mp hlt
    have hle : ord (deriv M {a}) ≤ (β : WithTop Ordinal.{u}) := ord_le_coe_iff.mpr hβ
    have hsucc : (β : WithTop Ordinal.{u}) + 1 ≤ (α : WithTop Ordinal.{u}) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact Order.add_one_le_of_lt hβα
    exact (add_le_add hle le_rfl).trans hsucc

/-- Upper bound of `Borst.ord M` by the supremum of successor derivative ranks. -/
theorem ord_le_iSup_add_one (M : Set (Finset L)) :
    ord M ≤ ⨆ a : L, (ord (deriv M {a}) + 1) := by
  set S : WithTop Ordinal.{u} := ⨆ a : L, (ord (deriv M {a}) + 1)
  cases hS : S with
  | top => exact le_top
  | coe α =>
    refine ord_le_of_forall_deriv_lt fun a ↦ ?_
    have ha : ord (deriv M {a}) + 1 ≤ (α : WithTop Ordinal.{u}) :=
      hS ▸ le_iSup (fun b ↦ ord (deriv M {b}) + 1) a
    have hlt_top : ord (deriv M {a}) < ⊤ := by
      rw [WithTop.lt_top_iff_ne_top]
      intro htop
      rw [htop, WithTop.top_add] at ha
      exact (WithTop.coe_lt_top α).not_ge ha
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
    rw [← hβ, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at ha
    rw [← hβ, WithTop.coe_lt_coe]
    exact (lt_add_one β).trans_le ha

/-- Exact inductive supremum formula for any active family `M`:
`Borst.ord M = ⨆ a : L, (Borst.ord (Borst.deriv M {a}) + 1)`. -/
theorem ord_eq_iSup_add_one {M : Set (Finset L)} (hne : ∃ σ ∈ M, σ.Nonempty) :
    ord M = ⨆ a : L, (ord (deriv M {a}) + 1) :=
  le_antisymm (ord_le_iSup_add_one M) (iSup_le fun a ↦ ord_deriv_singleton_add_one_le hne a)

/-- Finite Borst rank characterization (`lemord0`): `Borst.ord M ≤ n` iff every nonempty member of
`M` has cardinality at most `n`. -/
theorem ord_le_nat_iff {M : Set (Finset L)} {n : ℕ} :
    ord M ≤ (n : WithTop Ordinal.{u}) ↔ ∀ σ ∈ M, σ.Nonempty → σ.card ≤ n := by
  rw [← WithTop.coe_natCast, ord_le_coe_iff, hasOrdLE_nat_iff]

/-- Exact finite Borst rank characterization: `Borst.ord M = n` iff every nonempty member of `M`
has cardinality at most `n`, and either `n = 0` or some member of `M` has cardinality `n`. -/
theorem ord_eq_nat_iff {M : Set (Finset L)} {n : ℕ} :
    ord M = (n : WithTop Ordinal.{u}) ↔
      (∀ σ ∈ M, σ.Nonempty → σ.card ≤ n) ∧ (n = 0 ∨ ∃ σ ∈ M, σ.card = n) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, ord_eq_zero_iff, nonpos_iff_eq_zero, Finset.card_eq_zero, true_or,
      and_true]
    exact ⟨fun h σ hσ hne ↦ absurd hne (h σ hσ), fun h σ hσ hne ↦ hne.ne_empty (h σ hσ hne)⟩
  | succ m =>
    constructor
    · intro h
      have hle : ∀ σ ∈ M, σ.Nonempty → σ.card ≤ m + 1 :=
        ord_le_nat_iff.mp (h ▸ le_rfl)
      refine ⟨hle, Or.inr ?_⟩
      have hnot : ¬ ord M ≤ (m : WithTop Ordinal.{u}) := by
        rw [h, ← WithTop.coe_natCast, ← WithTop.coe_natCast, WithTop.coe_le_coe, Nat.cast_le]
        omega
      rw [ord_le_nat_iff] at hnot
      push Not at hnot
      obtain ⟨σ, hσ, hσne, hgt⟩ := hnot
      have hcard := hle σ hσ hσne
      exact ⟨σ, hσ, by omega⟩
    · rintro ⟨hle, h0 | ⟨σ, hσ, hcard⟩⟩
      · exact absurd h0 (Nat.succ_ne_zero m)
      · refine le_antisymm (ord_le_nat_iff.mpr hle) ?_
        by_contra hlt
        push Not at hlt
        have hlt' : ord M < (((m + 1 : ℕ) : Ordinal.{u}) : WithTop Ordinal.{u}) := by
          simpa only [WithTop.coe_natCast] using hlt
        obtain ⟨β, hβlt, hβ⟩ := ord_lt_coe_iff.mp hlt'
        rw [Nat.cast_succ, Order.lt_add_one_iff] at hβlt
        have hle_m : ord M ≤ (m : WithTop Ordinal.{u}) := by
          rw [← WithTop.coe_natCast, ord_le_coe_iff]
          exact hβ.mono_ord hβlt
        have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
        have hle' := ord_le_nat_iff.mp hle_m σ hσ hσne
        omega

/-- Every member `σ ∈ M` bounds `Borst.ord M` from below by `σ.card`. -/
theorem card_le_ord {M : Set (Finset L)} {σ : Finset L} (hσ : σ ∈ M) :
    (σ.card : WithTop Ordinal.{u}) ≤ ord M := by
  by_cases hσne : σ.Nonempty
  · by_contra hlt
    push Not at hlt
    have hlt' : ord M < (((σ.card : ℕ) : Ordinal.{u}) : WithTop Ordinal.{u}) := by
      simpa only [WithTop.coe_natCast] using hlt
    obtain ⟨β, hβlt, hβ⟩ := ord_lt_coe_iff.mp hlt'
    obtain ⟨k, hk⟩ : ∃ k : ℕ, σ.card = k + 1 := Nat.exists_eq_succ_of_ne_zero hσne.card_pos.ne'
    rw [hk, Nat.cast_succ, Order.lt_add_one_iff] at hβlt
    have hle_k : ord M ≤ (k : WithTop Ordinal.{u}) := by
      rw [← WithTop.coe_natCast, ord_le_coe_iff]
      exact hβ.mono_ord hβlt
    have := ord_le_nat_iff.mp hle_k σ hσ hσne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hσne, Finset.card_empty, Nat.cast_zero]
    exact zero_le

/-- Monotonicity of `Borst.ord` under inclusion (`lemordsubset`). -/
@[gcongr]
theorem ord_mono {M₁ M₂ : Set (Finset L)} (h : M₁ ⊆ M₂) : ord M₁ ≤ ord M₂ := by
  cases h2 : ord M₂ with
  | top => exact le_top
  | coe α =>
    exact ord_le_coe_iff.mpr ((ord_le_coe_iff.mp (h2 ▸ le_rfl)).anti_set h)

/-- Binary union upper bound for `Borst.ord` (`lemord2`). -/
theorem ord_union_le (M₁ M₂ : Set (Finset L)) :
    ord (M₁ ∪ M₂) ≤ max (ord M₁) (ord M₂) := by
  cases h1 : ord M₁ with
  | top => simp
  | coe α₁ =>
    cases h2 : ord M₂ with
    | top => simp
    | coe α₂ =>
      have hm :
          (max (α₁ : WithTop Ordinal.{u}) α₂) =
            ((max α₁ α₂ : Ordinal.{u}) : WithTop Ordinal.{u}) :=
        (WithTop.coe_max α₁ α₂).symm
      rw [hm, ord_le_coe_iff]
      exact (ord_le_coe_iff.mp (h1 ▸ le_rfl)).union (ord_le_coe_iff.mp (h2 ▸ le_rfl))

/-- Exact binary union formula for `Borst.ord`. -/
@[simp]
theorem ord_union (M₁ M₂ : Set (Finset L)) :
    ord (M₁ ∪ M₂) = max (ord M₁) (ord M₂) :=
  le_antisymm (ord_union_le M₁ M₂)
    (max_le (ord_mono Set.subset_union_left) (ord_mono Set.subset_union_right))

/-- Finite indexed union formula for `Borst.ord`. -/
theorem ord_biUnion_finset {ι : Type*} (s : Finset ι) (M : ι → Set (Finset L)) :
    ord (⋃ i ∈ s, M i) = s.sup (fun i ↦ ord (M i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, ord_union, Finset.sup_insert, ih]

/-- Finite indexed union bound for `Borst.ord`. -/
theorem ord_biUnion_finset_le_of_forall {ι : Type*} {s : Finset ι} {M : ι → Set (Finset L)}
    {c : WithTop Ordinal.{u}} (h : ∀ i ∈ s, ord (M i) ≤ c) :
    ord (⋃ i ∈ s, M i) ≤ c := by
  rw [ord_biUnion_finset]
  exact Finset.sup_le h

/-- Finite-type indexed union formula for `Borst.ord`. -/
theorem ord_iUnion_finite {ι : Type*} [Finite ι] (M : ι → Set (Finset L)) :
    ord (⋃ i, M i) = ⨆ i, ord (M i) := by
  have hfin := Fintype.ofFinite ι
  have h1 : (⋃ i, M i) = ⋃ i ∈ (Finset.univ : Finset ι), M i := by simp
  rw [h1, ord_biUnion_finset]
  refine le_antisymm (Finset.sup_le fun i _ ↦ le_iSup (fun j ↦ ord (M j)) i) ?_
  exact iSup_le fun i ↦ Finset.le_sup (f := fun j ↦ ord (M j)) (Finset.mem_univ i)

/-- Same-universe map monotonicity (`lemord1`): if `φ : L → L'` sends active members of `M` into
`N` while preserving cardinality, then `Borst.ord M ≤ Borst.ord N`. -/
theorem ord_le_of_map {L L' : Type u} [DecidableEq L']
    {M : Set (Finset L)} {N : Set (Finset L')} (φ : L → L')
    (hφ : ∀ σ ∈ M, σ.Nonempty → σ.image φ ∈ N ∧ (σ.image φ).card = σ.card) :
    ord M ≤ ord N := by
  cases hN : ord N with
  | top => exact le_top
  | coe α =>
    exact ord_le_coe_iff.mpr ((ord_le_coe_iff.mp (hN ▸ le_rfl)).of_map φ hφ)

/-- Cross-universe map monotonicity (`lemord1`): general version for `L : Type u` and
`L' : Type v` via `Ordinal.lift`. -/
theorem ord_map_lift_le_of_map [DecidableEq L']
    {M : Set (Finset L)} {N : Set (Finset L')} (φ : L → L')
    (hφ : ∀ σ ∈ M, σ.Nonempty → σ.image φ ∈ N ∧ (σ.image φ).card = σ.card) :
    WithTop.map Ordinal.lift.{v, u} (ord M) ≤ WithTop.map Ordinal.lift.{u, v} (ord N) := by
  cases hN : ord N with
  | top => simp
  | coe α =>
    have hα : HasOrdLE N α := ord_le_coe_iff.mp (hN ▸ le_rfl)
    have hM_lift : HasOrdLE M (Ordinal.lift.{u, v} α) :=
      (hasOrdLE_lift_iff.mpr hα).of_map φ hφ
    obtain ⟨γ, hγ⟩ := hM_lift.exists_ordinal
    have hM_lt : ord M < ⊤ := (ord_le_coe_iff.mpr hγ).trans_lt (WithTop.coe_lt_top γ)
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp hM_lt.ne
    rw [← hβ, WithTop.map_coe, WithTop.map_coe, WithTop.coe_le_coe]
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδlt, hδeq⟩ := Ordinal.lt_lift_iff.mp hlt
    have hδ : HasOrdLE M δ := (hasOrdLE_lift_iff (M := M) (α := δ)).mp (hδeq ▸ hM_lift)
    have hβle : β ≤ δ := WithTop.coe_le_coe.mp (hβ ▸ ord_le_coe_iff.mpr hδ)
    exact (hβle.trans_lt hδlt).false

/-- Embedding monotonicity for `Borst.ord` (no decidable equality required). -/
theorem ord_le_of_embedding {L L' : Type u} {M : Set (Finset L)} {N : Set (Finset L')}
    (φ : L ↪ L') (hφ : ∀ σ ∈ M, σ.Nonempty → σ.map φ ∈ N) :
    ord M ≤ ord N := by
  cases hN : ord N with
  | top => exact le_top
  | coe α => exact ord_le_coe_iff.mpr ((ord_le_coe_iff.mp (hN ▸ le_rfl)).of_embedding φ hφ)

/-- Invariance of `Borst.ord` under injective elementwise maps `Finset.image φ`. -/
theorem ord_image_of_injective {L L' : Type u} [DecidableEq L'] {φ : L → L'}
    (hφ : Function.Injective φ) (M : Set (Finset L)) :
    ord (Finset.image φ '' M) = ord M := by
  refine le_antisymm ?_ ?_
  · by_cases hM : ∃ σ ∈ M, σ.Nonempty
    · obtain ⟨_, _, x₀, _⟩ := hM
      classical
      let ψ : L' → L := fun y ↦ if h : ∃ x, φ x = y then h.choose else x₀
      have hψφ : ∀ x : L, ψ (φ x) = x := fun x ↦ by
        have hex : ∃ z, φ z = φ x := ⟨x, rfl⟩
        simpa [ψ, hex] using hφ hex.choose_spec
      refine ord_le_of_map ψ ?_
      rintro _ ⟨σ, hσ, rfl⟩ _
      have hback : (σ.image φ).image ψ = σ := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rwa [hψφ]
        · intro hx
          exact ⟨φ x, ⟨x, hx, rfl⟩, hψφ x⟩
      refine ⟨?_, ?_⟩
      · rw [hback]; exact hσ
      · rw [hback, Finset.card_image_of_injective σ hφ]
    · push Not at hM
      have h0 : ord (Finset.image φ '' M) = 0 := by
        rw [ord_eq_zero_iff]
        rintro _ ⟨σ, hσ, rfl⟩ hne
        exact (Finset.image_nonempty.mp hne).ne_empty (hM σ hσ)
      rw [h0]
      exact zero_le
  · exact ord_le_of_map φ fun σ hσ _ ↦ ⟨⟨σ, hσ, rfl⟩, Finset.card_image_of_injective σ hφ⟩

/-- Invariance of `Borst.ord` under embeddings `Finset.map φ`. -/
theorem ord_map_embedding {L L' : Type u} (φ : L ↪ L') (M : Set (Finset L)) :
    ord (Finset.map φ '' M) = ord M := by
  classical
  have heq : Finset.map φ '' M = Finset.image φ '' M := by
    ext τ
    simp [Finset.map_eq_image]
  rw [heq]
  exact ord_image_of_injective φ.injective M

/-- Radul's countability theorem: if `L` is countable and `Borst.ord M ≠ ⊤`, then
`Borst.ord M < ω₁`. -/
theorem ord_lt_omega_one [Countable L] {M : Set (Finset L)} (hM : ord M ≠ ⊤) :
    ord M < ((ω₁ : Ordinal.{u}) : WithTop Ordinal.{u}) := by
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp hM
  obtain ⟨γ, hγlt, hγ⟩ := (ord_le_coe_iff.mp hα.ge).exists_lt_omega_one
  exact (ord_le_coe_iff.mpr hγ).trans_lt (WithTop.coe_lt_coe.mpr hγlt)

/-- On a finite type `L`, `Borst.ord M ≤ Fintype.card L`. -/
theorem ord_le_fintype_card [Fintype L] (M : Set (Finset L)) :
    ord M ≤ (Fintype.card L : WithTop Ordinal.{u}) :=
  ord_le_nat_iff.mpr fun σ _ _ ↦ Finset.card_le_univ σ

/-- `Borst.ord M = ⊤` iff some singleton derivative `Borst.deriv M {a}` has rank `⊤`. -/
theorem ord_eq_top_iff_exists_deriv_eq_top (M : Set (Finset L)) :
    ord M = ⊤ ↔ ∃ a : L, ord (deriv M {a}) = ⊤ := by
  constructor
  · intro htop
    by_contra hall
    push Not at hall
    have hlt : ∀ a : L, ∃ γ : Ordinal.{u}, HasOrdLE (deriv M {a}) γ := fun a ↦
      ord_lt_top_iff_exists.mp (lt_top_iff_ne_top.mpr (hall a))
    classical
    choose γ hγ using hlt
    have hMle : HasOrdLE M (⨆ a : L, (γ a + 1)) :=
      hasOrdLE_of_forall_deriv_lt fun a ↦
        ⟨γ a, (lt_add_one (γ a)).trans_le (Ordinal.le_iSup (fun b ↦ γ b + 1) a), hγ a⟩
    exact ((ord_le_coe_iff.mpr hMle).trans_lt (WithTop.coe_lt_top _)).ne htop
  · rintro ⟨a, ha⟩
    by_contra hne
    have hpos : ∃ σ ∈ M, σ.Nonempty := by
      by_contra h0
      push Not at h0
      have hemp : deriv M {a} = ∅ := by
        ext τ
        simp only [mem_deriv_singleton, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hmem⟩
        have hne_cons : (τ.cons a ‹_›).Nonempty := ⟨a, Finset.mem_cons_self a τ⟩
        exact hne_cons.ne_empty (h0 _ hmem)
      rw [hemp, ord_empty] at ha
      exact WithTop.zero_ne_top ha
    have hle := ord_deriv_singleton_add_one_le hpos a
    rw [ha, WithTop.top_add] at hle
    exact hne (top_le_iff.mp hle)

end Ord

section SpecializationsAndWitnesses

/-- The canonical relabeling `M[K]` of a family `M : Set (Finset ℕ)` along the strictly
increasing enumeration `Nat.nth (· ∈ K)` of `K : Set ℕ`. -/
noncomputable def subseq (M : Set (Finset ℕ)) (K : Set ℕ) : Set (Finset ℕ) :=
  Finset.image (Nat.nth (· ∈ K)) '' M

/-- Definitional unfolding of `Borst.subseq`. -/
theorem subseq_def (M : Set (Finset ℕ)) (K : Set ℕ) :
    subseq M K = Finset.image (Nat.nth (· ∈ K)) '' M :=
  rfl

@[simp]
theorem mem_subseq_iff {M : Set (Finset ℕ)} {K : Set ℕ} {τ : Finset ℕ} :
    τ ∈ subseq M K ↔ ∃ σ ∈ M, σ.image (Nat.nth (· ∈ K)) = τ :=
  Iff.rfl

@[simp]
theorem subseq_univ (M : Set (Finset ℕ)) : subseq M Set.univ = M := by
  have hnth : Nat.nth (fun _ : ℕ ↦ True) = id := by
    funext n
    have hc : Nat.count (fun _ : ℕ ↦ True) n = n := by
      simp [Nat.count_eq_card_filter_range]
    have h := Nat.nth_count (p := fun _ : ℕ ↦ True) trivial (n := n)
    rwa [hc] at h
  ext τ
  simp [subseq, hnth]

/-- Order-preserving relabeling invariance (`coroord`): if `K : Set ℕ` is infinite, then
`Borst.ord (Borst.subseq M K) = Borst.ord M`. -/
theorem ord_subseq (M : Set (Finset ℕ)) {K : Set ℕ} (hK : K.Infinite) :
    ord (subseq M K) = ord M := by
  have hinf : (Set.ofPred (· ∈ K)).Infinite := by
    simpa [Set.mem_ofPred_eq] using hK
  exact ord_image_of_injective (Nat.nth_injective hinf) M

/-- Invariance of `Borst.ord` under translation `· + k` on `ℕ`. -/
theorem ord_image_add (M : Set (Finset ℕ)) (k : ℕ) :
    ord (Finset.image (· + k) '' M) = ord M :=
  ord_image_of_injective (fun _ _ h ↦ Nat.add_right_cancel h) M

/-- Invariance of `Borst.ord` under exponential scaling `2 ^ ·` on `ℕ`. -/
theorem ord_image_two_pow (M : Set (Finset ℕ)) :
    ord (Finset.image (2 ^ ·) '' M) = ord M :=
  ord_image_of_injective (Nat.pow_right_injective (le_refl 2)) M

/-- Invariance of `Borst.ord` under canonical inclusion `PNat.val : ℕ+ → ℕ`. -/
theorem ord_image_pnat_val (M : Set (Finset ℕ+)) :
    ord (Finset.image PNat.val '' M) = ord M :=
  ord_image_of_injective PNat.coe_injective M

/-- Invariance of `Borst.ord` under `Nat.succPNat : ℕ → ℕ+`. -/
theorem ord_image_succPNat (M : Set (Finset ℕ)) :
    ord (Finset.image Nat.succPNat '' M) = ord M :=
  ord_image_of_injective Nat.succPNat_injective M

private theorem not_hasOrdLE_nonemptyFinsets_nat (α : Ordinal.{w}) :
    ¬ HasOrdLE (nonemptyFinsets ℕ) α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro h
    obtain ⟨β, hβα, hβ⟩ := h.deriv_singleton ⟨{0}, by simp, Finset.singleton_nonempty 0⟩ 0
    have hself : HasOrdLE (nonemptyFinsets ℕ) β := by
      refine hβ.of_map (· + 1) fun σ _ hσne ↦ ?_
      have hnot : (0 : ℕ) ∉ σ.image (· + 1) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx
        omega
      refine ⟨?_, Finset.card_image_of_injective σ (fun _ _ h ↦ by omega)⟩
      rw [mem_deriv_singleton_iff]
      exact ⟨hσne.image (· + 1), hnot, by simp [mem_nonemptyFinsets]⟩
    exact ih β hβα hself

/-- On any infinite type `L`, the full nonempty finset family `Borst.nonemptyFinsets L` has
Borst ordinal `⊤`. -/
theorem ord_nonemptyFinsets_of_infinite (L : Type u) [Infinite L] :
    ord (nonemptyFinsets L) = ⊤ := by
  rw [ord_eq_top_iff]
  intro α hα
  have hnat : HasOrdLE (nonemptyFinsets ℕ) α :=
    hα.of_embedding (Infinite.natEmbedding L) fun σ _ hσne ↦ hσne.map
  exact not_hasOrdLE_nonemptyFinsets_nat α hnat

/-- The full nonempty finset family on `ℕ` has Borst ordinal `⊤`. -/
theorem ord_nonemptyFinsets_nat : ord (nonemptyFinsets ℕ) = ⊤ :=
  ord_nonemptyFinsets_of_infinite ℕ

/-- The full nonempty finset family on `ℕ+` has Borst ordinal `⊤`. -/
theorem ord_nonemptyFinsets_pnat : ord (nonemptyFinsets ℕ+) = ⊤ :=
  ord_nonemptyFinsets_of_infinite ℕ+

/-- Borst's characterization of `Borst.ord M = ⊤` for inclusive families: `ord M = ⊤` iff `M`
contains the image of `Borst.nonemptyFinsets ℕ` along some injective sequence `f : ℕ ↪ L`. -/
theorem ord_eq_top_iff_exists_embedding {L : Type u} {M : Set (Finset L)} (hM : IsInclusive M) :
    ord M = ⊤ ↔ ∃ f : ℕ ↪ L, ∀ σ : Finset ℕ, σ.Nonempty → σ.map f ∈ M := by
  constructor
  · intro htop
    have hstep : ∀ σ : Finset L, ord (deriv M σ) = ⊤ →
        ∃ a : L, ∃ h : a ∉ σ, ord (deriv M (σ.cons a h)) = ⊤ := by
      intro σ hσ
      obtain ⟨a, ha⟩ := (ord_eq_top_iff_exists_deriv_eq_top (deriv M σ)).mp hσ
      have hnot : a ∉ σ := by
        intro haσ
        have hnd : ¬ Disjoint σ {a} := fun hdis ↦ Finset.disjoint_singleton_right.mp hdis haσ
        rw [deriv_deriv_eq_empty M hnd, ord_empty] at ha
        exact WithTop.zero_ne_top ha
      have hdis : Disjoint σ {a} := Finset.disjoint_singleton_right.mpr hnot
      refine ⟨a, hnot, ?_⟩
      rwa [← Finset.disjUnion_singleton σ a hdis, ← deriv_deriv_of_disjoint M hdis]
    classical
    let build : ℕ → {σ : Finset L // ord (deriv M σ) = ⊤} :=
      Nat.rec ⟨∅, by simpa using htop⟩ fun _ prev ↦
        ⟨prev.val.cons (hstep prev.val prev.property).choose
          (hstep prev.val prev.property).choose_spec.1,
          (hstep prev.val prev.property).choose_spec.2⟩
    let fn : ℕ → L := fun n ↦ (hstep (build n).val (build n).property).choose
    have hfn_not : ∀ n : ℕ, fn n ∉ (build n).val := fun n ↦
      (hstep (build n).val (build n).property).choose_spec.1
    have hbuild_succ : ∀ n : ℕ,
        (build (n + 1)).val = (build n).val.cons (fn n) (hfn_not n) := fun _ ↦ rfl
    have hmem_of_lt : ∀ {m n : ℕ}, m < n → fn m ∈ (build n).val := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [hbuild_succ, Finset.mem_cons]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
        · exact Or.inr (ih hlt)
        · exact Or.inl rfl
    have hinj : Function.Injective fn := by
      intro m n hmn
      rcases lt_trichotomy m n with hlt | rfl | hlt
      · exact absurd (hmn ▸ hmem_of_lt hlt) (hfn_not n)
      · rfl
      · exact absurd (hmn.symm ▸ hmem_of_lt hlt) (hfn_not m)
    have hbuild_mem : ∀ n : ℕ, (build (n + 1)).val ∈ M := by
      intro n
      have hne_deriv : (deriv M (build (n + 1)).val).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have h0 := (build (n + 1)).property
        rw [hemp, ord_empty] at h0
        exact WithTop.zero_ne_top h0
      obtain ⟨τ, hτne, hdis, hτmem⟩ := hne_deriv
      have hne_b : (build (n + 1)).val.Nonempty := ⟨fn n, hmem_of_lt (Nat.lt_succ_self n)⟩
      refine hM hτmem hne_b fun x hx ↦ ?_
      exact Finset.mem_disjUnion.mpr (Or.inr hx)
    refine ⟨⟨fn, hinj⟩, fun σ hσne ↦ ?_⟩
    let N : ℕ := σ.sup id
    have hsub : σ.map ⟨fn, hinj⟩ ⊆ (build (N + 1)).val := by
      intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      have hiN : i < N + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      exact hmem_of_lt hiN
    exact hM (hbuild_mem N) hσne.map hsub
  · rintro ⟨f, hf⟩
    rw [ord_eq_top_iff]
    intro α hα
    exact not_hasOrdLE_nonemptyFinsets_nat α (hα.of_embedding f fun σ _ hσne ↦ hf σ hσne)

/-- The canonical family of nonempty finsets of `L` with cardinality at most `n`. -/
def cardLeFamily (L : Type*) (n : ℕ) : Set (Finset L) :=
  {σ : Finset L | σ.Nonempty ∧ σ.card ≤ n}

/-- Definitional unfolding of `Borst.cardLeFamily`. -/
theorem cardLeFamily_def (L : Type*) (n : ℕ) :
    cardLeFamily L n = {σ : Finset L | σ.Nonempty ∧ σ.card ≤ n} :=
  rfl

@[simp]
theorem mem_cardLeFamily {L : Type*} {n : ℕ} {σ : Finset L} :
    σ ∈ cardLeFamily L n ↔ σ.Nonempty ∧ σ.card ≤ n :=
  Iff.rfl

/-- `Borst.cardLeFamily L n` is inclusive. -/
theorem isInclusive_cardLeFamily (L : Type*) (n : ℕ) :
    IsInclusive (cardLeFamily L n) := by
  rintro σ τ ⟨_, hcard⟩ hτ hτσ
  exact ⟨hτ, (Finset.card_le_card hτσ).trans hcard⟩

/-- Upper bound `Borst.ord (Borst.cardLeFamily L n) ≤ n`. -/
theorem ord_cardLeFamily_le (L : Type u) (n : ℕ) :
    ord (cardLeFamily L n) ≤ (n : WithTop Ordinal.{u}) :=
  ord_le_nat_iff.mpr fun _ h _ ↦ h.2

/-- On any infinite type `L`, `Borst.ord (Borst.cardLeFamily L n) = n`. -/
theorem ord_cardLeFamily_eq_of_infinite (L : Type u) [Infinite L] (n : ℕ) :
    ord (cardLeFamily L n) = (n : WithTop Ordinal.{u}) := by
  rw [ord_eq_nat_iff]
  refine ⟨fun _ h _ ↦ h.2, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Or.inl rfl
  · refine Or.inr ⟨(Finset.range n).map (Infinite.natEmbedding L), ?_, ?_⟩
    · refine ⟨⟨(Infinite.natEmbedding L) 0, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩⟩,
        ?_⟩
      simp
    · simp

/-- Exact evaluation `Borst.ord (Borst.cardLeFamily ℕ n) = n`. -/
theorem ord_cardLeFamily_nat (n : ℕ) :
    ord (cardLeFamily ℕ n) = (n : WithTop Ordinal.{0}) :=
  ord_cardLeFamily_eq_of_infinite ℕ n

/-- The Schreier family on `ℕ`: nonempty finite subsets `σ` satisfying `σ.card ≤ x + 1` for
every `x ∈ σ`. -/
def schreierFamily : Set (Finset ℕ) :=
  {σ : Finset ℕ | σ.Nonempty ∧ ∀ x ∈ σ, σ.card ≤ x + 1}

/-- Definitional unfolding of `Borst.schreierFamily`. -/
theorem schreierFamily_def :
    schreierFamily = {σ : Finset ℕ | σ.Nonempty ∧ ∀ x ∈ σ, σ.card ≤ x + 1} :=
  rfl

@[simp]
theorem mem_schreierFamily {σ : Finset ℕ} :
    σ ∈ schreierFamily ↔ σ.Nonempty ∧ ∀ x ∈ σ, σ.card ≤ x + 1 :=
  Iff.rfl

/-- `Borst.schreierFamily` is inclusive. -/
theorem isInclusive_schreierFamily : IsInclusive schreierFamily := by
  rintro σ τ ⟨_, hsch⟩ hτ hτσ
  refine ⟨hτ, fun x hx ↦ ?_⟩
  exact (Finset.card_le_card hτσ).trans (hsch x (hτσ hx))

/-- The Schreier family has Borst ordinal exactly `ω`. -/
theorem ord_schreierFamily :
    ord schreierFamily = ((ω : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  refine le_antisymm ?_ ?_
  · refine ord_le_of_forall_deriv_lt fun a ↦ ?_
    have hle : ord (deriv schreierFamily {a}) ≤ (a : WithTop Ordinal.{0}) := by
      rw [ord_le_nat_iff]
      intro τ hτ _
      rw [mem_deriv_singleton_iff] at hτ
      obtain ⟨_, ha, hcons⟩ := hτ
      have hmem := hcons.2 a (Finset.mem_insert_self a τ)
      rw [Finset.card_insert_of_notMem ha] at hmem
      omega
    exact hle.trans_lt (by
      rw [← WithTop.coe_natCast, WithTop.coe_lt_coe]
      exact Ordinal.natCast_lt_omega0 a)
  · by_contra hlt
    push Not at hlt
    obtain ⟨β, hβω, hβ⟩ := ord_lt_coe_iff.mp hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβω
    have hle : ord schreierFamily ≤ (n : WithTop Ordinal.{0}) := by
      rw [← WithTop.coe_natCast, ord_le_coe_iff]
      exact hβ
    let σ : Finset ℕ := (Finset.range (n + 1)).image (· + n)
    have hσne : σ.Nonempty :=
      ⟨n, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp⟩⟩
    have hσcard : σ.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    have hσmem : σ ∈ schreierFamily := by
      refine ⟨hσne, fun x hx ↦ ?_⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      omega
    have := ord_le_nat_iff.mp hle σ hσmem hσne
    omega

end SpecializationsAndWitnesses

end Borst
