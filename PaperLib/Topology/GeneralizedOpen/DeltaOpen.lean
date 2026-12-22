module

public import PaperLib.Topology.Separation.Semiregular
public import PaperLib.Topology.Sets.RegularClosed

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# δ-Open Sets, δ-Closed Sets, and Semiregularization Operators

This module develops Veličko's $\delta$-open and $\delta$-closed subsets and the associated
semiregularization closure and interior operators in an arbitrary topological space $X$:

1. **Regular open–closed complement duality**: $U \subseteq X$ is regular open if and only if $U^c$
   is regular closed (`TopologicalSpace.isRegularOpen_compl_iff_isRegularClosed`,
   `TopologicalSpace.isRegularClosed_compl_iff_isRegularOpen`).
2. **$\delta$-open and $\delta$-closed sets**: `TopologicalSpace.IsDeltaOpen s` (every $x \in s$
   admits a regular open neighborhood $U$ with $x \in U \subseteq s$) and
   `TopologicalSpace.IsDeltaClosed s` ($s^c$ is $\delta$-open), together with the
   openness/closedness hierarchy, stability under $\emptyset$, $X$, clopen sets, discrete spaces,
   finite intersections and arbitrary unions of $\delta$-open sets, finite unions and arbitrary
   intersections of $\delta$-closed sets, and characterization as arbitrary unions of regular open
   sets (respectively intersections of regular closed sets).
3. **Semiregularization operators**: `TopologicalSpace.deltaClosure A` (intersection of regular
   closed supersets of $A$) and `TopologicalSpace.deltaInterior A` (union of regular open subsets
   of $A$), complement duality, pointwise neighborhood characterizations, Kuratowski closure
   properties, idempotence, and lattice preservation.
4. **Semiregular coincidence and witnesses**: coincidence of $\delta$-openness, $\delta$-closure,
   and $\delta$-interior with openness, closure, and interior on semiregular spaces
   (`TopologicalSpace.IsSemiregularSpace.isDeltaOpen_iff_isOpen`,
   `TopologicalSpace.IsSemiregularSpace.deltaInterior_eq_interior`,
   `TopologicalSpace.IsSemiregularSpace.deltaClosure_eq_closure`), and separating witnesses on
   Euclidean $\mathbb{R}$ and Sierpiński space `Prop`.

## Main declarations

- `TopologicalSpace.isRegularOpen_compl_iff_isRegularClosed`,
  `TopologicalSpace.isRegularClosed_compl_iff_isRegularOpen`: complement duality between regular
  open and regular closed subsets.
- `TopologicalSpace.IsDeltaOpen`, `TopologicalSpace.isDeltaOpen_def`,
  `TopologicalSpace.isDeltaOpen_iff`: $\delta$-open subsets and their stability/hierarchy API.
- `TopologicalSpace.IsDeltaClosed`, `TopologicalSpace.isDeltaClosed_def`,
  `TopologicalSpace.isDeltaClosed_iff`: $\delta$-closed subsets and their duality/lattice API.
- `TopologicalSpace.deltaClosure`, `TopologicalSpace.deltaClosure_def`: semiregularization closure
  $\delta\text{-}\mathrm{cl}(A)$, Kuratowski axioms, and pointwise neighborhood characterizations.
- `TopologicalSpace.deltaInterior`, `TopologicalSpace.deltaInterior_def`: semiregularization
  interior $\delta\text{-}\mathrm{int}(A)$, complement duality, and intersection preservation.
- `TopologicalSpace.IsSemiregularSpace.isDeltaOpen_iff_isOpen`,
  `TopologicalSpace.IsSemiregularSpace.deltaInterior_eq_interior`,
  `TopologicalSpace.IsSemiregularSpace.deltaClosure_eq_closure`: coincidence on semiregular spaces.
- `TopologicalSpace.isDeltaOpen_Ioo_union_Ioo_real`,
  `TopologicalSpace.deltaClosure_Ioo_zero_one_real`,
  `TopologicalSpace.not_isDeltaOpen_singleton_true_prop`,
  `TopologicalSpace.deltaInterior_singleton_true_prop`,
  `TopologicalSpace.deltaClosure_singleton_true_prop`: separation witnesses on $\mathbb{R}$ and
  Sierpiński space `Prop`.

## References

* Can Dalkiran, Murad Özkoç, *On $e^*$-topological Rings*, arXiv:2402.16813 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

section RegularDuality

variable {X : Type*} [TopologicalSpace X]

/-- Complement duality for regular subsets: $s^c$ is regular open if and only if $s$ is regular
closed. -/
theorem isRegularOpen_compl_iff_isRegularClosed {s : Set X} :
    IsRegularOpen sᶜ ↔ IsRegularClosed s := by
  rw [isRegularOpen_iff, isRegularClosed_iff, closure_compl, interior_compl, compl_inj_iff]

/-- Complement duality for regular subsets: $s^c$ is regular closed if and only if $s$ is regular
open. -/
theorem isRegularClosed_compl_iff_isRegularOpen {s : Set X} :
    IsRegularClosed sᶜ ↔ IsRegularOpen s := by
  rw [← isRegularOpen_compl_iff_isRegularClosed, compl_compl]

end RegularDuality

section DeltaOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\delta$-open** if every point $x \in s$
belongs to some regular open subset $U \subseteq s$. -/
def IsDeltaOpen (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ s

/-- Explicit equational unfolding of `TopologicalSpace.IsDeltaOpen`. -/
lemma isDeltaOpen_def (s : Set X) :
    IsDeltaOpen s = (∀ x ∈ s, ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ s) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDeltaOpen`. -/
@[simp, grind =]
lemma isDeltaOpen_iff {s : Set X} :
    IsDeltaOpen s ↔ ∀ x ∈ s, ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ s :=
  Iff.rfl

/-- Every regular open subset of a topological space is $\delta$-open. -/
theorem IsRegularOpen.isDeltaOpen {U : Set X} (hU : IsRegularOpen U) : IsDeltaOpen U :=
  fun _ hx ↦ ⟨U, hU, hx, Subset.rfl⟩

/-- Every $\delta$-open subset of a topological space is open. -/
theorem IsDeltaOpen.isOpen {s : Set X} (hs : IsDeltaOpen s) : IsOpen s :=
  isOpen_iff_forall_mem_open.mpr fun x hx ↦
    let ⟨U, hU, hxU, hUs⟩ := hs x hx
    ⟨U, hUs, hU.isOpen, hxU⟩

/-- The empty subset of a topological space is $\delta$-open. -/
theorem isDeltaOpen_empty : IsDeltaOpen (∅ : Set X) :=
  isRegularOpen_empty.isDeltaOpen

/-- The whole space `Set.univ` is $\delta$-open. -/
theorem isDeltaOpen_univ : IsDeltaOpen (Set.univ : Set X) :=
  isRegularOpen_univ.isDeltaOpen

/-- Every clopen subset of a topological space is $\delta$-open. -/
theorem _root_.IsClopen.isDeltaOpen {s : Set X} (hs : IsClopen s) : IsDeltaOpen s :=
  hs.isRegularOpen.isDeltaOpen

/-- In a discrete topological space, every subset is $\delta$-open. -/
theorem isDeltaOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsDeltaOpen s :=
  (isClopen_discrete s).isDeltaOpen

/-- The intersection of two $\delta$-open subsets is $\delta$-open. -/
theorem IsDeltaOpen.inter {s t : Set X} (hs : IsDeltaOpen s) (ht : IsDeltaOpen t) :
    IsDeltaOpen (s ∩ t) := by
  intro x hx
  obtain ⟨U, hU, hxU, hUs⟩ := hs x hx.1
  obtain ⟨V, hV, hxV, hVt⟩ := ht x hx.2
  exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, inter_subset_inter hUs hVt⟩

/-- An arbitrary union of $\delta$-open subsets is $\delta$-open. -/
theorem IsDeltaOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsDeltaOpen s) :
    IsDeltaOpen (⋃₀ S) := by
  intro x hx
  obtain ⟨s, hsS, hxs⟩ := hx
  obtain ⟨U, hU, hxU, hUs⟩ := hS s hsS x hxs
  exact ⟨U, hU, hxU, hUs.trans (subset_sUnion_of_mem hsS)⟩

/-- An indexed union of $\delta$-open subsets is $\delta$-open. -/
theorem IsDeltaOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsDeltaOpen (s i)) :
    IsDeltaOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsDeltaOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $\delta$-open subsets is $\delta$-open. -/
theorem IsDeltaOpen.union {s t : Set X} (hs : IsDeltaOpen s) (ht : IsDeltaOpen t) :
    IsDeltaOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsDeltaOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- A subset $s \subseteq X$ is $\delta$-open if and only if it is a union of regular open
subsets of $X$. -/
theorem isDeltaOpen_iff_exists_sUnion_isRegularOpen {s : Set X} :
    IsDeltaOpen s ↔ ∃ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsRegularOpen U) ∧ s = ⋃₀ 𝒰 := by
  refine ⟨fun hs ↦ ⟨{U : Set X | IsRegularOpen U ∧ U ⊆ s}, fun _ h ↦ h.1, ?_⟩, ?_⟩
  · refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ h ↦ h.2)
    obtain ⟨U, hU, hxU, hUs⟩ := hs x hx
    exact ⟨U, ⟨hU, hUs⟩, hxU⟩
  · rintro ⟨𝒰, h𝒰, rfl⟩
    exact IsDeltaOpen.sUnion fun U hU ↦ (h𝒰 U hU).isDeltaOpen

end DeltaOpen

section DeltaClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\delta$-closed** if its complement $s^c$
is $\delta$-open. -/
def IsDeltaClosed (s : Set X) : Prop :=
  IsDeltaOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsDeltaClosed`. -/
lemma isDeltaClosed_def (s : Set X) : IsDeltaClosed s = IsDeltaOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDeltaClosed`. -/
@[simp, grind =]
lemma isDeltaClosed_iff {s : Set X} : IsDeltaClosed s ↔ IsDeltaOpen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $\delta$-open if and only if $s$ is $\delta$-closed. -/
theorem isDeltaOpen_compl_iff {s : Set X} : IsDeltaOpen sᶜ ↔ IsDeltaClosed s :=
  Iff.rfl

/-- A complement $s^c$ is $\delta$-closed if and only if $s$ is $\delta$-open. -/
theorem isDeltaClosed_compl_iff {s : Set X} : IsDeltaClosed sᶜ ↔ IsDeltaOpen s := by
  rw [isDeltaClosed_iff, compl_compl]

/-- Every $\delta$-closed subset of a topological space is closed. -/
theorem IsDeltaClosed.isClosed {s : Set X} (hs : IsDeltaClosed s) : IsClosed s :=
  isOpen_compl_iff.mp (isDeltaClosed_iff.mp hs).isOpen

/-- Every regular closed subset of a topological space is $\delta$-closed. -/
theorem IsRegularClosed.isDeltaClosed {s : Set X} (hs : IsRegularClosed s) : IsDeltaClosed s :=
  isDeltaClosed_iff.mpr (isRegularOpen_compl_iff_isRegularClosed.mpr hs).isDeltaOpen

/-- The empty subset of a topological space is $\delta$-closed. -/
theorem isDeltaClosed_empty : IsDeltaClosed (∅ : Set X) :=
  isRegularClosed_empty.isDeltaClosed

/-- The whole space `Set.univ` is $\delta$-closed. -/
theorem isDeltaClosed_univ : IsDeltaClosed (Set.univ : Set X) :=
  isRegularClosed_univ.isDeltaClosed

/-- Every clopen subset of a topological space is $\delta$-closed. -/
theorem _root_.IsClopen.isDeltaClosed {s : Set X} (hs : IsClopen s) : IsDeltaClosed s :=
  (IsClopen.isRegularClosed hs).isDeltaClosed

/-- In a discrete topological space, every subset is $\delta$-closed. -/
theorem isDeltaClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsDeltaClosed s :=
  (isClopen_discrete s).isDeltaClosed

/-- The union of two $\delta$-closed subsets is $\delta$-closed. -/
theorem IsDeltaClosed.union {s t : Set X} (hs : IsDeltaClosed s) (ht : IsDeltaClosed t) :
    IsDeltaClosed (s ∪ t) := by
  rw [isDeltaClosed_iff, compl_union]
  exact (isDeltaClosed_iff.mp hs).inter (isDeltaClosed_iff.mp ht)

/-- The intersection of two $\delta$-closed subsets is $\delta$-closed. -/
theorem IsDeltaClosed.inter {s t : Set X} (hs : IsDeltaClosed s) (ht : IsDeltaClosed t) :
    IsDeltaClosed (s ∩ t) := by
  rw [isDeltaClosed_iff, compl_inter]
  exact (isDeltaClosed_iff.mp hs).union (isDeltaClosed_iff.mp ht)

/-- An arbitrary intersection of $\delta$-closed subsets is $\delta$-closed. -/
theorem IsDeltaClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsDeltaClosed s) :
    IsDeltaClosed (⋂₀ S) := by
  rw [isDeltaClosed_iff, compl_sInter]
  exact IsDeltaOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isDeltaClosed_iff.mp (hS s hsS)

/-- An indexed intersection of $\delta$-closed subsets is $\delta$-closed. -/
theorem IsDeltaClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsDeltaClosed (s i)) :
    IsDeltaClosed (⋂ i, s i) := by
  rw [isDeltaClosed_iff, compl_iInter]
  exact IsDeltaOpen.iUnion fun i ↦ isDeltaClosed_iff.mp (hs i)

/-- A subset $s \subseteq X$ is $\delta$-closed if and only if it is an intersection of regular
closed subsets of $X$. -/
theorem isDeltaClosed_iff_exists_sInter_isRegularClosed {s : Set X} :
    IsDeltaClosed s ↔ ∃ S : Set (Set X), (∀ F ∈ S, IsRegularClosed F) ∧ s = ⋂₀ S := by
  refine ⟨fun hs ↦ ?_,
    fun ⟨S, hS, hEq⟩ ↦ hEq ▸ IsDeltaClosed.sInter fun F hF ↦ (hS F hF).isDeltaClosed⟩
  obtain ⟨𝒰, h𝒰, hs_eq⟩ := isDeltaOpen_iff_exists_sUnion_isRegularOpen.mp (isDeltaClosed_iff.mp hs)
  refine ⟨compl '' 𝒰, ?_, ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact isRegularClosed_compl_iff_isRegularOpen.mpr (h𝒰 U hU)
  · rw [← compl_sUnion, ← hs_eq, compl_compl]

end DeltaClosed

section DeltaClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **$\delta$-closure** $\delta\text{-}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all regular closed subsets of $X$ containing $A$. -/
def deltaClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsRegularClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.deltaClosure`. -/
lemma deltaClosure_def (A : Set X) :
    deltaClosure A = ⋂₀ {F : Set X | IsRegularClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $\delta$-closure. -/
theorem subset_deltaClosure {A : Set X} : A ⊆ deltaClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The topological closure $\overline{A}$ is contained in $\delta\text{-}\mathrm{cl}(A)$. -/
theorem closure_subset_deltaClosure {A : Set X} : closure A ⊆ deltaClosure A :=
  subset_sInter fun _ hF ↦ closure_minimal hF.2 hF.1.isClosed

/-- Monotonicity of $\delta\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem deltaClosure_mono {A B : Set X} (h : A ⊆ B) : deltaClosure A ⊆ deltaClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, $\delta\text{-}\mathrm{cl}(A)$ is $\delta$-closed. -/
theorem isDeltaClosed_deltaClosure {A : Set X} : IsDeltaClosed (deltaClosure A) :=
  IsDeltaClosed.sInter fun _ hF ↦ hF.1.isDeltaClosed

/-- For every subset $A \subseteq X$, $\delta\text{-}\mathrm{cl}(A)$ is closed. -/
theorem isClosed_deltaClosure {A : Set X} : IsClosed (deltaClosure A) :=
  isDeltaClosed_deltaClosure.isClosed

/-- A point $x \in X$ lies in $\delta\text{-}\mathrm{cl}(A)$ if and only if every regular open
neighborhood of $x$ meets $A$. -/
theorem mem_deltaClosure_iff_forall_isRegularOpen {x : X} {A : Set X} :
    x ∈ deltaClosure A ↔ ∀ U : Set X, IsRegularOpen U → x ∈ U → (U ∩ A).Nonempty := by
  refine ⟨fun hx U hU hxU ↦ ?_, fun h ↦ mem_sInter.mpr fun F ⟨hF, hAF⟩ ↦ ?_⟩
  · by_contra hne
    have hsub : A ⊆ Uᶜ := fun y hyA hyU ↦ hne ⟨y, hyU, hyA⟩
    have hxUc : x ∈ Uᶜ :=
      mem_sInter.mp hx Uᶜ ⟨isRegularClosed_compl_iff_isRegularOpen.mpr hU, hsub⟩
    exact hxUc hxU
  · by_contra hxF
    obtain ⟨y, hyFc, hyA⟩ := h Fᶜ (isRegularOpen_compl_iff_isRegularClosed.mpr hF) hxF
    exact hyFc (hAF hyA)

/-- A point $x \in X$ lies in $\delta\text{-}\mathrm{cl}(A)$ if and only if every $\delta$-open
neighborhood of $x$ meets $A$. -/
theorem mem_deltaClosure_iff_forall_isDeltaOpen {x : X} {A : Set X} :
    x ∈ deltaClosure A ↔ ∀ U : Set X, IsDeltaOpen U → x ∈ U → (U ∩ A).Nonempty := by
  refine ⟨fun hx U hU hxU ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, hV, hxV, hVU⟩ := hU x hxU
    exact (mem_deltaClosure_iff_forall_isRegularOpen.mp hx V hV hxV).mono
      (inter_subset_inter_left A hVU)
  · exact mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hxU ↦ h U hU.isDeltaOpen hxU

/-- If $A \subseteq X$ is $\delta$-closed, then $\delta\text{-}\mathrm{cl}(A) = A$. -/
theorem IsDeltaClosed.deltaClosure_eq {A : Set X} (hA : IsDeltaClosed A) :
    deltaClosure A = A := by
  refine Subset.antisymm (fun x hx ↦ ?_) subset_deltaClosure
  by_contra hxA
  obtain ⟨y, hyAc, hyA⟩ :=
    mem_deltaClosure_iff_forall_isDeltaOpen.mp hx Aᶜ (isDeltaClosed_iff.mp hA) hxA
  exact hyAc hyA

/-- A subset $A \subseteq X$ equals $\delta\text{-}\mathrm{cl}(A)$ if and only if $A$ is
$\delta$-closed. -/
theorem deltaClosure_eq_self_iff {A : Set X} : deltaClosure A = A ↔ IsDeltaClosed A :=
  ⟨fun h ↦ h ▸ isDeltaClosed_deltaClosure, IsDeltaClosed.deltaClosure_eq⟩

/-- Idempotence of the $\delta$-closure operator:
$\delta\text{-}\mathrm{cl}(\delta\text{-}\mathrm{cl}(A)) = \delta\text{-}\mathrm{cl}(A)$. -/
theorem deltaClosure_idem {A : Set X} : deltaClosure (deltaClosure A) = deltaClosure A :=
  isDeltaClosed_deltaClosure.deltaClosure_eq

/-- $\delta\text{-}\mathrm{cl}(A)$ is the smallest $\delta$-closed subset containing $A$. -/
theorem deltaClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsDeltaClosed F) :
    deltaClosure A ⊆ F :=
  (deltaClosure_mono hAF).trans hF.deltaClosure_eq.subset

/-- Groundedness of $\delta$-closure: $\delta\text{-}\mathrm{cl}(\emptyset) = \emptyset$. -/
@[simp, grind =]
theorem deltaClosure_empty : deltaClosure (∅ : Set X) = ∅ :=
  isDeltaClosed_empty.deltaClosure_eq

/-- Preservation of `Set.univ` under $\delta$-closure:
$\delta\text{-}\mathrm{cl}(X) = X$. -/
@[simp, grind =]
theorem deltaClosure_univ : deltaClosure (Set.univ : Set X) = Set.univ :=
  isDeltaClosed_univ.deltaClosure_eq

/-- Binary union additivity of $\delta$-closure:
$\delta\text{-}\mathrm{cl}(A \cup B) = \delta\text{-}\mathrm{cl}(A) \cup
\delta\text{-}\mathrm{cl}(B)$. -/
theorem deltaClosure_union {A B : Set X} :
    deltaClosure (A ∪ B) = deltaClosure A ∪ deltaClosure B :=
  Subset.antisymm
    (deltaClosure_minimal
      (union_subset (subset_deltaClosure.trans subset_union_left)
        (subset_deltaClosure.trans subset_union_right))
      (isDeltaClosed_deltaClosure.union isDeltaClosed_deltaClosure))
    (union_subset (deltaClosure_mono subset_union_left) (deltaClosure_mono subset_union_right))

end DeltaClosure

section DeltaInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **$\delta$-interior** $\delta\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the
union of all regular open subsets of $X$ contained in $A$. -/
def deltaInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsRegularOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.deltaInterior`. -/
lemma deltaInterior_def (A : Set X) :
    deltaInterior A = ⋃₀ {U : Set X | IsRegularOpen U ∧ U ⊆ A} :=
  rfl

/-- The $\delta$-interior $\delta\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem deltaInterior_subset {A : Set X} : deltaInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The $\delta$-interior $\delta\text{-}\mathrm{int}(A)$ is contained in the topological interior
$\mathrm{int}(A)$. -/
theorem deltaInterior_subset_interior {A : Set X} : deltaInterior A ⊆ interior A :=
  sUnion_subset fun _ hU ↦ interior_maximal hU.2 hU.1.isOpen

/-- Monotonicity of $\delta\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem deltaInterior_mono {A B : Set X} (h : A ⊆ B) : deltaInterior A ⊆ deltaInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, $\delta\text{-}\mathrm{int}(A)$ is $\delta$-open. -/
theorem isDeltaOpen_deltaInterior {A : Set X} : IsDeltaOpen (deltaInterior A) :=
  IsDeltaOpen.sUnion fun _ hU ↦ hU.1.isDeltaOpen

/-- For every subset $A \subseteq X$, $\delta\text{-}\mathrm{int}(A)$ is open. -/
theorem isOpen_deltaInterior {A : Set X} : IsOpen (deltaInterior A) :=
  isDeltaOpen_deltaInterior.isOpen

/-- A point $x \in X$ lies in $\delta\text{-}\mathrm{int}(A)$ if and only if there exists a regular
open set $U$ with $x \in U \subseteq A$. -/
theorem mem_deltaInterior_iff_exists_isRegularOpen {x : X} {A : Set X} :
    x ∈ deltaInterior A ↔ ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩, fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- A point $x \in X$ lies in $\delta\text{-}\mathrm{int}(A)$ if and only if there exists a
$\delta$-open set $U$ with $x \in U \subseteq A$. -/
theorem mem_deltaInterior_iff_exists_isDeltaOpen {x : X} {A : Set X} :
    x ∈ deltaInterior A ↔ ∃ U : Set X, IsDeltaOpen U ∧ x ∈ U ∧ U ⊆ A := by
  refine ⟨fun hx ↦ ⟨deltaInterior A, isDeltaOpen_deltaInterior, hx, deltaInterior_subset⟩, ?_⟩
  rintro ⟨U, hU, hxU, hUA⟩
  obtain ⟨V, hV, hxV, hVU⟩ := hU x hxU
  exact mem_deltaInterior_iff_exists_isRegularOpen.mpr ⟨V, hV, hxV, hVU.trans hUA⟩

/-- If $A \subseteq X$ is $\delta$-open, then $\delta\text{-}\mathrm{int}(A) = A$. -/
theorem IsDeltaOpen.deltaInterior_eq {A : Set X} (hA : IsDeltaOpen A) :
    deltaInterior A = A :=
  Subset.antisymm deltaInterior_subset
    fun x hx ↦ mem_deltaInterior_iff_exists_isRegularOpen.mpr (hA x hx)

/-- A subset $A \subseteq X$ equals $\delta\text{-}\mathrm{int}(A)$ if and only if $A$ is
$\delta$-open. -/
theorem deltaInterior_eq_self_iff {A : Set X} : deltaInterior A = A ↔ IsDeltaOpen A :=
  ⟨fun h ↦ h ▸ isDeltaOpen_deltaInterior, IsDeltaOpen.deltaInterior_eq⟩

/-- Idempotence of the $\delta$-interior operator:
$\delta\text{-}\mathrm{int}(\delta\text{-}\mathrm{int}(A)) = \delta\text{-}\mathrm{int}(A)$. -/
theorem deltaInterior_idem {A : Set X} : deltaInterior (deltaInterior A) = deltaInterior A :=
  isDeltaOpen_deltaInterior.deltaInterior_eq

/-- $\delta\text{-}\mathrm{int}(A)$ is the largest $\delta$-open subset contained in $A$. -/
theorem deltaInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsDeltaOpen U) :
    U ⊆ deltaInterior A :=
  hU.deltaInterior_eq ▸ deltaInterior_mono hUA

/-- Complement duality: $(\delta\text{-}\mathrm{int}(A))^c = \delta\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_deltaInterior {A : Set X} : (deltaInterior A)ᶜ = deltaClosure Aᶜ := by
  rw [deltaInterior_def, deltaClosure_def, compl_sUnion]
  congr 1
  ext F
  constructor
  · rintro ⟨U, ⟨hU, hUA⟩, rfl⟩
    exact ⟨isRegularClosed_compl_iff_isRegularOpen.mpr hU, compl_subset_compl.mpr hUA⟩
  · rintro ⟨hF, hAF⟩
    refine ⟨Fᶜ, ⟨isRegularOpen_compl_iff_isRegularClosed.mpr hF, ?_⟩, compl_compl F⟩
    simpa only [compl_compl] using compl_subset_compl.mpr hAF

/-- Complement duality: $(\delta\text{-}\mathrm{cl}(A))^c = \delta\text{-}\mathrm{int}(A^c)$. -/
theorem compl_deltaClosure {A : Set X} : (deltaClosure A)ᶜ = deltaInterior Aᶜ := by
  have h := congrArg compl (compl_deltaInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $\delta\text{-}\mathrm{int}(A^c) = (\delta\text{-}\mathrm{cl}(A))^c$. -/
theorem deltaInterior_compl {A : Set X} : deltaInterior Aᶜ = (deltaClosure A)ᶜ :=
  compl_deltaClosure.symm

/-- Complement duality: $\delta\text{-}\mathrm{cl}(A^c) = (\delta\text{-}\mathrm{int}(A))^c$. -/
theorem deltaClosure_compl {A : Set X} : deltaClosure Aᶜ = (deltaInterior A)ᶜ :=
  compl_deltaInterior.symm

/-- The $\delta$-interior of the empty set is empty. -/
@[simp, grind =]
theorem deltaInterior_empty : deltaInterior (∅ : Set X) = ∅ :=
  isDeltaOpen_empty.deltaInterior_eq

/-- The $\delta$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem deltaInterior_univ : deltaInterior (Set.univ : Set X) = Set.univ :=
  isDeltaOpen_univ.deltaInterior_eq

/-- Binary intersection preservation for $\delta$-interior:
$\delta\text{-}\mathrm{int}(A \cap B) = \delta\text{-}\mathrm{int}(A) \cap
\delta\text{-}\mathrm{int}(B)$. -/
theorem deltaInterior_inter {A B : Set X} :
    deltaInterior (A ∩ B) = deltaInterior A ∩ deltaInterior B :=
  Subset.antisymm
    (subset_inter (deltaInterior_mono inter_subset_left) (deltaInterior_mono inter_subset_right))
    (deltaInterior_maximal (inter_subset_inter deltaInterior_subset deltaInterior_subset)
      (isDeltaOpen_deltaInterior.inter isDeltaOpen_deltaInterior))

end DeltaInterior

section SemiregularCoincidence

variable {X : Type*} [TopologicalSpace X]

/-- In a semiregular space, a subset is $\delta$-open if and only if it is open. -/
theorem IsSemiregularSpace.isDeltaOpen_iff_isOpen [hX : IsSemiregularSpace X] {s : Set X} :
    IsDeltaOpen s ↔ IsOpen s := by
  refine ⟨IsDeltaOpen.isOpen, fun hs x hx ↦ ?_⟩
  exact isSemiregularSpace_iff_exists_isRegularOpen.mp hX x s (hs.mem_nhds hx)

/-- In a semiregular space, a subset is $\delta$-closed if and only if it is closed. -/
theorem IsSemiregularSpace.isDeltaClosed_iff_isClosed [IsSemiregularSpace X] {s : Set X} :
    IsDeltaClosed s ↔ IsClosed s := by
  rw [isDeltaClosed_iff, IsSemiregularSpace.isDeltaOpen_iff_isOpen, isOpen_compl_iff]

/-- In a semiregular space, $\delta\text{-}\mathrm{int}(A) = \mathrm{int}(A)$ for every
subset $A \subseteq X$. -/
theorem IsSemiregularSpace.deltaInterior_eq_interior [IsSemiregularSpace X] {A : Set X} :
    deltaInterior A = interior A :=
  Subset.antisymm deltaInterior_subset_interior
    (deltaInterior_maximal interior_subset
      (IsSemiregularSpace.isDeltaOpen_iff_isOpen.mpr isOpen_interior))

/-- In a semiregular space, $\delta\text{-}\mathrm{cl}(A) = \mathrm{cl}(A)$ for every
subset $A \subseteq X$. -/
theorem IsSemiregularSpace.deltaClosure_eq_closure [IsSemiregularSpace X] {A : Set X} :
    deltaClosure A = closure A := by
  rw [← compl_inj_iff, compl_deltaClosure, IsSemiregularSpace.deltaInterior_eq_interior,
    interior_compl]

end SemiregularCoincidence

section Witnesses

open Filter Topology

/-- On Euclidean $\mathbb{R}$, the punctured union $(0, 1) \cup (1, 2)$ is $\delta$-open
(though not regular open, see `TopologicalSpace.not_isRegularOpen_Ioo_union_Ioo`). -/
theorem isDeltaOpen_Ioo_union_Ioo_real :
    IsDeltaOpen (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 2) :=
  (isRegularOpen_Ioo zero_lt_one).isDeltaOpen.union (isRegularOpen_Ioo one_lt_two).isDeltaOpen

/-- On Euclidean $\mathbb{R}$, $\delta\text{-}\mathrm{cl}((0, 1)) = [0, 1]$. -/
theorem deltaClosure_Ioo_zero_one_real :
    deltaClosure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 := by
  rw [IsSemiregularSpace.deltaClosure_eq_closure, closure_Ioo zero_ne_one]

private lemma eq_empty_or_univ_of_isRegularOpen_prop {U : Set Prop} (hU : IsRegularOpen U) :
    U = ∅ ∨ U = Set.univ := by
  rcases eq_empty_or_nonempty U with rfl | ⟨p, hp⟩
  · exact Or.inl rfl
  · refine Or.inr ?_
    have hT : True ∈ U := by
      by_cases hpT : p
      · exact eq_true hpT ▸ hp
      · have hU_nhds : U ∈ 𝓝 False := hU.isOpen.mem_nhds (eq_false hpT ▸ hp)
        rw [nhds_false, Filter.mem_top] at hU_nhds
        exact hU_nhds.symm ▸ trivial
    have hcl : closure U = Set.univ := by
      ext q
      simp only [Set.mem_univ, iff_true]
      by_cases hq : q
      · exact subset_closure (eq_true hq ▸ hT)
      · rw [mem_closure_iff_nhds]
        intro V hV
        rw [eq_false hq, nhds_false, Filter.mem_top] at hV
        exact ⟨True, hV.symm ▸ trivial, hT⟩
    rw [← hU.interior_closure, hcl, interior_univ]

/-- On Sierpiński space `Prop`, the open singleton `{True}` is not $\delta$-open. -/
theorem not_isDeltaOpen_singleton_true_prop : ¬ IsDeltaOpen ({True} : Set Prop) := by
  intro h
  obtain ⟨U, hU, hTU, hUsub⟩ := h True rfl
  rcases eq_empty_or_univ_of_isRegularOpen_prop hU with rfl | rfl
  · exact hTU
  · exact absurd (hUsub (Set.mem_univ False)) (by simp)

/-- On Sierpiński space `Prop`, $\delta\text{-}\mathrm{int}(\{True\}) = \emptyset$. -/
theorem deltaInterior_singleton_true_prop : deltaInterior ({True} : Set Prop) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hUsub⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hx
  rcases eq_empty_or_univ_of_isRegularOpen_prop hU with rfl | rfl
  · exact hxU
  · exact absurd (hUsub (Set.mem_univ False)) (by simp)

/-- On Sierpiński space `Prop`, $\delta\text{-}\mathrm{cl}(\{True\}) = \mathrm{univ}$. -/
theorem deltaClosure_singleton_true_prop : deltaClosure ({True} : Set Prop) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  refine mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hxU ↦ ?_
  rcases eq_empty_or_univ_of_isRegularOpen_prop hU with rfl | rfl
  · exact False.elim hxU
  · exact ⟨True, Set.mem_univ True, rfl⟩

end Witnesses

end TopologicalSpace
