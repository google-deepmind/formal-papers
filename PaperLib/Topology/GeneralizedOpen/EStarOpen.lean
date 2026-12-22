module

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen

import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# β-Open Sets, e*-Open Sets, and e*-Continuity

This module develops Abd El-Monsef–El-Deeb–Mahmoud $\beta$-open (semi-preopen) subsets, Ekici's
$e^*$-open subsets, their dual closedness/closure/interior operators, $e^*$-continuous maps, and
strict separation witnesses in an arbitrary topological space $X$:

1. **$\beta$-open and $\beta$-closed sets, $\beta$-closure, and $\beta$-interior**:
   `TopologicalSpace.IsBetaOpen s` ($s \subseteq \overline{\mathrm{int}(\overline{s})}$) and
   `TopologicalSpace.IsBetaClosed s` ($s^c$ is $\beta$-open), stability under openness/closedness,
   discrete spaces, arbitrary unions (for $\beta$-open) and arbitrary intersections (for
   $\beta$-closed), the interior-closure-interior characterization of $\beta$-closedness, and the
   operators `TopologicalSpace.betaClosure` and `TopologicalSpace.betaInterior` with complement
   duality, pointwise characterizations, monotonicity, and idempotence.
2. **$e^*$-open and $e^*$-closed sets, $e^*$-closure, and $e^*$-interior**:
   `TopologicalSpace.IsEStarOpen s`
   ($s \subseteq \overline{\mathrm{int}(\delta\text{-}\mathrm{cl}(s))}$) and
   `TopologicalSpace.IsEStarClosed s` ($s^c$ is $e^*$-open), hierarchy inclusions
   $\mathrm{open} \implies \beta\text{-open} \implies e^*\text{-open}$, the characterization
   $A \text{ is } e^*\text{-closed} \iff$
   $\mathrm{int}(\overline{\delta\text{-}\mathrm{int}(A)}) \subseteq A$,
   arbitrary union/intersection stability, and the operators `TopologicalSpace.eStarClosure` and
   `TopologicalSpace.eStarInterior` with complement duality, pointwise neighborhood
   characterizations, inclusion chain, minimality/maximality, and idempotence.
3. **$e^*$-continuity**: `TopologicalSpace.EStarContinuous f` ($f^{-1}(V)$ is $e^*$-open for every
   open $V \subseteq Y$), implication from ordinary continuity, closed-set preimage
   characterization, pointwise $e^*$-open neighborhood characterization, and closure-image
   characterization $f(e^*\text{-}\mathrm{cl}(A)) \subseteq \overline{f(A)}$.
4. **Strict separation witnesses**: on Euclidean $\mathbb{R}$, $\mathbb{Q}$ is $\beta$-open (hence
   $e^*$-open) without being open; on the four-point chain space `WithTopology (Fin 4)
   fin4ChainTopology` with open sets $\{\emptyset, \{0\}, \{0, 1\}, \mathrm{univ}\}$, $\{1\}$ is
   $e^*$-open without being $\beta$-open.

## Main declarations

- `TopologicalSpace.IsBetaOpen`, `TopologicalSpace.isBetaOpen_def`,
  `TopologicalSpace.isBetaOpen_iff`: $\beta$-open (semi-preopen) subsets and union/hierarchy API.
- `TopologicalSpace.IsBetaClosed`, `TopologicalSpace.isBetaClosed_def`,
  `TopologicalSpace.isBetaClosed_iff`,
  `TopologicalSpace.isBetaClosed_iff_interior_closure_interior_subset`: $\beta$-closed subsets and
  intersection/duality API.
- `TopologicalSpace.betaClosure`, `TopologicalSpace.betaClosure_def`,
  `TopologicalSpace.betaInterior`, `TopologicalSpace.betaInterior_def`: $\beta$-closure and
  $\beta$-interior operators, complement duality, and pointwise characterizations.
- `TopologicalSpace.IsEStarOpen`, `TopologicalSpace.isEStarOpen_def`,
  `TopologicalSpace.isEStarOpen_iff`: $e^*$-open subsets and union/hierarchy API.
- `TopologicalSpace.IsEStarClosed`, `TopologicalSpace.isEStarClosed_def`,
  `TopologicalSpace.isEStarClosed_iff`,
  `TopologicalSpace.isEStarClosed_iff_interior_closure_deltaInterior_subset`: $e^*$-closed subsets
  and intersection/duality API.
- `TopologicalSpace.eStarClosure`, `TopologicalSpace.eStarClosure_def`,
  `TopologicalSpace.eStarInterior`, `TopologicalSpace.eStarInterior_def`: $e^*$-closure and
  $e^*$-interior operators, complement duality, inclusion chain, and minimality/maximality.
- `TopologicalSpace.EStarContinuous`, `TopologicalSpace.eStarContinuous_def`,
  `TopologicalSpace.eStarContinuous_iff`, `Continuous.eStarContinuous`,
  `TopologicalSpace.eStarContinuous_iff_isClosed`,
  `TopologicalSpace.eStarContinuous_iff_forall_exists`,
  `TopologicalSpace.eStarContinuous_iff_eStarClosure_preimage`: $e^*$-continuous maps and
  characterizations.
- `TopologicalSpace.isBetaOpen_rat_real`, `TopologicalSpace.not_isOpen_rat_real`,
  `TopologicalSpace.fin4ChainTopology`, `TopologicalSpace.isEStarOpen_singleton_one_fin4`,
  `TopologicalSpace.not_isBetaOpen_singleton_one_fin4`: strict separation witnesses.

## References

* Can Dalkiran, Murad Özkoç, *On $e^*$-topological Rings*, arXiv:2402.16813 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

private lemma compl_sUnion_pred {X : Type*} {P Q : Set X → Prop}
    (hPQ : ∀ F : Set X, Q F ↔ P Fᶜ) (A : Set X) :
    (⋃₀ {U : Set X | P U ∧ U ⊆ A})ᶜ = ⋂₀ {F : Set X | Q F ∧ Aᶜ ⊆ F} := by
  rw [compl_sUnion]
  congr 1
  ext F
  constructor
  · rintro ⟨U, ⟨hU, hUA⟩, rfl⟩
    exact ⟨(hPQ Uᶜ).mpr (by simpa only [compl_compl] using hU), compl_subset_compl.mpr hUA⟩
  · rintro ⟨hF, hAF⟩
    refine ⟨Fᶜ, ⟨(hPQ F).mp hF, ?_⟩, compl_compl F⟩
    simpa only [compl_compl] using compl_subset_compl.mpr hAF

section BetaOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\beta$-open** (or **semi-preopen**) if
$s \subseteq \overline{\mathrm{int}(\overline{s})}$. -/
def IsBetaOpen (s : Set X) : Prop :=
  s ⊆ closure (interior (closure s))

/-- Explicit equational unfolding of `TopologicalSpace.IsBetaOpen`. -/
lemma isBetaOpen_def (s : Set X) :
    IsBetaOpen s = (s ⊆ closure (interior (closure s))) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsBetaOpen`. -/
@[simp, grind =]
lemma isBetaOpen_iff {s : Set X} :
    IsBetaOpen s ↔ s ⊆ closure (interior (closure s)) :=
  Iff.rfl

/-- Every open subset of a topological space is $\beta$-open. -/
theorem _root_.IsOpen.isBetaOpen {s : Set X} (hs : IsOpen s) : IsBetaOpen s :=
  hs.subset_interior_closure.trans subset_closure

/-- The empty subset of a topological space is $\beta$-open. -/
theorem isBetaOpen_empty : IsBetaOpen (∅ : Set X) :=
  isOpen_empty.isBetaOpen

/-- The whole space `Set.univ` is $\beta$-open. -/
theorem isBetaOpen_univ : IsBetaOpen (Set.univ : Set X) :=
  isOpen_univ.isBetaOpen

/-- An arbitrary union of $\beta$-open subsets is $\beta$-open. -/
theorem IsBetaOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsBetaOpen s) :
    IsBetaOpen (⋃₀ S) :=
  isBetaOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isBetaOpen_iff.mp (hS s hs)).trans
      (closure_mono (interior_mono (closure_mono (subset_sUnion_of_mem hs))))

/-- An indexed union of $\beta$-open subsets is $\beta$-open. -/
theorem IsBetaOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsBetaOpen (s i)) :
    IsBetaOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsBetaOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $\beta$-open subsets is $\beta$-open. -/
theorem IsBetaOpen.union {s t : Set X} (hs : IsBetaOpen s) (ht : IsBetaOpen t) :
    IsBetaOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsBetaOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- In a discrete topological space, every subset is $\beta$-open. -/
theorem isBetaOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsBetaOpen s :=
  (isOpen_discrete s).isBetaOpen

end BetaOpen

section BetaClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\beta$-closed** if its complement $s^c$
is $\beta$-open. -/
def IsBetaClosed (s : Set X) : Prop :=
  IsBetaOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsBetaClosed`. -/
lemma isBetaClosed_def (s : Set X) : IsBetaClosed s = IsBetaOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsBetaClosed`. -/
@[simp, grind =]
lemma isBetaClosed_iff {s : Set X} : IsBetaClosed s ↔ IsBetaOpen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $\beta$-open if and only if $s$ is $\beta$-closed. -/
theorem isBetaOpen_compl_iff {s : Set X} : IsBetaOpen sᶜ ↔ IsBetaClosed s :=
  Iff.rfl

/-- A complement $s^c$ is $\beta$-closed if and only if $s$ is $\beta$-open. -/
theorem isBetaClosed_compl_iff {s : Set X} : IsBetaClosed sᶜ ↔ IsBetaOpen s := by
  rw [isBetaClosed_iff, compl_compl]

/-- A subset $s \subseteq X$ is $\beta$-closed if and only if
$\mathrm{int}(\overline{\mathrm{int}(s)}) \subseteq s$. -/
theorem isBetaClosed_iff_interior_closure_interior_subset {s : Set X} :
    IsBetaClosed s ↔ interior (closure (interior s)) ⊆ s := by
  rw [isBetaClosed_iff, isBetaOpen_iff, closure_compl, interior_compl, closure_compl,
    compl_subset_compl]

/-- Every closed subset of a topological space is $\beta$-closed. -/
theorem _root_.IsClosed.isBetaClosed {s : Set X} (hs : IsClosed s) : IsBetaClosed s :=
  isBetaClosed_iff.mpr hs.isOpen_compl.isBetaOpen

/-- The empty subset of a topological space is $\beta$-closed. -/
theorem isBetaClosed_empty : IsBetaClosed (∅ : Set X) :=
  isClosed_empty.isBetaClosed

/-- The whole space `Set.univ` is $\beta$-closed. -/
theorem isBetaClosed_univ : IsBetaClosed (Set.univ : Set X) :=
  isClosed_univ.isBetaClosed

/-- An arbitrary intersection of $\beta$-closed subsets is $\beta$-closed. -/
theorem IsBetaClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsBetaClosed s) :
    IsBetaClosed (⋂₀ S) := by
  rw [isBetaClosed_iff, compl_sInter]
  exact IsBetaOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isBetaClosed_iff.mp (hS s hsS)

/-- An indexed intersection of $\beta$-closed subsets is $\beta$-closed. -/
theorem IsBetaClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsBetaClosed (s i)) :
    IsBetaClosed (⋂ i, s i) := by
  rw [isBetaClosed_iff, compl_iInter]
  exact IsBetaOpen.iUnion fun i ↦ isBetaClosed_iff.mp (hs i)

/-- The intersection of two $\beta$-closed subsets is $\beta$-closed. -/
theorem IsBetaClosed.inter {s t : Set X} (hs : IsBetaClosed s) (ht : IsBetaClosed t) :
    IsBetaClosed (s ∩ t) := by
  rw [isBetaClosed_iff, compl_inter]
  exact (isBetaClosed_iff.mp hs).union (isBetaClosed_iff.mp ht)

end BetaClosed

section BetaClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **$\beta$-closure** $\beta\text{-}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all $\beta$-closed subsets of $X$ containing $A$. -/
def betaClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsBetaClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.betaClosure`. -/
lemma betaClosure_def (A : Set X) :
    betaClosure A = ⋂₀ {F : Set X | IsBetaClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $\beta$-closure. -/
theorem subset_betaClosure {A : Set X} : A ⊆ betaClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The $\beta$-closure of $A$ is contained in the topological closure $\overline{A}$. -/
theorem betaClosure_subset_closure {A : Set X} : betaClosure A ⊆ closure A :=
  sInter_subset_of_mem ⟨isClosed_closure.isBetaClosed, subset_closure⟩

/-- Monotonicity of $\beta\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem betaClosure_mono {A B : Set X} (h : A ⊆ B) : betaClosure A ⊆ betaClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, $\beta\text{-}\mathrm{cl}(A)$ is $\beta$-closed. -/
theorem isBetaClosed_betaClosure {A : Set X} : IsBetaClosed (betaClosure A) :=
  IsBetaClosed.sInter fun _ hF ↦ hF.1

/-- If $A \subseteq X$ is $\beta$-closed, then $\beta\text{-}\mathrm{cl}(A) = A$. -/
theorem IsBetaClosed.betaClosure_eq {A : Set X} (hA : IsBetaClosed A) : betaClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_betaClosure

/-- A subset $A \subseteq X$ equals $\beta\text{-}\mathrm{cl}(A)$ if and only if $A$ is
$\beta$-closed. -/
theorem betaClosure_eq_self_iff {A : Set X} : betaClosure A = A ↔ IsBetaClosed A :=
  ⟨fun h ↦ h ▸ isBetaClosed_betaClosure, IsBetaClosed.betaClosure_eq⟩

/-- Idempotence of the $\beta$-closure operator:
$\beta\text{-}\mathrm{cl}(\beta\text{-}\mathrm{cl}(A)) = \beta\text{-}\mathrm{cl}(A)$. -/
theorem betaClosure_idem {A : Set X} : betaClosure (betaClosure A) = betaClosure A :=
  isBetaClosed_betaClosure.betaClosure_eq

/-- $\beta\text{-}\mathrm{cl}(A)$ is the smallest $\beta$-closed subset containing $A$. -/
theorem betaClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsBetaClosed F) :
    betaClosure A ⊆ F :=
  (betaClosure_mono hAF).trans hF.betaClosure_eq.subset

/-- The $\beta$-closure of the empty set is empty. -/
@[simp, grind =]
theorem betaClosure_empty : betaClosure (∅ : Set X) = ∅ :=
  isBetaClosed_empty.betaClosure_eq

/-- The $\beta$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem betaClosure_univ : betaClosure (Set.univ : Set X) = Set.univ :=
  isBetaClosed_univ.betaClosure_eq

end BetaClosure

section BetaInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **$\beta$-interior** $\beta\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the
union of all $\beta$-open subsets of $X$ contained in $A$. -/
def betaInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsBetaOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.betaInterior`. -/
lemma betaInterior_def (A : Set X) :
    betaInterior A = ⋃₀ {U : Set X | IsBetaOpen U ∧ U ⊆ A} :=
  rfl

/-- The $\beta$-interior $\beta\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem betaInterior_subset {A : Set X} : betaInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The topological interior $\mathrm{int}(A)$ is contained in $\beta\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_betaInterior {A : Set X} : interior A ⊆ betaInterior A :=
  subset_sUnion_of_mem ⟨isOpen_interior.isBetaOpen, interior_subset⟩

/-- Monotonicity of $\beta\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem betaInterior_mono {A B : Set X} (h : A ⊆ B) : betaInterior A ⊆ betaInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, $\beta\text{-}\mathrm{int}(A)$ is $\beta$-open. -/
theorem isBetaOpen_betaInterior {A : Set X} : IsBetaOpen (betaInterior A) :=
  IsBetaOpen.sUnion fun _ hU ↦ hU.1

/-- If $A \subseteq X$ is $\beta$-open, then $\beta\text{-}\mathrm{int}(A) = A$. -/
theorem IsBetaOpen.betaInterior_eq {A : Set X} (hA : IsBetaOpen A) : betaInterior A = A :=
  Subset.antisymm betaInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- A subset $A \subseteq X$ equals $\beta\text{-}\mathrm{int}(A)$ if and only if $A$ is
$\beta$-open. -/
theorem betaInterior_eq_self_iff {A : Set X} : betaInterior A = A ↔ IsBetaOpen A :=
  ⟨fun h ↦ h ▸ isBetaOpen_betaInterior, IsBetaOpen.betaInterior_eq⟩

/-- Idempotence of the $\beta$-interior operator:
$\beta\text{-}\mathrm{int}(\beta\text{-}\mathrm{int}(A)) = \beta\text{-}\mathrm{int}(A)$. -/
theorem betaInterior_idem {A : Set X} : betaInterior (betaInterior A) = betaInterior A :=
  isBetaOpen_betaInterior.betaInterior_eq

/-- $\beta\text{-}\mathrm{int}(A)$ is the largest $\beta$-open subset contained in $A$. -/
theorem betaInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsBetaOpen U) :
    U ⊆ betaInterior A :=
  hU.betaInterior_eq ▸ betaInterior_mono hUA

/-- A point $x \in X$ lies in $\beta\text{-}\mathrm{int}(A)$ if and only if there exists a
$\beta$-open set $U$ with $x \in U \subseteq A$. -/
theorem mem_betaInterior_iff {x : X} {A : Set X} :
    x ∈ betaInterior A ↔ ∃ U : Set X, IsBetaOpen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩, fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- Complement duality: $(\beta\text{-}\mathrm{int}(A))^c = \beta\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_betaInterior {A : Set X} : (betaInterior A)ᶜ = betaClosure Aᶜ := by
  rw [betaInterior_def, betaClosure_def]
  exact compl_sUnion_pred (fun _ ↦ isBetaClosed_iff) A

/-- Complement duality: $(\beta\text{-}\mathrm{cl}(A))^c = \beta\text{-}\mathrm{int}(A^c)$. -/
theorem compl_betaClosure {A : Set X} : (betaClosure A)ᶜ = betaInterior Aᶜ := by
  have h := congrArg compl (compl_betaInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $\beta\text{-}\mathrm{int}(A^c) = (\beta\text{-}\mathrm{cl}(A))^c$. -/
theorem betaInterior_compl {A : Set X} : betaInterior Aᶜ = (betaClosure A)ᶜ :=
  compl_betaClosure.symm

/-- Complement duality: $\beta\text{-}\mathrm{cl}(A^c) = (\beta\text{-}\mathrm{int}(A))^c$. -/
theorem betaClosure_compl {A : Set X} : betaClosure Aᶜ = (betaInterior A)ᶜ :=
  compl_betaInterior.symm

/-- A point $x \in X$ lies in $\beta\text{-}\mathrm{cl}(A)$ if and only if every $\beta$-open
set containing $x$ meets $A$. -/
theorem mem_betaClosure_iff {x : X} {A : Set X} :
    x ∈ betaClosure A ↔ ∀ U : Set X, IsBetaOpen U → x ∈ U → (U ∩ A).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_betaClosure, mem_betaInterior_iff]
  push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- The $\beta$-interior of the empty set is empty. -/
@[simp, grind =]
theorem betaInterior_empty : betaInterior (∅ : Set X) = ∅ :=
  isBetaOpen_empty.betaInterior_eq

/-- The $\beta$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem betaInterior_univ : betaInterior (Set.univ : Set X) = Set.univ :=
  isBetaOpen_univ.betaInterior_eq

end BetaInterior

section EStarOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$e^*$-open** if
$s \subseteq \overline{\mathrm{int}(\delta\text{-}\mathrm{cl}(s))}$. -/
def IsEStarOpen (s : Set X) : Prop :=
  s ⊆ closure (interior (deltaClosure s))

/-- Explicit equational unfolding of `TopologicalSpace.IsEStarOpen`. -/
lemma isEStarOpen_def (s : Set X) :
    IsEStarOpen s = (s ⊆ closure (interior (deltaClosure s))) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsEStarOpen`. -/
@[simp, grind =]
lemma isEStarOpen_iff {s : Set X} :
    IsEStarOpen s ↔ s ⊆ closure (interior (deltaClosure s)) :=
  Iff.rfl

/-- Every $\beta$-open subset of a topological space is $e^*$-open. -/
theorem IsBetaOpen.isEStarOpen {s : Set X} (hs : IsBetaOpen s) : IsEStarOpen s :=
  (isBetaOpen_iff.mp hs).trans (closure_mono (interior_mono closure_subset_deltaClosure))

/-- Every open subset of a topological space is $e^*$-open. -/
theorem _root_.IsOpen.isEStarOpen {s : Set X} (hs : IsOpen s) : IsEStarOpen s :=
  hs.isBetaOpen.isEStarOpen

/-- The empty subset of a topological space is $e^*$-open. -/
theorem isEStarOpen_empty : IsEStarOpen (∅ : Set X) :=
  isBetaOpen_empty.isEStarOpen

/-- The whole space `Set.univ` is $e^*$-open. -/
theorem isEStarOpen_univ : IsEStarOpen (Set.univ : Set X) :=
  isBetaOpen_univ.isEStarOpen

/-- An arbitrary union of $e^*$-open subsets is $e^*$-open. -/
theorem IsEStarOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsEStarOpen s) :
    IsEStarOpen (⋃₀ S) :=
  isEStarOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isEStarOpen_iff.mp (hS s hs)).trans
      (closure_mono (interior_mono (deltaClosure_mono (subset_sUnion_of_mem hs))))

/-- An indexed union of $e^*$-open subsets is $e^*$-open. -/
theorem IsEStarOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsEStarOpen (s i)) :
    IsEStarOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsEStarOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $e^*$-open subsets is $e^*$-open. -/
theorem IsEStarOpen.union {s t : Set X} (hs : IsEStarOpen s) (ht : IsEStarOpen t) :
    IsEStarOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsEStarOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- In a discrete topological space, every subset is $e^*$-open. -/
theorem isEStarOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsEStarOpen s :=
  (isBetaOpen_of_discreteTopology s).isEStarOpen

end EStarOpen

section EStarClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$e^*$-closed** if its complement $s^c$ is
$e^*$-open. -/
def IsEStarClosed (s : Set X) : Prop :=
  IsEStarOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsEStarClosed`. -/
lemma isEStarClosed_def (s : Set X) : IsEStarClosed s = IsEStarOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsEStarClosed`. -/
@[simp, grind =]
lemma isEStarClosed_iff {s : Set X} : IsEStarClosed s ↔ IsEStarOpen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $e^*$-open if and only if $s$ is $e^*$-closed. -/
theorem isEStarOpen_compl_iff {s : Set X} : IsEStarOpen sᶜ ↔ IsEStarClosed s :=
  Iff.rfl

/-- A complement $s^c$ is $e^*$-closed if and only if $s$ is $e^*$-open. -/
theorem isEStarClosed_compl_iff {s : Set X} : IsEStarClosed sᶜ ↔ IsEStarOpen s := by
  rw [isEStarClosed_iff, compl_compl]

/-- A subset $s \subseteq X$ is $e^*$-closed if and only if
$\mathrm{int}(\overline{\delta\text{-}\mathrm{int}(s)}) \subseteq s$. -/
theorem isEStarClosed_iff_interior_closure_deltaInterior_subset {s : Set X} :
    IsEStarClosed s ↔ interior (closure (deltaInterior s)) ⊆ s := by
  rw [isEStarClosed_iff, isEStarOpen_iff, deltaClosure_compl, interior_compl, closure_compl,
    compl_subset_compl]

/-- Every $\beta$-closed subset of a topological space is $e^*$-closed. -/
theorem IsBetaClosed.isEStarClosed {s : Set X} (hs : IsBetaClosed s) : IsEStarClosed s :=
  isEStarClosed_iff.mpr (isBetaClosed_iff.mp hs).isEStarOpen

/-- Every closed subset of a topological space is $e^*$-closed. -/
theorem _root_.IsClosed.isEStarClosed {s : Set X} (hs : IsClosed s) : IsEStarClosed s :=
  hs.isBetaClosed.isEStarClosed

/-- The empty subset of a topological space is $e^*$-closed. -/
theorem isEStarClosed_empty : IsEStarClosed (∅ : Set X) :=
  isClosed_empty.isEStarClosed

/-- The whole space `Set.univ` is $e^*$-closed. -/
theorem isEStarClosed_univ : IsEStarClosed (Set.univ : Set X) :=
  isClosed_univ.isEStarClosed

/-- An arbitrary intersection of $e^*$-closed subsets is $e^*$-closed. -/
theorem IsEStarClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsEStarClosed s) :
    IsEStarClosed (⋂₀ S) := by
  rw [isEStarClosed_iff, compl_sInter]
  exact IsEStarOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isEStarClosed_iff.mp (hS s hsS)

/-- An indexed intersection of $e^*$-closed subsets is $e^*$-closed. -/
theorem IsEStarClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsEStarClosed (s i)) :
    IsEStarClosed (⋂ i, s i) := by
  rw [isEStarClosed_iff, compl_iInter]
  exact IsEStarOpen.iUnion fun i ↦ isEStarClosed_iff.mp (hs i)

/-- The intersection of two $e^*$-closed subsets is $e^*$-closed. -/
theorem IsEStarClosed.inter {s t : Set X} (hs : IsEStarClosed s) (ht : IsEStarClosed t) :
    IsEStarClosed (s ∩ t) := by
  rw [isEStarClosed_iff, compl_inter]
  exact (isEStarClosed_iff.mp hs).union (isEStarClosed_iff.mp ht)

end EStarClosed

section EStarClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **$e^*$-closure** $e^*\text{-}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all $e^*$-closed subsets of $X$ containing $A$. -/
def eStarClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsEStarClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.eStarClosure`. -/
lemma eStarClosure_def (A : Set X) :
    eStarClosure A = ⋂₀ {F : Set X | IsEStarClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $e^*$-closure. -/
theorem subset_eStarClosure {A : Set X} : A ⊆ eStarClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The $e^*$-closure of $A$ is contained in its $\beta$-closure $\beta\text{-}\mathrm{cl}(A)$. -/
theorem eStarClosure_subset_betaClosure {A : Set X} : eStarClosure A ⊆ betaClosure A :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isEStarClosed, hF.2⟩

/-- The $e^*$-closure of $A$ is contained in its topological closure $\overline{A}$. -/
theorem eStarClosure_subset_closure {A : Set X} : eStarClosure A ⊆ closure A :=
  eStarClosure_subset_betaClosure.trans betaClosure_subset_closure

/-- Monotonicity of $e^*\text{-}\mathrm{cl}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem eStarClosure_mono {A B : Set X} (h : A ⊆ B) : eStarClosure A ⊆ eStarClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, $e^*\text{-}\mathrm{cl}(A)$ is $e^*$-closed. -/
theorem isEStarClosed_eStarClosure {A : Set X} : IsEStarClosed (eStarClosure A) :=
  IsEStarClosed.sInter fun _ hF ↦ hF.1

/-- If $A \subseteq X$ is $e^*$-closed, then $e^*\text{-}\mathrm{cl}(A) = A$. -/
theorem IsEStarClosed.eStarClosure_eq {A : Set X} (hA : IsEStarClosed A) : eStarClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_eStarClosure

/-- A subset $A \subseteq X$ equals $e^*\text{-}\mathrm{cl}(A)$ if and only if $A$ is
$e^*$-closed. -/
theorem eStarClosure_eq_self_iff {A : Set X} : eStarClosure A = A ↔ IsEStarClosed A :=
  ⟨fun h ↦ h ▸ isEStarClosed_eStarClosure, IsEStarClosed.eStarClosure_eq⟩

/-- Idempotence of the $e^*$-closure operator:
$e^*\text{-}\mathrm{cl}(e^*\text{-}\mathrm{cl}(A)) = e^*\text{-}\mathrm{cl}(A)$. -/
theorem eStarClosure_idem {A : Set X} : eStarClosure (eStarClosure A) = eStarClosure A :=
  isEStarClosed_eStarClosure.eStarClosure_eq

/-- $e^*\text{-}\mathrm{cl}(A)$ is the smallest $e^*$-closed subset containing $A$. -/
theorem eStarClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsEStarClosed F) :
    eStarClosure A ⊆ F :=
  (eStarClosure_mono hAF).trans hF.eStarClosure_eq.subset

/-- The $e^*$-closure of the empty set is empty. -/
@[simp, grind =]
theorem eStarClosure_empty : eStarClosure (∅ : Set X) = ∅ :=
  isEStarClosed_empty.eStarClosure_eq

/-- The $e^*$-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem eStarClosure_univ : eStarClosure (Set.univ : Set X) = Set.univ :=
  isEStarClosed_univ.eStarClosure_eq

end EStarClosure

section EStarInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **$e^*$-interior** $e^*\text{-}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the union
of all $e^*$-open subsets of $X$ contained in $A$. -/
def eStarInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsEStarOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.eStarInterior`. -/
lemma eStarInterior_def (A : Set X) :
    eStarInterior A = ⋃₀ {U : Set X | IsEStarOpen U ∧ U ⊆ A} :=
  rfl

/-- The $e^*$-interior $e^*\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem eStarInterior_subset {A : Set X} : eStarInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The $\beta$-interior $\beta\text{-}\mathrm{int}(A)$ is contained in
$e^*\text{-}\mathrm{int}(A)$. -/
theorem betaInterior_subset_eStarInterior {A : Set X} : betaInterior A ⊆ eStarInterior A :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isEStarOpen, hU.2⟩

/-- The topological interior $\mathrm{int}(A)$ is contained in $e^*\text{-}\mathrm{int}(A)$. -/
theorem interior_subset_eStarInterior {A : Set X} : interior A ⊆ eStarInterior A :=
  interior_subset_betaInterior.trans betaInterior_subset_eStarInterior

/-- Monotonicity of $e^*\text{-}\mathrm{int}$ with respect to set inclusion. -/
@[mono, gcongr]
theorem eStarInterior_mono {A B : Set X} (h : A ⊆ B) : eStarInterior A ⊆ eStarInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, $e^*\text{-}\mathrm{int}(A)$ is $e^*$-open. -/
theorem isEStarOpen_eStarInterior {A : Set X} : IsEStarOpen (eStarInterior A) :=
  IsEStarOpen.sUnion fun _ hU ↦ hU.1

/-- If $A \subseteq X$ is $e^*$-open, then $e^*\text{-}\mathrm{int}(A) = A$. -/
theorem IsEStarOpen.eStarInterior_eq {A : Set X} (hA : IsEStarOpen A) : eStarInterior A = A :=
  Subset.antisymm eStarInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- A subset $A \subseteq X$ equals $e^*\text{-}\mathrm{int}(A)$ if and only if $A$ is
$e^*$-open. -/
theorem eStarInterior_eq_self_iff {A : Set X} : eStarInterior A = A ↔ IsEStarOpen A :=
  ⟨fun h ↦ h ▸ isEStarOpen_eStarInterior, IsEStarOpen.eStarInterior_eq⟩

/-- Idempotence of the $e^*$-interior operator:
$e^*\text{-}\mathrm{int}(e^*\text{-}\mathrm{int}(A)) = e^*\text{-}\mathrm{int}(A)$. -/
theorem eStarInterior_idem {A : Set X} : eStarInterior (eStarInterior A) = eStarInterior A :=
  isEStarOpen_eStarInterior.eStarInterior_eq

/-- $e^*\text{-}\mathrm{int}(A)$ is the largest $e^*$-open subset contained in $A$. -/
theorem eStarInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsEStarOpen U) :
    U ⊆ eStarInterior A :=
  hU.eStarInterior_eq ▸ eStarInterior_mono hUA

/-- A point $x \in X$ lies in $e^*\text{-}\mathrm{int}(A)$ if and only if there exists an
$e^*$-open set $U$ with $x \in U \subseteq A$. -/
theorem mem_eStarInterior_iff {x : X} {A : Set X} :
    x ∈ eStarInterior A ↔ ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩, fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- Complement duality: $(e^*\text{-}\mathrm{int}(A))^c = e^*\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_eStarInterior {A : Set X} : (eStarInterior A)ᶜ = eStarClosure Aᶜ := by
  rw [eStarInterior_def, eStarClosure_def]
  exact compl_sUnion_pred (fun _ ↦ isEStarClosed_iff) A

/-- Complement duality: $(e^*\text{-}\mathrm{cl}(A))^c = e^*\text{-}\mathrm{int}(A^c)$. -/
theorem compl_eStarClosure {A : Set X} : (eStarClosure A)ᶜ = eStarInterior Aᶜ := by
  have h := congrArg compl (compl_eStarInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $e^*\text{-}\mathrm{int}(A^c) = (e^*\text{-}\mathrm{cl}(A))^c$. -/
theorem eStarInterior_compl {A : Set X} : eStarInterior Aᶜ = (eStarClosure A)ᶜ :=
  compl_eStarClosure.symm

/-- Complement duality: $e^*\text{-}\mathrm{cl}(A^c) = (e^*\text{-}\mathrm{int}(A))^c$. -/
theorem eStarClosure_compl {A : Set X} : eStarClosure Aᶜ = (eStarInterior A)ᶜ :=
  compl_eStarInterior.symm

/-- A point $x \in X$ lies in $e^*\text{-}\mathrm{cl}(A)$ if and only if every $e^*$-open set
containing $x$ meets $A$. -/
theorem mem_eStarClosure_iff {x : X} {A : Set X} :
    x ∈ eStarClosure A ↔ ∀ U : Set X, IsEStarOpen U → x ∈ U → (U ∩ A).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_eStarClosure, mem_eStarInterior_iff]
  push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- The $e^*$-interior of the empty set is empty. -/
@[simp, grind =]
theorem eStarInterior_empty : eStarInterior (∅ : Set X) = ∅ :=
  isEStarOpen_empty.eStarInterior_eq

/-- The $e^*$-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem eStarInterior_univ : eStarInterior (Set.univ : Set X) = Set.univ :=
  isEStarOpen_univ.eStarInterior_eq

end EStarInterior

section EStarContinuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f \colon X \to Y$ between topological spaces is **$e^*$-continuous** if $f^{-1}(V)$ is
$e^*$-open in $X$ for every open subset $V \subseteq Y$. -/
def EStarContinuous (f : X → Y) : Prop :=
  ∀ ⦃V : Set Y⦄, IsOpen V → IsEStarOpen (f ⁻¹' V)

/-- Explicit equational unfolding of `TopologicalSpace.EStarContinuous`. -/
lemma eStarContinuous_def (f : X → Y) :
    EStarContinuous f = (∀ ⦃V : Set Y⦄, IsOpen V → IsEStarOpen (f ⁻¹' V)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.EStarContinuous`. -/
@[simp, grind =]
lemma eStarContinuous_iff {f : X → Y} :
    EStarContinuous f ↔ ∀ ⦃V : Set Y⦄, IsOpen V → IsEStarOpen (f ⁻¹' V) :=
  Iff.rfl

/-- Every continuous map between topological spaces is $e^*$-continuous. -/
theorem _root_.Continuous.eStarContinuous {f : X → Y} (hf : Continuous f) : EStarContinuous f :=
  fun _ hV ↦ (hV.preimage hf).isEStarOpen

/-- A map $f \colon X \to Y$ is $e^*$-continuous if and only if the preimage of every closed subset
of $Y$ is $e^*$-closed in $X$. -/
theorem eStarContinuous_iff_isClosed {f : X → Y} :
    EStarContinuous f ↔ ∀ ⦃F : Set Y⦄, IsClosed F → IsEStarClosed (f ⁻¹' F) := by
  refine ⟨fun hf F hF ↦ isEStarClosed_iff.mpr ?_, fun hf V hV ↦ ?_⟩
  · simpa only [preimage_compl] using hf hF.isOpen_compl
  · simpa only [isEStarClosed_iff, preimage_compl, compl_compl] using hf hV.isClosed_compl

/-- A map $f \colon X \to Y$ is $e^*$-continuous if and only if for every $x \in X$ and every open
neighborhood $V$ of $f(x)$ in $Y$, there exists an $e^*$-open subset $U \subseteq X$ with
$x \in U$ and $f(U) \subseteq V$. -/
theorem eStarContinuous_iff_forall_exists {f : X → Y} :
    EStarContinuous f ↔
      ∀ (x : X) (V : Set Y), IsOpen V → f x ∈ V → ∃ U : Set X, IsEStarOpen U ∧ x ∈ U ∧ f '' U ⊆ V :=
  ⟨fun hf _ V hV hxV ↦ ⟨f ⁻¹' V, hf hV, hxV, image_preimage_subset f V⟩, fun h V hV ↦ by
    have heq : f ⁻¹' V = ⋃₀ {U : Set X | IsEStarOpen U ∧ U ⊆ f ⁻¹' V} := by
      refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hU ↦ hU.2)
      obtain ⟨U, hU, hxU, hUV⟩ := h x V hV hx
      exact ⟨U, ⟨hU, image_subset_iff.mp hUV⟩, hxU⟩
    rw [heq]
    exact IsEStarOpen.sUnion fun _ hU ↦ hU.1⟩

/-- A map $f \colon X \to Y$ is $e^*$-continuous if and only if
$f(e^*\text{-}\mathrm{cl}(A)) \subseteq \overline{f(A)}$ for every subset $A \subseteq X$. -/
theorem eStarContinuous_iff_eStarClosure_preimage {f : X → Y} :
    EStarContinuous f ↔ ∀ A : Set X, f '' eStarClosure A ⊆ closure (f '' A) := by
  rw [eStarContinuous_iff_isClosed]
  refine ⟨fun hf A ↦ image_subset_iff.mpr ?_, fun h F hF ↦ ?_⟩
  · exact eStarClosure_minimal
      ((subset_preimage_image f A).trans (preimage_mono subset_closure)) (hf isClosed_closure)
  · have hsub : eStarClosure (f ⁻¹' F) ⊆ f ⁻¹' F :=
      image_subset_iff.mp <| (h (f ⁻¹' F)).trans
        ((closure_mono (image_preimage_subset f F)).trans hF.closure_eq.subset)
    exact eStarClosure_eq_self_iff.mp (hsub.antisymm subset_eStarClosure)

end EStarContinuous

section Witnesses

/-- On Euclidean $\mathbb{R}$, $\mathbb{Q}$ is $\beta$-open. -/
theorem isBetaOpen_rat_real : IsBetaOpen (Set.range ((↑) : ℚ → ℝ)) := by
  rw [isBetaOpen_iff, Rat.denseRange_cast.closure_range, interior_univ, closure_univ]
  exact subset_univ _

/-- On Euclidean $\mathbb{R}$, $\mathbb{Q}$ is $e^*$-open. -/
theorem isEStarOpen_rat_real : IsEStarOpen (Set.range ((↑) : ℚ → ℝ)) :=
  isBetaOpen_rat_real.isEStarOpen

/-- On Euclidean $\mathbb{R}$, $\mathbb{Q}$ is not open. -/
theorem not_isOpen_rat_real : ¬ IsOpen (Set.range ((↑) : ℚ → ℝ)) := by
  intro hopen
  obtain ⟨x, ⟨q, hqx⟩, hx_irr⟩ :=
    dense_irrational.inter_open_nonempty _ hopen ⟨0, 0, Rat.cast_zero⟩
  exact hx_irr.ne_rat q hqx.symm

private lemma fin4Chain_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ) ↔
      ((1 : Fin 4) ∈ U → (0 : Fin 4) ∈ U) ∧
      ((2 : Fin 4) ∈ U → (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U) ∧
      ((3 : Fin 4) ∈ U → (2 : Fin 4) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨False.elim, False.elim, False.elim⟩
    · simp
    · simp
    · simp
  · rintro ⟨h10, h213, h32⟩
    by_cases h2 : (2 : Fin 4) ∈ U
    · have h1 : (1 : Fin 4) ∈ U := (h213 h2).1
      have h3 : (3 : Fin 4) ∈ U := (h213 h2).2
      have h0 : (0 : Fin 4) ∈ U := h10 h1
      refine Or.inr (Or.inr (Or.inr ?_))
      ext x
      fin_cases x <;> simp [h0, h1, h2, h3]
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h32 h)
      by_cases h1 : (1 : Fin 4) ∈ U
      · have h0 : (0 : Fin 4) ∈ U := h10 h1
        refine Or.inr (Or.inr (Or.inl ?_))
        ext x
        fin_cases x <;> simp [h0, h1, h2, h3]
      · by_cases h0 : (0 : Fin 4) ∈ U
        · refine Or.inr (Or.inl ?_)
          ext x
          fin_cases x <;> simp [h0, h1, h2, h3]
        · refine Or.inl ?_
          ext x
          fin_cases x <;> simp [h0, h1, h2, h3]

/-- The four-point chain topology on `Fin 4` whose open subsets are
`∅`, `{0}`, `{0, 1}`, and `Set.univ`. -/
@[instance_reducible]
def fin4ChainTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr rfl))
  isOpen_inter U V hU hV := by
    rw [fin4Chain_mem_iff] at hU hV ⊢
    exact ⟨fun h ↦ ⟨hU.1 h.1, hV.1 h.2⟩,
      fun h ↦ ⟨⟨(hU.2.1 h.1).1, (hV.2.1 h.2).1⟩, ⟨(hU.2.1 h.1).2, (hV.2.1 h.2).2⟩⟩,
      fun h ↦ ⟨hU.2.2 h.1, hV.2.2 h.2⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4Chain_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨U, hUS, h1U⟩
      exact ⟨U, hUS, (fin4Chain_mem_iff.mp (hS U hUS)).1 h1U⟩
    · rintro ⟨U, hUS, h2U⟩
      have h := (fin4Chain_mem_iff.mp (hS U hUS)).2.1 h2U
      exact ⟨⟨U, hUS, h.1⟩, ⟨U, hUS, h.2⟩⟩
    · rintro ⟨U, hUS, h3U⟩
      exact ⟨U, hUS, (fin4Chain_mem_iff.mp (hS U hUS)).2.2 h3U⟩

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.fin4ChainTopology`. -/
lemma fin4ChainTopology_def (U : Set (Fin 4)) :
    fin4ChainTopology.IsOpen U = (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ) :=
  rfl

/-- A subset $U \subseteq \mathrm{Fin}\,4$ is open in `fin4ChainTopology` if and only if
$U \in \{\emptyset, \{0\}, \{0, 1\}, \mathrm{univ}\}$. -/
@[grind =]
lemma isOpen_fin4ChainTopology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4ChainTopology U ↔ U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ :=
  Iff.rfl

private lemma zero_mem_of_isOpen_nonempty_fin4
    {U : Set (WithTopology (Fin 4) fin4ChainTopology)} (hU : IsOpen U) (hne : U.Nonempty) :
    WithTopology.toTopology fin4ChainTopology 0 ∈ U := by
  rw [WithTopology.isOpen_iff, isOpen_fin4ChainTopology_iff] at hU
  obtain ⟨y, hy⟩ := hne
  have hy' : y.ofTopology ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' U := by
    simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using hy
  rcases hU with hU | hU | hU | hU
  · rw [hU] at hy'
    exact False.elim hy'
  · change (0 : Fin 4) ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' U
    rw [hU]
    rfl
  · change (0 : Fin 4) ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' U
    rw [hU]
    exact Or.inl rfl
  · change (0 : Fin 4) ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' U
    rw [hU]
    trivial

private lemma eq_empty_or_univ_of_isRegularOpen_fin4
    {U : Set (WithTopology (Fin 4) fin4ChainTopology)} (hU : IsRegularOpen U) :
    U = ∅ ∨ U = Set.univ := by
  rcases eq_empty_or_nonempty U with rfl | hne
  · exact Or.inl rfl
  · refine Or.inr ?_
    have h0U : WithTopology.toTopology fin4ChainTopology 0 ∈ U :=
      zero_mem_of_isOpen_nonempty_fin4 hU.isOpen hne
    have hcompl_empty : (closure U)ᶜ = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have h0c := zero_mem_of_isOpen_nonempty_fin4 isClosed_closure.isOpen_compl ⟨x, hx⟩
      exact h0c (subset_closure h0U)
    have hcl : closure U = Set.univ := compl_empty_iff.mp hcompl_empty
    rw [← hU.interior_closure, hcl, interior_univ]

/-- On `WithTopology (Fin 4) fin4ChainTopology`, the singleton `{1}` is $e^*$-open. -/
theorem isEStarOpen_singleton_one_fin4 :
    IsEStarOpen ({WithTopology.toTopology fin4ChainTopology 1} :
      Set (WithTopology (Fin 4) fin4ChainTopology)) := by
  have hdc : deltaClosure ({WithTopology.toTopology fin4ChainTopology 1} :
      Set (WithTopology (Fin 4) fin4ChainTopology)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦
      mem_deltaClosure_iff_forall_isRegularOpen.mpr fun U hU hxU ↦ ?_
    rcases eq_empty_or_univ_of_isRegularOpen_fin4 hU with rfl | rfl
    · exact False.elim hxU
    · exact ⟨WithTopology.toTopology fin4ChainTopology 1, Set.mem_univ _, rfl⟩
  rw [isEStarOpen_iff, hdc, interior_univ, closure_univ]
  exact subset_univ _

/-- On `WithTopology (Fin 4) fin4ChainTopology`, the singleton `{1}` is not $\beta$-open. -/
theorem not_isBetaOpen_singleton_one_fin4 :
    ¬ IsBetaOpen ({WithTopology.toTopology fin4ChainTopology 1} :
      Set (WithTopology (Fin 4) fin4ChainTopology)) := by
  intro h
  let a0 : WithTopology (Fin 4) fin4ChainTopology := WithTopology.toTopology fin4ChainTopology 0
  let a1 : WithTopology (Fin 4) fin4ChainTopology := WithTopology.toTopology fin4ChainTopology 1
  have hopen0 : IsOpen ({a0} : Set (WithTopology (Fin 4) fin4ChainTopology)) := by
    rw [WithTopology.isOpen_iff, isOpen_fin4ChainTopology_iff]
    refine Or.inr (Or.inl ?_)
    ext x
    simp [a0]
  have hcl_sub : closure ({a1} : Set (WithTopology (Fin 4) fin4ChainTopology)) ⊆ {a0}ᶜ := by
    refine closure_minimal (fun y hy ↦ ?_) hopen0.isClosed_compl
    rw [mem_singleton_iff] at hy
    subst hy
    simp [a0, a1]
  have hint_empty :
      interior (closure ({a1} : Set (WithTopology (Fin 4) fin4ChainTopology))) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have h0 := zero_mem_of_isOpen_nonempty_fin4 isOpen_interior ⟨x, hx⟩
    exact hcl_sub (interior_subset h0) rfl
  have h1 :
      a1 ∈ closure (interior (closure ({a1} : Set (WithTopology (Fin 4) fin4ChainTopology)))) :=
    isBetaOpen_iff.mp h rfl
  rw [hint_empty, closure_empty] at h1
  exact h1

end Witnesses

end TopologicalSpace

