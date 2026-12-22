module

public import PaperLib.Topology.GeneralizedOpen.EStarOpen

import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Preopen Sets, Preclosed Sets, Pre-Closure, and Pre-Interior

This module develops Mashhour–Abd El-Monsef–El-Deeb preopen and preclosed subsets of an arbitrary
topological space $X$, together with the pre-closure and pre-interior operators, their
closed-form interior/closure expressions, complement duality, hierarchy inclusions into
$\beta$-open sets, and strict separation witnesses:

1. **Preopen and preclosed sets**: `TopologicalSpace.IsPreopen s`
   ($s \subseteq \mathrm{int}(\overline{s})$) and `TopologicalSpace.IsPreclosed s` ($s^c$ is
   preopen, equivalently $\overline{\mathrm{int}(s)} \subseteq s$), stability under openness,
   closedness, discrete spaces, arbitrary unions (for preopen) and arbitrary intersections (for
   preclosed), preservation under intersection with an open set (dually union with a closed set),
   and inclusion into $\beta$-open and $\beta$-closed sets.
2. **Pre-closure and pre-interior**: `TopologicalSpace.preClosure A` (intersection of preclosed
   supersets of $A$) and `TopologicalSpace.preInterior A` (union of preopen subsets of $A$),
   explicit formulas $\mathbb{P}\mathrm{cl}(A) = A \cup \overline{\mathrm{int}(A)}$ and
   $\mathbb{P}\mathrm{int}(A) = A \cap \mathrm{int}(\overline{A})$, complement duality, pointwise
   neighborhood characterizations, monotonicity, and idempotence.
3. **Strict separation witnesses**: on Euclidean $\mathbb{R}$, $\mathbb{Q}$ is preopen without
   being open and $[0, 1]$ is $\beta$-open without being preopen; on the four-point chain space
   `WithTopology (Fin 4) fin4ChainTopology`, $\{1\}$ is $e^*$-open without being preopen.

## Main declarations

- `TopologicalSpace.IsPreopen`, `TopologicalSpace.isPreopen_def`, `TopologicalSpace.isPreopen_iff`:
  preopen subsets and union/open-intersection/hierarchy API.
- `TopologicalSpace.IsPreclosed`, `TopologicalSpace.isPreclosed_def`,
  `TopologicalSpace.isPreclosed_iff`, `TopologicalSpace.isPreclosed_iff_closure_interior_subset`:
  preclosed subsets and intersection/duality API.
- `TopologicalSpace.preClosure`, `TopologicalSpace.preClosure_def`,
  `TopologicalSpace.preClosure_eq_union_closure_interior`: pre-closure operator and closed form.
- `TopologicalSpace.preInterior`, `TopologicalSpace.preInterior_def`,
  `TopologicalSpace.preInterior_eq_inter_interior_closure`: pre-interior operator and closed form.
- `TopologicalSpace.isPreopen_rat_real`, `TopologicalSpace.isBetaOpen_Icc_zero_one_real`,
  `TopologicalSpace.not_isPreopen_Icc_zero_one_real`,
  `TopologicalSpace.not_isPreopen_singleton_one_fin4`: strict separation witnesses on $\mathbb{R}$
  and the four-point chain space.

## References

* Huda Mohsin, Faik Mayah, *On $\delta\mathbb{P}$-approximation Spaces*, arXiv:2403.00654 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

private lemma compl_sUnion_pred_pre {X : Type*} {P Q : Set X → Prop}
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

private lemma isOpen_inter_closure_subset {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) : U ∩ closure V ⊆ closure (U ∩ V) := by
  intro x ⟨hxU, hxV⟩
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨y, ⟨hyW, hyU⟩, hyV⟩ := mem_closure_iff.mp hxV (W ∩ U) (hW.inter hU) ⟨hxW, hxU⟩
  exact ⟨y, hyW, hyU, hyV⟩

section Preopen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **preopen** if
$s \subseteq \mathrm{int}(\overline{s})$. -/
def IsPreopen (s : Set X) : Prop :=
  s ⊆ interior (closure s)

/-- Explicit equational unfolding of `TopologicalSpace.IsPreopen`. -/
lemma isPreopen_def (s : Set X) :
    IsPreopen s = (s ⊆ interior (closure s)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsPreopen`. -/
@[simp, grind =]
lemma isPreopen_iff {s : Set X} :
    IsPreopen s ↔ s ⊆ interior (closure s) :=
  Iff.rfl

/-- Every open subset of a topological space is preopen. -/
theorem _root_.IsOpen.isPreopen {s : Set X} (hs : IsOpen s) : IsPreopen s :=
  hs.subset_interior_closure

/-- The empty subset of a topological space is preopen. -/
theorem isPreopen_empty : IsPreopen (∅ : Set X) :=
  isOpen_empty.isPreopen

/-- The whole space `Set.univ` is preopen. -/
theorem isPreopen_univ : IsPreopen (Set.univ : Set X) :=
  isOpen_univ.isPreopen

/-- In a discrete topological space, every subset is preopen. -/
theorem isPreopen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsPreopen s :=
  (isOpen_discrete s).isPreopen

/-- An arbitrary union of preopen subsets is preopen. -/
theorem IsPreopen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsPreopen s) :
    IsPreopen (⋃₀ S) :=
  isPreopen_iff.mpr <| sUnion_subset fun s hs ↦
    (isPreopen_iff.mp (hS s hs)).trans
      (interior_mono (closure_mono (subset_sUnion_of_mem hs)))

/-- An indexed union of preopen subsets is preopen. -/
theorem IsPreopen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsPreopen (s i)) :
    IsPreopen (⋃ i, s i) :=
  sUnion_range s ▸ IsPreopen.sUnion (forall_mem_range.2 hs)

/-- The union of two preopen subsets is preopen. -/
theorem IsPreopen.union {s t : Set X} (hs : IsPreopen s) (ht : IsPreopen t) :
    IsPreopen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsPreopen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- Every preopen subset of a topological space is $\beta$-open. -/
theorem IsPreopen.isBetaOpen {s : Set X} (hs : IsPreopen s) : IsBetaOpen s :=
  isBetaOpen_iff.mpr ((isPreopen_iff.mp hs).trans subset_closure)

/-- The intersection of an open subset and a preopen subset is preopen. -/
theorem _root_.IsOpen.inter_isPreopen {U V : Set X} (hU : IsOpen U) (hV : IsPreopen V) :
    IsPreopen (U ∩ V) := by
  rw [isPreopen_iff]
  calc U ∩ V
      ⊆ U ∩ interior (closure V) := inter_subset_inter_right U (isPreopen_iff.mp hV)
    _ = interior U ∩ interior (closure V) := by rw [hU.interior_eq]
    _ = interior (U ∩ closure V) := interior_inter.symm
    _ ⊆ interior (closure (U ∩ V)) := interior_mono (isOpen_inter_closure_subset hU)

end Preopen

section Preclosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **preclosed** if its complement $s^c$ is
preopen. -/
def IsPreclosed (s : Set X) : Prop :=
  IsPreopen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsPreclosed`. -/
lemma isPreclosed_def (s : Set X) : IsPreclosed s = IsPreopen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsPreclosed`. -/
@[simp, grind =]
lemma isPreclosed_iff {s : Set X} : IsPreclosed s ↔ IsPreopen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is preopen if and only if $s$ is preclosed. -/
theorem isPreopen_compl_iff {s : Set X} : IsPreopen sᶜ ↔ IsPreclosed s :=
  Iff.rfl

/-- A complement $s^c$ is preclosed if and only if $s$ is preopen. -/
theorem isPreclosed_compl_iff {s : Set X} : IsPreclosed sᶜ ↔ IsPreopen s := by
  rw [isPreclosed_iff, compl_compl]

/-- A subset $s \subseteq X$ is preclosed if and only if
$\overline{\mathrm{int}(s)} \subseteq s$. -/
theorem isPreclosed_iff_closure_interior_subset {s : Set X} :
    IsPreclosed s ↔ closure (interior s) ⊆ s := by
  rw [isPreclosed_iff, isPreopen_iff, closure_compl, interior_compl, compl_subset_compl]

/-- Every closed subset of a topological space is preclosed. -/
theorem _root_.IsClosed.isPreclosed {s : Set X} (hs : IsClosed s) : IsPreclosed s :=
  isPreclosed_iff.mpr hs.isOpen_compl.isPreopen

/-- The empty subset of a topological space is preclosed. -/
theorem isPreclosed_empty : IsPreclosed (∅ : Set X) :=
  isClosed_empty.isPreclosed

/-- The whole space `Set.univ` is preclosed. -/
theorem isPreclosed_univ : IsPreclosed (Set.univ : Set X) :=
  isClosed_univ.isPreclosed

/-- In a discrete topological space, every subset is preclosed. -/
theorem isPreclosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsPreclosed s :=
  (isClosed_discrete s).isPreclosed

/-- An arbitrary intersection of preclosed subsets is preclosed. -/
theorem IsPreclosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsPreclosed s) :
    IsPreclosed (⋂₀ S) := by
  rw [isPreclosed_iff, compl_sInter]
  exact IsPreopen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isPreclosed_iff.mp (hS s hsS)

/-- An indexed intersection of preclosed subsets is preclosed. -/
theorem IsPreclosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsPreclosed (s i)) :
    IsPreclosed (⋂ i, s i) := by
  rw [isPreclosed_iff, compl_iInter]
  exact IsPreopen.iUnion fun i ↦ isPreclosed_iff.mp (hs i)

/-- The intersection of two preclosed subsets is preclosed. -/
theorem IsPreclosed.inter {s t : Set X} (hs : IsPreclosed s) (ht : IsPreclosed t) :
    IsPreclosed (s ∩ t) := by
  rw [isPreclosed_iff, compl_inter]
  exact (isPreclosed_iff.mp hs).union (isPreclosed_iff.mp ht)

/-- Every preclosed subset of a topological space is $\beta$-closed. -/
theorem IsPreclosed.isBetaClosed {s : Set X} (hs : IsPreclosed s) : IsBetaClosed s :=
  isBetaClosed_iff.mpr (isPreclosed_iff.mp hs).isBetaOpen

/-- The union of a closed subset and a preclosed subset is preclosed. -/
theorem _root_.IsClosed.union_isPreclosed {F K : Set X} (hF : IsClosed F)
    (hK : IsPreclosed K) : IsPreclosed (F ∪ K) := by
  rw [isPreclosed_iff, compl_union]
  exact hF.isOpen_compl.inter_isPreopen (isPreclosed_iff.mp hK)

end Preclosed

section PreClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **pre-closure** $\mathbb{P}\mathrm{cl}(A)$ of a subset $A \subseteq X$ is the
intersection of all preclosed subsets of $X$ containing $A$. -/
def preClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsPreclosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.preClosure`. -/
lemma preClosure_def (A : Set X) :
    preClosure A = ⋂₀ {F : Set X | IsPreclosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its pre-closure. -/
theorem subset_preClosure {A : Set X} : A ⊆ preClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The $\beta$-closure of $A$ is contained in its pre-closure $\mathbb{P}\mathrm{cl}(A)$. -/
theorem betaClosure_subset_preClosure {A : Set X} : betaClosure A ⊆ preClosure A := by
  rw [betaClosure_def, preClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isBetaClosed, hF.2⟩

/-- The pre-closure of $A$ is contained in the topological closure $\overline{A}$. -/
theorem preClosure_subset_closure {A : Set X} : preClosure A ⊆ closure A :=
  sInter_subset_of_mem ⟨isClosed_closure.isPreclosed, subset_closure⟩

/-- Monotonicity of `preClosure` with respect to set inclusion. -/
@[mono, gcongr]
theorem preClosure_mono {A B : Set X} (h : A ⊆ B) : preClosure A ⊆ preClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, `preClosure A` is preclosed. -/
theorem isPreclosed_preClosure {A : Set X} : IsPreclosed (preClosure A) :=
  IsPreclosed.sInter fun _ hF ↦ hF.1

/-- If $A \subseteq X$ is preclosed, then $\mathbb{P}\mathrm{cl}(A) = A$. -/
theorem IsPreclosed.preClosure_eq {A : Set X} (hA : IsPreclosed A) : preClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_preClosure

/-- A subset $A \subseteq X$ equals `preClosure A` if and only if $A$ is preclosed. -/
theorem preClosure_eq_self_iff {A : Set X} : preClosure A = A ↔ IsPreclosed A :=
  ⟨fun h ↦ h ▸ isPreclosed_preClosure, IsPreclosed.preClosure_eq⟩

/-- Idempotence of the pre-closure operator:
$\mathbb{P}\mathrm{cl}(\mathbb{P}\mathrm{cl}(A)) = \mathbb{P}\mathrm{cl}(A)$. -/
theorem preClosure_idem {A : Set X} : preClosure (preClosure A) = preClosure A :=
  isPreclosed_preClosure.preClosure_eq

/-- `preClosure A` is the smallest preclosed subset containing $A$. -/
theorem preClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsPreclosed F) :
    preClosure A ⊆ F :=
  (preClosure_mono hAF).trans hF.preClosure_eq.subset

/-- The pre-closure of the empty set is empty. -/
@[simp, grind =]
theorem preClosure_empty : preClosure (∅ : Set X) = ∅ :=
  isPreclosed_empty.preClosure_eq

/-- The pre-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem preClosure_univ : preClosure (Set.univ : Set X) = Set.univ :=
  isPreclosed_univ.preClosure_eq

/-- Closed-form expression for pre-closure:
$\mathbb{P}\mathrm{cl}(A) = A \cup \overline{\mathrm{int}(A)}$. -/
theorem preClosure_eq_union_closure_interior {A : Set X} :
    preClosure A = A ∪ closure (interior A) := by
  refine Subset.antisymm ?_ ?_
  · refine preClosure_minimal subset_union_left ?_
    rw [isPreclosed_iff_closure_interior_subset]
    refine (closure_mono ?_).trans (isClosed_closure.closure_eq.subset.trans subset_union_right)
    intro x hx
    by_contra hxcl
    have hopen : IsOpen (interior (A ∪ closure (interior A)) \ closure (interior A)) :=
      isOpen_interior.sdiff isClosed_closure
    have hsub : interior (A ∪ closure (interior A)) \ closure (interior A) ⊆ A := by
      rintro y ⟨hyint, hycl⟩
      rcases interior_subset hyint with hyA | hycl'
      · exact hyA
      · exact False.elim (hycl hycl')
    exact hxcl (subset_closure (interior_maximal hsub hopen ⟨hx, hxcl⟩))
  · refine union_subset subset_preClosure ?_
    have hsub : closure (interior A) ⊆ closure (interior (preClosure A)) :=
      closure_mono (interior_mono subset_preClosure)
    exact hsub.trans (isPreclosed_iff_closure_interior_subset.mp isPreclosed_preClosure)

end PreClosure

section PreInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **pre-interior** $\mathbb{P}\mathrm{int}(A)$ of a subset $A \subseteq X$ is the union
of all preopen subsets of $X$ contained in $A$. -/
def preInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsPreopen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.preInterior`. -/
lemma preInterior_def (A : Set X) :
    preInterior A = ⋃₀ {U : Set X | IsPreopen U ∧ U ⊆ A} :=
  rfl

/-- The pre-interior `preInterior A` is contained in $A$. -/
theorem preInterior_subset {A : Set X} : preInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The topological interior $\mathrm{int}(A)$ is contained in `preInterior A`. -/
theorem interior_subset_preInterior {A : Set X} : interior A ⊆ preInterior A :=
  subset_sUnion_of_mem ⟨isOpen_interior.isPreopen, interior_subset⟩

/-- The pre-interior `preInterior A` is contained in `betaInterior A`. -/
theorem preInterior_subset_betaInterior {A : Set X} : preInterior A ⊆ betaInterior A := by
  rw [preInterior_def, betaInterior_def]
  exact sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isBetaOpen, hU.2⟩

/-- Monotonicity of `preInterior` with respect to set inclusion. -/
@[mono, gcongr]
theorem preInterior_mono {A B : Set X} (h : A ⊆ B) : preInterior A ⊆ preInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, `preInterior A` is preopen. -/
theorem isPreopen_preInterior {A : Set X} : IsPreopen (preInterior A) :=
  IsPreopen.sUnion fun _ hU ↦ hU.1

/-- If $A \subseteq X$ is preopen, then $\mathbb{P}\mathrm{int}(A) = A$. -/
theorem IsPreopen.preInterior_eq {A : Set X} (hA : IsPreopen A) : preInterior A = A :=
  Subset.antisymm preInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- A subset $A \subseteq X$ equals `preInterior A` if and only if $A$ is preopen. -/
theorem preInterior_eq_self_iff {A : Set X} : preInterior A = A ↔ IsPreopen A :=
  ⟨fun h ↦ h ▸ isPreopen_preInterior, IsPreopen.preInterior_eq⟩

/-- Idempotence of the pre-interior operator:
$\mathbb{P}\mathrm{int}(\mathbb{P}\mathrm{int}(A)) = \mathbb{P}\mathrm{int}(A)$. -/
theorem preInterior_idem {A : Set X} : preInterior (preInterior A) = preInterior A :=
  isPreopen_preInterior.preInterior_eq

/-- `preInterior A` is the largest preopen subset contained in $A$. -/
theorem preInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsPreopen U) :
    U ⊆ preInterior A :=
  hU.preInterior_eq ▸ preInterior_mono hUA

/-- Complement duality: $(\mathbb{P}\mathrm{int}(A))^c = \mathbb{P}\mathrm{cl}(A^c)$. -/
theorem compl_preInterior {A : Set X} : (preInterior A)ᶜ = preClosure Aᶜ := by
  rw [preInterior_def, preClosure_def]
  exact compl_sUnion_pred_pre (fun _ ↦ isPreclosed_iff) A

/-- Complement duality: $(\mathbb{P}\mathrm{cl}(A))^c = \mathbb{P}\mathrm{int}(A^c)$. -/
theorem compl_preClosure {A : Set X} : (preClosure A)ᶜ = preInterior Aᶜ := by
  have h := congrArg compl (compl_preInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $\mathbb{P}\mathrm{int}(A^c) = (\mathbb{P}\mathrm{cl}(A))^c$. -/
theorem preInterior_compl {A : Set X} : preInterior Aᶜ = (preClosure A)ᶜ :=
  compl_preClosure.symm

/-- Complement duality: $\mathbb{P}\mathrm{cl}(A^c) = (\mathbb{P}\mathrm{int}(A))^c$. -/
theorem preClosure_compl {A : Set X} : preClosure Aᶜ = (preInterior A)ᶜ :=
  compl_preInterior.symm

/-- A point $x \in X$ lies in `preInterior A` if and only if there exists a preopen set $U$ with
$x \in U \subseteq A$. -/
theorem mem_preInterior_iff {x : X} {A : Set X} :
    x ∈ preInterior A ↔ ∃ U : Set X, IsPreopen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩,
    fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- A point $x \in X$ lies in `preClosure A` if and only if every preopen set containing $x$
meets $A$. -/
theorem mem_preClosure_iff {x : X} {A : Set X} :
    x ∈ preClosure A ↔ ∀ U : Set X, IsPreopen U → x ∈ U → (U ∩ A).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_preClosure, mem_preInterior_iff]
  push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- The pre-interior of the empty set is empty. -/
@[simp, grind =]
theorem preInterior_empty : preInterior (∅ : Set X) = ∅ :=
  isPreopen_empty.preInterior_eq

/-- The pre-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem preInterior_univ : preInterior (Set.univ : Set X) = Set.univ :=
  isPreopen_univ.preInterior_eq

/-- Closed-form expression for pre-interior:
$\mathbb{P}\mathrm{int}(A) = A \cap \mathrm{int}(\overline{A})$. -/
theorem preInterior_eq_inter_interior_closure {A : Set X} :
    preInterior A = A ∩ interior (closure A) := by
  rw [← compl_inj_iff, compl_preInterior, preClosure_eq_union_closure_interior, compl_inter,
    interior_compl, closure_compl]

end PreInterior

section Witnesses

/-- On Euclidean $\mathbb{R}$, $\mathbb{Q}$ is preopen (though not open, see
`TopologicalSpace.not_isOpen_rat_real`). -/
theorem isPreopen_rat_real : IsPreopen (Set.range ((↑) : ℚ → ℝ)) := by
  rw [isPreopen_iff, Rat.denseRange_cast.closure_range, interior_univ]
  exact subset_univ _

/-- On Euclidean $\mathbb{R}$, the closed unit interval $[0, 1]$ is $\beta$-open. -/
theorem isBetaOpen_Icc_zero_one_real : IsBetaOpen (Set.Icc (0 : ℝ) 1) := by
  rw [isBetaOpen_iff, isClosed_Icc.closure_eq, interior_Icc, closure_Ioo zero_ne_one]

/-- On Euclidean $\mathbb{R}$, the closed unit interval $[0, 1]$ is not preopen. -/
theorem not_isPreopen_Icc_zero_one_real : ¬ IsPreopen (Set.Icc (0 : ℝ) 1) := by
  intro h
  have hmem : (0 : ℝ) ∈ interior (closure (Set.Icc (0 : ℝ) 1)) :=
    isPreopen_iff.mp h (left_mem_Icc.mpr zero_le_one)
  rw [isClosed_Icc.closure_eq, interior_Icc] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1

/-- On `WithTopology (Fin 4) fin4ChainTopology`, the singleton `{1}` is not preopen. -/
theorem not_isPreopen_singleton_one_fin4 :
    ¬ IsPreopen ({WithTopology.toTopology fin4ChainTopology 1} :
      Set (WithTopology (Fin 4) fin4ChainTopology)) :=
  fun h ↦ not_isBetaOpen_singleton_one_fin4 h.isBetaOpen

end Witnesses

end TopologicalSpace
