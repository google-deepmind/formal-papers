module

public import PaperLib.Topology.GeneralizedOpen.Preopen

import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# δ-Preopen Sets, δ-Preclosed Sets, δ-Pre-Closure, and δ-Pre-Interior

This module develops Sivaraj and Raychaudhuri–Mukherjee $\delta$-preopen ($\delta\mathbb{P}$-open)
and $\delta$-preclosed ($\delta\mathbb{P}$-closed) subsets of an arbitrary topological space $X$,
together with the $\delta$-pre-closure and $\delta$-pre-interior operators, the
Raychaudhuri–Mukherjee closed-form identities, semiregular coincidence, and strict separation
witnesses:

1. **$\delta$-preopen and $\delta$-preclosed sets**: `TopologicalSpace.IsDeltaPreopen s`
   ($s \subseteq \mathrm{int}(\delta\text{-}\mathrm{cl}(s))$) and
   `TopologicalSpace.IsDeltaPreclosed s` ($s^c$ is $\delta$-preopen, equivalently
   $\overline{\delta\text{-}\mathrm{int}(s)} \subseteq s$), hierarchy inclusions
   $\mathrm{preopen} \implies \delta\text{-}\mathrm{preopen} \implies e^*\text{-}\mathrm{open}$,
   stability under arbitrary unions (for $\delta$-preopen) and arbitrary intersections (for
   $\delta$-preclosed), and preservation under intersection with a $\delta$-open set (dually union
   with a $\delta$-closed set).
2. **$\delta$-pre-closure, $\delta$-pre-interior, and Raychaudhuri–Mukherjee identities**:
   `TopologicalSpace.deltaPreClosure A` and `TopologicalSpace.deltaPreInterior A`, complement
   duality, pointwise neighborhood characterizations, idempotence, and the four identities
   $\mathbb{P}\mathrm{cl}_\delta(S) = S \cup \overline{\delta\text{-}\mathrm{int}(S)}$,
   $\mathbb{P}\mathrm{int}_\delta(S) = S \cap \mathrm{int}(\delta\text{-}\mathrm{cl}(S))$,
   $\mathbb{P}\mathrm{cl}_\delta(\mathbb{P}\mathrm{int}_\delta(S)) =
   \mathbb{P}\mathrm{int}_\delta(S) \cup \overline{\delta\text{-}\mathrm{int}(S)}$, and
   $\mathbb{P}\mathrm{int}_\delta(\mathbb{P}\mathrm{cl}_\delta(S)) =
   \mathbb{P}\mathrm{cl}_\delta(S) \cap \mathrm{int}(\delta\text{-}\mathrm{cl}(S))$, together with
   $\delta$-interior/$\delta$-closure distributivity and clopen split identities.
3. **Semiregular coincidence and witnesses**: coincidence of $\delta$-preopenness,
   $\delta$-preclosedness, $\delta$-pre-interior, and $\delta$-pre-closure with their preopen
   counterparts on semiregular spaces (`TopologicalSpace.IsSemiregularSpace`), separation from
   preopenness on `WithTopology (Fin 4) fin4ChainTopology`, separation from $e^*$-openness on
   Euclidean $\mathbb{R}$, and failure of binary intersection closure of $\delta$-preopen sets.

## Main declarations

- `TopologicalSpace.mem_deltaClosure_iff_forall_isOpen`: open-neighborhood characterization of
  $\delta$-closure.
- `TopologicalSpace.IsDeltaPreopen`, `TopologicalSpace.isDeltaPreopen_def`,
  `TopologicalSpace.isDeltaPreopen_iff`: $\delta$-preopen subsets and union/hierarchy API.
- `TopologicalSpace.IsDeltaPreclosed`, `TopologicalSpace.isDeltaPreclosed_def`,
  `TopologicalSpace.isDeltaPreclosed_iff`,
  `TopologicalSpace.isDeltaPreclosed_iff_closure_deltaInterior_subset`: $\delta$-preclosed subsets
  and intersection/duality API.
- `TopologicalSpace.deltaPreClosure`, `TopologicalSpace.deltaPreClosure_def`,
  `TopologicalSpace.deltaPreInterior`, `TopologicalSpace.deltaPreInterior_def`: $\delta$-pre-closure
  and $\delta$-pre-interior operators.
- `TopologicalSpace.deltaPreClosure_eq_union_closure_deltaInterior`,
  `TopologicalSpace.deltaPreInterior_eq_inter_interior_deltaClosure`,
  `TopologicalSpace.deltaPreClosure_deltaPreInterior`,
  `TopologicalSpace.deltaPreInterior_deltaPreClosure`: Raychaudhuri–Mukherjee identities.
- `TopologicalSpace.IsDeltaOpen.inter_isDeltaPreopen`,
  `TopologicalSpace.IsDeltaClosed.union_isDeltaPreclosed`,
  `TopologicalSpace.deltaPreInterior_deltaInterior_inter`,
  `TopologicalSpace.deltaPreClosure_deltaClosure_union`,
  `IsClopen.deltaPreInterior_union`, `IsClopen.deltaPreClosure_inter`: $\delta$-open/clopen
  interaction laws.
- `TopologicalSpace.IsSemiregularSpace.isDeltaPreopen_iff_isPreopen`,
  `TopologicalSpace.IsSemiregularSpace.deltaPreInterior_eq_preInterior`,
  `TopologicalSpace.IsSemiregularSpace.deltaPreClosure_eq_preClosure`: semiregular coincidence.
- `TopologicalSpace.isDeltaPreopen_singleton_one_fin4`,
  `TopologicalSpace.not_isDeltaPreopen_Icc_zero_one_real`,
  `TopologicalSpace.isDeltaPreopen_rat_real`,
  `TopologicalSpace.isDeltaPreopen_irrational_insert_zero_real`,
  `TopologicalSpace.not_isDeltaPreopen_singleton_zero_real`: strict separation witnesses.

## References

* Huda Mohsin, Faik Mayah, *On $\delta\mathbb{P}$-approximation Spaces*, arXiv:2403.00654 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

private lemma compl_sUnion_pred_deltaPre {X : Type*} {P Q : Set X → Prop}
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

private lemma isRegularOpen_inter_deltaClosure_subset {X : Type*} [TopologicalSpace X]
    {W V : Set X} (hW : IsRegularOpen W) :
    W ∩ deltaClosure V ⊆ deltaClosure (W ∩ V) := by
  intro y ⟨hyW, hyV⟩
  rw [mem_deltaClosure_iff_forall_isRegularOpen]
  intro G hG hyG
  obtain ⟨z, ⟨hzG, hzW⟩, hzV⟩ :=
    mem_deltaClosure_iff_forall_isRegularOpen.mp hyV (G ∩ W) (hG.inter hW) ⟨hyG, hyW⟩
  exact ⟨z, hzG, hzW, hzV⟩

section DeltaClosureOpenChar

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ lies in $\delta\text{-}\mathrm{cl}(S)$ if and only if
$\mathrm{int}(\overline{A})$ meets $S$ for every open neighborhood $A$ of $x$. -/
theorem mem_deltaClosure_iff_forall_isOpen {x : X} {S : Set X} :
    x ∈ deltaClosure S ↔ ∀ A : Set X, IsOpen A → x ∈ A → (S ∩ interior (closure A)).Nonempty := by
  rw [mem_deltaClosure_iff_forall_isRegularOpen]
  constructor
  · intro hx A hA hxA
    obtain ⟨y, hyI, hyS⟩ := hx (interior (closure A)) (isRegularOpen_interior_closure A)
      (hA.subset_interior_closure hxA)
    exact ⟨y, hyS, hyI⟩
  · intro hx U hU hxU
    obtain ⟨y, hyS, hyI⟩ := hx U hU.isOpen hxU
    exact ⟨y, hU.interior_closure ▸ hyI, hyS⟩

end DeltaClosureOpenChar

section DeltaPreopen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\delta$-preopen**
($\delta\mathbb{P}$-open) if $s \subseteq \mathrm{int}(\delta\text{-}\mathrm{cl}(s))$. -/
def IsDeltaPreopen (s : Set X) : Prop :=
  s ⊆ interior (deltaClosure s)

/-- Explicit equational unfolding of `TopologicalSpace.IsDeltaPreopen`. -/
lemma isDeltaPreopen_def (s : Set X) :
    IsDeltaPreopen s = (s ⊆ interior (deltaClosure s)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDeltaPreopen`. -/
@[simp, grind =]
lemma isDeltaPreopen_iff {s : Set X} :
    IsDeltaPreopen s ↔ s ⊆ interior (deltaClosure s) :=
  Iff.rfl

/-- Every preopen subset of a topological space is $\delta$-preopen. -/
theorem IsPreopen.isDeltaPreopen {s : Set X} (hs : IsPreopen s) : IsDeltaPreopen s :=
  isDeltaPreopen_iff.mpr ((isPreopen_iff.mp hs).trans (interior_mono closure_subset_deltaClosure))

/-- Every open subset of a topological space is $\delta$-preopen. -/
theorem _root_.IsOpen.isDeltaPreopen {s : Set X} (hs : IsOpen s) : IsDeltaPreopen s :=
  hs.isPreopen.isDeltaPreopen

/-- Every $\delta$-open subset of a topological space is $\delta$-preopen. -/
theorem IsDeltaOpen.isDeltaPreopen {s : Set X} (hs : IsDeltaOpen s) : IsDeltaPreopen s :=
  hs.isOpen.isDeltaPreopen

/-- Every $\delta$-preopen subset of a topological space is $e^*$-open. -/
theorem IsDeltaPreopen.isEStarOpen {s : Set X} (hs : IsDeltaPreopen s) : IsEStarOpen s :=
  isEStarOpen_iff.mpr ((isDeltaPreopen_iff.mp hs).trans subset_closure)

/-- The empty subset of a topological space is $\delta$-preopen. -/
theorem isDeltaPreopen_empty : IsDeltaPreopen (∅ : Set X) :=
  isPreopen_empty.isDeltaPreopen

/-- The whole space `Set.univ` is $\delta$-preopen. -/
theorem isDeltaPreopen_univ : IsDeltaPreopen (Set.univ : Set X) :=
  isPreopen_univ.isDeltaPreopen

/-- In a discrete topological space, every subset is $\delta$-preopen. -/
theorem isDeltaPreopen_of_discreteTopology [DiscreteTopology X] (s : Set X) :
    IsDeltaPreopen s :=
  (isPreopen_of_discreteTopology s).isDeltaPreopen

/-- An arbitrary union of $\delta$-preopen subsets is $\delta$-preopen. -/
theorem IsDeltaPreopen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsDeltaPreopen s) :
    IsDeltaPreopen (⋃₀ S) :=
  isDeltaPreopen_iff.mpr <| sUnion_subset fun s hs ↦
    (isDeltaPreopen_iff.mp (hS s hs)).trans
      (interior_mono (deltaClosure_mono (subset_sUnion_of_mem hs)))

/-- An indexed union of $\delta$-preopen subsets is $\delta$-preopen. -/
theorem IsDeltaPreopen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsDeltaPreopen (s i)) :
    IsDeltaPreopen (⋃ i, s i) :=
  sUnion_range s ▸ IsDeltaPreopen.sUnion (forall_mem_range.2 hs)

/-- The union of two $\delta$-preopen subsets is $\delta$-preopen. -/
theorem IsDeltaPreopen.union {s t : Set X} (hs : IsDeltaPreopen s) (ht : IsDeltaPreopen t) :
    IsDeltaPreopen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsDeltaPreopen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The intersection of a $\delta$-open subset and a $\delta$-preopen subset is
$\delta$-preopen. -/
theorem IsDeltaOpen.inter_isDeltaPreopen {U V : Set X} (hU : IsDeltaOpen U)
    (hV : IsDeltaPreopen V) : IsDeltaPreopen (U ∩ V) := by
  rw [isDeltaPreopen_iff]
  intro x ⟨hxU, hxV⟩
  obtain ⟨W, hW, hxW, hWU⟩ := isDeltaOpen_iff.mp hU x hxU
  have hsub : W ∩ V ⊆ interior (deltaClosure (U ∩ V)) := by
    calc W ∩ V
        ⊆ W ∩ interior (deltaClosure V) := inter_subset_inter_right W (isDeltaPreopen_iff.mp hV)
      _ = interior W ∩ interior (deltaClosure V) := by rw [hW.isOpen.interior_eq]
      _ = interior (W ∩ deltaClosure V) := interior_inter.symm
      _ ⊆ interior (deltaClosure (W ∩ V)) :=
        interior_mono (isRegularOpen_inter_deltaClosure_subset hW)
      _ ⊆ interior (deltaClosure (U ∩ V)) :=
        interior_mono (deltaClosure_mono (inter_subset_inter_left V hWU))
  exact hsub ⟨hxW, hxV⟩

end DeltaPreopen

section DeltaPreclosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$\delta$-preclosed**
($\delta\mathbb{P}$-closed) if its complement $s^c$ is $\delta$-preopen. -/
def IsDeltaPreclosed (s : Set X) : Prop :=
  IsDeltaPreopen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsDeltaPreclosed`. -/
lemma isDeltaPreclosed_def (s : Set X) : IsDeltaPreclosed s = IsDeltaPreopen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsDeltaPreclosed`. -/
@[simp, grind =]
lemma isDeltaPreclosed_iff {s : Set X} : IsDeltaPreclosed s ↔ IsDeltaPreopen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $\delta$-preopen if and only if $s$ is $\delta$-preclosed. -/
theorem isDeltaPreopen_compl_iff {s : Set X} : IsDeltaPreopen sᶜ ↔ IsDeltaPreclosed s :=
  Iff.rfl

/-- A complement $s^c$ is $\delta$-preclosed if and only if $s$ is $\delta$-preopen. -/
theorem isDeltaPreclosed_compl_iff {s : Set X} : IsDeltaPreclosed sᶜ ↔ IsDeltaPreopen s := by
  rw [isDeltaPreclosed_iff, compl_compl]

/-- A subset $s \subseteq X$ is $\delta$-preclosed if and only if
$\overline{\delta\text{-}\mathrm{int}(s)} \subseteq s$. -/
theorem isDeltaPreclosed_iff_closure_deltaInterior_subset {s : Set X} :
    IsDeltaPreclosed s ↔ closure (deltaInterior s) ⊆ s := by
  rw [isDeltaPreclosed_iff, isDeltaPreopen_iff, deltaClosure_compl, interior_compl,
    compl_subset_compl]

/-- Every preclosed subset of a topological space is $\delta$-preclosed. -/
theorem IsPreclosed.isDeltaPreclosed {s : Set X} (hs : IsPreclosed s) : IsDeltaPreclosed s :=
  isDeltaPreclosed_iff.mpr (isPreclosed_iff.mp hs).isDeltaPreopen

/-- Every closed subset of a topological space is $\delta$-preclosed. -/
theorem _root_.IsClosed.isDeltaPreclosed {s : Set X} (hs : IsClosed s) : IsDeltaPreclosed s :=
  hs.isPreclosed.isDeltaPreclosed

/-- Every $\delta$-closed subset of a topological space is $\delta$-preclosed. -/
theorem IsDeltaClosed.isDeltaPreclosed {s : Set X} (hs : IsDeltaClosed s) : IsDeltaPreclosed s :=
  hs.isClosed.isDeltaPreclosed

/-- Every $\delta$-preclosed subset of a topological space is $e^*$-closed. -/
theorem IsDeltaPreclosed.isEStarClosed {s : Set X} (hs : IsDeltaPreclosed s) : IsEStarClosed s :=
  isEStarClosed_iff.mpr (isDeltaPreclosed_iff.mp hs).isEStarOpen

/-- The empty subset of a topological space is $\delta$-preclosed. -/
theorem isDeltaPreclosed_empty : IsDeltaPreclosed (∅ : Set X) :=
  isClosed_empty.isDeltaPreclosed

/-- The whole space `Set.univ` is $\delta$-preclosed. -/
theorem isDeltaPreclosed_univ : IsDeltaPreclosed (Set.univ : Set X) :=
  isClosed_univ.isDeltaPreclosed

/-- In a discrete topological space, every subset is $\delta$-preclosed. -/
theorem isDeltaPreclosed_of_discreteTopology [DiscreteTopology X] (s : Set X) :
    IsDeltaPreclosed s :=
  (isClosed_discrete s).isDeltaPreclosed

/-- An arbitrary intersection of $\delta$-preclosed subsets is $\delta$-preclosed. -/
theorem IsDeltaPreclosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsDeltaPreclosed s) :
    IsDeltaPreclosed (⋂₀ S) := by
  rw [isDeltaPreclosed_iff, compl_sInter]
  exact IsDeltaPreopen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isDeltaPreclosed_iff.mp (hS s hsS)

/-- An indexed intersection of $\delta$-preclosed subsets is $\delta$-preclosed. -/
theorem IsDeltaPreclosed.iInter {ι : Sort*} {s : ι → Set X}
    (hs : ∀ i, IsDeltaPreclosed (s i)) : IsDeltaPreclosed (⋂ i, s i) := by
  rw [isDeltaPreclosed_iff, compl_iInter]
  exact IsDeltaPreopen.iUnion fun i ↦ isDeltaPreclosed_iff.mp (hs i)

/-- The intersection of two $\delta$-preclosed subsets is $\delta$-preclosed. -/
theorem IsDeltaPreclosed.inter {s t : Set X} (hs : IsDeltaPreclosed s)
    (ht : IsDeltaPreclosed t) : IsDeltaPreclosed (s ∩ t) := by
  rw [isDeltaPreclosed_iff, compl_inter]
  exact (isDeltaPreclosed_iff.mp hs).union (isDeltaPreclosed_iff.mp ht)

/-- The union of a $\delta$-closed subset and a $\delta$-preclosed subset is
$\delta$-preclosed. -/
theorem IsDeltaClosed.union_isDeltaPreclosed {F K : Set X} (hF : IsDeltaClosed F)
    (hK : IsDeltaPreclosed K) : IsDeltaPreclosed (F ∪ K) := by
  rw [isDeltaPreclosed_iff, compl_union]
  exact (isDeltaClosed_iff.mp hF).inter_isDeltaPreopen (isDeltaPreclosed_iff.mp hK)

end DeltaPreclosed

section DeltaPreClosure

variable {X : Type*} [TopologicalSpace X]

/-- The **$\delta$-pre-closure** $\mathbb{P}\mathrm{cl}_\delta(A)$ of a subset $A \subseteq X$
is the intersection of all $\delta$-preclosed subsets of $X$ containing $A$. -/
def deltaPreClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsDeltaPreclosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.deltaPreClosure`. -/
lemma deltaPreClosure_def (A : Set X) :
    deltaPreClosure A = ⋂₀ {F : Set X | IsDeltaPreclosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $\delta$-pre-closure. -/
theorem subset_deltaPreClosure {A : Set X} : A ⊆ deltaPreClosure A :=
  subset_sInter fun _ ↦ And.right

/-- The $e^*$-closure of $A$ is contained in `deltaPreClosure A`. -/
theorem eStarClosure_subset_deltaPreClosure {A : Set X} :
    eStarClosure A ⊆ deltaPreClosure A := by
  rw [eStarClosure_def, deltaPreClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isEStarClosed, hF.2⟩

/-- The $\delta$-pre-closure of $A$ is contained in `preClosure A`. -/
theorem deltaPreClosure_subset_preClosure {A : Set X} :
    deltaPreClosure A ⊆ preClosure A := by
  rw [deltaPreClosure_def, preClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1.isDeltaPreclosed, hF.2⟩

/-- The $\delta$-pre-closure of $A$ is contained in the topological closure $\overline{A}$. -/
theorem deltaPreClosure_subset_closure {A : Set X} : deltaPreClosure A ⊆ closure A :=
  deltaPreClosure_subset_preClosure.trans preClosure_subset_closure

/-- Monotonicity of `deltaPreClosure` with respect to set inclusion. -/
@[mono, gcongr]
theorem deltaPreClosure_mono {A B : Set X} (h : A ⊆ B) :
    deltaPreClosure A ⊆ deltaPreClosure B :=
  sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- For every subset $A \subseteq X$, `deltaPreClosure A` is $\delta$-preclosed. -/
theorem isDeltaPreclosed_deltaPreClosure {A : Set X} :
    IsDeltaPreclosed (deltaPreClosure A) :=
  IsDeltaPreclosed.sInter fun _ hF ↦ hF.1

/-- If $A \subseteq X$ is $\delta$-preclosed, then $\mathbb{P}\mathrm{cl}_\delta(A) = A$. -/
theorem IsDeltaPreclosed.deltaPreClosure_eq {A : Set X} (hA : IsDeltaPreclosed A) :
    deltaPreClosure A = A :=
  Subset.antisymm (sInter_subset_of_mem ⟨hA, Subset.rfl⟩) subset_deltaPreClosure

/-- A subset $A \subseteq X$ equals `deltaPreClosure A` if and only if $A$ is
$\delta$-preclosed. -/
theorem deltaPreClosure_eq_self_iff {A : Set X} :
    deltaPreClosure A = A ↔ IsDeltaPreclosed A :=
  ⟨fun h ↦ h ▸ isDeltaPreclosed_deltaPreClosure, IsDeltaPreclosed.deltaPreClosure_eq⟩

/-- Idempotence of `deltaPreClosure`:
$\mathbb{P}\mathrm{cl}_\delta(\mathbb{P}\mathrm{cl}_\delta(A)) =
\mathbb{P}\mathrm{cl}_\delta(A)$. -/
theorem deltaPreClosure_idem {A : Set X} :
    deltaPreClosure (deltaPreClosure A) = deltaPreClosure A :=
  isDeltaPreclosed_deltaPreClosure.deltaPreClosure_eq

/-- `deltaPreClosure A` is the smallest $\delta$-preclosed subset containing $A$. -/
theorem deltaPreClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsDeltaPreclosed F) :
    deltaPreClosure A ⊆ F :=
  (deltaPreClosure_mono hAF).trans hF.deltaPreClosure_eq.subset

/-- The $\delta$-pre-closure of the empty set is empty. -/
@[simp, grind =]
theorem deltaPreClosure_empty : deltaPreClosure (∅ : Set X) = ∅ :=
  isDeltaPreclosed_empty.deltaPreClosure_eq

/-- The $\delta$-pre-closure of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem deltaPreClosure_univ : deltaPreClosure (Set.univ : Set X) = Set.univ :=
  isDeltaPreclosed_univ.deltaPreClosure_eq

/-- Super-additivity of `deltaPreClosure` on binary unions. -/
theorem deltaPreClosure_union_superset {A B : Set X} :
    deltaPreClosure A ∪ deltaPreClosure B ⊆ deltaPreClosure (A ∪ B) :=
  union_subset (deltaPreClosure_mono subset_union_left) (deltaPreClosure_mono subset_union_right)

/-- Sub-multiplicativity of `deltaPreClosure` on binary intersections. -/
theorem deltaPreClosure_inter_subset {A B : Set X} :
    deltaPreClosure (A ∩ B) ⊆ deltaPreClosure A ∩ deltaPreClosure B :=
  subset_inter (deltaPreClosure_mono inter_subset_left) (deltaPreClosure_mono inter_subset_right)

end DeltaPreClosure

section DeltaPreInterior

variable {X : Type*} [TopologicalSpace X]

/-- The **$\delta$-pre-interior** $\mathbb{P}\mathrm{int}_\delta(A)$ of a subset $A \subseteq X$
is the union of all $\delta$-preopen subsets of $X$ contained in $A$. -/
def deltaPreInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsDeltaPreopen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.deltaPreInterior`. -/
lemma deltaPreInterior_def (A : Set X) :
    deltaPreInterior A = ⋃₀ {U : Set X | IsDeltaPreopen U ∧ U ⊆ A} :=
  rfl

/-- The $\delta$-pre-interior `deltaPreInterior A` is contained in $A$. -/
theorem deltaPreInterior_subset {A : Set X} : deltaPreInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- The topological interior $\mathrm{int}(A)$ is contained in `deltaPreInterior A`. -/
theorem interior_subset_deltaPreInterior {A : Set X} : interior A ⊆ deltaPreInterior A :=
  subset_sUnion_of_mem ⟨isOpen_interior.isDeltaPreopen, interior_subset⟩

/-- The pre-interior `preInterior A` is contained in `deltaPreInterior A`. -/
theorem preInterior_subset_deltaPreInterior {A : Set X} :
    preInterior A ⊆ deltaPreInterior A := by
  rw [preInterior_def, deltaPreInterior_def]
  exact sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isDeltaPreopen, hU.2⟩

/-- The $\delta$-pre-interior `deltaPreInterior A` is contained in `eStarInterior A`. -/
theorem deltaPreInterior_subset_eStarInterior {A : Set X} :
    deltaPreInterior A ⊆ eStarInterior A := by
  rw [deltaPreInterior_def, eStarInterior_def]
  exact sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1.isEStarOpen, hU.2⟩

/-- Monotonicity of `deltaPreInterior` with respect to set inclusion. -/
@[mono, gcongr]
theorem deltaPreInterior_mono {A B : Set X} (h : A ⊆ B) :
    deltaPreInterior A ⊆ deltaPreInterior B :=
  sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- For every subset $A \subseteq X$, `deltaPreInterior A` is $\delta$-preopen. -/
theorem isDeltaPreopen_deltaPreInterior {A : Set X} :
    IsDeltaPreopen (deltaPreInterior A) :=
  IsDeltaPreopen.sUnion fun _ hU ↦ hU.1

/-- If $A \subseteq X$ is $\delta$-preopen, then
$\mathbb{P}\mathrm{int}_\delta(A) = A$. -/
theorem IsDeltaPreopen.deltaPreInterior_eq {A : Set X} (hA : IsDeltaPreopen A) :
    deltaPreInterior A = A :=
  Subset.antisymm deltaPreInterior_subset (subset_sUnion_of_mem ⟨hA, Subset.rfl⟩)

/-- A subset $A \subseteq X$ equals `deltaPreInterior A` if and only if $A$ is
$\delta$-preopen. -/
theorem deltaPreInterior_eq_self_iff {A : Set X} :
    deltaPreInterior A = A ↔ IsDeltaPreopen A :=
  ⟨fun h ↦ h ▸ isDeltaPreopen_deltaPreInterior, IsDeltaPreopen.deltaPreInterior_eq⟩

/-- Idempotence of `deltaPreInterior`:
$\mathbb{P}\mathrm{int}_\delta(\mathbb{P}\mathrm{int}_\delta(A)) =
\mathbb{P}\mathrm{int}_\delta(A)$. -/
theorem deltaPreInterior_idem {A : Set X} :
    deltaPreInterior (deltaPreInterior A) = deltaPreInterior A :=
  isDeltaPreopen_deltaPreInterior.deltaPreInterior_eq

/-- `deltaPreInterior A` is the largest $\delta$-preopen subset contained in $A$. -/
theorem deltaPreInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsDeltaPreopen U) :
    U ⊆ deltaPreInterior A :=
  hU.deltaPreInterior_eq ▸ deltaPreInterior_mono hUA

/-- Complement duality:
$(\mathbb{P}\mathrm{int}_\delta(A))^c = \mathbb{P}\mathrm{cl}_\delta(A^c)$. -/
theorem compl_deltaPreInterior {A : Set X} : (deltaPreInterior A)ᶜ = deltaPreClosure Aᶜ := by
  rw [deltaPreInterior_def, deltaPreClosure_def]
  exact compl_sUnion_pred_deltaPre (fun _ ↦ isDeltaPreclosed_iff) A

/-- Complement duality:
$(\mathbb{P}\mathrm{cl}_\delta(A))^c = \mathbb{P}\mathrm{int}_\delta(A^c)$. -/
theorem compl_deltaPreClosure {A : Set X} : (deltaPreClosure A)ᶜ = deltaPreInterior Aᶜ := by
  have h := congrArg compl (compl_deltaPreInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality:
$\mathbb{P}\mathrm{int}_\delta(A^c) = (\mathbb{P}\mathrm{cl}_\delta(A))^c$. -/
theorem deltaPreInterior_compl {A : Set X} : deltaPreInterior Aᶜ = (deltaPreClosure A)ᶜ :=
  compl_deltaPreClosure.symm

/-- Complement duality:
$\mathbb{P}\mathrm{cl}_\delta(A^c) = (\mathbb{P}\mathrm{int}_\delta(A))^c$. -/
theorem deltaPreClosure_compl {A : Set X} : deltaPreClosure Aᶜ = (deltaPreInterior A)ᶜ :=
  compl_deltaPreInterior.symm

/-- A point $x \in X$ lies in `deltaPreInterior A` if and only if there exists a $\delta$-preopen
set $U$ with $x \in U \subseteq A$. -/
theorem mem_deltaPreInterior_iff {x : X} {A : Set X} :
    x ∈ deltaPreInterior A ↔ ∃ U : Set X, IsDeltaPreopen U ∧ x ∈ U ∧ U ⊆ A :=
  ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hxU, hUA⟩,
    fun ⟨U, hU, hxU, hUA⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- A point $x \in X$ lies in `deltaPreClosure A` if and only if every $\delta$-preopen set
containing $x$ meets $A$. -/
theorem mem_deltaPreClosure_iff {x : X} {A : Set X} :
    x ∈ deltaPreClosure A ↔ ∀ U : Set X, IsDeltaPreopen U → x ∈ U → (U ∩ A).Nonempty := by
  rw [← not_notMem, ← mem_compl_iff, compl_deltaPreClosure, mem_deltaPreInterior_iff]
  push Not
  refine forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_
  rw [subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

/-- The $\delta$-pre-interior of the empty set is empty. -/
@[simp, grind =]
theorem deltaPreInterior_empty : deltaPreInterior (∅ : Set X) = ∅ :=
  isDeltaPreopen_empty.deltaPreInterior_eq

/-- The $\delta$-pre-interior of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem deltaPreInterior_univ : deltaPreInterior (Set.univ : Set X) = Set.univ :=
  isDeltaPreopen_univ.deltaPreInterior_eq

/-- Super-additivity of `deltaPreInterior` on binary unions. -/
theorem deltaPreInterior_union_superset {A B : Set X} :
    deltaPreInterior A ∪ deltaPreInterior B ⊆ deltaPreInterior (A ∪ B) :=
  union_subset (deltaPreInterior_mono subset_union_left) (deltaPreInterior_mono subset_union_right)

/-- Sub-multiplicativity of `deltaPreInterior` on binary intersections. -/
theorem deltaPreInterior_inter_subset {A B : Set X} :
    deltaPreInterior (A ∩ B) ⊆ deltaPreInterior A ∩ deltaPreInterior B :=
  subset_inter (deltaPreInterior_mono inter_subset_left) (deltaPreInterior_mono inter_subset_right)

end DeltaPreInterior

section RaychaudhuriMukherjee

variable {X : Type*} [TopologicalSpace X]

/-- Raychaudhuri–Mukherjee identity (1):
$\mathbb{P}\mathrm{cl}_\delta(S) = S \cup \overline{\delta\text{-}\mathrm{int}(S)}$. -/
theorem deltaPreClosure_eq_union_closure_deltaInterior {S : Set X} :
    deltaPreClosure S = S ∪ closure (deltaInterior S) := by
  refine Subset.antisymm ?_ ?_
  · refine deltaPreClosure_minimal subset_union_left ?_
    rw [isDeltaPreclosed_iff_closure_deltaInterior_subset]
    refine (closure_mono ?_).trans (isClosed_closure.closure_eq.subset.trans subset_union_right)
    intro x hx
    by_contra hxcl
    obtain ⟨U, hU, hxU, hUsub⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hx
    have hVreg : IsRegularOpen (U ∩ (closure (deltaInterior S))ᶜ) :=
      hU.inter (isRegularOpen_compl_closure_of_isOpen isOpen_deltaInterior)
    have hVsub : U ∩ (closure (deltaInterior S))ᶜ ⊆ S := by
      rintro y ⟨hyU, hycl⟩
      rcases hUsub hyU with hyS | hycl'
      · exact hyS
      · exact False.elim (hycl hycl')
    have hxint : x ∈ deltaInterior S :=
      mem_deltaInterior_iff_exists_isRegularOpen.mpr ⟨_, hVreg, ⟨hxU, hxcl⟩, hVsub⟩
    exact hxcl (subset_closure hxint)
  · refine union_subset subset_deltaPreClosure ?_
    have hsub : closure (deltaInterior S) ⊆ closure (deltaInterior (deltaPreClosure S)) :=
      closure_mono (deltaInterior_mono subset_deltaPreClosure)
    exact hsub.trans
      (isDeltaPreclosed_iff_closure_deltaInterior_subset.mp isDeltaPreclosed_deltaPreClosure)

/-- Raychaudhuri–Mukherjee identity (2):
$\mathbb{P}\mathrm{int}_\delta(S) = S \cap \mathrm{int}(\delta\text{-}\mathrm{cl}(S))$. -/
theorem deltaPreInterior_eq_inter_interior_deltaClosure {S : Set X} :
    deltaPreInterior S = S ∩ interior (deltaClosure S) := by
  rw [← compl_inj_iff, compl_deltaPreInterior, deltaPreClosure_eq_union_closure_deltaInterior,
    compl_inter, deltaInterior_compl, closure_compl]

/-- The $\delta$-interior of $\mathbb{P}\mathrm{int}_\delta(S)$ equals
$\delta\text{-}\mathrm{int}(S)$. -/
theorem deltaInterior_deltaPreInterior {S : Set X} :
    deltaInterior (deltaPreInterior S) = deltaInterior S :=
  Subset.antisymm (deltaInterior_mono deltaPreInterior_subset)
    (deltaInterior_maximal (deltaPreInterior_maximal deltaInterior_subset
      isDeltaOpen_deltaInterior.isDeltaPreopen) isDeltaOpen_deltaInterior)

/-- The $\delta$-closure of $\mathbb{P}\mathrm{cl}_\delta(S)$ equals
$\delta\text{-}\mathrm{cl}(S)$. -/
theorem deltaClosure_deltaPreClosure {S : Set X} :
    deltaClosure (deltaPreClosure S) = deltaClosure S := by
  rw [← compl_inj_iff, compl_deltaClosure, compl_deltaClosure, compl_deltaPreClosure,
    deltaInterior_deltaPreInterior]

/-- Raychaudhuri–Mukherjee identity (3):
$\mathbb{P}\mathrm{cl}_\delta(\mathbb{P}\mathrm{int}_\delta(S)) =
\mathbb{P}\mathrm{int}_\delta(S) \cup \overline{\delta\text{-}\mathrm{int}(S)}$. -/
theorem deltaPreClosure_deltaPreInterior {S : Set X} :
    deltaPreClosure (deltaPreInterior S) = deltaPreInterior S ∪ closure (deltaInterior S) := by
  rw [deltaPreClosure_eq_union_closure_deltaInterior, deltaInterior_deltaPreInterior]

/-- Raychaudhuri–Mukherjee identity (4):
$\mathbb{P}\mathrm{int}_\delta(\mathbb{P}\mathrm{cl}_\delta(S)) =
\mathbb{P}\mathrm{cl}_\delta(S) \cap \mathrm{int}(\delta\text{-}\mathrm{cl}(S))$. -/
theorem deltaPreInterior_deltaPreClosure {S : Set X} :
    deltaPreInterior (deltaPreClosure S) = deltaPreClosure S ∩ interior (deltaClosure S) := by
  rw [deltaPreInterior_eq_inter_interior_deltaClosure, deltaClosure_deltaPreClosure]

/-- Distributivity of `deltaPreInterior` over intersections with $\delta\text{-}\mathrm{int}(S)$. -/
theorem deltaPreInterior_deltaInterior_inter {S N : Set X} :
    deltaPreInterior (deltaInterior S ∩ N) = deltaInterior S ∩ deltaPreInterior N := by
  refine Subset.antisymm
    (subset_inter (deltaPreInterior_subset.trans inter_subset_left)
      (deltaPreInterior_mono inter_subset_right)) ?_
  exact deltaPreInterior_maximal (inter_subset_inter_right _ deltaPreInterior_subset)
    (isDeltaOpen_deltaInterior.inter_isDeltaPreopen isDeltaPreopen_deltaPreInterior)

/-- Distributivity of `deltaPreClosure` over unions with $\delta\text{-}\mathrm{cl}(S)$. -/
theorem deltaPreClosure_deltaClosure_union {S N : Set X} :
    deltaPreClosure (deltaClosure S ∪ N) = deltaClosure S ∪ deltaPreClosure N := by
  rw [← compl_inj_iff, compl_deltaPreClosure, compl_union, compl_union, compl_deltaClosure,
    compl_deltaPreClosure, deltaPreInterior_deltaInterior_inter]

/-- Distributivity of `deltaPreInterior` over unions with a clopen set. -/
theorem _root_.IsClopen.deltaPreInterior_union {S N : Set X} (hS : IsClopen S) :
    deltaPreInterior (S ∪ N) = deltaPreInterior S ∪ deltaPreInterior N := by
  refine Subset.antisymm (fun x hx ↦ ?_) deltaPreInterior_union_superset
  by_cases hxS : x ∈ S
  · refine Or.inl ?_
    rw [hS.isOpen.isDeltaPreopen.deltaPreInterior_eq]
    exact hxS
  · refine Or.inr ?_
    have hmem : x ∈ deltaInterior Sᶜ ∩ deltaPreInterior (S ∪ N) :=
      ⟨(hS.compl.isDeltaOpen.deltaInterior_eq.symm ▸ hxS), hx⟩
    rw [← deltaPreInterior_deltaInterior_inter, hS.compl.isDeltaOpen.deltaInterior_eq] at hmem
    exact deltaPreInterior_mono (fun _ (hy : _ ∈ Sᶜ ∩ (S ∪ N)) ↦ hy.2.resolve_left hy.1) hmem

/-- Distributivity of `deltaPreClosure` over intersections with a clopen set. -/
theorem _root_.IsClopen.deltaPreClosure_inter {S N : Set X} (hS : IsClopen S) :
    deltaPreClosure (S ∩ N) = deltaPreClosure S ∩ deltaPreClosure N := by
  rw [← compl_inj_iff, compl_deltaPreClosure, compl_inter, compl_inter, compl_deltaPreClosure,
    compl_deltaPreClosure]
  exact hS.compl.deltaPreInterior_union

end RaychaudhuriMukherjee

section SemiregularCoincidence

variable {X : Type*} [TopologicalSpace X]

/-- In a semiregular space, a subset is $\delta$-preopen if and only if it is preopen. -/
theorem IsSemiregularSpace.isDeltaPreopen_iff_isPreopen [IsSemiregularSpace X] {s : Set X} :
    IsDeltaPreopen s ↔ IsPreopen s := by
  rw [isDeltaPreopen_iff, isPreopen_iff, IsSemiregularSpace.deltaClosure_eq_closure]

/-- In a semiregular space, a subset is $\delta$-preclosed if and only if it is preclosed. -/
theorem IsSemiregularSpace.isDeltaPreclosed_iff_isPreclosed [IsSemiregularSpace X] {s : Set X} :
    IsDeltaPreclosed s ↔ IsPreclosed s := by
  rw [isDeltaPreclosed_iff, isPreclosed_iff, IsSemiregularSpace.isDeltaPreopen_iff_isPreopen]

/-- In a semiregular space, $\mathbb{P}\mathrm{int}_\delta(A) = \mathbb{P}\mathrm{int}(A)$. -/
theorem IsSemiregularSpace.deltaPreInterior_eq_preInterior [IsSemiregularSpace X] {A : Set X} :
    deltaPreInterior A = preInterior A := by
  rw [deltaPreInterior_eq_inter_interior_deltaClosure, preInterior_eq_inter_interior_closure,
    IsSemiregularSpace.deltaClosure_eq_closure]

/-- In a semiregular space, $\mathbb{P}\mathrm{cl}_\delta(A) = \mathbb{P}\mathrm{cl}(A)$. -/
theorem IsSemiregularSpace.deltaPreClosure_eq_preClosure [IsSemiregularSpace X] {A : Set X} :
    deltaPreClosure A = preClosure A := by
  rw [deltaPreClosure_eq_union_closure_deltaInterior, preClosure_eq_union_closure_interior,
    IsSemiregularSpace.deltaInterior_eq_interior]

end SemiregularCoincidence

section Witnesses

/-- On `WithTopology (Fin 4) fin4ChainTopology`, `{1}` is $\delta$-preopen (while not preopen or
$\beta$-open, see `TopologicalSpace.not_isPreopen_singleton_one_fin4`). -/
theorem isDeltaPreopen_singleton_one_fin4 :
    IsDeltaPreopen ({WithTopology.toTopology fin4ChainTopology 1} :
      Set (WithTopology (Fin 4) fin4ChainTopology)) := by
  let a0 : WithTopology (Fin 4) fin4ChainTopology := WithTopology.toTopology fin4ChainTopology 0
  let a1 : WithTopology (Fin 4) fin4ChainTopology := WithTopology.toTopology fin4ChainTopology 1
  have hdc : deltaClosure ({a1} : Set (WithTopology (Fin 4) fin4ChainTopology)) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦
      mem_deltaClosure_iff_forall_isOpen.mpr fun A hA hxA ↦ ?_
    have hAne : A.Nonempty := ⟨x, hxA⟩
    rw [WithTopology.isOpen_iff, isOpen_fin4ChainTopology_iff] at hA
    have h0A : a0 ∈ A := by
      have ha0 : (0 : Fin 4) ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' A := by
        rcases hA with hA | hA | hA | hA
        · obtain ⟨y, hy⟩ := hAne
          have hy' : y.ofTopology ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' A := by
            simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using hy
          rw [hA] at hy'
          exact False.elim hy'
        · rw [hA]; rfl
        · rw [hA]; exact Or.inl rfl
        · rw [hA]; trivial
      simpa only [mem_preimage] using ha0
    have hclA : closure A = Set.univ := by
      refine eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun W hW hzW ↦ ?_
      have hWne : W.Nonempty := ⟨z, hzW⟩
      rw [WithTopology.isOpen_iff, isOpen_fin4ChainTopology_iff] at hW
      have h0W : a0 ∈ W := by
        have hw0 : (0 : Fin 4) ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' W := by
          rcases hW with hW | hW | hW | hW
          · obtain ⟨y, hy⟩ := hWne
            have hy' : y.ofTopology ∈ WithTopology.toTopology fin4ChainTopology ⁻¹' W := by
              simpa only [mem_preimage, WithTopology.toTopology_ofTopology] using hy
            rw [hW] at hy'
            exact False.elim hy'
          · rw [hW]; rfl
          · rw [hW]; exact Or.inl rfl
          · rw [hW]; trivial
        simpa only [mem_preimage] using hw0
      exact ⟨a0, h0W, h0A⟩
    rw [hclA, interior_univ]
    exact ⟨a1, rfl, Set.mem_univ a1⟩
  rw [isDeltaPreopen_iff, hdc, interior_univ]
  exact subset_univ _

/-- On Euclidean $\mathbb{R}$, $[0, 1]$ is not $\delta$-preopen (though it is $\beta$-open and hence
$e^*$-open, see `TopologicalSpace.isBetaOpen_Icc_zero_one_real`). -/
theorem not_isDeltaPreopen_Icc_zero_one_real : ¬ IsDeltaPreopen (Set.Icc (0 : ℝ) 1) := by
  rw [IsSemiregularSpace.isDeltaPreopen_iff_isPreopen]
  exact not_isPreopen_Icc_zero_one_real

/-- On Euclidean $\mathbb{R}$, $\mathbb{Q}$ is $\delta$-preopen. -/
theorem isDeltaPreopen_rat_real : IsDeltaPreopen (Set.range ((↑) : ℚ → ℝ)) :=
  isPreopen_rat_real.isDeltaPreopen

/-- On Euclidean $\mathbb{R}$, $(\mathbb{R} \setminus \mathbb{Q}) \cup \{0\}$ is
$\delta$-preopen. -/
theorem isDeltaPreopen_irrational_insert_zero_real :
    IsDeltaPreopen (insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))ᶜ) := by
  refine IsPreopen.isDeltaPreopen ?_
  rw [isPreopen_iff]
  have hirr : {x : ℝ | Irrational x} = (Set.range ((↑) : ℚ → ℝ))ᶜ := by
    ext x
    simp [Irrational]
  have hcl : closure (insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))ᶜ) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    exact closure_mono (subset_insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))ᶜ)
      ((hirr ▸ dense_irrational.closure_eq) ▸ Set.mem_univ x)
  rw [hcl, interior_univ]
  exact subset_univ _

/-- On Euclidean $\mathbb{R}$, the singleton $\{0\}$ (intersection of $\mathbb{Q}$ and
$(\mathbb{R} \setminus \mathbb{Q}) \cup \{0\}$) is not $\delta$-preopen, witnessing that
$\delta$-preopen sets are not closed under binary intersections. -/
theorem not_isDeltaPreopen_singleton_zero_real : ¬ IsDeltaPreopen ({(0 : ℝ)} : Set ℝ) := by
  rw [IsSemiregularSpace.isDeltaPreopen_iff_isPreopen, isPreopen_iff, isClosed_singleton.closure_eq]
  intro h
  have hmem : (0 : ℝ) ∈ interior ({(0 : ℝ)} : Set ℝ) := h rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : ℝ) hmem
  have hne : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzero : (ε / 2 : ℝ) = 0 := interior_subset (hball hne)
  linarith

end Witnesses

end TopologicalSpace
