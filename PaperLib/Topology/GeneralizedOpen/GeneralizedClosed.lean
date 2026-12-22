module

public import PaperLib.Topology.GeneralizedOpen.CSet

/-!
# Generalized Closed Sets, Weakly Closed Sets, and g-Normal Spaces

This module develops Levine's generalized closed and open sets ($g$-closed and $g$-open),
Sundaram's weakly closed and open sets ($w$-closed and $w$-open) together with their singleton
structural theory, and $g$-normal topological spaces:

1. **Generalized closed and open sets (Levine 1970)**: `TopologicalSpace.IsGClosed s`
   ($\overline{s} \subseteq U$ whenever $s \subseteq U$ and $U$ is open) and
   `TopologicalSpace.IsGOpen s` ($s^c$ is $g$-closed), complement duality, interior
   characterization ($F \subseteq \mathrm{int}(s)$ for every closed $F \subseteq s$), inclusion of
   closed/open sets, discrete spaces, binary unions of $g$-closed sets, and binary intersections
   of $g$-open sets.
2. **Weakly closed and open sets (Sundaram 2000)**: `TopologicalSpace.IsWClosed s`
   ($\overline{s} \subseteq U$ whenever $s \subseteq U$ and $U$ is semi-open) and
   `TopologicalSpace.IsWOpen s` ($s^c$ is $w$-closed), complement duality, semi-closed interior
   characterization, hierarchy $\mathrm{closed} \implies w\text{-closed} \implies g\text{-closed}$
   and $\mathrm{open} \implies w\text{-open} \implies g\text{-open}$, discrete spaces, binary
   unions/intersections, and general singleton structural theorems (closure in $T_0$ spaces,
   clopenness of $\overline{\{x\}}$ when $\{x\}$ is $w$-closed and non-closed, transfer along
   points of $\overline{\{x\}}$, $C$-set property of $\{y\}^c$, and maximality for $w$-open
   supersets of $\{x\}^c$ when $\{x\}$ is not $w$-closed).
3. **$g$-normal spaces**: `TopologicalSpace.IsGNormalSpace X` (disjoint closed subsets admit
   disjoint $g$-open neighborhoods), the instance from `NormalSpace`, and the equivalence
   `TopologicalSpace.isGNormalSpace_iff_normalSpace : IsGNormalSpace X ↔ NormalSpace X`.
4. **Separation witnesses**: Sierpiński space `Prop` (`not_isGClosed_singleton_true_prop`,
   `not_isWClosed_singleton_true_prop`, `not_isClosed_singleton_true_prop`), the 3-point space
   `fin3SingleOpenTopology` separating `IsGClosed` from `IsWClosed` and `IsClosed`, indiscrete
   `Bool` separating `IsWClosed` from `IsClosed`, discrete `Bool` witnessing `IsGNormalSpace`, and
   `fin3VeeTopology` on `Fin 3` witnessing failure of `IsGNormalSpace`.

## Main declarations

- `TopologicalSpace.IsGClosed`, `TopologicalSpace.isGClosed_def`,
  `TopologicalSpace.isGClosed_iff`, `TopologicalSpace.IsGOpen`, `TopologicalSpace.isGOpen_def`,
  `TopologicalSpace.isGOpen_iff`: $g$-closed and $g$-open subsets and their basic API.
- `TopologicalSpace.IsWClosed`, `TopologicalSpace.isWClosed_def`,
  `TopologicalSpace.isWClosed_iff`, `TopologicalSpace.IsWOpen`, `TopologicalSpace.isWOpen_def`,
  `TopologicalSpace.isWOpen_iff`: $w$-closed and $w$-open subsets, hierarchy, and singleton
  structural theorems.
- `TopologicalSpace.IsGNormalSpace`, `TopologicalSpace.isGNormalSpace_def`,
  `TopologicalSpace.isGNormalSpace_iff`, `NormalSpace.toIsGNormalSpace`,
  `TopologicalSpace.isGNormalSpace_iff_normalSpace`: $g$-normal topological spaces and equivalence
  with `NormalSpace`.
- `TopologicalSpace.not_isGClosed_singleton_true_prop`,
  `TopologicalSpace.not_isWClosed_singleton_true_prop`,
  `TopologicalSpace.not_isClosed_singleton_true_prop`, `TopologicalSpace.fin3SingleOpenTopology`,
  `TopologicalSpace.isGClosed_singleton_one_fin3SingleOpen`,
  `TopologicalSpace.not_isWClosed_singleton_one_fin3SingleOpen`,
  `TopologicalSpace.not_isClosed_singleton_one_fin3SingleOpen`,
  `TopologicalSpace.isWClosed_singleton_true_indiscrete_bool`,
  `TopologicalSpace.not_isClosed_singleton_true_indiscrete_bool`,
  `TopologicalSpace.isGNormalSpace_bool`, `TopologicalSpace.fin3VeeTopology`,
  `TopologicalSpace.not_isGNormalSpace_fin3Vee`: concrete separation witnesses.

## References

* Neeraj Kumar Tomar, M. C. Sharma, Amit Ujlayan, *H*-Normal Spaces and Some Related Functions*,
  arXiv:2506.16075 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

section GClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$g$-closed** (Levine 1970) if
$\overline{s} \subseteq U$ whenever $s \subseteq U$ and $U$ is open. -/
def IsGClosed (s : Set X) : Prop :=
  ∀ U : Set X, s ⊆ U → IsOpen U → closure s ⊆ U

/-- Explicit equational unfolding of `TopologicalSpace.IsGClosed`. -/
lemma isGClosed_def (s : Set X) :
    IsGClosed s = (∀ U : Set X, s ⊆ U → IsOpen U → closure s ⊆ U) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsGClosed`. -/
@[simp, grind =]
lemma isGClosed_iff {s : Set X} :
    IsGClosed s ↔ ∀ U : Set X, s ⊆ U → IsOpen U → closure s ⊆ U :=
  Iff.rfl

/-- A subset $s \subseteq X$ of a topological space is **$g$-open** (Levine 1970) if its
complement $s^c$ is $g$-closed. -/
def IsGOpen (s : Set X) : Prop :=
  IsGClosed sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsGOpen`. -/
lemma isGOpen_def (s : Set X) : IsGOpen s = IsGClosed sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsGOpen`. -/
@[simp, grind =]
lemma isGOpen_iff {s : Set X} : IsGOpen s ↔ IsGClosed sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $g$-open if and only if $s$ is $g$-closed. -/
theorem isGOpen_compl_iff {s : Set X} : IsGOpen sᶜ ↔ IsGClosed s := by
  rw [isGOpen_iff, compl_compl]

/-- A complement $s^c$ is $g$-closed if and only if $s$ is $g$-open. -/
theorem isGClosed_compl_iff {s : Set X} : IsGClosed sᶜ ↔ IsGOpen s :=
  Iff.rfl

/-- A subset $s \subseteq X$ is $g$-open if and only if every closed subset $F \subseteq s$ is
contained in $\mathrm{int}(s)$. -/
theorem isGOpen_iff_subset_interior {s : Set X} :
    IsGOpen s ↔ ∀ F : Set X, IsClosed F → F ⊆ s → F ⊆ interior s := by
  rw [isGOpen_iff, isGClosed_iff]
  constructor
  · intro hs F hF hFs
    have hsub : closure sᶜ ⊆ Fᶜ := hs Fᶜ (compl_subset_compl.mpr hFs) hF.isOpen_compl
    rw [closure_compl] at hsub
    exact compl_subset_compl.mp hsub
  · intro hs U hsU hU
    have hsub : Uᶜ ⊆ interior s := hs Uᶜ hU.isClosed_compl (compl_subset_comm.mp hsU)
    rw [closure_compl]
    exact compl_subset_comm.mp hsub

/-- Every closed subset of a topological space is $g$-closed. -/
theorem _root_.IsClosed.isGClosed {s : Set X} (hs : IsClosed s) : IsGClosed s := by
  rw [isGClosed_iff]
  intro U hsU _
  rwa [hs.closure_eq]

/-- Every open subset of a topological space is $g$-open. -/
theorem _root_.IsOpen.isGOpen {s : Set X} (hs : IsOpen s) : IsGOpen s :=
  isGOpen_iff.mpr hs.isClosed_compl.isGClosed

/-- The empty subset of a topological space is $g$-closed. -/
theorem isGClosed_empty : IsGClosed (∅ : Set X) :=
  isClosed_empty.isGClosed

/-- The whole space `Set.univ` is $g$-closed. -/
theorem isGClosed_univ : IsGClosed (Set.univ : Set X) :=
  isClosed_univ.isGClosed

/-- The empty subset of a topological space is $g$-open. -/
theorem isGOpen_empty : IsGOpen (∅ : Set X) :=
  isOpen_empty.isGOpen

/-- The whole space `Set.univ` is $g$-open. -/
theorem isGOpen_univ : IsGOpen (Set.univ : Set X) :=
  isOpen_univ.isGOpen

/-- In a discrete topological space, every subset is $g$-closed. -/
theorem isGClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsGClosed s :=
  (isClosed_discrete s).isGClosed

/-- In a discrete topological space, every subset is $g$-open. -/
theorem isGOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsGOpen s :=
  (isOpen_discrete s).isGOpen

/-- The union of two $g$-closed subsets is $g$-closed. -/
theorem IsGClosed.union {s t : Set X} (hs : IsGClosed s) (ht : IsGClosed t) :
    IsGClosed (s ∪ t) := by
  rw [isGClosed_iff] at hs ht ⊢
  intro U hstU hU
  rw [closure_union]
  exact union_subset (hs U (subset_union_left.trans hstU) hU)
    (ht U (subset_union_right.trans hstU) hU)

/-- The intersection of two $g$-open subsets is $g$-open. -/
theorem IsGOpen.inter {s t : Set X} (hs : IsGOpen s) (ht : IsGOpen t) :
    IsGOpen (s ∩ t) := by
  rw [isGOpen_iff, compl_inter]
  exact (isGOpen_iff.mp hs).union (isGOpen_iff.mp ht)

end GClosed

section WClosed

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$w$-closed** (Sundaram 2000) if
$\overline{s} \subseteq U$ whenever $s \subseteq U$ and $U \subseteq \overline{\mathrm{int}(U)}$. -/
def IsWClosed (s : Set X) : Prop :=
  ∀ U : Set X, s ⊆ U → U ⊆ closure (interior U) → closure s ⊆ U

/-- Explicit equational unfolding of `TopologicalSpace.IsWClosed`. -/
lemma isWClosed_def (s : Set X) :
    IsWClosed s = (∀ U : Set X, s ⊆ U → U ⊆ closure (interior U) → closure s ⊆ U) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsWClosed`. -/
@[simp, grind =]
lemma isWClosed_iff {s : Set X} :
    IsWClosed s ↔ ∀ U : Set X, s ⊆ U → U ⊆ closure (interior U) → closure s ⊆ U :=
  Iff.rfl

/-- A subset $s \subseteq X$ of a topological space is **$w$-open** (Sundaram 2000) if its
complement $s^c$ is $w$-closed. -/
def IsWOpen (s : Set X) : Prop :=
  IsWClosed sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsWOpen`. -/
lemma isWOpen_def (s : Set X) : IsWOpen s = IsWClosed sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsWOpen`. -/
@[simp, grind =]
lemma isWOpen_iff {s : Set X} : IsWOpen s ↔ IsWClosed sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $w$-open if and only if $s$ is $w$-closed. -/
theorem isWOpen_compl_iff {s : Set X} : IsWOpen sᶜ ↔ IsWClosed s := by
  rw [isWOpen_iff, compl_compl]

/-- A complement $s^c$ is $w$-closed if and only if $s$ is $w$-open. -/
theorem isWClosed_compl_iff {s : Set X} : IsWClosed sᶜ ↔ IsWOpen s :=
  Iff.rfl

/-- A subset $s \subseteq X$ is $w$-open if and only if every subset $F \subseteq s$ with
$\mathrm{int}(\overline{F}) \subseteq F$ is contained in $\mathrm{int}(s)$. -/
theorem isWOpen_iff_subset_interior {s : Set X} :
    IsWOpen s ↔ ∀ F : Set X, interior (closure F) ⊆ F → F ⊆ s → F ⊆ interior s := by
  rw [isWOpen_iff, isWClosed_iff]
  constructor
  · intro hs F hF hFs
    have hFc : Fᶜ ⊆ closure (interior Fᶜ) := by
      rw [interior_compl, closure_compl]
      exact compl_subset_compl.mpr hF
    have hsub : closure sᶜ ⊆ Fᶜ := hs Fᶜ (compl_subset_compl.mpr hFs) hFc
    rw [closure_compl] at hsub
    exact compl_subset_compl.mp hsub
  · intro hs U hsU hU
    have hUc : interior (closure Uᶜ) ⊆ Uᶜ := by
      rw [closure_compl, interior_compl]
      exact compl_subset_compl.mpr hU
    have hsub : Uᶜ ⊆ interior s := hs Uᶜ hUc (compl_subset_comm.mp hsU)
    rw [closure_compl]
    exact compl_subset_comm.mp hsub

/-- Every closed subset of a topological space is $w$-closed. -/
theorem _root_.IsClosed.isWClosed {s : Set X} (hs : IsClosed s) : IsWClosed s := by
  rw [isWClosed_iff]
  intro U hsU _
  rwa [hs.closure_eq]

/-- Every open subset of a topological space is $w$-open. -/
theorem _root_.IsOpen.isWOpen {s : Set X} (hs : IsOpen s) : IsWOpen s :=
  isWOpen_iff.mpr hs.isClosed_compl.isWClosed

/-- Every $w$-closed subset of a topological space is $g$-closed. -/
theorem IsWClosed.isGClosed {s : Set X} (hs : IsWClosed s) : IsGClosed s :=
  isGClosed_iff.mpr fun U hsU hU ↦
    isWClosed_iff.mp hs U hsU (hU.interior_eq.symm ▸ subset_closure)

/-- Every $w$-open subset of a topological space is $g$-open. -/
theorem IsWOpen.isGOpen {s : Set X} (hs : IsWOpen s) : IsGOpen s :=
  isGOpen_iff.mpr (isWOpen_iff.mp hs).isGClosed

/-- The empty subset of a topological space is $w$-closed. -/
theorem isWClosed_empty : IsWClosed (∅ : Set X) :=
  isClosed_empty.isWClosed

/-- The whole space `Set.univ` is $w$-closed. -/
theorem isWClosed_univ : IsWClosed (Set.univ : Set X) :=
  isClosed_univ.isWClosed

/-- The empty subset of a topological space is $w$-open. -/
theorem isWOpen_empty : IsWOpen (∅ : Set X) :=
  isOpen_empty.isWOpen

/-- The whole space `Set.univ` is $w$-open. -/
theorem isWOpen_univ : IsWOpen (Set.univ : Set X) :=
  isOpen_univ.isWOpen

/-- In a discrete topological space, every subset is $w$-closed. -/
theorem isWClosed_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsWClosed s :=
  (isClosed_discrete s).isWClosed

/-- In a discrete topological space, every subset is $w$-open. -/
theorem isWOpen_of_discreteTopology [DiscreteTopology X] (s : Set X) : IsWOpen s :=
  (isOpen_discrete s).isWOpen

/-- The union of two $w$-closed subsets is $w$-closed. -/
theorem IsWClosed.union {s t : Set X} (hs : IsWClosed s) (ht : IsWClosed t) :
    IsWClosed (s ∪ t) := by
  rw [isWClosed_iff] at hs ht ⊢
  intro U hstU hU
  rw [closure_union]
  exact union_subset (hs U (subset_union_left.trans hstU) hU)
    (ht U (subset_union_right.trans hstU) hU)

/-- The intersection of two $w$-open subsets is $w$-open. -/
theorem IsWOpen.inter {s t : Set X} (hs : IsWOpen s) (ht : IsWOpen t) :
    IsWOpen (s ∩ t) := by
  rw [isWOpen_iff, compl_inter]
  exact (isWOpen_iff.mp hs).union (isWOpen_iff.mp ht)

/-- In a $T_0$ topological space, every $w$-closed singleton `{x}` is closed. -/
theorem IsWClosed.isClosed_of_t0Space_singleton [T0Space X] {x : X}
    (hx : IsWClosed ({x} : Set X)) : IsClosed ({x} : Set X) := by
  refine closure_subset_iff_isClosed.mp fun y hy ↦ ?_
  have hxy : Inseparable x y := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    refine ⟨fun hxU ↦ isGClosed_iff.mp hx.isGClosed U (singleton_subset_iff.mpr hxU) hU hy,
      fun hyU ↦ ?_⟩
    obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hy U hU hyU
    exact (mem_singleton_iff.mp hzx) ▸ hzU
  exact hxy.eq.symm

/-- If `{x}` is $w$-closed, then every open set meeting $\overline{\{x\}}$ contains
$\overline{\{x\}}$. -/
theorem IsWClosed.closure_singleton_subset_isOpen_of_mem {x : X} (hx : IsWClosed ({x} : Set X))
    {O : Set X} (hO : IsOpen O) (hne : (O ∩ closure ({x} : Set X)).Nonempty) :
    closure ({x} : Set X) ⊆ O := by
  obtain ⟨z, hzO, hzx⟩ := hne
  obtain ⟨w, hwO, hwx⟩ := mem_closure_iff.mp hzx O hO hzO
  have hxO : x ∈ O := (mem_singleton_iff.mp hwx) ▸ hwO
  exact isGClosed_iff.mp hx.isGClosed O (singleton_subset_iff.mpr hxO) hO

/-- If `{x}` is $w$-closed and not closed, then its closure $\overline{\{x\}}$ is clopen. -/
theorem IsWClosed.isClopen_closure_singleton {x : X} (hx : IsWClosed ({x} : Set X))
    (hnc : ¬ IsClosed ({x} : Set X)) : IsClopen (closure ({x} : Set X)) := by
  refine ⟨isClosed_closure, ?_⟩
  by_cases hx_int : x ∈ interior (closure ({x} : Set X))
  · have hsub : closure ({x} : Set X) ⊆ interior (closure ({x} : Set X)) :=
      hx.closure_singleton_subset_isOpen_of_mem isOpen_interior
        ⟨x, hx_int, subset_closure rfl⟩
    rw [← Subset.antisymm interior_subset hsub]
    exact isOpen_interior
  · have hx_cl : x ∈ closure (closure ({x} : Set X))ᶜ := by
      rwa [closure_compl, mem_compl_iff]
    let U : Set X := (closure ({x} : Set X))ᶜ ∪ {x}
    have hU_semi : U ⊆ closure (interior U) := by
      have hint : (closure ({x} : Set X))ᶜ ⊆ interior U :=
        interior_maximal subset_union_left isClosed_closure.isOpen_compl
      have hsub : U ⊆ closure (closure ({x} : Set X))ᶜ :=
        union_subset subset_closure (singleton_subset_iff.mpr hx_cl)
      exact hsub.trans (closure_mono hint)
    have hcl_sub : closure ({x} : Set X) ⊆ U :=
      isWClosed_iff.mp hx U subset_union_right hU_semi
    have hsub_x : closure ({x} : Set X) ⊆ {x} := fun z hz ↦ by
      rcases hcl_sub hz with hz' | hz'
      · exact False.elim (hz' hz)
      · exact hz'
    exact False.elim (hnc (closure_subset_iff_isClosed.mp hsub_x))

/-- If `{x}` is $w$-closed and $y \in \overline{\{x\}}$, then
$\overline{\{y\}} = \overline{\{x\}}$. -/
theorem IsWClosed.closure_singleton_eq_of_mem {x y : X} (hx : IsWClosed ({x} : Set X))
    (hy : y ∈ closure ({x} : Set X)) : closure ({y} : Set X) = closure ({x} : Set X) := by
  refine Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hy) isClosed_closure) ?_
  refine closure_minimal (singleton_subset_iff.mpr ?_) isClosed_closure
  rw [mem_closure_iff]
  intro O hO hxO
  have hsub : closure ({x} : Set X) ⊆ O :=
    isGClosed_iff.mp hx.isGClosed O (singleton_subset_iff.mpr hxO) hO
  exact ⟨y, hsub hy, rfl⟩

/-- If `{x}` is $w$-closed and not closed, then every singleton `{y}` with $y \in \overline{\{x\}}$
is also $w$-closed. -/
theorem IsWClosed.isWClosed_singleton_of_mem_closure {x y : X} (hx : IsWClosed ({x} : Set X))
    (hnc : ¬ IsClosed ({x} : Set X)) (hy : y ∈ closure ({x} : Set X)) :
    IsWClosed ({y} : Set X) := by
  have hclopen : IsClopen (closure ({x} : Set X)) := hx.isClopen_closure_singleton hnc
  rw [isWClosed_iff]
  intro U hyU hU
  have hy_mem_cl : y ∈ closure (interior U) := hU (hyU rfl)
  have hne : (interior U ∩ closure ({x} : Set X)).Nonempty := by
    obtain ⟨z, hz_cl, hz_int⟩ := mem_closure_iff.mp hy_mem_cl _ hclopen.isOpen hy
    exact ⟨z, hz_int, hz_cl⟩
  have hsub_int : closure ({x} : Set X) ⊆ interior U :=
    hx.closure_singleton_subset_isOpen_of_mem isOpen_interior hne
  rw [hx.closure_singleton_eq_of_mem hy]
  exact hsub_int.trans interior_subset

/-- If `{x}` is $w$-closed and not closed, then `{y}ᶜ` is a $C$-set for every
$y \in \overline{\{x\}}$. -/
theorem IsWClosed.isCSet_compl_singleton_of_mem_closure {x y : X} (hx : IsWClosed ({x} : Set X))
    (hnc : ¬ IsClosed ({x} : Set X)) (hy : y ∈ closure ({x} : Set X)) :
    IsCSet ({y} : Set X)ᶜ := by
  have hreg : IsRegularOpen (interior ({y} : Set X)ᶜ) := by
    rw [interior_compl, hx.closure_singleton_eq_of_mem hy]
    exact (hx.isClopen_closure_singleton hnc).compl.isRegularOpen
  exact (isAlphaStarSet_iff_isRegularOpen_interior.mpr hreg).isCSet

/-- If `{x}` is not $w$-closed, then the only $w$-open set containing `{x}ᶜ` is `Set.univ`. -/
theorem eq_univ_of_compl_singleton_subset_of_not_isWClosed {x : X}
    (hnw : ¬ IsWClosed ({x} : Set X)) {U : Set X} (hsub : ({x} : Set X)ᶜ ⊆ U) (hU : IsWOpen U) :
    U = Set.univ := by
  by_cases hxU : x ∈ U
  · refine eq_univ_iff_forall.mpr fun z ↦ ?_
    by_cases hzx : z = x
    · exact hzx ▸ hxU
    · exact hsub hzx
  · have hEq : U = ({x} : Set X)ᶜ :=
      Subset.antisymm (fun _ hz hzx ↦ hxU (hzx ▸ hz)) hsub
    exact False.elim (hnw (isWOpen_compl_iff.mp (hEq ▸ hU)))

end WClosed

section GNormalSpace

/-- A topological space $X$ is **$g$-normal** if any two disjoint closed subsets admit disjoint
$g$-open neighborhoods. -/
class IsGNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two disjoint closed sets $A, B \subseteq X$ admit disjoint $g$-open sets $U, V$ with
  $A \subseteq U$ and $B \subseteq V$. -/
  gNormal : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V

/-- Explicit equational unfolding of `TopologicalSpace.IsGNormalSpace`. -/
lemma isGNormalSpace_def (X : Type*) [TopologicalSpace X] :
    IsGNormalSpace X =
      (∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V) :=
  propext ⟨fun h ↦ h.gNormal, fun h ↦ ⟨h⟩⟩

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding characterization of `TopologicalSpace.IsGNormalSpace`. -/
@[grind =]
lemma isGNormalSpace_iff :
    IsGNormalSpace X ↔
      ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U V : Set X, IsGOpen U ∧ IsGOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.gNormal, fun h ↦ ⟨h⟩⟩

/-- Every normal topological space is $g$-normal. -/
instance (priority := 100) _root_.NormalSpace.toIsGNormalSpace [NormalSpace X] :
    IsGNormalSpace X where
  gNormal A B hA hB hAB := by
    obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
    exact ⟨U, V, hU.isGOpen, hV.isGOpen, hAU, hBV, hUV⟩

/-- A topological space is $g$-normal if and only if it is normal. -/
theorem isGNormalSpace_iff_normalSpace : IsGNormalSpace X ↔ NormalSpace X := by
  refine ⟨fun h ↦ ⟨fun A B hA hB hAB ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := h.gNormal A B hA hB hAB
  refine ⟨interior U, interior V, isOpen_interior, isOpen_interior, ?_, ?_,
    hUV.mono interior_subset interior_subset⟩
  · exact (isGOpen_iff_subset_interior.mp hU) A hA hAU
  · exact (isGOpen_iff_subset_interior.mp hV) B hB hBV

end GNormalSpace

section Witnesses

private lemma mem_closure_true_prop : False ∈ closure ({True} : Set Prop) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_false, Filter.mem_top] at hU
  exact ⟨True, hU.symm ▸ trivial, rfl⟩

/-- On Sierpiński space `Prop`, the singleton `{True}` is not $g$-closed. -/
theorem not_isGClosed_singleton_true_prop : ¬ IsGClosed ({True} : Set Prop) := by
  intro h
  have hsub := isGClosed_iff.mp h {True} Subset.rfl isOpen_singleton_true
  exact False.elim (by simpa using hsub mem_closure_true_prop)

/-- On Sierpiński space `Prop`, the singleton `{True}` is not $w$-closed. -/
theorem not_isWClosed_singleton_true_prop : ¬ IsWClosed ({True} : Set Prop) :=
  fun h ↦ not_isGClosed_singleton_true_prop h.isGClosed

/-- On Sierpiński space `Prop`, the singleton `{True}` is not closed. -/
theorem not_isClosed_singleton_true_prop : ¬ IsClosed ({True} : Set Prop) :=
  fun h ↦ not_isGClosed_singleton_true_prop h.isGClosed

/-- The three-point topology on `Fin 3` whose open subsets are `∅`, `{0}`, and `Set.univ`. -/
@[instance_reducible]
def fin3SingleOpenTopology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl
    · simp
    · rcases hV with rfl | rfl | rfl <;> simp
    · simpa using hV
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem huniv)))
    · by_cases hzero : ({0} : Set (Fin 3)) ∈ S
      · refine Or.inr (Or.inl (Set.Subset.antisymm (Set.sUnion_subset fun U hUS ↦ ?_)
          (Set.subset_sUnion_of_mem hzero)))
        rcases hS U hUS with rfl | rfl | rfl
        · exact Set.empty_subset _
        · exact Set.Subset.rfl
        · exact False.elim (huniv hUS)
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨U, hUS, hxU⟩ ↦ ?_)
        rcases hS U hUS with rfl | rfl | rfl
        · exact hxU
        · exact hzero hUS
        · exact huniv hUS

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.fin3SingleOpenTopology`. -/
lemma fin3SingleOpenTopology_def (U : Set (Fin 3)) :
    fin3SingleOpenTopology.IsOpen U = (U = ∅ ∨ U = {0} ∨ U = Set.univ) :=
  rfl

/-- A subset $U \subseteq \mathrm{Fin}\,3$ is open in `fin3SingleOpenTopology` if and only if
$U \in \{\emptyset, \{0\}, \mathrm{univ}\}$. -/
@[grind =]
lemma isOpen_fin3SingleOpenTopology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) fin3SingleOpenTopology U ↔ U = ∅ ∨ U = {0} ∨ U = Set.univ :=
  Iff.rfl

/-- On `(Fin 3, fin3SingleOpenTopology)`, the singleton `{1}` is $g$-closed. -/
theorem isGClosed_singleton_one_fin3SingleOpen :
    @IsGClosed (Fin 3) fin3SingleOpenTopology {1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  rw [isGClosed_iff]
  intro U hsub hU
  rcases isOpen_fin3SingleOpenTopology_iff.mp hU with rfl | rfl | rfl
  · exact False.elim (hsub rfl)
  · have h10 : (1 : Fin 3) = 0 := hsub rfl
    exact absurd h10 (by decide)
  · exact Set.subset_univ _

private lemma mem_closure_singleton_one_fin3SingleOpen :
    (2 : Fin 3) ∈ @closure (Fin 3) fin3SingleOpenTopology {1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  rw [mem_closure_iff]
  intro U hU h2U
  rcases isOpen_fin3SingleOpenTopology_iff.mp hU with rfl | rfl | rfl
  · exact False.elim h2U
  · exact False.elim (by simp at h2U)
  · exact ⟨1, Set.mem_univ _, rfl⟩

/-- On `(Fin 3, fin3SingleOpenTopology)`, the singleton `{1}` is not $w$-closed. -/
theorem not_isWClosed_singleton_one_fin3SingleOpen :
    ¬ @IsWClosed (Fin 3) fin3SingleOpenTopology {1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  intro h
  let U : Set (Fin 3) := {0, 1}
  have hU_open0 : IsOpen ({0} : Set (Fin 3)) :=
    isOpen_fin3SingleOpenTopology_iff.mpr (Or.inr (Or.inl rfl))
  have hcl0 : closure ({0} : Set (Fin 3)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    rw [mem_closure_iff]
    intro O hO hxO
    rcases isOpen_fin3SingleOpenTopology_iff.mp hO with rfl | rfl | rfl
    · exact False.elim hxO
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
  have hU_semi : U ⊆ closure (interior U) := by
    have hint : ({0} : Set (Fin 3)) ⊆ interior U :=
      interior_maximal (fun _ hx ↦ by simp [U, mem_singleton_iff.mp hx]) hU_open0
    have hcl_sub : Set.univ ⊆ closure (interior U) := by
      rw [← hcl0]
      exact closure_mono hint
    exact (Set.subset_univ U).trans hcl_sub
  have hsub := isWClosed_iff.mp h U (fun _ hx ↦ by simp [U, mem_singleton_iff.mp hx]) hU_semi
  have hmem := hsub mem_closure_singleton_one_fin3SingleOpen
  simp [U] at hmem

/-- On `(Fin 3, fin3SingleOpenTopology)`, the singleton `{1}` is not closed. -/
theorem not_isClosed_singleton_one_fin3SingleOpen :
    ¬ @IsClosed (Fin 3) fin3SingleOpenTopology {1} := by
  intro h
  have h2 := (@IsClosed.closure_eq (Fin 3) fin3SingleOpenTopology {1} h) ▸
    mem_closure_singleton_one_fin3SingleOpen
  exact absurd h2 (by decide)

private lemma subset_closure_interior_iff_of_indiscreteTopology {Y : Type*} [TopologicalSpace Y]
    [IndiscreteTopology Y] {U : Set Y} :
    U ⊆ closure (interior U) ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · rcases (IndiscreteTopology.isOpen_iff (interior U)).mp isOpen_interior with h | h
    · left
      rw [h, closure_empty] at hU
      exact subset_empty_iff.mp hU
    · right
      exact eq_univ_of_univ_subset (h ▸ interior_subset)
  · rintro (rfl | rfl)
    · exact empty_subset _
    · rw [interior_univ, closure_univ]

private lemma isWClosed_of_indiscreteTopology {Y : Type*} [TopologicalSpace Y]
    [IndiscreteTopology Y] (s : Set Y) : IsWClosed s := by
  rw [isWClosed_iff]
  intro U hsU hU
  rcases subset_closure_interior_iff_of_indiscreteTopology.mp hU with rfl | rfl
  · rw [subset_empty_iff.mp hsU, closure_empty]
  · exact subset_univ _

/-- On indiscrete `Bool`, the singleton `{true}` is $w$-closed. -/
theorem isWClosed_singleton_true_indiscrete_bool : @IsWClosed Bool ⊤ {true} :=
  @isWClosed_of_indiscreteTopology Bool ⊤ inferInstance {true}

/-- On indiscrete `Bool`, the singleton `{true}` is not closed. -/
theorem not_isClosed_singleton_true_indiscrete_bool : ¬ @IsClosed Bool ⊤ {true} := by
  intro h
  rcases (@IndiscreteTopology.isClosed_iff Bool ⊤ inferInstance {true}).mp h with heq | heq
  · exact (singleton_nonempty true).ne_empty heq
  · have hmem : false ∈ ({true} : Set Bool) := heq.symm ▸ Set.mem_univ false
    simp at hmem

/-- The discrete space `Bool` is $g$-normal. -/
theorem isGNormalSpace_bool : IsGNormalSpace Bool :=
  inferInstance

private lemma fin3Vee_mem_iff {U : Set (Fin 3)} :
    (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ) ↔
      (U.Nonempty → (0 : Fin 3) ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) hne
    · exact False.elim (Set.not_nonempty_empty hne)
    · exact rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Set.mem_univ _
  · intro h0
    by_cases hne : U.Nonempty
    · have h0U : (0 : Fin 3) ∈ U := h0 hne
      by_cases h1U : (1 : Fin 3) ∈ U
      · by_cases h2U : (2 : Fin 3) ∈ U
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          ext x
          fin_cases x <;> simp [h0U, h1U, h2U]
        · refine Or.inr (Or.inr (Or.inl ?_))
          ext x
          fin_cases x <;> simp [h0U, h1U, h2U]
      · by_cases h2U : (2 : Fin 3) ∈ U
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          ext x
          fin_cases x <;> simp [h0U, h1U, h2U]
        · refine Or.inr (Or.inl ?_)
          ext x
          fin_cases x <;> simp [h0U, h1U, h2U]
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The three-point vee topology on `Fin 3` whose open subsets are `∅`, `{0}`, `{0, 1}`,
`{0, 2}`, and `Set.univ`. -/
@[instance_reducible]
def fin3VeeTopology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [fin3Vee_mem_iff] at hU hV ⊢
    rintro ⟨x, hxU, hxV⟩
    exact ⟨hU ⟨x, hxU⟩, hV ⟨x, hxV⟩⟩
  isOpen_sUnion S hS := by
    rw [fin3Vee_mem_iff]
    rintro ⟨x, U, hUS, hxU⟩
    exact ⟨U, hUS, (fin3Vee_mem_iff.mp (hS U hUS)) ⟨x, hxU⟩⟩

/-- Explicit equational unfolding of `IsOpen` for `TopologicalSpace.fin3VeeTopology`. -/
lemma fin3VeeTopology_def (U : Set (Fin 3)) :
    fin3VeeTopology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ) :=
  rfl

/-- A subset $U \subseteq \mathrm{Fin}\,3$ is open in `fin3VeeTopology` if and only if
$U \in \{\emptyset, \{0\}, \{0, 1\}, \{0, 2\}, \mathrm{univ}\}$. -/
@[grind =]
lemma isOpen_fin3VeeTopology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) fin3VeeTopology U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ :=
  Iff.rfl

/-- The three-point space `(Fin 3, fin3VeeTopology)` is not $g$-normal. -/
theorem not_isGNormalSpace_fin3Vee : ¬ @IsGNormalSpace (Fin 3) fin3VeeTopology := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  intro h
  have hnorm : NormalSpace (Fin 3) := isGNormalSpace_iff_normalSpace.mp h
  have hcl1 : IsClosed ({1} : Set (Fin 3)) := by
    rw [← isOpen_compl_iff]
    have hEq : ({1}ᶜ : Set (Fin 3)) = {0, 2} := by
      ext x
      fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hcl2 : IsClosed ({2} : Set (Fin 3)) := by
    rw [← isOpen_compl_iff]
    have hEq : ({2}ᶜ : Set (Fin 3)) = {0, 1} := by
      ext x
      fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hdisj : Disjoint ({1} : Set (Fin 3)) {2} := by simp
  obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ := normal_separation hcl1 hcl2 hdisj
  have h0U : (0 : Fin 3) ∈ U := (fin3Vee_mem_iff.mp (isOpen_fin3VeeTopology_iff.mp hU)) ⟨1, h1U rfl⟩
  have h0V : (0 : Fin 3) ∈ V := (fin3Vee_mem_iff.mp (isOpen_fin3VeeTopology_iff.mp hV)) ⟨2, h2V rfl⟩
  exact Set.disjoint_left.mp hUV h0U h0V

end Witnesses

end TopologicalSpace
