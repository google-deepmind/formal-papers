module

public import PaperLib.Topology.Proximity.Primal
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Efremovič Proximity Spaces

This module develops Efremovič proximity spaces on a type $X$, their basic relation calculus and
Efremovič splitting properties, proximity neighborhoods and the induced Kuratowski closure operator
and topology $\tau_\delta$, the primal local function $A^\diamond(\delta, \mathcal{P})$ relative
to a proximity and its agreement with the primal local function of the induced topology, canonical
discrete and normal-space proximity instances, and separation witnesses on $\mathbb{R}$.

## Main declarations

- `EfremovicProximity`: bundled Efremovič proximity relation on `Set X` (symmetry, finite-union
  distributivity, nonemptiness of related sets, proximity of intersecting sets, and Efremovič
  separation), with `@[ext]` and core calculus (`symm`, `union_iff`, `Rel.mono`, `empty_left`,
  `empty_right`, `exists_split`, `rel_of_rel_singleton_of_singleton_rel`).
- `EfremovicProximity.IsNhds`, `EfremovicProximity.closure`,
  `EfremovicProximity.isKuratowskiClosureOp_closure`, `EfremovicProximity.toTopologicalSpace`,
  `EfremovicProximity.isNhds_iff_mem_nhds`: proximity neighborhoods
  $\{x\} \not\delta U^c$, the induced Kuratowski closure operator $\mathrm{cl}_\delta(A) =
  \{x \in X \mid \{x\} \delta A\}$, and the induced topology $\tau_\delta$ whose neighborhood
  filters coincide with `EfremovicProximity.IsNhds`.
- `EfremovicProximity.IsLocallyInPrimal`, `EfremovicProximity.primalLocalFun`,
  `EfremovicProximity.primalLocalFun_eq_localFun`: the primal local function
  $A^\diamond(\delta, \mathcal{P})$ with respect to a proximity $\delta$ and primal $\mathcal{P}$,
  and its equality with `@Primal.localFun X δ.toTopologicalSpace P A`.
- `EfremovicProximity.discrete`, `EfremovicProximity.toTopologicalSpace_discrete`,
  `EfremovicProximity.ofNormalSpace`,
  `EfremovicProximity.toTopologicalSpace_ofNormalSpace_of_regularSpace`: canonical discrete and
  normal-space Efremovič proximities inducing the discrete and ambient topologies respectively (the
  latter under `[RegularSpace X]`).
- `EfremovicProximity.ofNormalSpace_ne_discrete_real`,
  `EfremovicProximity.primalLocalFun_ofNormalSpace_proper_real`: concrete separation and
  primal-local-function witnesses on $\mathbb{R}$.

## References

* Ahmad Al-Omari, Murad Ozcog, Santanu Acharjee, *Primal-Proximity Spaces*, arXiv:2306.07977
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open Set
open scoped Topology

/-- An **Efremovič proximity** on a type $X$ is a binary relation $\delta$ on $\mathcal{P}(X)$
satisfying symmetry, finite-union distributivity, nonemptiness of related sets, proximity of
intersecting sets, and the strong Efremovič separation axiom. -/
@[ext]
structure EfremovicProximity (X : Type u) where
  /-- The underlying proximity relation between subsets of $X$. -/
  Rel : Set X → Set X → Prop
  /-- Symmetry: if $A$ is proximal to $B$, then $B$ is proximal to $A$. -/
  symm' : ∀ ⦃A B : Set X⦄, Rel A B → Rel B A
  /-- Union distributivity: $A$ is proximal to $B \cup C$ iff $A$ is proximal to $B$ or to $C$. -/
  union_iff' : ∀ ⦃A B C : Set X⦄, Rel A (B ∪ C) ↔ Rel A B ∨ Rel A C
  /-- Related subsets are both nonempty. -/
  nonempty_of_rel' : ∀ ⦃A B : Set X⦄, Rel A B → A.Nonempty ∧ B.Nonempty
  /-- Intersecting subsets are proximal. -/
  rel_of_inter_nonempty' : ∀ ⦃A B : Set X⦄, (A ∩ B).Nonempty → Rel A B
  /-- Efremovič separation: non-proximal subsets $A$ and $B$ admit disjoint sets $C$ and $D$ with
  $A$ non-proximal to $C^c$ and $D^c$ non-proximal to $B$. -/
  exists_sep' :
    ∀ ⦃A B : Set X⦄, ¬ Rel A B → ∃ C D : Set X, ¬ Rel A Cᶜ ∧ ¬ Rel Dᶜ B ∧ Disjoint C D

namespace EfremovicProximity

/-! ### Basic relation calculus and separation properties -/

section Basic

variable {X : Type*}

/-- Symmetry of an Efremovič proximity: if $A \delta B$, then $B \delta A$. -/
lemma symm {δ : EfremovicProximity X} {A B : Set X} (h : δ.Rel A B) : δ.Rel B A :=
  δ.symm' h

/-- Symmetry equivalence for an Efremovič proximity: $A \delta B \iff B \delta A$. -/
lemma symm_iff {δ : EfremovicProximity X} {A B : Set X} : δ.Rel A B ↔ δ.Rel B A :=
  ⟨symm, symm⟩

/-- Right union distributivity: $A \delta (B \cup C) \iff A \delta B \lor A \delta C$. -/
lemma union_iff {δ : EfremovicProximity X} {A B C : Set X} :
    δ.Rel A (B ∪ C) ↔ δ.Rel A B ∨ δ.Rel A C :=
  δ.union_iff' (A := A) (B := B) (C := C)

/-- Left union distributivity: $(A \cup B) \delta C \iff A \delta C \lor B \delta C$. -/
lemma union_left_iff {δ : EfremovicProximity X} {A B C : Set X} :
    δ.Rel (A ∪ B) C ↔ δ.Rel A C ∨ δ.Rel B C := by
  rw [symm_iff, union_iff, symm_iff (A := C), symm_iff (A := C)]

/-- Negated right union distributivity: $A \not\delta (B \cup C) \iff A \not\delta B \land
A \not\delta C$. -/
lemma not_rel_union_iff {δ : EfremovicProximity X} {A B C : Set X} :
    ¬ δ.Rel A (B ∪ C) ↔ ¬ δ.Rel A B ∧ ¬ δ.Rel A C := by
  rw [union_iff, not_or]

/-- Negated left union distributivity: $(A \cup B) \not\delta C \iff A \not\delta C \land
B \not\delta C$. -/
lemma not_rel_union_left_iff {δ : EfremovicProximity X} {A B C : Set X} :
    ¬ δ.Rel (A ∪ B) C ↔ ¬ δ.Rel A C ∧ ¬ δ.Rel B C := by
  rw [union_left_iff, not_or]

/-- Monotonicity of an Efremovič proximity: if $A \delta B$, $A \subseteq C$, and $B \subseteq D$,
then $C \delta D$. -/
lemma Rel.mono {δ : EfremovicProximity X} {A B C D : Set X} (h : δ.Rel A B) (hAC : A ⊆ C)
    (hBD : B ⊆ D) : δ.Rel C D := by
  have hCB : δ.Rel C B := by
    rw [← union_eq_self_of_subset_left hAC, union_left_iff]
    exact Or.inl h
  rw [← union_eq_self_of_subset_left hBD, union_iff]
  exact Or.inl hCB

/-- The empty set is never proximal to any subset on the left. -/
@[simp]
lemma empty_left {δ : EfremovicProximity X} {B : Set X} : ¬ δ.Rel ∅ B :=
  fun h ↦ by simpa using (δ.nonempty_of_rel' h).1

/-- The empty set is never proximal to any subset on the right. -/
@[simp]
lemma empty_right {δ : EfremovicProximity X} {A : Set X} : ¬ δ.Rel A ∅ :=
  fun h ↦ by simpa using (δ.nonempty_of_rel' h).2

/-- If $A \delta B$, then both $A$ and $B$ are nonempty. -/
lemma nonempty_of_rel {δ : EfremovicProximity X} {A B : Set X} (h : δ.Rel A B) :
    A.Nonempty ∧ B.Nonempty :=
  δ.nonempty_of_rel' h

/-- If $A \cap B$ is nonempty, then $A \delta B$. -/
lemma rel_of_inter_nonempty {δ : EfremovicProximity X} {A B : Set X} (h : (A ∩ B).Nonempty) :
    δ.Rel A B :=
  δ.rel_of_inter_nonempty' h

/-- Efremovič separation: if $A \not\delta B$, then there exist disjoint $C, D \subseteq X$ with
$A \not\delta C^c$ and $D^c \not\delta B$. -/
lemma exists_sep {δ : EfremovicProximity X} {A B : Set X} (h : ¬ δ.Rel A B) :
    ∃ C D : Set X, ¬ δ.Rel A Cᶜ ∧ ¬ δ.Rel Dᶜ B ∧ Disjoint C D :=
  δ.exists_sep' h

/-- Single-set Efremovič splitting: if $A \not\delta B$, then there exists $E \subseteq X$ such
that $A \not\delta E$ and $E^c \not\delta B$. -/
lemma exists_split {δ : EfremovicProximity X} {A B : Set X} (h : ¬ δ.Rel A B) :
    ∃ E : Set X, ¬ δ.Rel A E ∧ ¬ δ.Rel Eᶜ B := by
  obtain ⟨C, D, hAC, hDB, hCD⟩ := δ.exists_sep h
  refine ⟨Cᶜ, hAC, fun hCB ↦ hDB ?_⟩
  rw [compl_compl] at hCB
  exact hCB.mono hCD.subset_compl_right Subset.rfl

/-- Point-mediated transitivity of proximity: if $A \delta \{x\}$ and $\{x\} \delta B$, then
$A \delta B$. -/
lemma rel_of_rel_singleton_of_singleton_rel {δ : EfremovicProximity X} {A B : Set X} {x : X}
    (hA : δ.Rel A {x}) (hB : δ.Rel {x} B) : δ.Rel A B := by
  by_contra hAB
  obtain ⟨E, hAE, hEB⟩ := exists_split hAB
  by_cases hx : x ∈ E
  · exact hAE (hA.mono Subset.rfl (singleton_subset_iff.mpr hx))
  · exact hEB (hB.mono (singleton_subset_iff.mpr hx) Subset.rfl)

end Basic

/-! ### Proximity neighborhoods, Kuratowski closure, and induced topology -/

section Topology

variable {X : Type*}

/-- A subset $U \subseteq X$ is a **$\delta$-neighborhood** of $x \in X$ if $\{x\} \not\delta
U^c$. -/
def IsNhds (δ : EfremovicProximity X) (x : X) (U : Set X) : Prop :=
  ¬ δ.Rel {x} Uᶜ

/-- Definitional unfolding of `EfremovicProximity.IsNhds`. -/
lemma isNhds_def (δ : EfremovicProximity X) (x : X) (U : Set X) :
    δ.IsNhds x U = ¬ δ.Rel {x} Uᶜ := rfl

/-- Characterization of `EfremovicProximity.IsNhds`. -/
@[simp, grind =]
lemma isNhds_iff {δ : EfremovicProximity X} {x : X} {U : Set X} :
    δ.IsNhds x U ↔ ¬ δ.Rel {x} Uᶜ := Iff.rfl

/-- Every $\delta$-neighborhood of $x$ contains $x$. -/
lemma mem_of_isNhds {δ : EfremovicProximity X} {x : X} {U : Set X} (h : δ.IsNhds x U) : x ∈ U := by
  by_contra hx
  exact h (δ.rel_of_inter_nonempty ⟨x, mem_singleton x, hx⟩)

/-- The whole space `Set.univ` is a $\delta$-neighborhood of every point. -/
lemma isNhds_univ (δ : EfremovicProximity X) (x : X) : δ.IsNhds x Set.univ := by
  simp

/-- Upward closure of $\delta$-neighborhoods: if $U$ is a $\delta$-neighborhood of $x$ and
$U \subseteq V$, then $V$ is a $\delta$-neighborhood of $x$. -/
lemma isNhds_of_superset {δ : EfremovicProximity X} {x : X} {U V : Set X}
    (hU : δ.IsNhds x U) (hUV : U ⊆ V) : δ.IsNhds x V :=
  fun hV ↦ hU (hV.mono Subset.rfl (compl_subset_compl.mpr hUV))

/-- Finite-intersection stability of $\delta$-neighborhoods. -/
lemma isNhds_inter {δ : EfremovicProximity X} {x : X} {U V : Set X}
    (hU : δ.IsNhds x U) (hV : δ.IsNhds x V) : δ.IsNhds x (U ∩ V) := by
  rw [isNhds_iff, compl_inter, not_rel_union_iff]
  exact ⟨hU, hV⟩

/-- The **proximity closure** operator $\mathrm{cl}_\delta(A) = \{x \in X \mid \{x\} \delta A\}$
induced by an Efremovič proximity $\delta$. -/
def closure (δ : EfremovicProximity X) (A : Set X) : Set X :=
  {x : X | δ.Rel {x} A}

/-- Definitional unfolding of `EfremovicProximity.closure`. -/
lemma closure_def (δ : EfremovicProximity X) (A : Set X) :
    δ.closure A = {x : X | δ.Rel {x} A} := rfl

/-- Membership characterization of `EfremovicProximity.closure`. -/
@[simp, grind =]
lemma mem_closure_iff {δ : EfremovicProximity X} {A : Set X} {x : X} :
    x ∈ δ.closure A ↔ δ.Rel {x} A := Iff.rfl

/-- A set $U$ is a $\delta$-neighborhood of $x$ iff $x \notin \mathrm{cl}_\delta(U^c)$. -/
lemma isNhds_iff_notMem_closure_compl {δ : EfremovicProximity X} {x : X} {U : Set X} :
    δ.IsNhds x U ↔ x ∉ δ.closure Uᶜ := Iff.rfl

/-- For every Efremovič proximity $\delta$ on $X$, `δ.closure` is a Kuratowski closure operator on
$X$. -/
theorem isKuratowskiClosureOp_closure (δ : EfremovicProximity X) :
    TopologicalSpace.IsKuratowskiClosureOp δ.closure := by
  refine ⟨⟨?_, fun A x hx ↦ ?_, fun A B ↦ ?_⟩, fun A ↦ ?_⟩
  · ext x
    simp
  · exact δ.rel_of_inter_nonempty ⟨x, mem_singleton x, hx⟩
  · ext x
    simp [union_iff]
  · refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · by_contra hxA
      obtain ⟨E, hxE, hEA⟩ := exists_split hxA
      have hsub : δ.closure A ⊆ E := by
        intro y hy
        by_contra hyE
        exact hEA (hy.mono (singleton_subset_iff.mpr hyE) Subset.rfl)
      exact hxE (hx.mono Subset.rfl hsub)
    · exact hx.mono Subset.rfl fun y hy ↦ δ.rel_of_inter_nonempty ⟨y, mem_singleton y, hy⟩

/-- The topology $\tau_\delta$ on $X$ induced by the Kuratowski closure operator `δ.closure`. -/
@[instance_reducible]
def toTopologicalSpace (δ : EfremovicProximity X) : TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology δ.closure
    δ.isKuratowskiClosureOp_closure.isCechClosureOp

/-- Definitional unfolding of `EfremovicProximity.toTopologicalSpace`. -/
lemma toTopologicalSpace_def (δ : EfremovicProximity X) :
    δ.toTopologicalSpace =
      TopologicalSpace.cechClosureTopology δ.closure
        δ.isKuratowskiClosureOp_closure.isCechClosureOp := rfl

/-- A subset $s \subseteq X$ is open in `δ.toTopologicalSpace` iff `δ.closure sᶜ = sᶜ`. -/
lemma isOpen_toTopologicalSpace_iff (δ : EfremovicProximity X) (s : Set X) :
    @IsOpen X δ.toTopologicalSpace s ↔ δ.closure sᶜ = sᶜ :=
  TopologicalSpace.isOpen_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `δ.toTopologicalSpace` iff `δ.closure s = s`. -/
lemma isClosed_toTopologicalSpace_iff (δ : EfremovicProximity X) (s : Set X) :
    @IsClosed X δ.toTopologicalSpace s ↔ δ.closure s = s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `δ.toTopologicalSpace` iff `δ.closure s ⊆ s`. -/
lemma isClosed_toTopologicalSpace_iff_subset (δ : EfremovicProximity X) (s : Set X) :
    @IsClosed X δ.toTopologicalSpace s ↔ δ.closure s ⊆ s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff_subset _ s

/-- A subset $s \subseteq X$ is open in `δ.toTopologicalSpace` iff it is a $\delta$-neighborhood of
each of its points. -/
lemma isOpen_toTopologicalSpace_iff_forall_isNhds (δ : EfremovicProximity X) (s : Set X) :
    @IsOpen X δ.toTopologicalSpace s ↔ ∀ x ∈ s, δ.IsNhds x s := by
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  rw [← isClosed_compl_iff, isClosed_toTopologicalSpace_iff_subset, subset_def]
  simp only [mem_compl_iff, mem_closure_iff, isNhds_iff]
  exact ⟨fun h x hx hrel ↦ h x hrel hx, fun h x hrel hx ↦ h x hx hrel⟩

/-- Topological closure in `δ.toTopologicalSpace` coincides with `δ.closure`. -/
theorem closure_toTopologicalSpace_eq (δ : EfremovicProximity X) (A : Set X) :
    @_root_.closure X δ.toTopologicalSpace A = δ.closure A :=
  TopologicalSpace.closure_cechClosureTopology_eq δ.isKuratowskiClosureOp_closure A

/-- Proximity neighborhoods `δ.IsNhds x U` coincide with topological neighborhoods in
`δ.toTopologicalSpace`. -/
theorem isNhds_iff_mem_nhds {δ : EfremovicProximity X} {x : X} {U : Set X} :
    δ.IsNhds x U ↔ U ∈ @nhds X δ.toTopologicalSpace x := by
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  rw [← mem_interior_iff_mem_nhds, ← not_not (a := x ∈ interior U), ← mem_compl_iff,
    ← closure_compl, closure_toTopologicalSpace_eq, isNhds_iff_notMem_closure_compl]

end Topology

/-! ### Primal local function with respect to a proximity -/

section PrimalLocalFunction

variable {X : Type*}

/-- A subset $A \subseteq X$ is **locally in $\mathcal{P}$** at $x \in X$ with respect to an
Efremovič proximity $\delta$ if there exists a $\delta$-neighborhood $U$ of $x$ such that
$U^c \cup A^c \notin \mathcal{P}$. -/
def IsLocallyInPrimal (δ : EfremovicProximity X) (P : Primal X) (A : Set X) (x : X) : Prop :=
  ∃ U : Set X, δ.IsNhds x U ∧ Uᶜ ∪ Aᶜ ∉ P

/-- Definitional unfolding of `EfremovicProximity.IsLocallyInPrimal`. -/
lemma isLocallyInPrimal_def (δ : EfremovicProximity X) (P : Primal X) (A : Set X) (x : X) :
    δ.IsLocallyInPrimal P A x = ∃ U : Set X, δ.IsNhds x U ∧ Uᶜ ∪ Aᶜ ∉ P := rfl

/-- Characterization of `EfremovicProximity.IsLocallyInPrimal`. -/
@[grind =]
lemma isLocallyInPrimal_iff {δ : EfremovicProximity X} {P : Primal X} {A : Set X} {x : X} :
    δ.IsLocallyInPrimal P A x ↔ ∃ U : Set X, δ.IsNhds x U ∧ Uᶜ ∪ Aᶜ ∉ P := Iff.rfl

/-- The **primal local function** $A^\diamond(\delta, \mathcal{P})$ of $A \subseteq X$ with
respect to an Efremovič proximity $\delta$ and a primal $\mathcal{P}$, consisting of all points
$x \in X$ such that $U^c \cup A^c \in \mathcal{P}$ for every $\delta$-neighborhood $U$ of $x$. -/
def primalLocalFun (δ : EfremovicProximity X) (P : Primal X) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, δ.IsNhds x U → Uᶜ ∪ Aᶜ ∈ P}

/-- Definitional unfolding of `EfremovicProximity.primalLocalFun`. -/
lemma primalLocalFun_def (δ : EfremovicProximity X) (P : Primal X) (A : Set X) :
    δ.primalLocalFun P A = {x : X | ∀ U : Set X, δ.IsNhds x U → Uᶜ ∪ Aᶜ ∈ P} := rfl

/-- Membership characterization of `EfremovicProximity.primalLocalFun`. -/
@[simp, grind =]
lemma mem_primalLocalFun_iff {δ : EfremovicProximity X} {P : Primal X} {A : Set X} {x : X} :
    x ∈ δ.primalLocalFun P A ↔ ∀ U : Set X, δ.IsNhds x U → Uᶜ ∪ Aᶜ ∈ P := Iff.rfl

/-- Membership in `δ.primalLocalFun P A` is the negation of `δ.IsLocallyInPrimal P A`. -/
lemma mem_primalLocalFun_iff_not_isLocallyInPrimal {δ : EfremovicProximity X} {P : Primal X}
    {A : Set X} {x : X} : x ∈ δ.primalLocalFun P A ↔ ¬ δ.IsLocallyInPrimal P A x := by
  simp [isLocallyInPrimal_iff]

/-- The primal local function with respect to $\delta$ and $\mathcal{P}$ coincides with the
topological primal local function `@Primal.localFun X δ.toTopologicalSpace P A`. -/
theorem primalLocalFun_eq_localFun (δ : EfremovicProximity X) (P : Primal X) (A : Set X) :
    δ.primalLocalFun P A = @Primal.localFun X δ.toTopologicalSpace P A := by
  let _ : TopologicalSpace X := δ.toTopologicalSpace
  ext x
  rw [mem_primalLocalFun_iff, Primal.mem_localFun_iff]
  refine ⟨fun hx U hU hxU ↦ ?_, fun hx U hU ↦ ?_⟩
  · rw [compl_inter]
    exact hx U (isNhds_iff_mem_nhds.mpr (hU.mem_nhds hxU))
  · obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp (isNhds_iff_mem_nhds.mp hU)
    rw [← compl_inter]
    exact P.mem_of_subset (hx V hV hxV)
      (compl_subset_compl.mpr (inter_subset_inter_left A hVU))

end PrimalLocalFunction

/-! ### Canonical Efremovič proximity instances -/

section Instances

variable {X : Type*}

/-- The **discrete Efremovič proximity** on $X$, declaring $A \delta B$ iff $A \cap B$ is
nonempty. -/
def discrete (X : Type*) : EfremovicProximity X where
  Rel A B := (A ∩ B).Nonempty
  symm' _ _ h := by rwa [inter_comm]
  union_iff' _ _ _ := by rw [inter_union_distrib_left, union_nonempty]
  nonempty_of_rel' _ _ h := ⟨h.mono inter_subset_left, h.mono inter_subset_right⟩
  rel_of_inter_nonempty' _ _ h := h
  exists_sep' A B h := by
    refine ⟨A, B, ?_, ?_, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
    · simp
    · simp

/-- Default inhabited instance on `EfremovicProximity X`, given by `EfremovicProximity.discrete`. -/
instance instInhabited : Inhabited (EfremovicProximity X) := ⟨discrete X⟩

/-- Two subsets are related in `EfremovicProximity.discrete X` iff their intersection is
nonempty. -/
@[simp, grind =]
lemma rel_discrete_iff {A B : Set X} : (discrete X).Rel A B ↔ (A ∩ B).Nonempty := Iff.rfl

/-- Proximity closure in `EfremovicProximity.discrete X` is the identity operator on `Set X`. -/
lemma closure_discrete_eq (A : Set X) : (discrete X).closure A = A := by
  ext x
  simp

/-- The topology induced by `EfremovicProximity.discrete X` is the discrete topology `⊥`. -/
theorem toTopologicalSpace_discrete : (discrete X).toTopologicalSpace = ⊥ :=
  eq_bot_of_singletons_open fun x ↦ by
    rw [isOpen_toTopologicalSpace_iff, closure_discrete_eq]

/-- The canonical **Efremovič proximity on a normal topological space** $X$, declaring
$A \delta B$ iff $\overline{A} \cap \overline{B}$ is nonempty. -/
def ofNormalSpace (X : Type*) [TopologicalSpace X] [NormalSpace X] : EfremovicProximity X where
  Rel A B := (_root_.closure A ∩ _root_.closure B).Nonempty
  symm' _ _ h := by rwa [inter_comm]
  union_iff' _ _ _ := by rw [closure_union, inter_union_distrib_left, union_nonempty]
  nonempty_of_rel' _ _ h :=
    ⟨closure_nonempty_iff.mp (h.mono inter_subset_left),
      closure_nonempty_iff.mp (h.mono inter_subset_right)⟩
  rel_of_inter_nonempty' _ _ h :=
    h.mono (inter_subset_inter _root_.subset_closure _root_.subset_closure)
  exists_sep' A B h := by
    have hdisj : Disjoint (_root_.closure A) (_root_.closure B) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    obtain ⟨C, D, hCo, hDo, hAC, hBD, hCD⟩ :=
      normal_separation isClosed_closure isClosed_closure hdisj
    refine ⟨C, D, ?_, ?_, hCD⟩
    · rw [hCo.isClosed_compl.closure_eq]
      intro ⟨x, hxA, hxC⟩
      exact hxC (hAC hxA)
    · rw [hDo.isClosed_compl.closure_eq]
      intro ⟨x, hxD, hxB⟩
      exact hxD (hBD hxB)

/-- Two subsets are related in `EfremovicProximity.ofNormalSpace X` iff their ambient closures
intersect. -/
@[simp, grind =]
lemma rel_ofNormalSpace_iff [TopologicalSpace X] [NormalSpace X] {A B : Set X} :
    (ofNormalSpace X).Rel A B ↔ (_root_.closure A ∩ _root_.closure B).Nonempty := Iff.rfl

/-- In a regular normal space $X$, the proximity closure of `EfremovicProximity.ofNormalSpace X`
coincides with ambient topological closure. -/
lemma closure_ofNormalSpace_eq [TopologicalSpace X] [NormalSpace X] [RegularSpace X] (A : Set X) :
    (ofNormalSpace X).closure A = _root_.closure A := by
  ext x
  rw [mem_closure_iff, rel_ofNormalSpace_iff]
  refine ⟨fun ⟨y, hyx, hyA⟩ ↦ ?_, fun hx ↦ ⟨x, _root_.subset_closure rfl, hx⟩⟩
  by_contra hxA
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    Filter.disjoint_iff.mp (RegularSpace.regular isClosed_closure hxA)
  have hxV : x ∈ V := mem_of_mem_nhds hV
  have hUy : U ∈ 𝓝 y := nhds_le_nhdsSet hyA hU
  obtain ⟨z, hzU, hzx⟩ := mem_closure_iff_nhds.mp hyx U hUy
  rw [mem_singleton_iff] at hzx
  subst hzx
  exact disjoint_left.mp hUV hzU hxV

/-- In a regular normal space $X$, the topology induced by `EfremovicProximity.ofNormalSpace X`
coincides with the ambient topology on $X$. -/
theorem toTopologicalSpace_ofNormalSpace_of_regularSpace [TopologicalSpace X] [NormalSpace X]
    [RegularSpace X] : (ofNormalSpace X).toTopologicalSpace = ‹TopologicalSpace X› := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_toTopologicalSpace_iff, closure_ofNormalSpace_eq, closure_eq_iff_isClosed,
    isClosed_compl_iff]

end Instances

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- On $\mathbb{R}$, the Euclidean normal-space Efremovič proximity is distinct from the discrete
Efremovič proximity, witnessed by $\{0\}$ and $(0, 1)$. -/
theorem ofNormalSpace_ne_discrete_real : ofNormalSpace ℝ ≠ discrete ℝ := by
  intro h
  have hrel : (ofNormalSpace ℝ).Rel {0} (Ioo 0 1) := by
    rw [rel_ofNormalSpace_iff, closure_singleton, closure_Ioo zero_ne_one]
    exact ⟨0, rfl, left_mem_Icc.mpr zero_le_one⟩
  rw [h, rel_discrete_iff] at hrel
  obtain ⟨x, hx0, hx⟩ := hrel
  rw [mem_singleton_iff] at hx0
  subst hx0
  exact lt_irrefl (0 : ℝ) hx.1

/-- On $\mathbb{R}$ equipped with `EfremovicProximity.ofNormalSpace ℝ` and the proper-subset
primal `Primal.proper ℝ`, the primal local function of $(0, 1)$ is $[0, 1]$. -/
theorem primalLocalFun_ofNormalSpace_proper_real :
    (ofNormalSpace ℝ).primalLocalFun (Primal.proper ℝ) (Ioo 0 1) = Icc 0 1 := by
  rw [primalLocalFun_eq_localFun, toTopologicalSpace_ofNormalSpace_of_regularSpace,
    Primal.localFun_proper_eq_closure, closure_Ioo zero_ne_one]

end Witnesses

end EfremovicProximity
