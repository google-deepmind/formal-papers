module

public import PaperLib.Topology.Proximity.Efremovic

/-!
# Čech Proximity Spaces and Proximal Continuity

This module develops Čech (basic) proximity spaces on a type $X$ (omitting the strong Efremovič
separation axiom), their basic relation and finite-union calculus, proximity neighborhoods, the
induced Čech closure operator $\mathrm{cl}_\zeta(A) = \{x \in X \mid \{x\}\,\zeta\,A\}$ and
induced topology $\tau_\zeta$, separatedness and its equivalence with the $T_1$ axiom on
$\tau_\zeta$, the forgetful bridge from `EfremovicProximity` together with the metric-gap
Efremovič proximity on `PseudoEMetricSpace`, canonical Čech proximity constructors (`discrete`,
`indiscrete`, `comap`, and `ofTopologicalSpace`), proximally continuous maps, proximal
homeomorphisms, bundled proximal equivalences `ProximalEquiv`, and concrete separation witnesses
on $\mathbb{R}$.

## Main declarations

- `CechProximity`: bundled Čech proximity relation on `Set X` (symmetry, binary-union
  distributivity, nonemptiness of related sets, and proximity of intersecting sets), with `@[ext]`
  and finite-union calculus (`biUnion_finset_right_iff`, `biUnion_finset_left_iff`).
- `CechProximity.IsNhds`, `CechProximity.closure`, `CechProximity.isCechClosureOp_closure`,
  `CechProximity.toTopologicalSpace`, `CechProximity.IsSeparated`,
  `CechProximity.isSeparated_iff_t1Space`: proximity neighborhoods, the induced Čech closure
  operator and topology $\tau_\zeta$, and equivalence between separatedness of $\zeta$ and
  `@T1Space X ζ.toTopologicalSpace`.
- `EfremovicProximity.toCechProximity`, `EfremovicProximity.ofPseudoEMetricSpace`: forgetful
  embedding of Efremovič proximities into Čech proximities preserving closure and induced topology,
  and the zero-infimum-edist Efremovič proximity on any `PseudoEMetricSpace` inducing the ambient
  closure and topology.
- `CechProximity.discrete`, `CechProximity.indiscrete`, `CechProximity.comap`,
  `CechProximity.ofTopologicalSpace`: canonical Čech proximity constructors and topology recovery
  on $T_1$ spaces.
- `CechProximity.IsProximalContinuous`, `CechProximity.IsProximalHomeomorph`, `ProximalEquiv`:
  proximally continuous maps, unbundled proximal homeomorphisms, and bundled proximal equivalences
  inducing closure-preserving maps and topological homeomorphisms.
- `CechProximity.ofTopologicalSpace_ne_ofNormalSpace_real`,
  `CechProximity.ofTopologicalSpace_ne_discrete_real`: separation witnesses on $\mathbb{R}$.

## References

* Maram Almahariq, *Proximal and Descriptive Topological Rings: Structure and Properties*,
  arXiv:2509.01466 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open Set
open scoped ENNReal Topology

/-- A **Čech proximity** (or basic proximity) on a type $X$ is a binary relation $\zeta$ on
$\mathcal{P}(X)$ satisfying symmetry, finite-union distributivity, nonemptiness of related sets,
and proximity of intersecting sets. -/
@[ext]
structure CechProximity (X : Type u) where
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

namespace CechProximity

/-! ### Basic relation calculus and finite-union distributivity -/

section Basic

variable {X : Type*}

/-- Symmetry of a Čech proximity: if $A\,\zeta\,B$, then $B\,\zeta\,A$. -/
lemma symm {ζ : CechProximity X} {A B : Set X} (h : ζ.Rel A B) : ζ.Rel B A := ζ.symm' h

/-- Symmetry equivalence for a Čech proximity: $A\,\zeta\,B \iff B\,\zeta\,A$. -/
lemma symm_iff {ζ : CechProximity X} {A B : Set X} : ζ.Rel A B ↔ ζ.Rel B A := ⟨symm, symm⟩

/-- Right union distributivity: $A\,\zeta\,(B \cup C) \iff A\,\zeta\,B \lor A\,\zeta\,C$. -/
lemma union_iff {ζ : CechProximity X} {A B C : Set X} :
    ζ.Rel A (B ∪ C) ↔ ζ.Rel A B ∨ ζ.Rel A C :=
  ζ.union_iff' (A := A) (B := B) (C := C)

/-- Left union distributivity: $(A \cup B)\,\zeta\,C \iff A\,\zeta\,C \lor B\,\zeta\,C$. -/
lemma union_left_iff {ζ : CechProximity X} {A B C : Set X} :
    ζ.Rel (A ∪ B) C ↔ ζ.Rel A C ∨ ζ.Rel B C := by
  rw [symm_iff, union_iff, symm_iff (A := C), symm_iff (A := C)]

/-- Negated right union distributivity: $\neg(A\,\zeta\,(B \cup C)) \iff \neg(A\,\zeta\,B) \land
\neg(A\,\zeta\,C)$. -/
lemma not_rel_union_iff {ζ : CechProximity X} {A B C : Set X} :
    ¬ ζ.Rel A (B ∪ C) ↔ ¬ ζ.Rel A B ∧ ¬ ζ.Rel A C := by rw [union_iff, not_or]

/-- Negated left union distributivity: $\neg((A \cup B)\,\zeta\,C) \iff \neg(A\,\zeta\,C) \land
\neg(B\,\zeta\,C)$. -/
lemma not_rel_union_left_iff {ζ : CechProximity X} {A B C : Set X} :
    ¬ ζ.Rel (A ∪ B) C ↔ ¬ ζ.Rel A C ∧ ¬ ζ.Rel B C := by rw [union_left_iff, not_or]

/-- Monotonicity of a Čech proximity: if $A\,\zeta\,B$, $A \subseteq C$, and $B \subseteq D$,
then $C\,\zeta\,D$. -/
lemma Rel.mono {ζ : CechProximity X} {A B C D : Set X} (h : ζ.Rel A B) (hAC : A ⊆ C)
    (hBD : B ⊆ D) : ζ.Rel C D := by
  have hCB : ζ.Rel C B := by
    rw [← union_eq_self_of_subset_left hAC, union_left_iff]; exact Or.inl h
  rw [← union_eq_self_of_subset_left hBD, union_iff]; exact Or.inl hCB

/-- The empty set is never proximal to any subset on the left. -/
@[simp]
lemma empty_left {ζ : CechProximity X} {B : Set X} : ¬ ζ.Rel ∅ B :=
  fun h ↦ by simpa using (ζ.nonempty_of_rel' h).1

/-- The empty set is never proximal to any subset on the right. -/
@[simp]
lemma empty_right {ζ : CechProximity X} {A : Set X} : ¬ ζ.Rel A ∅ :=
  fun h ↦ by simpa using (ζ.nonempty_of_rel' h).2

/-- If $A\,\zeta\,B$, then both $A$ and $B$ are nonempty. -/
lemma nonempty_of_rel {ζ : CechProximity X} {A B : Set X} (h : ζ.Rel A B) :
    A.Nonempty ∧ B.Nonempty := ζ.nonempty_of_rel' h

/-- If $A \cap B$ is nonempty, then $A\,\zeta\,B$. -/
lemma rel_of_inter_nonempty {ζ : CechProximity X} {A B : Set X} (h : (A ∩ B).Nonempty) :
    ζ.Rel A B := ζ.rel_of_inter_nonempty' h

/-- Every singleton $\{x\}$ is proximal to itself. -/
@[simp]
lemma rel_singleton_self (ζ : CechProximity X) (x : X) : ζ.Rel {x} {x} :=
  ζ.rel_of_inter_nonempty ⟨x, mem_singleton x, mem_singleton x⟩

/-- Distributivity of a Čech proximity over `Finset`-indexed unions in the right argument. -/
lemma biUnion_finset_right_iff {ι : Type*} (ζ : CechProximity X) (A : Set X) (s : Finset ι)
    (f : ι → Set X) : ζ.Rel A (⋃ i ∈ s, f i) ↔ ∃ i ∈ s, ζ.Rel A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [union_iff, ih]

/-- Distributivity of a Čech proximity over `Finset`-indexed unions in the left argument. -/
lemma biUnion_finset_left_iff {ι : Type*} (ζ : CechProximity X) (s : Finset ι) (f : ι → Set X)
    (B : Set X) : ζ.Rel (⋃ i ∈ s, f i) B ↔ ∃ i ∈ s, ζ.Rel (f i) B := by
  rw [symm_iff, biUnion_finset_right_iff]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ symm_iff

end Basic

/-! ### Proximity neighborhoods, Čech closure, induced topology, and separatedness -/

section Topology

variable {X : Type*}

/-- A subset $U \subseteq X$ is a **$\zeta$-neighborhood** of $x \in X$ if
$\neg(\{x\}\,\zeta\,U^c)$. -/
def IsNhds (ζ : CechProximity X) (x : X) (U : Set X) : Prop := ¬ ζ.Rel {x} Uᶜ

/-- Definitional unfolding of `CechProximity.IsNhds`. -/
lemma isNhds_def (ζ : CechProximity X) (x : X) (U : Set X) :
    ζ.IsNhds x U = ¬ ζ.Rel {x} Uᶜ := rfl

/-- Characterization of `CechProximity.IsNhds`. -/
@[simp, grind =]
lemma isNhds_iff {ζ : CechProximity X} {x : X} {U : Set X} :
    ζ.IsNhds x U ↔ ¬ ζ.Rel {x} Uᶜ := Iff.rfl

/-- Every $\zeta$-neighborhood of $x$ contains $x$. -/
lemma mem_of_isNhds {ζ : CechProximity X} {x : X} {U : Set X} (h : ζ.IsNhds x U) : x ∈ U := by
  by_contra hx
  exact h (ζ.rel_of_inter_nonempty ⟨x, mem_singleton x, hx⟩)

/-- The whole space `Set.univ` is a $\zeta$-neighborhood of every point. -/
lemma isNhds_univ (ζ : CechProximity X) (x : X) : ζ.IsNhds x Set.univ := by simp

/-- Upward closure of $\zeta$-neighborhoods: if $U$ is a $\zeta$-neighborhood of $x$ and
$U \subseteq V$, then $V$ is a $\zeta$-neighborhood of $x$. -/
lemma isNhds_of_superset {ζ : CechProximity X} {x : X} {U V : Set X}
    (hU : ζ.IsNhds x U) (hUV : U ⊆ V) : ζ.IsNhds x V :=
  fun hV ↦ hU (hV.mono Subset.rfl (compl_subset_compl.mpr hUV))

/-- Finite-intersection stability of $\zeta$-neighborhoods. -/
lemma isNhds_inter {ζ : CechProximity X} {x : X} {U V : Set X}
    (hU : ζ.IsNhds x U) (hV : ζ.IsNhds x V) : ζ.IsNhds x (U ∩ V) := by
  rw [isNhds_iff, compl_inter, not_rel_union_iff]; exact ⟨hU, hV⟩

/-- The **proximity closure** operator $\mathrm{cl}_\zeta(A) = \{x \in X \mid \{x\}\,\zeta\,A\}$
induced by a Čech proximity $\zeta$. -/
def closure (ζ : CechProximity X) (A : Set X) : Set X := {x : X | ζ.Rel {x} A}

/-- Definitional unfolding of `CechProximity.closure`. -/
lemma closure_def (ζ : CechProximity X) (A : Set X) :
    ζ.closure A = {x : X | ζ.Rel {x} A} := rfl

/-- Membership characterization of `CechProximity.closure`. -/
@[simp, grind =]
lemma mem_closure_iff {ζ : CechProximity X} {A : Set X} {x : X} :
    x ∈ ζ.closure A ↔ ζ.Rel {x} A := Iff.rfl

/-- A set $U$ is a $\zeta$-neighborhood of $x$ iff $x \notin \mathrm{cl}_\zeta(U^c)$. -/
lemma isNhds_iff_notMem_closure_compl {ζ : CechProximity X} {x : X} {U : Set X} :
    ζ.IsNhds x U ↔ x ∉ ζ.closure Uᶜ := Iff.rfl

/-- For every Čech proximity $\zeta$ on $X$, `ζ.closure` is a Čech closure operator on $X$. -/
theorem isCechClosureOp_closure (ζ : CechProximity X) :
    TopologicalSpace.IsCechClosureOp ζ.closure := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext x; simp, fun A x hx ↦ ?_, fun A B ↦ by ext x; simp [union_iff]⟩
  exact ζ.rel_of_inter_nonempty ⟨x, mem_singleton x, hx⟩

/-- The topology $\tau_\zeta$ on $X$ induced by the Čech closure operator `ζ.closure`, whose closed
sets are the subsets satisfying `ζ.closure s = s`. -/
@[instance_reducible]
def toTopologicalSpace (ζ : CechProximity X) : TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology ζ.closure ζ.isCechClosureOp_closure

/-- Definitional unfolding of `CechProximity.toTopologicalSpace`. -/
lemma toTopologicalSpace_def (ζ : CechProximity X) :
    ζ.toTopologicalSpace =
      TopologicalSpace.cechClosureTopology ζ.closure ζ.isCechClosureOp_closure := rfl

/-- A subset $s \subseteq X$ is open in `ζ.toTopologicalSpace` iff `ζ.closure sᶜ = sᶜ`. -/
lemma isOpen_toTopologicalSpace_iff (ζ : CechProximity X) (s : Set X) :
    @IsOpen X ζ.toTopologicalSpace s ↔ ζ.closure sᶜ = sᶜ :=
  TopologicalSpace.isOpen_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `ζ.toTopologicalSpace` iff `ζ.closure s = s`. -/
lemma isClosed_toTopologicalSpace_iff (ζ : CechProximity X) (s : Set X) :
    @IsClosed X ζ.toTopologicalSpace s ↔ ζ.closure s = s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff _ s

/-- A subset $s \subseteq X$ is closed in `ζ.toTopologicalSpace` iff `ζ.closure s ⊆ s`. -/
lemma isClosed_toTopologicalSpace_iff_subset (ζ : CechProximity X) (s : Set X) :
    @IsClosed X ζ.toTopologicalSpace s ↔ ζ.closure s ⊆ s :=
  TopologicalSpace.isClosed_cechClosureTopology_iff_subset _ s

/-- A subset $s \subseteq X$ is open in `ζ.toTopologicalSpace` iff it is a $\zeta$-neighborhood of
each of its points. -/
lemma isOpen_toTopologicalSpace_iff_forall_isNhds (ζ : CechProximity X) (s : Set X) :
    @IsOpen X ζ.toTopologicalSpace s ↔ ∀ x ∈ s, ζ.IsNhds x s := by
  let _ : TopologicalSpace X := ζ.toTopologicalSpace
  rw [← isClosed_compl_iff, isClosed_toTopologicalSpace_iff_subset, subset_def]
  simp only [mem_compl_iff, mem_closure_iff, isNhds_iff]
  exact ⟨fun h x hx hrel ↦ h x hrel hx, fun h x hrel hx ↦ h x hx hrel⟩

/-- For every subset $A \subseteq X$, the Čech proximity closure `ζ.closure A` is contained in the
topological closure of $A$ in `ζ.toTopologicalSpace`. -/
theorem subset_closure_toTopologicalSpace (ζ : CechProximity X) (A : Set X) :
    ζ.closure A ⊆ @_root_.closure X ζ.toTopologicalSpace A :=
  TopologicalSpace.subset_closure_cechClosureTopology ζ.isCechClosureOp_closure A

/-- A Čech proximity $\zeta$ on $X$ is **separated** if proximal singletons coincide
($\{x\}\,\zeta\,\{y\} \implies x = y$). -/
def IsSeparated (ζ : CechProximity X) : Prop :=
  ∀ ⦃x y : X⦄, ζ.Rel {x} {y} → x = y

/-- Definitional unfolding of `CechProximity.IsSeparated`. -/
lemma isSeparated_def (ζ : CechProximity X) :
    ζ.IsSeparated = ∀ ⦃x y : X⦄, ζ.Rel {x} {y} → x = y := rfl

/-- Characterization of `CechProximity.IsSeparated`. -/
@[grind =]
lemma isSeparated_iff {ζ : CechProximity X} :
    ζ.IsSeparated ↔ ∀ ⦃x y : X⦄, ζ.Rel {x} {y} → x = y := Iff.rfl

/-- A Čech proximity $\zeta$ on $X$ is separated if and only if the induced topological space
`ζ.toTopologicalSpace` is $T_1$. -/
theorem isSeparated_iff_t1Space {ζ : CechProximity X} :
    ζ.IsSeparated ↔ @T1Space X ζ.toTopologicalSpace := by
  let _ : TopologicalSpace X := ζ.toTopologicalSpace
  refine ⟨fun h ↦ ⟨fun y ↦ ?_⟩, fun h x y hxy ↦ ?_⟩
  · rw [ζ.isClosed_toTopologicalSpace_iff_subset]
    exact fun x hx ↦ mem_singleton_iff.mpr (h hx)
  · exact mem_singleton_iff.mp
      (((ζ.isClosed_toTopologicalSpace_iff_subset {y}).mp (@isClosed_singleton X _ h y)) hxy)

end Topology

end CechProximity

/-! ### Efremovič forgetful bridge and pseudo-extended-metric proximity -/

namespace EfremovicProximity

section Bridge

variable {X : Type*}

/-- Forget the strong Efremovič separation axiom to view an `EfremovicProximity` on $X$ as a
`CechProximity` on $X$. -/
def toCechProximity (δ : EfremovicProximity X) : CechProximity X where
  Rel := δ.Rel
  symm' _ _ h := δ.symm h
  union_iff' _ _ _ := δ.union_iff
  nonempty_of_rel' _ _ h := δ.nonempty_of_rel h
  rel_of_inter_nonempty' _ _ h := δ.rel_of_inter_nonempty h

/-- `δ.toCechProximity` has the same underlying relation as `δ`. -/
@[simp, grind =]
lemma rel_toCechProximity_iff {δ : EfremovicProximity X} {A B : Set X} :
    δ.toCechProximity.Rel A B ↔ δ.Rel A B := Iff.rfl

/-- Proximity closure under `δ.toCechProximity` coincides with `δ.closure`. -/
@[simp]
lemma closure_toCechProximity (δ : EfremovicProximity X) (A : Set X) :
    δ.toCechProximity.closure A = δ.closure A := by
  ext x
  rw [CechProximity.mem_closure_iff, mem_closure_iff, rel_toCechProximity_iff]

/-- The topology induced by `δ.toCechProximity` coincides with `δ.toTopologicalSpace`. -/
theorem toTopologicalSpace_toCechProximity (δ : EfremovicProximity X) :
    δ.toCechProximity.toTopologicalSpace = δ.toTopologicalSpace := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [CechProximity.isOpen_toTopologicalSpace_iff, isOpen_toTopologicalSpace_iff,
    closure_toCechProximity]

/-- Forgetting from `EfremovicProximity X` to `CechProximity X` is injective. -/
theorem toCechProximity_injective :
    Function.Injective (toCechProximity : EfremovicProximity X → CechProximity X) := by
  intro δ₁ δ₂ h
  ext A B
  simpa only [rel_toCechProximity_iff] using iff_of_eq (congr_arg (fun ζ ↦ ζ.Rel A B) h)

end Bridge

section Metric

/-- The canonical **metric-gap Efremovič proximity** on a `PseudoEMetricSpace` $X$, declaring
$A\,\delta\,B$ iff $\inf_{x \in A} \inf_{y \in B} \mathrm{edist}(x, y) = 0$. -/
def ofPseudoEMetricSpace (X : Type*) [PseudoEMetricSpace X] : EfremovicProximity X where
  Rel A B := (⨅ x ∈ A, ⨅ y ∈ B, edist x y) = 0
  symm' _ _ h := by rw [iInf₂_comm]; simpa only [edist_comm] using h
  union_iff' A B C := by
    simp only [iInf_union, iInf_inf_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases min_choice (⨅ x ∈ A, ⨅ y ∈ B, edist x y) (⨅ x ∈ A, ⨅ y ∈ C, edist x y) with hm | hm
      · exact Or.inl (hm.symm.trans h)
      · exact Or.inr (hm.symm.trans h)
    · exact h.elim (fun hB ↦ nonpos_iff_eq_zero.mp ((min_le_left _ _).trans hB.le))
        fun hC ↦ nonpos_iff_eq_zero.mp ((min_le_right _ _).trans hC.le)
  nonempty_of_rel' _ _ h := by
    rw [← ne_empty_iff_nonempty, ← ne_empty_iff_nonempty]
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at h
  rel_of_inter_nonempty' _ _ := fun ⟨x, hxA, hxB⟩ ↦
    nonpos_iff_eq_zero.mp ((biInf_le _ hxA).trans ((biInf_le _ hxB).trans (by simp)))
  exists_sep' A B h := by
    set r : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, edist x y
    let ε : ℝ≥0∞ := if r = ⊤ then 1 else r / 2
    have hε_pos : 0 < ε := by by_cases hr : r = ⊤ <;> simp [ε, hr, ENNReal.div_pos h]
    have hε_sum : ε + ε ≤ r := by
      by_cases hr : r = ⊤
      · simp [hr]
      · simp [ε, hr, ENNReal.add_halves]
    refine ⟨{z | ∃ a ∈ A, edist a z < ε}, {z | ∃ b ∈ B, edist z b < ε}, ?_, ?_, ?_⟩
    · refine (hε_pos.trans_le ?_).ne'
      exact le_iInf₂ fun a ha ↦ le_iInf₂ fun z hz ↦ not_lt.mp fun hlt ↦ hz ⟨a, ha, hlt⟩
    · refine (hε_pos.trans_le ?_).ne'
      exact le_iInf₂ fun z hz ↦ le_iInf₂ fun b hb ↦ not_lt.mp fun hlt ↦ hz ⟨b, hb, hlt⟩
    · refine disjoint_left.mpr fun z ⟨a, ha, haz⟩ ⟨b, hb, hzb⟩ ↦ ?_
      have hab : r ≤ edist a b := (biInf_le _ ha).trans (biInf_le _ hb)
      exact hab.not_gt
        ((edist_triangle a z b).trans_lt ((ENNReal.add_lt_add haz hzb).trans_le hε_sum))

/-- Two subsets are related in `EfremovicProximity.ofPseudoEMetricSpace X` iff the infimum extended
distance between their points is zero. -/
@[simp, grind =]
lemma rel_ofPseudoEMetricSpace_iff {X : Type*} [PseudoEMetricSpace X] {A B : Set X} :
    (ofPseudoEMetricSpace X).Rel A B ↔ (⨅ x ∈ A, ⨅ y ∈ B, edist x y) = 0 := Iff.rfl

/-- Proximity closure in `EfremovicProximity.ofPseudoEMetricSpace X` coincides with ambient
topological closure. -/
lemma closure_ofPseudoEMetricSpace_eq {X : Type*} [PseudoEMetricSpace X] (A : Set X) :
    (ofPseudoEMetricSpace X).closure A = _root_.closure A := by
  ext x
  rw [mem_closure_iff, rel_ofPseudoEMetricSpace_iff, iInf_singleton, EMetric.mem_closure_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · have hlt : (⨅ y ∈ A, edist x y) < ε := by rwa [h]
    simpa only [iInf_lt_iff, exists_prop] using hlt
  · by_contra hne
    obtain ⟨y, hyA, hlt⟩ := h _ (pos_iff_ne_zero.mpr hne)
    exact (biInf_le _ hyA).not_gt hlt

/-- The topology induced by `EfremovicProximity.ofPseudoEMetricSpace X` coincides with the ambient
topology on $X$. -/
theorem toTopologicalSpace_ofPseudoEMetricSpace {X : Type*} [PseudoEMetricSpace X] :
    (ofPseudoEMetricSpace X).toTopologicalSpace = (inferInstance : TopologicalSpace X) := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_toTopologicalSpace_iff, closure_ofPseudoEMetricSpace_eq, closure_eq_iff_isClosed,
    isClosed_compl_iff]

end Metric

end EfremovicProximity

/-! ### Canonical Čech proximity constructors -/

namespace CechProximity

section Instances

/-- The **discrete Čech proximity** on $X$, declaring $A\,\zeta\,B$ iff $A \cap B$ is nonempty. -/
def discrete (X : Type*) : CechProximity X where
  Rel A B := (A ∩ B).Nonempty
  symm' _ _ h := by rwa [inter_comm]
  union_iff' _ _ _ := by rw [inter_union_distrib_left, union_nonempty]
  nonempty_of_rel' _ _ h := ⟨h.mono inter_subset_left, h.mono inter_subset_right⟩
  rel_of_inter_nonempty' _ _ h := h

/-- Default inhabited instance on `CechProximity X`, given by `CechProximity.discrete`. -/
instance instInhabited {X : Type*} : Inhabited (CechProximity X) := ⟨discrete X⟩

/-- Two subsets are related in `CechProximity.discrete X` iff their intersection is nonempty. -/
@[simp, grind =]
lemma rel_discrete_iff {X : Type*} {A B : Set X} :
    (discrete X).Rel A B ↔ (A ∩ B).Nonempty := Iff.rfl

/-- Proximity closure in `CechProximity.discrete X` is the identity operator on `Set X`. -/
lemma closure_discrete_eq {X : Type*} (A : Set X) : (discrete X).closure A = A := by ext x; simp

/-- The topology induced by `CechProximity.discrete X` is the discrete topology `⊥`. -/
theorem toTopologicalSpace_discrete {X : Type*} : (discrete X).toTopologicalSpace = ⊥ :=
  eq_bot_of_singletons_open fun x ↦ by rw [isOpen_toTopologicalSpace_iff, closure_discrete_eq]

/-- The discrete Čech proximity on $X$ is separated. -/
lemma isSeparated_discrete {X : Type*} : (discrete X).IsSeparated :=
  fun _ _ ⟨_, hzx, hzy⟩ ↦ (mem_singleton_iff.mp hzx).symm.trans (mem_singleton_iff.mp hzy)

/-- Forgetting separation sends `EfremovicProximity.discrete X` to `CechProximity.discrete X`. -/
@[simp]
lemma _root_.EfremovicProximity.toCechProximity_discrete {X : Type*} :
    (EfremovicProximity.discrete X).toCechProximity = CechProximity.discrete X := rfl

/-- The **indiscrete Čech proximity** on $X$, declaring $A\,\zeta\,B$ iff both $A$ and $B$ are
nonempty. -/
def indiscrete (X : Type*) : CechProximity X where
  Rel A B := A.Nonempty ∧ B.Nonempty
  symm' _ _ h := h.symm
  union_iff' _ _ _ := by rw [union_nonempty, and_or_left]
  nonempty_of_rel' _ _ h := h
  rel_of_inter_nonempty' _ _ h := ⟨h.mono inter_subset_left, h.mono inter_subset_right⟩

/-- Two subsets are related in `CechProximity.indiscrete X` iff both are nonempty. -/
@[simp, grind =]
lemma rel_indiscrete_iff {X : Type*} {A B : Set X} :
    (indiscrete X).Rel A B ↔ A.Nonempty ∧ B.Nonempty := Iff.rfl

/-- Under `CechProximity.indiscrete X`, the proximity closure of any nonempty subset is
`Set.univ`. -/
lemma closure_indiscrete_of_nonempty {X : Type*} {A : Set X} (hA : A.Nonempty) :
    (indiscrete X).closure A = Set.univ := by ext x; simp [hA]

/-- The topology induced by `CechProximity.indiscrete X` is the indiscrete topology `⊤`. -/
theorem toTopologicalSpace_indiscrete {X : Type*} : (indiscrete X).toTopologicalSpace = ⊤ := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_toTopologicalSpace_iff, TopologicalSpace.isOpen_top_iff]
  rcases eq_empty_or_nonempty sᶜ with hs | hs
  · rw [hs, compl_empty_iff.mp hs]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (indiscrete X).isCechClosureOp_closure.empty⟩
  · rw [closure_indiscrete_of_nonempty hs]
    refine ⟨fun h ↦ Or.inl ?_, fun h ↦ ?_⟩
    · rw [← compl_compl s, ← h, compl_univ]
    · rcases h with rfl | rfl
      · exact compl_empty.symm
      · exact absurd compl_univ hs.ne_empty

/-- Pullback (**comap**) of a Čech proximity $\zeta$ on $Y$ along a map $f : X \to Y$, declaring
$A\,(f^*\zeta)\,B \iff f(A)\,\zeta\,f(B)$. -/
def comap {X Y : Type*} (f : X → Y) (ζ : CechProximity Y) : CechProximity X where
  Rel A B := ζ.Rel (f '' A) (f '' B)
  symm' _ _ h := ζ.symm h
  union_iff' _ _ _ := by rw [image_union, ζ.union_iff]
  nonempty_of_rel' _ _ h :=
    ⟨image_nonempty.mp (ζ.nonempty_of_rel h).1, image_nonempty.mp (ζ.nonempty_of_rel h).2⟩
  rel_of_inter_nonempty' _ _ h :=
    ζ.rel_of_inter_nonempty ((h.image f).mono (image_inter_subset f _ _))

/-- Two subsets are related in `ζ.comap f` iff their images under `f` are related in `ζ`. -/
@[simp, grind =]
lemma rel_comap_iff {X Y : Type*} {f : X → Y} {ζ : CechProximity Y} {A B : Set X} :
    (ζ.comap f).Rel A B ↔ ζ.Rel (f '' A) (f '' B) := Iff.rfl

/-- Pulling back a Čech proximity along `id` yields the same proximity. -/
@[simp]
lemma comap_id {X : Type*} (ζ : CechProximity X) : ζ.comap id = ζ := by ext A B; simp

/-- Contravariant functoriality of `CechProximity.comap` under composition. -/
lemma comap_comp {X Y Z : Type*} {g : Y → Z} {f : X → Y} (ζ : CechProximity Z) :
    ζ.comap (g ∘ f) = (ζ.comap g).comap f := by
  ext A B
  rw [rel_comap_iff, rel_comap_iff, rel_comap_iff, image_comp, image_comp]

/-- Pulling back a separated Čech proximity along an injective map yields a separated Čech
proximity. -/
lemma isSeparated_comap_of_injective {X Y : Type*} {f : X → Y} {ζ : CechProximity Y}
    (hζ : ζ.IsSeparated) (hf : Function.Injective f) : (ζ.comap f).IsSeparated := by
  intro x y hxy
  rw [rel_comap_iff, image_singleton, image_singleton] at hxy
  exact hf (hζ hxy)

/-- The canonical **Čech proximity on an arbitrary topological space** $X$, declaring $A\,\zeta\,B$
iff $(\overline{A} \cap B) \neq \emptyset$ or $(A \cap \overline{B}) \neq \emptyset$. -/
def ofTopologicalSpace (X : Type*) [TopologicalSpace X] : CechProximity X where
  Rel A B := (_root_.closure A ∩ B).Nonempty ∨ (A ∩ _root_.closure B).Nonempty
  symm' _ _ h := by rcases h with h | h <;> [right; left] <;> rwa [inter_comm]
  union_iff' _ _ _ := by
    rw [closure_union, inter_union_distrib_left, inter_union_distrib_left, union_nonempty,
      union_nonempty]
    exact or_or_or_comm
  nonempty_of_rel' _ _ h := by
    rcases h with h | h
    · exact ⟨closure_nonempty_iff.mp (h.mono inter_subset_left), h.mono inter_subset_right⟩
    · exact ⟨h.mono inter_subset_left, closure_nonempty_iff.mp (h.mono inter_subset_right)⟩
  rel_of_inter_nonempty' _ B h := Or.inl (h.mono (inter_subset_inter_left B _root_.subset_closure))

/-- Two subsets are related in `CechProximity.ofTopologicalSpace X` iff either meets the ambient
closure of the other. -/
@[simp, grind =]
lemma rel_ofTopologicalSpace_iff {X : Type*} [TopologicalSpace X] {A B : Set X} :
    (ofTopologicalSpace X).Rel A B ↔
      (_root_.closure A ∩ B).Nonempty ∨ (A ∩ _root_.closure B).Nonempty := Iff.rfl

/-- In a $T_1$ topological space $X$, the proximity closure of `CechProximity.ofTopologicalSpace X`
coincides with ambient topological closure. -/
lemma closure_ofTopologicalSpace_eq {X : Type*} [TopologicalSpace X] [T1Space X] (A : Set X) :
    (ofTopologicalSpace X).closure A = _root_.closure A := by
  ext x
  simp only [mem_closure_iff, rel_ofTopologicalSpace_iff, closure_singleton,
    singleton_inter_nonempty]
  exact or_iff_right_of_imp fun hx ↦ _root_.subset_closure hx

/-- In a $T_1$ topological space $X$, the topology induced by `CechProximity.ofTopologicalSpace X`
coincides with the ambient topology on $X$. -/
theorem toTopologicalSpace_ofTopologicalSpace_of_t1Space {X : Type*} [TopologicalSpace X]
    [T1Space X] : (ofTopologicalSpace X).toTopologicalSpace = ‹TopologicalSpace X› := by
  rw [TopologicalSpace.ext_iff]
  intro s
  rw [isOpen_toTopologicalSpace_iff, closure_ofTopologicalSpace_eq, closure_eq_iff_isClosed,
    isClosed_compl_iff]

/-- On any topological space $X$, `CechProximity.ofTopologicalSpace X` is separated if and only if
$X$ is $T_1$. -/
theorem isSeparated_ofTopologicalSpace_iff {X : Type*} [TopologicalSpace X] :
    (ofTopologicalSpace X).IsSeparated ↔ T1Space X := by
  refine ⟨fun hsep ↦ ⟨fun y ↦ ?_⟩, fun _ x y hxy ↦ ?_⟩
  · refine isClosed_of_closure_subset fun x hx ↦ mem_singleton_iff.mpr (hsep ?_)
    exact Or.inr ⟨x, mem_singleton x, hx⟩
  · simp only [rel_ofTopologicalSpace_iff, closure_singleton, singleton_inter_nonempty,
      mem_singleton_iff] at hxy
    exact hxy.elim id id

end Instances

/-! ### Proximally continuous maps and proximal homeomorphisms -/

section ProximalContinuity

variable {X Y Z : Type*}

/-- A map $f : X \to Y$ between Čech proximity spaces $(X, \zeta_X)$ and $(Y, \zeta_Y)$ is
**proximally continuous** if $A\,\zeta_X\,B$ implies $f(A)\,\zeta_Y\,f(B)$ for all
$A, B \subseteq X$. -/
def IsProximalContinuous (ζX : CechProximity X) (ζY : CechProximity Y) (f : X → Y) : Prop :=
  ∀ ⦃A B : Set X⦄, ζX.Rel A B → ζY.Rel (f '' A) (f '' B)

/-- Definitional unfolding of `CechProximity.IsProximalContinuous`. -/
lemma isProximalContinuous_def (ζX : CechProximity X) (ζY : CechProximity Y) (f : X → Y) :
    ζX.IsProximalContinuous ζY f = ∀ ⦃A B : Set X⦄, ζX.Rel A B → ζY.Rel (f '' A) (f '' B) := rfl

/-- Characterization of `CechProximity.IsProximalContinuous`. -/
@[grind =]
lemma isProximalContinuous_iff {ζX : CechProximity X} {ζY : CechProximity Y} {f : X → Y} :
    ζX.IsProximalContinuous ζY f ↔ ∀ ⦃A B : Set X⦄, ζX.Rel A B → ζY.Rel (f '' A) (f '' B) :=
  Iff.rfl

/-- The identity map on $(X, \zeta)$ is proximally continuous. -/
lemma isProximalContinuous_id (ζ : CechProximity X) : ζ.IsProximalContinuous ζ id :=
  fun _ _ h ↦ by simpa using h

/-- Every constant map between Čech proximity spaces is proximally continuous. -/
lemma isProximalContinuous_const (ζX : CechProximity X) (ζY : CechProximity Y) (c : Y) :
    ζX.IsProximalContinuous ζY (fun _ ↦ c) := by
  intro A B hAB
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ζX.nonempty_of_rel hAB
  exact ζY.rel_of_inter_nonempty ⟨c, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩

/-- Composition of proximally continuous maps is proximally continuous. -/
lemma IsProximalContinuous.comp {ζX : CechProximity X} {ζY : CechProximity Y}
    {ζZ : CechProximity Z} {g : Y → Z} {f : X → Y} (hg : ζY.IsProximalContinuous ζZ g)
    (hf : ζX.IsProximalContinuous ζY f) : ζX.IsProximalContinuous ζZ (g ∘ f) := by
  intro A B hAB
  rw [image_comp, image_comp]
  exact hg (hf hAB)

/-- Every map $f : X \to Y$ is proximally continuous from `ζY.comap f` to `ζY`. -/
lemma isProximalContinuous_comap (f : X → Y) (ζY : CechProximity Y) :
    (ζY.comap f).IsProximalContinuous ζY f :=
  fun _ _ h ↦ h

/-- Universal property of `CechProximity.comap`: a map $f : X \to Y$ into `ζZ.comap g` is
proximally continuous iff $g \circ f$ is proximally continuous into `ζZ`. -/
lemma isProximalContinuous_comap_iff {ζX : CechProximity X} {ζZ : CechProximity Z} {g : Y → Z}
    {f : X → Y} : ζX.IsProximalContinuous (ζZ.comap g) f ↔ ζX.IsProximalContinuous ζZ (g ∘ f) := by
  refine ⟨(isProximalContinuous_comap g ζZ).comp, fun h A B hAB ↦ ?_⟩
  rw [rel_comap_iff, ← image_comp, ← image_comp]
  exact h hAB

/-- If $f : X \to Y$ is proximally continuous, then $f(\mathrm{cl}_{\zeta_X}(A)) \subseteq
\mathrm{cl}_{\zeta_Y}(f(A))$ for every $A \subseteq X$. -/
lemma IsProximalContinuous.image_closure_subset {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} (hf : ζX.IsProximalContinuous ζY f) (A : Set X) :
    f '' ζX.closure A ⊆ ζY.closure (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closure_iff] at hx ⊢
  simpa only [image_singleton] using hf hx

/-- Every proximally continuous map $f : (X, \zeta_X) \to (Y, \zeta_Y)$ is topologically continuous
between the induced topological spaces `ζX.toTopologicalSpace` and `ζY.toTopologicalSpace`. -/
theorem IsProximalContinuous.continuous {ζX : CechProximity X} {ζY : CechProximity Y} {f : X → Y}
    (hf : ζX.IsProximalContinuous ζY f) :
    @Continuous X Y ζX.toTopologicalSpace ζY.toTopologicalSpace f := by
  let _ : TopologicalSpace X := ζX.toTopologicalSpace
  let _ : TopologicalSpace Y := ζY.toTopologicalSpace
  refine continuous_iff_isClosed.mpr fun s hs ↦ ?_
  rw [ζY.isClosed_toTopologicalSpace_iff_subset] at hs
  rw [ζX.isClosed_toTopologicalSpace_iff_subset]
  intro x hx
  have hfx : f x ∈ ζY.closure (f '' (f ⁻¹' s)) :=
    hf.image_closure_subset (f ⁻¹' s) ⟨x, hx, rfl⟩
  exact hs (ζY.isCechClosureOp_closure.mono (image_preimage_subset f s) hfx)

/-- A map $f : X \to Y$ between Čech proximity spaces $(X, \zeta_X)$ and $(Y, \zeta_Y)$ is a
**proximal homeomorphism** (or proximal isomorphism) if $f$ is proximally continuous and admits a
two-sided inverse $g : Y \to X$ that is also proximally continuous. -/
def IsProximalHomeomorph (ζX : CechProximity X) (ζY : CechProximity Y) (f : X → Y) : Prop :=
  ζX.IsProximalContinuous ζY f ∧
    ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
      ζY.IsProximalContinuous ζX g

/-- Definitional unfolding of `CechProximity.IsProximalHomeomorph`. -/
lemma isProximalHomeomorph_def (ζX : CechProximity X) (ζY : CechProximity Y) (f : X → Y) :
    ζX.IsProximalHomeomorph ζY f =
      (ζX.IsProximalContinuous ζY f ∧
        ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          ζY.IsProximalContinuous ζX g) := rfl

/-- Characterization of `CechProximity.IsProximalHomeomorph`. -/
@[grind =]
lemma isProximalHomeomorph_iff {ζX : CechProximity X} {ζY : CechProximity Y} {f : X → Y} :
    ζX.IsProximalHomeomorph ζY f ↔
      ζX.IsProximalContinuous ζY f ∧
        ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          ζY.IsProximalContinuous ζX g := Iff.rfl

/-- Every proximal homeomorphism is proximally continuous. -/
lemma IsProximalHomeomorph.isProximalContinuous {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} (hf : ζX.IsProximalHomeomorph ζY f) : ζX.IsProximalContinuous ζY f := hf.1

/-- The identity map on $(X, \zeta)$ is a proximal homeomorphism. -/
lemma isProximalHomeomorph_id (ζ : CechProximity X) : ζ.IsProximalHomeomorph ζ id :=
  ⟨isProximalContinuous_id ζ, id, fun _ ↦ rfl, fun _ ↦ rfl, isProximalContinuous_id ζ⟩

/-- Composition of proximal homeomorphisms is a proximal homeomorphism. -/
lemma IsProximalHomeomorph.comp {ζX : CechProximity X} {ζY : CechProximity Y}
    {ζZ : CechProximity Z} {g : Y → Z} {f : X → Y} (hg : ζY.IsProximalHomeomorph ζZ g)
    (hf : ζX.IsProximalHomeomorph ζY f) : ζX.IsProximalHomeomorph ζZ (g ∘ f) := by
  obtain ⟨hgc, g', hgL, hgR, hg'c⟩ := hg
  obtain ⟨hfc, f', hfL, hfR, hf'c⟩ := hf
  exact ⟨hgc.comp hfc, f' ∘ g', fun x ↦ by simp [hgL (f x), hfL x],
    fun z ↦ by simp [hfR (g' z), hgR z], hf'c.comp hg'c⟩

/-- Every proximal homeomorphism is bijective. -/
lemma IsProximalHomeomorph.bijective {ζX : CechProximity X} {ζY : CechProximity Y} {f : X → Y}
    (hf : ζX.IsProximalHomeomorph ζY f) : Function.Bijective f := by
  obtain ⟨_, _, hL, hR, _⟩ := hf; exact ⟨hL.injective, hR.surjective⟩

/-- Bijectivity characterization of `CechProximity.IsProximalHomeomorph`: $f$ is a proximal
homeomorphism iff $f$ is bijective and both $f$ and `(Equiv.ofBijective f _).symm` are proximally
continuous. -/
theorem isProximalHomeomorph_iff_bijective {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} :
    ζX.IsProximalHomeomorph ζY f ↔
      ∃ hbij : Function.Bijective f,
        ζX.IsProximalContinuous ζY f ∧
          ζY.IsProximalContinuous ζX (Equiv.ofBijective f hbij).symm := by
  refine ⟨fun hf ↦ ?_, fun ⟨hbij, hfc, hsymm⟩ ↦ ?_⟩
  · have hbij : Function.Bijective f := hf.bijective
    obtain ⟨hfc, g, _, hR, hgc⟩ := hf
    refine ⟨hbij, hfc, ?_⟩
    have heq : ⇑(Equiv.ofBijective f hbij).symm = g := by
      ext y
      exact hbij.1 (((Equiv.ofBijective f hbij).apply_symm_apply y).trans (hR y).symm)
    rwa [heq]
  · let e := Equiv.ofBijective f hbij
    exact ⟨hfc, e.symm, e.left_inv, e.right_inv, hsymm⟩

/-- Every proximal homeomorphism $f : (X, \zeta_X) \to (Y, \zeta_Y)$ commutes with Čech proximity
closure: $f(\mathrm{cl}_{\zeta_X}(A)) = \mathrm{cl}_{\zeta_Y}(f(A))$. -/
theorem IsProximalHomeomorph.image_closure {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} (hf : ζX.IsProximalHomeomorph ζY f) (A : Set X) :
    f '' ζX.closure A = ζY.closure (f '' A) := by
  obtain ⟨hfc, g, hL, hR, hgc⟩ := hf
  refine Subset.antisymm (hfc.image_closure_subset A) fun y hy ↦ ?_
  have hgy : g y ∈ ζX.closure (g '' (f '' A)) := hgc.image_closure_subset (f '' A) ⟨y, hy, rfl⟩
  rw [← image_comp, hL.comp_eq_id, image_id] at hgy
  exact ⟨g y, hgy, hR y⟩

/-- A proximal homeomorphism preserves and reflects closedness in the induced topologies. -/
theorem IsProximalHomeomorph.isClosed_image {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} (hf : ζX.IsProximalHomeomorph ζY f) {s : Set X} :
    @IsClosed Y ζY.toTopologicalSpace (f '' s) ↔ @IsClosed X ζX.toTopologicalSpace s := by
  rw [ζY.isClosed_toTopologicalSpace_iff, ζX.isClosed_toTopologicalSpace_iff, ← hf.image_closure]
  exact hf.bijective.1.image_injective.eq_iff

/-- A proximal homeomorphism preserves and reflects openness in the induced topologies. -/
theorem IsProximalHomeomorph.isOpen_image {ζX : CechProximity X} {ζY : CechProximity Y}
    {f : X → Y} (hf : ζX.IsProximalHomeomorph ζY f) {s : Set X} :
    @IsOpen Y ζY.toTopologicalSpace (f '' s) ↔ @IsOpen X ζX.toTopologicalSpace s := by
  let _ : TopologicalSpace X := ζX.toTopologicalSpace
  let _ : TopologicalSpace Y := ζY.toTopologicalSpace
  let e := Equiv.ofBijective f hf.bijective
  change IsOpen (e '' s) ↔ IsOpen s
  rw [← isClosed_compl_iff, ← e.image_compl,
    show (e '' sᶜ) = (f '' sᶜ) from rfl, hf.isClosed_image, isClosed_compl_iff]

end ProximalContinuity

end CechProximity

/-! ### Bundled proximal equivalences -/

/-- A bundled **proximal equivalence** (or proximal homeomorphism) between Čech proximity spaces
$(X, \zeta_X)$ and $(Y, \zeta_Y)$ is an equivalence $X \simeq Y$ that is proximally continuous in
both directions. -/
structure ProximalEquiv {X : Type u} {Y : Type v} (ζX : CechProximity X) (ζY : CechProximity Y)
    extends X ≃ Y where
  /-- Proximal continuity of the forward map. -/
  proximalContinuous_toFun : ζX.IsProximalContinuous ζY toFun
  /-- Proximal continuity of the inverse map. -/
  proximalContinuous_invFun : ζY.IsProximalContinuous ζX invFun

namespace ProximalEquiv

section Basic

variable {X Y Z : Type*} {ζX : CechProximity X} {ζY : CechProximity Y} {ζZ : CechProximity Z}

/-- Forgetting proximal continuity to `X ≃ Y` is injective. -/
theorem toEquiv_injective : Function.Injective (toEquiv : ProximalEquiv ζX ζY → X ≃ Y)
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance on `ProximalEquiv ζX ζY`. -/
@[macro_inline]
instance instEquivLike : EquivLike (ProximalEquiv ζX ζY) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (DFunLike.ext' h)

/-- Extensionality for `ProximalEquiv` by pointwise evaluation. -/
@[ext]
theorem ext {e₁ e₂ : ProximalEquiv ζX ζY} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toEquiv` to a function agrees with `⇑e`. -/
@[simp, grind =]
lemma coe_toEquiv (e : ProximalEquiv ζX ζY) : ⇑e.toEquiv = e := rfl

/-- Forward map of `e : ProximalEquiv ζX ζY` is proximally continuous. -/
lemma isProximalContinuous (e : ProximalEquiv ζX ζY) : ζX.IsProximalContinuous ζY e :=
  e.proximalContinuous_toFun

/-- Identity map on $(X, \zeta)$ as a bundled `ProximalEquiv`. -/
@[refl]
def refl (ζ : CechProximity X) : ProximalEquiv ζ ζ where
  toEquiv := Equiv.refl X
  proximalContinuous_toFun := CechProximity.isProximalContinuous_id ζ
  proximalContinuous_invFun := CechProximity.isProximalContinuous_id ζ

/-- Pointwise evaluation of `ProximalEquiv.refl`. -/
@[simp, grind =]
lemma refl_apply (ζ : CechProximity X) (x : X) : ProximalEquiv.refl ζ x = x := rfl

/-- Inverse of a bundled `ProximalEquiv`. -/
@[symm]
def symm (e : ProximalEquiv ζX ζY) : ProximalEquiv ζY ζX where
  toEquiv := e.toEquiv.symm
  proximalContinuous_toFun := e.proximalContinuous_invFun
  proximalContinuous_invFun := e.proximalContinuous_toFun

/-- Coercion of `e.toEquiv.symm` agrees with `⇑e.symm`. -/
@[simp, grind =]
lemma coe_symm_toEquiv (e : ProximalEquiv ζX ζY) : ⇑e.toEquiv.symm = e.symm := rfl

/-- Involution law `(e.symm).symm = e` for `ProximalEquiv`. -/
@[simp, grind =]
lemma symm_symm (e : ProximalEquiv ζX ζY) : e.symm.symm = e := rfl

/-- Applying `e.symm` after `e` is the identity on `X`. -/
@[simp, grind =]
lemma symm_apply_apply (e : ProximalEquiv ζX ζY) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Applying `e` after `e.symm` is the identity on `Y`. -/
@[simp, grind =]
lemma apply_symm_apply (e : ProximalEquiv ζX ζY) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Inverse map `e.symm` of `e : ProximalEquiv ζX ζY` is proximally continuous. -/
lemma isProximalContinuous_symm (e : ProximalEquiv ζX ζY) : ζY.IsProximalContinuous ζX e.symm :=
  e.proximalContinuous_invFun

/-- Composition of two bundled `ProximalEquiv`s. -/
@[trans]
def trans (e₁ : ProximalEquiv ζX ζY) (e₂ : ProximalEquiv ζY ζZ) : ProximalEquiv ζX ζZ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  proximalContinuous_toFun := e₂.proximalContinuous_toFun.comp e₁.proximalContinuous_toFun
  proximalContinuous_invFun := e₁.proximalContinuous_invFun.comp e₂.proximalContinuous_invFun

/-- Pointwise evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : ProximalEquiv ζX ζY) (e₂ : ProximalEquiv ζY ζZ) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Pointwise evaluation of `(e₁.trans e₂).symm`. -/
@[simp, grind =]
lemma symm_trans_apply (e₁ : ProximalEquiv ζX ζY) (e₂ : ProximalEquiv ζY ζZ) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- A bundled `ProximalEquiv` preserves and reflects the proximity relation under direct images. -/
@[simp]
lemma rel_image_iff (e : ProximalEquiv ζX ζY) {A B : Set X} :
    ζY.Rel (e '' A) (e '' B) ↔ ζX.Rel A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.isProximalContinuous h⟩
  have himg : ∀ S : Set X, e.symm '' (e '' S) = S := e.toEquiv.symm_image_image
  have h' := e.isProximalContinuous_symm h
  rwa [himg, himg] at h'

/-- Every bundled `ProximalEquiv` satisfies `CechProximity.IsProximalHomeomorph`. -/
lemma isProximalHomeomorph (e : ProximalEquiv ζX ζY) : ζX.IsProximalHomeomorph ζY e :=
  ⟨e.isProximalContinuous, e.symm, e.left_inv, e.right_inv, e.isProximalContinuous_symm⟩

/-- Promote an unbundled `CechProximity.IsProximalHomeomorph` to a bundled `ProximalEquiv`. -/
noncomputable def _root_.CechProximity.IsProximalHomeomorph.toProximalEquiv {f : X → Y}
    (hf : ζX.IsProximalHomeomorph ζY f) : ProximalEquiv ζX ζY where
  toEquiv := Equiv.ofBijective f hf.bijective
  proximalContinuous_toFun := hf.1
  proximalContinuous_invFun := (CechProximity.isProximalHomeomorph_iff_bijective.mp hf).2.2

/-- Coercion of `hf.toProximalEquiv` to a function recovers `f`. -/
@[simp]
lemma _root_.CechProximity.IsProximalHomeomorph.coe_toProximalEquiv {f : X → Y}
    (hf : ζX.IsProximalHomeomorph ζY f) : ⇑hf.toProximalEquiv = f := rfl

/-- Every bundled `ProximalEquiv` commutes with Čech proximity closure. -/
theorem image_closure (e : ProximalEquiv ζX ζY) (A : Set X) :
    e '' ζX.closure A = ζY.closure (e '' A) :=
  e.isProximalHomeomorph.image_closure A

/-- Every bundled `ProximalEquiv` preserves and reflects closedness in the induced topologies. -/
theorem isClosed_image (e : ProximalEquiv ζX ζY) {s : Set X} :
    @IsClosed Y ζY.toTopologicalSpace (e '' s) ↔ @IsClosed X ζX.toTopologicalSpace s :=
  e.isProximalHomeomorph.isClosed_image

/-- Every bundled `ProximalEquiv` preserves and reflects openness in the induced topologies. -/
theorem isOpen_image (e : ProximalEquiv ζX ζY) {s : Set X} :
    @IsOpen Y ζY.toTopologicalSpace (e '' s) ↔ @IsOpen X ζX.toTopologicalSpace s :=
  e.isProximalHomeomorph.isOpen_image

/-- Every bundled `ProximalEquiv` induces a topological `Homeomorph` between the induced
topologies `ζX.toTopologicalSpace` and `ζY.toTopologicalSpace`. -/
def toHomeomorph (e : ProximalEquiv ζX ζY) :
    @Homeomorph X Y ζX.toTopologicalSpace ζY.toTopologicalSpace :=
  @Homeomorph.mk X Y ζX.toTopologicalSpace ζY.toTopologicalSpace e.toEquiv
    e.isProximalContinuous.continuous e.isProximalContinuous_symm.continuous

/-- Coercion of `e.toHomeomorph` to a function agrees with `⇑e`. -/
@[simp]
lemma coe_toHomeomorph (e : ProximalEquiv ζX ζY) : ⇑e.toHomeomorph = e := rfl

/-- Coercion of `e.toHomeomorph.symm` to a function agrees with `⇑e.symm`. -/
@[simp]
lemma coe_symm_toHomeomorph (e : ProximalEquiv ζX ζY) :
    ⇑(@Homeomorph.symm X Y ζX.toTopologicalSpace ζY.toTopologicalSpace e.toHomeomorph) = e.symm :=
  rfl

end Basic

end ProximalEquiv

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

namespace CechProximity

section Witnesses

/-- On $\mathbb{R}$, the topological Čech proximity `CechProximity.ofTopologicalSpace ℝ` is
distinct from `(EfremovicProximity.ofNormalSpace ℝ).toCechProximity` (even though both induce the
Euclidean topology), witnessed by $(0, 1)$ and $(1, 2)$. -/
theorem ofTopologicalSpace_ne_ofNormalSpace_real :
    ofTopologicalSpace ℝ ≠ (EfremovicProximity.ofNormalSpace ℝ).toCechProximity := by
  intro h
  have hnorm : ((EfremovicProximity.ofNormalSpace ℝ).toCechProximity).Rel
      (Ioo (0 : ℝ) 1) (Ioo 1 2) := by
    rw [EfremovicProximity.rel_toCechProximity_iff, EfremovicProximity.rel_ofNormalSpace_iff,
      closure_Ioo zero_ne_one, closure_Ioo (by norm_num)]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  rw [← h, rel_ofTopologicalSpace_iff, closure_Ioo zero_ne_one, closure_Ioo (by norm_num)] at hnorm
  rcases hnorm with ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩
  · exact lt_irrefl x (hx1.2.trans_lt hx2.1)
  · exact lt_irrefl x (hx1.2.trans_le hx2.1)

/-- On $\mathbb{R}$, `CechProximity.ofTopologicalSpace ℝ` is distinct from
`CechProximity.discrete ℝ`, witnessed by $\{0\}$ and $(0, 1)$. -/
theorem ofTopologicalSpace_ne_discrete_real : ofTopologicalSpace ℝ ≠ discrete ℝ := by
  intro h
  have hrel : (ofTopologicalSpace ℝ).Rel {0} (Ioo 0 1) := by
    rw [rel_ofTopologicalSpace_iff, closure_Ioo zero_ne_one]
    exact Or.inr ⟨0, rfl, left_mem_Icc.mpr zero_le_one⟩
  rw [h, rel_discrete_iff] at hrel
  obtain ⟨x, rfl, hx⟩ := hrel
  exact lt_irrefl (0 : ℝ) hx.1

end Witnesses

end CechProximity
