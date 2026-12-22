module

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen

/-!
# Semi-Open, α-Open, b-Open, e-Open, Feebly Open, and a-Open Sets

This module develops classical generalizations of open sets in an arbitrary topological space $X$
(Levine 1963, Njåstad 1965, Andrijević 1996, Ekici 2008) together with their dual closed sets,
hull/interior operators, hierarchy inclusions, and product stability:

1. **Semi-open, $\alpha$-open, $b$-open, and feebly open sets**: `TopologicalSpace.IsSemiOpen`,
   `TopologicalSpace.IsAlphaOpen`, `TopologicalSpace.IsBOpen`, `TopologicalSpace.IsFeeblyOpen`,
   their dual closed predicates, `TopologicalSpace.semiClosure`, `TopologicalSpace.semiInterior`,
   and the characterization $\mathrm{scl}(U) = U \cup \mathrm{int}(\overline{U})$ for open $U$.
2. **$e$-open and $e$-closed sets**: `TopologicalSpace.IsEOpen`,
   `TopologicalSpace.IsEClosed`, `TopologicalSpace.eClosure`, and `TopologicalSpace.eInterior`.
3. **$a$-open and $a$-closed sets**: `TopologicalSpace.IsAOpen`
   ($s \subseteq \mathrm{int}(\overline{\delta\text{-}\mathrm{int}(s)})$),
   `TopologicalSpace.IsAClosed`, `TopologicalSpace.aClosure`, `TopologicalSpace.aInterior`,
   closure under finite intersections and arbitrary unions (forming the topology $\tau^a$),
   complement duality, intersection stability with $e$-open sets, product stability
   ($A \in aO(X), B \in aO(Y) \implies A \times B \in aO(X \times Y)$), and coincidence with
   $\alpha$-openness on semiregular spaces.

## Main declarations

- `TopologicalSpace.IsSemiOpen`, `TopologicalSpace.IsSemiClosed`,
  `TopologicalSpace.semiClosure`, `TopologicalSpace.semiInterior`: semi-open/semi-closed subsets
  and their closure/interior operators.
- `TopologicalSpace.IsAlphaOpen`, `TopologicalSpace.IsAlphaClosed`,
  `TopologicalSpace.IsBOpen`, `TopologicalSpace.IsBClosed`,
  `TopologicalSpace.IsFeeblyOpen`, `TopologicalSpace.IsFeeblyClosed`: $\alpha$-open, $b$-open, and
  feebly open subsets and their closed duals.
- `TopologicalSpace.IsEOpen`, `TopologicalSpace.IsEClosed`,
  `TopologicalSpace.eClosure`, `TopologicalSpace.eInterior`: Ekici's $e$-open/closed subsets and
  their closure/interior operators.
- `TopologicalSpace.IsAOpen`, `TopologicalSpace.IsAClosed`,
  `TopologicalSpace.aClosure`, `TopologicalSpace.aInterior`: Ekici's $a$-open/closed subsets,
  lattice/topology calculus, complement duality, $e$-open intersection stability, product
  stability, and semiregular coincidence.

## References

* Bilge İzci, Murad Özkoç, *On $a$-locally closed sets*, arXiv:2408.03169 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

open Set

section SemiOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **semi-open** (Levine 1963) if
$s \subseteq \overline{\mathrm{int}(s)}$. -/
def IsSemiOpen (s : Set X) : Prop :=
  s ⊆ closure (interior s)

/-- Explicit equational unfolding of `TopologicalSpace.IsSemiOpen`. -/
lemma isSemiOpen_def (s : Set X) : IsSemiOpen s = (s ⊆ closure (interior s)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsSemiOpen`. -/
@[simp, grind =]
lemma isSemiOpen_iff {s : Set X} : IsSemiOpen s ↔ s ⊆ closure (interior s) :=
  Iff.rfl

/-- Every open subset of a topological space is semi-open. -/
theorem _root_.IsOpen.isSemiOpen {s : Set X} (hs : IsOpen s) : IsSemiOpen s := by
  rw [isSemiOpen_iff, hs.interior_eq]
  exact subset_closure

/-- The empty subset of a topological space is semi-open. -/
theorem isSemiOpen_empty : IsSemiOpen (∅ : Set X) :=
  isOpen_empty.isSemiOpen

/-- The whole space `Set.univ` is semi-open. -/
theorem isSemiOpen_univ : IsSemiOpen (Set.univ : Set X) :=
  isOpen_univ.isSemiOpen

/-- An arbitrary union of semi-open subsets is semi-open. -/
theorem IsSemiOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsSemiOpen s) :
    IsSemiOpen (⋃₀ S) :=
  isSemiOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isSemiOpen_iff.mp (hS s hs)).trans (closure_mono (interior_mono (subset_sUnion_of_mem hs)))

/-- An indexed union of semi-open subsets is semi-open. -/
theorem IsSemiOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsSemiOpen (s i)) :
    IsSemiOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsSemiOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two semi-open subsets is semi-open. -/
theorem IsSemiOpen.union {s t : Set X} (hs : IsSemiOpen s) (ht : IsSemiOpen t) :
    IsSemiOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsSemiOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- A subset $s \subseteq X$ of a topological space is **semi-closed** if $s^c$ is semi-open. -/
def IsSemiClosed (s : Set X) : Prop :=
  IsSemiOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsSemiClosed`. -/
lemma isSemiClosed_def (s : Set X) : IsSemiClosed s = IsSemiOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsSemiClosed`. -/
@[simp, grind =]
lemma isSemiClosed_iff {s : Set X} : IsSemiClosed s ↔ IsSemiOpen sᶜ :=
  Iff.rfl

/-- A subset $s \subseteq X$ is semi-closed if and only if
$\mathrm{int}(\overline{s}) \subseteq s$. -/
theorem isSemiClosed_iff_interior_closure_subset {s : Set X} :
    IsSemiClosed s ↔ interior (closure s) ⊆ s := by
  rw [isSemiClosed_iff, isSemiOpen_iff, interior_compl, closure_compl, compl_subset_compl]

/-- Every closed subset of a topological space is semi-closed. -/
theorem _root_.IsClosed.isSemiClosed {s : Set X} (hs : IsClosed s) : IsSemiClosed s :=
  isSemiClosed_iff.mpr hs.isOpen_compl.isSemiOpen

/-- An arbitrary intersection of semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsSemiClosed s) :
    IsSemiClosed (⋂₀ S) := by
  rw [isSemiClosed_iff, compl_sInter]
  exact IsSemiOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isSemiClosed_iff.mp (hS s hsS)

/-- An indexed intersection of semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsSemiClosed (s i)) :
    IsSemiClosed (⋂ i, s i) := by
  rw [isSemiClosed_iff, compl_iInter]
  exact IsSemiOpen.iUnion fun i ↦ isSemiClosed_iff.mp (hs i)

/-- The intersection of two semi-closed subsets is semi-closed. -/
theorem IsSemiClosed.inter {s t : Set X} (hs : IsSemiClosed s) (ht : IsSemiClosed t) :
    IsSemiClosed (s ∩ t) := by
  rw [isSemiClosed_iff, compl_inter]
  exact (isSemiClosed_iff.mp hs).union (isSemiClosed_iff.mp ht)

/-- The **semi-closure** $\mathrm{scl}(A)$ of $A \subseteq X$ is the smallest semi-closed subset
containing $A$. -/
def semiClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsSemiClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.semiClosure`. -/
lemma semiClosure_def (A : Set X) :
    semiClosure A = ⋂₀ {F : Set X | IsSemiClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its semi-closure. -/
theorem subset_semiClosure {A : Set X} : A ⊆ semiClosure A :=
  subset_sInter fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $\mathrm{scl}(A)$ is semi-closed. -/
theorem isSemiClosed_semiClosure {A : Set X} : IsSemiClosed (semiClosure A) :=
  IsSemiClosed.sInter fun _ hF ↦ hF.1

/-- $\mathrm{scl}(A)$ is the smallest semi-closed subset containing $A$. -/
theorem semiClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsSemiClosed F) :
    semiClosure A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩

/-- Monotonicity of `TopologicalSpace.semiClosure`. -/
@[mono, gcongr]
theorem semiClosure_mono {A B : Set X} (h : A ⊆ B) : semiClosure A ⊆ semiClosure B :=
  semiClosure_minimal (h.trans subset_semiClosure) isSemiClosed_semiClosure

/-- For every subset $A \subseteq X$, $\mathrm{scl}(A) = A \cup \mathrm{int}(\overline{A})$. -/
theorem semiClosure_eq_union_interior_closure (A : Set X) :
    semiClosure A = A ∪ interior (closure A) := by
  refine Subset.antisymm
    (semiClosure_minimal subset_union_left ?_) (union_subset subset_semiClosure ?_)
  · rw [isSemiClosed_iff_interior_closure_subset]
    have hcl : closure (A ∪ interior (closure A)) = closure A := by
      rw [closure_union]
      exact union_eq_left.mpr (closure_minimal interior_subset isClosed_closure)
    rw [hcl]
    exact subset_union_right
  · have hsc := isSemiClosed_iff_interior_closure_subset.mp (isSemiClosed_semiClosure (A := A))
    exact (interior_mono (closure_mono subset_semiClosure)).trans hsc

/-- The **semi-interior** $\mathrm{sint}(A)$ of $A \subseteq X$ is the largest semi-open subset
contained in $A$. -/
def semiInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsSemiOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.semiInterior`. -/
lemma semiInterior_def (A : Set X) :
    semiInterior A = ⋃₀ {U : Set X | IsSemiOpen U ∧ U ⊆ A} :=
  rfl

/-- $\mathrm{sint}(A)$ is contained in $A$. -/
theorem semiInterior_subset {A : Set X} : semiInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $\mathrm{sint}(A)$ is semi-open. -/
theorem isSemiOpen_semiInterior {A : Set X} : IsSemiOpen (semiInterior A) :=
  IsSemiOpen.sUnion fun _ hU ↦ hU.1

/-- $\mathrm{sint}(A)$ is the largest semi-open subset contained in $A$. -/
theorem semiInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsSemiOpen U) :
    U ⊆ semiInterior A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩

end SemiOpen

section AlphaBFeeblyOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **$\alpha$-open** (Njåstad 1965) if
$s \subseteq \mathrm{int}(\overline{\mathrm{int}(s)})$. -/
def IsAlphaOpen (s : Set X) : Prop :=
  s ⊆ interior (closure (interior s))

/-- Explicit equational unfolding of `TopologicalSpace.IsAlphaOpen`. -/
lemma isAlphaOpen_def (s : Set X) :
    IsAlphaOpen s = (s ⊆ interior (closure (interior s))) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsAlphaOpen`. -/
@[simp, grind =]
lemma isAlphaOpen_iff {s : Set X} :
    IsAlphaOpen s ↔ s ⊆ interior (closure (interior s)) :=
  Iff.rfl

/-- Every open subset of a topological space is $\alpha$-open. -/
theorem _root_.IsOpen.isAlphaOpen {s : Set X} (hs : IsOpen s) : IsAlphaOpen s := by
  rw [isAlphaOpen_iff, hs.interior_eq]
  exact hs.subset_interior_closure

/-- Every $\alpha$-open subset is semi-open. -/
theorem IsAlphaOpen.isSemiOpen {s : Set X} (hs : IsAlphaOpen s) : IsSemiOpen s :=
  hs.trans interior_subset

/-- An arbitrary union of $\alpha$-open subsets is $\alpha$-open. -/
theorem IsAlphaOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsAlphaOpen s) :
    IsAlphaOpen (⋃₀ S) :=
  isAlphaOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isAlphaOpen_iff.mp (hS s hs)).trans
      (interior_mono (closure_mono (interior_mono (subset_sUnion_of_mem hs))))

/-- A subset $s \subseteq X$ is **$\alpha$-closed** if $s^c$ is $\alpha$-open. -/
def IsAlphaClosed (s : Set X) : Prop :=
  IsAlphaOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsAlphaClosed`. -/
lemma isAlphaClosed_def (s : Set X) : IsAlphaClosed s = IsAlphaOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsAlphaClosed`. -/
@[simp, grind =]
lemma isAlphaClosed_iff {s : Set X} : IsAlphaClosed s ↔ IsAlphaOpen sᶜ :=
  Iff.rfl

/-- Every closed subset of a topological space is $\alpha$-closed. -/
theorem _root_.IsClosed.isAlphaClosed {s : Set X} (hs : IsClosed s) : IsAlphaClosed s :=
  isAlphaClosed_iff.mpr hs.isOpen_compl.isAlphaOpen

/-- Every $\alpha$-closed subset is semi-closed. -/
theorem IsAlphaClosed.isSemiClosed {s : Set X} (hs : IsAlphaClosed s) : IsSemiClosed s :=
  (isAlphaClosed_iff.mp hs).isSemiOpen

/-- A subset $s \subseteq X$ is **$b$-open** (Andrijević 1996) if
$s \subseteq \overline{\mathrm{int}(s)} \cup \mathrm{int}(\overline{s})$. -/
def IsBOpen (s : Set X) : Prop :=
  s ⊆ closure (interior s) ∪ interior (closure s)

/-- Explicit equational unfolding of `TopologicalSpace.IsBOpen`. -/
lemma isBOpen_def (s : Set X) :
    IsBOpen s = (s ⊆ closure (interior s) ∪ interior (closure s)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsBOpen`. -/
@[simp, grind =]
lemma isBOpen_iff {s : Set X} :
    IsBOpen s ↔ s ⊆ closure (interior s) ∪ interior (closure s) :=
  Iff.rfl

/-- Every semi-open subset is $b$-open. -/
theorem IsSemiOpen.isBOpen {s : Set X} (hs : IsSemiOpen s) : IsBOpen s :=
  hs.trans subset_union_left

/-- Every $\alpha$-open subset is $b$-open. -/
theorem IsAlphaOpen.isBOpen {s : Set X} (hs : IsAlphaOpen s) : IsBOpen s :=
  hs.isSemiOpen.isBOpen

/-- A subset $s \subseteq X$ is **$b$-closed** if $s^c$ is $b$-open. -/
def IsBClosed (s : Set X) : Prop :=
  IsBOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsBClosed`. -/
lemma isBClosed_def (s : Set X) : IsBClosed s = IsBOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsBClosed`. -/
@[simp, grind =]
lemma isBClosed_iff {s : Set X} : IsBClosed s ↔ IsBOpen sᶜ :=
  Iff.rfl

/-- Every semi-closed subset is $b$-closed. -/
theorem IsSemiClosed.isBClosed {s : Set X} (hs : IsSemiClosed s) : IsBClosed s :=
  (isSemiClosed_iff.mp hs).isBOpen

/-- Every $\alpha$-closed subset is $b$-closed. -/
theorem IsAlphaClosed.isBClosed {s : Set X} (hs : IsAlphaClosed s) : IsBClosed s :=
  (isAlphaClosed_iff.mp hs).isBOpen

/-- A subset $s \subseteq X$ is **feebly open** (Maheshwari–Tapi 1978 / Nasef) if there exists an
open set $U \subseteq X$ such that $U \subseteq s \subseteq \mathrm{scl}(U)$. -/
def IsFeeblyOpen (s : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U ⊆ s ∧ s ⊆ semiClosure U

/-- Explicit equational unfolding of `TopologicalSpace.IsFeeblyOpen`. -/
lemma isFeeblyOpen_def (s : Set X) :
    IsFeeblyOpen s = ∃ U : Set X, IsOpen U ∧ U ⊆ s ∧ s ⊆ semiClosure U :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsFeeblyOpen`. -/
@[simp, grind =]
lemma isFeeblyOpen_iff {s : Set X} :
    IsFeeblyOpen s ↔ ∃ U : Set X, IsOpen U ∧ U ⊆ s ∧ s ⊆ semiClosure U :=
  Iff.rfl

/-- Every open subset of a topological space is feebly open. -/
theorem _root_.IsOpen.isFeeblyOpen {s : Set X} (hs : IsOpen s) : IsFeeblyOpen s :=
  ⟨s, hs, Subset.rfl, subset_semiClosure⟩

/-- Every feebly open subset is $b$-open. -/
theorem IsFeeblyOpen.isBOpen {s : Set X} (hs : IsFeeblyOpen s) : IsBOpen s := by
  obtain ⟨U, hUo, hUs, hsU⟩ := hs
  rw [semiClosure_eq_union_interior_closure] at hsU
  refine hsU.trans (union_subset ?_ ?_)
  · exact (interior_maximal hUs hUo).trans (subset_closure.trans subset_union_left)
  · exact (interior_mono (closure_mono hUs)).trans subset_union_right

/-- A subset $s \subseteq X$ is **feebly closed** if $s^c$ is feebly open. -/
def IsFeeblyClosed (s : Set X) : Prop :=
  IsFeeblyOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsFeeblyClosed`. -/
lemma isFeeblyClosed_def (s : Set X) : IsFeeblyClosed s = IsFeeblyOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsFeeblyClosed`. -/
@[simp, grind =]
lemma isFeeblyClosed_iff {s : Set X} : IsFeeblyClosed s ↔ IsFeeblyOpen sᶜ :=
  Iff.rfl

/-- Every closed subset of a topological space is feebly closed. -/
theorem _root_.IsClosed.isFeeblyClosed {s : Set X} (hs : IsClosed s) : IsFeeblyClosed s :=
  isFeeblyClosed_iff.mpr hs.isOpen_compl.isFeeblyOpen

/-- Every feebly closed subset is $b$-closed. -/
theorem IsFeeblyClosed.isBClosed {s : Set X} (hs : IsFeeblyClosed s) : IsBClosed s :=
  (isFeeblyClosed_iff.mp hs).isBOpen

end AlphaBFeeblyOpen

section EOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ is **$e$-open** (Ekici 2008) if
$s \subseteq \overline{\delta\text{-}\mathrm{int}(s)} \cup
\mathrm{int}(\delta\text{-}\mathrm{cl}(s))$. -/
def IsEOpen (s : Set X) : Prop :=
  s ⊆ closure (deltaInterior s) ∪ interior (deltaClosure s)

/-- Explicit equational unfolding of `TopologicalSpace.IsEOpen`. -/
lemma isEOpen_def (s : Set X) :
    IsEOpen s = (s ⊆ closure (deltaInterior s) ∪ interior (deltaClosure s)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsEOpen`. -/
@[simp, grind =]
lemma isEOpen_iff {s : Set X} :
    IsEOpen s ↔ s ⊆ closure (deltaInterior s) ∪ interior (deltaClosure s) :=
  Iff.rfl

/-- Every open subset of a topological space is $e$-open. -/
theorem _root_.IsOpen.isEOpen {s : Set X} (hs : IsOpen s) : IsEOpen s := by
  rw [isEOpen_iff]
  exact (hs.subset_interior_closure.trans (interior_mono closure_subset_deltaClosure)).trans
    subset_union_right

/-- The empty subset of a topological space is $e$-open. -/
theorem isEOpen_empty : IsEOpen (∅ : Set X) :=
  isOpen_empty.isEOpen

/-- The whole space `Set.univ` is $e$-open. -/
theorem isEOpen_univ : IsEOpen (Set.univ : Set X) :=
  isOpen_univ.isEOpen

/-- An arbitrary union of $e$-open subsets is $e$-open. -/
theorem IsEOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsEOpen s) :
    IsEOpen (⋃₀ S) :=
  isEOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isEOpen_iff.mp (hS s hs)).trans <| union_subset_union
      (closure_mono (deltaInterior_mono (subset_sUnion_of_mem hs)))
      (interior_mono (deltaClosure_mono (subset_sUnion_of_mem hs)))

/-- An indexed union of $e$-open subsets is $e$-open. -/
theorem IsEOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsEOpen (s i)) :
    IsEOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsEOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $e$-open subsets is $e$-open. -/
theorem IsEOpen.union {s t : Set X} (hs : IsEOpen s) (ht : IsEOpen t) :
    IsEOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsEOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- Every $\alpha$-open subset is $e$-open. -/
theorem IsAlphaOpen.isEOpen {s : Set X} (hs : IsAlphaOpen s) : IsEOpen s := by
  refine hs.trans ((interior_mono (closure_mono interior_subset)).trans ?_)
  exact (interior_mono closure_subset_deltaClosure).trans subset_union_right

/-- Every feebly open subset is $e$-open. -/
theorem IsFeeblyOpen.isEOpen {s : Set X} (hs : IsFeeblyOpen s) : IsEOpen s := by
  obtain ⟨U, hUo, hUs, hsU⟩ := hs
  rw [semiClosure_eq_union_interior_closure] at hsU
  have hU_sub : U ∪ interior (closure U) ⊆ interior (closure U) :=
    union_subset hUo.subset_interior_closure Subset.rfl
  refine (hsU.trans hU_sub).trans ?_
  exact (interior_mono ((closure_mono hUs).trans closure_subset_deltaClosure)).trans
    subset_union_right

/-- A subset $s \subseteq X$ is **$e$-closed** if $s^c$ is $e$-open. -/
def IsEClosed (s : Set X) : Prop :=
  IsEOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsEClosed`. -/
lemma isEClosed_def (s : Set X) : IsEClosed s = IsEOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsEClosed`. -/
@[simp, grind =]
lemma isEClosed_iff {s : Set X} : IsEClosed s ↔ IsEOpen sᶜ :=
  Iff.rfl

/-- Every closed subset of a topological space is $e$-closed. -/
theorem _root_.IsClosed.isEClosed {s : Set X} (hs : IsClosed s) : IsEClosed s :=
  isEClosed_iff.mpr hs.isOpen_compl.isEOpen

/-- The empty subset of a topological space is $e$-closed. -/
theorem isEClosed_empty : IsEClosed (∅ : Set X) :=
  isClosed_empty.isEClosed

/-- The whole space `Set.univ` is $e$-closed. -/
theorem isEClosed_univ : IsEClosed (Set.univ : Set X) :=
  isClosed_univ.isEClosed

/-- An arbitrary intersection of $e$-closed subsets is $e$-closed. -/
theorem IsEClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsEClosed s) :
    IsEClosed (⋂₀ S) := by
  rw [isEClosed_iff, compl_sInter]
  exact IsEOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isEClosed_iff.mp (hS s hsS)

/-- An indexed intersection of $e$-closed subsets is $e$-closed. -/
theorem IsEClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsEClosed (s i)) :
    IsEClosed (⋂ i, s i) := by
  rw [isEClosed_iff, compl_iInter]
  exact IsEOpen.iUnion fun i ↦ isEClosed_iff.mp (hs i)

/-- The intersection of two $e$-closed subsets is $e$-closed. -/
theorem IsEClosed.inter {s t : Set X} (hs : IsEClosed s) (ht : IsEClosed t) :
    IsEClosed (s ∩ t) := by
  rw [isEClosed_iff, compl_inter]
  exact (isEClosed_iff.mp hs).union (isEClosed_iff.mp ht)

/-- Every $\alpha$-closed subset is $e$-closed. -/
theorem IsAlphaClosed.isEClosed {s : Set X} (hs : IsAlphaClosed s) : IsEClosed s :=
  (isAlphaClosed_iff.mp hs).isEOpen

/-- Every feebly closed subset is $e$-closed. -/
theorem IsFeeblyClosed.isEClosed {s : Set X} (hs : IsFeeblyClosed s) : IsEClosed s :=
  (isFeeblyClosed_iff.mp hs).isEOpen

/-- The **$e$-closure** $e\text{-}\mathrm{cl}(A)$ of $A \subseteq X$ is the smallest $e$-closed
subset containing $A$. -/
def eClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsEClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.eClosure`. -/
lemma eClosure_def (A : Set X) :
    eClosure A = ⋂₀ {F : Set X | IsEClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $e$-closure. -/
theorem subset_eClosure {A : Set X} : A ⊆ eClosure A :=
  subset_sInter fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $e\text{-}\mathrm{cl}(A)$ is $e$-closed. -/
theorem isEClosed_eClosure {A : Set X} : IsEClosed (eClosure A) :=
  IsEClosed.sInter fun _ hF ↦ hF.1

/-- $e\text{-}\mathrm{cl}(A)$ is the smallest $e$-closed subset containing $A$. -/
theorem eClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsEClosed F) :
    eClosure A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩

/-- Monotonicity of `TopologicalSpace.eClosure`. -/
@[mono, gcongr]
theorem eClosure_mono {A B : Set X} (h : A ⊆ B) : eClosure A ⊆ eClosure B :=
  eClosure_minimal (h.trans subset_eClosure) isEClosed_eClosure

/-- If $A \subseteq X$ is $e$-closed, then $e\text{-}\mathrm{cl}(A) = A$. -/
theorem IsEClosed.eClosure_eq {A : Set X} (hA : IsEClosed A) : eClosure A = A :=
  Subset.antisymm (eClosure_minimal Subset.rfl hA) subset_eClosure

/-- A subset $A \subseteq X$ equals $e\text{-}\mathrm{cl}(A)$ if and only if $A$ is $e$-closed. -/
theorem eClosure_eq_self_iff {A : Set X} : eClosure A = A ↔ IsEClosed A :=
  ⟨fun h ↦ h ▸ isEClosed_eClosure, IsEClosed.eClosure_eq⟩

/-- The **$e$-interior** $e\text{-}\mathrm{int}(A)$ of $A \subseteq X$ is the largest $e$-open
subset contained in $A$. -/
def eInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsEOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.eInterior`. -/
lemma eInterior_def (A : Set X) :
    eInterior A = ⋃₀ {U : Set X | IsEOpen U ∧ U ⊆ A} :=
  rfl

/-- $e\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem eInterior_subset {A : Set X} : eInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $e\text{-}\mathrm{int}(A)$ is $e$-open. -/
theorem isEOpen_eInterior {A : Set X} : IsEOpen (eInterior A) :=
  IsEOpen.sUnion fun _ hU ↦ hU.1

/-- $e\text{-}\mathrm{int}(A)$ is the largest $e$-open subset contained in $A$. -/
theorem eInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsEOpen U) :
    U ⊆ eInterior A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩

end EOpen

section AOpen

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is **$a$-open** (Ekici 2008) if
$s \subseteq \mathrm{int}(\overline{\delta\text{-}\mathrm{int}(s)})$. -/
def IsAOpen (s : Set X) : Prop :=
  s ⊆ interior (closure (deltaInterior s))

/-- Explicit equational unfolding of `TopologicalSpace.IsAOpen`. -/
lemma isAOpen_def (s : Set X) :
    IsAOpen s = (s ⊆ interior (closure (deltaInterior s))) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsAOpen`. -/
@[simp, grind =]
lemma isAOpen_iff {s : Set X} :
    IsAOpen s ↔ s ⊆ interior (closure (deltaInterior s)) :=
  Iff.rfl

/-- Every $\delta$-open subset of a topological space is $a$-open. -/
theorem IsDeltaOpen.isAOpen {s : Set X} (hs : IsDeltaOpen s) : IsAOpen s := by
  rw [isAOpen_iff, hs.deltaInterior_eq]
  exact hs.isOpen.subset_interior_closure

/-- Every $a$-open subset is $\alpha$-open. -/
theorem IsAOpen.isAlphaOpen {s : Set X} (hs : IsAOpen s) : IsAlphaOpen s :=
  hs.trans (interior_mono (closure_mono deltaInterior_subset_interior))

/-- Every $a$-open subset is semi-open. -/
theorem IsAOpen.isSemiOpen {s : Set X} (hs : IsAOpen s) : IsSemiOpen s :=
  hs.isAlphaOpen.isSemiOpen

/-- Every $a$-open subset is $b$-open. -/
theorem IsAOpen.isBOpen {s : Set X} (hs : IsAOpen s) : IsBOpen s :=
  hs.isSemiOpen.isBOpen

/-- Every $a$-open subset is $e$-open. -/
theorem IsAOpen.isEOpen {s : Set X} (hs : IsAOpen s) : IsEOpen s :=
  (hs.trans interior_subset).trans subset_union_left

/-- Every $a$-open subset is feebly open. -/
theorem IsAOpen.isFeeblyOpen {s : Set X} (hs : IsAOpen s) : IsFeeblyOpen s := by
  refine ⟨deltaInterior s, isOpen_deltaInterior, deltaInterior_subset, ?_⟩
  rw [semiClosure_eq_union_interior_closure]
  exact hs.trans subset_union_right

/-- The empty subset of a topological space is $a$-open. -/
theorem isAOpen_empty : IsAOpen (∅ : Set X) :=
  isDeltaOpen_empty.isAOpen

/-- The whole space `Set.univ` is $a$-open. -/
theorem isAOpen_univ : IsAOpen (Set.univ : Set X) :=
  isDeltaOpen_univ.isAOpen

/-- The intersection of two $a$-open subsets is $a$-open. -/
theorem IsAOpen.inter {A B : Set X} (hA : IsAOpen A) (hB : IsAOpen B) :
    IsAOpen (A ∩ B) := by
  rw [isAOpen_iff, deltaInterior_inter]
  refine (inter_subset_inter hA hB).trans
    (interior_maximal ?_ (isOpen_interior.inter isOpen_interior))
  have h1 : interior (closure (deltaInterior A)) ∩ interior (closure (deltaInterior B)) ⊆
      closure (interior (closure (deltaInterior A)) ∩ deltaInterior B) :=
    (inter_subset_inter_right _ interior_subset).trans isOpen_interior.inter_closure
  have h2 : interior (closure (deltaInterior A)) ∩ deltaInterior B ⊆
      closure (deltaInterior A ∩ deltaInterior B) := by
    rw [inter_comm]
    refine (inter_subset_inter_right _ interior_subset).trans ?_
    simpa only [inter_comm] using isOpen_deltaInterior.inter_closure
  exact h1.trans (closure_minimal h2 isClosed_closure)

/-- An arbitrary union of $a$-open subsets is $a$-open. -/
theorem IsAOpen.sUnion {S : Set (Set X)} (hS : ∀ s ∈ S, IsAOpen s) :
    IsAOpen (⋃₀ S) :=
  isAOpen_iff.mpr <| sUnion_subset fun s hs ↦
    (isAOpen_iff.mp (hS s hs)).trans
      (interior_mono (closure_mono (deltaInterior_mono (subset_sUnion_of_mem hs))))

/-- An indexed union of $a$-open subsets is $a$-open. -/
theorem IsAOpen.iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsAOpen (s i)) :
    IsAOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsAOpen.sUnion (forall_mem_range.2 hs)

/-- The union of two $a$-open subsets is $a$-open. -/
theorem IsAOpen.union {s t : Set X} (hs : IsAOpen s) (ht : IsAOpen t) :
    IsAOpen (s ∪ t) := by
  rw [union_eq_iUnion]
  exact IsAOpen.iUnion (Bool.forall_bool.2 ⟨ht, hs⟩)

/-- The intersection of an $a$-open set and an $e$-open set is $e$-open. -/
theorem IsAOpen.inter_isEOpen {A B : Set X} (hA : IsAOpen A) (hB : IsEOpen B) :
    IsEOpen (A ∩ B) := by
  rw [isEOpen_iff, deltaInterior_inter]
  have hAB : A ∩ B ⊆ (interior (closure (deltaInterior A)) ∩ closure (deltaInterior B)) ∪
      (interior (closure (deltaInterior A)) ∩ interior (deltaClosure B)) := by
    rw [← inter_union_distrib_left]
    exact inter_subset_inter hA hB
  refine hAB.trans (union_subset ?_ ?_)
  · have h1 : interior (closure (deltaInterior A)) ∩ closure (deltaInterior B) ⊆
        closure (interior (closure (deltaInterior A)) ∩ deltaInterior B) :=
      isOpen_interior.inter_closure
    have h2 : interior (closure (deltaInterior A)) ∩ deltaInterior B ⊆
        closure (deltaInterior A ∩ deltaInterior B) := by
      rw [inter_comm]
      refine (inter_subset_inter_right _ interior_subset).trans ?_
      simpa only [inter_comm] using isOpen_deltaInterior.inter_closure
    exact (h1.trans (closure_minimal h2 isClosed_closure)).trans subset_union_left
  · have h3 : interior (closure (deltaInterior A)) ∩ interior (deltaClosure B) ⊆
        interior (deltaClosure (A ∩ B)) := by
      refine interior_maximal ?_ (isOpen_interior.inter isOpen_interior)
      rintro x ⟨hxU, hxB⟩
      rw [mem_deltaClosure_iff_forall_isRegularOpen]
      intro V hV hxV
      have hopenW : IsOpen
          ((interior (closure (deltaInterior A)) ∩ interior (deltaClosure B)) ∩ V) :=
        (isOpen_interior.inter isOpen_interior).inter hV.isOpen
      have hxcl : x ∈ closure (deltaInterior A) := interior_subset hxU
      obtain ⟨u, ⟨⟨_, huB⟩, huV⟩, hudA⟩ :=
        mem_closure_iff.mp hxcl _ hopenW ⟨⟨hxU, hxB⟩, hxV⟩
      obtain ⟨R, hR, huR, hRdA⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hudA
      have huB' : u ∈ deltaClosure B := interior_subset huB
      obtain ⟨z, ⟨hzV, hzR⟩, hzB⟩ :=
        mem_deltaClosure_iff_forall_isRegularOpen.mp huB' (V ∩ R) (hV.inter hR) ⟨huV, huR⟩
      exact ⟨z, hzV, hRdA hzR, hzB⟩
    exact h3.trans subset_union_right

/-- A subset $s \subseteq X$ is **$a$-closed** if its complement $s^c$ is $a$-open. -/
def IsAClosed (s : Set X) : Prop :=
  IsAOpen sᶜ

/-- Explicit equational unfolding of `TopologicalSpace.IsAClosed`. -/
lemma isAClosed_def (s : Set X) : IsAClosed s = IsAOpen sᶜ :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsAClosed`. -/
@[simp, grind =]
lemma isAClosed_iff {s : Set X} : IsAClosed s ↔ IsAOpen sᶜ :=
  Iff.rfl

/-- A complement $s^c$ is $a$-open if and only if $s$ is $a$-closed. -/
theorem isAOpen_compl_iff {s : Set X} : IsAOpen sᶜ ↔ IsAClosed s :=
  Iff.rfl

/-- A complement $s^c$ is $a$-closed if and only if $s$ is $a$-open. -/
theorem isAClosed_compl_iff {s : Set X} : IsAClosed sᶜ ↔ IsAOpen s := by
  rw [isAClosed_iff, compl_compl]

/-- A subset $s \subseteq X$ is $a$-closed if and only if
$\overline{\mathrm{int}(\delta\text{-}\mathrm{cl}(s))} \subseteq s$. -/
theorem isAClosed_iff_closure_interior_deltaClosure_subset {s : Set X} :
    IsAClosed s ↔ closure (interior (deltaClosure s)) ⊆ s := by
  rw [isAClosed_iff, isAOpen_iff, deltaInterior_compl, closure_compl, interior_compl,
    compl_subset_compl]

/-- Every $\delta$-closed subset is $a$-closed. -/
theorem IsDeltaClosed.isAClosed {s : Set X} (hs : IsDeltaClosed s) : IsAClosed s :=
  (isDeltaClosed_iff.mp hs).isAOpen

/-- Every $a$-closed subset is $\alpha$-closed. -/
theorem IsAClosed.isAlphaClosed {s : Set X} (hs : IsAClosed s) : IsAlphaClosed s :=
  (isAClosed_iff.mp hs).isAlphaOpen

/-- Every $a$-closed subset is semi-closed. -/
theorem IsAClosed.isSemiClosed {s : Set X} (hs : IsAClosed s) : IsSemiClosed s :=
  (isAClosed_iff.mp hs).isSemiOpen

/-- Every $a$-closed subset is $b$-closed. -/
theorem IsAClosed.isBClosed {s : Set X} (hs : IsAClosed s) : IsBClosed s :=
  (isAClosed_iff.mp hs).isBOpen

/-- Every $a$-closed subset is $e$-closed. -/
theorem IsAClosed.isEClosed {s : Set X} (hs : IsAClosed s) : IsEClosed s :=
  (isAClosed_iff.mp hs).isEOpen

/-- Every $a$-closed subset is feebly closed. -/
theorem IsAClosed.isFeeblyClosed {s : Set X} (hs : IsAClosed s) : IsFeeblyClosed s :=
  (isAClosed_iff.mp hs).isFeeblyOpen

/-- The empty subset of a topological space is $a$-closed. -/
theorem isAClosed_empty : IsAClosed (∅ : Set X) :=
  isDeltaClosed_empty.isAClosed

/-- The whole space `Set.univ` is $a$-closed. -/
theorem isAClosed_univ : IsAClosed (Set.univ : Set X) :=
  isDeltaClosed_univ.isAClosed

/-- The union of two $a$-closed subsets is $a$-closed. -/
theorem IsAClosed.union {s t : Set X} (hs : IsAClosed s) (ht : IsAClosed t) :
    IsAClosed (s ∪ t) := by
  rw [isAClosed_iff, compl_union]
  exact (isAClosed_iff.mp hs).inter (isAClosed_iff.mp ht)

/-- An arbitrary intersection of $a$-closed subsets is $a$-closed. -/
theorem IsAClosed.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsAClosed s) :
    IsAClosed (⋂₀ S) := by
  rw [isAClosed_iff, compl_sInter]
  exact IsAOpen.sUnion fun _ ⟨s, hsS, hEq⟩ ↦ hEq ▸ isAClosed_iff.mp (hS s hsS)

/-- An indexed intersection of $a$-closed subsets is $a$-closed. -/
theorem IsAClosed.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsAClosed (s i)) :
    IsAClosed (⋂ i, s i) := by
  rw [isAClosed_iff, compl_iInter]
  exact IsAOpen.iUnion fun i ↦ isAClosed_iff.mp (hs i)

/-- The intersection of two $a$-closed subsets is $a$-closed. -/
theorem IsAClosed.inter {s t : Set X} (hs : IsAClosed s) (ht : IsAClosed t) :
    IsAClosed (s ∩ t) := by
  rw [isAClosed_iff, compl_inter]
  exact (isAClosed_iff.mp hs).union (isAClosed_iff.mp ht)

/-- The union of an $a$-closed set and an $e$-closed set is $e$-closed. -/
theorem IsAClosed.union_isEClosed {A B : Set X} (hA : IsAClosed A) (hB : IsEClosed B) :
    IsEClosed (A ∪ B) := by
  rw [isEClosed_iff, compl_union]
  exact (isAClosed_iff.mp hA).inter_isEOpen (isEClosed_iff.mp hB)

/-- The intersection of an $a$-closed set and an $e$-closed set is $e$-closed. -/
theorem IsAClosed.inter_isEClosed {A B : Set X} (hA : IsAClosed A) (hB : IsEClosed B) :
    IsEClosed (A ∩ B) := by
  rw [isEClosed_iff, compl_inter]
  exact (isAClosed_iff.mp hA).isEOpen.union (isEClosed_iff.mp hB)

/-- The **$a$-closure** $a\text{-}\mathrm{cl}(A)$ of $A \subseteq X$ is the smallest $a$-closed
subset containing $A$. -/
def aClosure (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsAClosed F ∧ A ⊆ F}

/-- Explicit equational unfolding of `TopologicalSpace.aClosure`. -/
lemma aClosure_def (A : Set X) :
    aClosure A = ⋂₀ {F : Set X | IsAClosed F ∧ A ⊆ F} :=
  rfl

/-- Every subset $A \subseteq X$ is contained in its $a$-closure. -/
theorem subset_aClosure {A : Set X} : A ⊆ aClosure A :=
  subset_sInter fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $a\text{-}\mathrm{cl}(A)$ is $a$-closed. -/
theorem isAClosed_aClosure {A : Set X} : IsAClosed (aClosure A) :=
  IsAClosed.sInter fun _ hF ↦ hF.1

/-- $a\text{-}\mathrm{cl}(A)$ is the smallest $a$-closed subset containing $A$. -/
theorem aClosure_minimal {A F : Set X} (hAF : A ⊆ F) (hF : IsAClosed F) :
    aClosure A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩

/-- Monotonicity of `TopologicalSpace.aClosure`. -/
@[mono, gcongr]
theorem aClosure_mono {A B : Set X} (h : A ⊆ B) : aClosure A ⊆ aClosure B :=
  aClosure_minimal (h.trans subset_aClosure) isAClosed_aClosure

/-- If $A \subseteq X$ is $a$-closed, then $a\text{-}\mathrm{cl}(A) = A$. -/
theorem IsAClosed.aClosure_eq {A : Set X} (hA : IsAClosed A) : aClosure A = A :=
  Subset.antisymm (aClosure_minimal Subset.rfl hA) subset_aClosure

/-- A subset $A \subseteq X$ equals $a\text{-}\mathrm{cl}(A)$ if and only if $A$ is $a$-closed. -/
theorem aClosure_eq_self_iff {A : Set X} : aClosure A = A ↔ IsAClosed A :=
  ⟨fun h ↦ h ▸ isAClosed_aClosure, IsAClosed.aClosure_eq⟩

/-- Idempotence of $a$-closure:
$a\text{-}\mathrm{cl}(a\text{-}\mathrm{cl}(A)) = a\text{-}\mathrm{cl}(A)$. -/
theorem aClosure_idem {A : Set X} : aClosure (aClosure A) = aClosure A :=
  isAClosed_aClosure.aClosure_eq

/-- Groundedness of $a$-closure: $a\text{-}\mathrm{cl}(\emptyset) = \emptyset$. -/
@[simp, grind =]
theorem aClosure_empty : aClosure (∅ : Set X) = ∅ :=
  isAClosed_empty.aClosure_eq

/-- Preservation of `Set.univ` under $a$-closure: $a\text{-}\mathrm{cl}(X) = X$. -/
@[simp, grind =]
theorem aClosure_univ : aClosure (Set.univ : Set X) = Set.univ :=
  isAClosed_univ.aClosure_eq

/-- Binary union additivity of $a$-closure:
$a\text{-}\mathrm{cl}(A \cup B) = a\text{-}\mathrm{cl}(A) \cup a\text{-}\mathrm{cl}(B)$. -/
theorem aClosure_union {A B : Set X} :
    aClosure (A ∪ B) = aClosure A ∪ aClosure B :=
  Subset.antisymm
    (aClosure_minimal
      (union_subset (subset_aClosure.trans subset_union_left)
        (subset_aClosure.trans subset_union_right))
      (isAClosed_aClosure.union isAClosed_aClosure))
    (union_subset (aClosure_mono subset_union_left) (aClosure_mono subset_union_right))

/-- For every subset $A \subseteq X$,
$e\text{-}\mathrm{cl}(A) \subseteq a\text{-}\mathrm{cl}(A)$. -/
theorem eClosure_subset_aClosure {A : Set X} : eClosure A ⊆ aClosure A :=
  eClosure_minimal subset_aClosure isAClosed_aClosure.isEClosed

/-- The **$a$-interior** $a\text{-}\mathrm{int}(A)$ of $A \subseteq X$ is the largest $a$-open
subset contained in $A$. -/
def aInterior (A : Set X) : Set X :=
  ⋃₀ {U : Set X | IsAOpen U ∧ U ⊆ A}

/-- Explicit equational unfolding of `TopologicalSpace.aInterior`. -/
lemma aInterior_def (A : Set X) :
    aInterior A = ⋃₀ {U : Set X | IsAOpen U ∧ U ⊆ A} :=
  rfl

/-- $a\text{-}\mathrm{int}(A)$ is contained in $A$. -/
theorem aInterior_subset {A : Set X} : aInterior A ⊆ A :=
  sUnion_subset fun _ ↦ And.right

/-- For every subset $A \subseteq X$, $a\text{-}\mathrm{int}(A)$ is $a$-open. -/
theorem isAOpen_aInterior {A : Set X} : IsAOpen (aInterior A) :=
  IsAOpen.sUnion fun _ hU ↦ hU.1

/-- $a\text{-}\mathrm{int}(A)$ is the largest $a$-open subset contained in $A$. -/
theorem aInterior_maximal {U A : Set X} (hUA : U ⊆ A) (hU : IsAOpen U) :
    U ⊆ aInterior A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩

/-- Monotonicity of `TopologicalSpace.aInterior`. -/
@[mono, gcongr]
theorem aInterior_mono {A B : Set X} (h : A ⊆ B) : aInterior A ⊆ aInterior B :=
  aInterior_maximal (aInterior_subset.trans h) isAOpen_aInterior

/-- If $A \subseteq X$ is $a$-open, then $a\text{-}\mathrm{int}(A) = A$. -/
theorem IsAOpen.aInterior_eq {A : Set X} (hA : IsAOpen A) : aInterior A = A :=
  Subset.antisymm aInterior_subset (aInterior_maximal Subset.rfl hA)

/-- A subset $A \subseteq X$ equals $a\text{-}\mathrm{int}(A)$ if and only if $A$ is $a$-open. -/
theorem aInterior_eq_self_iff {A : Set X} : aInterior A = A ↔ IsAOpen A :=
  ⟨fun h ↦ h ▸ isAOpen_aInterior, IsAOpen.aInterior_eq⟩

/-- Idempotence of $a$-interior:
$a\text{-}\mathrm{int}(a\text{-}\mathrm{int}(A)) = a\text{-}\mathrm{int}(A)$. -/
theorem aInterior_idem {A : Set X} : aInterior (aInterior A) = aInterior A :=
  isAOpen_aInterior.aInterior_eq

/-- Groundedness of $a$-interior: $a\text{-}\mathrm{int}(\emptyset) = \emptyset$. -/
@[simp, grind =]
theorem aInterior_empty : aInterior (∅ : Set X) = ∅ :=
  isAOpen_empty.aInterior_eq

/-- Preservation of `Set.univ` under $a$-interior: $a\text{-}\mathrm{int}(X) = X$. -/
@[simp, grind =]
theorem aInterior_univ : aInterior (Set.univ : Set X) = Set.univ :=
  isAOpen_univ.aInterior_eq

/-- Binary intersection preservation for $a$-interior:
$a\text{-}\mathrm{int}(A \cap B) = a\text{-}\mathrm{int}(A) \cap a\text{-}\mathrm{int}(B)$. -/
theorem aInterior_inter {A B : Set X} :
    aInterior (A ∩ B) = aInterior A ∩ aInterior B :=
  Subset.antisymm
    (subset_inter (aInterior_mono inter_subset_left) (aInterior_mono inter_subset_right))
    (aInterior_maximal (inter_subset_inter aInterior_subset aInterior_subset)
      (isAOpen_aInterior.inter isAOpen_aInterior))

/-- Complement duality: $(a\text{-}\mathrm{int}(A))^c = a\text{-}\mathrm{cl}(A^c)$. -/
theorem compl_aInterior {A : Set X} : (aInterior A)ᶜ = aClosure Aᶜ := by
  rw [aInterior_def, aClosure_def, compl_sUnion]
  congr 1
  ext F
  constructor
  · rintro ⟨U, ⟨hU, hUA⟩, rfl⟩
    exact ⟨isAOpen_compl_iff.mp (by simpa only [compl_compl] using hU), compl_subset_compl.mpr hUA⟩
  · rintro ⟨hF, hAF⟩
    refine ⟨Fᶜ, ⟨isAClosed_iff.mp hF, ?_⟩, compl_compl F⟩
    simpa only [compl_compl] using compl_subset_compl.mpr hAF

/-- Complement duality: $(a\text{-}\mathrm{cl}(A))^c = a\text{-}\mathrm{int}(A^c)$. -/
theorem compl_aClosure {A : Set X} : (aClosure A)ᶜ = aInterior Aᶜ := by
  have h := congrArg compl (compl_aInterior (A := Aᶜ))
  simpa only [compl_compl] using h.symm

/-- Complement duality: $a\text{-}\mathrm{int}(A^c) = (a\text{-}\mathrm{cl}(A))^c$. -/
theorem aInterior_compl {A : Set X} : aInterior Aᶜ = (aClosure A)ᶜ :=
  compl_aClosure.symm

/-- Complement duality: $a\text{-}\mathrm{cl}(A^c) = (a\text{-}\mathrm{int}(A))^c$. -/
theorem aClosure_compl {A : Set X} : aClosure Aᶜ = (aInterior A)ᶜ :=
  compl_aInterior.symm

section ProductAndSemiregular

variable {Y : Type*} [TopologicalSpace Y]

/-- The product of $\delta$-interiors is contained in the $\delta$-interior of the product. -/
theorem deltaInterior_prod_deltaInterior_subset {A : Set X} {B : Set Y} :
    deltaInterior A ×ˢ deltaInterior B ⊆ deltaInterior (A ×ˢ B) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨U, hU, hxU, hUA⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hx
  obtain ⟨V, hV, hyV, hVB⟩ := mem_deltaInterior_iff_exists_isRegularOpen.mp hy
  exact mem_deltaInterior_iff_exists_isRegularOpen.mpr
    ⟨U ×ˢ V, hU.prod hV, ⟨hxU, hyV⟩, Set.prod_mono hUA hVB⟩

/-- The product of two $a$-open sets is $a$-open in the product space. -/
theorem IsAOpen.prod {A : Set X} {B : Set Y} (hA : IsAOpen A) (hB : IsAOpen B) :
    IsAOpen (A ×ˢ B) := by
  rw [isAOpen_iff]
  calc A ×ˢ B
      ⊆ interior (closure (deltaInterior A)) ×ˢ interior (closure (deltaInterior B)) :=
        Set.prod_mono hA hB
    _ = interior (closure (deltaInterior A ×ˢ deltaInterior B)) := by
        rw [← interior_prod_eq, ← closure_prod_eq]
    _ ⊆ interior (closure (deltaInterior (A ×ˢ B))) :=
        interior_mono (closure_mono deltaInterior_prod_deltaInterior_subset)

/-- The product of two $a$-closed sets is $a$-closed in the product space. -/
theorem IsAClosed.prod {A : Set X} {B : Set Y} (hA : IsAClosed A) (hB : IsAClosed B) :
    IsAClosed (A ×ˢ B) := by
  rw [isAClosed_iff, compl_prod_eq_union]
  exact ((isAClosed_iff.mp hA).prod isAOpen_univ).union
    (isAOpen_univ.prod (isAClosed_iff.mp hB))

/-- In a semiregular space, $a$-openness coincides with $\alpha$-openness. -/
theorem IsSemiregularSpace.isAOpen_iff_isAlphaOpen [IsSemiregularSpace X] {s : Set X} :
    IsAOpen s ↔ IsAlphaOpen s := by
  rw [isAOpen_iff, isAlphaOpen_iff, IsSemiregularSpace.deltaInterior_eq_interior]

/-- In a semiregular space, $a$-closedness coincides with $\alpha$-closedness. -/
theorem IsSemiregularSpace.isAClosed_iff_isAlphaClosed [IsSemiregularSpace X] {s : Set X} :
    IsAClosed s ↔ IsAlphaClosed s := by
  rw [isAClosed_iff, isAlphaClosed_iff, IsSemiregularSpace.isAOpen_iff_isAlphaOpen]

/-- In a semiregular space, $a\text{-}\mathrm{cl}(A) \subseteq \overline{A}$ for every subset
$A \subseteq X$. -/
theorem IsSemiregularSpace.aClosure_subset_closure [IsSemiregularSpace X] {A : Set X} :
    aClosure A ⊆ closure A :=
  aClosure_minimal subset_closure (IsSemiregularSpace.isDeltaClosed_iff_isClosed.mpr
    isClosed_closure).isAClosed

end ProductAndSemiregular

end AOpen

end TopologicalSpace
