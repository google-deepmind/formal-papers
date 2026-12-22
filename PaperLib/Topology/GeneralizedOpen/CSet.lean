module

public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Basic.Real.Basic

/-!
# $\alpha^*$-Sets and $C$-Sets in Topological Spaces

This module develops Hatir–Noiri–Yüksel's $\alpha^*$-sets and $C$-sets (1996) in an arbitrary
topological space $X$:

1. **$\alpha^*$-sets (`TopologicalSpace.IsAlphaStarSet`)**: subsets $s \subseteq X$ satisfying
   $\mathrm{int}(\overline{\mathrm{int}(s)}) = \mathrm{int}(s)$, equivalently subsets whose
   topological interior is regular open (`isAlphaStarSet_iff_isRegularOpen_interior`), including
   closed sets, regular open sets, and subsets with empty interior.
2. **$C$-sets (`TopologicalSpace.IsCSet`)**: subsets $s \subseteq X$ expressible as $s = U \cap V$
   with $U$ open and $V$ an $\alpha^*$-set, including open sets, closed sets, $\alpha^*$-sets,
   arbitrary singletons `{x}` in any topological space (`isCSet_singleton`), and stability under
   intersection with open sets (`IsCSet.inter_isOpen`).
3. **Example on $\mathbb{R}$**: `{0}` is a $C$-set (`isCSet_singleton_zero_real`).

## Main declarations

- `TopologicalSpace.IsAlphaStarSet`, `TopologicalSpace.isAlphaStarSet_def`,
  `TopologicalSpace.isAlphaStarSet_iff`,
  `TopologicalSpace.isAlphaStarSet_iff_isRegularOpen_interior`: $\alpha^*$-sets and their
  regular-open interior characterization.
- `IsClosed.isAlphaStarSet`, `TopologicalSpace.IsRegularOpen.isAlphaStarSet`,
  `TopologicalSpace.isAlphaStarSet_of_interior_eq_empty`, `TopologicalSpace.isAlphaStarSet_univ`,
  `TopologicalSpace.isAlphaStarSet_empty`: canonical classes of $\alpha^*$-sets.
- `TopologicalSpace.IsCSet`, `TopologicalSpace.isCSet_def`, `TopologicalSpace.isCSet_iff`,
  `IsOpen.isCSet`, `TopologicalSpace.IsAlphaStarSet.isCSet`, `IsClosed.isCSet`,
  `TopologicalSpace.isCSet_singleton`, `TopologicalSpace.IsCSet.inter_isOpen`: $C$-sets and their
  singleton and open-intersection calculus.
- `TopologicalSpace.isCSet_singleton_zero_real`: concrete example on Euclidean $\mathbb{R}$.

## References

* Neeraj Kumar Tomar, M. C. Sharma, Amit Ujlayan, *H*-Normal Spaces and Some Related Functions*,
  arXiv:2506.16075 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Set

section AlphaStarAndCSet

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s \subseteq X$ of a topological space is an **$\alpha^*$-set**
(Hatir–Noiri–Yüksel 1996) if $\mathrm{int}(\overline{\mathrm{int}(s)}) = \mathrm{int}(s)$. -/
@[expose]
def IsAlphaStarSet (s : Set X) : Prop :=
  interior (closure (interior s)) = interior s

/-- Explicit equational unfolding of `TopologicalSpace.IsAlphaStarSet`. -/
lemma isAlphaStarSet_def (s : Set X) :
    IsAlphaStarSet s = (interior (closure (interior s)) = interior s) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsAlphaStarSet`. -/
@[simp, grind =]
lemma isAlphaStarSet_iff {s : Set X} :
    IsAlphaStarSet s ↔ interior (closure (interior s)) = interior s :=
  Iff.rfl

/-- A subset $s \subseteq X$ is an $\alpha^*$-set if and only if $\mathrm{int}(s)$ is regular
open. -/
theorem isAlphaStarSet_iff_isRegularOpen_interior {s : Set X} :
    IsAlphaStarSet s ↔ IsRegularOpen (interior s) := by
  rw [isAlphaStarSet_iff, isRegularOpen_iff]

/-- Every closed subset of a topological space is an $\alpha^*$-set. -/
theorem _root_.IsClosed.isAlphaStarSet {s : Set X} (hs : IsClosed s) : IsAlphaStarSet s :=
  isAlphaStarSet_iff.mpr <|
    (interior_mono hs.closure_interior_subset).antisymm isOpen_interior.subset_interior_closure

/-- The whole space `Set.univ` is an $\alpha^*$-set. -/
theorem isAlphaStarSet_univ : IsAlphaStarSet (Set.univ : Set X) :=
  isClosed_univ.isAlphaStarSet

/-- The empty subset of a topological space is an $\alpha^*$-set. -/
theorem isAlphaStarSet_empty : IsAlphaStarSet (∅ : Set X) :=
  isClosed_empty.isAlphaStarSet

/-- Any subset $s \subseteq X$ with empty interior is an $\alpha^*$-set. -/
theorem isAlphaStarSet_of_interior_eq_empty {s : Set X} (hs : interior s = ∅) :
    IsAlphaStarSet s := by
  rw [isAlphaStarSet_iff, hs, closure_empty, interior_empty]

/-- Every regular open subset of a topological space is an $\alpha^*$-set. -/
theorem IsRegularOpen.isAlphaStarSet {s : Set X} (hs : IsRegularOpen s) : IsAlphaStarSet s :=
  isAlphaStarSet_iff_isRegularOpen_interior.mpr (by rwa [hs.isOpen.interior_eq])

/-- A subset $s \subseteq X$ of a topological space is a **$C$-set** (Hatir–Noiri–Yüksel 1996) if
$s = U \cap V$ for some open set $U$ and some $\alpha^*$-set $V$. -/
@[expose]
def IsCSet (s : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsAlphaStarSet V ∧ s = U ∩ V

/-- Explicit equational unfolding of `TopologicalSpace.IsCSet`. -/
lemma isCSet_def (s : Set X) :
    IsCSet s = (∃ U V : Set X, IsOpen U ∧ IsAlphaStarSet V ∧ s = U ∩ V) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsCSet`. -/
lemma isCSet_iff {s : Set X} :
    IsCSet s ↔ ∃ U V : Set X, IsOpen U ∧ IsAlphaStarSet V ∧ s = U ∩ V :=
  Iff.rfl

/-- Every open subset of a topological space is a $C$-set. -/
theorem _root_.IsOpen.isCSet {s : Set X} (hs : IsOpen s) : IsCSet s :=
  ⟨s, Set.univ, hs, isAlphaStarSet_univ, (inter_univ s).symm⟩

/-- Every $\alpha^*$-set in a topological space is a $C$-set. -/
theorem IsAlphaStarSet.isCSet {s : Set X} (hs : IsAlphaStarSet s) : IsCSet s :=
  ⟨Set.univ, s, isOpen_univ, hs, (univ_inter s).symm⟩

/-- Every closed subset of a topological space is a $C$-set. -/
theorem _root_.IsClosed.isCSet {s : Set X} (hs : IsClosed s) : IsCSet s :=
  hs.isAlphaStarSet.isCSet

/-- Every singleton `{x}` in an arbitrary topological space is a $C$-set. -/
theorem isCSet_singleton (x : X) : IsCSet ({x} : Set X) := by
  rcases eq_empty_or_nonempty (interior ({x} : Set X)) with h | ⟨y, hy⟩
  · exact (isAlphaStarSet_of_interior_eq_empty h).isCSet
  · have hyx : y = x := interior_subset hy
    subst hyx
    have hopen : IsOpen ({y} : Set X) :=
      interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (singleton_subset_iff.mpr hy))
    exact hopen.isCSet

/-- The intersection of a $C$-set with an open set is a $C$-set. -/
theorem IsCSet.inter_isOpen {s U : Set X} (hs : IsCSet s) (hU : IsOpen U) :
    IsCSet (s ∩ U) := by
  obtain ⟨U₀, V, hU₀, hV, rfl⟩ := isCSet_iff.mp hs
  exact ⟨U₀ ∩ U, V, hU₀.inter hU, hV, inter_right_comm U₀ V U⟩

end AlphaStarAndCSet

section Examples

/-- On Euclidean $\mathbb{R}$, the singleton `{0}` is a $C$-set. -/
theorem isCSet_singleton_zero_real : IsCSet ({0} : Set ℝ) :=
  isCSet_singleton 0

end Examples

end TopologicalSpace
