module

public import PaperLib.Topology.Compactness.LimitPointCompact
public import PaperLib.Topology.Separation.PSpace

/-!
# Ultraconnected Spaces and Hyperconnected Local Connectedness

This module develops the general topological theory of *pre-ultraconnected* and *ultraconnected*
subsets and spaces (`IsPreultraconnected`, `IsUltraconnected`, `PreultraconnectedSpace`,
`UltraconnectedSpace`), dual to Mathlib's `IsPreirreducible`, `IsIrreducible`,
`PreirreducibleSpace`, and `IrreducibleSpace`, together with the companion hyperconnected local
connectedness theorem and canonical independence witnesses.

A subset $s \subseteq X$ is *pre-ultraconnected* if for all closed subsets $F, G \subseteq X$
whose intersections with $s$ are nonempty, the intersection $s \cap (F \cap G)$ is nonempty, and
*ultraconnected* if it is nonempty and pre-ultraconnected. A space $X$ is *pre-ultraconnected* if
no two nonempty closed subsets of $X$ are disjoint, and *ultraconnected* if it is nonempty and
pre-ultraconnected.

We establish equivalent characterizations (disjoint closed sets, binary open covers, intersecting
singleton closures, finite families of nonempty closed sets, and focal points), permanence under
continuous images, continuous surjections, homeomorphisms, closed subsets/subspaces, subsingletons,
and indiscrete topologies, constancy of continuous maps into $T_1$ spaces and $T_1$ subsingleton
collapse, the Steen--Seebach implication hierarchy (normality, limit point compactness,
pseudocompactness, preconnectedness, path-connectedness, and connectedness), local connectedness of
preirreducible (hyperconnected) spaces, and independence witnesses separating ultraconnectedness
and hyperconnectedness (`TopologicalSpace.ExcludedPointFin3` and `CofiniteTopology ℕ`).

## Main declarations

- `IsPreultraconnected`, `IsUltraconnected`, `PreultraconnectedSpace`, `UltraconnectedSpace`:
  set-level predicates and space-level typeclasses, with `@[simp]` / `@[grind =]` / `_def` / `_iff`
  APIs, continuous-image permanence, closed-subset permanence, and subspace equivalences.
- `preultraconnectedSpace_iff_forall_nonempty_inter`,
  `preultraconnectedSpace_iff_disjoint_isClosed`, `preultraconnectedSpace_iff_isOpen_union`,
  `preultraconnectedSpace_iff_closure_singleton_inter_forall`,
  `preultraconnectedSpace_iff_closure_singleton_inter`,
  `isUltraconnected_iff_sInter_isClosed`, `ultraconnectedSpace_iff_sInter_isClosed`,
  `UltraconnectedSpace.of_exists_forall_isOpen_eq_univ`,
  `UltraconnectedSpace.of_forall_mem_isClosed`: equivalent characterizations and focal-point
  constructors.
- `PreultraconnectedSpace.of_continuous_surjective`,
  `UltraconnectedSpace.of_continuous_surjective`, `Homeomorph.preultraconnectedSpace_iff`,
  `Homeomorph.ultraconnectedSpace_iff`, `IsClosed.preultraconnectedSpace`,
  `IsClosed.ultraconnectedSpace`, `PreultraconnectedSpace.eq_of_continuous_t1Space`,
  `PreultraconnectedSpace.subsingleton_of_t1Space`,
  `not_preultraconnectedSpace_of_nontrivial_t1Space`: permanence properties and $T_1$ constancy.
- `PreultraconnectedSpace.normalSpace`, `PreultraconnectedSpace.limitPointCompactSpace`,
  `PreultraconnectedSpace.isPseudocompact`, `PreultraconnectedSpace.preconnectedSpace`,
  `UltraconnectedSpace.pathConnectedSpace`, `IsOpen.isPreirreducible_of_preirreducibleSpace`,
  `PreirreducibleSpace.locallyConnectedSpace`: Steen--Seebach implication instances and
  hyperconnected local connectedness.
- `TopologicalSpace.ExcludedPointFin3`,
  `TopologicalSpace.ExcludedPointFin3.instUltraconnectedSpace`,
  `TopologicalSpace.ExcludedPointFin3.not_preirreducibleSpace`,
  `TopologicalSpace.not_preultraconnectedSpace_cofinite_nat`: canonical independence witnesses.

## References

* Jhixon Macías, *The Macias topology on integral domains*, arXiv:2406.04623 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

/-! ### Set-level pre-ultraconnected and ultraconnected predicates -/

section SetPredicates

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- A subset $s$ of a topological space $X$ is *pre-ultraconnected* if for all closed subsets
$F, G \subseteq X$ satisfying $(s \cap F) \neq \emptyset$ and $(s \cap G) \neq \emptyset$, the
intersection $s \cap (F \cap G)$ is nonempty. -/
@[expose]
def IsPreultraconnected (s : Set X) : Prop :=
  ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → (s ∩ F).Nonempty → (s ∩ G).Nonempty →
    (s ∩ (F ∩ G)).Nonempty

/-- Explicit equational unfolding of `IsPreultraconnected`. -/
lemma isPreultraconnected_def (s : Set X) :
    IsPreultraconnected s =
      ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → (s ∩ F).Nonempty → (s ∩ G).Nonempty →
        (s ∩ (F ∩ G)).Nonempty :=
  rfl

/-- Equivalence characterization of `IsPreultraconnected`. -/
theorem isPreultraconnected_iff :
    IsPreultraconnected s ↔
      ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → (s ∩ F).Nonempty → (s ∩ G).Nonempty →
        (s ∩ (F ∩ G)).Nonempty :=
  Iff.rfl

/-- The empty set is pre-ultraconnected. -/
@[simp]
theorem isPreultraconnected_empty : IsPreultraconnected (∅ : Set X) :=
  fun _ _ _ _ ⟨_, hx, _⟩ _ ↦ hx.elim

/-- Every subsingleton subset of a topological space is pre-ultraconnected. -/
theorem Set.Subsingleton.isPreultraconnected (hs : s.Subsingleton) : IsPreultraconnected s :=
  fun _ _ _ _ ⟨_, hxs, hxF⟩ ⟨y, hys, hyG⟩ ↦ ⟨y, hys, hs hxs hys ▸ hxF, hyG⟩

/-- Every singleton subset of a topological space is pre-ultraconnected. -/
@[simp]
theorem isPreultraconnected_singleton {x : X} : IsPreultraconnected ({x} : Set X) :=
  subsingleton_singleton.isPreultraconnected

/-- A subset $s$ of a topological space $X$ is *ultraconnected* if it is nonempty and
pre-ultraconnected. -/
@[expose]
def IsUltraconnected (s : Set X) : Prop :=
  s.Nonempty ∧ IsPreultraconnected s

/-- Explicit equational unfolding of `IsUltraconnected`. -/
lemma isUltraconnected_def (s : Set X) :
    IsUltraconnected s = (s.Nonempty ∧ IsPreultraconnected s) := rfl

/-- Equivalence characterization of `IsUltraconnected`. -/
@[grind =]
theorem isUltraconnected_iff : IsUltraconnected s ↔ s.Nonempty ∧ IsPreultraconnected s := Iff.rfl

/-- Every ultraconnected subset is nonempty. -/
theorem IsUltraconnected.nonempty (h : IsUltraconnected s) : s.Nonempty := h.1

/-- Every ultraconnected subset is pre-ultraconnected. -/
theorem IsUltraconnected.isPreultraconnected (h : IsUltraconnected s) : IsPreultraconnected s :=
  h.2

/-- Every singleton subset of a topological space is ultraconnected. -/
@[simp]
theorem isUltraconnected_singleton {x : X} : IsUltraconnected ({x} : Set X) :=
  ⟨singleton_nonempty x, isPreultraconnected_singleton⟩

/-- The empty subset is not ultraconnected. -/
@[simp]
theorem not_isUltraconnected_empty : ¬ IsUltraconnected (∅ : Set X) :=
  fun h ↦ not_nonempty_empty h.nonempty

/-- The continuous image of a pre-ultraconnected subset is pre-ultraconnected. -/
theorem IsPreultraconnected.image (hs : IsPreultraconnected s) {f : X → Y}
    (hf : ContinuousOn f s) : IsPreultraconnected (f '' s) := by
  rintro F G hF hG ⟨_, ⟨x, hxs, rfl⟩, hfxF⟩ ⟨_, ⟨y, hys, rfl⟩, hfyG⟩
  rcases continuousOn_iff_isClosed.mp hf F hF with ⟨F', hF', hF'_eq⟩
  rcases continuousOn_iff_isClosed.mp hf G hG with ⟨G', hG', hG'_eq⟩
  have hxF' : x ∈ s ∩ F' := by
    rw [inter_comm, ← hF'_eq]
    exact ⟨hfxF, hxs⟩
  have hyG' : y ∈ s ∩ G' := by
    rw [inter_comm, ← hG'_eq]
    exact ⟨hfyG, hys⟩
  rcases hs hF' hG' ⟨x, hxF'⟩ ⟨y, hyG'⟩ with ⟨z, hzs, hzF', hzG'⟩
  have hzfF : f z ∈ F := ((Set.ext_iff.mp hF'_eq z).mpr ⟨hzF', hzs⟩).1
  have hzfG : f z ∈ G := ((Set.ext_iff.mp hG'_eq z).mpr ⟨hzG', hzs⟩).1
  exact ⟨f z, mem_image_of_mem f hzs, hzfF, hzfG⟩

/-- The continuous image of an ultraconnected subset is ultraconnected. -/
theorem IsUltraconnected.image (hs : IsUltraconnected s) {f : X → Y}
    (hf : ContinuousOn f s) : IsUltraconnected (f '' s) :=
  ⟨hs.nonempty.image f, hs.isPreultraconnected.image hf⟩

/-- Every closed subset contained in a pre-ultraconnected subset is pre-ultraconnected. -/
theorem IsClosed.isPreultraconnected_of_subset (ht : IsClosed t) (hs : IsPreultraconnected s)
    (hts : t ⊆ s) : IsPreultraconnected t := by
  intro F G hF hG ⟨x, hxt, hxF⟩ ⟨y, hyt, hyG⟩
  rcases hs (ht.inter hF) (ht.inter hG) ⟨x, hts hxt, hxt, hxF⟩ ⟨y, hts hyt, hyt, hyG⟩ with
    ⟨z, _, ⟨hzt, hzF⟩, _, hzG⟩
  exact ⟨z, hzt, hzF, hzG⟩

/-- A subset $s \subseteq X$ is ultraconnected if and only if for every finite family of closed
subsets of $X$ each intersecting $s$, the intersection of the family also intersects $s$. -/
theorem isUltraconnected_iff_sInter_isClosed :
    IsUltraconnected s ↔
      ∀ (ℱ : Finset (Set X)), (∀ F ∈ ℱ, IsClosed F) → (∀ F ∈ ℱ, (s ∩ F).Nonempty) →
        (s ∩ ⋂₀ (ℱ : Set (Set X))).Nonempty := by
  refine ⟨fun hs ℱ hFc hFn ↦ ?_, fun h ↦ ⟨?_, fun F G hF hG hFs hGs ↦ ?_⟩⟩
  · induction ℱ using Finset.induction_on with
    | empty => simpa using hs.nonempty
    | insert F ℱ _ ih =>
      rw [Finset.coe_insert, sInter_insert]
      rw [Finset.forall_mem_insert] at hFc hFn
      exact hs.isPreultraconnected hFc.1 (isClosed_sInter hFc.2) hFn.1 (ih hFc.2 hFn.2)
  · simpa using h ∅ (by simp) (by simp)
  · classical
    simpa [hF, hG, hFs, hGs] using h {F, G}

/-- Every pre-ultraconnected subset is preconnected. -/
theorem IsPreultraconnected.isPreconnected (hs : IsPreultraconnected s) : IsPreconnected s :=
  isPreconnected_closed_iff.mpr fun _ _ hF hG _ hFs hGs ↦ hs hF hG hFs hGs

/-- Every ultraconnected subset is connected. -/
theorem IsUltraconnected.isConnected (hs : IsUltraconnected s) : IsConnected s :=
  ⟨hs.nonempty, hs.isPreultraconnected.isPreconnected⟩

end SetPredicates

/-! ### Space-level typeclasses, subspace bridges, and characterizations -/

/-- A topological space $X$ is *pre-ultraconnected* if `Set.univ` is pre-ultraconnected, i.e., no
two nonempty closed subsets of $X$ are disjoint. -/
class PreultraconnectedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- The whole space `Set.univ` is pre-ultraconnected. -/
  isPreultraconnected_univ : IsPreultraconnected (Set.univ : Set X)

/-- A topological space $X$ is *ultraconnected* if it is nonempty and pre-ultraconnected. -/
class UltraconnectedSpace (X : Type*) [TopologicalSpace X] : Prop
    extends PreultraconnectedSpace X where
  /-- An ultraconnected space is nonempty. -/
  toNonempty : Nonempty X

attribute [instance 50] UltraconnectedSpace.toNonempty

section SpaceCharacterizations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}

/-- A space $X$ satisfies `PreultraconnectedSpace X` if and only if `Set.univ` is
pre-ultraconnected. -/
theorem preultraconnectedSpace_iff :
    PreultraconnectedSpace X ↔ IsPreultraconnected (Set.univ : Set X) :=
  ⟨fun h ↦ h.isPreultraconnected_univ, fun h ↦ ⟨h⟩⟩

/-- `Set.univ` is pre-ultraconnected if and only if $X$ is a `PreultraconnectedSpace`. -/
theorem isPreultraconnected_univ_iff :
    IsPreultraconnected (Set.univ : Set X) ↔ PreultraconnectedSpace X :=
  preultraconnectedSpace_iff.symm

/-- In an ultraconnected space $X$, `Set.univ` is an ultraconnected subset. -/
theorem UltraconnectedSpace.isUltraconnected_univ [UltraconnectedSpace X] :
    IsUltraconnected (Set.univ : Set X) :=
  ⟨univ_nonempty, PreultraconnectedSpace.isPreultraconnected_univ⟩

/-- A space $X$ satisfies `UltraconnectedSpace X` if and only if `Set.univ` is ultraconnected. -/
theorem ultraconnectedSpace_iff :
    UltraconnectedSpace X ↔ IsUltraconnected (Set.univ : Set X) :=
  ⟨fun _ ↦ UltraconnectedSpace.isUltraconnected_univ, fun h ↦
    have : PreultraconnectedSpace X := ⟨h.isPreultraconnected⟩
    ⟨nonempty_iff_univ_nonempty.mpr h.nonempty⟩⟩

/-- `Set.univ` is ultraconnected if and only if $X$ is an `UltraconnectedSpace`. -/
theorem isUltraconnected_univ_iff :
    IsUltraconnected (Set.univ : Set X) ↔ UltraconnectedSpace X :=
  ultraconnectedSpace_iff.symm

/-- Construct `PreultraconnectedSpace X` from binary intersection of nonempty closed subsets. -/
theorem PreultraconnectedSpace.of_forall_nonempty_inter
    (h : ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → F.Nonempty → G.Nonempty → (F ∩ G).Nonempty) :
    PreultraconnectedSpace X where
  isPreultraconnected_univ F G hF hG hFu hGu := by
    rw [univ_inter] at hFu hGu ⊢
    exact h hF hG hFu hGu

/-- Construct `UltraconnectedSpace X` on a nonempty space from binary intersection of nonempty
closed subsets. -/
theorem UltraconnectedSpace.of_forall_nonempty_inter [Nonempty X]
    (h : ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → F.Nonempty → G.Nonempty → (F ∩ G).Nonempty) :
    UltraconnectedSpace X :=
  have := PreultraconnectedSpace.of_forall_nonempty_inter h
  ⟨inferInstance⟩

/-- In a pre-ultraconnected space, any two nonempty closed subsets have nonempty intersection. -/
theorem nonempty_preultraconnected_inter [PreultraconnectedSpace X] {F G : Set X}
    (hF : IsClosed F) (hG : IsClosed G) (hFn : F.Nonempty) (hGn : G.Nonempty) :
    (F ∩ G).Nonempty := by
  simpa only [univ_inter] using
    PreultraconnectedSpace.isPreultraconnected_univ hF hG (by simpa using hFn) (by simpa using hGn)

/-- A space is pre-ultraconnected if and only if every pair of nonempty closed subsets has nonempty
intersection. -/
theorem preultraconnectedSpace_iff_forall_nonempty_inter :
    PreultraconnectedSpace X ↔
      ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → F.Nonempty → G.Nonempty → (F ∩ G).Nonempty :=
  ⟨fun _ _ _ hF hG hFn hGn ↦ nonempty_preultraconnected_inter hF hG hFn hGn,
    PreultraconnectedSpace.of_forall_nonempty_inter⟩

/-- A space is pre-ultraconnected if and only if whenever two closed subsets are disjoint, one of
them is empty. -/
theorem preultraconnectedSpace_iff_disjoint_isClosed :
    PreultraconnectedSpace X ↔
      ∀ ⦃F G : Set X⦄, IsClosed F → IsClosed G → Disjoint F G → F = ∅ ∨ G = ∅ := by
  rw [preultraconnectedSpace_iff_forall_nonempty_inter]
  refine ⟨fun h F G hF hG hdisj ↦ ?_, fun h F G hF hG hFn hGn ↦ ?_⟩
  · by_contra! hne
    exact not_disjoint_iff_nonempty_inter.mpr (h hF hG hne.1 hne.2) hdisj
  · by_contra hempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hempty
    rcases h hF hG hempty with rfl | rfl
    · exact not_nonempty_empty hFn
    · exact not_nonempty_empty hGn

/-- A space is pre-ultraconnected if and only if every binary open cover $U \cup V = X$ has
$U = X$ or $V = X$. -/
theorem preultraconnectedSpace_iff_isOpen_union :
    PreultraconnectedSpace X ↔
      ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → U ∪ V = Set.univ → U = Set.univ ∨ V = Set.univ := by
  rw [preultraconnectedSpace_iff_disjoint_isClosed]
  refine ⟨fun h U V hU hV huv ↦ ?_, fun h F G hF hG hfg ↦ ?_⟩
  · have hdisj : Disjoint Uᶜ Vᶜ := by
      rw [disjoint_iff_inter_eq_empty, ← compl_union, huv, compl_univ]
    rcases h hU.isClosed_compl hV.isClosed_compl hdisj with hUc | hVc
    · exact Or.inl (compl_empty_iff.mp hUc)
    · exact Or.inr (compl_empty_iff.mp hVc)
  · have hunion : Fᶜ ∪ Gᶜ = Set.univ := by
      rw [← compl_inter, disjoint_iff_inter_eq_empty.mp hfg, compl_empty]
    rcases h hF.isOpen_compl hG.isOpen_compl hunion with hFc | hGc
    · exact Or.inl (compl_univ_iff.mp hFc)
    · exact Or.inr (compl_univ_iff.mp hGc)

/-- A space is pre-ultraconnected if and only if the closures of any two singletons intersect. -/
theorem preultraconnectedSpace_iff_closure_singleton_inter_forall :
    PreultraconnectedSpace X ↔ ∀ x y : X, (closure ({x} : Set X) ∩ closure {y}).Nonempty := by
  rw [preultraconnectedSpace_iff_forall_nonempty_inter]
  refine ⟨fun h x y ↦ h isClosed_closure isClosed_closure ⟨x, subset_closure rfl⟩
    ⟨y, subset_closure rfl⟩, fun h F G hF hG ⟨x, hxF⟩ ⟨y, hyG⟩ ↦ ?_⟩
  exact (h x y).mono (inter_subset_inter
    (hF.closure_subset_iff.mpr (singleton_subset_iff.mpr hxF))
    (hG.closure_subset_iff.mpr (singleton_subset_iff.mpr hyG)))

/-- A space is pre-ultraconnected if and only if the closures of any two distinct points
intersect. -/
theorem preultraconnectedSpace_iff_closure_singleton_inter :
    PreultraconnectedSpace X ↔
      ∀ ⦃x y : X⦄, x ≠ y → (closure ({x} : Set X) ∩ closure {y}).Nonempty := by
  rw [preultraconnectedSpace_iff_closure_singleton_inter_forall]
  refine ⟨fun h x y _ ↦ h x y, fun h x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨x, subset_closure rfl, subset_closure rfl⟩
  · exact h hxy

/-- A space is ultraconnected if and only if every finite family of nonempty closed subsets of $X$
has nonempty intersection (with the empty intersection equal to `Set.univ`). -/
theorem ultraconnectedSpace_iff_sInter_isClosed :
    UltraconnectedSpace X ↔
      ∀ (ℱ : Finset (Set X)), (∀ F ∈ ℱ, IsClosed F) → (∀ F ∈ ℱ, F.Nonempty) →
        (⋂₀ (ℱ : Set (Set X))).Nonempty := by
  rw [ultraconnectedSpace_iff, isUltraconnected_iff_sInter_isClosed]
  simp only [univ_inter]

/-- Focal-point closed-set criterion: if $x_0 \in X$ belongs to every nonempty closed subset of $X$,
then $X$ is ultraconnected. -/
theorem UltraconnectedSpace.of_forall_mem_isClosed (x₀ : X)
    (h : ∀ ⦃F : Set X⦄, IsClosed F → F.Nonempty → x₀ ∈ F) : UltraconnectedSpace X :=
  have : Nonempty X := ⟨x₀⟩
  UltraconnectedSpace.of_forall_nonempty_inter fun _ _ hF hG hFn hGn ↦
    ⟨x₀, h hF hFn, h hG hGn⟩

/-- Focal-point open-neighborhood criterion: if $x_0 \in X$ has `Set.univ` as its only open
neighborhood, then $X$ is ultraconnected. -/
theorem UltraconnectedSpace.of_exists_forall_isOpen_eq_univ (x₀ : X)
    (h : ∀ ⦃U : Set X⦄, IsOpen U → x₀ ∈ U → U = Set.univ) : UltraconnectedSpace X := by
  refine UltraconnectedSpace.of_forall_mem_isClosed x₀ fun F hF hFn ↦ ?_
  by_contra hx₀
  have hcompl : Fᶜ = Set.univ := h hF.isOpen_compl hx₀
  exact not_nonempty_empty (compl_univ_iff.mp hcompl ▸ hFn)

/-! ### Subspaces, closed subsets, continuous surjections, and indiscrete spaces -/

/-- A pre-ultraconnected subset $s \subseteq X$ is a `PreultraconnectedSpace` in the subspace
topology. -/
theorem Subtype.preultraconnectedSpace (h : IsPreultraconnected s) : PreultraconnectedSpace s where
  isPreultraconnected_univ := by
    rintro F' G' hF' hG' ⟨⟨x, hxs⟩, -, hxF⟩ ⟨⟨y, hys⟩, -, hyG⟩
    rcases isClosed_induced_iff.mp hF' with ⟨F, hF, rfl⟩
    rcases isClosed_induced_iff.mp hG' with ⟨G, hG, rfl⟩
    rcases h hF hG ⟨x, hxs, hxF⟩ ⟨y, hys, hyG⟩ with ⟨z, hzs, hzF, hzG⟩
    exact ⟨⟨z, hzs⟩, mem_univ _, hzF, hzG⟩

/-- An ultraconnected subset $s \subseteq X$ is an `UltraconnectedSpace` in the subspace
topology. -/
theorem Subtype.ultraconnectedSpace (h : IsUltraconnected s) : UltraconnectedSpace s where
  isPreultraconnected_univ :=
    (Subtype.preultraconnectedSpace h.isPreultraconnected).isPreultraconnected_univ
  toNonempty := h.nonempty.to_subtype

/-- If the subspace $s$ satisfies `PreultraconnectedSpace s`, then $s$ is pre-ultraconnected in the
ambient space $X$. -/
lemma IsPreultraconnected.of_subtype [PreultraconnectedSpace s] : IsPreultraconnected s := by
  rw [← Subtype.range_coe (s := s), ← image_univ]
  exact PreultraconnectedSpace.isPreultraconnected_univ.image continuous_subtypeVal.continuousOn

/-- If the subspace $s$ satisfies `UltraconnectedSpace s`, then $s$ is ultraconnected in the
ambient space $X$. -/
lemma IsUltraconnected.of_subtype [UltraconnectedSpace s] : IsUltraconnected s :=
  ⟨Nonempty.of_subtype, .of_subtype⟩

/-- A subset $s \subseteq X$ is pre-ultraconnected if and only if $s$ with the subspace topology is
a `PreultraconnectedSpace`. -/
theorem isPreultraconnected_iff_preultraconnectedSpace :
    IsPreultraconnected s ↔ PreultraconnectedSpace s :=
  ⟨Subtype.preultraconnectedSpace, fun _ ↦ .of_subtype⟩

/-- A subset $s \subseteq X$ is ultraconnected if and only if $s$ with the subspace topology is an
`UltraconnectedSpace`. -/
theorem isUltraconnected_iff_ultraconnectedSpace :
    IsUltraconnected s ↔ UltraconnectedSpace s :=
  ⟨Subtype.ultraconnectedSpace, fun _ ↦ .of_subtype⟩

/-- Every closed subset of a pre-ultraconnected space is pre-ultraconnected. -/
theorem IsClosed.isPreultraconnected [PreultraconnectedSpace X] (hs : IsClosed s) :
    IsPreultraconnected s :=
  hs.isPreultraconnected_of_subset PreultraconnectedSpace.isPreultraconnected_univ (subset_univ s)

/-- Every nonempty closed subset of a pre-ultraconnected space is ultraconnected. -/
theorem IsClosed.isUltraconnected [PreultraconnectedSpace X] (hs : IsClosed s)
    (hne : s.Nonempty) : IsUltraconnected s :=
  ⟨hne, hs.isPreultraconnected⟩

/-- Every closed subspace of a pre-ultraconnected space is pre-ultraconnected. -/
theorem IsClosed.preultraconnectedSpace [PreultraconnectedSpace X] (hs : IsClosed s) :
    PreultraconnectedSpace s :=
  Subtype.preultraconnectedSpace hs.isPreultraconnected

/-- Every nonempty closed subspace of a pre-ultraconnected space is ultraconnected. -/
theorem IsClosed.ultraconnectedSpace [PreultraconnectedSpace X] (hs : IsClosed s) [Nonempty s] :
    UltraconnectedSpace s :=
  Subtype.ultraconnectedSpace (hs.isUltraconnected Nonempty.of_subtype)

/-- Every subsingleton topological space is pre-ultraconnected. -/
instance (priority := 100) Subsingleton.preultraconnectedSpace [Subsingleton X] :
    PreultraconnectedSpace X :=
  ⟨(subsingleton_univ_iff.mpr ‹_›).isPreultraconnected⟩

/-- Every indiscrete topological space is pre-ultraconnected. -/
instance (priority := 100) IndiscreteTopology.preultraconnectedSpace [IndiscreteTopology X] :
    PreultraconnectedSpace X := by
  refine PreultraconnectedSpace.of_forall_nonempty_inter fun F G hF hG hFn hGn ↦ ?_
  have hFeq : F = Set.univ := by
    rcases (IndiscreteTopology.isOpen_iff Fᶜ).mp hF.isOpen_compl with hFc | hFc
    · exact compl_empty_iff.mp hFc
    · exact False.elim (not_nonempty_empty (compl_univ_iff.mp hFc ▸ hFn))
  subst hFeq
  simpa using hGn

/-- Every nonempty indiscrete topological space is ultraconnected. -/
instance (priority := 100) IndiscreteTopology.ultraconnectedSpace [IndiscreteTopology X]
    [Nonempty X] : UltraconnectedSpace X where
  toNonempty := inferInstance

/-- Pre-ultraconnectedness is preserved under continuous surjections. -/
theorem PreultraconnectedSpace.of_continuous_surjective [PreultraconnectedSpace X] {f : X → Y}
    (hf : Continuous f) (hsurj : Surjective f) : PreultraconnectedSpace Y where
  isPreultraconnected_univ := by
    rw [← hsurj.range_eq, ← image_univ]
    exact PreultraconnectedSpace.isPreultraconnected_univ.image hf.continuousOn

/-- Ultraconnectedness is preserved under continuous surjections. -/
theorem UltraconnectedSpace.of_continuous_surjective [UltraconnectedSpace X] {f : X → Y}
    (hf : Continuous f) (hsurj : Surjective f) : UltraconnectedSpace Y :=
  have := PreultraconnectedSpace.of_continuous_surjective hf hsurj
  ⟨Nonempty.map f inferInstance⟩

/-- Homeomorphisms preserve and reflect pre-ultraconnectedness. -/
theorem Homeomorph.preultraconnectedSpace_iff (e : X ≃ₜ Y) :
    PreultraconnectedSpace X ↔ PreultraconnectedSpace Y :=
  ⟨fun _ ↦ PreultraconnectedSpace.of_continuous_surjective e.continuous e.surjective,
    fun _ ↦ PreultraconnectedSpace.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphisms preserve and reflect ultraconnectedness. -/
theorem Homeomorph.ultraconnectedSpace_iff (e : X ≃ₜ Y) :
    UltraconnectedSpace X ↔ UltraconnectedSpace Y :=
  ⟨fun _ ↦ UltraconnectedSpace.of_continuous_surjective e.continuous e.surjective,
    fun _ ↦ UltraconnectedSpace.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

end SpaceCharacterizations

/-! ### $T_1$ constancy and Steen--Seebach implication hierarchy -/

section Implications

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every continuous map from a pre-ultraconnected space into a $T_1$ space is constant. -/
theorem PreultraconnectedSpace.eq_of_continuous_t1Space [PreultraconnectedSpace X] [T1Space Y]
    {f : X → Y} (hf : Continuous f) (x y : X) : f x = f y := by
  rcases nonempty_preultraconnected_inter (isClosed_singleton.preimage hf)
      (isClosed_singleton.preimage hf) ⟨x, rfl⟩ ⟨y, rfl⟩ with ⟨z, hzx, hzy⟩
  exact (mem_preimage.mp hzx).symm.trans (mem_preimage.mp hzy)

/-- Every pre-ultraconnected $T_1$ space has at most one point. -/
theorem PreultraconnectedSpace.subsingleton_of_t1Space [PreultraconnectedSpace X] [T1Space X] :
    Subsingleton X :=
  ⟨PreultraconnectedSpace.eq_of_continuous_t1Space continuous_id⟩

/-- No nontrivial $T_1$ space is pre-ultraconnected. -/
theorem not_preultraconnectedSpace_of_nontrivial_t1Space [Nontrivial X] [T1Space X] :
    ¬ PreultraconnectedSpace X := fun _ ↦
  have := PreultraconnectedSpace.subsingleton_of_t1Space (X := X)
  false_of_nontrivial_of_subsingleton X

/-- No nontrivial $T_1$ space is ultraconnected. -/
theorem not_ultraconnectedSpace_of_nontrivial_t1Space [Nontrivial X] [T1Space X] :
    ¬ UltraconnectedSpace X :=
  fun h ↦ not_preultraconnectedSpace_of_nontrivial_t1Space h.toPreultraconnectedSpace

/-- Every pre-ultraconnected space is normal (since any two disjoint closed subsets include the
empty set). -/
instance (priority := 100) PreultraconnectedSpace.normalSpace [PreultraconnectedSpace X] :
    NormalSpace X where
  normal s t hs ht hst := by
    rcases (preultraconnectedSpace_iff_disjoint_isClosed.mp ‹_›) hs ht hst with rfl | rfl
    · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ t,
        empty_disjoint Set.univ⟩
    · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ s, Subset.rfl,
        disjoint_empty Set.univ⟩

/-- Every pre-ultraconnected space is limit point compact: any two distinct points of an infinite
subset have intersecting singleton closures, providing a common limit point. -/
instance (priority := 100) PreultraconnectedSpace.limitPointCompactSpace
    [PreultraconnectedSpace X] : LimitPointCompactSpace X := by
  refine limitPointCompactSpace_iff.mpr fun u hu ↦ ?_
  rcases hu.nontrivial with ⟨x, hxu, y, hyu, hxy⟩
  rcases (preultraconnectedSpace_iff_closure_singleton_inter.mp ‹_›) hxy with ⟨a, hax, hay⟩
  refine ⟨a, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
  have hxU : x ∈ U := by
    rcases mem_closure_iff_nhds.mp hax U hU with ⟨z, hzU, hzx⟩
    exact mem_singleton_iff.mp hzx ▸ hzU
  have hyU : y ∈ U := by
    rcases mem_closure_iff_nhds.mp hay U hU with ⟨z, hzU, hzy⟩
    exact mem_singleton_iff.mp hzy ▸ hzU
  by_cases hxa : x = a
  · exact ⟨y, ⟨hyU, hyu⟩, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, ⟨hxU, hxu⟩, hxa⟩

/-- Every pre-ultraconnected space is pseudocompact (every continuous real-valued map is constant
and therefore bounded). -/
instance (priority := 100) PreultraconnectedSpace.isPseudocompact [PreultraconnectedSpace X] :
    TopologicalSpace.IsPseudocompact X := by
  refine TopologicalSpace.isPseudocompact_iff.mpr fun f ↦ ?_
  have hsub : (Set.range f).Subsingleton := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact PreultraconnectedSpace.eq_of_continuous_t1Space f.continuous x y
  exact hsub.finite.isBounded

/-- Every pre-ultraconnected space is preconnected. -/
instance (priority := 100) PreultraconnectedSpace.preconnectedSpace [PreultraconnectedSpace X] :
    PreconnectedSpace X :=
  ⟨PreultraconnectedSpace.isPreultraconnected_univ.isPreconnected⟩

/-- Every ultraconnected space is path-connected: any two points $x, y \in X$ specialize to a
common point $z \in \overline{\{x\}} \cap \overline{\{y\}}$ and are therefore joined to $z$ by
step paths. -/
instance (priority := 100) UltraconnectedSpace.pathConnectedSpace [UltraconnectedSpace X] :
    PathConnectedSpace X where
  nonempty := inferInstance
  joined x y := by
    rcases (preultraconnectedSpace_iff_closure_singleton_inter_forall.mp inferInstance) x y with
      ⟨z, hzx, hzy⟩
    have hxz : Joined x z :=
      joinedIn_univ.mp ((specializes_iff_mem_closure.mpr hzx).joinedIn (mem_univ x) (mem_univ z))
    have hyz : Joined y z :=
      joinedIn_univ.mp ((specializes_iff_mem_closure.mpr hzy).joinedIn (mem_univ y) (mem_univ z))
    exact hxz.trans hyz.symm

/-- Every ultraconnected space is connected. -/
theorem UltraconnectedSpace.connectedSpace [UltraconnectedSpace X] : ConnectedSpace X :=
  inferInstance

end Implications

/-! ### Hyperconnected (`PreirreducibleSpace`) local connectedness -/

section HyperconnectedLocallyConnected

variable {X : Type*} [TopologicalSpace X]

/-- Every open subset of a preirreducible (hyperconnected) space is preirreducible. -/
theorem IsOpen.isPreirreducible_of_preirreducibleSpace [PreirreducibleSpace X] {U : Set X}
    (hU : IsOpen U) : IsPreirreducible U :=
  PreirreducibleSpace.isPreirreducible_univ.open_subset hU (subset_univ U)

/-- Every preirreducible (hyperconnected) topological space is locally connected, since every open
neighborhood of a point is preirreducible and nonempty, hence connected. -/
instance (priority := 100) PreirreducibleSpace.locallyConnectedSpace [PreirreducibleSpace X] :
    LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU ↦ ?_
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  exact ⟨V, hVU, hVo, hxV, ⟨x, hxV⟩, hVo.isPreirreducible_of_preirreducibleSpace.isPreconnected⟩

end HyperconnectedLocallyConnected

/-! ### Canonical independence witnesses -/

namespace TopologicalSpace

/-- Three-point carrier `{0, 1, 2}` equipped with the excluded-point topology at `⟨1⟩`, in which a
subset `U` is open if and only if `⟨1⟩ ∉ U` or `U = Set.univ`. -/
@[ext]
structure ExcludedPointFin3 where
  /-- The underlying index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace ExcludedPointFin3

/-- Canonical bijection between `ExcludedPointFin3` and `Fin 3`. -/
@[expose]
def equivFin3 : ExcludedPointFin3 ≃ Fin 3 where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extracting `val` after `mk` recovers the underlying index in `Fin 3`. -/
@[simp] theorem val_mk (i : Fin 3) : (mk i).val = i := rfl

/-- Eta identity for `ExcludedPointFin3`. -/
theorem mk_val (x : ExcludedPointFin3) : mk x.val = x := rfl

/-- Constructor injectivity for `ExcludedPointFin3`. -/
@[grind =]
theorem mk_inj {i j : Fin 3} : mk i = mk j ↔ i = j := ⟨congrArg val, congrArg mk⟩

/-- Forward evaluation of `equivFin3`. -/
@[simp] theorem equivFin3_apply (x : ExcludedPointFin3) : equivFin3 x = x.val := rfl

/-- Inverse evaluation of `equivFin3`. -/
@[simp] theorem equivFin3_symm_apply (i : Fin 3) : equivFin3.symm i = mk i := rfl

/-- Excluded-point topology on `ExcludedPointFin3` at `⟨1⟩`: a subset `U` is open if and only if
`⟨1⟩ ∉ U` or `U = Set.univ`. -/
instance instTopologicalSpace : TopologicalSpace ExcludedPointFin3 where
  IsOpen U := ⟨1⟩ ∉ U ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter U V hU hV := by
    rcases hU with hU | rfl
    · exact Or.inl fun h ↦ hU h.1
    · rcases hV with hV | rfl
      · exact Or.inl fun h ↦ hV h.2
      · exact Or.inr (Set.univ_inter _)
  isOpen_sUnion S hS := by
    by_cases h : ∃ U ∈ S, U = Set.univ
    · rcases h with ⟨U, hUS, rfl⟩
      exact Or.inr (Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hUS) rfl)
    · push Not at h
      exact Or.inl fun ⟨U, hUS, h1U⟩ ↦ (hS U hUS).resolve_right (h U hUS) h1U

/-- Openness characterization in `ExcludedPointFin3`. -/
@[grind =]
theorem isOpen_iff {U : Set ExcludedPointFin3} : IsOpen U ↔ ⟨1⟩ ∉ U ∨ U = Set.univ := Iff.rfl

/-- Closedness characterization in `ExcludedPointFin3`: a subset `F` is closed if and only if
`⟨1⟩ ∈ F` or `F = ∅`. -/
@[grind =]
theorem isClosed_iff {F : Set ExcludedPointFin3} : IsClosed F ↔ ⟨1⟩ ∈ F ∨ F = ∅ := by
  rw [← isOpen_compl_iff, isOpen_iff, mem_compl_iff, not_not, compl_univ_iff]

/-- `ExcludedPointFin3` has at least two distinct points (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivial : Nontrivial ExcludedPointFin3 := ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- `ExcludedPointFin3` is ultraconnected via focal point `⟨1⟩`, whose only open neighborhood is
`Set.univ`. -/
instance instUltraconnectedSpace : UltraconnectedSpace ExcludedPointFin3 :=
  UltraconnectedSpace.of_exists_forall_isOpen_eq_univ ⟨1⟩ fun _ hU h1U ↦
    (isOpen_iff.mp hU).resolve_left (not_not.mpr h1U)

/-- `ExcludedPointFin3` is not preirreducible: `{⟨0⟩}` and `{⟨2⟩}` are disjoint nonempty open
subsets. -/
theorem not_preirreducibleSpace : ¬ PreirreducibleSpace ExcludedPointFin3 := by
  intro hpre
  have h0 : IsOpen ({⟨0⟩} : Set ExcludedPointFin3) := isOpen_iff.mpr (Or.inl (by decide))
  have h2 : IsOpen ({⟨2⟩} : Set ExcludedPointFin3) := isOpen_iff.mpr (Or.inl (by decide))
  rcases nonempty_preirreducible_inter h0 h2
      (singleton_nonempty (⟨0⟩ : ExcludedPointFin3))
      (singleton_nonempty (⟨2⟩ : ExcludedPointFin3)) with ⟨x, hx0, hx2⟩
  rw [mem_singleton_iff] at hx0 hx2
  exact absurd (hx0.symm.trans hx2) (by decide)

/-- `ExcludedPointFin3` is not irreducible. -/
theorem not_irreducibleSpace : ¬ IrreducibleSpace ExcludedPointFin3 :=
  fun h ↦ not_preirreducibleSpace h.toPreirreducibleSpace

end ExcludedPointFin3

/-- `ℕ` equipped with the cofinite topology is not pre-ultraconnected (while Mathlib provides
`IrreducibleSpace (CofiniteTopology ℕ)`). -/
theorem not_preultraconnectedSpace_cofinite_nat :
    ¬ PreultraconnectedSpace (CofiniteTopology ℕ) := by
  have : Nontrivial (CofiniteTopology ℕ) :=
    ⟨CofiniteTopology.of 0, CofiniteTopology.of 1, CofiniteTopology.of.injective.ne (by decide)⟩
  exact not_preultraconnectedSpace_of_nontrivial_t1Space

/-- `ℕ` equipped with the cofinite topology is not ultraconnected. -/
theorem not_ultraconnectedSpace_cofinite_nat :
    ¬ UltraconnectedSpace (CofiniteTopology ℕ) :=
  fun h ↦ not_preultraconnectedSpace_cofinite_nat h.toPreultraconnectedSpace

/-- Independence witness: there exists a nontrivial ultraconnected space that is not
preirreducible (witnessed by `ExcludedPointFin3`). -/
theorem exists_nontrivial_ultraconnectedSpace_not_preirreducibleSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @UltraconnectedSpace X t ∧ ¬ @PreirreducibleSpace X t :=
  ⟨ExcludedPointFin3, inferInstance, inferInstance, inferInstance,
    ExcludedPointFin3.not_preirreducibleSpace⟩

/-- Independence witness: there exists a nontrivial irreducible (hyperconnected) space that is not
pre-ultraconnected (witnessed by `CofiniteTopology ℕ`). -/
theorem exists_nontrivial_irreducibleSpace_not_preultraconnectedSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @IrreducibleSpace X t ∧ ¬ @PreultraconnectedSpace X t :=
  ⟨CofiniteTopology ℕ, inferInstance,
    ⟨CofiniteTopology.of 0, CofiniteTopology.of 1, CofiniteTopology.of.injective.ne (by decide)⟩,
    inferInstance, not_preultraconnectedSpace_cofinite_nat⟩

end TopologicalSpace
