/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Separation.Hausdorff

/-!
# The Alexandroff Duplicate of a Topological Space

This module constructs the Alexandroff duplicate $A(X)$ (`TopologicalSpace.AlexandroffDuplicate`)
of an arbitrary topological space $X$ (Engelking, *General Topology*, Example 3.1.26). As a set,
$A(X) = X \oplus X$, consisting of a primary copy $\mathrm{inl}(X)$ and a duplicate copy
$\mathrm{inr}(X)$ of isolated points, where basic open neighborhoods of $\mathrm{inl}(x)$ have the
form $\mathrm{inl}(U) \cup \mathrm{inr}(U \setminus \{x\})$ for open neighborhoods $U$ of $x$ in
$X$.

We establish the open-set characterization, openness of duplicate singletons, the closed embedding
of $X$ via $\mathrm{inl}$, the open map property of $\mathrm{inr}$, and preservation of the $T_1$,
Hausdorff ($T_2$), and compactness properties. All results are proved under standard Lean axioms.

## Main definitions

- `TopologicalSpace.AlexandroffDuplicate`, `TopologicalSpace.AlexandroffDuplicate.inl`,
  `TopologicalSpace.AlexandroffDuplicate.inr`,
  `TopologicalSpace.AlexandroffDuplicate.equivSum`: carrier type and canonical maps.
- `TopologicalSpace.AlexandroffDuplicate.instTopologicalSpace`,
  `TopologicalSpace.AlexandroffDuplicate.isOpen_iff`: Alexandroff duplicate topology and its
  open-set characterization.

## Main results

- `TopologicalSpace.AlexandroffDuplicate.isOpen_singleton_inr`,
  `TopologicalSpace.AlexandroffDuplicate.isOpen_image_inr`,
  `TopologicalSpace.AlexandroffDuplicate.isClosedEmbedding_inl`,
  `TopologicalSpace.AlexandroffDuplicate.isOpenMap_inr`: openness of the duplicate copy and
  closed embedding of the primary copy.
- `TopologicalSpace.AlexandroffDuplicate.instT1Space`,
  `TopologicalSpace.AlexandroffDuplicate.instT2Space`,
  `TopologicalSpace.AlexandroffDuplicate.instCompactSpace`: preservation of $T_1$, $T_2$, and
  compactness.

## References

- R. Engelking, *On the double circumference of Alexandroff*, Bull. Acad. Polon. Sci. Sér. Sci.
  Math. Astronom. Phys. **16** (1968), 629–634.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics, vol. 6, Heldermann Verlag,
  Berlin, 1989 (ISBN 3-88538-006-4), Example 3.1.26.
- J. R. Porter and R. G. Woods, *Extensions and Absolutes of Hausdorff Spaces*, Springer-Verlag,
  New York, 1988 (DOI: `10.1007/978-1-4612-3712-9`).
* Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra, *$Ps$-normal and $Ps$-Tychonoff spaces*,
  arXiv:1907.08762 (2019) (source licensed under CC0 1.0).
-/

public section

namespace TopologicalSpace

open Filter Set Topology

universe u

/-- The Alexandroff duplicate $A(X) = X \oplus X$ of a topological space $X$, consisting of a
primary copy `inl x` ($x \in X$) and an isolated duplicate copy `inr x` ($x \in X$). -/
@[expose] def AlexandroffDuplicate (X : Type u) : Type u :=
  X ⊕ X

namespace AlexandroffDuplicate

section Carrier

variable {X : Type u}

/-- Embedding of the primary copy of $X$ into `AlexandroffDuplicate X`. -/
@[expose] def inl (x : X) : AlexandroffDuplicate X :=
  Sum.inl x

/-- Embedding of the isolated duplicate copy of $X$ into `AlexandroffDuplicate X`. -/
@[expose] def inr (x : X) : AlexandroffDuplicate X :=
  Sum.inr x

/-- Underlying bijection between `AlexandroffDuplicate X` and `X ⊕ X`. -/
@[expose] def equivSum : AlexandroffDuplicate X ≃ X ⊕ X :=
  Equiv.refl _

@[simp] lemma equivSum_apply (p : AlexandroffDuplicate X) : equivSum p = p := rfl

@[simp] lemma equivSum_symm_apply (p : X ⊕ X) : equivSum.symm p = p := rfl

/-- Injectivity of `AlexandroffDuplicate.inl`. -/
lemma inl_injective : Function.Injective (inl : X → AlexandroffDuplicate X) :=
  Sum.inl_injective

/-- Injectivity of `AlexandroffDuplicate.inr`. -/
lemma inr_injective : Function.Injective (inr : X → AlexandroffDuplicate X) :=
  Sum.inr_injective

@[simp] lemma inl_inj {x y : X} : (inl x : AlexandroffDuplicate X) = inl y ↔ x = y :=
  inl_injective.eq_iff

@[simp] lemma inr_inj {x y : X} : (inr x : AlexandroffDuplicate X) = inr y ↔ x = y :=
  inr_injective.eq_iff

@[simp] lemma inl_ne_inr (x y : X) : (inl x : AlexandroffDuplicate X) ≠ inr y :=
  Sum.inl_ne_inr

@[simp] lemma inr_ne_inl (x y : X) : (inr x : AlexandroffDuplicate X) ≠ inl y :=
  Sum.inr_ne_inl

/-- Case analysis principle for elements of `AlexandroffDuplicate X`. -/
@[expose, elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {motive : AlexandroffDuplicate X → Sort*}
    (inl : ∀ x : X, motive (inl x)) (inr : ∀ x : X, motive (inr x)) :
    ∀ p : AlexandroffDuplicate X, motive p
  | Sum.inl x => inl x
  | Sum.inr x => inr x

/-- Canonical `Inhabited` instance inherited from `X`. -/
instance instInhabited [Inhabited X] : Inhabited (AlexandroffDuplicate X) :=
  ⟨inl default⟩

/-- Canonical `Nonempty` instance inherited from `X`. -/
instance instNonempty [Nonempty X] : Nonempty (AlexandroffDuplicate X) :=
  ⟨inl (Classical.arbitrary X)⟩

private lemma mem_of_inl_mem_image_union_inr {U S : Set X} {x : X}
    (hx : inl x ∈ (inl '' U) ∪ (inr '' S)) : x ∈ U := by
  rcases hx with ⟨y, hyU, hyx⟩ | ⟨y, _, hyx⟩
  · exact inl_injective hyx ▸ hyU
  · exact absurd hyx (inr_ne_inl y x)

end Carrier

/-! ### Alexandroff duplicate topology -/

section Topology

variable {X : Type u} [TopologicalSpace X]

/-- The Alexandroff duplicate topology on `AlexandroffDuplicate X`: every duplicate point `inr x`
is isolated, and a neighborhood of `inl x` contains `inl '' U ∪ inr '' (U \ {x})` for some open
neighborhood `U` of `x` in `X`. -/
@[expose, instance_reducible]
def instTopologicalSpace : TopologicalSpace (AlexandroffDuplicate X) where
  IsOpen W := ∀ x : X, inl x ∈ W →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, inl y ∈ W) ∧ (∀ y ∈ U, y ≠ x → inr y ∈ W)
  isOpen_univ x _ :=
    ⟨Set.univ, isOpen_univ, mem_univ x, fun _ _ ↦ mem_univ _, fun _ _ _ ↦ mem_univ _⟩
  isOpen_inter W₁ W₂ h₁ h₂ x hx := by
    obtain ⟨U₁, hU₁o, hxU₁, hU₁_inl, hU₁_inr⟩ := h₁ x hx.1
    obtain ⟨U₂, hU₂o, hxU₂, hU₂_inl, hU₂_inr⟩ := h₂ x hx.2
    refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hxU₁, hxU₂⟩, ?_, ?_⟩
    · exact fun y hy ↦ ⟨hU₁_inl y hy.1, hU₂_inl y hy.2⟩
    · exact fun y hy hyx ↦ ⟨hU₁_inr y hy.1 hyx, hU₂_inr y hy.2 hyx⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨W, hWS, hxW⟩ := mem_sUnion.mp hx
    obtain ⟨U, hUo, hxU, hU_inl, hU_inr⟩ := hS W hWS x hxW
    refine ⟨U, hUo, hxU, ?_, ?_⟩
    · exact fun y hy ↦ mem_sUnion.mpr ⟨W, hWS, hU_inl y hy⟩
    · exact fun y hy hyx ↦ mem_sUnion.mpr ⟨W, hWS, hU_inr y hy hyx⟩

attribute [instance] instTopologicalSpace

/-- Open-set characterization for `AlexandroffDuplicate X`. -/
@[simp, grind =]
lemma isOpen_iff {W : Set (AlexandroffDuplicate X)} :
    IsOpen W ↔ ∀ x : X, inl x ∈ W →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∀ y ∈ U, inl y ∈ W) ∧ (∀ y ∈ U, y ≠ x → inr y ∈ W) :=
  Iff.rfl

/-- Every duplicate singleton `{inr x}` is open in `AlexandroffDuplicate X`. -/
theorem isOpen_singleton_inr (x : X) : IsOpen ({inr x} : Set (AlexandroffDuplicate X)) := by
  rw [isOpen_iff]
  intro y hy
  exact absurd (mem_singleton_iff.mp hy) (inl_ne_inr y x)

/-- Every subset of `Set.range inr` is open in `AlexandroffDuplicate X`. -/
theorem isOpen_image_inr (S : Set X) : IsOpen (inr '' S : Set (AlexandroffDuplicate X)) := by
  rw [isOpen_iff]
  rintro x ⟨y, _, hy⟩
  exact absurd hy (inr_ne_inl y x)

/-- For any open set $U \subseteq X$, $\mathrm{inl}(U) \cup \mathrm{inr}(U)$ is open in
`AlexandroffDuplicate X`. -/
theorem isOpen_image_inl_union_inr {U : Set X} (hU : IsOpen U) :
    IsOpen ((inl '' U) ∪ (inr '' U) : Set (AlexandroffDuplicate X)) := by
  rw [isOpen_iff]
  intro x hx
  exact ⟨U, hU, mem_of_inl_mem_image_union_inr hx,
    fun y hy ↦ Or.inl ⟨y, hy, rfl⟩, fun y hy _ ↦ Or.inr ⟨y, hy, rfl⟩⟩

/-- For a $T_1$ space $X$, any open set $U \subseteq X$ and $x \in U$ produce the basic punctured
open neighborhood $\mathrm{inl}(U) \cup \mathrm{inr}(U \setminus \{x\})$ of $\mathrm{inl}(x)$
in `AlexandroffDuplicate X`. -/
theorem isOpen_basic_nhds_inl [T1Space X] {U : Set X} (hU : IsOpen U) (x : X) :
    IsOpen ((inl '' U) ∪ (inr '' (U \ {x})) : Set (AlexandroffDuplicate X)) := by
  rw [isOpen_iff]
  intro z hz
  have hzU : z ∈ U := mem_of_inl_mem_image_union_inr hz
  by_cases hzx : z = x
  · subst hzx
    exact ⟨U, hU, hzU, fun y hy ↦ Or.inl ⟨y, hy, rfl⟩,
      fun y hy hyz ↦ Or.inr ⟨y, ⟨hy, hyz⟩, rfl⟩⟩
  · exact ⟨U \ {x}, IsOpen.sdiff hU isClosed_singleton, ⟨hzU, hzx⟩,
      fun y hy ↦ Or.inl ⟨y, hy.1, rfl⟩,
      fun y hy _ ↦ Or.inr ⟨y, hy, rfl⟩⟩

/-! ### Embeddings of primary and duplicate copies
-/

/-- The primary inclusion `inl : X → AlexandroffDuplicate X` is a closed embedding. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl : X → AlexandroffDuplicate X) where
  injective := inl_injective
  eq_induced := by
    ext U
    rw [isOpen_induced_iff]
    constructor
    · intro hU
      refine ⟨(inl '' U) ∪ (inr '' U), isOpen_image_inl_union_inr hU, ?_⟩
      ext x
      simp only [mem_preimage, mem_union, mem_image, inl_inj, exists_eq_right, inr_ne_inl,
        and_false, exists_false, or_false]
    · rintro ⟨W, hWo, rfl⟩
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨V, hVo, hxV, hV_inl, _⟩ := isOpen_iff.mp hWo x hx
      exact ⟨V, fun y hy ↦ hV_inl y hy, hVo, hxV⟩
  isClosed_range := by
    rw [← isOpen_compl_iff]
    have hcompl : (Set.range (inl : X → AlexandroffDuplicate X))ᶜ = Set.range inr := by
      ext p
      cases p with
      | inl x => simp only [mem_compl_iff, mem_range, inl_inj, exists_eq, not_true_eq_false,
          inr_ne_inl, exists_false]
      | inr x => simp only [mem_compl_iff, mem_range, inl_ne_inr, exists_false, not_false_eq_true,
          inr_inj, exists_eq]
    rw [hcompl, ← Set.image_univ]
    exact isOpen_image_inr Set.univ

/-- The duplicate inclusion `inr : X → AlexandroffDuplicate X` is an open map onto an open
discrete subspace. -/
theorem isOpenMap_inr : IsOpenMap (inr : X → AlexandroffDuplicate X) :=
  fun U _ ↦ isOpen_image_inr U

/-- The image `Set.range inr` of the duplicate copy is open in `AlexandroffDuplicate X`. -/
theorem isOpen_range_inr : IsOpen (Set.range (inr : X → AlexandroffDuplicate X)) := by
  rw [← Set.image_univ]
  exact isOpen_image_inr Set.univ

/-! ### Separation and compactness -/

/-- If $X$ is $T_1$, then `AlexandroffDuplicate X` is $T_1$. -/
instance instT1Space [T1Space X] : T1Space (AlexandroffDuplicate X) where
  t1 p := by
    cases p with
    | inl x =>
      rw [← isOpen_compl_iff, isOpen_iff]
      intro y hy
      have hyx : y ≠ x := fun h ↦ hy (congrArg inl h)
      refine ⟨{x}ᶜ, isOpen_compl_singleton, hyx, ?_, ?_⟩
      · intro z hz hzx
        exact hz (inl_injective hzx)
      · intro z _ _ hzx
        exact absurd hzx (inr_ne_inl z x)
    | inr x =>
      rw [← isOpen_compl_iff, isOpen_iff]
      intro y _
      by_cases hyx : y = x
      · subst hyx
        refine ⟨Set.univ, isOpen_univ, mem_univ y, ?_, ?_⟩
        · intro z _ hzx
          exact absurd hzx (inl_ne_inr z y)
        · intro z _ hzy hzx
          exact hzy (inr_injective (mem_singleton_iff.mp hzx))
      · refine ⟨{x}ᶜ, isOpen_compl_singleton, hyx, ?_, ?_⟩
        · intro z _ hzx
          exact absurd hzx (inl_ne_inr z x)
        · intro z hz _ hzx
          exact hz (inr_injective (mem_singleton_iff.mp hzx))

private lemma t2_separation_inl_inr [T2Space X] (x y : X) :
    ∃ U V : Set (AlexandroffDuplicate X),
      IsOpen U ∧ IsOpen V ∧ inl x ∈ U ∧ inr y ∈ V ∧ Disjoint U V := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨(inl '' Set.univ) ∪ (inr '' (Set.univ \ {x})), {inr x},
      isOpen_basic_nhds_inl isOpen_univ x, isOpen_singleton_inr x,
      Or.inl ⟨x, mem_univ x, rfl⟩, mem_singleton _, ?_⟩
    rw [Set.disjoint_left]
    rintro r (⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩) hrx
    · exact inl_ne_inr u x (mem_singleton_iff.mp hrx)
    · exact hu.2 (inr_injective (mem_singleton_iff.mp hrx))
  · obtain ⟨U, V, hUo, _, hxU, hyV, hUV⟩ := t2_separation hxy
    refine ⟨(inl '' U) ∪ (inr '' (U \ {x})), {inr y},
      isOpen_basic_nhds_inl hUo x, isOpen_singleton_inr y,
      Or.inl ⟨x, hxU, rfl⟩, mem_singleton _, ?_⟩
    rw [Set.disjoint_left]
    rintro r (⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩) hry
    · exact inl_ne_inr u y (mem_singleton_iff.mp hry)
    · exact Set.disjoint_left.mp hUV hu.1 (inr_injective (mem_singleton_iff.mp hry) ▸ hyV)

/-- If $X$ is Hausdorff ($T_2$), then `AlexandroffDuplicate X` is Hausdorff ($T_2$). -/
instance instT2Space [T2Space X] : T2Space (AlexandroffDuplicate X) where
  t2 p q hpq := by
    cases p with
    | inl x =>
      cases q with
      | inl y =>
        have hxy : x ≠ y := fun h ↦ hpq (congrArg inl h)
        obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
        refine ⟨(inl '' U) ∪ (inr '' (U \ {x})), (inl '' V) ∪ (inr '' (V \ {y})),
          isOpen_basic_nhds_inl hUo x, isOpen_basic_nhds_inl hVo y,
          Or.inl ⟨x, hxU, rfl⟩, Or.inl ⟨y, hyV, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro r (⟨u, huU, rfl⟩ | ⟨u, huU, rfl⟩) (⟨v, hvV, hrv⟩ | ⟨v, hvV, hrv⟩)
        · exact Set.disjoint_left.mp hUV huU (inl_injective hrv ▸ hvV)
        · exact absurd hrv.symm (inl_ne_inr u v)
        · exact absurd hrv.symm (inr_ne_inl u v)
        · exact Set.disjoint_left.mp hUV huU.1 (inr_injective hrv ▸ hvV.1)
      | inr y =>
        exact t2_separation_inl_inr x y
    | inr x =>
      cases q with
      | inl y =>
        obtain ⟨U, V, hUo, hVo, hyU, hxV, hUV⟩ := t2_separation_inl_inr y x
        exact ⟨V, U, hVo, hUo, hxV, hyU, hUV.symm⟩
      | inr y =>
        have hxy : x ≠ y := fun h ↦ hpq (congrArg inr h)
        refine ⟨{inr x}, {inr y}, isOpen_singleton_inr x, isOpen_singleton_inr y,
          mem_singleton _, mem_singleton _, ?_⟩
        rw [Set.disjoint_singleton]
        exact fun h ↦ hxy (inr_injective h)

/-- If $X$ is compact, then `AlexandroffDuplicate X` is compact. -/
instance instCompactSpace [CompactSpace X] : CompactSpace (AlexandroffDuplicate X) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} W hWo hWcov ↦ ?_⟩
  classical
  -- Step 1: Cover the compact primary copy `Set.range inl` by a finite subfamily `t₁`.
  have hcomp_inl : IsCompact (Set.range (inl : X → AlexandroffDuplicate X)) :=
    isCompact_range isClosedEmbedding_inl.continuous
  obtain ⟨t₁, ht₁_cov⟩ := hcomp_inl.elim_finite_subcover W hWo
    (fun p _ ↦ hWcov (mem_univ p))
  have hex_inl : ∀ x : X, ∃ i ∈ t₁, inl x ∈ W i := fun x ↦ by
    simpa only [mem_iUnion, exists_prop] using mem_iUnion₂.mp (ht₁_cov (mem_range_self x))
  choose idx_inl hidx_inl_mem hidx_inl_in using hex_inl
  -- Step 2: Choose open witnesses `U x` in `X` and extract a finite subcover `t₂` of `X`.
  have hU_exists : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, inl y ∈ W (idx_inl x)) ∧ (∀ y ∈ U, y ≠ x → inr y ∈ W (idx_inl x)) :=
    fun x ↦ isOpen_iff.mp (hWo (idx_inl x)) x (hidx_inl_in x)
  choose U hUo hxU _ hU_inr using hU_exists
  obtain ⟨t₂, ht₂_cov⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  -- Step 3: Adjoin one covering open set for each remaining center `inr z` (`z ∈ t₂`).
  have hex_inr : ∀ x : X, ∃ i : ι, inr x ∈ W i := fun x ↦
    mem_iUnion.mp (hWcov (mem_univ (inr x)))
  choose idx_inr hidx_inr_in using hex_inr
  refine ⟨t₁ ∪ t₂.image idx_inl ∪ t₂.image idx_inr, fun p _ ↦ ?_⟩
  cases p with
  | inl x =>
    exact mem_iUnion₂.mpr ⟨idx_inl x,
      Finset.mem_union_left _ (Finset.mem_union_left _ (hidx_inl_mem x)), hidx_inl_in x⟩
  | inr x =>
    obtain ⟨z, hzt₂, hxz⟩ := mem_iUnion₂.mp (ht₂_cov (mem_univ x))
    by_cases hxz_eq : x = z
    · subst hxz_eq
      exact mem_iUnion₂.mpr ⟨idx_inr x,
        Finset.mem_union_right _ (Finset.mem_image_of_mem idx_inr hzt₂), hidx_inr_in x⟩
    · exact mem_iUnion₂.mpr ⟨idx_inl z,
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem idx_inl hzt₂)),
        hU_inr z x hxz hxz_eq⟩

end Topology

end AlexandroffDuplicate

end TopologicalSpace
