module

public import PaperLib.Dynamics.Minimal.Gottschalk

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Equivariant Factors, Furstenberg Disjointness, and Finite-Index Subgroup Restrictions

This module develops the categorical, product, and finite-index subgroup theory of minimal
multiplicative and additive actions on topological spaces. It covers Furstenberg's topological
joinings and disjointness relation, factor descent of minimal actions and almost periodic points,
automatic surjectivity onto minimal Hausdorff targets, pushforward of compact minimal sets,
characterization of minimal diagonal products via disjointness, finite-index coset sweeps, clopen
partition and $[G : H]$ cardinality bounds for normal finite-index subgroups, connected permanence
of minimality, and concrete separation witnesses on `ZMod 2` and `ZMod 3`.

## Main declarations

- `MulAction.IsTopologicalJoining`, `AddAction.IsTopologicalJoining`, `MulAction.AreDisjoint`,
  `AddAction.AreDisjoint`: Furstenberg topological joinings and disjointness of actions.
- `MulAction.IsMinimal.of_surjective_equivariant`, `MulAction.IsMinimal.fst`,
  `MulAction.IsMinimal.snd`, `MulAction.IsAlmostPeriodicPt.map_of_surjective`,
  `MulAction.surjective_of_isMinimal`, `MulAction.IsMinimalSet.image_of_surjective`: factor
  descent, automatic surjectivity, and pushforward of compact minimal sets.
- `MulAction.AreDisjoint.symm`, `MulAction.areDisjoint_comm`,
  `MulAction.isMinimal_prod_iff_areDisjoint`, `MulAction.AreDisjoint.of_factor_right`,
  `MulAction.AreDisjoint.of_factor_left`, `MulAction.areDisjoint_of_subsingleton_right`,
  `MulAction.areDisjoint_of_subsingleton_left`, `MulAction.subsingleton_of_areDisjoint_self`:
  Furstenberg disjointness calculus.
- `MulAction.IsMinimalSet.biUnion_smul_eq_univ`,
  `MulAction.IsMinimalSet.exists_finset_biUnion_smul_eq_univ`,
  `MulAction.IsMinimalSet.interior_nonempty_of_finiteIndex`,
  `MulAction.IsMinimalSet.smul_of_normal`,
  `MulAction.IsMinimalSet.isClopen_of_finiteIndex_normal`,
  `MulAction.finite_setOf_isMinimalSet_of_finiteIndex_normal`,
  `MulAction.ncard_setOf_isMinimalSet_le_index`,
  `MulAction.sUnion_isMinimalSet_eq_univ_of_finiteIndex_normal`,
  `MulAction.isMinimalSet_closure_orbit_of_finiteIndex_normal`,
  `MulAction.isMinimal_subgroup_of_finiteIndex_normal`: finite-index subgroup decomposition and
  preconnected permanence.
- `AddAction.areDisjoint_int_zmod_two_three`, `AddAction.not_areDisjoint_int_zmod_two_self`,
  `AddAction.not_isMinimal_zmultiples_two_zmod_two`, `MulAction.exists_nontrivial_areDisjoint`,
  `MulAction.exists_nontrivial_not_areDisjoint`,
  `MulAction.exists_nontrivial_finiteIndex_normal_not_isMinimal`: concrete and `[Nontrivial]`
  separation witnesses.

## References

* María Isabel Cortez, Till Hauser, *Induced dynamics and quasifactors for minimal
  equicontinuous actions on Stone spaces*, arXiv:2602.11034 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Pointwise Topology

namespace Subgroup

/-- A subgroup inherits pointwise continuity in the phase variable from an ambient continuous
action. -/
@[to_additive
  /-- An additive subgroup inherits pointwise continuity in the phase variable from an ambient
  continuous additive action. -/]
instance continuousConstSMul {G X : Type*} [Group G] [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] (H : Subgroup G) : ContinuousConstSMul H X :=
  ⟨fun h ↦ continuous_const_smul (h : G)⟩

end Subgroup

/-! ### Section 1: Topological Joinings and Furstenberg Disjointness -/

namespace MulAction

/-- A subset $J \subseteq X \times Y$ is a topological joining of the $M$-spaces $X$ and $Y$ if $J$
is closed in $X \times Y$, invariant under the diagonal action of $M$, and projects surjectively
onto both factors ($\mathrm{pr}_1(J) = X$ and $\mathrm{pr}_2(J) = Y$). -/
@[to_additive
  /-- A subset $J \subseteq X \times Y$ is a topological joining of the additive $M$-spaces $X$
  and $Y$ if $J$ is closed in $X \times Y$, invariant under the diagonal additive action of $M$,
  and projects surjectively onto both factors ($\mathrm{pr}_1(J) = X$ and
  $\mathrm{pr}_2(J) = Y$). -/]
def IsTopologicalJoining (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (J : Set (X × Y)) : Prop :=
  IsClosed J ∧ (∀ m : M, m • J ⊆ J) ∧ Prod.fst '' J = Set.univ ∧ Prod.snd '' J = Set.univ

/-- Definitional unfolding of `MulAction.IsTopologicalJoining`. -/
@[to_additive /-- Definitional unfolding of `AddAction.IsTopologicalJoining`. -/]
lemma isTopologicalJoining_def (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (J : Set (X × Y)) :
    IsTopologicalJoining M J =
      (IsClosed J ∧ (∀ m : M, m • J ⊆ J) ∧ Prod.fst '' J = Set.univ ∧ Prod.snd '' J = Set.univ) :=
  rfl

/-- Following Furstenberg, two $M$-actions on topological spaces $X$ and $Y$ are disjoint
($X \perp_M Y$) if `Set.univ` is their unique topological joining in $X \times Y$. -/
@[to_additive
  /-- Following Furstenberg, two additive $M$-actions on topological spaces $X$ and $Y$ are
  disjoint ($X \perp_M Y$) if `Set.univ` is their unique topological joining in $X \times Y$. -/]
def AreDisjoint (M X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [SMul M X]
    [SMul M Y] : Prop :=
  ∀ ⦃J : Set (X × Y)⦄, IsTopologicalJoining M J → J = Set.univ

/-- Definitional unfolding of `MulAction.AreDisjoint`. -/
@[to_additive /-- Definitional unfolding of `AddAction.AreDisjoint`. -/]
lemma areDisjoint_def (M X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [SMul M X]
    [SMul M Y] :
    AreDisjoint M X Y = (∀ ⦃J : Set (X × Y)⦄, IsTopologicalJoining M J → J = Set.univ) := rfl

section JoiningsSMul

variable {M X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SMul M X] [SMul M Y]

/-- Characterization of `MulAction.IsTopologicalJoining` by closedness, diagonal invariance, and
surjective coordinate projections. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddAction.IsTopologicalJoining` by closedness, diagonal additive
  invariance, and surjective coordinate projections. -/]
lemma isTopologicalJoining_iff {J : Set (X × Y)} :
    IsTopologicalJoining M J ↔
      IsClosed J ∧ (∀ m : M, m • J ⊆ J) ∧ Prod.fst '' J = Set.univ ∧ Prod.snd '' J = Set.univ :=
  Iff.rfl

/-- Every topological joining $J \subseteq X \times Y$ is closed in $X \times Y$. -/
@[to_additive /-- Every additive topological joining $J \subseteq X \times Y$ is closed in
$X \times Y$. -/]
theorem IsTopologicalJoining.isClosed {J : Set (X × Y)} (hJ : IsTopologicalJoining M J) :
    IsClosed J := hJ.1

/-- Every topological joining $J \subseteq X \times Y$ is invariant under the diagonal action. -/
@[to_additive
  /-- Every additive topological joining $J \subseteq X \times Y$ is invariant under the diagonal
  additive action. -/]
theorem IsTopologicalJoining.smul_subset {J : Set (X × Y)} (hJ : IsTopologicalJoining M J)
    (m : M) : m • J ⊆ J := hJ.2.1 m

/-- Every topological joining $J \subseteq X \times Y$ projects onto the first coordinate $X$. -/
@[to_additive
  /-- Every additive topological joining $J \subseteq X \times Y$ projects onto the first coordinate
  $X$. -/]
theorem IsTopologicalJoining.image_fst {J : Set (X × Y)} (hJ : IsTopologicalJoining M J) :
    Prod.fst '' J = Set.univ := hJ.2.2.1

/-- Every topological joining $J \subseteq X \times Y$ projects onto the second coordinate $Y$. -/
@[to_additive
  /-- Every additive topological joining $J \subseteq X \times Y$ projects onto the second
  coordinate $Y$. -/]
theorem IsTopologicalJoining.image_snd {J : Set (X × Y)} (hJ : IsTopologicalJoining M J) :
    Prod.snd '' J = Set.univ := hJ.2.2.2

/-- If $X$ is nonempty, every topological joining $J \subseteq X \times Y$ is nonempty. -/
@[to_additive
  /-- If $X$ is nonempty, every additive topological joining $J \subseteq X \times Y$ is
  nonempty. -/]
theorem IsTopologicalJoining.nonempty [Nonempty X] {J : Set (X × Y)}
    (hJ : IsTopologicalJoining M J) : J.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ Prod.fst '' J := hJ.image_fst.symm ▸ Set.mem_univ x
  rcases hx with ⟨p, hpJ, _⟩
  exact ⟨p, hpJ⟩

/-- The product joining `Set.univ` is a topological joining whenever $X$ and $Y$ are nonempty. -/
@[to_additive
  /-- The product joining `Set.univ` is an additive topological joining whenever $X$ and $Y$ are
  nonempty. -/]
theorem isTopologicalJoining_univ [Nonempty X] [Nonempty Y] :
    IsTopologicalJoining M (Set.univ : Set (X × Y)) := by
  refine ⟨isClosed_univ, fun _ ↦ Set.subset_univ _, ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x ↦ let ⟨y⟩ := ‹Nonempty Y›; ⟨(x, y), trivial, rfl⟩
  · exact Set.eq_univ_of_forall fun y ↦ let ⟨x⟩ := ‹Nonempty X›; ⟨(x, y), trivial, rfl⟩

/-- Swapping coordinates sends a topological joining of $X$ and $Y$ to a topological joining of $Y$
and $X$. -/
@[to_additive
  /-- Swapping coordinates sends an additive topological joining of $X$ and $Y$ to an additive
  topological joining of $Y$ and $X$. -/]
theorem IsTopologicalJoining.swap {J : Set (X × Y)} (hJ : IsTopologicalJoining M J) :
    IsTopologicalJoining M (Prod.swap '' J) := by
  refine ⟨(Homeomorph.prodComm X Y).isClosedMap J hJ.isClosed, fun m ↦ ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨p, hpJ, rfl⟩, rfl⟩
    exact ⟨m • p, hJ.smul_subset m ⟨p, hpJ, rfl⟩, rfl⟩
  · rw [← Set.image_comp]
    exact hJ.image_snd
  · rw [← Set.image_comp]
    exact hJ.image_fst

/-- Characterization of `MulAction.AreDisjoint` by uniqueness of the product joining `Set.univ`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddAction.AreDisjoint` by uniqueness of the product joining
  `Set.univ`. -/]
lemma areDisjoint_iff :
    AreDisjoint M X Y ↔ ∀ ⦃J : Set (X × Y)⦄, IsTopologicalJoining M J → J = Set.univ := Iff.rfl

/-- Furstenberg disjointness is symmetric: if $X \perp_M Y$, then $Y \perp_M X$. -/
@[to_additive
  /-- Additive Furstenberg disjointness is symmetric: if $X \perp_M Y$, then $Y \perp_M X$. -/]
theorem AreDisjoint.symm (h : AreDisjoint M X Y) : AreDisjoint M Y X := by
  intro J hJ
  have hswap : Prod.swap '' J = Set.univ := h hJ.swap
  refine Set.eq_univ_of_forall fun p ↦ ?_
  have hp : p.swap ∈ Prod.swap '' J := hswap.symm ▸ Set.mem_univ p.swap
  rcases hp with ⟨q, hqJ, hqp⟩
  have hqp' : q = p := by simpa only [Prod.swap_inj] using congrArg Prod.swap hqp
  rwa [← hqp']

/-- Symmetry equivalence for Furstenberg disjointness: $X \perp_M Y \iff Y \perp_M X$. -/
@[to_additive
  /-- Symmetry equivalence for additive Furstenberg disjointness:
  $X \perp_M Y \iff Y \perp_M X$. -/]
theorem areDisjoint_comm : AreDisjoint M X Y ↔ AreDisjoint M Y X :=
  ⟨AreDisjoint.symm, AreDisjoint.symm⟩

/-- If a Hausdorff $M$-space $X$ is disjoint from itself ($X \perp_M X$), then $X$ has at most one
element (`Subsingleton X`). -/
@[to_additive
  /-- If a Hausdorff additive $M$-space $X$ is disjoint from itself ($X \perp_M X$), then $X$ has
  at most one element (`Subsingleton X`). -/]
theorem subsingleton_of_areDisjoint_self [T2Space X] (h : AreDisjoint M X X) : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  have hdiag : IsTopologicalJoining M (Set.diagonal X) := by
    refine ⟨isClosed_diagonal, fun m ↦ ?_, ?_, ?_⟩
    · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a = b := hab
      subst hab'
      exact rfl
    · exact Set.eq_univ_of_forall fun a ↦ ⟨(a, a), rfl, rfl⟩
    · exact Set.eq_univ_of_forall fun a ↦ ⟨(a, a), rfl, rfl⟩
  have huniv : Set.diagonal X = Set.univ := h hdiag
  have hmem : (x, y) ∈ Set.diagonal X := huniv.symm ▸ Set.mem_univ (x, y)
  exact hmem

end JoiningsSMul

/-- Every $M$-space $X$ is disjoint from any subsingleton $M$-space $Z$. -/
@[to_additive
  /-- Every additive $M$-space $X$ is disjoint from any subsingleton additive $M$-space $Z$. -/]
theorem areDisjoint_of_subsingleton_right (M X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z]
    [Subsingleton Z] [SMul M X] [SMul M Z] : AreDisjoint M X Z := by
  intro J hJ
  refine Set.eq_univ_of_forall fun ⟨x, z⟩ ↦ ?_
  have hx : x ∈ Prod.fst '' J := hJ.image_fst.symm ▸ Set.mem_univ x
  rcases hx with ⟨⟨x', z'⟩, hpJ, hxeq⟩
  dsimp only at hxeq
  subst hxeq
  rwa [Subsingleton.elim z' z] at hpJ

/-- Every subsingleton $M$-space $Z$ is disjoint from any $M$-space $Y$. -/
@[to_additive
  /-- Every subsingleton additive $M$-space $Z$ is disjoint from any additive $M$-space $Y$. -/]
theorem areDisjoint_of_subsingleton_left (M Z Y : Type*) [TopologicalSpace Z] [TopologicalSpace Y]
    [Subsingleton Z] [SMul M Z] [SMul M Y] : AreDisjoint M Z Y :=
  (areDisjoint_of_subsingleton_right M Y Z).symm

/-! ### Section 2: Factor Persistence, Automatic Surjectivity, and Minimal Products -/

section FactorPersistence

/-- Factor descent of minimal actions: if $\pi : X \to Y$ is a continuous surjective
$\varphi$-equivariant map and the action of $M$ on $X$ is minimal, then the action of $N$ on $Y$ is
minimal. -/
@[to_additive
  /-- Factor descent of minimal additive actions: if $\pi : X \to Y$ is a continuous surjective
  $\varphi$-equivariant map and the additive action of $M$ on $X$ is minimal, then the additive
  action of $N$ on $Y$ is minimal. -/]
theorem IsMinimal.of_surjective_equivariant {M N X Y : Type*} [Monoid M] [Monoid N]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction M X] [MulAction N Y]
    [MulAction.IsMinimal M X] {φ : M → N} {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (heq : ∀ m x, π (m • x) = φ m • π x) :
    MulAction.IsMinimal N Y := by
  refine ⟨fun y ↦ dense_iff_inter_open.mpr fun V hVo hVne ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπs y
  obtain ⟨y₀, hy₀V⟩ := hVne
  obtain ⟨x₀, rfl⟩ := hπs y₀
  have hpre_ne : (π ⁻¹' V).Nonempty := ⟨x₀, hy₀V⟩
  obtain ⟨m, hm⟩ := (hVo.preimage hπc).exists_smul_mem M x hpre_ne
  rw [Set.mem_preimage, heq m x] at hm
  exact ⟨φ m • π x, hm, MulAction.mem_orbit (π x) (φ m)⟩

/-- Bundled `MulActionSemiHomClass` version of `MulAction.IsMinimal.of_surjective_equivariant`. -/
@[to_additive
  /-- Bundled `AddActionSemiHomClass` version of
  `AddAction.IsMinimal.of_surjective_equivariant`. -/]
theorem IsMinimal.of_surjective_mulActionSemiHom {M N X Y F : Type*} [Monoid M] [Monoid N]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction M X] [MulAction N Y]
    [MulAction.IsMinimal M X] {φ : M → N} [FunLike F X Y] [MulActionSemiHomClass F φ X Y] (π : F)
    (hπc : Continuous π) (hπs : Function.Surjective π) : MulAction.IsMinimal N Y :=
  IsMinimal.of_surjective_equivariant hπc hπs (map_smulₛₗ π)

/-- If the diagonal action of a monoid $M$ on $X \times Y$ is minimal and $Y$ is nonempty, then the
action of $M$ on the first factor $X$ is minimal. -/
@[to_additive
  /-- If the diagonal action of an additive monoid $M$ on $X \times Y$ is minimal and $Y$ is
  nonempty, then the additive action of $M$ on the first factor $X$ is minimal. -/]
theorem IsMinimal.fst {M X Y : Type*} [Monoid M] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction M X] [MulAction M Y] [MulAction.IsMinimal M (X × Y)] [Nonempty Y] :
    MulAction.IsMinimal M X :=
  IsMinimal.of_surjective_equivariant (M := M) (N := M) (X := X × Y) (Y := X) (φ := id)
    continuous_fst Prod.fst_surjective fun _ _ ↦ rfl

/-- If the diagonal action of a monoid $M$ on $X \times Y$ is minimal and $X$ is nonempty, then the
action of $M$ on the second factor $Y$ is minimal. -/
@[to_additive
  /-- If the diagonal action of an additive monoid $M$ on $X \times Y$ is minimal and $X$ is
  nonempty, then the additive action of $M$ on the second factor $Y$ is minimal. -/]
theorem IsMinimal.snd {M X Y : Type*} [Monoid M] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction M X] [MulAction M Y] [MulAction.IsMinimal M (X × Y)] [Nonempty X] :
    MulAction.IsMinimal M Y :=
  IsMinimal.of_surjective_equivariant (M := M) (N := M) (X := X × Y) (Y := Y) (φ := id)
    continuous_snd Prod.snd_surjective fun _ _ ↦ rfl

/-- Factor descent of almost periodic points: if $\varphi : M \to N$ is a surjective semigroup
homomorphism and $\pi : X \to Y$ is a continuous $\varphi$-equivariant map, then $\pi(x)$ is almost
periodic under $N$ whenever $x$ is almost periodic under $M$. -/
@[to_additive
  /-- Factor descent of additive almost periodic points: if $\varphi : M \to N$ is a surjective
  additive semigroup homomorphism and $\pi : X \to Y$ is a continuous $\varphi$-equivariant map,
  then $\pi(x)$ is almost periodic under $N$ whenever $x$ is almost periodic under $M$. -/]
theorem IsAlmostPeriodicPt.map_of_surjective {M N X Y : Type*} [Semigroup M] [Semigroup N]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul M X] [SMul N Y] {φ : M → N}
    (hφs : Function.Surjective φ) (hφm : ∀ m₁ m₂, φ (m₁ * m₂) = φ m₁ * φ m₂) {π : X → Y}
    (hπc : Continuous π) (heq : ∀ m x, π (m • x) = φ m • π x) {x : X}
    (hx : IsAlmostPeriodicPt M x) : IsAlmostPeriodicPt N (π x) := by
  classical
  rw [isAlmostPeriodicPt_iff] at hx ⊢
  intro V hV
  rcases Set.isSyndeticSet_iff.mp (hx (π ⁻¹' V) (hπc.continuousAt hV)) with ⟨F, hF⟩
  rw [Set.isSyndeticSet_iff]
  refine ⟨F.image φ, fun n ↦ ?_⟩
  obtain ⟨s, rfl⟩ := hφs n
  rcases hF s with ⟨t, htF, hts⟩
  refine ⟨φ t, Finset.mem_image_of_mem φ htF, ?_⟩
  rw [mem_returnTimes_iff, ← hφm, ← heq]
  exact hts

/-- Automatic surjectivity onto minimal Hausdorff targets: every continuous $M$-equivariant map
$\pi : X \to Y$ from a nonempty compact $M$-space $X$ into a minimal Hausdorff $M$-space $Y$ is
surjective. -/
@[to_additive
  /-- Automatic surjectivity onto minimal Hausdorff additive targets: every continuous
  $M$-equivariant map $\pi : X \to Y$ from a nonempty compact additive $M$-space $X$ into a minimal
  Hausdorff additive $M$-space $Y$ is surjective. -/]
theorem surjective_of_isMinimal {M X Y : Type*} [Monoid M] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [TopologicalSpace Y] [T2Space Y] [SMul M X] [MulAction M Y]
    [MulAction.IsMinimal M Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) : Function.Surjective π := by
  have hcl : IsClosed (Set.range π) := (isCompact_range hπc).isClosed
  have hinv : ∀ m : M, m • Set.range π ⊆ Set.range π := by
    rintro m _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨m • x, heq m x⟩
  have huniv : Set.range π = Set.univ :=
    (eq_empty_or_univ_of_smul_invariant_closed M hcl hinv).resolve_left
      (Set.range_nonempty π).ne_empty
  exact Set.range_eq_univ.mp huniv

/-- Bundled `MulActionHomClass` specialization of `MulAction.surjective_of_isMinimal`. -/
@[to_additive
  /-- Bundled `AddActionHomClass` specialization of `AddAction.surjective_of_isMinimal`. -/]
theorem surjective_mulActionHom_of_isMinimal (M : Type*) {X Y F : Type*} [Monoid M]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y]
    [SMul M X] [MulAction M Y] [MulAction.IsMinimal M Y] [FunLike F X Y]
    [MulActionHomClass F M X Y] (π : F) (hπc : Continuous π) : Function.Surjective π :=
  surjective_of_isMinimal (M := M) hπc (map_smul π)

/-- Pushforward of compact minimal sets: if $\varphi : M \to N$ is surjective and $\pi : X \to Y$
is a continuous $\varphi$-equivariant map into a Hausdorff space $Y$ with a pointwise continuous
$N$-action, then $\pi(K)$ is a minimal $N$-set for every compact minimal $M$-set $K \subseteq X$. -/
@[to_additive
  /-- Pushforward of compact additive minimal sets: if $\varphi : M \to N$ is surjective and
  $\pi : X \to Y$ is a continuous $\varphi$-equivariant map into a Hausdorff space $Y$ with a
  pointwise continuous additive $N$-action, then $\pi(K)$ is an additive minimal $N$-set for every
  compact additive minimal $M$-set $K \subseteq X$. -/]
theorem IsMinimalSet.image_of_surjective {M N X Y : Type*} [Monoid M] [Monoid N]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MulAction M X] [ContinuousConstSMul M X]
    [MulAction N Y] [ContinuousConstSMul N Y] {φ : M → N} (hφs : Function.Surjective φ)
    {π : X → Y} (hπc : Continuous π) (heq : ∀ m x, π (m • x) = φ m • π x) {K : Set X}
    (hK : IsMinimalSet M K) (hKcpt : IsCompact K) : IsMinimalSet N (π '' K) := by
  have hcl : IsClosed (π '' K) := (hKcpt.image hπc).isClosed
  have hinv : ∀ n : N, n • (π '' K) ⊆ π '' K := by
    intro n
    obtain ⟨m, rfl⟩ := hφs n
    rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    exact ⟨m • x, hK.smul_mem m hxK, heq m x⟩
  refine isMinimalSet_iff_forall_closure_orbit_eq.mpr ⟨hK.nonempty.image π, hcl, hinv, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  have hsub1 : closure (MulAction.orbit N (π x)) ⊆ π '' K :=
    closure_minimal (orbit_subset_of_smul_subset hinv ⟨x, hxK, rfl⟩) hcl
  refine Set.Subset.antisymm hsub1 ?_
  have horb_eq : π '' MulAction.orbit M x = MulAction.orbit N (π x) := by
    ext y
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      rw [heq m x]
      exact MulAction.mem_orbit (π x) (φ m)
    · rintro ⟨n, rfl⟩
      obtain ⟨m, rfl⟩ := hφs n
      exact ⟨m • x, MulAction.mem_orbit x m, heq m x⟩
  calc π '' K
    _ = π '' closure (MulAction.orbit M x) := by rw [hK.closure_orbit_eq hxK]
    _ ⊆ closure (π '' MulAction.orbit M x) := image_closure_subset_closure_image hπc
    _ = closure (MulAction.orbit N (π x)) := by rw [horb_eq]

/-- **Furstenberg Minimal Product Characterization**: for a nonempty compact Hausdorff space $X$ and
a compact Hausdorff space $Y$ equipped with pointwise continuous minimal actions of a monoid $M$,
the diagonal action of $M$ on $X \times Y$ is minimal if and only if $X$ and $Y$ are
Furstenberg-disjoint ($X \perp_M Y$). -/
@[to_additive isMinimal_prod_iff_areDisjoint
  /-- **Furstenberg Minimal Product Characterization** (additive form): for a nonempty compact
  Hausdorff space $X$ and a compact Hausdorff space $Y$ with pointwise continuous minimal actions
  of an additive monoid $M$, the diagonal action on $X \times Y$ is minimal if and only if
  $X \perp_M Y$. -/]
theorem isMinimal_prod_iff_areDisjoint {M X Y : Type*} [Monoid M] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MulAction M X] [ContinuousConstSMul M X] [MulAction.IsMinimal M X]
    [MulAction M Y] [ContinuousConstSMul M Y] [MulAction.IsMinimal M Y] :
    MulAction.IsMinimal M (X × Y) ↔ AreDisjoint M X Y := by
  refine ⟨fun hmin J hJ ↦ ?_, fun hdisj ↦ ?_⟩
  · exact (eq_empty_or_univ_of_smul_invariant_closed M hJ.isClosed hJ.smul_subset).resolve_left
      hJ.nonempty.ne_empty
  · rw [isMinimal_iff_isClosed_smul_invariant M]
    intro J hJcl hJinv
    refine J.eq_empty_or_nonempty.imp_right fun hJne ↦ hdisj ⟨hJcl, hJinv, ?_, ?_⟩
    · have hcl1 : IsClosed (Prod.fst '' J) := (hJcl.isCompact.image continuous_fst).isClosed
      have hinv1 : ∀ m : M, m • (Prod.fst '' J) ⊆ Prod.fst '' J := by
        rintro m _ ⟨_, ⟨p, hpJ, rfl⟩, rfl⟩
        exact ⟨m • p, hJinv m ⟨p, hpJ, rfl⟩, rfl⟩
      exact (eq_empty_or_univ_of_smul_invariant_closed M hcl1 hinv1).resolve_left
        (hJne.image Prod.fst).ne_empty
    · have hcl2 : IsClosed (Prod.snd '' J) := (hJcl.isCompact.image continuous_snd).isClosed
      have hinv2 : ∀ m : M, m • (Prod.snd '' J) ⊆ Prod.snd '' J := by
        rintro m _ ⟨_, ⟨p, hpJ, rfl⟩, rfl⟩
        exact ⟨m • p, hJinv m ⟨p, hpJ, rfl⟩, rfl⟩
      exact (eq_empty_or_univ_of_smul_invariant_closed M hcl2 hinv2).resolve_left
        (hJne.image Prod.snd).ne_empty

/-- Factor persistence of Furstenberg disjointness on the right: if $X$ is a nonempty compact
Hausdorff minimal $M$-space and $Y$ is a compact Hausdorff minimal $M$-space with $X \perp_M Y$,
and $\pi : Y \to Y'$ is a continuous surjective $M$-equivariant map onto a Hausdorff space $Y'$
with a pointwise continuous $M$-action, then $X \perp_M Y'$. -/
@[to_additive
  /-- Factor persistence of additive Furstenberg disjointness on the right: if $X$ is a nonempty
  compact Hausdorff minimal additive $M$-space and $Y$ is a compact Hausdorff minimal additive
  $M$-space with $X \perp_M Y$, and $\pi : Y \to Y'$ is a continuous surjective $M$-equivariant map
  onto a Hausdorff space $Y'$ with a pointwise continuous additive $M$-action, then
  $X \perp_M Y'$. -/]
theorem AreDisjoint.of_factor_right {M X Y Y' : Type*} [Monoid M] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [TopologicalSpace Y'] [T2Space Y'] [MulAction M X] [ContinuousConstSMul M X]
    [MulAction.IsMinimal M X] [MulAction M Y] [ContinuousConstSMul M Y] [MulAction.IsMinimal M Y]
    [MulAction M Y'] [ContinuousConstSMul M Y'] (hdisj : AreDisjoint M X Y) {π : Y → Y'}
    (hπc : Continuous π) (hπs : Function.Surjective π)
    (heq : ∀ m : M, ∀ y : Y, π (m • y) = m • π y) : AreDisjoint M X Y' := by
  have _ : CompactSpace Y' := hπs.compactSpace hπc
  have _ : MulAction.IsMinimal M Y' :=
    IsMinimal.of_surjective_equivariant (M := M) (N := M) (φ := id) hπc hπs heq
  have _ : MulAction.IsMinimal M (X × Y) := isMinimal_prod_iff_areDisjoint.mpr hdisj
  have hmin' : MulAction.IsMinimal M (X × Y') :=
    IsMinimal.of_surjective_equivariant (M := M) (N := M) (φ := id)
      (π := Prod.map id π) (continuous_id.prodMap hπc) (Function.surjective_id.prodMap hπs)
      fun m ⟨_, y⟩ ↦ Prod.ext rfl (heq m y)
  exact isMinimal_prod_iff_areDisjoint.mp hmin'

/-- Factor persistence of Furstenberg disjointness on the left: if $X$ is a compact Hausdorff
minimal $M$-space and $Y$ is a nonempty compact Hausdorff minimal $M$-space with $X \perp_M Y$,
and $\pi : X \to X'$ is a continuous surjective $M$-equivariant map onto a Hausdorff space $X'$
with a pointwise continuous $M$-action, then $X' \perp_M Y$. -/
@[to_additive
  /-- Factor persistence of additive Furstenberg disjointness on the left: if $X$ is a compact
  Hausdorff minimal additive $M$-space and $Y$ is a nonempty compact Hausdorff minimal additive
  $M$-space with $X \perp_M Y$, and $\pi : X \to X'$ is a continuous surjective $M$-equivariant map
  onto a Hausdorff space $X'$ with a pointwise continuous additive $M$-action, then
  $X' \perp_M Y$. -/]
theorem AreDisjoint.of_factor_left {M X X' Y : Type*} [Monoid M] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace X'] [T2Space X']
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [T2Space Y] [MulAction M X]
    [ContinuousConstSMul M X] [MulAction.IsMinimal M X] [MulAction M X'] [ContinuousConstSMul M X']
    [MulAction M Y] [ContinuousConstSMul M Y] [MulAction.IsMinimal M Y]
    (hdisj : AreDisjoint M X Y) {π : X → X'} (hπc : Continuous π) (hπs : Function.Surjective π)
    (heq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) : AreDisjoint M X' Y :=
  (hdisj.symm.of_factor_right hπc hπs heq).symm

end FactorPersistence

/-! ### Section 3: Finite-Index Subgroup Decomposition of Minimal Group Actions -/

section SubgroupDecomposition

/-- Every subgroup $H \le G$ of finite index admits a finite left-coset transversal $R \subseteq G$
of cardinality at most $[G : H]$ covering $G = \bigcup_{r \in R} r H$. -/
@[to_additive
  /-- Every additive subgroup $H \le G$ of finite index admits a finite left-coset transversal
  $R \subseteq G$ of cardinality at most $[G : H]$ covering $G = \bigcup_{r \in R} (r + H)$. -/]
theorem exists_finset_card_le_index_biUnion_smul_eq_univ (G : Type*) [Group G] (H : Subgroup G)
    [H.FiniteIndex] :
    ∃ R : Finset G, R.card ≤ H.index ∧ (⋃ r ∈ R, (r : G) • (H : Set G)) = Set.univ := by
  classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨Finset.univ.image (fun q : G ⧸ H ↦ Quotient.out q), ?_,
    Set.eq_univ_of_forall fun g ↦ ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact le_rfl
  · let q : G ⧸ H := QuotientGroup.mk g
    have hq : (Quotient.out q)⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q)
    exact Set.mem_iUnion₂.mpr ⟨Quotient.out q,
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, (Quotient.out q)⁻¹ * g, hq,
      mul_inv_cancel_left (Quotient.out q) g⟩

section GroupActionGeneral

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- If $H \trianglelefteq G$ is a normal subgroup, every $G$-translate $g \cdot K$ of a minimal
$H$-set $K \subseteq X$ is again a minimal $H$-set. -/
@[to_additive
  /-- If $H \trianglelefteq G$ is a normal additive subgroup, every $G$-translate $g +_v K$ of an
  additive minimal $H$-set $K \subseteq X$ is again an additive minimal $H$-set. -/]
theorem IsMinimalSet.smul_of_normal {H : Subgroup G} [hN : H.Normal] (g : G) {K : Set X}
    (hK : IsMinimalSet H K) : IsMinimalSet H (g • K) := by
  rw [isMinimalSet_iff]
  refine ⟨hK.nonempty.smul_set, hK.isClosed.smul g, fun h ↦ ?_,
    fun L hLgK hLne hLcl hLinv ↦ ?_⟩
  · rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    change (h : G) • (g • x) ∈ g • K
    have hconj : g⁻¹ * (h : G) * g ∈ H := hN.conj_mem' h.val h.property g
    refine ⟨(g⁻¹ * (h : G) * g) • x, hK.smul_mem ⟨g⁻¹ * (h : G) * g, hconj⟩ hxK, ?_⟩
    simp [mul_smul]
  · have hsub : g⁻¹ • L ⊆ K := by
      rintro _ ⟨y, hyL, rfl⟩
      rcases hLgK hyL with ⟨x, hxK, rfl⟩
      simpa only [inv_smul_smul] using hxK
    have hinv' : ∀ h : H, h • (g⁻¹ • L) ⊆ g⁻¹ • L := by
      intro h
      rintro _ ⟨_, ⟨y, hyL, rfl⟩, rfl⟩
      have hconj : g * (h : G) * g⁻¹ ∈ H := hN.conj_mem h.val h.property g
      have hy' : (⟨g * (h : G) * g⁻¹, hconj⟩ : H) • y ∈ L :=
        hLinv ⟨g * (h : G) * g⁻¹, hconj⟩ ⟨y, hyL, rfl⟩
      refine ⟨(g * (h : G) * g⁻¹) • y, hy', ?_⟩
      change g⁻¹ • ((g * (h : G) * g⁻¹) • y) = (h : G) • (g⁻¹ • y)
      simp [mul_smul]
    have heq : g⁻¹ • L = K := hK.eq_of_subset hsub hLne.smul_set (hLcl.smul g⁻¹) hinv'
    rw [← heq, smul_inv_smul]

/-- **Finite Coset Sweep**: if $G$ acts pointwise continuously and minimally on $X$, $H \le G$ is a
subgroup, $K \subseteq X$ is a minimal $H$-set, and $R \subseteq G$ is a finite set of left-coset
representatives covering $G = \bigcup_{r \in R} r H$, then $\bigcup_{r \in R} r \cdot K = X$. -/
@[to_additive
  /-- **Finite Coset Sweep** (additive form): if $G$ acts pointwise continuously and minimally on
  $X$, $H \le G$ is an additive subgroup, $K \subseteq X$ is an additive minimal $H$-set, and
  $R \subseteq G$ is a finite set covering $G = \bigcup_{r \in R} (r + H)$, then
  $\bigcup_{r \in R} (r +_v K) = X$. -/]
theorem IsMinimalSet.biUnion_smul_eq_univ [MulAction.IsMinimal G X] {H : Subgroup G} {K : Set X}
    (hK : IsMinimalSet H K) {R : Finset G}
    (hR : (⋃ r ∈ R, (r : G) • (H : Set G)) = Set.univ) :
    (⋃ r ∈ R, (r : G) • K) = Set.univ := by
  have h1 : (1 : G) ∈ ⋃ r ∈ R, (r : G) • (H : Set G) := hR.symm ▸ Set.mem_univ 1
  rcases Set.mem_iUnion₂.mp h1 with ⟨r₀, hr₀R, _⟩
  rcases hK.nonempty with ⟨x₀, hx₀⟩
  have hEne : (⋃ r ∈ R, (r : G) • K).Nonempty :=
    ⟨r₀ • x₀, Set.mem_iUnion₂.mpr ⟨r₀, hr₀R, ⟨x₀, hx₀, rfl⟩⟩⟩
  have hEcl : IsClosed (⋃ r ∈ R, (r : G) • K) :=
    R.finite_toSet.isClosed_biUnion fun r _ ↦ hK.isClosed.smul r
  have hEinv : ∀ g : G, g • (⋃ r ∈ R, (r : G) • K) ⊆ ⋃ r ∈ R, (r : G) • K := by
    intro g
    rintro _ ⟨_, hy, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨r, _, x, hxK, rfl⟩
    have hgr : g * r ∈ ⋃ s ∈ R, (s : G) • (H : Set G) := hR.symm ▸ Set.mem_univ (g * r)
    rcases Set.mem_iUnion₂.mp hgr with ⟨s, hsR, h, hhH, hsh⟩
    have hsh' : s * h = g * r := hsh
    refine Set.mem_iUnion₂.mpr ⟨s, hsR, (⟨h, hhH⟩ : H) • x, hK.smul_mem ⟨h, hhH⟩ hxK, ?_⟩
    change s • (h • x) = g • (r • x)
    rw [← mul_smul, ← mul_smul, hsh']
  exact (eq_empty_or_univ_of_smul_invariant_closed G hEcl hEinv).resolve_left hEne.ne_empty

/-- For a finite-index subgroup $H \le G$ under a pointwise continuous minimal $G$-action on $X$,
every minimal $H$-set $K \subseteq X$ sweeps out $X$ along a finite subset $R \subseteq G$ of
cardinality at most $[G : H]$. -/
@[to_additive
  /-- For a finite-index additive subgroup $H \le G$ under a pointwise continuous minimal additive
  $G$-action on $X$, every minimal $H$-set $K \subseteq X$ sweeps out $X$ along a finite subset
  $R \subseteq G$ of cardinality at most $[G : H]$. -/]
theorem IsMinimalSet.exists_finset_biUnion_smul_eq_univ [MulAction.IsMinimal G X]
    {H : Subgroup G} [H.FiniteIndex] {K : Set X} (hK : IsMinimalSet H K) :
    ∃ R : Finset G, R.card ≤ H.index ∧ (⋃ r ∈ R, (r : G) • K) = Set.univ := by
  obtain ⟨R, hRcard, hRcov⟩ := exists_finset_card_le_index_biUnion_smul_eq_univ G H
  exact ⟨R, hRcard, hK.biUnion_smul_eq_univ hRcov⟩

/-- For a finite-index subgroup $H \le G$ under a pointwise continuous minimal $G$-action on $X$,
every minimal $H$-set $K \subseteq X$ has nonempty interior in $X$. -/
@[to_additive
  /-- For a finite-index additive subgroup $H \le G$ under a pointwise continuous minimal additive
  $G$-action on $X$, every additive minimal $H$-set $K \subseteq X$ has nonempty interior in
  $X$. -/]
theorem IsMinimalSet.interior_nonempty_of_finiteIndex [MulAction.IsMinimal G X]
    {H : Subgroup G} [H.FiniteIndex] {K : Set X} (hK : IsMinimalSet H K) :
    (interior K).Nonempty := by
  classical
  have _ : Nonempty X := hK.nonempty.nonempty
  obtain ⟨R, _, hRcov⟩ := hK.exists_finset_biUnion_smul_eq_univ
  let P : ℕ → Prop := fun n ↦ ∃ S : Finset G, S.card = n ∧ (⋃ r ∈ S, (r : G) • K) = Set.univ
  have hP : ∃ n, P n := ⟨R.card, R, rfl, hRcov⟩
  obtain ⟨R₀, hR₀card, hR₀cov⟩ := Nat.find_spec hP
  have hR₀ne : R₀.Nonempty := by
    by_contra hR₀emp
    rw [Finset.not_nonempty_iff_eq_empty] at hR₀emp
    subst hR₀emp
    have : (∅ : Set X) = Set.univ := by simpa using hR₀cov
    exact Set.univ_nonempty.ne_empty this.symm
  obtain ⟨r₀, hr₀⟩ := hR₀ne
  let R' := R₀.erase r₀
  have hlt : R'.card < Nat.find hP := hR₀card ▸ Finset.card_erase_lt_of_mem hr₀
  have hnotcov : (⋃ r ∈ R', (r : G) • K) ≠ Set.univ := fun hcov' ↦
    Nat.find_min hP hlt ⟨R', rfl, hcov'⟩
  let F₀ : Set X := ⋃ r ∈ R', (r : G) • K
  have hF₀cl : IsClosed F₀ :=
    R'.finite_toSet.isClosed_biUnion fun r _ ↦ hK.isClosed.smul r
  have hU₀ne : F₀ᶜ.Nonempty := Set.nonempty_compl.mpr hnotcov
  have hU₀o : IsOpen F₀ᶜ := hF₀cl.isOpen_compl
  have hU₀sub : F₀ᶜ ⊆ r₀ • K := by
    intro y hy
    have hyU : y ∈ ⋃ r ∈ R₀, (r : G) • K := hR₀cov.symm ▸ Set.mem_univ y
    rcases Set.mem_iUnion₂.mp hyU with ⟨r, hrR₀, hyr⟩
    by_cases hrr₀ : r = r₀
    · rwa [hrr₀] at hyr
    · exact False.elim (hy (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_erase.mpr ⟨hrr₀, hrR₀⟩, hyr⟩))
  have hsubK : r₀⁻¹ • F₀ᶜ ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hU₀sub hy with ⟨x, hxK, rfl⟩
    simpa only [inv_smul_smul] using hxK
  exact (hU₀ne.smul_set).mono (interior_maximal hsubK (hU₀o.smul r₀⁻¹))

/-- Under a pointwise continuous minimal $G$-action and a normal finite-index subgroup
$H \trianglelefteq G$, any two minimal $H$-sets $K_0, K \subseteq X$ are $G$-translates of one
another. -/
@[to_additive
  /-- Under a pointwise continuous minimal additive $G$-action and a normal finite-index additive
  subgroup $H \trianglelefteq G$, any two additive minimal $H$-sets $K_0, K \subseteq X$ are
  $G$-translates of one another. -/]
theorem IsMinimalSet.eq_smul_of_finiteIndex_normal [MulAction.IsMinimal G X] {H : Subgroup G}
    [H.FiniteIndex] [H.Normal] {K₀ K : Set X} (hK₀ : IsMinimalSet H K₀)
    (hK : IsMinimalSet H K) : ∃ g : G, K = g • K₀ := by
  obtain ⟨R, _, hRcov⟩ := hK₀.exists_finset_biUnion_smul_eq_univ
  obtain ⟨x, hxK⟩ := hK.nonempty
  have hxU : x ∈ ⋃ r ∈ R, (r : G) • K₀ := hRcov.symm ▸ Set.mem_univ x
  rcases Set.mem_iUnion₂.mp hxU with ⟨r, _, hxr⟩
  refine ⟨r, (hK.eq_or_disjoint (hK₀.smul_of_normal r)).resolve_right ?_⟩
  exact Set.not_disjoint_iff.mpr ⟨x, hxK, hxr⟩

/-- Under a pointwise continuous minimal $G$-action and a normal finite-index subgroup
$H \trianglelefteq G$, every minimal $H$-set $K \subseteq X$ is clopen in $X$. -/
@[to_additive
  /-- Under a pointwise continuous minimal additive $G$-action and a normal finite-index additive
  subgroup $H \trianglelefteq G$, every additive minimal $H$-set $K \subseteq X$ is clopen in
  $X$. -/]
theorem IsMinimalSet.isClopen_of_finiteIndex_normal [MulAction.IsMinimal G X] {H : Subgroup G}
    [H.FiniteIndex] [H.Normal] {K : Set X} (hK : IsMinimalSet H K) : IsClopen K := by
  classical
  obtain ⟨R, _, hRcov⟩ := hK.exists_finset_biUnion_smul_eq_univ
  refine ⟨hK.isClosed, isClosed_compl_iff.mp ?_⟩
  have hcompl : Kᶜ = ⋃ r ∈ R.filter (fun r : G ↦ (r : G) • K ≠ K), (r : G) • K := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter]
    refine ⟨fun hxnotK ↦ ?_, fun ⟨r, ⟨_, hrne⟩, hxr⟩ hxK ↦ hrne ?_⟩
    · have hxU : x ∈ ⋃ r ∈ R, (r : G) • K := hRcov.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.mp hxU with ⟨r, hrR, hxr⟩
      exact ⟨r, ⟨hrR, fun heq ↦ hxnotK (heq ▸ hxr)⟩, hxr⟩
    · exact ((hK.smul_of_normal r).eq_or_disjoint hK).resolve_right
        (Set.not_disjoint_iff.mpr ⟨x, hxr, hxK⟩)
  rw [hcompl]
  exact (R.filter _).finite_toSet.isClosed_biUnion fun r _ ↦ hK.isClosed.smul r

end GroupActionGeneral

section CompactNormalSubgroup

variable {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [MulAction.IsMinimal G X]

/-- On a compact space $X$ with a pointwise continuous minimal $G$-action, a normal finite-index
subgroup $H \trianglelefteq G$ admits only finitely many minimal $H$-sets in $X$. -/
@[to_additive
  /-- On a compact space $X$ with a pointwise continuous minimal additive $G$-action, a normal
  finite-index additive subgroup $H \trianglelefteq G$ admits only finitely many additive minimal
  $H$-sets in $X$. -/]
theorem finite_setOf_isMinimalSet_of_finiteIndex_normal (H : Subgroup G) [H.FiniteIndex]
    [H.Normal] : {K : Set X | IsMinimalSet H K}.Finite := by
  by_cases hne : Nonempty X
  · obtain ⟨K₀, hK₀⟩ := exists_isMinimalSet_univ H X
    obtain ⟨R, _, hRcov⟩ := hK₀.exists_finset_biUnion_smul_eq_univ
    refine (R.finite_toSet.image (fun r : G ↦ r • K₀)).subset fun K hK ↦ ?_
    obtain ⟨x, hxK⟩ := hK.nonempty
    have hxU : x ∈ ⋃ r ∈ R, (r : G) • K₀ := hRcov.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hxU with ⟨r, hrR, hxr⟩
    refine ⟨r, hrR, ((hK₀.smul_of_normal r).eq_or_disjoint hK).resolve_right ?_⟩
    exact Set.not_disjoint_iff.mpr ⟨x, hxr, hxK⟩
  · rw [not_nonempty_iff] at hne
    exact Set.finite_empty.subset fun _ hK ↦ let ⟨x, _⟩ := hK.nonempty; IsEmpty.false x

/-- On a compact space $X$ with a pointwise continuous minimal $G$-action, the number of minimal
$H$-sets of a normal finite-index subgroup $H \trianglelefteq G$ is at most $[G : H]$. -/
@[to_additive
  /-- On a compact space $X$ with a pointwise continuous minimal additive $G$-action, the number of
  additive minimal $H$-sets of a normal finite-index additive subgroup $H \trianglelefteq G$ is at
  most $[G : H]$. -/]
theorem ncard_setOf_isMinimalSet_le_index (H : Subgroup G) [H.FiniteIndex] [H.Normal] :
    {K : Set X | IsMinimalSet H K}.ncard ≤ H.index := by
  by_cases hne : Nonempty X
  · obtain ⟨K₀, hK₀⟩ := exists_isMinimalSet_univ H X
    obtain ⟨R, hRcard, hRcov⟩ := hK₀.exists_finset_biUnion_smul_eq_univ
    have hsub : {K : Set X | IsMinimalSet H K} ⊆ (fun r : G ↦ r • K₀) '' (R : Set G) := by
      intro K hK
      obtain ⟨x, hxK⟩ := hK.nonempty
      have hxU : x ∈ ⋃ r ∈ R, (r : G) • K₀ := hRcov.symm ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.mp hxU with ⟨r, hrR, hxr⟩
      refine ⟨r, hrR, ((hK₀.smul_of_normal r).eq_or_disjoint hK).resolve_right ?_⟩
      exact Set.not_disjoint_iff.mpr ⟨x, hxr, hxK⟩
    calc {K : Set X | IsMinimalSet H K}.ncard
      _ ≤ ((fun r : G ↦ r • K₀) '' (R : Set G)).ncard :=
          Set.ncard_le_ncard hsub (R.finite_toSet.image _)
      _ ≤ (R : Set G).ncard := Set.ncard_image_le R.finite_toSet
      _ = R.card := Set.ncard_coe_finset R
      _ ≤ H.index := hRcard
  · rw [not_nonempty_iff] at hne
    have hemp : {K : Set X | IsMinimalSet H K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hK ↦ let ⟨x, _⟩ := hK.nonempty; IsEmpty.false x
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _

/-- `Nat.card` bound on the collection of minimal $H$-sets for a normal finite-index subgroup
$H \trianglelefteq G$ on a compact minimal $G$-space $X$. -/
@[to_additive
  /-- `Nat.card` bound on the collection of additive minimal $H$-sets for a normal finite-index
  additive subgroup $H \trianglelefteq G$ on a compact minimal additive $G$-space $X$. -/]
theorem natCard_setOf_isMinimalSet_le_index (H : Subgroup G) [H.FiniteIndex] [H.Normal] :
    Nat.card {K : Set X | IsMinimalSet H K} ≤ H.index := by
  rw [Nat.card_coe_set_eq]
  exact ncard_setOf_isMinimalSet_le_index H

/-- On a compact space $X$ with a pointwise continuous minimal $G$-action and a normal finite-index
subgroup $H \trianglelefteq G$, every point $x \in X$ has a minimal $H$-orbit closure
$\overline{\mathcal{O}_H(x)}$. -/
@[to_additive
  /-- On a compact space $X$ with a pointwise continuous minimal additive $G$-action and a normal
  finite-index additive subgroup $H \trianglelefteq G$, every point $x \in X$ has an additive
  minimal $H$-orbit closure $\overline{\mathcal{O}_H(x)}$. -/]
theorem isMinimalSet_closure_orbit_of_finiteIndex_normal (H : Subgroup G) [H.FiniteIndex]
    [H.Normal] (x : X) : IsMinimalSet H (closure (MulAction.orbit H x)) := by
  have _ : Nonempty X := ⟨x⟩
  obtain ⟨K₀, hK₀⟩ := exists_isMinimalSet_univ H X
  obtain ⟨R, _, hRcov⟩ := hK₀.exists_finset_biUnion_smul_eq_univ
  have hxU : x ∈ ⋃ r ∈ R, (r : G) • K₀ := hRcov.symm ▸ Set.mem_univ x
  rcases Set.mem_iUnion₂.mp hxU with ⟨r, _, hxr⟩
  have hrK₀ : IsMinimalSet H (r • K₀) := hK₀.smul_of_normal r
  rwa [hrK₀.closure_orbit_eq hxr]

/-- On a compact space $X$ with a pointwise continuous minimal $G$-action and a normal finite-index
subgroup $H \trianglelefteq G$, the minimal $H$-sets cover $X$ (forming a finite clopen partition).
-/
@[to_additive
  /-- On a compact space $X$ with a pointwise continuous minimal additive $G$-action and a normal
  finite-index additive subgroup $H \trianglelefteq G$, the additive minimal $H$-sets cover $X$
  (forming a finite clopen partition). -/]
theorem sUnion_isMinimalSet_eq_univ_of_finiteIndex_normal (H : Subgroup G) [H.FiniteIndex]
    [H.Normal] : ⋃₀ {K : Set X | IsMinimalSet H K} = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨closure (MulAction.orbit H x),
    isMinimalSet_closure_orbit_of_finiteIndex_normal H x,
    subset_closure (MulAction.mem_orbit_self x)⟩

/-- **Connected Permanence of Minimality**: if $G$ acts pointwise continuously and minimally on a
compact preconnected space $X$, then every normal subgroup $H \trianglelefteq G$ of finite index
also acts minimally on $X$. -/
@[to_additive
  /-- **Connected Permanence of Minimality** (additive form): if an additive group $G$ acts
  pointwise continuously and minimally on a compact preconnected space $X$, then every normal
  additive subgroup $H \trianglelefteq G$ of finite index also acts minimally on $X$. -/]
theorem isMinimal_subgroup_of_finiteIndex_normal [PreconnectedSpace X] (H : Subgroup G)
    [H.FiniteIndex] [H.Normal] : MulAction.IsMinimal H X := by
  refine ⟨fun x ↦ dense_iff_closure_eq.mpr ?_⟩
  have _ : Nonempty X := ⟨x⟩
  have hK : IsMinimalSet H (closure (MulAction.orbit H x)) :=
    isMinimalSet_closure_orbit_of_finiteIndex_normal H x
  exact hK.isClopen_of_finiteIndex_normal.eq_univ hK.nonempty

end CompactNormalSubgroup

end SubgroupDecomposition

end MulAction

/-! ### Section 4: Concrete Disjointness and Finite-Index Subgroup Witnesses -/

section ConcreteWitnesses

namespace AddAction

/-- The additive translation action $n +_v x \coloneqq (n : \mathrm{ZMod}\,k) + x$ of $\mathbb{Z}$
on $\mathrm{ZMod}\,k$. -/
@[instance_reducible]
def zmodShiftAddAction (k : ℕ) : AddAction ℤ (ZMod k) where
  vadd n x := (n : ZMod k) + x
  zero_vadd x := by change ((0 : ℤ) : ZMod k) + x = x; simp
  add_vadd m n x := by
    change ((m + n : ℤ) : ZMod k) + x = (m : ZMod k) + ((n : ZMod k) + x)
    rw [Int.cast_add, add_assoc]

private lemma continuousConstVAdd_zmodShift (k : ℕ) :
    @ContinuousConstVAdd ℤ (ZMod k) _ (zmodShiftAddAction k).toVAdd := by
  let _ : VAdd ℤ (ZMod k) := (zmodShiftAddAction k).toVAdd
  exact ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- For every nonzero modulus $k \ge 1$, the $\mathbb{Z}$-shift action on $\mathrm{ZMod}\,k$ with
the discrete topology is minimal (and transitive). -/
theorem isMinimal_int_zmod (k : ℕ) [NeZero k] :
    @AddAction.IsMinimal ℤ (ZMod k) _ _ (zmodShiftAddAction k) := by
  let _ : AddAction ℤ (ZMod k) := zmodShiftAddAction k
  have _ : AddAction.IsPretransitive ℤ (ZMod k) := by
    refine ⟨fun x y ↦ ⟨(y - x).val, ?_⟩⟩
    change (((y - x).val : ℤ) : ZMod k) + x = y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, sub_add_cancel]
  exact inferInstance

/-- The diagonal $\mathbb{Z}$-shift action on $\mathrm{ZMod}\,2 \times \mathrm{ZMod}\,3$ is minimal
by coprimality of $2$ and $3$. -/
theorem isMinimal_int_zmod_two_prod_three :
    @AddAction.IsMinimal ℤ (ZMod 2 × ZMod 3) _ _
      (@Prod.addAction ℤ (ZMod 2) (ZMod 3) _ (zmodShiftAddAction 2) (zmodShiftAddAction 3)) := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  let _ : AddAction ℤ (ZMod 3) := zmodShiftAddAction 3
  have _ : AddAction.IsPretransitive ℤ (ZMod 2 × ZMod 3) := by
    refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin 6,
        ((m.val : ℤ) : ZMod 2) + x₁ = x₂ ∧ ((m.val : ℤ) : ZMod 3) + y₁ = y₂ := by
      revert x₁ y₁ x₂ y₂
      decide
    exact ⟨m.val, Prod.ext hm.1 hm.2⟩
  exact inferInstance

/-- Coprime cyclic rotations on $\mathrm{ZMod}\,2$ and $\mathrm{ZMod}\,3$ are Furstenberg-disjoint
under $\mathbb{Z}$. -/
theorem areDisjoint_int_zmod_two_three :
    @AddAction.AreDisjoint ℤ (ZMod 2) (ZMod 3) _ _
      (zmodShiftAddAction 2).toVAdd (zmodShiftAddAction 3).toVAdd := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  let _ : AddAction ℤ (ZMod 3) := zmodShiftAddAction 3
  have _ : ContinuousConstVAdd ℤ (ZMod 2) := continuousConstVAdd_zmodShift 2
  have _ : ContinuousConstVAdd ℤ (ZMod 3) := continuousConstVAdd_zmodShift 3
  have _ : AddAction.IsMinimal ℤ (ZMod 2) := isMinimal_int_zmod 2
  have _ : AddAction.IsMinimal ℤ (ZMod 3) := isMinimal_int_zmod 3
  exact AddAction.isMinimal_prod_iff_areDisjoint.mp isMinimal_int_zmod_two_prod_three

/-- The $\mathbb{Z}$-shift action on $\mathrm{ZMod}\,2$ is not disjoint from itself because
$\mathrm{ZMod}\,2$ is Hausdorff and nontrivial. -/
theorem not_areDisjoint_int_zmod_two_self :
    ¬ @AddAction.AreDisjoint ℤ (ZMod 2) (ZMod 2) _ _
      (zmodShiftAddAction 2).toVAdd (zmodShiftAddAction 2).toVAdd := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  intro hdisj
  have hsub : Subsingleton (ZMod 2) := AddAction.subsingleton_of_areDisjoint_self hdisj
  have h01 : (0 : ZMod 2) = 1 := hsub.elim 0 1
  revert h01
  decide

/-- Under the $\mathbb{Z}$-shift action on $\mathrm{ZMod}\,2$, each singleton $\{x\}$ is a minimal
subset for the index-$2$ normal subgroup $2\mathbb{Z} = \mathrm{zmultiples}(2)$. -/
theorem isMinimalSet_singleton_zmultiples_two_zmod_two (x : ZMod 2) :
    @AddAction.IsMinimalSet (AddSubgroup.zmultiples (2 : ℤ)) (ZMod 2) _
      (@AddSubmonoid.vadd ℤ (ZMod 2) _ (zmodShiftAddAction 2).toVAdd
        (AddSubgroup.zmultiples (2 : ℤ)).toAddSubmonoid) {x} := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  refine ⟨Set.singleton_nonempty x, isClosed_discrete {x}, ?_,
    fun L hLx ⟨y, hyL⟩ _ _ ↦ Set.Subset.antisymm hLx ?_⟩
  · rintro ⟨m, hm⟩ _ ⟨z, rfl, rfl⟩
    rcases Int.mem_zmultiples_iff.mp hm with ⟨k, rfl⟩
    change ((2 * k : ℤ) : ZMod 2) + z ∈ ({z} : Set (ZMod 2))
    have hcast : ((2 * k : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    simp [hcast]
  · rintro z rfl
    rwa [← Set.mem_singleton_iff.mp (hLx hyL)]

/-- Every singleton in discrete $\mathrm{ZMod}\,2$ is clopen. -/
theorem isClopen_singleton_zmod_two (x : ZMod 2) : IsClopen ({x} : Set (ZMod 2)) :=
  ⟨isClosed_discrete {x}, isOpen_discrete {x}⟩

/-- Although $\mathbb{Z}$ acts minimally on $\mathrm{ZMod}\,2$ and $2\mathbb{Z}$ is a normal
finite-index subgroup of $\mathbb{Z}$ (`index = 2`), the restricted action of $2\mathbb{Z}$ on
disconnected $\mathrm{ZMod}\,2$ is not minimal, demonstrating that `PreconnectedSpace X` cannot be
omitted in `AddAction.isMinimal_addSubgroup_of_finiteIndex_normal`. -/
theorem not_isMinimal_zmultiples_two_zmod_two :
    ¬ @AddAction.IsMinimal (AddSubgroup.zmultiples (2 : ℤ)) (ZMod 2) _ _
      (@AddSubmonoid.addAction ℤ (ZMod 2) _ (zmodShiftAddAction 2)
        (AddSubgroup.zmultiples (2 : ℤ)).toAddSubmonoid) := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  have _ : ContinuousConstVAdd ℤ (ZMod 2) := continuousConstVAdd_zmodShift 2
  intro hmin
  have huniv : AddAction.IsMinimalSet (AddSubgroup.zmultiples (2 : ℤ))
      (Set.univ : Set (ZMod 2)) :=
    AddAction.isMinimalSet_univ_iff.mpr ⟨inferInstance, hmin⟩
  have hsing := isMinimalSet_singleton_zmultiples_two_zmod_two 0
  have heq : ({(0 : ZMod 2)} : Set (ZMod 2)) = Set.univ :=
    (hsing.eq_or_disjoint huniv).resolve_right
      (Set.not_disjoint_iff.mpr ⟨0, Set.mem_singleton 0, Set.mem_univ 0⟩)
  have h1 : (1 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) := heq.symm ▸ Set.mem_univ 1
  revert h1
  decide

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsTopologicalJoining`: a proper
topological joining (`Set.diagonal (ZMod 2) ≠ Set.univ`) of two copies of `(ℤ, ZMod 2)`. -/
theorem exists_nontrivial_isTopologicalJoining :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y) (J : Set (X × Y)),
        J ≠ Set.univ ∧ AddAction.IsTopologicalJoining G J := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  refine ⟨ℤ, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2, Set.diagonal (ZMod 2), ?_, ?_⟩
  · intro heq
    have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ Set.diagonal (ZMod 2) :=
      heq.symm ▸ Set.mem_univ _
    have hEq : (0 : ZMod 2) = 1 := h01
    revert hEq; decide
  · refine ⟨isClosed_diagonal, fun m ↦ ?_,
      Set.eq_univ_of_forall fun a ↦ ⟨(a, a), rfl, rfl⟩,
      Set.eq_univ_of_forall fun a ↦ ⟨(a, a), rfl, rfl⟩⟩
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    have hab' : a = b := hab
    subst hab'; exact rfl

/-- Negative `[Nontrivial]` separation witness for `AddAction.IsTopologicalJoining`: a nonempty
closed subset of `ZMod 2 × ZMod 2` projecting onto both factors that fails diagonal invariance. -/
theorem exists_nontrivial_not_isTopologicalJoining :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y) (J : Set (X × Y)),
        IsClosed J ∧ Prod.fst '' J = Set.univ ∧ Prod.snd '' J = Set.univ ∧
          ¬ AddAction.IsTopologicalJoining G J := by
  let _ : AddAction ℤ (ZMod 2) := zmodShiftAddAction 2
  let J : Set (ZMod 2 × ZMod 2) := {p | p ≠ (1, 1)}
  refine ⟨ℤ, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2, J, isClosed_discrete J, ?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ ⟨(x, 0), ?_, rfl⟩
    intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.snd h; revert h01; decide
  · refine Set.eq_univ_of_forall fun y ↦ ⟨(0, y), ?_, rfl⟩
    intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst h; revert h01; decide
  · intro hJ
    have h00 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ J := by
      intro h; have h01 : (0 : ZMod 2) = 1 := congrArg Prod.fst h; revert h01; decide
    have h11 : (1 : ℤ) +ᵥ ((0 : ZMod 2), (0 : ZMod 2)) ∈ J := hJ.vadd_subset 1 ⟨_, h00, rfl⟩
    apply h11
    change (((1 : ℤ) : ZMod 2) + 0, ((1 : ℤ) : ZMod 2) + 0) = (1, 1)
    decide

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.AreDisjoint` on two nontrivial
compact Hausdorff minimal spaces (`ZMod 2` and `ZMod 3` under `ℤ`). -/
theorem exists_nontrivial_areDisjoint :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y),
        AddAction.IsMinimal G X ∧ AddAction.IsMinimal G Y ∧ AddAction.AreDisjoint G X Y :=
  ⟨ℤ, ZMod 2, ZMod 3, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2,
    zmodShiftAddAction 3, continuousConstVAdd_zmodShift 3,
    isMinimal_int_zmod 2, isMinimal_int_zmod 3, areDisjoint_int_zmod_two_three⟩

/-- Negative `[Nontrivial]` non-tautology witness for `AddAction.AreDisjoint` on two nontrivial
compact Hausdorff minimal spaces (`ZMod 2` and `ZMod 2` under `ℤ`). -/
theorem exists_nontrivial_not_areDisjoint :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : AddGroup G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
      (_ : AddAction G Y) (_ : ContinuousConstVAdd G Y),
        AddAction.IsMinimal G X ∧ AddAction.IsMinimal G Y ∧ ¬ AddAction.AreDisjoint G X Y :=
  ⟨ℤ, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2,
    isMinimal_int_zmod 2, isMinimal_int_zmod 2, not_areDisjoint_int_zmod_two_self⟩

/-- `[Nontrivial]` sharpness witness showing that preconnectedness cannot be dropped in connected
permanence of minimality: a minimal additive group action on a nontrivial compact Hausdorff space
with a normal finite-index subgroup (`2ℤ ≤ ℤ`) whose restricted action is not minimal. -/
theorem exists_nontrivial_finiteIndex_normal_not_isMinimal :
    ∃ (G X : Type) (_ : Nontrivial X) (_ : AddGroup G) (_ : TopologicalSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : AddAction G X) (_ : ContinuousConstVAdd G X)
      (H : AddSubgroup G) (_ : H.FiniteIndex) (_ : H.Normal),
        AddAction.IsMinimal G X ∧ ¬ AddAction.IsMinimal H X := by
  have hfi : (AddSubgroup.zmultiples (2 : ℤ)).FiniteIndex :=
    ⟨by rw [Int.index_zmultiples]; decide⟩
  exact ⟨ℤ, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    zmodShiftAddAction 2, continuousConstVAdd_zmodShift 2, AddSubgroup.zmultiples (2 : ℤ),
    hfi, inferInstance, isMinimal_int_zmod 2, not_isMinimal_zmultiples_two_zmod_two⟩

end AddAction

namespace MulAction

private lemma isTopologicalJoining_mulActionOfAdd_iff {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [VAdd G X] [VAdd G Y] (J : Set (X × Y)) :
    MulAction.IsTopologicalJoining (Multiplicative G) J ↔ AddAction.IsTopologicalJoining G J := by
  rw [MulAction.isTopologicalJoining_iff, AddAction.isTopologicalJoining_iff]
  exact and_congr_right' <| and_congr
    ⟨fun h g ↦ h (Multiplicative.ofAdd g), fun h g ↦ h (Multiplicative.toAdd g)⟩ Iff.rfl

private lemma areDisjoint_mulActionOfAdd_iff {G X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [VAdd G X] [VAdd G Y] :
    MulAction.AreDisjoint (Multiplicative G) X Y ↔ AddAction.AreDisjoint G X Y := by
  simp only [MulAction.areDisjoint_iff, AddAction.areDisjoint_iff,
    isTopologicalJoining_mulActionOfAdd_iff]

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsTopologicalJoining`: a proper
topological joining (`J ≠ Set.univ`) of two nontrivial compact Hausdorff spaces. -/
theorem exists_nontrivial_isTopologicalJoining :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Group G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y) (J : Set (X × Y)),
        J ≠ Set.univ ∧ MulAction.IsTopologicalJoining G J := by
  obtain ⟨G, X, Y, hX, hY, hG, tX, cX, h2X, tY, cY, h2Y, aX, ccX, aY, ccY, J, hJne, hJ⟩ :=
    AddAction.exists_nontrivial_isTopologicalJoining
  exact ⟨Multiplicative G, X, Y, hX, hY, inferInstance, tX, cX, h2X, tY, cY, h2Y,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    J, hJne, (isTopologicalJoining_mulActionOfAdd_iff J).mpr hJ⟩

/-- Negative `[Nontrivial]` separation witness for `MulAction.IsTopologicalJoining`: a closed
subset projecting onto both factors that fails diagonal invariance. -/
theorem exists_nontrivial_not_isTopologicalJoining :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Group G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y) (J : Set (X × Y)),
        IsClosed J ∧ Prod.fst '' J = Set.univ ∧ Prod.snd '' J = Set.univ ∧
          ¬ MulAction.IsTopologicalJoining G J := by
  obtain ⟨G, X, Y, hX, hY, hG, tX, cX, h2X, tY, cY, h2Y, aX, ccX, aY, ccY,
      J, hJcl, hfst, hsnd, hnJ⟩ := AddAction.exists_nontrivial_not_isTopologicalJoining
  exact ⟨Multiplicative G, X, Y, hX, hY, inferInstance, tX, cX, h2X, tY, cY, h2Y,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    J, hJcl, hfst, hsnd, mt (isTopologicalJoining_mulActionOfAdd_iff J).mp hnJ⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.AreDisjoint` on two nontrivial
compact Hausdorff minimal spaces (`ZMod 2` and `ZMod 3` under `Multiplicative ℤ`). -/
theorem exists_nontrivial_areDisjoint :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Group G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
        MulAction.IsMinimal G X ∧ MulAction.IsMinimal G Y ∧ MulAction.AreDisjoint G X Y := by
  obtain ⟨G, X, Y, hX, hY, hG, tX, cX, h2X, tY, cY, h2Y, aX, ccX, aY, ccY, mX, mY, hdisj⟩ :=
    AddAction.exists_nontrivial_areDisjoint
  exact ⟨Multiplicative G, X, Y, hX, hY, inferInstance, tX, cX, h2X, tY, cY, h2Y,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    isMinimal_multiplicative_iff.mpr mX, isMinimal_multiplicative_iff.mpr mY,
    areDisjoint_mulActionOfAdd_iff.mpr hdisj⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MulAction.AreDisjoint` on two nontrivial
compact Hausdorff minimal spaces (`ZMod 2` and `ZMod 2` under `Multiplicative ℤ`). -/
theorem exists_nontrivial_not_areDisjoint :
    ∃ (G X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y) (_ : Group G)
      (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
        MulAction.IsMinimal G X ∧ MulAction.IsMinimal G Y ∧ ¬ MulAction.AreDisjoint G X Y := by
  obtain ⟨G, X, Y, hX, hY, hG, tX, cX, h2X, tY, cY, h2Y, aX, ccX, aY, ccY, mX, mY, hndisj⟩ :=
    AddAction.exists_nontrivial_not_areDisjoint
  exact ⟨Multiplicative G, X, Y, hX, hY, inferInstance, tX, cX, h2X, tY, cY, h2Y,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    inferInstance, ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    isMinimal_multiplicative_iff.mpr mX, isMinimal_multiplicative_iff.mpr mY,
    mt areDisjoint_mulActionOfAdd_iff.mp hndisj⟩

/-- `[Nontrivial]` sharpness witness for `MulAction.isMinimal_subgroup_of_finiteIndex_normal`: a
minimal multiplicative group action on a nontrivial compact Hausdorff space with a normal
finite-index subgroup whose restricted action is not minimal. -/
theorem exists_nontrivial_finiteIndex_normal_not_isMinimal :
    ∃ (G X : Type) (_ : Nontrivial X) (_ : Group G) (_ : TopologicalSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (H : Subgroup G) (_ : H.FiniteIndex) (_ : H.Normal),
        MulAction.IsMinimal G X ∧ ¬ MulAction.IsMinimal H X := by
  obtain ⟨G, X, hX, hG, tX, cX, h2X, aX, ccX, H, hfi, hnorm, mX, nMH⟩ :=
    AddAction.exists_nontrivial_finiteIndex_normal_not_isMinimal
  let H' : Subgroup (Multiplicative G) := AddSubgroup.toSubgroup H
  have hfi' : H'.FiniteIndex := (AddSubgroup.finiteIndex_toSubgroup_iff H).mpr hfi
  have hnorm' : H'.Normal :=
    ⟨fun n hn g ↦ by
      change Multiplicative.toAdd (g * n * g⁻¹) ∈ H
      rw [toAdd_mul, toAdd_mul, toAdd_inv]
      exact hnorm.conj_mem (Multiplicative.toAdd n) hn (Multiplicative.toAdd g)⟩
  refine ⟨Multiplicative G, X, hX, inferInstance, tX, cX, h2X, inferInstance,
    ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩, H', hfi', hnorm',
    isMinimal_multiplicative_iff.mpr mX, fun hminH' ↦ nMH ⟨fun x ↦ ?_⟩⟩
  refine (hminH'.dense_orbit x).mono ?_
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨Multiplicative.toAdd g, hg⟩, rfl⟩

end MulAction

end ConcreteWitnesses
