module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.GroupTheory.Index

import Mathlib.Data.ZMod.Basic

/-!
# Minimal Invariant Subsets, Syndetic Return Times, and Gottschalk's Theorem

This module develops minimal invariant subsets, syndetic return times, syndetic subgroups, almost
periodic points, Birkhoff's minimal-set existence theorem, and Gottschalk's syndetic return-time
characterization for multiplicative and additive actions on topological spaces. It covers action
return-time and hitting-time sets with bridges to discrete-time `Dynamics.returnTimes`, minimal
closed invariant subsets and orbit-closure characterizations, group characterizations of syndetic
sets and finite-index subgroups, Birkhoff's Zorn existence theorem and Gottschalk's theorem on
compact and regular spaces, and concrete separation witnesses on `ZMod 2` and discrete `ℤ`.

## Main declarations

- `MulAction.returnTimes`, `AddAction.returnTimes`, `MulAction.hittingTimes`,
  `AddAction.hittingTimes`: return-time and pairwise hitting-time sets of left actions.
- `MulAction.IsMinimalSet`, `AddAction.IsMinimalSet`, `MulAction.IsMinimalSet.eq_or_disjoint`,
  `MulAction.IsMinimalSet.closure_orbit_eq`, `MulAction.isMinimalSet_iff_forall_closure_orbit_eq`,
  `MulAction.isMinimalSet_univ_iff`, `AddAction.isMinimalSet_fromIter_iff`: minimal invariant
  subsets and orbit-closure bridges.
- `Set.isSyndeticSet_iff_exists_finset_mul_eq_univ`,
  `Set.isAddSyndeticSet_iff_exists_finset_add_eq_univ`,
  `Subgroup.isSyndeticSet_coe_iff_finiteIndex`,
  `AddSubgroup.isAddSyndeticSet_coe_iff_finiteIndex`: pointwise product and finite-index subgroup
  characterizations of syndeticity.
- `MulAction.IsAlmostPeriodicPt`, `AddAction.IsAlmostPeriodicPt`, `MulAction.almostPeriodicSet`,
  `AddAction.almostPeriodicSet`: almost periodic points and global loci.
- `MulAction.exists_isMinimalSet_of_isCompact_isClosed`,
  `MulAction.exists_isMinimalSet_of_isCompact`, `MulAction.exists_isMinimalSet_univ`: Birkhoff
  minimal-set existence theorems.
- `MulAction.IsMinimalSet.isSyndeticSet_returnTimes_of_isCompact`,
  `MulAction.IsMinimalSet.isAlmostPeriodicPt_of_isCompact`,
  `MulAction.IsAlmostPeriodicPt.isMinimalSet_closure_orbit`,
  `MulAction.isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit`,
  `MulAction.isMinimal_iff_forall_isSyndeticSet_returnTimes`: Gottschalk's syndetic return-time
  theorem and whole-space minimality equivalence.
- `AddAction.not_isAlmostPeriodicPt_int`, `MulAction.exists_nontrivial_isMinimalSet`,
  `MulAction.exists_nontrivial_not_isMinimalSet`, `MulAction.exists_nontrivial_isAlmostPeriodicPt`,
  `MulAction.exists_nontrivial_isMinimal_and_not_isAlmostPeriodicPt`: concrete separation and
  `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped Pointwise Topology

/-! ### Section 1: Action Return-Time and Hitting-Time Sets -/

namespace MulAction

section ReturnAndHittingTimesDefs

/-- The return-time set (or dwelling-time set) $N_M(x, U) = \{m \in M \mid m \cdot x \in U\}$ of a
point $x \in X$ in a target subset $U \subseteq X$ under a left action of $M$ on $X$. -/
@[to_additive
  /-- The return-time set (or dwelling-time set) $N_M(x, U) = \{m \in M \mid m +_v x \in U\}$ of a
  point $x \in X$ in a target subset $U \subseteq X$ under an additive action of $M$ on $X$. -/]
def returnTimes (M : Type*) {X : Type*} [SMul M X] (x : X) (U : Set X) : Set M :=
  {m : M | m • x ∈ U}

/-- Definitional unfolding of `MulAction.returnTimes`. -/
@[to_additive /-- Definitional unfolding of `AddAction.returnTimes`. -/]
lemma returnTimes_def (M : Type*) {X : Type*} [SMul M X] (x : X) (U : Set X) :
    returnTimes M x U = {m : M | m • x ∈ U} := rfl

/-- Return times into an intersection $U \cap V$ coincide with the intersection of the individual
return-time sets. -/
@[to_additive (attr := simp)
  /-- Additive return times into an intersection $U \cap V$ coincide with the intersection of the
  individual return-time sets. -/]
theorem returnTimes_inter (M : Type*) {X : Type*} [SMul M X] (x : X) (U V : Set X) :
    returnTimes M x (U ∩ V) = returnTimes M x U ∩ returnTimes M x V := rfl

/-- Return times into `Set.univ` equal all of $M$. -/
@[to_additive (attr := simp) /-- Additive return times into `Set.univ` equal all of $M$. -/]
theorem returnTimes_univ (M : Type*) {X : Type*} [SMul M X] (x : X) :
    returnTimes M x Set.univ = Set.univ := Set.eq_univ_of_forall fun _ ↦ trivial

/-- Return times into the empty set are empty. -/
@[to_additive (attr := simp) /-- Additive return times into the empty set are empty. -/]
theorem returnTimes_empty (M : Type*) {X : Type*} [SMul M X] (x : X) :
    returnTimes M x ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ h

/-- The hitting-time set $N_M(U, V) = \{m \in M \mid (m \cdot U) \cap V \neq \emptyset\}$ from a
source subset $U \subseteq X$ into a target subset $V \subseteq X$ under a left action of $M$. -/
@[to_additive
  /-- The hitting-time set $N_M(U, V) = \{m \in M \mid (m +_v U) \cap V \neq \emptyset\}$ from a
  source subset $U \subseteq X$ into a target subset $V \subseteq X$ under an additive action of
  $M$. -/]
def hittingTimes (M : Type*) {X : Type*} [SMul M X] (U V : Set X) : Set M :=
  {m : M | (m • U ∩ V).Nonempty}

/-- Definitional unfolding of `MulAction.hittingTimes`. -/
@[to_additive /-- Definitional unfolding of `AddAction.hittingTimes`. -/]
lemma hittingTimes_def (M : Type*) {X : Type*} [SMul M X] (U V : Set X) :
    hittingTimes M U V = {m : M | (m • U ∩ V).Nonempty} := rfl

end ReturnAndHittingTimesDefs

section ReturnAndHittingTimesSMul

variable {M X : Type*} [SMul M X]

/-- Membership characterization of `MulAction.returnTimes`: $m \in N_M(x, U)$ iff
$m \cdot x \in U$. -/
@[to_additive (attr := simp, grind =)
  /-- Membership characterization of `AddAction.returnTimes`: $m \in N_M(x, U)$ iff
  $m +_v x \in U$. -/]
lemma mem_returnTimes_iff {x : X} {U : Set X} {m : M} :
    m ∈ returnTimes M x U ↔ m • x ∈ U := Iff.rfl

/-- Return-time sets are monotone in the target subset $U \subseteq X$. -/
@[to_additive /-- Additive return-time sets are monotone in the target subset $U \subseteq X$. -/]
theorem returnTimes_mono {x : X} {U V : Set X} (hUV : U ⊆ V) :
    returnTimes M x U ⊆ returnTimes M x V := fun _ hm ↦ hUV hm

/-- Membership characterization of `MulAction.hittingTimes`: $m \in N_M(U, V)$ iff
$(m \cdot U) \cap V$ is nonempty. -/
@[to_additive (attr := simp, grind =)
  /-- Membership characterization of `AddAction.hittingTimes`: $m \in N_M(U, V)$ iff
  $(m +_v U) \cap V$ is nonempty. -/]
lemma mem_hittingTimes_iff {U V : Set X} {m : M} :
    m ∈ hittingTimes M U V ↔ (m • U ∩ V).Nonempty := Iff.rfl

/-- Preimage characterization of `MulAction.hittingTimes`: $m \in N_M(U, V)$ if and only if
$U \cap \{x \in X \mid m \cdot x \in V\}$ is nonempty. -/
@[to_additive
  /-- Preimage characterization of `AddAction.hittingTimes`: $m \in N_M(U, V)$ if and only if
  $U \cap \{x \in X \mid m +_v x \in V\}$ is nonempty. -/]
theorem mem_hittingTimes_iff_preimage {U V : Set X} {m : M} :
    m ∈ hittingTimes M U V ↔ (U ∩ (m • ·) ⁻¹' V).Nonempty :=
  Set.image_inter_nonempty_iff

/-- Hitting-time sets are monotone in both the source subset $U$ and target subset $V$. -/
@[to_additive
  /-- Additive hitting-time sets are monotone in both the source subset $U$ and target subset
  $V$. -/]
theorem hittingTimes_mono {U₁ U₂ V₁ V₂ : Set X} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    hittingTimes M U₁ V₁ ⊆ hittingTimes M U₂ V₂ :=
  fun _ hm ↦ hm.mono (Set.inter_subset_inter (Set.smul_set_mono hU) hV)

end ReturnAndHittingTimesSMul

/-- Hitting times from a singleton $\{x\}$ into $U$ coincide with `MulAction.returnTimes` $M$ $x$
$U$. -/
@[to_additive (attr := simp)
  /-- Additive hitting times from a singleton $\{x\}$ into $U$ coincide with `AddAction.returnTimes`
  $M$ $x$ $U$. -/]
theorem hittingTimes_singleton_left (M : Type*) {X : Type*} [SMul M X] (x : X) (U : Set X) :
    hittingTimes M {x} U = returnTimes M x U := by ext; simp

section ReturnTimesMonoid

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- In a monoid action, the identity element $1 \in M$ belongs to `MulAction.returnTimes` $M$ $x$
$U$ if and only if $x \in U$. -/
@[to_additive
  /-- In an additive monoid action, $0 \in M$ belongs to `AddAction.returnTimes` $M$ $x$ $U$ if and
  only if $x \in U$. -/]
theorem one_mem_returnTimes_iff {x : X} {U : Set X} :
    (1 : M) ∈ returnTimes M x U ↔ x ∈ U := by simp

/-- Right-translation preimage law for return times in a monoid action:
$N_M(m \cdot x, U) = \{s \in M \mid s m \in N_M(x, U)\}$. -/
@[to_additive
  /-- Right-translation preimage law for return times in an additive monoid action:
  $N_M(m +_v x, U) = \{s \in M \mid s + m \in N_M(x, U)\}$. -/]
theorem returnTimes_smul (m : M) (x : X) (U : Set X) :
    returnTimes M (m • x) U = (· * m) ⁻¹' returnTimes M x U := by ext; simp [mul_smul]

end ReturnTimesMonoid

end MulAction

namespace AddAction

section DiscreteTimeReturnBridge

variable {X : Type*} [TopologicalSpace X]

/-- For the additive $\mathbb{N}$-action generated by iterating a continuous self-map $f : X \to X$
via `Flow.fromIter`, `AddAction.returnTimes` coincides with `Dynamics.returnTimes`. -/
theorem returnTimes_fromIter {f : X → X} (hf : Continuous f) (x : X) (U : Set X) :
    @AddAction.returnTimes ℕ X (Flow.fromIter hf).toAddAction.toVAdd x U =
      Dynamics.returnTimes f x U := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  ext n; rw [AddAction.mem_returnTimes_iff, Dynamics.mem_returnTimes_iff]; rfl

/-- For the additive $\mathbb{N}$-action generated by iterating a continuous self-map $f : X \to X$
via `Flow.fromIter`, `AddAction.hittingTimes` coincides with `Dynamics.hittingTimes`. -/
theorem hittingTimes_fromIter {f : X → X} (hf : Continuous f) (U V : Set X) :
    @AddAction.hittingTimes ℕ X (Flow.fromIter hf).toAddAction.toVAdd U V =
      Dynamics.hittingTimes f U V := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  ext n; rw [AddAction.mem_hittingTimes_iff, Dynamics.mem_hittingTimes_iff]; rfl

end DiscreteTimeReturnBridge

end AddAction

/-! ### Section 2: Minimal Invariant Subsets -/

namespace MulAction

/-- A subset $K \subseteq X$ is a minimal $M$-set (or minimal closed $M$-invariant subset) if $K$
is nonempty, closed in $X$, and $M$-invariant ($m \cdot K \subseteq K$ for all $m \in M$), and
every nonempty closed $M$-invariant subset $L \subseteq K$ equals $K$. -/
@[to_additive
  /-- A subset $K \subseteq X$ is an additive minimal $M$-set (or minimal closed $M$-invariant
  subset) if $K$ is nonempty, closed in $X$, and $M$-invariant ($m +_v K \subseteq K$ for all
  $m \in M$), and every nonempty closed $M$-invariant subset $L \subseteq K$ equals $K$. -/]
def IsMinimalSet (M : Type*) {X : Type*} [TopologicalSpace X] [SMul M X] (K : Set X) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m • K ⊆ K) ∧
    ∀ ⦃L : Set X⦄, L ⊆ K → L.Nonempty → IsClosed L → (∀ m : M, m • L ⊆ L) → L = K

/-- Definitional unfolding of `MulAction.IsMinimalSet`. -/
@[to_additive /-- Definitional unfolding of `AddAction.IsMinimalSet`. -/]
lemma isMinimalSet_def (M : Type*) {X : Type*} [TopologicalSpace X] [SMul M X] (K : Set X) :
    IsMinimalSet M K =
      (K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m • K ⊆ K) ∧
        ∀ ⦃L : Set X⦄, L ⊆ K → L.Nonempty → IsClosed L → (∀ m : M, m • L ⊆ L) → L = K) := rfl

section MinimalSetsSMul

variable {M X : Type*} [TopologicalSpace X] [SMul M X]

/-- Characterization of `MulAction.IsMinimalSet` by nonemptiness, closedness, invariance, and
minimality among nonempty closed invariant subsets. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddAction.IsMinimalSet` by nonemptiness, closedness, invariance, and
  minimality among nonempty closed invariant subsets. -/]
lemma isMinimalSet_iff {K : Set X} :
    IsMinimalSet M K ↔
      K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m • K ⊆ K) ∧
        ∀ ⦃L : Set X⦄, L ⊆ K → L.Nonempty → IsClosed L → (∀ m : M, m • L ⊆ L) → L = K := Iff.rfl

/-- Every minimal $M$-set is nonempty. -/
@[to_additive /-- Every additive minimal $M$-set is nonempty. -/]
theorem IsMinimalSet.nonempty {K : Set X} (hK : IsMinimalSet M K) : K.Nonempty := hK.1

/-- Every minimal $M$-set is closed in $X$. -/
@[to_additive /-- Every additive minimal $M$-set is closed in $X$. -/]
theorem IsMinimalSet.isClosed {K : Set X} (hK : IsMinimalSet M K) : IsClosed K := hK.2.1

/-- Every minimal $M$-set satisfies $m \cdot K \subseteq K$ for all $m \in M$. -/
@[to_additive
  /-- Every additive minimal $M$-set satisfies $m +_v K \subseteq K$ for all $m \in M$. -/]
theorem IsMinimalSet.smul_subset {K : Set X} (hK : IsMinimalSet M K) (m : M) : m • K ⊆ K :=
  hK.2.2.1 m

/-- Every minimal $M$-set is closed under scalar action by each $m \in M$. -/
@[to_additive /-- Every additive minimal $M$-set is closed under additive action by each
$m \in M$. -/]
theorem IsMinimalSet.smul_mem {K : Set X} (hK : IsMinimalSet M K) (m : M) {x : X} (hx : x ∈ K) :
    m • x ∈ K :=
  hK.smul_subset m ⟨x, hx, rfl⟩

/-- Any nonempty closed $M$-invariant subset $L \subseteq K$ of a minimal $M$-set $K$ equals $K$. -/
@[to_additive
  /-- Any nonempty closed $M$-invariant subset $L \subseteq K$ of an additive minimal $M$-set $K$
  equals $K$. -/]
theorem IsMinimalSet.eq_of_subset {K L : Set X} (hK : IsMinimalSet M K) (hLK : L ⊆ K)
    (hLne : L.Nonempty) (hLcl : IsClosed L) (hLinv : ∀ m : M, m • L ⊆ L) : L = K :=
  hK.2.2.2 hLK hLne hLcl hLinv

/-- Two minimal $M$-sets $K_1, K_2 \subseteq X$ are either equal or disjoint. -/
@[to_additive /-- Two additive minimal $M$-sets $K_1, K_2 \subseteq X$ are either equal or
disjoint. -/]
theorem IsMinimalSet.eq_or_disjoint {K₁ K₂ : Set X} (hK₁ : IsMinimalSet M K₁)
    (hK₂ : IsMinimalSet M K₂) : K₁ = K₂ ∨ Disjoint K₁ K₂ := by
  by_cases hdisj : Disjoint K₁ K₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hcl : IsClosed (K₁ ∩ K₂) := hK₁.isClosed.inter hK₂.isClosed
    have hinv : ∀ m : M, m • (K₁ ∩ K₂) ⊆ K₁ ∩ K₂ := fun m ↦
      Set.smul_set_inter_subset.trans (Set.inter_subset_inter (hK₁.smul_subset m)
        (hK₂.smul_subset m))
    have heq₁ : K₁ ∩ K₂ = K₁ := hK₁.eq_of_subset Set.inter_subset_left hdisj hcl hinv
    have heq₂ : K₁ ∩ K₂ = K₂ := hK₂.eq_of_subset Set.inter_subset_right hdisj hcl hinv
    exact Or.inl (heq₁.symm.trans heq₂)

end MinimalSetsSMul

section OrbitSubset

variable {M X : Type*} [Monoid M] [MulAction M X]

/-- If $K \subseteq X$ is $M$-invariant and $x \in K$, then the $M$-orbit of $x$ is contained in
$K$. -/
@[to_additive
  /-- If $K \subseteq X$ is $M$-invariant under an additive action and $x \in K$, then the
  $M$-orbit of $x$ is contained in $K$. -/]
theorem orbit_subset_of_smul_subset {K : Set X} (hKinv : ∀ m : M, m • K ⊆ K) {x : X}
    (hx : x ∈ K) : MulAction.orbit M x ⊆ K := by
  rintro _ ⟨m, rfl⟩; exact hKinv m ⟨x, hx, rfl⟩

end OrbitSubset

section MinimalSetsOfOrbitClosure

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X]

/-- If $K \subseteq X$ is nonempty, closed, and $M$-invariant, and every point $x \in K$ has orbit
closure equal to $K$, then $K$ is a minimal $M$-set. -/
@[to_additive
  /-- If $K \subseteq X$ is nonempty, closed, and $M$-invariant under an additive action, and every
  point $x \in K$ has orbit closure equal to $K$, then $K$ is an additive minimal $M$-set. -/]
theorem isMinimalSet_of_forall_closure_orbit_eq {K : Set X} (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKinv : ∀ m : M, m • K ⊆ K)
    (horb : ∀ x ∈ K, closure (MulAction.orbit M x) = K) : IsMinimalSet M K := by
  refine ⟨hKne, hKcl, hKinv, fun L hLK ⟨x, hxL⟩ hLcl hLinv ↦ Set.Subset.antisymm hLK ?_⟩
  rw [← horb x (hLK hxL)]
  exact closure_minimal (orbit_subset_of_smul_subset hLinv hxL) hLcl

end MinimalSetsOfOrbitClosure

section MinimalSetsMonoid

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X] [ContinuousConstSMul M X]

/-- For a pointwise continuous monoid action of $M$ on $X$, the orbit closure
$\overline{\mathcal{O}_M(x)}$ equals $K$ for every point $x \in K$ of a minimal $M$-set $K$. -/
@[to_additive
  /-- For a pointwise continuous additive monoid action of $M$ on $X$, the orbit closure
  $\overline{\mathcal{O}_M(x)}$ equals $K$ for every point $x \in K$ of an additive minimal
  $M$-set $K$. -/]
theorem IsMinimalSet.closure_orbit_eq {K : Set X} (hK : IsMinimalSet M K) {x : X} (hx : x ∈ K) :
    closure (MulAction.orbit M x) = K :=
  hK.eq_of_subset (closure_minimal (orbit_subset_of_smul_subset hK.smul_subset hx) hK.isClosed)
    (MulAction.nonempty_orbit x).closure isClosed_closure fun m ↦ smul_closure_orbit_subset m x

/-- Orbit-closure characterization of `MulAction.IsMinimalSet` for a pointwise continuous monoid
action: $K \subseteq X$ is a minimal $M$-set if and only if $K$ is nonempty, closed, $M$-invariant,
and satisfies $\overline{\mathcal{O}_M(x)} = K$ for every $x \in K$. -/
@[to_additive
  /-- Orbit-closure characterization of `AddAction.IsMinimalSet` for a pointwise continuous
  additive monoid action: $K \subseteq X$ is an additive minimal $M$-set if and only if $K$ is
  nonempty, closed, $M$-invariant, and satisfies $\overline{\mathcal{O}_M(x)} = K$ for every
  $x \in K$. -/]
theorem isMinimalSet_iff_forall_closure_orbit_eq {K : Set X} :
    IsMinimalSet M K ↔
      K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m • K ⊆ K) ∧
        ∀ x ∈ K, closure (MulAction.orbit M x) = K :=
  ⟨fun hK ↦ ⟨hK.nonempty, hK.isClosed, hK.smul_subset, fun _ hx ↦ hK.closure_orbit_eq hx⟩,
    fun ⟨hKne, hKcl, hKinv, horb⟩ ↦ isMinimalSet_of_forall_closure_orbit_eq hKne hKcl hKinv horb⟩

/-- Whole-space minimality bridge: for a pointwise continuous monoid action of $M$ on $X$, the
ambient space `Set.univ` is a minimal $M$-set if and only if $X$ is nonempty and the action is
minimal (`MulAction.IsMinimal M X`). -/
@[to_additive
  /-- Whole-space minimality bridge: for a pointwise continuous additive monoid action of $M$ on
  $X$, the ambient space `Set.univ` is a minimal $M$-set if and only if $X$ is nonempty and the
  action is minimal (`AddAction.IsMinimal M X`). -/]
theorem isMinimalSet_univ_iff :
    IsMinimalSet M (Set.univ : Set X) ↔ Nonempty X ∧ MulAction.IsMinimal M X := by
  rw [isMinimalSet_iff_forall_closure_orbit_eq]
  simp only [Set.nonempty_iff_univ_nonempty, isClosed_univ, Set.subset_univ, implies_true,
    Set.mem_univ, forall_const, ← dense_iff_closure_eq, true_and]
  exact and_congr_right' ⟨fun h ↦ ⟨h⟩, fun h x ↦ h.dense_orbit x⟩

end MinimalSetsMonoid

end MulAction

namespace AddAction

section DiscreteTimeMinimalBridge

variable {X : Type*} [TopologicalSpace X]

private lemma forall_vadd_subset_fromIter_iff {f : X → X} (hf : Continuous f) (S : Set X) :
    (∀ n : ℕ, @VAdd.vadd ℕ (Set X)
      (@Set.vaddSet ℕ X (Flow.fromIter hf).toAddAction.toVAdd) n S ⊆ S) ↔ Set.MapsTo f S S := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  refine ⟨fun h x hx ↦ h 1 ⟨x, hx, rfl⟩, fun h n ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact h.iterate n hx

/-- Discrete-time bridge: for the additive $\mathbb{N}$-action generated by iterating a continuous
map $f : X \to X$ via `Flow.fromIter`, a subset $K \subseteq X$ satisfies `AddAction.IsMinimalSet`
if and only if $K$ is a minimal closed $f$-invariant subset (`Dynamics.IsMinimalSubset f K`). -/
theorem isMinimalSet_fromIter_iff {f : X → X} (hf : Continuous f) {K : Set X} :
    @AddAction.IsMinimalSet ℕ X _ (Flow.fromIter hf).toAddAction.toVAdd K ↔
      Dynamics.IsMinimalSubset f K := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  rw [AddAction.isMinimalSet_iff, Dynamics.isMinimalSubset_iff]
  refine and_congr_right' <| and_congr_right' <| and_congr
    (forall_vadd_subset_fromIter_iff hf K) ?_
  exact forall_congr' fun L ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ imp_congr_left (forall_vadd_subset_fromIter_iff hf L)

end DiscreteTimeMinimalBridge

end AddAction

/-! ### Section 3: Syndetic Subgroups and Pointwise Group Characterizations -/

section SyndeticGroupsAndSubgroups

namespace Set

/-- Pointwise characterization of syndetic subsets in a group $G$: a subset $A \subseteq G$ is
syndetic if and only if there exists a finite subset $F \subseteq G$ such that $F \cdot A = G$. -/
@[to_additive isAddSyndeticSet_iff_exists_finset_add_eq_univ
  /-- Pointwise characterization of additively syndetic subsets in an additive group $G$: a subset
  $A \subseteq G$ is additively syndetic if and only if there exists a finite subset $F \subseteq G$
  such that $F + A = G$. -/]
theorem isSyndeticSet_iff_exists_finset_mul_eq_univ {G : Type*} [Group G] {A : Set G} :
    Set.IsSyndeticSet A ↔ ∃ F : Finset G, (F : Set G) * A = Set.univ := by
  rw [Set.isSyndeticSet_iff]
  refine ⟨fun ⟨E, hE⟩ ↦ ⟨E.map (Equiv.inv G).toEmbedding, ?_⟩,
    fun ⟨F, hF⟩ ↦ ⟨F.map (Equiv.inv G).toEmbedding, fun g ↦ ?_⟩⟩
  · refine Set.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨t, htE, htg⟩ := hE g
    exact ⟨t⁻¹, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, htE, rfl⟩),
      t * g, htg, inv_mul_cancel_left t g⟩
  · have hg : g ∈ (F : Set G) * A := hF.symm ▸ Set.mem_univ g
    rcases Set.mem_mul.mp hg with ⟨f, hfF, a, haA, rfl⟩
    exact ⟨f⁻¹, Finset.mem_map.mpr ⟨f, Finset.mem_coe.mp hfF, rfl⟩,
      by rwa [inv_mul_cancel_left]⟩

end Set

namespace Subgroup

/-- A subgroup $H \le G$ is syndetic as a subset of $G$ if and only if $H$ has finite index in $G$
(`H.FiniteIndex`). -/
@[to_additive isAddSyndeticSet_coe_iff_finiteIndex
  /-- An additive subgroup $H \le G$ is additively syndetic as a subset of $G$ if and only if $H$
  has finite index in $G$ (`H.FiniteIndex`). -/]
theorem isSyndeticSet_coe_iff_finiteIndex {G : Type*} [Group G] (H : Subgroup G) :
    Set.IsSyndeticSet (H : Set G) ↔ H.FiniteIndex := by
  rw [Set.isSyndeticSet_iff, H.finiteIndex_iff_finite_quotient]
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · refine Finite.of_surjective (fun t : F ↦ QuotientGroup.mk (s := H) (t : G)⁻¹) fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨t, htF, htg⟩ := hF g
    refine ⟨⟨t, htF⟩, QuotientGroup.eq.mpr ?_⟩
    simpa only [inv_inv, SetLike.mem_coe] using htg
  · classical
    cases nonempty_fintype (G ⧸ H)
    refine ⟨Finset.univ.image (fun q : G ⧸ H ↦ (Quotient.out q)⁻¹), fun g ↦ ?_⟩
    let q : G ⧸ H := QuotientGroup.mk g
    refine ⟨(Quotient.out q)⁻¹, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
      SetLike.mem_coe.mpr (QuotientGroup.eq.mp (Quotient.out_eq q))⟩

end Subgroup

end SyndeticGroupsAndSubgroups

/-! ### Section 4: Almost Periodic Points and the Birkhoff–Gottschalk Theorem -/

namespace MulAction

/-- A point $x \in X$ is almost periodic (or uniformly recurrent) under a semigroup $M$ acting on
$X$ if for every neighborhood $U \in \mathcal{N}(x)$, the return-time set $N_M(x, U)$ is syndetic
in $M$. -/
@[to_additive
  /-- A point $x \in X$ is almost periodic (or uniformly recurrent) under an additive semigroup $M$
  acting on $X$ if for every neighborhood $U \in \mathcal{N}(x)$, the return-time set $N_M(x, U)$
  is additively syndetic in $M$. -/]
def IsAlmostPeriodicPt (M : Type*) {X : Type*} [Semigroup M] [TopologicalSpace X] [SMul M X]
    (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, Set.IsSyndeticSet (returnTimes M x U)

/-- Definitional unfolding of `MulAction.IsAlmostPeriodicPt`. -/
@[to_additive /-- Definitional unfolding of `AddAction.IsAlmostPeriodicPt`. -/]
lemma isAlmostPeriodicPt_def (M : Type*) {X : Type*} [Semigroup M] [TopologicalSpace X] [SMul M X]
    (x : X) :
    IsAlmostPeriodicPt M x = (∀ U ∈ 𝓝 x, Set.IsSyndeticSet (returnTimes M x U)) := rfl

/-- The locus $\mathrm{AP}_M(X) = \{x \in X \mid \text{$x$ is almost periodic under $M$}\}$ of all
almost periodic points in $X$. -/
@[to_additive
  /-- The locus $\mathrm{AP}_M(X) = \{x \in X \mid \text{$x$ is almost periodic under $M$}\}$ of
  all almost periodic points in $X$ under an additive semigroup $M$. -/]
def almostPeriodicSet (M X : Type*) [Semigroup M] [TopologicalSpace X] [SMul M X] : Set X :=
  {x : X | IsAlmostPeriodicPt M x}

/-- Definitional unfolding of `MulAction.almostPeriodicSet`. -/
@[to_additive /-- Definitional unfolding of `AddAction.almostPeriodicSet`. -/]
lemma almostPeriodicSet_def (M X : Type*) [Semigroup M] [TopologicalSpace X] [SMul M X] :
    almostPeriodicSet M X = {x : X | IsAlmostPeriodicPt M x} := rfl

section AlmostPeriodicSemigroup

variable {M X : Type*} [Semigroup M] [TopologicalSpace X] [SMul M X]

/-- Characterization of `MulAction.IsAlmostPeriodicPt` by syndeticity of neighborhood return
times. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddAction.IsAlmostPeriodicPt` by additive syndeticity of neighborhood
  return times. -/]
lemma isAlmostPeriodicPt_iff {x : X} :
    IsAlmostPeriodicPt M x ↔ ∀ U ∈ 𝓝 x, Set.IsSyndeticSet (returnTimes M x U) := Iff.rfl

/-- Open-neighborhood characterization of `MulAction.IsAlmostPeriodicPt`: $x \in X$ is almost
periodic under $M$ if and only if $N_M(x, U)$ is syndetic for every open neighborhood $U$ of $x$. -/
@[to_additive
  /-- Open-neighborhood characterization of `AddAction.IsAlmostPeriodicPt`: $x \in X$ is almost
  periodic under $M$ if and only if $N_M(x, U)$ is additively syndetic for every open neighborhood
  $U$ of $x$. -/]
theorem isAlmostPeriodicPt_iff_isOpen {x : X} :
    IsAlmostPeriodicPt M x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → Set.IsSyndeticSet (returnTimes M x U) := by
  refine ⟨fun hx U hUo hxU ↦ hx U (hUo.mem_nhds hxU), fun hx U hU ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  exact (hx V hVo hxV).mono (returnTimes_mono hVU)

/-- Membership characterization of `MulAction.almostPeriodicSet`. -/
@[to_additive (attr := simp, grind =)
  /-- Membership characterization of `AddAction.almostPeriodicSet`. -/]
lemma mem_almostPeriodicSet_iff {x : X} :
    x ∈ almostPeriodicSet M X ↔ IsAlmostPeriodicPt M x := Iff.rfl

end AlmostPeriodicSemigroup

end MulAction

namespace AddAction

section DiscreteTimeAlmostPeriodicBridge

variable {X : Type*} [TopologicalSpace X]

/-- Discrete-time bridge: for the additive $\mathbb{N}$-action generated by iterating a continuous
map $f : X \to X$ via `Flow.fromIter`, `AddAction.IsAlmostPeriodicPt` coincides with
`Dynamics.IsUniformlyRecurrentPt`. -/
theorem isAlmostPeriodicPt_fromIter_iff {f : X → X} (hf : Continuous f) {x : X} :
    @AddAction.IsAlmostPeriodicPt ℕ X _ _ (Flow.fromIter hf).toAddAction.toVAdd x ↔
      Dynamics.IsUniformlyRecurrentPt f x := by
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  rw [AddAction.isAlmostPeriodicPt_iff, Dynamics.isUniformlyRecurrentPt_iff]
  exact forall_congr' fun U ↦ imp_congr_right fun _ ↦ by rw [AddAction.returnTimes_fromIter hf x U]

/-- Discrete-time bridge: for the additive $\mathbb{N}$-action generated by iterating a continuous
map $f : X \to X$ via `Flow.fromIter`, `AddAction.almostPeriodicSet` coincides with
`Dynamics.uniformlyRecurrentSet`. -/
theorem almostPeriodicSet_fromIter {f : X → X} (hf : Continuous f) :
    @AddAction.almostPeriodicSet ℕ X _ _ (Flow.fromIter hf).toAddAction.toVAdd =
      Dynamics.uniformlyRecurrentSet f := by
  ext x
  rw [@AddAction.mem_almostPeriodicSet_iff ℕ X _ _ (Flow.fromIter hf).toAddAction.toVAdd,
    Dynamics.mem_uniformlyRecurrentSet_iff, isAlmostPeriodicPt_fromIter_iff hf]

end DiscreteTimeAlmostPeriodicBridge

end AddAction

namespace MulAction

section BirkhoffMinimalExistence

variable {M X : Type*} [TopologicalSpace X] [SMul M X]

/-- **Birkhoff Minimal-Set Existence Theorem** (general topological space, arbitrary acting type):
every nonempty compact closed $M$-invariant subset $C \subseteq X$ contains a minimal $M$-set
$K \subseteq C$. -/
@[to_additive
  /-- **Birkhoff Minimal-Set Existence Theorem** (additive form, general topological space): every
  nonempty compact closed $M$-invariant subset $C \subseteq X$ contains an additive minimal $M$-set
  $K \subseteq C$. -/]
theorem exists_isMinimalSet_of_isCompact_isClosed {C : Set X} (hCne : C.Nonempty)
    (hCcpt : IsCompact C) (hCcl : IsClosed C) (hCinv : ∀ m : M, m • C ⊆ C) :
    ∃ K ⊆ C, IsMinimalSet M K := by
  let S : Set (Set X) := {L : Set X | L ⊆ C ∧ L.Nonempty ∧ IsClosed L ∧ ∀ m : M, m • L ⊆ L}
  have hCS : C ∈ S := ⟨Set.Subset.rfl, hCne, hCcl, hCinv⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set X)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Set.Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Set.Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set X)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set X)) hdir (fun s ↦ (hcS s.property).2.1)
        (fun s ↦ hCcpt.of_isClosed_subset (hcS s.property).2.2.1 (hcS s.property).1) (fun s ↦
            (hcS s.property).2.2.1)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(Set.biInter_subset_of_mem hs₀).trans (hcS hs₀).1,
      by rwa [Set.biInter_eq_iInter], isClosed_biInter fun s hs ↦ (hcS hs).2.2.1, fun m ↦ ?_⟩,
      fun s hs ↦ Set.biInter_subset_of_mem hs⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_iInter₂] at hx ⊢
    exact fun s hs ↦ (hcS hs).2.2.2 m ⟨x, hx s hs, rfl⟩
  rcases zorn_superset_nonempty S hzorn C hCS with ⟨K, hKC, hKmin⟩
  rcases hKmin.prop with ⟨_, hKne, hKcl, hKinv⟩
  refine ⟨K, hKC, hKne, hKcl, hKinv, fun L hLK hLne hLcl hLinv ↦ ?_⟩
  exact Set.Subset.antisymm hLK (hKmin.le_of_le ⟨hLK.trans hKC, hLne, hLcl, hLinv⟩ hLK)

/-- **Birkhoff Minimal-Set Existence Theorem** (Hausdorff space): in a $T_2$ space $X$, every
nonempty compact $M$-invariant subset $C \subseteq X$ contains a minimal $M$-set $K \subseteq C$. -/
@[to_additive
  /-- **Birkhoff Minimal-Set Existence Theorem** (additive form, Hausdorff space): in a $T_2$ space
  $X$, every nonempty compact $M$-invariant subset $C \subseteq X$ contains an additive minimal
  $M$-set $K \subseteq C$. -/]
theorem exists_isMinimalSet_of_isCompact [T2Space X] {C : Set X} (hCne : C.Nonempty)
    (hCcpt : IsCompact C) (hCinv : ∀ m : M, m • C ⊆ C) :
    ∃ K ⊆ C, IsMinimalSet M K :=
  exists_isMinimalSet_of_isCompact_isClosed hCne hCcpt hCcpt.isClosed hCinv

end BirkhoffMinimalExistence

/-- Every nonempty compact topological space $X$ equipped with any action of $M$ contains at least
one minimal $M$-set (requiring zero separation or algebraic axioms). -/
@[to_additive
  /-- Every nonempty compact topological space $X$ equipped with any additive action of $M$ contains
  at least one additive minimal $M$-set (requiring zero separation or algebraic axioms). -/]
theorem exists_isMinimalSet_univ (M X : Type*) [TopologicalSpace X] [SMul M X] [CompactSpace X]
    [Nonempty X] : ∃ K : Set X, IsMinimalSet M K := by
  rcases exists_isMinimalSet_of_isCompact_isClosed (M := M) (C := (Set.univ : Set X))
    Set.univ_nonempty isCompact_univ isClosed_univ (fun _ ↦ Set.subset_univ _) with ⟨K, _, hK⟩
  exact ⟨K, hK⟩

section GottschalkTheorem

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [MulAction M X]

/-- If for every point $x \in X$ and every nonempty open set $U \subseteq X$ the return-time set
$N_M(x, U)$ is syndetic in $M$, then the action of $M$ on $X$ is minimal. -/
@[to_additive isMinimal_of_forall_isAddSyndeticSet_returnTimes
  /-- If for every point $x \in X$ and every nonempty open set $U \subseteq X$ the additive
  return-time set $N_M(x, U)$ is additively syndetic in $M$, then the additive action of $M$ on $X$
  is minimal. -/]
theorem isMinimal_of_forall_isSyndeticSet_returnTimes
    (h : ∀ (x : X) {U : Set X}, IsOpen U → U.Nonempty → Set.IsSyndeticSet (returnTimes M x U)) :
    MulAction.IsMinimal M X := by
  refine ⟨fun x ↦ dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_⟩
  rcases Set.isSyndeticSet_iff.mp (h x hUo hUne) with ⟨F, hF⟩
  rcases hF 1 with ⟨t, _, ht⟩
  rw [mul_one, mem_returnTimes_iff] at ht
  exact ⟨t • x, ht, MulAction.mem_orbit x t⟩

section PointwiseContinuous

variable [ContinuousConstSMul M X]

/-- **Gottschalk's Theorem** (forward syndetic return-time bound, zero separation axioms): if
$K \subseteq X$ is a compact minimal $M$-set under a pointwise continuous monoid action of $M$ on
$X$, then for every $x \in K$ and every open subset $U \subseteq X$ with $U \cap K \neq \emptyset$,
the return-time set $N_M(x, U)$ is syndetic in $M$. -/
@[to_additive isAddSyndeticSet_returnTimes_of_isCompact
  /-- **Gottschalk's Theorem** (additive forward syndetic return-time bound, zero separation
  axioms): if $K \subseteq X$ is a compact additive minimal $M$-set under a pointwise continuous
  additive monoid action of $M$ on $X$, then for every $x \in K$ and every open subset
  $U \subseteq X$ with $U \cap K \neq \emptyset$, $N_M(x, U)$ is additively syndetic in $M$. -/]
theorem IsMinimalSet.isSyndeticSet_returnTimes_of_isCompact {K : Set X} (hK : IsMinimalSet M K)
    (hKcpt : IsCompact K) {x : X} (hx : x ∈ K) {U : Set X} (hUo : IsOpen U)
    (hUK : (U ∩ K).Nonempty) : Set.IsSyndeticSet (returnTimes M x U) := by
  rcases hUK with ⟨z, hzU, hzK⟩
  have hcover : K ⊆ ⋃ t : M, (t • ·) ⁻¹' U := by
    intro y hy
    have hz_cl : z ∈ closure (MulAction.orbit M y) := by rw [hK.closure_orbit_eq hy]; exact hzK
    rcases mem_closure_iff.mp hz_cl U hUo hzU with ⟨_, hwU, ⟨t, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨t, hwU⟩
  rcases hKcpt.elim_finite_subcover (fun t : M ↦ (t • ·) ⁻¹' U)
    (fun t ↦ hUo.preimage (continuous_const_smul t)) hcover with ⟨F, hF⟩
  rw [Set.isSyndeticSet_iff]
  refine ⟨F, fun s ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF (hK.smul_mem s hx)) with ⟨t, htF, hts⟩
  exact ⟨t, htF, by simpa only [Set.mem_preimage, mem_returnTimes_iff, mul_smul] using hts⟩

/-- **Gottschalk's Theorem** (forward almost periodicity, zero separation axioms): every point
$x \in K$ of a compact minimal $M$-set $K \subseteq X$ under a pointwise continuous monoid action
is almost periodic under $M$. -/
@[to_additive
  /-- **Gottschalk's Theorem** (additive forward almost periodicity, zero separation axioms): every
  point $x \in K$ of a compact additive minimal $M$-set $K \subseteq X$ under a pointwise
  continuous additive monoid action is almost periodic under $M$. -/]
theorem IsMinimalSet.isAlmostPeriodicPt_of_isCompact {K : Set X} (hK : IsMinimalSet M K)
    (hKcpt : IsCompact K) {x : X} (hx : x ∈ K) : IsAlmostPeriodicPt M x :=
  isAlmostPeriodicPt_iff_isOpen.mpr fun _ hUo hxU ↦
    hK.isSyndeticSet_returnTimes_of_isCompact hKcpt hx hUo ⟨x, hxU, hx⟩

/-- Every nonempty compact closed $M$-invariant subset $C \subseteq X$ under a pointwise continuous
monoid action contains an almost periodic point $x \in C$. -/
@[to_additive
  /-- Every nonempty compact closed $M$-invariant subset $C \subseteq X$ under a pointwise
  continuous additive monoid action contains an almost periodic point $x \in C$. -/]
theorem exists_isAlmostPeriodicPt_of_isCompact_isClosed {C : Set X} (hCne : C.Nonempty)
    (hCcpt : IsCompact C) (hCcl : IsClosed C) (hCinv : ∀ m : M, m • C ⊆ C) :
    ∃ x ∈ C, IsAlmostPeriodicPt M x := by
  rcases exists_isMinimalSet_of_isCompact_isClosed hCne hCcpt hCcl hCinv with ⟨K, hKC, hK⟩
  rcases hK.nonempty with ⟨x, hxK⟩
  exact ⟨x, hKC hxK, hK.isAlmostPeriodicPt_of_isCompact
    (hCcpt.of_isClosed_subset hK.isClosed hKC) hxK⟩

/-- In a Hausdorff space $X$, every nonempty compact $M$-invariant subset $C \subseteq X$ under a
pointwise continuous monoid action contains an almost periodic point $x \in C$. -/
@[to_additive
  /-- In a Hausdorff space $X$, every nonempty compact $M$-invariant subset $C \subseteq X$ under a
  pointwise continuous additive monoid action contains an almost periodic point $x \in C$. -/]
theorem exists_isAlmostPeriodicPt_of_isCompact [T2Space X] {C : Set X} (hCne : C.Nonempty)
    (hCcpt : IsCompact C) (hCinv : ∀ m : M, m • C ⊆ C) :
    ∃ x ∈ C, IsAlmostPeriodicPt M x :=
  exists_isAlmostPeriodicPt_of_isCompact_isClosed hCne hCcpt hCcpt.isClosed hCinv

/-- **Gottschalk's Theorem** (converse on regular spaces, without requiring $T_0$): if $M$ acts
pointwise continuously on a regular topological space $X$ and $x \in X$ is almost periodic under
$M$, then the orbit closure $\overline{\mathcal{O}_M(x)}$ is a minimal $M$-set. -/
@[to_additive
  /-- **Gottschalk's Theorem** (additive converse on regular spaces, without requiring $T_0$): if an
  additive monoid $M$ acts pointwise continuously on a regular topological space $X$ and $x \in X$
  is almost periodic under $M$, then $\overline{\mathcal{O}_M(x)}$ is an additive minimal
  $M$-set. -/]
theorem IsAlmostPeriodicPt.isMinimalSet_closure_orbit [RegularSpace X] {x : X}
    (hx : IsAlmostPeriodicPt M x) : IsMinimalSet M (closure (MulAction.orbit M x)) := by
  refine isMinimalSet_of_forall_closure_orbit_eq (MulAction.nonempty_orbit x).closure
    isClosed_closure (fun m ↦ smul_closure_orbit_subset m x) fun y hy ↦ ?_
  have hsub : closure (MulAction.orbit M y) ⊆ closure (MulAction.orbit M x) :=
    closure_minimal
      (orbit_subset_of_smul_subset (fun m ↦ smul_closure_orbit_subset m x) hy) isClosed_closure
  refine Set.Subset.antisymm hsub ?_
  suffices hx_cl : x ∈ closure (MulAction.orbit M y) from
    closure_minimal
      (orbit_subset_of_smul_subset (fun m ↦ smul_closure_orbit_subset m y) hx_cl) isClosed_closure
  refine mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  rcases exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU) with ⟨W, hW_nhds, hW_cl, hWU⟩
  rcases Set.isSyndeticSet_iff.mp (hx W hW_nhds) with ⟨F, hF⟩
  let E : Set X := ⋃ t ∈ F, (t • ·) ⁻¹' W
  have hE_cl : IsClosed E :=
    F.finite_toSet.isClosed_biUnion fun t _ ↦ hW_cl.preimage (continuous_const_smul t)
  have horb_E : MulAction.orbit M x ⊆ E := by
    rintro _ ⟨s, rfl⟩
    rcases hF s with ⟨t, htF, hts⟩
    rw [mem_returnTimes_iff, mul_smul] at hts
    exact Set.mem_iUnion₂.mpr ⟨t, htF, hts⟩
  rcases Set.mem_iUnion₂.mp (closure_minimal horb_E hE_cl hy) with ⟨t, _, hty⟩
  exact ⟨t • y, hWU hty, MulAction.mem_orbit y t⟩

/-- **Gottschalk Equivalence** on compact regular spaces: for a pointwise continuous monoid action
of $M$ on a compact regular space $X$, a point $x \in X$ is almost periodic under $M$ if and only
if its orbit closure $\overline{\mathcal{O}_M(x)}$ is a minimal $M$-set. -/
@[to_additive
  /-- **Gottschalk Equivalence** (additive form) on compact regular spaces: for a pointwise
  continuous additive monoid action of $M$ on a compact regular space $X$, a point $x \in X$ is
  almost periodic under $M$ if and only if $\overline{\mathcal{O}_M(x)}$ is an additive minimal
  $M$-set. -/]
theorem isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit [CompactSpace X] [RegularSpace X]
    {x : X} :
    IsAlmostPeriodicPt M x ↔ IsMinimalSet M (closure (MulAction.orbit M x)) :=
  ⟨fun hx ↦ hx.isMinimalSet_closure_orbit, fun hK ↦
    hK.isAlmostPeriodicPt_of_isCompact isClosed_closure.isCompact
      (subset_closure (MulAction.mem_orbit_self x))⟩

/-- **Gottschalk Minimality Characterization** on compact spaces (requiring zero separation
axioms): a pointwise continuous action of a monoid $M$ on a compact space $X$ is minimal if and
only if for every $x \in X$ and every nonempty open subset $U \subseteq X$, the return-time set
$N_M(x, U)$ is syndetic in $M$. -/
@[to_additive isMinimal_iff_forall_isAddSyndeticSet_returnTimes
  /-- **Gottschalk Minimality Characterization** (additive form) on compact spaces: a pointwise
  continuous action of an additive monoid $M$ on a compact space $X$ is minimal if and only if for
  every $x \in X$ and every nonempty open subset $U \subseteq X$, the additive return-time set
  $N_M(x, U)$ is additively syndetic in $M$. -/]
theorem isMinimal_iff_forall_isSyndeticSet_returnTimes [CompactSpace X] :
    MulAction.IsMinimal M X ↔
      ∀ (x : X) {U : Set X}, IsOpen U → U.Nonempty → Set.IsSyndeticSet (returnTimes M x U) := by
  refine ⟨fun hmin x U hUo hUne ↦ ?_, isMinimal_of_forall_isSyndeticSet_returnTimes⟩
  have hneX : Nonempty X := ⟨x⟩
  have hK : IsMinimalSet M (Set.univ : Set X) := isMinimalSet_univ_iff.mpr ⟨hneX, hmin⟩
  exact hK.isSyndeticSet_returnTimes_of_isCompact isCompact_univ (Set.mem_univ x) hUo
    (by simpa only [Set.inter_univ] using hUne)

end PointwiseContinuous

end GottschalkTheorem

/-- On any nonempty compact topological space $X$ with a pointwise continuous action of a monoid
$M$, the almost periodic locus $\mathrm{AP}_M(X)$ is nonempty. -/
@[to_additive
  /-- On any nonempty compact topological space $X$ with a pointwise continuous action of an
  additive monoid $M$, the almost periodic locus $\mathrm{AP}_M(X)$ is nonempty. -/]
theorem nonempty_almostPeriodicSet (M X : Type*) [Monoid M] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MulAction M X] [ContinuousConstSMul M X] :
    (almostPeriodicSet M X).Nonempty := by
  rcases exists_isAlmostPeriodicPt_of_isCompact_isClosed (M := M) (C := (Set.univ : Set X))
    Set.univ_nonempty isCompact_univ isClosed_univ (fun _ ↦ Set.subset_univ _) with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

section MultiplicativeBridges

/-- A subset $K \subseteq X$ is a minimal `(Multiplicative M)`-set if and only if it is an additive
minimal $M$-set. -/
theorem isMinimalSet_multiplicative_iff {M X : Type*} [TopologicalSpace X] [VAdd M X]
    {K : Set X} :
    IsMinimalSet (Multiplicative M) K ↔ AddAction.IsMinimalSet M K := by
  rw [isMinimalSet_iff, AddAction.isMinimalSet_iff]
  have hinv : ∀ L : Set X,
      (∀ m : Multiplicative M, m • L ⊆ L) ↔ (∀ m : M, m +ᵥ L ⊆ L) := fun L ↦
    ⟨fun h m ↦ h (Multiplicative.ofAdd m), fun h m ↦ h (Multiplicative.toAdd m)⟩
  rw [hinv K]
  exact and_congr_right' <| and_congr_right' <| and_congr_right' <|
    forall_congr' fun L ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_left (hinv L)

/-- A point $x \in X$ is almost periodic under `Multiplicative M` if and only if it is almost
periodic under the additive action of $M$. -/
theorem isAlmostPeriodicPt_multiplicative_iff {M X : Type*} [AddSemigroup M] [TopologicalSpace X]
    [VAdd M X] {x : X} :
    IsAlmostPeriodicPt (Multiplicative M) x ↔ AddAction.IsAlmostPeriodicPt M x := by
  rw [isAlmostPeriodicPt_iff, AddAction.isAlmostPeriodicPt_iff]
  refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.isSyndeticSet_iff, Set.isAddSyndeticSet_iff]
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨F.map Multiplicative.toAdd.toEmbedding, fun s ↦
      let ⟨t, htF, hts⟩ := hF (Multiplicative.ofAdd s)
      ⟨Multiplicative.toAdd t, Finset.mem_map.mpr ⟨t, htF, rfl⟩, hts⟩⟩,
    fun ⟨F, hF⟩ ↦ ⟨F.map Multiplicative.ofAdd.toEmbedding, fun s ↦
      let ⟨t, htF, hts⟩ := hF (Multiplicative.toAdd s)
      ⟨Multiplicative.ofAdd t, Finset.mem_map.mpr ⟨t, htF, rfl⟩, hts⟩⟩⟩

/-- The multiplicative action of `Multiplicative M` on $X$ is minimal if and only if the additive
action of $M$ on $X$ is minimal. -/
theorem isMinimal_multiplicative_iff {M X : Type*} [AddMonoid M] [TopologicalSpace X]
    [AddAction M X] :
    IsMinimal (Multiplicative M) X ↔ AddAction.IsMinimal M X := by
  refine ⟨fun h ↦ ⟨fun x ↦ (h.dense_orbit x).mono ?_⟩,
    fun h ↦ ⟨fun x ↦ (h.dense_orbit x).mono ?_⟩⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨Multiplicative.toAdd m, rfl⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨Multiplicative.ofAdd m, rfl⟩

end MultiplicativeBridges

end MulAction

/-! ### Section 5: Concrete Separation and Non-Vacuity Witnesses -/

section ConcreteWitnesses

namespace AddAction

/-- On `ZMod 2` with the discrete topology, the additive $\mathbb{N}$-action generated by the
cyclic translation $x \mapsto x + 1$ via `Flow.fromIter` is minimal. -/
theorem isMinimal_fromIter_add_one_zmod_two :
    @AddAction.IsMinimal ℕ (ZMod 2) _ _
      (Flow.fromIter (continuous_of_discreteTopology (f := fun x : ZMod 2 ↦ x + 1))).toAddAction :=
  ((Dynamics.isMinimalSubset_univ_iff_addAction_isMinimal
    (continuous_of_discreteTopology (f := fun x : ZMod 2 ↦ x + 1))).mp
    Dynamics.isMinimalSubset_univ_add_one_zmod_two).2

/-- On `ZMod 2` with the discrete topology, every point is almost periodic under the additive
$\mathbb{N}$-action generated by $x \mapsto x + 1$. -/
theorem isAlmostPeriodicPt_fromIter_add_one_zmod_two (x : ZMod 2) :
    @AddAction.IsAlmostPeriodicPt ℕ (ZMod 2) _ _
      (Flow.fromIter (g := fun x : ZMod 2 ↦ x + 1)
        continuous_of_discreteTopology).toAddAction.toVAdd x := by
  let _ : AddAction ℕ (ZMod 2) :=
    (Flow.fromIter (g := fun x : ZMod 2 ↦ x + 1) continuous_of_discreteTopology).toAddAction
  have _ : ContinuousConstVAdd ℕ (ZMod 2) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  have hK : AddAction.IsMinimalSet ℕ (Set.univ : Set (ZMod 2)) :=
    AddAction.isMinimalSet_univ_iff.mpr ⟨inferInstance, isMinimal_fromIter_add_one_zmod_two⟩
  exact hK.isAlmostPeriodicPt_of_isCompact isCompact_univ (Set.mem_univ x)

/-- Under the trivial additive $\mathbb{N}$-action `(Flow.id ℕ (ZMod 2)).toAddAction` on `ZMod 2`,
every point $x \in \mathrm{ZMod}\,2$ is almost periodic. -/
theorem isAlmostPeriodicPt_flowId_zmod_two (x : ZMod 2) :
    @AddAction.IsAlmostPeriodicPt ℕ (ZMod 2) _ _
      (Flow.id ℕ (ZMod 2)).toAddAction.toVAdd x := by
  let _ : AddAction ℕ (ZMod 2) := (Flow.id ℕ (ZMod 2)).toAddAction
  rw [AddAction.isAlmostPeriodicPt_iff]
  intro U hU
  have huniv : AddAction.returnTimes ℕ x U = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ by
      rw [AddAction.mem_returnTimes_iff]
      exact mem_of_mem_nhds hU
  rw [huniv]
  exact Set.isAddSyndeticSet_univ

/-- Under the trivial additive $\mathbb{N}$-action `(Flow.id ℕ (ZMod 2)).toAddAction` on `ZMod 2`,
each singleton $\{x\}$ is a minimal $\mathbb{N}$-set. -/
theorem isMinimalSet_singleton_flowId_zmod_two (x : ZMod 2) :
    @AddAction.IsMinimalSet ℕ (ZMod 2) _ (Flow.id ℕ (ZMod 2)).toAddAction.toVAdd {x} := by
  let _ : AddAction ℕ (ZMod 2) := (Flow.id ℕ (ZMod 2)).toAddAction
  refine ⟨Set.singleton_nonempty x, isClosed_discrete {x}, ?_,
    fun L hLx ⟨y, hyL⟩ _ _ ↦ Set.Subset.antisymm hLx ?_⟩
  · rintro n _ ⟨z, hz, rfl⟩
    exact hz
  · rintro z rfl
    rwa [← Set.mem_singleton_iff.mp (hLx hyL)]

/-- Under the trivial additive $\mathbb{N}$-action `(Flow.id ℕ (ZMod 2)).toAddAction` on `ZMod 2`,
the ambient space `Set.univ` is not a minimal $\mathbb{N}$-set. -/
theorem not_isMinimalSet_univ_flowId_zmod_two :
    ¬ @AddAction.IsMinimalSet ℕ (ZMod 2) _ (Flow.id ℕ (ZMod 2)).toAddAction.toVAdd Set.univ := by
  let _ : AddAction ℕ (ZMod 2) := (Flow.id ℕ (ZMod 2)).toAddAction
  intro hmin
  have hinv : ∀ n : ℕ, n +ᵥ ({(0 : ZMod 2)} : Set (ZMod 2)) ⊆ {(0 : ZMod 2)} := by
    rintro n _ ⟨z, hz, rfl⟩
    exact hz
  have heq : ({(0 : ZMod 2)} : Set (ZMod 2)) = Set.univ :=
    hmin.eq_of_subset (Set.subset_univ _) (Set.singleton_nonempty 0) (isClosed_discrete _) hinv
  have h1 : (1 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) := heq.symm ▸ Set.mem_univ 1
  revert h1
  decide

/-- Under the trivial additive $\mathbb{N}$-action `(Flow.id ℕ (ZMod 2)).toAddAction` on `ZMod 2`,
the action is not minimal on `ZMod 2` even though every point is almost periodic. -/
theorem not_isMinimal_flowId_zmod_two :
    ¬ @AddAction.IsMinimal ℕ (ZMod 2) _ _ (Flow.id ℕ (ZMod 2)).toAddAction := by
  let _ : AddAction ℕ (ZMod 2) := (Flow.id ℕ (ZMod 2)).toAddAction
  have _ : ContinuousConstVAdd ℕ (ZMod 2) := ⟨fun _ ↦ continuous_of_discreteTopology⟩
  intro hmin
  exact not_isMinimalSet_univ_flowId_zmod_two
    (AddAction.isMinimalSet_univ_iff.mpr ⟨inferInstance, hmin⟩)

/-- On $\mathbb{Z}$ with the discrete topology, the translation action $(n, k) \mapsto n + k$ of
$\mathbb{Z}$ on itself is minimal (and transitive). -/
theorem isMinimal_int : AddAction.IsMinimal ℤ ℤ := inferInstance

/-- On $\mathbb{Z}$ with the discrete topology, no integer $k \in \mathbb{Z}$ is almost periodic
under the translation action of $\mathbb{Z}$, showing that compactness cannot be omitted in the
forward implication of Gottschalk's theorem. -/
theorem not_isAlmostPeriodicPt_int (k : ℤ) : ¬ AddAction.IsAlmostPeriodicPt ℤ k := by
  intro hk
  have hsyn : Set.IsAddSyndeticSet (AddAction.returnTimes ℤ k {k}) :=
    hk {k} ((isOpen_discrete {k}).mem_nhds (Set.mem_singleton k))
  rcases Set.isAddSyndeticSet_iff.mp hsyn with ⟨F, hF⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rcases hF 0 with ⟨_, ht, _⟩
    exact Finset.notMem_empty _ ht
  · let m : ℤ := F.sup' hFne (fun t : ℤ ↦ -t)
    rcases hF (1 + m) with ⟨t, htF, hts⟩
    have hle : -t ≤ m := F.le_sup' (fun z : ℤ ↦ -z) htF
    rw [AddAction.mem_returnTimes_iff, vadd_eq_add, Set.mem_singleton_iff] at hts
    omega

/-- On $\mathbb{Z}$ with the discrete topology, the almost periodic locus under $\mathbb{Z}$ is
empty despite the action being minimal. -/
theorem almostPeriodicSet_int : AddAction.almostPeriodicSet ℤ ℤ = ∅ :=
  Set.eq_empty_of_forall_notMem not_isAlmostPeriodicPt_int

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsMinimalSet` on a multi-point
subset (`Set.univ` in `ZMod 2` under $x \mapsto x + 1$). -/
theorem exists_nontrivial_isMinimalSet :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : AddMonoid M) (_ : TopologicalSpace X)
      (_ : AddAction M X) (_ : ContinuousConstVAdd M X) (K : Set X),
        K.Nontrivial ∧ AddAction.IsMinimalSet M K := by
  let act : AddAction ℕ (ZMod 2) :=
    (Flow.fromIter (g := fun x : ZMod 2 ↦ x + 1) continuous_of_discreteTopology).toAddAction
  let hcont : @ContinuousConstVAdd ℕ (ZMod 2) _ act.toVAdd :=
    { continuous_const_vadd := fun _ ↦ continuous_of_discreteTopology }
  refine ⟨ℕ, ZMod 2, inferInstance, inferInstance, inferInstance, act, hcont, Set.univ,
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩, ?_⟩
  exact (@AddAction.isMinimalSet_univ_iff ℕ (ZMod 2) _ _ act hcont).mpr
    ⟨inferInstance, isMinimal_fromIter_add_one_zmod_two⟩

/-- Negative `[Nontrivial]` non-tautology witness for `AddAction.IsMinimalSet`: a nonempty closed
invariant subset that is not minimal (`Set.univ` in `ZMod 2` under the trivial action). -/
theorem exists_nontrivial_not_isMinimalSet :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : AddMonoid M) (_ : TopologicalSpace X)
      (_ : AddAction M X) (_ : ContinuousConstVAdd M X) (K : Set X),
        K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m +ᵥ K ⊆ K) ∧ ¬ AddAction.IsMinimalSet M K := by
  let act : AddAction ℕ (ZMod 2) := (Flow.id ℕ (ZMod 2)).toAddAction
  let hcont : @ContinuousConstVAdd ℕ (ZMod 2) _ act.toVAdd :=
    { continuous_const_vadd := fun _ ↦ continuous_of_discreteTopology }
  exact ⟨ℕ, ZMod 2, inferInstance, inferInstance, inferInstance, act, hcont, Set.univ,
    Set.univ_nonempty, isClosed_univ, fun _ ↦ Set.subset_univ _,
    not_isMinimalSet_univ_flowId_zmod_two⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `AddAction.IsAlmostPeriodicPt` on a non-fixed
point (`0 : ZMod 2` under $x \mapsto x + 1$). -/
theorem exists_nontrivial_isAlmostPeriodicPt :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : AddMonoid M) (_ : TopologicalSpace X)
      (_ : AddAction M X) (_ : ContinuousConstVAdd M X) (x : X),
        (∃ m : M, m +ᵥ x ≠ x) ∧ AddAction.IsAlmostPeriodicPt M x := by
  let act : AddAction ℕ (ZMod 2) :=
    (Flow.fromIter (g := fun x : ZMod 2 ↦ x + 1) continuous_of_discreteTopology).toAddAction
  let hcont : @ContinuousConstVAdd ℕ (ZMod 2) _ act.toVAdd :=
    { continuous_const_vadd := fun _ ↦ continuous_of_discreteTopology }
  refine ⟨ℕ, ZMod 2, inferInstance, inferInstance, inferInstance, act, hcont, 0, ⟨1, ?_⟩,
    isAlmostPeriodicPt_fromIter_add_one_zmod_two 0⟩
  change ((0 : ZMod 2) + 1) ≠ 0
  decide

/-- `[Nontrivial]` sharpness witness for Gottschalk's theorem: an additive group action on a
nontrivial space (`ℤ` acting on discrete `ℤ`) that is minimal yet admits no almost periodic
point. -/
theorem exists_nontrivial_isMinimal_and_not_isAlmostPeriodicPt :
    ∃ (G X : Type) (_ : Nontrivial X) (_ : AddGroup G) (_ : TopologicalSpace X)
      (_ : AddAction G X) (_ : ContinuousConstVAdd G X),
        AddAction.IsMinimal G X ∧ ∀ x : X, ¬ AddAction.IsAlmostPeriodicPt G x :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun _ ↦ continuous_of_discreteTopology⟩, isMinimal_int, not_isAlmostPeriodicPt_int⟩

end AddAction

namespace MulAction

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsMinimalSet` on a multi-point
subset (`Set.univ` in `ZMod 2` under `Multiplicative ℕ` acting via $x \mapsto x + 1$). -/
theorem exists_nontrivial_isMinimalSet :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : Monoid M) (_ : TopologicalSpace X)
      (_ : MulAction M X) (_ : ContinuousConstSMul M X) (K : Set X),
        K.Nontrivial ∧ MulAction.IsMinimalSet M K := by
  obtain ⟨M, X, hX, hM, htop, hact, _, K, hKnt, hKmin⟩ := AddAction.exists_nontrivial_isMinimalSet
  exact ⟨Multiplicative M, X, hX, inferInstance, htop, inferInstance,
    ⟨fun m ↦ continuous_const_vadd (Multiplicative.toAdd m)⟩, K, hKnt,
    isMinimalSet_multiplicative_iff.mpr hKmin⟩

/-- Negative `[Nontrivial]` non-tautology witness for `MulAction.IsMinimalSet`: a nonempty closed
invariant subset that is not minimal (`Set.univ` in `ZMod 2` under trivial `Multiplicative ℕ`
action). -/
theorem exists_nontrivial_not_isMinimalSet :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : Monoid M) (_ : TopologicalSpace X)
      (_ : MulAction M X) (_ : ContinuousConstSMul M X) (K : Set X),
        K.Nonempty ∧ IsClosed K ∧ (∀ m : M, m • K ⊆ K) ∧ ¬ MulAction.IsMinimalSet M K := by
  obtain ⟨M, X, hX, hM, htop, hact, _, K, hKne, hKcl, hKinv, hnot⟩ :=
    AddAction.exists_nontrivial_not_isMinimalSet
  exact ⟨Multiplicative M, X, hX, inferInstance, htop, inferInstance,
    ⟨fun m ↦ continuous_const_vadd (Multiplicative.toAdd m)⟩, K, hKne, hKcl,
    fun m ↦ hKinv (Multiplicative.toAdd m), mt isMinimalSet_multiplicative_iff.mp hnot⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `MulAction.IsAlmostPeriodicPt` on a non-fixed
point (`0 : ZMod 2` under `Multiplicative ℕ` acting via $x \mapsto x + 1$). -/
theorem exists_nontrivial_isAlmostPeriodicPt :
    ∃ (M X : Type) (_ : Nontrivial X) (_ : Monoid M) (_ : TopologicalSpace X)
      (_ : MulAction M X) (_ : ContinuousConstSMul M X) (x : X),
        (∃ m : M, m • x ≠ x) ∧ MulAction.IsAlmostPeriodicPt M x := by
  obtain ⟨M, X, hX, hM, htop, hact, _, x, ⟨m, hm⟩, hap⟩ :=
    AddAction.exists_nontrivial_isAlmostPeriodicPt
  exact ⟨Multiplicative M, X, hX, inferInstance, htop, inferInstance,
    ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩, x, ⟨Multiplicative.ofAdd m, hm⟩,
    isAlmostPeriodicPt_multiplicative_iff.mpr hap⟩

/-- `[Nontrivial]` sharpness witness for Gottschalk's theorem: a multiplicative group action on a
nontrivial space (`Multiplicative ℤ` acting by translation on discrete `ℤ`) that is minimal yet
admits no almost periodic point. -/
theorem exists_nontrivial_isMinimal_and_not_isAlmostPeriodicPt :
    ∃ (G X : Type) (_ : Nontrivial X) (_ : Group G) (_ : TopologicalSpace X)
      (_ : MulAction G X) (_ : ContinuousConstSMul G X),
        MulAction.IsMinimal G X ∧ ∀ x : X, ¬ MulAction.IsAlmostPeriodicPt G x := by
  obtain ⟨G, X, hX, hG, htop, hact, _, hmin, hnap⟩ :=
    AddAction.exists_nontrivial_isMinimal_and_not_isAlmostPeriodicPt
  exact ⟨Multiplicative G, X, hX, inferInstance, htop, inferInstance,
    ⟨fun g ↦ continuous_const_vadd (Multiplicative.toAdd g)⟩,
    isMinimal_multiplicative_iff.mpr hmin,
    fun x hx ↦ hnap x (isAlmostPeriodicPt_multiplicative_iff.mp hx)⟩

end MulAction

end ConcreteWitnesses
