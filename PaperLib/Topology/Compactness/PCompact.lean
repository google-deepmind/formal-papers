/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Compactness.CountablyCompact

import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.Topology.Constructions

/-!
# $p$-Compact Spaces and the Ginsburg--Saks Theorem

This module develops Bernstein's notion of $p$-compactness (`IsPCompact`, `PCompactSpace`) relative
to an ultrafilter $p$ on $\mathbb{N}$, establishes its permanence properties (including the
arbitrary-product Tychonoff theorem for $p$-compactness), connects countable compactness to
convergence along free ultrafilters on $\mathbb{N}$, determines the cardinality of the set of free
ultrafilters on $\mathbb{N}$, and proves the Ginsburg--Saks theorem characterizing when an
arbitrary power $\iota \to X$ is countably compact.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `IsPCompact`: $p$-compactness of a subset `s : Set X` relative to an ultrafilter `p` on `ℕ`.
- `PCompactSpace`: typeclass asserting that a topological space `X` is $p$-compact.

## Main results

- `isPCompact_def`, `isPCompact_iff`, `pCompactSpace_iff`, `isPCompact_univ_iff`,
  `isPCompact_iff_isPCompact_univ`, `isPCompact_iff_pCompactSpace`: basic API for $p$-compact
  subsets and $p$-compact spaces.
- `IsCompact.isPCompact`, `CompactSpace.toPCompactSpace`, `IsPCompact.isCountablyCompact`,
  `PCompactSpace.countablyCompactSpace`, `IsPCompact.of_isClosed_subset`, `IsClosed.isPCompact`,
  `IsPCompact.image`, `Topology.IsEmbedding.isPCompact_iff`, `Subtype.isPCompact_iff`,
  `Homeomorph.pCompactSpace_iff`, `pCompactSpace_pi`, `countablyCompactSpace_pi_of_pCompactSpace`:
  permanence properties, implication bridges, and the Tychonoff product theorem for $p$-compactness.
- `exists_isFree_tendsto_of_mapClusterPt`, `mapClusterPt_of_isFree_tendsto`,
  `countablyCompactSpace_iff_forall_exists_isFree_tendsto`: bridge between sequence cluster points,
  countable compactness, and convergence along free ultrafilters on $\mathbb{N}$.
- `Cardinal.mk_isFree_ultrafilter_nat`, `countablyCompactSpace_pi_iff_exists_pCompactSpace`,
  `countablyCompactSpace_pi_iff_exists_pCompactSpace_type`,
  `countablyCompactSpace_pi_isFree_iff_exists_pCompactSpace`: the Ginsburg--Saks theorem
  characterizing countable compactness of powers $X^{\iota}$ with $|\iota| \ge 2^{\mathfrak{c}}$
  by the existence of a free ultrafilter $p \in \beta\mathbb{N} \setminus \mathbb{N}$ such that
  $X$ is $p$-compact.
- `pCompactSpace_bool`, `not_pCompactSpace_nat_of_isFree`,
  `exists_nontrivial_pCompactSpace`, `exists_nontrivial_not_pCompactSpace`: concrete positive and
  negative witnesses.

## References

- A. R. Bernstein, *A new kind of compactness for topological spaces*, Fund. Math. 66 (1970),
  185–193, doi:10.4064/fm-66-2-185-193.
- J. Ginsburg and V. Saks, *Some applications of ultrafilters in topology*, Pacific J. Math. 57
  (1975), no. 2, 403–418, doi:10.2140/pjm.1975.57.403.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, ISBN
  978-3-88538-006-1.
- K. Kunen and J. E. Vaughan (eds.), *Handbook of Set-Theoretic Topology*, North-Holland,
  Amsterdam, 1984, ISBN 978-0-444-86580-9.
* J. L. J. Fuentes-Maguiña, A. H. Tomita, *Comfort's question on powers in $\mathbb Q
  ^{(2^\mathfrak c)}$ and a Wallace semigroup whose cube is countably compact*, arXiv:2210.08688
  (2022) (source licensed under CC BY 4.0).

## Tags

p-compactness, ultrafilter limit, Ginsburg--Saks theorem, countable compactness, Tychonoff product
-/

public section

open Filter Function Set Topology
open scoped Cardinal

/-! ### Definitions and basic API -/

section PCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Ultrafilter ℕ} {s t : Set X}

/-- A subset $s$ of a topological space $X$ is *$p$-compact* (relative to an ultrafilter $p$ on
$\mathbb{N}$) if every sequence $x : \mathbb{N} \to X$ taking values in $s$ converges along $p$
to some point $y \in s$. -/
@[expose] def IsPCompact (p : Ultrafilter ℕ) (s : Set X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x n ∈ s) → ∃ y ∈ s, Filter.Tendsto x p (𝓝 y)

/-- Explicit equational unfolding of `IsPCompact`. -/
lemma isPCompact_def (p : Ultrafilter ℕ) (s : Set X) :
    IsPCompact p s = ∀ x : ℕ → X, (∀ n, x n ∈ s) → ∃ y ∈ s, Filter.Tendsto x p (𝓝 y) :=
  rfl

/-- A subset $s$ is $p$-compact if and only if every sequence in $s$ has a $p$-limit in $s$. -/
theorem isPCompact_iff :
    IsPCompact p s ↔ ∀ x : ℕ → X, (∀ n, x n ∈ s) → ∃ y ∈ s, Filter.Tendsto x p (𝓝 y) :=
  Iff.rfl

/-- The empty set is $p$-compact for every ultrafilter $p$ on $\mathbb{N}$. -/
theorem isPCompact_empty : IsPCompact p (∅ : Set X) :=
  fun _ hx ↦ False.elim (hx 0)

/-- Every singleton subset is $p$-compact for every ultrafilter $p$ on $\mathbb{N}$. -/
theorem isPCompact_singleton {a : X} : IsPCompact p ({a} : Set X) := by
  intro x hx
  have hxeq : x = fun _ ↦ a := funext fun n ↦ mem_singleton_iff.mp (hx n)
  exact ⟨a, mem_singleton a, hxeq ▸ tendsto_const_nhds⟩

/-- Every compact subset is $p$-compact for every ultrafilter $p$ on $\mathbb{N}$. -/
theorem IsCompact.isPCompact (hs : IsCompact s) : IsPCompact p s := by
  intro x hx
  have hmem : s ∈ p.map x := Filter.mem_map.mpr (Filter.Eventually.of_forall hx)
  exact hs.ultrafilter_le_nhds' (p.map x) hmem

/-- A closed subset of a $p$-compact set is $p$-compact. -/
theorem IsPCompact.of_isClosed_subset (hs : IsPCompact p s) (ht : IsClosed t) (hts : t ⊆ s) :
    IsPCompact p t := by
  intro x hx
  rcases hs x (fun n ↦ hts (hx n)) with ⟨y, -, hy⟩
  refine ⟨y, ?_, hy⟩
  exact ht.mem_of_tendsto hy (Filter.Eventually.of_forall hx)

/-- The continuous image of a $p$-compact set is $p$-compact. -/
theorem IsPCompact.image (hs : IsPCompact p s) {f : X → Y} (hf : Continuous f) :
    IsPCompact p (f '' s) := by
  intro y hy
  choose x hxs hfx using hy
  rcases hs x hxs with ⟨a, has, ha⟩
  refine ⟨f a, mem_image_of_mem f has, ?_⟩
  have hcomp : y = f ∘ x := funext fun n ↦ (hfx n).symm
  rw [hcomp]
  exact (hf.tendsto a).comp ha

/-- A topological embedding preserves and reflects $p$-compactness of subsets. -/
theorem Topology.IsEmbedding.isPCompact_iff {f : X → Y} (hf : IsEmbedding f) :
    IsPCompact p s ↔ IsPCompact p (f '' s) := by
  refine ⟨fun hs ↦ hs.image hf.continuous, fun hfs x hx ↦ ?_⟩
  rcases hfs (f ∘ x) (fun n ↦ mem_image_of_mem f (hx n)) with ⟨_, ⟨a, has, rfl⟩, ha⟩
  exact ⟨a, has, hf.tendsto_nhds_iff.mpr ha⟩

/-- A subset of a subtype is $p$-compact if and only if its image in the ambient space is
$p$-compact. -/
theorem Subtype.isPCompact_iff {q : X → Prop} {u : Set {x // q x}} :
    IsPCompact p u ↔ IsPCompact p ((↑) '' u : Set X) :=
  IsEmbedding.subtypeVal.isPCompact_iff

end PCompact

/-- A topological space $X$ is *$p$-compact* (relative to an ultrafilter $p$ on $\mathbb{N}$) if
the whole space `Set.univ` is $p$-compact, i.e., every sequence in $X$ converges along $p$ to some
point of $X$. -/
class PCompactSpace (p : Ultrafilter ℕ) (X : Type*) [TopologicalSpace X] : Prop where
  /-- The whole space `Set.univ` is $p$-compact. -/
  isPCompact_univ : IsPCompact p (Set.univ : Set X)

section PCompactSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Ultrafilter ℕ} {s : Set X}

/-- A topological space is $p$-compact if and only if every sequence in it converges along $p$. -/
theorem pCompactSpace_iff :
    PCompactSpace p X ↔ ∀ x : ℕ → X, ∃ y : X, Filter.Tendsto x p (𝓝 y) :=
  ⟨fun h x ↦ let ⟨y, _, hy⟩ := h.isPCompact_univ x (fun _ ↦ mem_univ _); ⟨y, hy⟩,
    fun h ↦ ⟨fun x _ ↦ let ⟨y, hy⟩ := h x; ⟨y, mem_univ y, hy⟩⟩⟩

/-- `Set.univ` is $p$-compact if and only if the space satisfies `PCompactSpace p`. -/
theorem isPCompact_univ_iff :
    IsPCompact p (Set.univ : Set X) ↔ PCompactSpace p X :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.isPCompact_univ⟩

/-- A subset $s \subseteq X$ is $p$-compact in $X$ if and only if `Set.univ` is $p$-compact in the
subspace $s$. -/
theorem isPCompact_iff_isPCompact_univ :
    IsPCompact p s ↔ IsPCompact p (Set.univ : Set s) := by
  rw [Subtype.isPCompact_iff, image_univ, Subtype.range_coe]

/-- A subset $s \subseteq X$ is $p$-compact in $X$ if and only if $s$ with the subspace topology is
a `PCompactSpace p`. -/
theorem isPCompact_iff_pCompactSpace :
    IsPCompact p s ↔ PCompactSpace p s :=
  isPCompact_iff_isPCompact_univ.trans isPCompact_univ_iff

/-- $p$-compactness is a topological invariant under homeomorphisms. -/
theorem Homeomorph.pCompactSpace_iff (e : X ≃ₜ Y) :
    PCompactSpace p X ↔ PCompactSpace p Y := by
  rw [← isPCompact_univ_iff, ← isPCompact_univ_iff, e.isEmbedding.isPCompact_iff,
    image_univ, e.range_coe]

/-- Every compact topological space is $p$-compact for every ultrafilter $p$ on $\mathbb{N}$. -/
instance (priority := 100) CompactSpace.toPCompactSpace [CompactSpace X] :
    PCompactSpace p X where
  isPCompact_univ := isCompact_univ.isPCompact

/-- Every closed subset of a $p$-compact space is $p$-compact. -/
theorem IsClosed.isPCompact [PCompactSpace p X] (hs : IsClosed s) : IsPCompact p s :=
  PCompactSpace.isPCompact_univ.of_isClosed_subset hs (subset_univ s)

/-- Every continuous surjective image of a $p$-compact space is $p$-compact. -/
theorem PCompactSpace.of_continuous_surjective [PCompactSpace p X] {f : X → Y}
    (hf : Continuous f) (hsurj : Surjective f) : PCompactSpace p Y := by
  rw [← isPCompact_univ_iff, ← hsurj.range_eq, ← image_univ]
  exact PCompactSpace.isPCompact_univ.image hf

end PCompactSpace

/-! ### Free ultrafilters, cluster points, and countable compactness -/

section FreeUltrafilterBridge

variable {X : Type*} [TopologicalSpace X]

/-- If $y$ is a cluster point of a sequence $x : \mathbb{N} \to X$ along `Filter.atTop`, then
there exists a free ultrafilter $p$ on $\mathbb{N}$ such that $x$ converges to $y$ along $p$. -/
theorem exists_isFree_tendsto_of_mapClusterPt {x : ℕ → X} {y : X}
    (h : MapClusterPt y Filter.atTop x) :
    ∃ p : Ultrafilter ℕ, p.IsFree ∧ Filter.Tendsto x p (𝓝 y) := by
  have hne : NeBot (Filter.atTop ⊓ Filter.comap x (𝓝 y)) := by
    rw [mapClusterPt_def, ClusterPt, inf_comm] at h
    exact Filter.neBot_iff.mpr fun hbot ↦ h.ne (by
      rw [← Filter.push_pull, hbot, Filter.map_bot])
  let p : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop ⊓ Filter.comap x (𝓝 y))
  have hp_le : (p : Filter ℕ) ≤ Filter.atTop ⊓ Filter.comap x (𝓝 y) := Ultrafilter.of_le _
  refine ⟨p, (Ultrafilter.isFree_nat_iff p).mpr (hp_le.trans inf_le_left), ?_⟩
  exact Filter.tendsto_iff_comap.mpr (hp_le.trans inf_le_right)

/-- If $p$ is a free ultrafilter on $\mathbb{N}$ and $x : \mathbb{N} \to X$ converges to $y$ along
$p$, then $y$ is a cluster point of $x$ along `Filter.atTop`. -/
theorem mapClusterPt_of_isFree_tendsto {p : Ultrafilter ℕ} (hp : p.IsFree) {x : ℕ → X} {y : X}
    (h : Filter.Tendsto x p (𝓝 y)) : MapClusterPt y Filter.atTop x :=
  h.mapClusterPt.mono hp.le_atTop

/-- Every $p$-compact subset with respect to a free ultrafilter $p$ on $\mathbb{N}$ is countably
compact. -/
theorem IsPCompact.isCountablyCompact {p : Ultrafilter ℕ} (hp : p.IsFree) {s : Set X}
    (hs : IsPCompact p s) : IsCountablyCompact s := by
  rw [isCountablyCompact_iff_seq_clusterPt]
  intro x hx
  rcases Filter.eventually_atTop.mp hx with ⟨N, hN⟩
  let x' : ℕ → X := fun n ↦ x (n + N)
  have hx' : ∀ n, x' n ∈ s := fun n ↦ hN (n + N) (Nat.le_add_left N n)
  rcases hs x' hx' with ⟨y, hys, hy⟩
  have hcl : MapClusterPt y Filter.atTop x' := mapClusterPt_of_isFree_tendsto hp hy
  have hshift : Filter.Tendsto (fun n : ℕ ↦ n + N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a hab ↦ hab.trans (Nat.le_add_right a N)⟩
  exact ⟨y, hys, hcl.of_comp hshift⟩

/-- Every $p$-compact space with respect to a free ultrafilter $p$ on $\mathbb{N}$ is countably
compact. -/
theorem PCompactSpace.countablyCompactSpace {p : Ultrafilter ℕ} (hp : p.IsFree)
    [PCompactSpace p X] : CountablyCompactSpace X :=
  isCountablyCompact_univ_iff.mp (PCompactSpace.isPCompact_univ.isCountablyCompact hp)

/-- A topological space $X$ is countably compact if and only if every sequence in $X$ converges
along some free ultrafilter on $\mathbb{N}$. -/
theorem countablyCompactSpace_iff_forall_exists_isFree_tendsto :
    CountablyCompactSpace X ↔
      ∀ x : ℕ → X, ∃ p : Ultrafilter ℕ, p.IsFree ∧ ∃ y : X, Filter.Tendsto x p (𝓝 y) := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  constructor
  · intro h x
    rcases h x (Filter.Eventually.of_forall fun _ ↦ mem_univ _) with ⟨y, -, hy⟩
    rcases exists_isFree_tendsto_of_mapClusterPt hy with ⟨p, hp, hlim⟩
    exact ⟨p, hp, y, hlim⟩
  · intro h x _
    rcases h x with ⟨p, hp, y, hlim⟩
    exact ⟨y, mem_univ y, mapClusterPt_of_isFree_tendsto hp hlim⟩

end FreeUltrafilterBridge

/-! ### Tychonoff product theorem for $p$-compactness -/

section TychonoffPCompact

/-- **Tychonoff theorem for $p$-compactness**: an arbitrary Cartesian product of $p$-compact spaces
is $p$-compact (for a fixed ultrafilter $p$ on $\mathbb{N}$). -/
instance pCompactSpace_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {p : Ultrafilter ℕ} [∀ i, PCompactSpace p (X i)] : PCompactSpace p (∀ i, X i) := by
  rw [pCompactSpace_iff]
  intro x
  have hcoord : ∀ i : ι, ∃ y : X i, Filter.Tendsto (fun n ↦ x n i) p (𝓝 y) :=
    fun i ↦ pCompactSpace_iff.mp inferInstance (fun n ↦ x n i)
  choose y hy using hcoord
  exact ⟨y, tendsto_pi_nhds.mpr hy⟩

/-- If $X$ is $p$-compact for a free ultrafilter $p$ on $\mathbb{N}$, then every arbitrary power
$\iota \to X$ is countably compact. -/
theorem countablyCompactSpace_pi_of_pCompactSpace {ι X : Type*} [TopologicalSpace X]
    {p : Ultrafilter ℕ} (hp : p.IsFree) [PCompactSpace p X] :
    CountablyCompactSpace (ι → X) :=
  PCompactSpace.countablyCompactSpace (p := p) hp

end TychonoffPCompact

/-! ### Cardinality of free ultrafilters and the Ginsburg--Saks theorem -/

section GinsburgSaks

/-- The set of free ultrafilters on $\mathbb{N}$ has cardinality
$2^{\mathfrak{c}} = 2^{2^{\aleph_0}}$. -/
theorem Cardinal.mk_isFree_ultrafilter_nat :
    #{p : Ultrafilter ℕ // p.IsFree} = 2 ^ Cardinal.continuum := by
  have htotal : #(Ultrafilter ℕ) = 2 ^ Cardinal.continuum := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have hle : #{p : Ultrafilter ℕ // p.IsFree} ≤ 2 ^ Cardinal.continuum :=
    (Cardinal.mk_subtype_le _).trans_eq htotal
  refine le_antisymm hle ?_
  have hprin_le : #{p : Ultrafilter ℕ // ¬ p.IsFree} ≤ ℵ₀ := by
    have hsub : ∀ p : {p : Ultrafilter ℕ // ¬ p.IsFree}, ∃ n : ℕ, p.val = pure n := by
      rintro ⟨p, hp⟩
      rw [Ultrafilter.isFree_iff_notMem_of_finite] at hp
      push Not at hp
      rcases hp with ⟨s, hs, hsp⟩
      rcases p.eq_pure_of_finite_mem hs hsp with ⟨n, -, hnp⟩
      exact ⟨n, hnp⟩
    choose f hf using hsub
    have hf_inj : Injective f := fun p q hpq ↦ Subtype.ext (by rw [hf p, hf q, hpq])
    exact (Cardinal.mk_le_of_injective hf_inj).trans_eq Cardinal.mk_nat
  have hsum : #{p : Ultrafilter ℕ // p.IsFree} + #{p : Ultrafilter ℕ // ¬ p.IsFree} =
      #(Ultrafilter ℕ) := by
    classical
    simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
      Cardinal.mk_congr (Equiv.sumCompl (fun p : Ultrafilter ℕ ↦ p.IsFree))
  have hlt_aleph0 : (ℵ₀ : Cardinal.{0}) < 2 ^ Cardinal.continuum :=
    (Cardinal.cantor ℵ₀).trans (Cardinal.cantor Cardinal.continuum)
  by_contra hlt
  push Not at hlt
  have hge : 2 ^ Cardinal.continuum ≤ max #{p : Ultrafilter ℕ // p.IsFree} ℵ₀ := by
    calc
      2 ^ Cardinal.continuum = #{p : Ultrafilter ℕ // p.IsFree} +
          #{p : Ultrafilter ℕ // ¬ p.IsFree} := by rw [hsum, htotal]
      _ ≤ #{p : Ultrafilter ℕ // p.IsFree} + ℵ₀ := add_le_add_right hprin_le _
      _ ≤ max #{p : Ultrafilter ℕ // p.IsFree} ℵ₀ + max #{p : Ultrafilter ℕ // p.IsFree} ℵ₀ :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = max #{p : Ultrafilter ℕ // p.IsFree} ℵ₀ := by
        rw [Cardinal.add_eq_self (le_max_right _ _)]
  exact (not_le_of_gt (max_lt hlt hlt_aleph0)) hge

/-- **Ginsburg--Saks Theorem**: for any topological space $X$ and any index type $\iota$ of
cardinality at least $2^{\mathfrak{c}}$, the product power $\iota \to X$ is countably compact if
and only if $X$ is $p$-compact for some free ultrafilter $p$ on $\mathbb{N}$. -/
theorem countablyCompactSpace_pi_iff_exists_pCompactSpace.{u, v}
    {X : Type u} [TopologicalSpace X] {ι : Type v}
    (hι : Cardinal.lift.{v} ((2 : Cardinal.{0}) ^ Cardinal.continuum) ≤ Cardinal.lift.{0} #ι) :
    CountablyCompactSpace (ι → X) ↔ ∃ p : Ultrafilter ℕ, p.IsFree ∧ PCompactSpace p X := by
  refine ⟨fun hcc ↦ ?_, fun ⟨p, hp, _⟩ ↦ countablyCompactSpace_pi_of_pCompactSpace hp⟩
  by_cases hX : IsEmpty X
  · refine ⟨Filter.hyperfilter ℕ, Ultrafilter.isFree_hyperfilter ℕ, ?_⟩
    rw [pCompactSpace_iff]
    intro x
    exact False.elim (hX.false (x 0))
  · rw [not_isEmpty_iff] at hX
    let I : Type 0 := {p : Ultrafilter ℕ // p.IsFree}
    have hI_le : Cardinal.lift.{v} #I ≤ Cardinal.lift.{0} #ι := by
      rw [Cardinal.mk_isFree_ultrafilter_nat]
      exact hι
    rcases Cardinal.lift_mk_le'.mp hI_le with ⟨e⟩
    let π : (ι → X) → (I → X) := fun f p ↦ f (e p)
    have hπ_cont : Continuous π := continuous_pi fun p ↦ continuous_apply (e p)
    have hπ_surj : Surjective π := by
      classical
      intro g
      obtain ⟨x₀⟩ := hX
      refine ⟨fun i ↦ if h : ∃ p : I, e p = i then g h.choose else x₀, funext fun p ↦ ?_⟩
      have hex : ∃ q : I, e q = e p := ⟨p, rfl⟩
      simp only [π, dite_eq_left hex]
      exact congrArg g (e.injective hex.choose_spec)
    have hccI : CountablyCompactSpace (I → X) := by
      rw [← isCountablyCompact_univ_iff, ← hπ_surj.range_eq, ← image_univ]
      exact hcc.isCountablyCompact_univ.image hπ_cont
    by_contra hnone
    push Not at hnone
    have hfail : ∀ p : I, ∃ f : ℕ → X, ∀ y : X, ¬ Filter.Tendsto f p.val (𝓝 y) := by
      intro p
      have hnp : ¬ PCompactSpace p.val X := hnone p.val p.property
      rw [pCompactSpace_iff] at hnp
      push Not at hnp
      exact hnp
    choose f hf using hfail
    let D : ℕ → I → X := fun n p ↦ f p n
    rcases countablyCompactSpace_iff_forall_exists_isFree_tendsto.mp hccI D with
      ⟨q, hq, y, hy⟩
    exact hf ⟨q, hq⟩ (y ⟨q, hq⟩) ((tendsto_pi_nhds.mp hy) ⟨q, hq⟩)

/-- Universe-monomorphic (`Type 0`) specialization of the Ginsburg--Saks theorem: for any
topological space $X$ and any index type $\iota : \mathrm{Type}$ with
$2^{\mathfrak{c}} \le |\iota|$, the power $\iota \to X$ is countably compact if and only if $X$
is $p$-compact for some free ultrafilter $p$ on $\mathbb{N}$. -/
theorem countablyCompactSpace_pi_iff_exists_pCompactSpace_type
    {X : Type*} [TopologicalSpace X] {ι : Type}
    (hι : (2 : Cardinal.{0}) ^ Cardinal.continuum ≤ #ι) :
    CountablyCompactSpace (ι → X) ↔ ∃ p : Ultrafilter ℕ, p.IsFree ∧ PCompactSpace p X :=
  countablyCompactSpace_pi_iff_exists_pCompactSpace (by simpa only [Cardinal.lift_id] using hι)

/-- Ginsburg--Saks theorem on the canonical index type `{p : Ultrafilter ℕ // p.IsFree}`: the power
`{p : Ultrafilter ℕ // p.IsFree} → X` is countably compact if and only if $X$ is $p$-compact for
some free ultrafilter $p$ on $\mathbb{N}$. -/
theorem countablyCompactSpace_pi_isFree_iff_exists_pCompactSpace
    {X : Type*} [TopologicalSpace X] :
    CountablyCompactSpace ({p : Ultrafilter ℕ // p.IsFree} → X) ↔
      ∃ p : Ultrafilter ℕ, p.IsFree ∧ PCompactSpace p X :=
  countablyCompactSpace_pi_iff_exists_pCompactSpace_type
    (by rw [Cardinal.mk_isFree_ultrafilter_nat])

end GinsburgSaks

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- The two-point discrete space `Bool` is $p$-compact for every ultrafilter $p$ on $\mathbb{N}$. -/
theorem pCompactSpace_bool (p : Ultrafilter ℕ) : PCompactSpace p Bool :=
  inferInstance

/-- The discrete space $\mathbb{N}$ is not $p$-compact for any free ultrafilter $p$ on
$\mathbb{N}$. -/
theorem not_pCompactSpace_nat_of_isFree {p : Ultrafilter ℕ} (hp : p.IsFree) :
    ¬ PCompactSpace p ℕ := by
  intro h
  rcases pCompactSpace_iff.mp h id with ⟨n, hn⟩
  have hmem : {n} ∈ (p : Filter ℕ) := by
    have hnhds : ({n} : Set ℕ) ∈ 𝓝 n := by simp
    exact hn hnhds
  exact (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp {n} (finite_singleton n) hmem

/-- Nontrivial positive witness for `PCompactSpace`: for every ultrafilter $p$ on $\mathbb{N}$
and every universe `u`, there exists a nontrivial $p$-compact topological space in `Type u`,
witnessed by `ULift Bool`. -/
theorem exists_nontrivial_pCompactSpace.{u} (p : Ultrafilter ℕ) :
    ∃ (X : Type u) (t : TopologicalSpace X), Nontrivial X ∧ @PCompactSpace p X t :=
  ⟨ULift.{u} Bool, inferInstance, inferInstance,
    Homeomorph.ulift.pCompactSpace_iff.mpr (pCompactSpace_bool p)⟩

/-- Nontrivial negative witness for `PCompactSpace`: for every free ultrafilter $p$ on
$\mathbb{N}$ and every universe `u`, there exists a nontrivial topological space in `Type u` that
is not $p$-compact, witnessed by `ULift ℕ`. -/
theorem exists_nontrivial_not_pCompactSpace.{u} {p : Ultrafilter ℕ} (hp : p.IsFree) :
    ∃ (X : Type u) (t : TopologicalSpace X), Nontrivial X ∧ ¬ @PCompactSpace p X t :=
  ⟨ULift.{u} ℕ, inferInstance, inferInstance, fun h ↦
    not_pCompactSpace_nat_of_isFree hp (Homeomorph.ulift.pCompactSpace_iff.mp h)⟩

end Witnesses
