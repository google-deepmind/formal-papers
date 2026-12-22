module

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.Dynamics.Minimal
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Instances.ZMod

/-!
# Recurrence, Nonwandering Loci, and Minimal Subsets

This module develops discrete-time topological recurrence, uniform recurrence, nonwandering sets,
and minimal closed invariant subsets for maps $f : X \to X$ on topological spaces:
1. Return-time sets (`Dynamics.returnTimes`) and pairwise hitting-time sets
   (`Dynamics.hittingTimes`) in $\mathbb{N}$, together with their monotonicity, intersection, and
   preimage identities.
2. Pointwise recurrence (`Dynamics.IsRecurrentPt`, defined via `omegaLimit`), uniform recurrence
   (`Dynamics.IsUniformlyRecurrentPt`, defined via syndetic return times `Set.IsAddSyndeticSet`),
   nonwandering points (`Dynamics.IsNonwanderingPt`), their global loci (`Dynamics.recurrentSet`,
   `Dynamics.uniformlyRecurrentSet`, `Dynamics.nonwanderingSet`), and minimal closed forward
   invariant subsets (`Dynamics.IsMinimalSubset`).
3. The recurrence hierarchy
   $\mathrm{Per}(f) \subseteq \mathrm{UR}(f) \subseteq \mathrm{Rec}(f) \subseteq \Omega(f)$,
   topological closedness of $\Omega(f)$, forward invariance of all three loci under continuous
   maps, pairwise dichotomy and dense-orbit characterizations of minimal subsets, and the bridge
   between `Dynamics.IsMinimalSubset` on `Set.univ` and `AddAction.IsMinimal` for
   `Flow.fromIter`.
4. Birkhoff's minimal-set theorem (`Dynamics.exists_isMinimalSubset_of_isCompact_isClosed`,
   `Dynamics.exists_isMinimalSubset_of_isCompact`, `Dynamics.exists_isMinimalSubset_univ`),
   surjectivity $f(M) = M$ on compact minimal subsets in Hausdorff spaces, uniform recurrence of
   every point in a compact minimal subset (with zero separation axioms), and the
   Gottschalk--Hedlund theorem (`Dynamics.IsUniformlyRecurrentPt.isMinimalSubset_closure_orbit`,
   `Dynamics.isUniformlyRecurrentPt_iff_isMinimalSubset_closure_orbit`) on regular and compact
   regular spaces.
5. Explicit computations and `[Nontrivial]` separation witnesses on $\mathbb{Z}$ and
   $\mathrm{ZMod}\,2$.

## Main declarations

- `Dynamics.returnTimes`, `Dynamics.hittingTimes`: return-time and pairwise hitting-time sets in
  $\mathbb{N}$.
- `Dynamics.IsRecurrentPt`, `Dynamics.recurrentSet`, `Dynamics.IsUniformlyRecurrentPt`,
  `Dynamics.uniformlyRecurrentSet`, `Dynamics.IsNonwanderingPt`, `Dynamics.nonwanderingSet`,
  `Dynamics.IsMinimalSubset`: recurrence predicates, global loci, and minimal closed invariant
  subsets.
- `Dynamics.periodicPts_subset_uniformlyRecurrentSet`,
  `Dynamics.uniformlyRecurrentSet_subset_recurrentSet`,
  `Dynamics.recurrentSet_subset_nonwanderingSet`, `Dynamics.isClosed_nonwanderingSet`,
  `Dynamics.mapsTo_recurrentSet`, `Dynamics.mapsTo_uniformlyRecurrentSet`,
  `Dynamics.mapsTo_nonwanderingSet`: recurrence hierarchy, closedness of $\Omega(f)$, and forward
  invariance.
- `Dynamics.IsMinimalSubset.eq_or_disjoint`,
  `Dynamics.isMinimalSubset_iff_forall_closure_orbit_eq`,
  `Dynamics.isMinimalSubset_univ_iff`, `Dynamics.isMinimalSubset_univ_iff_addAction_isMinimal`:
  dichotomy, orbit-closure characterization, and `AddAction.IsMinimal` equivalence.
- `Dynamics.exists_isMinimalSubset_of_isCompact_isClosed`,
  `Dynamics.exists_isMinimalSubset_of_isCompact`,
  `Dynamics.IsMinimalSubset.image_eq_of_isCompact`,
  `Dynamics.IsMinimalSubset.isUniformlyRecurrentPt_of_isCompact`,
  `Dynamics.exists_isUniformlyRecurrentPt_of_isCompact_isClosed`,
  `Dynamics.exists_isUniformlyRecurrentPt_of_isCompact`,
  `Dynamics.IsUniformlyRecurrentPt.isMinimalSubset_closure_orbit`,
  `Dynamics.isUniformlyRecurrentPt_iff_isMinimalSubset_closure_orbit`: Birkhoff minimal-set
  theorem and Gottschalk--Hedlund theorem.
- `Dynamics.nonwanderingSet_add_one_int`, `Dynamics.periodicPts_neg_int`,
  `Dynamics.isMinimalSubset_univ_add_one_zmod_two`,
  `Dynamics.not_isMinimalSubset_univ_id_zmod_two`,
  `Dynamics.exists_nontrivial_isUniformlyRecurrentPt`,
  `Dynamics.exists_nontrivial_not_isNonwanderingPt`,
  `Dynamics.exists_nontrivial_isMinimalSubset`,
  `Dynamics.exists_nontrivial_not_isMinimalSubset`: concrete loci and `[Nontrivial]` separation
  witnesses.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter
open scoped Topology

section ReturnAndHittingTimes

variable {X : Type*}

/-- The set of return times $N(x, U) = \{n \in \mathbb{N} \mid f^{[n]}(x) \in U\}$ at which the
forward trajectory of $x \in X$ under $f : X \to X$ visits a target set $U \subseteq X$. -/
def returnTimes (f : X → X) (x : X) (U : Set X) : Set ℕ :=
  {n : ℕ | f^[n] x ∈ U}

/-- Definitional unfolding of `Dynamics.returnTimes`. -/
lemma returnTimes_def (f : X → X) (x : X) (U : Set X) :
    returnTimes f x U = {n : ℕ | f^[n] x ∈ U} :=
  rfl

/-- An index $n \in \mathbb{N}$ belongs to `Dynamics.returnTimes` $f$ $x$ $U$ if and only if
$f^{[n]}(x) \in U$. -/
@[simp, grind =]
lemma mem_returnTimes_iff {f : X → X} {x : X} {U : Set X} {n : ℕ} :
    n ∈ returnTimes f x U ↔ f^[n] x ∈ U :=
  Iff.rfl

/-- Zero belongs to `Dynamics.returnTimes` $f$ $x$ $U$ if and only if $x \in U$. -/
theorem zero_mem_returnTimes_iff {f : X → X} {x : X} {U : Set X} :
    0 ∈ returnTimes f x U ↔ x ∈ U :=
  Iff.rfl

/-- Return-time sets are monotone in the target subset $U \subseteq X$. -/
theorem returnTimes_mono {f : X → X} {x : X} {U V : Set X} (hUV : U ⊆ V) :
    returnTimes f x U ⊆ returnTimes f x V :=
  fun _ hn ↦ hUV hn

/-- Return times into an intersection $U \cap V$ equal the intersection of the individual
return-time sets. -/
theorem returnTimes_inter (f : X → X) (x : X) (U V : Set X) :
    returnTimes f x (U ∩ V) = returnTimes f x U ∩ returnTimes f x V :=
  rfl

/-- The set of return times into `Set.univ` is all of $\mathbb{N}$. -/
@[simp]
theorem returnTimes_univ (f : X → X) (x : X) :
    returnTimes f x Set.univ = Set.univ := by
  ext n
  simp

/-- The set of return times into the empty set is empty. -/
@[simp]
theorem returnTimes_empty (f : X → X) (x : X) :
    returnTimes f x ∅ = ∅ := by
  ext n
  simp

/-- The set of hitting times $N(U, V) = \{n \in \mathbb{N} \mid f^{[n]}(U) \cap V \neq \emptyset\}$
at which the $n$-th forward image of $U \subseteq X$ under $f : X \to X$ meets $V \subseteq X$. -/
def hittingTimes (f : X → X) (U V : Set X) : Set ℕ :=
  {n : ℕ | (f^[n] '' U ∩ V).Nonempty}

/-- Definitional unfolding of `Dynamics.hittingTimes`. -/
lemma hittingTimes_def (f : X → X) (U V : Set X) :
    hittingTimes f U V = {n : ℕ | (f^[n] '' U ∩ V).Nonempty} :=
  rfl

/-- An index $n \in \mathbb{N}$ belongs to `Dynamics.hittingTimes` $f$ $U$ $V$ if and only if
$(f^{[n]}(U) \cap V)$ is nonempty. -/
@[simp, grind =]
lemma mem_hittingTimes_iff {f : X → X} {U V : Set X} {n : ℕ} :
    n ∈ hittingTimes f U V ↔ (f^[n] '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Characterization of `Dynamics.hittingTimes` via preimages: $n \in N(U, V)$ if and only if
$U \cap f^{-[n]}(V)$ is nonempty. -/
theorem mem_hittingTimes_iff_preimage {f : X → X} {U V : Set X} {n : ℕ} :
    n ∈ hittingTimes f U V ↔ (U ∩ f^[n] ⁻¹' V).Nonempty := by
  rw [mem_hittingTimes_iff, image_inter_nonempty_iff]

/-- Hitting times from a singleton $\{x\}$ into $U$ coincide with `Dynamics.returnTimes` $f$ $x$
$U$. -/
@[simp]
theorem hittingTimes_singleton_left (f : X → X) (x : X) (U : Set X) :
    hittingTimes f {x} U = returnTimes f x U := by
  ext n
  simp

/-- Hitting-time sets are monotone in both the source set $U$ and target set $V$. -/
theorem hittingTimes_mono {f : X → X} {U₁ U₂ V₁ V₂ : Set X} (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) :
    hittingTimes f U₁ V₁ ⊆ hittingTimes f U₂ V₂ := by
  intro n hn
  rw [mem_hittingTimes_iff_preimage] at hn ⊢
  exact hn.mono (inter_subset_inter hU (preimage_mono hV))

end ReturnAndHittingTimes

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- A point $x \in X$ is recurrent for $f : X \to X$ if $x$ belongs to its own $\omega$-limit set
$\omega_f(\{x\})$ along `Filter.atTop` on $\mathbb{N}$. -/
def IsRecurrentPt (f : X → X) (x : X) : Prop :=
  x ∈ omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}

/-- Definitional unfolding of `Dynamics.IsRecurrentPt`. -/
lemma isRecurrentPt_def (f : X → X) (x : X) :
    IsRecurrentPt f x = (x ∈ omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}) :=
  rfl

/-- Simp characterization of `Dynamics.IsRecurrentPt` via `omegaLimit`. -/
@[simp, grind =]
lemma isRecurrentPt_iff {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ x ∈ omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x} :=
  Iff.rfl

/-- Filter-frequent characterization of `Dynamics.IsRecurrentPt`: $x$ is recurrent if and only if
for every neighborhood $U \in \mathcal{N}(x)$, $f^{[n]}(x) \in U$ frequently along `Filter.atTop`.
-/
theorem isRecurrentPt_iff_frequently {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, ∃ᶠ n in Filter.atTop, f^[n] x ∈ U := by
  simp_rw [isRecurrentPt_iff, mem_omegaLimit_singleton_iff_mapClusterPt,
    mapClusterPt_iff_frequently]

/-- Cofinal return-time characterization of `Dynamics.IsRecurrentPt`: $x$ is recurrent if and only
if every neighborhood $U \in \mathcal{N}(x)$ is visited at arbitrarily large times $n \ge M$. -/
theorem isRecurrentPt_iff_forall_nhds {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, ∀ M : ℕ, ∃ n ≥ M, f^[n] x ∈ U := by
  simp_rw [isRecurrentPt_iff_frequently, Filter.frequently_atTop]

/-- Open-neighborhood characterization of `Dynamics.IsRecurrentPt`: $x$ is recurrent if and only if
every open neighborhood $U$ of $x$ contains $f^{[n]}(x)$ for arbitrarily large $n \ge M$. -/
theorem isRecurrentPt_iff_isOpen {f : X → X} {x : X} :
    IsRecurrentPt f x ↔ ∀ U : Set X, IsOpen U → x ∈ U → ∀ M : ℕ, ∃ n ≥ M, f^[n] x ∈ U := by
  rw [isRecurrentPt_iff_forall_nhds]
  refine ⟨fun h U hU hx M ↦ h U (hU.mem_nhds hx) M, fun h U hU M ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  rcases h V hVo hxV M with ⟨n, hnM, hnV⟩
  exact ⟨n, hnM, hVU hnV⟩

/-- The recurrent locus $\mathrm{Rec}(f) = \{x \in X \mid \mathrm{IsRecurrentPt}\,f\,x\}$ of a
self-map $f : X \to X$. -/
def recurrentSet (f : X → X) : Set X :=
  {x : X | IsRecurrentPt f x}

/-- Definitional unfolding of `Dynamics.recurrentSet`. -/
lemma recurrentSet_def (f : X → X) :
    recurrentSet f = {x : X | IsRecurrentPt f x} :=
  rfl

/-- Membership in `Dynamics.recurrentSet` is equivalent to `Dynamics.IsRecurrentPt`. -/
@[simp, grind =]
lemma mem_recurrentSet_iff {f : X → X} {x : X} :
    x ∈ recurrentSet f ↔ IsRecurrentPt f x :=
  Iff.rfl

/-- A point $x \in X$ is uniformly recurrent (almost periodic in the sense of Birkhoff) for
$f : X \to X$ if for every neighborhood $U \in \mathcal{N}(x)$, the return-time set $N(x, U)$ is
additively syndetic in $\mathbb{N}$ (`Set.IsAddSyndeticSet`). -/
def IsUniformlyRecurrentPt (f : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, Set.IsAddSyndeticSet (returnTimes f x U)

/-- Definitional unfolding of `Dynamics.IsUniformlyRecurrentPt`. -/
lemma isUniformlyRecurrentPt_def (f : X → X) (x : X) :
    IsUniformlyRecurrentPt f x = ∀ U ∈ 𝓝 x, Set.IsAddSyndeticSet (returnTimes f x U) :=
  rfl

/-- Simp characterization of `Dynamics.IsUniformlyRecurrentPt`. -/
@[simp, grind =]
lemma isUniformlyRecurrentPt_iff {f : X → X} {x : X} :
    IsUniformlyRecurrentPt f x ↔ ∀ U ∈ 𝓝 x, Set.IsAddSyndeticSet (returnTimes f x U) :=
  Iff.rfl

/-- Open-neighborhood characterization of `Dynamics.IsUniformlyRecurrentPt`: $x$ is uniformly
recurrent if and only if `Dynamics.returnTimes` $f$ $x$ $U$ is additively syndetic for every open
set $U$ containing $x$. -/
theorem isUniformlyRecurrentPt_iff_isOpen {f : X → X} {x : X} :
    IsUniformlyRecurrentPt f x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → Set.IsAddSyndeticSet (returnTimes f x U) := by
  rw [isUniformlyRecurrentPt_iff]
  refine ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  exact (h V hVo hxV).mono (returnTimes_mono hVU)

/-- Explicit finite-window characterization of `Dynamics.IsUniformlyRecurrentPt`: for every
neighborhood $U \in \mathcal{N}(x)$ there exists a finite set $F \subseteq \mathbb{N}$ of shifts
such that every time $m \in \mathbb{N}$ admits $t \in F$ with $f^{[t + m]}(x) \in U$. -/
theorem isUniformlyRecurrentPt_iff_finset {f : X → X} {x : X} :
    IsUniformlyRecurrentPt f x ↔
      ∀ U ∈ 𝓝 x, ∃ F : Finset ℕ, ∀ m : ℕ, ∃ t ∈ F, f^[t + m] x ∈ U := by
  simp_rw [isUniformlyRecurrentPt_iff, Set.isAddSyndeticSet_iff, mem_returnTimes_iff]

/-- The uniformly recurrent locus $\mathrm{UR}(f) = \{x \in X \mid
\mathrm{IsUniformlyRecurrentPt}\,f\,x\}$ of $f : X \to X$. -/
def uniformlyRecurrentSet (f : X → X) : Set X :=
  {x : X | IsUniformlyRecurrentPt f x}

/-- Definitional unfolding of `Dynamics.uniformlyRecurrentSet`. -/
lemma uniformlyRecurrentSet_def (f : X → X) :
    uniformlyRecurrentSet f = {x : X | IsUniformlyRecurrentPt f x} :=
  rfl

/-- Membership in `Dynamics.uniformlyRecurrentSet` is equivalent to
`Dynamics.IsUniformlyRecurrentPt`. -/
@[simp, grind =]
lemma mem_uniformlyRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ uniformlyRecurrentSet f ↔ IsUniformlyRecurrentPt f x :=
  Iff.rfl

/-- A point $x \in X$ is nonwandering for $f : X \to X$ if for every neighborhood
$U \in \mathcal{N}(x)$ there exists $n \ge 1$ such that $U \cap f^{-[n]}(U)$ is nonempty. -/
def IsNonwanderingPt (f : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ n ≥ 1, (U ∩ f^[n] ⁻¹' U).Nonempty

/-- Definitional unfolding of `Dynamics.IsNonwanderingPt`. -/
lemma isNonwanderingPt_def (f : X → X) (x : X) :
    IsNonwanderingPt f x = ∀ U ∈ 𝓝 x, ∃ n ≥ 1, (U ∩ f^[n] ⁻¹' U).Nonempty :=
  rfl

/-- Simp characterization of `Dynamics.IsNonwanderingPt`. -/
@[simp, grind =]
lemma isNonwanderingPt_iff {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔ ∀ U ∈ 𝓝 x, ∃ n ≥ 1, (U ∩ f^[n] ⁻¹' U).Nonempty :=
  Iff.rfl

/-- Forward-image characterization of `Dynamics.IsNonwanderingPt`: $x$ is nonwandering if and only
if for every $U \in \mathcal{N}(x)$ there exists $n \ge 1$ with $(f^{[n]}(U) \cap U)$ nonempty. -/
theorem isNonwanderingPt_iff_image {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔ ∀ U ∈ 𝓝 x, ∃ n ≥ 1, (f^[n] '' U ∩ U).Nonempty := by
  simp_rw [isNonwanderingPt_iff, image_inter_nonempty_iff]

/-- Open-neighborhood characterization of `Dynamics.IsNonwanderingPt`: $x$ is nonwandering if and
only if every open neighborhood $U$ of $x$ satisfies $U \cap f^{-[n]}(U) \neq \emptyset$ for some
$n \ge 1$. -/
theorem isNonwanderingPt_iff_isOpen {f : X → X} {x : X} :
    IsNonwanderingPt f x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ n ≥ 1, (U ∩ f^[n] ⁻¹' U).Nonempty := by
  rw [isNonwanderingPt_iff]
  refine ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  rcases h V hVo hxV with ⟨n, hn, y, hyV, hfyV⟩
  exact ⟨n, hn, y, hVU hyV, hVU hfyV⟩

/-- The nonwandering set $\Omega(f) = \{x \in X \mid \mathrm{IsNonwanderingPt}\,f\,x\}$ of a
self-map $f : X \to X$. -/
def nonwanderingSet (f : X → X) : Set X :=
  {x : X | IsNonwanderingPt f x}

/-- Definitional unfolding of `Dynamics.nonwanderingSet`. -/
lemma nonwanderingSet_def (f : X → X) :
    nonwanderingSet f = {x : X | IsNonwanderingPt f x} :=
  rfl

/-- Membership in `Dynamics.nonwanderingSet` is equivalent to `Dynamics.IsNonwanderingPt`. -/
@[simp, grind =]
lemma mem_nonwanderingSet_iff {f : X → X} {x : X} :
    x ∈ nonwanderingSet f ↔ IsNonwanderingPt f x :=
  Iff.rfl

/-- A subset $M \subseteq X$ is a minimal closed forward-invariant subset for $f : X \to X$ if $M$
is nonempty, closed, and forward invariant ($f(M) \subseteq M$), and contains no proper nonempty
closed forward-invariant subset. -/
def IsMinimalSubset (f : X → X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ Set.MapsTo f M M ∧
    ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → Set.MapsTo f K K → K = M

/-- Definitional unfolding of `Dynamics.IsMinimalSubset`. -/
lemma isMinimalSubset_def (f : X → X) (M : Set X) :
    IsMinimalSubset f M =
      (M.Nonempty ∧ IsClosed M ∧ Set.MapsTo f M M ∧
        ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → Set.MapsTo f K K → K = M) :=
  rfl

/-- Simp characterization of `Dynamics.IsMinimalSubset`. -/
@[simp, grind =]
lemma isMinimalSubset_iff {f : X → X} {M : Set X} :
    IsMinimalSubset f M ↔
      M.Nonempty ∧ IsClosed M ∧ Set.MapsTo f M M ∧
        ∀ K : Set X, K ⊆ M → K.Nonempty → IsClosed K → Set.MapsTo f K K → K = M :=
  Iff.rfl

/-- Every minimal subset is nonempty. -/
theorem IsMinimalSubset.nonempty {f : X → X} {M : Set X} (hM : IsMinimalSubset f M) :
    M.Nonempty :=
  hM.1

/-- Every minimal subset is closed. -/
theorem IsMinimalSubset.isClosed {f : X → X} {M : Set X} (hM : IsMinimalSubset f M) :
    IsClosed M :=
  hM.2.1

/-- Every minimal subset is forward invariant under $f$. -/
theorem IsMinimalSubset.mapsTo {f : X → X} {M : Set X} (hM : IsMinimalSubset f M) :
    Set.MapsTo f M M :=
  hM.2.2.1

/-- Any nonempty closed forward-invariant subset contained in a minimal subset $M$ equals $M$. -/
theorem IsMinimalSubset.eq_of_subset {f : X → X} {M K : Set X} (hM : IsMinimalSubset f M)
    (hKM : K ⊆ M) (hKne : K.Nonempty) (hKcl : IsClosed K) (hKinv : Set.MapsTo f K K) :
    K = M :=
  hM.2.2.2 K hKM hKne hKcl hKinv

end Definitions

section HierarchyAndMinimalSets

variable {X : Type*} [TopologicalSpace X]

/-- Every periodic point $x$ of positive period $p > 0$ for $f : X \to X$ is uniformly recurrent,
with syndetic return-time window $\{0, 1, \dots, p\}$. -/
theorem isUniformlyRecurrentPt_of_isPeriodicPt {f : X → X} {p : ℕ} {x : X} (hp : 0 < p)
    (hx : Function.IsPeriodicPt f p x) : IsUniformlyRecurrentPt f x := by
  rw [isUniformlyRecurrentPt_iff_finset]
  intro U hU
  refine ⟨Finset.range (p + 1), fun m ↦ ?_⟩
  have hle : m % p ≤ p := (Nat.mod_lt m hp).le
  refine ⟨p - m % p, Finset.mem_range.mpr (by omega), ?_⟩
  have hdiv : p ∣ p - m % p + m := ⟨m / p + 1, by
    calc p - m % p + m
      _ = p - m % p + (p * (m / p) + m % p) := by rw [Nat.div_add_mod]
      _ = p + p * (m / p) := by omega
      _ = p * (m / p + 1) := by rw [Nat.mul_succ, add_comm]⟩
  rw [(hx.trans_dvd hdiv).eq]
  exact mem_of_mem_nhds hU

/-- The set of periodic points `Function.periodicPts` $f$ is contained in
`Dynamics.uniformlyRecurrentSet` $f$. -/
theorem periodicPts_subset_uniformlyRecurrentSet (f : X → X) :
    Function.periodicPts f ⊆ uniformlyRecurrentSet f :=
  fun _ ⟨_, hp, hx⟩ ↦ isUniformlyRecurrentPt_of_isPeriodicPt hp hx

/-- Every uniformly recurrent point for $f : X \to X$ is recurrent. -/
theorem IsUniformlyRecurrentPt.isRecurrentPt {f : X → X} {x : X}
    (hx : IsUniformlyRecurrentPt f x) : IsRecurrentPt f x := by
  rw [isRecurrentPt_iff_forall_nhds]
  intro U hU M
  rcases isUniformlyRecurrentPt_iff_finset.mp hx U hU with ⟨F, hF⟩
  rcases hF M with ⟨t, _, htm⟩
  exact ⟨t + M, Nat.le_add_left M t, htm⟩

/-- The uniformly recurrent locus is contained in the recurrent locus:
$\mathrm{UR}(f) \subseteq \mathrm{Rec}(f)$. -/
theorem uniformlyRecurrentSet_subset_recurrentSet (f : X → X) :
    uniformlyRecurrentSet f ⊆ recurrentSet f :=
  fun _ hx ↦ hx.isRecurrentPt

/-- Every recurrent point for $f : X \to X$ is nonwandering. -/
theorem IsRecurrentPt.isNonwanderingPt {f : X → X} {x : X} (hx : IsRecurrentPt f x) :
    IsNonwanderingPt f x := by
  rw [isNonwanderingPt_iff]
  intro U hU
  rcases isRecurrentPt_iff_forall_nhds.mp hx U hU 1 with ⟨n, hn, hfn⟩
  exact ⟨n, hn, x, mem_of_mem_nhds hU, hfn⟩

/-- The recurrent locus is contained in the nonwandering set:
$\mathrm{Rec}(f) \subseteq \Omega(f)$. -/
theorem recurrentSet_subset_nonwanderingSet (f : X → X) :
    recurrentSet f ⊆ nonwanderingSet f :=
  fun _ hx ↦ hx.isNonwanderingPt

/-- The nonwandering set $\Omega(f)$ is closed in $X$ for any map $f : X \to X$ (without requiring
continuity of $f$). -/
theorem isClosed_nonwanderingSet (f : X → X) : IsClosed (nonwanderingSet f) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_compl_iff, mem_nonwanderingSet_iff, isNonwanderingPt_iff] at hx
  push Not at hx
  rcases hx with ⟨U, hU, hUempty⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  refine ⟨V, fun y hyV hyNW ↦ ?_, hVo, hxV⟩
  rcases isNonwanderingPt_iff.mp hyNW V (hVo.mem_nhds hyV) with ⟨n, hn, z, hzV, hfzV⟩
  have hzU : z ∈ U ∩ f^[n] ⁻¹' U := ⟨hVU hzV, hVU hfzV⟩
  rw [hUempty n hn] at hzU
  exact hzU

/-- The closure of the recurrent locus is contained in the nonwandering set:
$\overline{\mathrm{Rec}(f)} \subseteq \Omega(f)$. -/
theorem closure_recurrentSet_subset_nonwanderingSet (f : X → X) :
    closure (recurrentSet f) ⊆ nonwanderingSet f :=
  closure_minimal (recurrentSet_subset_nonwanderingSet f) (isClosed_nonwanderingSet f)

/-- The closure of the uniformly recurrent locus is contained in the nonwandering set:
$\overline{\mathrm{UR}(f)} \subseteq \Omega(f)$. -/
theorem closure_uniformlyRecurrentSet_subset_nonwanderingSet (f : X → X) :
    closure (uniformlyRecurrentSet f) ⊆ nonwanderingSet f :=
  closure_minimal
    ((uniformlyRecurrentSet_subset_recurrentSet f).trans (recurrentSet_subset_nonwanderingSet f))
    (isClosed_nonwanderingSet f)

/-- The closure of the periodic points is contained in the nonwandering set:
$\overline{\mathrm{Per}(f)} \subseteq \Omega(f)$. -/
theorem closure_periodicPts_subset_nonwanderingSet (f : X → X) :
    closure (Function.periodicPts f) ⊆ nonwanderingSet f :=
  closure_minimal
    ((periodicPts_subset_uniformlyRecurrentSet f).trans
      ((uniformlyRecurrentSet_subset_recurrentSet f).trans
        (recurrentSet_subset_nonwanderingSet f)))
    (isClosed_nonwanderingSet f)

/-- Under a continuous map $f : X \to X$, the forward image $f(x)$ of a recurrent point $x$ is
recurrent. -/
theorem IsRecurrentPt.map {f : X → X} (hf : Continuous f) {x : X} (hx : IsRecurrentPt f x) :
    IsRecurrentPt f (f x) := by
  rw [isRecurrentPt_iff_forall_nhds] at hx ⊢
  intro U hU M
  rcases hx (f ⁻¹' U) (hf.continuousAt hU) M with ⟨n, hnM, hfn⟩
  refine ⟨n, hnM, ?_⟩
  rw [← Function.iterate_succ_apply f n x, Function.iterate_succ_apply' f n x]
  exact hfn

/-- The recurrent locus $\mathrm{Rec}(f)$ is forward invariant under a continuous map $f$. -/
theorem mapsTo_recurrentSet {f : X → X} (hf : Continuous f) :
    Set.MapsTo f (recurrentSet f) (recurrentSet f) :=
  fun _ hx ↦ hx.map hf

/-- Under a continuous map $f : X \to X$, the forward image $f(x)$ of a uniformly recurrent point
$x$ is uniformly recurrent. -/
theorem IsUniformlyRecurrentPt.map {f : X → X} (hf : Continuous f) {x : X}
    (hx : IsUniformlyRecurrentPt f x) : IsUniformlyRecurrentPt f (f x) := by
  rw [isUniformlyRecurrentPt_iff_finset] at hx ⊢
  intro U hU
  rcases hx (f ⁻¹' U) (hf.continuousAt hU) with ⟨F, hF⟩
  refine ⟨F, fun m ↦ ?_⟩
  rcases hF m with ⟨t, htF, htm⟩
  refine ⟨t, htF, ?_⟩
  rw [← Function.iterate_succ_apply f (t + m) x, Function.iterate_succ_apply' f (t + m) x]
  exact htm

/-- The uniformly recurrent locus $\mathrm{UR}(f)$ is forward invariant under a continuous map $f$.
-/
theorem mapsTo_uniformlyRecurrentSet {f : X → X} (hf : Continuous f) :
    Set.MapsTo f (uniformlyRecurrentSet f) (uniformlyRecurrentSet f) :=
  fun _ hx ↦ hx.map hf

/-- Under a continuous map $f : X \to X$, the forward image $f(x)$ of a nonwandering point $x$ is
nonwandering. -/
theorem IsNonwanderingPt.map {f : X → X} (hf : Continuous f) {x : X}
    (hx : IsNonwanderingPt f x) : IsNonwanderingPt f (f x) := by
  rw [isNonwanderingPt_iff] at hx ⊢
  intro U hU
  rcases hx (f ⁻¹' U) (hf.continuousAt hU) with ⟨n, hn, y, hyU, hfyU⟩
  refine ⟨n, hn, f y, hyU, ?_⟩
  rw [mem_preimage, ← Function.iterate_succ_apply f n y, Function.iterate_succ_apply' f n y]
  exact hfyU

/-- The nonwandering set $\Omega(f)$ is forward invariant under a continuous map $f$. -/
theorem mapsTo_nonwanderingSet {f : X → X} (hf : Continuous f) :
    Set.MapsTo f (nonwanderingSet f) (nonwanderingSet f) :=
  fun _ hx ↦ hx.map hf

/-- Two minimal subsets $M_1, M_2 \subseteq X$ for $f : X \to X$ are either equal or disjoint. -/
theorem IsMinimalSubset.eq_or_disjoint {f : X → X} {M₁ M₂ : Set X}
    (hM₁ : IsMinimalSubset f M₁) (hM₂ : IsMinimalSubset f M₂) :
    M₁ = M₂ ∨ Disjoint M₁ M₂ := by
  by_cases hdisj : Disjoint M₁ M₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hcl : IsClosed (M₁ ∩ M₂) := hM₁.isClosed.inter hM₂.isClosed
    have hinv : Set.MapsTo f (M₁ ∩ M₂) (M₁ ∩ M₂) := hM₁.mapsTo.inter_inter hM₂.mapsTo
    have heq₁ : M₁ ∩ M₂ = M₁ := hM₁.eq_of_subset inter_subset_left hdisj hcl hinv
    have heq₂ : M₁ ∩ M₂ = M₂ := hM₂.eq_of_subset inter_subset_right hdisj hcl hinv
    exact Or.inl (heq₁.symm.trans heq₂)

private lemma mapsTo_closure_orbit {f : X → X} (hf : Continuous f) (x : X) :
    Set.MapsTo f (closure (Set.range fun n : ℕ ↦ f^[n] x))
      (closure (Set.range fun n : ℕ ↦ f^[n] x)) := by
  refine MapsTo.closure (fun _ ↦ ?_) hf
  rintro ⟨n, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩

/-- For a continuous map $f : X \to X$, the forward orbit closure of every point $x \in M$ in a
minimal subset $M$ equals $M$. -/
theorem IsMinimalSubset.closure_orbit_eq {f : X → X} {M : Set X} (hf : Continuous f)
    (hM : IsMinimalSubset f M) {x : X} (hx : x ∈ M) :
    closure (Set.range fun n : ℕ ↦ f^[n] x) = M := by
  have horb_sub : Set.range (fun n : ℕ ↦ f^[n] x) ⊆ M := by
    rintro _ ⟨n, rfl⟩
    exact hM.mapsTo.iterate n hx
  exact hM.eq_of_subset (closure_minimal horb_sub hM.isClosed)
    ⟨x, subset_closure ⟨0, rfl⟩⟩ isClosed_closure (mapsTo_closure_orbit hf x)

/-- If $M \subseteq X$ is nonempty, closed, and forward invariant, and every point $x \in M$ has
forward orbit closure equal to $M$, then $M$ is a minimal subset for $f$. -/
theorem isMinimalSubset_of_forall_closure_orbit_eq {f : X → X} {M : Set X} (hMne : M.Nonempty)
    (hMcl : IsClosed M) (hMinv : Set.MapsTo f M M)
    (horb : ∀ x ∈ M, closure (Set.range fun n : ℕ ↦ f^[n] x) = M) :
    IsMinimalSubset f M := by
  refine ⟨hMne, hMcl, hMinv, fun K hKM hKne hKcl hKinv ↦ Subset.antisymm hKM ?_⟩
  rcases hKne with ⟨x, hxK⟩
  rw [← horb x (hKM hxK)]
  refine closure_minimal ?_ hKcl
  rintro _ ⟨n, rfl⟩
  exact hKinv.iterate n hxK

/-- Orbit-closure characterization of `Dynamics.IsMinimalSubset` for a continuous map $f : X \to X$:
$M$ is minimal if and only if $M$ is nonempty, closed, forward invariant, and every forward orbit in
$M$ is dense in $M$. -/
theorem isMinimalSubset_iff_forall_closure_orbit_eq {f : X → X} {M : Set X} (hf : Continuous f) :
    IsMinimalSubset f M ↔
      M.Nonempty ∧ IsClosed M ∧ Set.MapsTo f M M ∧
        ∀ x ∈ M, closure (Set.range fun n : ℕ ↦ f^[n] x) = M := by
  refine ⟨fun hM ↦ ⟨hM.nonempty, hM.isClosed, hM.mapsTo, fun _ hx ↦ hM.closure_orbit_eq hf hx⟩,
    fun ⟨hMne, hMcl, hMinv, horb⟩ ↦
      isMinimalSubset_of_forall_closure_orbit_eq hMne hMcl hMinv horb⟩

/-- The ambient space `Set.univ` is a minimal subset for a continuous map $f : X \to X$ if and only
if $X$ is nonempty and every point $x \in X$ has dense forward orbit in $X$. -/
theorem isMinimalSubset_univ_iff {f : X → X} (hf : Continuous f) :
    IsMinimalSubset f (Set.univ : Set X) ↔
      Nonempty X ∧ ∀ x : X, Dense (Set.range fun n : ℕ ↦ f^[n] x) := by
  rw [isMinimalSubset_iff_forall_closure_orbit_eq hf]
  simp only [nonempty_iff_univ_nonempty, isClosed_univ, mapsTo_univ, mem_univ, forall_const,
    dense_iff_closure_eq, true_and]

/-- Bridge to Mathlib's `AddAction.IsMinimal`: for a continuous map $f : X \to X$, `Set.univ` is a
minimal subset in the sense of `Dynamics.IsMinimalSubset` if and only if $X$ is nonempty and the
additive $\mathbb{N}$-action induced by `Flow.fromIter` $hf$ satisfies `AddAction.IsMinimal`. -/
theorem isMinimalSubset_univ_iff_addAction_isMinimal {f : X → X} (hf : Continuous f) :
    IsMinimalSubset f (Set.univ : Set X) ↔
      Nonempty X ∧ @AddAction.IsMinimal ℕ X _ _ (Flow.fromIter hf).toAddAction := by
  rw [isMinimalSubset_univ_iff hf]
  let _ : AddAction ℕ X := (Flow.fromIter hf).toAddAction
  exact and_congr_right' ⟨fun h ↦ ⟨h⟩, fun h x ↦ h.dense_orbit x⟩

end HierarchyAndMinimalSets

section BirkhoffAndGottschalkHedlund

variable {X : Type*} [TopologicalSpace X]

/-- **Birkhoff Minimal-Set Theorem** (general topological space): every nonempty compact closed
forward-invariant subset $K \subseteq X$ under a self-map $f : X \to X$ contains a minimal closed
forward-invariant subset $M \subseteq K$. -/
theorem exists_isMinimalSubset_of_isCompact_isClosed {f : X → X} {K : Set X} (hK : IsCompact K)
    (hKcl : IsClosed K) (hKne : K.Nonempty) (hKinv : Set.MapsTo f K K) :
    ∃ M ⊆ K, IsMinimalSubset f M := by
  let S : Set (Set X) := {C : Set X | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ Set.MapsTo f C C}
  have hKS : K ∈ S := ⟨Subset.rfl, hKne, hKcl, hKinv⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set X)) := by
      rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact ⟨⟨s₁, hs₁⟩, Subset.rfl, h12⟩
      · exact ⟨⟨s₂, hs₂⟩, h21, Subset.rfl⟩
    have hne_inter : (⋂ s : c, (s : Set X)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set X)) hdir
        (fun s ↦ (hcS s.property).2.1)
        (fun s ↦ hK.of_isClosed_subset (hcS s.property).2.2.1 (hcS s.property).1)
        (fun s ↦ (hcS s.property).2.2.1)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨?_, ?_, ?_, ?_⟩, fun s hs ↦ biInter_subset_of_mem hs⟩
    · exact (biInter_subset_of_mem hs₀).trans (hcS hs₀).1
    · rwa [biInter_eq_iInter]
    · exact isClosed_biInter fun s hs ↦ (hcS hs).2.2.1
    · intro x hx
      rw [mem_iInter₂] at hx ⊢
      exact fun s hs ↦ (hcS hs).2.2.2 (hx s hs)
  rcases zorn_superset_nonempty S hzorn K hKS with ⟨M, hMK, hMmin⟩
  rcases hMmin.prop with ⟨_, hMne, hMcl, hMinv⟩
  refine ⟨M, hMK, hMne, hMcl, hMinv, fun C hCM hCne hCcl hCinv ↦ ?_⟩
  have hCS : C ∈ S := ⟨hCM.trans hMK, hCne, hCcl, hCinv⟩
  exact Subset.antisymm hCM (hMmin.le_of_le hCS hCM)

/-- **Birkhoff Minimal-Set Theorem** (Hausdorff space): in a $T_2$ space $X$, every nonempty compact
forward-invariant subset $K \subseteq X$ under $f : X \to X$ contains a minimal closed
forward-invariant subset $M \subseteq K$. -/
theorem exists_isMinimalSubset_of_isCompact [T2Space X] {f : X → X} {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKinv : Set.MapsTo f K K) :
    ∃ M ⊆ K, IsMinimalSubset f M :=
  exists_isMinimalSubset_of_isCompact_isClosed hK hK.isClosed hKne hKinv

/-- Every nonempty compact topological space $X$ contains a minimal closed forward-invariant subset
for any map $f : X \to X$ (requiring zero separation axioms). -/
theorem exists_isMinimalSubset_univ [CompactSpace X] [Nonempty X] (f : X → X) :
    ∃ M : Set X, IsMinimalSubset f M := by
  rcases exists_isMinimalSubset_of_isCompact_isClosed isCompact_univ isClosed_univ
    univ_nonempty (mapsTo_univ f Set.univ) with ⟨M, _, hM⟩
  exact ⟨M, hM⟩

/-- On a Hausdorff space $X$, every compact minimal subset $M$ for a continuous map $f : X \to X$
is strictly invariant: $f(M) = M$. -/
theorem IsMinimalSubset.image_eq_of_isCompact [T2Space X] {f : X → X} {M : Set X}
    (hf : Continuous f) (hM : IsMinimalSubset f M) (hMcpt : IsCompact M) :
    f '' M = M := by
  have hsub : f '' M ⊆ M := image_subset_iff.mpr hM.mapsTo
  have hne : (f '' M).Nonempty := hM.nonempty.image f
  have hcl : IsClosed (f '' M) := (hMcpt.image hf).isClosed
  have hinv : Set.MapsTo f (f '' M) (f '' M) := by
    rintro _ ⟨x, hxM, rfl⟩
    exact ⟨f x, hM.mapsTo hxM, rfl⟩
  exact hM.eq_of_subset hsub hne hcl hinv

/-- **Gottschalk--Hedlund Theorem** (forward implication, zero separation axioms): if $f : X \to X$
is continuous and $M \subseteq X$ is a compact minimal subset for $f$, then every point $x \in M$
is uniformly recurrent for $f$. -/
theorem IsMinimalSubset.isUniformlyRecurrentPt_of_isCompact {f : X → X} (hf : Continuous f)
    {M : Set X} (hM : IsMinimalSubset f M) (hMcpt : IsCompact M) {x : X} (hx : x ∈ M) :
    IsUniformlyRecurrentPt f x := by
  rw [isUniformlyRecurrentPt_iff_finset]
  intro U hU
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
  have hcover : M ⊆ ⋃ n : ℕ, f^[n] ⁻¹' V := by
    intro y hy
    have hx_cl : x ∈ closure (Set.range fun n : ℕ ↦ f^[n] y) := by
      rw [hM.closure_orbit_eq hf hy]
      exact hx
    rcases mem_closure_iff.mp hx_cl V hVo hxV with ⟨_, hVmem, ⟨n, rfl⟩⟩
    exact mem_iUnion.mpr ⟨n, hVmem⟩
  rcases hMcpt.elim_finite_subcover (fun n : ℕ ↦ f^[n] ⁻¹' V)
    (fun n ↦ hVo.preimage (hf.iterate n)) hcover with ⟨F, hF⟩
  refine ⟨F, fun m ↦ ?_⟩
  have hfm : f^[m] x ∈ M := hM.mapsTo.iterate m hx
  rcases mem_iUnion₂.mp (hF hfm) with ⟨t, htF, htm⟩
  refine ⟨t, htF, hVU ?_⟩
  simpa only [mem_preimage, ← Function.iterate_add_apply] using htm

/-- **Birkhoff Recurrence Theorem** (general topological space): every nonempty compact closed
forward-invariant subset $K \subseteq X$ under a continuous map $f : X \to X$ contains a uniformly
recurrent point $x \in K$. -/
theorem exists_isUniformlyRecurrentPt_of_isCompact_isClosed {f : X → X} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) (hKcl : IsClosed K) (hKne : K.Nonempty)
    (hKinv : Set.MapsTo f K K) : ∃ x ∈ K, IsUniformlyRecurrentPt f x := by
  rcases exists_isMinimalSubset_of_isCompact_isClosed hK hKcl hKne hKinv with ⟨M, hMK, hM⟩
  rcases hM.nonempty with ⟨x, hxM⟩
  exact ⟨x, hMK hxM, hM.isUniformlyRecurrentPt_of_isCompact hf
    (hK.of_isClosed_subset hM.isClosed hMK) hxM⟩

/-- **Birkhoff Recurrence Theorem** (Hausdorff space): in a $T_2$ space $X$, every nonempty compact
forward-invariant subset $K \subseteq X$ under a continuous map $f : X \to X$ contains a uniformly
recurrent point $x \in K$. -/
theorem exists_isUniformlyRecurrentPt_of_isCompact [T2Space X] {f : X → X} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (hKinv : Set.MapsTo f K K) :
    ∃ x ∈ K, IsUniformlyRecurrentPt f x :=
  exists_isUniformlyRecurrentPt_of_isCompact_isClosed hf hK hK.isClosed hKne hKinv

/-- On any nonempty compact topological space $X$, every continuous map $f : X \to X$ admits at
least one uniformly recurrent point. -/
theorem nonempty_uniformlyRecurrentSet [CompactSpace X] [Nonempty X] {f : X → X}
    (hf : Continuous f) : (uniformlyRecurrentSet f).Nonempty := by
  rcases exists_isUniformlyRecurrentPt_of_isCompact_isClosed hf isCompact_univ isClosed_univ
    univ_nonempty (mapsTo_univ f Set.univ) with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- On any nonempty compact topological space $X$, every continuous map $f : X \to X$ admits at
least one recurrent point. -/
theorem nonempty_recurrentSet [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) :
    (recurrentSet f).Nonempty :=
  (nonempty_uniformlyRecurrentSet hf).mono (uniformlyRecurrentSet_subset_recurrentSet f)

/-- On any nonempty compact topological space $X$, the nonwandering set $\Omega(f)$ of every
continuous map $f : X \to X$ is nonempty. -/
theorem nonempty_nonwanderingSet [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) :
    (nonwanderingSet f).Nonempty :=
  (nonempty_recurrentSet hf).mono (recurrentSet_subset_nonwanderingSet f)

/-- **Gottschalk--Hedlund Theorem** (converse on regular spaces): in a regular topological space
$X$, if $f : X \to X$ is continuous and $x \in X$ is uniformly recurrent for $f$, then the forward
orbit closure $\overline{\{f^{[n]}(x) \mid n \in \mathbb{N}\}}$ is a minimal subset for $f$. -/
theorem IsUniformlyRecurrentPt.isMinimalSubset_closure_orbit [RegularSpace X] {f : X → X}
    (hf : Continuous f) {x : X} (hx : IsUniformlyRecurrentPt f x) :
    IsMinimalSubset f (closure (Set.range fun n : ℕ ↦ f^[n] x)) := by
  let M := closure (Set.range fun n : ℕ ↦ f^[n] x)
  have hMne : M.Nonempty := ⟨x, subset_closure ⟨0, rfl⟩⟩
  refine ⟨hMne, isClosed_closure, mapsTo_closure_orbit hf x,
    fun K hKM hKne hKcl hKinv ↦ Subset.antisymm hKM ?_⟩
  suffices hxK : x ∈ K by
    refine closure_minimal ?_ hKcl
    rintro _ ⟨n, rfl⟩
    exact hKinv.iterate n hxK
  by_contra hxK
  have hU_nhds : Kᶜ ∈ 𝓝 x := hKcl.isOpen_compl.mem_nhds hxK
  rcases exists_mem_nhds_isClosed_subset hU_nhds with ⟨W, hW_nhds, hW_cl, hW_sub⟩
  rcases isUniformlyRecurrentPt_iff_finset.mp hx W hW_nhds with ⟨F, hF⟩
  rcases hKne with ⟨y, hyK⟩
  have h_open : IsOpen (⋂ t ∈ F, f^[t] ⁻¹' Wᶜ) :=
    isOpen_biInter_finset fun t _ ↦ hW_cl.isOpen_compl.preimage (hf.iterate t)
  have hy_in : y ∈ ⋂ t ∈ F, f^[t] ⁻¹' Wᶜ := by
    rw [mem_iInter₂]
    intro t _ htW
    exact hW_sub htW (hKinv.iterate t hyK)
  rcases mem_closure_iff.mp (hKM hyK) _ h_open hy_in with ⟨_, h_inter, ⟨m, rfl⟩⟩
  rcases hF m with ⟨t, htF, htm⟩
  rw [mem_iInter₂] at h_inter
  have hnotW : f^[t + m] x ∉ W := by
    simpa only [mem_preimage, mem_compl_iff, ← Function.iterate_add_apply] using h_inter t htF
  exact hnotW htm

/-- **Gottschalk--Hedlund Equivalence** on compact regular spaces: for a continuous map
$f : X \to X$ on a compact regular space $X$, a point $x \in X$ is uniformly recurrent if and only
if its forward orbit closure $\overline{\{f^{[n]}(x) \mid n \in \mathbb{N}\}}$ is a minimal subset
for $f$. -/
theorem isUniformlyRecurrentPt_iff_isMinimalSubset_closure_orbit [CompactSpace X] [RegularSpace X]
    {f : X → X} (hf : Continuous f) {x : X} :
    IsUniformlyRecurrentPt f x ↔ IsMinimalSubset f (closure (Set.range fun n : ℕ ↦ f^[n] x)) :=
  ⟨fun hx ↦ hx.isMinimalSubset_closure_orbit hf, fun hM ↦
    hM.isUniformlyRecurrentPt_of_isCompact hf isClosed_closure.isCompact (subset_closure ⟨0, rfl⟩)⟩

end BirkhoffAndGottschalkHedlund

section Witnesses

private lemma iterate_add_one_int (n : ℕ) (x : ℤ) :
    (fun z : ℤ ↦ z + 1)^[n] x = x + (n : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    omega

/-- Under the unit shift $x \mapsto x + 1$ on $\mathbb{Z}$ with the discrete topology, the
nonwandering set is empty. -/
theorem nonwanderingSet_add_one_int : nonwanderingSet (fun x : ℤ ↦ x + 1) = ∅ := by
  ext x
  simp only [mem_nonwanderingSet_iff, mem_empty_iff_false, iff_false]
  rw [isNonwanderingPt_iff]
  push Not
  refine ⟨{x}, (isOpen_discrete {x}).mem_nhds (mem_singleton x), fun n hn ↦ ?_⟩
  ext y
  simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, iterate_add_one_int,
    mem_empty_iff_false, iff_false]
  rintro ⟨rfl, h⟩
  omega

/-- Under the unit shift $x \mapsto x + 1$ on $\mathbb{Z}$, the recurrent locus is empty. -/
theorem recurrentSet_add_one_int : recurrentSet (fun x : ℤ ↦ x + 1) = ∅ :=
  subset_empty_iff.mp <|
    nonwanderingSet_add_one_int ▸ recurrentSet_subset_nonwanderingSet (fun x : ℤ ↦ x + 1)

/-- Under the unit shift $x \mapsto x + 1$ on $\mathbb{Z}$, the uniformly recurrent locus is empty.
-/
theorem uniformlyRecurrentSet_add_one_int : uniformlyRecurrentSet (fun x : ℤ ↦ x + 1) = ∅ :=
  subset_empty_iff.mp <|
    recurrentSet_add_one_int ▸ uniformlyRecurrentSet_subset_recurrentSet (fun x : ℤ ↦ x + 1)

/-- Under the involution $x \mapsto -x$ on $\mathbb{Z}$, every integer is periodic of period $2$. -/
theorem periodicPts_neg_int : Function.periodicPts (fun x : ℤ ↦ -x) = Set.univ := by
  ext x
  simp only [Function.mem_periodicPts, mem_univ, iff_true]
  exact ⟨2, by omega, by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩

/-- Under the involution $x \mapsto -x$ on $\mathbb{Z}$, every integer is uniformly recurrent. -/
theorem uniformlyRecurrentSet_neg_int : uniformlyRecurrentSet (fun x : ℤ ↦ -x) = Set.univ :=
  eq_univ_of_univ_subset <|
    periodicPts_neg_int ▸ periodicPts_subset_uniformlyRecurrentSet (fun x : ℤ ↦ -x)

/-- Under the involution $x \mapsto -x$ on $\mathbb{Z}$, every integer is recurrent. -/
theorem recurrentSet_neg_int : recurrentSet (fun x : ℤ ↦ -x) = Set.univ :=
  eq_univ_of_univ_subset <|
    uniformlyRecurrentSet_neg_int ▸ uniformlyRecurrentSet_subset_recurrentSet (fun x : ℤ ↦ -x)

/-- Under the involution $x \mapsto -x$ on $\mathbb{Z}$, every integer is nonwandering. -/
theorem nonwanderingSet_neg_int : nonwanderingSet (fun x : ℤ ↦ -x) = Set.univ :=
  eq_univ_of_univ_subset <|
    recurrentSet_neg_int ▸ recurrentSet_subset_nonwanderingSet (fun x : ℤ ↦ -x)

/-- On $\mathrm{ZMod}\,2$ with the discrete topology, `Set.univ` is a minimal subset for the cyclic
translation $x \mapsto x + 1$. -/
theorem isMinimalSubset_univ_add_one_zmod_two :
    IsMinimalSubset (fun x : ZMod 2 ↦ x + 1) Set.univ := by
  refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _, fun K _ hKne _ hKinv ↦ ?_⟩
  ext y
  simp only [mem_univ, iff_true]
  rcases hKne with ⟨x, hxK⟩
  have hcases : ∀ a b : ZMod 2, b = a ∨ b = a + 1 := by decide
  rcases hcases x y with rfl | rfl
  · exact hxK
  · exact hKinv hxK

/-- On $\mathrm{ZMod}\,2$ with the discrete topology, `Set.univ` is not a minimal subset for the
identity map because $\{0\}$ is a proper nonempty closed invariant subset. -/
theorem not_isMinimalSubset_univ_id_zmod_two :
    ¬ IsMinimalSubset (id : ZMod 2 → ZMod 2) Set.univ := by
  rintro ⟨_, _, _, hmin⟩
  have h := hmin {(0 : ZMod 2)} (subset_univ _) (singleton_nonempty 0)
    (isClosed_discrete _) (mapsTo_id _)
  have h1 : (1 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) := by
    rw [h]
    exact mem_univ 1
  revert h1
  decide

/-- Positive `[Nontrivial]` non-vacuity witness for `Dynamics.IsUniformlyRecurrentPt` (and hence
for `Dynamics.IsRecurrentPt` and `Dynamics.IsNonwanderingPt`) via $x \mapsto -x$ at $1 \in
\mathbb{Z}$ (which is non-fixed of period $2$). -/
theorem exists_nontrivial_isUniformlyRecurrentPt :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (x : X),
      Continuous f ∧ f x ≠ x ∧ IsUniformlyRecurrentPt f x := by
  refine ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ -x, 1, continuous_of_discreteTopology,
    by decide, ?_⟩
  have hmem : (1 : ℤ) ∈ uniformlyRecurrentSet (fun x : ℤ ↦ -x) := by
    rw [uniformlyRecurrentSet_neg_int]
    exact mem_univ 1
  exact hmem

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.IsNonwanderingPt` (and hence for
`Dynamics.IsRecurrentPt` and `Dynamics.IsUniformlyRecurrentPt`) via $x \mapsto x + 1$ on
$\mathbb{Z}$. -/
theorem exists_nontrivial_not_isNonwanderingPt :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (x : X),
      Continuous f ∧ ¬ IsNonwanderingPt f x := by
  refine ⟨ℤ, inferInstance, inferInstance, fun x : ℤ ↦ x + 1, 0, continuous_of_discreteTopology,
    fun h ↦ ?_⟩
  have hmem : (0 : ℤ) ∈ nonwanderingSet (fun x : ℤ ↦ x + 1) := h
  rw [nonwanderingSet_add_one_int] at hmem
  exact hmem

/-- Positive `[Nontrivial]` non-vacuity witness for `Dynamics.IsMinimalSubset` on a multi-point
subset (`Set.univ` in $\mathrm{ZMod}\,2$ under $x \mapsto x + 1$). -/
theorem exists_nontrivial_isMinimalSubset :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (M : Set X),
      Continuous f ∧ M.Nontrivial ∧ IsMinimalSubset f M :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1, Set.univ,
    continuous_of_discreteTopology, ⟨0, mem_univ 0, 1, mem_univ 1, by decide⟩,
    isMinimalSubset_univ_add_one_zmod_two⟩

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.IsMinimalSubset` on a nonempty
closed invariant subset (`Set.univ` in $\mathrm{ZMod}\,2$ under `id`). -/
theorem exists_nontrivial_not_isMinimalSubset :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (M : Set X),
      Continuous f ∧ M.Nonempty ∧ IsClosed M ∧ Set.MapsTo f M M ∧ ¬ IsMinimalSubset f M :=
  ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, id, Set.univ, continuous_id, univ_nonempty,
    isClosed_univ, mapsTo_univ _ _, not_isMinimalSubset_univ_id_zmod_two⟩

end Witnesses

end Dynamics
