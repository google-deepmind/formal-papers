module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cover Classes, Refinements, and Shrinkable Open Covers for Selection Principles

Foundational hierarchy of cover classes for topological selection principles (Scheepers,
Just--Miller--Scheepers--Szeptycki, Bukovský): proper ($o$-), large ($\lambda$-), $\omega$-, and
$\gamma$-covers, unrestricted cover variants, relative cover collections $\Phi(\mathcal{A})$,
countable subfamilies, set and closure refinements, and shrinkable open covers $\Phi^{\mathrm{sh}}$.

## Main declarations

- `Topology.IsProperCover`, `Topology.IsLargeCover`, `Topology.IsOmegaCover`,
  `Topology.IsGammaCover`, `Topology.IsUnrestrictedCover`, `Topology.IsUnrestrictedOmegaCover`,
  `Topology.IsUnrestrictedGammaCover`: proper and unrestricted cover predicates (`_def`, `_iff`).
- `Topology.IsRefinement`, `Topology.IsClosureRefinement`, `Topology.IsShrinkableOpenCover`:
  set refinement, closure refinement, and shrinkable open cover predicates.
- `Topology.properCoversIn`, `Topology.largeCoversIn`, `Topology.omegaCoversIn`,
  `Topology.gammaCoversIn`, `Topology.unrestrictedCoversIn`, `Topology.unrestrictedOmegaCoversIn`,
  `Topology.unrestrictedGammaCoversIn`, `Topology.countableSubfamilies`,
  `Topology.properOpenCovers`, `Topology.largeOpenCovers`, `Topology.omegaOpenCovers`,
  `Topology.gammaOpenCovers`, `Topology.shrinkableProperOpenCovers`,
  `Topology.shrinkableOmegaOpenCovers`, `Topology.shrinkableGammaOpenCovers`: cover collections.
- `Topology.IsGammaCover.isOmegaCover`, `Topology.IsOmegaCover.isLargeCover`,
  `Topology.IsLargeCover.isProperCover`, `Topology.IsOmegaCover.infinite`,
  `Topology.IsLargeCover.diff_finite`, `Topology.IsOmegaCover.diff_finite`,
  `Topology.IsGammaCover.diff_finite`: hierarchy and finite-deletion stability.
- `Topology.IsGammaCover.exists_countable_subset`,
  `Topology.IsGammaCover.exists_injective_seq_eventually_mem`,
  `Topology.isGammaCover_range_of_eventually_mem`,
  `Topology.isGammaCover_range_of_injective_eventually_mem`,
  `Topology.isGammaCover_iff_exists_injective_seq_of_countable`: countable $\gamma$-subcovers and
  sequential characterizations.
- `Topology.exists_common_refinement_properCoversIn`,
  `Topology.exists_common_refinement_omegaCoversIn`,
  `Topology.exists_common_refinement_gammaCoversIn`,
  `Topology.exists_refining_seq_omegaCoversIn`,
  `Topology.exists_refining_seq_gammaCoversIn`: common refinements and refining chains.
- `Topology.shrinkableProperOpenCovers_eq_properOpenCovers`,
  `Topology.shrinkableOmegaOpenCovers_eq_omegaOpenCovers`: regular-space shrinkability.
- `Topology.exists_isGammaCover_nat`, `Topology.exists_isOmegaCover_not_isGammaCover_nat`,
  `Topology.exists_isLargeCover_not_isOmegaCover_nat`,
  `Topology.exists_isProperCover_not_isLargeCover_nat`,
  `Topology.exists_mem_shrinkableGammaOpenCovers_real`,
  `Topology.exists_isRefinement_not_isClosureRefinement_real`: `[Nontrivial]` witnesses.
-/

public section

namespace Topology

/-! ### Cover and refinement predicates -/

section CoverPredicates

variable {X : Type*}

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is a **proper cover** ($o$-cover) of $X$
if $\bigcup \mathcal{U} = X$ and $X \notin \mathcal{U}$. -/
def IsProperCover (𝒰 : Set (Set X)) : Prop := ⋃₀ 𝒰 = Set.univ ∧ Set.univ ∉ 𝒰

theorem isProperCover_def (𝒰 : Set (Set X)) :
    IsProperCover 𝒰 = (⋃₀ 𝒰 = Set.univ ∧ Set.univ ∉ 𝒰) := by rfl

@[simp, grind =] theorem isProperCover_iff {𝒰 : Set (Set X)} :
    IsProperCover 𝒰 ↔ ⋃₀ 𝒰 = Set.univ ∧ Set.univ ∉ 𝒰 := by rfl

/-- Every point of $X$ belongs to some member of a proper cover. -/
theorem IsProperCover.exists_mem {𝒰 : Set (Set X)} (h : IsProperCover 𝒰) (x : X) :
    ∃ U ∈ 𝒰, x ∈ U := Set.mem_sUnion.mp (h.1.symm ▸ Set.mem_univ x)

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is a **large cover** ($\lambda$-cover) of $X$
if it is a proper cover and every point belongs to infinitely many members of $\mathcal{U}$. -/
def IsLargeCover (𝒰 : Set (Set X)) : Prop :=
  IsProperCover 𝒰 ∧ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Infinite

theorem isLargeCover_def (𝒰 : Set (Set X)) :
    IsLargeCover 𝒰 = (IsProperCover 𝒰 ∧ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Infinite) := by rfl

@[simp, grind =] theorem isLargeCover_iff {𝒰 : Set (Set X)} :
    IsLargeCover 𝒰 ↔ IsProperCover 𝒰 ∧ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Infinite := by rfl

/-- Every large cover is a proper cover. -/
theorem IsLargeCover.isProperCover {𝒰 : Set (Set X)} (h : IsLargeCover 𝒰) :
    IsProperCover 𝒰 := h.1

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is an **$\omega$-cover** of $X$ if it is a
proper cover and every finite subset of $X$ is contained in some member of $\mathcal{U}$. -/
def IsOmegaCover (𝒰 : Set (Set X)) : Prop :=
  IsProperCover 𝒰 ∧ ∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U

theorem isOmegaCover_def (𝒰 : Set (Set X)) :
    IsOmegaCover 𝒰 = (IsProperCover 𝒰 ∧ ∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U) := by rfl

@[simp, grind =] theorem isOmegaCover_iff {𝒰 : Set (Set X)} :
    IsOmegaCover 𝒰 ↔ IsProperCover 𝒰 ∧ ∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U := by rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is a **$\gamma$-cover** of $X$ if it is an
infinite proper cover such that every point misses only finitely many members of $\mathcal{U}$. -/
def IsGammaCover (𝒰 : Set (Set X)) : Prop :=
  IsProperCover 𝒰 ∧ 𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite

theorem isGammaCover_def (𝒰 : Set (Set X)) :
    IsGammaCover 𝒰 = (IsProperCover 𝒰 ∧ 𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite) := by rfl

@[simp, grind =] theorem isGammaCover_iff {𝒰 : Set (Set X)} :
    IsGammaCover 𝒰 ↔ IsProperCover 𝒰 ∧ 𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite := by rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is an **unrestricted cover** of $X$ if
$\bigcup \mathcal{U} = X$ (possibly containing $X$). -/
def IsUnrestrictedCover (𝒰 : Set (Set X)) : Prop := ⋃₀ 𝒰 = Set.univ

theorem isUnrestrictedCover_def (𝒰 : Set (Set X)) :
    IsUnrestrictedCover 𝒰 = (⋃₀ 𝒰 = Set.univ) := by rfl

@[simp, grind =] theorem isUnrestrictedCover_iff {𝒰 : Set (Set X)} :
    IsUnrestrictedCover 𝒰 ↔ ⋃₀ 𝒰 = Set.univ := by rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is an **unrestricted $\omega$-cover** of $X$
if every finite subset of $X$ is contained in some member of $\mathcal{U}$. -/
def IsUnrestrictedOmegaCover (𝒰 : Set (Set X)) : Prop :=
  ∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U

theorem isUnrestrictedOmegaCover_def (𝒰 : Set (Set X)) :
    IsUnrestrictedOmegaCover 𝒰 = (∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U) := by rfl

@[simp, grind =] theorem isUnrestrictedOmegaCover_iff {𝒰 : Set (Set X)} :
    IsUnrestrictedOmegaCover 𝒰 ↔ ∀ A : Finset X, ∃ U ∈ 𝒰, (A : Set X) ⊆ U := by rfl

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is an **unrestricted $\gamma$-cover** of $X$
if $\mathcal{U}$ is infinite and every point misses only finitely many members of $\mathcal{U}$. -/
def IsUnrestrictedGammaCover (𝒰 : Set (Set X)) : Prop :=
  𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite

theorem isUnrestrictedGammaCover_def (𝒰 : Set (Set X)) :
    IsUnrestrictedGammaCover 𝒰 = (𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite) := by rfl

@[simp, grind =] theorem isUnrestrictedGammaCover_iff {𝒰 : Set (Set X)} :
    IsUnrestrictedGammaCover 𝒰 ↔ 𝒰.Infinite ∧ ∀ x : X, {U ∈ 𝒰 | x ∉ U}.Finite := by rfl

/-- A family $\mathcal{V} \subseteq \mathcal{P}(X)$ is a **refinement** of $\mathcal{U}$ if every
$V \in \mathcal{V}$ is contained in some $U \in \mathcal{U}$. -/
def IsRefinement (𝒱 𝒰 : Set (Set X)) : Prop := ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U

theorem isRefinement_def (𝒱 𝒰 : Set (Set X)) :
    IsRefinement 𝒱 𝒰 = (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) := by rfl

@[simp, grind =] theorem isRefinement_iff {𝒱 𝒰 : Set (Set X)} :
    IsRefinement 𝒱 𝒰 ↔ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U := by rfl

/-- Refinement is reflexive. -/
theorem IsRefinement.refl (𝒰 : Set (Set X)) : IsRefinement 𝒰 𝒰 := fun U hU ↦ ⟨U, hU, Set.Subset.rfl⟩

/-- Refinement is transitive. -/
theorem IsRefinement.trans {𝒲 𝒱 𝒰 : Set (Set X)} (h₁ : IsRefinement 𝒲 𝒱)
    (h₂ : IsRefinement 𝒱 𝒰) : IsRefinement 𝒲 𝒰 :=
  fun W hW ↦ let ⟨V, hV, hWV⟩ := h₁ W hW; let ⟨U, hU, hVU⟩ := h₂ V hV; ⟨U, hU, hWV.trans hVU⟩

/-- Every subfamily of $\mathcal{U}$ is a refinement of $\mathcal{U}$. -/
theorem IsRefinement.of_subset {𝒱 𝒰 : Set (Set X)} (h : 𝒱 ⊆ 𝒰) : IsRefinement 𝒱 𝒰 :=
  fun V hV ↦ ⟨V, h hV, Set.Subset.rfl⟩

end CoverPredicates

section TopologicalCoverPredicates

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{V}$ is a **closure refinement** of $\mathcal{U}$ if for every
$V \in \mathcal{V}$ there exists $U \in \mathcal{U}$ with $\overline{V} \subseteq U$. -/
def IsClosureRefinement (𝒱 𝒰 : Set (Set X)) : Prop := ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, closure V ⊆ U

theorem isClosureRefinement_def (𝒱 𝒰 : Set (Set X)) :
    IsClosureRefinement 𝒱 𝒰 = (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, closure V ⊆ U) := by rfl

@[simp, grind =] theorem isClosureRefinement_iff {𝒱 𝒰 : Set (Set X)} :
    IsClosureRefinement 𝒱 𝒰 ↔ ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, closure V ⊆ U := by rfl

/-- Every closure refinement is a set refinement. -/
theorem IsClosureRefinement.isRefinement {𝒱 𝒰 : Set (Set X)} (h : IsClosureRefinement 𝒱 𝒰) :
    IsRefinement 𝒱 𝒰 := fun V hV ↦ let ⟨U, hU, hVU⟩ := h V hV; ⟨U, hU, subset_closure.trans hVU⟩

/-- Composing a closure refinement with a set refinement yields a closure refinement. -/
theorem IsClosureRefinement.trans_isRefinement {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsClosureRefinement 𝒲 𝒱) (h₂ : IsRefinement 𝒱 𝒰) : IsClosureRefinement 𝒲 𝒰 :=
  fun W hW ↦ let ⟨V, hV, hWV⟩ := h₁ W hW; let ⟨U, hU, hVU⟩ := h₂ V hV; ⟨U, hU, hWV.trans hVU⟩

/-- Composing a set refinement with a closure refinement yields a closure refinement. -/
theorem IsRefinement.trans_isClosureRefinement {𝒲 𝒱 𝒰 : Set (Set X)}
    (h₁ : IsRefinement 𝒲 𝒱) (h₂ : IsClosureRefinement 𝒱 𝒰) : IsClosureRefinement 𝒲 𝒰 :=
  fun W hW ↦
    let ⟨V, hV, hWV⟩ := h₁ W hW; let ⟨U, hU, hVU⟩ := h₂ V hV; ⟨U, hU, (closure_mono hWV).trans hVU⟩

/-- An open cover $\mathcal{U} \in \Phi$ is **shrinkable** relative to $\Phi$ if there exists an
open cover $\mathcal{V} \in \Phi$ that is a closure refinement of $\mathcal{U}$. -/
def IsShrinkableOpenCover (Φ : Set (Set (Set X))) (𝒰 : Set (Set X)) : Prop :=
  𝒰 ∈ Φ ∧ (∀ U ∈ 𝒰, IsOpen U) ∧ ∃ 𝒱 ∈ Φ, (∀ V ∈ 𝒱, IsOpen V) ∧ IsClosureRefinement 𝒱 𝒰

theorem isShrinkableOpenCover_def (Φ : Set (Set (Set X))) (𝒰 : Set (Set X)) :
    IsShrinkableOpenCover Φ 𝒰 = (𝒰 ∈ Φ ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∃ 𝒱 ∈ Φ, (∀ V ∈ 𝒱, IsOpen V) ∧ IsClosureRefinement 𝒱 𝒰) := by rfl

@[simp, grind =] theorem isShrinkableOpenCover_iff {Φ : Set (Set (Set X))} {𝒰 : Set (Set X)} :
    IsShrinkableOpenCover Φ 𝒰 ↔ 𝒰 ∈ Φ ∧ (∀ U ∈ 𝒰, IsOpen U) ∧
      ∃ 𝒱 ∈ Φ, (∀ V ∈ 𝒱, IsOpen V) ∧ IsClosureRefinement 𝒱 𝒰 := by rfl

end TopologicalCoverPredicates

/-! ### Cover collections -/

section CoverCollections

variable {X Y : Type*}

/-- The family $\mathcal{O}(\mathcal{A})$ of all proper covers of $X$ contained in $\mathcal{A}$. -/
def properCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) := {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsProperCover 𝒰}

theorem properCoversIn_def (𝒜 : Set (Set X)) :
    properCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsProperCover 𝒰} := by rfl

@[simp, grind =] theorem mem_properCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ properCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsProperCover 𝒰 := by rfl

/-- The family $\Lambda(\mathcal{A})$ of all large covers of $X$ contained in $\mathcal{A}$. -/
def largeCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) := {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsLargeCover 𝒰}

theorem largeCoversIn_def (𝒜 : Set (Set X)) :
    largeCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsLargeCover 𝒰} := by rfl

@[simp, grind =] theorem mem_largeCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ largeCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsLargeCover 𝒰 := by rfl

/-- The family $\Omega(\mathcal{A})$ of all $\omega$-covers of $X$ contained in $\mathcal{A}$. -/
def omegaCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) := {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsOmegaCover 𝒰}

theorem omegaCoversIn_def (𝒜 : Set (Set X)) :
    omegaCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsOmegaCover 𝒰} := by rfl

@[simp, grind =] theorem mem_omegaCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ omegaCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsOmegaCover 𝒰 := by rfl

/-- The family $\Gamma(\mathcal{A})$ of all $\gamma$-covers of $X$ contained in $\mathcal{A}$. -/
def gammaCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) := {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsGammaCover 𝒰}

theorem gammaCoversIn_def (𝒜 : Set (Set X)) :
    gammaCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsGammaCover 𝒰} := by rfl

@[simp, grind =] theorem mem_gammaCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ gammaCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsGammaCover 𝒰 := by rfl

/-- The family of all unrestricted covers of $X$ contained in $\mathcal{A}$. -/
def unrestrictedCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) :=
  {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedCover 𝒰}

theorem unrestrictedCoversIn_def (𝒜 : Set (Set X)) :
    unrestrictedCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedCover 𝒰} := by rfl

@[simp, grind =] theorem mem_unrestrictedCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ unrestrictedCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedCover 𝒰 := by rfl

/-- The family of all unrestricted $\omega$-covers of $X$ contained in $\mathcal{A}$. -/
def unrestrictedOmegaCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) :=
  {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedOmegaCover 𝒰}

theorem unrestrictedOmegaCoversIn_def (𝒜 : Set (Set X)) :
    unrestrictedOmegaCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedOmegaCover 𝒰} := by rfl

@[simp, grind =] theorem mem_unrestrictedOmegaCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ unrestrictedOmegaCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedOmegaCover 𝒰 := by rfl

/-- The family of all unrestricted $\gamma$-covers of $X$ contained in $\mathcal{A}$. -/
def unrestrictedGammaCoversIn (𝒜 : Set (Set X)) : Set (Set (Set X)) :=
  {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedGammaCover 𝒰}

theorem unrestrictedGammaCoversIn_def (𝒜 : Set (Set X)) :
    unrestrictedGammaCoversIn 𝒜 = {𝒰 | 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedGammaCover 𝒰} := by rfl

@[simp, grind =] theorem mem_unrestrictedGammaCoversIn_iff {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ unrestrictedGammaCoversIn 𝒜 ↔ 𝒰 ⊆ 𝒜 ∧ IsUnrestrictedGammaCover 𝒰 := by rfl

/-- The subcollection $\mathcal{F}_{\mathrm{cnt}}$ of countable members of $\mathcal{F}$. -/
def countableSubfamilies (ℱ : Set (Set Y)) : Set (Set Y) := {𝒰 ∈ ℱ | 𝒰.Countable}

theorem countableSubfamilies_def (ℱ : Set (Set Y)) :
    countableSubfamilies ℱ = {𝒰 ∈ ℱ | 𝒰.Countable} := by rfl

@[simp, grind =] theorem mem_countableSubfamilies_iff {ℱ : Set (Set Y)} {𝒰 : Set Y} :
    𝒰 ∈ countableSubfamilies ℱ ↔ 𝒰 ∈ ℱ ∧ 𝒰.Countable := by rfl

/-- `countableSubfamilies ℱ` is a subset of `ℱ`. -/
theorem countableSubfamilies_subset (ℱ : Set (Set Y)) : countableSubfamilies ℱ ⊆ ℱ := fun _ h ↦ h.1

/-- `countableSubfamilies` is monotone with respect to inclusion. -/
theorem countableSubfamilies_mono {ℱ 𝒢 : Set (Set Y)} (h : ℱ ⊆ 𝒢) :
    countableSubfamilies ℱ ⊆ countableSubfamilies 𝒢 := fun _ h𝒰 ↦ ⟨h h𝒰.1, h𝒰.2⟩

end CoverCollections

section OpenCoverCollections

variable (X : Type*) [TopologicalSpace X]

/-- The family $\mathcal{O}(X)$ of all proper open covers of $X$. -/
def properOpenCovers : Set (Set (Set X)) := properCoversIn {U : Set X | IsOpen U}

theorem properOpenCovers_def : properOpenCovers X = properCoversIn {U : Set X | IsOpen U} := by rfl

/-- The family $\Lambda(X)$ of all large open covers of $X$. -/
def largeOpenCovers : Set (Set (Set X)) := largeCoversIn {U : Set X | IsOpen U}

theorem largeOpenCovers_def : largeOpenCovers X = largeCoversIn {U : Set X | IsOpen U} := by rfl

/-- The family $\Omega(X)$ of all open $\omega$-covers of $X$. -/
def omegaOpenCovers : Set (Set (Set X)) := omegaCoversIn {U : Set X | IsOpen U}

theorem omegaOpenCovers_def : omegaOpenCovers X = omegaCoversIn {U : Set X | IsOpen U} := by rfl

/-- The family $\Gamma(X)$ of all open $\gamma$-covers of $X$. -/
def gammaOpenCovers : Set (Set (Set X)) := gammaCoversIn {U : Set X | IsOpen U}

theorem gammaOpenCovers_def : gammaOpenCovers X = gammaCoversIn {U : Set X | IsOpen U} := by rfl

/-- The family $\mathcal{O}^{\mathrm{sh}}(X)$ of all shrinkable proper open covers of $X$. -/
def shrinkableProperOpenCovers : Set (Set (Set X)) :=
  {𝒰 | IsShrinkableOpenCover (properOpenCovers X) 𝒰}

theorem shrinkableProperOpenCovers_def :
    shrinkableProperOpenCovers X = {𝒰 | IsShrinkableOpenCover (properOpenCovers X) 𝒰} := by rfl

/-- The family $\Omega^{\mathrm{sh}}(X)$ of all shrinkable open $\omega$-covers of $X$. -/
def shrinkableOmegaOpenCovers : Set (Set (Set X)) :=
  {𝒰 | IsShrinkableOpenCover (omegaOpenCovers X) 𝒰}

theorem shrinkableOmegaOpenCovers_def :
    shrinkableOmegaOpenCovers X = {𝒰 | IsShrinkableOpenCover (omegaOpenCovers X) 𝒰} := by rfl

/-- The family $\Gamma^{\mathrm{sh}}(X)$ of all shrinkable open $\gamma$-covers of $X$. -/
def shrinkableGammaOpenCovers : Set (Set (Set X)) :=
  {𝒰 | IsShrinkableOpenCover (gammaOpenCovers X) 𝒰}

theorem shrinkableGammaOpenCovers_def :
    shrinkableGammaOpenCovers X = {𝒰 | IsShrinkableOpenCover (gammaOpenCovers X) 𝒰} := by rfl

variable {X}

@[simp, grind =] theorem mem_properOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ properOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsProperCover 𝒰 := by rfl

@[simp, grind =] theorem mem_largeOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ largeOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsLargeCover 𝒰 := by rfl

@[simp, grind =] theorem mem_omegaOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ omegaOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsOmegaCover 𝒰 := by rfl

@[simp, grind =] theorem mem_gammaOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ gammaOpenCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsGammaCover 𝒰 := by rfl

@[simp, grind =] theorem mem_shrinkableProperOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ shrinkableProperOpenCovers X ↔ IsShrinkableOpenCover (properOpenCovers X) 𝒰 := by rfl

@[simp, grind =] theorem mem_shrinkableOmegaOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ shrinkableOmegaOpenCovers X ↔ IsShrinkableOpenCover (omegaOpenCovers X) 𝒰 := by rfl

@[simp, grind =] theorem mem_shrinkableGammaOpenCovers_iff {𝒰 : Set (Set X)} :
    𝒰 ∈ shrinkableGammaOpenCovers X ↔ IsShrinkableOpenCover (gammaOpenCovers X) 𝒰 := by rfl

end OpenCoverCollections

/-! ### Unrestricted versus proper cover bridges -/

section UnrestrictedBridges

variable {X : Type*}

/-- Every unrestricted $\omega$-cover is an unrestricted cover. -/
theorem IsUnrestrictedOmegaCover.isUnrestrictedCover {𝒰 : Set (Set X)}
    (h : IsUnrestrictedOmegaCover 𝒰) : IsUnrestrictedCover 𝒰 := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := h {x}
  exact Set.mem_sUnion.mpr ⟨U, hU, hxU (by simp)⟩

/-- Every unrestricted $\gamma$-cover is an unrestricted $\omega$-cover. -/
theorem IsUnrestrictedGammaCover.isUnrestrictedOmegaCover {𝒰 : Set (Set X)}
    (h : IsUnrestrictedGammaCover 𝒰) : IsUnrestrictedOmegaCover 𝒰 := fun A ↦ by
  have hbad : (⋃ x ∈ (A : Set X), {U ∈ 𝒰 | x ∉ U}).Finite :=
    A.finite_toSet.biUnion fun x _ ↦ h.2 x
  obtain ⟨U, hU, hUnot⟩ := (h.1.sdiff hbad).nonempty
  exact ⟨U, hU, fun x hx ↦ by_contra fun hxn ↦ hUnot (Set.mem_biUnion hx ⟨hU, hxn⟩)⟩

/-- A family is a proper cover iff it is an unrestricted cover not containing `Set.univ`. -/
theorem isProperCover_iff_isUnrestrictedCover {𝒰 : Set (Set X)} :
    IsProperCover 𝒰 ↔ IsUnrestrictedCover 𝒰 ∧ Set.univ ∉ 𝒰 := by rfl

/-- A family is an $\omega$-cover iff it is an unrestricted $\omega$-cover without `Set.univ`. -/
theorem isOmegaCover_iff_isUnrestrictedOmegaCover {𝒰 : Set (Set X)} :
    IsOmegaCover 𝒰 ↔ IsUnrestrictedOmegaCover 𝒰 ∧ Set.univ ∉ 𝒰 :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.isUnrestrictedCover, h.2⟩, h.1⟩⟩

/-- A family is a $\gamma$-cover iff it is an unrestricted $\gamma$-cover without `Set.univ`. -/
theorem isGammaCover_iff_isUnrestrictedGammaCover {𝒰 : Set (Set X)} :
    IsGammaCover 𝒰 ↔ IsUnrestrictedGammaCover 𝒰 ∧ Set.univ ∉ 𝒰 :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.isUnrestrictedOmegaCover.isUnrestrictedCover, h.2⟩, h.1⟩⟩

/-- Removing `Set.univ` from an unrestricted $\gamma$-cover yields a proper $\gamma$-cover. -/
theorem IsUnrestrictedGammaCover.diff_singleton_univ {𝒰 : Set (Set X)}
    (h : IsUnrestrictedGammaCover 𝒰) : IsGammaCover (𝒰 \ {Set.univ}) :=
  isGammaCover_iff_isUnrestrictedGammaCover.mpr
    ⟨⟨h.1.sdiff (Set.finite_singleton Set.univ),
      fun x ↦ (h.2 x).subset fun _ hU ↦ ⟨hU.1.1, hU.2⟩⟩, fun hu ↦ hu.2 rfl⟩

/-- Removing `Set.univ` sends `unrestrictedGammaCoversIn 𝒜` into `gammaCoversIn 𝒜`. -/
theorem mem_gammaCoversIn_diff_univ_of_unrestricted {𝒜 𝒰 : Set (Set X)}
    (h : 𝒰 ∈ unrestrictedGammaCoversIn 𝒜) : 𝒰 \ {Set.univ} ∈ gammaCoversIn 𝒜 :=
  ⟨Set.sdiff_subset.trans h.1, h.2.diff_singleton_univ⟩

/-- Membership in `properCoversIn 𝒜` in terms of `unrestrictedCoversIn 𝒜`. -/
theorem mem_properCoversIn_iff_unrestricted {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ properCoversIn 𝒜 ↔ 𝒰 ∈ unrestrictedCoversIn 𝒜 ∧ Set.univ ∉ 𝒰 :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩

/-- Membership in `omegaCoversIn 𝒜` in terms of `unrestrictedOmegaCoversIn 𝒜`. -/
theorem mem_omegaCoversIn_iff_unrestricted {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ omegaCoversIn 𝒜 ↔ 𝒰 ∈ unrestrictedOmegaCoversIn 𝒜 ∧ Set.univ ∉ 𝒰 :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩,
    fun h ↦ ⟨h.1.1, isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨h.1.2, h.2⟩⟩⟩

/-- Membership in `gammaCoversIn 𝒜` in terms of `unrestrictedGammaCoversIn 𝒜`. -/
theorem mem_gammaCoversIn_iff_unrestricted {𝒜 𝒰 : Set (Set X)} :
    𝒰 ∈ gammaCoversIn 𝒜 ↔ 𝒰 ∈ unrestrictedGammaCoversIn 𝒜 ∧ Set.univ ∉ 𝒰 :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩,
    fun h ↦ ⟨h.1.1, isGammaCover_iff_isUnrestrictedGammaCover.mpr ⟨h.1.2, h.2⟩⟩⟩

/-- `properCoversIn 𝒜 ⊆ unrestrictedCoversIn 𝒜`. -/
theorem properCoversIn_subset_unrestrictedCoversIn (𝒜 : Set (Set X)) :
    properCoversIn 𝒜 ⊆ unrestrictedCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- `omegaCoversIn 𝒜 ⊆ unrestrictedOmegaCoversIn 𝒜`. -/
theorem omegaCoversIn_subset_unrestrictedOmegaCoversIn (𝒜 : Set (Set X)) :
    omegaCoversIn 𝒜 ⊆ unrestrictedOmegaCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.2⟩

/-- `gammaCoversIn 𝒜 ⊆ unrestrictedGammaCoversIn 𝒜`. -/
theorem gammaCoversIn_subset_unrestrictedGammaCoversIn (𝒜 : Set (Set X)) :
    gammaCoversIn 𝒜 ⊆ unrestrictedGammaCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.2⟩

end UnrestrictedBridges

/-! ### Hierarchy and finite-deletion stability -/

section HierarchyAndStability

variable {X : Type*}

private lemma exists_finset_not_subset_of_finite {ℱ : Set (Set X)} (hℱ : ℱ.Finite)
    (huniv : Set.univ ∉ ℱ) : ∃ B : Finset X, ∀ W ∈ ℱ, ¬ ((B : Set X) ⊆ W) := by
  classical
  have hmiss : ∀ W : ℱ, ∃ y : X, y ∉ (W : Set X) := by
    rintro ⟨W, hW⟩; by_contra hall; push Not at hall
    exact huniv (Set.eq_univ_iff_forall.mpr hall ▸ hW)
  choose f hf using hmiss
  refine ⟨hℱ.toFinset.attach.image (fun W ↦ f ⟨W.val, hℱ.mem_toFinset.mp W.property⟩),
    fun W hW hsub ↦ ?_⟩
  have hfW : f ⟨W, hW⟩ ∈ hℱ.toFinset.attach.image (fun W ↦ f ⟨W.val,
    hℱ.mem_toFinset.mp W.property⟩) :=
    Finset.mem_image.mpr ⟨⟨W, hℱ.mem_toFinset.mpr hW⟩, Finset.mem_attach _ _, rfl⟩
  exact hf ⟨W, hW⟩ (hsub (Finset.mem_coe.mpr hfW))

/-- Every $\gamma$-cover is an $\omega$-cover. -/
theorem IsGammaCover.isOmegaCover {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) : IsOmegaCover 𝒰 :=
  ⟨h.1, (isGammaCover_iff_isUnrestrictedGammaCover.mp h).1.isUnrestrictedOmegaCover⟩

/-- Every $\omega$-cover is a large cover, unconditionally for every type $X$. -/
theorem IsOmegaCover.isLargeCover {𝒰 : Set (Set X)} (h : IsOmegaCover 𝒰) : IsLargeCover 𝒰 := by
  classical
  refine ⟨h.1, fun x ↦ ?_⟩
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := exists_finset_not_subset_of_finite hfin (fun hu ↦ h.1.2 hu.1)
  obtain ⟨V, hV, hAV⟩ := h.2 (insert x B)
  exact hB V ⟨hV, hAV (by simp)⟩ (fun y hy ↦ hAV (by simp [hy]))

/-- Every $\omega$-cover is infinite, unconditionally for every type $X$. -/
theorem IsOmegaCover.infinite {𝒰 : Set (Set X)} (h : IsOmegaCover 𝒰) : 𝒰.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := exists_finset_not_subset_of_finite hfin h.1.2
  obtain ⟨V, hV, hBV⟩ := h.2 B
  exact hB V hV hBV

/-- On a nonempty type $X$, every large cover is infinite. -/
theorem IsLargeCover.infinite [Nonempty X] {𝒰 : Set (Set X)} (h : IsLargeCover 𝒰) :
    𝒰.Infinite := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (h.2 x).mono (Set.sep_subset 𝒰 _)

/-- $\Gamma(\mathcal{A}) \subseteq \Omega(\mathcal{A})$ for every family $\mathcal{A}$. -/
theorem gammaCoversIn_subset_omegaCoversIn (𝒜 : Set (Set X)) :
    gammaCoversIn 𝒜 ⊆ omegaCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.isOmegaCover⟩

/-- $\Omega(\mathcal{A}) \subseteq \Lambda(\mathcal{A})$ for every family $\mathcal{A}$. -/
theorem omegaCoversIn_subset_largeCoversIn (𝒜 : Set (Set X)) :
    omegaCoversIn 𝒜 ⊆ largeCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.isLargeCover⟩

/-- $\Lambda(\mathcal{A}) \subseteq \mathcal{O}(\mathcal{A})$ for every family $\mathcal{A}$. -/
theorem largeCoversIn_subset_properCoversIn (𝒜 : Set (Set X)) :
    largeCoversIn 𝒜 ⊆ properCoversIn 𝒜 := fun _ h ↦ ⟨h.1, h.2.isProperCover⟩

/-- $\Gamma(X) \subseteq \Omega(X)$ for every topological space $X$. -/
theorem gammaOpenCovers_subset_omegaOpenCovers (X : Type*) [TopologicalSpace X] :
    gammaOpenCovers X ⊆ omegaOpenCovers X := gammaCoversIn_subset_omegaCoversIn _

/-- $\Omega(X) \subseteq \Lambda(X)$ for every topological space $X$. -/
theorem omegaOpenCovers_subset_largeOpenCovers (X : Type*) [TopologicalSpace X] :
    omegaOpenCovers X ⊆ largeOpenCovers X := omegaCoversIn_subset_largeCoversIn _

/-- $\Lambda(X) \subseteq \mathcal{O}(X)$ for every topological space $X$. -/
theorem largeOpenCovers_subset_properOpenCovers (X : Type*) [TopologicalSpace X] :
    largeOpenCovers X ⊆ properOpenCovers X := largeCoversIn_subset_properCoversIn _

/-- Deleting finitely many sets from a large cover leaves a large cover. -/
theorem IsLargeCover.diff_finite {𝒰 ℱ : Set (Set X)} (h : IsLargeCover 𝒰) (hℱ : ℱ.Finite) :
    IsLargeCover (𝒰 \ ℱ) := by
  have hinf : ∀ x : X, {U ∈ 𝒰 \ ℱ | x ∈ U}.Infinite := fun x ↦ by
    have heq : {U ∈ 𝒰 \ ℱ | x ∈ U} = {U ∈ 𝒰 | x ∈ U} \ ℱ := by
      ext U; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
    rw [heq]; exact (h.2 x).sdiff hℱ
  refine ⟨⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun hu ↦ h.1.2 hu.1⟩, hinf⟩
  obtain ⟨U, hU, hxU⟩ := (hinf x).nonempty
  exact Set.mem_sUnion.mpr ⟨U, hU, hxU⟩

/-- Deleting finitely many sets from an $\omega$-cover leaves an $\omega$-cover. -/
theorem IsOmegaCover.diff_finite {𝒰 ℱ : Set (Set X)} (h : IsOmegaCover 𝒰) (hℱ : ℱ.Finite) :
    IsOmegaCover (𝒰 \ ℱ) := by
  classical
  obtain ⟨B, hB⟩ := exists_finset_not_subset_of_finite
    (hℱ.subset (Set.inter_subset_left (t := 𝒰))) (fun hu ↦ h.1.2 hu.2)
  refine isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨fun A ↦ ?_, fun hu ↦ h.1.2 hu.1⟩
  obtain ⟨U, hU, hAU⟩ := h.2 (A ∪ B)
  exact ⟨U, ⟨hU, fun hUℱ ↦ hB U ⟨hUℱ, hU⟩ (fun y hy ↦ hAU (by simp [hy]))⟩,
    fun x hx ↦ hAU (by simp [hx])⟩

/-- Deleting finitely many sets from a $\gamma$-cover leaves a $\gamma$-cover. -/
theorem IsGammaCover.diff_finite {𝒰 ℱ : Set (Set X)} (h : IsGammaCover 𝒰) (hℱ : ℱ.Finite) :
    IsGammaCover (𝒰 \ ℱ) :=
  isGammaCover_iff_isUnrestrictedGammaCover.mpr
    ⟨⟨h.2.1.sdiff hℱ, fun x ↦ (h.2.2 x).subset fun _ hU ↦ ⟨hU.1.1, hU.2⟩⟩, fun hu ↦ h.1.2 hu.1⟩

end HierarchyAndStability

/-! ### Countable $\gamma$-subcovers and sequential characterizations -/

section GammaSequences

variable {X : Type*}

private lemma finite_notMem_range_of_eventually_mem {U : ℕ → Set X}
    (hevt : ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n) (x : X) :
    {V ∈ Set.range U | x ∉ V}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hevt x)
  refine ((Set.finite_Iio N).image U).subset ?_
  rintro V ⟨⟨n, rfl⟩, hxn⟩
  exact ⟨n, Nat.lt_of_not_ge fun hge ↦ hxn (hN n hge), rfl⟩

private lemma eventually_mem_of_injective_mem_gamma {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰)
    {U : ℕ → Set X} (hU_inj : Function.Injective U) (hU_sub : ∀ n, U n ∈ 𝒰) (x : X) :
    ∀ᶠ n in Filter.atTop, x ∈ U n := by
  have hfin : {n : ℕ | x ∉ U n}.Finite :=
    ((h.2.2 x).preimage hU_inj.injOn).subset fun n hn ↦ ⟨hU_sub n, hn⟩
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  simpa [Set.compl_ofPred] using hfin

/-- Every $\gamma$-cover admits an injective sequence in $\mathcal{U}$ eventually containing every
point of $X$. -/
theorem IsGammaCover.exists_injective_seq_eventually_mem {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) :
    ∃ U : ℕ → Set X, Function.Injective U ∧ Set.range U ⊆ 𝒰 ∧
      ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n := by
  let e : ℕ ↪ 𝒰 := h.2.1.natEmbedding
  let U : ℕ → Set X := fun n ↦ (e n : Set X)
  have hU_inj : Function.Injective U := Subtype.val_injective.comp e.injective
  exact ⟨U, hU_inj, fun _ ⟨n, hn⟩ ↦ hn ▸ (e n).property,
    eventually_mem_of_injective_mem_gamma h hU_inj fun n ↦ (e n).property⟩

/-- Every $\gamma$-cover contains a countable $\gamma$-subcover. -/
theorem IsGammaCover.exists_countable_subset {𝒰 : Set (Set X)} (h : IsGammaCover 𝒰) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ IsGammaCover 𝒱 := by
  obtain ⟨U, hU_inj, hU_sub, hU_evt⟩ := h.exists_injective_seq_eventually_mem
  exact ⟨Set.range U, hU_sub, Set.countable_range U,
    isGammaCover_iff_isUnrestrictedGammaCover.mpr
      ⟨⟨Set.infinite_range_of_injective hU_inj, finite_notMem_range_of_eventually_mem hU_evt⟩,
        fun hu ↦ h.1.2 (hU_sub hu)⟩⟩

/-- The range of an injective sequence eventually containing every point of $X$ is an unrestricted
$\gamma$-cover. -/
theorem isUnrestrictedGammaCover_range_of_injective_eventually_mem {U : ℕ → Set X}
    (hinj : Function.Injective U) (hevt : ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n) :
    IsUnrestrictedGammaCover (Set.range U) :=
  ⟨Set.infinite_range_of_injective hinj, finite_notMem_range_of_eventually_mem hevt⟩

/-- The range of any sequence of proper subsets eventually containing every point of $X$ is a
$\gamma$-cover (injectivity is not required for proper subsets). -/
theorem isGammaCover_range_of_eventually_mem {U : ℕ → Set X}
    (huniv : ∀ n, U n ≠ Set.univ) (hevt : ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n) :
    IsGammaCover (Set.range U) := by
  have hnot_univ : Set.univ ∉ Set.range U := fun ⟨n, hn⟩ ↦ huniv n hn
  have homega : IsOmegaCover (Set.range U) := by
    refine isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨fun A ↦ ?_, hnot_univ⟩
    obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset A).mpr fun x _ ↦ hevt x).exists
    exact ⟨U n, ⟨n, rfl⟩, fun x hx ↦ hn x hx⟩
  exact isGammaCover_iff_isUnrestrictedGammaCover.mpr
    ⟨⟨homega.infinite, finite_notMem_range_of_eventually_mem hevt⟩, hnot_univ⟩

/-- Converse to `IsGammaCover.exists_injective_seq_eventually_mem`: the range of an injective
sequence of proper subsets eventually containing every point of $X$ is a $\gamma$-cover. -/
theorem isGammaCover_range_of_injective_eventually_mem {U : ℕ → Set X}
    (hinj : Function.Injective U) (huniv : ∀ n, U n ≠ Set.univ)
    (hevt : ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n) :
    IsGammaCover (Set.range U) :=
  isGammaCover_iff_isUnrestrictedGammaCover.mpr
    ⟨isUnrestrictedGammaCover_range_of_injective_eventually_mem hinj hevt,
      fun ⟨n, hn⟩ ↦ huniv n hn⟩

/-- A countable family $\mathcal{U}$ is a $\gamma$-cover iff it can be injectively enumerated as a
sequence of proper subsets eventually containing every point of $X$. -/
theorem isGammaCover_iff_exists_injective_seq_of_countable {𝒰 : Set (Set X)}
    (hcnt : 𝒰.Countable) :
    IsGammaCover 𝒰 ↔
      ∃ U : ℕ → Set X, Function.Injective U ∧ Set.range U = 𝒰 ∧
        (∀ n, U n ≠ Set.univ) ∧ ∀ x : X, ∀ᶠ n in Filter.atTop, x ∈ U n := by
  constructor
  · intro h
    have : Infinite 𝒰 := h.2.1.to_subtype
    have : Countable 𝒰 := hcnt.to_subtype
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := 𝒰)
    let U : ℕ → Set X := fun n ↦ (e n : Set X)
    have hU_inj : Function.Injective U := Subtype.val_injective.comp e.injective
    have hU_rng : Set.range U = 𝒰 := Set.ext fun V ↦
      ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).property, fun hV ↦ ⟨e.symm ⟨V, hV⟩, by simp [U]⟩⟩
    exact ⟨U, hU_inj, hU_rng, fun n hn ↦ h.1.2 (hn ▸ (e n).property),
      eventually_mem_of_injective_mem_gamma h hU_inj fun n ↦ (e n).property⟩
  · rintro ⟨U, hinj, rfl, huniv, hevt⟩
    exact isGammaCover_range_of_injective_eventually_mem hinj huniv hevt

end GammaSequences

/-! ### Common refinements and refining chains under binary intersections -/

section CommonRefinements

variable {X : Type*} {𝒜 𝒰 𝒱 : Set (Set X)}

private lemma image2_inter_refinement_data (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ⊆ 𝒜) (h𝒱 : 𝒱 ⊆ 𝒜) :
    Set.image2 (· ∩ ·) 𝒰 𝒱 ⊆ 𝒜 ∧
      IsRefinement (Set.image2 (· ∩ ·) 𝒰 𝒱) 𝒰 ∧ IsRefinement (Set.image2 (· ∩ ·) 𝒰 𝒱) 𝒱 :=
  ⟨fun _ ⟨U, hU, V, hV, hEq⟩ ↦ hEq ▸ h𝒜 U (h𝒰 hU) V (h𝒱 hV),
    fun _ ⟨U, hU, _, _, hEq⟩ ↦ ⟨U, hU, hEq ▸ Set.inter_subset_left⟩,
    fun _ ⟨_, _, V, hV, hEq⟩ ↦ ⟨V, hV, hEq ▸ Set.inter_subset_right⟩⟩

private lemma isProperCover_image2_inter (h𝒰 : IsProperCover 𝒰) (h𝒱 : IsProperCover 𝒱) :
    IsProperCover (Set.image2 (· ∩ ·) 𝒰 𝒱) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun ⟨U, hU, _, _, hUV⟩ ↦
    h𝒰.2 (Set.univ_subset_iff.mp (hUV.symm.trans_subset Set.inter_subset_left) ▸ hU)⟩
  obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
  obtain ⟨V, hV, hxV⟩ := h𝒱.exists_mem x
  exact Set.mem_sUnion.mpr ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩

private lemma isOmegaCover_image2_inter (h𝒰 : IsOmegaCover 𝒰) (h𝒱 : IsOmegaCover 𝒱) :
    IsOmegaCover (Set.image2 (· ∩ ·) 𝒰 𝒱) := by
  refine ⟨isProperCover_image2_inter h𝒰.1 h𝒱.1, fun A ↦ ?_⟩
  obtain ⟨U, hU, hAU⟩ := h𝒰.2 A
  obtain ⟨V, hV, hAV⟩ := h𝒱.2 A
  exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, Set.subset_inter hAU hAV⟩

/-- If $\mathcal{A}$ is closed under binary intersections, any two covers in
$\mathcal{O}(\mathcal{A})$ have a common refinement in $\mathcal{O}(\mathcal{A})$. -/
theorem exists_common_refinement_properCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ properCoversIn 𝒜) (h𝒱 : 𝒱 ∈ properCoversIn 𝒜) :
    ∃ 𝒲 ∈ properCoversIn 𝒜, IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 :=
  let ⟨hsub, hl, hr⟩ := image2_inter_refinement_data h𝒜 h𝒰.1 h𝒱.1
  ⟨_, ⟨hsub, isProperCover_image2_inter h𝒰.2 h𝒱.2⟩, hl, hr⟩

/-- Countable version of `exists_common_refinement_properCoversIn`. -/
theorem exists_common_refinement_countable_properCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ countableSubfamilies (properCoversIn 𝒜))
    (h𝒱 : 𝒱 ∈ countableSubfamilies (properCoversIn 𝒜)) :
    ∃ 𝒲 ∈ countableSubfamilies (properCoversIn 𝒜), IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 :=
  let ⟨hsub, hl, hr⟩ := image2_inter_refinement_data h𝒜 h𝒰.1.1 h𝒱.1.1
  ⟨_, ⟨⟨hsub, isProperCover_image2_inter h𝒰.1.2 h𝒱.1.2⟩, h𝒰.2.image2 h𝒱.2 _⟩, hl, hr⟩

/-- If $\mathcal{A}$ is closed under binary intersections, any two covers in
$\Omega(\mathcal{A})$ have a common refinement in $\Omega(\mathcal{A})$. -/
theorem exists_common_refinement_omegaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ omegaCoversIn 𝒜) (h𝒱 : 𝒱 ∈ omegaCoversIn 𝒜) :
    ∃ 𝒲 ∈ omegaCoversIn 𝒜, IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 :=
  let ⟨hsub, hl, hr⟩ := image2_inter_refinement_data h𝒜 h𝒰.1 h𝒱.1
  ⟨_, ⟨hsub, isOmegaCover_image2_inter h𝒰.2 h𝒱.2⟩, hl, hr⟩

/-- Countable version of `exists_common_refinement_omegaCoversIn`. -/
theorem exists_common_refinement_countable_omegaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ countableSubfamilies (omegaCoversIn 𝒜))
    (h𝒱 : 𝒱 ∈ countableSubfamilies (omegaCoversIn 𝒜)) :
    ∃ 𝒲 ∈ countableSubfamilies (omegaCoversIn 𝒜), IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 :=
  let ⟨hsub, hl, hr⟩ := image2_inter_refinement_data h𝒜 h𝒰.1.1 h𝒱.1.1
  ⟨_, ⟨⟨hsub, isOmegaCover_image2_inter h𝒰.1.2 h𝒱.1.2⟩, h𝒰.2.image2 h𝒱.2 _⟩, hl, hr⟩

/-- If $\mathcal{A}$ is closed under binary intersections, any two covers in
$\Gamma(\mathcal{A})$ have a countable common refinement in $\Gamma(\mathcal{A})$. -/
theorem exists_common_refinement_countable_gammaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ gammaCoversIn 𝒜) (h𝒱 : 𝒱 ∈ gammaCoversIn 𝒜) :
    ∃ 𝒲 ∈ countableSubfamilies (gammaCoversIn 𝒜), IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 := by
  obtain ⟨U, _, hU_sub, hU_evt⟩ := h𝒰.2.exists_injective_seq_eventually_mem
  obtain ⟨V, _, hV_sub, hV_evt⟩ := h𝒱.2.exists_injective_seq_eventually_mem
  let W : ℕ → Set X := fun n ↦ U n ∩ V n
  have hW_univ : ∀ n, W n ≠ Set.univ := fun n hEq ↦ h𝒰.2.1.2
    (Set.univ_subset_iff.mp (hEq.symm.trans_subset Set.inter_subset_left) ▸ hU_sub ⟨n, rfl⟩)
  refine ⟨Set.range W, ⟨⟨?_, isGammaCover_range_of_eventually_mem hW_univ
    fun x ↦ (hU_evt x).and (hV_evt x)⟩, Set.countable_range W⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact h𝒜 _ (h𝒰.1 (hU_sub ⟨n, rfl⟩)) _ (h𝒱.1 (hV_sub ⟨n, rfl⟩))
  · rintro _ ⟨n, rfl⟩; exact ⟨U n, hU_sub ⟨n, rfl⟩, Set.inter_subset_left⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨V n, hV_sub ⟨n, rfl⟩, Set.inter_subset_right⟩

/-- If $\mathcal{A}$ is closed under binary intersections, any two covers in
$\Gamma(\mathcal{A})$ have a common refinement in $\Gamma(\mathcal{A})$. -/
theorem exists_common_refinement_gammaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒰 : 𝒰 ∈ gammaCoversIn 𝒜) (h𝒱 : 𝒱 ∈ gammaCoversIn 𝒜) :
    ∃ 𝒲 ∈ gammaCoversIn 𝒜, IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱 :=
  let ⟨𝒲, h𝒲, h₁, h₂⟩ := exists_common_refinement_countable_gammaCoversIn h𝒜 h𝒰 h𝒱
  ⟨𝒲, h𝒲.1, h₁, h₂⟩

private lemma exists_refining_seq_of_common {Φ : Set (Set (Set X))}
    (hcommon : ∀ ⦃𝒰 𝒱 : Set (Set X)⦄, 𝒰 ∈ Φ → 𝒱 ∈ Φ →
      ∃ 𝒲 ∈ Φ, IsRefinement 𝒲 𝒰 ∧ IsRefinement 𝒲 𝒱)
    {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ n, 𝒰 n ∈ Φ) :
    ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ∈ Φ) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒲 m)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒰 m)) := by
  have hstep : ∀ (n : ℕ) (W : {W // W ∈ Φ}),
      ∃ W' : {W // W ∈ Φ}, IsRefinement W'.val W.val ∧ IsRefinement W'.val (𝒰 (n + 1)) :=
        fun n W ↦ by
    obtain ⟨W', hW', h₁, h₂⟩ := hcommon W.property (h𝒰 (n + 1))
    exact ⟨⟨W', hW'⟩, h₁, h₂⟩
  choose F hF₁ hF₂ using hstep
  let G : ℕ → {W // W ∈ Φ} := Nat.rec ⟨𝒰 0, h𝒰 0⟩ F
  have hG_ref : ∀ n, IsRefinement (G n).val (𝒰 n)
    | 0 => IsRefinement.refl (𝒰 0)
    | k + 1 => hF₂ k (G k)
  have hG_le : ∀ ⦃m n⦄, m ≤ n → IsRefinement (G n).val (G m).val := by
    intro m n hmn; induction hmn with
    | refl => exact IsRefinement.refl _
    | step _ ih => exact (hF₁ _ (G _)).trans ih
  exact ⟨fun n ↦ (G n).val, fun n ↦ (G n).property, hG_le,
    fun m n hmn ↦ (hG_le hmn).trans (hG_ref m)⟩

/-- Every sequence in $\Omega(\mathcal{A})$ admits a refining chain in $\Omega(\mathcal{A})$
when $\mathcal{A}$ is closed under binary intersections. -/
theorem exists_refining_seq_omegaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ n, 𝒰 n ∈ omegaCoversIn 𝒜) :
    ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ∈ omegaCoversIn 𝒜) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒲 m)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒰 m)) :=
  exists_refining_seq_of_common (fun _ _ h₁ h₂ ↦ exists_common_refinement_omegaCoversIn h𝒜 h₁ h₂) h𝒰

/-- Every sequence in $\Omega(\mathcal{A})_{\mathrm{cnt}}$ admits a refining chain in
$\Omega(\mathcal{A})_{\mathrm{cnt}}$ when $\mathcal{A}$ is closed under binary intersections. -/
theorem exists_refining_seq_countable_omegaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ n, 𝒰 n ∈ countableSubfamilies (omegaCoversIn 𝒜)) :
    ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ∈ countableSubfamilies (omegaCoversIn 𝒜)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒲 m)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒰 m)) :=
  exists_refining_seq_of_common
    (fun _ _ h₁ h₂ ↦ exists_common_refinement_countable_omegaCoversIn h𝒜 h₁ h₂) h𝒰

/-- Every sequence in $\Gamma(\mathcal{A})$ admits a refining chain of countable $\gamma$-covers
in $\Gamma(\mathcal{A})_{\mathrm{cnt}}$ when $\mathcal{A}$ is closed under binary intersections. -/
theorem exists_refining_seq_gammaCoversIn (h𝒜 : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    {𝒰 : ℕ → Set (Set X)} (h𝒰 : ∀ n, 𝒰 n ∈ gammaCoversIn 𝒜) :
    ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ∈ countableSubfamilies (gammaCoversIn 𝒜)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒲 m)) ∧
      (∀ ⦃m n⦄, m ≤ n → IsRefinement (𝒲 n) (𝒰 m)) := by
  have hsub : ∀ n, ∃ 𝒱 ∈ countableSubfamilies (gammaCoversIn 𝒜), 𝒱 ⊆ 𝒰 n := fun n ↦ by
    obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱gam⟩ := (h𝒰 n).2.exists_countable_subset
    exact ⟨𝒱, ⟨⟨h𝒱sub.trans (h𝒰 n).1, h𝒱gam⟩, h𝒱cnt⟩, h𝒱sub⟩
  choose 𝒱 h𝒱mem h𝒱sub using hsub
  obtain ⟨𝒲, h𝒲mem, h𝒲le, h𝒲ref⟩ := exists_refining_seq_of_common
    (fun _ _ h₁ h₂ ↦ exists_common_refinement_countable_gammaCoversIn h𝒜 h₁.1 h₂.1) h𝒱mem
  exact ⟨𝒲, h𝒲mem, h𝒲le, fun m n hmn ↦ (h𝒲ref hmn).trans (IsRefinement.of_subset (h𝒱sub m))⟩

end CommonRefinements

/-! ### Shrinkable open covers in regular spaces -/

section Shrinkability

variable (X : Type*) [TopologicalSpace X]

/-- Every shrinkable proper open cover is a proper open cover. -/
theorem shrinkableProperOpenCovers_subset_properOpenCovers :
    shrinkableProperOpenCovers X ⊆ properOpenCovers X := fun _ h ↦ h.1

/-- Every shrinkable open $\omega$-cover is an open $\omega$-cover. -/
theorem shrinkableOmegaOpenCovers_subset_omegaOpenCovers :
    shrinkableOmegaOpenCovers X ⊆ omegaOpenCovers X := fun _ h ↦ h.1

/-- Every shrinkable open $\gamma$-cover is an open $\gamma$-cover. -/
theorem shrinkableGammaOpenCovers_subset_gammaOpenCovers :
    shrinkableGammaOpenCovers X ⊆ gammaOpenCovers X := fun _ h ↦ h.1

variable {X} in
private lemma univ_notMem_closureRefinement_open {𝒰 : Set (Set X)} (huniv : Set.univ ∉ 𝒰) :
    Set.univ ∉ {V : Set X | IsOpen V ∧ ∃ U ∈ 𝒰, closure V ⊆ U} := by
  rintro ⟨_, U, hU, hcl⟩
  rw [closure_univ] at hcl
  exact huniv (Set.univ_subset_iff.mp hcl ▸ hU)

/-- In a regular topological space $X$, every proper open cover is shrinkable:
$\mathcal{O}^{\mathrm{sh}}(X) = \mathcal{O}(X)$. -/
theorem shrinkableProperOpenCovers_eq_properOpenCovers [RegularSpace X] :
    shrinkableProperOpenCovers X = properOpenCovers X := by
  refine Set.Subset.antisymm (shrinkableProperOpenCovers_subset_properOpenCovers X) fun 𝒰 h𝒰 ↦ ?_
  let 𝒱 : Set (Set X) := {V : Set X | IsOpen V ∧ ∃ U ∈ 𝒰, closure V ⊆ U}
  have h𝒱cov : ⋃₀ 𝒱 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := h𝒰.2.exists_mem x
    obtain ⟨V, hVopen, hxV, hclVU⟩ := isCompact_singleton.exists_isOpen_closure_subset
      ((h𝒰.1 hU).mem_nhdsSet.mpr (Set.singleton_subset_iff.mpr hxU))
    exact Set.mem_sUnion.mpr ⟨V, ⟨hVopen, U, hU, hclVU⟩, hxV rfl⟩
  exact ⟨h𝒰, h𝒰.1, 𝒱, ⟨fun _ hV ↦ hV.1, h𝒱cov, univ_notMem_closureRefinement_open h𝒰.2.2⟩,
    fun _ hV ↦ hV.1, fun _ hV ↦ hV.2⟩

/-- In a regular topological space $X$, every open $\omega$-cover is shrinkable:
$\Omega^{\mathrm{sh}}(X) = \Omega(X)$. -/
theorem shrinkableOmegaOpenCovers_eq_omegaOpenCovers [RegularSpace X] :
    shrinkableOmegaOpenCovers X = omegaOpenCovers X := by
  refine Set.Subset.antisymm (shrinkableOmegaOpenCovers_subset_omegaOpenCovers X) fun 𝒰 h𝒰 ↦ ?_
  let 𝒱 : Set (Set X) := {V : Set X | IsOpen V ∧ ∃ U ∈ 𝒰, closure V ⊆ U}
  have h𝒱omega : IsUnrestrictedOmegaCover 𝒱 := fun A ↦ by
    obtain ⟨U, hU, hAU⟩ := h𝒰.2.2 A
    obtain ⟨V, hVopen, hAV, hclVU⟩ :=
      A.finite_toSet.isCompact.exists_isOpen_closure_subset ((h𝒰.1 hU).mem_nhdsSet.mpr hAU)
    exact ⟨V, ⟨hVopen, U, hU, hclVU⟩, hAV⟩
  exact ⟨h𝒰, h𝒰.1, 𝒱,
    ⟨fun _ hV ↦ hV.1, isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
      ⟨h𝒱omega, univ_notMem_closureRefinement_open h𝒰.2.1.2⟩⟩,
    fun _ hV ↦ hV.1, fun _ hV ↦ hV.2⟩

end Shrinkability

/-! ### Non-vacuity and strictness witnesses on `ℕ` and `ℝ` -/

section Witnesses

private lemma infinite_range_pair_add (x k : ℕ) (hk : x < k) :
    (Set.range (fun n : ℕ ↦ ({x, n + k} : Set ℕ))).Infinite := by
  refine Set.infinite_range_of_injective fun a b hab ↦ ?_
  have hmem : a + k ∈ ({x, b + k} : Set ℕ) := by rw [← hab]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-- Non-vacuity witness on $\mathbb{N}$: the initial segments $\{\{k \mid k < n\} \mid n \in
\mathbb{N}\}$ form a $\gamma$-cover. -/
theorem exists_isGammaCover_nat : ∃ 𝒰 : Set (Set ℕ), IsGammaCover 𝒰 := by
  refine ⟨Set.range (Set.Iio : ℕ → Set ℕ), isGammaCover_range_of_eventually_mem ?_
    (fun x ↦ Filter.eventually_atTop.mpr ⟨x + 1, fun n hn ↦ Nat.lt_of_succ_le hn⟩)⟩
  intro n hn
  exact Nat.lt_irrefl n (show n ∈ Set.Iio n from hn ▸ Set.mem_univ n)

/-- Strictness witness on $\mathbb{N}$: all finite subsets of $\mathbb{N}$ form an
$\omega$-cover that is not a $\gamma$-cover. -/
theorem exists_isOmegaCover_not_isGammaCover_nat :
    ∃ 𝒰 : Set (Set ℕ), IsOmegaCover 𝒰 ∧ ¬ IsGammaCover 𝒰 := by
  let 𝒰 : Set (Set ℕ) := {s : Set ℕ | s.Finite}
  refine ⟨𝒰, isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
    ⟨fun A ↦ ⟨(A : Set ℕ), A.finite_toSet, Set.Subset.rfl⟩, Set.infinite_univ⟩, fun hgam ↦ ?_⟩
  have hsub : Set.range (fun n : ℕ ↦ ({n + 1} : Set ℕ)) ⊆ {U ∈ 𝒰 | (0 : ℕ) ∉ U} := by
    rintro _ ⟨n, rfl⟩; exact ⟨Set.finite_singleton (n + 1), by simp⟩
  exact (Set.infinite_range_of_injective fun a b hab ↦
    Nat.succ.inj (Set.singleton_eq_singleton_iff.mp hab)) ((hgam.2.2 0).subset hsub)

/-- Strictness witness on $\mathbb{N}$: finite subsets missing $0$ or $1$ form a large cover that
is not an $\omega$-cover. -/
theorem exists_isLargeCover_not_isOmegaCover_nat :
    ∃ 𝒰 : Set (Set ℕ), IsLargeCover 𝒰 ∧ ¬ IsOmegaCover 𝒰 := by
  let 𝒰 : Set (Set ℕ) := {s : Set ℕ | s.Finite ∧ (0 ∉ s ∨ 1 ∉ s)}
  have hinf : ∀ x : ℕ, {U ∈ 𝒰 | x ∈ U}.Infinite := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; refine (infinite_range_pair_add 0 2 (by omega)).mono ?_
      rintro _ ⟨n, rfl⟩; exact ⟨⟨Set.toFinite _, Or.inr (by simp)⟩, by simp⟩
    · refine (infinite_range_pair_add x (x + 1) (by omega)).mono ?_
      rintro _ ⟨n, rfl⟩; exact ⟨⟨Set.toFinite _, Or.inl (by simp [Ne.symm hx])⟩, by simp⟩
  refine ⟨𝒰, ⟨⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun hu ↦ Set.infinite_univ hu.1⟩, hinf⟩, ?_⟩
  · obtain ⟨U, hU, hxU⟩ := (hinf x).nonempty; exact Set.mem_sUnion.mpr ⟨U, hU, hxU⟩
  · intro hom; obtain ⟨U, ⟨_, h01⟩, hsub⟩ := hom.2 {0, 1}
    rcases h01 with h0 | h1
    · exact h0 (hsub (by simp))
    · exact h1 (hsub (by simp))

/-- Strictness witness on $\mathbb{N}$: singletons $\{\{n\} \mid n \in \mathbb{N}\}$ form a proper
cover that is not a large cover. -/
theorem exists_isProperCover_not_isLargeCover_nat :
    ∃ 𝒰 : Set (Set ℕ), IsProperCover 𝒰 ∧ ¬ IsLargeCover 𝒰 := by
  let f : ℕ → Set ℕ := fun n ↦ {n}
  refine ⟨Set.range f, ⟨Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩, fun ⟨n, hn⟩ ↦ ?_⟩, fun hlarge ↦ ?_⟩
  · have hmem : n + 1 ∈ f n := hn ▸ Set.mem_univ _
    simp [f] at hmem
  · have hsub : {U ∈ Set.range f | (0 : ℕ) ∈ U} ⊆ {({0} : Set ℕ)} := by
      rintro _ ⟨⟨n, rfl⟩, h0⟩; simp [f, ← Set.mem_singleton_iff.mp h0]
    exact (hlarge.2 0) ((Set.finite_singleton ({0} : Set ℕ)).subset hsub)

/-- Strictness witness on $\mathbb{N}$: `{Set.univ}` is an unrestricted $\omega$-cover that is
not proper, and `∅` is not an unrestricted cover. -/
theorem exists_unrestricted_not_proper_and_not_cover_nat :
    (∃ 𝒰 : Set (Set ℕ), IsUnrestrictedOmegaCover 𝒰 ∧ ¬ IsProperCover 𝒰) ∧
      (∃ 𝒰 : Set (Set ℕ), ¬ IsUnrestrictedCover 𝒰) :=
  ⟨⟨{Set.univ}, fun _ ↦ ⟨Set.univ, rfl, Set.subset_univ _⟩, fun h ↦ h.2 rfl⟩,
    ⟨∅, fun h ↦ show (0 : ℕ) ∈ (∅ : Set ℕ) from Set.sUnion_empty ▸ h.symm ▸ Set.mem_univ 0⟩⟩

/-- Non-vacuity witness on $\mathbb{R}$: $\{(-n - 1, n + 1) \mid n \in \mathbb{N}\}$ is a
shrinkable open $\gamma$-cover of $\mathbb{R}$. -/
theorem exists_mem_shrinkableGammaOpenCovers_real :
    ∃ 𝒰 : Set (Set ℝ), 𝒰 ∈ shrinkableGammaOpenCovers ℝ := by
  let U : ℕ → Set ℝ := fun n ↦ Set.Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)
  have hopen : ∀ V ∈ Set.range U, IsOpen V := by rintro _ ⟨n, rfl⟩; exact isOpen_Ioo
  have huniv : ∀ n, U n ≠ Set.univ := fun n hn ↦
    lt_irrefl _ (show ((n : ℝ) + 1) ∈ U n from hn ▸ Set.mem_univ _).2
  have hevt : ∀ x : ℝ, ∀ᶠ n in Filter.atTop, x ∈ U n := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hbounds := abs_lt.mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
    exact ⟨by linarith, by linarith⟩
  have hgam : Set.range U ∈ gammaOpenCovers ℝ :=
    ⟨hopen, isGammaCover_range_of_eventually_mem huniv hevt⟩
  have href : IsClosureRefinement (Set.range U) (Set.range U) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨U (n + 1), ⟨n + 1, rfl⟩, ?_⟩
    have hne : (-(n : ℝ) - 1) ≠ ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    rw [closure_Ioo hne]
    intro x hx
    simp only [U, Set.mem_Ioo, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨Set.range U, hgam, hopen, Set.range U, hgam, hopen, href⟩

/-- Strictness witness on $\mathbb{R}$: `{(0, 1)}` is a refinement of itself but not a closure
refinement, and `{Set.univ}` does not refine `{∅}`. -/
theorem exists_isRefinement_not_isClosureRefinement_real :
    (∃ 𝒱 𝒰 : Set (Set ℝ), IsRefinement 𝒱 𝒰 ∧ ¬ IsClosureRefinement 𝒱 𝒰) ∧
      (∃ 𝒱 𝒰 : Set (Set ℝ), ¬ IsRefinement 𝒱 𝒰) := by
  refine ⟨⟨{Set.Ioo (0 : ℝ) 1}, {Set.Ioo (0 : ℝ) 1}, IsRefinement.refl _, fun hcl ↦ ?_⟩,
    ⟨{Set.univ}, {∅}, fun href ↦ ?_⟩⟩
  · obtain ⟨U, hU, hsub⟩ := hcl (Set.Ioo 0 1) rfl
    rw [Set.mem_singleton_iff.mp hU, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hsub
    exact (lt_irrefl (0 : ℝ)) (hsub (by simp)).1
  · obtain ⟨U, hU, hsub⟩ := href Set.univ rfl
    rw [Set.mem_singleton_iff.mp hU] at hsub
    exact hsub (Set.mem_univ (0 : ℝ))

end Witnesses

end Topology

end
