module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Data.Set.DoubleCounting
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Projective Incidence Line Arrangements, Multiplicities, and the De Bruijn–Erdős Theorem

This module develops the purely incidence-theoretic combinatorics of line arrangements in an
arbitrary carrier `X`, isolating the unique pairwise-intersection axiom shared by topological
pseudoline arrangements in $\mathbb{RP}^2$ and algebraic line arrangements in $\mathbb{P}^2(K)$ over
arbitrary fields $K$ (including finite fields $\mathbb{F}_q$ and $\mathbb{C}$):

- Incidence line arrangements (`LineArrangement.IsLineArrangement`), intersection vertex sets
  (`LineArrangement.vertices`), point multiplicities (`LineArrangement.multiplicity`), multiplicity
  strata (`LineArrangement.verticesOfMultiplicity`, `LineArrangement.pointCountOfMultiplicity`),
  ordinary vertices (`LineArrangement.ordinaryVertices`), pencils (`LineArrangement.IsPencil`), and
  simple arrangements (`LineArrangement.IsSimple`).
- Finiteness and multiplicity stratification of the vertex set, line-restricted multiplicity sums
  in both subtraction-free and guarded difference forms, quadratic pair-counting incidence
  identities, and cardinality characterizations of simple arrangements and pencils.
- The dual De Bruijn–Erdős theorem for finite non-pencil line arrangements via finite
  `Configuration.HasPoints` / `Configuration.HasLines` duality: `3 ≤ 𝒜.ncard`, at least two
  vertices on every line, off-line vertex existence, `multiplicity 𝒜 p + 1 ≤ 𝒜.ncard`,
  `𝒜.ncard ≤ (vertices 𝒜).ncard`, and the equality characterization requiring every pair of
  distinct vertices to be joined by a line of `𝒜`.
- Concise non-vacuity and separation witnesses on `ℤ` distinguishing simple non-pencil
  arrangements, concurrent pencils, and non-arrangements.

## Main declarations

- `LineArrangement.IsLineArrangement`, `LineArrangement.vertices`, `LineArrangement.multiplicity`,
  `LineArrangement.verticesOfMultiplicity`, `LineArrangement.pointCountOfMultiplicity`,
  `LineArrangement.ordinaryVertices`, `LineArrangement.IsPencil`, `LineArrangement.IsSimple`: core
  incidence invariants and predicates for subset families `𝒜 : Set (Set X)`.
- `LineArrangement.finite_vertices`, `LineArrangement.mem_vertices_iff_two_le_multiplicity`,
  `LineArrangement.ncard_vertices_eq_sum_pointCountOfMultiplicity`,
  `LineArrangement.ncard_add_ncard_vertices_inter_eq`,
  `LineArrangement.ncard_sub_one_eq_finsum_multiplicity_sub_one`,
  `LineArrangement.choose_two_ncard_eq_finsum_choose_two_multiplicity`,
  `LineArrangement.choose_two_ncard_eq_sum_choose_two_mul_pointCount`,
  `LineArrangement.ncard_vertices_le_choose_two`,
  `LineArrangement.isSimple_iff_ncard_vertices_eq_choose_two`,
  `LineArrangement.isPencil_iff_ncard_vertices_eq_one`: multiplicity stratification, line-restricted
  identities, quadratic incidence formulas, and simplicity/pencil characterizations.
- `LineArrangement.three_le_ncard_of_not_isPencil`,
  `LineArrangement.two_le_ncard_vertices_inter_of_not_isPencil`,
  `LineArrangement.exists_mem_vertices_notMem_of_not_isPencil`,
  `LineArrangement.multiplicity_add_one_le_ncard_of_not_isPencil`,
  `LineArrangement.pointCountOfMultiplicity_ncard_eq_zero_of_not_isPencil`,
  `LineArrangement.ncard_le_ncard_vertices_of_not_isPencil`,
  `LineArrangement.ncard_vertices_eq_ncard_iff_forall_exists_mem_of_not_isPencil`: non-pencil
  structural bounds, dual De Bruijn–Erdős inequality, and equality characterization.
- `LineArrangement.exists_int_isSimple_not_isPencil`, `LineArrangement.exists_int_isPencil`,
  `LineArrangement.exists_int_not_isLineArrangement`: positive and negative witnesses on `ℤ`.
-/

public section

namespace LineArrangement

section Defs

variable {X : Type*}

/-- A family `𝒜 : Set (Set X)` of subsets of `X` is an incidence line arrangement if every pair of
distinct elements `L₁ ≠ L₂` of `𝒜` intersects in a unique point of `X`. -/
def IsLineArrangement (𝒜 : Set (Set X)) : Prop :=
  ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂

/-- Definitional equality for `LineArrangement.IsLineArrangement`. -/
lemma isLineArrangement_def (𝒜 : Set (Set X)) :
    IsLineArrangement 𝒜 = (∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂) := by rfl

/-- Logical characterization of `LineArrangement.IsLineArrangement`. -/
@[grind =]
lemma isLineArrangement_iff {𝒜 : Set (Set X)} :
    IsLineArrangement 𝒜 ↔ ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ∃! p : X, p ∈ L₁ ∧ p ∈ L₂ := by rfl

/-- The empty family of subsets is an incidence line arrangement. -/
@[simp]
lemma isLineArrangement_empty : IsLineArrangement (∅ : Set (Set X)) := by
  simp [isLineArrangement_iff]

/-- Any singleton family `{L}` is an incidence line arrangement. -/
@[simp]
lemma isLineArrangement_singleton (L : Set X) : IsLineArrangement ({L} : Set (Set X)) := by
  simp [isLineArrangement_iff]

/-- Every subfamily of an incidence line arrangement is an incidence line arrangement. -/
lemma IsLineArrangement.mono {𝒜 ℬ : Set (Set X)} (h : IsLineArrangement 𝒜) (hℬ : ℬ ⊆ 𝒜) :
    IsLineArrangement ℬ :=
  fun L₁ h₁ L₂ h₂ hne ↦ h L₁ (hℬ h₁) L₂ (hℬ h₂) hne

/-- The vertex set of `𝒜 : Set (Set X)`, consisting of all points `p : X` that belong to at least
two distinct members of `𝒜`. -/
def vertices (𝒜 : Set (Set X)) : Set X :=
  {p : X | ∃ L₁ ∈ 𝒜, ∃ L₂ ∈ 𝒜, L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂}

/-- Definitional equality for `LineArrangement.vertices`. -/
lemma vertices_def (𝒜 : Set (Set X)) :
    vertices 𝒜 = {p : X | ∃ L₁ ∈ 𝒜, ∃ L₂ ∈ 𝒜, L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂} := by rfl

/-- Membership characterization for `LineArrangement.vertices`. -/
@[grind =]
lemma mem_vertices_iff {𝒜 : Set (Set X)} {p : X} :
    p ∈ vertices 𝒜 ↔ ∃ L₁ ∈ 𝒜, ∃ L₂ ∈ 𝒜, L₁ ≠ L₂ ∧ p ∈ L₁ ∧ p ∈ L₂ := by rfl

/-- The empty arrangement has no vertices. -/
@[simp]
lemma vertices_empty : vertices (∅ : Set (Set X)) = ∅ := by ext p; simp [mem_vertices_iff]

/-- A singleton family has no vertices. -/
@[simp]
lemma vertices_singleton (L : Set X) : vertices ({L} : Set (Set X)) = ∅ := by
  ext p; simp [mem_vertices_iff]

/-- Monotonicity of `LineArrangement.vertices` with respect to subset inclusion of families. -/
lemma vertices_mono {𝒜 ℬ : Set (Set X)} (h : 𝒜 ⊆ ℬ) : vertices 𝒜 ⊆ vertices ℬ :=
  fun _ ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ ↦ ⟨L₁, h h₁, L₂, h h₂, hne, hp₁, hp₂⟩

/-- The multiplicity of a point `p : X` in `𝒜 : Set (Set X)`, defined as `{L ∈ 𝒜 | p ∈ L}.ncard`
(equal to the number of members of `𝒜` containing `p` when finite, and `0` when infinite). -/
noncomputable def multiplicity (𝒜 : Set (Set X)) (p : X) : ℕ :=
  {L ∈ 𝒜 | p ∈ L}.ncard

/-- Definitional equality for `LineArrangement.multiplicity`. -/
lemma multiplicity_def (𝒜 : Set (Set X)) (p : X) :
    multiplicity 𝒜 p = {L ∈ 𝒜 | p ∈ L}.ncard := by rfl

/-- In the empty family, every point has multiplicity `0`. -/
@[simp]
lemma multiplicity_empty (p : X) : multiplicity (∅ : Set (Set X)) p = 0 := by
  simp [multiplicity_def]

/-- In a finite family `𝒜`, the multiplicity of every point is at most `𝒜.ncard`. -/
theorem multiplicity_le_ncard {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) (p : X) :
    multiplicity 𝒜 p ≤ 𝒜.ncard :=
  Set.ncard_le_ncard (Set.sep_subset _ _) h𝒜

/-- The stratum of vertices of `𝒜` having multiplicity equal to `k`. -/
def verticesOfMultiplicity (𝒜 : Set (Set X)) (k : ℕ) : Set X :=
  {p ∈ vertices 𝒜 | multiplicity 𝒜 p = k}

/-- Definitional equality for `LineArrangement.verticesOfMultiplicity`. -/
lemma verticesOfMultiplicity_def (𝒜 : Set (Set X)) (k : ℕ) :
    verticesOfMultiplicity 𝒜 k = {p ∈ vertices 𝒜 | multiplicity 𝒜 p = k} := by rfl

/-- Membership characterization for `LineArrangement.verticesOfMultiplicity`. -/
@[simp, grind =]
lemma mem_verticesOfMultiplicity_iff {𝒜 : Set (Set X)} {k : ℕ} {p : X} :
    p ∈ verticesOfMultiplicity 𝒜 k ↔ p ∈ vertices 𝒜 ∧ multiplicity 𝒜 p = k := by rfl

/-- Every multiplicity-`k` vertex belongs to `LineArrangement.vertices 𝒜`. -/
lemma verticesOfMultiplicity_subset_vertices (𝒜 : Set (Set X)) (k : ℕ) :
    verticesOfMultiplicity 𝒜 k ⊆ vertices 𝒜 :=
  Set.sep_subset _ _

/-- The number `t_k(𝒜)` of vertices of `𝒜` of multiplicity `k`, defined via `Set.ncard`. -/
noncomputable def pointCountOfMultiplicity (𝒜 : Set (Set X)) (k : ℕ) : ℕ :=
  (verticesOfMultiplicity 𝒜 k).ncard

/-- Definitional equality for `LineArrangement.pointCountOfMultiplicity`. -/
lemma pointCountOfMultiplicity_def (𝒜 : Set (Set X)) (k : ℕ) :
    pointCountOfMultiplicity 𝒜 k = (verticesOfMultiplicity 𝒜 k).ncard := by rfl

/-- For a finite family `𝒜`, no vertex can have multiplicity `0`, so `t_0(𝒜) = 0`. -/
@[simp]
theorem pointCountOfMultiplicity_zero {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) :
    pointCountOfMultiplicity 𝒜 0 = 0 := by
  have hemp : verticesOfMultiplicity 𝒜 0 = ∅ := by
    ext p
    simp only [mem_verticesOfMultiplicity_iff, mem_vertices_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨L₁, h₁, _, _, _, hp₁, _⟩ hmul
    have hmem : L₁ ∈ {L ∈ 𝒜 | p ∈ L} := ⟨h₁, hp₁⟩
    exact Set.ncard_ne_zero_of_mem hmem (h𝒜.subset (Set.sep_subset _ _)) hmul
  rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]

/-- For a finite family `𝒜`, no vertex can have multiplicity `1`, so `t_1(𝒜) = 0`. -/
@[simp]
theorem pointCountOfMultiplicity_one {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) :
    pointCountOfMultiplicity 𝒜 1 = 0 := by
  have hfin : ∀ p : X, {L ∈ 𝒜 | p ∈ L}.Finite := fun _ ↦ h𝒜.subset (Set.sep_subset _ _)
  have hemp : verticesOfMultiplicity 𝒜 1 = ∅ := by
    ext p
    simp only [mem_verticesOfMultiplicity_iff, mem_vertices_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ hmul
    have h1lt : 1 < multiplicity 𝒜 p :=
      (Set.one_lt_ncard (hfin p)).mpr ⟨L₁, ⟨h₁, hp₁⟩, L₂, ⟨h₂, hp₂⟩, hne⟩
    lia
  rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]

/-- The set of ordinary (double) vertices of `𝒜`, i.e., vertices of multiplicity `2`. -/
abbrev ordinaryVertices (𝒜 : Set (Set X)) : Set X :=
  verticesOfMultiplicity 𝒜 2

/-- Definitional equality for `LineArrangement.ordinaryVertices`. -/
lemma ordinaryVertices_def (𝒜 : Set (Set X)) :
    ordinaryVertices 𝒜 = verticesOfMultiplicity 𝒜 2 := by rfl

/-- The cardinality of `LineArrangement.ordinaryVertices 𝒜` equals
`LineArrangement.pointCountOfMultiplicity 𝒜 2`. -/
lemma ncard_ordinaryVertices_eq (𝒜 : Set (Set X)) :
    (ordinaryVertices 𝒜).ncard = pointCountOfMultiplicity 𝒜 2 := by rfl

/-- A family `𝒜 : Set (Set X)` is a pencil if there exists a point `p : X` belonging to every
member of `𝒜`. -/
def IsPencil (𝒜 : Set (Set X)) : Prop :=
  ∃ p : X, ∀ L ∈ 𝒜, p ∈ L

/-- Definitional equality for `LineArrangement.IsPencil`. -/
lemma isPencil_def (𝒜 : Set (Set X)) :
    IsPencil 𝒜 = (∃ p : X, ∀ L ∈ 𝒜, p ∈ L) := by rfl

/-- Logical characterization of `LineArrangement.IsPencil`. -/
@[grind =]
lemma isPencil_iff {𝒜 : Set (Set X)} :
    IsPencil 𝒜 ↔ ∃ p : X, ∀ L ∈ 𝒜, p ∈ L := by rfl

/-- Every subfamily of a pencil is a pencil. -/
lemma IsPencil.mono {𝒜 ℬ : Set (Set X)} (h : IsPencil 𝒜) (hℬ : ℬ ⊆ 𝒜) : IsPencil ℬ :=
  let ⟨p, hp⟩ := h
  ⟨p, fun L hL ↦ hp L (hℬ hL)⟩

/-- A family `𝒜 : Set (Set X)` is a simple incidence line arrangement if it is an incidence line
arrangement and every vertex of `𝒜` has multiplicity `2`. -/
def IsSimple (𝒜 : Set (Set X)) : Prop :=
  IsLineArrangement 𝒜 ∧ ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p = 2

/-- Definitional equality for `LineArrangement.IsSimple`. -/
lemma isSimple_def (𝒜 : Set (Set X)) :
    IsSimple 𝒜 = (IsLineArrangement 𝒜 ∧ ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p = 2) := by rfl

/-- Logical characterization of `LineArrangement.IsSimple`. -/
@[grind =]
lemma isSimple_iff {𝒜 : Set (Set X)} :
    IsSimple 𝒜 ↔ IsLineArrangement 𝒜 ∧ ∀ p ∈ vertices 𝒜, multiplicity 𝒜 p = 2 := by rfl

/-- Every simple arrangement is an incidence line arrangement. -/
lemma IsSimple.isLineArrangement {𝒜 : Set (Set X)} (h : IsSimple 𝒜) : IsLineArrangement 𝒜 :=
  h.1

/-- In a simple arrangement, every vertex has multiplicity `2`. -/
lemma IsSimple.multiplicity_eq_two {𝒜 : Set (Set X)} (h : IsSimple 𝒜) {p : X}
    (hp : p ∈ vertices 𝒜) : multiplicity 𝒜 p = 2 :=
  h.2 p hp

/-- The empty family is a simple incidence line arrangement. -/
@[simp]
lemma isSimple_empty : IsSimple (∅ : Set (Set X)) := by
  simp [isSimple_iff]

/-- Any singleton family `{L}` is a simple incidence line arrangement. -/
@[simp]
lemma isSimple_singleton (L : Set X) : IsSimple ({L} : Set (Set X)) := by
  simp [isSimple_iff]

/-- For a finite simple arrangement `𝒜`, every subfamily `ℬ ⊆ 𝒜` is also simple. -/
lemma IsSimple.mono {𝒜 ℬ : Set (Set X)} (h𝒜 : 𝒜.Finite) (h : IsSimple 𝒜) (hℬ : ℬ ⊆ 𝒜) :
    IsSimple ℬ := by
  refine ⟨h.1.mono hℬ, fun p hp ↦ ?_⟩
  have hle : multiplicity ℬ p ≤ multiplicity 𝒜 p :=
    Set.ncard_le_ncard (fun L ⟨hLℬ, hpL⟩ ↦ ⟨hℬ hLℬ, hpL⟩) (h𝒜.subset (Set.sep_subset _ _))
  have h2_le : 2 ≤ multiplicity ℬ p := by
    obtain ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ := hp
    have hfin : {L ∈ ℬ | p ∈ L}.Finite := (h𝒜.subset hℬ).subset (Set.sep_subset _ _)
    have h1lt : 1 < multiplicity ℬ p :=
      (Set.one_lt_ncard hfin).mpr ⟨L₁, ⟨h₁, hp₁⟩, L₂, ⟨h₂, hp₂⟩, hne⟩
    lia
  have heq2 : multiplicity 𝒜 p = 2 := h.2 p (vertices_mono hℬ hp)
  lia

end Defs

section IncidenceIdentities

variable {X : Type*}

private noncomputable def interPoint {𝒜 : Set (Set X)} (harr : IsLineArrangement 𝒜)
    {L₁ L₂ : Set X} (h₁ : L₁ ∈ 𝒜) (h₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) : X :=
  (harr L₁ h₁ L₂ h₂ hne).choose

private lemma interPoint_spec {𝒜 : Set (Set X)} (harr : IsLineArrangement 𝒜)
    {L₁ L₂ : Set X} (h₁ : L₁ ∈ 𝒜) (h₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) :
    interPoint harr h₁ h₂ hne ∈ L₁ ∧ interPoint harr h₁ h₂ hne ∈ L₂ :=
  (harr L₁ h₁ L₂ h₂ hne).choose_spec.1

private lemma interPoint_unique {𝒜 : Set (Set X)} (harr : IsLineArrangement 𝒜)
    {L₁ L₂ : Set X} (h₁ : L₁ ∈ 𝒜) (h₂ : L₂ ∈ 𝒜) (hne : L₁ ≠ L₂) {p : X}
    (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) :
    p = interPoint harr h₁ h₂ hne :=
  (harr L₁ h₁ L₂ h₂ hne).choose_spec.2 p ⟨hp₁, hp₂⟩

/-- The vertex set of any finite incidence line arrangement is finite. -/
theorem finite_vertices {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    (vertices 𝒜).Finite := by
  have heq : vertices 𝒜 = ⋃ L₁ ∈ 𝒜, ⋃ L₂ ∈ 𝒜 \ {L₁}, L₁ ∩ L₂ := by
    ext p
    simp only [mem_vertices_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_inter_iff]
    exact ⟨fun ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ ↦ ⟨L₁, h₁, L₂, ⟨h₂, hne.symm⟩, hp₁, hp₂⟩,
      fun ⟨L₁, h₁, L₂, ⟨h₂, hne⟩, hp₁, hp₂⟩ ↦ ⟨L₁, h₁, L₂, h₂, Ne.symm hne, hp₁, hp₂⟩⟩
  rw [heq]
  refine h𝒜.biUnion fun L₁ h₁ ↦ h𝒜.sdiff.biUnion fun L₂ ⟨h₂, hne⟩ ↦ ?_
  have hne' : L₁ ≠ L₂ := fun h ↦ hne h.symm
  have hinter : L₁ ∩ L₂ = {interPoint harr h₁ h₂ hne'} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hp₁, hp₂⟩ ↦ interPoint_unique harr h₁ h₂ hne' hp₁ hp₂,
      fun hp ↦ hp.symm ▸ interPoint_spec harr h₁ h₂ hne'⟩
  rw [hinter]
  exact Set.finite_singleton _

/-- For a finite family `𝒜 : Set (Set X)`, a point `p` belongs to `vertices 𝒜` if and only if
`2 ≤ multiplicity 𝒜 p`. -/
theorem mem_vertices_iff_two_le_multiplicity {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Finite) {p : X} :
    p ∈ vertices 𝒜 ↔ 2 ≤ multiplicity 𝒜 p := by
  have hfin : {L ∈ 𝒜 | p ∈ L}.Finite := h𝒜.subset (Set.sep_subset _ _)
  rw [multiplicity_def, Nat.two_le_iff, ← Nat.one_lt_iff_ne_zero_and_ne_one, Set.one_lt_ncard hfin,
    mem_vertices_iff]
  exact ⟨fun ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩ ↦ ⟨L₁, ⟨h₁, hp₁⟩, L₂, ⟨h₂, hp₂⟩, hne⟩,
    fun ⟨L₁, ⟨h₁, hp₁⟩, L₂, ⟨h₂, hp₂⟩, hne⟩ ↦ ⟨L₁, h₁, L₂, h₂, hne, hp₁, hp₂⟩⟩

/-- Partitioning the vertex set of a finite incidence line arrangement `𝒜` by point multiplicity
gives `(vertices 𝒜).ncard = ∑ k ∈ Finset.Icc 2 𝒜.ncard, pointCountOfMultiplicity 𝒜 k`. -/
theorem ncard_vertices_eq_sum_pointCountOfMultiplicity {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    (vertices 𝒜).ncard = ∑ k ∈ Finset.Icc 2 𝒜.ncard, pointCountOfMultiplicity 𝒜 k := by
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  have hI : ((Finset.Icc 2 𝒜.ncard : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  have hmaps : Set.MapsTo (multiplicity 𝒜) (vertices 𝒜) (Finset.Icc 2 𝒜.ncard : Set ℕ) := by
    intro p hp
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨(mem_vertices_iff_two_le_multiplicity h𝒜).mp hp, multiplicity_le_ncard h𝒜 p⟩
  rw [PaperLib.Set.ncard_eq_sum_ncard_fiber hV hI hmaps, Finset.finite_toSet_toFinset]
  rfl

/-- Guarded `ℕ`-difference form of the line-restricted multiplicity identity: for any line
`L₀ ∈ 𝒜` in a finite incidence line arrangement `𝒜`, summing `multiplicity 𝒜 p - 1` over all
vertices `p ∈ vertices 𝒜 ∩ L₀` equals `𝒜.ncard - 1`. -/
theorem ncard_sub_one_eq_finsum_multiplicity_sub_one {𝒜 : Set (Set X)} {L₀ : Set X}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (hL₀ : L₀ ∈ 𝒜) :
    𝒜.ncard - 1 = ∑ᶠ p ∈ vertices 𝒜 ∩ L₀, (multiplicity 𝒜 p - 1) := by
  have hS : (𝒜 \ {L₀}).Finite := h𝒜.sdiff
  have hT : (vertices 𝒜 ∩ L₀).Finite := (finite_vertices h𝒜 harr).inter_of_left L₀
  have hrel : ∀ p ∈ vertices 𝒜 ∩ L₀,
      {L ∈ 𝒜 \ {L₀} | p ∈ L}.ncard = multiplicity 𝒜 p - 1 := by
    intro p ⟨_, hpL₀⟩
    have hsep : {L ∈ 𝒜 \ {L₀} | p ∈ L} = {L ∈ 𝒜 | p ∈ L} \ {L₀} := by
      ext L
      exact ⟨fun ⟨⟨hL, hne⟩, hp⟩ ↦ ⟨⟨hL, hp⟩, hne⟩, fun ⟨⟨hL, hp⟩, hne⟩ ↦ ⟨⟨hL, hne⟩, hp⟩⟩
    have hmem₀ : L₀ ∈ {L ∈ 𝒜 | p ∈ L} := ⟨hL₀, hpL₀⟩
    rw [hsep, Set.ncard_sdiff_singleton_of_mem hmem₀, multiplicity_def]
  have hlhs : ∀ L ∈ 𝒜 \ {L₀}, {p ∈ vertices 𝒜 ∩ L₀ | p ∈ L}.ncard = 1 := by
    intro L ⟨hL, hne⟩
    have hne' : L ≠ L₀ := hne
    have heq : {p ∈ vertices 𝒜 ∩ L₀ | p ∈ L} = {interPoint harr hL hL₀ hne'} := by
      ext p
      refine ⟨fun ⟨⟨_, hpL₀⟩, hpL⟩ ↦ interPoint_unique harr hL hL₀ hne' hpL hpL₀, ?_⟩
      rintro rfl
      have hsp := interPoint_spec harr hL hL₀ hne'
      exact ⟨⟨⟨L, hL, L₀, hL₀, hne', hsp.1, hsp.2⟩, hsp.2⟩, hsp.1⟩
    rw [heq, Set.ncard_singleton]
  have hdc := PaperLib.Set.finsum_ncard_rel_eq_finsum_ncard_rel hS hT (fun L p ↦ p ∈ L)
  rw [finsum_mem_congr rfl hlhs, finsum_one, Set.ncard_sdiff_singleton_of_mem hL₀,
    finsum_mem_congr rfl hrel] at hdc
  exact hdc

/-- Subtraction-free additive form of the line-restricted multiplicity identity along a line
`L₀ ∈ 𝒜`: `𝒜.ncard + (vertices 𝒜 ∩ L₀).ncard = 1 + ∑ᶠ p ∈ vertices 𝒜 ∩ L₀, multiplicity 𝒜 p`. -/
theorem ncard_add_ncard_vertices_inter_eq {𝒜 : Set (Set X)} {L₀ : Set X}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (hL₀ : L₀ ∈ 𝒜) :
    𝒜.ncard + (vertices 𝒜 ∩ L₀).ncard = 1 + ∑ᶠ p ∈ vertices 𝒜 ∩ L₀, multiplicity 𝒜 p := by
  have hT : (vertices 𝒜 ∩ L₀).Finite := (finite_vertices h𝒜 harr).inter_of_left L₀
  have h1 : 𝒜.ncard - 1 + 1 = 𝒜.ncard :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hL₀ h𝒜))
  have hsub := ncard_sub_one_eq_finsum_multiplicity_sub_one h𝒜 harr hL₀
  rw [finsum_mem_eq_finite_toFinset_sum _ hT] at hsub ⊢
  have hcard : hT.toFinset.card = ∑ _ ∈ hT.toFinset, 1 := by simp
  have hsum : (∑ p ∈ hT.toFinset, (multiplicity 𝒜 p - 1)) + hT.toFinset.card =
      ∑ p ∈ hT.toFinset, multiplicity 𝒜 p := by
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpL₀ : p ∈ L₀ := (hT.mem_toFinset.mp hp).2
    have hmem₀ : L₀ ∈ {L ∈ 𝒜 | p ∈ L} := ⟨hL₀, hpL₀⟩
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      (Set.ncard_ne_zero_of_mem hmem₀ (h𝒜.subset (Set.sep_subset _ _))))
  rw [Set.ncard_eq_toFinset_card _ hT, ← hsum, ← hsub, ← h1]
  lia

/-- Quadratic incidence identity over vertices: for a finite incidence line arrangement `𝒜`,
`𝒜.ncard.choose 2 = ∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p).choose 2`. -/
theorem choose_two_ncard_eq_finsum_choose_two_multiplicity {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    𝒜.ncard.choose 2 = ∑ᶠ p ∈ vertices 𝒜, (multiplicity 𝒜 p).choose 2 := by
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  let P2 : Set (Set (Set X)) := {s ⊆ 𝒜 | s.ncard = 2}
  have hP2 : P2.Finite := h𝒜.powerset.subset fun _ hs ↦ hs.1
  have hrel_lhs : ∀ s ∈ P2, {p ∈ vertices 𝒜 | ∀ L ∈ s, p ∈ L}.ncard = 1 := by
    intro s ⟨hs𝒜, hscard⟩
    obtain ⟨L₁, L₂, hne, rfl⟩ := Set.ncard_eq_two.mp hscard
    have h₁ : L₁ ∈ 𝒜 := hs𝒜 (Set.mem_insert L₁ {L₂})
    have h₂ : L₂ ∈ 𝒜 := hs𝒜 (Set.mem_insert_of_mem L₁ rfl)
    have heq : {p ∈ vertices 𝒜 | ∀ L ∈ ({L₁, L₂} : Set (Set X)), p ∈ L} =
        {interPoint harr h₁ h₂ hne} := by
      ext p
      simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      refine ⟨fun ⟨_, hp₁, hp₂⟩ ↦ interPoint_unique harr h₁ h₂ hne hp₁ hp₂, ?_⟩
      rintro rfl
      have hsp := interPoint_spec harr h₁ h₂ hne
      exact ⟨⟨L₁, h₁, L₂, h₂, hne, hsp.1, hsp.2⟩, hsp.1, hsp.2⟩
    rw [heq, Set.ncard_singleton]
  have hrel_rhs :
      ∀ p ∈ vertices 𝒜, {s ∈ P2 | ∀ L ∈ s, p ∈ L}.ncard = (multiplicity 𝒜 p).choose 2 := by
    intro p _
    have hsub_p : {L ∈ 𝒜 | p ∈ L}.Finite := h𝒜.subset (Set.sep_subset _ _)
    have heq : {s ∈ P2 | ∀ L ∈ s, p ∈ L} = {s ⊆ {L ∈ 𝒜 | p ∈ L} | s.ncard = 2} := by
      ext s
      exact ⟨fun ⟨⟨hs𝒜, hc⟩, hp⟩ ↦ ⟨fun L hL ↦ ⟨hs𝒜 hL, hp L hL⟩, hc⟩,
        fun ⟨hs, hc⟩ ↦ ⟨⟨fun L hL ↦ (hs hL).1, hc⟩, fun L hL ↦ (hs hL).2⟩⟩
    rw [heq, Set.ncard_powerset_ncard hsub_p 2, multiplicity_def]
  have hdc := PaperLib.Set.finsum_ncard_rel_eq_finsum_ncard_rel hP2 hV (fun s p ↦ ∀ L ∈ s, p ∈ L)
  rw [finsum_mem_congr rfl hrel_lhs, finsum_one, Set.ncard_powerset_ncard h𝒜 2,
    finsum_mem_congr rfl hrel_rhs] at hdc
  exact hdc

/-- Stratified quadratic incidence identity: for a finite incidence line arrangement `𝒜`,
`𝒜.ncard.choose 2 = ∑ k ∈ Finset.Icc 2 𝒜.ncard, k.choose 2 * pointCountOfMultiplicity 𝒜 k`. -/
theorem choose_two_ncard_eq_sum_choose_two_mul_pointCount {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    𝒜.ncard.choose 2 =
      ∑ k ∈ Finset.Icc 2 𝒜.ncard, k.choose 2 * pointCountOfMultiplicity 𝒜 k := by
  classical
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  rw [choose_two_ncard_eq_finsum_choose_two_multiplicity h𝒜 harr,
    finsum_mem_eq_finite_toFinset_sum _ hV]
  have hmaps : ∀ p ∈ hV.toFinset, multiplicity 𝒜 p ∈ Finset.Icc 2 𝒜.ncard := by
    intro p hp
    have hpV := hV.mem_toFinset.mp hp
    exact Finset.mem_Icc.mpr
      ⟨(mem_vertices_iff_two_le_multiplicity h𝒜).mp hpV, multiplicity_le_ncard h𝒜 p⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : (verticesOfMultiplicity 𝒜 k).Finite := hV.subset (Set.sep_subset _ _)
  have hfin : {p ∈ hV.toFinset | multiplicity 𝒜 p = k} = hfib.toFinset := by
    ext p
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_verticesOfMultiplicity_iff]
  have hconst : ∑ p ∈ hfib.toFinset, (multiplicity 𝒜 p).choose 2 =
      ∑ _ ∈ hfib.toFinset, k.choose 2 :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(hfib.mem_toFinset.mp hp).2]
  rw [hfin, hconst, Finset.sum_const, smul_eq_mul, mul_comm, pointCountOfMultiplicity_def,
    Set.ncard_eq_toFinset_card _ hfib]

private lemma one_le_choose_two_of_two_le {m : ℕ} (hm : 2 ≤ m) : 1 ≤ m.choose 2 :=
  Nat.choose_pos hm

private lemma choose_two_eq_one_iff {m : ℕ} : m.choose 2 = 1 ↔ m = 2 := by
  rw [Nat.choose_eq_one_iff]
  lia

/-- Any finite incidence line arrangement `𝒜` has at most `𝒜.ncard.choose 2` vertices. -/
theorem ncard_vertices_le_choose_two {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    (vertices 𝒜).ncard ≤ 𝒜.ncard.choose 2 := by
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  rw [choose_two_ncard_eq_finsum_choose_two_multiplicity h𝒜 harr,
    finsum_mem_eq_finite_toFinset_sum _ hV, Set.ncard_eq_toFinset_card _ hV]
  simpa only [smul_eq_mul, mul_one] using
    Finset.card_nsmul_le_sum hV.toFinset _ 1 fun p hp ↦
      one_le_choose_two_of_two_le
        ((mem_vertices_iff_two_le_multiplicity h𝒜).mp (hV.mem_toFinset.mp hp))

/-- A finite incidence line arrangement `𝒜` is simple if and only if
`(vertices 𝒜).ncard = 𝒜.ncard.choose 2`. -/
theorem isSimple_iff_ncard_vertices_eq_choose_two {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) :
    IsSimple 𝒜 ↔ (vertices 𝒜).ncard = 𝒜.ncard.choose 2 := by
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  have hle : ∀ p ∈ hV.toFinset, 1 ≤ (multiplicity 𝒜 p).choose 2 := fun p hp ↦
    one_le_choose_two_of_two_le
      ((mem_vertices_iff_two_le_multiplicity h𝒜).mp (hV.mem_toFinset.mp hp))
  have hcard : (vertices 𝒜).ncard = ∑ _ ∈ hV.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hV]
  rw [isSimple_iff, and_iff_right harr,
    choose_two_ncard_eq_finsum_choose_two_multiplicity h𝒜 harr,
    finsum_mem_eq_finite_toFinset_sum _ hV, hcard, Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h p hp ↦ (choose_two_eq_one_iff.mpr (h p (hV.mem_toFinset.mp hp))).symm,
    fun h p hp ↦ choose_two_eq_one_iff.mp (h p (hV.mem_toFinset.mpr hp)).symm⟩

/-- A finite incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard` is a pencil if and only if
`(vertices 𝒜).ncard = 1`. -/
theorem isPencil_iff_ncard_vertices_eq_one {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (h2 : 2 ≤ 𝒜.ncard) :
    IsPencil 𝒜 ↔ (vertices 𝒜).ncard = 1 := by
  have h1lt : 1 < 𝒜.ncard := by lia
  obtain ⟨L₁, h₁, L₂, h₂, hne⟩ := (Set.one_lt_ncard h𝒜).mp h1lt
  let p₀ := interPoint harr h₁ h₂ hne
  have hp₀_spec := interPoint_spec harr h₁ h₂ hne
  have hp₀_mem : p₀ ∈ vertices 𝒜 := ⟨L₁, h₁, L₂, h₂, hne, hp₀_spec.1, hp₀_spec.2⟩
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · have hqp₀ : q = p₀ := interPoint_unique harr h₁ h₂ hne (hq L₁ h₁) (hq L₂ h₂)
    have hVeq : vertices 𝒜 = {p₀} := by
      ext p
      simp only [Set.mem_singleton_iff]
      refine ⟨fun ⟨M₁, hM₁, M₂, hM₂, hMne, hpM₁, hpM₂⟩ ↦ ?_, fun hp ↦ hp.symm ▸ hp₀_mem⟩
      have h1' := interPoint_unique harr hM₁ hM₂ hMne hpM₁ hpM₂
      have h2' := interPoint_unique harr hM₁ hM₂ hMne (hqp₀ ▸ hq M₁ hM₁) (hqp₀ ▸ hq M₂ hM₂)
      exact h1'.trans h2'.symm
    rw [hVeq, Set.ncard_singleton]
  · obtain ⟨q, hVeq⟩ := Set.ncard_eq_one.mp hcard
    have hp₀q : p₀ = q := Set.mem_singleton_iff.mp (hVeq ▸ hp₀_mem)
    refine ⟨p₀, fun L hL ↦ ?_⟩
    rcases eq_or_ne L L₁ with rfl | hLL₁
    · exact hp₀_spec.1
    · have hp_mem : interPoint harr hL h₁ hLL₁ ∈ vertices 𝒜 :=
        ⟨L, hL, L₁, h₁, hLL₁, (interPoint_spec harr hL h₁ hLL₁).1,
          (interPoint_spec harr hL h₁ hLL₁).2⟩
      have heq : interPoint harr hL h₁ hLL₁ = p₀ :=
        (Set.mem_singleton_iff.mp (hVeq ▸ hp_mem)).trans hp₀q.symm
      exact heq ▸ (interPoint_spec harr hL h₁ hLL₁).1

end IncidenceIdentities

section DeBruijnErdos

variable {X : Type*}

/-- Every incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard` that is not a pencil satisfies
`3 ≤ 𝒜.ncard`. -/
theorem three_le_ncard_of_not_isPencil {𝒜 : Set (Set X)}
    (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    3 ≤ 𝒜.ncard := by
  by_contra hlt
  have heq2 : 𝒜.ncard = 2 := by lia
  obtain ⟨L₁, L₂, hne, rfl⟩ := Set.ncard_eq_two.mp heq2
  have hsp := interPoint_spec harr (Set.mem_insert L₁ {L₂}) (Set.mem_insert_of_mem L₁ rfl) hne
  refine hnp ⟨interPoint harr (Set.mem_insert L₁ {L₂}) (Set.mem_insert_of_mem L₁ rfl) hne, ?_⟩
  rintro L (rfl | rfl)
  · exact hsp.1
  · exact hsp.2

/-- In a finite non-pencil incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard`, every line `L ∈ 𝒜`
contains at least two distinct vertices of `𝒜`. -/
theorem two_le_ncard_vertices_inter_of_not_isPencil {𝒜 : Set (Set X)} {L : Set X}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard)
    (hnp : ¬ IsPencil 𝒜) (hL : L ∈ 𝒜) :
    2 ≤ (vertices 𝒜 ∩ L).ncard := by
  have h1lt : 1 < 𝒜.ncard := by lia
  obtain ⟨L₁, hL₁, hne₁⟩ := Set.exists_ne_of_one_lt_ncard h1lt L
  let q := interPoint harr hL hL₁ hne₁.symm
  have hq_spec := interPoint_spec harr hL hL₁ hne₁.symm
  have hq_not_all : ¬ ∀ M ∈ 𝒜, q ∈ M := fun hall ↦ hnp ⟨q, hall⟩
  push Not at hq_not_all
  obtain ⟨L₂, hL₂, hq_not_L₂⟩ := hq_not_all
  have hne₂ : L ≠ L₂ := fun h ↦ hq_not_L₂ (h ▸ hq_spec.1)
  let q' := interPoint harr hL hL₂ hne₂
  have hq'_spec := interPoint_spec harr hL hL₂ hne₂
  have hqq' : q ≠ q' := fun h ↦ hq_not_L₂ (h ▸ hq'_spec.2)
  have hq_mem : q ∈ vertices 𝒜 ∩ L :=
    ⟨⟨L, hL, L₁, hL₁, hne₁.symm, hq_spec.1, hq_spec.2⟩, hq_spec.1⟩
  have hq'_mem : q' ∈ vertices 𝒜 ∩ L :=
    ⟨⟨L, hL, L₂, hL₂, hne₂, hq'_spec.1, hq'_spec.2⟩, hq'_spec.1⟩
  have hT : (vertices 𝒜 ∩ L).Finite := (finite_vertices h𝒜 harr).inter_of_left L
  have hsub : ({q, q'} : Set X) ⊆ vertices 𝒜 ∩ L := by
    rintro x (rfl | rfl)
    · exact hq_mem
    · exact hq'_mem
  calc 2 = ({q, q'} : Set X).ncard := (Set.ncard_pair hqq').symm
    _ ≤ (vertices 𝒜 ∩ L).ncard := Set.ncard_le_ncard hsub hT

/-- In an incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard` that is not a pencil, for every line
`L ∈ 𝒜` there exists a vertex `p ∈ vertices 𝒜` with `p ∉ L`. -/
theorem exists_mem_vertices_notMem_of_not_isPencil {𝒜 : Set (Set X)} {L : Set X}
    (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard)
    (hnp : ¬ IsPencil 𝒜) (hL : L ∈ 𝒜) :
    ∃ p ∈ vertices 𝒜, p ∉ L := by
  have h1lt : 1 < 𝒜.ncard := by lia
  obtain ⟨L₁, hL₁, hne₁⟩ := Set.exists_ne_of_one_lt_ncard h1lt L
  let q := interPoint harr hL hL₁ hne₁.symm
  have hq_spec := interPoint_spec harr hL hL₁ hne₁.symm
  have hq_not_all : ¬ ∀ M ∈ 𝒜, q ∈ M := fun hall ↦ hnp ⟨q, hall⟩
  push Not at hq_not_all
  obtain ⟨L₂, hL₂, hq_not_L₂⟩ := hq_not_all
  have hne₁₂ : L₁ ≠ L₂ := fun h ↦ hq_not_L₂ (h ▸ hq_spec.2)
  let r := interPoint harr hL₁ hL₂ hne₁₂
  have hr_spec := interPoint_spec harr hL₁ hL₂ hne₁₂
  refine ⟨r, ⟨L₁, hL₁, L₂, hL₂, hne₁₂, hr_spec.1, hr_spec.2⟩, fun hrL ↦ ?_⟩
  have hrq : r = q := interPoint_unique harr hL hL₁ hne₁.symm hrL hr_spec.1
  exact hq_not_L₂ (hrq ▸ hr_spec.2)

/-- In a finite family `𝒜 : Set (Set X)` that is not a pencil, every point `p : X` satisfies
`multiplicity 𝒜 p + 1 ≤ 𝒜.ncard`. -/
theorem multiplicity_add_one_le_ncard_of_not_isPencil {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (hnp : ¬ IsPencil 𝒜) (p : X) :
    multiplicity 𝒜 p + 1 ≤ 𝒜.ncard := by
  have hp_not_all : ¬ ∀ L ∈ 𝒜, p ∈ L := fun hall ↦ hnp ⟨p, hall⟩
  push Not at hp_not_all
  obtain ⟨L₀, hL₀, hpL₀⟩ := hp_not_all
  have hsub : {L ∈ 𝒜 | p ∈ L} ⊆ 𝒜 \ {L₀} := fun L ⟨hL, hpL⟩ ↦
    ⟨hL, fun h ↦ hpL₀ (h ▸ hpL)⟩
  have hle : multiplicity 𝒜 p ≤ (𝒜 \ {L₀}).ncard := Set.ncard_le_ncard hsub h𝒜.sdiff
  have hsdiff : (𝒜 \ {L₀}).ncard + 1 = 𝒜.ncard := Set.ncard_sdiff_singleton_add_one hL₀ h𝒜
  lia

/-- In a finite family `𝒜 : Set (Set X)` that is not a pencil, no vertex has multiplicity equal to
`𝒜.ncard`, i.e. `pointCountOfMultiplicity 𝒜 𝒜.ncard = 0`. -/
theorem pointCountOfMultiplicity_ncard_eq_zero_of_not_isPencil {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (hnp : ¬ IsPencil 𝒜) :
    pointCountOfMultiplicity 𝒜 𝒜.ncard = 0 := by
  have hemp : verticesOfMultiplicity 𝒜 𝒜.ncard = ∅ := by
    ext p
    simp only [mem_verticesOfMultiplicity_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hmul
    have hlt := multiplicity_add_one_le_ncard_of_not_isPencil h𝒜 hnp p
    lia
  rw [pointCountOfMultiplicity_def, hemp, Set.ncard_empty]

private abbrev VertElem (𝒜 : Set (Set X)) := ↥(vertices 𝒜)

private abbrev LineElem (𝒜 : Set (Set X)) := ↥𝒜

private local instance instMembershipVertLine (𝒜 : Set (Set X)) :
    Membership (VertElem 𝒜) (LineElem 𝒜) :=
  ⟨fun L p ↦ p.val ∈ L.val⟩

@[instance_reducible]
private noncomputable def hasPointsOfNotIsPencil {𝒜 : Set (Set X)}
    (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    Configuration.HasPoints (VertElem 𝒜) (LineElem 𝒜) where
  exists_point L := by
    obtain ⟨p, hpV, hpL⟩ := exists_mem_vertices_notMem_of_not_isPencil harr hcard hnp L.property
    exact ⟨⟨p, hpV⟩, hpL⟩
  exists_line p := by
    have hp_not_all : ¬ ∀ L ∈ 𝒜, p.val ∈ L := fun hall ↦ hnp ⟨p.val, hall⟩
    push Not at hp_not_all
    obtain ⟨L, hL, hpL⟩ := hp_not_all
    exact ⟨⟨L, hL⟩, hpL⟩
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hl : l₁ = l₂
    · exact Or.inr hl
    · have hne : l₁.val ≠ l₂.val := fun h ↦ hl (Subtype.ext h)
      have heq₁ := interPoint_unique harr l₁.property l₂.property hne h₁₁ h₁₂
      have heq₂ := interPoint_unique harr l₁.property l₂.property hne h₂₁ h₂₂
      exact Or.inl (Subtype.ext (heq₁.trans heq₂.symm))
  mkPoint {l₁ l₂} hl := by
    have hne : l₁.val ≠ l₂.val := fun h ↦ hl (Subtype.ext h)
    exact ⟨interPoint harr l₁.property l₂.property hne,
      ⟨l₁.val, l₁.property, l₂.val, l₂.property, hne,
        (interPoint_spec harr l₁.property l₂.property hne).1,
        (interPoint_spec harr l₁.property l₂.property hne).2⟩⟩
  mkPoint_ax {l₁ l₂} hl := by
    have hne : l₁.val ≠ l₂.val := fun h ↦ hl (Subtype.ext h)
    exact interPoint_spec harr l₁.property l₂.property hne

/-- Dual De Bruijn–Erdős theorem: every finite incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard`
that is not a pencil satisfies `𝒜.ncard ≤ (vertices 𝒜).ncard`. -/
theorem ncard_le_ncard_vertices_of_not_isPencil {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    𝒜.ncard ≤ (vertices 𝒜).ncard := by
  classical
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  let _ : Fintype (VertElem 𝒜) := hV.fintype
  let _ : Fintype (LineElem 𝒜) := h𝒜.fintype
  let _ : Configuration.HasPoints (VertElem 𝒜) (LineElem 𝒜) :=
    hasPointsOfNotIsPencil harr hcard hnp
  have hle := Configuration.HasPoints.card_le (VertElem 𝒜) (LineElem 𝒜)
  rwa [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at hle

/-- Equality characterization in the dual De Bruijn–Erdős theorem: for a finite non-pencil
incidence line arrangement `𝒜` with `2 ≤ 𝒜.ncard`, `(vertices 𝒜).ncard = 𝒜.ncard` holds if and
only if every pair of distinct vertices `p₁ ≠ p₂` of `𝒜` lies on a common line `L ∈ 𝒜`. -/
theorem ncard_vertices_eq_ncard_iff_forall_exists_mem_of_not_isPencil {𝒜 : Set (Set X)}
    (h𝒜 : 𝒜.Finite) (harr : IsLineArrangement 𝒜) (hcard : 2 ≤ 𝒜.ncard) (hnp : ¬ IsPencil 𝒜) :
    (vertices 𝒜).ncard = 𝒜.ncard ↔
      ∀ p₁ ∈ vertices 𝒜, ∀ p₂ ∈ vertices 𝒜, p₁ ≠ p₂ → ∃ L ∈ 𝒜, p₁ ∈ L ∧ p₂ ∈ L := by
  classical
  have hV : (vertices 𝒜).Finite := finite_vertices h𝒜 harr
  let _ : Fintype (VertElem 𝒜) := hV.fintype
  let _ : Fintype (LineElem 𝒜) := h𝒜.fintype
  let hpInst : Configuration.HasPoints (VertElem 𝒜) (LineElem 𝒜) :=
    hasPointsOfNotIsPencil harr hcard hnp
  refine ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩
  · have hfeq : Fintype.card (VertElem 𝒜) = Fintype.card (LineElem 𝒜) := by
      rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, heq]
    let hlInst : Configuration.HasLines (VertElem 𝒜) (LineElem 𝒜) :=
      Configuration.HasPoints.hasLines hfeq
    intro p₁ hp₁ p₂ hp₂ hpne
    have hsub_ne : (⟨p₁, hp₁⟩ : VertElem 𝒜) ≠ ⟨p₂, hp₂⟩ := fun h ↦ hpne (Subtype.ext_iff.mp h)
    let L := hlInst.mkLine hsub_ne
    exact ⟨L.val, L.property, hlInst.mkLine_ax hsub_ne⟩
  · let _ : Configuration.HasLines (VertElem 𝒜) (LineElem 𝒜) :=
      { hpInst.toNondegenerate with
        mkLine := fun {p₁ p₂} hpne ↦
          let hex := hall p₁.val p₁.property p₂.val p₂.property (fun h ↦ hpne (Subtype.ext h))
          ⟨hex.choose, hex.choose_spec.1⟩
        mkLine_ax := fun {p₁ p₂} hpne ↦
          (hall p₁.val p₁.property p₂.val p₂.property (fun h ↦
            hpne (Subtype.ext h))).choose_spec.2 }
    have hle₁ : (vertices 𝒜).ncard ≤ 𝒜.ncard := by
      have h := Configuration.HasLines.card_le (VertElem 𝒜) (LineElem 𝒜)
      rwa [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at h
    exact le_antisymm hle₁ (ncard_le_ncard_vertices_of_not_isPencil h𝒜 harr hcard hnp)

end DeBruijnErdos

section IntWitnesses

private lemma set_int_ne {s t : Set ℤ} (x : ℤ) (hxs : x ∈ s) (hxt : x ∉ t) : s ≠ t :=
  fun h ↦ hxt (h ▸ hxs)

private lemma existsUnique_mem_pair_int {a b c : ℤ} (hbc : b ≠ c) :
    ∃! x : ℤ, x ∈ ({a, b} : Set ℤ) ∧ x ∈ ({a, c} : Set ℤ) := by
  refine ⟨a, ⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩
  rintro x ⟨hx | rfl, hy | rfl⟩
  all_goals first | exact hx | exact hy | exact (hbc rfl).elim

private lemma isLineArrangement_triple {L₁ L₂ L₃ : Set ℤ}
    (h12 : ∃! x, x ∈ L₁ ∧ x ∈ L₂) (h13 : ∃! x, x ∈ L₁ ∧ x ∈ L₃)
    (h23 : ∃! x, x ∈ L₂ ∧ x ∈ L₃) : IsLineArrangement {L₁, L₂, L₃} := by
  have sym {A B : Set ℤ} (h : ∃! x, x ∈ A ∧ x ∈ B) : ∃! x, x ∈ B ∧ x ∈ A := by
    simpa only [and_comm] using h
  rintro M₁ hM₁ M₂ hM₂ hne
  rcases hM₁ with rfl | rfl | rfl <;> rcases hM₂ with rfl | rfl | rfl
  all_goals first | exact (hne rfl).elim | exact h12 | exact h13 | exact h23 |
    exact sym h12 | exact sym h13 | exact sym h23

/-- On `ℤ`, the three two-point subsets `{{0, 1}, {1, 2}, {0, 2}}` form a finite simple non-pencil
incidence line arrangement (`IsSimple 𝒜 ∧ ¬ IsPencil 𝒜`) with `𝒜.ncard = 3` and
`(vertices 𝒜).ncard = 3`. -/
theorem exists_int_isSimple_not_isPencil :
    ∃ 𝒜 : Set (Set ℤ),
      𝒜.Finite ∧ IsLineArrangement 𝒜 ∧ IsSimple 𝒜 ∧ ¬ IsPencil 𝒜 ∧
        𝒜.ncard = 3 ∧ (vertices 𝒜).ncard = 3 := by
  let L₁ : Set ℤ := {0, 1}
  let L₂ : Set ℤ := {1, 2}
  let L₃ : Set ℤ := {0, 2}
  have h12 : L₁ ≠ L₂ := set_int_ne 0 (by simp [L₁]) (by simp [L₂])
  have h13 : L₁ ≠ L₃ := set_int_ne 1 (by simp [L₁]) (by simp [L₃])
  have h23 : L₂ ≠ L₃ := set_int_ne 1 (by simp [L₂]) (by simp [L₃])
  let 𝒜 : Set (Set ℤ) := {L₁, L₂, L₃}
  have hfin : 𝒜.Finite := ((Set.finite_singleton L₃).insert L₂).insert L₁
  have hcard : 𝒜.ncard = 3 := Set.ncard_eq_three.mpr ⟨L₁, L₂, L₃, h12, h13, h23, rfl⟩
  have harr : IsLineArrangement 𝒜 := isLineArrangement_triple
    (by rw [show L₁ = {1, 0} from Set.pair_comm 0 1]; exact existsUnique_mem_pair_int (by decide))
    (existsUnique_mem_pair_int (by decide))
    (by rw [show L₂ = {2, 1} from Set.pair_comm 1 2, show L₃ = {2, 0} from Set.pair_comm 0 2]
        exact existsUnique_mem_pair_int (by decide))
  have hsub : ({0, 1, 2} : Set ℤ) ⊆ vertices 𝒜 := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨L₁, Or.inl rfl, L₃, Or.inr (Or.inr rfl), h13, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨L₁, Or.inl rfl, L₂, Or.inr (Or.inl rfl), h12, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨L₂, Or.inr (Or.inl rfl), L₃, Or.inr (Or.inr rfl), h23, Or.inr rfl, Or.inr rfl⟩
  have h3c : ({0, 1, 2} : Set ℤ).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  have hvcard : (vertices 𝒜).ncard = 3 := le_antisymm
    (by simpa [hcard] using ncard_vertices_le_choose_two hfin harr)
    (h3c ▸ Set.ncard_le_ncard hsub (finite_vertices hfin harr))
  have hsimple : IsSimple 𝒜 :=
    (isSimple_iff_ncard_vertices_eq_choose_two hfin harr).mpr (by rw [hvcard, hcard]; rfl)
  have hnp : ¬ IsPencil 𝒜 := by
    rw [isPencil_iff_ncard_vertices_eq_one hfin harr (by lia), hvcard]; decide
  exact ⟨𝒜, hfin, harr, hsimple, hnp, hcard, hvcard⟩

/-- On `ℤ`, the three two-point subsets `{{0, 1}, {0, 2}, {0, 3}}` sharing `0` form a finite
concurrent pencil (`IsLineArrangement 𝒜 ∧ IsPencil 𝒜 ∧ ¬ IsSimple 𝒜`) with `𝒜.ncard = 3` and
`(vertices 𝒜).ncard = 1`. -/
theorem exists_int_isPencil :
    ∃ 𝒜 : Set (Set ℤ),
      𝒜.Finite ∧ IsLineArrangement 𝒜 ∧ IsPencil 𝒜 ∧ ¬ IsSimple 𝒜 ∧
        𝒜.ncard = 3 ∧ (vertices 𝒜).ncard = 1 := by
  let L₁ : Set ℤ := {0, 1}
  let L₂ : Set ℤ := {0, 2}
  let L₃ : Set ℤ := {0, 3}
  have h12 : L₁ ≠ L₂ := set_int_ne 1 (by simp [L₁]) (by simp [L₂])
  have h13 : L₁ ≠ L₃ := set_int_ne 1 (by simp [L₁]) (by simp [L₃])
  have h23 : L₂ ≠ L₃ := set_int_ne 2 (by simp [L₂]) (by simp [L₃])
  let 𝒜 : Set (Set ℤ) := {L₁, L₂, L₃}
  have hfin : 𝒜.Finite := ((Set.finite_singleton L₃).insert L₂).insert L₁
  have hcard : 𝒜.ncard = 3 := Set.ncard_eq_three.mpr ⟨L₁, L₂, L₃, h12, h13, h23, rfl⟩
  have harr : IsLineArrangement 𝒜 := isLineArrangement_triple
    (existsUnique_mem_pair_int (by decide))
    (existsUnique_mem_pair_int (by decide))
    (existsUnique_mem_pair_int (by decide))
  have hpencil : IsPencil 𝒜 := ⟨0, by rintro M (rfl | rfl | rfl) <;> exact Or.inl rfl⟩
  have hvcard : (vertices 𝒜).ncard = 1 :=
    (isPencil_iff_ncard_vertices_eq_one hfin harr (by lia)).mp hpencil
  have hnsimple : ¬ IsSimple 𝒜 := by
    rw [isSimple_iff_ncard_vertices_eq_choose_two hfin harr, hvcard, hcard]; decide
  exact ⟨𝒜, hfin, harr, hpencil, hnsimple, hcard, hvcard⟩

/-- On `ℤ`, there exists a finite `2`-element subset family that is not an incidence line
arrangement (`¬ IsLineArrangement 𝒜`). -/
theorem exists_int_not_isLineArrangement :
    ∃ 𝒜 : Set (Set ℤ), 𝒜.Finite ∧ 𝒜.ncard = 2 ∧ ¬ IsLineArrangement 𝒜 := by
  have hne : (∅ : Set ℤ) ≠ Set.univ := Set.empty_ne_univ
  refine ⟨{∅, Set.univ}, (Set.finite_singleton Set.univ).insert ∅, Set.ncard_pair hne, ?_⟩
  intro harr
  obtain ⟨_, hp, -⟩ := harr ∅ (Set.mem_insert _ _) Set.univ (Set.mem_insert_of_mem _ rfl) hne
  exact hp.1

end IntWitnesses

end LineArrangement

end
