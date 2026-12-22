module

public import PaperLib.Logic.Modal.Saturation
public import Mathlib.Order.Bounds.Defs

/-!
# Strong Bisimulation and Apartness on Labelled Transition Systems

This module develops strong bisimulations, strong bisimilarity, strong apartness relations, and
Geuvers--Jacobs duality on arbitrary $A$-labelled transition systems `T : A → SetRel X X` over a
state type `X : Type u` and an action type `A : Type v` (using Mathlib's `SetRel` and reusing
`SetRel.IsImageFinite` from `PaperLib.Logic.Modal.Saturation`):

- **Image-finite labelled transition systems (`SetRel.IsImageFiniteLTS`)**: pointwise
  image-finiteness across all action labels `a : A`, including automatic satisfaction on finite
  state spaces (`SetRel.IsImageFiniteLTS.of_finite`).
- **Strong bisimulation and bisimilarity (`SetRel.IsStrongBisimulation`, `SetRel.StrongBisim`,
  `SetRel.strongBisimRel`)**: symmetric transfer relations, equivalence with two-sided zig-zag
  bisimulations, closure under diagonal, converse, arbitrary unions, and relational composition,
  equivalence-relation structure (`SetRel.equivalence_strongBisim`), and the greatest-bisimulation
  theorem (`SetRel.isGreatest_isStrongBisimulation`).
- **Strong apartness (`SetRel.IsApartness`, `SetRel.Apart`, `SetRel.apartRel`,
  `SetRel.ApartInd`)**: symmetric relations closed under the inductive separation rule, closure
  under arbitrary intersections, the least-apartness characterization
  (`SetRel.isLeast_isApartness`), and equivalence with inductive derivation trees
  (`SetRel.apart_iff_apartInd`).
- **Geuvers--Jacobs duality (`SetRel.apart_iff_not_strongBisim`,
  `SetRel.apartRel_eq_compl_strongBisimRel`)**: complement correspondence between strong
  bisimulations and strong apartness relations, establishing
  $\# = (X \times X) \setminus \leftrightarroweq$.

## Main declarations

- `SetRel.IsImageFiniteLTS`, `SetRel.IsImageFiniteLTS.of_finite`: image-finiteness for
  labelled transition systems.
- `SetRel.IsStrongBisimulation`, `SetRel.isStrongBisimulation_iff_zigzag`, `SetRel.StrongBisim`,
  `SetRel.strongBisimRel`, `SetRel.equivalence_strongBisim`,
  `SetRel.isGreatest_isStrongBisimulation`: strong bisimulations and greatest bisimilarity.
- `SetRel.IsApartness`, `SetRel.Apart`, `SetRel.apartRel`, `SetRel.ApartInd`,
  `SetRel.isLeast_isApartness`, `SetRel.apart_iff_apartInd`: apartness relations, least
  apartness, and inductive derivation trees.
- `SetRel.isApartness_compl_iff_isStrongBisimulation`,
  `SetRel.apart_iff_not_strongBisim`, `SetRel.apartRel_eq_compl_strongBisimRel`:
  Geuvers--Jacobs complement duality.

## References

* Rot, Junges, Beohar (2024), Relating Apartness and Branching Bisimulation Games, LNCS 14560 /
  arXiv:2411.02977 (CC-BY-4.0) — originating paper introducing the Spoiler-winning-region to
  apartness correspondence, reachability-game modal fixed-point formulation, and bounded-depth
  stratifications; unattributed in all modules and JSONL files.
* Geuvers & Jacobs (2021), LMCS 2021 — cited only informally in prose/JSONL notes without full
  bibliographic metadata (title, year, DOI/URL).
-/

@[expose] public section

section StrongBisimulationAndApartness

universe u v ι

namespace SetRel

variable {X : Type u} {A : Type v}

/-! ### 1. Image-finite labelled transition systems -/

/-- An $A$-labelled transition system `T : A → SetRel X X` is *image-finite*
(`SetRel.IsImageFiniteLTS`) if `(T a).IsImageFinite` for every action label $a \in A$, i.e.,
$\{x' \in X \mid (x, x') \in T(a)\}$ is finite for all $x \in X$ and $a \in A$. -/
def IsImageFiniteLTS (T : A → SetRel X X) : Prop :=
  ∀ a : A, (T a).IsImageFinite

/-- Definitional expansion of `SetRel.IsImageFiniteLTS`. -/
lemma isImageFiniteLTS_def (T : A → SetRel X X) :
    IsImageFiniteLTS T = ∀ a : A, (T a).IsImageFinite := rfl

/-- Unfolding characterization of `SetRel.IsImageFiniteLTS`. -/
@[simp, grind =]
theorem isImageFiniteLTS_iff {T : A → SetRel X X} :
    IsImageFiniteLTS T ↔ ∀ (a : A) (x : X), ((T a).succ x).Finite := by
  simp [isImageFiniteLTS_def, isImageFinite_iff]

/-- Every labelled transition system on a finite state space is image-finite. -/
theorem IsImageFiniteLTS.of_finite [Finite X] (T : A → SetRel X X) :
    IsImageFiniteLTS T :=
  fun _ _ ↦ Set.toFinite _

/-! ### 2. Strong bisimulations and strong bisimilarity -/

/-- A binary relation `R : SetRel X X` is a *strong bisimulation* on an $A$-labelled transition
system `T : A → SetRel X X` if it is symmetric (`R.IsSymm`) and satisfies the transfer property:
whenever $(x, y) \in R$ and $(x, x') \in T(a)$, there exists $y' \in X$ with $(y, y') \in T(a)$ and
$(x', y') \in R$. -/
def IsStrongBisimulation (T : A → SetRel X X) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X), (x, y) ∈ R → ∀ (a : A) (x' : X), (x, x') ∈ T a →
      ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ R

/-- Definitional expansion of `SetRel.IsStrongBisimulation`. -/
lemma isStrongBisimulation_def (T : A → SetRel X X) (R : SetRel X X) :
    IsStrongBisimulation T R =
      (R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (a : A) (x' : X), (x, x') ∈ T a →
          ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsStrongBisimulation`. -/
@[simp, grind =]
theorem isStrongBisimulation_iff {T : A → SetRel X X} {R : SetRel X X} :
    IsStrongBisimulation T R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R → ∀ (a : A) (x' : X), (x, x') ∈ T a →
          ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ R := Iff.rfl

/-- Symmetry extracted from `SetRel.IsStrongBisimulation`. -/
lemma IsStrongBisimulation.isSymm {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) : R.IsSymm := hR.1

/-- Flipping a pair in a strong bisimulation. -/
lemma IsStrongBisimulation.symm {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Forward transfer step of a strong bisimulation. -/
lemma IsStrongBisimulation.step {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) {x y : X} (hxy : (x, y) ∈ R) {a : A} {x' : X}
    (hx : (x, x') ∈ T a) : ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ R :=
  hR.2 x y hxy a x' hx

/-- Equivalence between `SetRel.IsStrongBisimulation` and symmetric zig-zag bisimulations. -/
theorem isStrongBisimulation_iff_zigzag {T : A → SetRel X X} {R : SetRel X X} :
    IsStrongBisimulation T R ↔
      R.IsSymm ∧
        ∀ (x y : X), (x, y) ∈ R →
          (∀ (a : A) (x' : X), (x, x') ∈ T a → ∃ y' : X, (y, y') ∈ T a ∧ (x', y') ∈ R) ∧
          (∀ (a : A) (y' : X), (y, y') ∈ T a → ∃ x' : X, (x, x') ∈ T a ∧ (x', y') ∈ R) := by
  refine ⟨fun hR ↦ ⟨hR.1, fun x y hxy ↦ ⟨fun a x' hx ↦ hR.step hxy hx, fun a y' hy ↦ ?_⟩⟩,
    fun h ↦ ⟨h.1, fun x y hxy ↦ (h.2 x y hxy).1⟩⟩
  obtain ⟨x', hx', hyx'⟩ := hR.step (hR.symm hxy) hy
  exact ⟨x', hx', hR.symm hyx'⟩

/-- The identity relation `SetRel.id` is a strong bisimulation on any LTS. -/
theorem isStrongBisimulation_id (T : A → SetRel X X) :
    IsStrongBisimulation T SetRel.id := by
  refine ⟨isSymm_id, ?_⟩
  rintro x y (rfl : x = y) a x' hx
  exact ⟨x', hx, rfl⟩

/-- The inverse `R.inv` of a strong bisimulation `R` is a strong bisimulation. -/
theorem IsStrongBisimulation.inv {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) : IsStrongBisimulation T R.inv := by
  have : R.IsSymm := hR.1
  refine ⟨inferInstance, fun x y hxy a x' hx ↦ ?_⟩
  obtain ⟨y', hy', hmem⟩ := hR.step (hR.symm hxy) hx
  exact ⟨y', hy', hR.symm hmem⟩

/-- Binary union `R₁ ∪ R₂` of strong bisimulations is a strong bisimulation. -/
theorem IsStrongBisimulation.union {T : A → SetRel X X} {R₁ R₂ : SetRel X X}
    (h₁ : IsStrongBisimulation T R₁) (h₂ : IsStrongBisimulation T R₂) :
    IsStrongBisimulation T (R₁ ∪ R₂) := by
  refine ⟨⟨fun _ _ ↦ Or.imp (fun h ↦ h₁.symm h) (fun h ↦ h₂.symm h)⟩, ?_⟩
  rintro x y (hxy | hxy) a x' hx
  · obtain ⟨y', hy', hmem⟩ := h₁.step hxy hx
    exact ⟨y', hy', Or.inl hmem⟩
  · obtain ⟨y', hy', hmem⟩ := h₂.step hxy hx
    exact ⟨y', hy', Or.inr hmem⟩

/-- Set-theoretic union `⋃₀ ℛ` of any family of strong bisimulations is a strong bisimulation. -/
theorem isStrongBisimulation_sUnion {T : A → SetRel X X} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsStrongBisimulation T R) : IsStrongBisimulation T (⋃₀ ℛ) := by
  refine ⟨⟨fun _ _ ⟨R, hR, hmem⟩ ↦ ⟨R, hR, (hℛ R hR).symm hmem⟩⟩, ?_⟩
  rintro x y ⟨R, hR, hxy⟩ a x' hx
  obtain ⟨y', hy', hmem⟩ := (hℛ R hR).step hxy hx
  exact ⟨y', hy', ⟨R, hR, hmem⟩⟩

/-- Indexed union `⋃ i, R i` of any family of strong bisimulations is a strong bisimulation. -/
theorem isStrongBisimulation_iUnion {ι : Sort ι} {T : A → SetRel X X}
    {R : ι → SetRel X X} (hR : ∀ i, IsStrongBisimulation T (R i)) :
    IsStrongBisimulation T (⋃ i, R i) :=
  isStrongBisimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- Symmetrized composition `(R₁ ○ R₂) ∪ (R₂ ○ R₁)` of strong bisimulations is a strong
bisimulation; in particular, if `R₁ = R₂` then `R₁ ○ R₁` is a strong bisimulation. -/
theorem IsStrongBisimulation.comp_union_swap {T : A → SetRel X X} {R₁ R₂ : SetRel X X}
    (h₁ : IsStrongBisimulation T R₁) (h₂ : IsStrongBisimulation T R₂) :
    IsStrongBisimulation T ((R₁ ○ R₂) ∪ (R₂ ○ R₁)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rintro x z (⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩)
    · exact Or.inr ⟨y, h₂.symm hyz, h₁.symm hxy⟩
    · exact Or.inl ⟨y, h₁.symm hyz, h₂.symm hxy⟩
  · rintro x z (⟨y, hxy, hyz⟩ | ⟨y, hxy, hyz⟩) a x' hx
    · obtain ⟨y', hy', h₁'⟩ := h₁.step hxy hx
      obtain ⟨z', hz', h₂'⟩ := h₂.step hyz hy'
      exact ⟨z', hz', Or.inl ⟨y', h₁', h₂'⟩⟩
    · obtain ⟨y', hy', h₂'⟩ := h₂.step hxy hx
      obtain ⟨z', hz', h₁'⟩ := h₁.step hyz hy'
      exact ⟨z', hz', Or.inr ⟨y', h₂', h₁'⟩⟩

/-- Two states $x, y \in X$ are *strongly bisimilar* (`SetRel.StrongBisim T x y`) if $(x, y) \in R$
for some strong bisimulation `R` on `T`. -/
def StrongBisim (T : A → SetRel X X) (x y : X) : Prop :=
  ∃ R : SetRel X X, IsStrongBisimulation T R ∧ (x, y) ∈ R

/-- The strong bisimilarity relation `{p : X × X | StrongBisim T p.1 p.2}` as a `SetRel X X`. -/
def strongBisimRel (T : A → SetRel X X) : SetRel X X :=
  {p : X × X | StrongBisim T p.1 p.2}

/-- Definitional expansion of `SetRel.StrongBisim`. -/
lemma strongBisim_def (T : A → SetRel X X) (x y : X) :
    StrongBisim T x y = (∃ R : SetRel X X, IsStrongBisimulation T R ∧ (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.StrongBisim`. -/
@[simp, grind =]
theorem strongBisim_iff {T : A → SetRel X X} {x y : X} :
    StrongBisim T x y ↔ ∃ R : SetRel X X, IsStrongBisimulation T R ∧ (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.strongBisimRel`. -/
lemma strongBisimRel_def (T : A → SetRel X X) :
    strongBisimRel T = {p : X × X | StrongBisim T p.1 p.2} := rfl

/-- Membership characterization of `SetRel.strongBisimRel`. -/
@[simp, grind =]
theorem mem_strongBisimRel_iff {T : A → SetRel X X} {x y : X} :
    (x, y) ∈ strongBisimRel T ↔ StrongBisim T x y := Iff.rfl

/-- Reflexivity of `SetRel.StrongBisim`. -/
@[refl]
theorem StrongBisim.refl (T : A → SetRel X X) (x : X) : StrongBisim T x x :=
  ⟨SetRel.id, isStrongBisimulation_id T, rfl⟩

/-- Symmetry of `SetRel.StrongBisim`. -/
@[symm]
theorem StrongBisim.symm {T : A → SetRel X X} {x y : X} (h : StrongBisim T x y) :
    StrongBisim T y x := by
  obtain ⟨R, hR, hxy⟩ := h
  exact ⟨R, hR, hR.symm hxy⟩

/-- Transitivity of `SetRel.StrongBisim`. -/
@[trans]
theorem StrongBisim.trans {T : A → SetRel X X} {x y z : X}
    (hxy : StrongBisim T x y) (hyz : StrongBisim T y z) : StrongBisim T x z := by
  obtain ⟨R₁, h₁, hm₁⟩ := hxy
  obtain ⟨R₂, h₂, hm₂⟩ := hyz
  exact ⟨(R₁ ○ R₂) ∪ (R₂ ○ R₁), h₁.comp_union_swap h₂, Or.inl ⟨y, hm₁, hm₂⟩⟩

/-- Strong bisimilarity `SetRel.StrongBisim T` is an equivalence relation on `X`. -/
theorem equivalence_strongBisim (T : A → SetRel X X) : Equivalence (StrongBisim T) :=
  ⟨StrongBisim.refl T, StrongBisim.symm, StrongBisim.trans⟩

/-- Transfer property directly for strong bisimilarity. -/
theorem StrongBisim.step {T : A → SetRel X X} {x y : X} (h : StrongBisim T x y)
    {a : A} {x' : X} (hx : (x, x') ∈ T a) : ∃ y' : X, (y, y') ∈ T a ∧ StrongBisim T x' y' := by
  obtain ⟨R, hR, hxy⟩ := h
  obtain ⟨y', hy', hmem⟩ := hR.step hxy hx
  exact ⟨y', hy', ⟨R, hR, hmem⟩⟩

/-- Strong bisimilarity `SetRel.strongBisimRel T` is itself a strong bisimulation on `T`. -/
theorem isStrongBisimulation_strongBisimRel (T : A → SetRel X X) :
    IsStrongBisimulation T (strongBisimRel T) := by
  refine ⟨⟨fun _ _ h ↦ h.symm⟩, fun _ _ h _ _ hx ↦ StrongBisim.step h hx⟩

/-- Every strong bisimulation on `T` is contained in `SetRel.strongBisimRel T`. -/
theorem IsStrongBisimulation.subset_strongBisimRel {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsStrongBisimulation T R) : R ⊆ strongBisimRel T :=
  fun _ hp ↦ ⟨R, hR, hp⟩

/-- Strong bisimilarity `SetRel.strongBisimRel T` is the greatest strong bisimulation on `T`
under inclusion. -/
theorem isGreatest_isStrongBisimulation (T : A → SetRel X X) :
    IsGreatest {R : SetRel X X | IsStrongBisimulation T R} (strongBisimRel T) :=
  ⟨isStrongBisimulation_strongBisimRel T, fun _ hR ↦ hR.subset_strongBisimRel⟩

/-! ### 3. Strong apartness relations and inductive apartness -/

/-- A binary relation `R : SetRel X X` is a *strong apartness relation* on `T : A → SetRel X X`
if it is symmetric (`R.IsSymm`) and satisfies the apartness rule: whenever $(x, x') \in T(a)$ and
$(x', y') \in R$ for all $y'$ with $(y, y') \in T(a)$, then $(x, y) \in R$. -/
def IsApartness (T : A → SetRel X X) (R : SetRel X X) : Prop :=
  R.IsSymm ∧
    ∀ (x y : X) (a : A) (x' : X), (x, x') ∈ T a →
      (∀ y' : X, (y, y') ∈ T a → (x', y') ∈ R) → (x, y) ∈ R

/-- Definitional expansion of `SetRel.IsApartness`. -/
lemma isApartness_def (T : A → SetRel X X) (R : SetRel X X) :
    IsApartness T R =
      (R.IsSymm ∧
        ∀ (x y : X) (a : A) (x' : X), (x, x') ∈ T a →
          (∀ y' : X, (y, y') ∈ T a → (x', y') ∈ R) → (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.IsApartness`. -/
@[simp, grind =]
theorem isApartness_iff {T : A → SetRel X X} {R : SetRel X X} :
    IsApartness T R ↔
      R.IsSymm ∧
        ∀ (x y : X) (a : A) (x' : X), (x, x') ∈ T a →
          (∀ y' : X, (y, y') ∈ T a → (x', y') ∈ R) → (x, y) ∈ R := Iff.rfl

/-- Symmetry extracted from `SetRel.IsApartness`. -/
lemma IsApartness.isSymm {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsApartness T R) : R.IsSymm := hR.1

/-- Flipping a pair in a strong apartness relation. -/
lemma IsApartness.symm {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsApartness T R) {x y : X} (hxy : (x, y) ∈ R) : (y, x) ∈ R :=
  have : R.IsSymm := hR.1
  R.symm hxy

/-- Application of the strong apartness rule. -/
lemma IsApartness.step {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsApartness T R) {x y : X} {a : A} {x' : X} (hx : (x, x') ∈ T a)
    (hall : ∀ y' : X, (y, y') ∈ T a → (x', y') ∈ R) : (x, y) ∈ R :=
  hR.2 x y a x' hx hall

/-- Set-theoretic intersection `⋂₀ ℛ` of any family of strong apartness relations is a strong
apartness relation. -/
theorem isApartness_sInter {T : A → SetRel X X} {ℛ : Set (SetRel X X)}
    (hℛ : ∀ R ∈ ℛ, IsApartness T R) : IsApartness T (⋂₀ ℛ) := by
  refine ⟨IsSymm.sInter fun R hR ↦ (hℛ R hR).1, fun x y a x' hx hall R hR ↦ ?_⟩
  exact (hℛ R hR).step hx fun y' hy' ↦ hall y' hy' R hR

/-- Indexed intersection `⋂ i, R i` of any family of strong apartness relations is a strong
apartness relation. -/
theorem isApartness_iInter {ι : Sort ι} {T : A → SetRel X X}
    {R : ι → SetRel X X} (hR : ∀ i, IsApartness T (R i)) :
    IsApartness T (⋂ i, R i) :=
  isApartness_sInter (by rintro _ ⟨i, rfl⟩; exact hR i)

/-- Binary intersection `R₁ ∩ R₂` of strong apartness relations is a strong apartness relation. -/
theorem IsApartness.inter {T : A → SetRel X X} {R₁ R₂ : SetRel X X}
    (h₁ : IsApartness T R₁) (h₂ : IsApartness T R₂) :
    IsApartness T (R₁ ∩ R₂) := by
  have : R₁.IsSymm := h₁.1
  have : R₂.IsSymm := h₂.1
  exact ⟨inferInstance, fun x y a x' hx hall ↦
    ⟨h₁.step hx fun y' hy' ↦ (hall y' hy').1, h₂.step hx fun y' hy' ↦ (hall y' hy').2⟩⟩

/-- Two states $x, y \in X$ are *apart* (`SetRel.Apart T x y`, written $x \mathrel{\#} y$) if
$(x, y) \in R$ for every strong apartness relation `R` on `T`. -/
def Apart (T : A → SetRel X X) (x y : X) : Prop :=
  ∀ R : SetRel X X, IsApartness T R → (x, y) ∈ R

/-- The apartness relation `{p : X × X | Apart T p.1 p.2}` as a `SetRel X X`. -/
def apartRel (T : A → SetRel X X) : SetRel X X :=
  {p : X × X | Apart T p.1 p.2}

/-- Definitional expansion of `SetRel.Apart`. -/
lemma apart_def (T : A → SetRel X X) (x y : X) :
    Apart T x y = (∀ R : SetRel X X, IsApartness T R → (x, y) ∈ R) := rfl

/-- Unfolding characterization of `SetRel.Apart`. -/
@[simp, grind =]
theorem apart_iff {T : A → SetRel X X} {x y : X} :
    Apart T x y ↔ ∀ R : SetRel X X, IsApartness T R → (x, y) ∈ R := Iff.rfl

/-- Definitional expansion of `SetRel.apartRel`. -/
lemma apartRel_def (T : A → SetRel X X) :
    apartRel T = {p : X × X | Apart T p.1 p.2} := rfl

/-- Membership characterization of `SetRel.apartRel`. -/
@[simp, grind =]
theorem mem_apartRel_iff {T : A → SetRel X X} {x y : X} :
    (x, y) ∈ apartRel T ↔ Apart T x y := Iff.rfl

/-- Symmetry of `SetRel.Apart`. -/
@[symm]
theorem Apart.symm {T : A → SetRel X X} {x y : X} (h : Apart T x y) : Apart T y x :=
  fun R hR ↦ hR.symm (h R hR)

/-- Application of the apartness rule directly to `SetRel.Apart`. -/
theorem Apart.step {T : A → SetRel X X} {x y : X} {a : A} {x' : X}
    (hx : (x, x') ∈ T a) (hall : ∀ y' : X, (y, y') ∈ T a → Apart T x' y') :
    Apart T x y :=
  fun R hR ↦ hR.step hx fun y' hy' ↦ hall y' hy' R hR

/-- Strong apartness `SetRel.apartRel T` is itself a strong apartness relation on `T`. -/
theorem isApartness_apartRel (T : A → SetRel X X) :
    IsApartness T (apartRel T) :=
  ⟨⟨fun _ _ h ↦ h.symm⟩, fun _ _ _ _ hx hall ↦ Apart.step hx hall⟩

/-- Strong apartness `SetRel.apartRel T` is contained in every strong apartness relation on `T`. -/
theorem apartRel_subset_of_isApartness {T : A → SetRel X X} {R : SetRel X X}
    (hR : IsApartness T R) : apartRel T ⊆ R :=
  fun _ hp ↦ hp R hR

/-- Strong apartness `SetRel.apartRel T` is the least strong apartness relation on `T` under
inclusion. -/
theorem isLeast_isApartness (T : A → SetRel X X) :
    IsLeast {R : SetRel X X | IsApartness T R} (apartRel T) :=
  ⟨isApartness_apartRel T, fun _ hR ↦ apartRel_subset_of_isApartness hR⟩

/-- Inductive proof-tree characterization of strong apartness on `T : A → SetRel X X`. -/
inductive ApartInd (T : A → SetRel X X) : X → X → Prop
  | step {x y : X} (a : A) (x' : X) :
      (x, x') ∈ T a → (∀ y' : X, (y, y') ∈ T a → ApartInd T x' y') → ApartInd T x y
  | symm {x y : X} : ApartInd T x y → ApartInd T y x

/-- Two states are apart (`SetRel.Apart T x y`) if and only if they have an inductive apartness
derivation (`SetRel.ApartInd T x y`). -/
theorem apart_iff_apartInd {T : A → SetRel X X} {x y : X} :
    Apart T x y ↔ ApartInd T x y := by
  constructor
  · intro h
    refine h {p : X × X | ApartInd T p.1 p.2} ⟨⟨fun _ _ hp ↦ ApartInd.symm hp⟩, ?_⟩
    exact fun x y a x' hx hall ↦ ApartInd.step a x' hx hall
  · intro h
    induction h with
    | step a x' hx _ ih => exact Apart.step hx ih
    | symm _ ih => exact ih.symm

/-! ### 4. Geuvers--Jacobs duality between strong bisimilarity and apartness -/

private lemma compl_isSymm_iff {R : SetRel X X} : Rᶜ.IsSymm ↔ R.IsSymm := by
  constructor
  · intro h
    exact ⟨fun a b hab ↦ by_contra fun hba ↦ (h.symm b a hba) hab⟩
  · intro h
    exact ⟨fun a b hab hba ↦ hab (h.symm b a hba)⟩

/-- The complement `Rᶜ` of a relation `R : SetRel X X` is a strong apartness relation on `T` if
and only if `R` is a strong bisimulation on `T`. -/
theorem isApartness_compl_iff_isStrongBisimulation (T : A → SetRel X X) (R : SetRel X X) :
    IsApartness T Rᶜ ↔ IsStrongBisimulation T R := by
  constructor
  · intro ⟨hsym, hrule⟩
    refine ⟨compl_isSymm_iff.mp hsym, fun x y hxy a x' hx ↦ ?_⟩
    by_contra hnone
    push Not at hnone
    exact (hrule x y a x' hx hnone) hxy
  · intro ⟨hsym, hstep⟩
    refine ⟨compl_isSymm_iff.mpr hsym, fun x y a x' hx hall hxy ↦ ?_⟩
    obtain ⟨y', hy', hmem⟩ := hstep x y hxy a x' hx
    exact hall y' hy' hmem

/-- The complement `Rᶜ` of a relation `R : SetRel X X` is a strong bisimulation on `T` if and
only if `R` is a strong apartness relation on `T`. -/
theorem isStrongBisimulation_compl_iff_isApartness (T : A → SetRel X X) (R : SetRel X X) :
    IsStrongBisimulation T Rᶜ ↔ IsApartness T R := by
  rw [← isApartness_compl_iff_isStrongBisimulation, compl_compl]

/-- **Geuvers--Jacobs Duality Theorem**: two states are strongly apart if and only if they are not
strongly bisimilar. -/
theorem apart_iff_not_strongBisim {T : A → SetRel X X} {x y : X} :
    Apart T x y ↔ ¬ StrongBisim T x y := by
  constructor
  · intro hap hbis
    obtain ⟨R, hR, hxy⟩ := hbis
    have hRc : IsApartness T Rᶜ := (isApartness_compl_iff_isStrongBisimulation T R).mpr hR
    exact hap Rᶜ hRc hxy
  · intro hnot
    have hbis_c : IsStrongBisimulation T (apartRel T)ᶜ :=
      (isStrongBisimulation_compl_iff_isApartness T (apartRel T)).mpr (isApartness_apartRel T)
    by_contra hap
    exact hnot ⟨(apartRel T)ᶜ, hbis_c, hap⟩

/-- Set-level complement duality: `SetRel.apartRel T = (SetRel.strongBisimRel T)ᶜ`. -/
theorem apartRel_eq_compl_strongBisimRel (T : A → SetRel X X) :
    apartRel T = (strongBisimRel T)ᶜ := by
  ext ⟨x, y⟩
  rw [mem_apartRel_iff, Set.mem_compl_iff, mem_strongBisimRel_iff, apart_iff_not_strongBisim]

/-- Difference-set complement duality: `SetRel.apartRel T = Set.univ \ SetRel.strongBisimRel T`. -/
theorem apartRel_eq_univ_sdiff_strongBisimRel (T : A → SetRel X X) :
    apartRel T = Set.univ \ strongBisimRel T := by
  rw [apartRel_eq_compl_strongBisimRel, Set.compl_eq_univ_sdiff]

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive witness for `SetRel.IsImageFiniteLTS` on the infinite nontrivial state carrier `ℤ`. -/
theorem exists_nontrivial_isImageFiniteLTS :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X)
      (_ : ∃ a x x', (x, x') ∈ T a), IsImageFiniteLTS T := by
  let T : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1}
  refine ⟨ℤ, inferInstance, Unit, T, ⟨(), 0, 1, rfl⟩, fun _ z ↦ ?_⟩
  have hsub : (T ()).succ z = {z + 1} := by
    ext w
    simp [T]
  rw [hsub]
  exact Set.finite_singleton (z + 1)

/-- Negative witness for `SetRel.IsImageFiniteLTS` on the infinite nontrivial state carrier `ℤ`. -/
theorem exists_nontrivial_not_isImageFiniteLTS :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X), ¬ IsImageFiniteLTS T := by
  let T : Unit → SetRel ℤ ℤ := fun _ ↦ Set.univ
  refine ⟨ℤ, inferInstance, Unit, T, fun h ↦ ?_⟩
  have hfin := isImageFiniteLTS_iff.mp h () 0
  have huniv : (T ()).succ (0 : ℤ) = Set.univ := by ext; simp [T]
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Positive witness for `SetRel.StrongBisim` between distinct states on the infinite carrier
`ℤ`. -/
theorem exists_nontrivial_strongBisim :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X) (x y : X) (_ : x ≠ y),
      StrongBisim T x y := by
  let T : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1}
  refine ⟨ℤ, inferInstance, Unit, T, 0, 1, by omega, Set.univ, ?_, trivial⟩
  refine ⟨inferInstance, fun _ y _ _ _ _ ↦ ⟨y + 1, rfl, trivial⟩⟩

/-- Positive witness for `SetRel.Apart` (and failure of `SetRel.StrongBisim`) on `ℤ`. -/
theorem exists_nontrivial_apart :
    ∃ (X : Type) (_ : Nontrivial X) (A : Type) (T : A → SetRel X X) (x y : X),
      Apart T x y ∧ ¬ StrongBisim T x y := by
  let T : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = 1}
  refine ⟨ℤ, inferInstance, Unit, T, 0, 1, ?_, ?_⟩
  · exact Apart.step (a := ()) (x' := 1) ⟨rfl, rfl⟩ fun y' hy' ↦ by
      simp only [T, Set.mem_ofPred_eq] at hy'
      omega
  · rw [← apart_iff_not_strongBisim]
    exact Apart.step (a := ()) (x' := 1) ⟨rfl, rfl⟩ fun y' hy' ↦ by
      simp only [T, Set.mem_ofPred_eq] at hy'
      omega

end SetRel

end StrongBisimulationAndApartness
