module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphConvexity.Monophonic
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Mathlib.Data.Set.Card

/-!
# Half-Space Separation, Convexity Shadows, Carathéodory Bounds, and Graph Frontiers

This module extends `PaperLib.Combinatorics.GraphConvexity` with half-space separation,
Chepoi's convexity shadow operator, Carathéodory bounds and numbers on abstract convexity spaces,
inner graph frontiers (`SimpleGraph.innerFrontier`), and their specializations to monophonic
graph convexity:

1. **Half-spaces and separation**: `Set.IsHalfSpace C H` (`H ∈ C ∧ Hᶜ ∈ C`),
   `Set.AreHalfSpaceSeparable C A B` (`∃ H, Set.IsHalfSpace C H ∧ A ⊆ H ∧ B ⊆ Hᶜ`), symmetry,
   antitonicity, disjointness, and invariance under `Set.convexityHull`.
2. **Convexity shadows**: `Set.convexityShadow C A B`, defined as
   `{v | (Set.convexityHull C (insert v B) ∩ A).Nonempty}`, containment
   `A ⊆ Set.convexityShadow C A B`, overlap collapse
   (`(A ∩ B).Nonempty → Set.convexityShadow C A B = Set.univ`), and separation preservation
   (`Set.convexityShadow_subset_of_halfSpace`,
   `Set.areHalfSpaceSeparable_convexityShadow_left_iff`).
3. **Carathéodory bounds and number**: `Set.HasCaratheodoryBound C d`,
   `Set.IsCaratheodoryNumber C d`, `Set.caratheodoryNumber C`, defined as
   `sInf {d | Set.HasCaratheodoryBound C d}`, monotonicity, `Finset` characterization, and
   attainment lemmas.
4. **Inner frontiers and monophonic separation**: `SimpleGraph.innerFrontier G A B`, defined as
   `A ∩ G.setClosedNeighborSet B`, disjointness simplification `A ∩ G.externalNeighborSet B`,
   complement identity `G.innerFrontier Aᶜ A = G.externalNeighborSet A`,
   `SimpleGraph.IsMonophonicHalfSpace`, `SimpleGraph.AreMonophonicHalfSpaceSeparable`, and
   `SimpleGraph.monophonicShadow`.

## Main declarations

- `Set.IsHalfSpace`, `Set.AreHalfSpaceSeparable`, `Set.areHalfSpaceSeparable_convexityHull_iff`
- `Set.convexityShadow`, `Set.subset_convexityShadow`,
  `Set.convexityShadow_eq_univ_of_inter_nonempty`,
  `Set.convexityShadow_subset_of_halfSpace`, `Set.areHalfSpaceSeparable_convexityShadow_left_iff`
- `Set.HasCaratheodoryBound`, `Set.IsCaratheodoryNumber`, `Set.caratheodoryNumber`
- `SimpleGraph.innerFrontier`, `SimpleGraph.innerFrontier_eq_inter_externalNeighborSet`,
  `SimpleGraph.innerFrontier_compl_self`
- `SimpleGraph.IsMonophonicHalfSpace`, `SimpleGraph.AreMonophonicHalfSpaceSeparable`,
  `SimpleGraph.monophonicShadow`, `SimpleGraph.areMonophonicHalfSpaceSeparable_monophonicHull_iff`

## References

* Mohammed Elaroussi, Lhouari Nourine, Simon Vilmin, *Half-space separation in monophonic
  convexity*, arXiv:2404.17564 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Half-Spaces and Half-Space Separation -/

section HalfSpaceSeparation

variable {α : Type*} {C : Set (Set α)} {A B A' B' H : Set α}

/-- A subset `H : Set α` is a *half-space* of the family `C : Set (Set α)` if both `H` and its
complement `Hᶜ` belong to `C`. -/
def IsHalfSpace (C : Set (Set α)) (H : Set α) : Prop :=
  H ∈ C ∧ Hᶜ ∈ C

lemma isHalfSpace_def (C : Set (Set α)) (H : Set α) :
    IsHalfSpace C H = (H ∈ C ∧ Hᶜ ∈ C) :=
  rfl

@[simp, grind =]
theorem isHalfSpace_iff : IsHalfSpace C H ↔ H ∈ C ∧ Hᶜ ∈ C :=
  Iff.rfl

theorem IsHalfSpace.mem (hH : IsHalfSpace C H) : H ∈ C :=
  hH.1

theorem IsHalfSpace.compl_mem (hH : IsHalfSpace C H) : Hᶜ ∈ C :=
  hH.2

theorem IsHalfSpace.compl (hH : IsHalfSpace C H) : IsHalfSpace C Hᶜ :=
  ⟨hH.2, by simpa using hH.1⟩

-- `@[simp]` omitted so it does not conflict with `@[simp] theorem isHalfSpace_iff`.
theorem isHalfSpace_compl_iff : IsHalfSpace C Hᶜ ↔ IsHalfSpace C H :=
  ⟨fun h ↦ by simpa using h.compl, IsHalfSpace.compl⟩

theorem IsHalfSpace.empty (h0 : ∅ ∈ C) (hu : Set.univ ∈ C) : IsHalfSpace C ∅ :=
  ⟨h0, by simpa using hu⟩

theorem IsHalfSpace.univ (h0 : ∅ ∈ C) (hu : Set.univ ∈ C) : IsHalfSpace C Set.univ :=
  ⟨hu, by simpa using h0⟩

theorem IsConvexityFamily.isHalfSpace_empty (hC : IsConvexityFamily C) : IsHalfSpace C ∅ :=
  IsHalfSpace.empty hC.empty_mem hC.univ_mem

theorem IsConvexityFamily.isHalfSpace_univ (hC : IsConvexityFamily C) : IsHalfSpace C Set.univ :=
  IsHalfSpace.univ hC.empty_mem hC.univ_mem

/-- Two subsets `A, B : Set α` are *half-space separable* with respect to `C : Set (Set α)` if
there exists a half-space `H` of `C` satisfying `A ⊆ H` and `B ⊆ Hᶜ`. -/
def AreHalfSpaceSeparable (C : Set (Set α)) (A B : Set α) : Prop :=
  ∃ H : Set α, IsHalfSpace C H ∧ A ⊆ H ∧ B ⊆ Hᶜ

lemma areHalfSpaceSeparable_def (C : Set (Set α)) (A B : Set α) :
    AreHalfSpaceSeparable C A B = ∃ H : Set α, IsHalfSpace C H ∧ A ⊆ H ∧ B ⊆ Hᶜ :=
  rfl

@[simp, grind =]
theorem areHalfSpaceSeparable_iff :
    AreHalfSpaceSeparable C A B ↔ ∃ H : Set α, IsHalfSpace C H ∧ A ⊆ H ∧ B ⊆ Hᶜ :=
  Iff.rfl

theorem AreHalfSpaceSeparable.symm (h : AreHalfSpaceSeparable C A B) :
    AreHalfSpaceSeparable C B A :=
  let ⟨H, hH, hA, hB⟩ := h
  ⟨Hᶜ, hH.compl, hB, by simpa using hA⟩

theorem areHalfSpaceSeparable_comm :
    AreHalfSpaceSeparable C A B ↔ AreHalfSpaceSeparable C B A :=
  ⟨AreHalfSpaceSeparable.symm, AreHalfSpaceSeparable.symm⟩

theorem AreHalfSpaceSeparable.mono (h : AreHalfSpaceSeparable C A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    AreHalfSpaceSeparable C A' B' :=
  let ⟨H, hH, hAH, hBH⟩ := h
  ⟨H, hH, hA.trans hAH, hB.trans hBH⟩

theorem AreHalfSpaceSeparable.disjoint (h : AreHalfSpaceSeparable C A B) : Disjoint A B :=
  let ⟨_, _, hAH, hBH⟩ := h
  disjoint_compl_right.mono hAH hBH

theorem IsConvexityFamily.areHalfSpaceSeparable_empty_left (hC : IsConvexityFamily C)
    (B : Set α) : AreHalfSpaceSeparable C ∅ B :=
  ⟨∅, hC.isHalfSpace_empty, Set.empty_subset _, by simp⟩

theorem IsConvexityFamily.areHalfSpaceSeparable_empty_right (hC : IsConvexityFamily C)
    (A : Set α) : AreHalfSpaceSeparable C A ∅ :=
  (hC.areHalfSpaceSeparable_empty_left A).symm

/-- Half-space separability of `A` and `B` is equivalent to half-space separability of their
convex hulls `convexityHull C A` and `convexityHull C B`. -/
theorem areHalfSpaceSeparable_convexityHull_iff :
    AreHalfSpaceSeparable C (convexityHull C A) (convexityHull C B) ↔
      AreHalfSpaceSeparable C A B := by
  refine ⟨fun h ↦ h.mono (subset_convexityHull C A) (subset_convexityHull C B), ?_⟩
  rintro ⟨H, hH, hAH, hBH⟩
  exact ⟨H, hH, convexityHull_min hAH hH.1, convexityHull_min hBH hH.2⟩

end HalfSpaceSeparation

/-! ### 2. Convexity Shadows -/

section ConvexityShadow

variable {α : Type*} {C : Set (Set α)} {A B H : Set α}

/-- Chepoi's *convexity shadow* `Set.convexityShadow C A B` (written $A / B$), consisting of all
elements `v : α` such that `convexityHull C (insert v B)` intersects `A`. -/
def convexityShadow (C : Set (Set α)) (A B : Set α) : Set α :=
  {v : α | (convexityHull C (insert v B) ∩ A).Nonempty}

lemma convexityShadow_def (C : Set (Set α)) (A B : Set α) :
    convexityShadow C A B = {v : α | (convexityHull C (insert v B) ∩ A).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_convexityShadow_iff {v : α} :
    v ∈ convexityShadow C A B ↔ (convexityHull C (insert v B) ∩ A).Nonempty :=
  Iff.rfl

/-- Every element of `A` belongs to the shadow `convexityShadow C A B`. -/
theorem subset_convexityShadow (C : Set (Set α)) (A B : Set α) :
    A ⊆ convexityShadow C A B :=
  fun v hv ↦ ⟨v, subset_convexityHull C (insert v B) (Set.mem_insert v B), hv⟩

/-- When `A` and `B` intersect, the shadow `convexityShadow C A B` equals `Set.univ`. -/
theorem convexityShadow_eq_univ_of_inter_nonempty (h : (A ∩ B).Nonempty) :
    convexityShadow C A B = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨x, hxA, hxB⟩ := h
  exact ⟨x, subset_convexityHull C (insert v B) (Set.mem_insert_of_mem v hxB), hxA⟩

theorem convexityShadow_mono_left {A₁ A₂ : Set α} (hA : A₁ ⊆ A₂) :
    convexityShadow C A₁ B ⊆ convexityShadow C A₂ B :=
  fun _ ⟨x, hx1, hxA⟩ ↦ ⟨x, hx1, hA hxA⟩

theorem convexityShadow_mono_right {B₁ B₂ : Set α} (hB : B₁ ⊆ B₂) :
    convexityShadow C A B₁ ⊆ convexityShadow C A B₂ :=
  fun _ ⟨x, hx1, hxA⟩ ↦ ⟨x, convexityHull_mono (Set.insert_subset_insert hB) hx1, hxA⟩

/-- Any half-space `H` separating `A` from `B` (`A ⊆ H` and `B ⊆ Hᶜ`) automatically contains the
shadow `convexityShadow C A B`. -/
theorem convexityShadow_subset_of_halfSpace (hH : IsHalfSpace C H) (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) :
    convexityShadow C A B ⊆ H := by
  intro v ⟨x, hxHull, hxA⟩
  by_contra hvH
  have hsub : insert v B ⊆ Hᶜ := Set.insert_subset_iff.mpr ⟨hvH, hBH⟩
  exact (convexityHull_min hsub hH.2 hxHull) (hAH hxA)

/-- Half-space separability is preserved upon replacing `A` with its convexity shadow
`convexityShadow C A B`. -/
theorem areHalfSpaceSeparable_convexityShadow_left_iff :
    AreHalfSpaceSeparable C (convexityShadow C A B) B ↔ AreHalfSpaceSeparable C A B := by
  refine ⟨fun h ↦ h.mono (subset_convexityShadow C A B) Set.Subset.rfl, ?_⟩
  rintro ⟨H, hH, hAH, hBH⟩
  exact ⟨H, hH, convexityShadow_subset_of_halfSpace hH hAH hBH, hBH⟩

end ConvexityShadow

/-! ### 3. Carathéodory Bounds and Carathéodory Number -/

section Caratheodory

variable {α : Type*} {C : Set (Set α)}

/-- A family `C : Set (Set α)` satisfies *Carathéodory bound `d : ℕ`* if every
`v ∈ convexityHull C X` lies in `convexityHull C Y` for some finite subset `Y ⊆ X` with
`Y.ncard ≤ d`. -/
def HasCaratheodoryBound (C : Set (Set α)) (d : ℕ) : Prop :=
  ∀ X : Set α, ∀ v ∈ convexityHull C X, ∃ Y ⊆ X, Y.Finite ∧ Y.ncard ≤ d ∧ v ∈ convexityHull C Y

lemma hasCaratheodoryBound_def (C : Set (Set α)) (d : ℕ) :
    HasCaratheodoryBound C d =
      (∀ X : Set α, ∀ v ∈ convexityHull C X,
        ∃ Y ⊆ X, Y.Finite ∧ Y.ncard ≤ d ∧ v ∈ convexityHull C Y) :=
  rfl

@[simp, grind =]
theorem hasCaratheodoryBound_iff {d : ℕ} :
    HasCaratheodoryBound C d ↔
      ∀ X : Set α, ∀ v ∈ convexityHull C X,
        ∃ Y ⊆ X, Y.Finite ∧ Y.ncard ≤ d ∧ v ∈ convexityHull C Y :=
  Iff.rfl

theorem HasCaratheodoryBound.mono {d₁ d₂ : ℕ} (h : HasCaratheodoryBound C d₁) (hle : d₁ ≤ d₂) :
    HasCaratheodoryBound C d₂ := fun X v hv ↦
  let ⟨Y, hYX, hYfin, hYcard, hvY⟩ := h X v hv
  ⟨Y, hYX, hYfin, hYcard.trans hle, hvY⟩

theorem hasCaratheodoryBound_iff_finset {d : ℕ} :
    HasCaratheodoryBound C d ↔
      ∀ X : Set α, ∀ v ∈ convexityHull C X,
        ∃ s : Finset α, (s : Set α) ⊆ X ∧ s.card ≤ d ∧ v ∈ convexityHull C (s : Set α) := by
  classical
  constructor
  · intro h X v hv
    obtain ⟨Y, hYX, hYfin, hYcard, hvY⟩ := h X v hv
    refine ⟨hYfin.toFinset, ?_, ?_, ?_⟩
    · simpa using hYX
    · simpa [Set.ncard_eq_toFinset_card _ hYfin] using hYcard
    · simpa using hvY
  · intro h X v hv
    obtain ⟨s, hsX, hscard, hvs⟩ := h X v hv
    exact ⟨(s : Set α), hsX, s.finite_toSet, by simpa using hscard, hvs⟩

/-- Predicate asserting that `d : ℕ` is the exact *Carathéodory number* of `C`: `d` is the least
natural number satisfying `HasCaratheodoryBound C d`. -/
def IsCaratheodoryNumber (C : Set (Set α)) (d : ℕ) : Prop :=
  HasCaratheodoryBound C d ∧ ∀ d' < d, ¬ HasCaratheodoryBound C d'

lemma isCaratheodoryNumber_def (C : Set (Set α)) (d : ℕ) :
    IsCaratheodoryNumber C d = (HasCaratheodoryBound C d ∧ ∀ d' < d, ¬ HasCaratheodoryBound C d') :=
  rfl

@[simp, grind =]
theorem isCaratheodoryNumber_iff {d : ℕ} :
    IsCaratheodoryNumber C d ↔ HasCaratheodoryBound C d ∧ ∀ d' < d, ¬ HasCaratheodoryBound C d' :=
  Iff.rfl

/-- The *Carathéodory number* `Set.caratheodoryNumber C` of a family `C : Set (Set α)`, defined as
`sInf {d : ℕ | HasCaratheodoryBound C d}` (equal to `0` when no finite bound exists). -/
noncomputable def caratheodoryNumber (C : Set (Set α)) : ℕ :=
  sInf {d : ℕ | HasCaratheodoryBound C d}

lemma caratheodoryNumber_def (C : Set (Set α)) :
    caratheodoryNumber C = sInf {d : ℕ | HasCaratheodoryBound C d} :=
  rfl

theorem IsCaratheodoryNumber.eq_caratheodoryNumber {d : ℕ} (hd : IsCaratheodoryNumber C d) :
    caratheodoryNumber C = d := by
  rw [caratheodoryNumber_def]
  exact le_antisymm (Nat.sInf_le hd.1)
    (le_csInf ⟨d, hd.1⟩ fun d' hd' ↦ not_lt.mp fun hlt ↦ hd.2 d' hlt hd')

theorem isCaratheodoryNumber_iff_caratheodoryNumber_eq {d : ℕ}
    (hex : ∃ n, HasCaratheodoryBound C n) :
    IsCaratheodoryNumber C d ↔ caratheodoryNumber C = d := by
  refine ⟨IsCaratheodoryNumber.eq_caratheodoryNumber, fun h ↦ ?_⟩
  subst h
  refine ⟨Nat.sInf_mem (s := {d : ℕ | HasCaratheodoryBound C d}) hex, fun d' hd' hbd ↦ ?_⟩
  exact absurd (Nat.sInf_le hbd) (not_le.mpr hd')

end Caratheodory

end Set

namespace SimpleGraph

/-! ### 4. Inner Frontiers and Monophonic Half-Space Separation -/

section InnerFrontier

variable {V : Type*} {G : SimpleGraph V} {A B C : Set V}

/-- The *inner frontier* `G.innerFrontier A B` ($F(A, B) = A ∩ N[B]$) of a vertex set `A` with
respect to `B` in `G`, defined as `A ∩ G.setClosedNeighborSet B`. -/
def innerFrontier (G : SimpleGraph V) (A B : Set V) : Set V :=
  A ∩ G.setClosedNeighborSet B

lemma innerFrontier_def (G : SimpleGraph V) (A B : Set V) :
    G.innerFrontier A B = A ∩ G.setClosedNeighborSet B :=
  rfl

@[simp, grind =]
theorem mem_innerFrontier_iff {v : V} :
    v ∈ G.innerFrontier A B ↔ v ∈ A ∧ (v ∈ B ∨ ∃ b ∈ B, G.Adj b v) := by
  simp [innerFrontier, mem_setClosedNeighborSet]

theorem innerFrontier_subset_left (G : SimpleGraph V) (A B : Set V) :
    G.innerFrontier A B ⊆ A :=
  Set.inter_subset_left

theorem innerFrontier_subset_closedNeighbor (G : SimpleGraph V) (A B : Set V) :
    G.innerFrontier A B ⊆ G.setClosedNeighborSet B :=
  Set.inter_subset_right

/-- When `A` and `B` are disjoint, `G.innerFrontier A B = A ∩ G.externalNeighborSet B`. -/
theorem innerFrontier_eq_inter_externalNeighborSet (hdisj : Disjoint A B) :
    G.innerFrontier A B = A ∩ G.externalNeighborSet B := by
  ext v
  simp only [mem_innerFrontier_iff, Set.mem_inter_iff, mem_externalNeighborSet_iff]
  constructor
  · rintro ⟨hvA, hvB | ⟨b, hbB, hbv⟩⟩
    · exact (Set.disjoint_left.mp hdisj hvA hvB).elim
    · exact ⟨hvA, Set.disjoint_left.mp hdisj hvA, b, hbB, hbv⟩
  · rintro ⟨hvA, -, b, hbB, hbv⟩
    exact ⟨hvA, Or.inr ⟨b, hbB, hbv⟩⟩

/-- For any `A : Set V`, `G.innerFrontier Aᶜ A = G.externalNeighborSet A`
($F(\overline{A}, A) = N(A)$). -/
@[simp]
theorem innerFrontier_compl_self (G : SimpleGraph V) (A : Set V) :
    G.innerFrontier Aᶜ A = G.externalNeighborSet A := by
  rw [innerFrontier_eq_inter_externalNeighborSet disjoint_compl_left]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, mem_externalNeighborSet_iff,
    and_iff_right_iff_imp]
  exact fun h ↦ h.1

theorem innerFrontier_singleton (G : SimpleGraph V) (A : Set V) (v : V) :
    G.innerFrontier A {v} = A ∩ G.closedNeighborSet v := by
  ext w
  simp only [mem_innerFrontier_iff, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_inter_iff, SimpleGraph.mem_closedNeighborSet]

theorem innerFrontier_mono_left (hAC : A ⊆ C) :
    G.innerFrontier A B ⊆ G.innerFrontier C B :=
  Set.inter_subset_inter_left _ hAC

theorem innerFrontier_mono_right (hBC : B ⊆ C) :
    G.innerFrontier A B ⊆ G.innerFrontier A C := by
  intro v ⟨hvA, hvB⟩
  refine ⟨hvA, ?_⟩
  rw [mem_setClosedNeighborSet] at hvB ⊢
  rcases hvB with hv | ⟨b, hb, hbv⟩
  · exact Or.inl (hBC hv)
  · exact Or.inr ⟨b, hBC hb, hbv⟩

theorem innerFrontier_union_right (G : SimpleGraph V) (A B C : Set V) :
    G.innerFrontier A (B ∪ C) = G.innerFrontier A B ∪ G.innerFrontier A C := by
  ext v
  simp only [mem_innerFrontier_iff, Set.mem_union]
  constructor
  · rintro ⟨hvA, (hvB | hvC) | ⟨b, hbB | hbC, hbv⟩⟩
    · exact Or.inl ⟨hvA, Or.inl hvB⟩
    · exact Or.inr ⟨hvA, Or.inl hvC⟩
    · exact Or.inl ⟨hvA, Or.inr ⟨b, hbB, hbv⟩⟩
    · exact Or.inr ⟨hvA, Or.inr ⟨b, hbC, hbv⟩⟩
  · rintro (⟨hvA, hvB | ⟨b, hbB, hbv⟩⟩ | ⟨hvA, hvC | ⟨b, hbC, hbv⟩⟩)
    · exact ⟨hvA, Or.inl (Or.inl hvB)⟩
    · exact ⟨hvA, Or.inr ⟨b, Or.inl hbB, hbv⟩⟩
    · exact ⟨hvA, Or.inl (Or.inr hvC)⟩
    · exact ⟨hvA, Or.inr ⟨b, Or.inr hbC, hbv⟩⟩

end InnerFrontier

section MonophonicSeparation

variable {V : Type*} (G : SimpleGraph V)

/-- A subset `H : Set V` is a *monophonic half-space* in `G` if both `H` and `Hᶜ` are
monophonically convex in `G`. -/
abbrev IsMonophonicHalfSpace (H : Set V) : Prop :=
  Set.IsHalfSpace G.monophonicConvexity H

/-- Two subsets `A, B : Set V` are *monophonic half-space separable* in `G` if there exists a
monophonic half-space `H` of `G` with `A ⊆ H` and `B ⊆ Hᶜ`. -/
abbrev AreMonophonicHalfSpaceSeparable (A B : Set V) : Prop :=
  Set.AreHalfSpaceSeparable G.monophonicConvexity A B

/-- The *monophonic shadow* `G.monophonicShadow A B` ($A / B$) of `A` with respect to `B` in `G`. -/
abbrev monophonicShadow (A B : Set V) : Set V :=
  Set.convexityShadow G.monophonicConvexity A B

theorem isMonophonicHalfSpace_iff {H : Set V} :
    G.IsMonophonicHalfSpace H ↔ G.IsMonophonicConvex H ∧ G.IsMonophonicConvex Hᶜ :=
  Iff.rfl

theorem areMonophonicHalfSpaceSeparable_iff {A B : Set V} :
    G.AreMonophonicHalfSpaceSeparable A B ↔
      ∃ H : Set V, G.IsMonophonicConvex H ∧ G.IsMonophonicConvex Hᶜ ∧ A ⊆ H ∧ B ⊆ Hᶜ := by
  simp only [AreMonophonicHalfSpaceSeparable, Set.areHalfSpaceSeparable_iff, Set.isHalfSpace_iff,
    mem_monophonicConvexity_iff, and_assoc]

theorem mem_monophonicShadow_iff {A B : Set V} {v : V} :
    v ∈ G.monophonicShadow A B ↔ (G.monophonicHull (insert v B) ∩ A).Nonempty :=
  Iff.rfl

theorem areMonophonicHalfSpaceSeparable_monophonicHull_iff {A B : Set V} :
    G.AreMonophonicHalfSpaceSeparable (G.monophonicHull A) (G.monophonicHull B) ↔
      G.AreMonophonicHalfSpaceSeparable A B :=
  Set.areHalfSpaceSeparable_convexityHull_iff

/-- Any monophonic half-space `H` separating `A` from `B` contains `G.monophonicShadow A B`. -/
theorem monophonicShadow_subset_of_halfSpace {A B H : Set V} (hH : G.IsMonophonicHalfSpace H)
    (hAH : A ⊆ H) (hBH : B ⊆ Hᶜ) : G.monophonicShadow A B ⊆ H :=
  Set.convexityShadow_subset_of_halfSpace hH hAH hBH

/-- Monophonic half-space separability is preserved upon replacing `A` with
`G.monophonicShadow A B`. -/
theorem areMonophonicHalfSpaceSeparable_monophonicShadow_left_iff {A B : Set V} :
    G.AreMonophonicHalfSpaceSeparable (G.monophonicShadow A B) B ↔
      G.AreMonophonicHalfSpaceSeparable A B :=
  Set.areHalfSpaceSeparable_convexityShadow_left_iff

end MonophonicSeparation

end SimpleGraph
