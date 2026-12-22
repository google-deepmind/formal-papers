module

public import PaperLib.Topology.Metrizable.PiBase
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Topological Cardinal Invariants and Fundamental Inequalities

This module defines the fundamental global cardinal invariants of a topological space $X$—the
$\pi$-weight $\pi w(X)$ (`TopologicalSpace.piWeight`), the topological weight $w(X)$
(`TopologicalSpace.topologicalWeight`), the topological density $d(X)$
(`TopologicalSpace.topologicalDensity`), cellular families (`TopologicalSpace.IsCellularFamily`),
the cellularity $c(X)$ (`TopologicalSpace.cellularity`), and the strict cellularity bound
$\hat{c}(X)$ (`TopologicalSpace.cellularityHat`)—together with explicit `BddBelow`, `BddAbove`, and
`Nonempty` guards for all five defining cardinal sets, attainment witnesses, fundamental cardinal
inequalities, empty-space characterizations, homeomorphism invariance, and non-vacuity and
non-tautology witnesses on $\mathbb{R}$ and `TopologicalSpace.CocountableSetNat`.

## Main declarations

- `TopologicalSpace.piWeight`, `TopologicalSpace.topologicalWeight`,
  `TopologicalSpace.topologicalDensity`: the $\pi$-weight $\pi w(X)$, topological weight $w(X)$,
  and topological density $d(X)$ of a topological space $X$.
- `TopologicalSpace.IsCellularFamily`, `TopologicalSpace.cellularity`,
  `TopologicalSpace.cellularityHat`: cellular families of pairwise disjoint nonempty open subsets,
  cellularity $c(X)$, and the strict cellularity bound $\hat{c}(X)$.
- `TopologicalSpace.topologicalDensity_le_piWeight`,
  `TopologicalSpace.piWeight_le_topologicalWeight`,
  `TopologicalSpace.cellularity_le_cellularityHat`,
  `TopologicalSpace.cellularity_le_piWeight`: fundamental inequalities
  $d(X) \le \pi w(X) \le w(X)$, $c(X) \le \hat{c}(X)$, and $c(X) \le \pi w(X)$.
- `TopologicalSpace.exists_isCellularFamily_card_eq_of_lt_cellularityHat`,
  `TopologicalSpace.not_exists_isCellularFamily_card_eq_of_cellularityHat_le`: threshold
  characterization of $\hat{c}(X)$.
- `Homeomorph.isCellularFamily_image`, `Homeomorph.isTopologicalBasis_image`,
  `Homeomorph.piWeight_eq`, `Homeomorph.topologicalWeight_eq`,
  `Homeomorph.topologicalDensity_eq`, `Homeomorph.cellularity_eq`,
  `Homeomorph.cellularityHat_eq`: homeomorphism transfer of cellular families and topological bases,
  and homeomorphism invariance of $\pi w$, $w$, $d$, $c$, and $\hat{c}$.
- `TopologicalSpace.isCellularFamily_pair_real`,
  `TopologicalSpace.not_isCellularFamily_pair_real`,
  `TopologicalSpace.cellularity_cocountableSetNat`: domain-authentic witnesses on $\mathbb{R}$ and
  `TopologicalSpace.CocountableSetNat`.

## Source correspondence

- Definition:
  `TopologicalSpace.piWeight`, `TopologicalSpace.piWeight_def`,
  `TopologicalSpace.topologicalWeight`, `TopologicalSpace.topologicalWeight_def`,
  `TopologicalSpace.topologicalDensity`, `TopologicalSpace.topologicalDensity_def`,
  `TopologicalSpace.IsCellularFamily`, `TopologicalSpace.isCellularFamily_iff`,
  `TopologicalSpace.IsCellularFamily.isOpen`, `TopologicalSpace.IsCellularFamily.nonempty`,
  `TopologicalSpace.IsCellularFamily.pairwiseDisjoint`, `TopologicalSpace.IsCellularFamily.mono`,
  `TopologicalSpace.isCellularFamily_empty`,
  `TopologicalSpace.cellularity`, `TopologicalSpace.cellularity_def`,
  `TopologicalSpace.cellularityHat`, `TopologicalSpace.cellularityHat_def`,
  `TopologicalSpace.isCellularFamily_pair_real`, `TopologicalSpace.not_isCellularFamily_pair_real`
- Theorem:
  `TopologicalSpace.bddBelow_piWeight_set`, `TopologicalSpace.nonempty_piWeight_set`,
  `TopologicalSpace.bddBelow_topologicalWeight_set`,
  `TopologicalSpace.nonempty_topologicalWeight_set`,
  `TopologicalSpace.bddBelow_topologicalDensity_set`,
  `TopologicalSpace.nonempty_topologicalDensity_set`,
  `TopologicalSpace.bddBelow_cellularity_set`, `TopologicalSpace.nonempty_cellularity_set`,
  `TopologicalSpace.bddAbove_cellularity_set`,
  `TopologicalSpace.bddBelow_cellularityHat_set`, `TopologicalSpace.nonempty_cellularityHat_set`,
  `TopologicalSpace.piWeight_le_card_of_isPiBase`,
  `TopologicalSpace.exists_isPiBase_card_eq_piWeight`,
  `TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis`,
  `TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight`,
  `TopologicalSpace.topologicalDensity_le_card_of_dense`,
  `TopologicalSpace.exists_dense_card_eq_topologicalDensity`,
  `TopologicalSpace.card_le_cellularity_of_isCellularFamily`,
  `TopologicalSpace.topologicalDensity_le_piWeight`,
  `TopologicalSpace.piWeight_le_topologicalWeight`,
  `TopologicalSpace.cellularity_le_cellularityHat`,
  `TopologicalSpace.cellularity_le_piWeight`,
  `TopologicalSpace.topologicalWeight_of_isEmpty`, `TopologicalSpace.piWeight_of_isEmpty`,
  `TopologicalSpace.topologicalDensity_of_isEmpty`, `TopologicalSpace.cellularity_of_isEmpty`,
  `TopologicalSpace.cellularityHat_of_isEmpty`,
  `TopologicalSpace.topologicalDensity_eq_zero_iff`, `TopologicalSpace.piWeight_eq_zero_iff`,
  `TopologicalSpace.topologicalWeight_eq_zero_iff`, `TopologicalSpace.cellularity_eq_zero_iff`,
  `TopologicalSpace.cellularityHat_eq_one_iff`,
  `TopologicalSpace.exists_isCellularFamily_card_eq_of_lt_cellularityHat`,
  `TopologicalSpace.not_exists_isCellularFamily_card_eq_of_cellularityHat_le`,
  `Homeomorph.isCellularFamily_image`, `Homeomorph.isCellularFamily_image_iff`,
  `Homeomorph.isTopologicalBasis_image`,
  `Homeomorph.piWeight_le`, `Homeomorph.piWeight_eq`,
  `Homeomorph.topologicalWeight_le`, `Homeomorph.topologicalWeight_eq`,
  `Homeomorph.topologicalDensity_le`, `Homeomorph.topologicalDensity_eq`,
  `Homeomorph.cellularity_le`, `Homeomorph.cellularity_eq`,
  `Homeomorph.cellularityHat_le`, `Homeomorph.cellularityHat_eq`
- Proposition:
  `TopologicalSpace.cellularity_cocountableSetNat`

## References

* Tarun Kumar Chauhan, Varun Jindal, *Cardinal Functions, Bornologies and Strong Whitney
  convergence*, arXiv:2202.02023 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section CellularFamily

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A family $\mathcal{C}$ of subsets of a topological space $X$ is a *cellular family* if every
$U \in \mathcal{C}$ is open and nonempty, and $\mathcal{C}$ is pairwise disjoint. -/
def IsCellularFamily (C : Set (Set X)) : Prop :=
  (∀ U ∈ C, IsOpen U ∧ U.Nonempty) ∧ C.Pairwise Disjoint

/-- Unfolding characterization of `TopologicalSpace.IsCellularFamily`: in a topological space $X$,
a family $\mathcal{C}$ of subsets of $X$ is cellular if and only if every member of $\mathcal{C}$ is
open and nonempty and $\mathcal{C}$ is pairwise disjoint. -/
@[simp, grind =]
lemma isCellularFamily_iff {C : Set (Set X)} :
    IsCellularFamily C ↔ (∀ U ∈ C, IsOpen U ∧ U.Nonempty) ∧ C.Pairwise Disjoint :=
  Iff.rfl

/-- In a topological space $X$, every member of a cellular family is open. -/
lemma IsCellularFamily.isOpen {C : Set (Set X)} (hC : IsCellularFamily C) {U : Set X}
    (hU : U ∈ C) : IsOpen U :=
  (hC.1 U hU).1

/-- In a topological space $X$, every member of a cellular family is nonempty. -/
lemma IsCellularFamily.nonempty {C : Set (Set X)} (hC : IsCellularFamily C) {U : Set X}
    (hU : U ∈ C) : U.Nonempty :=
  (hC.1 U hU).2

/-- In a topological space $X$, the members of a cellular family are pairwise disjoint. -/
lemma IsCellularFamily.pairwiseDisjoint {C : Set (Set X)} (hC : IsCellularFamily C) :
    C.Pairwise Disjoint :=
  hC.2

/-- In a topological space $X$, every subfamily of a cellular family is a cellular family. -/
lemma IsCellularFamily.mono {C₁ C₂ : Set (Set X)} (hC₂ : IsCellularFamily C₂) (hsub : C₁ ⊆ C₂) :
    IsCellularFamily C₁ :=
  ⟨fun U hU ↦ hC₂.1 U (hsub hU), hC₂.2.mono hsub⟩

/-- In any topological space $X$, the empty family of subsets of $X$ is a cellular family. -/
lemma isCellularFamily_empty : IsCellularFamily (∅ : Set (Set X)) :=
  ⟨fun _ h ↦ False.elim h, pairwise_empty _⟩

end CellularFamily


section CardinalInvariants

open Set Cardinal

universe u

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The *$\pi$-weight* $\pi w(X)$ of a topological space $X$ is the infimum of the cardinalities
of all $\pi$-bases for $X$. -/
noncomputable def piWeight : Cardinal.{u} :=
  sInf {#P | (P : Set (Set X)) (_ : IsPiBase P)}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.piWeight`. -/
lemma piWeight_def :
    piWeight X = sInf {#P | (P : Set (Set X)) (_ : IsPiBase P)} :=
  rfl

variable (X) in
/-- The *topological weight* $w(X)$ of a topological space $X$ is the infimum of the cardinalities
of all topological bases for $X$. -/
noncomputable def topologicalWeight : Cardinal.{u} :=
  sInf {#B | (B : Set (Set X)) (_ : IsTopologicalBasis B)}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.topologicalWeight`. -/
lemma topologicalWeight_def :
    topologicalWeight X = sInf {#B | (B : Set (Set X)) (_ : IsTopologicalBasis B)} :=
  rfl

variable (X) in
/-- The *topological density* $d(X)$ of a topological space $X$ is the infimum of the cardinalities
of all dense subsets of $X$. -/
noncomputable def topologicalDensity : Cardinal.{u} :=
  sInf {#D | (D : Set X) (_ : Dense D)}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.topologicalDensity`. -/
lemma topologicalDensity_def :
    topologicalDensity X = sInf {#D | (D : Set X) (_ : Dense D)} :=
  rfl

variable (X) in
/-- The *cellularity* $c(X)$ of a topological space $X$ is the supremum of the cardinalities of all
cellular families in $X$. -/
noncomputable def cellularity : Cardinal.{u} :=
  sSup {#C | (C : Set (Set X)) (_ : IsCellularFamily C)}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.cellularity`. -/
lemma cellularity_def :
    cellularity X = sSup {#C | (C : Set (Set X)) (_ : IsCellularFamily C)} :=
  rfl

variable (X) in
/-- The cardinal invariant $\hat{c}(X)$ of a topological space $X$ is the infimum of all cardinals
$\kappa$ such that $X$ has no cellular family of cardinality $\kappa$. -/
noncomputable def cellularityHat : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.cellularityHat`. -/
lemma cellularityHat_def :
    cellularityHat X =
      sInf {κ : Cardinal.{u} | ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ} :=
  rfl

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{P} \mid \mathcal{P} \text{ is a $\pi$-base for } X\}$ of cardinalities of
$\pi$-bases for $X$ (whose infimum is `TopologicalSpace.piWeight`) is bounded below. -/
theorem bddBelow_piWeight_set :
    BddBelow {#P | (P : Set (Set X)) (_ : IsPiBase P)} :=
  OrderBot.bddBelow _

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{P} \mid \mathcal{P} \text{ is a $\pi$-base for } X\}$ of cardinalities of
$\pi$-bases for $X$ (whose infimum is `TopologicalSpace.piWeight`) is nonempty. -/
theorem nonempty_piWeight_set :
    {#P | (P : Set (Set X)) (_ : IsPiBase P)}.Nonempty :=
  ⟨#{U : Set X | IsOpen U ∧ U.Nonempty}, {U : Set X | IsOpen U ∧ U.Nonempty},
    isPiBase_setOf_isOpen_and_nonempty, rfl⟩

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{B} \mid \mathcal{B} \text{ is a topological basis for } X\}$ of cardinalities of
topological bases for $X$ (whose infimum is `TopologicalSpace.topologicalWeight`) is bounded
below. -/
theorem bddBelow_topologicalWeight_set :
    BddBelow {#B | (B : Set (Set X)) (_ : IsTopologicalBasis B)} :=
  OrderBot.bddBelow _

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{B} \mid \mathcal{B} \text{ is a topological basis for } X\}$ of cardinalities of
topological bases for $X$ (whose infimum is `TopologicalSpace.topologicalWeight`) is nonempty. -/
theorem nonempty_topologicalWeight_set :
    {#B | (B : Set (Set X)) (_ : IsTopologicalBasis B)}.Nonempty :=
  ⟨#{U : Set X | IsOpen U}, {U : Set X | IsOpen U}, isTopologicalBasis_opens, rfl⟩

variable (X) in
/-- For any topological space $X$, the set
$\{\#D \mid D \subseteq X \text{ is dense in } X\}$ of cardinalities of dense subsets of $X$
(whose infimum is `TopologicalSpace.topologicalDensity`) is bounded below. -/
theorem bddBelow_topologicalDensity_set :
    BddBelow {#D | (D : Set X) (_ : Dense D)} :=
  OrderBot.bddBelow _

variable (X) in
/-- For any topological space $X$, the set
$\{\#D \mid D \subseteq X \text{ is dense in } X\}$ of cardinalities of dense subsets of $X$
(whose infimum is `TopologicalSpace.topologicalDensity`) is nonempty. -/
theorem nonempty_topologicalDensity_set :
    {#D | (D : Set X) (_ : Dense D)}.Nonempty :=
  ⟨#(univ : Set X), univ, dense_univ, rfl⟩

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{C} \mid \mathcal{C} \text{ is a cellular family in } X\}$ of cardinalities of
cellular families in $X$ (whose supremum is `TopologicalSpace.cellularity`) is bounded below. -/
theorem bddBelow_cellularity_set :
    BddBelow {#C | (C : Set (Set X)) (_ : IsCellularFamily C)} :=
  OrderBot.bddBelow _

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{C} \mid \mathcal{C} \text{ is a cellular family in } X\}$ of cardinalities of
cellular families in $X$ (whose supremum is `TopologicalSpace.cellularity`) is nonempty. -/
theorem nonempty_cellularity_set :
    {#C | (C : Set (Set X)) (_ : IsCellularFamily C)}.Nonempty :=
  ⟨#(∅ : Set (Set X)), ∅, isCellularFamily_empty, rfl⟩

variable (X) in
/-- For any topological space $X$, the set
$\{\#\mathcal{C} \mid \mathcal{C} \text{ is a cellular family in } X\}$ of cardinalities of
cellular families in $X$ (whose supremum is `TopologicalSpace.cellularity`) is bounded above by
$\#\mathcal{P}(X)$. -/
theorem bddAbove_cellularity_set :
    BddAbove {#C | (C : Set (Set X)) (_ : IsCellularFamily C)} := by
  refine ⟨#(Set X), ?_⟩
  rintro κ ⟨C, -, rfl⟩
  exact mk_set_le C

variable (X) in
/-- For any topological space $X$, the set
$\{\kappa \mid X \text{ has no cellular family of cardinality } \kappa\}$ (whose infimum is
`TopologicalSpace.cellularityHat`) is bounded below. -/
theorem bddBelow_cellularityHat_set :
    BddBelow {κ : Cardinal.{u} | ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ} :=
  OrderBot.bddBelow _

variable (X) in
/-- For any topological space $X$, the set
$\{\kappa \mid X \text{ has no cellular family of cardinality } \kappa\}$ (whose infimum is
`TopologicalSpace.cellularityHat`) is nonempty. -/
theorem nonempty_cellularityHat_set :
    {κ : Cardinal.{u} | ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ}.Nonempty := by
  refine ⟨2 ^ #(Set X), ?_⟩
  rintro ⟨C, -, hcard⟩
  have hle : #C ≤ #(Set X) := mk_set_le C
  have hlt : #(Set X) < 2 ^ #(Set X) := Cardinal.cantor #(Set X)
  exact not_lt_of_ge hle (hcard ▸ hlt)

/-- For any topological space $X$, if $\mathcal{P}$ is a $\pi$-base for $X$, then
$\pi w(X) \le \#\mathcal{P}$. -/
lemma piWeight_le_card_of_isPiBase {P : Set (Set X)} (hP : IsPiBase P) :
    piWeight X ≤ #P :=
  csInf_le (bddBelow_piWeight_set X) ⟨P, hP, rfl⟩

variable (X) in
/-- Every topological space $X$ has a $\pi$-base $\mathcal{P}$ realizing its $\pi$-weight
`TopologicalSpace.piWeight`. -/
theorem exists_isPiBase_card_eq_piWeight :
    ∃ P : Set (Set X), IsPiBase P ∧ #P = piWeight X :=
  let ⟨P, hP, hcard⟩ := csInf_mem (nonempty_piWeight_set X); ⟨P, hP, hcard⟩

/-- For any topological space $X$, if $\mathcal{B}$ is a topological basis for $X$, then
$w(X) \le \#\mathcal{B}$. -/
lemma topologicalWeight_le_card_of_isTopologicalBasis {B : Set (Set X)}
    (hB : IsTopologicalBasis B) :
    topologicalWeight X ≤ #B :=
  csInf_le (bddBelow_topologicalWeight_set X) ⟨B, hB, rfl⟩

variable (X) in
/-- Every topological space $X$ has a topological basis $\mathcal{B}$ realizing its topological
weight `TopologicalSpace.topologicalWeight`. -/
theorem exists_isTopologicalBasis_card_eq_topologicalWeight :
    ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = topologicalWeight X :=
  let ⟨B, hB, hcard⟩ := csInf_mem (nonempty_topologicalWeight_set X); ⟨B, hB, hcard⟩

/-- For any topological space $X$, if $D \subseteq X$ is dense in $X$, then
$d(X) \le \#D$. -/
lemma topologicalDensity_le_card_of_dense {D : Set X} (hD : Dense D) :
    topologicalDensity X ≤ #D :=
  csInf_le (bddBelow_topologicalDensity_set X) ⟨D, hD, rfl⟩

variable (X) in
/-- Every topological space $X$ has a dense subset $D \subseteq X$ realizing its topological
density `TopologicalSpace.topologicalDensity`. -/
theorem exists_dense_card_eq_topologicalDensity :
    ∃ D : Set X, Dense D ∧ #D = topologicalDensity X :=
  let ⟨D, hD, hcard⟩ := csInf_mem (nonempty_topologicalDensity_set X); ⟨D, hD, hcard⟩

/-- For any topological space $X$, if $\mathcal{C}$ is a cellular family in $X$, then
$\#\mathcal{C} \le c(X)$. -/
lemma card_le_cellularity_of_isCellularFamily {C : Set (Set X)} (hC : IsCellularFamily C) :
    #C ≤ cellularity X :=
  le_csSup (bddAbove_cellularity_set X) ⟨C, hC, rfl⟩

variable (X) in
/-- For any topological space $X$, the topological density is at most the $\pi$-weight:
$d(X) \le \pi w(X)$. -/
theorem topologicalDensity_le_piWeight :
    topologicalDensity X ≤ piWeight X := by
  obtain ⟨P, hP, hPcard⟩ := exists_isPiBase_card_eq_piWeight X
  rw [← hPcard]
  choose f hf using fun U : P ↦ hP.nonempty U.property
  have hdense : Dense (range f) := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨U, hUP, hUV⟩ := hP.exists_subset hV hVne
    exact ⟨f ⟨U, hUP⟩, hUV (hf ⟨U, hUP⟩), mem_range_self (⟨U, hUP⟩ : P)⟩
  exact (topologicalDensity_le_card_of_dense hdense).trans mk_range_le

variable (X) in
/-- For any topological space $X$, the $\pi$-weight is at most the topological weight:
$\pi w(X) \le w(X)$. -/
theorem piWeight_le_topologicalWeight :
    piWeight X ≤ topologicalWeight X := by
  obtain ⟨B, hB, hBcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  rw [← hBcard]
  have hle : #(B \ {∅} : Set (Set X)) ≤ #B := mk_le_mk_of_subset sdiff_subset
  exact (piWeight_le_card_of_isPiBase hB.isPiBase_sdiff_empty).trans hle

/-- For any topological space $X$ and cardinal $\kappa \ge \hat{c}(X)$, $X$ has no cellular family
of cardinality $\kappa$. -/
theorem not_exists_isCellularFamily_card_eq_of_cellularityHat_le {κ : Cardinal.{u}}
    (h : cellularityHat X ≤ κ) :
    ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ := by
  have hmem : cellularityHat X ∈
      {μ : Cardinal.{u} | ¬ ∃ C : Set (Set X), IsCellularFamily C ∧ #C = μ} :=
    csInf_mem (nonempty_cellularityHat_set X)
  rintro ⟨C, hC, rfl⟩
  obtain ⟨C₀, hC₀sub, hC₀card⟩ := le_mk_iff_exists_subset.mp h
  exact hmem ⟨C₀, hC.mono hC₀sub, hC₀card⟩

/-- For any topological space $X$ and cardinal $\kappa < \hat{c}(X)$, $X$ has a cellular family of
cardinality $\kappa$. -/
theorem exists_isCellularFamily_card_eq_of_lt_cellularityHat {κ : Cardinal.{u}}
    (h : κ < cellularityHat X) :
    ∃ C : Set (Set X), IsCellularFamily C ∧ #C = κ := by
  by_contra hno
  have hle : cellularityHat X ≤ κ := csInf_le (bddBelow_cellularityHat_set X) hno
  exact not_lt_of_ge hle h

variable (X) in
/-- For any topological space $X$, the cellularity $c(X)$ is at most $\hat{c}(X)$. -/
theorem cellularity_le_cellularityHat :
    cellularity X ≤ cellularityHat X := by
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  by_contra! hlt
  exact not_exists_isCellularFamily_card_eq_of_cellularityHat_le hlt.le ⟨C, hC, rfl⟩

variable (X) in
/-- For any topological space $X$, the cellularity is at most the $\pi$-weight:
$c(X) \le \pi w(X)$. -/
theorem cellularity_le_piWeight :
    cellularity X ≤ piWeight X := by
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  refine le_csInf (nonempty_piWeight_set X) ?_
  rintro μ ⟨P, hP, rfl⟩
  choose g hgP hgsub using fun V : C ↦ hP.exists_subset (hC.isOpen V.property)
      (hC.nonempty V.property)
  let φ : C → P := fun V ↦ ⟨g V, hgP V⟩
  have hφinj : Function.Injective φ := by
    intro V₁ V₂ hφeq
    have hg : g V₁ = g V₂ := congr_arg Subtype.val hφeq
    by_contra hne
    have hdisj : Disjoint V₁.val V₂.val :=
      hC.pairwiseDisjoint V₁.property V₂.property (Subtype.coe_ne_coe.mpr hne)
    rcases hP.nonempty (hgP V₁) with ⟨x, hx⟩
    have hx₁ : x ∈ V₁.val := hgsub V₁ hx
    have hx₂ : x ∈ V₂.val := hgsub V₂ (hg ▸ hx)
    exact disjoint_left.mp hdisj hx₁ hx₂
  exact mk_le_of_injective hφinj

variable (X) in
/-- The topological weight of an empty topological space is $0$. -/
@[simp]
theorem topologicalWeight_of_isEmpty [IsEmpty X] : topologicalWeight X = 0 :=
  nonpos_iff_eq_zero.mp <| (topologicalWeight_le_card_of_isTopologicalBasis (B := ∅)
    (isTopologicalBasis_of_isOpen_of_nhds (by simp) fun x ↦ isEmptyElim x)).trans (by simp)

variable (X) in
/-- The $\pi$-weight of an empty topological space is $0$. -/
@[simp]
theorem piWeight_of_isEmpty [IsEmpty X] : piWeight X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (piWeight_le_topologicalWeight X).trans_eq (topologicalWeight_of_isEmpty X)

variable (X) in
/-- The topological density of an empty topological space is $0$. -/
@[simp]
theorem topologicalDensity_of_isEmpty [IsEmpty X] : topologicalDensity X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (topologicalDensity_le_piWeight X).trans_eq (piWeight_of_isEmpty X)

variable (X) in
/-- The cellularity of an empty topological space is $0$. -/
@[simp]
theorem cellularity_of_isEmpty [IsEmpty X] : cellularity X = 0 :=
  nonpos_iff_eq_zero.mp <| (cellularity_le_piWeight X).trans_eq (piWeight_of_isEmpty X)

variable (X) in
/-- In an empty topological space $X$, the cardinal invariant $\hat{c}(X)$ equals $1$. -/
@[simp]
theorem cellularityHat_of_isEmpty [IsEmpty X] : cellularityHat X = 1 := by
  refine le_antisymm (csInf_le (bddBelow_cellularityHat_set X) ?_) ?_
  · rintro ⟨C, hC, hcard⟩
    obtain ⟨⟨U, hUC⟩⟩ := mk_ne_zero_iff.mp (hcard.trans_ne one_ne_zero)
    obtain ⟨x, -⟩ := hC.nonempty hUC
    exact isEmptyElim x
  · rw [Cardinal.one_le_iff_ne_zero]
    intro h0
    exact not_exists_isCellularFamily_card_eq_of_cellularityHat_le h0.le
      ⟨∅, isCellularFamily_empty, by simp⟩

variable (X) in
/-- The topological density $d(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp]
theorem topologicalDensity_eq_zero_iff : topologicalDensity X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ topologicalDensity_of_isEmpty X⟩
  obtain ⟨D, hD, hcard⟩ := exists_dense_card_eq_topologicalDensity X
  obtain ⟨y, -, hyD⟩ := hD.inter_open_nonempty univ isOpen_univ ⟨x, mem_univ x⟩
  exact (mk_eq_zero_iff.mp (h ▸ hcard)).false ⟨y, hyD⟩

variable (X) in
/-- The $\pi$-weight $\pi w(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp]
theorem piWeight_eq_zero_iff : piWeight X = 0 ↔ IsEmpty X :=
  ⟨fun h ↦ (topologicalDensity_eq_zero_iff X).mp <|
    nonpos_iff_eq_zero.mp ((topologicalDensity_le_piWeight X).trans_eq h),
    fun _ ↦ piWeight_of_isEmpty X⟩

variable (X) in
/-- The topological weight $w(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp]
theorem topologicalWeight_eq_zero_iff : topologicalWeight X = 0 ↔ IsEmpty X :=
  ⟨fun h ↦ (piWeight_eq_zero_iff X).mp <|
    nonpos_iff_eq_zero.mp ((piWeight_le_topologicalWeight X).trans_eq h),
    fun _ ↦ topologicalWeight_of_isEmpty X⟩

private lemma isCellularFamily_singleton_univ (x : X) :
    IsCellularFamily ({univ} : Set (Set X)) :=
  ⟨fun _ hU ↦ mem_singleton_iff.mp hU ▸ ⟨isOpen_univ, ⟨x, mem_univ x⟩⟩,
    pairwise_singleton _ _⟩

variable (X) in
/-- The cellularity $c(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp]
theorem cellularity_eq_zero_iff : cellularity X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ cellularity_of_isEmpty X⟩
  have h1 : (1 : Cardinal.{u}) ≤ 0 := by
    simpa using (card_le_cellularity_of_isCellularFamily
      (isCellularFamily_singleton_univ x)).trans_eq h
  exact not_le_of_gt zero_lt_one h1

variable (X) in
/-- For any topological space $X$, $\hat{c}(X) = 1$ if and only if $X$ is empty. -/
@[simp]
theorem cellularityHat_eq_one_iff : cellularityHat X = 1 ↔ IsEmpty X :=
  ⟨fun h ↦ ⟨fun x ↦ not_exists_isCellularFamily_card_eq_of_cellularityHat_le h.le
    ⟨{univ}, isCellularFamily_singleton_univ x, mk_singleton univ⟩⟩,
    fun _ ↦ cellularityHat_of_isEmpty X⟩

end CardinalInvariants


section Witnesses

open Set Cardinal

/-- Non-vacuity witness for `TopologicalSpace.IsCellularFamily` on the real line $\mathbb{R}$: the
pair of disjoint open intervals $\{(0, 1), (1, 2)\}$ is a cellular family. -/
theorem isCellularFamily_pair_real :
    IsCellularFamily ({Set.Ioo (0 : ℝ) 1, Set.Ioo 1 2} : Set (Set ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro U (rfl | rfl)
    · exact ⟨isOpen_Ioo, ⟨1 / 2, by norm_num⟩⟩
    · exact ⟨isOpen_Ioo, ⟨3 / 2, by norm_num⟩⟩
  · rw [pairwise_insert_of_symm]
    refine ⟨pairwise_singleton _ _, ?_⟩
    rintro U hU -
    rw [mem_singleton_iff] at hU
    subst hU
    exact disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt.mpr (le_of_lt hx₁.2) hx₂.1

/-- Non-tautology witness for `TopologicalSpace.IsCellularFamily` on the real line $\mathbb{R}$:
the overlapping open intervals $\{(0, 2), (1, 3)\}$ do not form a cellular family. -/
theorem not_isCellularFamily_pair_real :
    ¬ IsCellularFamily ({Set.Ioo (0 : ℝ) 2, Set.Ioo 1 3} : Set (Set ℝ)) := by
  intro h
  have hne : Set.Ioo (0 : ℝ) 2 ≠ Set.Ioo 1 3 := by
    intro heq
    have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
    rw [heq] at hmem
    linarith [hmem.1]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 2) (Set.Ioo 1 3) :=
    h.pairwiseDisjoint (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) hne
  have h1 : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
  have h2 : (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 3 := by norm_num
  exact disjoint_left.mp hdisj h1 h2

/-- Non-degeneracy witness on the uncountable cocountable space
`TopologicalSpace.CocountableSetNat`: its cellularity equals $1$, since `{Set.univ}` is cellular of
cardinality $1$ while no two nonempty open subsets are disjoint. -/
theorem cellularity_cocountableSetNat : cellularity CocountableSetNat = 1 := by
  refine le_antisymm ?_ ?_
  · rw [cellularity_def]
    refine csSup_le (nonempty_cellularity_set CocountableSetNat) ?_
    rintro κ ⟨C, hC, rfl⟩
    have hsub : C.Subsingleton := fun U₁ hU₁ U₂ hU₂ ↦ by
      by_contra hne
      exact not_disjoint_of_isOpen_nonempty_cocountableSetNat
        (hC.isOpen hU₁) (hC.nonempty hU₁) (hC.isOpen hU₂) (hC.nonempty hU₂)
        (hC.pairwiseDisjoint hU₁ hU₂ hne)
    exact mk_le_one_iff_set_subsingleton.mpr hsub
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty CocountableSetNat)
    simpa using card_le_cellularity_of_isCellularFamily (isCellularFamily_singleton_univ x₀)

end Witnesses

end TopologicalSpace


namespace Homeomorph

section Transfer

open _root_.Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
maps a cellular family in $X$ to a cellular family in $Y$. -/
theorem isCellularFamily_image (e : X ≃ₜ Y) {C : Set (Set X)} (hC : IsCellularFamily C) :
    IsCellularFamily ((Set.image e) '' C) := by
  refine ⟨fun U hU ↦ ?_, fun U hU V hV hne ↦ ?_⟩
  · rcases hU with ⟨U₀, hU₀, rfl⟩
    exact ⟨e.isOpenMap U₀ (hC.isOpen hU₀), (hC.nonempty hU₀).image e⟩
  · rcases hU with ⟨U₀, hU₀, rfl⟩
    rcases hV with ⟨V₀, hV₀, rfl⟩
    have hne₀ : U₀ ≠ V₀ := fun h ↦ hne (congr_arg (Set.image e) h)
    exact disjoint_image_of_injective e.injective (hC.pairwiseDisjoint hU₀ hV₀ hne₀)

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the direct
image of a family $\mathcal{C}$ of subsets of $X$ is a cellular family in $Y$ if and only if
$\mathcal{C}$ is a cellular family in $X$. -/
lemma isCellularFamily_image_iff (e : X ≃ₜ Y) {C : Set (Set X)} :
    IsCellularFamily ((Set.image e) '' C) ↔ IsCellularFamily C := by
  refine ⟨fun h ↦ ?_, e.isCellularFamily_image⟩
  have heq : (Set.image e.symm) '' ((Set.image e) '' C) = C := by
    rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]
  exact heq ▸ e.symm.isCellularFamily_image h

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$
maps a topological basis in $X$ to a topological basis in $Y$. -/
lemma isTopologicalBasis_image (e : X ≃ₜ Y) {B : Set (Set X)} (hB : IsTopologicalBasis B) :
    IsTopologicalBasis ((Set.image e) '' B) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨U₀, hU₀, rfl⟩
    exact e.isOpenMap U₀ (hB.isOpen hU₀)
  · intro y V hyV hVopen
    have hpre : IsOpen (e ⁻¹' V) := hVopen.preimage e.continuous
    have hxpre : e.symm y ∈ e ⁻¹' V := by simpa using hyV
    obtain ⟨U₀, hU₀B, hxU₀, hU₀sub⟩ := hB.exists_subset_of_mem_open hxpre hpre
    refine ⟨e '' U₀, mem_image_of_mem _ hU₀B, ?_, ?_⟩
    · exact ⟨e.symm y, hxU₀, e.apply_symm_apply y⟩
    · rwa [image_subset_iff]

end Transfer


section CardinalInvariance

open _root_.Set TopologicalSpace Cardinal

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the
$\pi$-weights satisfy $\pi w(Y) \le \pi w(X)$. -/
lemma piWeight_le (e : X ≃ₜ Y) : piWeight Y ≤ piWeight X := by
  rw [piWeight_def X]
  refine le_csInf (nonempty_piWeight_set X) ?_
  rintro κ ⟨P, hP, rfl⟩
  have himg : IsPiBase ((Set.image e) '' P) := e.isPiBase_image_iff.mpr hP
  have hcard : #((Set.image e) '' P) = #P := mk_image_eq e.injective.image_injective
  exact hcard ▸ piWeight_le_card_of_isPiBase himg

/-- Homeomorphic topological spaces $X$ and $Y$ have equal $\pi$-weight. -/
theorem piWeight_eq (e : X ≃ₜ Y) : piWeight X = piWeight Y :=
  le_antisymm e.symm.piWeight_le e.piWeight_le

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the
topological weights satisfy $w(Y) \le w(X)$. -/
lemma topologicalWeight_le (e : X ≃ₜ Y) : topologicalWeight Y ≤ topologicalWeight X := by
  rw [topologicalWeight_def X]
  refine le_csInf (nonempty_topologicalWeight_set X) ?_
  rintro κ ⟨B, hB, rfl⟩
  have himg : IsTopologicalBasis ((Set.image e) '' B) := e.isTopologicalBasis_image hB
  have hcard : #((Set.image e) '' B) = #B := mk_image_eq e.injective.image_injective
  exact hcard ▸ topologicalWeight_le_card_of_isTopologicalBasis himg

/-- Homeomorphic topological spaces $X$ and $Y$ have equal topological weight. -/
theorem topologicalWeight_eq (e : X ≃ₜ Y) : topologicalWeight X = topologicalWeight Y :=
  le_antisymm e.symm.topologicalWeight_le e.topologicalWeight_le

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the
topological densities satisfy $d(Y) \le d(X)$. -/
lemma topologicalDensity_le (e : X ≃ₜ Y) : topologicalDensity Y ≤ topologicalDensity X := by
  obtain ⟨D, hD, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  rw [← hDcard]
  have himg : Dense (e '' D) := e.surjective.denseRange.dense_image e.continuous hD
  have hcard : #(e '' D) = #D := mk_image_eq e.injective
  exact hcard ▸ topologicalDensity_le_card_of_dense himg

/-- Homeomorphic topological spaces $X$ and $Y$ have equal topological density. -/
theorem topologicalDensity_eq (e : X ≃ₜ Y) : topologicalDensity X = topologicalDensity Y :=
  le_antisymm e.symm.topologicalDensity_le e.topologicalDensity_le

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the
cellularities satisfy $c(X) \le c(Y)$. -/
lemma cellularity_le (e : X ≃ₜ Y) : cellularity X ≤ cellularity Y := by
  rw [cellularity_def X]
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro κ ⟨C, hC, rfl⟩
  have himg : IsCellularFamily ((Set.image e) '' C) := e.isCellularFamily_image_iff.mpr hC
  have hcard : #((Set.image e) '' C) = #C := mk_image_eq e.injective.image_injective
  exact hcard ▸ card_le_cellularity_of_isCellularFamily himg

/-- Homeomorphic topological spaces $X$ and $Y$ have equal cellularity. -/
theorem cellularity_eq (e : X ≃ₜ Y) : cellularity X = cellularity Y :=
  le_antisymm e.cellularity_le e.symm.cellularity_le

/-- Under a homeomorphism $e : X \simeq_t Y$ between topological spaces $X$ and $Y$, the cardinal
invariants $\hat{c}$ satisfy $\hat{c}(X) \le \hat{c}(Y)$. -/
lemma cellularityHat_le (e : X ≃ₜ Y) : cellularityHat X ≤ cellularityHat Y := by
  rw [cellularityHat_def X, cellularityHat_def Y]
  refine le_csInf (nonempty_cellularityHat_set Y) ?_
  rintro κ hno
  refine csInf_le (bddBelow_cellularityHat_set X) ?_
  rintro ⟨C, hC, rfl⟩
  refine hno ⟨(Set.image e) '' C, e.isCellularFamily_image hC, ?_⟩
  exact mk_image_eq e.injective.image_injective

/-- Homeomorphic topological spaces $X$ and $Y$ have equal cardinal invariant $\hat{c}$. -/
theorem cellularityHat_eq (e : X ≃ₜ Y) : cellularityHat X = cellularityHat Y :=
  le_antisymm e.cellularityHat_le e.symm.cellularityHat_le

end CardinalInvariance

end Homeomorph
