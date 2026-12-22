module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Jordan Enclosure, Tripartition, and Nested Jordan Annuli

Building on `TauCeti.filledHull`, `TauCeti.IsJordanCurve`, `TauCeti.IsJordanDomain`, and the
Carathéodory–Schoenflies theorem, this module develops the complementary-domain tripartition of
planar Jordan curves, regular openness, path-separation criteria, the bijection between Jordan
domains and Jordan curves, unconditional idempotence of `TauCeti.filledHull`, the partial order of
planar enclosure and strict Lebesgue area monotonicity, the three-way disjoint-curve trichotomy,
ambient homeomorphism invariance on $\mathbb{C}$, mutual centered Schoenflies equivalence, and the
connectedness and frontier topology of nested Jordan annuli.

## Main declarations

- `TauCeti.jordanInside`, `TauCeti.jordanOutside`, `TauCeti.JordanSeparates`,
  `TauCeti.JordanEncloses`, `TauCeti.JordanStrictlyEncloses`, `TauCeti.jordanAnnulus`.
- `TauCeti.IsJordanCurve.interior_closure_jordanInside`,
  `TauCeti.IsJordanCurve.interior_closure_jordanOutside`,
  `TauCeti.IsJordanCurve.jordanSeparates_iff_connectedComponentIn_ne`,
  `TauCeti.IsJordanCurve.jordanSeparates_iff_not_joinedIn_compl`,
  `TauCeti.IsJordanCurve.jordanSeparates_iff_forall_path_inter_nonempty`,
  `TauCeti.jordanDomainEquivJordanCurve`.
- `TauCeti.filledHull_filledHull`, `TauCeti.subset_filledHull_iff`,
  `TauCeti.jordanEncloses_iff_filledHull_subset`, `TauCeti.IsJordanCurve.jordanEncloses_antisymm`,
  `TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside`,
  `TauCeti.JordanStrictlyEncloses.volume_real_jordanInside_lt`,
  `TauCeti.IsJordanCurve.disjoint_trichotomy`,
  `TauCeti.IsJordanCurve.disjoint_trichotomy_exclusive`.
- `TauCeti.isBounded_image_homeomorph_complex`, `TauCeti.image_filledHull_homeomorph`,
  `TauCeti.image_jordanInside_homeomorph`, `TauCeti.image_jordanOutside_homeomorph`,
  `TauCeti.image_jordanAnnulus_homeomorph`,
  `TauCeti.IsJordanCurve.exists_homeomorph_of_mem_jordanInside`,
  `TauCeti.JordanStrictlyEncloses.isConnected_jordanAnnulus`,
  `TauCeti.JordanStrictlyEncloses.isPathConnected_jordanAnnulus`,
  `TauCeti.JordanStrictlyEncloses.closure_jordanAnnulus`,
  `TauCeti.JordanStrictlyEncloses.frontier_jordanAnnulus`.

## References

* Fabio Nunes da Silva, Keti Tenenblat, *Soliton Solutions to the Curve Shortening Flow on the
  2-dimensional hyperbolic plane*, arXiv:2101.07916 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Bornology Function MeasureTheory Metric Set Topology
open scoped ENNReal

/-! ### Inside, outside, point separation, enclosure, and Jordan annuli -/

section DefsAndBasicSetIdentities

/-- The **Jordan inside** $\mathrm{Int}(C) = \widehat{C} \setminus C$ of a planar subset $C
\subseteq \mathbb{C}$: the union of all bounded connected components of $\mathbb{C} \setminus C$. -/
noncomputable def jordanInside (C : Set ℂ) : Set ℂ :=
  filledHull C \ C

/-- Explicit unfolding of `TauCeti.jordanInside`. -/
theorem jordanInside_def (C : Set ℂ) : jordanInside C = filledHull C \ C := by rfl

/-- Membership characterization for `TauCeti.jordanInside`. -/
@[simp, grind =]
theorem mem_jordanInside_iff {C : Set ℂ} {z : ℂ} : z ∈ jordanInside C ↔ z ∈ filledHull C ∧ z ∉ C :=
  Iff.rfl

/-- Every point of `TauCeti.jordanInside` belongs to `TauCeti.filledHull`. -/
theorem jordanInside_subset_filledHull (C : Set ℂ) : jordanInside C ⊆ filledHull C := sdiff_subset

/-- The Jordan inside $\mathrm{Int}(C)$ is disjoint from $C$. -/
theorem disjoint_jordanInside_self (C : Set ℂ) : Disjoint (jordanInside C) C :=
  disjoint_sdiff_self_left

/-- The Jordan inside of the empty subset of $\mathbb{C}$ is empty. -/
@[simp]
theorem jordanInside_empty : jordanInside ∅ = ∅ := by
  rw [jordanInside_def, filledHull_empty, empty_sdiff]

/-- The **Jordan outside** $\mathrm{Ext}(C) = \mathbb{C} \setminus \widehat{C}$ of a planar
subset $C \subseteq \mathbb{C}$: the set of points whose connected component in $\mathbb{C}
\setminus C$ is unbounded. -/
noncomputable def jordanOutside (C : Set ℂ) : Set ℂ :=
  (filledHull C)ᶜ

/-- Explicit unfolding of `TauCeti.jordanOutside`. -/
theorem jordanOutside_def (C : Set ℂ) : jordanOutside C = (filledHull C)ᶜ := by rfl

/-- Membership characterization for `TauCeti.jordanOutside`. -/
@[simp, grind =]
theorem mem_jordanOutside_iff {C : Set ℂ} {z : ℂ} : z ∈ jordanOutside C ↔ z ∉ filledHull C :=
  Iff.rfl

/-- Every point of `TauCeti.jordanOutside` lies in the complement $C^c$. -/
theorem jordanOutside_subset_compl (C : Set ℂ) : jordanOutside C ⊆ Cᶜ :=
  compl_subset_compl.mpr subset_filledHull

/-- Every subset $C \subseteq \mathbb{C}$ is disjoint from its Jordan outside $\mathrm{Ext}(C)$. -/
theorem disjoint_self_jordanOutside (C : Set ℂ) : Disjoint C (jordanOutside C) :=
  disjoint_compl_right.mono_left subset_filledHull

/-- For every subset $C \subseteq \mathbb{C}$, $\mathrm{Int}(C)$ and $\mathrm{Ext}(C)$ are
disjoint. -/
theorem disjoint_jordanInside_jordanOutside (C : Set ℂ) :
    Disjoint (jordanInside C) (jordanOutside C) := disjoint_compl_right.mono_left sdiff_subset

/-- The Jordan outside of the empty subset of $\mathbb{C}$ is $\mathbb{C}$. -/
@[simp]
theorem jordanOutside_empty : jordanOutside ∅ = Set.univ := by
  rw [jordanOutside_def, filledHull_empty, compl_empty]

/-- For every planar subset $C \subseteq \mathbb{C}$, $\mathrm{Int}(C) \cup C = \widehat{C}$. -/
@[simp]
theorem jordanInside_union_self (C : Set ℂ) : jordanInside C ∪ C = filledHull C :=
  sdiff_union_of_subset subset_filledHull

/-- For every planar subset $C \subseteq \mathbb{C}$, $C \cup \mathrm{Ext}(C) = \mathbb{C}
\setminus \mathrm{Int}(C)$. -/
theorem self_union_jordanOutside (C : Set ℂ) : C ∪ jordanOutside C = (jordanInside C)ᶜ := by
  ext z
  simp only [mem_union, mem_jordanOutside_iff, mem_compl_iff, mem_jordanInside_iff]
  tauto

/-- For every planar subset $C \subseteq \mathbb{C}$, $\mathrm{Int}(C) \cup \mathrm{Ext}(C) =
\mathbb{C} \setminus C$. -/
theorem jordanInside_union_jordanOutside (C : Set ℂ) : jordanInside C ∪ jordanOutside C = Cᶜ := by
  ext z
  simp only [mem_union, mem_jordanInside_iff, mem_jordanOutside_iff, mem_compl_iff]
  refine ⟨fun h ↦ h.elim And.right fun hzH hzC ↦ hzH (subset_filledHull hzC), fun hzC ↦ ?_⟩
  by_cases hzH : z ∈ filledHull C
  · exact Or.inl ⟨hzH, hzC⟩
  · exact Or.inr hzH

/-- Every planar subset $C \subseteq \mathbb{C}$ partitions $\mathbb{C}$ into $\mathrm{Int}(C)$,
$C$, and $\mathrm{Ext}(C)$. -/
theorem jordanInside_union_self_union_jordanOutside (C : Set ℂ) :
    jordanInside C ∪ C ∪ jordanOutside C = Set.univ := by
  rw [jordanInside_union_self, jordanOutside_def, union_compl_self]

/-- A subset $C \subseteq \mathbb{C}$ **Jordan-separates** two points $z, w \in \mathbb{C}$ when
one of $z, w$ belongs to $\mathrm{Int}(C)$ and the other belongs to $\mathrm{Ext}(C)$. -/
def JordanSeparates (C : Set ℂ) (z w : ℂ) : Prop :=
  (z ∈ jordanInside C ∧ w ∈ jordanOutside C) ∨ (z ∈ jordanOutside C ∧ w ∈ jordanInside C)

/-- Explicit unfolding of `TauCeti.JordanSeparates`. -/
theorem jordanSeparates_def (C : Set ℂ) (z w : ℂ) :
    JordanSeparates C z w ↔
      (z ∈ jordanInside C ∧ w ∈ jordanOutside C) ∨
        (z ∈ jordanOutside C ∧ w ∈ jordanInside C) := Iff.rfl

/-- Characterization of `TauCeti.JordanSeparates` by opposite membership in inside and outside. -/
@[simp, grind =]
theorem jordanSeparates_iff {C : Set ℂ} {z w : ℂ} :
    JordanSeparates C z w ↔
      (z ∈ jordanInside C ∧ w ∈ jordanOutside C) ∨
        (z ∈ jordanOutside C ∧ w ∈ jordanInside C) := Iff.rfl

/-- Symmetry of `TauCeti.JordanSeparates`. -/
@[symm]
theorem JordanSeparates.symm {C : Set ℂ} {z w : ℂ} (h : JordanSeparates C z w) :
    JordanSeparates C w z := h.elim (fun ⟨hz, hw⟩ ↦ Or.inr ⟨hw, hz⟩) fun ⟨hz, hw⟩ ↦ Or.inl ⟨hw, hz⟩

/-- Point-order commutativity of `TauCeti.JordanSeparates`. -/
theorem jordanSeparates_comm {C : Set ℂ} {z w : ℂ} :
    JordanSeparates C z w ↔ JordanSeparates C w z := ⟨JordanSeparates.symm, JordanSeparates.symm⟩

/-- No planar subset Jordan-separates a point from itself. -/
theorem not_jordanSeparates_self (C : Set ℂ) (z : ℂ) : ¬ JordanSeparates C z z := by
  rintro (⟨hzI, hzO⟩ | ⟨hzO, hzI⟩) <;>
    exact disjoint_left.mp (disjoint_jordanInside_jordanOutside C) hzI hzO

/-- If `JordanSeparates C z w`, then `z` does not belong to `C`. -/
theorem JordanSeparates.notMem_left {C : Set ℂ} {z w : ℂ} (h : JordanSeparates C z w) : z ∉ C :=
  h.elim (fun ⟨hz, _⟩ ↦ hz.2) fun ⟨hz, _⟩ ↦ jordanOutside_subset_compl C hz

/-- If `JordanSeparates C z w`, then `w` does not belong to `C`. -/
theorem JordanSeparates.notMem_right {C : Set ℂ} {z w : ℂ} (h : JordanSeparates C z w) : w ∉ C :=
  h.symm.notMem_left

/-- Planar enclosure: `JordanEncloses C₁ C₂` holds when `C₂` encloses `C₁` (that is, `C₁` is
enclosed by `C₂`), defined by $C_1 \subseteq \widehat{C_2}$. Note the subset-aligned argument
order: the enclosed set `C₁` comes first and the enclosing set `C₂` comes second. -/
def JordanEncloses (C₁ C₂ : Set ℂ) : Prop :=
  C₁ ⊆ filledHull C₂

/-- Explicit unfolding of `TauCeti.JordanEncloses`. -/
theorem jordanEncloses_def (C₁ C₂ : Set ℂ) : JordanEncloses C₁ C₂ ↔ C₁ ⊆ filledHull C₂ := Iff.rfl

/-- Characterization of `TauCeti.JordanEncloses` as $C_1 \subseteq \widehat{C_2}$. -/
@[simp, grind =]
theorem jordanEncloses_iff {C₁ C₂ : Set ℂ} : JordanEncloses C₁ C₂ ↔ C₁ ⊆ filledHull C₂ := Iff.rfl

/-- Strict planar enclosure: `JordanStrictlyEncloses C₁ C₂` holds when `C₂` strictly encloses
`C₁` (that is, `C₁` lies strictly inside `C₂`), defined by $C_1 \subseteq \mathrm{Int}(C_2)$. As
with `TauCeti.JordanEncloses`, the enclosed set `C₁` is the first argument and the enclosing set
`C₂` is the second. -/
def JordanStrictlyEncloses (C₁ C₂ : Set ℂ) : Prop :=
  C₁ ⊆ jordanInside C₂

/-- Explicit unfolding of `TauCeti.JordanStrictlyEncloses`. -/
theorem jordanStrictlyEncloses_def (C₁ C₂ : Set ℂ) :
    JordanStrictlyEncloses C₁ C₂ ↔ C₁ ⊆ jordanInside C₂ := Iff.rfl

/-- Characterization of `TauCeti.JordanStrictlyEncloses` as $C_1 \subseteq \mathrm{Int}(C_2)$. -/
@[simp, grind =]
theorem jordanStrictlyEncloses_iff {C₁ C₂ : Set ℂ} :
    JordanStrictlyEncloses C₁ C₂ ↔ C₁ ⊆ jordanInside C₂ := Iff.rfl

/-- Strict planar enclosure implies planar enclosure. -/
theorem JordanStrictlyEncloses.jordanEncloses {C₁ C₂ : Set ℂ}
    (h : JordanStrictlyEncloses C₁ C₂) : JordanEncloses C₁ C₂ :=
  h.trans (jordanInside_subset_filledHull C₂)

/-- Strict planar enclosure implies disjointness of the two sets. -/
theorem JordanStrictlyEncloses.disjoint {C₁ C₂ : Set ℂ}
    (h : JordanStrictlyEncloses C₁ C₂) : Disjoint C₁ C₂ :=
  (disjoint_jordanInside_self C₂).mono_left h

/-- For arbitrary subsets $C_1, C_2 \subseteq \mathbb{C}$, $C_2$ strictly encloses $C_1$ if and
only if $C_2$ encloses $C_1$ and $C_1 \cap C_2 = \emptyset$. -/
theorem jordanStrictlyEncloses_iff_jordanEncloses_and_disjoint {C₁ C₂ : Set ℂ} :
    JordanStrictlyEncloses C₁ C₂ ↔ JordanEncloses C₁ C₂ ∧ Disjoint C₁ C₂ := subset_sdiff

/-- The **Jordan annulus** $\mathrm{Ann}(C_1, C_2) = \mathrm{Int}(C_2) \setminus \widehat{C_1}$
bounded internally by $C_1$ and externally by $C_2$. -/
noncomputable def jordanAnnulus (C₁ C₂ : Set ℂ) : Set ℂ :=
  jordanInside C₂ \ filledHull C₁

/-- Explicit unfolding of `TauCeti.jordanAnnulus`. -/
theorem jordanAnnulus_def (C₁ C₂ : Set ℂ) :
    jordanAnnulus C₁ C₂ = jordanInside C₂ \ filledHull C₁ := by rfl

/-- Intersection presentation $\mathrm{Ann}(C_1, C_2) = \mathrm{Int}(C_2) \cap \mathrm{Ext}(C_1)$
of `TauCeti.jordanAnnulus`. -/
theorem jordanAnnulus_eq_inter (C₁ C₂ : Set ℂ) :
    jordanAnnulus C₁ C₂ = jordanInside C₂ ∩ jordanOutside C₁ := by rfl

/-- Membership characterization for `TauCeti.jordanAnnulus`. -/
@[simp, grind =]
theorem mem_jordanAnnulus_iff {C₁ C₂ : Set ℂ} {z : ℂ} :
    z ∈ jordanAnnulus C₁ C₂ ↔ z ∈ jordanInside C₂ ∧ z ∉ filledHull C₁ := Iff.rfl

/-- Every point of `TauCeti.jordanAnnulus` lies in `jordanInside` of the outer set. -/
theorem jordanAnnulus_subset_jordanInside (C₁ C₂ : Set ℂ) : jordanAnnulus C₁ C₂ ⊆ jordanInside C₂ :=
  sdiff_subset

end DefsAndBasicSetIdentities

/-! ### Planar tripartition, regular openness, path separation, and Jordan domains -/

section TripartitionAndJordanDomains

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
nonempty. -/
theorem IsJordanCurve.jordanInside_nonempty {C : Set ℂ} (hC : IsJordanCurve C) :
    (jordanInside C).Nonempty := hC.nonempty_filledHull_sdiff

/-- The Jordan outside $\mathrm{Ext}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
nonempty. -/
theorem IsJordanCurve.jordanOutside_nonempty {C : Set ℂ} (hC : IsJordanCurve C) :
    (jordanOutside C).Nonempty := nonempty_compl_filledHull hC.isCompact.isBounded

/-- For every closed subset $K \subseteq \mathbb{C}$, $\mathrm{Int}(K)$ is open. -/
theorem _root_.IsClosed.isOpen_jordanInside {K : Set ℂ} (hK : IsClosed K) :
    IsOpen (jordanInside K) := hK.isOpen_filledHull_sdiff

/-- For every closed subset $K \subseteq \mathbb{C}$, $\mathrm{Ext}(K)$ is open. -/
theorem _root_.IsClosed.isOpen_jordanOutside {K : Set ℂ} (hK : IsClosed K) :
    IsOpen (jordanOutside K) := hK.isClosed_filledHull.isOpen_compl

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is open
in $\mathbb{C}$. -/
theorem IsJordanCurve.isOpen_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsOpen (jordanInside C) := hC.isClosed.isOpen_jordanInside

/-- The Jordan outside $\mathrm{Ext}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
open in $\mathbb{C}$. -/
theorem IsJordanCurve.isOpen_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsOpen (jordanOutside C) := hC.isClosed.isOpen_jordanOutside

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
connected. -/
theorem IsJordanCurve.isConnected_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsConnected (jordanInside C) := hC.isConnected_filledHull_sdiff

/-- The Jordan outside $\mathrm{Ext}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
connected. -/
theorem IsJordanCurve.isConnected_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsConnected (jordanOutside C) :=
  isConnected_compl_filledHull (Complex.rank_real_complex ▸ Cardinal.one_lt_two)
    hC.isCompact.isBounded

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
path-connected. -/
theorem IsJordanCurve.isPathConnected_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsPathConnected (jordanInside C) :=
  hC.isOpen_jordanInside.isConnected_iff_isPathConnected.mp hC.isConnected_jordanInside

/-- The Jordan outside $\mathrm{Ext}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
path-connected. -/
theorem IsJordanCurve.isPathConnected_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsPathConnected (jordanOutside C) :=
  hC.isOpen_jordanOutside.isConnected_iff_isPathConnected.mp hC.isConnected_jordanOutside

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
bounded. -/
theorem IsJordanCurve.isBounded_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsBounded (jordanInside C) :=
  (isBounded_filledHull.mpr hC.isCompact.isBounded).subset sdiff_subset

/-- The filled hull $\widehat{C}$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is compact. -/
theorem IsJordanCurve.isCompact_filledHull {C : Set ℂ} (hC : IsJordanCurve C) :
    IsCompact (filledHull C) :=
  Metric.isCompact_of_isClosed_isBounded hC.isClosed.isClosed_filledHull
    (isBounded_filledHull.mpr hC.isCompact.isBounded)

/-- The Jordan outside $\mathrm{Ext}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
unbounded. -/
theorem IsJordanCurve.not_isBounded_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    ¬ IsBounded (jordanOutside C) := by
  intro hb
  have huniv : filledHull C ∪ jordanOutside C = Set.univ := union_compl_self (filledHull C)
  exact NormedSpace.unbounded_univ ℝ ℂ
    (huniv ▸ (isBounded_filledHull.mpr hC.isCompact.isBounded).union hb)

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is
simply connected. -/
theorem IsJordanCurve.isSimplyConnected_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsSimplyConnected (jordanInside C) := hC.isJordanDomain_filledHull_sdiff.isSimplyConnected

/-- The frontier of $\mathrm{Int}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$ equals
$C$. -/
@[simp]
theorem IsJordanCurve.frontier_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    frontier (jordanInside C) = C := hC.frontier_filledHull_sdiff

/-- The frontier of $\mathrm{Ext}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$ equals
$C$. -/
@[simp]
theorem IsJordanCurve.frontier_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    frontier (jordanOutside C) = C := by
  rw [jordanOutside_def, frontier_compl, hC.frontier_filledHull]

/-- The closure of $\mathrm{Int}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$ is its
filled hull $\widehat{C}$. -/
@[simp]
theorem IsJordanCurve.closure_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    closure (jordanInside C) = filledHull C := hC.closure_filledHull_sdiff

/-- The closure of $\mathrm{Ext}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$ is the
complement $(\mathrm{Int}(C))^c$. -/
@[simp]
theorem IsJordanCurve.closure_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    closure (jordanOutside C) = (jordanInside C)ᶜ := hC.closure_compl_filledHull

/-- For a planar Jordan curve $C \subseteq \mathbb{C}$, $\overline{\mathrm{Ext}(C)} = C \cup
\mathrm{Ext}(C)$. -/
theorem IsJordanCurve.closure_jordanOutside_eq_union {C : Set ℂ} (hC : IsJordanCurve C) :
    closure (jordanOutside C) = C ∪ jordanOutside C := by
  rw [hC.closure_jordanOutside, self_union_jordanOutside]

/-- Regular openness of $\mathrm{Int}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$:
$\mathrm{int}(\overline{\mathrm{Int}(C)}) = \mathrm{Int}(C)$. -/
theorem IsJordanCurve.interior_closure_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    interior (closure (jordanInside C)) = jordanInside C := by
  rw [hC.closure_jordanInside]
  exact hC.interior_filledHull

/-- Regular openness of $\mathrm{Ext}(C)$ for a planar Jordan curve $C \subseteq \mathbb{C}$:
$\mathrm{int}(\overline{\mathrm{Ext}(C)}) = \mathrm{Ext}(C)$. -/
theorem IsJordanCurve.interior_closure_jordanOutside {C : Set ℂ} (hC : IsJordanCurve C) :
    interior (closure (jordanOutside C)) = jordanOutside C := by
  rw [hC.closure_jordanOutside, interior_compl, hC.closure_jordanInside]
  rfl

/-- The connected component of $z \in \mathrm{Int}(C)$ in $C^c$ is $\mathrm{Int}(C)$. -/
theorem IsJordanCurve.connectedComponentIn_compl_eq_jordanInside {C : Set ℂ}
    (hC : IsJordanCurve C) {z : ℂ} (hz : z ∈ jordanInside C) :
    connectedComponentIn Cᶜ z = jordanInside C :=
  (hC.filledHull_sdiff_eq_connectedComponentIn hz).symm

/-- The connected component of $z \in \mathrm{Ext}(C)$ in $C^c$ is $\mathrm{Ext}(C)$. -/
theorem IsJordanCurve.connectedComponentIn_compl_eq_jordanOutside {C : Set ℂ}
    (hC : IsJordanCurve C) {z : ℂ} (hz : z ∈ jordanOutside C) :
    connectedComponentIn Cᶜ z = jordanOutside C :=
  (compl_filledHull_eq_connectedComponentIn (Complex.rank_real_complex ▸ Cardinal.one_lt_two)
    hC.isCompact.isBounded hz).symm

/-- Points Jordan-separated by $C$ lie in distinct connected components of $C^c$. -/
theorem JordanSeparates.connectedComponentIn_ne {C : Set ℂ} {z w : ℂ}
    (h : JordanSeparates C z w) :
    connectedComponentIn Cᶜ z ≠ connectedComponentIn Cᶜ w := by
  intro heq
  have hwz : w ∈ connectedComponentIn Cᶜ z := heq ▸ mem_connectedComponentIn h.notMem_right
  have hiff := mem_filledHull_iff_of_mem_connectedComponentIn hwz
  rcases h with ⟨hzI, hwO⟩ | ⟨hzO, hwI⟩
  · exact hwO (hiff.mpr hzI.1)
  · exact hzO (hiff.mp hwI.1)

/-- For a planar Jordan curve $C \subseteq \mathbb{C}$ and points $z, w \notin C$, $C$
Jordan-separates $z$ and $w$ if and only if $z$ and $w$ lie in distinct connected components of
$\mathbb{C} \setminus C$. -/
theorem IsJordanCurve.jordanSeparates_iff_connectedComponentIn_ne {C : Set ℂ}
    (hC : IsJordanCurve C) {z w : ℂ} (hz : z ∉ C) (hw : w ∉ C) :
    JordanSeparates C z w ↔ connectedComponentIn Cᶜ z ≠ connectedComponentIn Cᶜ w := by
  refine ⟨JordanSeparates.connectedComponentIn_ne, fun hne ↦ ?_⟩
  have hz' : z ∈ jordanInside C ∨ z ∈ jordanOutside C := by
    have hmem : z ∈ Cᶜ := hz
    rwa [← jordanInside_union_jordanOutside] at hmem
  have hw' : w ∈ jordanInside C ∨ w ∈ jordanOutside C := by
    have hmem : w ∈ Cᶜ := hw
    rwa [← jordanInside_union_jordanOutside] at hmem
  rcases hz' with hzI | hzO <;> rcases hw' with hwI | hwO
  · exact (hne <| (hC.connectedComponentIn_compl_eq_jordanInside hzI).trans
      (hC.connectedComponentIn_compl_eq_jordanInside hwI).symm).elim
  · exact Or.inl ⟨hzI, hwO⟩
  · exact Or.inr ⟨hzO, hwI⟩
  · exact (hne <| (hC.connectedComponentIn_compl_eq_jordanOutside hzO).trans
      (hC.connectedComponentIn_compl_eq_jordanOutside hwO).symm).elim

/-- For a planar Jordan curve $C \subseteq \mathbb{C}$ and points $z, w \notin C$, $C$
Jordan-separates $z$ and $w$ if and only if $z$ and $w$ are not joined by a path inside
$\mathbb{C} \setminus C$. -/
theorem IsJordanCurve.jordanSeparates_iff_not_joinedIn_compl {C : Set ℂ}
    (hC : IsJordanCurve C) {z w : ℂ} (hz : z ∉ C) (hw : w ∉ C) :
    JordanSeparates C z w ↔ ¬ JoinedIn Cᶜ z w := by
  rw [hC.jordanSeparates_iff_connectedComponentIn_ne hz hw]
  refine ⟨fun hne ⟨γ, hγ⟩ ↦ hne (connectedComponentIn_eq <|
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.mpr hγ) ⟨1, γ.target⟩), fun hnot heq ↦ hnot ?_⟩
  have hwz : w ∈ connectedComponentIn Cᶜ z := heq ▸ mem_connectedComponentIn hw
  exact (hC.isClosed.isOpen_compl.joinedIn_of_mem_connectedComponentIn hwz).mono
    (connectedComponentIn_subset Cᶜ z)

/-- For a planar Jordan curve $C \subseteq \mathbb{C}$ and points $z, w \notin C$, $C$
Jordan-separates $z$ and $w$ if and only if every continuous path in $\mathbb{C}$ from $z$ to $w$
meets $C$. -/
theorem IsJordanCurve.jordanSeparates_iff_forall_path_inter_nonempty {C : Set ℂ}
    (hC : IsJordanCurve C) {z w : ℂ} (hz : z ∉ C) (hw : w ∉ C) :
    JordanSeparates C z w ↔ ∀ γ : Path z w, (Set.range γ ∩ C).Nonempty := by
  rw [hC.jordanSeparates_iff_not_joinedIn_compl hz hw]
  refine ⟨fun hnot γ ↦ by_contra fun hempty ↦
    hnot ⟨γ, fun t htC ↦ hempty ⟨γ t, mem_range_self t, htC⟩⟩, fun hall ⟨γ, hγ⟩ ↦ ?_⟩
  rcases hall γ with ⟨_, ⟨t, rfl⟩, huC⟩
  exact hγ t huC

/-- The Jordan inside of a circle $S(c, r) \subseteq \mathbb{C}$ of nonnegative radius $r \ge 0$
is the open disc $B(c, r)$. -/
@[simp]
theorem jordanInside_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    jordanInside (sphere c r) = ball c r := by
  rw [jordanInside_def, filledHull_sphere c hr, closedBall_sdiff_sphere]

/-- The Jordan outside of a circle $S(c, r) \subseteq \mathbb{C}$ of nonnegative radius $r \ge 0$
is the complement $(\overline{B}(c, r))^c$. -/
@[simp]
theorem jordanOutside_sphere (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    jordanOutside (sphere c r) = (closedBall c r)ᶜ := by
  rw [jordanOutside_def, filledHull_sphere c hr]

/-- A point $z \in \mathbb{C}$ belongs to the Jordan outside of $S(c, r)$ ($r \ge 0$) if and only
if $\lVert z - c \rVert > r$. -/
theorem mem_jordanOutside_sphere_iff {c z : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    z ∈ jordanOutside (sphere c r) ↔ r < ‖z - c‖ := by
  rw [jordanOutside_sphere c hr, mem_compl_iff, mem_closedBall_iff_norm, not_le]

/-- The Jordan inside $\mathrm{Int}(C)$ of a planar Jordan curve $C \subseteq \mathbb{C}$ is a
Jordan domain. -/
theorem IsJordanCurve.isJordanDomain_jordanInside {C : Set ℂ} (hC : IsJordanCurve C) :
    IsJordanDomain (jordanInside C) := hC.isJordanDomain_filledHull_sdiff

/-- Every Jordan domain $U \subseteq \mathbb{C}$ equals the Jordan inside of its frontier
$\partial U$. -/
@[simp]
theorem IsJordanDomain.jordanInside_frontier {U : Set ℂ} (hU : IsJordanDomain U) :
    jordanInside (frontier U) = U :=
  (hU.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hU.isOpen
    hU.isBounded).symm

/-- Canonical bijection between planar Jordan domains $U \subseteq \mathbb{C}$ and planar Jordan
curves $C \subseteq \mathbb{C}$, sending $U \mapsto \partial U$ and $C \mapsto \mathrm{Int}(C)$. -/
noncomputable def jordanDomainEquivJordanCurve :
    {U : Set ℂ // IsJordanDomain U} ≃ {C : Set ℂ // IsJordanCurve C} where
  toFun U := ⟨frontier U.val, U.property.isJordanCurve_frontier⟩
  invFun C := ⟨jordanInside C.val, C.property.isJordanDomain_jordanInside⟩
  left_inv U := Subtype.ext U.property.jordanInside_frontier
  right_inv C := Subtype.ext C.property.frontier_jordanInside

/-- Forward evaluation of `TauCeti.jordanDomainEquivJordanCurve`. -/
@[simp]
theorem jordanDomainEquivJordanCurve_apply (U : {U : Set ℂ // IsJordanDomain U}) :
    jordanDomainEquivJordanCurve U = ⟨frontier U.val, U.property.isJordanCurve_frontier⟩ := by rfl

/-- Inverse evaluation of `TauCeti.jordanDomainEquivJordanCurve`. -/
@[simp]
theorem jordanDomainEquivJordanCurve_symm_apply (C : {C : Set ℂ // IsJordanCurve C}) :
    jordanDomainEquivJordanCurve.symm C =
      ⟨jordanInside C.val, C.property.isJordanDomain_jordanInside⟩ := by
  rfl

end TripartitionAndJordanDomains

/-! ### Filled-hull idempotence, enclosure partial order, and disjoint-curve trichotomy -/

section FilledHullIdempotence

variable {E : Type*} [TopologicalSpace E] [Bornology E]

/-- In any topological space equipped with a bornology, for every subset $K \subseteq E$ and
every point $z \notin \widehat{K}$, the connected component of $z$ in $E \setminus \widehat{K}$
coincides with the connected component of $z$ in $E \setminus K$. -/
theorem connectedComponentIn_compl_filledHull {K : Set E} {z : E} (hz : z ∉ filledHull K) :
    connectedComponentIn (filledHull K)ᶜ z = connectedComponentIn Kᶜ z := by
  refine Subset.antisymm (connectedComponentIn_mono z (compl_subset_compl.mpr subset_filledHull))
    ?_
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn fun h ↦ hz (subset_filledHull h)) fun _ hw hwH ↦
      hz ((mem_filledHull_iff_of_mem_connectedComponentIn hw).mp hwH)

/-- **Idempotence of the filled hull.** In any topological space with a bornology and for every
subset $K \subseteq E$, filling $\widehat{K}$ a second time adds no new points:
$\widehat{\widehat{K}} = \widehat{K}$. -/
@[simp]
theorem filledHull_filledHull (K : Set E) : filledHull (filledHull K) = filledHull K := by
  refine Subset.antisymm (fun z hz ↦ by_contra fun hzK ↦ ?_) subset_filledHull
  rw [mem_filledHull_iff, connectedComponentIn_compl_filledHull hzK] at hz
  exact hzK (mem_filledHull_iff.mpr hz)

/-- In any topological space with a bornology, $A \subseteq \widehat{B}$ if and only if
$\widehat{A} \subseteq \widehat{B}$. -/
theorem subset_filledHull_iff {A B : Set E} : A ⊆ filledHull B ↔ filledHull A ⊆ filledHull B :=
  ⟨fun h ↦ filledHull_filledHull B ▸ filledHull_mono h, subset_filledHull.trans⟩

end FilledHullIdempotence

section EnclosureOrderAndTrichotomy

/-- For any subsets $A, B \subseteq \mathbb{C}$, $B$ encloses $A$ if and only if $\widehat{A}
\subseteq \widehat{B}$. -/
theorem jordanEncloses_iff_filledHull_subset {A B : Set ℂ} :
    JordanEncloses A B ↔ filledHull A ⊆ filledHull B := subset_filledHull_iff

/-- Planar enclosure is reflexive on arbitrary subsets of $\mathbb{C}$. -/
@[refl]
theorem jordanEncloses_refl (C : Set ℂ) : JordanEncloses C C := subset_filledHull

/-- Planar enclosure is transitive on arbitrary subsets of $\mathbb{C}$. -/
theorem JordanEncloses.trans {A B D : Set ℂ}
    (hAB : JordanEncloses A B) (hBD : JordanEncloses B D) : JordanEncloses A D :=
  jordanEncloses_iff_filledHull_subset.mpr
    ((jordanEncloses_iff_filledHull_subset.mp hAB).trans
      (jordanEncloses_iff_filledHull_subset.mp hBD))

/-- Mutual planar enclosure between arbitrary subsets $A, B \subseteq \mathbb{C}$ forces equality
of their filled hulls $\widehat{A} = \widehat{B}$. -/
theorem JordanEncloses.filledHull_eq_of_symm {A B : Set ℂ}
    (hAB : JordanEncloses A B) (hBA : JordanEncloses B A) : filledHull A = filledHull B :=
  Subset.antisymm (jordanEncloses_iff_filledHull_subset.mp hAB)
    (jordanEncloses_iff_filledHull_subset.mp hBA)

/-- **Antisymmetry of planar enclosure on Jordan curves.** If two planar Jordan curves $C_1, C_2
\subseteq \mathbb{C}$ mutually enclose each other, then $C_1 = C_2$. -/
theorem IsJordanCurve.jordanEncloses_antisymm {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    (h₁₂ : JordanEncloses C₁ C₂) (h₂₁ : JordanEncloses C₂ C₁) : C₁ = C₂ := by
  rw [← h₁.frontier_filledHull, h₁₂.filledHull_eq_of_symm h₂₁, h₂.frontier_filledHull]

/-- If a planar Jordan curve $C_2$ strictly encloses a closed subset $C_1 \subseteq \mathbb{C}$,
then the entire filled hull $\widehat{C_1}$ lies inside $\mathrm{Int}(C_2)$. -/
theorem JordanStrictlyEncloses.filledHull_subset_jordanInside_of_isClosed {C₁ C₂ : Set ℂ}
    (h₁ : IsClosed C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    filledHull C₁ ⊆ jordanInside C₂ := by
  have hsub : filledHull C₁ ⊆ filledHull C₂ :=
    jordanEncloses_iff_filledHull_subset.mp h.jordanEncloses
  have hdisj_in : Disjoint (jordanInside C₁) C₂ :=
    h₂.disjoint_of_isOpen_of_subset_filledHull h₁.isOpen_jordanInside
      ((jordanInside_subset_filledHull C₁).trans hsub)
  rw [← jordanInside_union_self C₁]
  exact union_subset (subset_sdiff.mpr ⟨(jordanInside_subset_filledHull C₁).trans hsub, hdisj_in⟩)
    h

/-- If a planar Jordan curve $C_2$ strictly encloses a planar Jordan curve $C_1$, then
$\widehat{C_1} \subseteq \mathrm{Int}(C_2)$. -/
theorem JordanStrictlyEncloses.filledHull_subset_jordanInside {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    filledHull C₁ ⊆ jordanInside C₂ := h.filledHull_subset_jordanInside_of_isClosed h₁.isClosed h₂

/-- Strict planar enclosure between Jordan curves $C_1, C_2 \subseteq \mathbb{C}$ induces a
strict inclusion $\mathrm{Int}(C_1) \subsetneq \mathrm{Int}(C_2)$ of their Jordan insides. -/
theorem JordanStrictlyEncloses.jordanInside_ssubset_jordanInside {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    jordanInside C₁ ⊂ jordanInside C₂ := by
  refine ssubset_iff_subset_ne.mpr ⟨(jordanInside_subset_filledHull C₁).trans
    (h.filledHull_subset_jordanInside h₁ h₂), fun heq ↦ ?_⟩
  obtain ⟨z, hz⟩ := h₁.nonempty
  exact (heq ▸ h hz).2 hz

/-- For any two planar Jordan curves $C_1, C_2 \subseteq \mathbb{C}$, the Jordan annulus
$\mathrm{Ann}(C_1, C_2)$ is open in $\mathbb{C}$. -/
theorem IsJordanCurve.isOpen_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) : IsOpen (jordanAnnulus C₁ C₂) :=
  h₂.isOpen_jordanInside.sdiff h₁.isClosed.isClosed_filledHull

/-- For any subset $C_1 \subseteq \mathbb{C}$ and any planar Jordan curve $C_2 \subseteq
\mathbb{C}$, the Jordan annulus $\mathrm{Ann}(C_1, C_2)$ is bounded. -/
theorem IsJordanCurve.isBounded_jordanAnnulus (C₁ : Set ℂ) {C₂ : Set ℂ}
    (h₂ : IsJordanCurve C₂) : IsBounded (jordanAnnulus C₁ C₂) :=
  h₂.isBounded_jordanInside.subset sdiff_subset

/-- For any two planar Jordan curves $C_1, C_2 \subseteq \mathbb{C}$, the Jordan annulus
$\mathrm{Ann}(C_1, C_2)$ is regular open: $\mathrm{int}(\overline{\mathrm{Ann}(C_1, C_2)}) =
\mathrm{Ann}(C_1, C_2)$. -/
theorem IsJordanCurve.interior_closure_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) :
    interior (closure (jordanAnnulus C₁ C₂)) = jordanAnnulus C₁ C₂ := by
  refine Subset.antisymm ?_ (h₁.isOpen_jordanAnnulus h₂).subset_interior_closure
  calc interior (closure (jordanInside C₂ ∩ jordanOutside C₁))
      ⊆ interior (closure (jordanInside C₂) ∩ closure (jordanOutside C₁)) :=
        interior_mono (closure_inter_subset_inter_closure _ _)
    _ = interior (closure (jordanInside C₂)) ∩ interior (closure (jordanOutside C₁)) :=
        interior_inter
    _ = jordanAnnulus C₁ C₂ := by
        rw [h₂.interior_closure_jordanInside, h₁.interior_closure_jordanOutside,
          jordanAnnulus_eq_inter]

/-- If a planar Jordan curve $C_2$ strictly encloses a planar Jordan curve $C_1$, then the nested
Jordan annulus $\mathrm{Ann}(C_1, C_2) = \mathrm{Int}(C_2) \setminus \widehat{C_1}$ is nonempty. -/
theorem JordanStrictlyEncloses.nonempty_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    (jordanAnnulus C₁ C₂).Nonempty := by
  by_contra hempty
  have heq : filledHull C₁ = jordanInside C₂ :=
    Subset.antisymm (h.filledHull_subset_jordanInside h₁ h₂)
      (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hempty))
  have hclopen : IsClopen (filledHull C₁) :=
    ⟨h₁.isClosed.isClosed_filledHull, heq ▸ h₂.isOpen_jordanInside⟩
  have huniv : filledHull C₁ = Set.univ := hclopen.eq_univ (h₁.nonempty.mono subset_filledHull)
  exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ heq ▸ h₂.isBounded_jordanInside)

/-- **Strict planar Lebesgue area monotonicity.** If a planar Jordan curve $C_2$ strictly
encloses a planar Jordan curve $C_1$, then the planar Lebesgue area of $\mathrm{Int}(C_1)$ is
strictly smaller than that of $\mathrm{Int}(C_2)$. -/
theorem JordanStrictlyEncloses.volume_real_jordanInside_lt {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    volume.real (jordanInside C₁) < volume.real (jordanInside C₂) := by
  have hsub : filledHull C₁ ⊆ jordanInside C₂ := h.filledHull_subset_jordanInside h₁ h₂
  have hunion : filledHull C₁ ∪ jordanAnnulus C₁ C₂ = jordanInside C₂ := union_sdiff_cancel hsub
  have hpos : 0 < volume (jordanAnnulus C₁ C₂) :=
    (h₁.isOpen_jordanAnnulus h₂).measure_pos volume (h.nonempty_jordanAnnulus h₁ h₂)
  have hfin₂ : volume (jordanInside C₂) < ∞ := h₂.measure_filledHull_sdiff_lt_top volume
  have hfin₁ : volume (filledHull C₁) < ∞ := lt_of_le_of_lt (measure_mono hsub) hfin₂
  have hlt : volume (jordanInside C₁) < volume (jordanInside C₂) := by
    calc volume (jordanInside C₁)
        ≤ volume (filledHull C₁) := measure_mono (jordanInside_subset_filledHull C₁)
      _ < volume (filledHull C₁) + volume (jordanAnnulus C₁ C₂) :=
          ENNReal.lt_add_right hfin₁.ne hpos.ne'
      _ = volume (filledHull C₁ ∪ jordanAnnulus C₁ C₂) :=
          (measure_union disjoint_sdiff_self_right (h₁.isOpen_jordanAnnulus h₂).measurableSet).symm
      _ = volume (jordanInside C₂) := by rw [hunion]
  exact (ENNReal.toReal_lt_toReal (lt_trans hlt hfin₂).ne hfin₂.ne).mpr hlt

/-- Strict planar enclosure is irreflexive on every nonempty subset $C \subseteq \mathbb{C}$. -/
theorem not_jordanStrictlyEncloses_self_of_nonempty {C : Set ℂ} (hC : C.Nonempty) :
    ¬ JordanStrictlyEncloses C C := by
  intro h
  obtain ⟨_, hz⟩ := hC
  exact (h hz).2 hz

/-- Strict planar enclosure is irreflexive on planar Jordan curves. -/
theorem IsJordanCurve.not_jordanStrictlyEncloses_self {C : Set ℂ} (hC : IsJordanCurve C) :
    ¬ JordanStrictlyEncloses C C := not_jordanStrictlyEncloses_self_of_nonempty hC.nonempty

/-- Strict planar enclosure is asymmetric on planar Jordan curves. -/
theorem JordanStrictlyEncloses.asymm {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    ¬ JordanStrictlyEncloses C₂ C₁ :=
  fun h' ↦ lt_asymm (h.volume_real_jordanInside_lt h₁ h₂) (h'.volume_real_jordanInside_lt h₂ h₁)

/-- Transitivity of strict planar enclosure across planar Jordan curves. -/
theorem JordanStrictlyEncloses.trans {C₁ C₂ C₃ : Set ℂ}
    (h₂ : IsJordanCurve C₂) (h₃ : IsJordanCurve C₃)
    (h₁₂ : JordanStrictlyEncloses C₁ C₂) (h₂₃ : JordanStrictlyEncloses C₂ C₃) :
    JordanStrictlyEncloses C₁ C₃ :=
  jordanStrictlyEncloses_iff.mpr
    ((jordanEncloses_iff.mp h₁₂.jordanEncloses).trans (h₂₃.filledHull_subset_jordanInside h₂ h₃))

/-- For two planar Jordan curves $C_1, C_2 \subseteq \mathbb{C}$, their filled hulls
$\widehat{C_1}$ and $\widehat{C_2}$ are disjoint if and only if $C_1 \subseteq \mathrm{Ext}(C_2)$
and $C_2 \subseteq \mathrm{Ext}(C_1)$. -/
theorem IsJordanCurve.disjoint_filledHull_iff_subset_jordanOutside {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) :
    Disjoint (filledHull C₁) (filledHull C₂) ↔
      C₁ ⊆ jordanOutside C₂ ∧ C₂ ⊆ jordanOutside C₁ := by
  refine ⟨fun hdisj ↦ ⟨fun z hz hzH₂ ↦ disjoint_left.mp hdisj (subset_filledHull hz) hzH₂,
    fun z hz hzH₁ ↦ disjoint_right.mp hdisj (subset_filledHull hz) hzH₁⟩, ?_⟩
  rintro ⟨hC₁, hC₂⟩
  refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hzI₁ : z ∈ jordanInside C₁ := ⟨hz₁, fun hzC₁ ↦ hC₁ hzC₁ hz₂⟩
  have hzI₂ : z ∈ jordanInside C₂ := ⟨hz₂, fun hzC₂ ↦ hC₂ hzC₂ hz₁⟩
  have hI₁_sub : jordanInside C₁ ⊆ jordanInside C₂ := by
    rw [← h₂.connectedComponentIn_compl_eq_jordanInside hzI₂]
    exact h₁.isConnected_jordanInside.isPreconnected.subset_connectedComponentIn hzI₁
      fun w hw hwC₂ ↦ hC₂ hwC₂ (jordanInside_subset_filledHull C₁ hw)
  have hH_sub : filledHull C₁ ⊆ filledHull C₂ := by
    rw [← h₁.closure_jordanInside]
    exact closure_minimal (hI₁_sub.trans (jordanInside_subset_filledHull C₂))
      h₂.isClosed.isClosed_filledHull
  obtain ⟨w, hw⟩ := h₁.nonempty
  exact hC₁ hw (hH_sub (subset_filledHull hw))

/-- Any preconnected subset of `ℂ` disjoint from a planar Jordan curve `C` lies entirely in
`jordanInside C` or entirely in `jordanOutside C`. -/
theorem IsJordanCurve.subset_jordanInside_or_jordanOutside {C s : Set ℂ}
    (hC : IsJordanCurve C) (hs : IsPreconnected s) (hdisj : Disjoint s C) :
    s ⊆ jordanInside C ∨ s ⊆ jordanOutside C :=
  IsPreconnected.subset_or_subset hC.isOpen_jordanInside hC.isOpen_jordanOutside
    (disjoint_jordanInside_jordanOutside C)
    (jordanInside_union_jordanOutside C ▸ hdisj.subset_compl_right) hs

/-- **Disjoint Jordan curve trichotomy.** If $C_1, C_2 \subseteq \mathbb{C}$ are disjoint planar
Jordan curves, then either $C_1 \subseteq \mathrm{Int}(C_2)$, or $C_2 \subseteq
\mathrm{Int}(C_1)$, or $\widehat{C_1} \cap \widehat{C_2} = \emptyset$. -/
theorem IsJordanCurve.disjoint_trichotomy {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (hdisj : Disjoint C₁ C₂) :
    JordanStrictlyEncloses C₁ C₂ ∨ JordanStrictlyEncloses C₂ C₁ ∨
      Disjoint (filledHull C₁) (filledHull C₂) := by
  rcases h₂.subset_jordanInside_or_jordanOutside h₁.isConnected.isPreconnected hdisj with
    h₁₂ | h₁_out
  · exact Or.inl h₁₂
  · rcases h₁.subset_jordanInside_or_jordanOutside h₂.isConnected.isPreconnected hdisj.symm with
      h₂₁ | h₂_out
    · exact Or.inr (Or.inl h₂₁)
    · exact Or.inr (Or.inr ((h₁.disjoint_filledHull_iff_subset_jordanOutside h₂).mpr
        ⟨h₁_out, h₂_out⟩))

/-- **Mutual exclusivity in the disjoint Jordan curve trichotomy.** For disjoint planar Jordan
curves $C_1, C_2 \subseteq \mathbb{C}$, the three configurations $C_1 \subseteq
\mathrm{Int}(C_2)$, $C_2 \subseteq \mathrm{Int}(C_1)$, and $\widehat{C_1} \cap \widehat{C_2} =
\emptyset$ are exhaustive and pairwise mutually exclusive. -/
theorem IsJordanCurve.disjoint_trichotomy_exclusive {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (hdisj : Disjoint C₁ C₂) :
    (JordanStrictlyEncloses C₁ C₂ ∨ JordanStrictlyEncloses C₂ C₁ ∨
      Disjoint (filledHull C₁) (filledHull C₂)) ∧
    ¬ (JordanStrictlyEncloses C₁ C₂ ∧ JordanStrictlyEncloses C₂ C₁) ∧
    ¬ (JordanStrictlyEncloses C₁ C₂ ∧ Disjoint (filledHull C₁) (filledHull C₂)) ∧
    ¬ (JordanStrictlyEncloses C₂ C₁ ∧ Disjoint (filledHull C₁) (filledHull C₂)) := by
  refine ⟨h₁.disjoint_trichotomy h₂ hdisj, fun ⟨ha, hb⟩ ↦ ha.asymm h₁ h₂ hb, ?_, ?_⟩
  · rintro ⟨ha, hd⟩
    obtain ⟨z, hz⟩ := h₁.nonempty
    exact disjoint_left.mp hd (subset_filledHull hz) (ha.jordanEncloses hz)
  · rintro ⟨hb, hd⟩
    obtain ⟨z, hz⟩ := h₂.nonempty
    exact disjoint_right.mp hd (subset_filledHull hz) (hb.jordanEncloses hz)

end EnclosureOrderAndTrichotomy

/-! ### Homeomorphism invariance, Schoenflies equivalence, and nested Jordan annuli -/

section HomeomorphInvarianceAndSchoenflies

/-- Every homeomorphism between proper pseudo-metric spaces preserves and reflects boundedness of
subsets. -/
theorem isBounded_image_homeomorph_of_properSpace
    {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) {K : Set X} : IsBounded (e '' K) ↔ IsBounded K := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.isCompact_closure.image e.continuous).isBounded.subset
    (image_mono subset_closure)⟩
  exact e.symm_image_image K ▸
    (h.isCompact_closure.image e.symm.continuous).isBounded.subset (image_mono subset_closure)

/-- Every global self-homeomorphism $e \colon \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ preserves
and reflects bounded subsets of $\mathbb{C}$. -/
@[simp]
theorem isBounded_image_homeomorph_complex (e : ℂ ≃ₜ ℂ) {K : Set ℂ} :
    IsBounded (e '' K) ↔ IsBounded K := isBounded_image_homeomorph_of_properSpace e

/-- Every homeomorphism between proper pseudo-metric spaces commutes with `TauCeti.filledHull`. -/
theorem image_filledHull_homeomorph_of_properSpace
    {X Y : Type*} [PseudoMetricSpace X] [ProperSpace X] [PseudoMetricSpace Y] [ProperSpace Y]
    (e : X ≃ₜ Y) (K : Set X) : e '' filledHull K = filledHull (e '' K) := by
  have hcomp (x : X) : e '' connectedComponentIn Kᶜ x = connectedComponentIn (e '' K)ᶜ (e x) := by
    by_cases hx : x ∈ Kᶜ
    · rw [← Set.image_compl_eq e.bijective, e.image_connectedComponentIn hx]
    · have hex : e x ∉ (e '' K)ᶜ := by
        rw [mem_compl_iff, not_not, e.injective.mem_set_image]
        exact by_contra fun h ↦ hx h
      rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hex, image_empty]
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image, mem_filledHull_iff, mem_filledHull_iff, ← hcomp x,
    isBounded_image_homeomorph_of_properSpace]

/-- Every global self-homeomorphism $e \colon \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ commutes
with `TauCeti.filledHull`: $e(\widehat{K}) = \widehat{e(K)}$. -/
@[simp]
theorem image_filledHull_homeomorph (e : ℂ ≃ₜ ℂ) (K : Set ℂ) :
    e '' filledHull K = filledHull (e '' K) := image_filledHull_homeomorph_of_properSpace e K

/-- Every global self-homeomorphism $e \colon \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ commutes
with `TauCeti.jordanInside`: $e(\mathrm{Int}(K)) = \mathrm{Int}(e(K))$. -/
@[simp]
theorem image_jordanInside_homeomorph (e : ℂ ≃ₜ ℂ) (K : Set ℂ) :
    e '' jordanInside K = jordanInside (e '' K) := by
  rw [jordanInside_def, jordanInside_def, image_sdiff e.injective, image_filledHull_homeomorph]

/-- Every global self-homeomorphism $e \colon \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ commutes
with `TauCeti.jordanOutside`: $e(\mathrm{Ext}(K)) = \mathrm{Ext}(e(K))$. -/
@[simp]
theorem image_jordanOutside_homeomorph (e : ℂ ≃ₜ ℂ) (K : Set ℂ) :
    e '' jordanOutside K = jordanOutside (e '' K) := by
  rw [jordanOutside_def, jordanOutside_def, Set.image_compl_eq e.bijective,
    image_filledHull_homeomorph]

/-- Membership in `TauCeti.jordanInside` is invariant under self-homeomorphisms of $\mathbb{C}$. -/
theorem mem_jordanInside_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {K : Set ℂ} {z : ℂ} :
    e z ∈ jordanInside (e '' K) ↔ z ∈ jordanInside K := by
  rw [← image_jordanInside_homeomorph, e.injective.mem_set_image]

/-- Membership in `TauCeti.jordanOutside` is invariant under self-homeomorphisms of $\mathbb{C}$. -/
theorem mem_jordanOutside_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {K : Set ℂ} {z : ℂ} :
    e z ∈ jordanOutside (e '' K) ↔ z ∈ jordanOutside K := by
  rw [← image_jordanOutside_homeomorph, e.injective.mem_set_image]

/-- `TauCeti.JordanSeparates` is preserved and reflected by every self-homeomorphism of
$\mathbb{C}$. -/
theorem jordanSeparates_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {C : Set ℂ} {z w : ℂ} :
    JordanSeparates (e '' C) (e z) (e w) ↔ JordanSeparates C z w := by
  simp only [jordanSeparates_iff, mem_jordanInside_image_homeomorph_iff,
    mem_jordanOutside_image_homeomorph_iff]

/-- `TauCeti.JordanEncloses` is preserved and reflected by every self-homeomorphism of
$\mathbb{C}$. -/
theorem jordanEncloses_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {C₁ C₂ : Set ℂ} :
    JordanEncloses (e '' C₁) (e '' C₂) ↔ JordanEncloses C₁ C₂ := by
  rw [jordanEncloses_iff, jordanEncloses_iff, ← image_filledHull_homeomorph,
    image_subset_image_iff e.injective]

/-- `TauCeti.JordanStrictlyEncloses` is preserved and reflected by every self-homeomorphism of
$\mathbb{C}$. -/
theorem jordanStrictlyEncloses_image_homeomorph_iff (e : ℂ ≃ₜ ℂ) {C₁ C₂ : Set ℂ} :
    JordanStrictlyEncloses (e '' C₁) (e '' C₂) ↔ JordanStrictlyEncloses C₁ C₂ := by
  rw [jordanStrictlyEncloses_iff, jordanStrictlyEncloses_iff, ← image_jordanInside_homeomorph,
    image_subset_image_iff e.injective]

/-- Every global self-homeomorphism $e \colon \mathbb{C} \xrightarrow{\sim} \mathbb{C}$ commutes
with `TauCeti.jordanAnnulus`: $e(\mathrm{Ann}(C_1, C_2)) = \mathrm{Ann}(e(C_1), e(C_2))$. -/
@[simp]
theorem image_jordanAnnulus_homeomorph (e : ℂ ≃ₜ ℂ) (C₁ C₂ : Set ℂ) :
    e '' jordanAnnulus C₁ C₂ = jordanAnnulus (e '' C₁) (e '' C₂) := by
  rw [jordanAnnulus_def, jordanAnnulus_def, image_sdiff e.injective,
    image_jordanInside_homeomorph, image_filledHull_homeomorph]

/-- **Mutual centered Schoenflies equivalence.** Given any two planar Jordan curves $C_1, C_2
\subseteq \mathbb{C}$ and chosen interior points $p_1 \in \mathrm{Int}(C_1)$ and $p_2 \in
\mathrm{Int}(C_2)$, there exists a global self-homeomorphism $\Phi \colon \mathbb{C}
\xrightarrow{\sim} \mathbb{C}$ sending $p_1 \mapsto p_2$, $C_1 \mapsto C_2$, $\mathrm{Int}(C_1)
\mapsto \mathrm{Int}(C_2)$, $\widehat{C_1} \mapsto \widehat{C_2}$, and $\mathrm{Ext}(C_1) \mapsto
\mathrm{Ext}(C_2)$. -/
theorem IsJordanCurve.exists_homeomorph_of_mem_jordanInside {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂)
    {p₁ p₂ : ℂ} (hp₁ : p₁ ∈ jordanInside C₁) (hp₂ : p₂ ∈ jordanInside C₂) :
    ∃ e : ℂ ≃ₜ ℂ, e p₁ = p₂ ∧ e '' C₁ = C₂ ∧ e '' jordanInside C₁ = jordanInside C₂ ∧
      e '' filledHull C₁ = filledHull C₂ ∧ e '' jordanOutside C₁ = jordanOutside C₂ := by
  obtain ⟨e₁, he₁0, he₁S, -, -⟩ := h₁.exists_homeomorph_image_sphere_of_mem hp₁
  obtain ⟨e₂, he₂0, he₂S, -, -⟩ := h₂.exists_homeomorph_image_sphere_of_mem hp₂
  let e : ℂ ≃ₜ ℂ := e₁.symm.trans e₂
  have heC : e '' C₁ = C₂ := by
    have h1 : e '' C₁ = e₂ '' (e₁.symm '' C₁) := by ext w; simp [e]
    have h2 : e₁.symm '' C₁ = sphere 0 1 := he₁S ▸ e₁.symm_image_image (sphere 0 1)
    rw [h1, h2, he₂S]
  refine ⟨e, ?_, heC, ?_, ?_, ?_⟩
  · change e₂ (e₁.symm p₁) = p₂
    rw [← he₁0, e₁.symm_apply_apply, he₂0]
  · rw [image_jordanInside_homeomorph, heC]
  · rw [image_filledHull_homeomorph, heC]
  · rw [image_jordanOutside_homeomorph, heC]

end HomeomorphInvarianceAndSchoenflies

section NestedJordanAnnulus

/-- **Connectedness of nested Jordan annuli.** If $C_1, C_2 \subseteq \mathbb{C}$ are planar
Jordan curves with $C_1 \subseteq \mathrm{Int}(C_2)$, then the Jordan annulus $\mathrm{Ann}(C_1,
C_2) = \mathrm{Int}(C_2) \setminus \widehat{C_1}$ is connected. -/
theorem JordanStrictlyEncloses.isConnected_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    IsConnected (jordanAnnulus C₁ C₂) := by
  refine ⟨h.nonempty_jordanAnnulus h₁ h₂, isPreconnected_of_forall_pair fun z hz w hw ↦ ?_⟩
  have hdisj_inter : filledHull C₁ ∩ C₂ = ∅ :=
    eq_empty_of_forall_notMem fun u ⟨hu₁, hu₂⟩ ↦
      (h.filledHull_subset_jordanInside h₁ h₂ hu₁).2 hu₂
  have hS_sep : w ∈ connectedComponentIn (filledHull C₁)ᶜ z :=
    h₁.isConnected_jordanOutside.isPreconnected.subset_connectedComponentIn hz.2 subset_rfl hw.2
  have hT_sep : w ∈ connectedComponentIn C₂ᶜ z :=
    (h₂.connectedComponentIn_compl_eq_jordanInside hz.1).symm ▸ hw.1
  have hST_sep : w ∈ connectedComponentIn (filledHull C₁ ∪ C₂)ᶜ z :=
    janiszewski h₁.isClosed.isClosed_filledHull h₂.isClosed
      (isBounded_filledHull.mpr h₁.isCompact.isBounded) h₂.isCompact.isBounded
      (hdisj_inter ▸ isPreconnected_empty) hS_sep hT_sep
  refine ⟨connectedComponentIn (filledHull C₁ ∪ C₂)ᶜ z, fun u hu ↦ ?_,
    mem_connectedComponentIn fun hu ↦ hu.elim hz.2 hz.1.2, hST_sep,
    isPreconnected_connectedComponentIn⟩
  have hu_compl : u ∈ (filledHull C₁ ∪ C₂)ᶜ :=
    connectedComponentIn_subset (filledHull C₁ ∪ C₂)ᶜ z hu
  have hu_in₂ : u ∈ jordanInside C₂ := by
    rw [← h₂.connectedComponentIn_compl_eq_jordanInside hz.1]
    exact connectedComponentIn_mono z (compl_subset_compl.mpr subset_union_right) hu
  exact ⟨hu_in₂, fun hu₁ ↦ hu_compl (Or.inl hu₁)⟩

/-- **Path-connectedness of nested Jordan annuli.** If $C_1, C_2 \subseteq \mathbb{C}$ are planar
Jordan curves with $C_1 \subseteq \mathrm{Int}(C_2)$, then $\mathrm{Ann}(C_1, C_2)$ is
path-connected. -/
theorem JordanStrictlyEncloses.isPathConnected_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    IsPathConnected (jordanAnnulus C₁ C₂) :=
  (h₁.isOpen_jordanAnnulus h₂).isConnected_iff_isPathConnected.mp
    (h.isConnected_jordanAnnulus h₁ h₂)

/-- **Closure of a nested Jordan annulus.** For planar Jordan curves $C_1, C_2 \subseteq
\mathbb{C}$ with $C_1 \subseteq \mathrm{Int}(C_2)$, the closure of $\mathrm{Ann}(C_1, C_2)$ is
$\widehat{C_2} \setminus \mathrm{Int}(C_1)$. -/
theorem JordanStrictlyEncloses.closure_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    closure (jordanAnnulus C₁ C₂) = filledHull C₂ \ jordanInside C₁ := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · have hcl₂ : closure (jordanAnnulus C₁ C₂) ⊆ filledHull C₂ :=
      closure_minimal ((jordanAnnulus_subset_jordanInside C₁ C₂).trans
        (jordanInside_subset_filledHull C₂)) h₂.isClosed.isClosed_filledHull
    have hdisj₁ : Disjoint (jordanAnnulus C₁ C₂) (jordanInside C₁) :=
      disjoint_sdiff_self_left.mono_right (jordanInside_subset_filledHull C₁)
    exact subset_sdiff.mpr ⟨hcl₂, hdisj₁.closure_left h₁.isOpen_jordanInside⟩
  · by_cases hzC₂ : z ∈ C₂
    · have hz_cl₂ : z ∈ closure (jordanInside C₂) :=
        frontier_subset_closure (h₂.frontier_jordanInside.symm ▸ hzC₂)
      have hz_out₁ : z ∈ jordanOutside C₁ :=
        fun hzH₁ ↦ (h.filledHull_subset_jordanInside h₁ h₂ hzH₁).2 hzC₂
      exact jordanAnnulus_eq_inter C₁ C₂ ▸ h₁.isOpen_jordanOutside.closure_inter ⟨hz_cl₂, hz_out₁⟩
    · have hz_in₂ : z ∈ jordanInside C₂ := ⟨hz.1, hzC₂⟩
      by_cases hzH₁ : z ∈ filledHull C₁
      · have hzC₁ : z ∈ C₁ := by_contra fun hznotC₁ ↦ hz.2 ⟨hzH₁, hznotC₁⟩
        have hz_cl₁ : z ∈ closure (jordanOutside C₁) :=
          frontier_subset_closure (h₁.frontier_jordanOutside.symm ▸ hzC₁)
        exact jordanAnnulus_eq_inter C₁ C₂ ▸ h₂.isOpen_jordanInside.inter_closure ⟨hz_in₂, hz_cl₁⟩
      · exact subset_closure ⟨hz_in₂, hzH₁⟩

/-- **Frontier of a nested Jordan annulus.** For planar Jordan curves $C_1, C_2 \subseteq
\mathbb{C}$ with $C_1 \subseteq \mathrm{Int}(C_2)$, the frontier of $\mathrm{Ann}(C_1, C_2)$ is
the disjoint union $C_1 \cup C_2$. -/
theorem JordanStrictlyEncloses.frontier_jordanAnnulus {C₁ C₂ : Set ℂ}
    (h₁ : IsJordanCurve C₁) (h₂ : IsJordanCurve C₂) (h : JordanStrictlyEncloses C₁ C₂) :
    frontier (jordanAnnulus C₁ C₂) = C₁ ∪ C₂ := by
  rw [(h₁.isOpen_jordanAnnulus h₂).frontier_eq, h.closure_jordanAnnulus h₁ h₂]
  have hH₁ : filledHull C₁ ⊆ jordanInside C₂ := h.filledHull_subset_jordanInside h₁ h₂
  ext z
  constructor
  · rintro ⟨⟨hzH₂, hznI₁⟩, hznA⟩
    by_cases hzC₂ : z ∈ C₂
    · exact Or.inr hzC₂
    · have hzH₁ : z ∈ filledHull C₁ := by_contra fun hznH₁ ↦ hznA ⟨⟨hzH₂, hzC₂⟩, hznH₁⟩
      exact Or.inl (by_contra fun hznC₁ ↦ hznI₁ ⟨hzH₁, hznC₁⟩)
  · rintro (hzC₁ | hzC₂)
    · exact ⟨⟨(jordanInside_subset_filledHull C₂) (h hzC₁), fun hzI₁ ↦ hzI₁.2 hzC₁⟩,
        fun hzA ↦ hzA.2 (subset_filledHull hzC₁)⟩
    · exact ⟨⟨subset_filledHull hzC₂, fun hzI₁ ↦ (hH₁ hzI₁.1).2 hzC₂⟩,
        fun hzA ↦ hzA.1.2 hzC₂⟩

end NestedJordanAnnulus

/-! ### Concrete Euclidean circle witnesses -/

section ConcreteWitnesses

/-- The Jordan annulus between two concentric circles $S(c, r_1)$ and $S(c, r_2)$ ($r_1, r_2 \ge
0$) is $B(c, r_2) \setminus \overline{B}(c, r_1)$. -/
@[simp]
theorem jordanAnnulus_sphere (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    jordanAnnulus (sphere c r₁) (sphere c r₂) = ball c r₂ \ closedBall c r₁ := by
  rw [jordanAnnulus_def, jordanInside_sphere c hr₂, filledHull_sphere c hr₁]

/-- Positive membership witness for `TauCeti.jordanInside`: $0 \in \mathrm{Int}(S(0, 1))$. -/
theorem zero_mem_jordanInside_unitSphere : (0 : ℂ) ∈ jordanInside (sphere (0 : ℂ) 1) := by
  rw [jordanInside_sphere 0 zero_le_one]
  exact mem_ball_self zero_lt_one

/-- Negative membership witness for `TauCeti.jordanInside`: $2 \notin \mathrm{Int}(S(0, 1))$. -/
theorem two_notMem_jordanInside_unitSphere : (2 : ℂ) ∉ jordanInside (sphere (0 : ℂ) 1) := by
  rw [jordanInside_sphere 0 zero_le_one, mem_ball_zero_iff]
  norm_num

/-- Positive membership witness for `TauCeti.jordanOutside`: $2 \in \mathrm{Ext}(S(0, 1))$. -/
theorem two_mem_jordanOutside_unitSphere : (2 : ℂ) ∈ jordanOutside (sphere (0 : ℂ) 1) := by
  rw [mem_jordanOutside_sphere_iff zero_le_one]
  norm_num

/-- Negative membership witness for `TauCeti.jordanOutside`: $0 \notin \mathrm{Ext}(S(0, 1))$. -/
theorem zero_notMem_jordanOutside_unitSphere : (0 : ℂ) ∉ jordanOutside (sphere (0 : ℂ) 1) := by
  rw [mem_jordanOutside_sphere_iff zero_le_one]
  norm_num

/-- Positive witness for `TauCeti.JordanSeparates`: the unit circle separates $0$ from $2$. -/
theorem jordanSeparates_unitSphere_zero_two : JordanSeparates (sphere (0 : ℂ) 1) 0 2 :=
  Or.inl ⟨zero_mem_jordanInside_unitSphere, two_mem_jordanOutside_unitSphere⟩

/-- Negative witness for `TauCeti.JordanSeparates`: the unit circle does not separate $2$ from
$3$. -/
theorem not_jordanSeparates_unitSphere_two_three : ¬ JordanSeparates (sphere (0 : ℂ) 1) 2 3 := by
  rw [jordanSeparates_iff, jordanInside_sphere 0 zero_le_one, mem_ball_zero_iff, mem_ball_zero_iff]
  norm_num

/-- Positive witness for `TauCeti.JordanStrictlyEncloses` (and `TauCeti.JordanEncloses`): the
circle $S(0, 2)$ strictly encloses the concentric unit circle $S(0, 1)$. -/
theorem jordanStrictlyEncloses_sphere_one_two :
    JordanStrictlyEncloses (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 2) := by
  rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (by norm_num)]
  intro z hz
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]
  norm_num

/-- Negative witness for `TauCeti.JordanEncloses`: the unit circle $S(0, 1)$ does not enclose
$S(0, 2)$. -/
theorem not_jordanEncloses_sphere_two_one :
    ¬ JordanEncloses (sphere (0 : ℂ) 2) (sphere (0 : ℂ) 1) := by
  rw [jordanEncloses_iff, filledHull_sphere 0 zero_le_one]
  intro h
  have hmem : (2 : ℂ) ∈ closedBall (0 : ℂ) 1 := h (by simp)
  rw [mem_closedBall_zero_iff] at hmem
  norm_num at hmem

/-- Externally disjoint Jordan curves witness: the filled hulls of $S(0, 1)$ and $S(4, 1)$ are
disjoint. -/
theorem disjoint_filledHull_sphere_zero_four :
    Disjoint (filledHull (sphere (0 : ℂ) 1)) (filledHull (sphere (4 : ℂ) 1)) := by
  rw [filledHull_sphere 0 zero_le_one, filledHull_sphere 4 zero_le_one]
  refine disjoint_left.mpr fun z hz₀ hz₄ ↦ ?_
  rw [mem_closedBall_zero_iff] at hz₀
  rw [mem_closedBall_iff_norm] at hz₄
  have htri : (4 : ℝ) ≤ ‖z‖ + ‖z - 4‖ := by
    calc (4 : ℝ) = ‖(4 : ℂ)‖ := by norm_num
      _ = ‖z - (z - 4)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖z - 4‖ := norm_sub_le z (z - 4)
  linarith

/-- Negative witness for `TauCeti.JordanStrictlyEncloses` on disjoint circles: $S(4, 1)$ does not
strictly enclose $S(0, 1)$. -/
theorem not_jordanStrictlyEncloses_sphere_zero_four :
    ¬ JordanStrictlyEncloses (sphere (0 : ℂ) 1) (sphere (4 : ℂ) 1) := by
  intro h
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  exact disjoint_left.mp disjoint_filledHull_sphere_zero_four (subset_filledHull h1)
    (h.jordanEncloses h1)

/-- Positive membership witness for `TauCeti.jordanAnnulus`: $\frac{3}{2} \in \mathrm{Ann}(S(0,
1), S(0, 2))$. -/
theorem threeHalves_mem_jordanAnnulus_sphere_one_two :
    (3 / 2 : ℂ) ∈ jordanAnnulus (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 2) := by
  rw [jordanAnnulus_sphere 0 zero_le_one (by norm_num), mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff]
  norm_num

/-- Negative membership witness for `TauCeti.jordanAnnulus`: $0 \notin \mathrm{Ann}(S(0, 1), S(0,
2))$. -/
theorem zero_notMem_jordanAnnulus_sphere_one_two :
    (0 : ℂ) ∉ jordanAnnulus (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 2) := by
  rw [jordanAnnulus_sphere 0 zero_le_one (by norm_num), mem_sdiff, mem_closedBall_zero_iff]
  norm_num

end ConcreteWitnesses

end TauCeti
