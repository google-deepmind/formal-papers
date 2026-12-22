/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic

import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Homology
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Dowker Complexes, Filtrations, and Dowker's Theorem

Defines the Dowker complex of a binary relation `R : X → Y → Prop`, its source and sink variants
`dowkerSource` and `dowkerSink` on both `PreAbstractSimplicialComplex` and
`AbstractSimplicialComplex`, `ℝ≥0∞`-valued Dowker filtrations (`dowkerSublevel`,
`dowkerSourceFiltration`, `dowkerSinkFiltration`) with threshold monotonicity and stabilization
above the maximum finite entry, Dowker's homotopy equivalence, singular homology isomorphism,
equality of order-free reduced Betti numbers over `ℝ`, and concrete witnesses on `Fin 3` and
`Fin 4`, all proved under standard Lean axioms.

## Main definitions

- `PreAbstractSimplicialComplex.dowkerSublevel`: sublevel relation `w x y ≤ δ` for
  `w : X → Y → ℝ≥0∞` and threshold `δ : ℝ≥0∞`.
- `PreAbstractSimplicialComplex.dowkerComplex`, `PreAbstractSimplicialComplex.dowkerSource`,
  `PreAbstractSimplicialComplex.dowkerSink`: Dowker precomplexes of a binary relation and their
  source/sink variants.
- `AbstractSimplicialComplex.dowkerComplex`, `AbstractSimplicialComplex.dowkerSource`,
  `AbstractSimplicialComplex.dowkerSink`: abstract Dowker complexes for left- or right-total
  relations.
- `PreAbstractSimplicialComplex.dowkerSourceFiltration`,
  `PreAbstractSimplicialComplex.dowkerSinkFiltration`,
  `AbstractSimplicialComplex.dowkerSourceFiltration`,
  `AbstractSimplicialComplex.dowkerSinkFiltration`: `ℝ≥0∞`-valued sublevel Dowker filtrations.
- `AbstractSimplicialComplex.dowkerHomotopyEquiv`,
  `AbstractSimplicialComplex.dowkerSourceHomotopyEquivDowkerSink`,
  `AbstractSimplicialComplex.dowkerFiltrationHomotopyEquiv`: Dowker's homotopy equivalences
  between geometric realizations.
- `AbstractSimplicialComplex.dowkerHomologyIso`,
  `AbstractSimplicialComplex.dowkerSourceHomologyIsoDowkerSink`,
  `AbstractSimplicialComplex.dowkerFiltrationHomologyIso`: singular homology isomorphisms induced
  by Dowker's homotopy equivalence.

## Main results

- `PreAbstractSimplicialComplex.dowkerComplex_mono`,
  `PreAbstractSimplicialComplex.dowkerSource_mono`,
  `PreAbstractSimplicialComplex.dowkerSink_mono`,
  `AbstractSimplicialComplex.dowkerComplex_mono`,
  `AbstractSimplicialComplex.dowkerSource_mono`,
  `AbstractSimplicialComplex.dowkerSink_mono`: monotonicity under relation inclusion.
- `PreAbstractSimplicialComplex.dowkerComplex_eq_top_of_universal`,
  `PreAbstractSimplicialComplex.dowkerComplex_isCone_of_universal`,
  `AbstractSimplicialComplex.dowkerComplex_eq_top_of_universal`,
  `AbstractSimplicialComplex.dowkerComplex_isCone_of_universal` (and source/sink variants):
  universal-witness full-complex (`⊤`) and cone characterizations.
- `PreAbstractSimplicialComplex.dowkerSink_eq_dowkerSource_flip`,
  `AbstractSimplicialComplex.dowkerSink_eq_dowkerSource_flip`: duality under relation transpose.
- `PreAbstractSimplicialComplex.dowkerSourceFiltration_mono_threshold`,
  `PreAbstractSimplicialComplex.dowkerSinkFiltration_mono_threshold`,
  `PreAbstractSimplicialComplex.dowkerSourceFiltration_eq_of_max_le`,
  `PreAbstractSimplicialComplex.dowkerSinkFiltration_eq_of_max_le`,
  `PreAbstractSimplicialComplex.exists_dowkerFiltration_stabilization` (and abstract variants):
  filtration monotonicity and stabilization above the maximum finite entry.
- `AbstractSimplicialComplex.dowker_orderFreeReducedBetti_eq`,
  `AbstractSimplicialComplex.dowkerSource_orderFreeReducedBetti_eq_dowkerSink`,
  `AbstractSimplicialComplex.dowkerFiltration_orderFreeReducedBetti_eq`: equality of order-free
  reduced Betti numbers over `ℝ`.
- `AbstractSimplicialComplex.dowker_fin3_fin4_circle_witness`,
  `AbstractSimplicialComplex.dowkerFiltration_fin3_fin4_witness`: dimensional-asymmetry and
  filtration witnesses on `Fin 3` and `Fin 4`.

## References

- C. H. Dowker, *Homology Groups of Relations*, Ann. of Math. (2) 56 (1952), 84–95,
  doi:10.2307/1969768.
- S. Chowdhury and F. Mémoli, *A functorial Dowker theorem and persistent homology of asymmetric
  networks*, J. Appl. Comput. Topol. 2 (2018), 115–175, doi:10.1007/s41468-018-0020-6.
- Ž. Virk, *Rips Complexes as Nerves and a Functorial Dowker-Nerve Diagram*, Mediterr. J. Math.
  18 (2021), 58, doi:10.1007/s00009-021-01699-4.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  Vol. 21, Springer, Berlin, 2007, doi:10.1007/978-3-540-71962-5.
* Tobias Timofeyev, Christopher Potvin, Benjamin Jones, Kristin M. Kurianski, Miguel Lopez, et
  al., *Asymmetrically Weighted Dowker Persistence and Applications in Dynamical Systems*,
  arXiv:2601.04559 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open scoped ENNReal Topology

/-! ### 1. Sublevel Relations and Pre-Abstract Dowker Complexes -/

namespace PreAbstractSimplicialComplex

section Sublevel

/-- Sublevel relation `w x y ≤ δ` associated to an extended nonnegative weight function
`w : X → Y → ℝ≥0∞` and threshold `δ : ℝ≥0∞`. -/
@[expose] def dowkerSublevel {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (x : X) (y : Y) : Prop :=
  w x y ≤ δ

/-- Definitional unfolding of `dowkerSublevel`. -/
theorem dowkerSublevel_def {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) (x : X) (y : Y) :
    dowkerSublevel w δ x y = (w x y ≤ δ) :=
  rfl

/-- Unfolding characterization for `dowkerSublevel`. -/
@[simp, grind =]
theorem dowkerSublevel_iff {X Y : Type*} {w : X → Y → ℝ≥0∞} {δ : ℝ≥0∞} {x : X} {y : Y} :
    dowkerSublevel w δ x y ↔ w x y ≤ δ :=
  Iff.rfl

end Sublevel

section DowkerPrecomplex

/-- The **Dowker complex** of a binary relation `R : X → Y → Prop` on vertex type `X`:
its faces are the nonempty finite subsets `σ : Finset X` admitting a common witness `y : Y`
with `R x y` for all `x ∈ σ`. -/
@[expose] def dowkerComplex {X Y : Type*} (R : X → Y → Prop) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, R x y}
  isRelLowerSet_faces := fun {_} ⟨hσ, y, hy⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, y, fun x hx ↦ hy x (hτσ hx)⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerComplex`. -/
theorem dowkerComplex_def {X Y : Type*} (R : X → Y → Prop) :
    (dowkerComplex R).faces = {σ : Finset X | σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, R x y} :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.dowkerComplex`. -/
@[simp, grind =]
theorem mem_dowkerComplex_iff {X Y : Type*} {R : X → Y → Prop} {σ : Finset X} :
    σ ∈ dowkerComplex R ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, R x y :=
  Iff.rfl

/-- The **source Dowker complex** of a binary relation `E : X → Y → Prop` on vertex type `Y`:
nonempty finite subsets `σ : Finset Y` sharing a common source `x : X` with `E x y` for all
`y ∈ σ`. -/
@[expose] def dowkerSource {X Y : Type*} (E : X → Y → Prop) : PreAbstractSimplicialComplex Y :=
  dowkerComplex (fun y x ↦ E x y)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerSource`. -/
theorem dowkerSource_def {X Y : Type*} (E : X → Y → Prop) :
    dowkerSource E = dowkerComplex (fun y x ↦ E x y) :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.dowkerSource`. -/
@[simp, grind =]
theorem mem_dowkerSource_iff {X Y : Type*} {E : X → Y → Prop} {σ : Finset Y} :
    σ ∈ dowkerSource E ↔ σ.Nonempty ∧ ∃ x : X, ∀ y ∈ σ, E x y :=
  Iff.rfl

/-- The **sink Dowker complex** of a binary relation `E : X → Y → Prop` on vertex type `X`:
nonempty finite subsets `σ : Finset X` sharing a common sink `y : Y` with `E x y` for all
`x ∈ σ`. -/
@[expose] def dowkerSink {X Y : Type*} (E : X → Y → Prop) : PreAbstractSimplicialComplex X :=
  dowkerComplex E

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerSink`. -/
theorem dowkerSink_def {X Y : Type*} (E : X → Y → Prop) :
    dowkerSink E = dowkerComplex E :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.dowkerSink`. -/
@[simp, grind =]
theorem mem_dowkerSink_iff {X Y : Type*} {E : X → Y → Prop} {σ : Finset X} :
    σ ∈ dowkerSink E ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, E x y :=
  Iff.rfl

/-- The sink Dowker complex of `E` coincides with the source Dowker complex of `flip E`. -/
theorem dowkerSink_eq_dowkerSource_flip {X Y : Type*} (E : X → Y → Prop) :
    dowkerSink E = dowkerSource (flip E) :=
  rfl

/-- Monotonicity of `PreAbstractSimplicialComplex.dowkerComplex` under relation inclusion. -/
theorem dowkerComplex_mono {X Y : Type*} {R₁ R₂ : X → Y → Prop}
    (h : ∀ x y, R₁ x y → R₂ x y) :
    dowkerComplex R₁ ≤ dowkerComplex R₂ :=
  fun _ ⟨hσ, y, hy⟩ ↦ ⟨hσ, y, fun x hx ↦ h x y (hy x hx)⟩

/-- Monotonicity of `PreAbstractSimplicialComplex.dowkerSource` under relation inclusion. -/
theorem dowkerSource_mono {X Y : Type*} {E₁ E₂ : X → Y → Prop}
    (h : ∀ x y, E₁ x y → E₂ x y) :
    dowkerSource E₁ ≤ dowkerSource E₂ :=
  dowkerComplex_mono fun y x hxy ↦ h x y hxy

/-- Monotonicity of `PreAbstractSimplicialComplex.dowkerSink` under relation inclusion. -/
theorem dowkerSink_mono {X Y : Type*} {E₁ E₂ : X → Y → Prop}
    (h : ∀ x y, E₁ x y → E₂ x y) :
    dowkerSink E₁ ≤ dowkerSink E₂ :=
  dowkerComplex_mono h

/-- If there exists a universal witness `y₀ : Y` related to every `x : X`, then `dowkerComplex R`
is the full complex `⊤`. -/
theorem dowkerComplex_eq_top_of_universal {X Y : Type*} {R : X → Y → Prop}
    (h : ∃ y₀ : Y, ∀ x : X, R x y₀) :
    dowkerComplex R = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := h
  exact le_antisymm (fun _ hσ ↦ hσ.1) (fun _ hσ ↦ ⟨hσ, y₀, fun x _ ↦ hy₀ x⟩)

/-- If there exists a universal source `x₀ : X` related to every `y : Y`, then `dowkerSource E`
is the full complex `⊤`. -/
theorem dowkerSource_eq_top_of_universal {X Y : Type*} {E : X → Y → Prop}
    (h : ∃ x₀ : X, ∀ y : Y, E x₀ y) :
    dowkerSource E = ⊤ :=
  dowkerComplex_eq_top_of_universal h

/-- If there exists a universal sink `y₀ : Y` related to every `x : X`, then `dowkerSink E`
is the full complex `⊤`. -/
theorem dowkerSink_eq_top_of_universal {X Y : Type*} {E : X → Y → Prop}
    (h : ∃ y₀ : Y, ∀ x : X, E x y₀) :
    dowkerSink E = ⊤ :=
  dowkerComplex_eq_top_of_universal h

/-- If `x₀ : X` is related to every `y : Y` and `Y` is nonempty, then `dowkerComplex R` is a
cone with apex `x₀`. -/
theorem dowkerComplex_isCone_of_universal {X Y : Type*} [DecidableEq X] [Nonempty Y]
    {R : X → Y → Prop} {x₀ : X} (hx₀ : ∀ y : Y, R x₀ y) :
    IsCone (dowkerComplex R) x₀ where
  apex_mem := by
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨Finset.singleton_nonempty x₀, y, fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact hx₀ y⟩
  insert_mem σ hσ := by
    obtain ⟨_, y, hy⟩ := hσ
    exact ⟨Finset.insert_nonempty x₀ σ, y, fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxσ
      · exact hx₀ y
      · exact hy x hxσ⟩

/-- If `y₀ : Y` is a universal sink (`∀ x, E x y₀`) and `X` is nonempty, then `dowkerSource E`
is a cone with apex `y₀`. -/
theorem dowkerSource_isCone_of_universal {X Y : Type*} [DecidableEq Y] [Nonempty X]
    {E : X → Y → Prop} {y₀ : Y} (hy₀ : ∀ x : X, E x y₀) :
    IsCone (dowkerSource E) y₀ :=
  dowkerComplex_isCone_of_universal hy₀

/-- If `x₀ : X` is a universal source (`∀ y, E x₀ y`) and `Y` is nonempty, then `dowkerSink E`
is a cone with apex `x₀`. -/
theorem dowkerSink_isCone_of_universal {X Y : Type*} [DecidableEq X] [Nonempty Y]
    {E : X → Y → Prop} {x₀ : X} (hx₀ : ∀ y : Y, E x₀ y) :
    IsCone (dowkerSink E) x₀ :=
  dowkerComplex_isCone_of_universal hx₀

end DowkerPrecomplex

/-! ### 2. `ℝ≥0∞`-Valued Dowker Filtrations (Pre-Abstract) -/

section DowkerPrecomplexFiltration

/-- The **source Dowker filtration** of `w : X → Y → ℝ≥0∞` at threshold `δ : ℝ≥0∞` as a
`PreAbstractSimplicialComplex Y`: `σ` is a face iff `σ` is nonempty and some `x : X` satisfies
`w x y ≤ δ` for all `y ∈ σ`. -/
@[expose] def dowkerSourceFiltration {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) :
    PreAbstractSimplicialComplex Y :=
  dowkerSource (dowkerSublevel w δ)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerSourceFiltration`. -/
theorem dowkerSourceFiltration_def {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) :
    dowkerSourceFiltration w δ = dowkerSource (dowkerSublevel w δ) :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.dowkerSourceFiltration`. -/
@[simp, grind =]
theorem mem_dowkerSourceFiltration_iff {X Y : Type*} {w : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    {σ : Finset Y} :
    σ ∈ dowkerSourceFiltration w δ ↔ σ.Nonempty ∧ ∃ x : X, ∀ y ∈ σ, w x y ≤ δ :=
  Iff.rfl

/-- The **sink Dowker filtration** of `w : X → Y → ℝ≥0∞` at threshold `δ : ℝ≥0∞` as a
`PreAbstractSimplicialComplex X`: `σ` is a face iff `σ` is nonempty and some `y : Y` satisfies
`w x y ≤ δ` for all `x ∈ σ`. -/
@[expose] def dowkerSinkFiltration {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) :
    PreAbstractSimplicialComplex X :=
  dowkerSink (dowkerSublevel w δ)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.dowkerSinkFiltration`. -/
theorem dowkerSinkFiltration_def {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) :
    dowkerSinkFiltration w δ = dowkerSink (dowkerSublevel w δ) :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.dowkerSinkFiltration`. -/
@[simp, grind =]
theorem mem_dowkerSinkFiltration_iff {X Y : Type*} {w : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    {σ : Finset X} :
    σ ∈ dowkerSinkFiltration w δ ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, w x y ≤ δ :=
  Iff.rfl

/-- Threshold monotonicity of `PreAbstractSimplicialComplex.dowkerSourceFiltration`. -/
theorem dowkerSourceFiltration_mono_threshold {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) :
    dowkerSourceFiltration w δ₁ ≤ dowkerSourceFiltration w δ₂ :=
  dowkerSource_mono fun _ _ hxy ↦ hxy.trans h

/-- Threshold monotonicity of `PreAbstractSimplicialComplex.dowkerSinkFiltration`. -/
theorem dowkerSinkFiltration_mono_threshold {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₁ δ₂ : ℝ≥0∞} (h : δ₁ ≤ δ₂) :
    dowkerSinkFiltration w δ₁ ≤ dowkerSinkFiltration w δ₂ :=
  dowkerSink_mono fun _ _ hxy ↦ hxy.trans h

/-- Stabilization of `PreAbstractSimplicialComplex.dowkerSourceFiltration` above a finite upper
bound `δ₀` on all finite entries `w x y < ⊤`. -/
theorem dowkerSourceFiltration_eq_of_max_le {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₀ δ : ℝ≥0∞} (hmax : ∀ x y, w x y < ⊤ → w x y ≤ δ₀)
    (hδ₀ : δ₀ ≤ δ) (hδ : δ < ⊤) :
    dowkerSourceFiltration w δ = dowkerSourceFiltration w δ₀ := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_dowkerSourceFiltration_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ forall₂_congr fun y _ ↦ ?_
  exact ⟨fun h ↦ hmax x y (lt_of_le_of_lt h hδ), fun h ↦ h.trans hδ₀⟩

/-- Stabilization of `PreAbstractSimplicialComplex.dowkerSinkFiltration` above a finite upper
bound `δ₀` on all finite entries `w x y < ⊤`. -/
theorem dowkerSinkFiltration_eq_of_max_le {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₀ δ : ℝ≥0∞} (hmax : ∀ x y, w x y < ⊤ → w x y ≤ δ₀)
    (hδ₀ : δ₀ ≤ δ) (hδ : δ < ⊤) :
    dowkerSinkFiltration w δ = dowkerSinkFiltration w δ₀ := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_dowkerSinkFiltration_iff]
  refine and_congr_right fun _ ↦ exists_congr fun y ↦ forall₂_congr fun x _ ↦ ?_
  exact ⟨fun h ↦ hmax x y (lt_of_le_of_lt h hδ), fun h ↦ h.trans hδ₀⟩

/-- For finite vertex types `X` and `Y`, any `ℝ≥0∞`-valued weight matrix `w : X → Y → ℝ≥0∞`
admits a finite threshold `δ₀ < ⊤` above which both source and sink Dowker filtrations stabilize
for all finite `δ ≥ δ₀`. -/
theorem exists_dowkerFiltration_stabilization {X Y : Type*} [Finite X] [Finite Y]
    (w : X → Y → ℝ≥0∞) :
    ∃ δ₀ : ℝ≥0∞, δ₀ < ⊤ ∧
      (∀ x y, w x y < ⊤ → w x y ≤ δ₀) ∧
      ∀ δ : ℝ≥0∞, δ₀ ≤ δ → δ < ⊤ →
        dowkerSourceFiltration w δ = dowkerSourceFiltration w δ₀ ∧
        dowkerSinkFiltration w δ = dowkerSinkFiltration w δ₀ := by
  classical
  let instX : Fintype X := Fintype.ofFinite X
  let instY : Fintype Y := Fintype.ofFinite Y
  let S : Finset ℝ≥0∞ :=
    ((Finset.univ : Finset (X × Y)).image fun p ↦ w p.1 p.2).filter (· < ⊤)
  refine ⟨S.sup id, (Finset.sup_lt_iff bot_lt_top).mpr fun a ha ↦
    (Finset.mem_filter.mp ha).2, fun x y hxy ↦ ?_, fun δ hδ₀ hδ ↦ ?_⟩
  · exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩, hxy⟩)
  · have hmax : ∀ x y, w x y < ⊤ → w x y ≤ S.sup id := fun x y hxy ↦
      Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩, hxy⟩)
    exact ⟨dowkerSourceFiltration_eq_of_max_le w hmax hδ₀ hδ,
      dowkerSinkFiltration_eq_of_max_le w hmax hδ₀ hδ⟩

end DowkerPrecomplexFiltration

end PreAbstractSimplicialComplex

/-! ### 3. Abstract Dowker Complexes and Filtrations -/

namespace AbstractSimplicialComplex

section DowkerComplex

/-- The **Dowker complex** of a left-total binary relation `R : X → Y → Prop`
(`∀ x, ∃ y, R x y`) as an `AbstractSimplicialComplex X`. -/
@[expose] def dowkerComplex {X Y : Type*} (R : X → Y → Prop) (hX : ∀ x : X, ∃ y : Y, R x y) :
    AbstractSimplicialComplex X where
  toPreAbstractSimplicialComplex := PreAbstractSimplicialComplex.dowkerComplex R
  singleton_mem x := by
    obtain ⟨y, hy⟩ := hX x
    exact ⟨Finset.singleton_nonempty x, y, fun z hz ↦ by
      rw [Finset.mem_singleton.mp hz]; exact hy⟩

/-- Forgetting the singleton-face witness from `AbstractSimplicialComplex.dowkerComplex` recovers
`PreAbstractSimplicialComplex.dowkerComplex`. -/
@[simp]
theorem dowkerComplex_toPreAbstractSimplicialComplex {X Y : Type*} (R : X → Y → Prop)
    (hX : ∀ x : X, ∃ y : Y, R x y) :
    (dowkerComplex R hX).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.dowkerComplex R :=
  rfl

/-- Definitional face set of `AbstractSimplicialComplex.dowkerComplex`. -/
theorem dowkerComplex_def {X Y : Type*} (R : X → Y → Prop) (hX : ∀ x : X, ∃ y : Y, R x y) :
    (dowkerComplex R hX).faces = {σ : Finset X | σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, R x y} :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.dowkerComplex`. -/
@[simp, grind =]
theorem mem_dowkerComplex_iff {X Y : Type*} {R : X → Y → Prop}
    {hX : ∀ x : X, ∃ y : Y, R x y} {σ : Finset X} :
    σ ∈ dowkerComplex R hX ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, R x y :=
  Iff.rfl

/-- The **source Dowker complex** of a right-total binary relation `E : X → Y → Prop`
(`∀ y, ∃ x, E x y`) as an `AbstractSimplicialComplex Y`. -/
@[expose] def dowkerSource {X Y : Type*} (E : X → Y → Prop) (hsrc : ∀ y : Y, ∃ x : X, E x y) :
    AbstractSimplicialComplex Y :=
  dowkerComplex (fun y x ↦ E x y) hsrc

/-- Forgetting the singleton-face witness from `AbstractSimplicialComplex.dowkerSource` recovers
`PreAbstractSimplicialComplex.dowkerSource`. -/
@[simp]
theorem dowkerSource_toPreAbstractSimplicialComplex {X Y : Type*} (E : X → Y → Prop)
    (hsrc : ∀ y : Y, ∃ x : X, E x y) :
    (dowkerSource E hsrc).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.dowkerSource E :=
  rfl

/-- Definitional unfolding of `AbstractSimplicialComplex.dowkerSource`. -/
theorem dowkerSource_def {X Y : Type*} (E : X → Y → Prop) (hsrc : ∀ y : Y, ∃ x : X, E x y) :
    dowkerSource E hsrc = dowkerComplex (fun y x ↦ E x y) hsrc :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.dowkerSource`. -/
@[simp, grind =]
theorem mem_dowkerSource_iff {X Y : Type*} {E : X → Y → Prop}
    {hsrc : ∀ y : Y, ∃ x : X, E x y} {σ : Finset Y} :
    σ ∈ dowkerSource E hsrc ↔ σ.Nonempty ∧ ∃ x : X, ∀ y ∈ σ, E x y :=
  Iff.rfl

/-- The **sink Dowker complex** of a left-total binary relation `E : X → Y → Prop`
(`∀ x, ∃ y, E x y`) as an `AbstractSimplicialComplex X`. -/
@[expose] def dowkerSink {X Y : Type*} (E : X → Y → Prop) (hsink : ∀ x : X, ∃ y : Y, E x y) :
    AbstractSimplicialComplex X :=
  dowkerComplex E hsink

/-- Forgetting the singleton-face witness from `AbstractSimplicialComplex.dowkerSink` recovers
`PreAbstractSimplicialComplex.dowkerSink`. -/
@[simp]
theorem dowkerSink_toPreAbstractSimplicialComplex {X Y : Type*} (E : X → Y → Prop)
    (hsink : ∀ x : X, ∃ y : Y, E x y) :
    (dowkerSink E hsink).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.dowkerSink E :=
  rfl

/-- Definitional unfolding of `AbstractSimplicialComplex.dowkerSink`. -/
theorem dowkerSink_def {X Y : Type*} (E : X → Y → Prop) (hsink : ∀ x : X, ∃ y : Y, E x y) :
    dowkerSink E hsink = dowkerComplex E hsink :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.dowkerSink`. -/
@[simp, grind =]
theorem mem_dowkerSink_iff {X Y : Type*} {E : X → Y → Prop}
    {hsink : ∀ x : X, ∃ y : Y, E x y} {σ : Finset X} :
    σ ∈ dowkerSink E hsink ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, E x y :=
  Iff.rfl

/-- The sink Dowker complex of `E` coincides with the source Dowker complex of `flip E`. -/
theorem dowkerSink_eq_dowkerSource_flip {X Y : Type*} (E : X → Y → Prop)
    (hsink : ∀ x : X, ∃ y : Y, E x y) :
    dowkerSink E hsink = dowkerSource (flip E) hsink :=
  rfl

/-- Monotonicity of `AbstractSimplicialComplex.dowkerComplex` under relation inclusion. -/
theorem dowkerComplex_mono {X Y : Type*} {R₁ R₂ : X → Y → Prop}
    (hX₁ : ∀ x : X, ∃ y : Y, R₁ x y) (hX₂ : ∀ x : X, ∃ y : Y, R₂ x y)
    (h : ∀ x y, R₁ x y → R₂ x y) :
    dowkerComplex R₁ hX₁ ≤ dowkerComplex R₂ hX₂ :=
  PreAbstractSimplicialComplex.dowkerComplex_mono h

/-- Monotonicity of `AbstractSimplicialComplex.dowkerSource` under relation inclusion. -/
theorem dowkerSource_mono {X Y : Type*} {E₁ E₂ : X → Y → Prop}
    (hsrc₁ : ∀ y : Y, ∃ x : X, E₁ x y) (hsrc₂ : ∀ y : Y, ∃ x : X, E₂ x y)
    (h : ∀ x y, E₁ x y → E₂ x y) :
    dowkerSource E₁ hsrc₁ ≤ dowkerSource E₂ hsrc₂ :=
  PreAbstractSimplicialComplex.dowkerSource_mono h

/-- Monotonicity of `AbstractSimplicialComplex.dowkerSink` under relation inclusion. -/
theorem dowkerSink_mono {X Y : Type*} {E₁ E₂ : X → Y → Prop}
    (hsink₁ : ∀ x : X, ∃ y : Y, E₁ x y) (hsink₂ : ∀ x : X, ∃ y : Y, E₂ x y)
    (h : ∀ x y, E₁ x y → E₂ x y) :
    dowkerSink E₁ hsink₁ ≤ dowkerSink E₂ hsink₂ :=
  PreAbstractSimplicialComplex.dowkerSink_mono h

/-- If there exists a universal witness `y₀ : Y` related to every `x : X`, then
`AbstractSimplicialComplex.dowkerComplex R hX` equals `⊤`. -/
theorem dowkerComplex_eq_top_of_universal {X Y : Type*} {R : X → Y → Prop}
    (hX : ∀ x : X, ∃ y : Y, R x y) (h : ∃ y₀ : Y, ∀ x : X, R x y₀) :
    dowkerComplex R hX = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [← mem_toPreAbstractSimplicialComplex, dowkerComplex_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.dowkerComplex_eq_top_of_universal h]
  rfl

/-- If there exists a universal source `x₀ : X` related to every `y : Y`, then
`AbstractSimplicialComplex.dowkerSource E hsrc` equals `⊤`. -/
theorem dowkerSource_eq_top_of_universal {X Y : Type*} {E : X → Y → Prop}
    (hsrc : ∀ y : Y, ∃ x : X, E x y) (h : ∃ x₀ : X, ∀ y : Y, E x₀ y) :
    dowkerSource E hsrc = ⊤ :=
  dowkerComplex_eq_top_of_universal hsrc h

/-- If there exists a universal sink `y₀ : Y` related to every `x : X`, then
`AbstractSimplicialComplex.dowkerSink E hsink` equals `⊤`. -/
theorem dowkerSink_eq_top_of_universal {X Y : Type*} {E : X → Y → Prop}
    (hsink : ∀ x : X, ∃ y : Y, E x y) (h : ∃ y₀ : Y, ∀ x : X, E x y₀) :
    dowkerSink E hsink = ⊤ :=
  dowkerComplex_eq_top_of_universal hsink h

/-- If `x₀ : X` is related to every `y : Y`, then `AbstractSimplicialComplex.dowkerComplex R hX`
is a cone with apex `x₀`. -/
theorem dowkerComplex_isCone_of_universal {X Y : Type*} [DecidableEq X]
    {R : X → Y → Prop} (hX : ∀ x : X, ∃ y : Y, R x y) {x₀ : X} (hx₀ : ∀ y : Y, R x₀ y) :
    PreAbstractSimplicialComplex.IsCone (dowkerComplex R hX).toPreAbstractSimplicialComplex x₀ := by
  let instY : Nonempty Y := ⟨(hX x₀).choose⟩
  exact PreAbstractSimplicialComplex.dowkerComplex_isCone_of_universal hx₀

/-- If `y₀ : Y` is a universal sink (`∀ x, E x y₀`), then
`AbstractSimplicialComplex.dowkerSource E hsrc` is a cone with apex `y₀`. -/
theorem dowkerSource_isCone_of_universal {X Y : Type*} [DecidableEq Y]
    {E : X → Y → Prop} (hsrc : ∀ y : Y, ∃ x : X, E x y) {y₀ : Y} (hy₀ : ∀ x : X, E x y₀) :
    PreAbstractSimplicialComplex.IsCone (dowkerSource E hsrc).toPreAbstractSimplicialComplex y₀ :=
  dowkerComplex_isCone_of_universal hsrc hy₀

/-- If `x₀ : X` is a universal source (`∀ y, E x₀ y`), then
`AbstractSimplicialComplex.dowkerSink E hsink` is a cone with apex `x₀`. -/
theorem dowkerSink_isCone_of_universal {X Y : Type*} [DecidableEq X]
    {E : X → Y → Prop} (hsink : ∀ x : X, ∃ y : Y, E x y) {x₀ : X} (hx₀ : ∀ y : Y, E x₀ y) :
    PreAbstractSimplicialComplex.IsCone (dowkerSink E hsink).toPreAbstractSimplicialComplex x₀ :=
  dowkerComplex_isCone_of_universal hsink hx₀

end DowkerComplex

section DowkerFiltration

/-- The **source Dowker filtration** of `w : X → Y → ℝ≥0∞` at threshold `δ : ℝ≥0∞` (when every
`y : Y` admits some `x : X` with `w x y ≤ δ`) as an `AbstractSimplicialComplex Y`. -/
@[expose] def dowkerSourceFiltration {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) : AbstractSimplicialComplex Y :=
  dowkerSource (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsrc

/-- Forgetting the singleton-face witness from `AbstractSimplicialComplex.dowkerSourceFiltration`
recovers `PreAbstractSimplicialComplex.dowkerSourceFiltration`. -/
@[simp]
theorem dowkerSourceFiltration_toPreAbstractSimplicialComplex {X Y : Type*}
    (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) :
    (dowkerSourceFiltration w δ hsrc).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.dowkerSourceFiltration w δ :=
  rfl

/-- Definitional unfolding of `AbstractSimplicialComplex.dowkerSourceFiltration`. -/
theorem dowkerSourceFiltration_def {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) :
    dowkerSourceFiltration w δ hsrc =
      dowkerSource (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsrc :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.dowkerSourceFiltration`. -/
@[simp, grind =]
theorem mem_dowkerSourceFiltration_iff {X Y : Type*} {w : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    {hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ} {σ : Finset Y} :
    σ ∈ dowkerSourceFiltration w δ hsrc ↔ σ.Nonempty ∧ ∃ x : X, ∀ y ∈ σ, w x y ≤ δ :=
  Iff.rfl

/-- The **sink Dowker filtration** of `w : X → Y → ℝ≥0∞` at threshold `δ : ℝ≥0∞` (when every
`x : X` admits some `y : Y` with `w x y ≤ δ`) as an `AbstractSimplicialComplex X`. -/
@[expose] def dowkerSinkFiltration {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ) : AbstractSimplicialComplex X :=
  dowkerSink (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsink

/-- Forgetting the singleton-face witness from `AbstractSimplicialComplex.dowkerSinkFiltration`
recovers `PreAbstractSimplicialComplex.dowkerSinkFiltration`. -/
@[simp]
theorem dowkerSinkFiltration_toPreAbstractSimplicialComplex {X Y : Type*}
    (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞) (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ) :
    (dowkerSinkFiltration w δ hsink).toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.dowkerSinkFiltration w δ :=
  rfl

/-- Definitional unfolding of `AbstractSimplicialComplex.dowkerSinkFiltration`. -/
theorem dowkerSinkFiltration_def {X Y : Type*} (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ) :
    dowkerSinkFiltration w δ hsink =
      dowkerSink (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsink :=
  rfl

/-- Face membership characterization for `AbstractSimplicialComplex.dowkerSinkFiltration`. -/
@[simp, grind =]
theorem mem_dowkerSinkFiltration_iff {X Y : Type*} {w : X → Y → ℝ≥0∞} {δ : ℝ≥0∞}
    {hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ} {σ : Finset X} :
    σ ∈ dowkerSinkFiltration w δ hsink ↔ σ.Nonempty ∧ ∃ y : Y, ∀ x ∈ σ, w x y ≤ δ :=
  Iff.rfl

/-- Threshold monotonicity of `AbstractSimplicialComplex.dowkerSourceFiltration`. -/
theorem dowkerSourceFiltration_mono_threshold {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₁ δ₂ : ℝ≥0∞} (hsrc₁ : ∀ y : Y, ∃ x : X, w x y ≤ δ₁)
    (hsrc₂ : ∀ y : Y, ∃ x : X, w x y ≤ δ₂) (h : δ₁ ≤ δ₂) :
    dowkerSourceFiltration w δ₁ hsrc₁ ≤ dowkerSourceFiltration w δ₂ hsrc₂ :=
  PreAbstractSimplicialComplex.dowkerSourceFiltration_mono_threshold w h

/-- Threshold monotonicity of `AbstractSimplicialComplex.dowkerSinkFiltration`. -/
theorem dowkerSinkFiltration_mono_threshold {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₁ δ₂ : ℝ≥0∞} (hsink₁ : ∀ x : X, ∃ y : Y, w x y ≤ δ₁)
    (hsink₂ : ∀ x : X, ∃ y : Y, w x y ≤ δ₂) (h : δ₁ ≤ δ₂) :
    dowkerSinkFiltration w δ₁ hsink₁ ≤ dowkerSinkFiltration w δ₂ hsink₂ :=
  PreAbstractSimplicialComplex.dowkerSinkFiltration_mono_threshold w h

/-- Stabilization of `AbstractSimplicialComplex.dowkerSourceFiltration` above a finite upper
bound `δ₀` on all finite entries `w x y < ⊤`. -/
theorem dowkerSourceFiltration_eq_of_max_le {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₀ δ : ℝ≥0∞} {hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ}
    (hmax : ∀ x y, w x y < ⊤ → w x y ≤ δ₀) (hδ₀ : δ₀ ≤ δ) (hδ : δ < ⊤) :
    dowkerSourceFiltration w δ hsrc =
      dowkerSourceFiltration w δ₀ fun y ↦
        let ⟨x, hx⟩ := hsrc y
        ⟨x, hmax x y (lt_of_le_of_lt hx hδ)⟩ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [← mem_toPreAbstractSimplicialComplex, ← mem_toPreAbstractSimplicialComplex,
    dowkerSourceFiltration_toPreAbstractSimplicialComplex,
    dowkerSourceFiltration_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.dowkerSourceFiltration_eq_of_max_le w hmax hδ₀ hδ]

/-- Stabilization of `AbstractSimplicialComplex.dowkerSinkFiltration` above a finite upper
bound `δ₀` on all finite entries `w x y < ⊤`. -/
theorem dowkerSinkFiltration_eq_of_max_le {X Y : Type*} (w : X → Y → ℝ≥0∞)
    {δ₀ δ : ℝ≥0∞} {hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ}
    (hmax : ∀ x y, w x y < ⊤ → w x y ≤ δ₀) (hδ₀ : δ₀ ≤ δ) (hδ : δ < ⊤) :
    dowkerSinkFiltration w δ hsink =
      dowkerSinkFiltration w δ₀ fun x ↦
        let ⟨y, hy⟩ := hsink x
        ⟨y, hmax x y (lt_of_le_of_lt hy hδ)⟩ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [← mem_toPreAbstractSimplicialComplex, ← mem_toPreAbstractSimplicialComplex,
    dowkerSinkFiltration_toPreAbstractSimplicialComplex,
    dowkerSinkFiltration_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.dowkerSinkFiltration_eq_of_max_le w hmax hδ₀ hδ]

end DowkerFiltration

/-! ### 4. Dowker's Theorem (Homotopy Equivalence, Singular Homology, Reduced Betti) -/

section DowkerTheorem

/-- **Dowker's Theorem (Homotopy Equivalence).** For finite types `X` and `Y` and a binary relation
`R : X → Y → Prop` that is both left-total and right-total, the geometric realizations of the
Dowker complex `dowkerComplex R hX` and its transpose `dowkerComplex (Function.swap R) hY` are
homotopy equivalent. -/
def dowkerHomotopyEquiv {X Y : Type*} [Finite X] [Finite Y]
    (R : X → Y → Prop) (hX : ∀ x : X, ∃ y : Y, R x y) (hY : ∀ y : Y, ∃ x : X, R x y) :
    ContinuousMap.HomotopyEquiv
      (Realization (dowkerComplex R hX))
      (Realization (dowkerComplex (Function.swap R) hY)) := by
  classical
  let instX : Fintype X := Fintype.ofFinite X
  let instY : Fintype Y := Fintype.ofFinite Y
  let K := dowkerComplex R hX
  let L := dowkerComplex (Function.swap R) hY
  -- Step 1: Embed `Realization L` as a closed subspace of `EuclideanSpace ℝ Y`.
  let Φ : (Y →₀ ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Y :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ Y).trans (WithLp.linearEquiv 2 ℝ (Y → ℝ)).symm
  let ιL : Realization L → EuclideanSpace ℝ Y := fun z ↦ Φ z.val
  have hιL : Topology.IsClosedEmbedding ιL := by
    have hcoe : Topology.IsClosedEmbedding (fun z : Realization L ↦ (z.val : Y → ℝ)) :=
      L.isClosedEmbedding_realization_coe (Set.toFinite L.faces)
    let hLp : (Y → ℝ) ≃ₜ EuclideanSpace ℝ Y :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Y ↦ ℝ)).symm.toHomeomorph
    exact hLp.isClosedEmbedding.comp hcoe
  -- Step 2: Cover `Set.range ιL` by closed convex simplices `U x` indexed by `x : X`.
  let τ : X → Finset Y := fun x ↦ Finset.univ.filter (fun y ↦ R x y)
  have hτ_mem : ∀ x : X, τ x ∈ L := fun x ↦
    mem_dowkerComplex_iff.mpr ⟨⟨(hX x).choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hX x).choose_spec⟩⟩,
      x, fun y hy ↦ (Finset.mem_filter.mp hy).2⟩
  let e : Y → EuclideanSpace ℝ Y := fun y ↦ Φ (Finsupp.single y (1 : ℝ))
  let U : X → Set (EuclideanSpace ℝ Y) := fun x ↦ convexHull ℝ (e '' (τ x : Set Y))
  have hU : ∀ x : X, (U x).Nonempty := fun x ↦
    ⟨e (hX x).choose, subset_convexHull ℝ _ ⟨(hX x).choose,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hX x).choose_spec⟩), rfl⟩⟩
  have hU_closed : ∀ x : X, IsClosed (U x) := fun x ↦
    ((τ x).finite_toSet.image e).isCompact_convexHull ℝ |>.isClosed
  have hU_conv : ∀ x : X, Convex ℝ (U x) := fun _ ↦ convex_convexHull ℝ _
  have hU_eq : ∀ x : X,
      U x = Φ '' convexHull ℝ ((τ x).image (fun y ↦ Finsupp.single y (1 : ℝ)) : Set (Y →₀ ℝ)) :=
    fun x ↦ by
      dsimp only [U, e]
      rw [Finset.coe_image, ← Set.image_image]
      exact (Φ.toLinearMap.image_convexHull _).symm
  -- Step 3: Show `⋃ x : X, U x = Set.range ιL`.
  have hUnionEq : (⋃ x : X, U x) = Set.range ιL := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨x, hp⟩
      rw [hU_eq x] at hp
      obtain ⟨z₀, hz₀, rfl⟩ := hp
      exact ⟨⟨z₀, mem_realization_iff.mpr ⟨τ x, hτ_mem x, hz₀⟩⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨σ, hσ, hz⟩ := mem_realization_iff.mp z.property
      obtain ⟨_, x, hx⟩ := mem_dowkerComplex_iff.mp hσ
      have hστ : σ ⊆ τ x := fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx y hy⟩
      refine ⟨x, ?_⟩
      rw [hU_eq x]
      exact ⟨z.val, convexHull_mono (Finset.coe_subset.mpr (Finset.image_mono _ hστ)) hz, rfl⟩
  -- Step 4: Identify `K` with the nerve `nerve U hU`.
  have hKN : K = nerve U hU := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_dowkerComplex_iff, mem_nerve_iff]
    refine and_congr_right fun hσ ↦ ?_
    simp only [Set.Nonempty, Set.mem_iInter]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e y, fun x hx ↦ subset_convexHull ℝ _ ⟨y, Finset.mem_coe.mpr ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy x hx⟩
    · rintro ⟨p, hp⟩
      obtain ⟨x₀, hx₀⟩ := hσ
      have hp₀ := hp x₀ hx₀
      rw [hU_eq x₀] at hp₀
      obtain ⟨z₀, hz₀, rfl⟩ := hp₀
      have hsum : z₀.sum (fun _ r ↦ r) = 1 :=
        StandardSimplex.sum_eq_one (σ := τ x₀) ⟨z₀, hz₀⟩
      have hsupp_ne : z₀.support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro hzero
        rw [hzero, Finsupp.sum_zero_index] at hsum
        norm_num at hsum
      obtain ⟨y, hy⟩ := hsupp_ne
      refine ⟨y, fun x hx ↦ ?_⟩
      have hpx := hp x hx
      rw [hU_eq x] at hpx
      obtain ⟨z₁, hz₁, hz₁_eq⟩ := hpx
      have hz_eq : z₁ = z₀ := Φ.injective hz₁_eq
      subst hz_eq
      have hsupp_sub : z₁.support ⊆ τ x :=
        StandardSimplex.support_subset (σ := τ x) ⟨z₁, hz₁⟩
      exact (Finset.mem_filter.mp (hsupp_sub hy)).2
  -- Step 5: Compose realization homeomorphism, closed convex nerve equivalence, and embedding.
  let eKN : Realization K ≃ₜ Realization (nerve U hU) :=
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKN.le)
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion hKN.symm.le)
      (DFunLike.ext _ _ fun x ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
          PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
          PreAbstractSimplicialComplex.SimplicialMap.id_apply])
      (DFunLike.ext _ _ fun x ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
          PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
          PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply,
          PreAbstractSimplicialComplex.SimplicialMap.id_apply])
  exact eKN.toHomotopyEquiv.trans
    ((nerveClosedConvexHomotopyEquiv U hU hU_closed hU_conv).symm.trans
      ((Homeomorph.setCongr hUnionEq).toHomotopyEquiv.trans
        (hιL.isEmbedding.toHomeomorph).symm.toHomotopyEquiv))

/-- **Dowker's Theorem (Source–Sink Homotopy Equivalence).** For finite types `X` and `Y` and a
binary relation `E : X → Y → Prop` such that every `y : Y` has a source and every `x : X` has a
sink, the geometric realizations of `dowkerSource E hsrc` and `dowkerSink E hsink` are homotopy
equivalent. -/
def dowkerSourceHomotopyEquivDowkerSink {X Y : Type*} [Finite X] [Finite Y]
    (E : X → Y → Prop) (hsrc : ∀ y : Y, ∃ x : X, E x y) (hsink : ∀ x : X, ∃ y : Y, E x y) :
    ContinuousMap.HomotopyEquiv
      (Realization (dowkerSource E hsrc))
      (Realization (dowkerSink E hsink)) :=
  dowkerHomotopyEquiv (fun y x ↦ E x y) hsrc hsink

universe u v w

/-- **Dowker's Theorem (Singular Homology Isomorphism).** For finite types `X, Y : Type u` and a
left- and right-total relation `R : X → Y → Prop`, the realizations of `dowkerComplex R hX` and
`dowkerComplex (Function.swap R) hY` have isomorphic singular homology in every degree `n` with
coefficients in any object `M : C`. -/
def dowkerHomologyIso {X Y : Type u} [Finite X] [Finite Y]
    (R : X → Y → Prop) (hX : ∀ x : X, ∃ y : Y, R x y) (hY : ∀ y : Y, ∃ x : X, R x y)
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (M : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerComplex R hX))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerComplex (Function.swap R) hY))) :=
  (dowkerHomotopyEquiv R hX hY).singularHomologyIso M n

/-- **Dowker's Theorem (Source–Sink Singular Homology Isomorphism).** For finite types
`X, Y : Type u` and a left- and right-total relation `E : X → Y → Prop`, the realizations of
`dowkerSource E hsrc` and `dowkerSink E hsink` have isomorphic singular homology in every
degree `n`. -/
def dowkerSourceHomologyIsoDowkerSink {X Y : Type u} [Finite X] [Finite Y]
    (E : X → Y → Prop) (hsrc : ∀ y : Y, ∃ x : X, E x y) (hsink : ∀ x : X, ∃ y : Y, E x y)
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (M : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerSource E hsrc))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerSink E hsink))) :=
  dowkerHomologyIso (fun y x ↦ E x y) hsrc hsink C M n

private lemma orderFreeReducedBetti_succ_eq_finrank_singular {ι : Type u}
    (K : AbstractSimplicialComplex ι) (m : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K (ULift.{u} ℝ) (m + 1) =
      Module.finrank (ULift.{u} ℝ) (((AlgebraicTopology.singularHomologyFunctor.{u}
        (ModuleCat.{u} (ULift.{u} ℝ)) (m + 1)).obj
        (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization K))) := by
  let instOrd : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ,
    ← finrank_orderedSimplicialChainComplex_homology]
  exact (TauCeti.orderedSimplicialHomologyIsoSingularHomology
    K (ULift.{u} ℝ) (m + 1)).toLinearEquiv.finrank_eq

private lemma orderFreeReducedBetti_zero_add_one_eq_finrank_singular {ι : Type u}
    [Nonempty ι] [Finite ι] (K : AbstractSimplicialComplex ι) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K (ULift.{u} ℝ) 0 + 1 =
      Module.finrank (ULift.{u} ℝ) (((AlgebraicTopology.singularHomologyFunctor.{u}
        (ModuleCat.{u} (ULift.{u} ℝ)) 0).obj
        (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ))).obj (TopCat.of (Realization K))) := by
  let instOrd : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one,
    ← finrank_orderedSimplicialChainComplex_homology]
  exact (TauCeti.orderedSimplicialHomologyIsoSingularHomology
    K (ULift.{u} ℝ) 0).toLinearEquiv.finrank_eq

private lemma orderFreeReducedBetti_eq_zero_of_isEmpty {ι : Type u} [IsEmpty ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ d = 0 := by
  let instOrd : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def]
  let instEmpty : IsEmpty (K.RealizationCell d) :=
    ⟨fun c ↦ IsEmpty.false (Classical.choose (K.isRelLowerSet_faces.prop_of_mem c.val.property))⟩
  let instSub : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K ℝ d) :=
    (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient
      K ℝ d).toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton

/-- **Dowker's Theorem (Order-Free Reduced Betti Equality).** For finite types `X, Y : Type u` and
a left- and right-total relation `R : X → Y → Prop`, the Dowker complex `dowkerComplex R hX` and
its transpose `dowkerComplex (Function.swap R) hY` have equal order-free reduced Betti numbers over
`ℝ` in every degree `d : ℕ`. -/
theorem dowker_orderFreeReducedBetti_eq {X Y : Type u} [Finite X] [Finite Y]
    (R : X → Y → Prop) (hX : ∀ x : X, ∃ y : Y, R x y) (hY : ∀ y : Y, ∃ x : X, R x y)
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (dowkerComplex R hX) ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (dowkerComplex (Function.swap R) hY) ℝ d := by
  let K := dowkerComplex R hX
  let L := dowkerComplex (Function.swap R) hY
  cases d with
  | succ m =>
    rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv
          K ULift.ringEquiv.symm (m + 1),
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv
          L ULift.ringEquiv.symm (m + 1),
      orderFreeReducedBetti_succ_eq_finrank_singular K m,
      orderFreeReducedBetti_succ_eq_finrank_singular L m]
    exact (dowkerHomologyIso R hX hY (ModuleCat.{u} (ULift.{u} ℝ))
      (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ)) (m + 1)).toLinearEquiv.finrank_eq
  | zero =>
    rcases isEmpty_or_nonempty X with hXempty | hXne
    · let instYEmpty : IsEmpty Y := ⟨fun y ↦ IsEmpty.false (hY y).choose⟩
      rw [orderFreeReducedBetti_eq_zero_of_isEmpty K 0,
        orderFreeReducedBetti_eq_zero_of_isEmpty L 0]
    · let instYNe : Nonempty Y := ⟨(hX hXne.some).choose⟩
      have h0 := (dowkerHomologyIso R hX hY (ModuleCat.{u} (ULift.{u} ℝ))
        (ModuleCat.of (ULift.{u} ℝ) (ULift.{u} ℝ)) 0).toLinearEquiv.finrank_eq
      rw [← orderFreeReducedBetti_zero_add_one_eq_finrank_singular K,
        ← orderFreeReducedBetti_zero_add_one_eq_finrank_singular L] at h0
      rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv
            K ULift.ringEquiv.symm 0,
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_ringEquiv
            L ULift.ringEquiv.symm 0]
      omega

/-- **Dowker's Theorem (Source–Sink Reduced Betti Equality).** For finite types `X, Y : Type u`
and a left- and right-total relation `E : X → Y → Prop`, `dowkerSource E hsrc` and
`dowkerSink E hsink` have equal order-free reduced Betti numbers over `ℝ` in every degree `d`. -/
theorem dowkerSource_orderFreeReducedBetti_eq_dowkerSink {X Y : Type u} [Finite X] [Finite Y]
    (E : X → Y → Prop) (hsrc : ∀ y : Y, ∃ x : X, E x y) (hsink : ∀ x : X, ∃ y : Y, E x y)
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (dowkerSource E hsrc) ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (dowkerSink E hsink) ℝ d :=
  dowker_orderFreeReducedBetti_eq (fun y x ↦ E x y) hsrc hsink d

/-- **Dowker's Theorem for Filtrations (Homotopy Equivalence).** At any threshold `δ` where both
`dowkerSourceFiltration w δ hsrc` and `dowkerSinkFiltration w δ hsink` are defined on finite types
`X` and `Y`, their geometric realizations are homotopy equivalent. -/
def dowkerFiltrationHomotopyEquiv {X Y : Type*} [Finite X] [Finite Y]
    (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ) :
    ContinuousMap.HomotopyEquiv
      (Realization (dowkerSourceFiltration w δ hsrc))
      (Realization (dowkerSinkFiltration w δ hsink)) :=
  dowkerSourceHomotopyEquivDowkerSink (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsrc hsink

/-- **Dowker's Theorem for Filtrations (Singular Homology Isomorphism).** At any threshold `δ`
where both `dowkerSourceFiltration w δ hsrc` and `dowkerSinkFiltration w δ hsink` are defined on
finite types `X, Y : Type u`, their realizations have isomorphic singular homology in every
degree `n`. -/
def dowkerFiltrationHomologyIso {X Y : Type u} [Finite X] [Finite Y]
    (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ)
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (M : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerSourceFiltration w δ hsrc))) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj M).obj
        (TopCat.of (Realization (dowkerSinkFiltration w δ hsink))) :=
  dowkerSourceHomologyIsoDowkerSink (PreAbstractSimplicialComplex.dowkerSublevel w δ)
    hsrc hsink C M n

/-- **Dowker's Theorem for Filtrations (Order-Free Reduced Betti Equality).** At any threshold `δ`
where both `dowkerSourceFiltration w δ hsrc` and `dowkerSinkFiltration w δ hsink` are defined on
finite types `X, Y : Type u`, their order-free reduced Betti numbers over `ℝ` coincide in every
degree `d`. -/
theorem dowkerFiltration_orderFreeReducedBetti_eq {X Y : Type u} [Finite X] [Finite Y]
    (w : X → Y → ℝ≥0∞) (δ : ℝ≥0∞)
    (hsrc : ∀ y : Y, ∃ x : X, w x y ≤ δ) (hsink : ∀ x : X, ∃ y : Y, w x y ≤ δ)
    (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (dowkerSourceFiltration w δ hsrc) ℝ d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (dowkerSinkFiltration w δ hsink) ℝ d :=
  dowkerSource_orderFreeReducedBetti_eq_dowkerSink
    (PreAbstractSimplicialComplex.dowkerSublevel w δ) hsrc hsink d

end DowkerTheorem

/-! ### 5. Concrete Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Concrete witness on `Fin 3` and `Fin 4`: for the relation `R` connecting column `0` to
`{0, 1}`, column `1` to `{1, 2}`, column `2` to `{0, 2}`, and column `3` to `{0, 1}`, the Dowker
complex `K` on `Fin 3` is the hollow triangle `S¹` while its transpose `L` on `Fin 4` is
2-dimensional (with `{0, 2, 3} ∈ L`, `{0, 1, 3} ∈ L`, and `{0, 1, 2} ∉ L`), yet Dowker's theorem
yields a homotopy equivalence `|K| ≃ |L|` and equal reduced Betti numbers
`β̃₁(K; ℝ) = β̃₁(L; ℝ) = 1` and `β̃₀(K; ℝ) = β̃₀(L; ℝ) = 0`. -/
theorem dowker_fin3_fin4_circle_witness :
    let R : Fin 3 → Fin 4 → Prop := fun x y ↦
      match y with
      | 0 => x = 0 ∨ x = 1
      | 1 => x = 1 ∨ x = 2
      | 2 => x = 0 ∨ x = 2
      | 3 => x = 0 ∨ x = 1
    let hX : ∀ x : Fin 3, ∃ y : Fin 4, R x y := fun x ↦ by
      fin_cases x
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr rfl⟩
      · exact ⟨1, Or.inr rfl⟩
    let hY : ∀ y : Fin 4, ∃ x : Fin 3, R x y := fun y ↦ by
      fin_cases y
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inl rfl⟩
    let K := dowkerComplex R hX
    let L := dowkerComplex (Function.swap R) hY
    K = standardSuccSimplexBoundary 1 ∧
      ({0, 2, 3} : Finset (Fin 4)) ∈ L ∧
      ({0, 1, 3} : Finset (Fin 4)) ∈ L ∧
      ({0, 1, 2} : Finset (Fin 4)) ∉ L ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Realization K) (Realization L)) ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ 1 = 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L ℝ 1 = 1 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ 0 = 0 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L ℝ 0 = 0 := by
  intro R hX hY K L
  have hK : K = standardSuccSimplexBoundary 1 := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_dowkerComplex_iff, mem_standardSuccSimplexBoundary_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [Finset.ssubset_iff_subset_ne]
    simp only [Finset.subset_univ, true_and]
    constructor
    · rintro ⟨y, hy⟩ huniv
      have h0 : (0 : Fin 3) ∈ σ := huniv ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 3) ∈ σ := huniv ▸ Finset.mem_univ 1
      have h2 : (2 : Fin 3) ∈ σ := huniv ▸ Finset.mem_univ 2
      fin_cases y
      · rcases hy 2 h2 with h | h <;> cases h
      · rcases hy 0 h0 with h | h <;> cases h
      · rcases hy 1 h1 with h | h <;> cases h
      · rcases hy 2 h2 with h | h <;> cases h
    · intro hne
      by_cases h2 : (2 : Fin 3) ∈ σ
      · by_cases h1 : (1 : Fin 3) ∈ σ
        · have h0 : (0 : Fin 3) ∉ σ := fun h0 ↦ hne (Finset.eq_univ_iff_forall.mpr fun x ↦ by
            fin_cases x <;> assumption)
          refine ⟨1, fun x hx ↦ ?_⟩
          fin_cases x
          · exact absurd hx h0
          · exact Or.inl rfl
          · exact Or.inr rfl
        · refine ⟨2, fun x hx ↦ ?_⟩
          fin_cases x
          · exact Or.inl rfl
          · exact absurd hx h1
          · exact Or.inr rfl
      · refine ⟨0, fun x hx ↦ ?_⟩
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hx h2
  have hb1K : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ 1 = 1 := by
    rw [hK]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_one
        ℝ
  have hb0K : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K ℝ 0 = 0 := by
    rw [hK]
    exact
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_standardSuccSimplexBoundary_one_zero
        ℝ
  have hb1L : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L ℝ 1 = 1 :=
    (dowker_orderFreeReducedBetti_eq R hX hY 1).symm.trans hb1K
  have hb0L : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L ℝ 0 = 0 :=
    (dowker_orderFreeReducedBetti_eq R hX hY 0).symm.trans hb0K
  refine ⟨hK, ?_, ?_, ?_, ⟨dowkerHomotopyEquiv R hX hY⟩, hb1K, hb1L, hb0K, hb0L⟩
  · refine mem_dowkerComplex_iff.mpr ⟨Finset.insert_nonempty _ _, 0, fun y hy ↦ ?_⟩
    fin_cases y <;> simp [Function.swap, R] at hy ⊢
  · refine mem_dowkerComplex_iff.mpr ⟨Finset.insert_nonempty _ _, 1, fun y hy ↦ ?_⟩
    fin_cases y <;> simp [Function.swap, R] at hy ⊢
  · intro h
    obtain ⟨_, x, hx⟩ := mem_dowkerComplex_iff.mp h
    have h0 : R x 0 := hx 0 (by simp)
    have h1 : R x 1 := hx 1 (by simp)
    have h2 : R x 2 := hx 2 (by simp)
    fin_cases x
    · rcases h1 with h | h <;> cases h
    · rcases h2 with h | h <;> cases h
    · rcases h0 with h | h <;> cases h

/-- Filtration witness on `Fin 3` and `Fin 4` for an `ℝ≥0∞`-valued weight matrix with finite
entries `{1, 2}` and `⊤` entries: the sink filtration strictly grows from threshold `1` to `2`,
stabilizes above the maximum finite entry `2` for both source and sink filtrations, and satisfies
Dowker's theorem at threshold `1` (`β̃₁ = 1`). -/
theorem dowkerFiltration_fin3_fin4_witness :
    let w : Fin 3 → Fin 4 → ℝ≥0∞ := fun x y ↦
      match x, y with
      | 0, 0 => 1
      | 0, 1 => 2
      | 0, 2 => 1
      | 0, 3 => 1
      | 1, 0 => 1
      | 1, 1 => 1
      | 1, 2 => 2
      | 1, 3 => 1
      | 2, 0 => ⊤
      | 2, 1 => 1
      | 2, 2 => 1
      | 2, 3 => ⊤
    let hsrc₁ : ∀ y : Fin 4, ∃ x : Fin 3, w x y ≤ 1 := fun y ↦ by
      fin_cases y
      · exact ⟨0, le_rfl⟩
      · exact ⟨1, le_rfl⟩
      · exact ⟨0, le_rfl⟩
      · exact ⟨0, le_rfl⟩
    let hsink₁ : ∀ x : Fin 3, ∃ y : Fin 4, w x y ≤ 1 := fun x ↦ by
      fin_cases x
      · exact ⟨0, le_rfl⟩
      · exact ⟨0, le_rfl⟩
      · exact ⟨1, le_rfl⟩
    (∀ x y, w x y < ⊤ → w x y ≤ 2) ∧
      PreAbstractSimplicialComplex.dowkerSinkFiltration w 1 ≤
        PreAbstractSimplicialComplex.dowkerSinkFiltration w 2 ∧
      ({0, 1, 2} : Finset (Fin 3)) ∉
        PreAbstractSimplicialComplex.dowkerSinkFiltration w 1 ∧
      ({0, 1, 2} : Finset (Fin 3)) ∈
        PreAbstractSimplicialComplex.dowkerSinkFiltration w 2 ∧
      PreAbstractSimplicialComplex.dowkerSinkFiltration w 3 =
        PreAbstractSimplicialComplex.dowkerSinkFiltration w 2 ∧
      PreAbstractSimplicialComplex.dowkerSourceFiltration w 3 =
        PreAbstractSimplicialComplex.dowkerSourceFiltration w 2 ∧
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (dowkerSourceFiltration w 1 hsrc₁) ℝ 1 =
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (dowkerSinkFiltration w 1 hsink₁) ℝ 1 := by
  intro w hsrc₁ hsink₁
  have hmax : ∀ x y, w x y < ⊤ → w x y ≤ 2 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [w] at hxy ⊢
  refine ⟨hmax,
    PreAbstractSimplicialComplex.dowkerSinkFiltration_mono_threshold w (by norm_num), ?_, ?_,
    PreAbstractSimplicialComplex.dowkerSinkFiltration_eq_of_max_le w hmax
      (by norm_num) (by simp),
    PreAbstractSimplicialComplex.dowkerSourceFiltration_eq_of_max_le w hmax
      (by norm_num) (by simp),
    dowkerFiltration_orderFreeReducedBetti_eq w 1 hsrc₁ hsink₁ 1⟩
  · intro h
    obtain ⟨_, y, hy⟩ := PreAbstractSimplicialComplex.mem_dowkerSinkFiltration_iff.mp h
    have h0 : w 0 y ≤ 1 := hy 0 (by simp)
    have h1 : w 1 y ≤ 1 := hy 1 (by simp)
    have h2 : w 2 y ≤ 1 := hy 2 (by simp)
    fin_cases y <;> simp [w] at h0 h1 h2
  · refine PreAbstractSimplicialComplex.mem_dowkerSinkFiltration_iff.mpr
      ⟨Finset.insert_nonempty _ _, 1, fun x hx ↦ ?_⟩
    fin_cases x <;> simp [w]

end Witnesses

end AbstractSimplicialComplex

end
