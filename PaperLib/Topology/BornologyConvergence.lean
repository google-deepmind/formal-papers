module

public import PaperLib.Topology.Bornology.Base
public import PaperLib.Topology.Bornology.Order
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Order.Interval.Set.Infinite

/-!
# Metric Bornological Convergence, Enlargement Stability, and Strong Uniform Continuity

This module develops reusable mathematical infrastructure connecting bornologies with metric
thickenings, subset convergence along filters, and uniform continuity of partial maps:

1. **Totally bounded bornology (`Bornology.totallyBounded`)**: the bornology on a uniform space
   `X` whose bounded sets are the totally bounded subsets, refining the metric bornology
   (`Bornology.totallyBounded_le_metric`) as well as `Bornology.inCompact` and
   `Bornology.relativelyCompact`, and coinciding with the metric bornology on `ProperSpace`s.
2. **Stability under small enlargement (`Bornology.IsEnlargementStable`)**: bornologies on a
   pseudometric space in which every bounded set `B` admits some `ζ > 0` whose open thickening
   `Metric.thickening ζ B` remains bounded. Holds for `⊤`, `BoundedSpace`, the metric bornology
   `inferInstance`, and `Bornology.inCompact` on locally compact pseudometric spaces, while failing
   for `Bornology.cofinite` on `ℝ`.
3. **Lower and upper bornological filter convergence (`Bornology.IsLowerFilterLim`,
   `Bornology.IsUpperFilterLim`, `Bornology.IsFilterLim`)**: bornological convergence of subset
   families `D_net : Γ → Set X` along a filter `F : Filter Γ`, with monotonicity in both the
   bornology and the filter, bornology-base reductions (`Bornology.isLowerFilterLim_iff_isBase`,
   `Bornology.isUpperFilterLim_iff_isBase`), and product-cylinder reductions along `Prod.fst`
   (`Bornology.isBase_prod_fst_induced`, `Bornology.isLowerFilterLim_induced_fst_iff`,
   `Bornology.isUpperFilterLim_induced_fst_iff`).
4. **Uniform and strong uniform continuity relative to a bornology
   (`Bornology.IsUniformContinuousRel`, `Bornology.IsStrongUniformContinuousRel`)**:
   one-sided thickening equivalence (`Bornology.isStrongUniformContinuousRel_iff_mem_right`),
   implications from global `UniformContinuous` and from `Bornology.IsEnlargementStable`, continuity
   of strongly uniformly continuous maps, and a concrete `ℕ × Bool` sharpness witness
   (`Bornology.VanishingPairs`) exhibiting a continuous map that is uniformly continuous relative
   to a bornology yet not strongly uniformly continuous (and hence whose bornology is not
   enlargement-stable).

## Main declarations

- `Bornology.totallyBounded`, `Bornology.totallyBounded_def`,
  `Bornology.isBounded_totallyBounded_iff`, `Bornology.boundedSpace_totallyBounded_iff`,
  `Bornology.isBase_totallyBounded`, `Bornology.totallyBounded_le_metric`.
- `Bornology.IsEnlargementStable`, `Bornology.isEnlargementStable_def`,
  `Bornology.isEnlargementStable_iff`, `Bornology.IsEnlargementStable.exists_isBounded_thickening`,
  `Bornology.IsEnlargementStable.isBounded_thickening_of_le`, `Bornology.isEnlargementStable_top`,
  `Bornology.isEnlargementStable_of_boundedSpace`, `Bornology.isEnlargementStable_metric`,
  `Bornology.not_isEnlargementStable_cofinite_real`.
- `Bornology.IsLowerFilterLim`, `Bornology.IsUpperFilterLim`, `Bornology.IsFilterLim`,
  `Bornology.isLowerFilterLim_iff_isBase`, `Bornology.isUpperFilterLim_iff_isBase`,
  `Bornology.isBase_prod_fst_induced`, `Bornology.isLowerFilterLim_induced_fst_iff`,
  `Bornology.isUpperFilterLim_induced_fst_iff`.
- `Bornology.IsUniformContinuousRel`, `Bornology.IsStrongUniformContinuousRel`,
  `Bornology.isStrongUniformContinuousRel_iff_mem_right`,
  `Bornology.IsStrongUniformContinuousRel.isUniformContinuousRel`,
  `UniformContinuous.isStrongUniformContinuousRel`,
  `Bornology.IsEnlargementStable.isStrongUniformContinuousRel`,
  `Bornology.IsStrongUniformContinuousRel.continuous`.
- `Bornology.VanishingPairs`, `Bornology.vanishingPairsBornology`, `Bornology.vanishingPairsMap`,
  `Bornology.continuous_vanishingPairsMap`, `Bornology.isUniformContinuousRel_vanishingPairsMap`,
  `Bornology.not_isStrongUniformContinuousRel_vanishingPairsMap`,
  `Bornology.not_isEnlargementStable_vanishingPairsBornology`.

## References

* Prasanta Malik, Argha Ghosh, *Convergence of Partial maps via bornology through ideal and its
  Characterization*, arXiv:1611.05166 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Bornology

/-! ### Totally bounded bornology -/

section TotallyBounded

/-- The bornology on a uniform space `X` whose bounded subsets are precisely the totally bounded
subsets of `X`. -/
@[instance_reducible]
def totallyBounded (X : Type*) [UniformSpace X] : Bornology X :=
  Bornology.ofBounded {s : Set X | TotallyBounded s}
    totallyBounded_empty
    (fun _ hs _ hst ↦ hs.subset hst)
    (fun _ hs _ ht ↦ hs.union ht)
    totallyBounded_singleton

/-- Explicit constructor equation for `Bornology.totallyBounded`. -/
theorem totallyBounded_def (X : Type*) [UniformSpace X] :
    totallyBounded X =
      Bornology.ofBounded {s : Set X | TotallyBounded s}
        totallyBounded_empty
        (fun _ hs _ hst ↦ hs.subset hst)
        (fun _ hs _ ht ↦ hs.union ht)
        totallyBounded_singleton := rfl

/-- A subset of a uniform space is bounded in `Bornology.totallyBounded` if and only if it is
totally bounded. -/
@[simp, grind =]
theorem isBounded_totallyBounded_iff {X : Type*} [UniformSpace X] {s : Set X} :
    @IsBounded X (totallyBounded X) s ↔ TotallyBounded s :=
  isBounded_ofBounded_iff _

/-- A uniform space equipped with `Bornology.totallyBounded` is a `BoundedSpace` if and only if
the whole space is totally bounded. -/
@[simp, grind =]
theorem boundedSpace_totallyBounded_iff {X : Type*} [UniformSpace X] :
    @BoundedSpace X (totallyBounded X) ↔ TotallyBounded (Set.univ : Set X) :=
  (@isBounded_univ X (totallyBounded X)).symm.trans isBounded_totallyBounded_iff

/-- Totally bounded subsets form a bornology base for `Bornology.totallyBounded`. -/
theorem isBase_totallyBounded (X : Type*) [UniformSpace X] :
    @IsBase X (totallyBounded X) {s : Set X | TotallyBounded s} :=
  (@isBase_iff X (totallyBounded X) _).2
    ⟨fun _ hs ↦ isBounded_totallyBounded_iff.2 hs,
      fun s hs ↦ ⟨s, isBounded_totallyBounded_iff.1 hs, Subset.rfl⟩⟩

/-- On any `PseudoMetricSpace`, `Bornology.totallyBounded` refines the metric bornology. -/
theorem totallyBounded_le_metric (X : Type*) [PseudoMetricSpace X] :
    totallyBounded X ≤ (inferInstance : Bornology X) :=
  (@le_iff_isBounded X (totallyBounded X) inferInstance).2 fun _ hs ↦
    (isBounded_totallyBounded_iff.1 hs).isBounded

/-- On any uniform space, `Bornology.inCompact` refines `Bornology.totallyBounded`. -/
theorem inCompact_le_totallyBounded (X : Type*) [UniformSpace X] :
    inCompact X ≤ totallyBounded X :=
  le_iff_isBounded.2 fun _ hs ↦
    let ⟨_, hK, hsK⟩ := inCompact.isBounded_iff.1 hs
    isBounded_totallyBounded_iff.2 (hK.totallyBounded.subset hsK)

/-- On any uniform space, `Bornology.relativelyCompact` refines `Bornology.totallyBounded`. -/
theorem relativelyCompact_le_totallyBounded (X : Type*) [UniformSpace X] :
    relativelyCompact X ≤ totallyBounded X :=
  le_iff_isBounded.2 fun _ hs ↦
    isBounded_totallyBounded_iff.2
      ((relativelyCompact.isBounded_iff.1 hs).totallyBounded.subset subset_closure)

/-- In a proper pseudometric space, `Bornology.totallyBounded` coincides with the metric bornology.
-/
theorem totallyBounded_eq_metric_of_properSpace (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    totallyBounded X = (inferInstance : Bornology X) :=
  le_antisymm (totallyBounded_le_metric X) <|
    (@le_iff_isBounded X inferInstance (totallyBounded X)).2 fun _ hs ↦
      isBounded_totallyBounded_iff.2 (hs.isCompact_closure.totallyBounded.subset subset_closure)

end TotallyBounded

/-! ### Stability under small enlargement -/

section EnlargementStable

/-- A bornology `b` on a pseudometric space `X` is *stable under small enlargement* if every
`b`-bounded subset `B` admits a positive radius `ζ` such that `Metric.thickening ζ B` is
`b`-bounded. -/
def IsEnlargementStable (X : Type*) [PseudoMetricSpace X] (b : Bornology X) : Prop :=
  ∀ B : Set X, @IsBounded X b B → ∃ ζ : ℝ, 0 < ζ ∧ @IsBounded X b (Metric.thickening ζ B)

/-- Definitional unfolding of `Bornology.IsEnlargementStable`. -/
theorem isEnlargementStable_def (X : Type*) [PseudoMetricSpace X] (b : Bornology X) :
    IsEnlargementStable X b =
      (∀ B : Set X, @IsBounded X b B →
        ∃ ζ : ℝ, 0 < ζ ∧ @IsBounded X b (Metric.thickening ζ B)) := rfl

/-- Unfolding characterization of `Bornology.IsEnlargementStable`. -/
@[simp, grind =]
theorem isEnlargementStable_iff (X : Type*) [PseudoMetricSpace X] (b : Bornology X) :
    IsEnlargementStable X b ↔
      ∀ B : Set X, @IsBounded X b B →
        ∃ ζ : ℝ, 0 < ζ ∧ @IsBounded X b (Metric.thickening ζ B) := Iff.rfl

/-- In an enlargement-stable bornology, every bounded subset admits a bounded `ζ`-thickening for
some `ζ > 0`. -/
theorem IsEnlargementStable.exists_isBounded_thickening {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} (hb : IsEnlargementStable X b) {B : Set X} (hB : @IsBounded X b B) :
    ∃ ζ : ℝ, 0 < ζ ∧ @IsBounded X b (Metric.thickening ζ B) :=
  hb B hB

/-- In an enlargement-stable bornology, every bounded subset admits a bounded `ζ`-thickening with
positive radius `ζ ≤ δ` for any prescribed `δ > 0`. -/
theorem IsEnlargementStable.isBounded_thickening_of_le {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} (hb : IsEnlargementStable X b) {B : Set X} (hB : @IsBounded X b B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ δ ∧ @IsBounded X b (Metric.thickening ζ B) := by
  obtain ⟨ζ₀, hζ₀, hB₀⟩ := hb.exists_isBounded_thickening hB
  refine ⟨min ζ₀ δ, lt_min hζ₀ hδ, min_le_right ζ₀ δ, ?_⟩
  exact @IsBounded.subset X b _ _ hB₀ (Metric.thickening_mono (min_le_left ζ₀ δ) B)

/-- A bornology is stable under small enlargement if and only if every member of a bornology base
admits a bounded positive-radius thickening. -/
theorem isEnlargementStable_iff_isBase {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀) :
    IsEnlargementStable X b ↔
      ∀ B ∈ B₀, ∃ ζ : ℝ, 0 < ζ ∧ @IsBounded X b (Metric.thickening ζ B) := by
  refine ⟨fun hb B hB ↦ hb B (hB₀.isBounded hB), fun h B hB ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB₀.exists_subset hB
  obtain ⟨ζ, hζ, hbdd⟩ := h B' hB'
  exact ⟨ζ, hζ, @IsBounded.subset X b _ _ hbdd (Metric.thickening_subset_of_subset ζ hBB')⟩

/-- The indiscrete bornology `⊤` is stable under small enlargement on any pseudometric space. -/
theorem isEnlargementStable_top (X : Type*) [PseudoMetricSpace X] :
    IsEnlargementStable X ⊤ :=
  fun _ _ ↦ ⟨1, one_pos, isBounded_top _⟩

/-- Any bornology making `X` a `BoundedSpace` is stable under small enlargement. -/
theorem isEnlargementStable_of_boundedSpace {X : Type*} [PseudoMetricSpace X]
    (b : Bornology X) (hb : @BoundedSpace X b) :
    IsEnlargementStable X b :=
  fun _ _ ↦ ⟨1, one_pos, @IsBounded.all X b hb _⟩

/-- The metric bornology on any pseudometric space is stable under small enlargement. -/
theorem isEnlargementStable_metric (X : Type*) [PseudoMetricSpace X] :
    IsEnlargementStable X inferInstance :=
  fun _ hB ↦ ⟨1, one_pos, hB.thickening⟩

/-- On a locally compact pseudometric space, `Bornology.inCompact` is stable under small
enlargement. -/
theorem isEnlargementStable_inCompact_of_locallyCompactSpace (X : Type*) [PseudoMetricSpace X]
    [LocallyCompactSpace X] :
    IsEnlargementStable X (inCompact X) := by
  refine (isEnlargementStable_iff_isBase (@isBase_setOf_isBounded X (inCompact X))).2
    fun B hB ↦ ?_
  obtain ⟨K, hK, hBK⟩ := inCompact.isBounded_iff.1 hB
  obtain ⟨ζ, hζ, hKζ⟩ := hK.exists_isCompact_cthickening
  refine ⟨ζ, hζ, inCompact.isBounded_iff.2 ⟨Metric.cthickening ζ K, hKζ, ?_⟩⟩
  exact (Metric.thickening_subset_of_subset ζ hBK).trans (Metric.thickening_subset_cthickening ζ K)

/-- Sharpness witness: `Bornology.cofinite` on Euclidean `ℝ` is not stable under small
enlargement, since `{0}` is finite whereas every positive-radius ball around `0` is infinite. -/
theorem not_isEnlargementStable_cofinite_real :
    ¬ IsEnlargementStable ℝ Bornology.cofinite := by
  intro h
  obtain ⟨ζ, hζ, hbdd⟩ := h {0} (isBounded_cofinite_iff.2 (Set.finite_singleton 0))
  rw [Metric.thickening_singleton, Real.ball_eq_Ioo, isBounded_cofinite_iff] at hbdd
  exact Set.Ioo_infinite (by linarith) hbdd

end EnlargementStable

/-! ### Lower and upper bornological filter convergence of subsets -/

section FilterLim

/-- A family `D_net : Γ → Set X` *lower bornologically converges* along a filter `F` to `D`
relative to `b` if for every `b`-bounded set `B` and every `ε > 0`,
`D ∩ B ⊆ Metric.thickening ε (D_net γ)` holds eventually along `F`. -/
def IsLowerFilterLim {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) : Prop :=
  ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    {γ : Γ | D ∩ B ⊆ Metric.thickening ε (D_net γ)} ∈ F

/-- Definitional unfolding of `Bornology.IsLowerFilterLim`. -/
theorem isLowerFilterLim_def {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) :
    IsLowerFilterLim b F D_net D =
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D ∩ B ⊆ Metric.thickening ε (D_net γ)} ∈ F) := rfl

/-- Unfolding characterization of `Bornology.IsLowerFilterLim`. -/
@[simp, grind =]
theorem isLowerFilterLim_iff {X : Type*} [PseudoMetricSpace X] {b : Bornology X} {Γ : Type*}
    {F : Filter Γ} {D_net : Γ → Set X} {D : Set X} :
    IsLowerFilterLim b F D_net D ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D ∩ B ⊆ Metric.thickening ε (D_net γ)} ∈ F := Iff.rfl

/-- A family `D_net : Γ → Set X` *upper bornologically converges* along a filter `F` to `D`
relative to `b` if for every `b`-bounded set `B` and every `ε > 0`,
`D_net γ ∩ B ⊆ Metric.thickening ε D` holds eventually along `F`. -/
def IsUpperFilterLim {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) : Prop :=
  ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    {γ : Γ | D_net γ ∩ B ⊆ Metric.thickening ε D} ∈ F

/-- Definitional unfolding of `Bornology.IsUpperFilterLim`. -/
theorem isUpperFilterLim_def {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) :
    IsUpperFilterLim b F D_net D =
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D_net γ ∩ B ⊆ Metric.thickening ε D} ∈ F) := rfl

/-- Unfolding characterization of `Bornology.IsUpperFilterLim`. -/
@[simp, grind =]
theorem isUpperFilterLim_iff {X : Type*} [PseudoMetricSpace X] {b : Bornology X} {Γ : Type*}
    {F : Filter Γ} {D_net : Γ → Set X} {D : Set X} :
    IsUpperFilterLim b F D_net D ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D_net γ ∩ B ⊆ Metric.thickening ε D} ∈ F := Iff.rfl

/-- A family `D_net : Γ → Set X` *(two-sided) bornologically converges* along a filter `F` to `D`
relative to `b` if it both lower and upper bornologically converges to `D` along `F` relative to
`b`. -/
def IsFilterLim {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) : Prop :=
  IsLowerFilterLim b F D_net D ∧ IsUpperFilterLim b F D_net D

/-- Definitional unfolding of `Bornology.IsFilterLim`. -/
theorem isFilterLim_def {X : Type*} [PseudoMetricSpace X] (b : Bornology X) {Γ : Type*}
    (F : Filter Γ) (D_net : Γ → Set X) (D : Set X) :
    IsFilterLim b F D_net D =
      (IsLowerFilterLim b F D_net D ∧ IsUpperFilterLim b F D_net D) := rfl

/-- Unfolding characterization of `Bornology.IsFilterLim`. -/
@[simp, grind =]
theorem isFilterLim_iff {X : Type*} [PseudoMetricSpace X] {b : Bornology X} {Γ : Type*}
    {F : Filter Γ} {D_net : Γ → Set X} {D : Set X} :
    IsFilterLim b F D_net D ↔
      IsLowerFilterLim b F D_net D ∧ IsUpperFilterLim b F D_net D := Iff.rfl

/-- Two-sided bornological filter convergence implies lower bornological filter convergence. -/
theorem IsFilterLim.isLowerFilterLim {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsFilterLim b F D_net D) : IsLowerFilterLim b F D_net D :=
  h.1

/-- Two-sided bornological filter convergence implies upper bornological filter convergence. -/
theorem IsFilterLim.isUpperFilterLim {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsFilterLim b F D_net D) : IsUpperFilterLim b F D_net D :=
  h.2

/-- Antitonicity of `Bornology.IsLowerFilterLim` in the bornology: refining `b₂` to `b₁ ≤ b₂`
preserves lower bornological convergence. -/
theorem IsLowerFilterLim.mono_bornology {X : Type*} [PseudoMetricSpace X] {b₁ b₂ : Bornology X}
    {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsLowerFilterLim b₂ F D_net D) (hb : b₁ ≤ b₂) :
    IsLowerFilterLim b₁ F D_net D :=
  fun B hB ε hε ↦ h B (hB.mono hb) ε hε

/-- Antitonicity of `Bornology.IsUpperFilterLim` in the bornology: refining `b₂` to `b₁ ≤ b₂`
preserves upper bornological convergence. -/
theorem IsUpperFilterLim.mono_bornology {X : Type*} [PseudoMetricSpace X] {b₁ b₂ : Bornology X}
    {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsUpperFilterLim b₂ F D_net D) (hb : b₁ ≤ b₂) :
    IsUpperFilterLim b₁ F D_net D :=
  fun B hB ε hε ↦ h B (hB.mono hb) ε hε

/-- Antitonicity of `Bornology.IsFilterLim` in the bornology: refining `b₂` to `b₁ ≤ b₂` preserves
two-sided bornological convergence. -/
theorem IsFilterLim.mono_bornology {X : Type*} [PseudoMetricSpace X] {b₁ b₂ : Bornology X}
    {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsFilterLim b₂ F D_net D) (hb : b₁ ≤ b₂) :
    IsFilterLim b₁ F D_net D :=
  ⟨h.1.mono_bornology hb, h.2.mono_bornology hb⟩

/-- Antitonicity of `Bornology.IsLowerFilterLim` in the convergence filter: refining `F₂` to
`F₁ ≤ F₂` preserves lower bornological convergence. -/
theorem IsLowerFilterLim.mono_filter {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ : Type*} {F₁ F₂ : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsLowerFilterLim b F₂ D_net D) (hF : F₁ ≤ F₂) :
    IsLowerFilterLim b F₁ D_net D :=
  fun B hB ε hε ↦ hF (h B hB ε hε)

/-- Antitonicity of `Bornology.IsUpperFilterLim` in the convergence filter: refining `F₂` to
`F₁ ≤ F₂` preserves upper bornological convergence. -/
theorem IsUpperFilterLim.mono_filter {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ : Type*} {F₁ F₂ : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsUpperFilterLim b F₂ D_net D) (hF : F₁ ≤ F₂) :
    IsUpperFilterLim b F₁ D_net D :=
  fun B hB ε hε ↦ hF (h B hB ε hε)

/-- Antitonicity of `Bornology.IsFilterLim` in the convergence filter: refining `F₂` to `F₁ ≤ F₂`
preserves two-sided bornological convergence. -/
theorem IsFilterLim.mono_filter {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ : Type*} {F₁ F₂ : Filter Γ} {D_net : Γ → Set X} {D : Set X}
    (h : IsFilterLim b F₂ D_net D) (hF : F₁ ≤ F₂) :
    IsFilterLim b F₁ D_net D :=
  ⟨h.1.mono_filter hF, h.2.mono_filter hF⟩

/-- Reindexing `Bornology.IsLowerFilterLim` along a map `f : Γ' → Γ` satisfying
`Filter.Tendsto f F' F`. -/
theorem IsLowerFilterLim.comp_tendsto {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ Γ' : Type*} {F : Filter Γ} {F' : Filter Γ'} {f : Γ' → Γ} {D_net : Γ → Set X}
    {D : Set X} (h : IsLowerFilterLim b F D_net D) (hf : Tendsto f F' F) :
    IsLowerFilterLim b F' (D_net ∘ f) D :=
  fun B hB ε hε ↦ hf (h B hB ε hε)

/-- Reindexing `Bornology.IsUpperFilterLim` along a map `f : Γ' → Γ` satisfying
`Filter.Tendsto f F' F`. -/
theorem IsUpperFilterLim.comp_tendsto {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ Γ' : Type*} {F : Filter Γ} {F' : Filter Γ'} {f : Γ' → Γ} {D_net : Γ → Set X}
    {D : Set X} (h : IsUpperFilterLim b F D_net D) (hf : Tendsto f F' F) :
    IsUpperFilterLim b F' (D_net ∘ f) D :=
  fun B hB ε hε ↦ hf (h B hB ε hε)

/-- Reindexing `Bornology.IsFilterLim` along a map `f : Γ' → Γ` satisfying
`Filter.Tendsto f F' F`. -/
theorem IsFilterLim.comp_tendsto {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {Γ Γ' : Type*} {F : Filter Γ} {F' : Filter Γ'} {f : Γ' → Γ} {D_net : Γ → Set X}
    {D : Set X} (h : IsFilterLim b F D_net D) (hf : Tendsto f F' F) :
    IsFilterLim b F' (D_net ∘ f) D :=
  ⟨h.1.comp_tendsto hf, h.2.comp_tendsto hf⟩

/-- A constant family `fun _ ↦ D` lower bornologically converges to `D` along any filter. -/
theorem isLowerFilterLim_const {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (F : Filter Γ) (D : Set X) :
    IsLowerFilterLim b F (fun _ ↦ D) D :=
  fun _ _ _ hε ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦
    Set.inter_subset_left.trans (Metric.self_subset_thickening hε D)

/-- A constant family `fun _ ↦ D` upper bornologically converges to `D` along any filter. -/
theorem isUpperFilterLim_const {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (F : Filter Γ) (D : Set X) :
    IsUpperFilterLim b F (fun _ ↦ D) D :=
  fun _ _ _ hε ↦ Filter.mem_of_superset Filter.univ_mem fun _ _ ↦
    Set.inter_subset_left.trans (Metric.self_subset_thickening hε D)

/-- A constant family `fun _ ↦ D` bornologically converges to `D` along any filter. -/
theorem isFilterLim_const {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (F : Filter Γ) (D : Set X) :
    IsFilterLim b F (fun _ ↦ D) D :=
  ⟨isLowerFilterLim_const b F D, isUpperFilterLim_const b F D⟩

/-- Every family lower bornologically converges along the bottom filter `⊥`. -/
theorem isLowerFilterLim_bot {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (D_net : Γ → Set X) (D : Set X) :
    IsLowerFilterLim b ⊥ D_net D :=
  fun _ _ _ _ ↦ Filter.mem_bot

/-- Every family upper bornologically converges along the bottom filter `⊥`. -/
theorem isUpperFilterLim_bot {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (D_net : Γ → Set X) (D : Set X) :
    IsUpperFilterLim b ⊥ D_net D :=
  fun _ _ _ _ ↦ Filter.mem_bot

/-- Every family bornologically converges along the bottom filter `⊥`. -/
theorem isFilterLim_bot {X : Type*} [PseudoMetricSpace X] (b : Bornology X)
    {Γ : Type*} (D_net : Γ → Set X) (D : Set X) :
    IsFilterLim b ⊥ D_net D :=
  ⟨isLowerFilterLim_bot b D_net D, isUpperFilterLim_bot b D_net D⟩

/-- Bornology-base characterization of lower bornological filter convergence: it suffices to test
sets `B` belonging to a bornology base `B₀` of `b`. -/
theorem isLowerFilterLim_iff_isBase {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀) {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsLowerFilterLim b F D_net D ↔
      ∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → {γ : Γ | D ∩ B ⊆ Metric.thickening ε (D_net γ)} ∈ F := by
  refine ⟨fun h B hB ε hε ↦ h B (hB₀.isBounded hB) ε hε, fun h B hB ε hε ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB₀.exists_subset hB
  refine Filter.mem_of_superset (h B' hB' ε hε) fun γ hγ ↦ ?_
  exact (Set.inter_subset_inter_right D hBB').trans hγ

/-- Bornology-base characterization of upper bornological filter convergence: it suffices to test
sets `B` belonging to a bornology base `B₀` of `b`. -/
theorem isUpperFilterLim_iff_isBase {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀) {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsUpperFilterLim b F D_net D ↔
      ∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → {γ : Γ | D_net γ ∩ B ⊆ Metric.thickening ε D} ∈ F := by
  refine ⟨fun h B hB ε hε ↦ h B (hB₀.isBounded hB) ε hε, fun h B hB ε hε ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB₀.exists_subset hB
  refine Filter.mem_of_superset (h B' hB' ε hε) fun γ hγ ↦ ?_
  exact (Set.inter_subset_inter_right (D_net γ) hBB').trans hγ

/-- Bornology-base characterization of two-sided bornological filter convergence. -/
theorem isFilterLim_iff_isBase {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀) {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsFilterLim b F D_net D ↔
      (∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → {γ : Γ | D ∩ B ⊆ Metric.thickening ε (D_net γ)} ∈ F) ∧
        (∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → {γ : Γ | D_net γ ∩ B ⊆ Metric.thickening ε D} ∈ F) :=
  and_congr (isLowerFilterLim_iff_isBase hB₀) (isUpperFilterLim_iff_isBase hB₀)

/-- For the indiscrete bornology `⊤`, lower bornological convergence reduces to global thickening
inclusion `D ⊆ Metric.thickening ε (D_net γ)`. -/
theorem isLowerFilterLim_top_iff {X : Type*} [PseudoMetricSpace X] {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsLowerFilterLim ⊤ F D_net D ↔
      ∀ ε : ℝ, 0 < ε → {γ : Γ | D ⊆ Metric.thickening ε (D_net γ)} ∈ F := by
  rw [isLowerFilterLim_iff_isBase (@isBase_singleton_univ X ⊤ boundedSpace_top)]
  simp only [Set.mem_singleton_iff, forall_eq, Set.inter_univ]

/-- For the indiscrete bornology `⊤`, upper bornological convergence reduces to global thickening
inclusion `D_net γ ⊆ Metric.thickening ε D`. -/
theorem isUpperFilterLim_top_iff {X : Type*} [PseudoMetricSpace X] {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsUpperFilterLim ⊤ F D_net D ↔
      ∀ ε : ℝ, 0 < ε → {γ : Γ | D_net γ ⊆ Metric.thickening ε D} ∈ F := by
  rw [isUpperFilterLim_iff_isBase (@isBase_singleton_univ X ⊤ boundedSpace_top)]
  simp only [Set.mem_singleton_iff, forall_eq, Set.inter_univ]

/-- For the discrete bornology `⊥` (`Bornology.cofinite`), lower bornological convergence reduces
pointwise to `x ∈ D → ∀ ε > 0, {γ | x ∈ Metric.thickening ε (D_net γ)} ∈ F`. -/
theorem isLowerFilterLim_bot_iff {X : Type*} [PseudoMetricSpace X] {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set X} {D : Set X} :
    IsLowerFilterLim ⊥ F D_net D ↔
      ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → {γ : Γ | x ∈ Metric.thickening ε (D_net γ)} ∈ F := by
  refine ⟨fun h x hxD ε hε ↦ ?_, fun h B hB ε hε ↦ ?_⟩
  · have hmem := h {x} (isBounded_bot_iff.2 (Set.finite_singleton x)) ε hε
    refine Filter.mem_of_superset hmem fun γ hγ ↦ hγ ⟨hxD, Set.mem_singleton x⟩
  · have hfin : (D ∩ B).Finite := (isBounded_bot_iff.1 hB).inter_of_right D
    refine Filter.mem_of_superset ((Filter.biInter_mem hfin).2 fun x hx ↦ h x hx.1 ε hε) ?_
    intro γ hγ x hxDB
    exact Set.mem_iInter₂.1 hγ x hxDB

/-- Product-cylinder base: vertical cylinders `B ×ˢ Set.univ` with `B` bounded in `(X, b)` form a
bornology base for `@Bornology.induced (X × Y) X b Prod.fst` (unconditionally in `Y`). -/
theorem isBase_prod_fst_induced {X : Type*} (Y : Type*) (b : Bornology X) :
    @IsBase (X × Y) (@Bornology.induced (X × Y) X b Prod.fst)
      {S : Set (X × Y) | ∃ B : Set X, @IsBounded X b B ∧ S = B ×ˢ Set.univ} := by
  rw [@isBase_iff (X × Y) (@Bornology.induced (X × Y) X b Prod.fst)]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (@isBounded_induced (X × Y) X b Prod.fst _).2
      (@IsBounded.subset X b _ _ hB (Set.fst_image_prod_subset B Set.univ))
  · refine ⟨(Prod.fst '' S) ×ˢ Set.univ,
      ⟨Prod.fst '' S, (@isBounded_induced (X × Y) X b Prod.fst S).1 hS, rfl⟩,
      fun p hp ↦ ⟨Set.mem_image_of_mem Prod.fst hp, Set.mem_univ _⟩⟩

/-- Cylinder reduction for lower bornological filter convergence in `X × Y` under
`Bornology.induced Prod.fst`. -/
theorem isLowerFilterLim_induced_fst_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set (X × Y)} {D : Set (X × Y)} :
    IsLowerFilterLim (@Bornology.induced (X × Y) X b Prod.fst) F D_net D ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε (D_net γ)} ∈ F := by
  rw [isLowerFilterLim_iff_isBase (isBase_prod_fst_induced Y b)]
  exact ⟨fun h B hB ε hε ↦ h (B ×ˢ Set.univ) ⟨B, hB, rfl⟩ ε hε,
    fun h _ ⟨B, hB, hS⟩ ε hε ↦ hS ▸ h B hB ε hε⟩

/-- Cylinder reduction for upper bornological filter convergence in `X × Y` under
`Bornology.induced Prod.fst`. -/
theorem isUpperFilterLim_induced_fst_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {Γ : Type*} {F : Filter Γ}
    {D_net : Γ → Set (X × Y)} {D : Set (X × Y)} :
    IsUpperFilterLim (@Bornology.induced (X × Y) X b Prod.fst) F D_net D ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D_net γ ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε D} ∈ F := by
  rw [isUpperFilterLim_iff_isBase (isBase_prod_fst_induced Y b)]
  exact ⟨fun h B hB ε hε ↦ h (B ×ˢ Set.univ) ⟨B, hB, rfl⟩ ε hε,
    fun h _ ⟨B, hB, hS⟩ ε hε ↦ hS ▸ h B hB ε hε⟩

/-- Cylinder reduction for two-sided bornological filter convergence in `X × Y` under
`Bornology.induced Prod.fst`. -/
theorem isFilterLim_induced_fst_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {b : Bornology X} {Γ : Type*} {F : Filter Γ} {D_net : Γ → Set (X × Y)} {D : Set (X × Y)} :
    IsFilterLim (@Bornology.induced (X × Y) X b Prod.fst) F D_net D ↔
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε (D_net γ)} ∈ F) ∧
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        {γ : Γ | D_net γ ∩ (B ×ˢ Set.univ) ⊆ Metric.thickening ε D} ∈ F) :=
  and_congr isLowerFilterLim_induced_fst_iff isUpperFilterLim_induced_fst_iff

end FilterLim

/-! ### Uniform and strong uniform continuity relative to a bornology -/

section UniformContinuityRel

/-- A partial map `u : D → Y` (`D : Set X`) is *uniformly continuous relative to a bornology* `b`
on `X` if on `D ∩ B` for every `b`-bounded `B ⊆ X`, `u` satisfies the `ε`-`δ` uniform continuity
condition. -/
def IsUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (b : Bornology X) (D : Set X) (u : D → Y) : Prop :=
  ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D, (x : X) ∈ B → (y : X) ∈ B →
      dist (x : X) (y : X) < δ → dist (u x) (u y) < ε

/-- Definitional unfolding of `Bornology.IsUniformContinuousRel`. -/
theorem isUniformContinuousRel_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (b : Bornology X) (D : Set X) (u : D → Y) :
    IsUniformContinuousRel b D u =
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D, (x : X) ∈ B → (y : X) ∈ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε) := rfl

/-- Unfolding characterization of `Bornology.IsUniformContinuousRel`. -/
@[simp, grind =]
theorem isUniformContinuousRel_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {b : Bornology X} {D : Set X} {u : D → Y} :
    IsUniformContinuousRel b D u ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D, (x : X) ∈ B → (y : X) ∈ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε := Iff.rfl

/-- A partial map `u : D → Y` (`D : Set X`) is *strongly uniformly continuous relative to a
bornology* `b` on `X` if for every `b`-bounded `B ⊆ X` and every `ε > 0`, there exists `δ > 0`
such that `u` varies by less than `ε` on `δ`-close pairs in `D ∩ Metric.thickening δ B`. -/
def IsStrongUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (b : Bornology X) (D : Set X) (u : D → Y) : Prop :=
  ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D,
      (x : X) ∈ Metric.thickening δ B → (y : X) ∈ Metric.thickening δ B →
      dist (x : X) (y : X) < δ → dist (u x) (u y) < ε

/-- Definitional unfolding of `Bornology.IsStrongUniformContinuousRel`. -/
theorem isStrongUniformContinuousRel_def {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (b : Bornology X) (D : Set X) (u : D → Y) :
    IsStrongUniformContinuousRel b D u =
      (∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D,
          (x : X) ∈ Metric.thickening δ B → (y : X) ∈ Metric.thickening δ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε) := rfl

/-- Unfolding characterization of `Bornology.IsStrongUniformContinuousRel`. -/
@[simp, grind =]
theorem isStrongUniformContinuousRel_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y} :
    IsStrongUniformContinuousRel b D u ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D,
          (x : X) ∈ Metric.thickening δ B → (y : X) ∈ Metric.thickening δ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε := Iff.rfl

/-- Antitonicity of `Bornology.IsUniformContinuousRel` in the bornology `b`. -/
theorem IsUniformContinuousRel.mono_bornology {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b₁ b₂ : Bornology X} {D : Set X} {u : D → Y}
    (hu : IsUniformContinuousRel b₂ D u) (hb : b₁ ≤ b₂) :
    IsUniformContinuousRel b₁ D u :=
  fun B hB ε hε ↦ hu B (hB.mono hb) ε hε

/-- Antitonicity of `Bornology.IsStrongUniformContinuousRel` in the bornology `b`. -/
theorem IsStrongUniformContinuousRel.mono_bornology {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b₁ b₂ : Bornology X} {D : Set X} {u : D → Y}
    (hu : IsStrongUniformContinuousRel b₂ D u) (hb : b₁ ≤ b₂) :
    IsStrongUniformContinuousRel b₁ D u :=
  fun B hB ε hε ↦ hu B (hB.mono hb) ε hε

/-- Bornology-base characterization of `Bornology.IsUniformContinuousRel`. -/
theorem isUniformContinuousRel_iff_isBase {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀)
    {D : Set X} {u : D → Y} :
    IsUniformContinuousRel b D u ↔
      ∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : D, (x : X) ∈ B → (y : X) ∈ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε := by
  refine ⟨fun h B hB ε hε ↦ h B (hB₀.isBounded hB) ε hε, fun h B hB ε hε ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB₀.exists_subset hB
  obtain ⟨δ, hδ, hδu⟩ := h B' hB' ε hε
  exact ⟨δ, hδ, fun x y hx hy hdist ↦ hδu x y (hBB' hx) (hBB' hy) hdist⟩

/-- Bornology-base characterization of `Bornology.IsStrongUniformContinuousRel`. -/
theorem isStrongUniformContinuousRel_iff_isBase {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {B₀ : Set (Set X)} (hB₀ : @IsBase X b B₀)
    {D : Set X} {u : D → Y} :
    IsStrongUniformContinuousRel b D u ↔
      ∀ B ∈ B₀, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x y : D, (x : X) ∈ Metric.thickening δ B → (y : X) ∈ Metric.thickening δ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε := by
  refine ⟨fun h B hB ε hε ↦ h B (hB₀.isBounded hB) ε hε, fun h B hB ε hε ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB₀.exists_subset hB
  obtain ⟨δ, hδ, hδu⟩ := h B' hB' ε hε
  exact ⟨δ, hδ, fun x y hx hy hdist ↦
    hδu x y (Metric.thickening_subset_of_subset δ hBB' hx)
      (Metric.thickening_subset_of_subset δ hBB' hy) hdist⟩

/-- One-sided thickening equivalence: strong uniform continuity relative to `b` requires checking
membership in `Metric.thickening δ B` for only one of the two points (halving `δ`). -/
theorem isStrongUniformContinuousRel_iff_mem_right {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y} :
    IsStrongUniformContinuousRel b D u ↔
      ∀ B : Set X, @IsBounded X b B → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x y : D, (x : X) ∈ Metric.thickening δ B →
          dist (x : X) (y : X) < δ → dist (u x) (u y) < ε := by
  refine ⟨fun h B hB ε hε ↦ ?_, fun h B hB ε hε ↦ ?_⟩
  · obtain ⟨δ₀, hδ₀, hδ₀u⟩ := h B hB ε hε
    refine ⟨δ₀ / 2, half_pos hδ₀, fun x y hx hxy ↦ ?_⟩
    have hx₀ : (x : X) ∈ Metric.thickening δ₀ B :=
      Metric.thickening_mono (half_le_self hδ₀.le) B hx
    obtain ⟨z, hzB, hxz⟩ := Metric.mem_thickening_iff.1 hx
    have hy₀ : (y : X) ∈ Metric.thickening δ₀ B := Metric.mem_thickening_iff.2 ⟨z, hzB, by
      calc dist (y : X) z ≤ dist (y : X) (x : X) + dist (x : X) z := dist_triangle _ _ _
        _ = dist (x : X) (y : X) + dist (x : X) z := by rw [dist_comm (y : X) (x : X)]
        _ < δ₀ / 2 + δ₀ / 2 := add_lt_add hxy hxz
        _ = δ₀ := add_halves δ₀⟩
    exact hδ₀u x y hx₀ hy₀ (hxy.trans (half_lt_self hδ₀))
  · obtain ⟨δ, hδ, hδu⟩ := h B hB ε hε
    exact ⟨δ, hδ, fun x y hx _ hxy ↦ hδu x y hx hxy⟩

/-- Strong uniform continuity relative to `b` implies uniform continuity relative to `b`. -/
theorem IsStrongUniformContinuousRel.isUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y}
    (hu : IsStrongUniformContinuousRel b D u) : IsUniformContinuousRel b D u := by
  intro B hB ε hε
  obtain ⟨δ, hδ, hδu⟩ := hu B hB ε hε
  exact ⟨δ, hδ, fun x y hx hy hxy ↦
    hδu x y (Metric.self_subset_thickening hδ B hx) (Metric.self_subset_thickening hδ B hy) hxy⟩

/-- Strong uniform continuity relative to any bornology implies continuity on `D`. -/
theorem IsStrongUniformContinuousRel.continuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y}
    (hu : IsStrongUniformContinuousRel b D u) : Continuous u := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, hδu⟩ :=
    isStrongUniformContinuousRel_iff_mem_right.1 hu {(x₀ : X)} (@isBounded_singleton X b _) ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hx₀ : (x₀ : X) ∈ Metric.thickening δ {(x₀ : X)} :=
    Metric.self_subset_thickening hδ {(x₀ : X)} (Set.mem_singleton _)
  rw [dist_comm]
  exact hδu x₀ y hx₀ (by rw [dist_comm]; exact hy)

/-- Every globally uniformly continuous map `u : D → Y` is uniformly continuous relative to any
bornology `b` on `X`. -/
theorem _root_.UniformContinuous.isUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y} (hu : UniformContinuous u) :
    IsUniformContinuousRel b D u := by
  intro _ _ ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  exact ⟨δ, hδ, fun x y _ _ hxy ↦ hδu hxy⟩

/-- Every globally uniformly continuous map `u : D → Y` is strongly uniformly continuous relative
to any bornology `b` on `X`. -/
theorem _root_.UniformContinuous.isStrongUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} {D : Set X} {u : D → Y} (hu : UniformContinuous u) :
    IsStrongUniformContinuousRel b D u := by
  intro _ _ ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  exact ⟨δ, hδ, fun x y _ _ hxy ↦ hδu hxy⟩

/-- In an enlargement-stable bornology, uniform continuity relative to `b` implies strong uniform
continuity relative to `b`. -/
theorem IsEnlargementStable.isStrongUniformContinuousRel {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {b : Bornology X} (hb : IsEnlargementStable X b) {D : Set X}
    {u : D → Y} (hu : IsUniformContinuousRel b D u) :
    IsStrongUniformContinuousRel b D u := by
  intro B hB ε hε
  obtain ⟨ζ, hζ, hBζ⟩ := hb.exists_isBounded_thickening hB
  obtain ⟨δ₁, hδ₁, hδ₁u⟩ := hu (Metric.thickening ζ B) hBζ ε hε
  refine ⟨min ζ δ₁, lt_min hζ hδ₁, fun x y hx hy hxy ↦ ?_⟩
  exact hδ₁u x y (Metric.thickening_mono (min_le_left ζ δ₁) B hx)
    (Metric.thickening_mono (min_le_left ζ δ₁) B hy) (hxy.trans_le (min_le_right ζ δ₁))

end UniformContinuityRel

/-! ### Sharpness counterexample on `ℕ × Bool` -/

section VanishingPairsCounterexample

/-- Copy of `ℕ × Bool` carrying the metric `d((m, false), (m, true)) = 1 / (m + 2)` and `1`
between points with distinct first coordinates, together with the bornology of subsets of
`Set.range (·, false) ∪ F` for finite `F`. -/
@[ext]
structure VanishingPairs where
  /-- Underlying pair `(m, b) : ℕ × Bool`. -/
  val : ℕ × Bool
  deriving DecidableEq

namespace VanishingPairs

/-- Embedded base point `(m, false)` in `VanishingPairs`. -/
def falsePt (m : ℕ) : VanishingPairs := ⟨(m, false)⟩

/-- Embedded paired point `(m, true)` at distance `1 / (m + 2)` from `falsePt m`. -/
def truePt (m : ℕ) : VanishingPairs := ⟨(m, true)⟩

/-- Definitional unfolding of `VanishingPairs.falsePt`. -/
theorem falsePt_def (m : ℕ) : falsePt m = ⟨(m, false)⟩ := rfl

/-- Definitional unfolding of `VanishingPairs.truePt`. -/
theorem truePt_def (m : ℕ) : truePt m = ⟨(m, true)⟩ := rfl

/-- Underlying `val` of `falsePt m` is `(m, false)`. -/
@[simp, grind =]
theorem val_falsePt (m : ℕ) : (falsePt m).val = (m, false) := rfl

/-- Underlying `val` of `truePt m` is `(m, true)`. -/
@[simp, grind =]
theorem val_truePt (m : ℕ) : (truePt m).val = (m, true) := rfl

/-- `VanishingPairs.falsePt` is injective. -/
@[simp, grind =]
theorem falsePt_inj {m n : ℕ} : falsePt m = falsePt n ↔ m = n := by
  simp [VanishingPairs.ext_iff]

/-- `VanishingPairs.truePt` is injective. -/
@[simp, grind =]
theorem truePt_inj {m n : ℕ} : truePt m = truePt n ↔ m = n := by
  simp [VanishingPairs.ext_iff]

/-- `falsePt m` and `truePt n` are distinct. -/
@[simp]
theorem falsePt_ne_truePt {m n : ℕ} : falsePt m ≠ truePt n := by
  simp [VanishingPairs.ext_iff]

/-- `truePt m` and `falsePt n` are distinct. -/
@[simp]
theorem truePt_ne_falsePt {m n : ℕ} : truePt m ≠ falsePt n := by
  simp [VanishingPairs.ext_iff]

/-- Canonical bijection between `VanishingPairs` and `ℕ × Bool`. -/
def equivProd : VanishingPairs ≃ ℕ × Bool :=
  ⟨VanishingPairs.val, VanishingPairs.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit constructor equation for `VanishingPairs.equivProd`. -/
theorem equivProd_def :
    equivProd = ⟨VanishingPairs.val, VanishingPairs.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `VanishingPairs.equivProd` extracts `val`. -/
@[simp, grind =]
theorem equivProd_apply (p : VanishingPairs) : equivProd p = p.val := rfl

/-- Evaluation of `VanishingPairs.equivProd.symm` wraps a pair in `ℕ × Bool`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : ℕ × Bool) : equivProd.symm p = ⟨p⟩ := rfl

end VanishingPairs

/-- `VanishingPairs` is nontrivial (`falsePt 0 ≠ truePt 0`). -/
instance instNontrivialVanishingPairs : Nontrivial VanishingPairs :=
  ⟨⟨VanishingPairs.falsePt 0, VanishingPairs.truePt 0, by simp⟩⟩

private lemma vanishingPairs_dist_nonneg (p q : VanishingPairs) :
    0 ≤ if p = q then (0 : ℝ) else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1 := by
  split_ifs <;> positivity

private lemma vanishingPairs_dist_le_one (p q : VanishingPairs) :
    (if p = q then (0 : ℝ)
      else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1) ≤ 1 := by
  split_ifs with hpq hfst
  · norm_num
  · have hge : (1 : ℝ) ≤ (p.val.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p.val.1]
    exact div_le_one_of_le₀ hge (by positivity)
  · exact le_rfl

/-- Metric space structure on `VanishingPairs` with `d((m, false), (m, true)) = 1 / (m + 2)` and
distance `1` between distinct fibers. -/
noncomputable instance instMetricSpaceVanishingPairs : MetricSpace VanishingPairs where
  dist p q :=
    if p = q then 0
    else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2)
    else 1
  dist_self p := by simp
  dist_comm p q := by
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      by_cases hfst : p.val.1 = q.val.1
      · simp only [hpq, hqp, ↓reduceIte, hfst]
      · have hfst' : q.val.1 ≠ p.val.1 := Ne.symm hfst
        simp only [hpq, hqp, ↓reduceIte, hfst, hfst']
  dist_triangle p q r := by
    by_cases hpr : p = r
    · subst hpr; simp only [↓reduceIte]
      exact add_nonneg (vanishingPairs_dist_nonneg p q) (vanishingPairs_dist_nonneg q p)
    · by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, zero_add, le_refl]
      · by_cases hqr : q = r
        · subst hqr; simp only [↓reduceIte, add_zero, le_refl]
        · by_cases hfst_pr : p.val.1 = r.val.1
          · have hq_ne_fst : p.val.1 ≠ q.val.1 := by
              intro hpq1
              have hbool_pr : p.val.2 ≠ r.val.2 := fun h2 ↦
                hpr (VanishingPairs.ext (Prod.ext hfst_pr h2))
              have hbool_pq : p.val.2 ≠ q.val.2 := fun h2 ↦
                hpq (VanishingPairs.ext (Prod.ext hpq1 h2))
              have hbool_qr : q.val.2 ≠ r.val.2 := fun h2 ↦
                hqr (VanishingPairs.ext (Prod.ext (hpq1.symm.trans hfst_pr) h2))
              cases hp2 : p.val.2 <;> cases hq2 : q.val.2 <;> cases hr2 : r.val.2 <;>
                simp_all
            have hqr1 : q.val.1 ≠ r.val.1 := fun hqr1 ↦
              hq_ne_fst (hfst_pr.trans hqr1.symm)
            have hd1 :
                (if p = q then (0 : ℝ)
                  else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1) = 1 := by
              simp [hpq, hq_ne_fst]
            have hd2 :
                (if q = r then (0 : ℝ)
                  else if q.val.1 = r.val.1 then 1 / ((q.val.1 : ℝ) + 2) else 1) = 1 := by
              simp [hqr, hqr1]
            rw [hd1, hd2]
            exact (vanishingPairs_dist_le_one p r).trans (by norm_num)
          · have hdisj : p.val.1 ≠ q.val.1 ∨ q.val.1 ≠ r.val.1 := by
              by_contra! hboth
              exact hfst_pr (hboth.1.trans hboth.2)
            have hpr_eq :
                (if p = r then (0 : ℝ)
                  else if p.val.1 = r.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1) = 1 := by
              simp [hpr, hfst_pr]
            rw [hpr_eq]
            rcases hdisj with hpq1 | hqr1
            · have hd1 :
                  (if p = q then (0 : ℝ)
                    else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1) = 1 := by
                simp [hpq, hpq1]
              rw [hd1]
              linarith [vanishingPairs_dist_nonneg q r]
            · have hd2 :
                  (if q = r then (0 : ℝ)
                    else if q.val.1 = r.val.1 then 1 / ((q.val.1 : ℝ) + 2) else 1) = 1 := by
                simp [hqr, hqr1]
              rw [hd2]
              linarith [vanishingPairs_dist_nonneg p q]
  eq_of_dist_eq_zero {p q} h := by
    by_contra hpq
    change (if p = q then (0 : ℝ)
      else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2) else 1) = 0 at h
    by_cases hfst : p.val.1 = q.val.1
    · simp only [hpq, ↓reduceIte, hfst, one_div, inv_eq_zero] at h
      have hpos : (0 : ℝ) < (q.val.1 : ℝ) + 2 := by positivity
      exact hpos.ne' h
    · simp only [hpq, ↓reduceIte, hfst, one_ne_zero] at h

/-- Explicit distance formula on `VanishingPairs`. -/
theorem vanishingPairs_dist_eq (p q : VanishingPairs) :
    dist p q =
      if p = q then 0
      else if p.val.1 = q.val.1 then 1 / ((p.val.1 : ℝ) + 2)
      else 1 := rfl

/-- Exact distance between `falsePt m` and `truePt m` in `VanishingPairs`. -/
@[simp, grind =]
theorem dist_falsePt_truePt (m : ℕ) :
    dist (VanishingPairs.falsePt m) (VanishingPairs.truePt m) = 1 / ((m : ℝ) + 2) := by
  rw [vanishingPairs_dist_eq]
  simp

/-- Every point of `VanishingPairs` is isolated, so `VanishingPairs` carries the discrete
topology. -/
theorem discreteTopology_vanishingPairs : DiscreteTopology VanishingPairs := by
  refine discreteTopology_iff_singleton_mem_nhds.2 fun p ↦ Metric.mem_nhds_iff.2 ?_
  refine ⟨1 / ((p.val.1 : ℝ) + 2), by positivity, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball, vanishingPairs_dist_eq] at hq
  by_contra hqp
  have hq_ne : q ≠ p := fun h ↦ hqp (Set.mem_singleton_iff.2 h)
  by_cases hfst : p.val.1 = q.val.1
  · have hfst' : q.val.1 = p.val.1 := hfst.symm
    simp only [hq_ne, ↓reduceIte, hfst', lt_self_iff_false] at hq
  · have hfst' : q.val.1 ≠ p.val.1 := Ne.symm hfst
    simp only [hq_ne, ↓reduceIte, hfst'] at hq
    have hle : (1 : ℝ) ≤ (p.val.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p.val.1]
    have hle' : 1 / ((p.val.1 : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hle (by positivity)
    linarith

/-- The bornology on `VanishingPairs` whose bounded sets are the subsets of
`Set.range VanishingPairs.falsePt ∪ F` for finite sets `F`. -/
@[instance_reducible]
def vanishingPairsBornology : Bornology VanishingPairs :=
  Bornology.ofBounded
    {S : Set VanishingPairs |
      ∃ F : Set VanishingPairs, F.Finite ∧ S ⊆ Set.range VanishingPairs.falsePt ∪ F}
    ⟨∅, Set.finite_empty, Set.empty_subset _⟩
    (fun _ ⟨F, hF, hS⟩ _ hsub ↦ ⟨F, hF, hsub.trans hS⟩)
    (fun _ ⟨F₁, hF₁, hS₁⟩ _ ⟨F₂, hF₂, hS₂⟩ ↦
      ⟨F₁ ∪ F₂, hF₁.union hF₂,
        Set.union_subset
          (hS₁.trans (Set.union_subset_union_right _ Set.subset_union_left))
          (hS₂.trans (Set.union_subset_union_right _ Set.subset_union_right))⟩)
    (fun x ↦ ⟨{x}, Set.finite_singleton x, Set.subset_union_right⟩)

/-- Explicit constructor equation for `Bornology.vanishingPairsBornology`. -/
theorem vanishingPairsBornology_def :
    vanishingPairsBornology =
      Bornology.ofBounded
        {S : Set VanishingPairs |
          ∃ F : Set VanishingPairs, F.Finite ∧ S ⊆ Set.range VanishingPairs.falsePt ∪ F}
        ⟨∅, Set.finite_empty, Set.empty_subset _⟩
        (fun _ ⟨F, hF, hS⟩ _ hsub ↦ ⟨F, hF, hsub.trans hS⟩)
        (fun _ ⟨F₁, hF₁, hS₁⟩ _ ⟨F₂, hF₂, hS₂⟩ ↦
          ⟨F₁ ∪ F₂, hF₁.union hF₂,
            Set.union_subset
              (hS₁.trans (Set.union_subset_union_right _ Set.subset_union_left))
              (hS₂.trans (Set.union_subset_union_right _ Set.subset_union_right))⟩)
        (fun x ↦ ⟨{x}, Set.finite_singleton x, Set.subset_union_right⟩) := rfl

/-- Boundedness characterization in `Bornology.vanishingPairsBornology`. -/
@[simp, grind =]
theorem isBounded_vanishingPairsBornology_iff {S : Set VanishingPairs} :
    @IsBounded VanishingPairs vanishingPairsBornology S ↔
      ∃ F : Set VanishingPairs, F.Finite ∧ S ⊆ Set.range VanishingPairs.falsePt ∪ F :=
  isBounded_ofBounded_iff _

/-- Indicator map on `Set.univ : Set VanishingPairs` sending `(m, false)` to `0` and `(m, true)`
to `1`. -/
def vanishingPairsMap (x : (Set.univ : Set VanishingPairs)) : ℝ :=
  if x.val.val.2 then 1 else 0

/-- Definitional unfolding of `Bornology.vanishingPairsMap`. -/
theorem vanishingPairsMap_def (x : (Set.univ : Set VanishingPairs)) :
    vanishingPairsMap x = if x.val.val.2 then 1 else 0 := rfl

/-- Evaluation of `Bornology.vanishingPairsMap` on `falsePt m`. -/
@[simp, grind =]
theorem vanishingPairsMap_falsePt (m : ℕ) :
    vanishingPairsMap ⟨VanishingPairs.falsePt m, Set.mem_univ _⟩ = 0 := rfl

/-- Evaluation of `Bornology.vanishingPairsMap` on `truePt m`. -/
@[simp, grind =]
theorem vanishingPairsMap_truePt (m : ℕ) :
    vanishingPairsMap ⟨VanishingPairs.truePt m, Set.mem_univ _⟩ = 1 := rfl

/-- `Bornology.vanishingPairsMap` is continuous on `Set.univ` because `VanishingPairs` is
discrete. -/
theorem continuous_vanishingPairsMap : Continuous vanishingPairsMap := by
  have hdisc : DiscreteTopology VanishingPairs := discreteTopology_vanishingPairs
  exact continuous_of_discreteTopology

/-- `Bornology.vanishingPairsMap` is uniformly continuous relative to
`Bornology.vanishingPairsBornology`: on any `B ⊆ Set.range falsePt ∪ F` (`F` finite), distinct
points of `B` are uniformly separated away from `0`. -/
theorem isUniformContinuousRel_vanishingPairsMap :
    IsUniformContinuousRel vanishingPairsBornology Set.univ vanishingPairsMap := by
  intro B hB ε hε
  classical
  obtain ⟨F, hF, hBsub⟩ := isBounded_vanishingPairsBornology_iff.1 hB
  let N : ℕ := hF.toFinset.sup fun p ↦ p.val.1
  refine ⟨1 / ((N : ℝ) + 3), by positivity, fun x y hx hy hxy ↦ ?_⟩
  suffices hxeq : x = y by
    subst hxeq; simpa only [dist_self] using hε
  by_contra hne
  have hx1ne : (x : VanishingPairs) ≠ (y : VanishingPairs) := fun h ↦ hne (Subtype.ext h)
  rw [vanishingPairs_dist_eq, ite_eq_right_iff.2 fun h ↦ False.elim (hx1ne h)] at hxy
  split_ifs at hxy with hfst
  · have hnotboth : x.val.val.2 = true ∨ y.val.val.2 = true := by
      cases hx2 : x.val.val.2 <;> cases hy2 : y.val.val.2
      · exfalso; exact hx1ne (VanishingPairs.ext (Prod.ext hfst (hx2.trans hy2.symm)))
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hleN : (x : VanishingPairs).val.1 ≤ N := by
      rcases hnotboth with hxtrue | hytrue
      · have hxF : (x : VanishingPairs) ∈ F := by
          rcases hBsub hx with ⟨m, hm⟩ | hxF
          · exfalso
            rw [← hm, VanishingPairs.val_falsePt] at hxtrue
            cases hxtrue
          · exact hxF
        exact Finset.le_sup (f := fun p : VanishingPairs ↦ p.val.1) (hF.mem_toFinset.2 hxF)
      · have hyF : (y : VanishingPairs) ∈ F := by
          rcases hBsub hy with ⟨m, hm⟩ | hyF
          · exfalso
            rw [← hm, VanishingPairs.val_falsePt] at hytrue
            cases hytrue
          · exact hyF
        rw [hfst]
        exact Finset.le_sup (f := fun p : VanishingPairs ↦ p.val.1) (hF.mem_toFinset.2 hyF)
    have hlt : ((x : VanishingPairs).val.1 : ℝ) + 2 < (N : ℝ) + 3 := by
      have hcast : ((x : VanishingPairs).val.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hleN
      linarith
    have hpos : (0 : ℝ) < ((x : VanishingPairs).val.1 : ℝ) + 2 := by positivity
    have hinv := one_div_lt_one_div_of_lt hpos hlt
    linarith
  · have hgt : (1 : ℝ) / ((N : ℝ) + 3) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith

/-- `Bornology.vanishingPairsMap` is not strongly uniformly continuous relative to
`Bornology.vanishingPairsBornology`, witnessed on `B = Set.range VanishingPairs.falsePt`. -/
theorem not_isStrongUniformContinuousRel_vanishingPairsMap :
    ¬ IsStrongUniformContinuousRel vanishingPairsBornology Set.univ vanishingPairsMap := by
  intro h
  have hB : @IsBounded VanishingPairs vanishingPairsBornology (Set.range VanishingPairs.falsePt) :=
    isBounded_vanishingPairsBornology_iff.2 ⟨∅, Set.finite_empty, Set.subset_union_left⟩
  obtain ⟨δ, hδ, hδu⟩ := h _ hB (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hlt : (1 : ℝ) / ((m : ℝ) + 2) < δ := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact h1.trans hm
  let x : (Set.univ : Set VanishingPairs) := ⟨VanishingPairs.falsePt m, Set.mem_univ _⟩
  let y : (Set.univ : Set VanishingPairs) := ⟨VanishingPairs.truePt m, Set.mem_univ _⟩
  have hx : (x : VanishingPairs) ∈ Metric.thickening δ (Set.range VanishingPairs.falsePt) :=
    Metric.self_subset_thickening hδ _ (Set.mem_range_self m)
  have hdist : dist (x : VanishingPairs) (y : VanishingPairs) < δ := by
    change dist (VanishingPairs.falsePt m) (VanishingPairs.truePt m) < δ
    rw [dist_falsePt_truePt]
    exact hlt
  have hy : (y : VanishingPairs) ∈ Metric.thickening δ (Set.range VanishingPairs.falsePt) :=
    Metric.mem_thickening_iff.2 ⟨VanishingPairs.falsePt m, Set.mem_range_self m, by
      rw [dist_comm]; exact hdist⟩
  have hudist := hδu x y hx hy hdist
  have hu : dist (vanishingPairsMap x) (vanishingPairsMap y) = 1 := by
    change dist (vanishingPairsMap ⟨VanishingPairs.falsePt m, Set.mem_univ _⟩)
      (vanishingPairsMap ⟨VanishingPairs.truePt m, Set.mem_univ _⟩) = 1
    rw [vanishingPairsMap_falsePt, vanishingPairsMap_truePt, Real.dist_eq]
    norm_num
  linarith

/-- Consequently, `Bornology.vanishingPairsBornology` is not stable under small enlargement. -/
theorem not_isEnlargementStable_vanishingPairsBornology :
    ¬ IsEnlargementStable VanishingPairs vanishingPairsBornology :=
  fun h ↦ not_isStrongUniformContinuousRel_vanishingPairsMap
    (h.isStrongUniformContinuousRel isUniformContinuousRel_vanishingPairsMap)

end VanishingPairsCounterexample

end Bornology
