module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Dynamics.Attractor.Continuity
import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Quantile Cuts and Iterated Quantile Closures for Finite-Support Chance Constraints

This module develops quantile cuts, minimal partial scenario covers, conjunctive convex-hull
representations, and Hausdorff convergence of iterated quantile closures for finite-support
chance-constrained sets over `ℝ`, following Xie and Ahmed, *Mathematical Programming* 172(1):
621–646 (2018):

1. **Feasible scenario subsets and minimal partial covers**:
   `Optimization.feasibleScenarioSubsets`, `Optimization.IsScenarioPartialCover`,
   `Optimization.IsMinimalScenarioPartialCover`, and `Optimization.minimalScenarioPartialCovers`,
   proving `|S''| ≥ p + 1` (`Optimization.isScenarioPartialCover_iff_card`) and `|S''| = p + 1`
   (`Optimization.minimalScenarioPartialCovers_eq_card`).
2. **SAA feasible region and conjunctive normal form**: `Optimization.saaFeasibleRegion`,
   violated-scenario cardinality characterization
   (`Optimization.mem_saaFeasibleRegion_iff_ncard_compl_le`), compactness, and conjunctive normal
   form (`Optimization.saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers`).
3. **Scenario optimal values, quantiles, quantile cuts, and iterated closures**:
   `Optimization.scenarioOptVal` and `Optimization.scenarioQuantile` in `EReal`, finite minimax
   duality (`Optimization.scenarioQuantile_eq_iSup_minimalScenarioPartialCovers`),
   `Optimization.quantileCutSet`, `Optimization.quantileClosureStep`, and
   `Optimization.iteratedQuantileClosure`.
4. **Conjunctive convex-hull representation**: exact duality between quantile cuts and convex
   hulls over minimal partial covers (`Optimization.quantileClosureStep_eq_iInter_convexHull`,
   `Optimization.iteratedQuantileClosure_succ_eq_iInter_convexHull`), compactness, convexity, and
   antitonicity.
5. **Exact limit and Hausdorff convergence**: fixed-point inclusion, extreme-point feasibility,
   exact limit (`Optimization.iInter_iteratedQuantileClosure_eq_convexHull`), Hausdorff
   convergence (`Optimization.tendsto_hausdorffDist_iteratedQuantileClosure`), and two-dimensional
   positive and sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

- `Optimization.feasibleScenarioSubsets`, `Optimization.IsScenarioPartialCover`,
  `Optimization.isScenarioPartialCover_iff_card`, `Optimization.IsMinimalScenarioPartialCover`,
  `Optimization.minimalScenarioPartialCovers`,
  `Optimization.minimalScenarioPartialCovers_eq_card`.
- `Optimization.saaFeasibleRegion`, `Optimization.mem_saaFeasibleRegion_iff_ncard_compl_le`,
  `Optimization.isCompact_saaFeasibleRegion`,
  `Optimization.saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers`.
- `Optimization.scenarioOptVal`, `Optimization.exists_mem_eq_scenarioOptVal`,
  `Optimization.scenarioOptVal_eq_coe_sInf`, `Optimization.scenarioQuantile`,
  `Optimization.scenarioQuantile_eq_iSup_minimalScenarioPartialCovers`,
  `Optimization.quantileCutSet`, `Optimization.quantileClosureStep`,
  `Optimization.iteratedQuantileClosure`.
- `Optimization.quantileClosureStep_eq_iInter_convexHull`,
  `Optimization.iteratedQuantileClosure_succ_eq_iInter_convexHull`,
  `Optimization.isCompact_iteratedQuantileClosure`,
  `Optimization.convex_iteratedQuantileClosure_succ`,
  `Optimization.iteratedQuantileClosure_antitone_succ`,
  `Optimization.antitone_iteratedQuantileClosure`,
  `Optimization.convexHull_saaFeasibleRegion_subset_iteratedQuantileClosure`.
- `Optimization.iInter_iteratedQuantileClosure_subset_convexHull`,
  `Optimization.extremePoints_iInter_iteratedQuantileClosure_subset`,
  `Optimization.iInter_iteratedQuantileClosure_eq_convexHull`,
  `Optimization.tendsto_hausdorffDist_iteratedQuantileClosure`,
  `Optimization.exists_fin2_nonconvex_saa_quantileClosure_convergence`,
  `Optimization.exists_fin2_nonconvex_compact_iInter_ne_convexHull`.

## References

* Álvaro Porras, Concepción Domínguez, Juan M. Morales, Salvador Pineda, *Tight and Compact
  Sample Average Approximation for Joint Chance-constrained Problems with Applications to
  Optimal Power Flow*, arXiv:2205.03370 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Feasible scenario subsets and minimal partial covering subsets -/

section ScenarioCovers

/-- Feasible scenario subsets of `S` with at most `p` violated scenarios (`|S'| ≥ |S| - p`). -/
def feasibleScenarioSubsets (S : Type*) [Fintype S] (p : ℕ) : Set (Finset S) :=
  {S' : Finset S | Fintype.card S - p ≤ S'.card}

theorem feasibleScenarioSubsets_def (S : Type*) [Fintype S] (p : ℕ) :
    feasibleScenarioSubsets S p = {S' : Finset S | Fintype.card S - p ≤ S'.card} := by rfl

@[simp, grind =]
theorem mem_feasibleScenarioSubsets_iff {S : Type*} [Fintype S] {p : ℕ} {S' : Finset S} :
    S' ∈ feasibleScenarioSubsets S p ↔ Fintype.card S - p ≤ S'.card := by rfl

/-- The full scenario set `Finset.univ` is always a feasible scenario subset. -/
theorem univ_mem_feasibleScenarioSubsets (S : Type*) [Fintype S] (p : ℕ) :
    (Finset.univ : Finset S) ∈ feasibleScenarioSubsets S p := by simp

/-- `S''` is a scenario partial cover at budget `p` if it meets every feasible scenario subset. -/
def IsScenarioPartialCover {S : Type*} [Fintype S] (p : ℕ) (S'' : Finset S) : Prop :=
  ∀ S' ∈ feasibleScenarioSubsets S p, ((S' : Set S) ∩ (S'' : Set S)).Nonempty

theorem isScenarioPartialCover_def {S : Type*} [Fintype S] (p : ℕ) (S'' : Finset S) :
    IsScenarioPartialCover p S'' =
      (∀ S' ∈ feasibleScenarioSubsets S p, ((S' : Set S) ∩ (S'' : Set S)).Nonempty) := by rfl

@[simp, grind =]
theorem isScenarioPartialCover_iff {S : Type*} [Fintype S] {p : ℕ} {S'' : Finset S} :
    IsScenarioPartialCover p S'' ↔
      ∀ S' ∈ feasibleScenarioSubsets S p, ((S' : Set S) ∩ (S'' : Set S)).Nonempty := by rfl

/-- `S''` is a scenario partial cover at budget `p` if and only if `p + 1 ≤ S''.card`. -/
theorem isScenarioPartialCover_iff_card {S : Type*} [Fintype S] {p : ℕ} {S'' : Finset S} :
    IsScenarioPartialCover p S'' ↔ p + 1 ≤ S''.card := by
  classical
  constructor
  · intro hcov
    by_contra hlt
    have hmem : S''ᶜ ∈ feasibleScenarioSubsets S p := by
      rw [mem_feasibleScenarioSubsets_iff, Finset.card_compl]
      exact Nat.sub_le_sub_left (by omega) (Fintype.card S)
    obtain ⟨s, hs⟩ := hcov S''ᶜ hmem
    exact (Finset.mem_compl.mp hs.1) hs.2
  · intro hcard S' hS'
    rw [mem_feasibleScenarioSubsets_iff] at hS'
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint S' S'' := Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
      have hm : s ∈ (S' : Set S) ∩ (S'' : Set S) := ⟨hs1, hs2⟩
      rwa [hne] at hm
    have hu := Finset.card_union_of_disjoint hdisj
    have hle1 := Finset.card_le_univ (S' ∪ S'')
    have hle2 := Finset.card_le_univ S''
    omega

/-- A scenario partial cover `S''` is minimal if no proper subset `T ⊂ S''` is a partial cover. -/
def IsMinimalScenarioPartialCover {S : Type*} [Fintype S] (p : ℕ) (S'' : Finset S) : Prop :=
  IsScenarioPartialCover p S'' ∧ ¬ ∃ T : Finset S, IsScenarioPartialCover p T ∧ T ⊂ S''

theorem isMinimalScenarioPartialCover_def {S : Type*} [Fintype S] (p : ℕ) (S'' : Finset S) :
    IsMinimalScenarioPartialCover p S'' =
      (IsScenarioPartialCover p S'' ∧
        ¬ ∃ T : Finset S, IsScenarioPartialCover p T ∧ T ⊂ S'') := by rfl

@[simp, grind =]
theorem isMinimalScenarioPartialCover_iff {S : Type*} [Fintype S] {p : ℕ} {S'' : Finset S} :
    IsMinimalScenarioPartialCover p S'' ↔
      IsScenarioPartialCover p S'' ∧ ¬ ∃ T : Finset S, IsScenarioPartialCover p T ∧ T ⊂ S'' := by
  rfl

/-- Collection of all minimal scenario partial covering subsets of `S` at budget `p`. -/
def minimalScenarioPartialCovers (S : Type*) [Fintype S] (p : ℕ) : Set (Finset S) :=
  {S'' : Finset S | IsMinimalScenarioPartialCover p S''}

theorem minimalScenarioPartialCovers_def (S : Type*) [Fintype S] (p : ℕ) :
    minimalScenarioPartialCovers S p =
      {S'' : Finset S | IsMinimalScenarioPartialCover p S''} := by rfl

@[simp, grind =]
theorem mem_minimalScenarioPartialCovers_iff {S : Type*} [Fintype S] {p : ℕ} {S'' : Finset S} :
    S'' ∈ minimalScenarioPartialCovers S p ↔ IsMinimalScenarioPartialCover p S'' := by rfl

/-- Minimal scenario partial covers at budget `p` are precisely subsets of size `p + 1`. -/
theorem minimalScenarioPartialCovers_eq_card (S : Type*) [Fintype S] (p : ℕ) :
    minimalScenarioPartialCovers S p = {S'' : Finset S | S''.card = p + 1} := by
  ext S''
  simp only [mem_minimalScenarioPartialCovers_iff, isMinimalScenarioPartialCover_iff,
    isScenarioPartialCover_iff_card, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hle, hmin⟩
    by_contra hne
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : p + 1 ≤ S''.card)
    exact hmin ⟨T, by omega, lt_of_le_of_ne hTS (by rintro rfl; omega)⟩
  · intro hcard
    refine ⟨by omega, fun ⟨T, hTcard, hTS⟩ ↦ ?_⟩
    have := Finset.card_lt_card hTS
    omega

/-- When `p < Fintype.card S`, `minimalScenarioPartialCovers S p` is nonempty. -/
theorem minimalScenarioPartialCovers_nonempty {S : Type*} [Fintype S] {p : ℕ}
    (hp : p < Fintype.card S) : (minimalScenarioPartialCovers S p).Nonempty := by
  obtain ⟨S'', -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset S))
    (n := p + 1) (by rw [Finset.card_univ]; omega)
  refine ⟨S'', ?_⟩
  rw [minimalScenarioPartialCovers_eq_card]
  exact hcard

end ScenarioCovers

/-! ### 2. Sample average approximation feasible region and conjunctive normal form -/

section SAARegion

/-- Sample average approximation feasible region with at most `p` violated scenarios in `S`. -/
def saaFeasibleRegion {X₀ S : Type*} [Fintype S] (X : Set X₀) (𝒳 : S → Set X₀) (p : ℕ) :
    Set X₀ :=
  ⋃ S' ∈ feasibleScenarioSubsets S p, (X ∩ ⋂ s ∈ S', 𝒳 s)

theorem saaFeasibleRegion_def {X₀ S : Type*} [Fintype S] (X : Set X₀) (𝒳 : S → Set X₀) (p : ℕ) :
    saaFeasibleRegion X 𝒳 p = ⋃ S' ∈ feasibleScenarioSubsets S p, (X ∩ ⋂ s ∈ S', 𝒳 s) := by rfl

@[simp, grind =]
theorem mem_saaFeasibleRegion_iff {X₀ S : Type*} [Fintype S] {X : Set X₀} {𝒳 : S → Set X₀}
    {p : ℕ} {x : X₀} :
    x ∈ saaFeasibleRegion X 𝒳 p ↔
      ∃ S' ∈ feasibleScenarioSubsets S p, x ∈ X ∧ ∀ s ∈ S', x ∈ 𝒳 s := by
  simp only [saaFeasibleRegion_def, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  exact ⟨fun ⟨S', hS', hxX, hxS'⟩ ↦ ⟨S', hS', hxX, hxS'⟩,
    fun ⟨S', hS', hxX, hxS'⟩ ↦ ⟨S', hS', hxX, hxS'⟩⟩

/-- Every point of `saaFeasibleRegion X 𝒳 p` belongs to `X`. -/
theorem saaFeasibleRegion_subset {X₀ S : Type*} [Fintype S] (X : Set X₀) (𝒳 : S → Set X₀)
    (p : ℕ) : saaFeasibleRegion X 𝒳 p ⊆ X := fun _ hx ↦
  (mem_saaFeasibleRegion_iff.mp hx).choose_spec.2.1

/-- Violated-scenario cardinality characterization of `saaFeasibleRegion X 𝒳 p`. -/
theorem mem_saaFeasibleRegion_iff_ncard_compl_le {X₀ S : Type*} [Fintype S] {X : Set X₀}
    {𝒳 : S → Set X₀} {p : ℕ} {x : X₀} :
    x ∈ saaFeasibleRegion X 𝒳 p ↔ x ∈ X ∧ Set.ncard {s : S | x ∉ 𝒳 s} ≤ p := by
  classical
  let G : Finset S := Finset.univ.filter (fun s ↦ x ∈ 𝒳 s)
  let B : Finset S := Finset.univ.filter (fun s ↦ x ∉ 𝒳 s)
  have hB_coe : (B : Set S) = {s : S | x ∉ 𝒳 s} := by ext s; simp [B]
  have hncard : Set.ncard {s : S | x ∉ 𝒳 s} = B.card := by rw [← hB_coe, Set.ncard_coe_finset]
  have hsum : G.card + B.card = Fintype.card S := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun s ↦ x ∈ 𝒳 s)
  rw [mem_saaFeasibleRegion_iff, hncard]
  constructor
  · rintro ⟨S', hS', hxX, hxS'⟩
    rw [mem_feasibleScenarioSubsets_iff] at hS'
    have hle := Finset.card_le_card (s := S') (t := G)
      fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxS' s hs⟩
    exact ⟨hxX, by omega⟩
  · rintro ⟨hxX, hB⟩
    exact ⟨G, mem_feasibleScenarioSubsets_iff.mpr (by omega), hxX,
      fun s hs ↦ (Finset.mem_filter.mp hs).2⟩

/-- Monotonicity of `saaFeasibleRegion` in the deterministic constraint set `X`. -/
theorem saaFeasibleRegion_mono_left {X₀ S : Type*} [Fintype S] {X₁ X₂ : Set X₀} (hX : X₁ ⊆ X₂)
    (𝒳 : S → Set X₀) (p : ℕ) : saaFeasibleRegion X₁ 𝒳 p ⊆ saaFeasibleRegion X₂ 𝒳 p := by
  intro x hx
  obtain ⟨S', hS', hx₁, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hx
  exact mem_saaFeasibleRegion_iff.mpr ⟨S', hS', hX hx₁, hxS'⟩

/-- Monotonicity of `saaFeasibleRegion` in the violation budget `p`. -/
theorem saaFeasibleRegion_mono_right {X₀ S : Type*} [Fintype S] (X : Set X₀) (𝒳 : S → Set X₀)
    {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) : saaFeasibleRegion X 𝒳 p₁ ⊆ saaFeasibleRegion X 𝒳 p₂ := by
  intro x hx
  obtain ⟨S', hS', hxX, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hx
  rw [mem_feasibleScenarioSubsets_iff] at hS'
  exact mem_saaFeasibleRegion_iff.mpr ⟨S', mem_feasibleScenarioSubsets_iff.mpr (by omega), hxX,
    hxS'⟩

/-- Compactness of `saaFeasibleRegion X 𝒳 p` when `X` is compact and each `𝒳 s` is closed. -/
theorem isCompact_saaFeasibleRegion {X₀ S : Type*} [TopologicalSpace X₀] [Fintype S]
    {X : Set X₀} (hX : IsCompact X) {𝒳 : S → Set X₀} (h𝒳 : ∀ s, IsClosed (𝒳 s)) (p : ℕ) :
    IsCompact (saaFeasibleRegion X 𝒳 p) := by
  rw [saaFeasibleRegion_def]
  exact (Set.toFinite (feasibleScenarioSubsets S p)).isCompact_biUnion fun S' _ ↦
    hX.inter_right (isClosed_biInter fun s _ ↦ h𝒳 s)

/-- Conjunctive normal form of `saaFeasibleRegion` over minimal scenario partial covers
(Xie and Ahmed 2018, Proposition 3). -/
theorem saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers {X₀ S : Type*} [Fintype S]
    (X : Set X₀) (𝒳 : S → Set X₀) {p : ℕ} (hp : p < Fintype.card S) :
    saaFeasibleRegion X 𝒳 p =
      ⋂ S'' ∈ minimalScenarioPartialCovers S p, ⋃ s ∈ S'', (X ∩ 𝒳 s) := by
  classical
  ext x
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro hx S'' hS''
    obtain ⟨S', hS', hxX, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hx
    obtain ⟨s, hs1, hs2⟩ := hS''.1 S' hS'
    exact ⟨s, hs2, hxX, hxS' s hs1⟩
  · intro hx
    obtain ⟨S''₀, hS''₀⟩ := minimalScenarioPartialCovers_nonempty hp
    obtain ⟨_, -, hxX, -⟩ := hx S''₀ hS''₀
    rw [mem_saaFeasibleRegion_iff_ncard_compl_le]
    refine ⟨hxX, ?_⟩
    let B : Finset S := Finset.univ.filter (fun s ↦ x ∉ 𝒳 s)
    have hB_coe : (B : Set S) = {s : S | x ∉ 𝒳 s} := by ext s; simp [B]
    rw [← hB_coe, Set.ncard_coe_finset]
    by_contra hgt
    obtain ⟨S'', hS''B, hcard⟩ := Finset.exists_subset_card_eq (by omega : p + 1 ≤ B.card)
    have hmem : S'' ∈ minimalScenarioPartialCovers S p := by
      rw [minimalScenarioPartialCovers_eq_card]; exact hcard
    obtain ⟨s, hsS'', -, hxs⟩ := hx S'' hmem
    exact (Finset.mem_filter.mp (hS''B hsS'')).2 hxs

end SAARegion

/-! ### 3. Scenario optimal values, quantiles, quantile cuts, and iterated closures -/

section QuantileClosureDefs

/-- Scenario optimal value `⨅ x ∈ A ∩ 𝒳 s, (α ⬝ᵥ x : EReal)` in `EReal` (`⊤` when empty). -/
noncomputable def scenarioOptVal {n S : Type*} [Fintype n] (𝒳 : S → Set (n → ℝ)) (α : n → ℝ)
    (A : Set (n → ℝ)) (s : S) : EReal :=
  ⨅ x ∈ A ∩ 𝒳 s, ((α ⬝ᵥ x : ℝ) : EReal)

theorem scenarioOptVal_def {n S : Type*} [Fintype n] (𝒳 : S → Set (n → ℝ)) (α : n → ℝ)
    (A : Set (n → ℝ)) (s : S) :
    scenarioOptVal 𝒳 α A s = ⨅ x ∈ A ∩ 𝒳 s, ((α ⬝ᵥ x : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem scenarioOptVal_empty {n S : Type*} [Fintype n] (𝒳 : S → Set (n → ℝ)) (α : n → ℝ)
    (s : S) : scenarioOptVal 𝒳 α ∅ s = ⊤ := by simp [scenarioOptVal_def]

/-- `scenarioOptVal 𝒳 α A s = ⊤` if and only if `A ∩ 𝒳 s = ∅`. -/
@[simp, grind =]
theorem scenarioOptVal_eq_top_iff {n S : Type*} [Fintype n] {𝒳 : S → Set (n → ℝ)} {α : n → ℝ}
    {A : Set (n → ℝ)} {s : S} :
    scenarioOptVal 𝒳 α A s = ⊤ ↔ A ∩ 𝒳 s = ∅ := by
  rw [scenarioOptVal_def]
  refine ⟨fun htop ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun hemp ↦ by simp [hemp]⟩
  have hle : (⨅ y ∈ A ∩ 𝒳 s, ((α ⬝ᵥ y : ℝ) : EReal)) ≤ ((α ⬝ᵥ x : ℝ) : EReal) := iInf₂_le x hx
  rw [htop] at hle
  exact not_le_of_gt (EReal.coe_lt_top (α ⬝ᵥ x)) hle

/-- Antitonicity of `scenarioOptVal` with respect to `A`. -/
theorem scenarioOptVal_anti {n S : Type*} [Fintype n] (𝒳 : S → Set (n → ℝ)) (α : n → ℝ)
    {A₁ A₂ : Set (n → ℝ)} (hA : A₁ ⊆ A₂) (s : S) :
    scenarioOptVal 𝒳 α A₂ s ≤ scenarioOptVal 𝒳 α A₁ s := by
  rw [scenarioOptVal_def, scenarioOptVal_def]
  exact biInf_mono (Set.inter_subset_inter_left (𝒳 s) hA)

/-- Attainment of `scenarioOptVal` on nonempty `A ∩ 𝒳 s` when `A` is compact and `𝒳 s` closed. -/
theorem exists_mem_eq_scenarioOptVal {n S : Type*} [Fintype n] {𝒳 : S → Set (n → ℝ)}
    (α : n → ℝ) {A : Set (n → ℝ)} (hA : IsCompact A) {s : S} (h𝒳 : IsClosed (𝒳 s))
    (hne : (A ∩ 𝒳 s).Nonempty) :
    ∃ x₀ ∈ A ∩ 𝒳 s, ((α ⬝ᵥ x₀ : ℝ) : EReal) = scenarioOptVal 𝒳 α A s := by
  have hcont : Continuous (fun x : n → ℝ ↦ α ⬝ᵥ x) :=
    Continuous.dotProduct continuous_const continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := (hA.inter_right h𝒳).exists_isMinOn hne hcont.continuousOn
  rw [scenarioOptVal_def]
  exact ⟨x₀, hx₀, le_antisymm (le_iInf₂ fun _ hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx))
    (iInf₂_le x₀ hx₀)⟩

/-- Bridge from `scenarioOptVal` to real `sInf` when `A` is compact and `𝒳 s` is closed. -/
theorem scenarioOptVal_eq_coe_sInf {n S : Type*} [Fintype n] {𝒳 : S → Set (n → ℝ)}
    (α : n → ℝ) {A : Set (n → ℝ)} (hA : IsCompact A) {s : S} (h𝒳 : IsClosed (𝒳 s))
    (hne : (A ∩ 𝒳 s).Nonempty) :
    scenarioOptVal 𝒳 α A s = ((sInf ((fun x ↦ α ⬝ᵥ x) '' (A ∩ 𝒳 s)) : ℝ) : EReal) := by
  have hK : IsCompact (A ∩ 𝒳 s) := hA.inter_right h𝒳
  have hcont : Continuous (fun x : n → ℝ ↦ α ⬝ᵥ x) :=
    Continuous.dotProduct continuous_const continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hsInf : sInf ((fun x ↦ α ⬝ᵥ x) '' (A ∩ 𝒳 s)) = α ⬝ᵥ x₀ := le_antisymm
    (csInf_le (hK.bddBelow_image hcont.continuousOn) ⟨x₀, hx₀, rfl⟩)
    (le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx))
  rw [hsInf, scenarioOptVal_def]
  exact le_antisymm (iInf₂_le x₀ hx₀) (le_iInf₂ fun _ hx ↦ EReal.coe_le_coe_iff.mpr (hmin hx))

/-- Scenario quantile value `⨅ S' ∈ feasibleScenarioSubsets S p, ⨆ s ∈ S', scenarioOptVal` in
`EReal`. -/
noncomputable def scenarioQuantile {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (α : n → ℝ) (A : Set (n → ℝ)) : EReal :=
  ⨅ S' ∈ feasibleScenarioSubsets S p, ⨆ s ∈ S', scenarioOptVal 𝒳 α A s

theorem scenarioQuantile_def {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (α : n → ℝ) (A : Set (n → ℝ)) :
    scenarioQuantile 𝒳 p α A =
      ⨅ S' ∈ feasibleScenarioSubsets S p, ⨆ s ∈ S', scenarioOptVal 𝒳 α A s := by rfl

/-- Antitonicity of `scenarioQuantile` with respect to `A`. -/
theorem scenarioQuantile_anti_set {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (α : n → ℝ) {A₁ A₂ : Set (n → ℝ)} (hA : A₁ ⊆ A₂) :
    scenarioQuantile 𝒳 p α A₂ ≤ scenarioQuantile 𝒳 p α A₁ := by
  rw [scenarioQuantile_def, scenarioQuantile_def]
  exact iInf₂_mono fun _ _ ↦ iSup₂_mono fun s _ ↦ scenarioOptVal_anti 𝒳 α hA s

/-- Antitonicity of `scenarioQuantile` with respect to the violation budget `p`. -/
theorem scenarioQuantile_anti_param {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) (α : n → ℝ) (A : Set (n → ℝ)) :
    scenarioQuantile 𝒳 p₂ α A ≤ scenarioQuantile 𝒳 p₁ α A := by
  rw [scenarioQuantile_def, scenarioQuantile_def]
  refine biInf_mono fun S' hS' ↦ ?_
  rw [mem_feasibleScenarioSubsets_iff] at hS' ⊢
  omega

/-- Finite minimax duality between feasible scenario subsets and minimal partial covers. -/
theorem scenarioQuantile_eq_iSup_minimalScenarioPartialCovers {n S : Type*} [Fintype n]
    [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ) (α : n → ℝ) (A : Set (n → ℝ)) :
    scenarioQuantile 𝒳 p α A =
      ⨆ S'' ∈ minimalScenarioPartialCovers S p, ⨅ s ∈ S'', scenarioOptVal 𝒳 α A s := by
  classical
  let v : S → EReal := scenarioOptVal 𝒳 α A
  let rhs : EReal := ⨆ S'' ∈ minimalScenarioPartialCovers S p, ⨅ s ∈ S'', v s
  rw [scenarioQuantile_def]
  change (⨅ S' ∈ feasibleScenarioSubsets S p, ⨆ s ∈ S', v s) = rhs
  refine le_antisymm ?_ ?_
  · let G : Finset S := Finset.univ.filter (fun s ↦ v s ≤ rhs)
    let B : Finset S := Finset.univ.filter (fun s ↦ ¬ v s ≤ rhs)
    have hsum : G.card + B.card = Fintype.card S := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not (fun s ↦ v s ≤ rhs)
    have hB_le : B.card ≤ p := by
      by_contra hgt
      obtain ⟨S'', hS''B, hcard⟩ := Finset.exists_subset_card_eq (by omega : p + 1 ≤ B.card)
      obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image S'' v (Finset.card_pos.mp (by omega))
      have hmem : S'' ∈ minimalScenarioPartialCovers S p := by
        rw [minimalScenarioPartialCovers_eq_card]; exact hcard
      have hv : v s₀ ≤ rhs := (le_iInf₂ fun s hs ↦ hmin s hs).trans
        (le_iSup₂ (f := fun T _ ↦ ⨅ s ∈ T, v s) S'' hmem)
      exact (Finset.mem_filter.mp (hS''B hs₀)).2 hv
    have hG_card : Fintype.card S - p ≤ G.card := by omega
    refine (iInf₂_le G (mem_feasibleScenarioSubsets_iff.mpr hG_card)).trans ?_
    exact iSup₂_le fun s hs ↦ (Finset.mem_filter.mp hs).2
  · refine iSup₂_le fun S'' hS'' ↦ le_iInf₂ fun S' hS' ↦ ?_
    obtain ⟨s₀, hs1, hs2⟩ := hS''.1 S' hS'
    exact (iInf₂_le s₀ hs2).trans (le_iSup₂ (f := fun s _ ↦ v s) s₀ hs1)

/-- Half-space quantile cut `{x | scenarioQuantile 𝒳 p α A ≤ α ⬝ᵥ x}` in direction `α`. -/
def quantileCutSet {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ)
    (α : n → ℝ) (A : Set (n → ℝ)) : Set (n → ℝ) :=
  {x : n → ℝ | scenarioQuantile 𝒳 p α A ≤ ((α ⬝ᵥ x : ℝ) : EReal)}

theorem quantileCutSet_def {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ)
    (α : n → ℝ) (A : Set (n → ℝ)) :
    quantileCutSet 𝒳 p α A =
      {x : n → ℝ | scenarioQuantile 𝒳 p α A ≤ ((α ⬝ᵥ x : ℝ) : EReal)} := by rfl

@[simp, grind =]
theorem mem_quantileCutSet_iff {n S : Type*} [Fintype n] [Fintype S] {𝒳 : S → Set (n → ℝ)}
    {p : ℕ} {α : n → ℝ} {A : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ quantileCutSet 𝒳 p α A ↔ scenarioQuantile 𝒳 p α A ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by rfl

private lemma convex_ereal_dotProduct_ge {n : Type*} [Fintype n] (c : EReal) (α : n → ℝ) :
    Convex ℝ {x : n → ℝ | c ≤ ((α ⬝ᵥ x : ℝ) : EReal)} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  let m : ℝ := min (α ⬝ᵥ x) (α ⬝ᵥ y)
  have hcm : c ≤ ((m : ℝ) : EReal) := by
    rcases min_choice (α ⬝ᵥ x) (α ⬝ᵥ y) with hm | hm <;> simpa [m, hm]
  have hlin : m ≤ α ⬝ᵥ (a • x + b • y) := by
    calc
      m = a * m + b * m := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (α ⬝ᵥ x) + b * (α ⬝ᵥ y) := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = α ⬝ᵥ (a • x + b • y) := by simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact hcm.trans (EReal.coe_le_coe_iff.mpr hlin)

/-- Every quantile cut set is convex. -/
theorem convex_quantileCutSet {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (α : n → ℝ) (A : Set (n → ℝ)) : Convex ℝ (quantileCutSet 𝒳 p α A) := by
  rw [quantileCutSet_def]
  exact convex_ereal_dotProduct_ge (scenarioQuantile 𝒳 p α A) α

/-- Every quantile cut set is closed. -/
theorem isClosed_quantileCutSet {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (α : n → ℝ) (A : Set (n → ℝ)) : IsClosed (quantileCutSet 𝒳 p α A) := by
  rw [quantileCutSet_def]
  exact isClosed_Ici.preimage
    (continuous_coe_real_ereal.comp (Continuous.dotProduct continuous_const continuous_id))

/-- Monotonicity of `quantileCutSet` in `A`. -/
theorem quantileCutSet_mono {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ)
    (α : n → ℝ) {A₁ A₂ : Set (n → ℝ)} (hA : A₁ ⊆ A₂) :
    quantileCutSet 𝒳 p α A₁ ⊆ quantileCutSet 𝒳 p α A₂ := fun _ hx ↦
  mem_quantileCutSet_iff.mpr ((scenarioQuantile_anti_set 𝒳 p α hA).trans
    (mem_quantileCutSet_iff.mp hx))

/-- Elementary quantile closure `⋂ α, quantileCutSet 𝒳 p α A` over all cut directions `α`. -/
def quantileClosureStep {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ)
    (A : Set (n → ℝ)) : Set (n → ℝ) :=
  ⋂ α : n → ℝ, quantileCutSet 𝒳 p α A

theorem quantileClosureStep_def {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (A : Set (n → ℝ)) :
    quantileClosureStep 𝒳 p A = ⋂ α : n → ℝ, quantileCutSet 𝒳 p α A := by rfl

@[simp, grind =]
theorem mem_quantileClosureStep_iff {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} {A : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ quantileClosureStep 𝒳 p A ↔
      ∀ α : n → ℝ, scenarioQuantile 𝒳 p α A ≤ ((α ⬝ᵥ x : ℝ) : EReal) := by
  simp [quantileClosureStep_def]

/-- `quantileClosureStep 𝒳 p A` is always convex. -/
theorem convex_quantileClosureStep {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) (A : Set (n → ℝ)) : Convex ℝ (quantileClosureStep 𝒳 p A) := by
  rw [quantileClosureStep_def]
  exact convex_iInter fun α ↦ convex_quantileCutSet 𝒳 p α A

/-- `quantileClosureStep 𝒳 p A` is always closed. -/
theorem isClosed_quantileClosureStep {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (A : Set (n → ℝ)) :
    IsClosed (quantileClosureStep 𝒳 p A) := by
  rw [quantileClosureStep_def]
  exact isClosed_iInter fun α ↦ isClosed_quantileCutSet 𝒳 p α A

/-- Monotonicity of `quantileClosureStep` in `A`. -/
theorem quantileClosureStep_mono {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) {A₁ A₂ : Set (n → ℝ)} (hA : A₁ ⊆ A₂) :
    quantileClosureStep 𝒳 p A₁ ⊆ quantileClosureStep 𝒳 p A₂ := by
  rw [quantileClosureStep_def, quantileClosureStep_def]
  exact Set.iInter_mono fun α ↦ quantileCutSet_mono 𝒳 p α hA

/-- Every point of `saaFeasibleRegion A 𝒳 p` belongs to `quantileClosureStep 𝒳 p A`. -/
theorem saaFeasibleRegion_subset_quantileClosureStep {n S : Type*} [Fintype n] [Fintype S]
    (A : Set (n → ℝ)) (𝒳 : S → Set (n → ℝ)) (p : ℕ) :
    saaFeasibleRegion A 𝒳 p ⊆ quantileClosureStep 𝒳 p A := by
  intro x hx
  obtain ⟨S', hS', hxA, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hx
  refine mem_quantileClosureStep_iff.mpr fun α ↦ ?_
  rw [scenarioQuantile_def]
  refine (iInf₂_le S' hS').trans (iSup₂_le fun s hs ↦ ?_)
  rw [scenarioOptVal_def]
  exact iInf₂_le x ⟨hxA, hxS' s hs⟩

/-- Iterated quantile closure `X^r` defined recursively from `X^0 = X`. -/
def iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ))
    (p : ℕ) : ℕ → Set (n → ℝ) → Set (n → ℝ)
  | 0, X => X
  | r + 1, X => quantileClosureStep 𝒳 p (iteratedQuantileClosure 𝒳 p r X)

@[simp, grind =]
theorem iteratedQuantileClosure_zero {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (X : Set (n → ℝ)) :
    iteratedQuantileClosure 𝒳 p 0 X = X := by rfl

theorem iteratedQuantileClosure_one {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (X : Set (n → ℝ)) :
    iteratedQuantileClosure 𝒳 p 1 X = quantileClosureStep 𝒳 p X := by rfl

@[simp, grind =]
theorem iteratedQuantileClosure_succ {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (r : ℕ) (X : Set (n → ℝ)) :
    iteratedQuantileClosure 𝒳 p (r + 1) X =
      quantileClosureStep 𝒳 p (iteratedQuantileClosure 𝒳 p r X) := by rfl

end QuantileClosureDefs

/-! ### 4. Conjunctive convex-hull representation (Xie–Ahmed Theorem 1) -/

section ConjunctiveConvexHull

private lemma strongDual_eq_dotProduct {n : Type*} [Fintype n] (f : StrongDual ℝ (n → ℝ)) :
    ∃ α : n → ℝ, ∀ x : n → ℝ, f x = α ⬝ᵥ x := by
  classical
  refine ⟨fun i ↦ f (Pi.single i 1), fun x ↦ ?_⟩
  have hx : x = ∑ i : n, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, dotProduct, mul_comm]

/-- Conjunctive convex-hull representation of `quantileClosureStep 𝒳 p A`
(Xie and Ahmed 2018, Theorem 1). -/
theorem quantileClosureStep_eq_iInter_convexHull {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} (p : ℕ) {A : Set (n → ℝ)} (hA : IsCompact A)
    (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    quantileClosureStep 𝒳 p A =
      ⋂ S'' ∈ minimalScenarioPartialCovers S p, convexHull ℝ (⋃ s ∈ S'', (A ∩ 𝒳 s)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_quantileClosureStep_iff] at hx
    simp only [Set.mem_iInter]
    intro S'' hS''
    by_contra hx_not
    have hU_comp : IsCompact (⋃ s ∈ S'', (A ∩ 𝒳 s)) :=
      S''.finite_toSet.isCompact_biUnion fun s _ ↦ hA.inter_right (h𝒳 s)
    obtain ⟨f, u, hfx, hub⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      hU_comp.convexHull.isClosed hx_not
    obtain ⟨α, hα⟩ := strongDual_eq_dotProduct f
    have hu_le_inf : ((u : ℝ) : EReal) ≤ ⨅ s ∈ S'', scenarioOptVal 𝒳 α A s := by
      refine le_iInf₂ fun s hs ↦ ?_
      rw [scenarioOptVal_def]
      refine le_iInf₂ fun y hy ↦ ?_
      have huy : u < α ⬝ᵥ y := by
        simpa [hα y] using hub y (subset_convexHull ℝ _ (Set.mem_biUnion hs hy))
      exact EReal.coe_le_coe_iff.mpr huy.le
    have hinf_le_q : (⨅ s ∈ S'', scenarioOptVal 𝒳 α A s) ≤ scenarioQuantile 𝒳 p α A := by
      rw [scenarioQuantile_eq_iSup_minimalScenarioPartialCovers]
      exact le_iSup₂ (f := fun T _ ↦ ⨅ s ∈ T, scenarioOptVal 𝒳 α A s) S'' hS''
    have hu_le_ax : u ≤ α ⬝ᵥ x :=
      EReal.coe_le_coe_iff.mp ((hu_le_inf.trans hinf_le_q).trans (hx α))
    linarith [hα x]
  · intro x hx
    rw [mem_quantileClosureStep_iff]
    intro α
    rw [scenarioQuantile_eq_iSup_minimalScenarioPartialCovers]
    refine iSup₂_le fun S'' hS'' ↦ ?_
    have hxC : x ∈ convexHull ℝ (⋃ s ∈ S'', (A ∩ 𝒳 s)) := Set.mem_iInter₂.mp hx S'' hS''
    let c : EReal := ⨅ s ∈ S'', scenarioOptVal 𝒳 α A s
    have hsub : (⋃ s ∈ S'', (A ∩ 𝒳 s)) ⊆ {y : n → ℝ | c ≤ ((α ⬝ᵥ y : ℝ) : EReal)} := by
      rintro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨s, hs, hyA⟩ := hy
      have h1 : c ≤ scenarioOptVal 𝒳 α A s := iInf₂_le s hs
      have h2 : scenarioOptVal 𝒳 α A s ≤ ((α ⬝ᵥ y : ℝ) : EReal) := by
        rw [scenarioOptVal_def]; exact iInf₂_le y hyA
      exact h1.trans h2
    exact convexHull_min hsub (convex_ereal_dotProduct_ge c α) hxC

/-- When `p < Fintype.card S`, `quantileClosureStep 𝒳 p A ⊆ convexHull ℝ A`. -/
theorem quantileClosureStep_subset_convexHull {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {A : Set (n → ℝ)}
    (hA : IsCompact A) (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    quantileClosureStep 𝒳 p A ⊆ convexHull ℝ A := by
  obtain ⟨S''₀, hS''₀⟩ := minimalScenarioPartialCovers_nonempty hp
  rw [quantileClosureStep_eq_iInter_convexHull p hA h𝒳]
  exact (Set.iInter₂_subset S''₀ hS''₀).trans
    (convexHull_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left))

/-- When `p < Fintype.card S` and `A` is compact and convex, `quantileClosureStep 𝒳 p A ⊆ A`. -/
theorem quantileClosureStep_subset_of_convex {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {A : Set (n → ℝ)}
    (hA : IsCompact A) (hA_conv : Convex ℝ A) (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    quantileClosureStep 𝒳 p A ⊆ A := by
  simpa [hA_conv.convexHull_eq] using quantileClosureStep_subset_convexHull hp hA h𝒳

/-- Compactness of `quantileClosureStep 𝒳 p A` when `p < Fintype.card S` and `A` is compact. -/
theorem isCompact_quantileClosureStep {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {A : Set (n → ℝ)}
    (hA : IsCompact A) (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    IsCompact (quantileClosureStep 𝒳 p A) :=
  hA.convexHull.of_isClosed_subset (isClosed_quantileClosureStep 𝒳 p A)
    (quantileClosureStep_subset_convexHull hp hA h𝒳)

/-- Compactness of every iterate `iteratedQuantileClosure 𝒳 p r X`. -/
theorem isCompact_iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX : IsCompact X) (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    ∀ r : ℕ, IsCompact (iteratedQuantileClosure 𝒳 p r X)
  | 0 => hX
  | r + 1 => isCompact_quantileClosureStep hp (isCompact_iteratedQuantileClosure hp hX h𝒳 r) h𝒳

/-- Conjunctive convex-hull representation for `iteratedQuantileClosure 𝒳 p (r + 1) X`. -/
theorem iteratedQuantileClosure_succ_eq_iInter_convexHull {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX : IsCompact X) (h𝒳 : ∀ s, IsClosed (𝒳 s)) (r : ℕ) :
    iteratedQuantileClosure 𝒳 p (r + 1) X =
      ⋂ S'' ∈ minimalScenarioPartialCovers S p,
        convexHull ℝ (⋃ s ∈ S'', (iteratedQuantileClosure 𝒳 p r X ∩ 𝒳 s)) := by
  rw [iteratedQuantileClosure_succ]
  exact quantileClosureStep_eq_iInter_convexHull p
    (isCompact_iteratedQuantileClosure hp hX h𝒳 r) h𝒳

/-- Every positive round `iteratedQuantileClosure 𝒳 p (r + 1) X` is convex. -/
theorem convex_iteratedQuantileClosure_succ {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (r : ℕ) (X : Set (n → ℝ)) :
    Convex ℝ (iteratedQuantileClosure 𝒳 p (r + 1) X) := by
  rw [iteratedQuantileClosure_succ]
  exact convex_quantileClosureStep 𝒳 p (iteratedQuantileClosure 𝒳 p r X)

/-- When `X` is convex, `iteratedQuantileClosure 𝒳 p r X` is convex for all `r : ℕ`. -/
theorem convex_iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) {X : Set (n → ℝ)} (hX : Convex ℝ X) :
    ∀ r : ℕ, Convex ℝ (iteratedQuantileClosure 𝒳 p r X)
  | 0 => by simpa using hX
  | r + 1 => convex_iteratedQuantileClosure_succ 𝒳 p r X

/-- Decreasing property `X^{r+1} ⊆ X^r` for all positive rounds `r ≥ 1`. -/
theorem iteratedQuantileClosure_antitone_succ {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX : IsCompact X) (h𝒳 : ∀ s, IsClosed (𝒳 s)) {r : ℕ} (hr : 1 ≤ r) :
    iteratedQuantileClosure 𝒳 p (r + 1) X ⊆ iteratedQuantileClosure 𝒳 p r X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [iteratedQuantileClosure_succ]
  exact quantileClosureStep_subset_of_convex hp
    (isCompact_iteratedQuantileClosure hp hX h𝒳 (k + 1))
    (convex_iteratedQuantileClosure_succ 𝒳 p k X) h𝒳

/-- Full antitonicity of `r ↦ iteratedQuantileClosure 𝒳 p r X` when `X` is compact and convex. -/
theorem antitone_iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (h𝒳 : ∀ s, IsClosed (𝒳 s)) :
    Antitone (fun r : ℕ ↦ iteratedQuantileClosure 𝒳 p r X) :=
  antitone_nat_of_succ_le fun r ↦ by
    rw [iteratedQuantileClosure_succ]
    exact quantileClosureStep_subset_of_convex hp
      (isCompact_iteratedQuantileClosure hp hX_comp h𝒳 r)
      (convex_iteratedQuantileClosure 𝒳 p hX_conv r) h𝒳

/-- Every iterate `iteratedQuantileClosure 𝒳 p r X` contains `saaFeasibleRegion X 𝒳 p`. -/
theorem saaFeasibleRegion_subset_iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S]
    (𝒳 : S → Set (n → ℝ)) (p : ℕ) (r : ℕ) (X : Set (n → ℝ)) :
    saaFeasibleRegion X 𝒳 p ⊆ iteratedQuantileClosure 𝒳 p r X := by
  induction r with
  | zero => simpa using saaFeasibleRegion_subset X 𝒳 p
  | succ r ih =>
    intro x hx
    obtain ⟨S', hS', hxX, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hx
    rw [iteratedQuantileClosure_succ]
    exact saaFeasibleRegion_subset_quantileClosureStep _ 𝒳 p
      (mem_saaFeasibleRegion_iff.mpr
        ⟨S', hS', ih (mem_saaFeasibleRegion_iff.mpr ⟨S', hS', hxX, hxS'⟩), hxS'⟩)

/-- Every positive iterate `X^{r+1}` contains `convexHull ℝ (saaFeasibleRegion X 𝒳 p)`. -/
theorem convexHull_saaFeasibleRegion_subset_iteratedQuantileClosure_succ {n S : Type*}
    [Fintype n] [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ) (r : ℕ) (X : Set (n → ℝ)) :
    convexHull ℝ (saaFeasibleRegion X 𝒳 p) ⊆ iteratedQuantileClosure 𝒳 p (r + 1) X :=
  convexHull_min (saaFeasibleRegion_subset_iteratedQuantileClosure 𝒳 p (r + 1) X)
    (convex_iteratedQuantileClosure_succ 𝒳 p r X)

/-- When `X` is convex, `convexHull ℝ (saaFeasibleRegion X 𝒳 p) ⊆ X^r` for all `r : ℕ`. -/
theorem convexHull_saaFeasibleRegion_subset_iteratedQuantileClosure {n S : Type*} [Fintype n]
    [Fintype S] (𝒳 : S → Set (n → ℝ)) (p : ℕ) {X : Set (n → ℝ)} (hX : Convex ℝ X) (r : ℕ) :
    convexHull ℝ (saaFeasibleRegion X 𝒳 p) ⊆ iteratedQuantileClosure 𝒳 p r X :=
  convexHull_min (saaFeasibleRegion_subset_iteratedQuantileClosure 𝒳 p r X)
    (convex_iteratedQuantileClosure 𝒳 p hX r)

end ConjunctiveConvexHull

/-! ### 5. Exact limit and Hausdorff convergence (Xie–Ahmed Theorem 2) -/

section HausdorffConvergence

/-- Fixed-point convex-hull inclusion for `X∞ = ⋂ r, iteratedQuantileClosure 𝒳 p r X`. -/
theorem iInter_iteratedQuantileClosure_subset_convexHull {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (h𝒳_cl : ∀ s, IsClosed (𝒳 s))
    {S'' : Finset S} (hS'' : S'' ∈ minimalScenarioPartialCovers S p) :
    (⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X) ⊆
      convexHull ℝ (⋃ s ∈ S'', ((⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X) ∩ 𝒳 s)) := by
  let Xr : ℕ → Set (n → ℝ) := fun r ↦ iteratedQuantileClosure 𝒳 p r X
  let Xinf : Set (n → ℝ) := ⋂ r : ℕ, Xr r
  have hanti : Antitone Xr := antitone_iteratedQuantileClosure hp hX_comp hX_conv h𝒳_cl
  have hXinf_comp : IsCompact Xinf := hX_comp.of_isClosed_subset
    (isClosed_iInter fun r ↦ (isCompact_iteratedQuantileClosure hp hX_comp h𝒳_cl r).isClosed)
    ((Set.iInter_subset Xr 0).trans (by simp [Xr]))
  intro x hx
  by_contra hx_not
  have hU_comp : IsCompact (⋃ s ∈ S'', (Xinf ∩ 𝒳 s)) :=
    S''.finite_toSet.isCompact_biUnion fun s _ ↦ hXinf_comp.inter_right (h𝒳_cl s)
  obtain ⟨f, u, hfx, hub⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hU_comp.convexHull.isClosed hx_not
  have hex_empty : ∀ s ∈ S'', ∃ r : ℕ, Xr r ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u}) = ∅ := by
    intro s hs
    by_contra! hne
    have hstep : ∀ r : ℕ, Xr (r + 1) ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u}) ⊆
        Xr r ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u}) :=
      fun r ↦ Set.inter_subset_inter_left _ (hanti (Nat.le_succ r))
    have hcl : ∀ r : ℕ, IsClosed (Xr r ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u})) := fun r ↦
      (isCompact_iteratedQuantileClosure hp hX_comp h𝒳_cl r).isClosed.inter
        ((h𝒳_cl s).inter (isClosed_le f.continuous continuous_const))
    have hcomp0 : IsCompact (Xr 0 ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u})) := by
      simpa [Xr] using
        hX_comp.inter_right ((h𝒳_cl s).inter (isClosed_le f.continuous continuous_const))
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun r ↦ Xr r ∩ (𝒳 s ∩ {y : n → ℝ | f y ≤ u})) hstep hne hcomp0 hcl
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
    have hy_inf : y ∈ Xinf := Set.mem_iInter.mpr fun r ↦ (hy r).1
    linarith [hub y (subset_convexHull ℝ _ (Set.mem_biUnion hs ⟨hy_inf, (hy 0).2.1⟩)),
      (hy 0).2.2]
  choose r_of hr_of using hex_empty
  let R : ℕ := S''.attach.sup fun s ↦ r_of s.val s.property
  have hxR1 : x ∈ iteratedQuantileClosure 𝒳 p (R + 1) X := Set.mem_iInter.mp hx (R + 1)
  rw [iteratedQuantileClosure_succ_eq_iInter_convexHull hp hX_comp h𝒳_cl R] at hxR1
  have hxC : x ∈ convexHull ℝ (⋃ s ∈ S'', (Xr R ∩ 𝒳 s)) := Set.mem_iInter₂.mp hxR1 S'' hS''
  have hsub : (⋃ s ∈ S'', (Xr R ∩ 𝒳 s)) ⊆ {y : n → ℝ | u ≤ f y} := by
    rintro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨s, hs, hyR, hys⟩ := hy
    have hleR : r_of s hs ≤ R := Finset.le_sup (f := fun t : {t // t ∈ S''} ↦ r_of t.val t.property)
      (Finset.mem_attach S'' ⟨s, hs⟩)
    simp only [Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    have hmem : y ∈ Xr (r_of s hs) ∩ (𝒳 s ∩ {z : n → ℝ | f z ≤ u}) :=
      ⟨hanti hleR hyR, hys, hlt.le⟩
    rw [hr_of s hs] at hmem
    exact hmem
  have hconv_half : Convex ℝ {y : n → ℝ | u ≤ f y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hy₁ hy₂ ⊢
    calc
      u = a * u + b * u := by rw [← add_mul, hab, one_mul]
      _ ≤ a * f y₁ + b * f y₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
  have hux : u ≤ f x := convexHull_min hsub hconv_half hxC
  linarith

/-- Every extreme point of `⋂ r, iteratedQuantileClosure 𝒳 p r X` lies in
`saaFeasibleRegion X 𝒳 p`. -/
theorem extremePoints_iInter_iteratedQuantileClosure_subset {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (h𝒳_cl : ∀ s, IsClosed (𝒳 s)) :
    (⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X).extremePoints ℝ ⊆ saaFeasibleRegion X 𝒳 p := by
  let Xinf : Set (n → ℝ) := ⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X
  have hXinf_conv : Convex ℝ Xinf :=
    convex_iInter fun r ↦ convex_iteratedQuantileClosure 𝒳 p hX_conv r
  intro e he
  rw [saaFeasibleRegion_eq_iInter_minimalScenarioPartialCovers X 𝒳 hp]
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
  intro S'' hS''
  have he_inf : e ∈ Xinf := extremePoints_subset he
  have he_X : e ∈ X := by simpa using Set.mem_iInter.mp he_inf 0
  have he_conv : e ∈ convexHull ℝ (⋃ s ∈ S'', (Xinf ∩ 𝒳 s)) :=
    iInter_iteratedQuantileClosure_subset_convexHull hp hX_comp hX_conv h𝒳_cl hS'' he_inf
  have he_not_sdiff : e ∉ convexHull ℝ (Xinf \ {e}) :=
    (hXinf_conv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he).2
  by_contra! hnot
  refine he_not_sdiff (convexHull_mono (fun y hy ↦ ?_) he_conv)
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨s, hs, hy_inf, hys⟩ := hy
  exact ⟨hy_inf, fun hye ↦ by subst hye; exact hnot s hs he_X hys⟩

/-- Exact limit of iterated quantile closures (Xie and Ahmed 2018, Theorem 2). -/
theorem iInter_iteratedQuantileClosure_eq_convexHull {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (h𝒳_cl : ∀ s, IsClosed (𝒳 s)) :
    (⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X) = convexHull ℝ (saaFeasibleRegion X 𝒳 p) := by
  have hXinf_comp : IsCompact (⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X) :=
    hX_comp.of_isClosed_subset
      (isClosed_iInter fun r ↦ (isCompact_iteratedQuantileClosure hp hX_comp h𝒳_cl r).isClosed)
      ((Set.iInter_subset _ 0).trans (by simp))
  have hXinf_conv : Convex ℝ (⋂ r : ℕ, iteratedQuantileClosure 𝒳 p r X) :=
    convex_iInter fun r ↦ convex_iteratedQuantileClosure 𝒳 p hX_conv r
  refine Set.Subset.antisymm ?_ ?_
  · rw [← closure_convexHull_extremePoints hXinf_comp hXinf_conv]
    exact closure_minimal
      (convexHull_mono
        (extremePoints_iInter_iteratedQuantileClosure_subset hp hX_comp hX_conv h𝒳_cl))
      (isCompact_saaFeasibleRegion hX_comp h𝒳_cl p).convexHull.isClosed
  · exact Set.subset_iInter fun r ↦
      convexHull_saaFeasibleRegion_subset_iteratedQuantileClosure 𝒳 p hX_conv r

/-- Hausdorff convergence of iterated quantile closures to
`convexHull ℝ (saaFeasibleRegion X 𝒳 p)` (Xie and Ahmed 2018, Theorem 2). -/
theorem tendsto_hausdorffDist_iteratedQuantileClosure {n S : Type*} [Fintype n] [Fintype S]
    {𝒳 : S → Set (n → ℝ)} {p : ℕ} (hp : p < Fintype.card S) {X : Set (n → ℝ)}
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (h𝒳_cl : ∀ s, IsClosed (𝒳 s)) :
    Filter.Tendsto
      (fun r : ℕ ↦
        Metric.hausdorffDist (iteratedQuantileClosure 𝒳 p r X)
          (convexHull ℝ (saaFeasibleRegion X 𝒳 p)))
      Filter.atTop (nhds 0) := by
  let Xr : ℕ → Set (n → ℝ) := fun r ↦ iteratedQuantileClosure 𝒳 p r X
  have hanti : Antitone Xr := antitone_iteratedQuantileClosure hp hX_comp hX_conv h𝒳_cl
  have hcomp : ∀ r : ℕ, IsCompact (Xr r) := isCompact_iteratedQuantileClosure hp hX_comp h𝒳_cl
  have hiInter := iInter_iteratedQuantileClosure_eq_convexHull hp hX_comp hX_conv h𝒳_cl
  rcases (saaFeasibleRegion X 𝒳 p).eq_empty_or_nonempty with hemp | hne
  · have hconv_emp : convexHull ℝ (saaFeasibleRegion X 𝒳 p) = ∅ := by simp [hemp]
    have hiInter_emp : (⋂ r : ℕ, Xr r) = ∅ := by simpa [Xr, hconv_emp] using hiInter
    have hex_emp : ∃ R : ℕ, Xr R = ∅ := by
      by_contra! hall_ne
      obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        Xr (fun r ↦ hanti (Nat.le_succ r)) hall_ne (hcomp 0) (fun r ↦ (hcomp r).isClosed)
      rwa [hiInter_emp] at hy
    obtain ⟨R, hR⟩ := hex_emp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop R] with r hr
    simp [Xr, Set.eq_empty_of_subset (hanti hr) hR, hconv_emp]
  · let K : ℕ → TopologicalSpace.NonemptyCompacts (n → ℝ) := fun r ↦
      ⟨⟨Xr r, hcomp r⟩, hne.mono (saaFeasibleRegion_subset_iteratedQuantileClosure 𝒳 p r X)⟩
    have htend := Dynamics.tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter K
      fun r ↦ hanti (Nat.le_succ r)
    simpa [K, Xr, hiInter] using htend

end HausdorffConvergence

/-! ### 6. Two-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: nonempty non-convex SAA feasible region, strict first-round
cut separation of `(1, 1)`, and Hausdorff convergence to
`convexHull ℝ (saaFeasibleRegion X 𝒳 1)`. -/
theorem exists_fin2_nonconvex_saa_quantileClosure_convergence :
    ∃ (X : Set (Fin 2 → ℝ)) (𝒳 : Fin 2 → Set (Fin 2 → ℝ)),
      IsCompact X ∧ Convex ℝ X ∧ (∀ s, IsClosed (𝒳 s)) ∧ (∀ s, Convex ℝ (𝒳 s)) ∧
      (saaFeasibleRegion X 𝒳 1).Nonempty ∧ ¬ Convex ℝ (saaFeasibleRegion X 𝒳 1) ∧
      iteratedQuantileClosure 𝒳 1 1 X ⊂ X ∧
      (⋂ r : ℕ, iteratedQuantileClosure 𝒳 1 r X) = convexHull ℝ (saaFeasibleRegion X 𝒳 1) ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          Metric.hausdorffDist (iteratedQuantileClosure 𝒳 1 r X)
            (convexHull ℝ (saaFeasibleRegion X 𝒳 1)))
        Filter.atTop (nhds 0) := by
  let X : Set (Fin 2 → ℝ) := Set.Icc 0 1
  let 𝒳 : Fin 2 → Set (Fin 2 → ℝ) :=
    fun s ↦ if s = 0 then {x | x 1 ≤ 1 / 3} else {x | x 0 ≤ 1 / 3}
  have hX_comp : IsCompact X := isCompact_Icc
  have hX_conv : Convex ℝ X := convex_Icc 0 1
  have h𝒳_cl : ∀ s : Fin 2, IsClosed (𝒳 s) := fun s ↦ by
    by_cases hs : s = 0 <;> simp only [𝒳, hs, ↓reduceIte]
    · exact isClosed_le (continuous_apply 1) continuous_const
    · exact isClosed_le (continuous_apply 0) continuous_const
  have h𝒳_conv : ∀ s : Fin 2, Convex ℝ (𝒳 s) := fun s x hx y hy a b ha hb hab ↦ by
    by_cases hs : s = 0 <;>
      simp only [𝒳, hs, ↓reduceIte, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢ <;> nlinarith
  have hp : (1 : ℕ) < Fintype.card (Fin 2) := by decide
  have he1 : (![1, 0] : Fin 2 → ℝ) ∈ saaFeasibleRegion X 𝒳 1 := by
    rw [mem_saaFeasibleRegion_iff]
    refine ⟨{0}, by simp, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun s hs ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · rw [Finset.mem_singleton] at hs; subst hs; norm_num [𝒳]
  have he2 : (![0, 1] : Fin 2 → ℝ) ∈ saaFeasibleRegion X 𝒳 1 := by
    rw [mem_saaFeasibleRegion_iff]
    refine ⟨{1}, by simp, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun s hs ↦ ?_⟩
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num
    · rw [Finset.mem_singleton] at hs; subst hs; norm_num [𝒳]
  have hnot_conv : ¬ Convex ℝ (saaFeasibleRegion X 𝒳 1) := fun hconv ↦ by
    have hmid := hconv he1 he2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨S', hS', -, hxS'⟩ := mem_saaFeasibleRegion_iff.mp hmid
    rw [mem_feasibleScenarioSubsets_iff] at hS'
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by simpa using hS')
    have hxs := hxS' s hs
    by_cases hs0 : s = 0 <;> norm_num [𝒳, hs0] at hxs
  have hssub : iteratedQuantileClosure 𝒳 1 1 X ⊂ X := by
    rw [iteratedQuantileClosure_one]
    refine lt_of_le_of_ne (quantileClosureStep_subset_of_convex hp hX_comp hX_conv h𝒳_cl)
      fun heq ↦ ?_
    have hone_cl : (1 : Fin 2 → ℝ) ∈ quantileClosureStep 𝒳 1 X := by
      rw [heq]; exact ⟨zero_le_one, le_rfl⟩
    rw [quantileClosureStep_eq_iInter_convexHull 1 hX_comp h𝒳_cl] at hone_cl
    have huniv : (Finset.univ : Finset (Fin 2)) ∈ minimalScenarioPartialCovers (Fin 2) 1 := by
      rw [minimalScenarioPartialCovers_eq_card]; decide
    have hone_hull := Set.mem_iInter₂.mp hone_cl Finset.univ huniv
    have hsub_half : (⋃ s ∈ (Finset.univ : Finset (Fin 2)), (X ∩ 𝒳 s)) ⊆
        {y : Fin 2 → ℝ | y 0 + y 1 ≤ 4 / 3} := by
      rintro y hy
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hy
      obtain ⟨s, -, ⟨_, hy1⟩, hys⟩ := hy
      have hy0_le : y 0 ≤ 1 := hy1 0
      have hy1_le : y 1 ≤ 1 := hy1 1
      by_cases hs0 : s = 0 <;> simp only [𝒳, hs0, ↓reduceIte, Set.mem_ofPred_eq] at hys ⊢ <;>
        linarith
    have hconv_half : Convex ℝ {y : Fin 2 → ℝ | y 0 + y 1 ≤ 4 / 3} :=
      fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
    have hbad : (1 : Fin 2 → ℝ) 0 + (1 : Fin 2 → ℝ) 1 ≤ 4 / 3 :=
      convexHull_min hsub_half hconv_half hone_hull
    norm_num at hbad
  exact ⟨X, 𝒳, hX_comp, hX_conv, h𝒳_cl, h𝒳_conv, ⟨![1, 0], he1⟩, hnot_conv, hssub,
    iInter_iteratedQuantileClosure_eq_convexHull hp hX_comp hX_conv h𝒳_cl,
    tendsto_hausdorffDist_iteratedQuantileClosure hp hX_comp hX_conv h𝒳_cl⟩

/-- Sharpness witness on `Fin 2 → ℝ` (`X = {(±1, 0), (0, ±1)}`): `Convex ℝ X` cannot be omitted in
`iInter_iteratedQuantileClosure_eq_convexHull`. -/
theorem exists_fin2_nonconvex_compact_iInter_ne_convexHull :
    ∃ (X : Set (Fin 2 → ℝ)) (𝒳 : Fin 2 → Set (Fin 2 → ℝ)),
      IsCompact X ∧ ¬ Convex ℝ X ∧ (∀ s, IsClosed (𝒳 s)) ∧ (∀ s, Convex ℝ (𝒳 s)) ∧
      (⋂ r : ℕ, iteratedQuantileClosure 𝒳 1 r X) ≠ convexHull ℝ (saaFeasibleRegion X 𝒳 1) := by
  let X : Set (Fin 2 → ℝ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  let 𝒳 : Fin 2 → Set (Fin 2 → ℝ) :=
    fun s ↦ if s = 0 then {x | x 1 = 0} else {x | x 0 = 0}
  have hX_comp : IsCompact X := (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
    (Set.finite_singleton _)))).isCompact
  have h0_not_X : (0 : Fin 2 → ℝ) ∉ X := by
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h | h)
    · have h0 := congr_fun h 0; norm_num at h0
    · have h0 := congr_fun h 0; norm_num at h0
    · have h1 := congr_fun h 1; norm_num at h1
    · have h1 := congr_fun h 1; norm_num at h1
  have h0_mem_hull : (0 : Fin 2 → ℝ) ∈ convexHull ℝ (saaFeasibleRegion X 𝒳 1) := by
    have hp1 : (![1, 0] : Fin 2 → ℝ) ∈ saaFeasibleRegion X 𝒳 1 :=
      mem_saaFeasibleRegion_iff.mpr ⟨{0}, by simp, Set.mem_insert _ _, fun s hs ↦ by
        rw [Finset.mem_singleton] at hs; subst hs; simp [𝒳]⟩
    have hm1 : (![-1, 0] : Fin 2 → ℝ) ∈ saaFeasibleRegion X 𝒳 1 :=
      mem_saaFeasibleRegion_iff.mpr
        ⟨{0}, by simp, Set.mem_insert_of_mem _ (Set.mem_insert _ _), fun s hs ↦ by
          rw [Finset.mem_singleton] at hs; subst hs; simp [𝒳]⟩
    have hmid := (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp1) (subset_convexHull ℝ _ hm1)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1; ext i; fin_cases i <;> norm_num
  have hX_not_conv : ¬ Convex ℝ X := fun hconv ↦ h0_not_X <| by
    have hmid := hconv (Set.mem_insert ![1, 0] _)
      (Set.mem_insert_of_mem _ (Set.mem_insert ![-1, 0] _))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert hmid using 1; ext i; fin_cases i <;> norm_num
  have h𝒳_cl : ∀ s : Fin 2, IsClosed (𝒳 s) := fun s ↦ by
    by_cases hs : s = 0 <;> simp only [𝒳, hs, ↓reduceIte]
    · exact isClosed_eq (continuous_apply 1) continuous_const
    · exact isClosed_eq (continuous_apply 0) continuous_const
  have h𝒳_conv : ∀ s : Fin 2, Convex ℝ (𝒳 s) := fun s ↦ by
    by_cases hs : s = 0 <;> simp only [𝒳, hs, ↓reduceIte]
    · exact (LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).convex
    · exact (LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)).convex
  refine ⟨X, 𝒳, hX_comp, hX_not_conv, h𝒳_cl, h𝒳_conv, fun heq ↦ ?_⟩
  have h0_iInter : (0 : Fin 2 → ℝ) ∈ ⋂ r : ℕ, iteratedQuantileClosure 𝒳 1 r X := by rwa [heq]
  exact h0_not_X (by simpa using Set.mem_iInter.mp h0_iInter 0)

end Witnesses

end Optimization
