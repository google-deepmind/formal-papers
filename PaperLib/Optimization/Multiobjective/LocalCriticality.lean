module

public import PaperLib.Optimization.Multiobjective.Simplicial
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local Pareto Efficiency, Pareto Criticality, and Chebyshev Scalarization

This module develops Pareto fronts, weak Pareto sets and fronts, local Pareto optimality,
first-order Pareto criticality (KKT stationarity), weighted Chebyshev scalarization (WCS) with
unconditional non-convex completeness, and explicit separating and non-vacuity witnesses:

- **Pareto fronts and weak Pareto sets/fronts**: `paretoFront`, `weakParetoSet`,
  `weakParetoFront`, reusing `Multiobjective.paretoSet` from
  `PaperLib.Optimization.Multiobjective.Simplicial`, with subset inclusions
  `paretoSet_subset_weakParetoSet` and `paretoFront_subset_weakParetoFront`.
- **Local optimality and convex global collapse**: `IsLocallyEfficient` and
  `IsLocallyWeaklyEfficient` over arbitrary topological spaces, open-ball characterizations on
  `[PseudoMetricSpace U]`, and global collapse `IsLocallyEfficient.isEfficient_of_convex` and
  `IsLocallyWeaklyEfficient.isWeaklyEfficient_of_convex` over real topological vector spaces.
- **Pareto criticality and first-order KKT necessity**: `IsParetoCritical` and `paretoCriticalSet`,
  gradient and convex-hull characterizations, first-order necessity
  `IsLocallyWeaklyEfficient.isParetoCritical` via the Fan–Glicksberg–Hoffman convex alternative
  from `PaperLib.Optimization.Multiobjective.ProperEfficiency`, and weighted-sum criticality
  and local weak efficiency criteria.
- **Weighted Chebyshev scalarization (WCS)**: `chebyshevObj`, dominance monotonicity, weak and
  unique-minimizer Pareto efficiency, and unconditional non-convex completeness
  `exists_pos_weights_isMinOn_chebyshevObj_of_isEfficient` with reciprocal weights
  `w i = (J uStar i - zStar i)⁻¹`.
- **Non-convex Pareto arc and separating witnesses**: the continuous parabolic arc
  `t ↦ (t, 1 - t ^ 2)` on `[0, 1]` separating weighted-sum from Chebyshev scalarization, a
  local-vs-global separation witness on `Set.univ`, and `[Nontrivial]` witnesses.

## Main declarations

- `Multiobjective.paretoFront`, `Multiobjective.weakParetoSet`, `Multiobjective.weakParetoFront`,
  `Multiobjective.paretoSet_subset_weakParetoSet`,
  `Multiobjective.paretoFront_subset_weakParetoFront`.
- `Multiobjective.IsLocallyEfficient`, `Multiobjective.IsLocallyWeaklyEfficient`,
  `Multiobjective.isLocallyEfficient_iff_exists_ball_pos`,
  `Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos`,
  `Multiobjective.IsLocallyEfficient.isEfficient_of_convex`,
  `Multiobjective.IsLocallyWeaklyEfficient.isWeaklyEfficient_of_convex`.
- `Multiobjective.IsParetoCritical`, `Multiobjective.paretoCriticalSet`,
  `Multiobjective.isParetoCritical_iff_gradient`,
  `Multiobjective.isParetoCritical_iff_mem_convexHull_fderiv`,
  `Multiobjective.isParetoCritical_iff_mem_convexHull_gradient`,
  `Multiobjective.IsLocallyWeaklyEfficient.isParetoCritical`,
  `Multiobjective.isParetoCritical_of_fderiv_weightedObj_eq_zero`,
  `Multiobjective.isParetoCritical_of_isLocalMin_weightedObj`,
  `Multiobjective.isLocallyWeaklyEfficient_of_isLocalMinOn_weightedObj`.
- `Multiobjective.chebyshevObj`, `Multiobjective.chebyshevObj_eq_sup'_sub`,
  `Multiobjective.isWeaklyEfficient_of_isMinOn_chebyshevObj`,
  `Multiobjective.isEfficient_of_unique_isMinOn_chebyshevObj`,
  `Multiobjective.exists_pos_weights_isMinOn_chebyshevObj_of_isEfficient`,
  `Multiobjective.isWeaklyEfficient_iff_exists_pos_weights_isMinOn_chebyshevObj`.
- `Multiobjective.isEfficient_parabola_arc`,
  `Multiobjective.not_isMinOn_weightedObj_parabola_arc`,
  `Multiobjective.isMinOn_chebyshevObj_parabola_arc`,
  `Multiobjective.exists_isLocallyEfficient_not_isEfficient`.

## References

* Everton J. Silva, Elizabeth W. Karas, Lucelina B. Santos, *Integral Global Optimality
  Conditions and an Algorithm for Multiobjective Problems*, arXiv:2205.00528 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open Filter Topology

/-! ### Pareto front, weak Pareto set, and weak Pareto front -/

section ParetoSetsAndFronts

/-- The Pareto front `J '' paretoSet S J` of real-valued objective vectors attained by
Pareto-efficient decisions on `S`. -/
def paretoFront {U ι : Type*} (S : Set U) (J : U → ι → ℝ) : Set (ι → ℝ) :=
  J '' paretoSet S J

theorem paretoFront_def {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    paretoFront S J = J '' paretoSet S J := rfl

@[simp, grind =]
theorem mem_paretoFront_iff {U ι : Type*} {S : Set U} {J : U → ι → ℝ} {y : ι → ℝ} :
    y ∈ paretoFront S J ↔ ∃ u, IsEfficient S J u ∧ J u = y := by
  simp only [paretoFront_def, Set.mem_image, mem_paretoSet_iff]

/-- The Pareto front `paretoFront S J` is contained in the objective image `J '' S`. -/
theorem paretoFront_subset_image {U ι : Type*} (S : Set U) (J : U → ι → ℝ) :
    paretoFront S J ⊆ J '' S := Set.image_mono (paretoSet_subset S J)

/-- The weak Pareto set `{u | IsWeaklyEfficient S J u}` of all weakly Pareto-efficient decisions
for `J` on `S`. -/
def weakParetoSet {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) : Set U :=
  {u | IsWeaklyEfficient S J u}

theorem weakParetoSet_def {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoSet S J = {u | IsWeaklyEfficient S J u} := rfl

@[simp, grind =]
theorem mem_weakParetoSet_iff {U ι α : Type*} [LT α] {S : Set U} {J : U → ι → α} {u : U} :
    u ∈ weakParetoSet S J ↔ IsWeaklyEfficient S J u := Iff.rfl

/-- Every point of `weakParetoSet S J` belongs to the feasible set `S`. -/
theorem weakParetoSet_subset {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoSet S J ⊆ S := fun _ hu ↦ hu.mem

/-- On `[Nonempty ι]`, the Pareto set is contained in the weak Pareto set. -/
theorem paretoSet_subset_weakParetoSet {U ι : Type*} [Nonempty ι] (S : Set U)
    (J : U → ι → ℝ) : paretoSet S J ⊆ weakParetoSet S J := fun _ hu ↦ hu.isWeaklyEfficient

/-- The weak Pareto front `J '' weakParetoSet S J` of objective vectors attained by weakly
Pareto-efficient decisions on `S`. -/
def weakParetoFront {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) : Set (ι → α) :=
  J '' weakParetoSet S J

theorem weakParetoFront_def {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoFront S J = J '' weakParetoSet S J := rfl

@[simp, grind =]
theorem mem_weakParetoFront_iff {U ι α : Type*} [LT α] {S : Set U} {J : U → ι → α}
    {y : ι → α} : y ∈ weakParetoFront S J ↔ ∃ u, IsWeaklyEfficient S J u ∧ J u = y := by
  simp only [weakParetoFront_def, Set.mem_image, mem_weakParetoSet_iff]

/-- The weak Pareto front `weakParetoFront S J` is contained in the objective image `J '' S`. -/
theorem weakParetoFront_subset_image {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoFront S J ⊆ J '' S := Set.image_mono (weakParetoSet_subset S J)

/-- On `[Nonempty ι]`, the Pareto front is contained in the weak Pareto front. -/
theorem paretoFront_subset_weakParetoFront {U ι : Type*} [Nonempty ι] (S : Set U)
    (J : U → ι → ℝ) : paretoFront S J ⊆ weakParetoFront S J :=
  Set.image_mono (paretoSet_subset_weakParetoSet S J)

end ParetoSetsAndFronts

/-! ### Local Pareto efficiency and local weak Pareto efficiency -/

section LocalOptimality

section LocalWeak

variable {U ι α : Type*} [TopologicalSpace U] [LT α]

/-- `uStar` is locally weakly Pareto efficient on `S` for `J` if `uStar ∈ S` and there exists a
neighborhood `N ∈ 𝓝 uStar` such that `uStar` is weakly Pareto efficient on `S ∩ N`. -/
def IsLocallyWeaklyEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsWeaklyEfficient (S ∩ N) J uStar

theorem isLocallyWeaklyEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsLocallyWeaklyEfficient S J uStar =
      (uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsWeaklyEfficient (S ∩ N) J uStar) := rfl

@[simp, grind =]
theorem isLocallyWeaklyEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsLocallyWeaklyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsWeaklyEfficient (S ∩ N) J uStar := Iff.rfl

/-- Feasibility projection for `IsLocallyWeaklyEfficient`. -/
theorem IsLocallyWeaklyEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsLocallyWeaklyEfficient S J uStar) : uStar ∈ S := h.1

/-- Restriction of `IsLocallyWeaklyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsLocallyWeaklyEfficient.of_subset {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsLocallyWeaklyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsLocallyWeaklyEfficient S J uStar := by
  obtain ⟨_, N, hN, hWN⟩ := hT
  exact ⟨huStar, N, hN, hWN.of_subset (Set.inter_subset_inter_left N hST)
    ⟨huStar, mem_of_mem_nhds hN⟩⟩

/-- Every globally weakly Pareto-efficient decision is locally weakly Pareto efficient. -/
theorem IsWeaklyEfficient.isLocallyWeaklyEfficient {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsWeaklyEfficient S J uStar) : IsLocallyWeaklyEfficient S J uStar :=
  ⟨h.mem, Set.univ, Filter.univ_mem, by simpa only [Set.inter_univ] using h⟩

end LocalWeak

section LocalWeakMetric

variable {U ι α : Type*} [PseudoMetricSpace U] [LT α]

/-- On a pseudometric space, local weak Pareto efficiency is equivalent to weak Pareto efficiency
on `S ∩ Metric.ball uStar r` for some radius `r > 0`. -/
theorem isLocallyWeaklyEfficient_iff_exists_ball_pos {S : Set U} {J : U → ι → α} {uStar : U} :
    IsLocallyWeaklyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ r > 0, IsWeaklyEfficient (S ∩ Metric.ball uStar r) J uStar := by
  refine and_congr_right fun huStar ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hWN⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    exact ⟨r, hr, hWN.of_subset (Set.inter_subset_inter_right S hball)
      ⟨huStar, Metric.mem_ball_self hr⟩⟩
  · rintro ⟨r, hr, hW⟩
    exact ⟨Metric.ball uStar r, Metric.ball_mem_nhds uStar hr, hW⟩

end LocalWeakMetric

section LocalStrong

variable {U ι α : Type*} [TopologicalSpace U] [Preorder α]

/-- `uStar` is locally Pareto efficient on `S` for `J` if `uStar ∈ S` and there exists a
neighborhood `N ∈ 𝓝 uStar` such that `uStar` is Pareto efficient on `S ∩ N`. -/
def IsLocallyEfficient (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsEfficient (S ∩ N) J uStar

theorem isLocallyEfficient_def (S : Set U) (J : U → ι → α) (uStar : U) :
    IsLocallyEfficient S J uStar =
      (uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsEfficient (S ∩ N) J uStar) := rfl

@[simp, grind =]
theorem isLocallyEfficient_iff {S : Set U} {J : U → ι → α} {uStar : U} :
    IsLocallyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ N ∈ 𝓝 uStar, IsEfficient (S ∩ N) J uStar := Iff.rfl

/-- Feasibility projection for `IsLocallyEfficient`. -/
theorem IsLocallyEfficient.mem {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsLocallyEfficient S J uStar) : uStar ∈ S := h.1

/-- Restriction of `IsLocallyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsLocallyEfficient.of_subset {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsLocallyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsLocallyEfficient S J uStar := by
  obtain ⟨_, N, hN, hEN⟩ := hT
  exact ⟨huStar, N, hN, hEN.of_subset (Set.inter_subset_inter_left N hST)
    ⟨huStar, mem_of_mem_nhds hN⟩⟩

/-- Every globally Pareto-efficient decision is locally Pareto efficient. -/
theorem IsEfficient.isLocallyEfficient {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsEfficient S J uStar) : IsLocallyEfficient S J uStar :=
  ⟨h.mem, Set.univ, Filter.univ_mem, by simpa only [Set.inter_univ] using h⟩

/-- On `[Nonempty ι]`, local Pareto efficiency implies local weak Pareto efficiency. -/
theorem IsLocallyEfficient.isLocallyWeaklyEfficient [Nonempty ι] {S : Set U} {J : U → ι → α}
    {uStar : U} (h : IsLocallyEfficient S J uStar) : IsLocallyWeaklyEfficient S J uStar := by
  obtain ⟨huStar, N, hN, hEN⟩ := h
  exact ⟨huStar, N, hN, hEN.isWeaklyEfficient⟩

end LocalStrong

section LocalStrongMetric

variable {U ι α : Type*} [PseudoMetricSpace U] [Preorder α]

/-- On a pseudometric space, local Pareto efficiency is equivalent to Pareto efficiency on
`S ∩ Metric.ball uStar r` for some radius `r > 0`. -/
theorem isLocallyEfficient_iff_exists_ball_pos {S : Set U} {J : U → ι → α} {uStar : U} :
    IsLocallyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ r > 0, IsEfficient (S ∩ Metric.ball uStar r) J uStar := by
  refine and_congr_right fun huStar ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hEN⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
    exact ⟨r, hr, hEN.of_subset (Set.inter_subset_inter_right S hball)
      ⟨huStar, Metric.mem_ball_self hr⟩⟩
  · rintro ⟨r, hr, hE⟩
    exact ⟨Metric.ball uStar r, Metric.ball_mem_nhds uStar hr, hE⟩

end LocalStrongMetric

section LocalToGlobalConvex

variable {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- Helper producing `t ∈ (0, 1)` with `(1 - t) • uStar + t • u ∈ N` for `N ∈ 𝓝 uStar`. -/
private lemma exists_Ioo_segment_mem_nhds {N : Set E} {uStar u : E} (hN : N ∈ 𝓝 uStar) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • uStar + t • u ∈ N := by
  let γ : ℝ → E := fun t ↦ (1 - t) • uStar + t • u
  have hcont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = uStar := by simp [γ]
  have hpre : γ ⁻¹' N ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hN)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := min (r / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
  have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  exact ⟨t, ⟨ht_pos, ht_lt_one⟩, hball ht_ball⟩

/-- **Local-to-global Pareto efficiency under convexity**: if `S` is convex and each coordinate
`J · i` is convex on `S`, then every locally Pareto-efficient decision on `S` is globally Pareto
efficient on `S`. -/
theorem IsLocallyEfficient.isEfficient_of_convex {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i))
    (hloc : IsLocallyEfficient S J uStar) : IsEfficient S J uStar := by
  obtain ⟨huStar, N, hN, hEN⟩ := hloc
  refine isEfficient_iff.mpr ⟨huStar, fun u hu hlt ↦ ?_⟩
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  obtain ⟨t, ⟨ht0, ht1⟩, hγN⟩ := exists_Ioo_segment_mem_nhds (u := u) hN
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hγS : (1 - t) • uStar + t • u ∈ S := hS huStar hu h1t ht0.le hsum
  have hγ_le : ∀ i, J ((1 - t) • uStar + t • u) i ≤ J uStar i := fun i ↦ by
    have hconv : J ((1 - t) • uStar + t • u) i ≤ (1 - t) * J uStar i + t * J u i :=
      (hJ i).2 huStar hu h1t ht0.le hsum
    nlinarith [hle i]
  have hγ_lt : J ((1 - t) • uStar + t • u) i₀ < J uStar i₀ := by
    have hconv : J ((1 - t) • uStar + t • u) i₀ ≤ (1 - t) * J uStar i₀ + t * J u i₀ :=
      (hJ i₀).2 huStar hu h1t ht0.le hsum
    nlinarith [hi₀]
  exact hEN.not_lt ⟨hγS, hγN⟩ (Pi.lt_def.mpr ⟨hγ_le, i₀, hγ_lt⟩)

/-- **Local-to-global weak Pareto efficiency under convexity**: if `S` is convex and each
coordinate `J · i` is convex on `S`, then every locally weakly Pareto-efficient decision on `S`
is globally weakly Pareto efficient on `S`. -/
theorem IsLocallyWeaklyEfficient.isWeaklyEfficient_of_convex {S : Set E} {J : E → ι → ℝ}
    {uStar : E} (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i))
    (hloc : IsLocallyWeaklyEfficient S J uStar) : IsWeaklyEfficient S J uStar := by
  obtain ⟨huStar, N, hN, hWN⟩ := hloc
  refine isWeaklyEfficient_iff.mpr ⟨huStar, fun u hu hdom ↦ ?_⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hγN⟩ := exists_Ioo_segment_mem_nhds (u := u) hN
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hγS : (1 - t) • uStar + t • u ∈ S := hS huStar hu h1t ht0.le hsum
  have hγ_dom : StronglyDominates (J ((1 - t) • uStar + t • u)) (J uStar) := fun i ↦ by
    have hconv : J ((1 - t) • uStar + t • u) i ≤ (1 - t) * J uStar i + t * J u i :=
      (hJ i).2 huStar hu h1t ht0.le hsum
    nlinarith [hdom i]
  exact hWN.not_stronglyDominates ⟨hγS, hγN⟩ hγ_dom

/-- Under convexity of `S` and each coordinate `J · i`, local and global Pareto efficiency
coincide. -/
theorem isLocallyEfficient_iff_isEfficient_of_convex {S : Set E} {J : E → ι → ℝ} {uStar : E}
    (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    IsLocallyEfficient S J uStar ↔ IsEfficient S J uStar :=
  ⟨fun h ↦ h.isEfficient_of_convex hS hJ, fun h ↦ h.isLocallyEfficient⟩

/-- Under convexity of `S` and each coordinate `J · i`, local and global weak Pareto efficiency
coincide. -/
theorem isLocallyWeaklyEfficient_iff_isWeaklyEfficient_of_convex {S : Set E} {J : E → ι → ℝ}
    {uStar : E} (hS : Convex ℝ S) (hJ : ∀ i, ConvexOn ℝ S (fun x ↦ J x i)) :
    IsLocallyWeaklyEfficient S J uStar ↔ IsWeaklyEfficient S J uStar :=
  ⟨fun h ↦ h.isWeaklyEfficient_of_convex hS hJ, fun h ↦ h.isLocallyWeaklyEfficient⟩

end LocalToGlobalConvex

end LocalOptimality

/-! ### Pareto criticality and first-order KKT necessity -/

section ParetoCriticality

/-- Helper identifying membership in `convexHull ℝ (Set.range v)` with probability weights. -/
private lemma mem_convexHull_range_iff_exists_weights {F ι : Type*} [AddCommGroup F]
    [Module ℝ F] [Fintype ι] {v : ι → F} {z : F} :
    z ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = z := by
  classical
  rw [convexHull_range_eq_exists_affineCombination, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw_nn, hw_sum, hw_aff⟩
    let w' : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
      dsimp [w']; split_ifs with hi
      · exact hw_nn i hi
      · exact le_rfl
    have hw'_sum : ∑ i, w' i = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [w', hi])]
      simpa only [w', Finset.sum_ite_mem, Finset.inter_self] using hw_sum
    have hw'_lin : ∑ i, w' i • v i = z := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [w', hi])]
      have hcongr : ∑ i ∈ s, w' i • v i = ∑ i ∈ s, w i • v i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [w', hi]
      rw [hcongr, ← Finset.affineCombination_eq_linear_combination s v w hw_sum]
      exact hw_aff
    exact ⟨w', hw'_nn, hw'_sum, hw'_lin⟩
  · rintro ⟨w, hw_nn, hw_sum, hw_lin⟩
    refine ⟨Finset.univ, w, fun i _ ↦ hw_nn i, hw_sum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ v w hw_sum]
    exact hw_lin

section NormedSpace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- `x` is Pareto critical (first-order KKT stationary) for `J : E → ι → ℝ` if `0` is a convex
combination of the coordinate Fréchet derivatives `fderiv ℝ (fun y ↦ J y i) x`. -/
def IsParetoCritical (J : E → ι → ℝ) (x : E) : Prop :=
  ∃ w : ι → ℝ,
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • fderiv ℝ (fun y ↦ J y i) x = 0

theorem isParetoCritical_def (J : E → ι → ℝ) (x : E) :
    IsParetoCritical J x =
      (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • fderiv ℝ (fun y ↦ J y i) x = 0) := rfl

@[simp, grind =]
theorem isParetoCritical_iff {J : E → ι → ℝ} {x : E} :
    IsParetoCritical J x ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • fderiv ℝ (fun y ↦ J y i) x = 0 := Iff.rfl

/-- The set `{x | IsParetoCritical J x}` of all Pareto-critical points for `J`. -/
def paretoCriticalSet (J : E → ι → ℝ) : Set E := {x | IsParetoCritical J x}

theorem paretoCriticalSet_def (J : E → ι → ℝ) :
    paretoCriticalSet J = {x | IsParetoCritical J x} := rfl

@[simp, grind =]
theorem mem_paretoCriticalSet_iff {J : E → ι → ℝ} {x : E} :
    x ∈ paretoCriticalSet J ↔ IsParetoCritical J x := Iff.rfl

/-- Convex-hull characterization of Pareto criticality in the continuous dual `E →L[ℝ] ℝ`. -/
theorem isParetoCritical_iff_mem_convexHull_fderiv {J : E → ι → ℝ} {x : E} :
    IsParetoCritical J x ↔
      (0 : E →L[ℝ] ℝ) ∈
        convexHull ℝ (Set.range fun i ↦ fderiv ℝ (fun y ↦ J y i) x) :=
  mem_convexHull_range_iff_exists_weights.symm

/-- **First-order KKT necessity for unconstrained local weak Pareto efficiency**: if `ι` is
nonempty, `x` is locally weakly Pareto efficient for `J` on `Set.univ`, and every coordinate
`J · i` is Fréchet differentiable at `x`, then `x` is Pareto critical for `J`. -/
theorem IsLocallyWeaklyEfficient.isParetoCritical [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hloc : IsLocallyWeaklyEfficient Set.univ J x)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) : IsParetoCritical J x := by
  obtain ⟨_, N, hN, hWN⟩ := hloc
  have hno_desc : ¬ ∃ d ∈ (Set.univ : Set E), ∀ i, fderiv ℝ (fun y ↦ J y i) x d < 0 := by
    rintro ⟨d, -, hd⟩
    have hγ_deriv : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hev_i : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, J (x + t • d) i < J x i := fun i ↦ by
      have hcomp : HasDerivAt (fun t : ℝ ↦ J (x + t • d) i)
          (fderiv ℝ (fun y ↦ J y i) x d) 0 :=
        (hdiff i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
      have hslope := hcomp.tendsto_slope_zero_right
      have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (J (x + t • d) i - J x i) < 0 := by
        simpa [smul_eq_mul] using hslope.eventually (Iio_mem_nhds (hd i))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht_neg ht_pos
      have hsub_neg : J (x + t • d) i - J x i < 0 := by
        nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
      linarith
    have hev_all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, J (x + t • d) i < J x i :=
      Filter.eventually_all.mpr hev_i
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend0 : Tendsto (fun t : ℝ ↦ x + t • d) (𝓝 0) (𝓝 x) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_N : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ N :=
      (htend0.mono_left nhdsWithin_le_nhds).eventually hN
    obtain ⟨t, htN, htlt⟩ := (hev_N.and hev_all).exists
    exact hWN.not_stronglyDominates ⟨Set.mem_univ _, htN⟩ htlt
  have hconv : ∀ i, ConvexOn ℝ (Set.univ : Set E)
      (fun d ↦ fderiv ℝ (fun y ↦ J y i) x d) := fun i ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
  obtain ⟨w, hw_nn, hw_sum, hnonneg⟩ :=
    exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hconv hno_desc
  refine ⟨w, hw_nn, hw_sum, ?_⟩
  ext d
  simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul]
  have hpos : 0 ≤ ∑ i, w i * fderiv ℝ (fun y ↦ J y i) x d := hnonneg d (Set.mem_univ d)
  have hneg : 0 ≤ ∑ i, w i * fderiv ℝ (fun y ↦ J y i) x (-d) :=
    hnonneg (-d) (Set.mem_univ (-d))
  simp only [map_neg, mul_neg, Finset.sum_neg_distrib] at hneg
  linarith

/-- First-order KKT necessity for unconstrained local Pareto efficiency on `[Nonempty ι]`. -/
theorem IsLocallyEfficient.isParetoCritical [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hloc : IsLocallyEfficient Set.univ J x)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) : IsParetoCritical J x :=
  hloc.isLocallyWeaklyEfficient.isParetoCritical hdiff

/-- First-order KKT necessity for unconstrained global weak Pareto efficiency on `[Nonempty ι]`. -/
theorem IsWeaklyEfficient.isParetoCritical [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hW : IsWeaklyEfficient Set.univ J x)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) : IsParetoCritical J x :=
  hW.isLocallyWeaklyEfficient.isParetoCritical hdiff

/-- First-order KKT necessity for unconstrained global Pareto efficiency on `[Nonempty ι]`. -/
theorem IsEfficient.isParetoCritical [Nonempty ι] {J : E → ι → ℝ} {x : E}
    (hE : IsEfficient Set.univ J x)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) : IsParetoCritical J x :=
  hE.isLocallyEfficient.isParetoCritical hdiff

/-- The Fréchet derivative of `weightedObj w J` at `x` equals the weighted sum of coordinate
Fréchet derivatives whenever every coordinate is differentiable at `x`. -/
theorem fderiv_weightedObj {w : ι → ℝ} {J : E → ι → ℝ} {x : E}
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x) :
    fderiv ℝ (weightedObj w J) x = ∑ i, w i • fderiv ℝ (fun y ↦ J y i) x := by
  have hfun : weightedObj w J = fun y ↦ ∑ i, w i * J y i := by
    ext y; exact weightedObj_apply w J y
  have hhas : HasFDerivAt (weightedObj w J) (∑ i, w i • fderiv ℝ (fun y ↦ J y i) x) x := by
    rw [hfun]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hdiff i).hasFDerivAt.const_mul (w i)
  exact hhas.fderiv

/-- A stationary point of `weightedObj w J` for nonnegative weights summing to `1` is Pareto
critical whenever all coordinate objectives are differentiable at `x`. -/
theorem isParetoCritical_of_fderiv_weightedObj_eq_zero {w : ι → ℝ} {J : E → ι → ℝ}
    {x : E} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x)
    (hfderiv : fderiv ℝ (weightedObj w J) x = 0) : IsParetoCritical J x :=
  ⟨w, hw_nn, hw_sum, by rw [← fderiv_weightedObj hdiff, hfderiv]⟩

/-- An unconstrained local minimizer of `weightedObj w J` for nonnegative weights summing to `1`
is Pareto critical whenever all coordinate objectives are differentiable at `x`. -/
theorem isParetoCritical_of_isLocalMin_weightedObj {w : ι → ℝ} {J : E → ι → ℝ} {x : E}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ J y i) x)
    (hmin : IsLocalMin (weightedObj w J) x) : IsParetoCritical J x :=
  isParetoCritical_of_fderiv_weightedObj_eq_zero hw_nn hw_sum hdiff hmin.fderiv_eq_zero

end NormedSpace

section InnerProduct

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ι]

/-- Gradient characterization of Pareto criticality on a real Hilbert space. -/
theorem isParetoCritical_iff_gradient {J : E → ι → ℝ} {x : E} :
    IsParetoCritical J x ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • gradient (fun y ↦ J y i) x = 0 := by
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hinj := (InnerProductSpace.toDual ℝ E).injective
  rw [← hinj.eq_iff, map_sum, map_zero]
  simp only [map_smul, toDual_gradient]

/-- Convex-hull characterization of Pareto criticality in terms of Hilbert-space gradients. -/
theorem isParetoCritical_iff_mem_convexHull_gradient {J : E → ι → ℝ} {x : E} :
    IsParetoCritical J x ↔
      (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ gradient (fun y ↦ J y i) x) :=
  isParetoCritical_iff_gradient.trans mem_convexHull_range_iff_exists_weights.symm

end InnerProduct

section LocalWeightedSum

variable {U ι : Type*} [TopologicalSpace U] [Fintype ι]

/-- Feasible local minimizers of `weightedObj w J` for nonnegative weights with `∃ i₀, 0 < w i₀`
are locally weakly Pareto efficient. -/
theorem isLocallyWeaklyEfficient_of_isLocalMinOn_weightedObj {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hw_pos : ∃ i₀, 0 < w i₀) (hmin : IsLocalMinOn (weightedObj w J) S uStar) :
    IsLocallyWeaklyEfficient S J uStar := by
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmin
  refine ⟨huStar, N, hN, isWeaklyEfficient_of_isMinOn_weightedObj
    ⟨huStar, mem_of_mem_nhds hN⟩ hw hw_pos fun u hu ↦ hsub ⟨hu.2, hu.1⟩⟩

/-- Feasible local minimizers of `weightedObj w J` for strictly positive weights (`∀ i, 0 < w i`)
are locally Pareto efficient. -/
theorem isLocallyEfficient_of_isLocalMinOn_weightedObj {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i)
    (hmin : IsLocalMinOn (weightedObj w J) S uStar) : IsLocallyEfficient S J uStar := by
  obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmin
  refine ⟨huStar, N, hN, isEfficient_of_isMinOn_weightedObj
    ⟨huStar, mem_of_mem_nhds hN⟩ hw fun u hu ↦ hsub ⟨hu.2, hu.1⟩⟩

end LocalWeightedSum

end ParetoCriticality

/-! ### Weighted Chebyshev scalarization (WCS) -/

section ChebyshevScalarization

variable {U ι : Type*} [Fintype ι] [Nonempty ι]

/-- Weighted Chebyshev scalarization `max_{i ∈ ι} w i * |J u i - zStar i|` relative to weights
`w` and reference point `zStar`. -/
noncomputable def chebyshevObj (w zStar : ι → ℝ) (J : U → ι → ℝ) (u : U) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * |J u i - zStar i|

theorem chebyshevObj_def (w zStar : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    chebyshevObj w zStar J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * |J u i - zStar i| := rfl

@[simp, grind =]
theorem chebyshevObj_apply (w zStar : ι → ℝ) (J : U → ι → ℝ) (u : U) :
    chebyshevObj w zStar J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * |J u i - zStar i| := rfl

/-- Every weighted coordinate deviation is bounded above by `chebyshevObj`. -/
theorem le_chebyshevObj (w zStar : ι → ℝ) (J : U → ι → ℝ) (u : U) (i : ι) :
    w i * |J u i - zStar i| ≤ chebyshevObj w zStar J u :=
  Finset.le_sup' (fun j ↦ w j * |J u j - zStar j|) (Finset.mem_univ i)

theorem chebyshevObj_le_iff {w zStar : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    chebyshevObj w zStar J u ≤ c ↔ ∀ i, w i * |J u i - zStar i| ≤ c := by
  simp only [chebyshevObj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem chebyshevObj_lt_iff {w zStar : ι → ℝ} {J : U → ι → ℝ} {u : U} {c : ℝ} :
    chebyshevObj w zStar J u < c ↔ ∀ i, w i * |J u i - zStar i| < c := by
  simp only [chebyshevObj_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- When `zStar ≤ J u` coordinatewise, `chebyshevObj` drops the absolute values. -/
theorem chebyshevObj_eq_sup'_sub {w zStar : ι → ℝ} {J : U → ι → ℝ} {u : U}
    (hz : ∀ i, zStar i ≤ J u i) :
    chebyshevObj w zStar J u =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (J u i - zStar i) := by
  simp only [chebyshevObj_apply]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hz i))]

/-- Monotonicity of `chebyshevObj` under `J u ≤ J v` when `∀ i, 0 ≤ w i` and
`∀ i, zStar i ≤ J u i`. -/
theorem chebyshevObj_mono {w zStar : ι → ℝ} {J : U → ι → ℝ} {u v : U}
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, zStar i ≤ J u i) (huv : J u ≤ J v) :
    chebyshevObj w zStar J u ≤ chebyshevObj w zStar J v := by
  rw [chebyshevObj_le_iff]
  intro i
  have hle : |J u i - zStar i| ≤ |J v i - zStar i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hz i)),
      abs_of_nonneg (sub_nonneg.mpr ((hz i).trans (huv i)))]
    exact sub_le_sub_right (huv i) _
  exact (mul_le_mul_of_nonneg_left hle (hw i)).trans (le_chebyshevObj w zStar J v i)

/-- Strict monotonicity of `chebyshevObj` under `StronglyDominates` when `∀ i, 0 < w i` and
`∀ i, zStar i ≤ J u i`. -/
theorem chebyshevObj_lt_of_stronglyDominates {w zStar : ι → ℝ} {J : U → ι → ℝ} {u v : U}
    (hw : ∀ i, 0 < w i) (hz : ∀ i, zStar i ≤ J u i) (huv : StronglyDominates (J u) (J v)) :
    chebyshevObj w zStar J u < chebyshevObj w zStar J v := by
  rw [chebyshevObj_lt_iff]
  intro i
  have hlt : |J u i - zStar i| < |J v i - zStar i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hz i)),
      abs_of_nonneg (sub_nonneg.mpr ((hz i).trans (huv i).le))]
    exact sub_lt_sub_right (huv i) _
  exact (mul_lt_mul_of_pos_left hlt (hw i)).trans_le (le_chebyshevObj w zStar J v i)

/-- Feasible minimizers of `chebyshevObj w zStar J` with strictly positive weights and lower
reference point `zStar ≤ J u` on `S` are weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_chebyshevObj {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 < w i)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i) (hmin : IsMinOn (chebyshevObj w zStar J) S uStar) :
    IsWeaklyEfficient S J uStar :=
  ⟨huStar, fun u hu hdom ↦
    not_lt_of_ge (hmin hu) (chebyshevObj_lt_of_stronglyDominates hw (hz u hu) hdom)⟩

/-- Objective-unique minimizer Pareto efficiency for `chebyshevObj` under nonnegative weights
and lower reference point `zStar ≤ J u` on `S`. -/
theorem isEfficient_of_isMinOn_chebyshevObj_of_obj_eq {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i) (hmin : IsMinOn (chebyshevObj w zStar J) S uStar)
    (huniq : ∀ u ∈ S,
      chebyshevObj w zStar J u = chebyshevObj w zStar J uStar → J u = J uStar) :
    IsEfficient S J uStar := by
  refine isEfficient_iff.mpr ⟨huStar, fun u hu hlt ↦ ?_⟩
  have heq : chebyshevObj w zStar J u = chebyshevObj w zStar J uStar :=
    le_antisymm (chebyshevObj_mono hw (hz u hu) hlt.le) (hmin hu)
  exact lt_irrefl (J uStar) (huniq u hu heq ▸ hlt)

/-- Unique-minimizer Pareto efficiency for `chebyshevObj` under nonnegative weights and lower
reference point `zStar ≤ J u` on `S`. -/
theorem isEfficient_of_unique_isMinOn_chebyshevObj {S : Set U} {w zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (huStar : uStar ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ u ∈ S, ∀ i, zStar i ≤ J u i) (hmin : IsMinOn (chebyshevObj w zStar J) S uStar)
    (huniq : ∀ u ∈ S, IsMinOn (chebyshevObj w zStar J) S u → u = uStar) :
    IsEfficient S J uStar := by
  refine isEfficient_of_isMinOn_chebyshevObj_of_obj_eq huStar hw hz hmin fun u hu heq ↦ ?_
  rw [huniq u hu fun v hv ↦ heq ▸ hmin hv]

/-- Helper evaluating `chebyshevObj` with reciprocal weights `(J uStar i - zStar i)⁻¹` at
`uStar` to `1`. -/
private lemma chebyshevObj_inv_sub_self {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hz : ∀ i, zStar i < J uStar i) :
    chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J uStar = 1 := by
  apply le_antisymm
  · rw [chebyshevObj_le_iff]
    intro i
    have hpos : 0 < J uStar i - zStar i := sub_pos.mpr (hz i)
    rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hpos : 0 < J uStar i₀ - zStar i₀ := sub_pos.mpr (hz i₀)
    calc (1 : ℝ) = (J uStar i₀ - zStar i₀)⁻¹ * |J uStar i₀ - zStar i₀| := by
          rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      _ ≤ chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J uStar :=
          le_chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J uStar i₀

/-- Explicit reciprocal-weight Chebyshev minimization for any weakly Pareto-efficient decision
relative to any strictly dominated reference point `zStar < J u` on `S` (no convexity required). -/
theorem isMinOn_chebyshevObj_inv_sub_of_isWeaklyEfficient {S : Set U} {zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hW : IsWeaklyEfficient S J uStar)
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    IsMinOn (chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J) S uStar := by
  intro u hu
  rw [chebyshevObj_inv_sub_self (hz uStar hW.mem)]
  obtain ⟨i₀, hi₀⟩ := (isWeaklyEfficient_iff_exists_le.mp hW).2 u hu
  have hpos_star : 0 < J uStar i₀ - zStar i₀ := sub_pos.mpr (hz uStar hW.mem i₀)
  have hpos_u : 0 < J u i₀ - zStar i₀ := sub_pos.mpr (hz u hu i₀)
  calc (1 : ℝ) = (J uStar i₀ - zStar i₀)⁻¹ * (J uStar i₀ - zStar i₀) :=
        (inv_mul_cancel₀ hpos_star.ne').symm
    _ ≤ (J uStar i₀ - zStar i₀)⁻¹ * |J u i₀ - zStar i₀| := by
        rw [abs_of_pos hpos_u]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hi₀ _) (inv_nonneg.mpr hpos_star.le)
    _ ≤ chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J u :=
        le_chebyshevObj (fun i ↦ (J uStar i - zStar i)⁻¹) zStar J u i₀

/-- Every weakly Pareto-efficient decision minimizes `chebyshevObj w zStar J` for strictly
positive weights whenever `zStar < J u` on `S` (no convexity hypothesis). -/
theorem exists_pos_weights_isMinOn_chebyshevObj_of_isWeaklyEfficient {S : Set U}
    {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U} (hW : IsWeaklyEfficient S J uStar)
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (chebyshevObj w zStar J) S uStar :=
  ⟨fun i ↦ (J uStar i - zStar i)⁻¹,
    fun i ↦ inv_pos.mpr (sub_pos.mpr (hz uStar hW.mem i)),
    isMinOn_chebyshevObj_inv_sub_of_isWeaklyEfficient hW hz⟩

/-- **Non-convex characterization of weak Pareto efficiency via WCS**: when `zStar < J u` on `S`,
`uStar` is weakly Pareto efficient if and only if `uStar ∈ S` and `uStar` minimizes
`chebyshevObj w zStar J` on `S` for some strictly positive weight vector `w`. -/
theorem isWeaklyEfficient_iff_exists_pos_weights_isMinOn_chebyshevObj {S : Set U}
    {zStar : ι → ℝ} {J : U → ι → ℝ} {uStar : U}
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    IsWeaklyEfficient S J uStar ↔
      uStar ∈ S ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        IsMinOn (chebyshevObj w zStar J) S uStar :=
  ⟨fun hW ↦ ⟨hW.mem, exists_pos_weights_isMinOn_chebyshevObj_of_isWeaklyEfficient hW hz⟩,
    fun ⟨huStar, _, hw, hmin⟩ ↦ isWeaklyEfficient_of_isMinOn_chebyshevObj huStar hw
      (fun u hu i ↦ (hz u hu i).le) hmin⟩

/-- **Non-convex completeness of weighted Chebyshev scalarization**: if `uStar` is Pareto
efficient on `S` and `zStar < J u` for all `u ∈ S`, then `w i := (J uStar i - zStar i)⁻¹` gives
strictly positive weights such that `uStar` minimizes `chebyshevObj w zStar J` on `S` and
`J u ≠ J uStar` implies `chebyshevObj w zStar J uStar < chebyshevObj w zStar J u`, with no
convexity assumption. -/
theorem exists_pos_weights_isMinOn_chebyshevObj_of_isEfficient {S : Set U} {zStar : ι → ℝ}
    {J : U → ι → ℝ} {uStar : U} (hEff : IsEfficient S J uStar)
    (hz : ∀ u ∈ S, ∀ i, zStar i < J u i) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsMinOn (chebyshevObj w zStar J) S uStar ∧
      ∀ u ∈ S, J u ≠ J uStar → chebyshevObj w zStar J uStar < chebyshevObj w zStar J u := by
  let w : ι → ℝ := fun i ↦ (J uStar i - zStar i)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (sub_pos.mpr (hz uStar hEff.mem i))
  refine ⟨w, hw_pos,
    isMinOn_chebyshevObj_inv_sub_of_isWeaklyEfficient hEff.isWeaklyEfficient hz,
    fun u hu hne ↦ ?_⟩
  rw [chebyshevObj_inv_sub_self (hz uStar hEff.mem)]
  have hnot_le : ¬ J u ≤ J uStar := fun hle ↦
    hne ((isEfficient_iff_eq_of_le.mp hEff).2 u hu hle)
  have hex_gt : ∃ i₀, J uStar i₀ < J u i₀ := by
    by_contra hall
    push Not at hall
    exact hnot_le hall
  obtain ⟨i₀, hi₀⟩ := hex_gt
  have hpos_star : 0 < J uStar i₀ - zStar i₀ := sub_pos.mpr (hz uStar hEff.mem i₀)
  have hpos_u : 0 < J u i₀ - zStar i₀ := sub_pos.mpr (hz u hu i₀)
  calc (1 : ℝ) = w i₀ * (J uStar i₀ - zStar i₀) := by
        dsimp [w]; exact (inv_mul_cancel₀ hpos_star.ne').symm
    _ < w i₀ * |J u i₀ - zStar i₀| := by
        rw [abs_of_pos hpos_u]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_right hi₀ _) (hw_pos i₀)
    _ ≤ chebyshevObj w zStar J u := le_chebyshevObj w zStar J u i₀

end ChebyshevScalarization

/-! ### Continuous non-convex Pareto arc, local-vs-global separation, and witnesses -/

section Witnesses

/-- Every point `t ∈ [0, 1]` on the continuous non-convex parabolic arc `t ↦ (t, 1 - t ^ 2)` is
Pareto efficient on `[0, 1]`. -/
theorem isEfficient_parabola_arc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsEfficient (Set.Icc (0 : ℝ) 1) (fun s : ℝ ↦ ![s, 1 - s ^ 2]) t := by
  refine isEfficient_iff_eq_of_le.mpr ⟨ht, fun s hs hle ↦ ?_⟩
  have h0 : s ≤ t := by simpa using hle 0
  have h1 : 1 - s ^ 2 ≤ 1 - t ^ 2 := by simpa using hle 1
  have heq : s = t := le_antisymm h0 (by nlinarith [hs.1, ht.1])
  rw [heq]

/-- No interior point `t ∈ (0, 1)` of the non-convex parabolic arc `t ↦ (t, 1 - t ^ 2)`
minimizes any nonnegative nonzero weighted-sum scalarization on `[0, 1]`. -/
theorem not_isMinOn_weightedObj_parabola_arc {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : ∃ i₀, 0 < w i₀) :
    ¬ IsMinOn (weightedObj w (fun s : ℝ ↦ ![s, 1 - s ^ 2])) (Set.Icc (0 : ℝ) 1) t := by
  intro hmin
  have h0 : weightedObj w (fun s : ℝ ↦ ![s, 1 - s ^ 2]) t ≤
      weightedObj w (fun s : ℝ ↦ ![s, 1 - s ^ 2]) 0 := hmin ⟨le_rfl, zero_le_one⟩
  have h1 : weightedObj w (fun s : ℝ ↦ ![s, 1 - s ^ 2]) t ≤
      weightedObj w (fun s : ℝ ↦ ![s, 1 - s ^ 2]) 1 := hmin ⟨zero_le_one, le_rfl⟩
  simp only [weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hw0_le : w 0 ≤ w 1 * t := by nlinarith [ht.1]
  have hw1_le : w 1 * (1 + t) ≤ w 0 := by nlinarith [ht.2]
  have hw1_zero : w 1 = 0 := by linarith [hw 1]
  have hw0_zero : w 0 = 0 :=
    le_antisymm (by rw [hw1_zero, zero_mul] at hw0_le; exact hw0_le) (hw 0)
  obtain ⟨i₀, hi₀⟩ := hw_pos
  fin_cases i₀
  · simp only [Fin.zero_eta, hw0_zero, lt_self_iff_false] at hi₀
  · simp only [Fin.mk_one, hw1_zero, lt_self_iff_false] at hi₀

/-- Weighted Chebyshev scalarization with reference point `zStar = (-1, -1)` captures every
point `t ∈ [0, 1]` of the non-convex parabolic arc `t ↦ (t, 1 - t ^ 2)`, with strict
minimization away from `t`. -/
theorem isMinOn_chebyshevObj_parabola_arc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : Fin 2 → ℝ, (∀ i, 0 < w i) ∧
      IsMinOn (chebyshevObj w ![-1, -1] (fun s : ℝ ↦ ![s, 1 - s ^ 2]))
        (Set.Icc (0 : ℝ) 1) t ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
        chebyshevObj w ![-1, -1] (fun r : ℝ ↦ ![r, 1 - r ^ 2]) t <
          chebyshevObj w ![-1, -1] (fun r : ℝ ↦ ![r, 1 - r ^ 2]) s := by
  have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2,
      (![-1, -1] : Fin 2 → ℝ) i < (![s, 1 - s ^ 2] : Fin 2 → ℝ) i := by
    intro s hs i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [hs.1]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith [hs.1, hs.2]
  obtain ⟨w, hw, hmin, hstrict⟩ :=
    exists_pos_weights_isMinOn_chebyshevObj_of_isEfficient (isEfficient_parabola_arc ht) hz
  refine ⟨w, hw, hmin, fun s hs hne ↦ hstrict s hs fun heq ↦ hne ?_⟩
  simpa using congrFun heq 0

/-- Local-vs-global separation witness on `Set.univ` over `ℝ`: there exists a smooth bi-objective
map `J : ℝ → Fin 2 → ℝ` and a point `x : ℝ` that is locally Pareto efficient on `Set.univ` yet
fails global Pareto efficiency. -/
theorem exists_isLocallyEfficient_not_isEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ),
      IsLocallyEfficient Set.univ J x ∧ ¬ IsEfficient Set.univ J x := by
  refine ⟨fun x ↦ ![x ^ 2 * (3 - x), 2 * (x ^ 2 * (3 - x))], 0, ?_, ?_⟩
  · refine isLocallyEfficient_iff_exists_ball_pos.mpr ⟨Set.mem_univ 0, 1, zero_lt_one, ?_⟩
    refine isEfficient_iff_eq_of_le.mpr ⟨⟨Set.mem_univ 0, Metric.mem_ball_self zero_lt_one⟩,
      fun y hy hle ↦ ?_⟩
    have hy1 : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy.2
    have h3y : 0 < 3 - y := by linarith [(abs_lt.mp hy1).2]
    have h0 : y ^ 2 * (3 - y) ≤ 0 := by simpa using hle 0
    have hy0 : y ^ 2 * (3 - y) = 0 := le_antisymm h0 (mul_nonneg (sq_nonneg y) h3y.le)
    ext i; fin_cases i <;> simp [hy0]
  · intro hEff
    have hlt : (![(4 : ℝ) ^ 2 * (3 - 4), 2 * (4 ^ 2 * (3 - 4))] : Fin 2 → ℝ) <
        ![(0 : ℝ) ^ 2 * (3 - 0), 2 * (0 ^ 2 * (3 - 0))] := by
      refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, by norm_num⟩
      fin_cases i <;> norm_num
    exact hEff.not_lt (Set.mem_univ 4) hlt

/-- Local weak efficiency does not imply local Pareto efficiency on `Set.univ` over `ℝ`. -/
theorem exists_isLocallyWeaklyEfficient_not_isLocallyEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ),
      IsLocallyWeaklyEfficient Set.univ J x ∧ ¬ IsLocallyEfficient Set.univ J x := by
  refine ⟨fun x ↦ ![0, x], 0, ?_, ?_⟩
  · exact (isWeaklyEfficient_of_isMinOn_coord (i₀ := (0 : Fin 2)) (Set.mem_univ 0)
      (fun _ _ ↦ le_rfl)).isLocallyWeaklyEfficient
  · intro hloc
    obtain ⟨_, r, hr, hE⟩ := isLocallyEfficient_iff_exists_ball_pos.mp hloc
    have hmem : -(r / 2) ∈ Set.univ ∩ Metric.ball (0 : ℝ) r := by
      refine ⟨Set.mem_univ _, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hlt : (![(0 : ℝ), -(r / 2)] : Fin 2 → ℝ) < ![0, 0] := by
      refine Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, by simp; linarith⟩
      fin_cases i <;> simp; linarith
    exact hE.not_lt hmem hlt

/-- `[Nontrivial]` positive witness for `IsLocallyEfficient`. -/
theorem exists_nontrivial_isLocallyEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), IsLocallyEfficient Set.univ J x := by
  obtain ⟨J, x, hloc, _⟩ := exists_isLocallyEfficient_not_isEfficient
  exact ⟨J, x, hloc⟩

/-- `[Nontrivial]` negative witness for `IsLocallyWeaklyEfficient`. -/
theorem exists_nontrivial_not_isLocallyWeaklyEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), ¬ IsLocallyWeaklyEfficient Set.univ J x := by
  refine ⟨fun x ↦ ![x, x], 1, fun hloc ↦ ?_⟩
  obtain ⟨_, r, hr, hW⟩ := isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  have hmem : 1 - r / 2 ∈ Set.univ ∩ Metric.ball (1 : ℝ) r := by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, show (1 - r / 2) - 1 = -(r / 2) by ring, abs_neg,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  refine hW.not_stronglyDominates hmem fun i ↦ ?_
  fin_cases i <;> simp <;> linarith

/-- `[Nontrivial]` negative witness for `IsLocallyEfficient`. -/
theorem exists_nontrivial_not_isLocallyEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), ¬ IsLocallyEfficient Set.univ J x := by
  obtain ⟨J, x, hnot⟩ := exists_nontrivial_not_isLocallyWeaklyEfficient
  exact ⟨J, x, fun h ↦ hnot h.isLocallyWeaklyEfficient⟩

/-- `[Nontrivial]` positive witness for `IsLocallyWeaklyEfficient`. -/
theorem exists_nontrivial_isLocallyWeaklyEfficient :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), IsLocallyWeaklyEfficient Set.univ J x := by
  obtain ⟨J, x, hloc⟩ := exists_nontrivial_isLocallyEfficient
  exact ⟨J, x, hloc.isLocallyWeaklyEfficient⟩

/-- `[Nontrivial]` positive witness for `IsParetoCritical` with nonzero competing derivatives. -/
theorem exists_nontrivial_isParetoCritical :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), IsParetoCritical J x := by
  let J : ℝ → Fin 2 → ℝ := fun x ↦ ![(x - 1) ^ 2, (x + 1) ^ 2]
  have hd0 : HasDerivAt (fun y : ℝ ↦ J y 0) (-2) 0 := by
    simpa [J] using (((hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)).fun_pow 2).congr_deriv
      (by norm_num : ((2 : ℕ) : ℝ) * (id (0 : ℝ) - 1) ^ (2 - 1) * 1 = -2)
  have hd1 : HasDerivAt (fun y : ℝ ↦ J y 1) 2 0 := by
    simpa [J] using (((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).fun_pow 2).congr_deriv
      (by norm_num : ((2 : ℕ) : ℝ) * (id (0 : ℝ) + 1) ^ (2 - 1) * 1 = 2)
  refine ⟨J, 0, ![1 / 2, 1 / 2], fun i ↦ by fin_cases i <;> norm_num, by norm_num, ?_⟩
  ext
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
    zero_apply, smul_eq_mul, hd0.hasFDerivAt.fderiv, hd1.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply]
  norm_num

/-- `[Nontrivial]` negative witness for `IsParetoCritical`. -/
theorem exists_nontrivial_not_isParetoCritical :
    ∃ (J : ℝ → Fin 2 → ℝ) (x : ℝ), ¬ IsParetoCritical J x := by
  refine ⟨fun x ↦ ![x, x], 0, ?_⟩
  rintro ⟨w, _, hw_sum, hzero⟩
  have h1 := DFunLike.congr_fun hzero (1 : ℝ)
  simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul] at h1
  have hfd : ∀ i : Fin 2, fderiv ℝ (fun y : ℝ ↦ (![y, y] : Fin 2 → ℝ) i) 0 1 = 1 :=
    fun i ↦ by fin_cases i <;> simp
  simp only [hfd, mul_one] at h1
  linarith

/-- `[Nontrivial]` positive witness for `chebyshevObj` minimization. -/
theorem exists_nontrivial_isMinOn_chebyshevObj :
    ∃ (w zStar : Fin 2 → ℝ) (J : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ i, 0 < w i) ∧ IsMinOn (chebyshevObj w zStar J) (Set.Icc (0 : ℝ) 1) t := by
  obtain ⟨w, hw, hmin, _⟩ := isMinOn_chebyshevObj_parabola_arc (t := 1 / 2) (by norm_num)
  exact ⟨w, ![-1, -1], fun s ↦ ![s, 1 - s ^ 2], 1 / 2, hw, hmin⟩

/-- `[Nontrivial]` negative witness for `chebyshevObj` minimization. -/
theorem exists_nontrivial_not_isMinOn_chebyshevObj :
    ∃ (w zStar : Fin 2 → ℝ) (J : ℝ → Fin 2 → ℝ) (t : ℝ),
      (∀ i, 0 < w i) ∧ ¬ IsMinOn (chebyshevObj w zStar J) (Set.Icc (0 : ℝ) 1) t := by
  refine ⟨![1, 1], ![-1, -1], fun s ↦ ![s, s], 1,
    fun i ↦ by fin_cases i <;> norm_num, fun hmin ↦ ?_⟩
  have h0 : chebyshevObj ![1, 1] ![-1, -1] (fun s : ℝ ↦ ![s, s]) 1 ≤
      chebyshevObj ![1, 1] ![-1, -1] (fun s : ℝ ↦ ![s, s]) 0 := hmin ⟨le_rfl, zero_le_one⟩
  have hle1 : chebyshevObj ![1, 1] ![-1, -1] (fun s : ℝ ↦ ![s, s]) 0 ≤ 1 := by
    rw [chebyshevObj_le_iff]; intro i; fin_cases i <;> norm_num
  have hge2 : (2 : ℝ) ≤ chebyshevObj ![1, 1] ![-1, -1] (fun s : ℝ ↦ ![s, s]) 1 := by
    calc (2 : ℝ) = (![1, 1] : Fin 2 → ℝ) 0 * |((![(1 : ℝ), 1] : Fin 2 → ℝ) 0) -
          ((![-1, -1] : Fin 2 → ℝ) 0)| := by norm_num
      _ ≤ chebyshevObj ![1, 1] ![-1, -1] (fun s : ℝ ↦ ![s, s]) 1 :=
          le_chebyshevObj _ _ _ _ 0
  linarith

end Witnesses

end Multiobjective
