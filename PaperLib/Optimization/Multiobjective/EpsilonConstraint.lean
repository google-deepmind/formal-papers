module

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FinCases

/-!
# Epsilon-Constraint Scalarization and Non-Convex Completeness

This module develops Haimes–Lasdon–Wismer $\varepsilon$-constraint scalarization and Miettinen's
non-convex completeness theory for multiobjective optimization over a decision space `U`, feasible
set `S : Set U`, criterion index type `ι`, and objective map `J : U → ι → α`:

- **$\varepsilon$-constraint feasible sets**: `epsilonConstraintSet S J i₀ ε`, defined as
  `{u ∈ S | ∀ i, i ≠ i₀ → J u i ≤ ε i}`, together with feasibility inclusion, threshold congruence
  and monotonicity, self-membership `uStar ∈ epsilonConstraintSet S J i₀ (J uStar)` over
  `[LE α] [Std.Refl (· ≤ ·)]`, downward objective heredity, single-objective collapse, and
  bi-objective `Fin 2` reductions at `i₀ = 0` and `i₀ = 1`.
- **Topological, convexity, and Weierstrass permanence**: preservation of `IsClosed` and
  `IsCompact` under continuous off-`i₀` objectives into `[ClosedIicTopology α]` (without separation
  axioms on `U`), preservation of `Convex 𝕜` under convex off-`i₀` objectives, and Weierstrass
  attainment of `ε`-constraint minimizers (`exists_isMinOn_epsilonConstraintSet`).
- **Pareto efficiency, tie-breaking, completeness, and value antitonicity**: equivalence of
  `IsEfficient` and `IsWeaklyEfficient` between `epsilonConstraintSet S J i₀ ε` and `S` at feasible
  points, weak Pareto efficiency of arbitrary `ε`-constraint minimizers, full Pareto efficiency
  under uniqueness, additive tie-breaking (`∑ i, J u i`), or bi-objective lexicographic
  tie-breaking, Miettinen's non-convex completeness characterizations over `[Preorder α]` and
  `[LinearOrder α]`, and guarded optimal-value antitonicity
  (`csInf_image_epsilonConstraintSet_anti`).
- **Non-convex recovery and separation witnesses**: unique `ε`-constraint recovery of the
  non-scalarizable Pareto point `![4, 4]` on `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`, separation of
  `IsWeaklyEfficient` from `IsEfficient` under tied `ε`-constraint minimizers, and sharpness of
  `[LinearOrder α]` against non-linear partial orders in Miettinen completeness.

## Main declarations

All declarations below reside in `namespace PaperLib.Optimization.Multiobjective`:

- `epsilonConstraintSet`, `mem_epsilonConstraintSet_iff`, `epsilonConstraintSet_subset`,
  `mem_epsilonConstraintSet_self`, `epsilonConstraintSet_mono`,
  `epsilonConstraintSet_fin_two_zero`, `epsilonConstraintSet_fin_two_one`.
- `isClosed_epsilonConstraintSet`, `isCompact_epsilonConstraintSet`, `convex_epsilonConstraintSet`,
  `exists_isMinOn_epsilonConstraintSet`, `exists_isMinOn_epsilonConstraintSet_of_isCompact`.
- `isWeaklyEfficient_epsilonConstraintSet_iff`, `isEfficient_epsilonConstraintSet_iff`,
  `isWeaklyEfficient_of_isMinOn_epsilonConstraintSet`,
  `isEfficient_of_unique_isMinOn_epsilonConstraintSet`,
  `isEfficient_of_isMinOn_epsilonConstraintSet_and_sum`,
  `isEfficient_fin_two_of_isMinOn_epsilonConstraintSet_zero_and_snd_le`,
  `isMinOn_epsilonConstraintSet_self_of_isEfficient`,
  `isEfficient_iff_forall_isMinOn_epsilonConstraintSet`,
  `csInf_image_epsilonConstraintSet_anti`.
- `nonconvex_pareto_recovered_by_epsilonConstraintSet`,
  `exists_isMinOn_epsilonConstraintSet_isWeaklyEfficient_not_isEfficient`,
  `exists_isEfficient_not_isMinOn_epsilonConstraintSet_partialOrder`.

## References

* Misato Kato, Taisei Kii, Kentaro Yaji, Kikuo Fujita, *Maximum stress minimization via
  data-driven multifidelity topology design*, arXiv:2407.06746 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.Optimization.Multiobjective

open _root_.Multiobjective (IsEfficient IsWeaklyEfficient isEfficient_nonscalarizable_fin_two
  isWeaklyEfficient_of_isMinOn_coord not_isMinOn_weightedObj_nonscalarizable_fin_two weightedObj)

/-! ### Epsilon-constraint feasible set and structural reductions -/

section Structural

section LE

variable {U ι α : Type*} [LE α]

/-- The $\varepsilon$-constraint feasible set `{u ∈ S | ∀ i, i ≠ i₀ → J u i ≤ ε i}` constraining all
criteria `i ≠ i₀` by upper thresholds `ε i` while leaving the primary criterion `i₀`
unconstrained. -/
@[expose]
def epsilonConstraintSet (S : Set U) (J : U → ι → α) (i₀ : ι) (ε : ι → α) : Set U :=
  {u ∈ S | ∀ i, i ≠ i₀ → J u i ≤ ε i}

/-- Definitional equality for `PaperLib.Optimization.Multiobjective.epsilonConstraintSet`. -/
theorem epsilonConstraintSet_def (S : Set U) (J : U → ι → α) (i₀ : ι) (ε : ι → α) :
    epsilonConstraintSet S J i₀ ε = {u ∈ S | ∀ i, i ≠ i₀ → J u i ≤ ε i} := rfl

/-- Membership characterization for `PaperLib.Optimization.Multiobjective.epsilonConstraintSet`. -/
@[grind =]
theorem mem_epsilonConstraintSet_iff {S : Set U} {J : U → ι → α} {i₀ : ι} {ε : ι → α} {u : U} :
    u ∈ epsilonConstraintSet S J i₀ ε ↔ u ∈ S ∧ ∀ i, i ≠ i₀ → J u i ≤ ε i := Iff.rfl

/-- Every `ε`-constraint feasible point belongs to the ambient feasible set `S`. -/
theorem epsilonConstraintSet_subset (S : Set U) (J : U → ι → α) (i₀ : ι) (ε : ι → α) :
    epsilonConstraintSet S J i₀ ε ⊆ S := fun _ hu ↦ hu.1

/-- The `ε`-constraint feasible set over the empty feasible set is empty. -/
@[simp]
theorem epsilonConstraintSet_empty (J : U → ι → α) (i₀ : ι) (ε : ι → α) :
    epsilonConstraintSet (∅ : Set U) J i₀ ε = ∅ := by
  ext; simp [mem_epsilonConstraintSet_iff]

/-- `epsilonConstraintSet S J i₀ ε` depends on `ε` only through coordinates `i ≠ i₀`. -/
theorem epsilonConstraintSet_congr_threshold {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε ε' : ι → α} (hε : ∀ i, i ≠ i₀ → ε i = ε' i) :
    epsilonConstraintSet S J i₀ ε = epsilonConstraintSet S J i₀ ε' := by
  ext u
  simp only [mem_epsilonConstraintSet_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [hε i hi]

/-- On `[Subsingleton ι]`, `epsilonConstraintSet S J i₀ ε` coincides with `S`. -/
theorem epsilonConstraintSet_eq_self_of_subsingleton [Subsingleton ι] (S : Set U) (J : U → ι → α)
    (i₀ : ι) (ε : ι → α) : epsilonConstraintSet S J i₀ ε = S := by
  ext u
  simp only [mem_epsilonConstraintSet_iff, and_iff_left_iff_imp]
  intro _ i hi
  exact (hi (Subsingleton.elim i i₀)).elim

/-- Bi-objective reduction of `epsilonConstraintSet` at primary index `0 : Fin 2`. -/
theorem epsilonConstraintSet_fin_two_zero (S : Set U) (J : U → Fin 2 → α) (ε : Fin 2 → α) :
    epsilonConstraintSet S J 0 ε = {u ∈ S | J u 1 ≤ ε 1} := by
  ext u
  simp only [mem_epsilonConstraintSet_iff, Fin.forall_fin_two, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.2 (by decide), fun h ↦ ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ h⟩⟩

/-- Membership characterization for `epsilonConstraintSet S J 0 ε` on `Fin 2`. -/
@[simp high, grind =]
theorem mem_epsilonConstraintSet_fin_two_zero_iff {S : Set U} {J : U → Fin 2 → α}
    {ε : Fin 2 → α} {u : U} :
    u ∈ epsilonConstraintSet S J 0 ε ↔ u ∈ S ∧ J u 1 ≤ ε 1 := by
  rw [epsilonConstraintSet_fin_two_zero, Set.mem_ofPred_eq]

/-- Bi-objective reduction of `epsilonConstraintSet` at primary index `1 : Fin 2`. -/
theorem epsilonConstraintSet_fin_two_one (S : Set U) (J : U → Fin 2 → α) (ε : Fin 2 → α) :
    epsilonConstraintSet S J 1 ε = {u ∈ S | J u 0 ≤ ε 0} := by
  ext u
  simp only [mem_epsilonConstraintSet_iff, Fin.forall_fin_two, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.1 (by decide), fun h ↦ ⟨fun _ ↦ h, fun h1 ↦ (h1 rfl).elim⟩⟩

/-- Membership characterization for `epsilonConstraintSet S J 1 ε` on `Fin 2`. -/
@[simp high, grind =]
theorem mem_epsilonConstraintSet_fin_two_one_iff {S : Set U} {J : U → Fin 2 → α}
    {ε : Fin 2 → α} {u : U} :
    u ∈ epsilonConstraintSet S J 1 ε ↔ u ∈ S ∧ J u 0 ≤ ε 0 := by
  rw [epsilonConstraintSet_fin_two_one, Set.mem_ofPred_eq]

end LE

section Refl

variable {U ι α : Type*} [LE α] [Std.Refl (α := α) (· ≤ ·)]

/-- Every feasible point `uStar ∈ S` belongs to `epsilonConstraintSet S J i₀ (J uStar)`. -/
theorem mem_epsilonConstraintSet_self {S : Set U} (J : U → ι → α) (i₀ : ι) {uStar : U}
    (huStar : uStar ∈ S) : uStar ∈ epsilonConstraintSet S J i₀ (J uStar) :=
  ⟨huStar, fun _ _ ↦ refl _⟩

end Refl

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- Downward objective heredity: if `uStar ∈ epsilonConstraintSet S J i₀ ε`, `u ∈ S`, and
`J u ≤ J uStar`, then `u ∈ epsilonConstraintSet S J i₀ ε`. -/
theorem mem_epsilonConstraintSet_of_le {S : Set U} {J : U → ι → α} {i₀ : ι} {ε : ι → α}
    {u uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε) (hu : u ∈ S)
    (hle : J u ≤ J uStar) : u ∈ epsilonConstraintSet S J i₀ ε :=
  ⟨hu, fun i hi ↦ (hle i).trans (huStar.2 i hi)⟩

/-- Joint monotonicity of `epsilonConstraintSet` in the feasible set `S ⊆ S'` and off-`i₀`
thresholds `ε i ≤ ε' i`. -/
theorem epsilonConstraintSet_mono_of_forall_ne {S S' : Set U} {J : U → ι → α} {i₀ : ι}
    {ε ε' : ι → α} (hS : S ⊆ S') (hε : ∀ i, i ≠ i₀ → ε i ≤ ε' i) :
    epsilonConstraintSet S J i₀ ε ⊆ epsilonConstraintSet S' J i₀ ε' :=
  fun _ hu ↦ ⟨hS hu.1, fun i hi ↦ (hu.2 i hi).trans (hε i hi)⟩

/-- Threshold monotonicity `Monotone (epsilonConstraintSet S J i₀)`: `ε ≤ ε'` implies
`epsilonConstraintSet S J i₀ ε ⊆ epsilonConstraintSet S J i₀ ε'`. -/
theorem epsilonConstraintSet_mono {S : Set U} {J : U → ι → α} {i₀ : ι} :
    Monotone (epsilonConstraintSet S J i₀) :=
  fun _ _ hε ↦ epsilonConstraintSet_mono_of_forall_ne Set.Subset.rfl fun i _ ↦ hε i

end Preorder

end Structural

/-! ### Topological, convexity, and Weierstrass permanence -/

section TopologyAndConvexity

private lemma exists_isClosed_inter_eq_epsilonConstraintSet {U ι α : Type*} [TopologicalSpace U]
    [TopologicalSpace α] [Preorder α] [ClosedIicTopology α] {S : Set U} {J : U → ι → α}
    {i₀ : ι} {ε : ι → α} (hJ : ∀ i, i ≠ i₀ → ContinuousOn (fun u ↦ J u i) S) :
    ∃ C : Set U, IsClosed C ∧ epsilonConstraintSet S J i₀ ε = S ∩ C := by
  classical
  have hsub : ∀ i (hi : i ≠ i₀),
      ∃ C : Set U, IsClosed C ∧ (fun u ↦ J u i) ⁻¹' Set.Iic (ε i) ∩ S = C ∩ S :=
    fun i hi ↦ continuousOn_iff_isClosed.mp (hJ i hi) (Set.Iic (ε i)) isClosed_Iic
  choose C hC_closed hC_eq using hsub
  refine ⟨⋂ i, ⋂ (hi : i ≠ i₀), C i hi,
    isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ hC_closed i hi, ?_⟩
  ext u
  simp only [mem_epsilonConstraintSet_iff, Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun ⟨huS, hle⟩ ↦ ⟨huS, fun i hi ↦ ?_⟩, fun ⟨huS, hC⟩ ↦ ⟨huS, fun i hi ↦ ?_⟩⟩
  · have hmem : u ∈ (fun v ↦ J v i) ⁻¹' Set.Iic (ε i) ∩ S := ⟨hle i hi, huS⟩
    rw [hC_eq i hi] at hmem
    exact hmem.1
  · have hmem : u ∈ C i hi ∩ S := ⟨hC i hi, huS⟩
    rw [← hC_eq i hi] at hmem
    exact hmem.1

/-- Closedness of `epsilonConstraintSet S J i₀ ε` when `S` is closed and every constrained
coordinate `J · i` (`i ≠ i₀`) is continuous on `S` into `[ClosedIicTopology α]`. -/
theorem isClosed_epsilonConstraintSet {U ι α : Type*} [TopologicalSpace U] [TopologicalSpace α]
    [Preorder α] [ClosedIicTopology α] {S : Set U} {J : U → ι → α} {i₀ : ι} {ε : ι → α}
    (hS : IsClosed S) (hJ : ∀ i, i ≠ i₀ → ContinuousOn (fun u ↦ J u i) S) :
    IsClosed (epsilonConstraintSet S J i₀ ε) := by
  obtain ⟨C, hC, heq⟩ := exists_isClosed_inter_eq_epsilonConstraintSet (ε := ε) hJ
  exact heq ▸ hS.inter hC

/-- Compactness of `epsilonConstraintSet S J i₀ ε` when `S` is compact and every constrained
coordinate `J · i` (`i ≠ i₀`) is continuous on `S` into `[ClosedIicTopology α]`. -/
theorem isCompact_epsilonConstraintSet {U ι α : Type*} [TopologicalSpace U] [TopologicalSpace α]
    [Preorder α] [ClosedIicTopology α] {S : Set U} {J : U → ι → α} {i₀ : ι} {ε : ι → α}
    (hS : IsCompact S) (hJ : ∀ i, i ≠ i₀ → ContinuousOn (fun u ↦ J u i) S) :
    IsCompact (epsilonConstraintSet S J i₀ ε) := by
  obtain ⟨C, hC, heq⟩ := exists_isClosed_inter_eq_epsilonConstraintSet (ε := ε) hJ
  exact heq ▸ hS.inter_right hC

/-- Convexity of `epsilonConstraintSet S J i₀ ε` when `S` is convex and every constrained
coordinate `J · i` (`i ≠ i₀`) is convex on `S`. -/
theorem convex_epsilonConstraintSet {𝕜 U ι α : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid U] [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] [SMul 𝕜 U]
    [Module 𝕜 α] [PosSMulMono 𝕜 α] {S : Set U} {J : U → ι → α} {i₀ : ι} {ε : ι → α}
    (hS : Convex 𝕜 S) (hJ : ∀ i, i ≠ i₀ → ConvexOn 𝕜 S (fun u ↦ J u i)) :
    Convex 𝕜 (epsilonConstraintSet S J i₀ ε) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨hS hu₁.1 hu₂.1 ha hb hab, fun i hi ↦ ?_⟩
  calc J (a • u₁ + b • u₂) i ≤ a • J u₁ i + b • J u₂ i := (hJ i hi).2 hu₁.1 hu₂.1 ha hb hab
    _ ≤ a • ε i + b • ε i :=
      add_le_add (smul_le_smul_of_nonneg_left (hu₁.2 i hi) ha)
        (smul_le_smul_of_nonneg_left (hu₂.2 i hi) hb)
    _ = ε i := Convex.combo_self hab (ε i)

/-- Weierstrass attainment on `epsilonConstraintSet`: if `epsilonConstraintSet S J i₀ ε` is
compact and nonempty and `J · i₀` is continuous on it, then `J · i₀` attains a minimum on
`epsilonConstraintSet S J i₀ ε`. -/
theorem exists_isMinOn_epsilonConstraintSet {U ι α : Type*} [TopologicalSpace U]
    [TopologicalSpace α] [LinearOrder α] [ClosedIicTopology α] {S : Set U} {J : U → ι → α}
    {i₀ : ι} {ε : ι → α} (hK : IsCompact (epsilonConstraintSet S J i₀ ε))
    (hne : (epsilonConstraintSet S J i₀ ε).Nonempty)
    (hcont : ContinuousOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε)) :
    ∃ uStar ∈ epsilonConstraintSet S J i₀ ε,
      IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε) uStar :=
  hK.exists_isMinOn hne hcont

end TopologyAndConvexity

/-! ### Efficiency, tie-breaking, non-convex completeness, and value antitonicity -/

section EfficiencyAndCompleteness

section Preorder

variable {U ι α : Type*} [Preorder α]

/-- At any `uStar ∈ epsilonConstraintSet S J i₀ ε`, weak Pareto efficiency on
`epsilonConstraintSet S J i₀ ε` is equivalent to weak Pareto efficiency on `S`. -/
theorem isWeaklyEfficient_epsilonConstraintSet_iff {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε) :
    IsWeaklyEfficient (epsilonConstraintSet S J i₀ ε) J uStar ↔ IsWeaklyEfficient S J uStar := by
  refine ⟨fun h ↦ ⟨huStar.1, fun u hu hdom ↦ ?_⟩,
    fun h ↦ h.of_subset (epsilonConstraintSet_subset S J i₀ ε) huStar⟩
  exact h.not_stronglyDominates (mem_epsilonConstraintSet_of_le huStar hu hdom.le) hdom

/-- At any `uStar ∈ epsilonConstraintSet S J i₀ ε`, Pareto efficiency on
`epsilonConstraintSet S J i₀ ε` is equivalent to Pareto efficiency on `S`. -/
theorem isEfficient_epsilonConstraintSet_iff {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε) :
    IsEfficient (epsilonConstraintSet S J i₀ ε) J uStar ↔ IsEfficient S J uStar := by
  refine ⟨fun h ↦ ⟨huStar.1, fun u hu hlt ↦ ?_⟩,
    fun h ↦ h.of_subset (epsilonConstraintSet_subset S J i₀ ε) huStar⟩
  exact h.not_lt (mem_epsilonConstraintSet_of_le huStar hu hlt.le) hlt

/-- Every minimizer of `J · i₀` on `epsilonConstraintSet S J i₀ ε` is weakly Pareto efficient on
`S`. -/
theorem isWeaklyEfficient_of_isMinOn_epsilonConstraintSet {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε)
    (hmin : IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε) uStar) :
    IsWeaklyEfficient S J uStar :=
  (isWeaklyEfficient_epsilonConstraintSet_iff huStar).mp
    (isWeaklyEfficient_of_isMinOn_coord i₀ huStar hmin)

/-- Every unique minimizer of `J · i₀` on `epsilonConstraintSet S J i₀ ε` is Pareto efficient on
`S`. -/
theorem isEfficient_of_unique_isMinOn_epsilonConstraintSet {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε)
    (hmin : IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε) uStar)
    (huniq : ∀ u ∈ epsilonConstraintSet S J i₀ ε,
      IsMinOn (fun v ↦ J v i₀) (epsilonConstraintSet S J i₀ ε) u → u = uStar) :
    IsEfficient S J uStar := by
  refine ⟨huStar.1, fun u hu hlt ↦ ?_⟩
  have hu_eps : u ∈ epsilonConstraintSet S J i₀ ε :=
    mem_epsilonConstraintSet_of_le huStar hu hlt.le
  have hmin_u : IsMinOn (fun v ↦ J v i₀) (epsilonConstraintSet S J i₀ ε) u :=
    fun v hv ↦ (hlt.le i₀).trans (hmin hv)
  exact lt_irrefl (J uStar) (huniq u hu_eps hmin_u ▸ hlt)

/-- Every strict minimizer of `J · i₀` on `epsilonConstraintSet S J i₀ ε` is Pareto efficient on
`S`. -/
theorem isEfficient_of_strictMinOn_epsilonConstraintSet {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε)
    (hstrict : ∀ u ∈ epsilonConstraintSet S J i₀ ε, u ≠ uStar → J uStar i₀ < J u i₀) :
    IsEfficient S J uStar := by
  refine isEfficient_of_unique_isMinOn_epsilonConstraintSet huStar (fun u hu ↦ ?_)
    fun u hu hmin ↦ ?_
  · by_cases heq : u = uStar
    · subst heq; exact le_rfl
    · exact (hstrict u hu heq).le
  · by_contra hne
    exact not_lt_of_ge (hmin huStar) (hstrict u hu hne)

/-- Bi-objective lexicographic tie-breaking: if `uStar ∈ epsilonConstraintSet S J 0 ε` minimizes
`J · 0` on `epsilonConstraintSet S J 0 ε` and satisfies `J uStar 1 ≤ J u 1` whenever
`J u 0 ≤ J uStar 0` on `epsilonConstraintSet S J 0 ε`, then `uStar` is Pareto efficient on `S`. -/
theorem isEfficient_fin_two_of_isMinOn_epsilonConstraintSet_zero_and_snd_le {S : Set U}
    {J : U → Fin 2 → α} {ε : Fin 2 → α} {uStar : U}
    (huStar : uStar ∈ epsilonConstraintSet S J 0 ε)
    (hmin : IsMinOn (fun u ↦ J u 0) (epsilonConstraintSet S J 0 ε) uStar)
    (hsnd : ∀ u ∈ epsilonConstraintSet S J 0 ε, J u 0 ≤ J uStar 0 → J uStar 1 ≤ J u 1) :
    IsEfficient S J uStar := by
  refine ⟨huStar.1, fun u hu hlt ↦ ?_⟩
  have hu_eps : u ∈ epsilonConstraintSet S J 0 ε :=
    mem_epsilonConstraintSet_of_le huStar hu hlt.le
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
  fin_cases i
  · exact not_lt_of_ge (hmin hu_eps) hi
  · exact not_lt_of_ge (hsnd u hu_eps (hle 0)) hi

/-- Over `[Preorder α]`, `uStar` is Pareto efficient on `S` if and only if `uStar ∈ S` and for
every primary index `i₀ : ι` and `u ∈ epsilonConstraintSet S J i₀ (J uStar)` one has
`¬ J u i₀ < J uStar i₀`. -/
theorem isEfficient_iff_forall_not_lt_epsilonConstraintSet {S : Set U} {J : U → ι → α}
    {uStar : U} :
    IsEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ i₀, ∀ u ∈ epsilonConstraintSet S J i₀ (J uStar), ¬ J u i₀ < J uStar i₀ := by
  refine ⟨fun h ↦ ⟨h.mem, fun i₀ u hu hlt ↦ ?_⟩, fun ⟨huStar, hnot⟩ ↦ ⟨huStar, fun u hu hlt ↦ ?_⟩⟩
  · refine h.not_lt hu.1 (Pi.lt_def.mpr ⟨fun i ↦ ?_, i₀, hlt⟩)
    by_cases hi : i = i₀
    · subst hi; exact hlt.le
    · exact hu.2 i hi
  · obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
    exact hnot i₀ u ⟨hu, fun i _ ↦ hle i⟩ hi₀

/-- Over `[Preorder α]`, if `uStar ∈ S` minimizes `J · i₀` on
`epsilonConstraintSet S J i₀ (J uStar)` for every `i₀ : ι`, then `uStar` is Pareto efficient on
`S`. -/
theorem isEfficient_of_forall_isMinOn_epsilonConstraintSet {S : Set U} {J : U → ι → α}
    {uStar : U} (huStar : uStar ∈ S)
    (hmin : ∀ i₀, IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ (J uStar)) uStar) :
    IsEfficient S J uStar :=
  isEfficient_iff_forall_not_lt_epsilonConstraintSet.mpr
    ⟨huStar, fun i₀ _ hu ↦ not_lt_of_ge (hmin i₀ hu)⟩

end Preorder

/-- Compact-feasible Weierstrass attainment of weakly Pareto-efficient `ε`-constraint minimizers:
when `S` is compact, every `J · i` is continuous on `S`, and `epsilonConstraintSet S J i₀ ε` is
nonempty, there exists a minimizer of `J · i₀` on `epsilonConstraintSet S J i₀ ε` that is weakly
Pareto efficient on `S`. -/
theorem exists_isMinOn_epsilonConstraintSet_of_isCompact {U ι α : Type*} [TopologicalSpace U]
    [TopologicalSpace α] [LinearOrder α] [ClosedIicTopology α] {S : Set U} {J : U → ι → α}
    {i₀ : ι} {ε : ι → α} (hS : IsCompact S) (hne : (epsilonConstraintSet S J i₀ ε).Nonempty)
    (hJ : ∀ i, ContinuousOn (fun u ↦ J u i) S) :
    ∃ uStar ∈ epsilonConstraintSet S J i₀ ε,
      IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε) uStar ∧
        IsWeaklyEfficient S J uStar := by
  have hK : IsCompact (epsilonConstraintSet S J i₀ ε) :=
    isCompact_epsilonConstraintSet hS fun i _ ↦ hJ i
  obtain ⟨uStar, huStar, hmin⟩ := exists_isMinOn_epsilonConstraintSet hK hne
    ((hJ i₀).mono (epsilonConstraintSet_subset S J i₀ ε))
  exact ⟨uStar, huStar, hmin, isWeaklyEfficient_of_isMinOn_epsilonConstraintSet huStar hmin⟩

section AdditiveTieBreaking

variable {U ι α : Type*} [Fintype ι] [AddCommMonoid α] [PartialOrder α]
  [IsOrderedCancelAddMonoid α]

/-- Two-stage additive tie-breaking: if `uStar ∈ epsilonConstraintSet S J i₀ ε` minimizes `J · i₀`
on `epsilonConstraintSet S J i₀ ε` and minimizes `∑ i, J u i` over all tied Stage-1 points
`J u i₀ = J uStar i₀` in `epsilonConstraintSet S J i₀ ε`, then `uStar` is Pareto efficient on
`S`. -/
theorem isEfficient_of_isMinOn_epsilonConstraintSet_and_sum {S : Set U} {J : U → ι → α}
    {i₀ : ι} {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε)
    (hmin : IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ ε) uStar)
    (hsum : ∀ u ∈ epsilonConstraintSet S J i₀ ε, J u i₀ = J uStar i₀ →
      ∑ i, J uStar i ≤ ∑ i, J u i) :
    IsEfficient S J uStar := by
  refine ⟨huStar.1, fun u hu hlt ↦ ?_⟩
  have hu_eps : u ∈ epsilonConstraintSet S J i₀ ε :=
    mem_epsilonConstraintSet_of_le huStar hu hlt.le
  obtain ⟨hle, i₁, hi₁⟩ := Pi.lt_def.mp hlt
  have heq : J u i₀ = J uStar i₀ := le_antisymm (hle i₀) (hmin hu_eps)
  have hsum_lt : ∑ i, J u i < ∑ i, J uStar i :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₁, Finset.mem_univ i₁, hi₁⟩
  exact not_lt_of_ge (hsum u hu_eps heq) hsum_lt

/-- Hybrid sum-$\varepsilon$-constraint sufficiency: if `uStar ∈ epsilonConstraintSet S J i₀ ε`
minimizes `∑ i, J u i` over `epsilonConstraintSet S J i₀ ε`, then `uStar` is Pareto efficient on
`S`. -/
theorem isEfficient_of_isMinOn_sum_epsilonConstraintSet {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε : ι → α} {uStar : U} (huStar : uStar ∈ epsilonConstraintSet S J i₀ ε)
    (hsum : IsMinOn (fun u ↦ ∑ i, J u i) (epsilonConstraintSet S J i₀ ε) uStar) :
    IsEfficient S J uStar := by
  refine ⟨huStar.1, fun u hu hlt ↦ ?_⟩
  have hu_eps : u ∈ epsilonConstraintSet S J i₀ ε :=
    mem_epsilonConstraintSet_of_le huStar hu hlt.le
  obtain ⟨hle, i₁, hi₁⟩ := Pi.lt_def.mp hlt
  exact not_lt_of_ge (hsum hu_eps)
    (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₁, Finset.mem_univ i₁, hi₁⟩)

end AdditiveTieBreaking

section LinearOrder

variable {U ι α : Type*} [LinearOrder α]

/-- Over `[LinearOrder α]`, every Pareto-efficient point `uStar` on `S` minimizes `J · i₀` on
`epsilonConstraintSet S J i₀ (J uStar)` for every primary index `i₀ : ι`. -/
theorem isMinOn_epsilonConstraintSet_self_of_isEfficient {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsEfficient S J uStar) (i₀ : ι) :
    IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ (J uStar)) uStar := by
  intro u hu
  exact not_lt.mp
    ((isEfficient_iff_forall_not_lt_epsilonConstraintSet.mp h).2 i₀ u hu)

/-- Miettinen's non-convex completeness theorem: over `[LinearOrder α]` (so `ι → α` carries its
coordinatewise partial order), `uStar` is Pareto efficient on `S` if and only if `uStar ∈ S` and
for every `i₀ : ι`, `uStar` minimizes `J · i₀` on `epsilonConstraintSet S J i₀ (J uStar)`. -/
theorem isEfficient_iff_forall_isMinOn_epsilonConstraintSet {S : Set U} {J : U → ι → α}
    {uStar : U} :
    IsEfficient S J uStar ↔
      uStar ∈ S ∧ ∀ i₀, IsMinOn (fun u ↦ J u i₀) (epsilonConstraintSet S J i₀ (J uStar)) uStar :=
  ⟨fun h ↦ ⟨h.mem, isMinOn_epsilonConstraintSet_self_of_isEfficient h⟩,
   fun ⟨huStar, hmin⟩ ↦ isEfficient_of_forall_isMinOn_epsilonConstraintSet huStar hmin⟩

end LinearOrder

section OptimalValueAntitonicity

variable {U ι α : Type*} [ConditionallyCompleteLattice α]

/-- Off-`i₀` optimal-value antitonicity: relaxing thresholds `ε i ≤ ε' i` (`i ≠ i₀`) decreases or
preserves the infimum `sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ·)` under nonemptiness
and boundedness below. -/
theorem csInf_image_epsilonConstraintSet_anti_of_forall_ne {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε ε' : ι → α} (hε : ∀ i, i ≠ i₀ → ε i ≤ ε' i)
    (hne : (epsilonConstraintSet S J i₀ ε).Nonempty)
    (hbdd : BddBelow ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε')) :
    sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε') ≤
      sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε) :=
  csInf_le_csInf hbdd (hne.image _)
    (Set.image_mono (epsilonConstraintSet_mono_of_forall_ne Set.Subset.rfl hε))

/-- Optimal-value antitonicity: `ε ≤ ε'` implies
`sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε') ≤
sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε)` whenever `epsilonConstraintSet S J i₀ ε`
is nonempty and the relaxed objective image is bounded below. -/
theorem csInf_image_epsilonConstraintSet_anti {S : Set U} {J : U → ι → α} {i₀ : ι}
    {ε ε' : ι → α} (hε : ε ≤ ε') (hne : (epsilonConstraintSet S J i₀ ε).Nonempty)
    (hbdd : BddBelow ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε')) :
    sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε') ≤
      sInf ((fun u ↦ J u i₀) '' epsilonConstraintSet S J i₀ ε) :=
  csInf_image_epsilonConstraintSet_anti_of_forall_ne (fun i _ ↦ hε i) hne hbdd

end OptimalValueAntitonicity

end EfficiencyAndCompleteness

/-! ### Non-convex recovery and separation witnesses -/

section SeparationWitnesses

/-- Explicit evaluation of `epsilonConstraintSet` at `i₀ = 0`, `ε = ![4, 4]` on the non-convex
three-point front `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`. -/
theorem epsilonConstraintSet_nonscalarizable_fin_two_zero :
    epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 0 ![4, 4] =
      {![5, 1], ![4, 4]} := by
  ext u
  simp only [mem_epsilonConstraintSet_fin_two_zero_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    id_eq, Matrix.cons_val_one]
  constructor
  · rintro ⟨rfl | rfl | rfl, hle⟩
    · norm_num at hle
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨Or.inr (Or.inr rfl), by norm_num⟩

/-- Explicit evaluation of `epsilonConstraintSet` at `i₀ = 1`, `ε = ![4, 4]` on the non-convex
three-point front `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`. -/
theorem epsilonConstraintSet_nonscalarizable_fin_two_one :
    epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 1 ![4, 4] =
      {![1, 5], ![4, 4]} := by
  ext u
  simp only [mem_epsilonConstraintSet_fin_two_one_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    id_eq, Matrix.cons_val_zero]
  constructor
  · rintro ⟨rfl | rfl | rfl, hle⟩
    · exact Or.inl rfl
    · norm_num at hle
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by norm_num⟩
    · exact ⟨Or.inr (Or.inr rfl), by norm_num⟩

/-- On `{(1, 5), (5, 1), (4, 4)}`, `![4, 4]` minimizes `u ↦ u 0` on
`epsilonConstraintSet ... 0 ![4, 4]`. -/
theorem isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_zero :
    IsMinOn (fun u : Fin 2 → ℝ ↦ u 0)
      (epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 0 ![4, 4])
      ![4, 4] := by
  rw [epsilonConstraintSet_nonscalarizable_fin_two_zero]
  rintro u (rfl | rfl) <;> norm_num

/-- On `{(1, 5), (5, 1), (4, 4)}`, `![4, 4]` is the unique minimizer of `u ↦ u 0` on
`epsilonConstraintSet ... 0 ![4, 4]`. -/
theorem unique_isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_zero :
    ∀ u ∈ epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 0 ![4, 4],
      IsMinOn (fun v : Fin 2 → ℝ ↦ v 0)
        (epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 0 ![4, 4]) u →
        u = ![4, 4] := by
  rw [epsilonConstraintSet_nonscalarizable_fin_two_zero]
  rintro u (rfl | rfl) hmin
  · have hle : (![5, 1] : Fin 2 → ℝ) 0 ≤ (![4, 4] : Fin 2 → ℝ) 0 := hmin (by simp)
    norm_num at hle
  · rfl

/-- On `{(1, 5), (5, 1), (4, 4)}`, `![4, 4]` minimizes `u ↦ u 1` on
`epsilonConstraintSet ... 1 ![4, 4]`. -/
theorem isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_one :
    IsMinOn (fun u : Fin 2 → ℝ ↦ u 1)
      (epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 1 ![4, 4])
      ![4, 4] := by
  rw [epsilonConstraintSet_nonscalarizable_fin_two_one]
  rintro u (rfl | rfl) <;> norm_num

/-- On `{(1, 5), (5, 1), (4, 4)}`, `![4, 4]` is the unique minimizer of `u ↦ u 1` on
`epsilonConstraintSet ... 1 ![4, 4]`. -/
theorem unique_isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_one :
    ∀ u ∈ epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 1 ![4, 4],
      IsMinOn (fun v : Fin 2 → ℝ ↦ v 1)
        (epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id 1 ![4, 4]) u →
        u = ![4, 4] := by
  rw [epsilonConstraintSet_nonscalarizable_fin_two_one]
  rintro u (rfl | rfl) hmin
  · have hle : (![1, 5] : Fin 2 → ℝ) 1 ≤ (![4, 4] : Fin 2 → ℝ) 1 := hmin (by simp)
    norm_num at hle
  · rfl

/-- Benchmark recovery theorem: on `{(1, 5), (5, 1), (4, 4)} ⊆ Fin 2 → ℝ`, `![4, 4]` is Pareto
efficient and uniquely recovered as the minimizer of `u ↦ u i₀` on
`epsilonConstraintSet ... id i₀ ![4, 4]` for both primary indices `i₀ = 0` and `i₀ = 1`, yet
minimizes `weightedObj w id` for no nonnegative nonzero weight vector `w`. -/
theorem nonconvex_pareto_recovered_by_epsilonConstraintSet :
    IsEfficient ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id ![4, 4] ∧
      (∀ i₀ : Fin 2,
        ![4, 4] ∈ epsilonConstraintSet
          ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id i₀ ![4, 4] ∧
        IsMinOn (fun u : Fin 2 → ℝ ↦ u i₀)
          (epsilonConstraintSet ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id i₀ ![4, 4])
          ![4, 4] ∧
        (∀ u ∈ epsilonConstraintSet
            ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id i₀ ![4, 4],
          IsMinOn (fun v : Fin 2 → ℝ ↦ v i₀)
            (epsilonConstraintSet
              ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) id i₀ ![4, 4]) u →
            u = ![4, 4])) ∧
      ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) → (∃ i₀, 0 < w i₀) →
        ¬ IsMinOn (weightedObj w id)
          ({![1, 5], ![5, 1], ![4, 4]} : Set (Fin 2 → ℝ)) ![4, 4] := by
  refine ⟨isEfficient_nonscalarizable_fin_two, fun i₀ ↦ ?_,
    fun _ hw hw_pos ↦ not_isMinOn_weightedObj_nonscalarizable_fin_two hw hw_pos⟩
  fin_cases i₀
  · exact ⟨mem_epsilonConstraintSet_self id 0 (by simp),
      isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_zero,
      unique_isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_zero⟩
  · exact ⟨mem_epsilonConstraintSet_self id 1 (by simp),
      isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_one,
      unique_isMinOn_epsilonConstraintSet_nonscalarizable_fin_two_one⟩

/-- Explicit tied `ε`-constraint minimizer on `{(1, 1), (1, 2)} ⊆ Fin 2 → ℝ`: `![1, 2]` minimizes
`u ↦ u 0` on `epsilonConstraintSet {(1, 1), (1, 2)} id 0 ![2, 2]`. -/
private lemma isMinOn_epsilonConstraintSet_tied_witness :
    IsMinOn (fun u : Fin 2 → ℝ ↦ u 0)
      (epsilonConstraintSet ({![1, 1], ![1, 2]} : Set (Fin 2 → ℝ)) id 0 ![2, 2]) ![1, 2] := by
  rintro u hu
  obtain rfl | rfl := hu.1 <;> norm_num

/-- Separation witness showing that a non-unique `epsilonConstraintSet` minimizer is weakly Pareto
efficient (`IsWeaklyEfficient`) without necessarily being Pareto efficient (`IsEfficient`). -/
theorem exists_isMinOn_epsilonConstraintSet_isWeaklyEfficient_not_isEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (ε : Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      uStar ∈ epsilonConstraintSet S J 0 ε ∧
        IsMinOn (fun u ↦ J u 0) (epsilonConstraintSet S J 0 ε) uStar ∧
        IsWeaklyEfficient S J uStar ∧
        ¬ IsEfficient S J uStar := by
  have hmem : (![1, 2] : Fin 2 → ℝ) ∈
      epsilonConstraintSet ({![1, 1], ![1, 2]} : Set (Fin 2 → ℝ)) id 0 ![2, 2] := by
    rw [mem_epsilonConstraintSet_fin_two_zero_iff]
    exact ⟨by simp, by norm_num⟩
  refine ⟨{![1, 1], ![1, 2]}, id, ![2, 2], ![1, 2], hmem,
    isMinOn_epsilonConstraintSet_tied_witness,
    isWeaklyEfficient_of_isMinOn_epsilonConstraintSet hmem
      isMinOn_epsilonConstraintSet_tied_witness, ?_⟩
  intro h
  refine h.not_lt (u := ![1, 1]) (by simp) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, ?_⟩)
  · fin_cases i <;> norm_num
  · norm_num

/-- Sharpness counterexample showing `[LinearOrder α]` in
`isMinOn_epsilonConstraintSet_self_of_isEfficient` cannot be weakened to `[PartialOrder α]`: for
`α = Fin 2 → ℝ` with coordinatewise partial order and `ι = Fin 1`, `![0, 1]` is Pareto efficient on
`{![0, 1], ![1, 0]}` yet does not satisfy `![0, 1] ≤ ![1, 0]` on `epsilonConstraintSet`. -/
theorem exists_isEfficient_not_isMinOn_epsilonConstraintSet_partialOrder :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 1 → (Fin 2 → ℝ)) (uStar : Fin 2 → ℝ),
      IsEfficient S J uStar ∧
        ¬ IsMinOn (fun u ↦ J u 0) (epsilonConstraintSet S J 0 (J uStar)) uStar := by
  refine ⟨{![0, 1], ![1, 0]}, fun u _ ↦ u, ![0, 1], ⟨by simp, ?_⟩, ?_⟩
  · rintro u (rfl | rfl) hlt
    · exact lt_irrefl _ hlt
    · have hle := (Pi.lt_def.mp hlt).1 0 0
      norm_num at hle
  · intro hmin
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈
        epsilonConstraintSet ({![0, 1], ![1, 0]} : Set (Fin 2 → ℝ))
          (fun u (_ : Fin 1) ↦ u) 0 (fun _ ↦ ![0, 1]) := by
      rw [epsilonConstraintSet_eq_self_of_subsingleton]
      simp
    have hle := hmin hmem 1
    norm_num at hle

end SeparationWitnesses

end PaperLib.Optimization.Multiobjective
