module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Defs.Filter

/-!
# Budgeted Polytopes and Bertsimas--Sim Uncertainty Sets

Core polyhedral, geometric, topological, and linear programming duality foundations of
Bertsimas--Sim budgeted polytopes and budgeted uncertainty sets over arbitrary finite index types
`ι`:

1. **Budgeted polytope (`PaperLib.Optimization.budgetPolytope`)**: definition, membership,
   emptiness, nonemptiness, zero-budget and redundant-budget regimes, monotonicity, convexity,
   closedness, compactness, boundedness, and explicit $\mathcal{H}$-polyhedron representation via
   `TauCeti.polyhedron`.
2. **Bertsimas--Sim budgeted uncertainty set (`PaperLib.Optimization.budgetedUncertaintySet`)**:
   affine parametrization, membership, nonemptiness, zero-budget and full-box regimes, convexity,
   self-convex-hull identity, compactness, monotonicity in the budget parameter, and scalar
   covariance.
3. **Extreme-point linear maximization and Bertsimas--Sim LP duality**: extreme-point attainment
   (`PaperLib.Optimization.exists_mem_extremePoints_budgetPolytope_isGreatest`), dual feasibility
   (`PaperLib.Optimization.IsBertsimasSimDualFeasible`), weak duality
   (`PaperLib.Optimization.bertsimasSim_weak_duality`), simultaneous extreme-point / dual
   attainment (`PaperLib.Optimization.exists_extremePoint_and_bertsimasSimDual_eq`), and `sSup` /
   `sInf` strong duality (`PaperLib.Optimization.sSup_budgetPolytope_eq_sInf_bertsimasSimDual`,
   `PaperLib.Optimization.sSup_budgetedUncertaintySet_eq_sInf_bertsimasSimDual`).

## Main definitions

- `PaperLib.Optimization.budgetPolytope`: the Bertsimas--Sim budgeted polytope
  `Δ_Γ = {δ : ι → ℝ | (∀ i, 0 ≤ δ i ≤ 1) ∧ ∑ i, δ i ≤ Γ}`.
- `PaperLib.Optimization.budgetedUncertaintySet`: the affine Bertsimas--Sim uncertainty set
  `U(c_lo, d, Γ) = {c_lo + d ⊙ δ | δ ∈ Δ_Γ}`.
- `PaperLib.Optimization.IsBertsimasSimDualFeasible`: LP dual feasibility predicate for
  Bertsimas--Sim budgeted maximization.

## Main results

- **Budgeted polytope**: `PaperLib.Optimization.budgetPolytope_def`,
  `PaperLib.Optimization.mem_budgetPolytope_iff`,
  `PaperLib.Optimization.zero_mem_budgetPolytope_iff`,
  `PaperLib.Optimization.budgetPolytope_eq_empty_of_lt_zero`,
  `PaperLib.Optimization.budgetPolytope_nonempty_iff`,
  `PaperLib.Optimization.budgetPolytope_zero`, `PaperLib.Optimization.budgetPolytope_of_card_le`,
  `PaperLib.Optimization.budgetPolytope_mono`, `PaperLib.Optimization.convex_budgetPolytope`,
  `PaperLib.Optimization.isClosed_budgetPolytope`, `PaperLib.Optimization.isCompact_budgetPolytope`,
  `PaperLib.Optimization.isBounded_budgetPolytope`,
  `PaperLib.Optimization.budgetPolytope_eq_polyhedron`.
- **Bertsimas--Sim budgeted uncertainty set**: `PaperLib.Optimization.budgetedUncertaintySet_def`,
  `PaperLib.Optimization.mem_budgetedUncertaintySet_iff`,
  `PaperLib.Optimization.self_mem_budgetedUncertaintySet_of_nonneg`,
  `PaperLib.Optimization.budgetedUncertaintySet_nonempty_iff`,
  `PaperLib.Optimization.budgetedUncertaintySet_zero`,
  `PaperLib.Optimization.budgetedUncertaintySet_of_card_le`,
  `PaperLib.Optimization.convex_budgetedUncertaintySet`,
  `PaperLib.Optimization.convexHull_budgetedUncertaintySet_eq_self`,
  `PaperLib.Optimization.isCompact_budgetedUncertaintySet`,
  `PaperLib.Optimization.budgetedUncertaintySet_mono_budget`,
  `PaperLib.Optimization.image_smul_budgetedUncertaintySet`.
- **Linear maximization & Bertsimas--Sim LP duality**:
  `PaperLib.Optimization.exists_mem_extremePoints_budgetPolytope_isGreatest`,
  `PaperLib.Optimization.isBertsimasSimDualFeasible_def`,
  `PaperLib.Optimization.isBertsimasSimDualFeasible_iff`,
  `PaperLib.Optimization.bertsimasSim_weak_duality`,
  `PaperLib.Optimization.exists_extremePoint_and_bertsimasSimDual_eq`,
  `PaperLib.Optimization.sSup_budgetPolytope_eq_sInf_bertsimasSimDual`,
  `PaperLib.Optimization.sSup_budgetedUncertaintySet_eq_sInf_bertsimasSimDual`.

## References

- D. Bertsimas and M. Sim, *Robust discrete optimization and network flows*, Mathematical
  Programming 98 (2003), 49--71, DOI:10.1007/s10107-003-0396-4.
- D. Bertsimas and M. Sim, *The Price of Robustness*, Operations Research 52 (2004), 35--53,
  DOI:10.1287/opre.1030.0065.
* Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng, et al., *Two-stage
  robust optimization for orienteering problem with stochastic weights*, arXiv:1701.00090 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### Budgeted polytopes -/

section BudgetPolytope

/-- The Bertsimas--Sim budgeted polytope `Δ_Γ = {δ : ι → ℝ | (∀ i, 0 ≤ δ i ≤ 1) ∧ ∑ i, δ i ≤ Γ}`
associated with a finite index set `ι` and uncertainty budget `Γ : ℝ`. -/
@[expose] def budgetPolytope (ι : Type*) [Fintype ι] (Γ : ℝ) : Set (ι → ℝ) :=
  {δ | (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧ ∑ i, δ i ≤ Γ}

lemma budgetPolytope_def (ι : Type*) [Fintype ι] (Γ : ℝ) :
    budgetPolytope ι Γ = {δ | (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧ ∑ i, δ i ≤ Γ} := rfl

private noncomputable def budgetConstraintFunctional (ι : Type*) [Fintype ι] :
    (ι ⊕ ι ⊕ Unit) → Module.Dual ℝ (ι → ℝ)
  | .inl i => LinearMap.proj i
  | .inr (.inl i) => -(LinearMap.proj i)
  | .inr (.inr ()) =>
      { toFun := fun δ ↦ -(∑ i : ι, δ i)
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
        map_smul' := fun r x ↦ by simp [← Finset.mul_sum] }

private def budgetConstraintRhs (ι : Type*) (Γ : ℝ) : (ι ⊕ ι ⊕ Unit) → ℝ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr ()) => -Γ

variable {ι : Type*} [Fintype ι]

@[grind =]
lemma mem_budgetPolytope_iff {Γ : ℝ} {δ : ι → ℝ} :
    δ ∈ budgetPolytope ι Γ ↔ (∀ i, 0 ≤ δ i ∧ δ i ≤ 1) ∧ ∑ i, δ i ≤ Γ := Iff.rfl

lemma zero_mem_budgetPolytope_iff {Γ : ℝ} : (0 : ι → ℝ) ∈ budgetPolytope ι Γ ↔ 0 ≤ Γ := by
  simp [mem_budgetPolytope_iff]

/-- If `Γ < 0`, the budgeted polytope `budgetPolytope ι Γ` is empty. -/
theorem budgetPolytope_eq_empty_of_lt_zero {Γ : ℝ} (hΓ : Γ < 0) :
    budgetPolytope ι Γ = ∅ := by
  ext δ
  simp only [mem_budgetPolytope_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hbox hsum
  have h0 : 0 ≤ ∑ i : ι, δ i := Finset.sum_nonneg fun i _ ↦ (hbox i).1
  linarith

/-- The budgeted polytope `budgetPolytope ι Γ` is nonempty if and only if `0 ≤ Γ`. -/
theorem budgetPolytope_nonempty_iff {Γ : ℝ} :
    (budgetPolytope ι Γ).Nonempty ↔ 0 ≤ Γ := by
  refine ⟨fun ⟨δ, hδ⟩ ↦ (Finset.sum_nonneg fun i _ ↦ (hδ.1 i).1).trans hδ.2,
    fun hΓ ↦ ⟨0, zero_mem_budgetPolytope_iff.mpr hΓ⟩⟩

/-- At budget `Γ = 0`, the budgeted polytope consists solely of the zero vector. -/
theorem budgetPolytope_zero : budgetPolytope ι 0 = {0} := by
  ext δ
  simp only [mem_budgetPolytope_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hbox, hsum⟩ ↦ funext fun i ↦ ?_, ?_⟩
  · have hsum0 : ∑ j : ι, δ j = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ (hbox j).1)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hbox j).1).mp hsum0 i (Finset.mem_univ i)
  · rintro rfl
    simp

/-- Whenever `Fintype.card ι ≤ Γ`, the budget constraint is redundant and `budgetPolytope ι Γ`
coincides with the unit hypercube `[0, 1]^ι`. -/
theorem budgetPolytope_of_card_le {Γ : ℝ} (hΓ : (Fintype.card ι : ℝ) ≤ Γ) :
    budgetPolytope ι Γ = {δ | ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1} := by
  ext δ
  simp only [mem_budgetPolytope_iff, Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
  intro hbox
  calc ∑ i : ι, δ i ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hbox i).2
    _ = (Fintype.card ι : ℝ) := by simp
    _ ≤ Γ := hΓ

/-- The budgeted polytope is monotone in the budget parameter `Γ`. -/
theorem budgetPolytope_mono {Γ₁ Γ₂ : ℝ} (h : Γ₁ ≤ Γ₂) :
    budgetPolytope ι Γ₁ ⊆ budgetPolytope ι Γ₂ :=
  fun _ hδ ↦ ⟨hδ.1, hδ.2.trans h⟩

/-- The budgeted polytope `budgetPolytope ι Γ` is convex. -/
theorem convex_budgetPolytope (Γ : ℝ) : Convex ℝ (budgetPolytope ι Γ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 i).1, (hy.1 i).1], by nlinarith [(hx.1 i).2, (hy.1 i).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : a * ∑ i : ι, x i ≤ a * Γ := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 : b * ∑ i : ι, y i ≤ b * Γ := mul_le_mul_of_nonneg_left hy.2 hb
    linarith [show a * Γ + b * Γ = Γ by linear_combination Γ * hab]

/-- The budgeted polytope `budgetPolytope ι Γ` is closed. -/
theorem isClosed_budgetPolytope (Γ : ℝ) : IsClosed (budgetPolytope ι Γ) := by
  have hEq : budgetPolytope ι Γ =
      (⋂ i : ι, {δ : ι → ℝ | 0 ≤ δ i ∧ δ i ≤ 1}) ∩ {δ : ι → ℝ | ∑ i : ι, δ i ≤ Γ} := by
    ext δ; simp [mem_budgetPolytope_iff]
  rw [hEq]
  refine (isClosed_iInter fun i ↦ ?_).inter ?_
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      continuous_const

/-- The budgeted polytope `budgetPolytope ι Γ` is compact. -/
theorem isCompact_budgetPolytope (Γ : ℝ) : IsCompact (budgetPolytope ι Γ) := by
  have hbox : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_budgetPolytope Γ) fun δ hδ i _ ↦ hδ.1 i

/-- The budgeted polytope `budgetPolytope ι Γ` is bounded. -/
theorem isBounded_budgetPolytope (Γ : ℝ) : Bornology.IsBounded (budgetPolytope ι Γ) :=
  (isCompact_budgetPolytope Γ).isBounded

/-- Bridge to `TauCeti.polyhedron`: `budgetPolytope ι Γ` is the polyhedron cut out by the
`2 |ι| + 1` linear inequalities `0 ≤ δ i`, `-1 ≤ -δ i`, and `-Γ ≤ -∑ i, δ i`. -/
theorem budgetPolytope_eq_polyhedron (Γ : ℝ) :
    ∃ (f : (ι ⊕ ι ⊕ Unit) → Module.Dual ℝ (ι → ℝ)) (c : (ι ⊕ ι ⊕ Unit) → ℝ),
      budgetPolytope ι Γ = TauCeti.polyhedron f c := by
  refine ⟨budgetConstraintFunctional ι, budgetConstraintRhs ι Γ, ?_⟩
  ext δ
  simp only [mem_budgetPolytope_iff, TauCeti.mem_polyhedron, Sum.forall, Unique.forall_iff]
  simp only [budgetConstraintFunctional, budgetConstraintRhs, LinearMap.proj_apply,
    LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, fun i ↦ (h1 i).2, h2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 i⟩, h3⟩⟩

end BudgetPolytope

/-! ### Bertsimas--Sim budgeted uncertainty sets -/

section BudgetedUncertaintySet

variable {ι : Type*}

private def affineMapOfBudget (c_lo d : ι → ℝ) : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) where
  toFun := fun δ i ↦ c_lo i + d i * δ i
  linear :=
    { toFun := fun δ i ↦ d i * δ i
      map_add' := fun x y ↦ funext fun i ↦ by simp [mul_add]
      map_smul' := fun r x ↦ funext fun i ↦ by simp [mul_left_comm] }
  map_vadd' := fun p v ↦ funext fun i ↦ by simp [vadd_eq_add, mul_add]; ring

private lemma continuous_affineMapOfBudget (c_lo d : ι → ℝ) :
    Continuous (fun δ : ι → ℝ ↦ fun i ↦ c_lo i + d i * δ i) :=
  continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))

variable [Fintype ι]

/-- The Bertsimas--Sim budgeted uncertainty set
`U(c_lo, d, Γ) = {c_lo + d ⊙ δ | δ ∈ budgetPolytope ι Γ}` parametrized by nominal lower vector
`c_lo`, coordinatewise deviation vector `d`, and uncertainty budget `Γ`. -/
@[expose] def budgetedUncertaintySet (c_lo d : ι → ℝ) (Γ : ℝ) : Set (ι → ℝ) :=
  (fun δ i ↦ c_lo i + d i * δ i) '' budgetPolytope ι Γ

lemma budgetedUncertaintySet_def (c_lo d : ι → ℝ) (Γ : ℝ) :
    budgetedUncertaintySet c_lo d Γ =
      (fun δ i ↦ c_lo i + d i * δ i) '' budgetPolytope ι Γ := rfl

@[grind =]
lemma mem_budgetedUncertaintySet_iff {c_lo d c : ι → ℝ} {Γ : ℝ} :
    c ∈ budgetedUncertaintySet c_lo d Γ ↔
      ∃ δ ∈ budgetPolytope ι Γ, ∀ i, c i = c_lo i + d i * δ i := by
  simp only [budgetedUncertaintySet_def, Set.mem_image]
  constructor
  · rintro ⟨δ, hδ, rfl⟩; exact ⟨δ, hδ, fun _ ↦ rfl⟩
  · rintro ⟨δ, hδ, hc⟩; exact ⟨δ, hδ, funext fun i ↦ (hc i).symm⟩

/-- For `0 ≤ Γ`, the nominal vector `c_lo` belongs to `budgetedUncertaintySet c_lo d Γ`. -/
theorem self_mem_budgetedUncertaintySet_of_nonneg (c_lo d : ι → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    c_lo ∈ budgetedUncertaintySet c_lo d Γ :=
  ⟨0, zero_mem_budgetPolytope_iff.mpr hΓ, funext fun i ↦ by simp⟩

/-- `budgetedUncertaintySet c_lo d Γ` is nonempty if and only if `0 ≤ Γ`. -/
theorem budgetedUncertaintySet_nonempty_iff (c_lo d : ι → ℝ) {Γ : ℝ} :
    (budgetedUncertaintySet c_lo d Γ).Nonempty ↔ 0 ≤ Γ := by
  simp [budgetedUncertaintySet_def, budgetPolytope_nonempty_iff]

/-- At budget `Γ = 0`, `budgetedUncertaintySet c_lo d 0` is the singleton `{c_lo}`. -/
theorem budgetedUncertaintySet_zero (c_lo d : ι → ℝ) :
    budgetedUncertaintySet c_lo d 0 = {c_lo} := by
  rw [budgetedUncertaintySet_def, budgetPolytope_zero, Set.image_singleton]
  congr 1; ext i; simp

/-- Whenever `Fintype.card ι ≤ Γ`, `budgetedUncertaintySet c_lo d Γ` is the full box image of
`[0, 1]^ι`. -/
theorem budgetedUncertaintySet_of_card_le (c_lo d : ι → ℝ) {Γ : ℝ}
    (hΓ : (Fintype.card ι : ℝ) ≤ Γ) :
    budgetedUncertaintySet c_lo d Γ =
      (fun δ : ι → ℝ ↦ fun i ↦ c_lo i + d i * δ i) ''
        {δ : ι → ℝ | ∀ i, δ i ∈ Set.Icc (0 : ℝ) 1} := by
  rw [budgetedUncertaintySet_def, budgetPolytope_of_card_le hΓ]

/-- `budgetedUncertaintySet c_lo d Γ` is convex. -/
theorem convex_budgetedUncertaintySet (c_lo d : ι → ℝ) (Γ : ℝ) :
    Convex ℝ (budgetedUncertaintySet c_lo d Γ) := by
  have hEq : budgetedUncertaintySet c_lo d Γ =
      affineMapOfBudget c_lo d '' budgetPolytope ι Γ := rfl
  rw [hEq]
  exact (convex_budgetPolytope Γ).affine_image (affineMapOfBudget c_lo d)

/-- Because `budgetedUncertaintySet c_lo d Γ` is convex, its convex hull equals itself. -/
theorem convexHull_budgetedUncertaintySet_eq_self (c_lo d : ι → ℝ) (Γ : ℝ) :
    convexHull ℝ (budgetedUncertaintySet c_lo d Γ) = budgetedUncertaintySet c_lo d Γ :=
  (convex_budgetedUncertaintySet c_lo d Γ).convexHull_eq

/-- `budgetedUncertaintySet c_lo d Γ` is compact. -/
theorem isCompact_budgetedUncertaintySet (c_lo d : ι → ℝ) (Γ : ℝ) :
    IsCompact (budgetedUncertaintySet c_lo d Γ) :=
  (isCompact_budgetPolytope Γ).image (continuous_affineMapOfBudget c_lo d)

/-- `budgetedUncertaintySet c_lo d Γ` is monotone in the budget parameter `Γ`. -/
theorem budgetedUncertaintySet_mono_budget (c_lo d : ι → ℝ) {Γ₁ Γ₂ : ℝ} (h : Γ₁ ≤ Γ₂) :
    budgetedUncertaintySet c_lo d Γ₁ ⊆ budgetedUncertaintySet c_lo d Γ₂ :=
  Set.image_mono (budgetPolytope_mono h)

/-- Scalar multiplication commutes with forming `budgetedUncertaintySet`: scaling every vector by
`μ : ℝ` scales both `c_lo` and `d` by `μ`. -/
theorem image_smul_budgetedUncertaintySet (c_lo d : ι → ℝ) (Γ μ : ℝ) :
    (fun c ↦ μ • c) '' budgetedUncertaintySet c_lo d Γ =
      budgetedUncertaintySet (μ • c_lo) (μ • d) Γ := by
  ext c
  simp only [Set.mem_image, mem_budgetedUncertaintySet_iff]
  constructor
  · rintro ⟨c', ⟨δ, hδ, hc'⟩, rfl⟩
    refine ⟨δ, hδ, fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc' i]
    ring
  · rintro ⟨δ, hδ, hc⟩
    refine ⟨fun i ↦ c_lo i + d i * δ i, ⟨δ, hδ, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hc i]
    ring

end BudgetedUncertaintySet

/-! ### Bertsimas--Sim linear programming duality -/

section BertsimasSimDuality

variable {ι : Type*}

/-- Bertsimas--Sim dual feasibility for objective coefficients `a : ι → ℝ`: multipliers `π : ℝ`
and `q : ι → ℝ` satisfy `0 ≤ π`, `0 ≤ q i`, and `a i ≤ π + q i` for all `i`. -/
@[expose] def IsBertsimasSimDualFeasible (a : ι → ℝ) (π : ℝ) (q : ι → ℝ) : Prop :=
  0 ≤ π ∧ (∀ i, 0 ≤ q i) ∧ ∀ i, a i ≤ π + q i

lemma isBertsimasSimDualFeasible_def (a : ι → ℝ) (π : ℝ) (q : ι → ℝ) :
    IsBertsimasSimDualFeasible a π q = (0 ≤ π ∧ (∀ i, 0 ≤ q i) ∧ ∀ i, a i ≤ π + q i) := rfl

@[grind =]
lemma isBertsimasSimDualFeasible_iff {a : ι → ℝ} {π : ℝ} {q : ι → ℝ} :
    IsBertsimasSimDualFeasible a π q ↔ 0 ≤ π ∧ (∀ i, 0 ≤ q i) ∧ ∀ i, a i ≤ π + q i := Iff.rfl

variable [Fintype ι]

/-- **Extreme-point attainment for linear maximization over `budgetPolytope ι Γ`**: for any
`0 ≤ Γ` and objective vector `a : ι → ℝ`, the maximum of `∑ i, a i * δ i` over
`budgetPolytope ι Γ` is attained at an extreme point `δ* ∈ (budgetPolytope ι Γ).extremePoints ℝ`. -/
theorem exists_mem_extremePoints_budgetPolytope_isGreatest {Γ : ℝ} (hΓ : 0 ≤ Γ) (a : ι → ℝ) :
    ∃ δStar ∈ (budgetPolytope ι Γ).extremePoints ℝ,
      IsGreatest ((fun δ ↦ ∑ i, a i * δ i) '' budgetPolytope ι Γ) (∑ i, a i * δStar i) := by
  let L : (ι → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.mk
      { toFun := fun δ ↦ ∑ i : ι, a i * δ i
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by simp [Finset.mul_sum, mul_left_comm] }
      (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))
  obtain ⟨δ₀, hδ₀_mem, hδ₀_max⟩ :=
    (isCompact_budgetPolytope Γ).exists_isMaxOn
      (budgetPolytope_nonempty_iff.mpr hΓ) L.continuous.continuousOn
  let F : Set (ι → ℝ) := {δ ∈ budgetPolytope ι Γ | ∀ δ' ∈ budgetPolytope ι Γ, L δ' ≤ L δ}
  have hF_exp : IsExposed ℝ (budgetPolytope ι Γ) F := fun _ ↦ ⟨L, rfl⟩
  have hF_compact : IsCompact F := hF_exp.isCompact (isCompact_budgetPolytope Γ)
  obtain ⟨δStar, hδStar_extF⟩ :=
    hF_compact.extremePoints_nonempty ⟨δ₀, hδ₀_mem, fun δ' hδ' ↦ hδ₀_max hδ'⟩
  have hδStar_F : δStar ∈ F := extremePoints_subset hδStar_extF
  refine ⟨δStar, hF_exp.isExtreme.extremePoints_subset_extremePoints hδStar_extF,
    ⟨δStar, hδStar_F.1, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  exact hδStar_F.2 δ hδ

/-- **Bertsimas--Sim weak duality**: for any `δ ∈ budgetPolytope ι Γ` and dual feasible `(π, q)`,
`∑ i, a i * δ i ≤ Γ * π + ∑ i, q i`. -/
theorem bertsimasSim_weak_duality {Γ : ℝ} {a δ : ι → ℝ} {π : ℝ} {q : ι → ℝ}
    (hδ : δ ∈ budgetPolytope ι Γ) (hdual : IsBertsimasSimDualFeasible a π q) :
    ∑ i, a i * δ i ≤ Γ * π + ∑ i, q i := by
  obtain ⟨hbox, hsum⟩ := mem_budgetPolytope_iff.mp hδ
  calc ∑ i : ι, a i * δ i
      ≤ ∑ i : ι, (π + q i) * δ i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdual.2.2 i) (hbox i).1
    _ = (∑ i : ι, δ i) * π + ∑ i : ι, q i * δ i := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_comm π]
    _ ≤ Γ * π + ∑ i : ι, q i := by
        refine add_le_add (mul_le_mul_of_nonneg_right hsum hdual.1) ?_
        exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hdual.2.1 i) (hbox i).2

/-- **Bertsimas--Sim LP strong duality with extreme-point primal attainment**: for every `0 ≤ Γ`
and `a : ι → ℝ`, there exist an extreme point `δ* ∈ (budgetPolytope ι Γ).extremePoints ℝ` and a
Bertsimas--Sim dual feasible pair `(π*, q*)` attaining zero duality gap
`∑ i, a i * δ* i = Γ * π* + ∑ i, q* i`. -/
theorem exists_extremePoint_and_bertsimasSimDual_eq {Γ : ℝ} (hΓ : 0 ≤ Γ) (a : ι → ℝ) :
    ∃ δStar ∈ (budgetPolytope ι Γ).extremePoints ℝ, ∃ πStar : ℝ, ∃ qStar : ι → ℝ,
      IsBertsimasSimDualFeasible a πStar qStar ∧
        ∑ i, a i * δStar i = Γ * πStar + ∑ i, qStar i := by
  classical
  let A : Matrix ι (Option ι) ℝ := Matrix.of fun i j ↦
    match j with
    | none => 1
    | some j' => if i = j' then 1 else 0
  let c : Option ι → ℝ := fun j ↦
    match j with
    | none => Γ
    | some _ => 1
  have hAx : ∀ (x : Option ι → ℝ) (i : ι), (A *ᵥ x) i = x none + x (some i) := fun x i ↦ by
    simp [A, Matrix.mulVec, dotProduct, Fintype.sum_option]
  have hAt : ∀ (δ : ι → ℝ),
      (Aᵀ *ᵥ δ) none = ∑ i : ι, δ i ∧ ∀ j : ι, (Aᵀ *ᵥ δ) (some j) = δ j := fun δ ↦ by
    refine ⟨?_, fun j ↦ ?_⟩ <;> simp [A, Matrix.mulVec, dotProduct]
  have hcx : ∀ x : Option ι → ℝ, c ⬝ᵥ x = Γ * x none + ∑ i : ι, x (some i) := fun x ↦ by
    simp [c, dotProduct, Fintype.sum_option]
  have hP : ∃ x : Option ι → ℝ, LinearProgramming.IsIneqPrimalFeasible A a x := by
    let x₀ : Option ι → ℝ := fun j ↦
      match j with
      | none => 0
      | some i => max (a i) 0
    refine ⟨x₀, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hAx]; simp [x₀]
    · cases j <;> simp [x₀]
  have hD : ∃ δ : ι → ℝ, LinearProgramming.IsIneqDualFeasible A c δ := by
    refine ⟨0, fun j ↦ ?_, fun _ ↦ le_rfl⟩
    cases j with
    | none => simp [hAt, c, hΓ]
    | some _ => simp [hAt, c]
  obtain ⟨xStar, δLp, hxOpt, hδOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hdualFeas : IsBertsimasSimDualFeasible a (xStar none) (fun i ↦ xStar (some i)) := by
    refine ⟨hxOpt.isIneqPrimalFeasible.nonneg none,
      fun i ↦ hxOpt.isIneqPrimalFeasible.nonneg (some i), fun i ↦ ?_⟩
    have hi := hxOpt.isIneqPrimalFeasible.le_mulVec i
    rwa [hAx] at hi
  have hδLp_mem : δLp ∈ budgetPolytope ι Γ := by
    rw [mem_budgetPolytope_iff]
    refine ⟨fun i ↦ ⟨hδOpt.isIneqDualFeasible.nonneg i, ?_⟩, ?_⟩
    · simpa [hAt, c] using hδOpt.isIneqDualFeasible.le (some i)
    · simpa [hAt, c] using hδOpt.isIneqDualFeasible.le none
  obtain ⟨δStar, hδStar_ext, hδStar_max⟩ := exists_mem_extremePoints_budgetPolytope_isGreatest hΓ a
  have hle1 : ∑ i : ι, a i * δStar i ≤ Γ * xStar none + ∑ i : ι, xStar (some i) :=
    bertsimasSim_weak_duality (extremePoints_subset hδStar_ext) hdualFeas
  have hle2 : Γ * xStar none + ∑ i : ι, xStar (some i) ≤ ∑ i : ι, a i * δStar i := by
    calc Γ * xStar none + ∑ i : ι, xStar (some i) = c ⬝ᵥ xStar := (hcx xStar).symm
      _ = a ⬝ᵥ δLp := hEq
      _ ≤ ∑ i : ι, a i * δStar i := hδStar_max.2 ⟨δLp, hδLp_mem, rfl⟩
  exact ⟨δStar, hδStar_ext, xStar none, fun i ↦ xStar (some i), hdualFeas, le_antisymm hle1 hle2⟩

/-- **Bertsimas--Sim `sSup` / `sInf` strong duality**: for `0 ≤ Γ` and `a : ι → ℝ`, the supremum of
`∑ i, a i * δ i` over `budgetPolytope ι Γ` equals the infimum of `Γ * π + ∑ i, q i` over all
Bertsimas--Sim dual feasible pairs `(π, q)`. -/
theorem sSup_budgetPolytope_eq_sInf_bertsimasSimDual {Γ : ℝ} (hΓ : 0 ≤ Γ) (a : ι → ℝ) :
    sSup ((fun δ ↦ ∑ i, a i * δ i) '' budgetPolytope ι Γ) =
      sInf ((fun pq : ℝ × (ι → ℝ) ↦ Γ * pq.1 + ∑ i, pq.2 i) ''
        {pq | IsBertsimasSimDualFeasible a pq.1 pq.2}) := by
  obtain ⟨δStar, hδStar_ext, πStar, qStar, hdual, hEq⟩ :=
    exists_extremePoint_and_bertsimasSimDual_eq hΓ a
  have hprimal : IsGreatest ((fun δ ↦ ∑ i, a i * δ i) '' budgetPolytope ι Γ)
      (∑ i, a i * δStar i) :=
    ⟨⟨δStar, extremePoints_subset hδStar_ext, rfl⟩, by
      rintro _ ⟨δ, hδ, rfl⟩
      exact (bertsimasSim_weak_duality hδ hdual).trans_eq hEq.symm⟩
  have hdualLeast : IsLeast
      ((fun pq : ℝ × (ι → ℝ) ↦ Γ * pq.1 + ∑ i, pq.2 i) ''
        {pq | IsBertsimasSimDualFeasible a pq.1 pq.2})
      (Γ * πStar + ∑ i, qStar i) :=
    ⟨⟨(πStar, qStar), hdual, rfl⟩, by
      rintro _ ⟨⟨π, q⟩, hpq, rfl⟩
      exact hEq.symm.trans_le (bertsimasSim_weak_duality (extremePoints_subset hδStar_ext) hpq)⟩
  rw [hprimal.csSup_eq, hdualLeast.csInf_eq, hEq]

/-- **Budgeted robust linear objective duality**: for `0 ≤ Γ` and vectors `c_lo, d, x : ι → ℝ`,
the worst-case linear objective `sup_{c ∈ U(c_lo, d, Γ)} ∑ i, c i * x i` equals
`∑ i, c_lo i * x i + inf_{(π, q) dual feasible for d ⊙ x} (Γ * π + ∑ i, q i)`. -/
theorem sSup_budgetedUncertaintySet_eq_sInf_bertsimasSimDual {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (c_lo d x : ι → ℝ) :
    sSup ((fun c ↦ ∑ i, c i * x i) '' budgetedUncertaintySet c_lo d Γ) =
      (∑ i, c_lo i * x i) +
        sInf ((fun pq : ℝ × (ι → ℝ) ↦ Γ * pq.1 + ∑ i, pq.2 i) ''
          {pq | IsBertsimasSimDualFeasible (fun i ↦ d i * x i) pq.1 pq.2}) := by
  have himg : (fun c ↦ ∑ i, c i * x i) '' budgetedUncertaintySet c_lo d Γ =
      ((∑ i, c_lo i * x i) + ·) ''
        ((fun δ ↦ ∑ i, (d i * x i) * δ i) '' budgetPolytope ι Γ) := by
    ext r
    simp only [Set.mem_image, mem_budgetedUncertaintySet_iff]
    constructor
    · rintro ⟨c, ⟨δ, hδ, hc⟩, rfl⟩
      refine ⟨∑ i, (d i * x i) * δ i, ⟨δ, hδ, rfl⟩, ?_⟩
      calc (∑ i, c_lo i * x i) + ∑ i, (d i * x i) * δ i
          = ∑ i, (c_lo i * x i + (d i * x i) * δ i) := (Finset.sum_add_distrib).symm
        _ = ∑ i, c i * x i := Finset.sum_congr rfl fun i _ ↦ by rw [hc i]; ring
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      refine ⟨fun i ↦ c_lo i + d i * δ i, ⟨δ, hδ, fun _ ↦ rfl⟩, ?_⟩
      calc ∑ i, (c_lo i + d i * δ i) * x i
          = ∑ i, (c_lo i * x i + (d i * x i) * δ i) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, c_lo i * x i) + ∑ i, (d i * x i) * δ i := Finset.sum_add_distrib
  rw [himg, ← sSup_budgetPolytope_eq_sInf_bertsimasSimDual hΓ (fun i ↦ d i * x i)]
  obtain ⟨δStar, _hδStar_ext, hmax⟩ :=
    exists_mem_extremePoints_budgetPolytope_isGreatest hΓ (fun i ↦ d i * x i)
  have hshift : IsGreatest
      (((∑ i, c_lo i * x i) + ·) '' ((fun δ ↦ ∑ i, (d i * x i) * δ i) '' budgetPolytope ι Γ))
      ((∑ i, c_lo i * x i) + ∑ i, (d i * x i) * δStar i) :=
    ⟨⟨_, hmax.1, rfl⟩, by
      rintro _ ⟨v, hv, rfl⟩
      exact add_le_add_right (hmax.2 hv) _⟩
  rw [hshift.csSup_eq, hmax.csSup_eq]

end BertsimasSimDuality

/-! ### Nontrivial `Fin 3` witnesses for budgeted sets and LP duality -/

section BasicWitnesses

/-- Positive and negative `Fin 3` membership witnesses for `budgetPolytope` and
`budgetedUncertaintySet`. -/
private theorem fin3_budgetPolytope_and_uncertainty_mem_witnesses :
    (![1, (1 / 2 : ℝ), 0] ∈ budgetPolytope (Fin 3) (3 / 2 : ℝ)) ∧
      (![(1 : ℝ), 1, 0] ∉ budgetPolytope (Fin 3) (3 / 2 : ℝ)) ∧
      (![(12 : ℝ), 11, 10] ∈
        budgetedUncertaintySet (fun _ : Fin 3 ↦ (10 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ)) (3 / 2 : ℝ)) ∧
      (![(12 : ℝ), 12, 12] ∉ budgetedUncertaintySet
        (fun _ : Fin 3 ↦ (10 : ℝ)) (fun _ : Fin 3 ↦ (2 : ℝ)) (3 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_budgetPolytope_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  · rw [mem_budgetPolytope_iff]
    rintro ⟨_, hsum⟩
    rw [Fin.sum_univ_three] at hsum
    norm_num at hsum
  · rw [mem_budgetedUncertaintySet_iff]
    refine ⟨![1, 1 / 2, 0], ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num⟩
  · rw [mem_budgetedUncertaintySet_iff]
    rintro ⟨δ, hδ, hc⟩
    have h0 : δ 0 = 1 := by have := hc 0; norm_num at this; linarith
    have h1 : δ 1 = 1 := by have := hc 1; norm_num at this; linarith
    have h2 : δ 2 = 1 := by have := hc 2; norm_num at this; linarith
    have hsum := hδ.2
    rw [Fin.sum_univ_three, h0, h1, h2] at hsum
    norm_num at hsum

/-- Positive and negative `Fin 3` witnesses for `IsBertsimasSimDualFeasible` together with an
explicit zero-gap Bertsimas--Sim strong-duality pair at `Γ = 3 / 2`. -/
private theorem fin3_bertsimasSimDual_witnesses :
    let a : Fin 3 → ℝ := ![4, 2, 1]
    IsBertsimasSimDualFeasible a 2 ![2, 0, 0] ∧
      ¬ IsBertsimasSimDualFeasible a 1 ![1, 0, 0] ∧
      (∑ i : Fin 3, a i * (![1, (1 / 2 : ℝ), 0] : Fin 3 → ℝ) i =
        (3 / 2 : ℝ) * 2 + ∑ i : Fin 3, (![2, 0, 0] : Fin 3 → ℝ) i) := by
  refine ⟨⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num⟩,
    fun h ↦ by have h0 := h.2.2 0; norm_num at h0,
    by rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num⟩

end BasicWitnesses

end PaperLib.Optimization
