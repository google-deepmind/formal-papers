/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Positivity

/-!
# Generalized Benders Decomposition, Infimal Value Convexity, and Capital Recovery

Reusable optimization infrastructure over `ℝ` under standard Lean axioms:

1. **General relaxation bounding**: monotonicity of infimal objective values under feasible-set
   enlargement and exactness when a relaxation minimizer lies in the original feasible set.
2. **Convexity of infimal value (recourse / marginal value) functions**: projection convexity of
   jointly convex feasible sets, convexity of the partial minimization function
   `infimalValue C f x = sInf ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C})`, and supporting affine
   optimality cuts.
3. **Generalized Benders decomposition (Geoffrion 1972)**: scenario-weighted recourse aggregation,
   Benders optimality cut validity (`IsBendersCut`, `IsBendersCutFamily`), master relaxation
   feasibility and lower bounds, cut-monotone tightening, upper-bound incumbent updates, exactness
   on tight cuts, and $\varepsilon$-optimality termination bridged directly to
   `Optimization.relativeOptimalityGap` from
   `PaperLib.Optimization.IntegerProgramming.BlockFixing`.
4. **Capital recovery factor and present-value annuity amortization**: positivity, lower bound by
   the discount rate, the present-value annuity identity, lifetime antitonicity, and amortized
   per-period investment cost.
5. **Non-vacuity and sharpness witnesses**: nontrivial one-dimensional Benders cut tightening and
   exactness witnesses, and a nonconvex-domain counterexample showing convexity of `C` is essential
   for convexity of `infimalValue C f`.

## Main declarations

- **General relaxation bounding**: `PaperLib.Optimization.csInf_le_csInf_of_relaxation`,
  `PaperLib.Optimization.isMinOn_of_relaxation_exact`,
  `PaperLib.Optimization.sInf_eq_of_relaxation_exact`,
  `PaperLib.Optimization.sInf_eq_value_of_isMinOn`.
- **Infimal value functions & supporting cuts**: `PaperLib.Optimization.infimalValue`,
  `PaperLib.Optimization.infimalValue_apply`, `PaperLib.Optimization.infimalValue_le`,
  `PaperLib.Optimization.le_infimalValue`, `PaperLib.Optimization.convex_fst_image_of_convex`,
  `PaperLib.Optimization.convexOn_infimalValue`, `PaperLib.Optimization.supportingAffine_exact`.
- **Generalized Benders decomposition**: `PaperLib.Optimization.weightedRecourse`,
  `PaperLib.Optimization.weightedRecourse_apply`, `PaperLib.Optimization.weightedRecourse_add`,
  `PaperLib.Optimization.weightedRecourse_smul_weight`,
  `PaperLib.Optimization.weightedRecourse_mono`,
  `PaperLib.Optimization.convexOn_weightedRecourse`, `PaperLib.Optimization.IsBendersCut`,
  `PaperLib.Optimization.isBendersCut_iff`, `PaperLib.Optimization.IsBendersCutFamily`,
  `PaperLib.Optimization.isBendersCutFamily_iff`,
  `PaperLib.Optimization.BendersMasterFeasible`, `PaperLib.Optimization.bendersMasterFeasible_iff`,
  `PaperLib.Optimization.bendersMasterObj`, `PaperLib.Optimization.bendersMasterObj_apply`,
  `PaperLib.Optimization.bendersMasterFeasibleSet`,
  `PaperLib.Optimization.mem_bendersMasterFeasibleSet_iff`,
  `PaperLib.Optimization.bendersMasterLowerBound`,
  `PaperLib.Optimization.bendersMasterLowerBound_apply`,
  `PaperLib.Optimization.bendersMasterFeasible_self`,
  `PaperLib.Optimization.isMinOn_bendersMaster_le_true_obj`,
  `PaperLib.Optimization.bendersMasterLowerBound_le_true_obj`,
  `PaperLib.Optimization.bendersMasterLowerBound_le_sInf_true_obj`,
  `PaperLib.Optimization.bendersMasterLowerBound_mono_cuts`,
  `PaperLib.Optimization.bendersMasterLowerBound_le_of_insert_cut`,
  `PaperLib.Optimization.bendersUpperBoundUpdate`,
  `PaperLib.Optimization.bendersUpperBoundUpdate_apply`,
  `PaperLib.Optimization.relativeOptimalityGap_eq_one_sub_div`,
  `PaperLib.Optimization.eps_optimal_of_relativeOptimalityGap_le`,
  `PaperLib.Optimization.benders_exact_of_tight_cut`.
- **Capital recovery & annuity amortization**: `PaperLib.Optimization.capitalRecoveryFactor`,
  `PaperLib.Optimization.capitalRecoveryFactor_apply`, `PaperLib.Optimization.one_lt_one_add_pow`,
  `PaperLib.Optimization.capitalRecoveryFactor_pos`,
  `PaperLib.Optimization.lt_capitalRecoveryFactor`,
  `PaperLib.Optimization.sum_capitalRecoveryFactor_discounted`,
  `PaperLib.Optimization.capitalRecoveryFactor_antitone_lifetime`,
  `PaperLib.Optimization.amortizedPeriodCost`, `PaperLib.Optimization.amortizedPeriodCost_apply`,
  `PaperLib.Optimization.amortizedPeriodCost_zero`, `PaperLib.Optimization.amortizedPeriodCost_add`,
  `PaperLib.Optimization.amortizedPeriodCost_smul`,
  `PaperLib.Optimization.amortizedPeriodCost_nonneg`,
  `PaperLib.Optimization.amortizedPeriodCost_mono_budget`,
  `PaperLib.Optimization.amortizedPeriodCost_strictMono_budget`.
- **Non-vacuity & sharpness witnesses**: `PaperLib.Optimization.exists_nontrivial_isBendersCut`,
  `PaperLib.Optimization.exists_nontrivial_not_isBendersCut`,
  `PaperLib.Optimization.exists_nontrivial_benders_cut_strict_improvement`,
  `PaperLib.Optimization.exists_nontrivial_benders_tight_cut_exact`,
  `PaperLib.Optimization.exists_nonconvex_infimalValue_not_convexOn`.

## References

- J. F. Benders, *Partitioning procedures for solving mixed-variables programming problems*,
  Numer. Math. 4 (1962), 238–252, `doi:10.1007/bf01386316`.
- A. M. Geoffrion, *Generalized Benders decomposition*,
  J. Optim. Theory Appl. 10 (1972), 237–260, `doi:10.1007/bf00934810`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  `doi:10.1515/9781400873173`.
- J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, 2nd ed., Springer (2011),
  `doi:10.1007/978-1-4614-0237-4`.
* Dongwei Zhao, Hao Wang, Jianwei Huang, Xiaojun Lin, *Virtual Energy Storage Sharing and
  Capacity Allocation*, arXiv:1907.02005 (2019) (source licensed under CC BY 4.0).
-/

public section

open Optimization (relativeOptimalityGap relativeOptimalityGap_apply
  one_sub_mul_inc_le_of_relativeOptimalityGap_le)

namespace PaperLib.Optimization

/-! ### 1. General relaxation bounding -/

section RelaxationBounding

variable {α : Type*}

/-- Enlarging the feasible set cannot increase the infimal objective value over `ℝ`, provided the
restricted feasible set is nonempty and the objective is bounded below on the relaxation. -/
theorem csInf_le_csInf_of_relaxation {S₁ S₂ : Set α} {f : α → ℝ}
    (hSub : S₁ ⊆ S₂) (hNe : S₁.Nonempty) (hBdd : BddBelow (f '' S₂)) :
    sInf (f '' S₂) ≤ sInf (f '' S₁) :=
  csInf_le_csInf hBdd (hNe.image f) (Set.image_mono hSub)

/-- If `x` minimizes `f` on a relaxation `S₂ ⊇ S₁`, then `x` minimizes `f` on `S₁`. -/
theorem isMinOn_of_relaxation_exact {S₁ S₂ : Set α} {f : α → ℝ} {x : α}
    (hSub : S₁ ⊆ S₂) (hMin : IsMinOn f S₂ x) :
    IsMinOn f S₁ x :=
  fun _ hy ↦ hMin (hSub hy)

/-- If `x ∈ S` minimizes `f : α → ℝ` on `S`, then `sInf (f '' S) = f x`. -/
theorem sInf_eq_value_of_isMinOn {S : Set α} {f : α → ℝ} {x : α}
    (hMin : IsMinOn f S x) (hx : x ∈ S) :
    sInf (f '' S) = f x := by
  refine le_antisymm ?_ ?_
  · have hBdd : BddBelow (f '' S) := ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hMin hy⟩
    exact csInf_le hBdd ⟨x, hx, rfl⟩
  · exact le_csInf ⟨f x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hMin hy)

/-- If a minimizer `x` of `f` on a relaxation `S₂ ⊇ S₁` belongs to `S₁`, then the infimal values
on `S₁` and `S₂` coincide and both equal `f x`. -/
theorem sInf_eq_of_relaxation_exact {S₁ S₂ : Set α} {f : α → ℝ} {x : α}
    (hSub : S₁ ⊆ S₂) (hMin : IsMinOn f S₂ x) (hx : x ∈ S₁) :
    sInf (f '' S₁) = sInf (f '' S₂) ∧ sInf (f '' S₁) = f x := by
  have h1 : sInf (f '' S₁) = f x :=
    sInf_eq_value_of_isMinOn (isMinOn_of_relaxation_exact hSub hMin) hx
  have h2 : sInf (f '' S₂) = f x := sInf_eq_value_of_isMinOn hMin (hSub hx)
  exact ⟨h1.trans h2.symm, h1⟩

end RelaxationBounding

/-! ### 2. Convexity of infimal value functions and supporting affine cuts -/

section InfimalValue

section InfimalValueBasic

variable {E F : Type*}

/-- The infimal (marginal / recourse) value function associated with a joint feasible set
`C ⊆ E × F` and objective `f : E × F → ℝ`, defined at `x : E` by minimizing `f (x, y)` over the
fiber `{y | (x, y) ∈ C}`. -/
@[expose] noncomputable def infimalValue (C : Set (E × F)) (f : E × F → ℝ) (x : E) : ℝ :=
  sInf ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C})

@[simp, grind =] lemma infimalValue_apply (C : Set (E × F)) (f : E × F → ℝ) (x : E) :
    infimalValue C f x = sInf ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C}) := rfl

/-- For any `(x, y) ∈ C` whose fiber objective is bounded below, `infimalValue C f x ≤ f (x, y)`. -/
theorem infimalValue_le {C : Set (E × F)} {f : E × F → ℝ} {x : E} {y : F}
    (hBdd : BddBelow ((fun y' ↦ f (x, y')) '' {y' | (x, y') ∈ C}))
    (hxy : (x, y) ∈ C) :
    infimalValue C f x ≤ f (x, y) :=
  csInf_le hBdd ⟨y, hxy, rfl⟩

/-- If the `x`-fiber of `C` is nonempty and `m ≤ f (x, y)` for all `(x, y) ∈ C`, then
`m ≤ infimalValue C f x`. -/
theorem le_infimalValue {C : Set (E × F)} {f : E × F → ℝ} {x : E} {m : ℝ}
    (hNe : {y | (x, y) ∈ C}.Nonempty) (hLe : ∀ y, (x, y) ∈ C → m ≤ f (x, y)) :
    m ≤ infimalValue C f x :=
  le_csInf (hNe.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hLe y hy)

end InfimalValueBasic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The projection of a convex subset `C ⊆ E × F` onto the first factor `E` is convex. -/
theorem convex_fst_image_of_convex {C : Set (E × F)} (hC : Convex ℝ C) :
    Convex ℝ (Prod.fst '' C) :=
  hC.linear_image (LinearMap.fst ℝ E F)

/-- Convexity of the infimal (marginal / recourse) value function: if `C ⊆ E × F` is convex,
`f : E × F → ℝ` is convex on `C`, and every nonempty fiber objective is bounded below, then
`infimalValue C f` is convex on the projected feasible domain `Prod.fst '' C`. -/
theorem convexOn_infimalValue {C : Set (E × F)} {f : E × F → ℝ}
    (hC : Convex ℝ C) (hf : ConvexOn ℝ C f)
    (hBdd : ∀ x ∈ Prod.fst '' C, BddBelow ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C})) :
    ConvexOn ℝ (Prod.fst '' C) (infimalValue C f) := by
  refine ⟨convex_fst_image_of_convex hC, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hNe₁ : ((fun y ↦ f (x₁, y)) '' {y | (x₁, y) ∈ C}).Nonempty := by
    rcases hx₁ with ⟨⟨x₁', y₁⟩, hmem, rfl⟩
    exact ⟨f (x₁', y₁), y₁, hmem, rfl⟩
  have hNe₂ : ((fun y ↦ f (x₂, y)) '' {y | (x₂, y) ∈ C}).Nonempty := by
    rcases hx₂ with ⟨⟨x₂', y₂⟩, hmem, rfl⟩
    exact ⟨f (x₂', y₂), y₂, hmem, rfl⟩
  have hxab : a • x₁ + b • x₂ ∈ Prod.fst '' C :=
    convex_fst_image_of_convex hC hx₁ hx₂ ha hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hlt₁⟩ :=
    exists_lt_of_csInf_lt hNe₁ (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hlt₂⟩ :=
    exists_lt_of_csInf_lt hNe₂ (lt_add_of_pos_right _ (half_pos hε))
  have hCombMem : (a • x₁ + b • x₂, a • y₁ + b • y₂) ∈ C := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using hC hy₁ hy₂ ha hb hab
  have hInfLe : infimalValue C f (a • x₁ + b • x₂) ≤ f (a • x₁ + b • x₂, a • y₁ + b • y₂) :=
    infimalValue_le (hBdd _ hxab) hCombMem
  have hConv := hf.2 hy₁ hy₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hConv
  have hBound : a * f (x₁, y₁) + b * f (x₂, y₂) ≤
      a * (infimalValue C f x₁ + ε / 2) + b * (infimalValue C f x₂ + ε / 2) :=
    add_le_add
      (mul_le_mul_of_nonneg_left hlt₁.le ha)
      (mul_le_mul_of_nonneg_left hlt₂.le hb)
  have hSlack : a * (infimalValue C f x₁ + ε / 2) + b * (infimalValue C f x₂ + ε / 2) ≤
      a * infimalValue C f x₁ + b * infimalValue C f x₂ + ε := by
    have hEq : a * (infimalValue C f x₁ + ε / 2) + b * (infimalValue C f x₂ + ε / 2) =
        a * infimalValue C f x₁ + b * infimalValue C f x₂ + (a + b) * (ε / 2) := by ring
    rw [hEq, hab]
    linarith
  have hFinal := le_trans (le_trans hInfLe hConv) (le_trans hBound hSlack)
  simpa [smul_eq_mul] using hFinal

end InfimalValue

/-! ### 3. Generalized Benders decomposition -/

section BendersDecomposition

section WeightedRecourse

variable {Ω X : Type*}

/-- Scenario-weighted recourse functional `x ↦ ∑ ω, w ω * q ω x`. -/
@[expose] def weightedRecourse [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) : ℝ :=
  ∑ ω : Ω, w ω * q ω x

@[simp, grind =] lemma weightedRecourse_apply [Fintype Ω] (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) :
    weightedRecourse w q x = ∑ ω : Ω, w ω * q ω x := rfl

/-- Additivity of `weightedRecourse` in the scenario recourse functions. -/
theorem weightedRecourse_add [Fintype Ω] (w : Ω → ℝ) (q₁ q₂ : Ω → X → ℝ) (x : X) :
    weightedRecourse w (fun ω y ↦ q₁ ω y + q₂ ω y) x =
      weightedRecourse w q₁ x + weightedRecourse w q₂ x := by
  simp only [weightedRecourse_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `weightedRecourse` in the scenario weights. -/
theorem weightedRecourse_smul_weight [Fintype Ω] (c : ℝ) (w : Ω → ℝ) (q : Ω → X → ℝ) (x : X) :
    weightedRecourse (fun ω ↦ c * w ω) q x = c * weightedRecourse w q x := by
  simp only [weightedRecourse_apply, mul_assoc, Finset.mul_sum]

/-- Monotonicity of `weightedRecourse` under nonnegative weights and pointwise domination. -/
theorem weightedRecourse_mono [Fintype Ω] {w : Ω → ℝ} {q₁ q₂ : Ω → X → ℝ} {x : X}
    (hw : ∀ ω, 0 ≤ w ω) (hq : ∀ ω, q₁ ω x ≤ q₂ ω x) :
    weightedRecourse w q₁ x ≤ weightedRecourse w q₂ x :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hq ω) (hw ω)

/-- If the master domain `P` is convex, every scenario weight is nonnegative, and every scenario
recourse function `q ω` is convex on `P`, then `weightedRecourse w q` is convex on `P`. -/
theorem convexOn_weightedRecourse [Fintype Ω] [AddCommGroup X] [Module ℝ X]
    {P : Set X} {w : Ω → ℝ} {q : Ω → X → ℝ}
    (hP : Convex ℝ P) (hw : ∀ ω, 0 ≤ w ω) (hq : ∀ ω, ConvexOn ℝ P (q ω)) :
    ConvexOn ℝ P (weightedRecourse w q) := by
  refine ⟨hP, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [weightedRecourse_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hω := (hq ω).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hω
  calc
    w ω * q ω (a • x + b • y) ≤ w ω * (a * q ω x + b * q ω y) :=
      mul_le_mul_of_nonneg_left hω (hw ω)
    _ = a * (w ω * q ω x) + b * (w ω * q ω y) := by ring

end WeightedRecourse

section BendersCutsAndMaster

variable {X ι ι' : Type*}

/-- A function `cut : X → ℝ` is a Benders optimality cut for the recourse value function
`v : X → ℝ` on the master domain `P : Set X` if it globally underestimates `v` on `P`. -/
@[expose] def IsBendersCut (P : Set X) (v cut : X → ℝ) : Prop :=
  ∀ x ∈ P, cut x ≤ v x

lemma isBendersCut_iff {P : Set X} {v cut : X → ℝ} :
    IsBendersCut P v cut ↔ ∀ x ∈ P, cut x ≤ v x := Iff.rfl

/-- A family of functions `cuts : ι → X → ℝ` is a valid Benders cut family for `v` on `P` if every
member is a Benders optimality cut for `v` on `P`. -/
@[expose] def IsBendersCutFamily (P : Set X) (v : X → ℝ) (cuts : ι → X → ℝ) : Prop :=
  ∀ k : ι, IsBendersCut P v (cuts k)

lemma isBendersCutFamily_iff {P : Set X} {v : X → ℝ} {cuts : ι → X → ℝ} :
    IsBendersCutFamily P v cuts ↔ ∀ k : ι, IsBendersCut P v (cuts k) := Iff.rfl

/-- A supporting affine cut `x ↦ a + L (x - x₀)` with intercept `a = v x₀` is exact at `x₀` and
is a valid Benders optimality cut for `v` on `P` whenever `a + L (x - x₀) ≤ v x` on `P`. -/
theorem supportingAffine_exact {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E → ℝ} {x₀ : E} {a : ℝ} (L : E →ₗ[ℝ] ℝ) (ha : a = v x₀) :
    a + L (x₀ - x₀) = v x₀ := by
  simp [ha]

/-- Feasibility of a master pair `(x, α) : X × ℝ` in the Benders relaxed master problem with domain
`P` and optimality cuts `cuts : ι → X → ℝ`. -/
@[expose] def BendersMasterFeasible (P : Set X) (cuts : ι → X → ℝ) (x : X) (α : ℝ) : Prop :=
  x ∈ P ∧ ∀ k : ι, cuts k x ≤ α

lemma bendersMasterFeasible_iff {P : Set X} {cuts : ι → X → ℝ} {x : X} {α : ℝ} :
    BendersMasterFeasible P cuts x α ↔ x ∈ P ∧ ∀ k : ι, cuts k x ≤ α := Iff.rfl

/-- Master-problem feasible set as a subset of `X × ℝ`. -/
@[expose] def bendersMasterFeasibleSet (P : Set X) (cuts : ι → X → ℝ) : Set (X × ℝ) :=
  {p | BendersMasterFeasible P cuts p.1 p.2}

@[simp, grind =] lemma mem_bendersMasterFeasibleSet_iff {P : Set X} {cuts : ι → X → ℝ}
    {p : X × ℝ} :
    p ∈ bendersMasterFeasibleSet P cuts ↔ BendersMasterFeasible P cuts p.1 p.2 := Iff.rfl

/-- Benders relaxed master objective `c x + α`. -/
@[expose] def bendersMasterObj (c : X → ℝ) (x : X) (α : ℝ) : ℝ := c x + α

@[simp, grind =] lemma bendersMasterObj_apply (c : X → ℝ) (x : X) (α : ℝ) :
    bendersMasterObj c x α = c x + α := rfl

/-- Optimal value (lower bound) of the Benders relaxed master problem. -/
@[expose] noncomputable def bendersMasterLowerBound
    (P : Set X) (c : X → ℝ) (cuts : ι → X → ℝ) : ℝ :=
  sInf {z | ∃ x α, BendersMasterFeasible P cuts x α ∧ z = c x + α}

@[simp, grind =] lemma bendersMasterLowerBound_apply (P : Set X) (c : X → ℝ) (cuts : ι → X → ℝ) :
    bendersMasterLowerBound P c cuts =
      sInf {z | ∃ x α, BendersMasterFeasible P cuts x α ∧ z = c x + α} := rfl

/-- If `cuts` is a valid Benders cut family for `v` on `P`, then `(x, v x)` is master-feasible for
every `x ∈ P`. -/
theorem bendersMasterFeasible_self {P : Set X} {v : X → ℝ} {cuts : ι → X → ℝ}
    (hCuts : IsBendersCutFamily P v cuts) {x : X} (hx : x ∈ P) :
    BendersMasterFeasible P cuts x (v x) :=
  ⟨hx, fun k ↦ hCuts k x hx⟩

/-- Every minimizer `(x*, α*)` of the Benders relaxed master problem provides a valid lower bound
on the true two-stage objective `c x + v x` at every `x ∈ P`, without any extra boundedness
hypothesis. -/
theorem isMinOn_bendersMaster_le_true_obj {P : Set X} {c v : X → ℝ} {cuts : ι → X → ℝ}
    {xStar : X} {αStar : ℝ}
    (hCuts : IsBendersCutFamily P v cuts)
    (hMin : IsMinOn (fun p : X × ℝ ↦ bendersMasterObj c p.1 p.2)
      (bendersMasterFeasibleSet P cuts) (xStar, αStar))
    {x : X} (hx : x ∈ P) :
    bendersMasterObj c xStar αStar ≤ c x + v x := by
  have h := isMinOn_iff.mp hMin (x, v x) (bendersMasterFeasible_self hCuts hx)
  simpa [bendersMasterObj_apply] using h

/-- When the Benders relaxed master objective values are bounded below, the master lower bound
underestimates `c x + v x` for every `x ∈ P`. -/
theorem bendersMasterLowerBound_le_true_obj {P : Set X} {c v : X → ℝ} {cuts : ι → X → ℝ}
    (hCuts : IsBendersCutFamily P v cuts)
    (hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts x α ∧ z = c x + α})
    {x : X} (hx : x ∈ P) :
    bendersMasterLowerBound P c cuts ≤ c x + v x :=
  csInf_le hBdd ⟨x, v x, bendersMasterFeasible_self hCuts hx, rfl⟩

/-- When the master problem is bounded below and `P` is nonempty, `bendersMasterLowerBound`
underestimates the true optimal value `sInf ((fun x ↦ c x + v x) '' P)`. -/
theorem bendersMasterLowerBound_le_sInf_true_obj {P : Set X} {c v : X → ℝ} {cuts : ι → X → ℝ}
    (hCuts : IsBendersCutFamily P v cuts) (hNe : P.Nonempty)
    (hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts x α ∧ z = c x + α}) :
    bendersMasterLowerBound P c cuts ≤ sInf ((fun x ↦ c x + v x) '' P) :=
  le_csInf (hNe.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact bendersMasterLowerBound_le_true_obj hCuts hBdd hx)

/-- Adding cuts (represented by a map `ι → ι'` embedding an older cut family into a richer one)
shrinks the master feasible set and monotonically raises the Benders master lower bound. -/
theorem bendersMasterLowerBound_mono_cuts {P : Set X} {c : X → ℝ}
    {cuts₁ : ι → X → ℝ} {cuts₂ : ι' → X → ℝ} (φ : ι → ι')
    (hSub : ∀ k, cuts₂ (φ k) = cuts₁ k)
    (hNe : (bendersMasterFeasibleSet P cuts₂).Nonempty)
    (hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts₁ x α ∧ z = c x + α}) :
    bendersMasterLowerBound P c cuts₁ ≤ bendersMasterLowerBound P c cuts₂ := by
  have hSetSub : {z | ∃ x α, BendersMasterFeasible P cuts₂ x α ∧ z = c x + α} ⊆
      {z | ∃ x α, BendersMasterFeasible P cuts₁ x α ∧ z = c x + α} := by
    rintro z ⟨x, α, ⟨hx, hAll⟩, rfl⟩
    refine ⟨x, α, ⟨hx, fun k ↦ ?_⟩, rfl⟩
    rw [← hSub k]
    exact hAll (φ k)
  have hNeObj : {z | ∃ x α, BendersMasterFeasible P cuts₂ x α ∧ z = c x + α}.Nonempty := by
    rcases hNe with ⟨⟨x, α⟩, hFeas⟩
    exact ⟨c x + α, x, α, hFeas, rfl⟩
  exact csInf_le_csInf hBdd hNeObj hSetSub

/-- Adding one additional cut `newCut` via `Option.elim'` monotonically raises the master lower
bound. -/
theorem bendersMasterLowerBound_le_of_insert_cut {P : Set X} {c : X → ℝ}
    {cuts : ι → X → ℝ} (newCut : X → ℝ)
    (hNe : (bendersMasterFeasibleSet P (Option.elim' newCut cuts)).Nonempty)
    (hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts x α ∧ z = c x + α}) :
    bendersMasterLowerBound P c cuts ≤
      bendersMasterLowerBound P c (Option.elim' newCut cuts) :=
  bendersMasterLowerBound_mono_cuts Option.some (fun _ ↦ rfl) hNe hBdd

/-- Exactness on a tight Benders cut: if `cuts` is a valid cut family for `v` on `P`, `(x*, α*)`
minimizes the relaxed master objective over `bendersMasterFeasibleSet P cuts` with `(x*, α*)`
feasible, and some cut `cuts k` is tight at `x*` (`cuts k x* = v x*`), then `α* = v x*` and `x*`
is a global minimizer of the true two-stage objective `x ↦ c x + v x` on `P`. -/
theorem benders_exact_of_tight_cut {P : Set X} {c v : X → ℝ} {cuts : ι → X → ℝ}
    {xStar : X} {αStar : ℝ}
    (hCuts : IsBendersCutFamily P v cuts)
    (hFeas : BendersMasterFeasible P cuts xStar αStar)
    (hMin : IsMinOn (fun p : X × ℝ ↦ bendersMasterObj c p.1 p.2)
      (bendersMasterFeasibleSet P cuts) (xStar, αStar))
    (hTight : ∃ k : ι, cuts k xStar = v xStar) :
    αStar = v xStar ∧ IsMinOn (fun x ↦ c x + v x) P xStar := by
  rcases hTight with ⟨k, hk⟩
  have hLe : v xStar ≤ αStar := by
    rw [← hk]
    exact hFeas.2 k
  have hGe : c xStar + αStar ≤ c xStar + v xStar :=
    isMinOn_bendersMaster_le_true_obj hCuts hMin hFeas.1
  have hEq : αStar = v xStar := le_antisymm (by linarith) hLe
  refine ⟨hEq, isMinOn_iff.mpr fun x hx ↦ ?_⟩
  have hBound : c xStar + αStar ≤ c x + v x :=
    isMinOn_bendersMaster_le_true_obj hCuts hMin hx
  linarith

/-- Incumbent upper-bound update rule in Benders decomposition: `min ub cand`. -/
@[expose] def bendersUpperBoundUpdate (ub cand : ℝ) : ℝ := min ub cand

@[simp, grind =] lemma bendersUpperBoundUpdate_apply (ub cand : ℝ) :
    bendersUpperBoundUpdate ub cand = min ub cand := rfl

/-- Algebraic identity `relativeOptimalityGap ub lb = 1 - lb / ub` whenever `ub ≠ 0`, reusing
`Optimization.relativeOptimalityGap` from
`PaperLib.Optimization.IntegerProgramming.BlockFixing`. -/
theorem relativeOptimalityGap_eq_one_sub_div {ub lb : ℝ} (hub : ub ≠ 0) :
    relativeOptimalityGap ub lb = 1 - lb / ub := by
  rw [relativeOptimalityGap_apply, sub_div, div_self hub]

/-- $\varepsilon$-optimality termination certificate for Benders decomposition: if the incumbent
upper bound satisfies `0 < ub`, brackets the true optimal value `lb ≤ zStar ≤ ub`, and satisfies
`relativeOptimalityGap ub lb ≤ ε`, then `(1 - ε) * ub ≤ zStar`, `ub - zStar ≤ ε * ub`, and
`0 ≤ ub - zStar`. -/
theorem eps_optimal_of_relativeOptimalityGap_le {ub lb zStar ε : ℝ}
    (hub : 0 < ub) (hLb : lb ≤ zStar) (hUb : zStar ≤ ub)
    (hGap : relativeOptimalityGap ub lb ≤ ε) :
    (1 - ε) * ub ≤ zStar ∧ ub - zStar ≤ ε * ub ∧ 0 ≤ ub - zStar := by
  have h1 : (1 - ε) * ub ≤ zStar :=
    one_sub_mul_inc_le_of_relativeOptimalityGap_le hub hLb hGap
  exact ⟨h1, by linarith, sub_nonneg.mpr hUb⟩

end BendersCutsAndMaster

end BendersDecomposition

/-! ### 4. Capital recovery factor and present-value annuity amortization -/

section CapitalRecovery

/-- Capital recovery factor
$\mathrm{CRF}(\delta, \gamma) = \delta (1 + \delta)^\gamma / ((1 + \delta)^\gamma - 1)$
for discount rate `δ` and asset lifetime `γ` years. -/
@[expose] noncomputable def capitalRecoveryFactor (δ : ℝ) (γ : ℕ) : ℝ :=
  (δ * (1 + δ) ^ γ) / ((1 + δ) ^ γ - 1)

@[simp, grind =] lemma capitalRecoveryFactor_apply (δ : ℝ) (γ : ℕ) :
    capitalRecoveryFactor δ γ = (δ * (1 + δ) ^ γ) / ((1 + δ) ^ γ - 1) := rfl

/-- For a strictly positive discount rate `0 < δ` and positive lifetime `0 < γ`, the compound
growth factor satisfies `1 < (1 + δ) ^ γ`. -/
theorem one_lt_one_add_pow {δ : ℝ} {γ : ℕ} (hδ : 0 < δ) (hγ : 0 < γ) :
    1 < (1 + δ) ^ γ :=
  one_lt_pow₀ (by linarith) hγ.ne'

/-- For `0 < δ` and `0 < γ`, the capital recovery factor is strictly positive. -/
theorem capitalRecoveryFactor_pos {δ : ℝ} {γ : ℕ} (hδ : 0 < δ) (hγ : 0 < γ) :
    0 < capitalRecoveryFactor δ γ := by
  rw [capitalRecoveryFactor_apply]
  have hPow : 1 < (1 + δ) ^ γ := one_lt_one_add_pow hδ hγ
  have hDen : 0 < (1 + δ) ^ γ - 1 := sub_pos.mpr hPow
  have hNum : 0 < δ * (1 + δ) ^ γ := mul_pos hδ (by linarith)
  exact div_pos hNum hDen

/-- For `0 < δ` and `0 < γ`, the capital recovery factor strictly exceeds the perpetuity rate
`δ`. -/
theorem lt_capitalRecoveryFactor {δ : ℝ} {γ : ℕ} (hδ : 0 < δ) (hγ : 0 < γ) :
    δ < capitalRecoveryFactor δ γ := by
  rw [capitalRecoveryFactor_apply]
  have hDen : 0 < (1 + δ) ^ γ - 1 := sub_pos.mpr (one_lt_one_add_pow hδ hγ)
  rw [lt_div_iff₀ hDen]
  nlinarith

/-- Present-value annuity identity: discounting annual payments of `capitalRecoveryFactor δ γ`
over `γ` years at rate `δ > 0` recovers unit principal `1`. -/
theorem sum_capitalRecoveryFactor_discounted {δ : ℝ} {γ : ℕ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∑ k ∈ Finset.range γ, capitalRecoveryFactor δ γ / (1 + δ) ^ (k + 1) = 1 := by
  have h1 : 0 < 1 + δ := by linarith
  have h1Ne : (1 + δ : ℝ) ≠ 0 := h1.ne'
  have hInvNe : (1 + δ)⁻¹ ≠ (1 : ℝ) := by
    intro hEq
    have hInv : 1 + δ = 1 := by
      have := congrArg Inv.inv hEq
      simpa using this
    linarith
  have hDenPos : 0 < (1 + δ) ^ γ - 1 := sub_pos.mpr (one_lt_one_add_pow hδ hγ)
  have hFactor :
      ∑ k ∈ Finset.range γ, capitalRecoveryFactor δ γ / (1 + δ) ^ (k + 1) =
        (capitalRecoveryFactor δ γ / (1 + δ)) * ∑ k ∈ Finset.range γ, ((1 + δ)⁻¹) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, inv_pow]
    field_simp [h1Ne]
  rw [hFactor, geom_sum_eq hInvNe γ, capitalRecoveryFactor_apply, inv_pow]
  have hInvSub : (1 + δ)⁻¹ - 1 = -δ / (1 + δ) := by
    field_simp [h1Ne]
    ring
  have hPowSub : ((1 + δ) ^ γ)⁻¹ - 1 = -((1 + δ) ^ γ - 1) / (1 + δ) ^ γ := by
    field_simp [pow_ne_zero γ h1Ne]
    ring
  rw [hInvSub, hPowSub]
  have hDenNe : (1 + δ) ^ γ - 1 ≠ 0 := hDenPos.ne'
  have hPowNe : (1 + δ) ^ γ ≠ 0 := pow_ne_zero γ h1Ne
  field_simp [hδ.ne', h1Ne, hDenNe, hPowNe]

/-- Lifetime antitonicity: for a fixed discount rate `δ > 0`, extending an asset's lifetime from
`γ₁ > 0` to `γ₂ ≥ γ₁` reduces or preserves its capital recovery factor. -/
theorem capitalRecoveryFactor_antitone_lifetime {δ : ℝ} {γ₁ γ₂ : ℕ}
    (hδ : 0 < δ) (hγ₁ : 0 < γ₁) (hLe : γ₁ ≤ γ₂) :
    capitalRecoveryFactor δ γ₂ ≤ capitalRecoveryFactor δ γ₁ := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hLe
  have hDen₁ : 0 < (1 + δ) ^ γ₁ - 1 := sub_pos.mpr (one_lt_one_add_pow hδ hγ₁)
  have hDen₂ : 0 < (1 + δ) ^ γ₂ - 1 := sub_pos.mpr (one_lt_one_add_pow hδ hγ₂)
  have hPowLe : (1 + δ) ^ γ₁ ≤ (1 + δ) ^ γ₂ :=
    pow_le_pow_right₀ (by linarith) hLe
  rw [capitalRecoveryFactor_apply, capitalRecoveryFactor_apply, div_le_div_iff₀ hDen₂ hDen₁]
  nlinarith

/-- Amortized per-period investment cost for discount rate `δ`, lifetime `γ`, `periodsPerYear`
sub-annual periods per year, and total capital budget `B`. -/
@[expose] noncomputable def amortizedPeriodCost (δ : ℝ) (γ : ℕ) (periodsPerYear B : ℝ) : ℝ :=
  capitalRecoveryFactor δ γ * B / periodsPerYear

@[simp, grind =] lemma amortizedPeriodCost_apply (δ : ℝ) (γ : ℕ) (periodsPerYear B : ℝ) :
    amortizedPeriodCost δ γ periodsPerYear B =
      capitalRecoveryFactor δ γ * B / periodsPerYear := rfl

/-- Zero capital budget incurs zero amortized per-period cost. -/
theorem amortizedPeriodCost_zero (δ : ℝ) (γ : ℕ) (periodsPerYear : ℝ) :
    amortizedPeriodCost δ γ periodsPerYear 0 = 0 := by
  simp [amortizedPeriodCost_apply]

/-- Additivity of `amortizedPeriodCost` in the capital budget `B`. -/
theorem amortizedPeriodCost_add (δ : ℝ) (γ : ℕ) (periodsPerYear B₁ B₂ : ℝ) :
    amortizedPeriodCost δ γ periodsPerYear (B₁ + B₂) =
      amortizedPeriodCost δ γ periodsPerYear B₁ + amortizedPeriodCost δ γ periodsPerYear B₂ := by
  simp only [amortizedPeriodCost_apply, mul_add, add_div]

/-- Positive-scalar homogeneity of `amortizedPeriodCost` in the capital budget `B`. -/
theorem amortizedPeriodCost_smul (δ : ℝ) (γ : ℕ) (periodsPerYear c B : ℝ) :
    amortizedPeriodCost δ γ periodsPerYear (c * B) =
      c * amortizedPeriodCost δ γ periodsPerYear B := by
  simp only [amortizedPeriodCost_apply]
  ring

/-- Nonnegativity of `amortizedPeriodCost` for `0 < δ`, `0 < γ`, `0 < periodsPerYear`, and
`0 ≤ B`. -/
theorem amortizedPeriodCost_nonneg {δ : ℝ} {γ : ℕ} {periodsPerYear B : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hPer : 0 < periodsPerYear) (hB : 0 ≤ B) :
    0 ≤ amortizedPeriodCost δ γ periodsPerYear B :=
  div_nonneg (mul_nonneg (capitalRecoveryFactor_pos hδ hγ).le hB) hPer.le

/-- Monotonicity of `amortizedPeriodCost` in the capital budget `B`. -/
theorem amortizedPeriodCost_mono_budget {δ : ℝ} {γ : ℕ} {periodsPerYear B₁ B₂ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hPer : 0 < periodsPerYear) (hLe : B₁ ≤ B₂) :
    amortizedPeriodCost δ γ periodsPerYear B₁ ≤ amortizedPeriodCost δ γ periodsPerYear B₂ :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLe (capitalRecoveryFactor_pos hδ hγ).le) hPer.le

/-- Strict monotonicity of `amortizedPeriodCost` in the capital budget `B`. -/
theorem amortizedPeriodCost_strictMono_budget {δ : ℝ} {γ : ℕ} {periodsPerYear B₁ B₂ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hPer : 0 < periodsPerYear) (hLt : B₁ < B₂) :
    amortizedPeriodCost δ γ periodsPerYear B₁ < amortizedPeriodCost δ γ periodsPerYear B₂ :=
  div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hLt (capitalRecoveryFactor_pos hδ hγ)) hPer

end CapitalRecovery

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `ℝ`: the zero function is a valid Benders cut for `x ↦ x ^ 2`
on `Set.Icc (0 : ℝ) 2`. -/
theorem exists_nontrivial_isBendersCut :
    ∃ cut : ℝ → ℝ, IsBendersCut (Set.Icc (0 : ℝ) 2) (fun x ↦ x ^ 2) cut :=
  ⟨fun _ ↦ 0, fun x _ ↦ sq_nonneg x⟩

/-- Negative non-vacuity witness on `ℝ`: the constant `1` fails to be a Benders cut for
`x ↦ x ^ 2` on `Set.Icc (0 : ℝ) 2`. -/
theorem exists_nontrivial_not_isBendersCut :
    ∃ cut : ℝ → ℝ, ¬ IsBendersCut (Set.Icc (0 : ℝ) 2) (fun x ↦ x ^ 2) cut := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := h 0 ⟨le_refl 0, by norm_num⟩
  norm_num at h0

/-- Concrete one-dimensional Benders witness demonstrating strict lower-bound improvement when
adding a second valid cut to a master problem with domain `[0, 2]`, first-stage cost `c x = 0`,
and convex recourse `v x = (x - 1) ^ 2 + 1`. -/
theorem exists_nontrivial_benders_cut_strict_improvement :
    let P : Set ℝ := Set.Icc (0 : ℝ) 2
    let c : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 + 1
    let cut₀ : ℝ → ℝ := fun _ ↦ 0
    let cut₁ : ℝ → ℝ := fun _ ↦ 1
    let cuts₁ : Unit → ℝ → ℝ := fun _ ↦ cut₀
    let cuts₂ : Bool → ℝ → ℝ := fun b ↦ if b then cut₁ else cut₀
    IsBendersCutFamily P v cuts₁ ∧
      IsBendersCutFamily P v cuts₂ ∧
      bendersMasterLowerBound P c cuts₁ < bendersMasterLowerBound P c cuts₂ := by
  intro P c v cut₀ cut₁ cuts₁ cuts₂
  have hCuts₁ : IsBendersCutFamily P v cuts₁ := fun _ x _ ↦ by
    dsimp [v, cuts₁, cut₀]
    positivity
  have hCuts₂ : IsBendersCutFamily P v cuts₂ := fun b x _ ↦ by
    cases b <;> dsimp [v, cuts₂, cut₀, cut₁] <;> nlinarith [sq_nonneg (x - 1)]
  have hLB₁ : bendersMasterLowerBound P c cuts₁ = 0 := by
    rw [bendersMasterLowerBound_apply]
    refine le_antisymm ?_ ?_
    · have hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts₁ x α ∧ z = c x + α} :=
        ⟨0, by
          rintro z ⟨x, α, ⟨_, hAll⟩, rfl⟩
          have h0 : (0 : ℝ) ≤ α := hAll ()
          simpa [c] using h0⟩
      exact csInf_le hBdd ⟨0, 0, ⟨⟨le_refl 0, by norm_num⟩, fun _ ↦ le_refl 0⟩, by simp [c]⟩
    · refine le_csInf ⟨0, 0, 0, ⟨⟨le_refl 0, by norm_num⟩, fun _ ↦ le_refl 0⟩, by simp [c]⟩ ?_
      rintro z ⟨x, α, ⟨_, hAll⟩, rfl⟩
      have h0 : (0 : ℝ) ≤ α := hAll ()
      simpa [c] using h0
  have hLB₂ : bendersMasterLowerBound P c cuts₂ = 1 := by
    rw [bendersMasterLowerBound_apply]
    refine le_antisymm ?_ ?_
    · have hBdd : BddBelow {z | ∃ x α, BendersMasterFeasible P cuts₂ x α ∧ z = c x + α} :=
        ⟨1, by
          rintro z ⟨x, α, ⟨_, hAll⟩, rfl⟩
          have h1 : (1 : ℝ) ≤ α := hAll true
          simpa [c] using h1⟩
      exact csInf_le hBdd
        ⟨1, 1, ⟨⟨by norm_num, by norm_num⟩, fun b ↦ by cases b <;> norm_num [cuts₂, cut₀, cut₁]⟩,
          by simp [c]⟩
    · refine le_csInf
        ⟨1, 1, 1, ⟨⟨by norm_num, by norm_num⟩, fun b ↦ by cases b <;> norm_num [cuts₂, cut₀, cut₁]⟩,
          by simp [c]⟩ ?_
      rintro z ⟨x, α, ⟨_, hAll⟩, rfl⟩
      have h1 : (1 : ℝ) ≤ α := hAll true
      simpa [c] using h1
  refine ⟨hCuts₁, hCuts₂, ?_⟩
  linarith

/-- Concrete one-dimensional Benders exactness witness: with the tight constant cut `x ↦ 1` for
`v x = (x - 1) ^ 2 + 1` on `[0, 2]`, the master minimizer `(1, 1)` certifies global optimality of
`x* = 1`. -/
theorem exists_nontrivial_benders_tight_cut_exact :
    let P : Set ℝ := Set.Icc (0 : ℝ) 2
    let c : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 + 1
    let cuts : Unit → ℝ → ℝ := fun _ _ ↦ 1
    IsBendersCutFamily P v cuts ∧
      BendersMasterFeasible P cuts 1 1 ∧
      IsMinOn (fun p : ℝ × ℝ ↦ bendersMasterObj c p.1 p.2)
        (bendersMasterFeasibleSet P cuts) (1, 1) ∧
      IsMinOn (fun x ↦ c x + v x) P 1 := by
  intro P c v cuts
  have hCuts : IsBendersCutFamily P v cuts := fun _ x _ ↦ by
    dsimp [v, cuts]
    nlinarith [sq_nonneg (x - 1)]
  have hFeas : BendersMasterFeasible P cuts 1 1 :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ le_refl 1⟩
  have hMin : IsMinOn (fun p : ℝ × ℝ ↦ bendersMasterObj c p.1 p.2)
      (bendersMasterFeasibleSet P cuts) (1, 1) := by
    rintro ⟨x, α⟩ hxy
    have h1 : (1 : ℝ) ≤ α := hxy.2 ()
    simpa [bendersMasterObj_apply, c] using h1
  have hExact := benders_exact_of_tight_cut hCuts hFeas hMin ⟨(), by norm_num [cuts, v]⟩
  exact ⟨hCuts, hFeas, hMin, hExact.2⟩

/-- Sharpness witness for `convexOn_infimalValue`: dropping convexity of the joint feasible set
`C ⊆ ℝ × ℝ` breaks convexity of `infimalValue C f` even when `f (x, y) = y` is linear and
`Prod.fst '' C = [0, 2]` is convex. Take
`C = {(x, y) | x ∈ [0, 2] ∧ (y = 1 ∨ (x = 0 ∧ y = 0) ∨ (x = 2 ∧ y = 0))}`; then
`infimalValue C f 0 = 0`, `infimalValue C f 2 = 0`, while `infimalValue C f 1 = 1`. -/
theorem exists_nonconvex_infimalValue_not_convexOn :
    ∃ (C : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ),
      Convex ℝ (Prod.fst '' C) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x ∈ Prod.fst '' C, BddBelow ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C})) ∧
      ¬ ConvexOn ℝ (Prod.fst '' C) (infimalValue C f) := by
  let C : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ (p.2 = 1 ∨ (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 0))}
  let f : ℝ × ℝ → ℝ := fun p ↦ p.2
  have hProj : Prod.fst '' C = Set.Icc (0 : ℝ) 2 := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, ⟨hx, _⟩, rfl⟩; exact hx
    · intro hx; exact ⟨(x, 1), ⟨hx, Or.inl rfl⟩, rfl⟩
  have hConvProj : Convex ℝ (Prod.fst '' C) := by
    rw [hProj]
    exact convex_Icc (0 : ℝ) 2
  have hConvF : ConvexOn ℝ Set.univ f :=
    (LinearMap.snd ℝ ℝ ℝ).convexOn convex_univ
  have hBdd : ∀ x ∈ Prod.fst '' C, BddBelow ((fun y ↦ f (x, y)) '' {y | (x, y) ∈ C}) := by
    intro x _
    refine ⟨0, ?_⟩
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    rcases hy with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [f]
  have hVal0 : infimalValue C f 0 = 0 := by
    rw [infimalValue_apply]
    refine le_antisymm ?_ ?_
    · exact csInf_le (hBdd 0 (by rw [hProj]; exact ⟨le_refl 0, by norm_num⟩))
        ⟨0, ⟨⟨le_refl 0, by norm_num⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩
    · refine le_csInf ⟨0, 0, ⟨⟨le_refl 0, by norm_num⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      rcases hy with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [f]
  have hVal2 : infimalValue C f 2 = 0 := by
    rw [infimalValue_apply]
    refine le_antisymm ?_ ?_
    · exact csInf_le (hBdd 2 (by rw [hProj]; exact ⟨by norm_num, le_refl 2⟩))
        ⟨0, ⟨⟨by norm_num, le_refl 2⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩
    · refine le_csInf ⟨0, 0, ⟨⟨by norm_num, le_refl 2⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      rcases hy with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num [f]
  have hVal1 : infimalValue C f 1 = 1 := by
    rw [infimalValue_apply]
    refine le_antisymm ?_ ?_
    · exact csInf_le (hBdd 1 (by rw [hProj]; exact ⟨by norm_num, by norm_num⟩))
        ⟨1, ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩, rfl⟩
    · refine le_csInf ⟨1, 1, ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      rcases hy with rfl | ⟨h0, _⟩ | ⟨h2, _⟩
      · norm_num [f]
      · norm_num at h0
      · norm_num at h2
  refine ⟨C, f, hConvProj, hConvF, hBdd, fun hConv ↦ ?_⟩
  have h0Mem : (0 : ℝ) ∈ Prod.fst '' C := by rw [hProj]; exact ⟨le_refl 0, by norm_num⟩
  have h2Mem : (2 : ℝ) ∈ Prod.fst '' C := by rw [hProj]; exact ⟨by norm_num, le_refl 2⟩
  have hIneq := hConv.2 h0Mem h2Mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hMid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [hMid, hVal1, hVal0, hVal2] at hIneq
  norm_num at hIneq

end Witnesses

end PaperLib.Optimization
