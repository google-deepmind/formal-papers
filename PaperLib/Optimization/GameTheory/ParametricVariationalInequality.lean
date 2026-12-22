module

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import TauCeti.Analysis.Convex.Strong

/-!
# Parametric Variational Inequalities, Dafermos Sensitivity, and Convex Optimization Bridges

Extends `PaperLib.Optimization.GameTheory.VariationalInequality` and `ConcaveGame` with:
1. **Parametric VI solution sets & unique selection**: `viSolSet`, `IsParametricVISol`,
   `IsUniqueParametricVISol`, closedness/compactness, `∃!` equivalences, and parametric
   Lions–Stampacchia / Hartman–Stampacchia unique existence.
2. **Dafermos sensitivity & Berge continuity**: `α * ‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖`,
   `‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖ / α`, `LipschitzOnWith`/`LipschitzWith` with modulus `L_x / α`,
   strong-monotonicity continuity, and compact-domain Berge-style continuity.
3. **Convex & concave optimization VI bridges**: constrained extrema ↔ `VI(K, g)` / `VI(K, -g)`,
   gradient monotonicity hierarchy, and unique extrema on compact and complete convex domains.
4. **Product-set, multi-block, and affine VIs**: componentwise decomposition on `piLpStrategySet`
   and `blockProductSet` (`EuclideanSpace ℝ (ι × κ)` via `blockSlice`), coercive affine operators
   `G(x, y) = A y + b x`, and metric projection `G(x, y) = y - x`.
5. **Nontrivial witnesses**: `1`-Lipschitz projections onto `[0, 1] ⊆ ℝ` (`unitIntervalProj`,
   non-differentiable at `0, 1`) and `Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`
   (`unitBallProj`, non-differentiable at `(1, 0)`), plus sharpness witnesses `G(x, y) = 0` and
   `G(x, y) = x` on `[-1, 1]` refuting uniqueness, continuity, and Lipschitz sensitivity at `α = 0`.

## Main declarations

- `GameTheory.viSolSet`, `GameTheory.IsParametricVISol`, `GameTheory.IsUniqueParametricVISol`,
  `GameTheory.isClosed_viSolSet`, `GameTheory.isCompact_viSolSet`,
  `GameTheory.isUniqueParametricVISol_iff_existsUnique`,
  `GameTheory.exists_isUniqueParametricVISol_iff_existsUnique_isParametricVISol`,
  `GameTheory.existsUnique_of_stronglyMonotoneOn`,
  `GameTheory.existsUnique_of_compact_convex_strictlyMonotoneOn`.
- `GameTheory.mul_norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone`,
  `GameTheory.norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone`,
  `GameTheory.norm_sub_le_of_isParametricVISol_of_stronglyMonotone`,
  `GameTheory.lipschitzOnWith_of_isParametricVISol_of_stronglyMonotone`,
  `GameTheory.lipschitzWith_of_isParametricVISol_of_stronglyMonotone`,
  `GameTheory.continuousOn_of_isParametricVISol_of_stronglyMonotone`,
  `GameTheory.continuousOn_of_isUniqueParametricVISol_of_compact`,
  `GameTheory.continuous_of_isUniqueParametricVISol_of_compact`,
  `GameTheory.continuousOn_of_isParametricVISol_of_compact_strictlyMonotoneOn`.
- `GameTheory.isMaxOn_iff_isVariationalInequalitySol_of_concaveOn`,
  `GameTheory.mem_and_isMaxOn_iff_isVariationalInequalitySol_of_concaveOn`,
  `GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn`,
  `GameTheory.mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn`,
  `GameTheory.isStronglyMonotoneOperatorOn_grad_of_strongConvexOn`,
  `GameTheory.isMonotoneOperatorOn_grad_of_convexOn`,
  `GameTheory.isStrictlyMonotoneOperatorOn_grad_of_strictConvexOn`,
  `GameTheory.isStronglyMonotoneOperatorOn_neg_grad_of_strongConcaveOn`,
  `GameTheory.existsUnique_isMaxOn_of_compact_strictConcaveOn`,
  `GameTheory.existsUnique_isMinOn_of_compact_strictConvexOn`,
  `GameTheory.existsUnique_isMaxOn_of_complete_strongConcaveOn`,
  `GameTheory.existsUnique_isMinOn_of_complete_strongConvexOn`.
- `GameTheory.isVariationalInequalitySol_piLpStrategySet_iff`,
  `GameTheory.isStronglyMonotoneOperatorOn_piLpStrategySet_of_coord`, `GameTheory.blockSlice`,
  `GameTheory.blockProductSet`, `GameTheory.inner_euclideanSpace_prod_eq_sum_blockSlice`,
  `GameTheory.isVariationalInequalitySol_blockProductSet_iff`,
  `GameTheory.isStronglyMonotoneOperatorOn_affine`,
  `GameTheory.existsUnique_isParametricVISol_affine`,
  `GameTheory.norm_sub_le_of_isParametricVISol_affine`,
  `GameTheory.lipschitzOnWith_of_isParametricVISol_affine`,
  `GameTheory.lipschitzWith_of_isParametricVISol_affine`,
  `GameTheory.isUniqueParametricVISol_sub_id_hilbertProjection`.
- `GameTheory.unitIntervalProj`, `GameTheory.isUniqueParametricVISol_Icc_sub_id`,
  `GameTheory.lipschitzWith_one_unitIntervalProj`,
  `GameTheory.not_differentiableAt_unitIntervalProj_zero`,
  `GameTheory.not_differentiableAt_unitIntervalProj_one`,
  `GameTheory.not_isParametricVISol_Icc_sub_id_const_two`, `GameTheory.unitBallProj`,
  `GameTheory.isUniqueParametricVISol_closedBall_sub_id`,
  `GameTheory.lipschitzWith_one_unitBallProj`,
  `GameTheory.not_differentiableAt_unitBallProj_single_zero`,
  `GameTheory.not_isUniqueParametricVISol_Icc_zero`,
  `GameTheory.not_exists_isUniqueParametricVISol_Icc_const_param`,
  `GameTheory.not_continuousAt_zero_of_isParametricVISol_Icc_const_param`.

## References

* Devansh Jalota, Jessica Lazarus, Alexandre Bayen, Marco Pavone, *Credit-Based Congestion
  Pricing: Equilibrium Properties and Optimal Scheme Design*, arXiv:2210.15907 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace GameTheory

/-! ### Parametric VI Solution Sets and Unique Selection -/

section ParametricVISolutionSet

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Solution set `{y | IsVariationalInequalitySol K G y}` of `VI(K, G)`. -/
def viSolSet (K : Set F) (G : F → F) : Set F := {y | IsVariationalInequalitySol K G y}

/-- Definitional equality for `GameTheory.viSolSet`. -/
theorem viSolSet_def (K : Set F) (G : F → F) :
    viSolSet K G = {y | IsVariationalInequalitySol K G y} := rfl

section ViSolSetAPI
variable {K : Set F} {G : F → F} {y : F}

@[simp, grind =]
theorem mem_viSolSet_iff : y ∈ viSolSet K G ↔ IsVariationalInequalitySol K G y := Iff.rfl

/-- Every point of `viSolSet K G` lies in `K`. -/
theorem viSolSet_subset : viSolSet K G ⊆ K := fun _ hy ↦ hy.mem

/-- If `K` is closed and `G` is continuous on `K`, then `viSolSet K G` is closed. -/
theorem isClosed_viSolSet (hclosed : IsClosed K) (hG : ContinuousOn G K) :
    IsClosed (viSolSet K G) := by
  have heq : viSolSet K G =
      Subtype.val '' (⋂ z : ↥K, {y : ↥K | 0 ≤ inner ℝ (G y.val) (z.val - y.val)}) := by
    ext z; simp only [mem_viSolSet_iff, isVariationalInequalitySol_iff, Set.mem_image,
      Set.mem_iInter, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨z, hz, fun w ↦ h w.val w.property, rfl⟩,
      fun ⟨_, hw, h, hwy⟩ ↦ hwy ▸ ⟨hw, fun w hw' ↦ h ⟨w, hw'⟩⟩⟩
  rw [heq]
  exact hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ <| isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuousOn_iff_continuous_domRestrict.mp hG).inner
      (continuous_const.sub continuous_subtypeVal))

/-- If `K` is compact and `G` is continuous on `K`, then `viSolSet K G` is compact. -/
theorem isCompact_viSolSet (hcomp : IsCompact K) (hG : ContinuousOn G K) :
    IsCompact (viSolSet K G) := isCompact_setOf_isVariationalInequalitySol hcomp hG

/-- Characterization of singleton variational inequality solution sets. -/
theorem viSolSet_eq_singleton_iff :
    viSolSet K G = {y} ↔
      IsVariationalInequalitySol K G y ∧ ∀ z, IsVariationalInequalitySol K G z → z = y := by
  rw [Set.eq_singleton_iff_unique_mem]; simp only [mem_viSolSet_iff]

/-- If `G` is strictly monotone on `K` and `y` solves `VI(K, G)`, then `viSolSet K G = {y}`. -/
theorem viSolSet_eq_singleton_of_isStrictlyMonotoneOperatorOn
    (hstrict : IsStrictlyMonotoneOperatorOn K G) (hy : IsVariationalInequalitySol K G y) :
    viSolSet K G = {y} :=
  viSolSet_eq_singleton_iff.mpr
    ⟨hy, fun _ hz ↦ eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hz hy⟩

end ViSolSetAPI

/-- A map `yStar : E → F` solves `(K, G)` if `yStar x` solves `VI(K, G x)` for all `x : E`. -/
def IsParametricVISol (K : Set F) (G : E → F → F) (yStar : E → F) : Prop :=
  ∀ x, IsVariationalInequalitySol K (G x) (yStar x)

/-- Definitional equality for `GameTheory.IsParametricVISol`. -/
theorem isParametricVISol_def (K : Set F) (G : E → F → F) (yStar : E → F) :
    IsParametricVISol K G yStar = (∀ x, IsVariationalInequalitySol K (G x) (yStar x)) := rfl

/-- A map `yStar : E → F` is the unique parametric VI solution for `(K, G)` if
`viSolSet K (G x) = {yStar x}` for every `x : E`. -/
def IsUniqueParametricVISol (K : Set F) (G : E → F → F) (yStar : E → F) : Prop :=
  ∀ x, viSolSet K (G x) = {yStar x}

/-- Definitional equality for `GameTheory.IsUniqueParametricVISol`. -/
theorem isUniqueParametricVISol_def (K : Set F) (G : E → F → F) (yStar : E → F) :
    IsUniqueParametricVISol K G yStar = (∀ x, viSolSet K (G x) = {yStar x}) := rfl

section ParametricAPI
variable {K : Set F} {G : E → F → F} {yStar yAlt : E → F}

@[simp, grind =]
theorem isParametricVISol_iff :
    IsParametricVISol K G yStar ↔ ∀ x, IsVariationalInequalitySol K (G x) (yStar x) := Iff.rfl

/-- Every value of a parametric VI solution belongs to `K`. -/
theorem IsParametricVISol.mem (h : IsParametricVISol K G yStar) (x : E) : yStar x ∈ K := (h x).mem

/-- Every value `yStar x` satisfies `0 ≤ inner ℝ (G x (yStar x)) (z - yStar x)` for `z ∈ K`. -/
theorem IsParametricVISol.inner_nonneg (h : IsParametricVISol K G yStar) (x : E) {z : F}
    (hz : z ∈ K) : 0 ≤ inner ℝ (G x (yStar x)) (z - yStar x) := (h x).inner_nonneg hz

@[simp, grind =]
theorem isUniqueParametricVISol_iff :
    IsUniqueParametricVISol K G yStar ↔ ∀ x, viSolSet K (G x) = {yStar x} := Iff.rfl

/-- Every unique parametric VI solution is a parametric VI solution. -/
theorem IsUniqueParametricVISol.isParametricVISol (h : IsUniqueParametricVISol K G yStar) :
    IsParametricVISol K G yStar := fun x ↦ (viSolSet_eq_singleton_iff.mp (h x)).1

/-- Any member of `viSolSet K (G x)` equals `yStar x` under `IsUniqueParametricVISol`. -/
theorem IsUniqueParametricVISol.eq_of_mem_viSolSet (h : IsUniqueParametricVISol K G yStar)
    {x : E} {y : F} (hy : y ∈ viSolSet K (G x)) : y = yStar x := by
  rwa [h x, Set.mem_singleton_iff] at hy

/-- Any parametric VI solution agrees with the unique parametric VI solution. -/
theorem IsUniqueParametricVISol.eq_of_isParametricVISol (h : IsUniqueParametricVISol K G yStar)
    (hAlt : IsParametricVISol K G yAlt) : yAlt = yStar :=
  funext fun x ↦ h.eq_of_mem_viSolSet (hAlt x)

/-- Existence of a unique parametric VI solution is equivalent to pointwise unique solvability. -/
theorem isUniqueParametricVISol_iff_existsUnique :
    (∃ yStar, IsUniqueParametricVISol K G yStar) ↔
      ∀ x, ∃! y, IsVariationalInequalitySol K (G x) y :=
  ⟨fun ⟨yStar, hy⟩ x ↦ ⟨yStar x, hy.isParametricVISol x, fun _ hz ↦ hy.eq_of_mem_viSolSet hz⟩,
    fun h ↦ ⟨fun x ↦ (h x).choose, fun x ↦ viSolSet_eq_singleton_iff.mpr (h x).choose_spec⟩⟩

/-- Existence of `IsUniqueParametricVISol` is equivalent to uniqueness of `IsParametricVISol`. -/
theorem exists_isUniqueParametricVISol_iff_existsUnique_isParametricVISol :
    (∃ yStar, IsUniqueParametricVISol K G yStar) ↔ ∃! yStar, IsParametricVISol K G yStar := by
  classical
  refine ⟨fun ⟨yStar, hy⟩ ↦ ⟨yStar, hy.isParametricVISol,
    fun _ hAlt ↦ hy.eq_of_isParametricVISol hAlt⟩, fun ⟨yStar, hy, huniq⟩ ↦ ?_⟩
  refine ⟨yStar, fun x ↦ viSolSet_eq_singleton_iff.mpr ⟨hy x, fun z hz ↦ ?_⟩⟩
  let yAlt : E → F := Function.update yStar x z
  have hAlt : IsParametricVISol K G yAlt := fun w ↦ by
    by_cases hwx : w = x
    · subst hwx; simpa [yAlt] using hz
    · simpa [yAlt, hwx] using hy w
  simpa [yAlt] using congrFun (huniq yAlt hAlt) x

/-- Parametric Lions–Stampacchia theorem: unique parametric VI solution on nonempty complete convex
`K` when every `G x` is `α`-strongly monotone (`0 < α`) and `L`-Lipschitz on `K`. -/
theorem existsUnique_of_stronglyMonotoneOn (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α L : ℝ} (hα : 0 < α)
    (hstrong : ∀ x, IsStronglyMonotoneOperatorOn K α (G x))
    (hlip : ∀ x, ∀ y₁ ∈ K, ∀ y₂ ∈ K, ‖G x y₁ - G x y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃! yStar : E → F, IsParametricVISol K G yStar := by
  rw [← exists_isUniqueParametricVISol_iff_existsUnique_isParametricVISol,
    isUniqueParametricVISol_iff_existsUnique]
  exact fun x ↦ existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv hα
    (le_max_left α L) (hstrong x) fun y₁ hy₁ y₂ hy₂ ↦
      (hlip x y₁ hy₁ y₂ hy₂).trans (mul_le_mul_of_nonneg_right (le_max_right α L) (norm_nonneg _))

/-- Parametric Hartman–Stampacchia uniqueness: unique parametric VI solution on nonempty compact
convex `K` in finite-dimensional `F` when every `G x` is continuous and strictly monotone. -/
theorem existsUnique_of_compact_convex_strictlyMonotoneOn [FiniteDimensional ℝ F]
    (hne : K.Nonempty) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hcont : ∀ x, ContinuousOn (G x) K) (hstrict : ∀ x, IsStrictlyMonotoneOperatorOn K (G x)) :
    ∃! yStar : E → F, IsParametricVISol K G yStar := by
  rw [← exists_isUniqueParametricVISol_iff_existsUnique_isParametricVISol,
    isUniqueParametricVISol_iff_existsUnique]
  intro x
  obtain ⟨y, hy⟩ := exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv (hcont x)
  exact ⟨y, hy, fun _ hz ↦
    eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn (hstrict x) hz hy⟩

end ParametricAPI

end ParametricVISolutionSet

/-! ### Dafermos Sensitivity and Compact-Domain Continuity -/

section DafermosSensitivity

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}

/-- Multiplicative Dafermos perturbation bound: `α * ‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖`. -/
theorem mul_norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone {G₁ G₂ : F → F}
    {y₁ y₂ : F} {α : ℝ} (hy₁ : IsVariationalInequalitySol K G₁ y₁)
    (hy₂ : IsVariationalInequalitySol K G₂ y₂) (hstrong : IsStronglyMonotoneOperatorOn K α G₁) :
    α * ‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖ := by
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp
  · have h₁ : inner ℝ (G₁ y₁) (y₁ - y₂) ≤ 0 := by
      have h := hy₁.inner_nonneg hy₂.mem
      rw [show y₂ - y₁ = -(y₁ - y₂) by abel, inner_neg_right] at h; linarith
    have h₂ := hy₂.inner_nonneg hy₁.mem
    have hstr := hstrong y₁ hy₁.mem y₂ hy₂.mem
    rw [show G₁ y₁ - G₁ y₂ = (G₁ y₁ - G₂ y₂) + (G₂ y₂ - G₁ y₂) by abel,
      inner_add_left, inner_sub_left] at hstr
    have hcs : inner ℝ (G₂ y₂ - G₁ y₂) (y₁ - y₂) ≤ ‖G₁ y₂ - G₂ y₂‖ * ‖y₁ - y₂‖ := by
      rw [norm_sub_rev]; exact real_inner_le_norm _ _
    have hsq : α * ‖y₁ - y₂‖ * ‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖ * ‖y₁ - y₂‖ := by
      have : α * ‖y₁ - y₂‖ ^ 2 ≤ ‖G₁ y₂ - G₂ y₂‖ * ‖y₁ - y₂‖ := by linarith
      simpa only [sq, mul_assoc] using this
    exact le_of_mul_le_mul_right hsq (norm_sub_pos_iff.mpr hne)

/-- Dafermos perturbation bound for `0 < α`: `‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖ / α`. -/
theorem norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone {G₁ G₂ : F → F}
    {y₁ y₂ : F} {α : ℝ} (hα : 0 < α) (hy₁ : IsVariationalInequalitySol K G₁ y₁)
    (hy₂ : IsVariationalInequalitySol K G₂ y₂) (hstrong : IsStronglyMonotoneOperatorOn K α G₁) :
    ‖y₁ - y₂‖ ≤ ‖G₁ y₂ - G₂ y₂‖ / α := by
  rw [le_div_iff₀ hα, mul_comm]
  exact mul_norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hy₁ hy₂ hstrong

variable {G : E → F → F} {yStar : E → F} {S : Set E}

/-- Pointwise norm Dafermos sensitivity bound on a subset `S` of a seminormed group `E`. -/
theorem norm_sub_le_of_isParametricVISol_of_stronglyMonotone [SeminormedAddCommGroup E]
    {α Lx : ℝ} (hα : 0 < α) (hsol : ∀ x ∈ S, IsVariationalInequalitySol K (G x) (yStar x))
    (hstrong : ∀ x ∈ S, IsStronglyMonotoneOperatorOn K α (G x))
    (hlip : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y ∈ K, ‖G x₁ y - G x₂ y‖ ≤ Lx * ‖x₁ - x₂‖)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) : ‖yStar x₁ - yStar x₂‖ ≤ (Lx / α) * ‖x₁ - x₂‖ :=
  calc ‖yStar x₁ - yStar x₂‖
      ≤ ‖G x₁ (yStar x₂) - G x₂ (yStar x₂)‖ / α :=
        norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hα
          (hsol x₁ hx₁) (hsol x₂ hx₂) (hstrong x₁ hx₁)
    _ ≤ (Lx * ‖x₁ - x₂‖) / α :=
        div_le_div_of_nonneg_right (hlip x₁ hx₁ x₂ hx₂ (yStar x₂) (hsol x₂ hx₂).mem) hα.le
    _ = (Lx / α) * ‖x₁ - x₂‖ := mul_div_right_comm Lx ‖x₁ - x₂‖ α

/-- **Dafermos Lipschitz sensitivity on subsets**: `yStar` is `(Lx / Real.toNNReal α)`-Lipschitz
on `S` whenever `G x` is `α`-strongly monotone (`0 < α`) and `x ↦ G x y` is `Lx`-Lipschitz. -/
theorem lipschitzOnWith_of_isParametricVISol_of_stronglyMonotone [PseudoMetricSpace E]
    {α : ℝ} {Lx : ℝ≥0} (hα : 0 < α)
    (hsol : ∀ x ∈ S, IsVariationalInequalitySol K (G x) (yStar x))
    (hstrong : ∀ x ∈ S, IsStronglyMonotoneOperatorOn K α (G x))
    (hlip : ∀ y ∈ K, LipschitzOnWith Lx (fun x ↦ G x y) S) :
    LipschitzOnWith (Lx / Real.toNNReal α) yStar S := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x₁ hx₁ x₂ hx₂
  rw [dist_eq_norm, NNReal.coe_div, Real.coe_toNNReal α hα.le]
  have h2 : ‖G x₁ (yStar x₂) - G x₂ (yStar x₂)‖ ≤ (Lx : ℝ) * dist x₁ x₂ := by
    simpa only [dist_eq_norm] using
      (lipschitzOnWith_iff_dist_le_mul.mp (hlip (yStar x₂) (hsol x₂ hx₂).mem)) x₁ hx₁ x₂ hx₂
  calc ‖yStar x₁ - yStar x₂‖
      ≤ ‖G x₁ (yStar x₂) - G x₂ (yStar x₂)‖ / α :=
        norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hα
          (hsol x₁ hx₁) (hsol x₂ hx₂) (hstrong x₁ hx₁)
    _ ≤ ((Lx : ℝ) * dist x₁ x₂) / α := div_le_div_of_nonneg_right h2 hα.le
    _ = ((Lx : ℝ) / α) * dist x₁ x₂ := mul_div_right_comm (Lx : ℝ) (dist x₁ x₂) α

/-- **Global Dafermos Lipschitz sensitivity**: `yStar` is `(Lx / Real.toNNReal α)`-Lipschitz. -/
theorem lipschitzWith_of_isParametricVISol_of_stronglyMonotone [PseudoMetricSpace E]
    {α : ℝ} {Lx : ℝ≥0} (hα : 0 < α) (hsol : IsParametricVISol K G yStar)
    (hstrong : ∀ x, IsStronglyMonotoneOperatorOn K α (G x))
    (hlip : ∀ y ∈ K, LipschitzWith Lx (fun x ↦ G x y)) :
    LipschitzWith (Lx / Real.toNNReal α) yStar :=
  lipschitzOnWith_univ.mp <| lipschitzOnWith_of_isParametricVISol_of_stronglyMonotone hα
    (fun x _ ↦ hsol x) (fun x _ ↦ hstrong x) (fun y hy ↦ (hlip y hy).lipschitzOnWith)

/-- Continuity on `S` of a parametric VI solution in any topological space `E` under uniform strong
monotonicity (`0 < α`) and continuity of `x ↦ G x (yStar x₀)` at each `x₀ ∈ S`. -/
theorem continuousOn_of_isParametricVISol_of_stronglyMonotone [TopologicalSpace E] {α : ℝ}
    (hα : 0 < α) (hsol : ∀ x ∈ S, IsVariationalInequalitySol K (G x) (yStar x))
    (hstrong : ∀ x ∈ S, IsStronglyMonotoneOperatorOn K α (G x))
    (hcont : ∀ x₀ ∈ S, ContinuousWithinAt (fun x ↦ G x (yStar x₀)) S x₀) :
    ContinuousOn yStar S := fun x₀ hx₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun x ↦ ‖G x (yStar x₀) - G x₀ (yStar x₀)‖ / α) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hα
      (hsol x hx) (hsol x₀ hx₀) (hstrong x hx)
  · simpa only [zero_div] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcont x₀ hx₀).tendsto).div_const α

/-- **Berge-style continuity on compact sets**: on any topological space `E`, if `K` is compact,
`Function.uncurry G` is jointly continuous on `S ×ˢ K`, and `viSolSet K (G x) = {yStar x}` for all
`x ∈ S`, then `yStar` is continuous on `S`. -/
theorem continuousOn_of_isUniqueParametricVISol_of_compact [TopologicalSpace E]
    (hcomp : IsCompact K) (hG : ContinuousOn (Function.uncurry G) (S ×ˢ K))
    (huniq : ∀ x ∈ S, viSolSet K (G x) = {yStar x}) : ContinuousOn yStar S := fun x₀ hx₀ ↦ by
  have hmem : ∀ᶠ x in 𝓝[S] x₀, yStar x ∈ K := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (viSolSet_eq_singleton_iff.mp (huniq x hx)).1.mem
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun y hy hcl ↦ ?_
  let l : Filter E := (𝓝[S] x₀) ⊓ Filter.comap yStar (𝓝 y)
  have hne_map : (Filter.map yStar l).NeBot := by
    rw [show Filter.map yStar l = Filter.map yStar (𝓝[S] x₀) ⊓ 𝓝 y from
      Filter.push_pull yStar (𝓝[S] x₀) (𝓝 y), inf_comm]; exact hcl.neBot
  have : l.NeBot := hne_map.of_map
  have hl_S : ∀ᶠ x in l, x ∈ S := Eventually.filter_mono inf_le_left self_mem_nhdsWithin
  have hl_K : ∀ᶠ x in l, yStar x ∈ K := Eventually.filter_mono inf_le_left hmem
  have hl_x : Tendsto (fun x : E ↦ x) l (𝓝 x₀) :=
    (tendsto_nhdsWithin_iff.mp tendsto_id).1.mono_left inf_le_left
  have hl_y : Tendsto yStar l (𝓝 y) := tendsto_comap.mono_left inf_le_right
  have hl_pair : Tendsto (fun x ↦ (x, yStar x)) l (𝓝[S ×ˢ K] (x₀, y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [nhds_prod_eq] using hl_x.prodMk hl_y,
      by filter_upwards [hl_S, hl_K] with x hxS hxK; exact ⟨hxS, hxK⟩⟩
  have hl_G := (hG (x₀, y) ⟨hx₀, hy⟩).tendsto.comp hl_pair
  refine (viSolSet_eq_singleton_iff.mp (huniq x₀ hx₀)).2 y ⟨hy, fun z hz ↦ ?_⟩
  refine ge_of_tendsto (hl_G.inner (tendsto_const_nhds.sub hl_y)) ?_
  filter_upwards [hl_S] with x hx
  exact (viSolSet_eq_singleton_iff.mp (huniq x hx)).1.inner_nonneg hz

/-- Global Berge-style continuity of a unique parametric VI solution on a compact set `K`. -/
theorem continuous_of_isUniqueParametricVISol_of_compact [TopologicalSpace E] (hcomp : IsCompact K)
    (hG : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ K))
    (huniq : IsUniqueParametricVISol K G yStar) : Continuous yStar :=
  continuousOn_univ.mp <|
    continuousOn_of_isUniqueParametricVISol_of_compact hcomp hG (fun x _ ↦ huniq x)

/-- Continuity on `S` of a parametric VI solution on compact `K` under joint continuity and
pointwise strict monotonicity. -/
theorem continuousOn_of_isParametricVISol_of_compact_strictlyMonotoneOn [TopologicalSpace E]
    (hcomp : IsCompact K) (hG : ContinuousOn (Function.uncurry G) (S ×ˢ K))
    (hsol : ∀ x ∈ S, IsVariationalInequalitySol K (G x) (yStar x))
    (hstrict : ∀ x ∈ S, IsStrictlyMonotoneOperatorOn K (G x)) : ContinuousOn yStar S :=
  continuousOn_of_isUniqueParametricVISol_of_compact hcomp hG fun x hx ↦
    viSolSet_eq_singleton_of_isStrictlyMonotoneOperatorOn (hstrict x hx) (hsol x hx)

end DafermosSensitivity

/-! ### Variational Inequality Characterization of Convex and Concave Optimization -/

section ConvexOptimizationVI

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F} {φ : F → ℝ}

section CompleteHilbert

variable [CompleteSpace F] {g : F → F} {y : F} {m : ℝ}

private lemma hasGradientAt_neg {v : F} (hg : HasGradientAt φ v y) : HasGradientAt (-φ) (-v) y := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢; simpa only [map_neg] using hg.neg

/-- First-order VI characterization of constrained concave maximization at `y ∈ K`. -/
theorem isMaxOn_iff_isVariationalInequalitySol_of_concaveOn (hconc : ConcaveOn ℝ K φ) (hy : y ∈ K)
    (hg : HasGradientAt φ (g y) y) : IsMaxOn φ K y ↔ IsVariationalInequalitySol K (-g) y := by
  rw [isMaxOn_iff, isVariationalInequalitySol_iff,
    forall_le_iff_inner_gradient_le_zero hconc hy hg.differentiableAt, hg.gradient]
  refine ⟨fun h ↦ ⟨hy, fun z hz ↦ ?_⟩, fun ⟨_, h⟩ z hz ↦ ?_⟩ <;>
    simpa only [Pi.neg_apply, inner_neg_left, neg_nonneg] using h z hz

/-- Constrained concave maximization equivalence including feasibility. -/
theorem mem_and_isMaxOn_iff_isVariationalInequalitySol_of_concaveOn (hconc : ConcaveOn ℝ K φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) :
    (y ∈ K ∧ IsMaxOn φ K y) ↔ IsVariationalInequalitySol K (-g) y :=
  ⟨fun ⟨hy, h⟩ ↦ (isMaxOn_iff_isVariationalInequalitySol_of_concaveOn hconc hy (hg y hy)).mp h,
    fun h ↦ ⟨h.mem,
      (isMaxOn_iff_isVariationalInequalitySol_of_concaveOn hconc h.mem (hg y h.mem)).mpr h⟩⟩

/-- First-order VI characterization of constrained convex minimization at `y ∈ K`. -/
theorem isMinOn_iff_isVariationalInequalitySol_of_convexOn (hconv : ConvexOn ℝ K φ) (hy : y ∈ K)
    (hg : HasGradientAt φ (g y) y) : IsMinOn φ K y ↔ IsVariationalInequalitySol K g y := by
  have hmax : IsMinOn φ K y ↔ IsMaxOn (-φ) K y := by
    simp only [isMinOn_iff, isMaxOn_iff, Pi.neg_apply, neg_le_neg_iff]
  rw [hmax, isMaxOn_iff_isVariationalInequalitySol_of_concaveOn (g := -g) hconv.neg hy
    (hasGradientAt_neg hg), neg_neg]

/-- Constrained convex minimization equivalence including feasibility. -/
theorem mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn (hconv : ConvexOn ℝ K φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) :
    (y ∈ K ∧ IsMinOn φ K y) ↔ IsVariationalInequalitySol K g y :=
  ⟨fun ⟨hy, h⟩ ↦ (isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv hy (hg y hy)).mp h,
    fun h ↦ ⟨h.mem,
      (isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv h.mem (hg y h.mem)).mpr h⟩⟩

/-- Strong monotonicity of the gradient of an `m`-strongly convex function (`m : ℝ`) on `K`. -/
theorem isStronglyMonotoneOperatorOn_grad_of_strongConvexOn (hφ : StrongConvexOn K m φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) : IsStronglyMonotoneOperatorOn K m g :=
  fun x hx z hz ↦ by
    have h₁ := hφ.add_add_le_of_hasFDerivWithinAt hx hz (hg x hx).hasFDerivAt.hasFDerivWithinAt
    have h₂ := hφ.add_add_le_of_hasFDerivWithinAt hz hx (hg z hz).hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply] at h₁ h₂
    rw [show z - x = -(x - z) by abel, inner_neg_right, norm_neg] at h₁
    rw [inner_sub_left]; linarith

/-- Monotonicity of the gradient of a convex function on `K`. -/
theorem isMonotoneOperatorOn_grad_of_convexOn (hφ : ConvexOn ℝ K φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) : IsMonotoneOperatorOn K g :=
  (isStronglyMonotoneOperatorOn_grad_of_strongConvexOn
    (strongConvexOn_zero.mpr hφ) hg).isMonotoneOperatorOn le_rfl

/-- Strict monotonicity of the gradient of a strictly convex function on `K`. -/
theorem isStrictlyMonotoneOperatorOn_grad_of_strictConvexOn (hφ : StrictConvexOn ℝ K φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) : IsStrictlyMonotoneOperatorOn K g := by
  have hlt : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → φ u + inner ℝ (g u) (v - u) < φ v := fun u hu v hv huv ↦ by
    have h12 : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hstrict := hφ.2 hu hv huv h12 h12 hsum
    have htan := (strongConvexOn_zero.mpr hφ.convexOn).add_add_le_of_hasFDerivWithinAt hu
      (hφ.1 hu hv h12.le h12.le hsum) (hg u hu).hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at htan
    rw [show (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v - u = (1 / 2 : ℝ) • (v - u) by module,
      real_inner_smul_right] at htan
    simp only [smul_eq_mul] at hstrict; linarith
  intro x hx z hz hxz
  have h₁ := hlt x hx z hz hxz; have h₂ := hlt z hz x hx hxz.symm
  rw [show z - x = -(x - z) by abel, inner_neg_right] at h₁; rw [inner_sub_left]; linarith

/-- Strong monotonicity of `-g` for an `m`-strongly concave function (`m : ℝ`) on `K`. -/
theorem isStronglyMonotoneOperatorOn_neg_grad_of_strongConcaveOn (hφ : StrongConcaveOn K m φ)
    (hg : ∀ z ∈ K, HasGradientAt φ (g z) z) : IsStronglyMonotoneOperatorOn K m (-g) :=
  isStronglyMonotoneOperatorOn_grad_of_strongConvexOn hφ.neg fun z hz ↦ hasGradientAt_neg (hg z hz)

/-- Unique constrained maximizer of an `m`-strongly concave function (`0 < m`) with Lipschitz
gradient on nonempty complete convex `K`. -/
theorem existsUnique_isMaxOn_of_complete_strongConcaveOn (hne : K.Nonempty) (hcomp : IsComplete K)
    {L : ℝ} (hm : 0 < m) (hφ : StrongConcaveOn K m φ) (hg : ∀ z ∈ K, HasGradientAt φ (g z) z)
    (hlip : ∀ y₁ ∈ K, ∀ y₂ ∈ K, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃! z, z ∈ K ∧ IsMaxOn φ K z := by
  have hconc := strongConcaveOn_zero.mp (hφ.mono hm.le)
  obtain ⟨z, hz, huniq⟩ := existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp
    hφ.1 hm (le_max_left m L) (isStronglyMonotoneOperatorOn_neg_grad_of_strongConcaveOn hφ hg)
    fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [show (-g) y₁ - (-g) y₂ = -(g y₁ - g y₂) by simp only [Pi.neg_apply]; abel, norm_neg]
      exact (hlip y₁ hy₁ y₂ hy₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right m L) (norm_nonneg _))
  exact ⟨z, (mem_and_isMaxOn_iff_isVariationalInequalitySol_of_concaveOn hconc hg).mpr hz,
    fun w hw ↦ huniq w
      ((mem_and_isMaxOn_iff_isVariationalInequalitySol_of_concaveOn hconc hg).mp hw)⟩

/-- Unique constrained minimizer of an `m`-strongly convex function (`0 < m`) with Lipschitz
gradient on nonempty complete convex `K`. -/
theorem existsUnique_isMinOn_of_complete_strongConvexOn (hne : K.Nonempty) (hcomp : IsComplete K)
    {L : ℝ} (hm : 0 < m) (hφ : StrongConvexOn K m φ) (hg : ∀ z ∈ K, HasGradientAt φ (g z) z)
    (hlip : ∀ y₁ ∈ K, ∀ y₂ ∈ K, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖) :
    ∃! z, z ∈ K ∧ IsMinOn φ K z := by
  obtain ⟨z, ⟨hzK, hmax⟩, huniq⟩ := existsUnique_isMaxOn_of_complete_strongConcaveOn hne hcomp hm
    hφ.neg (fun w hw ↦ hasGradientAt_neg (hg w hw)) fun y₁ hy₁ y₂ hy₂ ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using hlip y₁ hy₁ y₂ hy₂
  have hiff : ∀ w, IsMinOn φ K w ↔ IsMaxOn (-φ) K w := fun _ ↦ by
    simp only [isMinOn_iff, isMaxOn_iff, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨z, ⟨hzK, (hiff z).mpr hmax⟩, fun w ⟨hwK, hw⟩ ↦ huniq w ⟨hwK, (hiff w).mp hw⟩⟩

end CompleteHilbert

/-- Unique constrained maximizer of a continuous strictly concave function on compact `K`. -/
theorem existsUnique_isMaxOn_of_compact_strictConcaveOn (hne : K.Nonempty) (hcomp : IsCompact K)
    (hcont : ContinuousOn φ K) (hφ : StrictConcaveOn ℝ K φ) : ∃! y, y ∈ K ∧ IsMaxOn φ K y := by
  obtain ⟨y, hyK, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨y, ⟨hyK, hmax⟩, fun z ⟨hzK, hmax_z⟩ ↦ ?_⟩
  by_contra hzy
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hstrict := hφ.2 hzK hyK hzy h12 h12 hsum
  have h1 := isMaxOn_iff.mp hmax _ (hφ.1 hzK hyK h12.le h12.le hsum)
  have h2 := isMaxOn_iff.mp hmax z hzK; have h3 := isMaxOn_iff.mp hmax_z y hyK
  simp only [smul_eq_mul] at hstrict; linarith

/-- Unique constrained minimizer of a continuous strictly convex function on compact `K`. -/
theorem existsUnique_isMinOn_of_compact_strictConvexOn (hne : K.Nonempty) (hcomp : IsCompact K)
    (hcont : ContinuousOn φ K) (hφ : StrictConvexOn ℝ K φ) : ∃! y, y ∈ K ∧ IsMinOn φ K y := by
  obtain ⟨y, ⟨hyK, hmax⟩, huniq⟩ :=
    existsUnique_isMaxOn_of_compact_strictConcaveOn hne hcomp hcont.neg hφ.neg
  have hiff : ∀ z, IsMinOn φ K z ↔ IsMaxOn (-φ) K z := fun _ ↦ by
    simp only [isMinOn_iff, isMaxOn_iff, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨y, ⟨hyK, (hiff y).mpr hmax⟩, fun z ⟨hzK, hz⟩ ↦ huniq z ⟨hzK, (hiff z).mp hz⟩⟩

end ConvexOptimizationVI

/-! ### Product-Set, Multi-Block, and Affine Variational Inequalities -/

section ProductAndAffineVI

section PiLpProduct

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Componentwise decomposition of `VI(piLpStrategySet S, G)` on `PiLp 2 E`. -/
theorem isVariationalInequalitySol_piLpStrategySet_iff {S : ∀ i, Set (E i)}
    {G : PiLp 2 E → PiLp 2 E} {x : PiLp 2 E} :
    IsVariationalInequalitySol (piLpStrategySet S) G x ↔
      ∀ i, x i ∈ S i ∧ ∀ y ∈ S i, 0 ≤ inner ℝ (G x i) (y - x i) := by
  classical
  rw [isVariationalInequalitySol_iff, mem_piLpStrategySet_iff]
  refine ⟨fun ⟨hx, hvi⟩ i ↦ ⟨hx i, fun y hy ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun z hz ↦ ?_⟩⟩
  · let z : PiLp 2 E := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i y)
    have hz : z ∈ piLpStrategySet S := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [z] using hy
      · simpa [z, hji] using hx j
    have hsum := hvi z hz
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at hsum
    · simpa [z] using hsum
    · intro j _ hji; rw [show (z - x) j = 0 by simp [z, hji], inner_zero_right]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ (h i).2 (z i) (hz i)

/-- Separable `α`-strongly monotone coordinate operators induce an `α`-strongly monotone operator
on `piLpStrategySet S`. -/
theorem isStronglyMonotoneOperatorOn_piLpStrategySet_of_coord {S : ∀ i, Set (E i)} {α : ℝ}
    {G : ∀ i, E i → E i} (hstrong : ∀ i, IsStronglyMonotoneOperatorOn (S i) α (G i)) :
    IsStronglyMonotoneOperatorOn (piLpStrategySet S) α
      (fun x ↦ WithLp.toLp 2 (fun i ↦ G i (x i))) := fun x hx y hy ↦ by
  rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hstrong i (x i) (hx i) (y i) (hy i)

end PiLpProduct

section BlockEuclideanProduct

variable {ι κ : Type*}

/-- Extract the `i`-th block `EuclideanSpace ℝ κ` from `v : EuclideanSpace ℝ (ι × κ)`. -/
def blockSlice (v : EuclideanSpace ℝ (ι × κ)) (i : ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun k ↦ v (i, k))

/-- Definitional equality for `GameTheory.blockSlice`. -/
theorem blockSlice_def (v : EuclideanSpace ℝ (ι × κ)) (i : ι) :
    blockSlice v i = WithLp.toLp 2 (fun k ↦ v (i, k)) := rfl

@[simp, grind =]
theorem blockSlice_apply (v : EuclideanSpace ℝ (ι × κ)) (i : ι) (k : κ) :
    blockSlice v i k = v (i, k) := rfl

@[simp, grind =]
theorem blockSlice_sub (u v : EuclideanSpace ℝ (ι × κ)) (i : ι) :
    blockSlice (u - v) i = blockSlice u i - blockSlice v i := rfl

/-- Multi-block product feasible set `{v | ∀ i, blockSlice v i ∈ K i}`. -/
def blockProductSet (K : ι → Set (EuclideanSpace ℝ κ)) : Set (EuclideanSpace ℝ (ι × κ)) :=
  {v | ∀ i, blockSlice v i ∈ K i}

/-- Definitional equality for `GameTheory.blockProductSet`. -/
theorem blockProductSet_def (K : ι → Set (EuclideanSpace ℝ κ)) :
    blockProductSet K = {v | ∀ i, blockSlice v i ∈ K i} := rfl

section BlockSetAPI
variable {K : ι → Set (EuclideanSpace ℝ κ)}

@[simp, grind =]
theorem mem_blockProductSet_iff {v : EuclideanSpace ℝ (ι × κ)} :
    v ∈ blockProductSet K ↔ ∀ i, blockSlice v i ∈ K i := Iff.rfl

/-- Nonemptiness of `blockProductSet K` when every block `K i` is nonempty. -/
theorem nonempty_blockProductSet (hne : ∀ i, (K i).Nonempty) : (blockProductSet K).Nonempty :=
  ⟨WithLp.toLp 2 (fun p ↦ (hne p.1).some p.2), fun i ↦ by
    have : blockSlice (WithLp.toLp 2 (fun p : ι × κ ↦ (hne p.1).some p.2)) i = (hne i).some := by
      ext k; rfl
    rw [this]; exact (hne i).some_mem⟩

/-- Convexity of `blockProductSet K` when every block `K i` is convex over `ℝ`. -/
theorem convex_blockProductSet (hconv : ∀ i, Convex ℝ (K i)) : Convex ℝ (blockProductSet K) :=
  fun _ hu _ hv _ _ ha hb hab i ↦ hconv i (hu i) (hv i) ha hb hab

/-- Closedness of `blockProductSet K` when every block `K i` is closed. -/
theorem isClosed_blockProductSet (hclosed : ∀ i, IsClosed (K i)) :
    IsClosed (blockProductSet K) := by
  rw [show blockProductSet K = ⋂ i, (fun v ↦ blockSlice v i) ⁻¹' K i by ext; simp]
  exact isClosed_iInter fun i ↦ (hclosed i).preimage <|
    (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp
      (continuous_pi fun k ↦ PiLp.continuous_apply 2 (fun _ : ι × κ ↦ ℝ) (i, k))

/-- Compactness of `blockProductSet K` when every block `K i` is compact. -/
theorem isCompact_blockProductSet (hcomp : ∀ i, IsCompact (K i)) :
    IsCompact (blockProductSet K) := by
  let e : (∀ _ : ι, EuclideanSpace ℝ κ) → EuclideanSpace ℝ (ι × κ) :=
    fun f ↦ WithLp.toLp 2 (fun p ↦ f p.1 p.2)
  have himg : e '' Set.pi Set.univ K = blockProductSet K := by
    ext v; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const,
      mem_blockProductSet_iff]
    exact ⟨fun ⟨f, hf, hfv⟩ i ↦ hfv ▸ hf i, fun hv ↦ ⟨fun i ↦ blockSlice v i, hv, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi hcomp).image <| (PiLp.continuous_toLp 2 (fun _ : ι × κ ↦ ℝ)).comp
    (continuous_pi fun p ↦ (PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) p.2).comp
      (continuous_apply p.1))

end BlockSetAPI

/-- Inner product decomposition across finite blocks on `EuclideanSpace ℝ (ι × κ)`. -/
theorem inner_euclideanSpace_prod_eq_sum_blockSlice [Fintype ι] [Fintype κ]
    (u v : EuclideanSpace ℝ (ι × κ)) :
    inner ℝ u v = ∑ i : ι, inner ℝ (blockSlice u i) (blockSlice v i) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [PiLp.inner_apply]; rfl

/-- Multi-block variational inequality decomposition on `EuclideanSpace ℝ (ι × κ)`. -/
theorem isVariationalInequalitySol_blockProductSet_iff [Fintype ι] [Fintype κ]
    {K : ι → Set (EuclideanSpace ℝ κ)} {G : EuclideanSpace ℝ (ι × κ) → EuclideanSpace ℝ (ι × κ)}
    {v : EuclideanSpace ℝ (ι × κ)} :
    IsVariationalInequalitySol (blockProductSet K) G v ↔
      ∀ i, blockSlice v i ∈ K i ∧
        ∀ w ∈ K i, 0 ≤ inner ℝ (blockSlice (G v) i) (w - blockSlice v i) := by
  classical
  rw [isVariationalInequalitySol_iff, mem_blockProductSet_iff]
  refine ⟨fun ⟨hv, hvi⟩ i ↦ ⟨hv i, fun w hw ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun z hz ↦ ?_⟩⟩
  · let z : EuclideanSpace ℝ (ι × κ) := WithLp.toLp 2 (fun p ↦ if p.1 = i then w p.2 else v p)
    have hz_eq : blockSlice z i = w := by ext k; simp [z, blockSlice]
    have hz_ne : ∀ j, j ≠ i → blockSlice z j = blockSlice v j := fun j hji ↦ by
      ext k; simp [z, blockSlice, hji]
    have hz : z ∈ blockProductSet K := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rwa [hz_eq]
      · rw [hz_ne j hji]; exact hv j
    have hsum := hvi z hz
    rw [inner_euclideanSpace_prod_eq_sum_blockSlice, Finset.sum_eq_single i] at hsum
    · simpa only [blockSlice_sub, hz_eq] using hsum
    · intro j _ hji; rw [blockSlice_sub, hz_ne j hji, sub_self, inner_zero_right]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  · rw [inner_euclideanSpace_prod_eq_sum_blockSlice]
    exact Finset.sum_nonneg fun i _ ↦ (h i).2 (blockSlice z i) (hz i)

end BlockEuclideanProduct

section AffineAndProjectionVI

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set F}

/-- Every coercive continuous linear map `A` shifted by `c` is `α`-strongly monotone on `K`. -/
theorem isStronglyMonotoneOperatorOn_affine {α : ℝ} (A : F →L[ℝ] F) (c : F)
    (hcoerc : ∀ v : F, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) :
    IsStronglyMonotoneOperatorOn K α (fun y ↦ A y + c) := fun y₁ _ y₂ _ ↦ by
  rw [show (A y₁ + c) - (A y₂ + c) = A (y₁ - y₂) by rw [map_sub]; abel]; exact hcoerc (y₁ - y₂)

/-- Unique parametric solution for a coercive affine VI `G(x, y) = A y + b x` on `K`. -/
theorem existsUnique_isParametricVISol_affine (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α) (A : F →L[ℝ] F) (b : E → F)
    (hcoerc : ∀ v : F, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) :
    ∃! yStar : E → F, IsParametricVISol K (fun x y ↦ A y + b x) yStar :=
  existsUnique_of_stronglyMonotoneOn hne hcomp hconv hα
    (fun x ↦ isStronglyMonotoneOperatorOn_affine A (b x) hcoerc) (L := ‖A‖) fun x y₁ _ y₂ _ ↦ by
      rw [show (A y₁ + b x) - (A y₂ + b x) = A (y₁ - y₂) by rw [map_sub]; abel]
      exact A.le_opNorm (y₁ - y₂)

/-- Exact Dafermos perturbation bound for coercive affine VIs `G(x, y) = A y + b x`. -/
theorem norm_sub_le_of_isParametricVISol_affine {α : ℝ} (hα : 0 < α) (A : F →L[ℝ] F) (b : E → F)
    (yStar : E → F) (hcoerc : ∀ v : F, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    (hsol : IsParametricVISol K (fun x y ↦ A y + b x) yStar) (x₁ x₂ : E) :
    ‖yStar x₁ - yStar x₂‖ ≤ ‖b x₁ - b x₂‖ / α := by
  simpa only [add_sub_add_left_eq_sub] using
    norm_sub_le_of_isVariationalInequalitySol_of_stronglyMonotone hα
      (hsol x₁) (hsol x₂) (isStronglyMonotoneOperatorOn_affine A (b x₁) hcoerc)

/-- Dafermos Lipschitz sensitivity on `S` for coercive affine VIs `G(x, y) = A y + b x`. -/
theorem lipschitzOnWith_of_isParametricVISol_affine [PseudoMetricSpace E] {S : Set E} {α : ℝ}
    {Lb : ℝ≥0} (hα : 0 < α) (A : F →L[ℝ] F) (b : E → F) (yStar : E → F)
    (hcoerc : ∀ v : F, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    (hsol : ∀ x ∈ S, IsVariationalInequalitySol K (fun y ↦ A y + b x) (yStar x))
    (hb : LipschitzOnWith Lb b S) : LipschitzOnWith (Lb / Real.toNNReal α) yStar S :=
  lipschitzOnWith_of_isParametricVISol_of_stronglyMonotone hα hsol
    (fun x _ ↦ isStronglyMonotoneOperatorOn_affine A (b x) hcoerc) fun _ _ ↦ by
      rw [lipschitzOnWith_iff_dist_le_mul] at hb ⊢
      exact fun x₁ hx₁ x₂ hx₂ ↦ by
        simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hb x₁ hx₁ x₂ hx₂

/-- Global Dafermos Lipschitz sensitivity for coercive affine VIs `G(x, y) = A y + b x`. -/
theorem lipschitzWith_of_isParametricVISol_affine [PseudoMetricSpace E] {α : ℝ} {Lb : ℝ≥0}
    (hα : 0 < α) (A : F →L[ℝ] F) (b : E → F) (yStar : E → F)
    (hcoerc : ∀ v : F, α * ‖v‖ ^ 2 ≤ inner ℝ (A v) v)
    (hsol : IsParametricVISol K (fun x y ↦ A y + b x) yStar) (hb : LipschitzWith Lb b) :
    LipschitzWith (Lb / Real.toNNReal α) yStar :=
  lipschitzOnWith_univ.mp <| lipschitzOnWith_of_isParametricVISol_affine hα A b yStar hcoerc
    (fun x _ ↦ hsol x) hb.lipschitzOnWith

/-- `hilbertProjection` onto nonempty complete convex `K` solves `G(x, y) = y - x` uniquely. -/
theorem isUniqueParametricVISol_sub_id_hilbertProjection (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) :
    IsUniqueParametricVISol K (fun x y ↦ y - x) (hilbertProjection K hne hcomp hconv) := fun x ↦ by
  rw [viSolSet_eq_singleton_iff]
  have hvi : ∀ p : F, IsVariationalInequalitySol K (fun y ↦ y - x) p ↔
      p = hilbertProjection K hne hcomp hconv x := fun p ↦ by
    rw [isVariationalInequalitySol_iff, eq_hilbertProjection_iff hne hcomp hconv]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by
      rw [show p - x = -(x - p) by abel, inner_neg_left, neg_nonneg]
  exact ⟨(hvi _).mpr rfl, fun z hz ↦ (hvi z).mp hz⟩

end AffineAndProjectionVI

end ProductAndAffineVI

/-! ### Nontrivial Witnesses, Boundary Non-Differentiability, and Sharpness -/

section ParametricVIWitnesses

private lemma isStronglyMonotoneOperatorOn_sub_const {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K : Set F) (x : F) :
    IsStronglyMonotoneOperatorOn K 1 (fun y ↦ y - x) := fun u _ v _ ↦ by
  rw [show (u - x) - (v - x) = u - v by abel, real_inner_self_eq_norm_sq, one_mul]

private lemma lipschitzWith_one_of_sub_id_sol {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {K : Set F} {yStar : F → F}
    (hsol : IsParametricVISol K (fun x y ↦ y - x) yStar) : LipschitzWith 1 yStar := by
  have hcoerc : ∀ v : F, (1 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ (ContinuousLinearMap.id ℝ F v) v := fun v ↦ by
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul, le_rfl]
  have hb : LipschitzWith (1 : ℝ≥0) (fun x : F ↦ -x) := lipschitzWith_iff_dist_le_mul.mpr fun _ _ ↦
    by simp only [NNReal.coe_one, one_mul, dist_eq_norm, neg_sub_neg, norm_sub_rev, le_rfl]
  simpa only [Real.toNNReal_one, div_one] using
    lipschitzWith_of_isParametricVISol_affine (K := K) one_pos (ContinuousLinearMap.id ℝ F)
      (fun x ↦ -x) yStar hcoerc
      (fun x ↦ by simpa only [ContinuousLinearMap.id_apply, sub_eq_add_neg] using hsol x) hb

private lemma not_differentiableAt_of_left_right_deriv {f : ℝ → ℝ} {a d₁ d₂ : ℝ} (hne : d₁ ≠ d₂)
    (h₁ : HasDerivWithinAt f d₁ (Set.Iio a) a) (h₂ : HasDerivWithinAt f d₂ (Set.Ioi a) a) :
    ¬ DifferentiableAt ℝ f a := fun hd ↦ hne <|
  ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio a)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Iio a))).symm.trans
    ((hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
      (h₂.derivWithin (uniqueDiffWithinAt_Ioi a)))

/-- Metric projection of `x : ℝ` onto `[0, 1]`. -/
def unitIntervalProj (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional equality for `GameTheory.unitIntervalProj`. -/
theorem unitIntervalProj_def (x : ℝ) : unitIntervalProj x = max 0 (min 1 x) := rfl

@[simp, grind =]
theorem unitIntervalProj_of_nonpos {x : ℝ} (hx : x ≤ 0) : unitIntervalProj x = 0 := by
  simp only [unitIntervalProj, min_eq_right (hx.trans zero_le_one), max_eq_left hx]

@[simp, grind =]
theorem unitIntervalProj_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalProj x = x := by simp only [unitIntervalProj, min_eq_right hx.2, max_eq_right hx.1]

@[simp, grind =]
theorem unitIntervalProj_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitIntervalProj x = 1 := by
  simp only [unitIntervalProj, min_eq_left hx, max_eq_right zero_le_one]

/-- Positive witness: `unitIntervalProj` uniquely solves `G(x, y) = y - x` on `[0, 1]`. -/
theorem isUniqueParametricVISol_Icc_sub_id :
    IsUniqueParametricVISol (Set.Icc (0 : ℝ) 1) (fun x y ↦ y - x) unitIntervalProj := fun x ↦ by
  refine viSolSet_eq_singleton_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_sub_const _ x).isStrictlyMonotoneOperatorOn one_pos)
    ⟨by simp only [unitIntervalProj, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff, le_refl,
        true_or, zero_le_one, true_and], fun z ⟨hz0, hz1⟩ ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total x 0 with hx0 | hx0
  · rw [unitIntervalProj_of_nonpos hx0]; nlinarith
  · rcases le_total x 1 with hx1 | hx1
    · rw [unitIntervalProj_of_mem_Icc ⟨hx0, hx1⟩]; simp
    · rw [unitIntervalProj_of_one_le hx1]; nlinarith

/-- `unitIntervalProj` is `1`-Lipschitz by Dafermos sensitivity (`α = 1`, `L_x = 1`). -/
theorem lipschitzWith_one_unitIntervalProj : LipschitzWith 1 unitIntervalProj :=
  lipschitzWith_one_of_sub_id_sol isUniqueParametricVISol_Icc_sub_id.isParametricVISol

/-- Non-differentiability of `unitIntervalProj` at the lower boundary switching point `0`. -/
theorem not_differentiableAt_unitIntervalProj_zero : ¬ DifferentiableAt ℝ unitIntervalProj 0 := by
  refine not_differentiableAt_of_left_right_deriv (d₁ := 0) (d₂ := 1) zero_ne_one ?_ ?_
  · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact unitIntervalProj_of_nonpos ht.le)
      (unitIntervalProj_of_nonpos le_rfl)
  · refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact unitIntervalProj_of_mem_Icc ⟨ht.1.le, ht.2.le⟩)
      (unitIntervalProj_of_nonpos le_rfl)

/-- Non-differentiability of `unitIntervalProj` at the upper boundary switching point `1`. -/
theorem not_differentiableAt_unitIntervalProj_one : ¬ DifferentiableAt ℝ unitIntervalProj 1 := by
  refine not_differentiableAt_of_left_right_deriv (d₁ := 1) (d₂ := 0) one_ne_zero ?_ ?_
  · refine (hasDerivWithinAt_id (1 : ℝ) (Set.Iio 1)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          exact unitIntervalProj_of_mem_Icc ⟨ht.1.le, ht.2.le⟩)
      (unitIntervalProj_of_one_le le_rfl)
  · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact unitIntervalProj_of_one_le ht.le)
      (unitIntervalProj_of_one_le le_rfl)

/-- Negative witness for `IsParametricVISol`: constant `2` is not a solution on `[0, 1]`. -/
theorem not_isParametricVISol_Icc_sub_id_const_two :
    ¬ IsParametricVISol (Set.Icc (0 : ℝ) 1) (fun x y ↦ y - x) (fun _ ↦ (2 : ℝ)) := fun h ↦ by
  have hmem := h.mem 0; norm_num [Set.mem_Icc] at hmem

/-- Radial metric projection onto the closed unit ball in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitBallProj (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if ‖x‖ ≤ 1 then x else (‖x‖⁻¹) • x

/-- Definitional equality for `GameTheory.unitBallProj`. -/
theorem unitBallProj_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallProj x = if ‖x‖ ≤ 1 then x else (‖x‖⁻¹) • x := rfl

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `unitBallProj` uniquely solves
`G(x, y) = y - x` on `Metric.closedBall 0 1`. -/
theorem isUniqueParametricVISol_closedBall_sub_id :
    IsUniqueParametricVISol (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun x y ↦ y - x) unitBallProj := fun x ↦ by
  refine viSolSet_eq_singleton_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotoneOperatorOn_sub_const _ x).isStrictlyMonotoneOperatorOn one_pos) ⟨?_, ?_⟩
  · simp only [unitBallProj, Metric.mem_closedBall, dist_zero_right]; split_ifs with h
    · exact h
    · have hpos : 0 < ‖x‖ := lt_trans zero_lt_one (lt_of_not_ge h)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · intro z hz; simp only [unitBallProj]; split_ifs with hx
    · simp
    · have hpos : 0 < ‖x‖ := lt_trans zero_lt_one (lt_of_not_ge hx)
      have hz_norm : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      rw [show (‖x‖⁻¹) • x - x = (‖x‖⁻¹ - 1) • x by module, real_inner_smul_left, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp]
      have hcs : inner ℝ x z ≤ ‖x‖ :=
        (real_inner_le_norm x z).trans <| (mul_le_mul_of_nonneg_left hz_norm hpos.le).trans_eq
          (mul_one ‖x‖)
      nlinarith [inv_lt_one_of_one_lt₀ (lt_of_not_ge hx)]

/-- `unitBallProj` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)` by Dafermos sensitivity. -/
theorem lipschitzWith_one_unitBallProj : LipschitzWith 1 unitBallProj :=
  lipschitzWith_one_of_sub_id_sol isUniqueParametricVISol_closedBall_sub_id.isParametricVISol

/-- Non-differentiability of `unitBallProj` at the boundary point `e₀ = (1, 0)`. -/
theorem not_differentiableAt_unitBallProj_single_zero :
    ¬ DifferentiableAt ℝ unitBallProj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  intro hd
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hray : ∀ t : ℝ, -1 < t → unitBallProj ((1 + t) • e₀) 0 = min 1 (1 + t) := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have hnorm : ‖(1 + t) • e₀‖ = 1 + t := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, show ‖e₀‖ = 1 by simp [e₀], mul_one]
    simp only [unitBallProj, hnorm]; split_ifs with h
    · simpa [e₀] using (min_eq_right h).symm
    · rw [show ((1 + t)⁻¹ • (1 + t) • e₀) 0 = 1 by simp [e₀, inv_mul_cancel₀ hpos.ne'],
        min_eq_left (le_of_not_ge h)]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 + t) • e₀
  let φ : ℝ → ℝ := fun t ↦ (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (unitBallProj (γ t))
  have hd0 : DifferentiableAt ℝ unitBallProj (γ 0) := by
    simpa only [γ, e₀, add_zero, one_smul] using hd
  have hφ_diff : DifferentiableAt ℝ φ 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp 0 <|
      hd0.comp 0 <| ((differentiableAt_const (1 : ℝ)).add differentiableAt_id).smul_const e₀
  refine not_differentiableAt_of_left_right_deriv (d₁ := 1) (d₂ := 0) one_ne_zero ?_ ?_ hφ_diff
  · refine ((hasDerivWithinAt_id (0 : ℝ) (Set.Iio 0)).const_add 1).congr_of_eventuallyEq ?_
      (by simp [φ, γ, hray 0 (by norm_num)])
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
    simpa [φ, γ, hray t ht.1] using min_eq_right (by linarith [ht.2] : 1 + t ≤ 1)
  · refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi 0) (1 : ℝ)).congr_of_eventuallyEq ?_
      (by simp [φ, γ, hray 0 (by norm_num)])
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [φ, γ, hray t (by linarith [Set.mem_Ioi.mp ht])] using
      min_eq_left (by linarith [Set.mem_Ioi.mp ht] : 1 ≤ 1 + t)

private lemma not_viSolSet_singleton_zero {y : ℝ} :
    viSolSet (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ ↦ (0 : ℝ)) ≠ {y} := fun h ↦ by
  have h0 : (0 : ℝ) ∈ ({y} : Set ℝ) := h ▸ ⟨by norm_num, fun _ _ ↦ by simp⟩
  have h1 : (1 : ℝ) ∈ ({y} : Set ℝ) := h ▸ ⟨by norm_num, fun _ _ ↦ by simp⟩
  simp only [Set.mem_singleton_iff] at h0 h1; linarith

/-- Negative witness: the zero operator on `[-1, 1]` has no unique parametric VI solution map. -/
theorem not_isUniqueParametricVISol_Icc_zero (yStar : ℝ → ℝ) :
    ¬ IsUniqueParametricVISol (Set.Icc (-1 : ℝ) 1) (fun _ _ ↦ (0 : ℝ)) yStar := fun h ↦
  not_viSolSet_singleton_zero (h 0)

/-- Sharpness witness: `G(x, y) = x` on `[-1, 1]` fails strong/strict monotonicity (`α = 0`) and
admits no unique parametric VI solution map. -/
theorem not_exists_isUniqueParametricVISol_Icc_const_param :
    ¬ ∃ yStar : ℝ → ℝ, IsUniqueParametricVISol (Set.Icc (-1 : ℝ) 1) (fun x _ ↦ x) yStar :=
  fun ⟨_, h⟩ ↦ not_viSolSet_singleton_zero (h 0)

/-- Sharpness witness: every parametric VI solution `yStar` of `G(x, y) = x` on `[-1, 1]` jumps
from `1` (`x < 0`) to `-1` (`0 < x`), so it is discontinuous at `0` (hence not `LipschitzWith K`
for any `K : ℝ≥0`). -/
theorem not_continuousAt_zero_of_isParametricVISol_Icc_const_param {yStar : ℝ → ℝ}
    (hsol : IsParametricVISol (Set.Icc (-1 : ℝ) 1) (fun x _ ↦ x) yStar) :
    ¬ ContinuousAt yStar 0 := by
  have hneg : ∀ x : ℝ, x < 0 → yStar x = 1 := fun x hx ↦ by
    have hvi := hsol.inner_nonneg x (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simp only [RCLike.inner_apply, conj_trivial] at hvi; nlinarith [(hsol.mem x).2]
  have hpos : ∀ x : ℝ, 0 < x → yStar x = -1 := fun x hx ↦ by
    have hvi := hsol.inner_nonneg x (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    simp only [RCLike.inner_apply, conj_trivial] at hvi; nlinarith [(hsol.mem x).1]
  intro hc
  have hleft : Tendsto yStar (𝓝[<] 0) (𝓝 1) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact (hneg x hx).symm
  have hright : Tendsto yStar (𝓝[>] 0) (𝓝 (-1)) := tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with x hx; exact (hpos x hx).symm
  linarith [tendsto_nhds_unique hc.continuousWithinAt.tendsto hleft,
    tendsto_nhds_unique hc.continuousWithinAt.tendsto hright]

end ParametricVIWitnesses

end GameTheory
