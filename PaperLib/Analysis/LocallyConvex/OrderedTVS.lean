/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Order.Prod.Lex.Basic

/-!
# Topologically Normal Cones and Klee's Open-Cone Decomposition in Ordered TVSs

This module develops foundational topological vector space theory for ordered real vector spaces
(following Aliprantis and Tourky, *Cones and Duality*, Sections 2.2–2.3) under standard Lean
axioms:

- **Order-convex (full) sets and full hulls**: `IsFullSet` and `fullHull`, together with
  order-interval containment, idempotence, and preservation of balancedness and convexity.
- **Topologically normal cones**: `IsTopNormalCone`, the existence of a neighborhood basis at `0`
  consisting of balanced full sets, equivalence with norm normality `IsNormalCone` on ordered
  real seminormed spaces, von Neumann boundedness of order intervals, Hausdorff order-limit
  uniqueness and the Archimedean property for antitone nets converging to `0`, and strong
  convergence of weakly null antitone nets in locally convex spaces.
- **Klee's open-cone decomposition theorem**: in an ordered real Fréchet space with a closed
  generating cone, `(U ∩ X_+) - (U ∩ X_+)` is a neighborhood of `0` for every neighborhood `U`
  of `0`.

## Main declarations

- `LocallyConvex.IsFullSet`, `LocallyConvex.isFullSet_def`, `LocallyConvex.isFullSet_iff`,
  `LocallyConvex.fullHull`, `LocallyConvex.fullHull_def`, `LocallyConvex.mem_fullHull_iff`,
  `LocallyConvex.isFullSet_fullHull`, `LocallyConvex.subset_fullHull`,
  `LocallyConvex.IsFullSet.fullHull_eq`, `LocallyConvex.IsFullSet.Icc_subset`,
  `LocallyConvex.fullHull_balanced`, `LocallyConvex.fullHull_convex`: order-convex sets and
  full hulls.
- `LocallyConvex.IsTopNormalCone`, `LocallyConvex.isTopNormalCone_def`,
  `LocallyConvex.isTopNormalCone_iff`,
  `LocallyConvex.IsTopNormalCone.exists_balanced_isFullSet_nhds`,
  `LocallyConvex.isTopNormalCone_iff_isNormalCone`: topologically normal cones, balanced full
  neighborhood bases, and equivalence with norm normality.
- `Bornology.IsVonNBounded.Icc_of_isTopNormalCone`,
  `Bornology.IsVonNBounded.of_orderBounded_of_isTopNormalCone`: von Neumann boundedness of order
  intervals and order-bounded sets.
- `LocallyConvex.IsTopNormalCone.eq_zero_of_nonneg_le_antitone_tendsto`,
  `LocallyConvex.IsTopNormalCone.isGLB_zero_of_antitone_tendsto`,
  `LocallyConvex.IsTopNormalCone.archimedean`,
  `LocallyConvex.IsTopNormalCone.tendsto_nhds_of_antitone_tendsto_toWeakSpace`: order-limit
  uniqueness, Archimedean property, and Dini-type weak-to-strong convergence of antitone nets.
- `IsFrechetSpace.nhds_zero_sub_nonneg_of_isClosed_isGeneratingCone`: Klee's open-cone
  decomposition theorem in ordered real Fréchet spaces.
- `LocallyConvex.isTopNormalCone_real`,
  `LocallyConvex.exists_partialOrder_not_isTopNormalCone_prod_real`: positive and negative
  separation witnesses on `ℝ` and `ℝ × ℝ`.

## References

* Eduard Emelyanov, Svetlana Gorokhova, *On automatic continuity of operators from ordered to
  topological vector spaces*, arXiv:2601.00283 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace LocallyConvex

/-! ### Full Sets and Full Hulls -/

section FullSets

/-- A subset `S` of a preordered type `X` is *full* (or *order-convex*) if `x ≤ z ≤ y` with
`x, y ∈ S` implies `z ∈ S`. -/
def IsFullSet {X : Type*} [Preorder X] (S : Set X) : Prop :=
  ∀ ⦃x y z : X⦄, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S

theorem isFullSet_def {X : Type*} [Preorder X] (S : Set X) :
    IsFullSet S = ∀ ⦃x y z : X⦄, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S := rfl

@[simp, grind =]
theorem isFullSet_iff {X : Type*} [Preorder X] (S : Set X) :
    IsFullSet S ↔ ∀ ⦃x y z : X⦄, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S := Iff.rfl

/-- The *full hull* (or *order-convex hull*) of a subset `S` in a preordered type `X` is the set
of all `z : X` sandwiched between two elements `x ≤ z ≤ y` of `S`. -/
def fullHull {X : Type*} [Preorder X] (S : Set X) : Set X :=
  {z : X | ∃ x ∈ S, ∃ y ∈ S, x ≤ z ∧ z ≤ y}

theorem fullHull_def {X : Type*} [Preorder X] (S : Set X) :
    fullHull S = {z : X | ∃ x ∈ S, ∃ y ∈ S, x ≤ z ∧ z ≤ y} := rfl

@[simp, grind =]
theorem mem_fullHull_iff {X : Type*} [Preorder X] {S : Set X} {z : X} :
    z ∈ fullHull S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≤ z ∧ z ≤ y := Iff.rfl

/-- The full hull of any subset is a full set. -/
theorem isFullSet_fullHull {X : Type*} [Preorder X] (S : Set X) :
    IsFullSet (fullHull S) := by
  rintro z₁ z₂ z ⟨x₁, hx₁, _, _, hx₁z₁, _⟩ ⟨_, _, y₂, hy₂, _, hz₂y₂⟩ hz₁z hzz₂
  exact ⟨x₁, hx₁, y₂, hy₂, hx₁z₁.trans hz₁z, hzz₂.trans hz₂y₂⟩

/-- Every subset is contained in its full hull. -/
theorem subset_fullHull {X : Type*} [Preorder X] (S : Set X) :
    S ⊆ fullHull S :=
  fun x hx ↦ ⟨x, hx, x, hx, le_rfl, le_rfl⟩

/-- A full set equals its own full hull. -/
theorem IsFullSet.fullHull_eq {X : Type*} [Preorder X] {S : Set X} (hS : IsFullSet S) :
    fullHull S = S :=
  subset_antisymm (fun _ ⟨_, hx, _, hy, hxz, hzy⟩ ↦ hS hx hy hxz hzy) (subset_fullHull S)

/-- A full set contains the closed order interval `[x, y]` between any two of its elements. -/
theorem IsFullSet.Icc_subset {X : Type*} [Preorder X] {S : Set X} (hS : IsFullSet S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : Set.Icc x y ⊆ S :=
  fun _ ⟨hxz, hzy⟩ ↦ hS hx hy hxz hzy

/-- The full hull of a balanced subset in an ordered real vector space is balanced. -/
theorem fullHull_balanced {X : Type*} [AddCommGroup X] [Module ℝ X] [Preorder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {S : Set X} (hS : Balanced ℝ S) :
    Balanced ℝ (fullHull S) := by
  intro a ha
  rintro _ ⟨z, ⟨x, hx, y, hy, hxz, hzy⟩, rfl⟩
  rcases le_total 0 a with ha0 | ha0
  · exact ⟨a • x, hS.smul_mem ha hx, a • y, hS.smul_mem ha hy,
      smul_le_smul_of_nonneg_left hxz ha0, smul_le_smul_of_nonneg_left hzy ha0⟩
  · have hna0 : 0 ≤ -a := neg_nonneg.mpr ha0
    have h1 : (-a) • x ≤ (-a) • z := smul_le_smul_of_nonneg_left hxz hna0
    have h2 : (-a) • z ≤ (-a) • y := smul_le_smul_of_nonneg_left hzy hna0
    have h1' : a • z ≤ a • x := by
      simpa only [neg_smul, neg_neg] using neg_le_neg_iff.mpr h1
    have h2' : a • y ≤ a • z := by
      simpa only [neg_smul, neg_neg] using neg_le_neg_iff.mpr h2
    exact ⟨a • y, hS.smul_mem ha hy, a • x, hS.smul_mem ha hx, h2', h1'⟩

/-- The full hull of a convex subset in an ordered real vector space is convex. -/
theorem fullHull_convex {X : Type*} [AddCommGroup X] [Module ℝ X] [Preorder X]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {S : Set X} (hS : Convex ℝ S) :
    Convex ℝ (fullHull S) := by
  rintro z₁ ⟨x₁, hx₁, y₁, hy₁, hxz₁, hzy₁⟩ z₂ ⟨x₂, hx₂, y₂, hy₂, hxz₂, hzy₂⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hS hx₁ hx₂ ha hb hab, a • y₁ + b • y₂, hS hy₁ hy₂ ha hb hab,
    add_le_add (smul_le_smul_of_nonneg_left hxz₁ ha) (smul_le_smul_of_nonneg_left hxz₂ hb),
    add_le_add (smul_le_smul_of_nonneg_left hzy₁ ha) (smul_le_smul_of_nonneg_left hzy₂ hb)⟩

end FullSets

/-! ### Topologically Normal Cones -/

section TopNormalCone

/-- A preordered topological space `X` with `0` has a *topologically normal cone* if the
neighborhood filter of `0` admits a basis of full sets. -/
def IsTopNormalCone (X : Type*) [Zero X] [Preorder X] [TopologicalSpace X] : Prop :=
  ∀ U ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : X), IsFullSet V ∧ V ⊆ U

theorem isTopNormalCone_def (X : Type*) [Zero X] [Preorder X] [TopologicalSpace X] :
    IsTopNormalCone X = ∀ U ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : X), IsFullSet V ∧ V ⊆ U := rfl

@[simp, grind =]
theorem isTopNormalCone_iff (X : Type*) [Zero X] [Preorder X] [TopologicalSpace X] :
    IsTopNormalCone X ↔ ∀ U ∈ 𝓝 (0 : X), ∃ V ∈ 𝓝 (0 : X), IsFullSet V ∧ V ⊆ U := Iff.rfl

/-- In an ordered real topological vector space with a topologically normal cone, the
neighborhood filter of `0` has a basis of balanced full sets. -/
theorem IsTopNormalCone.exists_balanced_isFullSet_nhds {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsTopNormalCone X) {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    ∃ V ∈ 𝓝 (0 : X), Balanced ℝ V ∧ IsFullSet V ∧ V ⊆ U := by
  obtain ⟨W, hW, hW_full, hWU⟩ := hnorm U hU
  obtain ⟨V, ⟨hV, hV_bal⟩, hVW⟩ := (nhds_basis_balanced ℝ X).mem_iff.mp hW
  refine ⟨fullHull V, Filter.mem_of_superset hV (subset_fullHull V), fullHull_balanced hV_bal,
    isFullSet_fullHull V, fun z ⟨x, hx, y, hy, hxz, hzy⟩ ↦ hWU (hW_full (hVW hx) (hVW hy) hxz hzy)⟩

/-- On an ordered real seminormed space, topological normality of the positive cone is equivalent
to norm normality (`IsNormalCone`). -/
theorem isTopNormalCone_iff_isNormalCone {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] :
    IsTopNormalCone X ↔ IsNormalCone X := by
  refine ⟨fun htop ↦ ?_, fun hnorm U hU ↦ ?_⟩
  · obtain ⟨V, hV, hV_full, hV_ball⟩ :=
      htop (Metric.ball (0 : X) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨2 / r, by positivity, fun x y hx hxy ↦ ?_⟩
    have h0V : (0 : X) ∈ V := hrV (Metric.mem_ball_self hr)
    by_cases hy0 : ‖y‖ = 0
    · suffices hx0 : ‖x‖ = 0 by rw [hx0, hy0, mul_zero]
      refine le_antisymm ?_ (norm_nonneg x)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hy_mem : ε⁻¹ • y ∈ V := hrV <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hy0, mul_zero]
        exact hr
      have hx_mem : ε⁻¹ • x ∈ V :=
        hV_full h0V hy_mem (smul_nonneg (inv_nonneg.mpr hε.le) hx)
          (smul_le_smul_of_nonneg_left hxy (inv_nonneg.mpr hε.le))
      have hx_lt := hV_ball hx_mem
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hε), inv_mul_lt_iff₀ hε, mul_one] at hx_lt
      exact hx_lt.le
    · have hypos : 0 < ‖y‖ := (norm_nonneg y).lt_of_ne' hy0
      let t : ℝ := (r / 2) / ‖y‖
      have htpos : 0 < t := by positivity
      have hy_mem : t • y ∈ V := hrV <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hy0]
        linarith
      have hx_mem : t • x ∈ V :=
        hV_full h0V hy_mem (smul_nonneg htpos.le hx) (smul_le_smul_of_nonneg_left hxy htpos.le)
      have hx_lt := hV_ball hx_mem
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hx_lt
      have hinv : t⁻¹ = (2 / r) * ‖y‖ := by dsimp only [t]; field_simp
      calc ‖x‖ = t⁻¹ * (t * ‖x‖) := by rw [inv_mul_cancel_left₀ htpos.ne']
        _ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hx_lt.le (inv_nonneg.mpr htpos.le)
        _ = (2 / r) * ‖y‖ := by rw [mul_one, hinv]
  · obtain ⟨M, hM, hM_bound⟩ := hnorm.norm_le_of_le_of_le
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := r / (2 * M)
    have hδ : 0 < δ := by positivity
    refine ⟨fullHull (Metric.ball (0 : X) δ),
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) (subset_fullHull _),
      isFullSet_fullHull _, fun z ⟨x, hx, y, hy, hxz, hzy⟩ ↦ hrU ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
    calc ‖z‖ ≤ M * (‖x‖ + ‖y‖) := hM_bound x z y hxz hzy
      _ < M * (δ + δ) := mul_lt_mul_of_pos_left (add_lt_add hx hy) hM
      _ = r := by dsimp only [δ]; field_simp; ring

end TopNormalCone

/-! ### Boundedness of Order Intervals and Order-Limit Theorems -/

section BoundedAndLimits

/-- In an ordered real topological vector space with a topologically normal cone, every closed
order interval `Set.Icc a b` is von Neumann bounded. -/
theorem _root_.Bornology.IsVonNBounded.Icc_of_isTopNormalCone {X : Type*}
    [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsTopNormalCone X) (a b : X) :
    Bornology.IsVonNBounded ℝ (Set.Icc a b) := by
  intro U hU
  obtain ⟨V, hV, hV_full, hVU⟩ := hnorm U hU
  have hab : Bornology.IsVonNBounded ℝ ({a, b} : Set X) :=
    Set.Finite.isVonNBounded (𝕜 := ℝ) ((Set.finite_singleton b).insert a)
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hab hV)
  refine absorbs_iff_norm.mpr ⟨max r 1, fun c hc ↦ ?_⟩
  have hcr : r ≤ ‖c‖ := (le_max_left r 1).trans hc
  have hc1 : 1 ≤ ‖c‖ := (le_max_right r 1).trans hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hc1
    linarith
  have hsub := hr c hcr
  have haV : c⁻¹ • a ∈ V := (mem_smul_set_iff_inv_smul_mem₀ hc0 V a).mp (hsub (by simp))
  have hbV : c⁻¹ • b ∈ V := (mem_smul_set_iff_inv_smul_mem₀ hc0 V b).mp (hsub (by simp))
  intro z ⟨haz, hzb⟩
  refine smul_set_mono hVU ((mem_smul_set_iff_inv_smul_mem₀ hc0 V z).mpr ?_)
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hnc0 : 0 ≤ -c⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hc_neg.le)
    have h1 : (-c⁻¹) • a ≤ (-c⁻¹) • z := smul_le_smul_of_nonneg_left haz hnc0
    have h2 : (-c⁻¹) • z ≤ (-c⁻¹) • b := smul_le_smul_of_nonneg_left hzb hnc0
    have h1' : c⁻¹ • z ≤ c⁻¹ • a := by
      simpa only [neg_smul, neg_neg] using neg_le_neg_iff.mpr h1
    have h2' : c⁻¹ • b ≤ c⁻¹ • z := by
      simpa only [neg_smul, neg_neg] using neg_le_neg_iff.mpr h2
    exact hV_full hbV haV h2' h1'
  · exact absurd rfl hc0
  · exact hV_full haV hbV (smul_le_smul_of_nonneg_left haz (inv_nonneg.mpr hc_pos.le))
      (smul_le_smul_of_nonneg_left hzb (inv_nonneg.mpr hc_pos.le))

/-- In an ordered real topological vector space with a topologically normal cone, every
order-bounded subset `S ⊆ Set.Icc a b` is von Neumann bounded. -/
theorem _root_.Bornology.IsVonNBounded.of_orderBounded_of_isTopNormalCone {X : Type*}
    [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsTopNormalCone X) {S : Set X} {a b : X} (hS : S ⊆ Set.Icc a b) :
    Bornology.IsVonNBounded ℝ S :=
  (Bornology.IsVonNBounded.Icc_of_isTopNormalCone hnorm a b).subset hS

/-- In a Hausdorff ordered topological space with a topologically normal cone, if an antitone net
`x : ι → X` of nonnegative elements converges to `0`, then any `y` satisfying `0 ≤ y ≤ x i` for all
`i` equals `0`. -/
theorem IsTopNormalCone.eq_zero_of_nonneg_le_antitone_tendsto {ι X : Type*}
    [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    [AddCommGroup X] [TopologicalSpace X] [T2Space X] [PartialOrder X]
    (hnorm : IsTopNormalCone X) {x : ι → X} (_hant : Antitone x)
    (hlim : Tendsto x atTop (𝓝 0)) {y : X} (hy0 : 0 ≤ y) (hyx : ∀ i, y ≤ x i) :
    y = 0 := by
  have hmem : ∀ U ∈ 𝓝 (0 : X), y ∈ U := fun U hU ↦ by
    obtain ⟨V, hV, hV_full, hVU⟩ := hnorm U hU
    obtain ⟨i, hi⟩ := (hlim.eventually hV).exists
    exact hVU (hV_full (mem_of_mem_nhds hV) hi hy0 (hyx i))
  have h0 : Tendsto (fun _ : Unit ↦ y) atTop (𝓝 0) := fun U hU ↦
    Filter.eventually_atTop.mpr ⟨(), fun _ _ ↦ hmem U hU⟩
  exact tendsto_nhds_unique tendsto_const_nhds h0

/-- In an ordered topological additive group with a closed topologically normal cone, the limit `0`
of an antitone net of nonnegative elements is its greatest lower bound. -/
theorem IsTopNormalCone.isGLB_zero_of_antitone_tendsto {ι X : Type*}
    [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X]
    (_hnorm : IsTopNormalCone X) (hclosed : IsClosed {z : X | 0 ≤ z})
    {x : ι → X} (_hant : Antitone x) (hnonneg : ∀ i, 0 ≤ x i)
    (hlim : Tendsto x atTop (𝓝 0)) :
    IsGLB (Set.range x) 0 := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hnonneg i
  · have hsub : Tendsto (fun i ↦ x i - b) atTop (𝓝 (0 - b)) := hlim.sub tendsto_const_nhds
    rw [zero_sub] at hsub
    have hmem : ∀ i, x i - b ∈ {z : X | 0 ≤ z} := fun i ↦
      sub_nonneg.mpr (hb (Set.mem_range_self i))
    have hnb : 0 ≤ -b := hclosed.mem_of_tendsto hsub (Eventually.of_forall hmem)
    exact neg_nonneg.mp hnb

/-- Every Hausdorff ordered real topological vector space with a topologically normal cone is
archimedean: if `0 ≤ x` and `(n : ℝ) • x ≤ y` for all `n : ℕ`, then `x = 0`. -/
theorem IsTopNormalCone.archimedean {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X] [T2Space X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsTopNormalCone X) {x y : X} (hx0 : 0 ≤ x)
    (harch : ∀ n : ℕ, (n : ℝ) • x ≤ y) :
    x = 0 := by
  let seq : ℕ → X := fun n ↦ ((n : ℝ) + 1)⁻¹ • y
  have hy0 : 0 ≤ y := by simpa using harch 0
  have hant : Antitone seq := fun m n hmn ↦ by
    dsimp only [seq]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ hm1 (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact smul_le_smul_of_nonneg_right hle hy0
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto seq atTop (𝓝 0) := by
    have hsm := hinv_lim.smul (tendsto_const_nhds (x := y))
    rwa [zero_smul] at hsm
  refine hnorm.eq_zero_of_nonneg_le_antitone_tendsto hant hlim hx0 fun n ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : ((n + 1 : ℕ) : ℝ) • x ≤ y := harch (n + 1)
  push_cast at hle
  calc x = ((n : ℝ) + 1)⁻¹ • (((n : ℝ) + 1) • x) := by rw [inv_smul_smul₀ hn1.ne']
    _ ≤ ((n : ℝ) + 1)⁻¹ • y := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hn1.le)

/-- In a locally convex ordered real topological vector space with a topologically normal cone, any
antitone net of nonnegative elements that converges weakly to `0` also converges to `0` in the
original topology. -/
theorem IsTopNormalCone.tendsto_nhds_of_antitone_tendsto_toWeakSpace {ι X : Type*}
    [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hnorm : IsTopNormalCone X) {x : ι → X} (hant : Antitone x) (hnonneg : ∀ i, 0 ≤ x i)
    (hweak : Tendsto (fun i ↦ toWeakSpace ℝ X (x i)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let C : Set X := convexHull ℝ (x '' Set.Ici i₀)
  have hC_conv : Convex ℝ C := convex_convexHull ℝ _
  have h0_weak_cl : (0 : WeakSpace ℝ X) ∈ closure (toWeakSpace ℝ X '' C) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.mp (hweak.eventually hW)
    obtain ⟨j, hji₀, hji₁⟩ := exists_ge_ge i₀ i₁
    refine ⟨toWeakSpace ℝ X (x j), hi₁ j hji₁, ?_⟩
    exact ⟨x j, subset_convexHull ℝ _ ⟨j, hji₀, rfl⟩, rfl⟩
  have h0_cl : (0 : X) ∈ closure C := by
    have heq := hC_conv.toWeakSpace_closure ℝ
    have h0' : toWeakSpace ℝ X 0 ∈ (toWeakSpace ℝ X) '' closure C := by
      rw [map_zero, heq]
      exact h0_weak_cl
    obtain ⟨z, hz, hz0⟩ := h0'
    exact (toWeakSpace ℝ X).injective hz0 ▸ hz
  rw [tendsto_nhds]
  intro U hU h0U
  obtain ⟨V, hV, hV_bal, hV_full, hVU⟩ := hnorm.exists_balanced_isFullSet_nhds (hU.mem_nhds h0U)
  obtain ⟨w, hwV, hwC⟩ := mem_closure_iff_nhds.mp h0_cl V hV
  rw [mem_convexHull_iff_exists_fintype] at hwC
  obtain ⟨κ, _, c, p, hc0, hc1, hp_mem, rfl⟩ := hwC
  choose idx hidx_ge hidx_eq using fun k : κ ↦ hp_mem k
  have hex_ub : ∀ s : Finset κ, ∃ m : ι, i₀ ≤ m ∧ ∀ k ∈ s, idx k ≤ m := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨i₀, le_rfl, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
    | @insert a s' _ ih =>
      obtain ⟨m', hm'0, hm's⟩ := ih
      obtain ⟨m, hmm', hma⟩ := exists_ge_ge m' (idx a)
      refine ⟨m, hm'0.trans hmm', fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hma
      · exact (hm's k hk').trans hmm'
  obtain ⟨m, _, hm_ge⟩ := hex_ub Finset.univ
  have hm_le_sum : x m ≤ ∑ k : κ, c k • p k := by
    calc x m = (∑ k : κ, c k) • x m := by rw [hc1, one_smul]
      _ = ∑ k : κ, c k • x m := Finset.sum_smul
      _ ≤ ∑ k : κ, c k • p k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← hidx_eq k]
        exact smul_le_smul_of_nonneg_left (hant (hm_ge k (Finset.mem_univ k))) (hc0 k)
  have h0V : (0 : X) ∈ V := hV_bal.zero_mem (Filter.nonempty_of_mem hV)
  filter_upwards [eventually_ge_atTop m] with j hjm
  have hxj_le : x j ≤ ∑ k : κ, c k • p k := (hant hjm).trans hm_le_sum
  exact hVU (hV_full h0V hwV (hnonneg j) hxj_le)

end BoundedAndLimits

/-! ### Klee's Open-Cone Decomposition Theorem in Fréchet Spaces -/

section KleeOpenCone

/-- **Klee's open-cone decomposition theorem**: in an ordered real Fréchet space `X` whose
positive cone `{x : X | 0 ≤ x}` is closed and generating, `(U ∩ {x : X | 0 ≤ x}) -
(U ∩ {x : X | 0 ≤ x})` is a neighborhood of `0` for every neighborhood `U` of `0`. -/
theorem _root_.IsFrechetSpace.nhds_zero_sub_nonneg_of_isClosed_isGeneratingCone {X : Type*}
    [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hF : IsFrechetSpace ℝ X]
    [Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {U : Set X} (hU : U ∈ 𝓝 (0 : X)) :
    (U ∩ {x : X | 0 ≤ x}) - (U ∩ {x : X | 0 ≤ x}) ∈ 𝓝 (0 : X) := by
  have := hF.isUniformAddGroup
  have := hF.baireSpace
  have := hF.completeSpace
  have := hF.locallyConvexSpace
  have := hF.t2Space
  obtain ⟨p, hp_mono, hp_ws⟩ := hF.exists_monotone_nat
  let K : Set X := {x : X | 0 ≤ x}
  let V : ℕ → Set X := fun k ↦ (p k).ball 0 ((1 / 2 : ℝ) ^ k)
  let B : ℕ → Set X := fun k ↦ V k ∩ K
  let D : ℕ → Set X := fun k ↦ B k - B k
  have hV_nhds : ∀ k : ℕ, V k ∈ 𝓝 (0 : X) := fun k ↦
    (p k).ball_mem_nhds (hp_ws.continuous_seminorm k) (by positivity)
  have hV_mono : Antitone V := fun j k hjk x hx ↦ by
    rw [Seminorm.mem_ball_zero] at hx ⊢
    calc p j x ≤ p k x := hp_mono hjk x
      _ < (1 / 2 : ℝ) ^ k := hx
      _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
  have hclD_nhds : ∀ k : ℕ, closure (D k) ∈ 𝓝 (0 : X) := fun k ↦ by
    have hD_symm : ∀ x ∈ D k, -x ∈ D k := by
      rintro _ ⟨y, hy, z, hz, rfl⟩
      exact ⟨z, hz, y, hy, (neg_sub y z).symm⟩
    have hB_conv : Convex ℝ (B k) :=
      ((p k).convex_ball 0 ((1 / 2 : ℝ) ^ k)).inter
        (fun _ hx _ hy a b ha hb _ ↦ add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy))
    have hD_conv : Convex ℝ (D k) := hB_conv.sub hB_conv
    have hcover : (⋃ n : ℕ, closure (((n : ℝ) + 1) • D k)) = univ := by
      refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
      obtain ⟨y, z, hy0, hz0, rfl⟩ := hgen x
      obtain ⟨n, hn⟩ := exists_nat_gt (max (p k y) (p k z) * (2 : ℝ) ^ k)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hscale : ∀ w : X, 0 ≤ w → p k w ≤ max (p k y) (p k z) → ((n : ℝ) + 1)⁻¹ • w ∈ B k :=
        fun w hw0 hwm ↦ by
          refine ⟨?_, smul_nonneg (inv_nonneg.mpr hn1.le) hw0⟩
          rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hn1), inv_mul_lt_iff₀ hn1]
          calc p k w ≤ max (p k y) (p k z) := hwm
            _ = (max (p k y) (p k z) * (2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) := by
                rw [mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), mul_one]
            _ < (n : ℝ) * ((1 / 2 : ℝ) ^ k) := mul_lt_mul_of_pos_right hn (by positivity)
            _ < ((n : ℝ) + 1) * ((1 / 2 : ℝ) ^ k) :=
                mul_lt_mul_of_pos_right (by linarith) (by positivity)
      refine ⟨n, subset_closure ⟨((n : ℝ) + 1)⁻¹ • y - ((n : ℝ) + 1)⁻¹ • z,
        ⟨_, hscale y hy0 (le_max_left _ _), _, hscale z hz0 (le_max_right _ _), rfl⟩, ?_⟩⟩
      dsimp only
      rw [smul_sub, smul_inv_smul₀ hn1.ne', smul_inv_smul₀ hn1.ne']
    obtain ⟨n, hne⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcover
    obtain ⟨x₀, hx₀⟩ := hne
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let f : X ≃ₜ X := Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ (inv_ne_zero hn1.ne')
    have hsmul_eq : f '' (((n : ℝ) + 1) • D k) = D k := by
      ext u
      simp only [f, Homeomorph.smulOfNeZero_apply, mem_image, mem_smul_set]
      refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, hvu⟩ ↦ ?_,
        fun hu ↦ ⟨((n : ℝ) + 1) • u, ⟨u, hu, rfl⟩, inv_smul_smul₀ hn1.ne' u⟩⟩
      rw [inv_smul_smul₀ hn1.ne'] at hvu
      exact hvu ▸ hv
    have hcl_open : IsOpen (f '' interior (closure (((n : ℝ) + 1) • D k))) :=
      f.isOpenMap _ isOpen_interior
    have hcl_sub : f '' interior (closure (((n : ℝ) + 1) • D k)) ⊆ closure (D k) := by
      calc f '' interior (closure (((n : ℝ) + 1) • D k))
          ⊆ f '' closure (((n : ℝ) + 1) • D k) := image_mono interior_subset
        _ = closure (f '' (((n : ℝ) + 1) • D k)) := f.image_closure _
        _ = closure (D k) := by rw [hsmul_eq]
    let x₁ : X := f x₀
    have hx₁_nhds : closure (D k) ∈ 𝓝 x₁ :=
      Filter.mem_of_superset (hcl_open.mem_nhds ⟨x₀, hx₀, rfl⟩) hcl_sub
    have h0_nhds : (fun w ↦ x₁ + w) ⁻¹' closure (D k) ∈ 𝓝 (0 : X) :=
      (continuous_const.add continuous_id).continuousAt (by simpa using hx₁_nhds)
    have h0_nhds_neg : (fun w ↦ -x₁ + w) ⁻¹' closure (D k) ∈ 𝓝 (0 : X) := by
      have hsub : (fun w ↦ x₁ - w) ⁻¹' closure (D k) ∈ 𝓝 (0 : X) :=
        (continuous_const.sub continuous_id).continuousAt (by simpa using hx₁_nhds)
      refine Filter.mem_of_superset hsub fun w hw ↦ ?_
      have hneg_sub : Neg.neg '' D k ⊆ D k := by rintro _ ⟨v, hv, rfl⟩; exact hD_symm v hv
      have hcl_neg := (closure_mono hneg_sub)
        (image_closure_subset_closure_image continuous_neg ⟨x₁ - w, hw, rfl⟩)
      simpa [sub_eq_add_neg, add_comm] using hcl_neg
    refine Filter.mem_of_superset (Filter.inter_mem h0_nhds h0_nhds_neg) fun w ⟨hw1, hw2⟩ ↦ ?_
    have hmid := hD_conv.closure hw1 hw2 (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have hEq : (2⁻¹ : ℝ) • (x₁ + w) + (2⁻¹ : ℝ) • (-x₁ + w) = w := by
      rw [smul_add, smul_add, smul_neg]
      have h1 : (2⁻¹ : ℝ) • w + (2⁻¹ : ℝ) • w = w := by rw [← add_smul]; norm_num
      calc (2⁻¹ : ℝ) • x₁ + (2⁻¹ : ℝ) • w + (-((2⁻¹ : ℝ) • x₁) + (2⁻¹ : ℝ) • w)
          = ((2⁻¹ : ℝ) • x₁ + -((2⁻¹ : ℝ) • x₁)) + ((2⁻¹ : ℝ) • w + (2⁻¹ : ℝ) • w) := by abel
        _ = w := by rw [add_neg_cancel, zero_add, h1]
    rwa [hEq] at hmid
  obtain ⟨⟨s₀, r₀⟩, hr₀, hs₀U⟩ := hp_ws.hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / r₀)
  let k₀ : ℕ := max (s₀.sup id) n₀ + 2
  have hk₀_sub : V (k₀ - 2) ⊆ U := by
    have hsup_le : s₀.sup p ≤ p (k₀ - 2) :=
      Finset.sup_le fun i hi ↦ hp_mono ((Finset.le_sup (f := id) hi).trans (by omega))
    have hpow_lt : (1 / 2 : ℝ) ^ (k₀ - 2) < r₀ := by
      have hk02 : (n₀ : ℝ) ≤ (k₀ - 2 : ℕ) := by exact_mod_cast (show n₀ ≤ k₀ - 2 by omega)
      have h2n : ((n₀ : ℝ) + 1) ≤ (2 : ℝ) ^ (k₀ - 2) := by
        have hlt := Nat.lt_two_pow_self (n := k₀ - 2)
        have hlt' : ((k₀ - 2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k₀ - 2) := by exact_mod_cast hlt
        linarith
      rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hr₀]
      rw [one_div] at hn₀
      linarith
    intro x hx
    rw [Seminorm.mem_ball_zero] at hx
    refine hs₀U ?_
    rw [Seminorm.mem_ball_zero]
    exact (hsup_le x).trans_lt (hx.trans hpow_lt)
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ V m ⊆ closure (D k) := fun k ↦ by
    obtain ⟨⟨s, r⟩, hr, hsr⟩ := hp_ws.hasBasis_zero_ball.mem_iff.mp (hclD_nhds k)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    let m : ℕ := max k (max (s.sup id) n)
    refine ⟨m, le_max_left _ _, fun x hx ↦ hsr ?_⟩
    rw [Seminorm.mem_ball_zero] at hx ⊢
    have hsup_le : s.sup p ≤ p m :=
      Finset.sup_le fun i hi ↦ hp_mono ((Finset.le_sup (f := id) hi).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    have hpow_lt : (1 / 2 : ℝ) ^ m < r := by
      have hm_ge : (n : ℝ) ≤ m := by exact_mod_cast (le_max_right _ n).trans (le_max_right k _)
      have h2n : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
        have hlt : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
        linarith
      rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hr]
      rw [one_div] at hn
      linarith
    exact (hsup_le x).trans_lt (hx.trans hpow_lt)
  choose idx hidx_ge hidx_sub using hex_m
  let m : ℕ → ℕ := Nat.rec (idx k₀) (fun j prev ↦ max (prev + 1) (idx (k₀ + j + 1)))
  have hm_ge_idx : ∀ j : ℕ, idx (k₀ + j) ≤ m j := fun j ↦ by
    cases j with
    | zero => simp [m]
    | succ j => exact le_max_right _ _
  have hm_ge_kj : ∀ j : ℕ, k₀ + j ≤ m j := fun j ↦ (hidx_ge (k₀ + j)).trans (hm_ge_idx j)
  have hm_sub : ∀ j : ℕ, V (m j) ⊆ closure (D (k₀ + j)) := fun j ↦
    (hV_mono (hm_ge_idx j)).trans (hidx_sub (k₀ + j))
  refine Filter.mem_of_superset (hV_nhds (m 0)) fun x hx ↦ ?_
  have hstep : ∀ (j : ℕ) (r : X), r ∈ V (m j) →
      ∃ y z : X, y ∈ B (k₀ + j) ∧ z ∈ B (k₀ + j) ∧ r - (y - z) ∈ V (m (j + 1)) := by
    intro j r hr
    have hr_cl : r ∈ closure (D (k₀ + j)) := hm_sub j hr
    have hnhds_r : {w : X | w - r ∈ V (m (j + 1))} ∈ 𝓝 r :=
      (continuous_id.sub continuous_const).continuousAt (by simpa using hV_nhds (m (j + 1)))
    obtain ⟨_, hwr, y, hy, z, hz, rfl⟩ := mem_closure_iff_nhds.mp hr_cl _ hnhds_r
    refine ⟨y, z, hy, hz, ?_⟩
    have hwr' : p (m (j + 1)) ((y - z) - r) < (1 / 2 : ℝ) ^ m (j + 1) := by
      change (y - z) - r ∈ V (m (j + 1)) at hwr
      dsimp only [V] at hwr
      rwa [Seminorm.mem_ball_zero] at hwr
    dsimp only [V]
    rw [Seminorm.mem_ball_zero]
    have hneg : r - (y - z) = -((y - z) - r) := by abel
    rw [hneg, map_neg_eq_map]
    exact hwr'
  let Step : Type _ := Σ' (j : ℕ) (r : X), r ∈ V (m j)
  have hchoice : ∀ st : Step,
      ∃ (y z : X) (hr' : st.2.1 - (y - z) ∈ V (m (st.1 + 1))),
        y ∈ B (k₀ + st.1) ∧ z ∈ B (k₀ + st.1) := by
    rintro ⟨j, r, hr⟩
    obtain ⟨y, z, hy, hz, hr'⟩ := hstep j r hr
    exact ⟨y, z, hr', hy, hz⟩
  choose fy fz hfr' hfy_mem hfz_mem using hchoice
  let state : ℕ → Step := Nat.rec ⟨0, x, hx⟩ fun j st ↦
    ⟨st.1 + 1, st.2.1 - (fy st - fz st), hfr' st⟩
  have hstate_j : ∀ j : ℕ, (state j).1 = j := fun j ↦ by
    induction j with
    | zero => rfl
    | succ k ih =>
      change (state k).1 + 1 = k + 1
      rw [ih]
  let rem : ℕ → X := fun j ↦ (state j).2.1
  let yseq : ℕ → X := fun j ↦ fy (state j)
  let zseq : ℕ → X := fun j ↦ fz (state j)
  have hrem_mem : ∀ j : ℕ, rem j ∈ V (m j) := fun j ↦
    Eq.subst (motive := fun k ↦ (state j).2.1 ∈ V (m k)) (hstate_j j) (state j).2.2
  have hy_mem : ∀ j : ℕ, yseq j ∈ B (k₀ + j) := fun j ↦
    Eq.subst (motive := fun k ↦ fy (state j) ∈ B (k₀ + k)) (hstate_j j) (hfy_mem (state j))
  have hz_mem : ∀ j : ℕ, zseq j ∈ B (k₀ + j) := fun j ↦
    Eq.subst (motive := fun k ↦ fz (state j) ∈ B (k₀ + k)) (hstate_j j) (hfz_mem (state j))
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, (yseq j - zseq j) = x - rem M := fun M ↦ by
    induction M with
    | zero => simp [rem, state]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      change x - rem k + (yseq k - zseq k) = x - (rem k - (yseq k - zseq k))
      abel
  have hy_bound : ∀ n j : ℕ, n ≤ k₀ + j → p n (yseq j) ≤ (1 / 2 : ℝ) ^ (k₀ + j) := fun n j hnj ↦ by
    have hlt : p (k₀ + j) (yseq j) < (1 / 2 : ℝ) ^ (k₀ + j) := by
      have hmem := (hy_mem j).1
      dsimp only [V] at hmem
      rwa [Seminorm.mem_ball_zero] at hmem
    exact (hp_mono hnj (yseq j)).trans hlt.le
  have hz_bound : ∀ n j : ℕ, n ≤ k₀ + j → p n (zseq j) ≤ (1 / 2 : ℝ) ^ (k₀ + j) := fun n j hnj ↦ by
    have hlt : p (k₀ + j) (zseq j) < (1 / 2 : ℝ) ^ (k₀ + j) := by
      have hmem := (hz_mem j).1
      dsimp only [V] at hmem
      rwa [Seminorm.mem_ball_zero] at hmem
    exact (hp_mono hnj (zseq j)).trans hlt.le
  have hsem_sum : ∀ (q : Seminorm ℝ X) (s : Finset ℕ) (f : ℕ → X),
      q (∑ j ∈ s, f j) ≤ ∑ j ∈ s, q (f j) := by
    classical
    intro q s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add q (f a) _).trans (add_le_add_right ih (q (f a)))
  have hgeom_ico : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ j = 2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ico_succ_top hak, ih, pow_succ]
      ring
  have hcauchy_of_bound : ∀ (wseq : ℕ → X),
      (∀ n j : ℕ, n ≤ k₀ + j → p n (wseq j) ≤ (1 / 2 : ℝ) ^ (k₀ + j)) →
      CauchySeq (fun M : ℕ ↦ ∑ j ∈ Finset.range M, wseq j) := by
    intro wseq hw_bound
    rw [cauchySeq_iff, uniformity_eq_comap_nhds_zero]
    rintro _ ⟨W, hW, hsub⟩
    obtain ⟨⟨s, r⟩, hr, hsr⟩ := hp_ws.hasBasis_zero_ball.mem_iff.mp hW
    let n : ℕ := s.sup id
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
    have hsum_le : ∀ A B : ℕ, max n N ≤ A → A ≤ B →
        (s.sup p) (∑ j ∈ Finset.range B, wseq j - ∑ j ∈ Finset.range A, wseq j) < r := by
      intro A B hA hAB
      rw [← Finset.sum_Ico_eq_sub _ hAB]
      have hsup_p : s.sup p ≤ p n := Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)
      have hico_le : ∑ j ∈ Finset.Ico A B, (1 / 2 : ℝ) ^ (k₀ + j) ≤ 2 * (1 / 2 : ℝ) ^ A := by
        calc ∑ j ∈ Finset.Ico A B, (1 / 2 : ℝ) ^ (k₀ + j)
            = (1 / 2 : ℝ) ^ k₀ * ∑ j ∈ Finset.Ico A B, (1 / 2 : ℝ) ^ j := by
              simp_rw [pow_add, Finset.mul_sum]
          _ = (1 / 2 : ℝ) ^ k₀ * (2 * (1 / 2 : ℝ) ^ A - 2 * (1 / 2 : ℝ) ^ B) := by
              rw [hgeom_ico A B hAB]
          _ ≤ 1 * (2 * (1 / 2 : ℝ) ^ A) := by
              have h1 : (1 / 2 : ℝ) ^ k₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              have h2 : 2 * (1 / 2 : ℝ) ^ A - 2 * (1 / 2 : ℝ) ^ B ≤ 2 * (1 / 2 : ℝ) ^ A := by
                linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ B by positivity]
              exact mul_le_mul h1 h2 (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hAB) (by norm_num))) zero_le_one
          _ = 2 * (1 / 2 : ℝ) ^ A := one_mul _
      have hpow_r : 2 * (1 / 2 : ℝ) ^ A < r := by
        have hNA : (N : ℝ) ≤ A := by exact_mod_cast (le_max_right n N).trans hA
        have h2A : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ A := by
          have hlt : (A : ℝ) + 1 ≤ (2 : ℝ) ^ A := by exact_mod_cast Nat.lt_two_pow_self (n := A)
          linarith
        have hposA : (0 : ℝ) < (2 : ℝ) ^ A := by positivity
        calc 2 * (1 / 2 : ℝ) ^ A = 2 / (2 : ℝ) ^ A := by rw [one_div, inv_pow]; ring
          _ ≤ 2 / ((N : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2A
          _ < r := by
              rw [div_lt_iff₀ (by positivity)]
              have h2r : 2 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
              nlinarith
      calc (s.sup p) (∑ j ∈ Finset.Ico A B, wseq j)
          ≤ p n (∑ j ∈ Finset.Ico A B, wseq j) := hsup_p _
        _ ≤ ∑ j ∈ Finset.Ico A B, p n (wseq j) := hsem_sum (p n) _ _
        _ ≤ ∑ j ∈ Finset.Ico A B, (1 / 2 : ℝ) ^ (k₀ + j) :=
          Finset.sum_le_sum fun j hj ↦
            hw_bound n j ((le_max_left n N).trans (hA.trans ((Finset.mem_Ico.mp hj).1.trans
              (Nat.le_add_left j k₀))))
        _ ≤ 2 * (1 / 2 : ℝ) ^ A := hico_le
        _ < r := hpow_r
    refine ⟨max n N, fun M₁ hM₁ M₂ hM₂ ↦ hsub (hsr ?_)⟩
    rw [Seminorm.mem_ball_zero]
    dsimp only
    rcases le_total M₁ M₂ with h12 | h21
    · exact hsum_le M₁ M₂ hM₁ h12
    · rw [← neg_sub, map_neg_eq_map]
      exact hsum_le M₂ M₁ hM₂ h21
  obtain ⟨yLim, hyLim⟩ := cauchySeq_tendsto_of_complete (hcauchy_of_bound yseq hy_bound)
  obtain ⟨zLim, hzLim⟩ := cauchySeq_tendsto_of_complete (hcauchy_of_bound zseq hz_bound)
  have hyLim_nonneg : 0 ≤ yLim :=
    hclosed.mem_of_tendsto hyLim
      (Eventually.of_forall fun M ↦ Finset.sum_nonneg fun j _ ↦ (hy_mem j).2)
  have hzLim_nonneg : 0 ≤ zLim :=
    hclosed.mem_of_tendsto hzLim
      (Eventually.of_forall fun M ↦ Finset.sum_nonneg fun j _ ↦ (hz_mem j).2)
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    rw [hp_ws.hasBasis_zero_ball.tendsto_right_iff]
    rintro ⟨s, ε⟩ hε
    let i : ℕ := s.sup id
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (max i N)] with j hj
    rw [Seminorm.mem_ball_zero]
    have hij : i ≤ k₀ + j := (le_max_left i N).trans (hj.trans (Nat.le_add_left j k₀))
    have hpow_lt : (1 / 2 : ℝ) ^ (k₀ + j) < ε := by
      have hNj : (N : ℝ) ≤ (k₀ : ℝ) + (j : ℝ) := by
        exact_mod_cast (le_max_right i N).trans (hj.trans (Nat.le_add_left j k₀))
      have h2j : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (k₀ + j) := by
        have hlt : ((k₀ + j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k₀ + j) := by
          exact_mod_cast Nat.lt_two_pow_self (n := k₀ + j)
        push_cast at hlt
        linarith
      rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hε]
      rw [one_div] at hN
      linarith
    have hsup_le : (s.sup p) (rem j) ≤ p i (rem j) :=
      (Finset.sup_le (f := p) fun k hk ↦ hp_mono (Finset.le_sup (f := id) hk)) (rem j)
    have hrem_lt : p (m j) (rem j) < (1 / 2 : ℝ) ^ m j := by
      have hmem := hrem_mem j
      dsimp only [V] at hmem
      rwa [Seminorm.mem_ball_zero] at hmem
    calc (s.sup p) (rem j) ≤ p i (rem j) := hsup_le
      _ ≤ p (k₀ + j) (rem j) := hp_mono hij (rem j)
      _ ≤ p (m j) (rem j) := hp_mono (hm_ge_kj j) (rem j)
      _ < (1 / 2 : ℝ) ^ (m j) := hrem_lt
      _ ≤ (1 / 2 : ℝ) ^ (k₀ + j) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm_ge_kj j)
      _ < ε := hpow_lt
  have hx_eq : x = yLim - zLim := by
    have h1 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (yseq j - zseq j)) atTop
        (𝓝 (yLim - zLim)) := by
      simpa only [Finset.sum_sub_distrib] using hyLim.sub hzLim
    have h2 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, (yseq j - zseq j)) atTop (𝓝 x) := by
      have hsub := tendsto_const_nhds (x := x) |>.sub hrem_tendsto
      rw [sub_zero] at hsub
      exact hsub.congr fun M ↦ (hpart M).symm
    exact tendsto_nhds_unique h2 h1
  have hbound_k02 : ∀ (wseq : ℕ → X) (wLim : X),
      (∀ j : ℕ, p (k₀ + j) (wseq j) ≤ (1 / 2 : ℝ) ^ (k₀ + j)) →
      Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, wseq j) atTop (𝓝 wLim) →
      wLim ∈ V (k₀ - 2) := by
    intro wseq wLim hw hwLim
    have hle : p (k₀ - 2) wLim ≤ (1 / 2 : ℝ) ^ (k₀ - 1) := by
      refine isClosed_le (hp_ws.continuous_seminorm (k₀ - 2)) continuous_const
        |>.mem_of_tendsto hwLim (Eventually.of_forall fun M ↦ ?_)
      calc p (k₀ - 2) (∑ j ∈ Finset.range M, wseq j)
          ≤ ∑ j ∈ Finset.range M, p (k₀ - 2) (wseq j) := hsem_sum (p (k₀ - 2)) _ _
        _ ≤ ∑ j ∈ Finset.range M, p (k₀ + j) (wseq j) :=
            Finset.sum_le_sum fun j _ ↦ hp_mono (by omega) (wseq j)
        _ ≤ ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (k₀ + j) :=
            Finset.sum_le_sum fun j _ ↦ hw j
        _ = (1 / 2 : ℝ) ^ k₀ * ∑ j ∈ Finset.Ico 0 M, (1 / 2 : ℝ) ^ j := by
            rw [Finset.range_eq_Ico]
            simp_rw [pow_add, Finset.mul_sum]
        _ = (1 / 2 : ℝ) ^ k₀ * (2 * (1 / 2 : ℝ) ^ 0 - 2 * (1 / 2 : ℝ) ^ M) := by
            rw [hgeom_ico 0 M (Nat.zero_le M)]
        _ ≤ (1 / 2 : ℝ) ^ k₀ * 2 := by
            have h2 : 2 * (1 / 2 : ℝ) ^ (0 : ℕ) - 2 * (1 / 2 : ℝ) ^ M ≤ 2 := by
              simp only [pow_zero, mul_one]
              linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ M by positivity]
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (k₀ - 1) := by
            have hk0 : k₀ = (k₀ - 1) + 1 := by omega
            conv_lhs => rw [hk0, pow_succ]
            ring
    dsimp only [V]
    rw [Seminorm.mem_ball_zero]
    refine hle.trans_lt ?_
    have hk01 : k₀ - 1 = (k₀ - 2) + 1 := by omega
    rw [hk01]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self _)
  have hy_U : yLim ∈ U :=
    hk₀_sub (hbound_k02 yseq yLim (fun j ↦ hy_bound (k₀ + j) j le_rfl) hyLim)
  have hz_U : zLim ∈ U :=
    hk₀_sub (hbound_k02 zseq zLim (fun j ↦ hz_bound (k₀ + j) j le_rfl) hzLim)
  exact ⟨yLim, ⟨hy_U, hyLim_nonneg⟩, zLim, ⟨hz_U, hzLim_nonneg⟩, hx_eq.symm⟩

end KleeOpenCone

/-! ### Positive and Negative Separation Witnesses -/

section Witnesses

/-- The standard real line `ℝ` has a topologically normal positive cone. -/
theorem isTopNormalCone_real : IsTopNormalCone ℝ :=
  isTopNormalCone_iff_isNormalCone.mpr isNormalCone_real

/-- The lexicographic partial order on `ℝ × ℝ` makes the positive cone non-normal topologically,
showing `IsTopNormalCone` is nontrivial. -/
theorem exists_partialOrder_not_isTopNormalCone_prod_real :
    ∃ po : PartialOrder (ℝ × ℝ), ¬ @IsTopNormalCone (ℝ × ℝ) _ po.toPreorder _ := by
  let po : PartialOrder (ℝ × ℝ) :=
    { le := fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)
      lt := fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
      le_refl := fun _ ↦ Or.inr ⟨rfl, le_rfl⟩
      le_trans := fun a b c hab hbc ↦ by
        rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
        · exact Or.inl (h1.trans h3)
        · exact Or.inl (h3 ▸ h1)
        · exact Or.inl (h1.symm ▸ h3)
        · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
      le_antisymm := fun a b hab hba ↦ by
        rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
        · exact absurd (h1.trans h3) (lt_irrefl _)
        · exact absurd (h3 ▸ h1) (lt_irrefl _)
        · exact absurd (h1 ▸ h3) (lt_irrefl _)
        · exact Prod.ext h1 (le_antisymm h2 h4)
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, by rintro (h3 | ⟨h3, _⟩) <;> linarith⟩
          · exact ⟨Or.inr ⟨h1, h2.le⟩, by rintro (h3 | ⟨_, h4⟩) <;> linarith⟩
        · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
          · exact Or.inl h1
          · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun heq ↦ h3 (Or.inr ⟨h1.symm, heq.ge⟩)⟩ }
  refine ⟨po, fun htop ↦ ?_⟩
  obtain ⟨V, hV, hV_full, hV_sub⟩ :=
    htop (Metric.ball (0 : ℝ × ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have h0V : (0 : ℝ × ℝ) ∈ V := hrV (Metric.mem_ball_self hr)
  have hrV' : (r / 2, (0 : ℝ)) ∈ V := hrV <| by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    simp [abs_of_pos hr]
    linarith
  have h02 : @LE.le (ℝ × ℝ) po.toPreorder.toLE (0, 0) (0, 2) :=
    Or.inr ⟨rfl, by norm_num⟩
  have h2r : @LE.le (ℝ × ℝ) po.toPreorder.toLE (0, 2) (r / 2, 0) :=
    Or.inl (by linarith)
  have hmem : ((0 : ℝ), (2 : ℝ)) ∈ V := hV_full h0V hrV' h02 h2r
  have hlt := hV_sub hmem
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hlt
  simp at hlt

end Witnesses

end LocallyConvex
