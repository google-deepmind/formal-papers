module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.GameTheory.ZeroSum

import PaperLib.Analysis.ODE.PerturbedInclusion
import PaperLib.MeasureTheory.Constructions.BergeMaximum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Continuous Best-Response Dynamics and Damped Discrete Convergence

This module formalizes the continuous-time best-response differential inclusion and discrete damped
simultaneous best-response convergence for two-player convex-concave zero-sum games on compact
convex strategy sets in finite-dimensional real normed spaces (Hofbauer–Sorin 2006):

- **Best-response correspondence and Marchaud regularity**: `GameTheory.bestResponseSet`,
  `GameTheory.bestResponseDiffMap`, and `GameTheory.isMarchaudMap_bestResponseDiffMap`.
- **Duality gap Lyapunov function**: `GameTheory.saddleSet`, `GameTheory.saddleGap`,
  nonnegativity, zero-gap saddle equivalence, continuity via Berge's maximum theorem, Lipschitz
  stability, exponential descent `GameTheory.saddleGap_le_exp_neg_mul_of_isDiffInclusionSolOn`,
  and `GameTheory.isDiffInclusionLyapunovOn_bestResponseDiffMap`.
- **Discrete damped convergence**: `GameTheory.tendsto_infDist_saddleSet_of_dampedBestResponse`,
  `GameTheory.mem_saddleSet_of_mapClusterPt_of_infDist_zero`,
  `GameTheory.tendsto_payoff_maximinValue_of_infDist_zero`, and
  `GameTheory.dampedBestResponse_convergence`.
- **Non-vacuity and sharpness witnesses**: bilinear game $(x, y) \mapsto x y$ on $[-1, 1]^2$,
  harmonic convergence, undamped $4$-cycle, and summable non-convergence.

## Main declarations

- `GameTheory.bestResponseSet`, `GameTheory.bestResponseDiffMap`,
  `GameTheory.isMarchaudMap_bestResponseDiffMap`
- `GameTheory.saddleSet`, `GameTheory.saddleGap`, `GameTheory.saddleGap_nonneg`,
  `GameTheory.saddleGap_eq_zero_iff_isSaddlePointOn`, `GameTheory.continuous_saddleGap`,
  `GameTheory.lipschitzOnWith_saddleGap`, `GameTheory.isCompact_saddleSet`,
  `GameTheory.saddleSet_nonempty`
- `GameTheory.saddleGap_le_exp_neg_mul_of_isDiffInclusionSolOn`,
  `GameTheory.isDiffInclusionLyapunovOn_bestResponseDiffMap`
- `GameTheory.tendsto_infDist_saddleSet_of_dampedBestResponse`,
  `GameTheory.mem_saddleSet_of_mapClusterPt_of_infDist_zero`,
  `GameTheory.tendsto_payoff_maximinValue_of_infDist_zero`,
  `GameTheory.dampedBestResponse_convergence`
- `GameTheory.bilinearBRSelector`, `GameTheory.dampedBilinearTraj`,
  `GameTheory.harmonic_dampedBilinearTraj_converges`,
  `GameTheory.undamped_dampedBilinearTraj_cycle`,
  `GameTheory.summable_dampedBilinearTraj_not_converge`

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Pointwise Topology

namespace GameTheory

/-! ## Best-Response Correspondence and Marchaud Property -/

section BestResponseSet

/-- Simultaneous best-response correspondence on `X ×ˢ Y` for a two-player zero-sum kernel
`J : E₁ → E₂ → ℝ` where player `1` minimizes `J · z.2` on `X` and player `2` maximizes
`J z.1 ·` on `Y`. -/
def bestResponseSet {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ)
    (z : E₁ × E₂) : Set (E₁ × E₂) :=
  {u ∈ X | ∀ x' ∈ X, J u z.2 ≤ J x' z.2} ×ˢ {v ∈ Y | ∀ y' ∈ Y, J z.1 y' ≤ J z.1 v}

/-- Definitional equality for `GameTheory.bestResponseSet`. -/
theorem bestResponseSet_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ)
    (z : E₁ × E₂) :
    bestResponseSet X Y J z =
      {u ∈ X | ∀ x' ∈ X, J u z.2 ≤ J x' z.2} ×ˢ {v ∈ Y | ∀ y' ∈ Y, J z.1 y' ≤ J z.1 v} :=
  rfl

/-- Membership characterization for `GameTheory.bestResponseSet`. -/
@[simp, grind =]
theorem mem_bestResponseSet_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {J : E₁ → E₂ → ℝ} {z w : E₁ × E₂} :
    w ∈ bestResponseSet X Y J z ↔
      (w.1 ∈ X ∧ ∀ x' ∈ X, J w.1 z.2 ≤ J x' z.2) ∧
      (w.2 ∈ Y ∧ ∀ y' ∈ Y, J z.1 y' ≤ J z.1 w.2) :=
  Iff.rfl

/-- Every best-response pair belongs to `X ×ˢ Y`. -/
theorem bestResponseSet_subset {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {J : E₁ → E₂ → ℝ} {z : E₁ × E₂} :
    bestResponseSet X Y J z ⊆ X ×ˢ Y :=
  fun _ hw ↦ ⟨hw.1.1, hw.2.1⟩

/-- A point `z` is a fixed point of `bestResponseSet X Y J` if and only if `z ∈ X ×ˢ Y` and
`(z.1, z.2)` is a saddle point of `J` on `X × Y`. -/
theorem mem_bestResponseSet_self_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {J : E₁ → E₂ → ℝ} {z : E₁ × E₂} :
    z ∈ bestResponseSet X Y J z ↔ z ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y J z.1 z.2 := by
  simp only [mem_bestResponseSet_iff, Set.mem_prod]
  refine ⟨fun ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩ ↦ ⟨⟨hx, hy⟩, fun x' hx' y' hy' ↦ (h2 y' hy').trans (h1 x' hx')⟩,
    fun ⟨⟨hx, hy⟩, hs⟩ ↦ ⟨⟨hx, fun x' hx' ↦ hs x' hx' z.2 hy⟩, ⟨hy, fun y' hy' ↦ hs z.1 hx y' hy'⟩⟩⟩

/-- Nonemptiness of `bestResponseSet X Y J z` under compactness and slice continuity. -/
theorem nonempty_bestResponseSet {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z : E₁ × E₂}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ₁ : ContinuousOn (fun u ↦ J u z.2) X) (hJ₂ : ContinuousOn (J z.1) Y) :
    (bestResponseSet X Y J z).Nonempty := by
  obtain ⟨u, huX, hu_min⟩ := hX_comp.exists_isMinOn hX_ne hJ₁
  obtain ⟨v, hvY, hv_max⟩ := hY_comp.exists_isMaxOn hY_ne hJ₂
  exact ⟨(u, v), ⟨huX, isMinOn_iff.mp hu_min⟩, ⟨hvY, isMaxOn_iff.mp hv_max⟩⟩

/-- Compactness of `bestResponseSet X Y J z` under compactness and slice continuity. -/
theorem isCompact_bestResponseSet {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z : E₁ × E₂}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ₁ : ContinuousOn (fun u ↦ J u z.2) X) (hJ₂ : ContinuousOn (J z.1) Y) :
    IsCompact (bestResponseSet X Y J z) := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX_comp
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.mp hY_comp
  have h1_closed : IsClosed (⋂ x' : ↥X, {u : ↥X | J u.val z.2 ≤ J x'.val z.2}) :=
    isClosed_iInter fun x' ↦ isClosed_le (continuousOn_iff_continuous_domRestrict.mp hJ₁)
      continuous_const
  have h2_closed : IsClosed (⋂ y' : ↥Y, {v : ↥Y | J z.1 y'.val ≤ J z.1 v.val}) :=
    isClosed_iInter fun y' ↦ isClosed_le continuous_const
      (continuousOn_iff_continuous_domRestrict.mp hJ₂)
  have h1_eq : ((↑) : ↥X → E₁) '' (⋂ x' : ↥X, {u : ↥X | J u.val z.2 ≤ J x'.val z.2}) =
      {u ∈ X | ∀ x' ∈ X, J u z.2 ≤ J x' z.2} := by
    ext u; simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.exists,
      Subtype.forall, exists_and_right, exists_eq_right, exists_prop]
  have h2_eq : ((↑) : ↥Y → E₂) '' (⋂ y' : ↥Y, {v : ↥Y | J z.1 y'.val ≤ J z.1 v.val}) =
      {v ∈ Y | ∀ y' ∈ Y, J z.1 y' ≤ J z.1 v} := by
    ext v; simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.exists,
      Subtype.forall, exists_and_right, exists_eq_right, exists_prop]
  rw [bestResponseSet_def, ← h1_eq, ← h2_eq]
  exact (h1_closed.isCompact.image continuous_subtypeVal).prod
    (h2_closed.isCompact.image continuous_subtypeVal)

/-- Convexity of `bestResponseSet X Y J z` when `J · z.2` is quasiconvex on `X` and `J z.1 ·` is
quasiconcave on `Y`. -/
theorem convex_bestResponseSet {E₁ E₂ : Type*}
    [AddCommMonoid E₁] [SMul ℝ E₁] [AddCommMonoid E₂] [SMul ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z : E₁ × E₂}
    (hqconv : QuasiconvexOn ℝ X (fun x ↦ J x z.2))
    (hqconc : QuasiconcaveOn ℝ Y (fun y ↦ J z.1 y)) :
    Convex ℝ (bestResponseSet X Y J z) := by
  have h1_eq : {u ∈ X | ∀ x' ∈ X, J u z.2 ≤ J x' z.2} =
      X ∩ ⋂ x' ∈ X, {u ∈ X | J u z.2 ≤ J x' z.2} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun x' hx' ↦ ⟨hu, h x' hx'⟩⟩,
      fun ⟨hu, h⟩ ↦ ⟨hu, fun x' hx' ↦ (h x' hx').2⟩⟩
  have h2_eq : {v ∈ Y | ∀ y' ∈ Y, J z.1 y' ≤ J z.1 v} =
      Y ∩ ⋂ y' ∈ Y, {v ∈ Y | J z.1 y' ≤ J z.1 v} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, fun y' hy' ↦ ⟨hv, h y' hy'⟩⟩,
      fun ⟨hv, h⟩ ↦ ⟨hv, fun y' hy' ↦ (h y' hy').2⟩⟩
  rw [bestResponseSet_def, h1_eq, h2_eq]
  exact (hqconv.convex.inter (convex_iInter₂ fun x' _ ↦ hqconv (J x' z.2))).prod
    (hqconc.convex.inter (convex_iInter₂ fun y' _ ↦ hqconc (J z.1 y')))
end BestResponseSet
section BestResponseDiffMap
/-- Best-response differential inclusion map `z ↦ {z} - bestResponseSet X Y J z` so that
solutions of $\dot{\gamma} \in -H(\gamma)$ satisfy $\dot{\gamma}(t) \in \mathrm{BR}(\gamma(t))
- \gamma(t)$. -/
def bestResponseDiffMap {E₁ E₂ : Type*} [Sub E₁] [Sub E₂]
    (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) (z : E₁ × E₂) : Set (E₁ × E₂) :=
  {z} - bestResponseSet X Y J z

/-- Definitional equality for `GameTheory.bestResponseDiffMap`. -/
theorem bestResponseDiffMap_def {E₁ E₂ : Type*} [Sub E₁] [Sub E₂]
    (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) (z : E₁ × E₂) :
    bestResponseDiffMap X Y J z = {z} - bestResponseSet X Y J z :=
  rfl

/-- Existential membership characterization for `GameTheory.bestResponseDiffMap`. -/
theorem mem_bestResponseDiffMap_iff_exists {E₁ E₂ : Type*} [Sub E₁] [Sub E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z v : E₁ × E₂} :
    v ∈ bestResponseDiffMap X Y J z ↔ ∃ w ∈ bestResponseSet X Y J z, z - w = v := by
  rw [bestResponseDiffMap_def, Set.mem_sub]
  simp only [Set.mem_singleton_iff, exists_eq_left]

/-- Membership characterization for `GameTheory.bestResponseDiffMap` in additive commutative
groups. -/
@[simp, grind =]
theorem mem_bestResponseDiffMap_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z v : E₁ × E₂} :
    v ∈ bestResponseDiffMap X Y J z ↔ z - v ∈ bestResponseSet X Y J z := by
  rw [mem_bestResponseDiffMap_iff_exists]
  exact ⟨fun ⟨w, hw, hzw⟩ ↦ by rwa [← hzw, sub_sub_cancel],
    fun h ↦ ⟨z - v, h, sub_sub_cancel z v⟩⟩

/-- Negated-velocity membership characterization for `GameTheory.bestResponseDiffMap`. -/
theorem neg_mem_bestResponseDiffMap_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z v : E₁ × E₂} :
    -v ∈ bestResponseDiffMap X Y J z ↔ z + v ∈ bestResponseSet X Y J z := by
  rw [mem_bestResponseDiffMap_iff, sub_neg_eq_add]

/-- Zero belongs to `bestResponseDiffMap X Y J z` if and only if `z ∈ X ×ˢ Y` and `(z.1, z.2)` is
a saddle point of `J` on `X × Y`. -/
theorem zero_mem_bestResponseDiffMap_iff {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z : E₁ × E₂} :
    (0 : E₁ × E₂) ∈ bestResponseDiffMap X Y J z ↔
      z ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y J z.1 z.2 := by
  rw [mem_bestResponseDiffMap_iff, sub_zero, mem_bestResponseSet_self_iff]

/-- Every value `bestResponseDiffMap X Y J z` is nonempty when `X, Y` are nonempty compact and
`J` is jointly continuous. -/
theorem nonempty_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J)) (z : E₁ × E₂) :
    (bestResponseDiffMap X Y J z).Nonempty := by
  have h1 : ContinuousOn (fun u ↦ J u z.2) X :=
    (hJ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have h2 : ContinuousOn (J z.1) Y :=
    (hJ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨w, hw⟩ := nonempty_bestResponseSet hX_ne hX_comp hY_ne hY_comp h1 h2
  exact ⟨z - w, mem_bestResponseDiffMap_iff_exists.mpr ⟨w, hw, rfl⟩⟩

/-- Every value `bestResponseDiffMap X Y J z` is convex when `J · z.2` is quasiconvex on `X` and
`J z.1 ·` is quasiconcave on `Y`. -/
theorem convex_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {z : E₁ × E₂}
    (hqconv : QuasiconvexOn ℝ X (fun x ↦ J x z.2))
    (hqconc : QuasiconcaveOn ℝ Y (fun y ↦ J z.1 y)) :
    Convex ℝ (bestResponseDiffMap X Y J z) := by
  rw [bestResponseDiffMap_def]
  exact (convex_singleton z).sub (convex_bestResponseSet hqconv hqconc)

/-- `bestResponseDiffMap X Y J` is locally bounded whenever `X` and `Y` are compact. -/
theorem isLocallyBoundedSetValued_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} (J : E₁ → E₂ → ℝ)
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y) :
    ODE.IsLocallyBoundedSetValued (bestResponseDiffMap X Y J) := by
  rw [ODE.isLocallyBoundedSetValued_iff]
  obtain ⟨R, hR⟩ := (hX_comp.prod hY_comp).isBounded.subset_closedBall (0 : E₁ × E₂)
  have hR_le : ∀ w ∈ X ×ˢ Y, ‖w‖ ≤ R := fun w hw ↦ by
    simpa [mem_closedBall, dist_zero_right] using hR hw
  intro z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z zero_lt_one, ‖z‖ + 1 + R, fun z' hz' v hv ↦ ?_⟩
  rw [mem_bestResponseDiffMap_iff] at hv
  have hz'_norm : ‖z'‖ ≤ ‖z‖ + 1 := by
    have hlt : ‖z' - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
    linarith [norm_sub_norm_le z' z]
  have hw_norm : ‖z' - v‖ ≤ R := hR_le (z' - v) (bestResponseSet_subset hv)
  calc ‖v‖ = ‖z' - (z' - v)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖z'‖ + ‖z' - v‖ := norm_sub_le z' (z' - v)
    _ ≤ ‖z‖ + 1 + R := add_le_add hz'_norm hw_norm

/-- `bestResponseDiffMap X Y J` has a closed graph whenever `X, Y` are compact and `J` is jointly
continuous. -/
theorem hasClosedGraphSetValued_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J)) :
    ODE.HasClosedGraphSetValued (bestResponseDiffMap X Y J) := by
  rw [ODE.hasClosedGraphSetValued_iff]
  have h1 : IsClosed {p : (E₁ × E₂) × (E₁ × E₂) | p.1.1 - p.2.1 ∈ X} :=
    hX_comp.isClosed.preimage ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))
  have h2 : IsClosed {p : (E₁ × E₂) × (E₁ × E₂) | p.1.2 - p.2.2 ∈ Y} :=
    hY_comp.isClosed.preimage ((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd))
  have h3 : IsClosed (⋂ x' ∈ X, {p : (E₁ × E₂) × (E₁ × E₂) |
      J (p.1.1 - p.2.1) p.1.2 ≤ J x' p.1.2}) :=
    isClosed_iInter fun x' ↦ isClosed_iInter fun _ ↦ isClosed_le
      (hJ_cont.comp (((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst)))
      (hJ_cont.comp (continuous_const.prodMk (continuous_snd.comp continuous_fst)))
  have h4 : IsClosed (⋂ y' ∈ Y, {p : (E₁ × E₂) × (E₁ × E₂) |
      J p.1.1 y' ≤ J p.1.1 (p.1.2 - p.2.2)}) :=
    isClosed_iInter fun y' ↦ isClosed_iInter fun _ ↦ isClosed_le
      (hJ_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))
      (hJ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))))
  have heq : {p : (E₁ × E₂) × (E₁ × E₂) | p.2 ∈ bestResponseDiffMap X Y J p.1} =
      ({p : (E₁ × E₂) × (E₁ × E₂) | p.1.1 - p.2.1 ∈ X} ∩
        ⋂ x' ∈ X, {p : (E₁ × E₂) × (E₁ × E₂) | J (p.1.1 - p.2.1) p.1.2 ≤ J x' p.1.2}) ∩
      ({p : (E₁ × E₂) × (E₁ × E₂) | p.1.2 - p.2.2 ∈ Y} ∩
        ⋂ y' ∈ Y, {p : (E₁ × E₂) × (E₁ × E₂) | J p.1.1 y' ≤ J p.1.1 (p.1.2 - p.2.2)}) := by
    ext p
    simp only [mem_ofPred_eq, mem_bestResponseDiffMap_iff, mem_bestResponseSet_iff,
      Prod.fst_sub, Prod.snd_sub, Set.mem_inter_iff, Set.mem_iInter]
  rw [heq]
  exact (h1.inter h3).inter (h2.inter h4)

/-- General Marchaud property of `bestResponseDiffMap X Y J` under global joint continuity,
quasiconvexity in `x`, and quasiconcavity in `y`. -/
theorem isMarchaudMap_bestResponseDiffMap_of_quasiconvexOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J))
    (hqconv : ∀ y : E₂, QuasiconvexOn ℝ X (fun x ↦ J x y))
    (hqconc : ∀ x : E₁, QuasiconcaveOn ℝ Y (fun y ↦ J x y)) :
    ODE.IsMarchaudMap (bestResponseDiffMap X Y J) := by
  rw [ODE.isMarchaudMap_iff]
  exact ⟨nonempty_bestResponseDiffMap hX_ne hX_comp hY_ne hY_comp hJ_cont,
    fun z ↦ convex_bestResponseDiffMap (hqconv z.2) (hqconc z.1),
    hasClosedGraphSetValued_bestResponseDiffMap hX_comp hY_comp hJ_cont,
    isLocallyBoundedSetValued_bestResponseDiffMap J hX_comp hY_comp⟩

/-- **Marchaud property of the best-response map**: for nonempty compact strategy sets `X`, `Y`,
jointly continuous payoff kernel `J` convex on `X` in its first argument and concave on `Y` in
its second argument, `bestResponseDiffMap X Y J` is a Marchaud set-valued map on `E₁ × E₂`. -/
theorem isMarchaudMap_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J))
    (hconv : ∀ y : E₂, ConvexOn ℝ X (fun x ↦ J x y))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Y (fun y ↦ J x y)) :
    ODE.IsMarchaudMap (bestResponseDiffMap X Y J) :=
  isMarchaudMap_bestResponseDiffMap_of_quasiconvexOn hX_ne hX_comp hY_ne hY_comp hJ_cont
    (fun y ↦ (hconv y).quasiconvexOn) (fun x ↦ (hconc x).quasiconcaveOn)

end BestResponseDiffMap

/-! ## Saddle Set and Duality Gap Functional -/

section SaddleSetAndGap

/-- The set of feasible saddle points of `J` on `X ×ˢ Y`. -/
def saddleSet {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) : Set (E₁ × E₂) :=
  {z ∈ X ×ˢ Y | IsSaddlePointOn X Y J z.1 z.2}

/-- Definitional equality for `GameTheory.saddleSet`. -/
theorem saddleSet_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) :
    saddleSet X Y J = {z ∈ X ×ˢ Y | IsSaddlePointOn X Y J z.1 z.2} :=
  rfl

/-- Membership characterization for `GameTheory.saddleSet`. -/
@[simp, grind =]
theorem mem_saddleSet_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {J : E₁ → E₂ → ℝ} {z : E₁ × E₂} :
    z ∈ saddleSet X Y J ↔ z ∈ X ×ˢ Y ∧ IsSaddlePointOn X Y J z.1 z.2 :=
  Iff.rfl

/-- Every element of `saddleSet X Y J` lies in `X ×ˢ Y`. -/
theorem saddleSet_subset {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} :
    saddleSet X Y J ⊆ X ×ˢ Y :=
  fun _ hz ↦ hz.1

/-- `saddleSet X Y J` equals the zero set of `bestResponseDiffMap X Y J`. -/
theorem saddleSet_eq_zeroSet {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) :
    saddleSet X Y J = {z : E₁ × E₂ | (0 : E₁ × E₂) ∈ bestResponseDiffMap X Y J z} := by
  ext z
  simp only [mem_saddleSet_iff, mem_ofPred_eq, zero_mem_bestResponseDiffMap_iff]

/-- Duality gap Lyapunov function
$\Psi(x, y) = \sup_{v \in Y} J(x, v) - \inf_{u \in X} J(u, y)$ for a zero-sum kernel `J` on
`X ×ˢ Y`. -/
noncomputable def saddleGap {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (J : E₁ → E₂ → ℝ) (z : E₁ × E₂) : ℝ :=
  sSup ((fun v ↦ J z.1 v) '' Y) - sInf ((fun u ↦ J u z.2) '' X)

/-- Definitional equality for `GameTheory.saddleGap`. -/
theorem saddleGap_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂) (J : E₁ → E₂ → ℝ) :
    saddleGap X Y J =
      fun z ↦ sSup ((fun v ↦ J z.1 v) '' Y) - sInf ((fun u ↦ J u z.2) '' X) :=
  rfl

/-- Pointwise evaluation formula for `GameTheory.saddleGap`. -/
@[grind =]
theorem saddleGap_apply {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (J : E₁ → E₂ → ℝ) (z : E₁ × E₂) :
    saddleGap X Y J z = sSup ((fun v ↦ J z.1 v) '' Y) - sInf ((fun u ↦ J u z.2) '' X) :=
  rfl

private lemma continuousOn_slice_left {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (X ×ˢ Y)) {y : E₂} (hy : y ∈ Y) :
    ContinuousOn (fun u ↦ J u y) X :=
  hJ.comp (continuousOn_id.prodMk continuousOn_const) fun _ hu ↦ ⟨hu, hy⟩

private lemma continuousOn_slice_right {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hJ : ContinuousOn (Function.uncurry J) (X ×ˢ Y)) {x : E₁} (hx : x ∈ X) :
    ContinuousOn (J x) Y :=
  hJ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hv ↦ ⟨hx, hv⟩

private lemma sInf_image_eq_neg_sSup {α : Type*} (S : Set α) (f : α → ℝ) :
    sInf (f '' S) = -sSup ((fun a ↦ -f a) '' S) := by
  rw [Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ ⟨a, ha, by linarith⟩,
    fun ⟨a, ha, ha_eq⟩ ↦ ⟨a, ha, by linarith⟩⟩

/-- For any `(x, y) ∈ X ×ˢ Y`, the duality gap `saddleGap X Y J (x, y)` is nonnegative whenever
`X, Y` are compact and `J` is jointly continuous on `X ×ˢ Y`. -/
theorem saddleGap_nonneg {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    {z : E₁ × E₂} (hz : z ∈ X ×ˢ Y) :
    0 ≤ saddleGap X Y J z := by
  have hbdd_inf : BddBelow ((fun u ↦ J u z.2) '' X) :=
    (hX_comp.image_of_continuousOn (continuousOn_slice_left hJ_cont hz.2)).bddBelow
  have hbdd_sup : BddAbove ((fun v ↦ J z.1 v) '' Y) :=
    (hY_comp.image_of_continuousOn (continuousOn_slice_right hJ_cont hz.1)).bddAbove
  have h1 : sInf ((fun u ↦ J u z.2) '' X) ≤ J z.1 z.2 := csInf_le hbdd_inf ⟨z.1, hz.1, rfl⟩
  have h2 : J z.1 z.2 ≤ sSup ((fun v ↦ J z.1 v) '' Y) := le_csSup hbdd_sup ⟨z.2, hz.2, rfl⟩
  rw [saddleGap_apply]
  linarith

/-- On `X ×ˢ Y`, the duality gap vanishes at `z` if and only if `(z.1, z.2)` is a saddle point of
`J` on `X × Y`. -/
theorem saddleGap_eq_zero_iff_isSaddlePointOn {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    {z : E₁ × E₂} (hz : z ∈ X ×ˢ Y) :
    saddleGap X Y J z = 0 ↔ IsSaddlePointOn X Y J z.1 z.2 := by
  have hbdd_inf : BddBelow ((fun u ↦ J u z.2) '' X) :=
    (hX_comp.image_of_continuousOn (continuousOn_slice_left hJ_cont hz.2)).bddBelow
  have hbdd_sup : BddAbove ((fun v ↦ J z.1 v) '' Y) :=
    (hY_comp.image_of_continuousOn (continuousOn_slice_right hJ_cont hz.1)).bddAbove
  rw [saddleGap_apply]
  constructor
  · intro hgap x hx y hy
    calc J z.1 y ≤ sSup ((fun v ↦ J z.1 v) '' Y) := le_csSup hbdd_sup ⟨y, hy, rfl⟩
      _ = sInf ((fun u ↦ J u z.2) '' X) := sub_eq_zero.mp hgap
      _ ≤ J x z.2 := csInf_le hbdd_inf ⟨x, hx, rfl⟩
  · intro hsaddle
    have hsup_eq : sSup ((fun v ↦ J z.1 v) '' Y) = J z.1 z.2 :=
      le_antisymm (csSup_le ⟨J z.1 z.2, z.2, hz.2, rfl⟩ fun _ ⟨y, hy, hy_eq⟩ ↦
        hy_eq ▸ hsaddle z.1 hz.1 y hy) (le_csSup hbdd_sup ⟨z.2, hz.2, rfl⟩)
    have hinf_eq : sInf ((fun u ↦ J u z.2) '' X) = J z.1 z.2 :=
      le_antisymm (csInf_le hbdd_inf ⟨z.1, hz.1, rfl⟩)
        (le_csInf ⟨J z.1 z.2, z.1, hz.1, rfl⟩ fun _ ⟨x, hx, hx_eq⟩ ↦
          hx_eq ▸ hsaddle x hx z.2 hz.2)
    rw [hsup_eq, hinf_eq, sub_self]

/-- At every point `z ∈ saddleSet X Y J`, the duality gap vanishes. -/
theorem saddleGap_eq_zero_of_mem_saddleSet {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    {z : E₁ × E₂} (hz : z ∈ saddleSet X Y J) :
    saddleGap X Y J z = 0 :=
  (saddleGap_eq_zero_iff_isSaddlePointOn hX_comp hY_comp hJ_cont hz.1).mpr hz.2

private lemma isContinuousCorrespondence_const {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {S : Set B}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    MeasureTheory.IsContinuousCorrespondence (fun _ : A ↦ S) := by
  rw [MeasureTheory.isContinuousCorrespondence_iff]
  exact ⟨fun _ ↦ hS_ne, fun _ ↦ hS_comp,
    UpperHemicontinuous.of_forall_isOpen fun _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub,
    lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦
      Filter.Eventually.of_forall fun _ ↦ hne⟩

/-- Global continuity of the duality gap `saddleGap X Y J` via Berge's maximum theorem. -/
theorem continuous_saddleGap {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J)) :
    Continuous (saddleGap X Y J) := by
  have h1 := MeasureTheory.continuous_correspondenceSup
    (isContinuousCorrespondence_const (A := E₁) hY_ne hY_comp) hJ_cont
  have hJ_swap_cont : Continuous (Function.uncurry (fun y x ↦ -J x y)) := by
    have heq : Function.uncurry (fun y x ↦ -J x y) =
        (fun a : ℝ ↦ -a) ∘ Function.uncurry J ∘ Prod.swap := by
      ext ⟨y, x⟩; rfl
    rw [heq]
    exact continuous_neg.comp (hJ_cont.comp continuous_swap)
  have h2 := MeasureTheory.continuous_correspondenceSup
    (isContinuousCorrespondence_const (A := E₂) hX_ne hX_comp) hJ_swap_cont
  have heq : saddleGap X Y J = fun z : E₁ × E₂ ↦
      MeasureTheory.correspondenceSup (fun _ : E₁ ↦ Y) J z.1 +
        MeasureTheory.correspondenceSup (fun _ : E₂ ↦ X) (fun y x ↦ -J x y) z.2 := by
    ext z
    rw [saddleGap_apply, MeasureTheory.correspondenceSup_apply,
      MeasureTheory.correspondenceSup_apply, sInf_image_eq_neg_sSup, sub_neg_eq_add]
  rw [heq]
  exact (h1.comp continuous_fst).add (h2.comp continuous_snd)

private lemma lipschitzOnWith_sup_slice {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    {S : Set A} {Tset : Set B} (hT_ne : Tset.Nonempty) (hT_comp : IsCompact Tset)
    {F : A → B → ℝ} {L : ℝ≥0} (hFL : LipschitzOnWith L (Function.uncurry F) (S ×ˢ Tset)) :
    LipschitzOnWith L (fun a ↦ sSup ((fun b ↦ F a b) '' Tset)) S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a₁ ha₁ a₂ ha₂
  have hbdd : ∀ x ∈ S, BddAbove ((fun b ↦ F x b) '' Tset) := fun x hx ↦
    (hT_comp.image_of_continuousOn
      (hFL.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hb ↦ ⟨hx, hb⟩)).bddAbove
  have h_le : ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      sSup ((fun b ↦ F x₁ b) '' Tset) - sSup ((fun b ↦ F x₂ b) '' Tset) ≤
        (L : ℝ) * dist x₁ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    refine sub_le_iff_le_add.mpr (csSup_le (hT_ne.image _) ?_)
    rintro _ ⟨b, hb, rfl⟩
    have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hFL) (x₁, b) ⟨hx₁, hb⟩ (x₂, b) ⟨hx₂, hb⟩
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hdist
    linarith [(le_abs_self (F x₁ b - F x₂ b)).trans hdist,
      le_csSup (hbdd x₂ hx₂) ⟨b, hb, rfl⟩]
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, h_le a₁ ha₁ a₂ ha₂⟩
  have := h_le a₂ ha₂ a₁ ha₁
  rw [dist_comm] at this
  linarith

private lemma lipschitzOnWith_inf_slice {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {X : Set E₁} {Y : Set E₂} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {J : E₁ → E₂ → ℝ} {L : ℝ≥0} (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y)) :
    LipschitzOnWith L (fun y ↦ sInf ((fun u ↦ J u y) '' X)) Y := by
  have hL_swap : LipschitzOnWith L (Function.uncurry (fun y x ↦ -J x y)) (Y ×ˢ X) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_neg_neg]
    have h := (lipschitzOnWith_iff_dist_le_mul.mp hJL) (p.2, p.1) ⟨hp.2, hp.1⟩
      (q.2, q.1) ⟨hq.2, hq.1⟩
    simpa only [Function.uncurry_apply_pair, Prod.dist_eq, max_comm] using h
  have hsup := lipschitzOnWith_sup_slice hX_ne hX_comp hL_swap
  rw [lipschitzOnWith_iff_dist_le_mul] at hsup ⊢
  intro y₁ hy₁ y₂ hy₂
  rw [sInf_image_eq_neg_sSup X (fun u ↦ J u y₁), sInf_image_eq_neg_sSup X (fun u ↦ J u y₂),
    dist_neg_neg]
  exact hsup y₁ hy₁ y₂ hy₂

/-- On `X ×ˢ Y`, if `Function.uncurry J` is `L`-Lipschitz on `X ×ˢ Y`, then `saddleGap X Y J` is
`(2 * L)`-Lipschitz on `X ×ˢ Y`. -/
theorem lipschitzOnWith_saddleGap {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y)) :
    LipschitzOnWith (2 * L) (saddleGap X Y J) (X ×ˢ Y) := by
  have h1 := lipschitzOnWith_sup_slice hY_ne hY_comp hJL
  have h2 := lipschitzOnWith_inf_slice hX_ne hX_comp hJL
  rw [lipschitzOnWith_iff_dist_le_mul] at h1 h2 ⊢
  intro z₁ hz₁ z₂ hz₂
  have hd1 := (h1 z₁.1 hz₁.1 z₂.1 hz₂.1).trans
    (mul_le_mul_of_nonneg_left (le_max_left (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)) L.coe_nonneg)
  have hd2 := (h2 z₁.2 hz₁.2 z₂.2 hz₂.2).trans
    (mul_le_mul_of_nonneg_left (le_max_right (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)) L.coe_nonneg)
  rw [saddleGap_apply, saddleGap_apply, Real.dist_eq] at *
  rw [← Prod.dist_eq] at hd1 hd2
  have htri : |(sSup ((fun v ↦ J z₁.1 v) '' Y) - sInf ((fun u ↦ J u z₁.2) '' X)) -
      (sSup ((fun v ↦ J z₂.1 v) '' Y) - sInf ((fun u ↦ J u z₂.2) '' X))| ≤
      |sSup ((fun v ↦ J z₁.1 v) '' Y) - sSup ((fun v ↦ J z₂.1 v) '' Y)| +
        |sInf ((fun u ↦ J u z₁.2) '' X) - sInf ((fun u ↦ J u z₂.2) '' X)| := by
    rw [show (sSup ((fun v ↦ J z₁.1 v) '' Y) - sInf ((fun u ↦ J u z₁.2) '' X)) -
        (sSup ((fun v ↦ J z₂.1 v) '' Y) - sInf ((fun u ↦ J u z₂.2) '' X)) =
        (sSup ((fun v ↦ J z₁.1 v) '' Y) - sSup ((fun v ↦ J z₂.1 v) '' Y)) -
        (sInf ((fun u ↦ J u z₁.2) '' X) - sInf ((fun u ↦ J u z₂.2) '' X)) by ring]
    exact abs_sub _ _
  calc |(sSup ((fun v ↦ J z₁.1 v) '' Y) - sInf ((fun u ↦ J u z₁.2) '' X)) -
        (sSup ((fun v ↦ J z₂.1 v) '' Y) - sInf ((fun u ↦ J u z₂.2) '' X))|
      ≤ (L : ℝ) * dist z₁ z₂ + (L : ℝ) * dist z₁ z₂ := htri.trans (add_le_add hd1 hd2)
    _ = ((2 * L : ℝ≥0) : ℝ) * dist z₁ z₂ := by push_cast; ring

/-- Continuity of `saddleGap X Y J` on `X ×ˢ Y` under Lipschitz continuity of `J` on `X ×ˢ Y`. -/
theorem continuousOn_saddleGap {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y)) :
    ContinuousOn (saddleGap X Y J) (X ×ˢ Y) :=
  (lipschitzOnWith_saddleGap hX_ne hX_comp hY_ne hY_comp hJL).continuousOn

/-- Compactness of `saddleSet X Y J` when `X, Y` are compact and `J` is jointly continuous on
`X ×ˢ Y`. -/
theorem isCompact_saddleSet {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y)) :
    IsCompact (saddleSet X Y J) := by
  have : CompactSpace ↥(X ×ˢ Y) := isCompact_iff_compactSpace.mp (hX_comp.prod hY_comp)
  have hrest : Continuous ((X ×ˢ Y).domRestrict (Function.uncurry J)) :=
    continuousOn_iff_continuous_domRestrict.mp hJ_cont
  have hclosed : IsClosed (⋂ x : ↥X, ⋂ y : ↥Y,
      {z : ↥(X ×ˢ Y) | J z.val.1 y.val ≤ J x.val z.val.2}) :=
    isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
      (hrest.comp (((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).subtype_mk
        fun z ↦ ⟨z.property.1, y.property⟩))
      (hrest.comp ((continuous_const.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk
        fun z ↦ ⟨x.property, z.property.2⟩))
  have himg : ((↑) : ↥(X ×ˢ Y) → E₁ × E₂) '' (⋂ x : ↥X, ⋂ y : ↥Y,
      {z : ↥(X ×ˢ Y) | J z.val.1 y.val ≤ J x.val z.val.2}) = saddleSet X Y J := by
    ext z
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.exists, Subtype.forall,
      exists_and_right, exists_eq_right, exists_prop, mem_saddleSet_iff, IsSaddlePointOn]
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtypeVal

/-- Closedness of `saddleSet X Y J` in `T2Space` spaces when `X, Y` are compact and `J` is jointly
continuous on `X ×ˢ Y`. -/
theorem isClosed_saddleSet {E₁ E₂ : Type*}
    [TopologicalSpace E₁] [T2Space E₁] [TopologicalSpace E₂] [T2Space E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y)) :
    IsClosed (saddleSet X Y J) :=
  (isCompact_saddleSet hX_comp hY_comp hJ_cont).isClosed

/-- Nonemptiness of `saddleSet X Y J` on nonempty compact subsets of finite-dimensional real normed
spaces when `J` is jointly continuous on `X ×ˢ Y`, quasiconvex in `x`, and quasiconcave in `y`. -/
theorem saddleSet_nonempty {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ J x y))
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ J x y)) :
    (saddleSet X Y J).Nonempty := by
  obtain ⟨a, ha, b, hb, hsaddle⟩ :=
    exists_isSaddlePointOn_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_comp hY_ne hY_comp hJ_cont hqconv hqconc
  exact ⟨(a, b), ⟨ha, hb⟩, hsaddle⟩

end SaddleSetAndGap

/-! ## Exponential Lyapunov Descent for Best-Response Inclusions -/

section ExponentialLyapunov

private lemma tendsto_left_slope_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t) :
    Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ • (γ (t - ε) - γ t)) (𝓝[>] 0) (𝓝 v) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
  have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝[≠] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub h0,
      Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        ne_of_lt (sub_lt_self t hε)⟩
  exact (h1.comp h2).congr fun ε ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]

private lemma deriv_sup_comp_le_of_convexOn_lipschitz {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    {S : Set A} {Tset : Set B} (hS_conv : Convex ℝ S)
    {F : A → B → ℝ} {L : ℝ≥0} (hFL : LipschitzOnWith L (Function.uncurry F) (S ×ˢ Tset))
    (hF_conv : ∀ b ∈ Tset, ConvexOn ℝ S (fun a ↦ F a b))
    {x : ℝ → A} {a_bar : A} {b_bar : B} {t : ℝ} (ht : 0 < t)
    (hx_mem : ∀ s ∈ Set.Icc 0 t, x s ∈ S) (ha_bar : a_bar ∈ S) (hb_bar : b_bar ∈ Tset)
    (hx_deriv : HasDerivAt x (a_bar - x t) t)
    {g : ℝ → ℝ} (hg_deriv : DifferentiableAt ℝ g t)
    (hg_eq : g t = F (x t) b_bar) (hg_ge : ∀ s ∈ Set.Icc 0 t, F (x s) b_bar ≤ g s) :
    deriv g t ≤ F a_bar b_bar - g t := by
  let lhs : ℝ → ℝ := fun ε ↦ (-ε)⁻¹ * (g (t - ε) - g t)
  let rhs : ℝ → ℝ := fun ε ↦ F a_bar b_bar - g t +
    (L : ℝ) * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖
  have h_lhs : Tendsto lhs (𝓝[>] 0) (𝓝 (deriv g t)) := by
    simpa only [lhs, smul_eq_mul] using tendsto_left_slope_of_hasDerivAt hg_deriv.hasDerivAt
  have h_rhs : Tendsto rhs (𝓝[>] 0) (𝓝 (F a_bar b_bar - g t)) := by
    have hdiff : Tendsto (fun ε : ℝ ↦ (-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_left_slope_of_hasDerivAt hx_deriv).sub_const (a_bar - x t)
    simpa only [rhs, norm_zero, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hdiff.norm)
  have h_ev : ∀ᶠ ε in 𝓝[>] 0, lhs ε ≤ rhs ε := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε ⟨hε, hεt⟩
    have h1ε : 0 < 1 + ε := by linarith
    have hte_mem : t - ε ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hεt.le, sub_le_self t hε.le⟩
    have ht_mem : t ∈ Set.Icc 0 t := ⟨ht.le, le_rfl⟩
    let c₁ : ℝ := (1 + ε)⁻¹
    let c₂ : ℝ := ε / (1 + ε)
    have hc₁ : 0 ≤ c₁ := inv_nonneg.mpr h1ε.le
    have hc₂ : 0 ≤ c₂ := div_nonneg hε.le h1ε.le
    have hsum : c₁ + c₂ = 1 := by dsimp only [c₁, c₂]; field_simp [h1ε.ne']
    let z : A := c₁ • x (t - ε) + c₂ • a_bar
    have hz_mem : z ∈ S := hS_conv (hx_mem (t - ε) hte_mem) ha_bar hc₁ hc₂ hsum
    have hconv_ineq : F z b_bar ≤ c₁ * F (x (t - ε)) b_bar + c₂ * F a_bar b_bar := by
      simpa only [smul_eq_mul] using
        (hF_conv b_bar hb_bar).2 (hx_mem (t - ε) hte_mem) ha_bar hc₁ hc₂ hsum
    have hlip_ineq : F (x t) b_bar - F z b_bar ≤ (L : ℝ) * ‖z - x t‖ := by
      have h := (lipschitzOnWith_iff_dist_le_mul.mp hFL)
        (x t, b_bar) ⟨hx_mem t ht_mem, hb_bar⟩ (z, b_bar) ⟨hz_mem, hb_bar⟩
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq,
        Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm, dist_eq_norm] at h
      exact (le_abs_self _).trans h
    have hz_sub : z - x t = c₂ • ((a_bar - x t) - (-ε)⁻¹ • (x (t - ε) - x t)) := by
      have hc1_eq : c₁ = -(c₂ * (-ε)⁻¹) := by dsimp only [c₁, c₂]; field_simp [hε.ne', h1ε.ne']
      calc z - x t
          = (c₁ • x (t - ε) + c₂ • a_bar) - (c₁ + c₂) • x t := by
            dsimp only [z]; rw [hsum, one_smul]
        _ = c₁ • (x (t - ε) - x t) + c₂ • (a_bar - x t) := by
            rw [add_smul, smul_sub, smul_sub]; abel
        _ = -(c₂ • ((-ε)⁻¹ • (x (t - ε) - x t))) + c₂ • (a_bar - x t) := by
            rw [hc1_eq, neg_smul, mul_smul]
        _ = c₂ • ((a_bar - x t) - (-ε)⁻¹ • (x (t - ε) - x t)) := by
            rw [← smul_neg, ← smul_add, add_comm, ← sub_eq_add_neg]
    have hnorm_z : ‖z - x t‖ = c₂ * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖ := by
      rw [hz_sub, norm_smul, Real.norm_of_nonneg hc₂, norm_sub_rev]
    have hgt_le : g t ≤ c₁ * g (t - ε) + c₂ * F a_bar b_bar +
        (L : ℝ) * (c₂ * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖) := by
      have h1 := mul_le_mul_of_nonneg_left (hg_ge (t - ε) hte_mem) hc₁
      rw [← hnorm_z]
      linarith [hg_eq, hconv_ineq, hlip_ineq]
    have hmul := mul_le_mul_of_nonneg_left hgt_le h1ε.le
    have hc1_mul : (1 + ε) * c₁ = 1 := by dsimp only [c₁]; field_simp [h1ε.ne']
    have hc2_mul : (1 + ε) * c₂ = ε := by dsimp only [c₂]; field_simp [h1ε.ne']
    have h1_mul : (1 + ε) * g t ≤ g (t - ε) + ε * F a_bar b_bar +
        ε * ((L : ℝ) * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖) := by
      have hcalc : (1 + ε) * (c₁ * g (t - ε) + c₂ * F a_bar b_bar +
          (L : ℝ) * (c₂ * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖)) =
          ((1 + ε) * c₁) * g (t - ε) + ((1 + ε) * c₂) * F a_bar b_bar +
            ((1 + ε) * c₂) * ((L : ℝ) * ‖(-ε)⁻¹ • (x (t - ε) - x t) - (a_bar - x t)‖) := by ring
      rw [hc1_mul, hc2_mul, one_mul] at hcalc
      linarith [hmul]
    have hsub_le : g t - g (t - ε) ≤ ε * rhs ε := by dsimp only [rhs]; linarith
    have hdiv := mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hε.le)
    have hlhs_eq : lhs ε = ε⁻¹ * (g t - g (t - ε)) := by dsimp only [lhs]; rw [inv_neg]; ring
    rwa [← hlhs_eq, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hdiv
  exact le_of_tendsto_of_tendsto h_lhs h_rhs h_ev

/-- **Hofbauer–Sorin exponential duality-gap descent**: if `X` and `Y` are nonempty compact
subsets of finite-dimensional real normed spaces, `J` is `L`-Lipschitz on `X ×ˢ Y`, `J · y` is
convex on `X` for every `y ∈ Y`, and `J x ·` is concave on `Y` for every `x ∈ X`, then every
solution `γ` of the best-response differential inclusion on `[0, T]` (`T > 0`) staying in
`X ×ˢ Y` satisfies `saddleGap X Y J (γ T) ≤ Real.exp (-T) * saddleGap X Y J (γ 0)`. -/
theorem saddleGap_le_exp_neg_mul_of_isDiffInclusionSolOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y))
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ J x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ J x y))
    {T : ℝ} (hT : 0 < T) {γ : ℝ → E₁ × E₂}
    (hγ : ODE.IsDiffInclusionSolOn (bestResponseDiffMap X Y J) T γ)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ X ×ˢ Y) :
    saddleGap X Y J (γ T) ≤ Real.exp (-T) * saddleGap X Y J (γ 0) := by
  have ⟨y₀, hy₀⟩ := hY_ne
  have ⟨x₀, hx₀⟩ := hX_ne
  have hX_conv : Convex ℝ X := (hconv y₀ hy₀).1
  have hY_conv : Convex ℝ Y := (hconc x₀ hx₀).1
  obtain ⟨M, hM_lip⟩ := hγ.lipschitzOnWith_of_isLocallyBounded
    (isLocallyBoundedSetValued_bestResponseDiffMap J hX_comp hY_comp) hT.le
  let fMax : E₁ → ℝ := fun x ↦ sSup ((fun v ↦ J x v) '' Y)
  let fMin : E₂ → ℝ := fun y ↦ sInf ((fun u ↦ J u y) '' X)
  let g₁ : ℝ → ℝ := fun t ↦ fMax (γ t).1
  let g₂ : ℝ → ℝ := fun t ↦ -fMin (γ t).2
  have hg₁_ac : AbsolutelyContinuousOnInterval g₁ 0 T := by
    rw [← uIcc_of_le hT.le] at hM_lip
    have hγ₁ : LipschitzOnWith (1 * M) (fun t ↦ (γ t).1) (uIcc 0 T) :=
      LipschitzWith.prod_fst.comp_lipschitzOnWith hM_lip
    rw [one_mul] at hγ₁
    exact ((lipschitzOnWith_sup_slice hY_ne hY_comp hJL).comp hγ₁ fun t ht ↦
      (hmem t (uIcc_of_le hT.le ▸ ht)).1).absolutelyContinuousOnInterval
  have hg₂_ac : AbsolutelyContinuousOnInterval g₂ 0 T := by
    rw [← uIcc_of_le hT.le] at hM_lip
    have hγ₂ : LipschitzOnWith (1 * M) (fun t ↦ (γ t).2) (uIcc 0 T) :=
      LipschitzWith.prod_snd.comp_lipschitzOnWith hM_lip
    rw [one_mul] at hγ₂
    have hneg : LipschitzOnWith L (fun y ↦ -fMin y) Y := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro y₁ hy₁ y₂ hy₂
      rw [dist_neg_neg]
      exact (lipschitzOnWith_iff_dist_le_mul.mp
        (lipschitzOnWith_inf_slice hX_ne hX_comp hJL)) y₁ hy₁ y₂ hy₂
    exact (hneg.comp hγ₂ fun t ht ↦
      (hmem t (uIcc_of_le hT.le ▸ ht)).2).absolutelyContinuousOnInterval
  have hΨ_ac : AbsolutelyContinuousOnInterval (fun t ↦ saddleGap X Y J (γ t)) 0 T := by
    rw [← uIcc_of_le hT.le] at hM_lip
    exact ((lipschitzOnWith_saddleGap hX_ne hX_comp hY_ne hY_comp hJL).comp hM_lip
      fun t ht ↦ hmem t (uIcc_of_le hT.le ▸ ht)).absolutelyContinuousOnInterval
  have hexp_ac : AbsolutelyContinuousOnInterval Real.exp 0 T := by
    let expC : ℝ≥0 := ⟨Real.exp T, (Real.exp_pos T).le⟩
    have hexp_lip : LipschitzOnWith expC Real.exp (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_deriv_le
        (fun _ _ ↦ Real.differentiableAt_exp) fun t ht ↦ ?_
      change ‖deriv Real.exp t‖ ≤ Real.exp T
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos t).le]
      exact Real.exp_le_exp.mpr ht.2
    exact hexp_lip.absolutelyContinuousOnInterval
  let φ : ℝ → ℝ := fun t ↦ Real.exp t * saddleGap X Y J (γ t)
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 T := hexp_ac.fun_mul hΨ_ac
  rw [ODE.isDiffInclusionSolOn_iff] at hγ
  obtain ⟨v, hv_int, hrep, hv_ae⟩ := hγ
  have hae_deriv := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
  have hae_g₁ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), DifferentiableAt ℝ g₁ t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hg₁_ac.ae_differentiableAt.mono fun t ht htmem ↦ ht (by rwa [uIcc_of_le hT.le])
  have hae_g₂ : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), DifferentiableAt ℝ g₂ t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hg₂_ac.ae_differentiableAt.mono fun t ht htmem ↦ ht (by rwa [uIcc_of_le hT.le])
  have hae_ne0 : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), t ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton]).mono fun _ ht _ ↦ ht
  have hae_nonpos : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), deriv φ t ≤ 0 := by
    filter_upwards [hae_deriv, hv_ae, hae_g₁, hae_g₂, hae_ne0,
      ae_restrict_mem measurableSet_Icc] with t hdt hvt hg₁_d hg₂_d ht0 htmem
    have ht_pos : 0 < t := lt_of_le_of_ne htmem.1 ht0.symm
    have hbr : γ t + v t ∈ bestResponseSet X Y J (γ t) := neg_mem_bestResponseDiffMap_iff.mp hvt
    set x_bar : E₁ := (γ t).1 + (v t).1
    set y_bar : E₂ := (γ t).2 + (v t).2
    have hx_deriv : HasDerivAt (fun s ↦ (γ s).1) (x_bar - (γ t).1) t :=
      (((ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t hdt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by change (v t).1 = ((γ t).1 + (v t).1) - (γ t).1; abel)
    have hy_deriv : HasDerivAt (fun s ↦ (γ s).2) (y_bar - (γ t).2) t :=
      (((ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt t hdt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by change (v t).2 = ((γ t).2 + (v t).2) - (γ t).2; abel)
    have hbdd_sup : ∀ s ∈ Set.Icc 0 t, BddAbove ((fun w ↦ J (γ s).1 w) '' Y) := fun s hs ↦
      (hY_comp.image_of_continuousOn
        (continuousOn_slice_right hJL.continuousOn (hmem s ⟨hs.1, hs.2.trans htmem.2⟩).1)).bddAbove
    have hbdd_inf : ∀ s ∈ Set.Icc 0 t, BddBelow ((fun u ↦ J u (γ s).2) '' X) := fun s hs ↦
      (hX_comp.image_of_continuousOn
        (continuousOn_slice_left hJL.continuousOn (hmem s ⟨hs.1, hs.2.trans htmem.2⟩).2)).bddBelow
    have hg₁_eq : g₁ t = J (γ t).1 y_bar :=
      le_antisymm (csSup_le (hY_ne.image _) fun _ ⟨w, hw, hw_eq⟩ ↦
        hw_eq ▸ hbr.2.2 w hw) (le_csSup (hbdd_sup t ⟨ht_pos.le, le_rfl⟩) ⟨y_bar, hbr.2.1, rfl⟩)
    have hg₂_eq : g₂ t = -J x_bar (γ t).2 := by
      have hinf_eq : fMin (γ t).2 = J x_bar (γ t).2 :=
        le_antisymm (csInf_le (hbdd_inf t ⟨ht_pos.le, le_rfl⟩) ⟨x_bar, hbr.1.1, rfl⟩)
          (le_csInf (hX_ne.image _) fun _ ⟨u, hu, hu_eq⟩ ↦ hu_eq ▸ hbr.1.2 u hu)
      dsimp only [g₂]; rw [hinf_eq]
    have hdg₁ : deriv g₁ t ≤ J x_bar y_bar - g₁ t :=
      deriv_sup_comp_le_of_convexOn_lipschitz hX_conv hJL hconv ht_pos
        (fun s hs ↦ (hmem s ⟨hs.1, hs.2.trans htmem.2⟩).1) hbr.1.1 hbr.2.1 hx_deriv hg₁_d
        hg₁_eq (fun s hs ↦ le_csSup (hbdd_sup s hs) ⟨y_bar, hbr.2.1, rfl⟩)
    have hJL_swap : LipschitzOnWith L (Function.uncurry (fun y x ↦ -J x y)) (Y ×ˢ X) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro p hp q hq
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_neg_neg]
      have h := (lipschitzOnWith_iff_dist_le_mul.mp hJL) (p.2, p.1) ⟨hp.2, hp.1⟩
        (q.2, q.1) ⟨hq.2, hq.1⟩
      simpa only [Function.uncurry_apply_pair, Prod.dist_eq, max_comm] using h
    have hdg₂ : deriv g₂ t ≤ -J x_bar y_bar - g₂ t :=
      deriv_sup_comp_le_of_convexOn_lipschitz hY_conv hJL_swap (fun x hx ↦ (hconc x hx).neg) ht_pos
        (fun s hs ↦ (hmem s ⟨hs.1, hs.2.trans htmem.2⟩).2) hbr.2.1 hbr.1.1 hy_deriv hg₂_d
        hg₂_eq (fun s hs ↦ neg_le_neg (csInf_le (hbdd_inf s hs) ⟨x_bar, hbr.1.1, rfl⟩))
    have hφ_deriv : HasDerivAt φ
        (Real.exp t * (g₁ t + g₂ t) + Real.exp t * (deriv g₁ t + deriv g₂ t)) t := by
      have hmul := (Real.hasDerivAt_exp t).mul (hg₁_d.hasDerivAt.add hg₂_d.hasDerivAt)
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [φ, Pi.mul_apply, Pi.add_apply, saddleGap_apply, sub_eq_add_neg, g₁, g₂,
          fMax, fMin])
    rw [hφ_deriv.deriv]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    nlinarith
  have hint_le : ∫ t in (0 : ℝ)..T, deriv φ t ≤ ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
    intervalIntegral.integral_mono_ae_restrict hT.le hφ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_nonpos
  rw [hφ_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint_le
  have hφT_le : φ T ≤ φ 0 := sub_nonpos.mp hint_le
  dsimp only [φ] at hφT_le
  rw [Real.exp_zero, one_mul] at hφT_le
  calc saddleGap X Y J (γ T) = Real.exp (-T) * (Real.exp T * saddleGap X Y J (γ T)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-T) * saddleGap X Y J (γ 0) :=
        mul_le_mul_of_nonneg_left hφT_le (Real.exp_pos (-T)).le

/-- **Hofbauer–Sorin Lyapunov function for the best-response inclusion**: under the hypotheses of
exponential duality-gap descent, `saddleGap X Y J` is a domain-restricted Lyapunov function for
`bestResponseDiffMap X Y J` on `X ×ˢ Y` relative to the saddle-point set
`{z ∈ X ×ˢ Y | IsSaddlePointOn X Y J z.1 z.2}`. -/
theorem isDiffInclusionLyapunovOn_bestResponseDiffMap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y))
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ J x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ J x y)) :
    ODE.IsDiffInclusionLyapunovOn (bestResponseDiffMap X Y J) (X ×ˢ Y)
      {z ∈ X ×ˢ Y | IsSaddlePointOn X Y J z.1 z.2} (saddleGap X Y J) := by
  rw [ODE.isDiffInclusionLyapunovOn_iff]
  refine ⟨?_, continuousOn_saddleGap hX_ne hX_comp hY_ne hY_comp hJL, ?_, ?_⟩
  · rw [← saddleSet_def]
    exact isClosed_saddleSet hX_comp hY_comp hJL.continuousOn
  · intro T hT γ hγ hmem h0
    have h0_mem : γ 0 ∈ X ×ˢ Y := hmem 0 ⟨le_rfl, hT.le⟩
    have h0_nn : 0 ≤ saddleGap X Y J (γ 0) :=
      saddleGap_nonneg hX_comp hY_comp hJL.continuousOn h0_mem
    have h0_ne : saddleGap X Y J (γ 0) ≠ 0 := fun hzero ↦ h0 ⟨h0_mem,
      (saddleGap_eq_zero_iff_isSaddlePointOn hX_comp hY_comp hJL.continuousOn h0_mem).mp hzero⟩
    have h0_pos : 0 < saddleGap X Y J (γ 0) := lt_of_le_of_ne h0_nn h0_ne.symm
    have hexp_lt : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    have hdec := saddleGap_le_exp_neg_mul_of_isDiffInclusionSolOn
      hX_ne hX_comp hY_ne hY_comp hJL hconv hconc hT hγ hmem
    nlinarith
  · intro T hT γ hγ hmem h0
    have h0_eq : saddleGap X Y J (γ 0) = 0 :=
      (saddleGap_eq_zero_iff_isSaddlePointOn hX_comp hY_comp hJL.continuousOn h0.1).mpr h0.2
    have hdec := saddleGap_le_exp_neg_mul_of_isDiffInclusionSolOn
      hX_ne hX_comp hY_ne hY_comp hJL hconv hconc hT hγ hmem
    rw [h0_eq, mul_zero] at hdec
    exact hdec.trans_eq h0_eq.symm

end ExponentialLyapunov

/-! ## Discrete Damped Simultaneous Best-Response Convergence -/

section InfDistConvergence

variable {E₁ E₂ : Type*} [MetricSpace E₁] [MetricSpace E₂]

/-- Any cluster point of a sequence whose distance to `saddleSet X Y J` vanishes belongs to
`saddleSet X Y J` (provided `saddleSet X Y J` is closed and nonempty). -/
theorem mem_saddleSet_of_mapClusterPt_of_infDist_zero
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hAne : (saddleSet X Y J).Nonempty)
    {u : ℕ → E₁ × E₂}
    (hinf : Tendsto (fun k ↦ Metric.infDist (u k) (saddleSet X Y J)) atTop (𝓝 0))
    {z : E₁ × E₂} (hz : MapClusterPt z atTop u) :
    z ∈ saddleSet X Y J := by
  have hclosed := isClosed_saddleSet hX_comp hY_comp hJ_cont
  have hcp := hz.continuousAt_comp (Metric.continuous_infDist_pt (saddleSet X Y J)).continuousAt
  have hinf0 : Metric.infDist z (saddleSet X Y J) = 0 :=
    eq_of_nhds_neBot (hcp.clusterPt.mono hinf).neBot
  exact (hclosed.mem_iff_infDist_zero hAne).mpr hinf0

/-- If `u k ∈ X ×ˢ Y` and `Metric.infDist (u k) (saddleSet X Y J) → 0`, then `J (u k).1 (u k).2`
converges to `J z.1 z.2` for any `z ∈ saddleSet X Y J`. -/
theorem tendsto_payoff_eq_saddle_of_infDist_zero
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    {u : ℕ → E₁ × E₂} (hmem : ∀ k, u k ∈ X ×ˢ Y)
    (hinf : Tendsto (fun k ↦ Metric.infDist (u k) (saddleSet X Y J)) atTop (𝓝 0))
    {z : E₁ × E₂} (hz : z ∈ saddleSet X Y J) :
    Tendsto (fun k ↦ J (u k).1 (u k).2) atTop (𝓝 (J z.1 z.2)) := by
  have hunif : UniformContinuousOn (Function.uncurry J) (X ×ˢ Y) :=
    (hX_comp.prod hY_comp).uniformContinuousOn_of_continuous hJ_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinf δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : Metric.infDist (u k) (saddleSet X Y J) < δ := by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
    exact h1
  obtain ⟨w, hw_sad, hw_dist⟩ := (Metric.infDist_lt_iff ⟨z, hz⟩).mp hlt
  have hw_val : J w.1 w.2 = J z.1 z.2 :=
    isSaddlePointOn_value_eq hw_sad.1.1 hw_sad.1.2 hz.1.1 hz.1.2 hw_sad.2 hz.2
  rw [← hw_val]
  exact hδ_unif (u k) (hmem k) w hw_sad.1 hw_dist

/-- If `u k ∈ X ×ˢ Y`, `(saddleSet X Y J).Nonempty`, and `infDist (u k) (saddleSet X Y J) → 0`,
then `J (u k).1 (u k).2 → maximinValue X Y J`. -/
theorem tendsto_payoff_maximinValue_of_infDist_zero
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_comp : IsCompact X) (hY_comp : IsCompact Y)
    (hJ_cont : ContinuousOn (Function.uncurry J) (X ×ˢ Y))
    (hAne : (saddleSet X Y J).Nonempty)
    {u : ℕ → E₁ × E₂} (hmem : ∀ k, u k ∈ X ×ˢ Y)
    (hinf : Tendsto (fun k ↦ Metric.infDist (u k) (saddleSet X Y J)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ J (u k).1 (u k).2) atTop (𝓝 (maximinValue X Y J)) := by
  obtain ⟨z, hz⟩ := hAne
  have hval : maximinValue X Y J = J z.1 z.2 :=
    (maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
      hX_comp hY_comp hJ_cont hz.1.1 hz.1.2 hz.2).1
  rw [hval]
  exact tendsto_payoff_eq_saddle_of_infDist_zero hX_comp hY_comp hJ_cont hmem hinf hz

/-- If `u k ∈ X ×ˢ Y`, `(saddleSet X Y J).Nonempty`, and `infDist (u k) (saddleSet X Y J) → 0`
under Lipschitz `J`, then `saddleGap X Y J (u k) → 0`. -/
theorem tendsto_saddleGap_zero_of_infDist_zero
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y))
    (hAne : (saddleSet X Y J).Nonempty)
    {u : ℕ → E₁ × E₂} (hmem : ∀ k, u k ∈ X ×ˢ Y)
    (hinf : Tendsto (fun k ↦ Metric.infDist (u k) (saddleSet X Y J)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ saddleGap X Y J (u k)) atTop (𝓝 0) := by
  have hlip := lipschitzOnWith_saddleGap hX_ne hX_comp hY_ne hY_comp hJL
  have : Nonempty ↥(saddleSet X Y J) := hAne.to_subtype
  refine squeeze_zero (g := fun k ↦ ((2 * L : ℝ≥0) : ℝ) * Metric.infDist (u k) (saddleSet X Y J))
    (fun k ↦ saddleGap_nonneg hX_comp hY_comp hJL.continuousOn (hmem k)) (fun k ↦ ?_) ?_
  · rw [Metric.infDist_eq_iInf, mul_comm, ← smul_eq_mul]
    have hci : (⨅ w : ↥(saddleSet X Y J), dist (u k) w.val) * ((2 * L : ℝ≥0) : ℝ) =
        ⨅ w : ↥(saddleSet X Y J), dist (u k) w.val * ((2 * L : ℝ≥0) : ℝ) := by
      simpa only [smul_eq_mul, mul_comm] using
        Real.mul_iInf_of_nonneg (2 * L).coe_nonneg (fun w : ↥(saddleSet X Y J) ↦ dist (u k) w.val)
    rw [smul_eq_mul, hci]
    refine le_ciInf fun w ↦ ?_
    have hgap_w : saddleGap X Y J w.val = 0 :=
      saddleGap_eq_zero_of_mem_saddleSet hX_comp hY_comp hJL.continuousOn w.property
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp hlip) (u k) (hmem k) w.val w.property.1
    rw [hgap_w, Real.dist_eq, sub_zero, abs_of_nonneg
      (saddleGap_nonneg hX_comp hY_comp hJL.continuousOn (hmem k))] at hd
    linarith
  · have hlim : Tendsto (fun k ↦ ((2 * L : ℝ≥0) : ℝ) * Metric.infDist (u k) (saddleSet X Y J))
        atTop (𝓝 (((2 * L : ℝ≥0) : ℝ) * 0)) := hinf.const_mul _
    simpa only [mul_zero] using hlim

end InfDistConvergence

section DiscreteConvergence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Damped simultaneous best-response iterates remain in `X ×ˢ Y` whenever `0 ≤ β k ≤ 1`, `X`
and `Y` are convex, `(x 0, y 0) ∈ X ×ˢ Y`, and `(xBR k, yBR k) ∈ bestResponseSet X Y J (x k, y k)`.
-/
theorem mem_prod_of_dampedBestResponse
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ}
    (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    {β : ℕ → ℝ} (hβ_nn : ∀ k, 0 ≤ β k) (hβ_le : ∀ k, β k ≤ 1)
    {x xBR : ℕ → E₁} {y yBR : ℕ → E₂}
    (h0 : (x 0, y 0) ∈ X ×ˢ Y)
    (hx_step : ∀ k, x (k + 1) = (1 - β k) • x k + β k • xBR k)
    (hy_step : ∀ k, y (k + 1) = (1 - β k) • y k + β k • yBR k)
    (hBR : ∀ k, (xBR k, yBR k) ∈ bestResponseSet X Y J (x k, y k)) :
    ∀ k, (x k, y k) ∈ X ×ˢ Y := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hmem_BR := bestResponseSet_subset (hBR k)
    refine ⟨?_, ?_⟩
    · rw [hx_step k]
      exact hX_conv ih.1 hmem_BR.1 (sub_nonneg.mpr (hβ_le k)) (hβ_nn k) (by ring)
    · rw [hy_step k]
      exact hY_conv ih.2 hmem_BR.2 (sub_nonneg.mpr (hβ_le k)) (hβ_nn k) (by ring)

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- **Hofbauer–Sorin discrete best-response distance convergence**: damped simultaneous
best-response iterates with step sizes `0 < β k ≤ 1`, `β k → 0`, and `¬ Summable β` converge in
distance to `saddleSet X Y J`. -/
theorem tendsto_infDist_saddleSet_of_dampedBestResponse
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J))
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y))
    (hconv : ∀ y : E₂, ConvexOn ℝ X (fun x ↦ J x y))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Y (fun y ↦ J x y))
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_zero : Tendsto β atTop (𝓝 0)) (hβ_div : ¬ Summable β)
    {x xBR : ℕ → E₁} {y yBR : ℕ → E₂}
    (h0 : (x 0, y 0) ∈ X ×ˢ Y)
    (hx_step : ∀ k, x (k + 1) = (1 - β k) • x k + β k • xBR k)
    (hy_step : ∀ k, y (k + 1) = (1 - β k) • y k + β k • yBR k)
    (hBR : ∀ k, (xBR k, yBR k) ∈ bestResponseSet X Y J (x k, y k)) :
    Tendsto (fun k ↦ Metric.infDist (x k, y k) (saddleSet X Y J)) atTop (𝓝 0) := by
  have ⟨y₀, _⟩ := hY_ne
  have ⟨x₀, _⟩ := hX_ne
  have hM := isMarchaudMap_bestResponseDiffMap hX_ne hX_comp hY_ne hY_comp hJ_cont hconv hconc
  have hΨ := isDiffInclusionLyapunovOn_bestResponseDiffMap hX_ne hX_comp hY_ne hY_comp hJL
    (fun y _ ↦ hconv y) (fun x _ ↦ hconc x)
  rw [← saddleSet_def] at hΨ
  have hAne : (saddleSet X Y J).Nonempty := saddleSet_nonempty hX_ne hX_comp hY_ne hY_comp
    hJ_cont.continuousOn (fun y _ ↦ (hconv y).quasiconvexOn) (fun x _ ↦ (hconc x).quasiconcaveOn)
  have hfin : (saddleGap X Y J '' (saddleSet X Y J ∩ (X ×ˢ Y))).Finite := by
    refine (Set.finite_singleton (0 : ℝ)).subset ?_
    rintro _ ⟨w, ⟨hwS, _⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr
      (saddleGap_eq_zero_of_mem_saddleSet hX_comp hY_comp hJL.continuousOn hwS)
  let z : ℕ → E₁ × E₂ := fun k ↦ (x k, y k)
  let d : ℕ → E₁ × E₂ := fun k ↦ (x k - xBR k, y k - yBR k)
  have hstep : ∀ k, z (k + 1) = z k - β k • d k := fun k ↦ by
    ext
    · simp only [z, d, hx_step k, Prod.fst_sub, Prod.smul_fst, sub_smul, one_smul, smul_sub]
      abel
    · simp only [z, d, hy_step k, Prod.snd_sub, Prod.smul_snd, sub_smul, one_smul, smul_sub]
      abel
  have hz_mem : ∀ k, z k ∈ X ×ˢ Y :=
    mem_prod_of_dampedBestResponse (hconv y₀).1 (hconc x₀).1 (fun k ↦ (hβ_pos k).le) hβ_le
      h0 hx_step hy_step hBR
  have hd_mem : ∀ k, d k ∈ bestResponseDiffMap X Y J (z k) := fun k ↦ by
    rw [mem_bestResponseDiffMap_iff]
    simpa only [z, d, Prod.mk_sub_mk, sub_sub_cancel] using hBR k
  exact ODE.tendsto_infDist_zero_of_perturbed_inclusion hM (hX_comp.prod hY_comp) Subset.rfl hΨ
    hAne hfin hβ_pos hβ_div hβ_zero hstep (Eventually.of_forall hz_mem)
    fun δ hδ ↦ Eventually.of_forall fun k ↦
      ODE.subset_setValuedEnlargement hδ.le (z k) (hd_mem k)

/-- **Hofbauer–Sorin discrete damped best-response convergence**: for `0 < β k ≤ 1` with `β k → 0`
and `¬ Summable β`, damped simultaneous best-response iterates starting in `X ×ˢ Y` satisfy distance
convergence to `saddleSet X Y J`, cluster-point containment in `saddleSet X Y J`, and payoff
convergence to `maximinValue X Y J`. -/
theorem dampedBestResponse_convergence
    {X : Set E₁} {Y : Set E₂} {J : E₁ → E₂ → ℝ} {L : ℝ≥0}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hJ_cont : Continuous (Function.uncurry J))
    (hJL : LipschitzOnWith L (Function.uncurry J) (X ×ˢ Y))
    (hconv : ∀ y : E₂, ConvexOn ℝ X (fun x ↦ J x y))
    (hconc : ∀ x : E₁, ConcaveOn ℝ Y (fun y ↦ J x y))
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_le : ∀ k, β k ≤ 1)
    (hβ_zero : Tendsto β atTop (𝓝 0)) (hβ_div : ¬ Summable β)
    {x xBR : ℕ → E₁} {y yBR : ℕ → E₂}
    (h0 : (x 0, y 0) ∈ X ×ˢ Y)
    (hx_step : ∀ k, x (k + 1) = (1 - β k) • x k + β k • xBR k)
    (hy_step : ∀ k, y (k + 1) = (1 - β k) • y k + β k • yBR k)
    (hBR : ∀ k, (xBR k, yBR k) ∈ bestResponseSet X Y J (x k, y k)) :
    Tendsto (fun k ↦ Metric.infDist (x k, y k) (saddleSet X Y J)) atTop (𝓝 0) ∧
      (∀ z : E₁ × E₂, MapClusterPt z atTop (fun k ↦ (x k, y k)) → z ∈ saddleSet X Y J) ∧
      Tendsto (fun k ↦ J (x k) (y k)) atTop (𝓝 (maximinValue X Y J)) := by
  have ⟨y₀, _⟩ := hY_ne
  have ⟨x₀, _⟩ := hX_ne
  have hmem : ∀ k, (x k, y k) ∈ X ×ˢ Y :=
    mem_prod_of_dampedBestResponse (hconv y₀).1 (hconc x₀).1 (fun k ↦ (hβ_pos k).le) hβ_le
      h0 hx_step hy_step hBR
  have hAne := saddleSet_nonempty hX_ne hX_comp hY_ne hY_comp hJ_cont.continuousOn
    (fun y _ ↦ (hconv y).quasiconvexOn) (fun x _ ↦ (hconc x).quasiconcaveOn)
  have hinf := tendsto_infDist_saddleSet_of_dampedBestResponse hX_ne hX_comp hY_ne hY_comp
    hJ_cont hJL hconv hconc hβ_pos hβ_le hβ_zero hβ_div h0 hx_step hy_step hBR
  exact ⟨hinf,
    fun _ hz ↦ mem_saddleSet_of_mapClusterPt_of_infDist_zero hX_comp hY_comp hJ_cont.continuousOn
      hAne hinf hz,
    tendsto_payoff_maximinValue_of_infDist_zero hX_comp hY_comp hJ_cont.continuousOn
      hAne hmem hinf⟩

end DiscreteConvergence

/-! ## Non-Vacuity and Sharpness Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- Deterministic best-response selector for the bilinear zero-sum game `J x y = x * y` on
`Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1`. -/
noncomputable def bilinearBRSelector (z : ℝ × ℝ) : ℝ × ℝ :=
  (if 0 < z.2 then -1 else 1, if 0 ≤ z.1 then 1 else -1)

/-- Definitional equality for `GameTheory.bilinearBRSelector`. -/
theorem bilinearBRSelector_def (z : ℝ × ℝ) :
    bilinearBRSelector z = (if 0 < z.2 then -1 else 1, if 0 ≤ z.1 then 1 else -1) :=
  rfl

/-- `bilinearBRSelector z` belongs to `bestResponseSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
(fun x y ↦ x * y) z` for every `z : ℝ × ℝ`. -/
theorem bilinearBRSelector_mem_bestResponseSet (z : ℝ × ℝ) :
    bilinearBRSelector z ∈
      bestResponseSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y) z := by
  rw [bilinearBRSelector_def, mem_bestResponseSet_iff]
  refine ⟨⟨?_, fun x' hx' ↦ ?_⟩, ⟨?_, fun y' hy' ↦ ?_⟩⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    split_ifs with hz2
    · exact mul_le_mul_of_nonneg_right hx'.1 hz2.le
    · exact mul_le_mul_of_nonpos_right hx'.2 (not_lt.mp hz2)
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    split_ifs with hz1
    · exact mul_le_mul_of_nonneg_left hy'.2 hz1
    · exact mul_le_mul_of_nonpos_left hy'.1 (not_le.mp hz1).le

/-- Damped simultaneous best-response trajectory for `J x y = x * y` on `[-1, 1] × [-1, 1]` with
step-size schedule `β` and initial point `z₀`. -/
noncomputable def dampedBilinearTraj (β : ℕ → ℝ) (z₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => z₀
  | k + 1 =>
      let z := dampedBilinearTraj β z₀ k
      let br := bilinearBRSelector z
      ((1 - β k) * z.1 + β k * br.1, (1 - β k) * z.2 + β k * br.2)

/-- Initial value of `GameTheory.dampedBilinearTraj`. -/
@[simp, grind =]
theorem dampedBilinearTraj_zero (β : ℕ → ℝ) (z₀ : ℝ × ℝ) :
    dampedBilinearTraj β z₀ 0 = z₀ :=
  rfl

/-- Step recurrence of `GameTheory.dampedBilinearTraj`. -/
@[simp, grind =]
theorem dampedBilinearTraj_succ (β : ℕ → ℝ) (z₀ : ℝ × ℝ) (k : ℕ) :
    dampedBilinearTraj β z₀ (k + 1) =
      let z := dampedBilinearTraj β z₀ k
      let br := bilinearBRSelector z
      ((1 - β k) * z.1 + β k * br.1, (1 - β k) * z.2 + β k * br.2) :=
  rfl

private lemma lipschitzOnWith_mul_Icc :
    LipschitzOnWith 2 (Function.uncurry (fun x y : ℝ ↦ x * y))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂
  have hy₁_abs : |y₁| ≤ 1 := abs_le.mpr hx₁.2
  have hx₂_abs : |x₂| ≤ 1 := abs_le.mpr hx₂.1
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, Prod.dist_eq,
    Real.dist_eq, Real.dist_eq]
  have h1 : |x₁ * y₁ - x₂ * y₂| ≤ |x₁ - x₂| * |y₁| + |x₂| * |y₁ - y₂| := by
    rw [show x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have h2 := mul_le_mul (le_max_left |x₁ - x₂| |y₁ - y₂|) hy₁_abs (abs_nonneg _)
    (le_max_of_le_left (abs_nonneg _))
  have h3 := mul_le_mul hx₂_abs (le_max_right |x₁ - x₂| |y₁ - y₂|) (abs_nonneg _) zero_le_one
  have hcast : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  rw [hcast]; linarith

private lemma convexOn_mul_left_Icc (y : ℝ) : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun x ↦ x * y) :=
  ((LinearMap.mul ℝ ℝ).flip y).convexOn (convex_Icc (-1 : ℝ) 1)

private lemma concaveOn_mul_right_Icc (x : ℝ) : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) (fun y ↦ x * y) :=
  (LinearMap.mul ℝ ℝ x).concaveOn (convex_Icc (-1 : ℝ) 1)

/-- The saddle set of `J x y = x * y` on `Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1` is `{(0, 0)}`.
-/
theorem saddleSet_mul_Icc_eq :
    saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y : ℝ ↦ x * y) = {(0, 0)} := by
  ext ⟨a, b⟩
  rw [mem_saddleSet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hs⟩
    have h1 := hs 0 (by norm_num) 1 (by norm_num)
    have h2 := hs 0 (by norm_num) (-1) (by norm_num)
    have h3 := hs 1 (by norm_num) 0 (by norm_num)
    have h4 := hs (-1) (by norm_num) 0 (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, fun x _ y _ ↦ by norm_num⟩

/-- The minimax game value of `J x y = x * y` on `Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1` is
`0`. -/
theorem maximinValue_mul_Icc_eq :
    maximinValue (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y : ℝ ↦ x * y) = 0 := by
  have hz : ((0 : ℝ), (0 : ℝ)) ∈
      saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y : ℝ ↦ x * y) := by
    rw [saddleSet_mul_Icc_eq]; exact Set.mem_singleton _
  exact ((maximinValue_eq_and_minimaxValue_eq_of_compact_isSaddlePointOn
    isCompact_Icc isCompact_Icc continuous_mul.continuousOn hz.1.1 hz.1.2 hz.2).1).trans
    (by norm_num)

/-- **Positive witness (general initial point)**: for any initial point `z₀ ∈ [-1, 1] × [-1, 1]`,
the harmonic damped trajectory with `β k = 1 / ((k : ℝ) + 1)` converges to `(0, 0)` and its
payoff converges to `0`. -/
theorem tendsto_dampedBilinearTraj_harmonic {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    Tendsto (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) z₀) atTop (𝓝 (0, 0)) ∧
      Tendsto (fun k ↦ (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) z₀ k).1 *
        (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) z₀ k).2) atTop (𝓝 0) := by
  let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by positivity
  have hβ_le : ∀ k, β k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hβ_zero : Tendsto β atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβ_div : ¬ Summable β :=
    (ProbabilityTheory.isRobbinsMonroStepSize_iff.mp
      ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ).2.1
  have hconv_res := dampedBestResponse_convergence
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) isCompact_Icc
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) isCompact_Icc
    continuous_mul lipschitzOnWith_mul_Icc convexOn_mul_left_Icc concaveOn_mul_right_Icc
    hβ_pos hβ_le hβ_zero hβ_div
    (x := fun k ↦ (dampedBilinearTraj β z₀ k).1)
    (y := fun k ↦ (dampedBilinearTraj β z₀ k).2)
    (xBR := fun k ↦ (bilinearBRSelector (dampedBilinearTraj β z₀ k)).1)
    (yBR := fun k ↦ (bilinearBRSelector (dampedBilinearTraj β z₀ k)).2)
    hz₀
    (fun k ↦ by simp only [dampedBilinearTraj_succ, smul_eq_mul])
    (fun k ↦ by simp only [dampedBilinearTraj_succ, smul_eq_mul])
    (fun k ↦ bilinearBRSelector_mem_bestResponseSet _)
  have hdist : Tendsto (fun k ↦ dist (dampedBilinearTraj β z₀ k) (0, 0)) atTop (𝓝 0) := by
    simpa only [saddleSet_mul_Icc_eq, Metric.infDist_singleton] using hconv_res.1
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr hdist, ?_⟩
  simpa only [maximinValue_mul_Icc_eq] using hconv_res.2.2

/-- **Non-vacuous positive witness**: starting from `(1, 1) ∉ saddleSet`, the harmonic damped
best-response trajectory with `β k = 1 / ((k : ℝ) + 1)` converges to `(0, 0)` with payoff `→ 0`. -/
theorem harmonic_dampedBilinearTraj_converges :
    (1, 1) ∉ saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y : ℝ ↦ x * y) ∧
      Tendsto (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (1, 1)) atTop (𝓝 (0, 0)) ∧
      Tendsto (fun k ↦ (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (1, 1) k).1 *
        (dampedBilinearTraj (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (1, 1) k).2) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_dampedBilinearTraj_harmonic ⟨by norm_num, by norm_num⟩⟩
  rw [saddleSet_mul_Icc_eq, Set.mem_singleton_iff]
  norm_num

/-- **Negative sharpness witness (undamped step size `β k = 1`)**: when `β k = 1`, exact
best-response steps from `(1, 1)` stay in `[-1, 1] × [-1, 1]` and cycle around `(0, 0)` with
period `4`, maintaining constant distance `1` from the saddle set and failing to converge in state
or payoff. -/
theorem undamped_dampedBilinearTraj_cycle :
    let z := dampedBilinearTraj (fun _ ↦ 1) (1, 1)
    (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    (∀ k, z (k + 1) ∈ bestResponseSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      (fun x y ↦ x * y) (z k)) ∧
    (∀ m : ℕ, z (4 * m) = (1, 1) ∧ z (4 * m + 1) = (-1, 1) ∧
      z (4 * m + 2) = (-1, -1) ∧ z (4 * m + 3) = (1, -1)) ∧
    (∀ k, Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y)) = 1) ∧
    (¬ Tendsto (fun k ↦ Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y))) atTop (𝓝 0)) ∧
    (¬ ∃ w : ℝ × ℝ, Tendsto z atTop (𝓝 w)) ∧
    (¬ Tendsto (fun k ↦ (z k).1 * (z k).2) atTop (𝓝 0)) := by
  dsimp only
  set z := dampedBilinearTraj (fun _ ↦ 1) (1, 1)
  have hstep1 : ∀ k, z (k + 1) = bilinearBRSelector (z k) := fun k ↦ by
    simp [z, dampedBilinearTraj_succ]
  have hcyc : ∀ m : ℕ, z (4 * m) = (1, 1) ∧ z (4 * m + 1) = (-1, 1) ∧
      z (4 * m + 2) = (-1, -1) ∧ z (4 * m + 3) = (1, -1) := by
    have h4step : ∀ w : ℝ × ℝ, w = (1, 1) →
        bilinearBRSelector w = (-1, 1) ∧
        bilinearBRSelector (-1, 1) = (-1, -1) ∧
        bilinearBRSelector (-1, -1) = (1, -1) ∧
        bilinearBRSelector (1, -1) = (1, 1) := fun w hw ↦ by
      subst hw; simp only [bilinearBRSelector_def]; norm_num
    obtain ⟨hs1, hs2, hs3, hs4⟩ := h4step (1, 1) rfl
    intro m
    induction m with
    | zero =>
      have h0 : z 0 = (1, 1) := rfl
      have h1 : z 1 = (-1, 1) := by rw [hstep1 0, h0, hs1]
      have h2 : z 2 = (-1, -1) := by rw [hstep1 1, h1, hs2]
      have h3 : z 3 = (1, -1) := by rw [hstep1 2, h2, hs3]
      exact ⟨h0, h1, h2, h3⟩
    | succ m ih =>
      have h4 : z (4 * (m + 1)) = (1, 1) := by
        rw [show 4 * (m + 1) = (4 * m + 3) + 1 by omega, hstep1, ih.2.2.2, hs4]
      have h5 : z (4 * (m + 1) + 1) = (-1, 1) := by rw [hstep1, h4, hs1]
      have h6 : z (4 * (m + 1) + 2) = (-1, -1) := by
        rw [show 4 * (m + 1) + 2 = (4 * (m + 1) + 1) + 1 by omega, hstep1, h5, hs2]
      have h7 : z (4 * (m + 1) + 3) = (1, -1) := by
        rw [show 4 * (m + 1) + 3 = (4 * (m + 1) + 2) + 1 by omega, hstep1, h6, hs3]
      exact ⟨h4, h5, h6, h7⟩
  have hvals : ∀ k, z k = (1, 1) ∨ z k = (-1, 1) ∨ z k = (-1, -1) ∨ z k = (1, -1) := fun k ↦ by
    rcases (by omega : k = 4 * (k / 4) ∨ k = 4 * (k / 4) + 1 ∨
        k = 4 * (k / 4) + 2 ∨ k = 4 * (k / 4) + 3) with h | h | h | h
    · left; rw [h]; exact (hcyc (k / 4)).1
    · right; left; rw [h]; exact (hcyc (k / 4)).2.1
    · right; right; left; rw [h]; exact (hcyc (k / 4)).2.2.1
    · right; right; right; rw [h]; exact (hcyc (k / 4)).2.2.2
  have hdist1 : ∀ k, Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y)) = 1 := fun k ↦ by
    rw [saddleSet_mul_Icc_eq, Metric.infDist_singleton, Prod.dist_eq]
    rcases hvals k with h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, hcyc, hdist1, fun hlim ↦ ?_, ?_, fun hpay ↦ ?_⟩
  · rcases hvals k with h | h | h | h <;> rw [h] <;> norm_num
  · rw [hstep1 k]; exact bilinearBRSelector_mem_bestResponseSet _
  · have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hdist1 k).symm)
    norm_num at heq
  · rintro ⟨w, hw⟩
    have hw1 := hw.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 4 * m) atTop atTop)
    have hw2 := hw.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ 4 * m + 2) atTop atTop)
    have h11 : w = (1, 1) :=
      tendsto_nhds_unique hw1 (tendsto_const_nhds.congr fun m ↦ (hcyc m).1.symm)
    have hm11 : w = (-1, -1) :=
      tendsto_nhds_unique hw2 (tendsto_const_nhds.congr fun m ↦ (hcyc m).2.2.1.symm)
    have hcontr : ((1 : ℝ), (1 : ℝ)) = (-1, -1) := h11.symm.trans hm11
    norm_num at hcontr
  · have hpay_even : Tendsto (fun m : ℕ ↦ (z (4 * m)).1 * (z (4 * m)).2) atTop (𝓝 0) :=
      hpay.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    have heq : (1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ by rw [(hcyc m).1]; norm_num) hpay_even
    norm_num at heq

/-- **Negative sharpness witness (summable step sizes)**: when `β k = (1 / 8) * (1 / 2) ^ k`,
we have `0 < β k ≤ 1` and `β k → 0`, while `Summable β` holds; the trajectory starting at `(1, 1)`
remains in `[1/2, 1] × {1}`, never approaches `saddleSet`, and its payoff stays `≥ 1/2`. -/
theorem summable_dampedBilinearTraj_not_converge :
    let β : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
    let z := dampedBilinearTraj β (1, 1)
    (∀ k, 0 < β k ∧ β k ≤ 1) ∧ Tendsto β atTop (𝓝 0) ∧ Summable β ∧
    (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∧
    (∀ k, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤ (z k).1 ∧ (z k).1 ≤ 1 ∧ (z k).2 = 1) ∧
    (∀ k, Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y)) = 1) ∧
    (¬ Tendsto (fun k ↦ Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y))) atTop (𝓝 0)) ∧
    (¬ Tendsto (fun k ↦ (z k).1 * (z k).2) atTop (𝓝 0)) := by
  dsimp only
  set β : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
  set z := dampedBilinearTraj β (1, 1)
  have hβ_bnd : ∀ k, 0 < β k ∧ β k ≤ 1 := fun k ↦ by
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp only [β]; positivity, by dsimp only [β]; linarith⟩
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    simpa only [β, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 8 : ℝ)
  have hβ_sum : Summable β :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8 : ℝ)
  have hinv : ∀ k : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤ (z k).1 ∧
      (z k).1 ≤ 1 ∧ (z k).2 = 1 := fun k ↦ by
    induction k with
    | zero => norm_num [z]
    | succ k ih =>
      have hx_pos : 0 ≤ (z k).1 := by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
        linarith [ih.1]
      have hy_pos : 0 < (z k).2 := by rw [ih.2.2]; exact zero_lt_one
      have hbr : bilinearBRSelector (z k) = (-1, 1) := by
        rw [bilinearBRSelector_def, ite_eq_left hy_pos, ite_eq_left hx_pos]
      have hz_succ : z (k + 1) = ((1 - β k) * (z k).1 - β k, 1) := by
        dsimp only [z] at hbr ⊢; rw [dampedBilinearTraj_succ]; dsimp only; rw [hbr]
        ext <;> [ring; (rw [ih.2.2]; ring)]
      rw [hz_succ]
      have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) - 2 * β k = (1 / 2 : ℝ) ^ (k + 2) := by
        dsimp only [β]; rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ]; ring
      have hβ_nn := (hβ_bnd k).1.le
      refine ⟨?_, ?_, rfl⟩
      · have h1 : (1 - β k) * (z k).1 - β k = (z k).1 - β k * ((z k).1 + 1) := by ring
        have h2 : β k * ((z k).1 + 1) ≤ β k * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [ih.2.1]) hβ_nn
        linarith [ih.1, hpow_succ]
      · have h1 : (1 - β k) * (z k).1 - β k ≤ (1 - β k) * 1 := by
          linarith [mul_le_mul_of_nonneg_left ih.2.1 (sub_nonneg.mpr (hβ_bnd k).2)]
        linarith
  have hdist1 : ∀ k, Metric.infDist (z k)
      (saddleSet (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) (fun x y ↦ x * y)) = 1 := fun k ↦ by
    rw [saddleSet_mul_Icc_eq, Metric.infDist_singleton, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero, sub_zero, (hinv k).2.2, abs_one]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hx_abs : |(z k).1| ≤ 1 := abs_le.mpr ⟨by linarith [(hinv k).1], (hinv k).2.1⟩
    exact max_eq_right hx_abs
  refine ⟨hβ_bnd, hβ_zero, hβ_sum, fun k ↦ ?_, hinv, hdist1, fun hlim ↦ ?_, fun hpay ↦ ?_⟩
  · have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    exact ⟨⟨by linarith [(hinv k).1], (hinv k).2.1⟩, by rw [(hinv k).2.2]; norm_num⟩
  · have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hdist1 k).symm)
    norm_num at heq
  · have hge : ∀ k, (1 / 2 : ℝ) ≤ (z k).1 * (z k).2 := fun k ↦ by
      rw [(hinv k).2.2, mul_one]
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith [(hinv k).1]
    have hlim_ge := ge_of_tendsto hpay (Eventually.of_forall hge)
    norm_num at hlim_ge

end Witnesses

end GameTheory
