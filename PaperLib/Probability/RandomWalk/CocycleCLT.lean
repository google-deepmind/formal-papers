/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.RandomWalk.CocycleLimitTheorems
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.CondExp

/-!
# Benoist–Quint Central Limit Theorem for Centerable Additive Cocycles

Central limit theorem and variance positivity criteria for cohomologically centerable continuous
additive cocycles on compact spaces under standard Lean axioms, without assuming
second-countability or local compactness of the acting monoid `G`:

1. **Cocycle centering variance (`ProbabilityTheory.cocycleCenterVariance`)**:
   `∫ x, ∫ g, (c₀ g x - lam) ^ 2 ∂μ ∂ν`, together with definitional, nonnegativity, and
   coboundary-invariance lemmas (`ProbabilityTheory.cocycleCenterVariance_eq_of_isCenterableWith`).
2. **Benoist–Quint Central Limit Theorem (`ProbabilityTheory.cocycle_clt_of_isCenterableWith`)**:
   if `μ` has a unique stationary probability measure `ν` on a compact Hausdorff second-countable
   space `X`, `c` is an `L²(μ)`-bounded continuous additive cocycle centerable with drift `lam`
   (`IsCenterableWith μ c lam`), then for every starting point `x : X`,
   `(c (prefixProd ω l) x - l * lam) / √l` converges in distribution under
   `P = Measure.infinitePi (fun _ ↦ μ)` to `gaussianReal 0 ⟨v, hv⟩` (including the degenerate case
   `v = 0`).
3. **Variance vanishing and strict positivity criteria
   (`ProbabilityTheory.cocycleCenterVariance_eq_zero_iff`,
   `ProbabilityTheory.cocycleCenterVariance_pos_of_exists_ne`)**: `v = 0` iff `c₀ g x = lam` for
   `ν × μ`-almost every `(x, g)`, and `0 < v` whenever `c₀ g₀ x₀ ≠ lam` at some pair
   `(x₀, g₀) ∈ ν.support ×ˢ μ.support`.

## Main declarations

* `ProbabilityTheory.cocycleCenterVariance`,
  `ProbabilityTheory.cocycleCenterVariance_def`,
  `ProbabilityTheory.cocycleCenterVariance_nonneg`,
  `ProbabilityTheory.cocycleCenterVariance_eq_of_isCenterableWith`: centering variance and its
  independence of the choice of coboundary representative.
* `ProbabilityTheory.cocycle_clt_of_isCenterableWith`,
  `ProbabilityTheory.cocycle_clt_of_centerable_decomp`: Benoist–Quint Central Limit Theorem for
  centerable additive cocycles.
* `ProbabilityTheory.cocycleCenterVariance_eq_zero_iff`,
  `ProbabilityTheory.cocycleCenterVariance_pos_of_exists_ne`: characterization of zero variance
  and support-point criterion for strict positivity of the limiting variance.

## References

* Constantin Kogler, Tassilo Schwarz, Samuel Kittle, *Optimal Initialization in Depth: Lyapunov
  Initialization and Limit Theorems for Deep Leaky ReLU Networks*, arXiv:2602.10949 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Centering Variance and Martingale-Difference Helpers -/

section CenteringVarianceAndHelpers

/-- The **centering variance** `∫ x, ∫ g, (c₀ g x - lam) ^ 2 ∂μ ∂ν` of a centered continuous
additive cocycle `c₀ : G → X → ℝ` with constant drift `lam` under `(μ, ν)`. -/
def cocycleCenterVariance {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (μ : Measure G) (ν : Measure X) (c₀ : G → X → ℝ) (lam : ℝ) : ℝ :=
  ∫ x, ∫ g, (c₀ g x - lam) ^ 2 ∂μ ∂ν

/-- Definitional unfolding of `ProbabilityTheory.cocycleCenterVariance`. -/
theorem cocycleCenterVariance_def {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (μ : Measure G) (ν : Measure X) (c₀ : G → X → ℝ) (lam : ℝ) :
    cocycleCenterVariance μ ν c₀ lam = ∫ x, ∫ g, (c₀ g x - lam) ^ 2 ∂μ ∂ν := rfl

/-- Nonnegativity of `ProbabilityTheory.cocycleCenterVariance`. -/
@[simp]
theorem cocycleCenterVariance_nonneg {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (μ : Measure G) (ν : Measure X) (c₀ : G → X → ℝ) (lam : ℝ) :
    0 ≤ cocycleCenterVariance μ ν c₀ lam :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private def walkPrefixFiltration {G : Type*} [MeasurableSpace G] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → G)) where
  seq k := ⨆ j < k, MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun j hj ↦ ⟨j, lt_of_lt_of_le hj hmn, le_rfl⟩
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma measurable_eval_walkPrefixFiltration {G : Type*} [MeasurableSpace G] {j k : ℕ}
    (hjk : j < k) :
    Measurable[walkPrefixFiltration (G := G) k] (fun ω : ℕ → G ↦ ω j) :=
  (comap_measurable (fun ω : ℕ → G ↦ ω j)).mono (le_iSup₂ (f := fun j (_ : j < k) ↦
    MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance) j hjk) le_rfl

private lemma measurable_walkTrajectory_walkPrefixFiltration {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X] (x₀ : X) (k : ℕ) :
    Measurable[walkPrefixFiltration (G := G) k] (fun ω : ℕ → G ↦ walkTrajectory ω x₀ k) := by
  induction k with
  | zero => simp only [walkTrajectory_zero]; exact measurable_const
  | succ k ih =>
    simp only [walkTrajectory_succ]
    exact (measurable_action_uncurry (G := G) (X := X)).comp
      ((measurable_eval_walkPrefixFiltration (Nat.lt_succ_self k)).prodMk
        (ih.mono ((walkPrefixFiltration (G := G)).mono (Nat.le_succ k)) le_rfl))

private lemma stronglyMeasurable_step_walkPrefixFiltration {G X : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [SMul G X] [ContinuousSMul G X]
    {F : G → X → ℝ} (hF : Measurable (Function.uncurry F)) (x₀ : X) (k : ℕ) :
    StronglyMeasurable[walkPrefixFiltration (G := G) (k + 1)]
      (fun ω : ℕ → G ↦ F (ω k) (walkTrajectory ω x₀ k)) :=
  (hF.comp ((measurable_eval_walkPrefixFiltration (Nat.lt_succ_self k)).prodMk
    ((measurable_walkTrajectory_walkPrefixFiltration x₀ k).mono
      ((walkPrefixFiltration (G := G)).mono (Nat.le_succ k)) le_rfl))).stronglyMeasurable

private lemma indep_eval_walkPrefixFiltration {G : Type*} [MeasurableSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → G ↦ ω k) inferInstance)
      (walkPrefixFiltration (G := G) k) (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hi : iIndep (fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
    have hfun : iIndepFun (fun i (ω : ℕ → G) ↦ ω i) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (g : G) ↦ g) fun _ ↦ measurable_id
    simpa only [iIndepFun] using hfun.iIndep
  have hind := indep_iSup_of_disjoint (μ := Measure.infinitePi (fun _ : ℕ ↦ μ))
    (m := fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance)
    (fun i ↦ (measurable_pi_apply i).comap_le) hi
    (S := {k}) (T := {j : ℕ | j < k}) (by rw [Set.disjoint_singleton_left]; simp)
  have hL : (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (fun ω : ℕ → G ↦ ω i) inferInstance) =
      MeasurableSpace.comap (fun ω : ℕ → G ↦ ω k) inferInstance := by simp
  have hR : (⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (fun ω : ℕ → G ↦ ω j) inferInstance) =
      walkPrefixFiltration (G := G) k := by
    change (⨆ j ∈ {j : ℕ | j < k}, _) = ⨆ j < k, _
    simp only [Set.mem_ofPred_eq]
  rw [hL, hR] at hind
  exact hind

private lemma condExp_walkPrefix_step_eq {G X : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [SMul G X] [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
    {Δ : G → X → ℝ} (hΔ : Measurable (Function.uncurry Δ)) {B : G → ℝ} (hB_int : Integrable B μ)
    (hΔ_bdd : ∀ (g : G) (y : X), |Δ g y| ≤ B g) (x₀ : X) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ))[fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k) |
      walkPrefixFiltration (G := G) k] =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ μ)]
      fun ω ↦ ∫ g, Δ g (walkTrajectory ω x₀ k) ∂μ := by
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hB_pi : Integrable (fun ω : ℕ → G ↦ B (ω k)) P := by
    have h' : Integrable B (P.map (fun ω : ℕ → G ↦ ω k)) := by
      dsimp only [P]; rw [Measure.infinitePi_map_eval]; exact hB_int
    exact h'.comp_measurable (measurable_pi_apply k)
  have hint_step : Integrable (fun ω : ℕ → G ↦ Δ (ω k) (walkTrajectory ω x₀ k)) P :=
    hB_pi.mono' ((hΔ.comp ((measurable_pi_apply k).prodMk
      (measurable_walkTrajectory x₀ k))).aestronglyMeasurable) (.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hΔ_bdd (ω k) (walkTrajectory ω x₀ k))
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((walkPrefixFiltration (G := G)).le k) (measurable_walkTrajectory_walkPrefixFiltration x₀ k)
    (measurable_pi_apply k) (indep_eval_walkPrefixFiltration μ k)
    (hΔ.comp measurable_swap).stronglyMeasurable hint_step
  refine hcond.trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Measure.infinitePi_map_eval]
  rfl

private lemma measurable_cocycleSupNorm_clt {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    {c : G → X → ℝ} (hc : IsAdditiveCocycle c) :
    Measurable (cocycleSupNorm c) := by
  have hcont : Continuous (cocycleSupNorm c) := by
    have hcomp : cocycleSupNorm c = fun g : G ↦ ⨆ x : X, |c g x| := funext (cocycleSupNorm_def c)
    rw [hcomp]
    simpa only [image_univ, sSup_range] using
      isCompact_univ.continuous_sSup (f := fun (g : G) (x : X) ↦ |c g x|)
        hc.continuous_uncurry.abs
  exact hcont.measurable

private lemma integrable_sq_cocycleSupNorm_of_decomp {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {μ : Measure G} [IsProbabilityMeasure μ]
    {c c₀ : G → X → ℝ} (hc : IsAdditiveCocycle c) (hc₀ : IsAdditiveCocycle c₀) (ψ : C(X, ℝ))
    (hdecomp : ∀ g x, c g x = c₀ g x + ψ x - ψ (g • x))
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c g ^ 2) μ) :
    Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ := by
  obtain ⟨Mψ, hMψ⟩ := (isCompact_range ψ.continuous.abs).bddAbove
  have hS_meas := measurable_cocycleSupNorm_clt hc₀
  have hS_bdd (g : G) : cocycleSupNorm c₀ g ≤ cocycleSupNorm c g + 2 * Mψ := by
    rw [cocycleSupNorm_def]
    refine ciSup_le fun x ↦ ?_
    have h1 : c₀ g x = c g x - ψ x + ψ (g • x) := by linarith [hdecomp g x]
    have h2 : |c g x| ≤ cocycleSupNorm c g := hc.abs_apply_le_cocycleSupNorm g x
    have h3 : |ψ x| ≤ Mψ := hMψ ⟨x, rfl⟩
    have h4 : |ψ (g • x)| ≤ Mψ := hMψ ⟨g • x, rfl⟩
    calc |c₀ g x| = |(c g x - ψ x) + ψ (g • x)| := by rw [h1]
      _ ≤ |c g x - ψ x| + |ψ (g • x)| := abs_add_le _ _
      _ ≤ (|c g x| + |ψ x|) + |ψ (g • x)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (cocycleSupNorm c g + Mψ) + Mψ := add_le_add (add_le_add h2 h3) h4
      _ = cocycleSupNorm c g + 2 * Mψ := by ring
  have hdom : Integrable (fun g ↦ 2 * cocycleSupNorm c g ^ 2 + 2 * (2 * Mψ) ^ 2) μ :=
    (hint2.const_mul 2).add (integrable_const _)
  refine hdom.mono' (hS_meas.pow_const 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
  have hnn := hc₀.cocycleSupNorm_nonneg g
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc cocycleSupNorm c₀ g ^ 2
      ≤ (cocycleSupNorm c g + 2 * Mψ) ^ 2 :=
        pow_le_pow_left₀ hnn (hS_bdd g) 2
    _ ≤ 2 * cocycleSupNorm c g ^ 2 + 2 * (2 * Mψ) ^ 2 := by
        nlinarith [sq_nonneg (cocycleSupNorm c g - 2 * Mψ)]

private lemma integrable_cocycleSupNorm_of_sq {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {μ : Measure G} [IsProbabilityMeasure μ] {c₀ : G → X → ℝ}
    (hc₀ : IsAdditiveCocycle c₀) (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ) :
    Integrable (cocycleSupNorm c₀) μ := by
  have hS_meas := measurable_cocycleSupNorm_clt hc₀
  refine (hint2.add (integrable_const (1 : ℝ))).mono' hS_meas.aestronglyMeasurable
    (.of_forall fun g ↦ ?_)
  change ‖cocycleSupNorm c₀ g‖ ≤ cocycleSupNorm c₀ g ^ 2 + 1
  rw [Real.norm_of_nonneg (hc₀.cocycleSupNorm_nonneg g)]
  nlinarith [sq_nonneg (cocycleSupNorm c₀ g - 1)]

private lemma integrable_sub_sq_of_sq {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    {μ : Measure G} [IsProbabilityMeasure μ] {c₀ : G → X → ℝ}
    (hc₀ : IsAdditiveCocycle c₀) (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ)
    (lam : ℝ) (y : X) :
    Integrable (fun g ↦ (c₀ g y - lam) ^ 2) μ := by
  have hmeas : Measurable (fun g ↦ (c₀ g y - lam) ^ 2) :=
    ((hc₀.continuous_left y).sub continuous_const).measurable.pow_const 2
  refine ((hint2.const_mul 2).add (integrable_const (2 * lam ^ 2))).mono'
    hmeas.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hab : |c₀ g y| ≤ cocycleSupNorm c₀ g := hc₀.abs_apply_le_cocycleSupNorm g y
  calc (c₀ g y - lam) ^ 2 ≤ 2 * c₀ g y ^ 2 + 2 * lam ^ 2 := by
        nlinarith [sq_nonneg (c₀ g y + lam)]
    _ ≤ 2 * cocycleSupNorm c₀ g ^ 2 + 2 * lam ^ 2 := by
        have hsq : c₀ g y ^ 2 ≤ cocycleSupNorm c₀ g ^ 2 := by
          rw [← sq_abs (c₀ g y)]
          exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        linarith

private lemma continuous_stepSecondMoment {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {μ : Measure G} [IsProbabilityMeasure μ]
    {c₀ : G → X → ℝ} (hc₀ : IsAdditiveCocycle c₀)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ) (lam : ℝ) :
    Continuous (fun y : X ↦ ∫ g, (c₀ g y - lam) ^ 2 ∂μ) := by
  refine MeasureTheory.continuous_of_dominated
    (fun y ↦ (((hc₀.continuous_left y).sub continuous_const).measurable.pow_const
      2).aestronglyMeasurable)
    (fun y ↦ .of_forall fun g ↦ ?_)
    ((hint2.const_mul 2).add (integrable_const (2 * lam ^ 2)))
    (.of_forall fun g ↦ ((hc₀.continuous_right g).sub continuous_const).pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hab : |c₀ g y| ≤ cocycleSupNorm c₀ g := hc₀.abs_apply_le_cocycleSupNorm g y
  calc (c₀ g y - lam) ^ 2 ≤ 2 * c₀ g y ^ 2 + 2 * lam ^ 2 := by
        nlinarith [sq_nonneg (c₀ g y + lam)]
    _ ≤ 2 * cocycleSupNorm c₀ g ^ 2 + 2 * lam ^ 2 := by
        have hsq : c₀ g y ^ 2 ≤ cocycleSupNorm c₀ g ^ 2 := by
          rw [← sq_abs (c₀ g y)]
          exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        linarith

private lemma cocycle_martingaleDiffArray_props {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [ContinuousSMul G X] (μ : Measure G) [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c₀ : G → X → ℝ} (hc₀ : IsAdditiveCocycle c₀)
    {lam : ℝ} (hdrift : HasConstantDrift μ c₀ lam)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ) (x : X) :
    let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
    let ξ : ℕ → ℕ → (ℕ → G) → ℝ := fun l k ω ↦
      if 0 < l then (c₀ (ω k) (walkTrajectory ω x k) - lam) / Real.sqrt (l : ℝ) else 0
    IsMartingaleDiffArray ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun l ↦
        rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω)
        atTop (𝓝 (cocycleCenterVariance μ ν c₀ lam))) ∧
      Tendsto (fun l ↦ ∫ ω,
        rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω ∂P)
        atTop (𝓝 (cocycleCenterVariance μ ν c₀ lam)) ∧
      IsUncondLindebergArray ξ id (fun _ ↦ P) := by
  intro P ξ
  let V : C(X, ℝ) := ⟨fun y ↦ ∫ g, (c₀ g y - lam) ^ 2 ∂μ,
    continuous_stepSecondMoment hc₀ hint2 lam⟩
  have hint1 : Integrable (cocycleSupNorm c₀) μ := integrable_cocycleSupNorm_of_sq hc₀ hint2
  let B : G → ℝ := fun g ↦ cocycleSupNorm c₀ g + |lam|
  have hB_meas : Measurable B := (measurable_cocycleSupNorm_clt hc₀).add measurable_const
  have hB_int : Integrable B μ := hint1.add (integrable_const |lam|)
  have hB2_int : Integrable (fun g ↦ B g ^ 2) μ := by
    refine ((hint2.const_mul 2).add (integrable_const (2 * lam ^ 2))).mono'
      (hB_meas.pow_const 2).aestronglyMeasurable (.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [B]
    nlinarith [sq_nonneg (cocycleSupNorm c₀ g - |lam|), sq_abs lam]
  have hc₀_bdd (g : G) (y : X) : |c₀ g y - lam| ≤ B g :=
    (abs_sub _ _).trans (add_le_add (hc₀.abs_apply_le_cocycleSupNorm g y) le_rfl)
  have hc₀_meas : Measurable (Function.uncurry fun g y ↦ c₀ g y - lam) :=
    hc₀.measurable_uncurry.sub measurable_const
  have hB2_pi_int (k : ℕ) : Integrable (fun ω : ℕ → G ↦ B (ω k) ^ 2) P := by
    have h' : Integrable (fun g ↦ B g ^ 2) (P.map (fun ω : ℕ → G ↦ ω k)) := by
      dsimp only [P]; rw [Measure.infinitePi_map_eval]; exact hB2_int
    exact h'.comp_measurable (measurable_pi_apply k)
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) := by
    rw [isMartingaleDiffArray_iff]
    intro l k _
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hξ0 : ξ 0 k = 0 := by ext ω; simp [ξ]
      rw [hξ0]
      refine ⟨stronglyMeasurable_zero, MemLp.zero, integrable_zero _ _ _, ?_⟩
      change P[(0 : (ℕ → G) → ℝ) | walkPrefixFiltration (G := G) k] =ᵐ[P] 0
      rw [condExp_zero]
    · have hξ_eq : ξ l k = fun ω ↦
          (Real.sqrt (l : ℝ))⁻¹ * (c₀ (ω k) (walkTrajectory ω x k) - lam) := by
        ext ω; simp [ξ, hl, div_eq_mul_inv, mul_comm]
      have hsm : StronglyMeasurable[walkPrefixFiltration (G := G) (k + 1)] (ξ l k) := by
        rw [hξ_eq]
        exact (stronglyMeasurable_step_walkPrefixFiltration hc₀_meas x k).const_mul _
      have hsq_int : Integrable (fun ω ↦ ξ l k ω ^ 2) P := by
        refine ((hB2_pi_int k).const_mul ((Real.sqrt (l : ℝ))⁻¹ ^ 2)).mono'
          ((hsm.mono ((walkPrefixFiltration (G := G)).le (k + 1))).measurable.pow_const
            2).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), hξ_eq, mul_pow, ← sq_abs (c₀ _ _ - lam)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hc₀_bdd _ _) 2) (sq_nonneg _)
      have hmem : MemLp (ξ l k) 2 P :=
        (memLp_two_iff_integrable_sq
          (hsm.mono ((walkPrefixFiltration (G := G)).le (k + 1))).aestronglyMeasurable).mpr hsq_int
      have hint_k : Integrable (ξ l k) P := hmem.integrable one_le_two
      have hce0 : P[ξ l k | walkPrefixFiltration (G := G) k] =ᵐ[P] 0 := by
        rw [hξ_eq]
        filter_upwards [condExp_smul (μ := P) (Real.sqrt (l : ℝ))⁻¹
          (fun ω ↦ c₀ (ω k) (walkTrajectory ω x k) - lam) (walkPrefixFiltration (G := G) k),
          condExp_walkPrefix_step_eq μ hc₀_meas hB_int hc₀_bdd x k] with ω hsmul hcond
        have hzero : ∫ g, (c₀ g (walkTrajectory ω x k) - lam) ∂μ = 0 := by
          rw [integral_sub (hc₀.integrable_apply_of_integrable_cocycleSupNorm hint1 _)
            (integrable_const lam), integral_const, probReal_univ, one_smul,
            ← cocycleAverage_def, hdrift (walkTrajectory ω x k), sub_self]
        change P[(Real.sqrt (l : ℝ))⁻¹ • (fun ω' ↦ c₀ (ω' k) (walkTrajectory ω' x k) - lam) |
          walkPrefixFiltration (G := G) k] ω = 0
        rw [hsmul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hcond, hzero, mul_zero]
      exact ⟨hsm, hmem, hint_k, hce0⟩
  have hsq_meas : Measurable (Function.uncurry fun g y ↦ (c₀ g y - lam) ^ 2) :=
    hc₀_meas.pow_const 2
  have hB2_bdd (g : G) (y : X) : |(c₀ g y - lam) ^ 2| ≤ B g ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (c₀ g y - lam)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc₀_bdd g y) 2
  have hqv_ae (l : ℕ) (hl : 0 < l) :
      rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l =ᵐ[P]
        fun ω ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k) := by
    have hall : ∀ k : Fin l, ∀ᵐ ω ∂P,
        (P[fun ω' ↦ ξ l k.val ω' ^ 2 | walkPrefixFiltration (G := G) k.val]) ω =
          (l : ℝ)⁻¹ * V (walkTrajectory ω x k.val) := by
      intro k
      have hsq_eq : (fun ω' ↦ ξ l k.val ω' ^ 2) =
          fun ω' ↦ (l : ℝ)⁻¹ * (c₀ (ω' k.val) (walkTrajectory ω' x k.val) - lam) ^ 2 := by
        ext ω'
        simp only [ξ, hl, ↓reduceIte, div_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
        ring
      rw [hsq_eq]
      filter_upwards [condExp_smul (μ := P) (l : ℝ)⁻¹
        (fun ω' ↦ (c₀ (ω' k.val) (walkTrajectory ω' x k.val) - lam) ^ 2)
        (walkPrefixFiltration (G := G) k.val),
        condExp_walkPrefix_step_eq μ hsq_meas hB2_int hB2_bdd x k.val] with ω hsmul hcond
      change P[(l : ℝ)⁻¹ • (fun ω' ↦ (c₀ (ω' k.val) (walkTrajectory ω' x k.val) - lam) ^ 2) |
        walkPrefixFiltration (G := G) k.val] ω = (l : ℝ)⁻¹ * V (walkTrajectory ω x k.val)
      rw [hsmul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hcond]
      rfl
    filter_upwards [eventually_all.mpr hall] with ω hω
    rw [rowPredictableQuadVar_def, id_eq]
    calc ∑ k ∈ Finset.range l,
          (P[fun ω' ↦ ξ l k ω' ^ 2 | walkPrefixFiltration (G := G) k]) ω
        = ∑ k ∈ Finset.range l, (l : ℝ)⁻¹ * V (walkTrajectory ω x k) :=
          Finset.sum_congr rfl fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩
      _ = (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k) :=
          (Finset.mul_sum _ _ _).symm
  have hbrei := breiman_ergodic_ae_and_iSup_L1 hunique hν V
  have hv_eq : ∫ y, V y ∂ν = cocycleCenterVariance μ ν c₀ lam := rfl
  rw [hv_eq] at hbrei
  have hV_ae : ∀ᵐ ω ∂P, Tendsto (fun l ↦
      rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω)
      atTop (𝓝 (cocycleCenterVariance μ ν c₀ lam)) := by
    have hall' : ∀ l : ℕ, ∀ᵐ ω ∂P, 0 < l →
        rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω =
          (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k) := fun l ↦ by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · exact .of_forall fun _ h ↦ absurd h (lt_irrefl 0)
      · exact (hqv_ae l hl).mono fun ω hω _ ↦ hω
    filter_upwards [hbrei.1 x, ae_all_iff.mpr hall'] with ω hω_brei hω_eq
    refine hω_brei.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    exact (hω_eq l hl).symm
  have hV_int : Tendsto (fun l ↦ ∫ ω,
      rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω ∂P)
      atTop (𝓝 (cocycleCenterVariance μ ν c₀ lam)) := by
    obtain ⟨MV, hMV⟩ := (isCompact_range V.continuous.abs).bddAbove
    have hV_pt_le (l : ℕ) (hl : 0 < l) (y : X) (ω : ℕ → G) :
        |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω y k) -
          cocycleCenterVariance μ ν c₀ lam| ≤ MV + |cocycleCenterVariance μ ν c₀ lam| := by
      have hlR : (0 : ℝ) < l := by exact_mod_cast hl
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlR.le)]
      calc (l : ℝ)⁻¹ * |∑ k ∈ Finset.range l, V (walkTrajectory ω y k)|
          ≤ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, |V (walkTrajectory ω y k)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hlR.le)
        _ ≤ (l : ℝ)⁻¹ * ∑ _ ∈ Finset.range l, MV :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hMV ⟨_, rfl⟩)
              (inv_nonneg.mpr hlR.le)
        _ = MV := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hlR.ne', one_mul]
    have hV_L1_y (l : ℕ) (hl : 0 < l) (y : X) : Integrable (fun ω : ℕ → G ↦
        |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω y k) -
          cocycleCenterVariance μ ν c₀ lam|) P :=
      Integrable.of_bound (((measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        V.continuous.measurable.comp (measurable_walkTrajectory y k))).sub
        measurable_const).norm.aestronglyMeasurable)
        (MV + |cocycleCenterVariance μ ν c₀ lam|) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hV_pt_le l hl y ω)
    have hV_L1 : Tendsto (fun l ↦ ∫ ω,
        rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G)) id (fun _ ↦ P) l ω ∂P -
          cocycleCenterVariance μ ν c₀ lam) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbrei.2
      filter_upwards [eventually_gt_atTop 0] with l hl
      have havg_int : Integrable
          (fun ω : ℕ → G ↦ (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k)) P :=
        (integrable_finsetSum _ fun k _ ↦ Integrable.of_bound
          (V.continuous.measurable.comp (measurable_walkTrajectory x k)).aestronglyMeasurable
          MV (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hMV ⟨_, rfl⟩)).const_mul _
      rw [Real.norm_eq_abs, integral_congr_ae (hqv_ae l hl)]
      have hsub : ∫ ω : ℕ → G, (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k) ∂P -
          cocycleCenterVariance μ ν c₀ lam =
          ∫ ω : ℕ → G, (l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω x k) -
            cocycleCenterVariance μ ν c₀ lam ∂P := by
        rw [integral_sub havg_int (integrable_const _), integral_const, probReal_univ, one_smul]
      rw [hsub]
      refine abs_integral_le_integral_abs.trans ?_
      have hbdd : BddAbove (range fun y : X ↦
          ∫ ω, |(l : ℝ)⁻¹ * ∑ k ∈ Finset.range l, V (walkTrajectory ω y k) -
            cocycleCenterVariance μ ν c₀ lam| ∂P) := by
        refine ⟨MV + |cocycleCenterVariance μ ν c₀ lam|, ?_⟩
        rintro _ ⟨y, rfl⟩
        exact (integral_mono (hV_L1_y l hl y) (integrable_const _)
          (hV_pt_le l hl y)).trans_eq (by simp [P])
      exact le_ciSup hbdd x
    have hsum_tend := hV_L1.add (tendsto_const_nhds (x := cocycleCenterVariance μ ν c₀ lam))
    simpa only [sub_add_cancel, zero_add] using hsum_tend
  have hlind : IsUncondLindebergArray ξ id (fun _ ↦ P) := by
    rw [isUncondLindebergArray_iff]
    intro ε hε
    let F : ℕ → G → ℝ := fun l g ↦
      if ε * Real.sqrt (l : ℝ) < B g then B g ^ 2 else 0
    have hF_meas (l : ℕ) : Measurable (F l) :=
      Measurable.ite (measurableSet_lt measurable_const hB_meas)
        (hB_meas.pow_const 2) measurable_const
    have hF_int (l : ℕ) : Integrable (F l) μ :=
      hB2_int.mono' (hF_meas l).aestronglyMeasurable (.of_forall fun g ↦ by
        dsimp only [F]
        split_ifs
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
        · simpa only [norm_zero] using sq_nonneg (B g))
    have hF_pt : ∀ᵐ g ∂μ, Tendsto (fun l : ℕ ↦ F l g) atTop (𝓝 0) := .of_forall fun g ↦ by
      have hlim : Tendsto (fun l : ℕ ↦ ε * Real.sqrt (l : ℝ)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun M ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_ge (max 0 (M / ε))
          refine ⟨k₀ * k₀, fun l hl ↦ ?_⟩
          have h1 : M / ε ≤ (k₀ : ℝ) := (le_max_right 0 (M / ε)).trans hk₀
          have hk0 : (0 : ℝ) ≤ k₀ := (le_max_left 0 (M / ε)).trans hk₀
          have h2 : (k₀ : ℝ) ≤ Real.sqrt (l : ℝ) := by
            rw [← Real.sqrt_sq hk0]
            exact Real.sqrt_le_sqrt (by rw [sq]; exact_mod_cast hl)
          calc M = ε * (M / ε) := by field_simp [hε.ne']
            _ ≤ ε * (k₀ : ℝ) := mul_le_mul_of_nonneg_left h1 hε.le
            _ ≤ ε * Real.sqrt (l : ℝ) := mul_le_mul_of_nonneg_left h2 hε.le)
      refine tendsto_const_nhds.congr' ((hlim.eventually_gt_atTop (B g)).mono fun l hl ↦ ?_)
      dsimp only [F]
      split_ifs with hbad
      · exact absurd (lt_trans hl hbad) (lt_irrefl _)
      · rfl
    have hF_tend : Tendsto (fun l : ℕ ↦ ∫ g, F l g ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (F := F) (fun g ↦ B g ^ 2)
          (.of_forall fun l ↦ (hF_int l).aestronglyMeasurable)
          (.of_forall fun l ↦ .of_forall fun g ↦ by
            dsimp only [F]
            split_ifs
            · rw [Real.norm_of_nonneg (sq_nonneg _)]
            · simpa only [norm_zero] using sq_nonneg (B g))
          hB2_int hF_pt
    refine squeeze_zero' (.of_forall fun l ↦ Finset.sum_nonneg fun k hk ↦
        setIntegral_nonneg (measurableSet_lt measurable_const
          (hmda.stronglyMeasurable_ambient l (Finset.mem_range.mp hk)).measurable.norm)
          fun _ _ ↦ sq_nonneg _)
      ?_ hF_tend
    filter_upwards [eventually_gt_atTop 0] with l hl
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have hsqrt_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hlR
    have hterm (k : ℕ) (hk : k < l) :
        ∫ ω in {ω | ε < |ξ l k ω|}, ξ l k ω ^ 2 ∂P ≤ (l : ℝ)⁻¹ * ∫ g, F l g ∂μ := by
      let A : Set (ℕ → G) := {ω : ℕ → G | ε < |ξ l k ω|}
      have hAm : MeasurableSet A := measurableSet_lt measurable_const
        (hmda.stronglyMeasurable_ambient l hk).measurable.norm
      have hset_sub : A ⊆ {ω : ℕ → G | ε * Real.sqrt (l : ℝ) < B (ω k)} := by
        intro ω hω
        simp only [A, Set.mem_ofPred_eq, ξ, hl, ↓reduceIte, abs_div,
          abs_of_pos hsqrt_pos, lt_div_iff₀ hsqrt_pos] at hω ⊢
        exact lt_of_lt_of_le hω (hc₀_bdd (ω k) (walkTrajectory ω x k))
      have hcomp_int : Integrable (fun ω : ℕ → G ↦ F l (ω k)) P := by
        have h' : Integrable (F l) (P.map (fun ω : ℕ → G ↦ ω k)) := by
          dsimp only [P]; rw [Measure.infinitePi_map_eval]; exact hF_int l
        exact h'.comp_measurable (measurable_pi_apply k)
      have hcomp_eq : ∫ ω : ℕ → G, F l (ω k) ∂P = ∫ g, F l g ∂μ := by
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
        rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
          (by rw [hmp.map_eq]; exact (hF_int l).aestronglyMeasurable)]
      rw [← hcomp_eq, ← integral_const_mul, ← integral_indicator hAm]
      refine integral_mono ((hmda.memLp l hk).integrable_sq.indicator hAm)
        (hcomp_int.const_mul (l : ℝ)⁻¹) fun ω ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hω
      · have hB_gt : ε * Real.sqrt (l : ℝ) < B (ω k) := hset_sub hω
        have hF_eq : F l (ω k) = B (ω k) ^ 2 := by
          dsimp [F]
          split_ifs
          · rfl
        rw [hF_eq]
        dsimp only [ξ]
        simp only [hl, ↓reduceIte]
        rw [div_pow, Real.sq_sqrt hlR.le, div_eq_mul_inv, mul_comm _ (l : ℝ)⁻¹,
          ← sq_abs (c₀ (ω k) (walkTrajectory ω x k) - lam)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hc₀_bdd _ _) 2) (inv_nonneg.mpr hlR.le)
      · exact mul_nonneg (inv_nonneg.mpr hlR.le) (by dsimp [F]; split_ifs <;> positivity)
    calc ∑ k ∈ Finset.range l, ∫ ω in {ω | ε < |ξ l k ω|}, ξ l k ω ^ 2 ∂P
        ≤ ∑ _ ∈ Finset.range l, (l : ℝ)⁻¹ * ∫ g, F l g ∂μ :=
          Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_range.mp hk)
      _ = ∫ g, F l g ∂μ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hlR.ne', one_mul]
  exact ⟨hmda, hV_ae, hV_int, hlind⟩

end CenteringVarianceAndHelpers

/-! ### 2. Benoist–Quint Central Limit Theorem and Variance Positivity -/

section CocycleCLTAndPositivity

/-- **Benoist–Quint Central Limit Theorem (explicit decomposition form)**: if `μ` has a unique
stationary probability measure `ν` on a nonempty compact Hausdorff second-countable space `X`,
`c g x = c₀ g x + ψ x - ψ (g • x)` where `c₀` is a continuous additive cocycle with constant
drift `lam` under `μ`, `ψ : C(X, ℝ)`, and `cocycleSupNorm c ∈ L²(μ)`, then for every `x : X`,
`(c (prefixProd ω l) x - l * lam) / √l` converges in distribution under
`P = Measure.infinitePi (fun _ ↦ μ)` to `gaussianReal 0 ⟨cocycleCenterVariance μ ν c₀ lam, _⟩`. -/
theorem cocycle_clt_of_centerable_decomp {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c c₀ : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hc₀ : IsAdditiveCocycle c₀) {lam : ℝ} (hdrift : HasConstantDrift μ c₀ lam)
    (ψ : C(X, ℝ)) (hdecomp : ∀ g x, c g x = c₀ g x + ψ x - ψ (g • x))
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c g ^ 2) μ) (x : X) :
    let v : ℝ≥0 := ⟨cocycleCenterVariance μ ν c₀ lam, cocycleCenterVariance_nonneg μ ν c₀ lam⟩
    TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦ (c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
      (gaussianReal 0 v) := by
  intro v
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hint2₀ : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ :=
    integrable_sq_cocycleSupNorm_of_decomp hc hc₀ ψ hdecomp hint2
  let ξ : ℕ → ℕ → (ℕ → G) → ℝ := fun l k ω ↦
    if 0 < l then (c₀ (ω k) (walkTrajectory ω x k) - lam) / Real.sqrt (l : ℝ) else 0
  obtain ⟨hmda, hV_ae, hV_int, hlind⟩ :=
    cocycle_martingaleDiffArray_props μ hunique hν hc₀ hdrift hint2₀ x
  have hsum_aemeas (l : ℕ) : AEMeasurable (fun ω : ℕ → G ↦ ∑ k ∈ Finset.range l, ξ l k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k hk ↦
      (hmda.memLp l (Finset.mem_range.mp hk)).aemeasurable
  have hsum_clt : TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦ ∑ k ∈ Finset.range l, ξ l k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) := by
    rcases eq_or_lt_of_le (cocycleCenterVariance_nonneg μ ν c₀ lam) with hv0 | _
    · have hv_nn0 : v = 0 := by ext; exact hv0.symm
      have h0_tend : TendstoInDistribution (fun (_ : ℕ) (_ : ℕ → G) ↦ (0 : ℝ))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (Measure.dirac (0 : ℝ)) := by
        refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
        simp only [Measure.map_const, measure_univ, one_smul, Measure.map_id]
        exact tendsto_const_nhds
      have hdirac_clt : TendstoInDistribution
          (fun (l : ℕ) (ω : ℕ → G) ↦ ∑ k ∈ Finset.range l, ξ l k ω)
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (Measure.dirac (0 : ℝ)) := by
        refine tendstoInDistribution_of_tendsto_measure_dist_ge h0_tend hsum_aemeas fun ε hε ↦ ?_
        have hsq_tend : Tendsto
            (fun l ↦ ∫ ω, (∑ k ∈ Finset.range l, ξ l k ω) ^ 2 ∂P) atTop (𝓝 0) := by
          have heq : (fun l ↦ ∫ ω, (∑ k ∈ Finset.range l, ξ l k ω) ^ 2 ∂P) =
              fun l ↦ ∫ ω, rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G))
                id (fun _ ↦ P) l ω ∂P :=
            funext fun l ↦ hmda.integral_sum_sq_eq l
          rw [heq, hv0]
          exact hV_int
        refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun l ↦ ?_)
          (by simpa only [mul_zero] using hsq_tend.const_mul (ε ^ 2)⁻¹)
        have hsum_memLp : MemLp (fun ω : ℕ → G ↦ ∑ k ∈ Finset.range l, ξ l k ω) 2 P := by
          have hind : ∀ m : ℕ, m ≤ l →
              MemLp (fun ω : ℕ → G ↦ ∑ k ∈ Finset.range m, ξ l k ω) 2 P := by
            intro m
            induction m with
            | zero =>
              intro _
              simpa only [Finset.range_zero, Finset.sum_empty] using
                (MemLp.zero' : MemLp (fun _ : ℕ → G ↦ (0 : ℝ)) 2 P)
            | succ m ih =>
              intro hm
              have hle : m ≤ l := Nat.le_of_succ_le hm
              simp_rw [Finset.sum_range_succ]
              exact (ih hle).add (hmda.memLp l hm)
          exact hind l le_rfl
        have hsum_sq_int : Integrable (fun ω : ℕ → G ↦ (∑ k ∈ Finset.range l, ξ l k ω) ^ 2) P :=
          hsum_memLp.integrable_sq
        let E_ev : Set (ℕ → G) :=
          {ω | ε ≤ dist (∑ k ∈ Finset.range l, ξ l k ω) (0 : ℝ)}
        have hEm : NullMeasurableSet E_ev P :=
          (hsum_aemeas l).dist aemeasurable_const |>.nullMeasurable measurableSet_Ici
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        refine (le_inv_mul_iff₀ hε2).mpr ?_
        calc ε ^ 2 * P.real E_ev
            = ∫ _ in E_ev, ε ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in E_ev, (∑ k ∈ Finset.range l, ξ l k ω) ^ 2 ∂P := by
              refine setIntegral_mono_on₀ (integrable_const _) hsum_sq_int.integrableOn hEm
                fun ω hω ↦ ?_
              simp only [E_ev, Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
              rw [← sq_abs (∑ k ∈ Finset.range l, ξ l k ω)]
              exact pow_le_pow_left₀ hε.le hω 2
          _ ≤ ∫ ω, (∑ k ∈ Finset.range l, ξ l k ω) ^ 2 ∂P :=
              setIntegral_le_integral hsum_sq_int (.of_forall fun _ ↦ sq_nonneg _)
      convert hdirac_clt using 1
      rw [hv_nn0, gaussianReal_zero_var]
    · refine hmda.tendstoInDistribution_sum_of_uncondLindeberg (fun ε hε ↦ ?_) hlind HasLaw.id
      have htend := tendstoInMeasure_of_tendsto_ae (fun l ↦
        (integrable_rowPredictableQuadVar ξ (fun _ ↦ walkPrefixFiltration (G := G))
          id (fun _ ↦ P) l).aestronglyMeasurable) hV_ae
      have hv_coe : (v : ℝ) = cocycleCenterVariance μ ν c₀ lam := rfl
      rw [hv_coe]
      simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp htend) ε hε
  have htarget_aemeas (l : ℕ) : AEMeasurable
      (fun ω : ℕ → G ↦ (c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ)) P :=
    (((hc.measurable_comp_prefixProd x l).sub measurable_const).div_const _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hsum_clt htarget_aemeas fun ε hε ↦ ?_
  obtain ⟨Mψ, hMψ⟩ := (isCompact_range ψ.continuous.abs).bddAbove
  have hcob_tend : Tendsto (fun l : ℕ ↦ (2 * Mψ) / Real.sqrt (l : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 * Mψ)
  refine tendsto_const_nhds.congr'
    (((hcob_tend.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).mono
      fun l ⟨hlt, hl⟩ ↦ ?_)
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hsqrt_pos : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.mpr hlR
  have hemp :
      {ω : ℕ → G | ε ≤ dist ((c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
        (∑ k ∈ Finset.range l, ξ l k ω)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hc_eq : c (prefixProd ω l) x - (l : ℝ) * lam =
        (∑ k ∈ Finset.range l, (c₀ (ω k) (walkTrajectory ω x k) - lam)) +
          (ψ x - ψ (walkTrajectory ω x l)) := by
      have h1 := hc.prefixProd_eq_sum ω x l
      have h2 : ∑ k ∈ Finset.range l, c (ω k) (walkTrajectory ω x k) =
          (∑ k ∈ Finset.range l, c₀ (ω k) (walkTrajectory ω x k)) +
            ∑ k ∈ Finset.range l, (ψ (walkTrajectory ω x k) - ψ (walkTrajectory ω x (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [walkTrajectory_succ, hdecomp (ω k) (walkTrajectory ω x k)]
        ring
      have htele : ∑ k ∈ Finset.range l,
          (ψ (walkTrajectory ω x k) - ψ (walkTrajectory ω x (k + 1))) =
          ψ x - ψ (walkTrajectory ω x l) := by
        simpa only [walkTrajectory_zero] using
          Finset.sum_range_sub' (fun k ↦ ψ (walkTrajectory ω x k)) l
      have hsum_lam : ∑ k ∈ Finset.range l, (c₀ (ω k) (walkTrajectory ω x k) - lam) =
          (∑ k ∈ Finset.range l, c₀ (ω k) (walkTrajectory ω x k)) - (l : ℝ) * lam := by
        simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hsum_xi : ∑ k ∈ Finset.range l, ξ l k ω =
        (∑ k ∈ Finset.range l, (c₀ (ω k) (walkTrajectory ω x k) - lam)) / Real.sqrt (l : ℝ) := by
      have h1 : ∀ k ∈ Finset.range l, ξ l k ω =
          (c₀ (ω k) (walkTrajectory ω x k) - lam) / Real.sqrt (l : ℝ) := fun k _ ↦ by
        dsimp only [ξ]
        exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hl).elim
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    rw [Real.dist_eq, hc_eq, hsum_xi, add_div, add_sub_cancel_left, abs_div,
      abs_of_pos hsqrt_pos]
    have hψ_le : |ψ x - ψ (walkTrajectory ω x l)| ≤ 2 * Mψ := by
      linarith [abs_sub (ψ x) (ψ (walkTrajectory ω x l)), hMψ ⟨x, rfl⟩,
        hMψ ⟨walkTrajectory ω x l, rfl⟩]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hψ_le hsqrt_pos.le) hlt
  dsimp only
  rw [hemp, measureReal_empty]

/-- **Coboundary invariance of the centering variance**: under unique stationarity and
`cocycleSupNorm c ∈ L²(μ)`, any two centerable decompositions `c g x = c₀ g x + ψ₀ x - ψ₀ (g • x)`
and `c g x = c₁ g x + ψ₁ x - ψ₁ (g • x)` with drift `lam` yield the same centering variance
`cocycleCenterVariance μ ν c₀ lam = cocycleCenterVariance μ ν c₁ lam`. -/
theorem cocycleCenterVariance_eq_of_isCenterableWith {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c c₀ c₁ : G → X → ℝ} (hc : IsAdditiveCocycle c)
    (hc₀ : IsAdditiveCocycle c₀) (hc₁ : IsAdditiveCocycle c₁) {lam : ℝ}
    (hd₀ : HasConstantDrift μ c₀ lam) (hd₁ : HasConstantDrift μ c₁ lam) (ψ₀ ψ₁ : C(X, ℝ))
    (hdec₀ : ∀ g x, c g x = c₀ g x + ψ₀ x - ψ₀ (g • x))
    (hdec₁ : ∀ g x, c g x = c₁ g x + ψ₁ x - ψ₁ (g • x))
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c g ^ 2) μ) :
    cocycleCenterVariance μ ν c₀ lam = cocycleCenterVariance μ ν c₁ lam := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let v₀ : ℝ≥0 := ⟨cocycleCenterVariance μ ν c₀ lam, cocycleCenterVariance_nonneg μ ν c₀ lam⟩
  let v₁ : ℝ≥0 := ⟨cocycleCenterVariance μ ν c₁ lam, cocycleCenterVariance_nonneg μ ν c₁ lam⟩
  have hclt₀ : TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦ (c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
      (gaussianReal 0 v₀) :=
    cocycle_clt_of_centerable_decomp hunique hν hc hc₀ hd₀ ψ₀ hdec₀ hint2 x
  have hclt₁ : TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦ (c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
      (gaussianReal 0 v₁) :=
    cocycle_clt_of_centerable_decomp hunique hν hc hc₁ hd₁ ψ₁ hdec₁ hint2 x
  have ht0 := hclt₀.tendsto_charFun 1
  have ht1 := hclt₁.tendsto_charFun 1
  rw [Measure.map_id] at ht0 ht1
  have hcf := tendsto_nhds_unique ht0 ht1
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.ofReal_one, one_pow, Complex.exp_eq_exp_iff_exists_int] at hcf
  obtain ⟨k, hk⟩ := hcf
  have h01 : ((0 : ℂ) - ((v₀ : ℝ) : ℂ) * 1 / 2) = -((v₀ : ℝ) : ℂ) / 2 := by ring
  have h02 : ((0 : ℂ) - ((v₁ : ℝ) : ℂ) * 1 / 2 +
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      -((v₁ : ℝ) : ℂ) / 2 + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [h01, h02] at hk
  have him : (0 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have him0 := congrArg Complex.im hk
    simpa [Complex.neg_im, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im] using him0
  have hk0 : k = 0 := by
    by_contra hkne
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkne
    exact mul_ne_zero hkR h2pi him.symm
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  have hre : -(v₀ : ℝ) / 2 = -(v₁ : ℝ) / 2 := by
    have hre0 := congrArg Complex.re hk
    simpa [Complex.neg_re, Complex.div_ofReal_re] using hre0
  have hv_coe : (v₀ : ℝ) = (v₁ : ℝ) := by linarith
  exact hv_coe

/-- **Benoist–Quint Central Limit Theorem for centerable additive cocycles**: let `G` be a
topological monoid acting continuously on a nonempty compact Hausdorff second-countable Borel space
`X`, let `μ` be a Borel probability measure on `G` with unique stationary probability measure `ν`
on `X`, and let `c : G → X → ℝ` be a continuous additive cocycle centerable with average `lam`
(`IsCenterableWith μ c lam`) and satisfying `cocycleSupNorm c ∈ L²(μ)`. Then for every `x : X`,
`(c (prefixProd ω l) x - l * lam) / √l` converges in distribution under
`P = Measure.infinitePi (fun _ ↦ μ)` to `gaussianReal 0 ⟨v, hv⟩` where
`v = cocycleCenterVariance μ ν hcent.choose lam`. -/
theorem cocycle_clt_of_isCenterableWith {G X : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X] {μ : Measure G} [IsProbabilityMeasure μ]
    (hunique : HasUniqueActionStationaryProb μ X) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) {c : G → X → ℝ} (hc : IsAdditiveCocycle c) {lam : ℝ}
    (hcent : IsCenterableWith μ c lam)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c g ^ 2) μ) (x : X) :
    let v : ℝ≥0 :=
      ⟨cocycleCenterVariance μ ν hcent.choose lam,
        cocycleCenterVariance_nonneg μ ν hcent.choose lam⟩
    TendstoInDistribution
      (fun (l : ℕ) (ω : ℕ → G) ↦ (c (prefixProd ω l) x - (l : ℝ) * lam) / Real.sqrt (l : ℝ))
      atTop (id : ℝ → ℝ) (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ))
      (gaussianReal 0 v) := by
  obtain ⟨ψ, hc₀, hdrift, hdecomp⟩ := hcent.choose_spec
  exact cocycle_clt_of_centerable_decomp hunique hν hc hc₀ hdrift ψ hdecomp hint2 x

/-- **Characterization of vanishing centering variance**: for a continuous additive cocycle `c₀`
with `cocycleSupNorm c₀ ∈ L²(μ)`, `cocycleCenterVariance μ ν c₀ lam = 0` if and only if for
`ν`-almost every `x : X` and `μ`-almost every `g : G`, `c₀ g x = lam`. -/
theorem cocycleCenterVariance_eq_zero_iff {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure G} [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    {c₀ : G → X → ℝ} (hc₀ : IsAdditiveCocycle c₀)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ) (lam : ℝ) :
    cocycleCenterVariance μ ν c₀ lam = 0 ↔ ∀ᵐ x ∂ν, ∀ᵐ g ∂μ, c₀ g x = lam := by
  let V : X → ℝ := fun x ↦ ∫ g, (c₀ g x - lam) ^ 2 ∂μ
  have hV_cont : Continuous V := continuous_stepSecondMoment hc₀ hint2 lam
  have hV_nn : ∀ x, 0 ≤ V x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV_int : Integrable V ν := by
    obtain ⟨MV, hMV⟩ := (isCompact_range hV_cont.abs).bddAbove
    exact Integrable.of_bound hV_cont.measurable.aestronglyMeasurable MV
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hMV ⟨x, rfl⟩)
  rw [cocycleCenterVariance_def]
  change ∫ x, V x ∂ν = 0 ↔ _
  rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall hV_nn) hV_int]
  refine ⟨fun hV0 ↦ hV0.mono fun x hx ↦ ?_, fun hae ↦ hae.mono fun x hx ↦ ?_⟩
  · have hsq0 : (fun g ↦ (c₀ g x - lam) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_sub_sq_of_sq hc₀ hint2 lam x)).mp hx
    exact hsq0.mono fun g hg ↦ by simpa [sub_eq_zero] using hg
  · have hsq0 : (fun g ↦ (c₀ g x - lam) ^ 2) =ᵐ[μ] 0 :=
      hx.mono fun g hg ↦ by simp [hg]
    change ∫ g, (c₀ g x - lam) ^ 2 ∂μ = 0
    rw [integral_congr_ae hsq0]
    exact integral_zero G ℝ

/-- **Support-point criterion for strict positivity of the centering variance**: if
`c₀ : G → X → ℝ` is a continuous additive cocycle with `cocycleSupNorm c₀ ∈ L²(μ)` and there
exist `x₀ ∈ ν.support` and `g₀ ∈ μ.support` such that `c₀ g₀ x₀ ≠ lam`, then
`0 < cocycleCenterVariance μ ν c₀ lam`. -/
theorem cocycleCenterVariance_pos_of_exists_ne {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure G} [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    {c₀ : G → X → ℝ} (hc₀ : IsAdditiveCocycle c₀)
    (hint2 : Integrable (fun g ↦ cocycleSupNorm c₀ g ^ 2) μ) {lam : ℝ}
    (hne : ∃ x₀ ∈ ν.support, ∃ g₀ ∈ μ.support, c₀ g₀ x₀ ≠ lam) :
    0 < cocycleCenterVariance μ ν c₀ lam := by
  refine lt_of_le_of_ne (cocycleCenterVariance_nonneg μ ν c₀ lam) (fun h0 ↦ ?_)
  obtain ⟨x₀, hx₀, g₀, hg₀, hne_val⟩ := hne
  have hae := (cocycleCenterVariance_eq_zero_iff ν hc₀ hint2 lam).mp h0.symm
  let V : X → ℝ := fun x ↦ ∫ g, (c₀ g x - lam) ^ 2 ∂μ
  have hV_cont : Continuous V := continuous_stepSecondMoment hc₀ hint2 lam
  have hVx₀ : V x₀ = 0 := by
    by_contra hVne
    let U : Set X := {x : X | V x ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage hV_cont
    have hU_pos : 0 < ν U := (Measure.mem_support_iff_forall x₀).mp hx₀ U (hU_open.mem_nhds hVne)
    have hzero : ν {x : X | ¬ (∀ᵐ g ∂μ, c₀ g x = lam)} = 0 := ae_iff.mp hae
    have hsub : U ⊆ {x : X | ¬ (∀ᵐ g ∂μ, c₀ g x = lam)} := by
      intro x hx hadm
      have hsq0 : (fun g ↦ (c₀ g x - lam) ^ 2) =ᵐ[μ] 0 := hadm.mono fun g hg ↦ by simp [hg]
      exact hx ((integral_congr_ae hsq0).trans (integral_zero G ℝ))
    exact hU_pos.ne' (le_antisymm ((measure_mono hsub).trans hzero.le) bot_le)
  have hg_ae : ∀ᵐ g ∂μ, c₀ g x₀ = lam := by
    have hsq0 : (fun g ↦ (c₀ g x₀ - lam) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
        (integrable_sub_sq_of_sq hc₀ hint2 lam x₀)).mp hVx₀
    exact hsq0.mono fun g hg ↦ by simpa [sub_eq_zero] using hg
  let W : Set G := {g : G | c₀ g x₀ ≠ lam}
  have hW_open : IsOpen W := isOpen_ne.preimage (hc₀.continuous_left x₀)
  have hW_pos : 0 < μ W := (Measure.mem_support_iff_forall g₀).mp hg₀ W (hW_open.mem_nhds hne_val)
  have hW_zero : μ W = 0 := ae_iff.mp hg_ae
  exact hW_pos.ne' hW_zero

end CocycleCLTAndPositivity

end ProbabilityTheory
