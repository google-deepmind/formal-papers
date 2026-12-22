module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Probability.BrownianMotion.BridgeMaxTail
import TauCeti.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Combinatorics.Enumerative.Catalan.Determinant
import TauCeti.Combinatorics.Enumerative.Catalan.Hankel
import TauCeti.Combinatorics.Enumerative.Catalan.Triangulation
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Standard Unit-Duration Brownian Excursion and Discrete Catalan Tree Excursions

This module constructs the canonical unit-duration Brownian excursion probability measure on
`C(unitInterval, ℝ)` via Lévy–Williams–McKean's three-dimensional Bessel bridge representation,
establishes its pathwise, marginal, moment, and expected-area properties under standard Lean axioms,
and develops
the discrete inorder height excursion and uniform Catalan tree laws on `BinaryTree Unit`:

1. **Three-dimensional Bessel norm map and standard Brownian excursion measure
   (`ProbabilityTheory.bessel3NormMap`, `ProbabilityTheory.stdBrownianExcursionMeasure`)**:
   the continuous radial norm map `b ↦ (t ↦ √((b 0 t)^2 + (b 1 t)^2 + (b 2 t)^2))` from
   `Fin 3 → C(unitInterval, ℝ)` to `C(unitInterval, ℝ)` and the pushforward
   `stdBrownianExcursionMeasure` of the three-fold independent product of
   `stdBrownianBridgeMeasure`.
2. **Exact standard Lean axioms regularity, marginal laws, supremum moments, and expected area**:
   almost-sure boundary pinning `e 0 = 0 ∧ e 1 = 0`, global nonnegativity, scaled Maxwell–Boltzmann
   (`chiMeasure 3 √(t * (1 - t))`) interior marginals, strict interior positivity for
   `0 < t < 1`, all-rate exponential moments `Integrable (fun e ↦ exp (lam * ‖e‖))` and polynomial
   supremum moments `Integrable (fun e ↦ ‖e‖ ^ p)` on both `stdBrownianBridgeMeasure` and
   `stdBrownianExcursionMeasure`, exact pointwise mean `2 * √(2 / π) * √(t * (1 - t))` and second
   moment `3 * t * (1 - t)`, and the exact expected area `√(π / 8)` (doubled expected area
   `√(π / 2)`).
3. **Discrete Catalan binary tree inorder height excursions
   (`BinaryTree.inorderHeights`, `BinaryTree.normalizedInorderExcursion`,
   `ProbabilityTheory.uniformCatalanTreeMeasure`)**:
   inorder vertex heights of `BinaryTree α`, piecewise-affine excursion interpolation over the
   `2 * t.numNodes + 3` grid nodes on `unitInterval`, exact trapezoidal integral identity, and the
   uniform probability law on `BinaryTree.treesOfNumNodesEq n`.
4. **Exact standard Lean axioms Catalan total height identity and asymptotic expected area**:
   `∑ t ∈ BinaryTree.treesOfNumNodesEq n, t.inorderHeights.sum =
     2 * 4 ^ n - (n + 2) * catalan (n + 1)`
   (`= 2 * 4 ^ n - (n + 1).centralBinom`), yielding convergence of the expected doubled discrete
   area under `uniformCatalanTreeMeasure n` to `√(π / 2)` via sharp Wallis bounds.

## Main declarations

* `ProbabilityTheory.bessel3NormMap`, `ProbabilityTheory.continuous_bessel3NormMap`,
  `ProbabilityTheory.norm_bessel3NormMap_le`, `ProbabilityTheory.stdBrownianExcursionMeasure`.
* `ProbabilityTheory.ae_eval_zero_one_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.ae_nonneg_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.map_eval_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.hasLaw_eval_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.ae_eval_pos_stdBrownianExcursionMeasure`.
* `ProbabilityTheory.integrable_exp_mul_norm_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.integrable_norm_pow_stdBrownianBridgeMeasure`,
  `ProbabilityTheory.integrable_exp_mul_norm_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.integrable_norm_pow_stdBrownianExcursionMeasure`.
* `ProbabilityTheory.integral_eval_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.integral_sq_eval_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.integral_area_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.integral_doubledArea_stdBrownianExcursionMeasure`.
* `BinaryTree.inorderHeights`, `BinaryTree.length_inorderHeights`,
  `BinaryTree.sum_inorderHeights_node`, `BinaryTree.inorderExcursionNode`,
  `BinaryTree.normalizedInorderExcursion`,
  `BinaryTree.integral_normalizedInorderExcursion`,
  `BinaryTree.two_mul_integral_normalizedInorderExcursion`.
* `ProbabilityTheory.uniformCatalanTreeMeasure`,
  `ProbabilityTheory.integral_uniformCatalanTreeMeasure`,
  `BinaryTree.sum_treesOfNumNodesEq_sum_inorderHeights`,
  `BinaryTree.sum_treesOfNumNodesEq_sum_inorderHeights_eq_sub_centralBinom`,
  `ProbabilityTheory.integral_doubledArea_uniformCatalanTreeMeasure`,
  `ProbabilityTheory.tendsto_integral_doubledArea_uniformCatalanTreeMeasure`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti.Probability
open scoped BinaryTree ENNReal NNReal Nat Topology

/-! ### 1. Three-Dimensional Bessel Norm Map and Standard Brownian Excursion Measure -/

namespace ProbabilityTheory

/-- Continuous radial norm map `(Fin 3 → C(unitInterval, ℝ)) → C(unitInterval, ℝ)` sending a triple
of paths `b` to `t ↦ √((b 0 t)^2 + (b 1 t)^2 + (b 2 t)^2)`. -/
def bessel3NormMap (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := by fun_prop

/-- Definitional expansion of `bessel3NormMap`. -/
theorem bessel3NormMap_def (b : Fin 3 → C(unitInterval, ℝ)) :
    ⇑(bessel3NormMap b) =
      fun t : unitInterval ↦ Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := rfl

/-- Pointwise evaluation of `bessel3NormMap`. -/
@[simp, grind =]
theorem bessel3NormMap_apply (b : Fin 3 → C(unitInterval, ℝ)) (t : unitInterval) :
    bessel3NormMap b t = Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := rfl

/-- `bessel3NormMap` maps the zero triple to the zero path. -/
@[simp, grind =]
theorem bessel3NormMap_zero : bessel3NormMap 0 = 0 := by
  ext t
  simp

/-- `bessel3NormMap b t` is nonnegative for all `b` and `t`. -/
theorem bessel3NormMap_nonneg (b : Fin 3 → C(unitInterval, ℝ)) (t : unitInterval) :
    0 ≤ bessel3NormMap b t :=
  Real.sqrt_nonneg _

/-- Squared pointwise evaluation of `bessel3NormMap`. -/
@[grind =]
theorem sq_bessel3NormMap_apply (b : Fin 3 → C(unitInterval, ℝ)) (t : unitInterval) :
    (bessel3NormMap b t) ^ 2 = (b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `bessel3NormMap` is continuous with respect to the product and uniform topologies. -/
@[fun_prop]
theorem continuous_bessel3NormMap : Continuous bessel3NormMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have heval (i : Fin 3) :
      Continuous (fun p : (Fin 3 → C(unitInterval, ℝ)) × unitInterval ↦ p.1 i p.2) :=
    continuous_eval.comp ((continuous_apply i).comp continuous_fst |>.prodMk continuous_snd)
  change Continuous (fun p : (Fin 3 → C(unitInterval, ℝ)) × unitInterval ↦
    Real.sqrt ((p.1 0 p.2) ^ 2 + (p.1 1 p.2) ^ 2 + (p.1 2 p.2) ^ 2))
  exact Real.continuous_sqrt.comp
    (((heval 0).pow 2).add ((heval 1).pow 2) |>.add ((heval 2).pow 2))

/-- Uniform norm triangle upper bound `‖bessel3NormMap b‖ ≤ ‖b 0‖ + ‖b 1‖ + ‖b 2‖`. -/
theorem norm_bessel3NormMap_le (b : Fin 3 → C(unitInterval, ℝ)) :
    ‖bessel3NormMap b‖ ≤ ‖b 0‖ + ‖b 1‖ + ‖b 2‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (bessel3NormMap_nonneg b t), bessel3NormMap_apply]
  have hsum : (b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2 ≤
      (|b 0 t| + |b 1 t| + |b 2 t|) ^ 2 := by
    have h01 : 0 ≤ |b 0 t| * |b 1 t| := by positivity
    have h12 : 0 ≤ |b 1 t| * |b 2 t| := by positivity
    have h02 : 0 ≤ |b 0 t| * |b 2 t| := by positivity
    nlinarith [sq_abs (b 0 t), sq_abs (b 1 t), sq_abs (b 2 t)]
  calc Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
      ≤ Real.sqrt ((|b 0 t| + |b 1 t| + |b 2 t|) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = |b 0 t| + |b 1 t| + |b 2 t| := Real.sqrt_sq (by positivity)
    _ ≤ ‖b 0‖ + ‖b 1‖ + ‖b 2‖ :=
        add_le_add (add_le_add ((b 0).norm_coe_le_norm t) ((b 1).norm_coe_le_norm t))
          ((b 2).norm_coe_le_norm t)

/-- Three-fold product measure of `stdBrownianBridgeMeasure` on `Fin 3 → C(unitInterval, ℝ)`. -/
def stdBridgeTripleMeasure : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
  ⟨Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))),
    inferInstance⟩

/-- **Standard unit-duration Brownian excursion probability measure** on `C(unitInterval, ℝ)`,
constructed via Lévy–Williams–McKean's three-dimensional Bessel bridge representation as the
pushforward of the three-fold independent product of `stdBrownianBridgeMeasure` along
`bessel3NormMap`. -/
def stdBrownianExcursionMeasure : ProbabilityMeasure C(unitInterval, ℝ) :=
  stdBridgeTripleMeasure.map bessel3NormMap

/-- Definitional expansion of `stdBrownianExcursionMeasure` as a `Measure` pushforward. -/
theorem stdBrownianExcursionMeasure_def :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) =
      (Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))).map
        bessel3NormMap := by
  rw [stdBrownianExcursionMeasure, ProbabilityMeasure.toMeasure_map]
  rfl

/-- Coercion of `stdBrownianExcursionMeasure` to `Measure C(unitInterval, ℝ)`. -/
@[simp, grind =]
theorem coe_stdBrownianExcursionMeasure :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) =
      (Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))).map
        bessel3NormMap :=
  stdBrownianExcursionMeasure_def

/-! ### 2. Boundary Pinning, Marginal Laws, Supremum Moments, and Expected Area -/

private lemma ae_eval_zero_one_stdBrownianBridgeMeasure :
    ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ 0 = 0 ∧ γ 1 = 0 := by
  let S : Set C(unitInterval, ℝ) := {γ | γ 0 = 0 ∧ γ 1 = 0}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 0)).inter
      ((measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 1))
  have hm : Measurable bridgeProjCLM := bridgeProjCLM.continuous.measurable
  change ∀ᵐ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), γ ∈ S
  rw [coe_stdBrownianBridgeMeasure]
  refine (ae_map_iff hm.aemeasurable hS).mpr ?_
  filter_upwards [ae_eval_zero_wienerMeasure 1] with w hw
  exact ⟨by simp [hw], by simp⟩

/-- **Almost-sure boundary pinning** of `stdBrownianExcursionMeasure`:
`e 0 = 0` and `e 1 = 0` almost everywhere. -/
theorem ae_eval_zero_one_stdBrownianExcursionMeasure :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)), e 0 = 0 ∧ e 1 = 0 := by
  let S : Set C(unitInterval, ℝ) := {e | e 0 = 0 ∧ e 1 = 0}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 0)).inter
      ((measurableSet_singleton (0 : ℝ)).preimage (ContinuousMap.measurable_eval 1))
  rw [coe_stdBrownianExcursionMeasure,
    ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable hS]
  have hcoord : ∀ i : Fin 3,
      ∀ᵐ b ∂Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))),
        b i 0 = 0 ∧ b i 1 = 0 := fun i ↦
    (measurePreserving_eval (fun _ : Fin 3 ↦
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) i).quasiMeasurePreserving.ae
      ae_eval_zero_one_stdBrownianBridgeMeasure
  filter_upwards [hcoord 0, hcoord 1, hcoord 2] with b hb0 hb1 hb2
  exact ⟨by simp [hb0.1, hb1.1, hb2.1], by simp [hb0.2, hb1.2, hb2.2]⟩

/-- **Almost-sure global nonnegativity** of `stdBrownianExcursionMeasure`:
`∀ t : unitInterval, 0 ≤ e t` almost everywhere. -/
theorem ae_nonneg_stdBrownianExcursionMeasure :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)),
      ∀ t : unitInterval, 0 ≤ e t := by
  have hclosed : IsClosed {e : C(unitInterval, ℝ) | ∀ t : unitInterval, 0 ≤ e t} := by
    have heq : {e : C(unitInterval, ℝ) | ∀ t : unitInterval, 0 ≤ e t} =
        ⋂ t : unitInterval, {e : C(unitInterval, ℝ) | 0 ≤ e t} := by
      ext e; simp
    rw [heq]
    exact isClosed_iInter fun t ↦
      isClosed_le continuous_const (continuous_eval.comp (continuous_id.prodMk continuous_const))
  rw [coe_stdBrownianExcursionMeasure,
    ae_map_iff continuous_bessel3NormMap.measurable.aemeasurable hclosed.measurableSet]
  exact .of_forall fun b t ↦ bessel3NormMap_nonneg b t

/-- **Interior marginal distribution** of `stdBrownianExcursionMeasure`: for every
`t : unitInterval` with `0 < (t : ℝ)` and `(t : ℝ) < 1`, the coordinate evaluation `e ↦ e t` has
the three-degree scaled chi (Maxwell–Boltzmann) law
`chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ))))`. -/
theorem map_eval_stdBrownianExcursionMeasure {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map (fun e ↦ e t) =
      chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) := by
  let v : ℝ≥0 := ⟨(t : ℝ) * (1 - (t : ℝ)), mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)⟩
  have hv : v ≠ 0 := by
    intro h
    have hpos : 0 < (t : ℝ) * (1 - (t : ℝ)) := mul_pos ht0 (sub_pos.mpr ht1)
    exact hpos.ne' (congrArg NNReal.toReal h)
  have hpi : (Measure.pi fun _ : Fin 3 ↦
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))).map
        (fun (b : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ b i t) =
      Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 v) := by
    rw [Measure.pi_map_pi (fun _ ↦ (ContinuousMap.measurable_eval t).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ (hasLaw_eval_stdBrownianBridgeMeasure t).map_eq)
  let rad : (Fin 3 → ℝ) → ℝ := fun x ↦ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖
  have hrad_meas : Measurable rad := by fun_prop
  have hcomp : ((fun e : C(unitInterval, ℝ) ↦ e t) ∘ bessel3NormMap) =
      rad ∘ (fun (b : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ b i t) := by
    ext b
    simp only [Function.comp_apply, bessel3NormMap_apply, rad]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have hpi_eval_meas : Measurable (fun (b : Fin 3 → C(unitInterval, ℝ)) (i : Fin 3) ↦ b i t) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  rw [coe_stdBrownianExcursionMeasure,
    Measure.map_map (ContinuousMap.measurable_eval t) continuous_bessel3NormMap.measurable,
    hcomp, ← Measure.map_map hrad_meas hpi_eval_meas, hpi]
  exact (map_norm_pi_gaussianReal (ι := Fin 3) hv).trans rfl

/-- `HasLaw` form of `map_eval_stdBrownianExcursionMeasure` for `0 < t < 1`. -/
theorem hasLaw_eval_stdBrownianExcursionMeasure {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    HasLaw (fun e : C(unitInterval, ℝ) ↦ e t)
      (chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))))
      stdBrownianExcursionMeasure :=
  ⟨(ContinuousMap.measurable_eval t).aemeasurable, map_eval_stdBrownianExcursionMeasure ht0 ht1⟩

/-- **Almost-sure interior strict positivity** of `stdBrownianExcursionMeasure`: for every
`t : unitInterval` with `0 < (t : ℝ)` and `(t : ℝ) < 1`, `0 < e t` almost everywhere. -/
theorem ae_eval_pos_stdBrownianExcursionMeasure {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∀ᵐ e ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)), 0 < e t := by
  have hs : 0 < Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
  have hchi : ∀ᵐ x ∂chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))), 0 < x := by
    let _ := isProbabilityMeasure_chiMeasure (by norm_num : (0 : ℝ) ≤ 3) hs
    exact ae_pos_chiMeasure (by norm_num : (0 : ℝ) < 3)
  rw [← map_eval_stdBrownianExcursionMeasure ht0 ht1,
    ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable measurableSet_Ioi] at hchi
  exact hchi

/-- Sub-Gaussian tail bound `P.real {γ | r < ‖γ‖} ≤ 2 * exp (-2 * r^2)` for `0 ≤ r` under
`stdBrownianBridgeMeasure`. -/
theorem measureReal_lt_norm_stdBrownianBridgeMeasure_le {r : ℝ} (hr : 0 ≤ r) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | r < ‖γ‖} ≤
      2 * Real.exp (-2 * r ^ 2) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · calc (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real {γ | 0 < ‖γ‖}
        ≤ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).real Set.univ :=
          measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 2 * Real.exp (-2 * 0 ^ 2) := by norm_num
  · have hcompl : {γ : C(unitInterval, ℝ) | r < ‖γ‖} = {γ | ‖γ‖ ≤ r}ᶜ := by
      ext γ; simp [not_le]
    have hm : MeasurableSet {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ r} :=
      isClosed_le continuous_norm continuous_const |>.measurableSet
    rw [hcompl, measureReal_compl hm, probReal_univ,
      stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]
    linarith [kolmogorovSmirnovCdf_gt_one_sub_two_exp hr_pos]

/-- **All-rate exponential supremum moments of `stdBrownianBridgeMeasure`**:
`exp (lam * ‖γ‖)` is integrable for every `lam : ℝ`. -/
theorem integrable_exp_mul_norm_stdBrownianBridgeMeasure (lam : ℝ) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ Real.exp (lam * ‖γ‖))
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  refine integrable_exp_mul_of_subgaussian_tail (.of_forall norm_nonneg)
    continuous_norm.measurable.aemeasurable zero_le_two (by norm_num : (0 : ℝ) < 1 / 2)
    (fun r hr ↦ ?_) lam
  exact (measureReal_lt_norm_stdBrownianBridgeMeasure_le hr).trans_eq
    (congrArg (2 * Real.exp ·) (by ring))

/-- **All-order polynomial supremum moments of `stdBrownianBridgeMeasure`**:
`‖γ‖ ^ p` is integrable for every `p : ℕ`. -/
theorem integrable_norm_pow_stdBrownianBridgeMeasure (p : ℕ) :
    Integrable (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖ ^ p)
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) := by
  refine ((integrable_exp_mul_norm_stdBrownianBridgeMeasure 1).const_mul (p ! : ℝ)).mono'
    (by fun_prop) (.of_forall fun γ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg γ) p), one_mul]
  have h := Real.pow_div_factorial_le_exp ‖γ‖ (norm_nonneg γ) p
  exact (div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos)).mp h |>.trans_eq (mul_comm _ _)

/-- **All-rate exponential supremum moments of `stdBrownianExcursionMeasure`**:
`exp (lam * ‖e‖)` is integrable for every `lam : ℝ`. -/
theorem integrable_exp_mul_norm_stdBrownianExcursionMeasure (lam : ℝ) :
    Integrable (fun e : C(unitInterval, ℝ) ↦ Real.exp (lam * ‖e‖))
      (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) := by
  rcases lt_or_ge lam 0 with hlam | hlam
  · refine Integrable.of_bound (by fun_prop) 1 (.of_forall fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hlam.le (norm_nonneg e)
  · rw [coe_stdBrownianExcursionMeasure,
      integrable_map_measure (by fun_prop) continuous_bessel3NormMap.measurable.aemeasurable]
    let μ₃ := Measure.pi (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)))
    have hcoord : ∀ i : Fin 3,
        Integrable (fun b : Fin 3 → C(unitInterval, ℝ) ↦ Real.exp ((3 * lam) * ‖b i‖)) μ₃ :=
      fun i ↦ by
        have hmp := measurePreserving_eval
          (fun _ : Fin 3 ↦ (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) i
        have hi := integrable_exp_mul_norm_stdBrownianBridgeMeasure (3 * lam)
        rw [← hmp.map_eq] at hi
        exact (integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable).mp hi
    have hdom : Integrable
        (fun b : Fin 3 → C(unitInterval, ℝ) ↦
          Real.exp ((3 * lam) * ‖b 0‖) + Real.exp ((3 * lam) * ‖b 1‖) +
            Real.exp ((3 * lam) * ‖b 2‖)) μ₃ :=
      ((hcoord 0).add (hcoord 1)).add (hcoord 2)
    refine hdom.mono' (by fun_prop) (.of_forall fun b ↦ ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    let m : ℝ := max ‖b 0‖ (max ‖b 1‖ ‖b 2‖)
    have hsum_le : ‖bessel3NormMap b‖ ≤ 3 * m := by
      have h0 : ‖b 0‖ ≤ m := le_max_left _ _
      have h1 : ‖b 1‖ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : ‖b 2‖ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
      linarith [norm_bessel3NormMap_le b]
    have hexp_le : Real.exp (lam * ‖bessel3NormMap b‖) ≤ Real.exp ((3 * lam) * m) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hm_mem : m = ‖b 0‖ ∨ m = ‖b 1‖ ∨ m = ‖b 2‖ := by
      rcases max_choice ‖b 0‖ (max ‖b 1‖ ‖b 2‖) with h | h
      · exact Or.inl h
      · rcases max_choice ‖b 1‖ ‖b 2‖ with h' | h'
        · exact Or.inr (Or.inl (h.trans h'))
        · exact Or.inr (Or.inr (h.trans h'))
    have hp0 := Real.exp_pos ((3 * lam) * ‖b 0‖)
    have hp1 := Real.exp_pos ((3 * lam) * ‖b 1‖)
    have hp2 := Real.exp_pos ((3 * lam) * ‖b 2‖)
    rcases hm_mem with hm0 | hm1 | hm2
    · rw [hm0] at hexp_le; linarith
    · rw [hm1] at hexp_le; linarith
    · rw [hm2] at hexp_le; linarith

/-- **All-order polynomial supremum moments of `stdBrownianExcursionMeasure`**:
`‖e‖ ^ p` is integrable for every `p : ℕ`. -/
theorem integrable_norm_pow_stdBrownianExcursionMeasure (p : ℕ) :
    Integrable (fun e : C(unitInterval, ℝ) ↦ ‖e‖ ^ p)
      (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) := by
  refine ((integrable_exp_mul_norm_stdBrownianExcursionMeasure 1).const_mul (p ! : ℝ)).mono'
    (by fun_prop) (.of_forall fun e ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg e) p), one_mul]
  have h := Real.pow_div_factorial_le_exp ‖e‖ (norm_nonneg e) p
  exact (div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos)).mp h |>.trans_eq (mul_comm _ _)

/-- **Pointwise first moment of `stdBrownianExcursionMeasure`**: for every `t : unitInterval`,
`∫ e, e t ∂stdBrownianExcursionMeasure = 2 * √(2 / π) * √(t * (1 - t))`. -/
theorem integral_eval_stdBrownianExcursionMeasure (t : unitInterval) :
    ∫ e : C(unitInterval, ℝ), e t
      ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) =
      2 * Real.sqrt (2 / Real.pi) * Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) := by
  rcases t.property.1.eq_or_lt with ht0 | ht0
  · have ht_eq : t = 0 := Subtype.ext ht0.symm
    subst ht_eq
    have hae : (fun e : C(unitInterval, ℝ) ↦ e 0) =ᵐ[(stdBrownianExcursionMeasure :
        Measure C(unitInterval, ℝ))] (fun _ ↦ (0 : ℝ)) :=
      ae_eval_zero_one_stdBrownianExcursionMeasure.mono fun e he ↦ he.1
    rw [integral_congr_ae hae]
    simp
  · rcases t.property.2.eq_or_lt with ht1 | ht1
    · have ht_eq : t = 1 := Subtype.ext ht1
      subst ht_eq
      have hae : (fun e : C(unitInterval, ℝ) ↦ e 1) =ᵐ[(stdBrownianExcursionMeasure :
          Measure C(unitInterval, ℝ))] (fun _ ↦ (0 : ℝ)) :=
        ae_eval_zero_one_stdBrownianExcursionMeasure.mono fun e he ↦ he.2
      rw [integral_congr_ae hae]
      simp
    · have hs : 0 < Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) :=
        Real.sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
      have hmap := map_eval_stdBrownianExcursionMeasure ht0 ht1
      have hint := integral_map (ContinuousMap.measurable_eval t).aemeasurable
        (aestronglyMeasurable_id (μ :=
          (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map (fun e ↦ e t)))
      dsimp only [id_eq] at hint
      rw [← hint, hmap]
      change ∫ x : ℝ, x ∂chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) = _
      rw [integral_id_chiMeasure (by norm_num : (0 : ℝ) ≤ 3) hs]
      have hG2 : Real.Gamma ((3 + 1) / 2 : ℝ) = 1 := by
        rw [show ((3 + 1) / 2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one]
      have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by positivity),
          Real.Gamma_one_half_eq]
        ring
      rw [hG2, hG32, Real.sqrt_div zero_le_two]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]

/-- **Pointwise second moment of `stdBrownianExcursionMeasure`**: for every `t : unitInterval`,
`∫ e, (e t) ^ 2 ∂stdBrownianExcursionMeasure = 3 * t * (1 - t)`. -/
theorem integral_sq_eval_stdBrownianExcursionMeasure (t : unitInterval) :
    ∫ e : C(unitInterval, ℝ), (e t) ^ 2
      ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) =
      3 * (t : ℝ) * (1 - (t : ℝ)) := by
  rcases t.property.1.eq_or_lt with ht0 | ht0
  · have ht_eq : t = 0 := Subtype.ext ht0.symm
    subst ht_eq
    have hae : (fun e : C(unitInterval, ℝ) ↦ (e 0) ^ 2) =ᵐ[(stdBrownianExcursionMeasure :
        Measure C(unitInterval, ℝ))] (fun _ ↦ (0 : ℝ)) :=
      ae_eval_zero_one_stdBrownianExcursionMeasure.mono fun e he ↦ by simp [he.1]
    rw [integral_congr_ae hae]
    simp
  · rcases t.property.2.eq_or_lt with ht1 | ht1
    · have ht_eq : t = 1 := Subtype.ext ht1
      subst ht_eq
      have hae : (fun e : C(unitInterval, ℝ) ↦ (e 1) ^ 2) =ᵐ[(stdBrownianExcursionMeasure :
          Measure C(unitInterval, ℝ))] (fun _ ↦ (0 : ℝ)) :=
        ae_eval_zero_one_stdBrownianExcursionMeasure.mono fun e he ↦ by simp [he.2]
      rw [integral_congr_ae hae]
      simp
    · have hs : 0 < Real.sqrt ((t : ℝ) * (1 - (t : ℝ))) :=
        Real.sqrt_pos.mpr (mul_pos ht0 (sub_pos.mpr ht1))
      have hmap := map_eval_stdBrownianExcursionMeasure ht0 ht1
      have hint := integral_map (ContinuousMap.measurable_eval t).aemeasurable
        ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable (μ :=
          (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)).map (fun e ↦ e t)))
      rw [← hint, hmap]
      change ∫ x : ℝ, x ^ 2 ∂chiMeasure 3 (Real.sqrt ((t : ℝ) * (1 - (t : ℝ)))) = _
      rw [integral_sq_chiMeasure (by norm_num : (0 : ℝ) ≤ 3) hs,
        Real.sq_sqrt (mul_nonneg ht0.le (sub_pos.mpr ht1).le)]
      ring

/-- Semicircle integral `∫ t in (0 : ℝ)..1, √(t * (1 - t)) = π / 8`. -/
private lemma integral_sqrt_mul_one_sub :
    (∫ t in (0 : ℝ)..1, Real.sqrt (t * (1 - t))) = Real.pi / 8 := by
  have hcongr : (∫ t in (0 : ℝ)..1, Real.sqrt (t * (1 - t))) =
      ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * Real.sqrt (1 - (2 * t - 1) ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have halg : t * (1 - t) = (1 / 4 : ℝ) * (1 - (2 * t - 1) ^ 2) := by ring
    have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [halg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), hsqrt14]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (f := fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) two_ne_zero]
  norm_num [smul_eq_mul, integral_sqrt_one_sub_sq]
  ring

/-- **Exact expected area of the standard unit-duration Brownian excursion**:
`∫ e, (∫ t in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one t))
  ∂stdBrownianExcursionMeasure = √(π / 8)`. -/
theorem integral_area_stdBrownianExcursionMeasure :
    (∫ e : C(unitInterval, ℝ),
      (∫ t in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one t))
      ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ))) =
      Real.sqrt (Real.pi / 8) := by
  let μ : Measure C(unitInterval, ℝ) := stdBrownianExcursionMeasure
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let Φ : C(unitInterval, ℝ) × ℝ → ℝ := fun p ↦ p.1 (Set.projIcc 0 1 zero_le_one p.2)
  have hΦ_cont : Continuous Φ :=
    continuous_eval.comp
      (continuous_fst.prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_snd))
  have hnorm_int : Integrable (fun e : C(unitInterval, ℝ) ↦ ‖e‖) μ := by
    simpa only [pow_one] using integrable_norm_pow_stdBrownianExcursionMeasure 1
  have hdom : Integrable (fun p : C(unitInterval, ℝ) × ℝ ↦ ‖p.1‖ * (1 : ℝ)) (μ.prod ν) :=
    hnorm_int.mul_prod (integrable_const (1 : ℝ))
  have hΦ_int : Integrable Φ (μ.prod ν) := by
    refine hdom.mono' hΦ_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [mul_one]
    exact p.1.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one p.2)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ e, (∫ t, Φ (e, t) ∂ν) ∂μ) = Real.sqrt (Real.pi / 8)
  rw [MeasureTheory.integral_integral_swap hΦ_int]
  have hinner : (∫ t, (∫ e, Φ (e, t) ∂μ) ∂ν) =
      ∫ t in (0 : ℝ)..1,
        2 * Real.sqrt (2 / Real.pi) * Real.sqrt (t * (1 - t)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_proj : ((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ) = t :=
      congrArg Subtype.val (Set.projIcc_val zero_le_one ⟨t, ⟨ht.1.le, ht.2⟩⟩)
    simpa [Φ, μ, ht_proj] using
      integral_eval_stdBrownianExcursionMeasure (Set.projIcc 0 1 zero_le_one t)
  rw [hinner, intervalIntegral.integral_const_mul, integral_sqrt_mul_one_sub]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Real.sqrt_div zero_le_two, Real.sqrt_div hpi.le,
    show Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq zero_le_two]]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  field_simp [hsqrt2, hsqrtpi]
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hpi.le]
  ring

/-- **Exact expected doubled area of `stdBrownianExcursionMeasure`**:
`∫ e, (2 * ∫ t in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one t))
  ∂stdBrownianExcursionMeasure = √(π / 2)`. -/
theorem integral_doubledArea_stdBrownianExcursionMeasure :
    (∫ e : C(unitInterval, ℝ),
      (2 * ∫ t in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one t))
      ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ))) =
      Real.sqrt (Real.pi / 2) := by
  rw [integral_const_mul, integral_area_stdBrownianExcursionMeasure]
  have h : (2 : ℝ) * Real.sqrt (Real.pi / 8) = Real.sqrt (4 * (Real.pi / 8)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h]
  congr 1
  ring

end ProbabilityTheory

/-! ### 3. Discrete Inorder Height Excursions of Binary Trees -/

namespace BinaryTree

section InorderHeights

variable {α : Type*}

/-- **Inorder vertex height list** of a binary tree `t : BinaryTree α` of length
`2 * t.numNodes + 1` (covering both internal nodes and leaves): `[0]` on `.nil`, and
`(l.inorderHeights.map (· + 1)) ++ [0] ++ (r.inorderHeights.map (· + 1))` on `.node _ l r`. -/
def inorderHeights : BinaryTree α → List ℕ
  | .nil => [0]
  | .node _ l r => (l.inorderHeights.map (· + 1)) ++ [0] ++ (r.inorderHeights.map (· + 1))

/-- Definitional expansion of `BinaryTree.inorderHeights`. -/
theorem inorderHeights_def (t : BinaryTree α) :
    t.inorderHeights =
      match t with
      | .nil => [0]
      | .node _ l r => (l.inorderHeights.map (· + 1)) ++ [0] ++ (r.inorderHeights.map (· + 1)) := by
  cases t <;> rfl

/-- On `.nil`, `inorderHeights` is `[0]`. -/
@[simp, grind =]
theorem inorderHeights_nil : (.nil : BinaryTree α).inorderHeights = [0] := rfl

/-- On `.node a l r`, `inorderHeights` shifts left and right subtree heights by `1` around `[0]`. -/
@[simp, grind =]
theorem inorderHeights_node (a : α) (l r : BinaryTree α) :
    (BinaryTree.node a l r).inorderHeights =
      (l.inorderHeights.map (· + 1)) ++ [0] ++ (r.inorderHeights.map (· + 1)) := rfl

/-- `t.inorderHeights` has exact length `2 * t.numNodes + 1`. -/
@[simp, grind =]
theorem length_inorderHeights (t : BinaryTree α) :
    t.inorderHeights.length = 2 * t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr =>
    simp only [inorderHeights_node, List.length_append, List.length_map, List.length_singleton,
      numNodes, ihl, ihr]
    omega

private lemma list_map_add_one_sum : ∀ xs : List ℕ, (xs.map (· + 1)).sum = xs.sum + xs.length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, list_map_add_one_sum xs]
    omega

/-- Recursive identity for the total inorder vertex height
`(BinaryTree.node a l r).inorderHeights.sum`. -/
@[grind =]
theorem sum_inorderHeights_node (a : α) (l r : BinaryTree α) :
    (BinaryTree.node a l r).inorderHeights.sum =
      l.inorderHeights.sum + r.inorderHeights.sum + 2 * (l.numNodes + r.numNodes) + 2 := by
  simp only [inorderHeights_node, List.sum_append, List.sum_cons, List.sum_nil,
    list_map_add_one_sum, length_inorderHeights]
  omega

/-- Nodal height values `t.inorderExcursionNode j` at grid points `j / (2 * t.numNodes + 2)`:
`0` at `j = 0` and `j ≥ 2 * t.numNodes + 2`, and
`(t.inorderHeights.getD (j - 1) 0 : ℝ) / (2 * √(2 * t.numNodes + 1))` for
`1 ≤ j ≤ 2 * t.numNodes + 1`. -/
def inorderExcursionNode (t : BinaryTree α) (j : ℕ) : ℝ :=
  if j = 0 ∨ 2 * t.numNodes + 2 ≤ j then 0
  else (t.inorderHeights.getD (j - 1) 0 : ℝ) / (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ))

/-- Definitional expansion of `BinaryTree.inorderExcursionNode`. -/
theorem inorderExcursionNode_def (t : BinaryTree α) (j : ℕ) :
    t.inorderExcursionNode j =
      if j = 0 ∨ 2 * t.numNodes + 2 ≤ j then 0
      else (t.inorderHeights.getD (j - 1) 0 : ℝ) / (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ)) := rfl

@[simp, grind =]
theorem inorderExcursionNode_zero (t : BinaryTree α) : t.inorderExcursionNode 0 = 0 := by
  simp [inorderExcursionNode]

@[simp, grind =]
theorem inorderExcursionNode_of_ge (t : BinaryTree α) {j : ℕ} (hj : 2 * t.numNodes + 2 ≤ j) :
    t.inorderExcursionNode j = 0 := by
  simp [inorderExcursionNode, hj]

@[simp, grind =]
theorem inorderExcursionNode_succ_of_lt (t : BinaryTree α) {k : ℕ} (hk : k < 2 * t.numNodes + 1) :
    t.inorderExcursionNode (k + 1) =
      (t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ)) := by
  rw [inorderExcursionNode_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    Nat.add_sub_cancel]

theorem inorderExcursionNode_nonneg (t : BinaryTree α) (j : ℕ) :
    0 ≤ t.inorderExcursionNode j := by
  rw [inorderExcursionNode_def]
  split_ifs
  · exact le_rfl
  · positivity

@[simp, grind =]
theorem inorderExcursionNode_nil (j : ℕ) : (.nil : BinaryTree α).inorderExcursionNode j = 0 := by
  rcases j with _ | _ | j
  · simp
  · simp
  · exact inorderExcursionNode_of_ge .nil (by simp)

/-- **Normalized inorder height excursion** `t.normalizedInorderExcursion : C(unitInterval, ℝ)`,
defined as the piecewise-affine interpolation on `unitInterval` across the `2 * t.numNodes + 3`
equispaced grid points `j / (2 * t.numNodes + 2)` (`0 ≤ j ≤ 2 * t.numNodes + 2`) with nodal values
`t.inorderExcursionNode j`. -/
def normalizedInorderExcursion (t : BinaryTree α) : C(unitInterval, ℝ) :=
  ProbabilityTheory.brokenLine (2 * t.numNodes + 2)
    (fun i ↦ t.inorderExcursionNode (i + 1) - t.inorderExcursionNode i)

/-- Definitional expansion of `BinaryTree.normalizedInorderExcursion`. -/
theorem normalizedInorderExcursion_def (t : BinaryTree α) :
    t.normalizedInorderExcursion =
      ProbabilityTheory.brokenLine (2 * t.numNodes + 2)
        (fun i ↦ t.inorderExcursionNode (i + 1) - t.inorderExcursionNode i) := rfl

private lemma sum_range_inorderExcursionNode_diff (t : BinaryTree α) (j : ℕ) :
    (∑ i ∈ Finset.range j, (t.inorderExcursionNode (i + 1) - t.inorderExcursionNode i)) =
      t.inorderExcursionNode j := by
  rw [Finset.sum_range_sub, inorderExcursionNode_zero, sub_zero]

/-- At `0 : unitInterval`, `t.normalizedInorderExcursion 0 = 0`. -/
@[simp, grind =]
theorem normalizedInorderExcursion_apply_zero (t : BinaryTree α) :
    t.normalizedInorderExcursion 0 = 0 := by
  simp [normalizedInorderExcursion_def]

/-- At `1 : unitInterval`, `t.normalizedInorderExcursion 1 = 0`. -/
@[simp, grind =]
theorem normalizedInorderExcursion_apply_one (t : BinaryTree α) :
    t.normalizedInorderExcursion 1 = 0 := by
  rw [normalizedInorderExcursion_def, ProbabilityTheory.brokenLine_apply_one,
    sum_range_inorderExcursionNode_diff, inorderExcursionNode_of_ge _ le_rfl]

/-- On `.nil`, `normalizedInorderExcursion` is identically `0`. -/
@[simp, grind =]
theorem normalizedInorderExcursion_nil :
    (.nil : BinaryTree α).normalizedInorderExcursion = 0 := by
  rw [normalizedInorderExcursion_def]
  have hzero : (fun i ↦ (.nil : BinaryTree α).inorderExcursionNode (i + 1) -
      (.nil : BinaryTree α).inorderExcursionNode i) = 0 := by
    ext i; simp
  rw [hzero, ProbabilityTheory.brokenLine_zero_right]

/-- Nodal evaluation of `t.normalizedInorderExcursion` at any grid point
`j / (2 * t.numNodes + 2) ∈ [0, 1]`. -/
theorem normalizedInorderExcursion_grid_eval (t : BinaryTree α) (j : ℕ)
    (hmem : (j : ℝ) / (2 * t.numNodes + 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    t.normalizedInorderExcursion ⟨(j : ℝ) / (2 * t.numNodes + 2 : ℝ), hmem⟩ =
      t.inorderExcursionNode j := by
  have hm : 1 ≤ 2 * t.numNodes + 2 := by omega
  have hcast : ((2 * t.numNodes + 2 : ℕ) : ℝ) = (2 * t.numNodes + 2 : ℝ) := by push_cast; ring
  rw [normalizedInorderExcursion_def]
  exact (ProbabilityTheory.brokenLine_of_coe_eq_div hm _
    (by simp [hcast])).trans (sum_range_inorderExcursionNode_diff t j)

/-- Interior nodal evaluation of `t.normalizedInorderExcursion` at `(k + 1) / (2 * t.numNodes + 2)`
for `k < 2 * t.numNodes + 1`. -/
theorem normalizedInorderExcursion_node_eval (t : BinaryTree α) {k : ℕ}
    (hk : k < 2 * t.numNodes + 1)
    (hmem : ((k : ℝ) + 1) / (2 * t.numNodes + 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
    t.normalizedInorderExcursion ⟨((k : ℝ) + 1) / (2 * t.numNodes + 2 : ℝ), hmem⟩ =
      (t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ)) := by
  have hmem' : ((k + 1 : ℕ) : ℝ) / (2 * t.numNodes + 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Nat.cast_add_one] using hmem
  have h := normalizedInorderExcursion_grid_eval t (k + 1) hmem'
  rw [inorderExcursionNode_succ_of_lt t hk] at h
  convert h using 2
  push_cast; rfl

/-- Piecewise-affine representation of `t.normalizedInorderExcursion` on each grid segment
`[j / (2 * t.numNodes + 2), (j + 1) / (2 * t.numNodes + 2)]` (`j < 2 * t.numNodes + 2`). -/
theorem normalizedInorderExcursion_eq_affine_on_subinterval (t : BinaryTree α) {j : ℕ}
    (hj : j < 2 * t.numNodes + 2) {s : unitInterval}
    (hs₁ : (j : ℝ) / (2 * t.numNodes + 2 : ℝ) ≤ (s : ℝ))
    (hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / (2 * t.numNodes + 2 : ℝ)) :
    t.normalizedInorderExcursion s =
      t.inorderExcursionNode j +
        ((2 * t.numNodes + 2 : ℝ) * (s : ℝ) - (j : ℝ)) *
          (t.inorderExcursionNode (j + 1) - t.inorderExcursionNode j) := by
  have hcast : ((2 * t.numNodes + 2 : ℕ) : ℝ) = (2 * t.numNodes + 2 : ℝ) := by push_cast; ring
  rw [normalizedInorderExcursion_def]
  have h := ProbabilityTheory.brokenLine_eq_affine_on_subinterval hj
    (fun i ↦ t.inorderExcursionNode (i + 1) - t.inorderExcursionNode i)
    (by rwa [hcast]) (by rwa [hcast])
  rw [sum_range_inorderExcursionNode_diff, hcast, smul_eq_mul] at h
  exact h

/-- Global nonnegativity of `t.normalizedInorderExcursion` on `unitInterval`. -/
theorem normalizedInorderExcursion_nonneg (t : BinaryTree α) (s : unitInterval) :
    0 ≤ t.normalizedInorderExcursion s := by
  rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
  · have hs_eq : s = 1 := Subtype.ext hs1
    rw [hs_eq, normalizedInorderExcursion_apply_one]
  · let M : ℕ := 2 * t.numNodes + 2
    have hM_pos : (0 : ℝ) < M := by positivity
    let j : ℕ := ⌊(M : ℝ) * (s : ℝ)⌋₊
    have hMs_nn : 0 ≤ (M : ℝ) * (s : ℝ) := mul_nonneg hM_pos.le s.property.1
    have hj_lt : j < M := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le hMs_nn).trans_lt (by nlinarith)
    have hcast : (M : ℝ) = (2 * t.numNodes + 2 : ℝ) := by dsimp [M]; push_cast; ring
    have hs₁ : (j : ℝ) / (M : ℝ) ≤ (s : ℝ) :=
      (div_le_iff₀ hM_pos).mpr (by linarith [Nat.floor_le hMs_nn])
    have hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / (M : ℝ) :=
      (le_div_iff₀ hM_pos).mpr (by linarith [Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))])
    obtain ⟨hθ₀, hθ₁, hconv⟩ := ProbabilityTheory.brokenLine_convex_on_subinterval hj_lt
      (fun i ↦ t.inorderExcursionNode (i + 1) - t.inorderExcursionNode i) hs₁ hs₂
    rw [normalizedInorderExcursion_def]
    change 0 ≤ ProbabilityTheory.brokenLine M _ s
    rw [hconv, sum_range_inorderExcursionNode_diff, sum_range_inorderExcursionNode_diff,
      smul_eq_mul, smul_eq_mul]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hθ₁) (inorderExcursionNode_nonneg t j))
      (mul_nonneg hθ₀ (inorderExcursionNode_nonneg t (j + 1)))

private lemma sum_range_length_getD_eq_sum :
    ∀ xs : List ℕ, (∑ k ∈ Finset.range xs.length, (xs.getD k 0 : ℝ)) = (xs.sum : ℝ)
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.cast_add]
    simpa [add_comm] using congrArg (· + (x : ℝ)) (sum_range_length_getD_eq_sum xs)

/-- Exact integral of `t.normalizedInorderExcursion` over `unitInterval`. -/
theorem integral_normalizedInorderExcursion (t : BinaryTree α) :
    (∫ s : unitInterval, t.normalizedInorderExcursion s) =
      (t.inorderHeights.sum : ℝ) /
        ((2 * t.numNodes + 2 : ℝ) * (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ))) := by
  let N : ℕ := 2 * t.numNodes + 1
  have hM : 1 ≤ N + 1 := by omega
  rw [normalizedInorderExcursion_def]
  change (∫ s : unitInterval, ProbabilityTheory.brokenLine (N + 1) _ s) = _
  rw [ProbabilityTheory.integral_brokenLine_eq_sum_Icc_sub hM]
  simp_rw [sum_range_inorderExcursionNode_diff]
  have hend : t.inorderExcursionNode (N + 1) = 0 :=
    inorderExcursionNode_of_ge t (by dsimp [N]; omega)
  rw [hend, mul_zero, sub_zero]
  have hsum : (∑ k ∈ Finset.Icc 1 (N + 1), t.inorderExcursionNode k) =
      ∑ k ∈ Finset.range N,
        (t.inorderHeights.getD k 0 : ℝ) / (2 * Real.sqrt (2 * t.numNodes + 1 : ℝ)) := by
    have hsplit1 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hrng : (∑ k ∈ Finset.range (N + 1), t.inorderExcursionNode k) =
        ∑ k ∈ Finset.Icc 1 N, t.inorderExcursionNode k := by
      rw [hsplit0, Finset.sum_insert (by simp), inorderExcursionNode_zero, zero_add]
    rw [hsplit1, Finset.sum_insert (by simp), hend, zero_add, ← hrng, Finset.sum_range_succ',
      inorderExcursionNode_zero, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ inorderExcursionNode_succ_of_lt t (Finset.mem_range.mp hk)
  rw [hsum, ← Finset.sum_div]
  have hlen : N = t.inorderHeights.length := (length_inorderHeights t).symm
  rw [hlen, sum_range_length_getD_eq_sum, ← hlen]
  have hcast : ((N + 1 : ℕ) : ℝ) = (2 * t.numNodes + 2 : ℝ) := by dsimp [N]; push_cast; ring
  have hden1 : (2 * t.numNodes + 2 : ℝ) ≠ 0 := by positivity
  have hden2 : Real.sqrt (2 * t.numNodes + 1 : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hcast]
  field_simp [hden1, hden2]

/-- **Exact trapezoidal integral identity** for `2 * ∫₀¹ t.normalizedInorderExcursion`:
`2 * ∫ s in (0 : ℝ)..1, t.normalizedInorderExcursion (Set.projIcc 0 1 zero_le_one s) =
  ((2 * t.numNodes + 1) / (2 * t.numNodes + 2)) *
    (t.inorderHeights.sum / (2 * t.numNodes + 1) ^ (3 / 2))`. -/
theorem two_mul_integral_normalizedInorderExcursion (t : BinaryTree α) :
    2 * (∫ s in (0 : ℝ)..1, t.normalizedInorderExcursion (Set.projIcc 0 1 zero_le_one s)) =
      ((2 * t.numNodes + 1 : ℝ) / (2 * t.numNodes + 2 : ℝ)) *
        ((t.inorderHeights.sum : ℝ) / (2 * t.numNodes + 1 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hunit : (∫ s : unitInterval, t.normalizedInorderExcursion s) =
      ∫ s in (0 : ℝ)..1, t.normalizedInorderExcursion (Set.projIcc 0 1 zero_le_one s) := by
    let Ψ : ℝ → ℝ := fun u ↦ t.normalizedInorderExcursion (Set.projIcc 0 1 zero_le_one u)
    have hcoe : (∫ s : unitInterval, t.normalizedInorderExcursion s) =
        ∫ s : unitInterval, Ψ (s : ℝ) := by
      congr 1; ext s
      exact congrArg t.normalizedInorderExcursion (Set.projIcc_val zero_le_one s).symm
    rw [hcoe]
    exact (unitInterval.measurePreserving_subtypeVal.integral_comp
      unitInterval.measurableEmbedding_subtypeVal Ψ).trans
      (by rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le zero_le_one])
  rw [← hunit, integral_normalizedInorderExcursion]
  set x : ℝ := 2 * (t.numNodes : ℝ) + 1
  have hx : 0 < x := by positivity
  have hx1 : (2 * t.numNodes + 2 : ℝ) ≠ 0 := by positivity
  have hrpow : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsqrtx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hx.ne', hx1, hsqrtx]

end InorderHeights

/-! ### 4. Exact Catalan Total Inorder Height Identity -/

private lemma sum_range_add_two_mul_catalan_succ_mul (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i + 2) * catalan (i + 1) * catalan (n - i) =
      (2 * n + 2) * catalan (n + 1) := by
  have hsymm : 2 * ∑ ab ∈ antidiagonal (n + 1), ab.1 * catalan ab.1 * catalan ab.2 =
      (n + 1) * catalan (n + 2) := by
    have hswap : ∑ ab ∈ antidiagonal (n + 1), ab.1 * catalan ab.1 * catalan ab.2 =
        ∑ ab ∈ antidiagonal (n + 1), ab.2 * catalan ab.1 * catalan ab.2 := by
      conv_lhs => rw [← Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun ab _ ↦ by simp [Nat.mul_left_comm, Nat.mul_comm]
    calc 2 * ∑ ab ∈ antidiagonal (n + 1), ab.1 * catalan ab.1 * catalan ab.2
        = (∑ ab ∈ antidiagonal (n + 1), ab.1 * catalan ab.1 * catalan ab.2) +
            ∑ ab ∈ antidiagonal (n + 1), ab.2 * catalan ab.1 * catalan ab.2 := by
          rw [Nat.two_mul, hswap]
      _ = ∑ ab ∈ antidiagonal (n + 1), (ab.1 + ab.2) * (catalan ab.1 * catalan ab.2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ab _ ↦ by ring
      _ = ∑ ab ∈ antidiagonal (n + 1), (n + 1) * (catalan ab.1 * catalan ab.2) :=
          Finset.sum_congr rfl fun ab hab ↦ by rw [mem_antidiagonal.mp hab]
      _ = (n + 1) * catalan (n + 2) := by
          rw [← Finset.mul_sum, ← catalan_succ']
  have h1 : ∑ i ∈ Finset.range (n + 1), (i + 1) * catalan (i + 1) * catalan (n - i) =
      ∑ ab ∈ antidiagonal (n + 1), ab.1 * catalan ab.1 * catalan ab.2 := by
    symm
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ a * catalan a * catalan b) (n + 1), Finset.sum_range_succ']
    simp
  have h2 : (∑ i ∈ Finset.range (n + 1), catalan (i + 1) * catalan (n - i)) + catalan (n + 1) =
      catalan (n + 2) := by
    symm
    rw [catalan_succ' (n + 1), Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ catalan a * catalan b) (n + 1), Finset.sum_range_succ']
    simp
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  apply Nat.add_right_cancel (m := 2 * catalan (n + 1))
  have hsplit : ∑ i ∈ Finset.range (n + 1), (i + 2) * catalan (i + 1) * catalan (n - i) =
      (∑ i ∈ Finset.range (n + 1), (i + 1) * catalan (i + 1) * catalan (n - i)) +
        ∑ i ∈ Finset.range (n + 1), catalan (i + 1) * catalan (n - i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  calc 2 * (∑ i ∈ Finset.range (n + 1), (i + 2) * catalan (i + 1) * catalan (n - i)) +
          2 * catalan (n + 1)
      = 2 * (∑ i ∈ Finset.range (n + 1), (i + 1) * catalan (i + 1) * catalan (n - i)) +
          2 * ((∑ i ∈ Finset.range (n + 1), catalan (i + 1) * catalan (n - i)) +
            catalan (n + 1)) := by rw [hsplit]; ring
    _ = (n + 1) * catalan (n + 2) + 2 * catalan (n + 2) := by rw [h1, hsymm, h2]
    _ = (n + 1 + 2) * catalan (n + 1 + 1) := by ring
    _ = 2 * (2 * (n + 1) + 1) * catalan (n + 1) := Nat.add_two_mul_catalan_succ (n + 1)
    _ = 2 * ((2 * n + 2) * catalan (n + 1)) + 2 * catalan (n + 1) := by ring

private lemma two_mul_sum_four_pow_mul_catalan_add (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n + 1), 4 ^ i * catalan (n - i)) + (n + 2) * catalan (n + 1) =
      4 ^ (n + 1) := by
  have hrefl : ∀ m : ℕ,
      ∑ i ∈ Finset.range (m + 1), 4 ^ i * catalan (m - i) =
        ∑ j ∈ Finset.range (m + 1), 4 ^ (m - j) * catalan j := fun m ↦ by
    rw [← Finset.sum_range_reflect (fun j ↦ 4 ^ (m - j) * catalan j) (m + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [Nat.sub_sub_self hi_le]
  rw [hrefl]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum_step : ∑ j ∈ Finset.range (n + 2), 4 ^ (n + 1 - j) * catalan j =
        4 * (∑ j ∈ Finset.range (n + 1), 4 ^ (n - j) * catalan j) + catalan (n + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + catalan (n + 1)) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ']
      ring
    have hcat_rec : (n + 1 + 2) * catalan (n + 1 + 1) = 2 * (2 * (n + 1) + 1) * catalan (n + 1) :=
      Nat.add_two_mul_catalan_succ (n + 1)
    calc 2 * (∑ j ∈ Finset.range (n + 2), 4 ^ (n + 1 - j) * catalan j) +
            (n + 1 + 2) * catalan (n + 1 + 1)
        = 4 * (2 * (∑ j ∈ Finset.range (n + 1), 4 ^ (n - j) * catalan j) +
            (n + 2) * catalan (n + 1)) := by
          rw [hsum_step, hcat_rec]; ring
      _ = 4 * 4 ^ (n + 1) := by rw [ih]
      _ = 4 ^ (n + 2) := by ring

private lemma sum_treesOfNumNodesEq_sum_inorderHeights_add (n : ℕ) :
    (∑ t ∈ treesOfNumNodesEq n, t.inorderHeights.sum) + (n + 2) * catalan (n + 1) = 2 * 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · let S : ℕ → ℕ := fun m ↦ ∑ t ∈ treesOfNumNodesEq m, t.inorderHeights.sum
      have hrec : S (n + 1) =
          2 * (∑ i ∈ Finset.range (n + 1), S i * catalan (n - i)) +
            (2 * n + 2) * catalan (n + 1) := by
        dsimp only [S]
        rw [treesOfNumNodesEq_succ, Finset.sum_biUnion]
        · have hpair : ∀ ij ∈ antidiagonal n,
              (∑ t ∈ pairwiseNode (treesOfNumNodesEq ij.1) (treesOfNumNodesEq ij.2),
                t.inorderHeights.sum) =
              (∑ l ∈ treesOfNumNodesEq ij.1, l.inorderHeights.sum) * catalan ij.2 +
                catalan ij.1 * (∑ r ∈ treesOfNumNodesEq ij.2, r.inorderHeights.sum) +
                (2 * n + 2) * (catalan ij.1 * catalan ij.2) := by
            rintro ⟨i, j⟩ hij
            have hij_eq : i + j = n := mem_antidiagonal.mp hij
            rw [Finset.sum_map, Finset.sum_product]
            change (∑ l ∈ treesOfNumNodesEq i,
                ∑ r ∈ treesOfNumNodesEq j, (l △ r).inorderHeights.sum) = _
            have hinner : ∀ l ∈ treesOfNumNodesEq i,
                (∑ r ∈ treesOfNumNodesEq j, (l △ r).inorderHeights.sum) =
                  catalan j * l.inorderHeights.sum +
                    (∑ r ∈ treesOfNumNodesEq j, r.inorderHeights.sum) +
                    catalan j * (2 * n + 2) := fun l hl ↦ by
              have hl_n : l.numNodes = i := mem_treesOfNumNodesEq.mp hl
              have hcongr : ∑ r ∈ treesOfNumNodesEq j, (l △ r).inorderHeights.sum =
                  ∑ r ∈ treesOfNumNodesEq j,
                    (l.inorderHeights.sum + r.inorderHeights.sum + (2 * n + 2)) :=
                Finset.sum_congr rfl fun r hr ↦ by
                  rw [sum_inorderHeights_node, hl_n, mem_treesOfNumNodesEq.mp hr, hij_eq]
                  omega
              rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
                Finset.sum_const, treesOfNumNodesEq_card_eq_catalan, smul_eq_mul, smul_eq_mul]
            rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
              treesOfNumNodesEq_card_eq_catalan, smul_eq_mul, smul_eq_mul]
            ring
          rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← catalan_succ']
          have hswap : ∑ ij ∈ antidiagonal n,
              catalan ij.1 * (∑ r ∈ treesOfNumNodesEq ij.2, r.inorderHeights.sum) =
              ∑ ij ∈ antidiagonal n,
                (∑ l ∈ treesOfNumNodesEq ij.1, l.inorderHeights.sum) * catalan ij.2 := by
            conv_lhs => rw [← Nat.sum_antidiagonal_swap]
            exact Finset.sum_congr rfl fun ij _ ↦ Nat.mul_comm _ _
          rw [hswap, ← Nat.two_mul, Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ (∑ l ∈ treesOfNumNodesEq i, l.inorderHeights.sum) * catalan j) n]
        · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
          aesop
      apply Nat.add_right_cancel (m := 2 * ((2 * n + 2) * catalan (n + 1)))
      have hconv_ih : ∑ i ∈ Finset.range (n + 1), S i * catalan (n - i) +
          ∑ i ∈ Finset.range (n + 1), (i + 2) * catalan (i + 1) * catalan (n - i) =
          2 * ∑ i ∈ Finset.range (n + 1), 4 ^ i * catalan (n - i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < n + 1 := Finset.mem_range.mp hi
        calc S i * catalan (n - i) + (i + 2) * catalan (i + 1) * catalan (n - i)
            = (S i + (i + 2) * catalan (i + 1)) * catalan (n - i) := by ring
          _ = (2 * 4 ^ i) * catalan (n - i) := by rw [ih i hi_lt]
          _ = 2 * (4 ^ i * catalan (n - i)) := by ring
      have hcat_sum := sum_range_add_two_mul_catalan_succ_mul n
      have hfour_sum := two_mul_sum_four_pow_mul_catalan_add n
      change (S (n + 1) + (n + 1 + 2) * catalan (n + 1 + 1)) +
        2 * ((2 * n + 2) * catalan (n + 1)) =
        2 * 4 ^ (n + 1) + 2 * ((2 * n + 2) * catalan (n + 1))
      have hcat_rec : (n + 1 + 2) * catalan (n + 1 + 1) =
          2 * (2 * (n + 1) + 1) * catalan (n + 1) := Nat.add_two_mul_catalan_succ (n + 1)
      have h1 : S (n + 1) + 2 * ((2 * n + 2) * catalan (n + 1)) =
          2 * (2 * ∑ i ∈ Finset.range (n + 1), 4 ^ i * catalan (n - i)) +
            (2 * n + 2) * catalan (n + 1) := by
        rw [hrec, ← hcat_sum]
        linear_combination 2 * hconv_ih
      calc (S (n + 1) + (n + 1 + 2) * catalan (n + 1 + 1)) +
              2 * ((2 * n + 2) * catalan (n + 1))
          = (S (n + 1) + 2 * ((2 * n + 2) * catalan (n + 1))) +
              (n + 1 + 2) * catalan (n + 1 + 1) := by ring
        _ = 2 * (2 * (∑ i ∈ Finset.range (n + 1), 4 ^ i * catalan (n - i)) +
              (n + 2) * catalan (n + 1)) + 2 * ((2 * n + 2) * catalan (n + 1)) := by
            rw [h1, hcat_rec]; ring
        _ = 2 * 4 ^ (n + 1) + 2 * ((2 * n + 2) * catalan (n + 1)) := by rw [hfour_sum]

/-- **Exact total inorder height sum over `BinaryTree.treesOfNumNodesEq n`**:
`∑ t ∈ treesOfNumNodesEq n, t.inorderHeights.sum = 2 * 4 ^ n - (n + 2) * catalan (n + 1)`. -/
theorem sum_treesOfNumNodesEq_sum_inorderHeights (n : ℕ) :
    ∑ t ∈ treesOfNumNodesEq n, t.inorderHeights.sum =
      2 * 4 ^ n - (n + 2) * catalan (n + 1) :=
  Nat.eq_sub_of_add_eq (sum_treesOfNumNodesEq_sum_inorderHeights_add n)

/-- Central-binomial form of `sum_treesOfNumNodesEq_sum_inorderHeights`:
`∑ t ∈ treesOfNumNodesEq n, t.inorderHeights.sum = 2 * 4 ^ n - (n + 1).centralBinom`. -/
theorem sum_treesOfNumNodesEq_sum_inorderHeights_eq_sub_centralBinom (n : ℕ) :
    ∑ t ∈ treesOfNumNodesEq n, t.inorderHeights.sum =
      2 * 4 ^ n - (n + 1).centralBinom := by
  rw [sum_treesOfNumNodesEq_sum_inorderHeights,
    show (n + 2) * catalan (n + 1) = (n + 1 + 1) * catalan (n + 1) by rfl,
    succ_mul_catalan_eq_centralBinom]

end BinaryTree

/-! ### 5. Uniform Catalan Tree Excursion Law and Expected Area Convergence -/

namespace ProbabilityTheory

private lemma finset_sum_dirac_univ {β : Type*} (s : Finset β) (f : β → C(unitInterval, ℝ)) :
    (∑ t ∈ s, (Measure.dirac (f t) : Measure C(unitInterval, ℝ))) Set.univ = (s.card : ℝ≥0∞) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma integrable_finset_sum_dirac {β : Type*} (s : Finset β)
    (f : β → C(unitInterval, ℝ)) (F : C(unitInterval, ℝ) → ℝ) :
    Integrable F (∑ t ∈ s, Measure.dirac (f t)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_sum_dirac {β : Type*} (s : Finset β)
    (f : β → C(unitInterval, ℝ)) (F : C(unitInterval, ℝ) → ℝ) :
    (∫ x, F x ∂∑ t ∈ s, Measure.dirac (f t)) = ∑ t ∈ s, F (f t) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac s f F),
      integral_dirac, ih]

/-- Probability-measure witness for the uniform average of Dirac excursion measures over
`BinaryTree.treesOfNumNodesEq n`. -/
theorem isProbabilityMeasure_uniformCatalanSum (n : ℕ) :
    IsProbabilityMeasure ((catalan n : ℝ≥0∞)⁻¹ •
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
        (Measure.dirac t.normalizedInorderExcursion : Measure C(unitInterval, ℝ))) := by
  constructor
  rw [smul_apply, finset_sum_dirac_univ, BinaryTree.treesOfNumNodesEq_card_eq_catalan,
    smul_eq_mul]
  have hpos : 0 < catalan n := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- **Uniform Catalan binary tree excursion probability measure** on `C(unitInterval, ℝ)`:
the uniform probability law on `BinaryTree.treesOfNumNodesEq n` pushed forward along
`BinaryTree.normalizedInorderExcursion`. -/
def uniformCatalanTreeMeasure (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨(catalan n : ℝ≥0∞)⁻¹ •
    ∑ t ∈ BinaryTree.treesOfNumNodesEq n, Measure.dirac t.normalizedInorderExcursion,
    isProbabilityMeasure_uniformCatalanSum n⟩

/-- Definitional expansion of `uniformCatalanTreeMeasure n` as a `Measure`. -/
theorem uniformCatalanTreeMeasure_def (n : ℕ) :
    (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)) =
      (catalan n : ℝ≥0∞)⁻¹ •
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n, Measure.dirac t.normalizedInorderExcursion := rfl

/-- Coercion of `uniformCatalanTreeMeasure n` to `Measure C(unitInterval, ℝ)`. -/
@[simp, grind =]
theorem coe_uniformCatalanTreeMeasure (n : ℕ) :
    (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)) =
      (catalan n : ℝ≥0∞)⁻¹ •
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n, Measure.dirac t.normalizedInorderExcursion := rfl

/-- At `n = 0`, `uniformCatalanTreeMeasure 0` is the Dirac mass at the zero path. -/
@[grind =]
theorem coe_uniformCatalanTreeMeasure_zero :
    (uniformCatalanTreeMeasure 0 : Measure C(unitInterval, ℝ)) = Measure.dirac 0 := by
  simp [coe_uniformCatalanTreeMeasure]

/-- Every real-valued functional `F : C(unitInterval, ℝ) → ℝ` is integrable against the finite
atomic measure `uniformCatalanTreeMeasure n`. -/
theorem integrable_uniformCatalanTreeMeasure (n : ℕ) (F : C(unitInterval, ℝ) → ℝ) :
    Integrable F (uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)) := by
  rw [coe_uniformCatalanTreeMeasure]
  have hpos : 0 < catalan n := by
    have h := succ_mul_catalan_eq_centralBinom n
    exact Nat.pos_of_mul_pos_left (h ▸ Nat.centralBinom_pos n)
  exact (integrable_finset_sum_dirac _ _ F).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne'))

/-- Exact finite-average formula for integration against `uniformCatalanTreeMeasure n`. -/
theorem integral_uniformCatalanTreeMeasure (n : ℕ) (F : C(unitInterval, ℝ) → ℝ) :
    ∫ e : C(unitInterval, ℝ), F e ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)) =
      (catalan n : ℝ)⁻¹ *
        ∑ t ∈ BinaryTree.treesOfNumNodesEq n, F t.normalizedInorderExcursion := by
  rw [coe_uniformCatalanTreeMeasure, integral_smul_measure, integral_finset_sum_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Exact closed-form expected doubled area under `uniformCatalanTreeMeasure n`. -/
theorem integral_doubledArea_uniformCatalanTreeMeasure (n : ℕ) :
    (∫ e : C(unitInterval, ℝ),
      (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s))
      ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ))) =
      ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
        ((2 * (4 : ℝ) ^ n - ((n + 2 : ℕ) * catalan (n + 1) : ℕ)) /
          ((catalan n : ℝ) * (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
  rw [integral_uniformCatalanTreeMeasure]
  have hcongr : ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
      (2 * ∫ s in (0 : ℝ)..1, t.normalizedInorderExcursion (Set.projIcc 0 1 zero_le_one s)) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n,
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
          ((t.inorderHeights.sum : ℝ) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [BinaryTree.two_mul_integral_normalizedInorderExcursion,
        BinaryTree.mem_treesOfNumNodesEq.mp ht]
  rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
    BinaryTree.sum_treesOfNumNodesEq_sum_inorderHeights]
  have hle : (n + 2) * catalan (n + 1) ≤ 2 * 4 ^ n := by
    have := BinaryTree.sum_treesOfNumNodesEq_sum_inorderHeights_add n
    omega
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Convergence of the expected doubled Catalan excursion area (under standard Lean axioms)**: as
  `n → ∞`,
`E_{T ~ Unif(treesOfNumNodesEq n)}[2 ∫₀¹ e_T(s) ds] → √(π / 2)` (matching
`integral_doubledArea_stdBrownianExcursionMeasure`). -/
theorem tendsto_integral_doubledArea_uniformCatalanTreeMeasure :
    Tendsto
      (fun n : ℕ ↦ ∫ e : C(unitInterval, ℝ),
        (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s))
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  simp_rw [integral_doubledArea_uniformCatalanTreeMeasure]
  have hpre : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * (n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds))
    rw [sub_zero] at h1
    refine h1.congr' (.of_forall fun n ↦ ?_)
    have hden : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmain : Tendsto
      (fun n : ℕ ↦ 2 * (4 : ℝ) ^ n / ((catalan n : ℝ) * (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
    let L : ℕ → ℝ := fun n ↦
      2 * ((n : ℝ) + 1) * Real.sqrt (Real.pi * n) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)
    let U : ℕ → ℝ := fun n ↦
      2 * ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) /
        (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)
    have hL_lim : Tendsto L atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
      have hsq : Tendsto (fun n : ℕ ↦
          Real.sqrt (Real.pi * (4 * ((n : ℝ) + 1) ^ 2 * (n : ℝ) / (2 * (n : ℝ) + 1) ^ 3)))
          atTop (𝓝 (Real.sqrt (Real.pi * (1 / 2)))) := by
        refine (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul ?_)
        have hrat : Tendsto (fun n : ℕ ↦
            (1 / 2 : ℝ) * ((1 + 1 / (n : ℝ)) ^ 2 / (1 + 1 / (2 * (n : ℝ))) ^ 3))
            atTop (𝓝 ((1 / 2 : ℝ) * ((1 + 0) ^ 2 / (1 + 0) ^ 3))) := by
          have hi1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          have hi2 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
          exact tendsto_const_nhds.mul
            (((tendsto_const_nhds.add hi1).pow 2).div
              ((tendsto_const_nhds.add hi2).pow 3) (by norm_num))
        have hrat' : Tendsto (fun n : ℕ ↦
            (1 / 2 : ℝ) * ((1 + 1 / (n : ℝ)) ^ 2 / (1 + 1 / (2 * (n : ℝ))) ^ 3))
            atTop (𝓝 (1 / 2 : ℝ)) := by simpa using hrat
        refine hrat'.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_ne, h2n1]; ring
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring] at hsq
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n _
      dsimp only [L]
      have hd : 0 < (2 * (n : ℝ) + 1) := by positivity
      have hrpow : (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) = Real.sqrt ((2 * (n : ℝ) + 1) ^ 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
        norm_num
      rw [hrpow, show (2 : ℝ) * ((n : ℝ) + 1) = Real.sqrt (4 * ((n : ℝ) + 1) ^ 2) by
        rw [show (4 : ℝ) * ((n : ℝ) + 1) ^ 2 = (2 * ((n : ℝ) + 1)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)],
        ← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
      congr 1; ring
    have hU_lim : Tendsto U atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
      have hrat : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1 / 2) / (n : ℝ))) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (2 * (n : ℝ))))
            atTop (𝓝 (Real.sqrt (1 + 0))) :=
          (Real.continuous_sqrt.tendsto _).comp
            (tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))
        have h1' : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 1 / (2 * (n : ℝ)))) atTop (𝓝 1) := by
          simpa using h1
        refine h1'.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        congr 1; field_simp [hn_ne]
      have hmul := hL_lim.mul hrat
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [L, U]
      rw [div_mul_eq_mul_div, mul_assoc (2 * ((n : ℝ) + 1)), ← Real.sqrt_mul (by positivity)]
      congr 1; congr 1; congr 1
      field_simp [hn_pos.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      dsimp only [L]
      have hcat_pos : (0 : ℝ) < catalan n :=
        Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
          (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
      have hpin_pos : (0 : ℝ) < Real.pi * n := mul_pos Real.pi_pos (Nat.cast_pos.mpr hn)
      have hwallis := (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hn).le
      have hcb_eq : ((n + 1 : ℝ) * (catalan n : ℝ)) = (n.centralBinom : ℝ) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom n
      have hnum : ((n : ℝ) + 1) * Real.sqrt (Real.pi * n) ≤ (4 : ℝ) ^ n / (catalan n : ℝ) := by
        rw [le_div_iff₀ hcat_pos]
        have h1 : (n.centralBinom : ℝ) * Real.sqrt (Real.pi * n) ≤ (4 : ℝ) ^ n :=
          (le_div_iff₀ (Real.sqrt_pos.mpr hpin_pos)).mp hwallis
        rw [← hcb_eq] at h1
        linarith
      calc 2 * ((n : ℝ) + 1) * Real.sqrt (Real.pi * n) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)
          = 2 * (((n : ℝ) + 1) * Real.sqrt (Real.pi * n)) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            ring
        _ ≤ 2 * ((4 : ℝ) ^ n / (catalan n : ℝ)) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) (by positivity)
        _ = 2 * (4 : ℝ) ^ n / ((catalan n : ℝ) * (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
            ring
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      dsimp only [U]
      have hcat_pos : (0 : ℝ) < catalan n :=
        Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
          (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
      have hpih_pos : (0 : ℝ) < Real.pi * ((n : ℝ) + 1 / 2) := by positivity
      have hwallis := (Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom n).le
      have hcb_eq : ((n + 1 : ℝ) * (catalan n : ℝ)) = (n.centralBinom : ℝ) := by
        exact_mod_cast succ_mul_catalan_eq_centralBinom n
      have hnum : (4 : ℝ) ^ n / (catalan n : ℝ) ≤
          ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) := by
        rw [div_le_iff₀ hcat_pos]
        have h1 : (4 : ℝ) ^ n ≤
            (n.centralBinom : ℝ) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) :=
          (div_le_iff₀ (Real.sqrt_pos.mpr hpih_pos)).mp hwallis
        rw [← hcb_eq] at h1
        linarith
      calc 2 * (4 : ℝ) ^ n / ((catalan n : ℝ) * (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2))
          = 2 * ((4 : ℝ) ^ n / (catalan n : ℝ)) / (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            ring
        _ ≤ 2 * (((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2))) /
              (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two) (by positivity)
        _ = 2 * ((n : ℝ) + 1) * Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) /
              (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            ring
  have hsub : Tendsto
      (fun n : ℕ ↦ (((n + 2 : ℕ) * catalan (n + 1) : ℕ) : ℝ) /
        ((catalan n : ℝ) * (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2)))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (2 * (n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds))
    refine hinv.congr' (.of_forall fun n ↦ ?_)
    dsimp only
    have hrec : (((n + 2 : ℕ) * catalan (n + 1) : ℕ) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast Nat.add_two_mul_catalan_succ n
    have hcat_pos : (0 : ℝ) < catalan n :=
      Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
        (succ_mul_catalan_eq_centralBinom n ▸ Nat.centralBinom_pos n))
    have hx : 0 < 2 * (n : ℝ) + 1 := by positivity
    have hrpow : (2 * (n : ℝ) + 1) ^ ((3 : ℝ) / 2) =
        (2 * (n : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1) := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrec, hrpow]
    have hsq_ne : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp [hcat_pos.ne', hx.ne', hsq_ne]
  have hcomb := hpre.mul (hmain.sub hsub)
  rw [sub_zero, one_mul] at hcomb
  exact hcomb.congr fun n ↦ by rw [sub_div]

end ProbabilityTheory
