/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.SymbolFactorization
public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Averaged Taylor Polynomials, Finite-Rank Projections, and the Smith Representation

This module constructs smooth normalized ball mollifiers `PaperLib.OperatorBV.ballMollifier`,
relates iterated coordinate derivatives `iterCoordDerivList` to `iteratedFDeriv` and proves
iterated integration by parts, defines the averaged Taylor polynomial projection
`PaperLib.OperatorBV.taylorPolyProj` and its compact finite-rank $L^1$ realization
`PaperLib.OperatorBV.taylorPolyProjCLM`, and establishes the Smith integral representation
formula via `PaperLib.OperatorBV.smithBaseKernel` on open sets star-shaped with respect to the
mollifier support.

All results use standard Lean axioms.

## Main definitions

* `PaperLib.OperatorBV.ballMollifier`
* `PaperLib.OperatorBV.taylorPolyWeight`
* `PaperLib.OperatorBV.taylorPolyProj`
* `PaperLib.OperatorBV.taylorPolyProjCLM`
* `PaperLib.OperatorBV.smithBaseKernel`

## Main results

* `PaperLib.OperatorBV.iterCoordDerivList_ofFn_eq_iteratedFDeriv`
* `PaperLib.OperatorBV.integral_smul_iterCoordDerivList_eq`
* `PaperLib.OperatorBV.taylorPolyProj_eq_averagedTaylor`
* `PaperLib.OperatorBV.isCompactOperator_taylorPolyProjCLM`
* `PaperLib.OperatorBV.eq_taylorPolyProj_add_sum_integral_smithBaseKernel`

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, Math. Ann. 188 (1970),
  53–77.
* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Smooth Ball Mollifier -/

section BallMollifier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Smooth normalized bump function supported in `Metric.ball x₀ (r₀ / 2) ⊆ Metric.ball x₀ r₀`
with unit integral against the additive Haar measure `μ`. -/
def ballMollifier (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) : E → ℝ :=
  (TauCeti.ballBump x₀ hr₀).normed μ

/-- Definitional expansion of `ballMollifier`. -/
theorem ballMollifier_def (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ballMollifier μ x₀ hr₀ =
      ContDiffBump.normed
        ({ rIn := r₀ / 4
           rOut := r₀ / 2
           rIn_pos := div_pos hr₀ zero_lt_four
           rIn_lt_rOut := div_lt_div_of_pos_left hr₀ zero_lt_two (by norm_num : (2 : ℝ) < 4) } :
          ContDiffBump x₀) μ := by
  unfold ballMollifier
  have hIn : (TauCeti.ballBump x₀ hr₀).rIn = r₀ / 4 := TauCeti.ballBump_rIn x₀ hr₀
  have hOut : (TauCeti.ballBump x₀ hr₀).rOut = r₀ / 2 := TauCeti.ballBump_rOut x₀ hr₀
  cases hb : TauCeti.ballBump x₀ hr₀ with
  | mk rIn rOut hrIn hrOut =>
    simp only [hb] at hIn hOut
    subst hIn hOut
    rfl

/-- Pointwise nonnegativity of `ballMollifier`. -/
theorem ballMollifier_nonneg (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (y : E) :
    0 ≤ ballMollifier μ x₀ hr₀ y := (TauCeti.ballBump x₀ hr₀).nonneg_normed y

/-- Infinite smoothness of `ballMollifier`. -/
theorem ballMollifier_contDiff (μ : Measure E) (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ ∞ (ballMollifier μ x₀ hr₀) := (TauCeti.ballBump x₀ hr₀).contDiff_normed

variable [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Open support of `ballMollifier` equals `Metric.ball x₀ (r₀ / 2)`. -/
theorem ballMollifier_support (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : Function.support (ballMollifier μ x₀ hr₀) = Metric.ball x₀ (r₀ / 2) := by
  simpa [ballMollifier] using (TauCeti.ballBump x₀ hr₀).support_normed_eq

/-- Topological support of `ballMollifier` lies in `Metric.closedBall x₀ (r₀ / 2)`. -/
theorem ballMollifier_tsupport_subset (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : tsupport (ballMollifier μ x₀ hr₀) ⊆ Metric.closedBall x₀ (r₀ / 2) := by
  simpa [ballMollifier] using ((TauCeti.ballBump x₀ hr₀).tsupport_normed_eq (μ := μ)).subset

/-- Topological support of `ballMollifier` lies strictly inside `Metric.ball x₀ r₀`. -/
theorem ballMollifier_tsupport_subset_ball (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : tsupport (ballMollifier μ x₀ hr₀) ⊆ Metric.ball x₀ r₀ :=
  (ballMollifier_tsupport_subset μ x₀ hr₀).trans (Metric.closedBall_subset_ball (by linarith))

/-- Compact support of `ballMollifier`. -/
theorem ballMollifier_hasCompactSupport (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : HasCompactSupport (ballMollifier μ x₀ hr₀) :=
  (TauCeti.ballBump x₀ hr₀).hasCompactSupport_normed

/-- Normalization of `ballMollifier`: its integral over `E` with respect to `μ` equals `1`. -/
theorem ballMollifier_integral_eq_one (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ}
    (hr₀ : 0 < r₀) : ∫ y, ballMollifier μ x₀ hr₀ y ∂μ = 1 :=
  (TauCeti.ballBump x₀ hr₀).integral_normed

end BallMollifier

/-! ### Section 2: Iterated Coordinate Derivatives and Integration by Parts -/

section IterCoordDerivIBP

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] in
private theorem lineDeriv_eq_zero_of_notMem_tsupport {f : E → V} {x : E}
    (hx : x ∉ tsupport f) (v : E) : lineDeriv ℝ f x v = 0 := by
  have hzero : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hx).comp_tendsto
      (Continuous.tendsto' (by fun_prop) 0 x (by simp))
  rw [lineDeriv, hzero.deriv_eq, deriv_const]

private theorem tsupport_iterCoordDerivList_subset (l : List (Fin (Module.finrank ℝ E)))
    (f : E → V) : tsupport (iterCoordDerivList l f) ⊆ tsupport f := by
  induction l with
  | nil => rw [iterCoordDerivList_nil]
  | cons i is ih =>
    rw [iterCoordDerivList_cons]
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
    by_contra hxn; exact hx (lineDeriv_eq_zero_of_notMem_tsupport (fun hm ↦ hxn (ih hm)) _)

/-- Appending a single coordinate index to `iterCoordDerivList` differentiates `u` first along
that coordinate direction. -/
theorem iterCoordDerivList_append_singleton (l : List (Fin (Module.finrank ℝ E)))
    (i : Fin (Module.finrank ℝ E)) (u : E → V) :
    iterCoordDerivList (l ++ [i]) u =
      iterCoordDerivList l (fun x ↦ lineDeriv ℝ u x (stdOrthonormalBasis ℝ E i)) := by
  induction l with
  | nil => simp
  | cons j js ih => simp only [List.cons_append, iterCoordDerivList_cons, ih]

/-- On an open set `U`, `iterCoordDerivList (List.ofFn σ) u y` equals
`iteratedFDeriv ℝ k u y (stdOrthonormalBasis ℝ E ∘ σ)` for every `C^k` function `u`. -/
theorem iterCoordDerivList_ofFn_eq_iteratedFDeriv {k : ℕ} (σ : Fin k → Fin (Module.finrank ℝ E))
    {u : E → V} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ k u U) {y : E} (hy : y ∈ U) :
    iterCoordDerivList (List.ofFn σ) u y =
      iteratedFDeriv ℝ k u y (stdOrthonormalBasis ℝ E ∘ σ) := by
  induction k generalizing y with
  | zero => rw [List.ofFn_zero, iterCoordDerivList_nil, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [List.ofFn_succ, iterCoordDerivList_cons]
    have heq : iterCoordDerivList (List.ofFn fun i ↦ σ i.succ) u =ᶠ[𝓝 y]
        fun z ↦ iteratedFDeriv ℝ k u z (stdOrthonormalBasis ℝ E ∘ σ ∘ Fin.succ) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦
        ih (fun i ↦ σ i.succ) (hu.of_le (by norm_cast; omega)) hz
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) y :=
      (hu.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by norm_cast; exact Nat.lt_succ_self k)
    have hline := hdiff.continuousMultilinear_apply_const (stdOrthonormalBasis ℝ E ∘ σ ∘ Fin.succ)
    dsimp only
    rw [heq.lineDeriv_eq, hline.lineDeriv_eq_fderiv, hdiff.iteratedFDeriv_succ_apply_left']; rfl

/-- Iterated integration by parts for `iterCoordDerivList` against a smooth compactly supported
weight `ψ` supported in an open set `U` where `u` is `C^{l.length}`. -/
theorem integral_smul_iterCoordDerivList_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {ψ : E → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    {l : List (Fin (Module.finrank ℝ E))} {u : E → V} (hu : ContDiffOn ℝ l.length u U) :
    ∫ y, ψ y • iterCoordDerivList l u y ∂μ =
      (-1 : ℝ) ^ l.length • ∫ y, iterCoordDerivList l.reverse ψ y • u y ∂μ := by
  induction l generalizing ψ with
  | nil => simp
  | cons i is ih =>
    let b := stdOrthonormalBasis ℝ E
    have hu_len : ContDiffOn ℝ ((1 : ℕ∞ω) + is.length) u U := by
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hu
    have hfa : ∀ y ∈ tsupport ψ, ContDiffAt ℝ 1 (iterCoordDerivList is u) y := fun y hy ↦
      (contDiffOn_iterCoordDerivList hu_len hU).contDiffAt (hU.mem_nhds (hψU hy))
    let B : V →L[ℝ] ℝ →L[ℝ] V :=
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ V (ContinuousLinearMap.id ℝ ℝ)
    have hibp := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
      B hfa (hψ.of_le (by simp)) hψc (b i)
    have hLHS : ∫ y, ψ y • iterCoordDerivList (i :: is) u y ∂μ =
        ∫ y, B (fderiv ℝ (iterCoordDerivList is u) y (b i)) (ψ y) ∂μ := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport ψ
      · rw [iterCoordDerivList_cons]; dsimp only
        rw [((hfa y hy).differentiableAt one_ne_zero).lineDeriv_eq_fderiv]; rfl
      · simp [image_eq_zero_of_notMem_tsupport hy, B]
    let ψ' : E → ℝ := fun y ↦ fderiv ℝ ψ y (b i)
    have hψ'_cd : ContDiff ℝ ∞ ψ' :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp (hψ.fderiv_right (by simp))
    have hψ'_supp : tsupport ψ' ⊆ tsupport ψ :=
      closure_minimal (fun y hy ↦ by
        by_contra hyn; exact hy (by simp [ψ', fderiv_of_notMem_tsupport ℝ hyn]))
        (isClosed_tsupport ψ)
    have hibp' : ∫ y, ψ y • iterCoordDerivList (i :: is) u y ∂μ =
        -∫ y, ψ' y • iterCoordDerivList is u y ∂μ := by
      rw [hLHS, ← neg_neg (∫ y, B (fderiv ℝ (iterCoordDerivList is u) y (b i)) (ψ y) ∂μ), ← hibp]
      exact congrArg Neg.neg (integral_congr_ae (.of_forall fun _ ↦ rfl))
    have hψ'l : ψ' = fun y ↦ lineDeriv ℝ ψ y (b i) :=
      funext fun y ↦ (hψ.differentiable (by simp) y).lineDeriv_eq_fderiv.symm
    rw [hibp', ih hψ'_cd (hψc.of_isClosed_subset isClosed_closure hψ'_supp)
      (hψ'_supp.trans hψU) (hu.of_le (by norm_cast; simp)), hψ'l,
      ← iterCoordDerivList_append_singleton is.reverse i ψ]
    simp only [List.length_cons, List.reverse_cons, pow_succ', neg_one_mul, neg_smul]

end IterCoordDerivIBP

/-! ### Section 3: Compact Finite-Rank Averaged Taylor Polynomial Projection -/

section AveragedTaylorProj

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem tsupport_mul_left_subset (η g : E → ℝ) :
    tsupport (fun z ↦ η z * g z) ⊆ tsupport η :=
  closure_minimal (fun z hz ↦ subset_tsupport η fun h0 ↦ hz (by simp [h0])) (isClosed_tsupport η)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_smul_of_continuousOn_of_tsupport_subset [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {U : Set E} (hU : IsOpen U)
    {φ : E → ℝ} {f : E → V} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (hf : ContinuousOn f U) : Integrable (fun y ↦ φ y • f y) μ :=
  Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun _ hy ↦
    hφ.continuousAt.smul (hf.continuousAt (hU.mem_nhds (hφU (tsupport_smul_subset_left _ _ hy)))))
    (hφc.of_isClosed_subset isClosed_closure (tsupport_smul_subset_left _ _))

private theorem continuousOn_iterCoordDerivList_ofFn {U : Set E} (hU : IsOpen U)
    {k : ℕ} (σ : Fin k → Fin (Module.finrank ℝ E)) {u : E → V} (hu : ContDiffOn ℝ k u U) :
    ContinuousOn (iterCoordDerivList (List.ofFn σ) u) U :=
  (contDiffOn_iterCoordDerivList (m := 0)
    (by rw [zero_add, List.length_ofFn]; exact hu :
      ContDiffOn ℝ ((0 : ℕ∞ω) + (List.ofFn σ).length) u U) hU).continuousOn

private theorem multilinear_apply_eq_sum_orthonormalBasis {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) V) (w : E) :
    M (fun _ ↦ w) = ∑ σ : Fin k → Fin (Module.finrank ℝ E),
      (∏ j : Fin k, ⟪stdOrthonormalBasis ℝ E (σ j), w⟫_ℝ) • M (stdOrthonormalBasis ℝ E ∘ σ) := by
  change M.toMultilinearMap (fun _ : Fin k ↦ w) = _
  conv_lhs => arg 2; ext _; rw [← (stdOrthonormalBasis ℝ E).sum_repr' w]
  rw [M.toMultilinearMap.map_sum]; simp_rw [M.toMultilinearMap.map_smul_univ]; rfl

/-- Smooth compactly supported weight function arising from integration by parts in the averaged
Taylor polynomial projection. -/
def taylorPolyWeight (η : E → ℝ) (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ E))
    (S : Finset (Fin k)) (y : E) : ℝ :=
  (-1 : ℝ) ^ k * (k.factorial : ℝ)⁻¹ * iterCoordDerivList (List.ofFn σ).reverse
    (fun z ↦ η z * ∏ j ∈ Sᶜ, (-⟪stdOrthonormalBasis ℝ E (σ j), z⟫_ℝ)) y

/-- Definitional expansion of `taylorPolyWeight`. -/
theorem taylorPolyWeight_def (η : E → ℝ) (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ E))
    (S : Finset (Fin k)) (y : E) :
    taylorPolyWeight η k σ S y = (-1 : ℝ) ^ k * (k.factorial : ℝ)⁻¹ *
      iterCoordDerivList (List.ofFn σ).reverse
        (fun z ↦ η z * ∏ j ∈ Sᶜ, (-⟪stdOrthonormalBasis ℝ E (σ j), z⟫_ℝ)) y := by
  unfold taylorPolyWeight; rfl

/-- `taylorPolyWeight η k σ S` is `C^∞` whenever `η` is `C^∞`. -/
theorem taylorPolyWeight_contDiff {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (k : ℕ)
    (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) :
    ContDiff ℝ ∞ (taylorPolyWeight η k σ S) := by
  have hprod : ContDiff ℝ ∞ fun z : E ↦ η z * ∏ j ∈ Sᶜ, (-⟪stdOrthonormalBasis ℝ E (σ j), z⟫_ℝ) :=
    hη.mul (contDiff_prod fun j _ ↦ (innerSL ℝ (stdOrthonormalBasis ℝ E (σ j))).contDiff.neg)
  simpa only [funext (taylorPolyWeight_def η k σ S)] using contDiff_const.mul
    (contDiffOn_univ.mp (contDiffOn_iterCoordDerivList_infty
      (l := (List.ofFn σ).reverse) hprod.contDiffOn isOpen_univ))

/-- The topological support of `taylorPolyWeight η k σ S` is contained in `tsupport η`. -/
theorem taylorPolyWeight_tsupport_subset (η : E → ℝ) (k : ℕ)
    (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) :
    tsupport (taylorPolyWeight η k σ S) ⊆ tsupport η := by
  have hsub := (tsupport_iterCoordDerivList_subset (List.ofFn σ).reverse
    (fun z ↦ η z * ∏ j ∈ Sᶜ, (-⟪stdOrthonormalBasis ℝ E (σ j), z⟫_ℝ))).trans
    (tsupport_mul_left_subset η _)
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport η)
  by_contra hyn
  exact hy (by simp [taylorPolyWeight_def, image_eq_zero_of_notMem_tsupport fun hm ↦ hyn (hsub hm)])

/-- `taylorPolyWeight η k σ S` has compact support whenever `η` has compact support. -/
theorem taylorPolyWeight_hasCompactSupport {η : E → ℝ} (hηc : HasCompactSupport η) (k : ℕ)
    (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) :
    HasCompactSupport (taylorPolyWeight η k σ S) :=
  hηc.of_isClosed_subset isClosed_closure (taylorPolyWeight_tsupport_subset η k σ S)

/-- Averaged Taylor polynomial projection of order `l` associated with a mollifier `η`. -/
def taylorPolyProj [MeasurableSpace E] (μ : Measure E) (η : E → ℝ) (l : ℕ) (u : E → V)
    (x : E) : V :=
  ∑ k ∈ Finset.range (l + 1), ∑ σ : Fin k → Fin (Module.finrank ℝ E), ∑ S : Finset (Fin k),
    (∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ) • ∫ y, taylorPolyWeight η k σ S y • u y ∂μ

/-- Definitional expansion of `taylorPolyProj`. -/
theorem taylorPolyProj_def [MeasurableSpace E] (μ : Measure E) (η : E → ℝ) (l : ℕ) (u : E → V)
    (x : E) : taylorPolyProj μ η l u x = ∑ k ∈ Finset.range (l + 1),
      ∑ σ : Fin k → Fin (Module.finrank ℝ E), ∑ S : Finset (Fin k),
        (∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ) •
          ∫ y, taylorPolyWeight η k σ S y • u y ∂μ := by
  unfold taylorPolyProj; rfl

/-- `taylorPolyProj μ η l u` is `C^∞` for any function `u : E → V`. -/
theorem taylorPolyProj_contDiff [MeasurableSpace E] (μ : Measure E) (η : E → ℝ) (l : ℕ)
    (u : E → V) : ContDiff ℝ ∞ (taylorPolyProj μ η l u) := by
  simp_rw [funext (taylorPolyProj_def μ η l u)]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun σ _ ↦ ContDiff.sum fun S _ ↦
    (contDiff_prod fun j _ ↦ (innerSL ℝ (stdOrthonormalBasis ℝ E (σ j))).contDiff).smul_const _

private theorem taylorPolyProj_term_eq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    {k : ℕ} {u : E → V} (huk : ContDiffOn ℝ k u U) (x : E) :
    (∑ σ : Fin k → Fin (Module.finrank ℝ E), ∑ S : Finset (Fin k),
      (∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ) •
        ∫ y, taylorPolyWeight η k σ S y • u y ∂μ) =
      ∫ y, η y • (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) ∂μ ∧
      Integrable (fun y ↦
        η y • (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y)) μ := by
  let b := stdOrthonormalBasis ℝ E
  let ψ (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) (z : E) : ℝ :=
    η z * ∏ j ∈ Sᶜ, (-⟪b (σ j), z⟫_ℝ)
  let F (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) (y : E) : V :=
    ((∏ j ∈ S, ⟪b (σ j), x⟫_ℝ) * (k.factorial : ℝ)⁻¹) •
      (ψ σ S y • iterCoordDerivList (List.ofFn σ) u y)
  have hψ_cd σ S : ContDiff ℝ ∞ (ψ σ S) :=
    hη.mul (contDiff_prod fun j _ ↦ (innerSL ℝ (b (σ j))).contDiff.neg)
  have hψ_sub σ S : tsupport (ψ σ S) ⊆ tsupport η := tsupport_mul_left_subset η _
  have hψc σ S : HasCompactSupport (ψ σ S) := hηc.of_isClosed_subset isClosed_closure (hψ_sub σ S)
  have hF_int σ S : Integrable (F σ S) μ :=
    (integrable_smul_of_continuousOn_of_tsupport_subset hU (hψ_cd σ S).continuous (hψc σ S)
      ((hψ_sub σ S).trans hηU) (continuousOn_iterCoordDerivList_ofFn hU σ huk)).smul _
  have hpt (y : E) : η y • (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) =
      ∑ σ : Fin k → Fin (Module.finrank ℝ E), ∑ S : Finset (Fin k), F σ S y := by
    by_cases hy : y ∈ U
    · rw [multilinear_apply_eq_sum_orthonormalBasis]; simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hbin : (∏ j : Fin k, ⟪b (σ j), x - y⟫_ℝ) = ∑ S : Finset (Fin k),
          (∏ j ∈ S, ⟪b (σ j), x⟫_ℝ) * (∏ j ∈ Sᶜ, (-⟪b (σ j), y⟫_ℝ)) := by
        simp_rw [inner_sub_right, sub_eq_add_neg]
        simpa [Finset.powerset_univ,
          show ∀ S : Finset (Fin k), Finset.univ \ S = Sᶜ from fun _ ↦ rfl] using
          Finset.prod_add (fun j : Fin k ↦ ⟪b (σ j), x⟫_ℝ)
            (fun j : Fin k ↦ -⟪b (σ j), y⟫_ℝ) Finset.univ
      rw [hbin, Finset.sum_smul, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [F, ψ]
      rw [iterCoordDerivList_ofFn_eq_iteratedFDeriv σ hU huk hy, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hηU hm), F, ψ]
  refine ⟨?_, (integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun S _ ↦
    hF_int σ S).congr (.of_forall fun y ↦ (hpt y).symm)⟩
  symm; simp_rw [hpt]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun S _ ↦ hF_int σ S]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_finsetSum _ fun S _ ↦ hF_int σ S]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hibp := integral_smul_iterCoordDerivList_eq (μ := μ) hU (hψ_cd σ S) (hψc σ S)
    ((hψ_sub σ S).trans hηU) (l := List.ofFn σ) (by rw [List.length_ofFn]; exact huk)
  have hF_int_eq : ∫ y, F σ S y ∂μ = ((∏ j ∈ S, ⟪b (σ j), x⟫_ℝ) * (k.factorial : ℝ)⁻¹) •
      ∫ y, ψ σ S y • iterCoordDerivList (List.ofFn σ) u y ∂μ := by
    simp only [F, ← integral_smul, smul_smul]
  rw [hF_int_eq, hibp, List.length_ofFn, smul_smul, ← integral_smul]
  conv_rhs => rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [ψ, b]; rw [taylorPolyWeight_def, smul_smul, smul_smul]; congr 1; ring

/-- For `C^{l+1}` functions `u` on an open set `U` containing `tsupport η`, `taylorPolyProj μ η l u`
equals the integral against `η` of the `l`-th Taylor polynomial of `u` centered at `y`. -/
theorem taylorPolyProj_eq_averagedTaylor [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U)
    {l : ℕ} {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) (x : E) :
    taylorPolyProj μ η l u x = ∫ y, η y • ∑ k ∈ Finset.range (l + 1),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) ∂μ := by
  have hk_eq (k : ℕ) (hk : k ∈ Finset.range (l + 1)) :=
    taylorPolyProj_term_eq (μ := μ) (k := k) hU hη hηc hηU
      (hu.of_le (by norm_cast; exact (Finset.mem_range.1 hk).le)) x
  rw [taylorPolyProj_def]
  have hsum : ∫ y, η y • ∑ k ∈ Finset.range (l + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y) ∂μ =
      ∑ k ∈ Finset.range (l + 1), ∫ y, η y • (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k u y (fun _ ↦ x - y) ∂μ := by
    simp_rw [Finset.smul_sum]; exact integral_finsetSum _ fun k hk ↦ (hk_eq k hk).2
  rw [hsum]; exact Finset.sum_congr rfl fun k hk ↦ (hk_eq k hk).1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_compactWeight_smul_L1 [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {U : TopologicalSpace.Opens E} {w : E → ℝ}
    (hw : Continuous w) (hwU : tsupport w ⊆ (U : Set E)) {C₀ : ℝ} (hC₀ : ∀ y, ‖w y‖ ≤ C₀)
    (u : E →₁[μ.restrict U] V) :
    Integrable (fun y ↦ w y • (u : E → V) y) μ ∧ ‖∫ y, w y • (u : E → V) y ∂μ‖ ≤ C₀ * ‖u‖ := by
  have hw0 : ∀ y ∉ (U : Set E), w y = 0 := fun y hyU ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hyU (hwU hm)
  have hint : Integrable (fun y ↦ w y • (u : E → V) y) μ :=
    (integrableOn_iff_integrable_of_support_subset (s := (U : Set E))
      fun y hy ↦ by by_contra hyU; exact hy (by simp [hw0 y hyU])).mp
      (Integrable.mono' ((L1.integrable_coeFn u).norm.const_mul C₀)
        (hw.aestronglyMeasurable.restrict.smul (L1.integrable_coeFn u).1) (.of_forall fun y ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC₀ y) (norm_nonneg _)))
  refine ⟨hint, ?_⟩
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero fun y hyU ↦ by simp [hw0 y hyU]).symm,
    L1.norm_eq_integral_norm u]
  exact (norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul C₀)
    (.of_forall fun y ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC₀ y) (norm_nonneg _))).trans_eq
    (integral_const_mul C₀ _)

private def weightFunctionalCLM [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (U : TopologicalSpace.Opens E) (hηU : tsupport η ⊆ (U : Set E))
    (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) :
    (E →₁[μ.restrict U] V) →L[ℝ] V :=
  let w := taylorPolyWeight η k σ S
  let hw_cont := (taylorPolyWeight_contDiff hη k σ S).continuous
  let hbdd := hw_cont.norm.bddAbove_range_of_hasCompactSupport
    (taylorPolyWeight_hasCompactSupport hηc k σ S).norm
  let C₀ := max (Classical.choose hbdd) 0
  have hC₀ (y : E) : ‖w y‖ ≤ C₀ := ((Classical.choose_spec hbdd) ⟨y, rfl⟩).trans (le_max_left _ 0)
  have hwU : tsupport w ⊆ (U : Set E) := (taylorPolyWeight_tsupport_subset η k σ S).trans hηU
  have hres (u : E →₁[μ.restrict U] V) := integrable_compactWeight_smul_L1 hw_cont hwU hC₀ u
  ({ toFun := fun u ↦ ∫ y, w y • (u : E → V) y ∂μ
     map_add' := fun u₁ u₂ ↦ (integral_congr_ae <| by
       filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_add u₁ u₂)] with y hy
       by_cases hyU : y ∈ (U : Set E)
       · rw [hy hyU, Pi.add_apply, smul_add]
       · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hyU (hwU hm)]).trans
       (integral_add (hres u₁).1 (hres u₂).1)
     map_smul' := fun c u ↦ (integral_congr_ae <| by
       filter_upwards [ae_imp_of_ae_restrict (Lp.coeFn_smul c u)] with y hy
       by_cases hyU : y ∈ (U : Set E)
       · rw [hy hyU, Pi.smul_apply, smul_comm]
       · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hyU (hwU hm)]).trans
       (integral_smul c _) } :
      (E →₁[μ.restrict U] V) →ₗ[ℝ] V).mkContinuous C₀ fun u ↦ (hres u).2

private theorem polyProd_exists_bound_of_isBounded (U : TopologicalSpace.Opens E)
    (hU : Bornology.IsBounded (U : Set E)) (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ E))
    (S : Finset (Fin k)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (U : Set E), |∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ| ≤ M := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine ⟨(max R 0) ^ S.card, pow_nonneg (le_max_right R 0) _, fun x hx ↦ ?_⟩
  have hle : ∀ j ∈ S, |⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ| ≤ max R 0 := fun j _ ↦
    (abs_real_inner_le_norm _ _).trans <| by
      rw [(stdOrthonormalBasis ℝ E).orthonormal.1 (σ j), one_mul]
      exact (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_left R 0)
  rw [Finset.abs_prod]
  clear hR hx U hU
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
    exact mul_le_mul (hle j (Finset.mem_insert_self j S))
      (ih fun k hk ↦ hle k (Finset.mem_insert_of_mem hk))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right R 0)

private theorem polyLift_memLp [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (k : ℕ) (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) (v : V) :
    MemLp (fun x ↦ (∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ) • v) 1 (μ.restrict U) := by
  obtain ⟨M, _, hM⟩ := polyProd_exists_bound_of_isBounded U hU k σ S
  have _ : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hU.measure_lt_top⟩
  have hφ : Continuous (fun x ↦ ∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ) :=
    continuous_finsetProd _ fun j _ ↦ (innerSL ℝ (stdOrthonormalBasis ℝ E (σ j))).continuous
  refine MemLp.of_bound (hφ.smul continuous_const).aestronglyMeasurable (M * ‖v‖)
    ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg v)

private def polyLiftCLM [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) (k : ℕ)
    (σ : Fin k → Fin (Module.finrank ℝ E)) (S : Finset (Fin k)) :
    V →L[ℝ] (E →₁[μ.restrict U] V) :=
  let φ : E → ℝ := fun x ↦ ∏ j ∈ S, ⟪stdOrthonormalBasis ℝ E (σ j), x⟫_ℝ
  let hbd := polyProd_exists_bound_of_isBounded U hU k σ S
  let M := Classical.choose hbd
  ({ toFun := fun v ↦ (polyLift_memLp (V := V) μ U hU k σ S v).toLp (fun x ↦ φ x • v)
     map_add' := fun v₁ v₂ ↦ Lp.ext <| by
       have h1 := (polyLift_memLp (V := V) μ U hU k σ S (v₁ + v₂)).coeFn_toLp
       have h3 := (polyLift_memLp (V := V) μ U hU k σ S v₁).coeFn_toLp
       have h4 := (polyLift_memLp (V := V) μ U hU k σ S v₂).coeFn_toLp
       have h2 := Lp.coeFn_add ((polyLift_memLp (V := V) μ U hU k σ S v₁).toLp (fun x ↦ φ x • v₁))
         ((polyLift_memLp (V := V) μ U hU k σ S v₂).toLp (fun x ↦ φ x • v₂))
       filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
       change (polyLift_memLp (V := V) μ U hU k σ S (v₁ + v₂)).toLp (fun x ↦ φ x • (v₁ + v₂)) x =
         (((polyLift_memLp (V := V) μ U hU k σ S v₁).toLp (fun x ↦ φ x • v₁)) +
           ((polyLift_memLp (V := V) μ U hU k σ S v₂).toLp (fun x ↦ φ x • v₂))) x
       rw [hx1, hx2, Pi.add_apply, hx3, hx4, smul_add]
     map_smul' := fun c v ↦ Lp.ext <| by
       have h1 := (polyLift_memLp (V := V) μ U hU k σ S (c • v)).coeFn_toLp
       have h3 := (polyLift_memLp (V := V) μ U hU k σ S v).coeFn_toLp
       have h2 := Lp.coeFn_smul c
         ((polyLift_memLp (V := V) μ U hU k σ S v).toLp (fun x ↦ φ x • v))
       filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
       change (polyLift_memLp (V := V) μ U hU k σ S (c • v)).toLp (fun x ↦ φ x • (c • v)) x =
         (c • ((polyLift_memLp (V := V) μ U hU k σ S v).toLp (fun x ↦ φ x • v))) x
       rw [hx1, hx2, Pi.smul_apply, hx3, smul_comm] } :
      V →ₗ[ℝ] (E →₁[μ.restrict U] V)).mkContinuous ((μ.restrict U).real Set.univ * M) fun v ↦ by
    have _ : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hU.measure_lt_top⟩
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
    have h0 : eLpNorm (fun x ↦ φ x • v) 1 (μ.restrict U) ≤
        (μ.restrict U) Set.univ * ENNReal.ofReal (M * ‖v‖) := by
      simpa only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one] using
        eLpNorm_le_of_ae_bound (p := 1)
          (polyLift_memLp (V := V) μ U hU k σ S v).aestronglyMeasurable
          ((ae_restrict_mem U.isOpen.measurableSet).mono fun x hx ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((Classical.choose_spec hbd).2 x hx) (norm_nonneg v))
    exact (ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top) h0).trans_eq <| by
      rw [ENNReal.toReal_mul, measureReal_def,
        ENNReal.toReal_ofReal (mul_nonneg (Classical.choose_spec hbd).1 (norm_nonneg v)), mul_assoc]

private theorem coeFn_finsetSum_ae_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] {s : Finset ι} {f : ι → Lp F 1 μ} {g : ι → α → F}
    (hfg : ∀ i ∈ s, (f i : α → F) =ᵐ[μ] g i) :
    (⇑(∑ i ∈ s, f i)) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum s f, (Finset.eventually_all s).mpr hfg] with x hx1 hx2
  rw [hx1]; exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi

/-- Averaged Taylor polynomial projection of order `l` as a continuous finite-rank linear
operator on `E →₁[μ.restrict U] V` for any bounded open set `U` containing `tsupport η`. -/
def taylorPolyProjCLM [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (U : TopologicalSpace.Opens E)
    (hU : Bornology.IsBounded (U : Set E)) (hηU : tsupport η ⊆ (U : Set E)) (l : ℕ) :
    (E →₁[μ.restrict U] V) →L[ℝ] (E →₁[μ.restrict U] V) :=
  ∑ k ∈ Finset.range (l + 1), ∑ σ : Fin k → Fin (Module.finrank ℝ E), ∑ S : Finset (Fin k),
    (polyLiftCLM μ U hU k σ S).comp (weightFunctionalCLM μ η hη hηc U hηU k σ S)

/-- `taylorPolyProjCLM` agrees almost everywhere on `U` with `taylorPolyProj`. -/
theorem taylorPolyProjCLM_ae [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (U : TopologicalSpace.Opens E)
    (hU : Bornology.IsBounded (U : Set E)) (hηU : tsupport η ⊆ (U : Set E)) (l : ℕ)
    (u : E →₁[μ.restrict U] V) :
    (taylorPolyProjCLM μ η hη hηc U hU hηU l u : E → V) =ᵐ[μ.restrict U]
      taylorPolyProj μ η l u := by
  unfold taylorPolyProjCLM; simp only [sum_apply]; rw [funext (taylorPolyProj_def μ η l u)]
  exact coeFn_finsetSum_ae_eq fun k _ ↦ coeFn_finsetSum_ae_eq fun σ _ ↦
    coeFn_finsetSum_ae_eq fun S _ ↦ (polyLift_memLp (V := V) μ U hU k σ S _).coeFn_toLp

/-- `taylorPolyProjCLM` is a compact linear operator whenever `V` is finite-dimensional. -/
theorem isCompactOperator_taylorPolyProjCLM [FiniteDimensional ℝ V]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (η : E → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (U : TopologicalSpace.Opens E)
    (hU : Bornology.IsBounded (U : Set E)) (hηU : tsupport η ⊆ (U : Set E)) (l : ℕ) :
    IsCompactOperator (taylorPolyProjCLM μ η hη hηc U hU hηU l :
      (E →₁[μ.restrict U] V) →L[ℝ] (E →₁[μ.restrict U] V)) := by
  change (taylorPolyProjCLM μ η hη hηc U hU hηU l) ∈ compactOperator (RingHom.id ℝ) _ _
  unfold taylorPolyProjCLM
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun σ _ ↦
    Submodule.sum_mem _ fun S _ ↦ LinearMap.HasFiniteRange.isCompactOperator ?_
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  have hle := LinearMap.range_comp_le_range
    (weightFunctionalCLM (V := V) μ η hη hηc U hηU k σ S : (E →₁[μ.restrict U] V) →ₗ[ℝ] V)
    (polyLiftCLM (V := V) μ U hU k σ S : V →ₗ[ℝ] (E →₁[μ.restrict U] V))
  have _ : Module.Finite ℝ (LinearMap.range (polyLiftCLM (V := V) μ U hU k σ S :
      V →ₗ[ℝ] (E →₁[μ.restrict U] V))) := Module.Finite.iff_fg.mpr <| by
    rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := ℝ) (M := V)).map _
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end AveragedTaylorProj

/-! ### Section 4: Smith Base Kernel and Smooth Integral Representation -/

section SmithKernel

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Smith kernel component indexed by a `(l + 1)`-tuple of coordinate directions `f`. -/
def smithBaseKernel (η : E → ℝ) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (x z : E) : ℝ :=
  ({x}ᶜ : Set E).indicator (fun w ↦
    ((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - w⟫_ℝ) *
      ∫ s in Set.Ioi (1 : ℝ), η (x + s • (w - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ)) z

/-- Definitional expansion of `smithBaseKernel`. -/
theorem smithBaseKernel_def (η : E → ℝ) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (x z : E) :
    smithBaseKernel η f x z = ({x}ᶜ : Set E).indicator (fun w ↦
      ((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - w⟫_ℝ) *
        ∫ s in Set.Ioi (1 : ℝ), η (x + s • (w - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ)) z := by
  unfold smithBaseKernel; rfl

/-- `smithBaseKernel` vanishes on the diagonal `z = x`. -/
@[simp] theorem smithBaseKernel_self (η : E → ℝ) {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (x : E) : smithBaseKernel η f x x = 0 := by
  simp [smithBaseKernel_def]

/-- Off-diagonal evaluation of `smithBaseKernel`. -/
theorem smithBaseKernel_ne (η : E → ℝ) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    {x z : E} (hzx : z ≠ x) :
    smithBaseKernel η f x z =
      ((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - z⟫_ℝ) *
        ∫ s in Set.Ioi (1 : ℝ), η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ) := by
  simp [smithBaseKernel_def, hzx]

omit [FiniteDimensional ℝ E] in
private theorem affine_comb_inv_step {x z : E} {s : ℝ} (hs : s ≠ 0) :
    (1 - (1 - s⁻¹)) • (x + s • (z - x)) + (1 - s⁻¹) • x = z := by
  rw [show 1 - (1 - s⁻¹) = s⁻¹ by ring, smul_add, smul_smul, inv_mul_cancel₀ hs, one_smul]; module

omit [FiniteDimensional ℝ E] in
private theorem affine_comb_swap (x y : E) (r : ℝ) :
    x + r • (y - x) = (1 - (1 - r)) • y + (1 - r) • x := by
  rw [sub_sub_cancel, smul_sub, sub_smul, one_smul]; module

/-- Any point `z` where `smithBaseKernel η f x z ≠ 0` lies strictly on the open segment
between some `y ∈ Function.support η` and `x`. -/
theorem smithBaseKernel_support_subset {η : E → ℝ} {l : ℕ}
    {f : Fin (l + 1) → Fin (Module.finrank ℝ E)} {x z : E} (hz : smithBaseKernel η f x z ≠ 0) :
    z ≠ x ∧ ∃ y ∈ Function.support η, ∃ t ∈ Set.Ioo (0 : ℝ) 1, z = (1 - t) • y + t • x := by
  by_cases hzx : z = x
  · exact absurd (by simp [hzx]) hz
  rw [smithBaseKernel_ne η f hzx] at hz
  refine ⟨hzx, ?_⟩
  have hint : ∫ s in Set.Ioi (1 : ℝ),
      η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ) ≠ 0 := fun h0 ↦ hz (by simp [h0])
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ Set.Ioi (1 : ℝ),
      η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ) ≠ 0 := by
    by_contra! hall; exact hint (setIntegral_eq_zero_of_forall_eq_zero hall)
  have hs0 : (0 : ℝ) < s := zero_lt_one.trans hs
  exact ⟨x + s • (z - x), fun h0 ↦ hne (by simp [h0]), 1 - s⁻¹,
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hs), sub_lt_self 1 (inv_pos.mpr hs0)⟩,
    (affine_comb_inv_step hs0.ne').symm⟩

/-- Topological support of `smithBaseKernel η f x` is contained in the convex join of
`tsupport η` and `{x}`. -/
theorem tsupport_smithBaseKernel_subset {η : E → ℝ} (hηc : HasCompactSupport η) {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (x : E) :
    tsupport (fun z ↦ smithBaseKernel η f x z) ⊆
      (fun p : E × ℝ ↦ (1 - p.2) • p.1 + p.2 • x) '' (tsupport η ×ˢ Set.Icc (0 : ℝ) 1) := by
  refine closure_minimal (fun z hz ↦ ?_)
    ((hηc.isCompact.prod isCompact_Icc).image (by fun_prop)).isClosed
  obtain ⟨_, y, hy, t, ht, rfl⟩ := smithBaseKernel_support_subset hz
  exact ⟨(y, t), ⟨subset_tsupport η hy, Set.Ioo_subset_Icc_self ht⟩, rfl⟩

/-- `smithBaseKernel η f x` has compact support whenever `η` has compact support. -/
theorem hasCompactSupport_smithBaseKernel {η : E → ℝ} (hηc : HasCompactSupport η) {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (x : E) :
    HasCompactSupport (fun z ↦ smithBaseKernel η f x z) :=
  ((hηc.isCompact.prod isCompact_Icc).image (by fun_prop)).of_isClosed_subset
    isClosed_closure (tsupport_smithBaseKernel_subset hηc f x)

private theorem integral_haar_affine_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {s : ℝ}
    (hs : 0 < s) (φ : E → F) :
    ∫ z, φ z ∂μ = (s ^ Module.finrank ℝ E)⁻¹ • ∫ y, φ (x + s⁻¹ • (y - x)) ∂μ := by
  have h1 : ∫ y, φ (x + s⁻¹ • (y - x)) ∂μ = ∫ w, φ (x + s⁻¹ • w) ∂μ := by
    simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun w ↦ φ (x + s⁻¹ • w)) (-x)
  have h2 : ∫ w, φ (x + s⁻¹ • w) ∂μ = s ^ Module.finrank ℝ E • ∫ w, φ (x + w) ∂μ :=
    Measure.integral_comp_inv_smul_of_nonneg μ (fun w ↦ φ (x + w)) hs.le
  rw [h1, h2, integral_add_left_eq_self φ x, inv_smul_smul₀ (pow_ne_zero _ hs.ne')]

private theorem integrable_haar_affine_inv {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {s : ℝ}
    (hs : 0 < s) (φ : E → F) :
    Integrable φ μ ↔ Integrable (fun y ↦ φ (x + s⁻¹ • (y - x))) μ := by
  constructor <;> intro h
  · simpa [sub_eq_add_neg] using
      ((h.comp_add_left x).comp_smul (inv_ne_zero hs.ne')).comp_add_right (-x)
  · have h1 : Integrable (fun w ↦ φ (x + s⁻¹ • w)) μ := by
      simpa [sub_eq_add_neg] using h.comp_add_right x
    have h2 : Integrable (fun w ↦ φ (x + w)) μ := by
      simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using h1.comp_smul hs.ne'
    simpa [add_neg_cancel_left] using h2.comp_add_left (-x)

private theorem integrable_prod_smithBaseKernel_integrand [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {G : E → V} (hG : ContinuousOn G U) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (hd : 1 ≤ Module.finrank ℝ E) :
    Integrable (Function.uncurry fun (z : E) (s : ℝ) ↦
      (((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - z⟫_ℝ) *
        (η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ))) • G z)
      (μ.prod (volume.restrict (Set.Ioi 1))) := by
  let b := stdOrthonormalBasis ℝ E; let d := Module.finrank ℝ E
  let K : Set E :=
    (fun p : E × ℝ ↦ (1 - p.2) • p.1 + p.2 • x) '' (tsupport η ×ˢ Set.Icc (0 : ℝ) 1)
  have hKU : K ⊆ U := by rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩; exact hstar y hy t ht
  obtain ⟨MG, hMG⟩ :=
    ((hηc.isCompact.prod isCompact_Icc).image (by fun_prop)).exists_bound_of_continuousOn
    (hG.mono hKU)
  let MG₀ := max MG 0
  have hMG₀ : ∀ z ∈ K, ‖G z‖ ≤ MG₀ := fun z hz ↦ (hMG z hz).trans (le_max_left MG 0)
  let G₀ : E → V := U.indicator G
  have hG₀_meas : AEStronglyMeasurable G₀ μ :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr
      (hG.aestronglyMeasurable hU.measurableSet)
  let H : E → ℝ → V := fun z s ↦ (((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ) *
    (η (x + s • (z - x)) * s ^ (d - 1 : ℕ))) • G z
  let H₀ : E → ℝ → V := fun z s ↦ (((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ) *
    (η (x + s • (z - x)) * s ^ (d - 1 : ℕ))) • G₀ z
  have hmemK (z : E) {s : ℝ} (hs : 1 < s) (hηz : η (x + s • (z - x)) ≠ 0) : z ∈ K :=
    ⟨(x + s • (z - x), 1 - s⁻¹), ⟨subset_tsupport η hηz, Set.Ioo_subset_Icc_self
      ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hs), sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hs))⟩⟩,
      affine_comb_inv_step (zero_lt_one.trans hs).ne'⟩
  have hH_ae : Function.uncurry H =ᵐ[μ.prod (volume.restrict (Set.Ioi 1))] Function.uncurry H₀ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)]
      with ⟨z, s⟩ hs
    dsimp only [Function.uncurry, H, H₀]
    by_cases hηz : η (x + s • (z - x)) = 0
    · simp [hηz]
    · simp [G₀, Set.indicator_of_mem (hKU (hmemK z hs hηz))]
  let φ_y : E → ℝ := fun y ↦ |(l.factorial : ℝ)⁻¹ * (∏ j : Fin (l + 1), ⟪b (f j), x - y⟫_ℝ) * η y|
  have hφy_int : Integrable φ_y μ := by
    have hcont : Continuous φ_y := Continuous.abs ((Continuous.mul continuous_const
      (continuous_finsetProd _ fun j _ ↦ (innerSL ℝ (b (f j))).continuous.comp
        (continuous_const.sub continuous_id))).mul hη.continuous)
    have hcs : HasCompactSupport φ_y := hηc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ by
        by_contra hyn; exact hy (by simp [φ_y,
          image_eq_zero_of_notMem_tsupport hyn])) isClosed_closure)
    exact hcont.integrable_of_hasCompactSupport hcs
  let C₀ := MG₀ * ∫ y, φ_y y ∂μ
  have hcoeff : Continuous fun p : E × ℝ ↦
      ((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪b (f j), x - p.1⟫_ℝ) *
        (η (x + p.2 • (p.1 - x)) * p.2 ^ (d - 1 : ℕ)) :=
    (continuous_const.mul (continuous_finsetProd _ fun j _ ↦
      (innerSL ℝ (b (f j))).continuous.comp (continuous_const.sub continuous_fst))).mul
      ((hη.continuous.comp (continuous_const.add
        (continuous_snd.smul (continuous_fst.sub continuous_const)))).mul (continuous_snd.pow (d -
          1)))
  have hH₀_meas : AEStronglyMeasurable (Function.uncurry H₀) (μ.prod (volume.restrict (Set.Ioi 1)))
    :=
    hcoeff.aestronglyMeasurable.smul hG₀_meas.comp_fst
  have hpt_bound (z : E) {s : ℝ} (hs : 1 < s) :
      ‖H₀ z s‖ ≤ (MG₀ * ((s⁻¹) ^ (l + 1) * s ^ (d - 1))) * φ_y (x + s • (z - x)) := by
    have hs0 : 0 < s := zero_lt_one.trans hs
    dsimp only [H₀]
    by_cases hηz : η (x + s • (z - x)) = 0
    · simp [hηz, φ_y]
    · have hzK : z ∈ K := hmemK z hs hηz
      have hGx : ‖G₀ z‖ ≤ MG₀ := by simpa [G₀, Set.indicator_of_mem (hKU hzK)] using hMG₀ z hzK
      have hxz : x - z = s⁻¹ • (x - (x + s • (z - x))) := by
        rw [sub_add_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, neg_sub]
      have hprod : |∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ| =
          (s⁻¹) ^ (l + 1) * |∏ j : Fin (l + 1), ⟪b (f j), x - (x + s • (z - x))⟫_ℝ| := by
        have h1 : (∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ) =
            (s⁻¹) ^ (l + 1) * ∏ j : Fin (l + 1), ⟪b (f j), x - (x + s • (z - x))⟫_ℝ := by
          conv_lhs => rw [hxz]
          simp_rw [real_inner_smul_right, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_fin]
        rw [h1, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs0.le) _)]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hs0.le _)]
      have hfac : |((l.factorial : ℝ)⁻¹)| * |∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ| *
          (|η (x + s • (z - x))| * s ^ (d - 1)) =
          ((s⁻¹) ^ (l + 1) * s ^ (d - 1)) * φ_y (x + s • (z - x)) := by
        simp only [φ_y, abs_mul, abs_inv, Nat.abs_cast]; rw [hprod]; ring
      rw [hfac]
      calc ((s⁻¹) ^ (l + 1) * s ^ (d - 1)) * φ_y (x + s • (z - x)) * ‖G₀ z‖
          ≤ ((s⁻¹) ^ (l + 1) * s ^ (d - 1)) * φ_y (x + s • (z - x)) * MG₀ :=
            mul_le_mul_of_nonneg_left hGx (mul_nonneg (mul_nonneg
              (pow_nonneg (inv_nonneg.mpr hs0.le) _) (pow_nonneg hs0.le _)) (abs_nonneg _))
        _ = (MG₀ * ((s⁻¹) ^ (l + 1) * s ^ (d - 1))) * φ_y (x + s • (z - x)) := by ring
  have hφ_shift_int {s : ℝ} (hs : 1 < s) : Integrable (fun z ↦ φ_y (x + s • (z - x))) μ := by
    simpa [inv_inv] using
      (integrable_haar_affine_inv μ x (inv_pos.mpr (zero_lt_one.trans hs)) φ_y).mp hφy_int
  have hslice_int : ∀ᵐ s ∂(volume.restrict (Set.Ioi 1)), Integrable (fun z ↦ H₀ z s) μ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
      Integrable.mono' ((hφ_shift_int hs).const_mul (MG₀ * ((s⁻¹) ^ (l + 1) * s ^ (d - 1))))
        ((hcoeff.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.smul hG₀_meas)
        (.of_forall fun z ↦ hpt_bound z hs)
  have hnorm_int : Integrable (fun s ↦ ∫ z, ‖H₀ z s‖ ∂μ) (volume.restrict (Set.Ioi 1)) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -(l + 2 : ℝ) < -1) zero_lt_one).const_mul C₀)
      hH₀_meas.prod_swap.norm.integral_prod_right'
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hle1 := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((hφ_shift_int hs).const_mul (MG₀ * ((s⁻¹) ^ (l +
        1) * s ^ (d - 1)))) (.of_forall fun z ↦ hpt_bound z hs)
    have hshift : ∫ z, φ_y (x + s • (z - x)) ∂μ = (s ^ d)⁻¹ * ∫ y, φ_y y ∂μ := by
      have h := integral_haar_affine_inv μ x hs0 (fun z ↦ φ_y (x + s • (z - x)))
      have hid (y : E) : φ_y (x + s • (x + s⁻¹ • (y - x) - x)) = φ_y y := by
        rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]
      simp_rw [hid, smul_eq_mul] at h; exact h
    have hpow : (s⁻¹) ^ (l + 1) * s ^ (d - 1) * (s ^ d)⁻¹ = s ^ (-(l + 2 : ℝ)) := by
      have hrpow_eq : s ^ (-(l + 2 : ℝ)) = (s ^ (l + 2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hs0.le, ← Real.rpow_natCast s (l + 2)]; norm_cast
      have hsd : s ^ d = s ^ (d - 1) * s := by
        conv_lhs => rw [show d = d - 1 + 1 from (Nat.sub_add_cancel hd).symm, pow_succ]
      rw [hrpow_eq, hsd, inv_pow]; field_simp [hs0.ne']; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine hle1.trans_eq ?_; rw [integral_const_mul, hshift]
    calc MG₀ * ((s⁻¹) ^ (l + 1) * s ^ (d - 1)) * ((s ^ d)⁻¹ * ∫ y, φ_y y ∂μ)
        = C₀ * ((s⁻¹) ^ (l + 1) * s ^ (d - 1) * (s ^ d)⁻¹) := by simp only [C₀]; ring
      _ = C₀ * s ^ (-(l + 2 : ℝ)) := by rw [hpow]
  exact ((integrable_prod_iff' hH₀_meas).mpr ⟨hslice_int, hnorm_int⟩).congr hH_ae.symm

private theorem smithBaseKernel_smul_ae_eq_integral [CompleteSpace V] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] (η : E → ℝ) {l : ℕ}
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) (x : E) (G : E → V) :
    (fun z ↦ smithBaseKernel η f x z • G z) =ᵐ[μ] fun z ↦ ∫ s in Set.Ioi (1 : ℝ),
      (((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - z⟫_ℝ) *
        (η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ))) • G z := by
  classical
  refine (by rw [ae_iff]; simp [measure_singleton x] : ∀ᵐ z ∂μ, z ≠ x).mono fun z hz ↦ ?_
  dsimp only
  rw [smithBaseKernel_ne η f hz, mul_smul, ← integral_smul_const, ← integral_smul]
  exact integral_congr_ae (.of_forall fun s ↦ by dsimp only; rw [smul_smul, mul_assoc])

/-- For `G` continuous on `U` star-shaped with respect to `tsupport η`,
`z ↦ smithBaseKernel η f x z • G z` is integrable over `E` with respect to `μ`. -/
theorem integrable_smithBaseKernel_smul [CompleteSpace V] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {G : E → V} (hG : ContinuousOn G U) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
    Integrable (fun z ↦ smithBaseKernel η f x z • G z) μ := by
  classical
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd; simp [Subsingleton.elim _ x]
  · have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    have _ : Nontrivial E := Module.finrank_pos_iff.mp hd_pos
    exact ((integrable_prod_smithBaseKernel_integrand (μ := μ) hU hη hηc hstar hG f
      hd_pos).integral_prod_left).congr (smithBaseKernel_smul_ae_eq_integral μ η f x G).symm

private theorem smithBaseKernel_ae_integral [CompleteSpace V] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {G : E → V} (hG : ContinuousOn G U) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∫ z, smithBaseKernel η f x z • G z ∂μ = ∫ s in Set.Ioi (1 : ℝ), ∫ z,
      (((l.factorial : ℝ)⁻¹ * ∏ j : Fin (l + 1), ⟪stdOrthonormalBasis ℝ E (f j), x - z⟫_ℝ) *
        (η (x + s • (z - x)) * s ^ (Module.finrank ℝ E - 1 : ℕ))) • G z ∂μ := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd
  rw [integral_congr_ae (smithBaseKernel_smul_ae_eq_integral μ η f x G)]
  exact integral_integral_swap (integrable_prod_smithBaseKernel_integrand (μ :=
    μ) hU hη hηc hstar hG f hd)

private def smithRemKernel (η : E → ℝ) {l : ℕ} (f : Fin (l + 1) → Fin (Module.finrank ℝ E))
    (u : E → V) (x y : E) (r : ℝ) : V :=
  η y • ((l.factorial : ℝ)⁻¹ • (r ^ l • ((∏ j : Fin (l + 1),
    ⟪stdOrthonormalBasis ℝ E (f j), x - y⟫_ℝ) • iterCoordDerivList (List.ofFn f) u (x +
      r • (y - x)))))

private theorem integrable_smithRemKernel [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ} {u : E → V}
    (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
    Integrable (Function.uncurry (smithRemKernel η f u x))
      (μ.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  have hK_cont : ContinuousOn (Function.uncurry (smithRemKernel η f u x))
      (tsupport η ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine ContinuousOn.smul (hη.continuous.comp continuous_fst).continuousOn
      (continuousOn_const.smul (ContinuousOn.smul (continuous_snd.pow l).continuousOn
        (ContinuousOn.smul (continuous_finsetProd _ fun j _ ↦
          (innerSL ℝ (stdOrthonormalBasis ℝ E (f j))).continuous.comp
            (continuous_const.sub continuous_fst)).continuousOn ?_)))
    refine (continuousOn_iterCoordDerivList_ofFn hU f hu).comp (by fun_prop) fun p hp ↦ ?_
    rw [affine_comb_swap]; exact hstar p.1 hp.1 (1 -
      p.2) ⟨sub_nonneg.mpr hp.2.2, sub_le_self 1 hp.2.1⟩
  have hK_Ioo := ((hK_cont.integrableOn_compact (μ := μ.prod volume)
    (hηc.isCompact.prod isCompact_Icc)).mono_set (Set.prod_mono_right Set.Ioo_subset_Icc_self))
  have hK_compl : IntegrableOn (Function.uncurry (smithRemKernel η f u x))
      ((tsupport η)ᶜ ×ˢ Set.Ioo (0 : ℝ) 1) (μ.prod volume) :=
    (integrableOn_zero (μ := μ.prod volume) (s := (tsupport η)ᶜ ×ˢ Set.Ioo (0 : ℝ) 1)).congr_fun
      (fun p hp ↦ by
        simp only [Set.mem_prod, Set.mem_compl_iff] at hp
        dsimp only [Function.uncurry, smithRemKernel]
        rw [image_eq_zero_of_notMem_tsupport hp.1, zero_smul])
      ((isClosed_tsupport η).isOpen_compl.measurableSet.prod measurableSet_Ioo)
  have hunion : (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 : Set (E × ℝ)) =
      (tsupport η ×ˢ Set.Ioo (0 : ℝ) 1) ∪ ((tsupport η)ᶜ ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext ⟨y, r⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_compl_iff,
      true_and]; tauto
  have hK_univ := hunion ▸ hK_Ioo.union hK_compl
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hK_univ

private theorem taylorRemainder_eq_sum_smithRemKernel {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    {l : ℕ} {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) (y : E) :
    η y • ((l.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ l •
        iteratedFDeriv ℝ (l + 1) u (y + t • (x - y)) (fun _ ↦ x - y)) =
      ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
        ∫ r in Set.Ioo (0 : ℝ) 1, smithRemKernel η f u x y r ∂volume := by
  by_cases hy : y ∈ tsupport η
  · have hcomp_sub : ∫ t in (0 : ℝ)..1, (1 - t) ^ l •
        iteratedFDeriv ℝ (l + 1) u (y + t • (x - y)) (fun _ ↦ x - y) =
        ∫ r in Set.Ioo (0 : ℝ) 1, r ^ l •
          iteratedFDeriv ℝ (l + 1) u (x + r • (y - x)) (fun _ ↦ x - y) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ l •
        iteratedFDeriv ℝ (l + 1) u (y + (1 - r) • (x - y)) (fun _ ↦ x - y)) (1 : ℝ) (a := 0) (b :=
          1)
      simp only [sub_zero, sub_self] at h1
      have h2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ l •
            iteratedFDeriv ℝ (l + 1) u (y + t • (x - y)) (fun _ ↦ x - y) =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ l •
            iteratedFDeriv ℝ (l + 1) u (y + (1 - (1 - t)) • (x - y)) (fun _ ↦ x - y) :=
        intervalIntegral.integral_congr fun (t : ℝ) _ ↦ by rw [sub_sub_cancel]
      rw [h2, h1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
        rw [show y + (1 - r) • (x - y) = x + r • (y - x) by rw [sub_smul, one_smul]; module]
    have h_int_r (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
        Integrable (fun r ↦ smithRemKernel η f u x y r) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Set.Ioo_subset_Icc_self
      refine continuousOn_const.smul (continuousOn_const.smul
        (ContinuousOn.smul (continuous_id.pow l).continuousOn
          (ContinuousOn.smul continuousOn_const ?_)))
      refine (continuousOn_iterCoordDerivList_ofFn hU f hu).comp (by fun_prop) fun r hr ↦ ?_
      rw [affine_comb_swap]; exact hstar y hy (1 - r) ⟨sub_nonneg.mpr hr.2, sub_le_self 1 hr.1⟩
    rw [hcomp_sub, ← integral_smul, ← integral_smul, ← integral_finsetSum _ fun f _ ↦ h_int_r f]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hxrU : x + r • (y - x) ∈ U := by
      rw [affine_comb_swap]; exact hstar y hy (1 -
        r) ⟨sub_nonneg.mpr hr.2.le, sub_le_self 1 hr.1.le⟩
    rw [multilinear_apply_eq_sum_orthonormalBasis]; simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    dsimp only [smithRemKernel]; rw [iterCoordDerivList_ofFn_eq_iteratedFDeriv f hU hu hxrU]
  · simp [smithRemKernel, image_eq_zero_of_notMem_tsupport hy]

private theorem integral_smithRemKernel_eq_smithBaseKernel [CompleteSpace V] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ} {u : E → V}
    (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    (hd_pos : 1 ≤ Module.finrank ℝ E) (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
    ∫ y, ∫ r in Set.Ioo (0 : ℝ) 1, smithRemKernel η f u x y r ∂volume ∂μ =
      ∫ z, smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z ∂μ := by
  let b := stdOrthonormalBasis ℝ E; let d := Module.finrank ℝ E
  let Gf := iterCoordDerivList (List.ofFn f) u
  have hGf_cont : ContinuousOn Gf U := continuousOn_iterCoordDerivList_ofFn hU f hu
  rw [integral_integral_swap (integrable_smithRemKernel hU hη hηc hu hstar f)]
  have hr_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∫ y, smithRemKernel η f u x y r ∂μ =
      ∫ z, (((r⁻¹) ^ (d + 1) * (l.factorial : ℝ)⁻¹ *
        ∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ) * η (x + r⁻¹ • (z - x))) • Gf z ∂μ := by
    intro r hr; have hr0 : 0 < r := hr.1
    let φ : E → V := fun z ↦ smithRemKernel η f u x (x + r⁻¹ • (z - x)) r
    have hφ_eq (y : E) : φ (x + r • (y - x)) = smithRemKernel η f u x y r := by
      dsimp only [φ]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
        add_sub_cancel]
    have hhaar := integral_haar_affine_inv μ x (inv_pos.mpr hr0) φ; simp only [inv_inv] at hhaar
    have hy_eq : ∫ y, smithRemKernel η f u x y r ∂μ = (r ^ d)⁻¹ • ∫ z, φ z ∂μ := by
      simp_rw [← hφ_eq]; rw [hhaar, inv_pow, inv_inv, inv_smul_smul₀ (pow_ne_zero _ hr0.ne')]
    rw [hy_eq, ← integral_smul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [φ, smithRemKernel]
    have h1 : x + r • (x + r⁻¹ • (z - x) - x) = z := by
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
    have h3 : (∏ j : Fin (l + 1), ⟪b (f j), x - (x + r⁻¹ • (z - x))⟫_ℝ) =
        (r⁻¹) ^ (l + 1) * ∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ := by
      rw [show x - (x + r⁻¹ • (z - x)) =
        r⁻¹ • (x - z) by rw [sub_add_cancel_left, ← smul_neg, neg_sub]]
      simp_rw [real_inner_smul_right, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [h1, h3, smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
    have hpow_r : (r ^ d)⁻¹ * r ^ l * (r⁻¹) ^ (l + 1) = (r⁻¹) ^ (d + 1) := by
      rw [inv_pow, pow_succ, pow_succ, ← inv_pow]; field_simp [hr0.ne']
    calc (r ^ d)⁻¹ * η (x + r⁻¹ • (z - x)) * (l.factorial : ℝ)⁻¹ * r ^ l *
          ((r⁻¹) ^ (l + 1) * ∏ j, ⟪b (f j), x - z⟫_ℝ)
        = ((r ^ d)⁻¹ * r ^ l * (r⁻¹) ^ (l + 1)) * (l.factorial : ℝ)⁻¹ *
            (∏ j, ⟪b (f j), x - z⟫_ℝ) * η (x + r⁻¹ • (z - x)) := by ring
      _ = ((r⁻¹) ^ (d + 1) * (l.factorial : ℝ)⁻¹ * ∏ j, ⟪b (f j), x - z⟫_ℝ) *
            η (x + r⁻¹ • (z - x)) := by rw [hpow_r]
  rw [setIntegral_congr_fun measurableSet_Ioo hr_eq]
  have himg : (fun s : ℝ ↦ s⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext r; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩,
      fun ⟨h0, h1⟩ ↦ ⟨r⁻¹, (one_lt_inv₀ h0).mpr h1, inv_inv r⟩⟩
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (1 : ℝ)) (f := fun s : ℝ ↦ s⁻¹) (f' := fun s : ℝ ↦ -(s ^ 2)⁻¹)
    measurableSet_Ioi (fun s hs ↦ (hasDerivAt_inv (zero_lt_one.trans hs).ne').hasDerivWithinAt)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun r ↦ ∫ z, (((r⁻¹) ^ (d + 1) * (l.factorial : ℝ)⁻¹ *
      ∏ j : Fin (l + 1), ⟪b (f j), x - z⟫_ℝ) * η (x + r⁻¹ • (z - x))) • Gf z ∂μ)
  rw [← himg, hsub, smithBaseKernel_ae_integral hU hη hηc hstar hGf_cont f hd_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s)), ← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only; rw [inv_inv, smul_smul]; congr 1
  have hpow_s : (s ^ 2)⁻¹ * s ^ (d + 1) = s ^ (d - 1) := by
    have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd_pos).symm
    conv_lhs => rw [hd_eq, pow_succ, pow_succ]
    field_simp [hs0.ne']; ring
  calc (s ^ 2)⁻¹ * (s ^ (d + 1) * (l.factorial : ℝ)⁻¹ * (∏ j, ⟪b (f j), x - z⟫_ℝ) *
        η (x + s • (z - x)))
      = ((s ^ 2)⁻¹ * s ^ (d + 1)) * (l.factorial : ℝ)⁻¹ * (∏ j, ⟪b (f j), x - z⟫_ℝ) *
          η (x + s • (z - x)) := by ring
    _ = (l.factorial : ℝ)⁻¹ * (∏ j, ⟪b (f j), x - z⟫_ℝ) *
          (η (x + s • (z - x)) * s ^ (d - 1)) := by rw [hpow_s]; ring

/-- **Smith integral representation formula** on an open set `U` star-shaped with respect to
`tsupport η` around `x`. -/
theorem eq_taylorPolyProj_add_sum_integral_smithBaseKernel [CompleteSpace V] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη1 : ∫ y, η y ∂μ = 1)
    (hηU : tsupport η ⊆ U) {l : ℕ} {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) :
    u x = taylorPolyProj μ η l u x + ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
      ∫ z, smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let poly (y : E) : V :=
    ∑ k ∈ Finset.range (l + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u y (fun _ ↦ x - y)
  let rem (y : E) : V := (l.factorial : ℝ)⁻¹ •
    ∫ t in (0 : ℝ)..1, (1 - t) ^ l • iteratedFDeriv ℝ (l + 1) u (y + t • (x - y)) (fun _ ↦ x - y)
  have htay (y : E) (hy : y ∈ tsupport η) : u x = poly y + rem y := by
    have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (l + 1) u (y + t • (x - y)) := fun t ht ↦ by
      rw [show y + t • (x - y) = (1 - t) • y + t • x by rw [smul_sub, sub_smul, one_smul]; module]
      exact hu.contDiffAt (hU.mem_nhds (hstar y hy t ht))
    simpa [poly, rem] using map_add_eq_sum_add_integral_iteratedFDeriv hf
  have hpoly_int : Integrable (fun y ↦ η y • poly y) μ := by
    refine integrable_smul_of_continuousOn_of_tsupport_subset hU hη.continuous hηc hηU
      (continuousOn_finsetSum _ fun k hk ↦ ?_)
    have hk_le : (k : ℕ∞ω) ≤ l + 1 := by
      exact_mod_cast Nat.le_succ_of_le (Nat.le_of_lt_succ (Finset.mem_range.1 hk))
    have huk := hu.of_le hk_le
    refine continuousOn_const.smul ((continuousOn_finsetSum Finset.univ fun σ _ ↦
      ContinuousOn.smul (Continuous.continuousOn (continuous_finsetProd Finset.univ fun j _ ↦
        (by fun_prop : Continuous fun y : E ↦ ⟪b (σ j), x - y⟫_ℝ)))
      (continuousOn_iterCoordDerivList_ofFn hU σ huk)).congr fun y hy ↦ ?_)
    dsimp only; rw [multilinear_apply_eq_sum_orthonormalBasis]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    exact congrArg ((∏ i, ⟪b (σ i), x - y⟫_ℝ) • ·)
      (iterCoordDerivList_ofFn_eq_iteratedFDeriv σ hU huk hy).symm
  have hpoly_proj : ∫ y, η y • poly y ∂μ = taylorPolyProj μ η l u x :=
    (taylorPolyProj_eq_averagedTaylor hU hη hηc hηU hu x).symm
  rw [show u x = ∫ y, η y • u x ∂μ by rw [integral_smul_const, hη1, one_smul]]
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hrem0 (y : E) : rem y = 0 := by
      have hz (t : ℝ) : iteratedFDeriv ℝ (l + 1) u (y + t • (x - y)) (fun _ ↦ x - y) = 0 :=
        ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (l + 1)) (Subsingleton.elim _ _)
      simp [rem, hz]
    have hsum0 : (∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
        ∫ z, smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z ∂μ) = 0 := by
      have : IsEmpty (Fin (l + 1) → Fin (Module.finrank ℝ E)) := ⟨fun f ↦ Fin.elim0 (hd ▸ f 0)⟩
      exact Fintype.sum_empty _
    rw [hsum0, add_zero, ← hpoly_proj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport η
    · rw [htay y hy, hrem0 y, add_zero]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    have hKf_int_y (f : Fin (l + 1) → Fin (Module.finrank ℝ E)) :
        Integrable (fun y ↦ ∫ r in Set.Ioo (0 : ℝ) 1, smithRemKernel η f u x y r ∂volume) μ :=
      (integrable_smithRemKernel hU hη hηc hu hstar f).integral_prod_left
    have hint_rem := integrable_finsetSum (Finset.univ : Finset (Fin (l + 1) →
      Fin (Module.finrank ℝ E))) fun f _ ↦ hKf_int_y f
    have hpt_sum (y : E) : η y • u x = η y • poly y + ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
        ∫ r in Set.Ioo (0 : ℝ) 1, smithRemKernel η f u x y r ∂volume := by
      rw [← taylorRemainder_eq_sum_smithRemKernel hU hu hstar y]
      by_cases hy : y ∈ tsupport η
      · rw [htay y hy, smul_add]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    simp_rw [hpt_sum]
    rw [integral_add hpoly_int hint_rem, integral_finsetSum _ fun f _ ↦ hKf_int_y f, hpoly_proj]
    exact congrArg _ (Finset.sum_congr rfl fun f _ ↦
      integral_smithRemKernel_eq_smithBaseKernel hU hη hηc hu hstar hd_pos f)

/-- Set-integral version of `eq_taylorPolyProj_add_sum_integral_smithBaseKernel` over `U`. -/
theorem eq_taylorPolyProj_add_sum_setIntegral_smithBaseKernel [CompleteSpace V] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη1 : ∫ y, η y ∂μ = 1)
    (hηU : tsupport η ⊆ U) {l : ℕ} {u : E → V} (hu : ContDiffOn ℝ (l + 1) u U) {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) :
    u x = taylorPolyProj μ η l u x + ∑ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
      ∫ z in U, smithBaseKernel η f x z • iterCoordDerivList (List.ofFn f) u z ∂μ := by
  rw [eq_taylorPolyProj_add_sum_integral_smithBaseKernel hU hη hηc hη1 hηU hu hstar]
  refine congrArg _ (Finset.sum_congr rfl fun f _ ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzU ↦ ?_).symm)
  have hz_supp : z ∉ tsupport (fun w ↦ smithBaseKernel η f x w) := fun hm ↦ by
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := tsupport_smithBaseKernel_subset hηc f x hm
    exact hzU (hstar y hy t ht)
  simp [image_eq_zero_of_notMem_tsupport hz_supp]

end SmithKernel

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Any smooth compactly supported mollifier `η` with `∫ η ∂μ = 1` reproduces constants under
`taylorPolyProj μ η l`. -/
theorem taylorPolyProj_const [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∫ y, η y ∂μ = 1) (l : ℕ) (c : V) (x : E) : taylorPolyProj μ η l (fun _ ↦ c) x = c := by
  rw [taylorPolyProj_eq_averagedTaylor isOpen_univ hη hηc (Set.subset_univ _) contDiffOn_const x]
  have hsum (y : E) : ∑ k ∈ Finset.range (l + 1),
      (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun _ : E ↦ c) y (fun _ ↦ x - y) = c := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [iteratedFDeriv_const_of_ne hk]
    · simp
  simp_rw [hsum, integral_smul_const, hη1, one_smul]

/-- The ball mollifier `ballMollifier μ x₀ hr₀` reproduces constant functions under
`taylorPolyProj`. -/
theorem taylorPolyProj_ballMollifier_const [CompleteSpace V] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (l : ℕ) (c : V)
    (x : E) : taylorPolyProj μ (ballMollifier μ x₀ hr₀) l (fun _ ↦ c) x = c :=
  taylorPolyProj_const (ballMollifier_contDiff μ x₀ hr₀)
    (ballMollifier_hasCompactSupport μ x₀ hr₀) (ballMollifier_integral_eq_one μ x₀ hr₀) l c x

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` and `Metric.ball 0 1`: the
averaged Taylor projection operator is compact and fixes constant `L¹` functions. -/
private theorem taylorPolyProjCLM_unitBall2D_witness (l : ℕ) (c : ℝ) :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let η := ballMollifier (volume : Measure E) 0 one_pos
    let T := taylorPolyProjCLM (V := ℝ) volume η (ballMollifier_contDiff volume 0 one_pos)
      (ballMollifier_hasCompactSupport volume 0 one_pos) Ω Metric.isBounded_ball
      (ballMollifier_tsupport_subset_ball volume 0 one_pos) l
    IsCompactOperator T ∧ ∀ hc : MemLp (fun _ : E ↦ c) 1 (volume.restrict Ω),
      (T (hc.toLp fun _ ↦ c) : E → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ c := by
  intro E Ω η T
  have hη : ContDiff ℝ ∞ η := ballMollifier_contDiff volume 0 one_pos
  have hηc : HasCompactSupport η := ballMollifier_hasCompactSupport volume 0 one_pos
  have hηsub : tsupport η ⊆ (Ω : Set E) := ballMollifier_tsupport_subset_ball volume 0 one_pos
  refine ⟨isCompactOperator_taylorPolyProjCLM volume η hη hηc Ω Metric.isBounded_ball hηsub l,
    fun hc ↦ ?_⟩
  filter_upwards [taylorPolyProjCLM_ae volume η hη hηc Ω Metric.isBounded_ball hηsub l
    (hc.toLp fun _ ↦ c)] with x hx
  rw [hx]
  have hcongr : taylorPolyProj volume η l (hc.toLp fun _ ↦ c) x =
    taylorPolyProj volume η l (fun _ ↦ c) x := by
    rw [taylorPolyProj_def, taylorPolyProj_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun S _ ↦ congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_imp_of_ae_restrict hc.coeFn_toLp] with y hy
    by_cases hyΩ : y ∈ (Ω : Set E)
    · simp [hy hyΩ]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦
        hyΩ (hηsub (taylorPolyWeight_tsupport_subset η k σ S hm))]
  rw [hcongr, taylorPolyProj_ballMollifier_const]

end Witnesses

end PaperLib.OperatorBV

end
