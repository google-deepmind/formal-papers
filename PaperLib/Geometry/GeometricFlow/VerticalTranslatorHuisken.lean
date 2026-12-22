/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
public import PaperLib.Geometry.TranslatingSoliton.Entropy

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Huisken Monotonicity for Two-Dimensional Vertical Graphical Translators

This module proves Huisken's pointwise divergence identity and global Gaussian monotonicity
formula for entire two-dimensional vertical graphical translating solitons of quadratic growth,
together with Gaussian `F`-functional integral and translation identities, under standard Lean
axioms.

## Main results

* `PaperLib.GeometricFlow.integrable_exp_mul_graphAreaElement_of_linearGrad`: Gaussian
  weighted area integrability for entire 2D graphs of linear gradient growth.
* `PaperLib.GeometricFlow.hypersurfaceGaussianF_range_graphImmersion_eq_ofReal_integral`:
  real Lebesgue integral formula for the Gaussian `F`-functional of a 2D entire graph.
* `PaperLib.GeometricFlow.hypersurfaceGaussianF_translate`: spatial translation identity for the
  Gaussian `F`-functional `TranslatingSoliton.hypersurfaceGaussianF`.
* `PaperLib.GeometricFlow.huisken_divergence_identity_verticalTranslator`: pointwise Huisken
  monotonicity divergence identity for 2D vertical graphical translators.
* `PaperLib.GeometricFlow.huiskenMonotone_verticalTranslator_of_growth`: Huisken monotonicity
  for entire 2D vertical translators with linear gradient and quadratic height bounds.

## References

* G. Huisken, *Asymptotic behavior for singularities of the mean curvature flow*, J. Differential
  Geom. **31** (1990), no. 1, 285–299.
* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GeometricFlow

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Module Set TauCeti Topology
  TranslatingSoliton
open scoped ContDiff ENNReal Gradient Matrix NNReal Nat Real RealInnerProductSpace

section HelpersAndIntegrability

private noncomputable def e3 : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single (Fin.last 2) (1 : ℝ)

private noncomputable def graphBaseInclusion2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 2, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

private lemma graphBaseInclusion2_castSucc (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    graphBaseInclusion2 v i.castSucc = v i := by fin_cases i <;> simp [graphBaseInclusion2]

private lemma graphBaseInclusion2_last (v : EuclideanSpace ℝ (Fin 2)) :
    graphBaseInclusion2 v (Fin.last 2) = 0 := by simp [graphBaseInclusion2]

private lemma graphImmersion_eq_base_add_last (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    graphImmersion b x = graphBaseInclusion2 x + b x • e3 := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, graphImmersion_last,
      graphBaseInclusion2_last, zero_add, e3, PiLp.single_apply, ↓reduceIte, mul_one]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, graphImmersion_castSucc,
      graphBaseInclusion2_castSucc, e3, PiLp.single_apply, Fin.castSucc_ne_last i, ↓reduceIte,
      mul_zero, add_zero]

private lemma continuous_graphImmersion_of_continuous {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : Continuous b) : Continuous (graphImmersion b) := by
  rw [funext (graphImmersion_eq_base_add_last b)]
  exact graphBaseInclusion2.continuous.add (hb.smul continuous_const)

private lemma differentiableAt_graphImmersion_of_differentiableAt
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hb : DifferentiableAt ℝ b x) : DifferentiableAt ℝ (graphImmersion b) x := by
  rw [funext (graphImmersion_eq_base_add_last b)]
  exact graphBaseInclusion2.differentiableAt.add (hb.smul_const e3)

private noncomputable def euclideanFin2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := Complex.ext rfl rfl
  map_add' _ _ := Complex.ext rfl rfl
  map_smul' _ _ := Complex.ext (by simp) (by simp)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [sq]

private lemma add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hm : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith [pow_nonneg ha k, pow_nonneg hb k]
  calc (a + b) ^ k ≤ (2 * max a b) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [le_max_left a b, le_max_right a b]) k
    _ = (2 : ℝ) ^ k * (max a b) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by gcongr

private lemma continuous_gradient_of_contDiff {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : ContDiff ℝ ∞ b) : Continuous (∇ b) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
    ((hb.of_le (by simp)).continuous_fderiv one_ne_zero)

private lemma continuous_graphAreaElement {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : Continuous (∇ b)) : Continuous (graphAreaElement b) := by
  rw [show graphAreaElement b = fun y ↦ √(1 + ‖∇ b y‖ ^ 2) from funext (graphAreaElement_apply b)]
  exact Real.continuous_sqrt.comp (continuous_const.add (hb.norm.pow 2))

private lemma integrable_abs_pow_mul_exp_neg_mul_sq_real {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-a * t ^ 2)) := by
  let C : ℝ := 1 + (k ! : ℝ) / (a / 2) ^ k
  refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun t ↦ ?_)
  have hpow_le : |t| ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt |t| 1 with ht | ht
    · have hnn : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
      linarith [pow_le_pow_left₀ (abs_nonneg t) ht k, (one_pow k : (1 : ℝ) ^ k = 1), hnn]
    · have h1 := pow_le_pow_right₀ ht.le (by omega : k ≤ 2 * k)
      rw [pow_mul, sq_abs, ← pow_mul] at h1; linarith
  have hfac : t ^ (2 * k) ≤ ((k ! : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * t ^ 2) := by
    have hexp := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) (by positivity) k
    rw [mul_pow, ← pow_mul, div_le_iff₀ (by positivity : (0 : ℝ) < k !)] at hexp
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hle1 : |t| ^ k ≤ C * Real.exp ((a / 2) * t ^ 2) := by
    dsimp [C]; nlinarith [Real.one_le_exp (by positivity : 0 ≤ (a / 2) * t ^ 2)]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le).trans_eq <| by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_norm_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a)
    (x₀' : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ k * Real.exp (-a * ‖x - x₀'‖ ^ 2)) := by
  have hint_p (m : ℕ) :
      Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))) := by
    rw [show (fun p : ℝ × ℝ ↦ |p.1| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))) = fun p ↦
      (|p.1| ^ m * Real.exp (-a * p.1 ^ 2)) * Real.exp (-a * p.2 ^ 2) from funext fun p ↦ by
      rw [show -a * (p.1 ^ 2 + p.2 ^ 2) = -a * p.1 ^ 2 + -a * p.2 ^ 2 by ring, Real.exp_add]; ring]
    exact (integrable_abs_pow_mul_exp_neg_mul_sq_real ha m).mul_prod (integrable_exp_neg_mul_sq ha)
  have hint_p2 (m : ℕ) :
      Integrable (fun p : ℝ × ℝ ↦ |p.2| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))) := by
    convert (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      (g := fun p : ℝ × ℝ ↦ |p.1| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)))
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr (hint_p m) using 1
    ext p; simp [add_comm]
  let e := euclideanFin2EquivComplex.toMeasurableEquiv.trans Complex.measurableEquivRealProd
  have he : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.comp euclideanFin2EquivComplex.measurePreserving
  have hint_zero (m : ℕ) :
      Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ m * Real.exp (-a * ‖u‖ ^ 2)) := by
    have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) ^ m *
        (|u 0| ^ m * Real.exp (-a * (u 0 ^ 2 + u 1 ^ 2)) +
          |u 1| ^ m * Real.exp (-a * (u 0 ^ 2 + u 1 ^ 2)))) := by
      convert (he.integrable_comp_emb (g := fun p : ℝ × ℝ ↦ (2 : ℝ) ^ m *
          (|p.1| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2)) +
            |p.2| ^ m * Real.exp (-a * (p.1 ^ 2 + p.2 ^ 2))))
        e.measurableEmbedding).mpr (((hint_p m).add (hint_p2 m)).const_mul _) using 1
      ext u; rfl
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hle : ‖u‖ ≤ |u 0| + |u 1| := (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp <| by
      rw [hsq, add_pow_two, sq_abs, sq_abs]
      linarith [mul_nonneg (abs_nonneg (u 0)) (abs_nonneg (u 1))]
    rw [Real.norm_of_nonneg (by positivity), hsq]
    exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg u) hle m).trans
      (add_pow_le_two_pow (abs_nonneg _) (abs_nonneg _) m)) (Real.exp_pos _).le).trans_eq (by ring)
  have h00 : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖x₀'‖ ^ k * Real.exp (-a * ‖u‖ ^ 2)) :=
    ((hint_zero 0).const_mul (‖x₀'‖ ^ k)).congr (Eventually.of_forall fun u ↦ by simp)
  have hshift : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) ^ k *
      (‖x - x₀'‖ ^ k * Real.exp (-a * ‖x - x₀'‖ ^ 2) +
        ‖x₀'‖ ^ k * Real.exp (-a * ‖x - x₀'‖ ^ 2))) := by
    simpa [sub_eq_add_neg] using
      (((hint_zero k).add h00).const_mul ((2 : ℝ) ^ k)).comp_add_right (-x₀')
  refine hshift.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have hpow := (pow_le_pow_left₀ (norm_nonneg x) (by simpa using norm_add_le (x - x₀') x₀') k).trans
    (add_pow_le_two_pow (norm_nonneg _) (norm_nonneg _) k)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq (by ring)

private lemma norm_sq_graphImmersion_sub_ge (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ‖x - horizontalProj y₀‖ ^ 2 ≤ ‖graphImmersion b x - y₀‖ ^ 2 := by
  rw [norm_sq_eq_norm_sq_horizontalProj_add_sq_last (graphImmersion b x - y₀),
    map_sub, horizontalProj_graphImmersion]
  linarith [sq_nonneg ((graphImmersion b x - y₀) (Fin.last 2))]

/-- Integrability of the backward heat-kernel weighted graph area element for a differentiable
entire 2D graph `b : EuclideanSpace ℝ (Fin 2) → ℝ` satisfying a linear gradient bound
`‖∇ b x‖ ≤ C_g * (1 + ‖x‖)`. -/
theorem integrable_exp_mul_graphAreaElement_of_linearGrad {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {C_g : ℝ} (hb_diff : Differentiable ℝ b) (hb_grad : ∀ x, ‖∇ b x‖ ≤ C_g * (1 + ‖x‖))
    (y₀ : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖graphImmersion b x - y₀‖ ^ 2 / (4 * τ)) * graphAreaElement b x) := by
  have hCg : 0 ≤ C_g := by simpa using (norm_nonneg (∇ b 0)).trans (hb_grad 0)
  have ha : 0 < (4 * τ)⁻¹ := inv_pos.mpr (by positivity)
  have hm_grad : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∇ b x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ b)
  have hm_area : Measurable (graphAreaElement b) := by
    rw [show graphAreaElement b = fun x ↦ √(1 + ‖∇ b x‖ ^ 2) from funext (graphAreaElement_apply b)]
    exact Real.continuous_sqrt.measurable.comp (measurable_const.add
      ((continuous_pow 2).measurable.comp (continuous_norm.measurable.comp hm_grad)))
  have hm_exp : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖graphImmersion b x - y₀‖ ^ 2 / (4 * τ))) :=
    (Real.continuous_exp.comp ((((continuous_graphImmersion_of_continuous
      hb_diff.continuous).sub continuous_const).norm.pow 2).neg.div_const _)).measurable
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + C_g) * (‖x‖ ^ 0 * Real.exp (-(4 * τ)⁻¹ * ‖x - horizontalProj y₀‖ ^ 2)) +
      C_g * (‖x‖ ^ 1 * Real.exp (-(4 * τ)⁻¹ * ‖x - horizontalProj y₀‖ ^ 2))) :=
    ((integrable_norm_pow_mul_exp_neg_mul_sq ha (horizontalProj y₀) 0).const_mul _).add
      ((integrable_norm_pow_mul_exp_neg_mul_sq ha (horizontalProj y₀) 1).const_mul _)
  refine hdom.mono' (hm_exp.mul hm_area).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (graphAreaElement_pos b x).le)]
  have hexp_le : Real.exp (-‖graphImmersion b x - y₀‖ ^ 2 / (4 * τ)) ≤
      Real.exp (-(4 * τ)⁻¹ * ‖x - horizontalProj y₀‖ ^ 2) := Real.exp_le_exp.mpr <| by
    have := mul_le_mul_of_nonneg_left (norm_sq_graphImmersion_sub_ge b x y₀) ha.le
    rw [neg_div, ← inv_mul_eq_div]; linarith
  have harea_le : graphAreaElement b x ≤ (1 + C_g) + C_g * ‖x‖ := by
    have hsqrt : √(1 + ‖∇ b x‖ ^ 2) ≤ 1 + ‖∇ b x‖ :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [norm_nonneg (∇ b x)]⟩
    rw [graphAreaElement_apply]; linarith [hb_grad x]
  exact (mul_le_mul hexp_le harea_le (graphAreaElement_pos b x).le
    (Real.exp_pos _).le).trans_eq (by simp; ring)

/-- Real Lebesgue integral representation of `TranslatingSoliton.hypersurfaceGaussianF` for any
differentiable entire 2D graph `b : EuclideanSpace ℝ (Fin 2) → ℝ` whose Gaussian integrand is
integrable. -/
theorem hypersurfaceGaussianF_range_graphImmersion_eq_ofReal_integral
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb : Differentiable ℝ b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖graphImmersion b x - x₀‖ ^ 2 / (4 * τ)) * graphAreaElement b x)) :
    hypersurfaceGaussianF x₀ τ (Set.range (graphImmersion b)) =
      ENNReal.ofReal ((4 * Real.pi * τ)⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          Real.exp (-‖graphImmersion b x - x₀‖ ^ 2 / (4 * τ)) * graphAreaElement b x) := by
  have hinj : InjOn (graphImmersion b) Set.univ := fun _ _ _ _ hxy ↦ by
    simpa using congrArg horizontalProj hxy
  rw [hypersurfaceGaussianF_eq_lintegral, show (4 * Real.pi * τ) ^ (-((2 : ℕ) : ℝ) / 2) =
    (4 * Real.pi * τ)⁻¹ by norm_num; rw [Real.rpow_neg_one]; ring, ← Set.image_univ]
  have harea := lintegral_image_eq_lintegral_normDet_fderiv_mul MeasurableSet.univ
    (fun x _ ↦ differentiableAt_graphImmersion_of_differentiableAt (hb x))
    (fun x _ ↦ injective_fderiv_graphImmersion (hb x)) hinj
    (fun q ↦ ENNReal.ofReal (Real.exp (-‖q - x₀‖ ^ 2 / (4 * τ))))
  rw [finrank_euclideanSpace_fin] at harea
  rw [harea, setLIntegral_univ, lintegral_congr fun x ↦ by
    rw [normDet_fderiv_graphImmersion (hb x), mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le],
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (graphAreaElement_pos b x).le),
    ← ENNReal.ofReal_mul (by positivity)]

/-- Spatial translation identity for the Gaussian `F`-functional: translating a hypersurface
`S ⊆ ℝ³` by `z₀` shifts the Gaussian basepoint from `x₀` to `x₀ - z₀`. -/
theorem hypersurfaceGaussianF_translate (x₀ z₀ : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    hypersurfaceGaussianF x₀ τ ((· + z₀) '' S) = hypersurfaceGaussianF (x₀ - z₀) τ S := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) := IsometryEquiv.vaddConst z₀
  have himg : (· + z₀) '' S = e '' S := by ext p; simp [e, vadd_eq_add, add_comm]
  have hres : (μHE[2]).restrict (e '' S) = ((μHE[2]).restrict S).map e := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (hA.preimage e.continuous.measurable)]
    have hinter : A ∩ e '' S = e '' (e ⁻¹' A ∩ S) := by
      ext y; constructor
      · rintro ⟨hyA, x, hxS, rfl⟩; exact ⟨x, ⟨hyA, hxS⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxS⟩, rfl⟩; exact ⟨hxA, x, hxS, rfl⟩
    rw [hinter, e.isometry.euclideanHausdorffMeasure_image]
  have hmap : ((μHE[2]).restrict S).map e = ((μHE[2]).restrict S).map (· + z₀) := by
    rw [show (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = (· + z₀) from
      funext fun p ↦ by simp [e, vadd_eq_add, add_comm]]
  rw [hypersurfaceGaussianF_def, himg, hres, hmap, measureGaussianArea_map_add,
    ← hypersurfaceGaussianF_def]

end HelpersAndIntegrability

section PointwiseDivergenceIdentity

private noncomputable def huiskenQ (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  graphImmersion b x + t • e3 - x₀

private noncomputable def huiskenRho (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (4 * Real.pi * (t₀ - t))⁻¹ * Real.exp (-‖huiskenQ b x₀ x t‖ ^ 2 / (4 * (t₀ - t)))

private noncomputable def huiskenTimeDeriv (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  huiskenRho b x₀ t₀ x t *
    ((t₀ - t)⁻¹ - (b x + t - x₀ (Fin.last 2)) / (2 * (t₀ - t)) -
      ‖huiskenQ b x₀ x t‖ ^ 2 / (4 * (t₀ - t) ^ 2))

private noncomputable def huiskenY (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (x - horizontalProj x₀) + (b x + t - x₀ (Fin.last 2)) • ∇ b x

private noncomputable def beltramiTranslatorFlux (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    (∑ j : Fin 2, graphBeltramiMatrix (∇ b x) i j *
      fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single j 1)) -
    huiskenRho b x₀ t₀ x t * ((∇ b x) i / graphAreaElement b x)

private lemma horizontalProj_huiskenQ (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    horizontalProj (huiskenQ b x₀ x t) = x - horizontalProj x₀ := by
  rw [huiskenQ, map_sub, map_add, map_smul, horizontalProj_graphImmersion, e3,
    horizontalProj_single_last, smul_zero, add_zero]

private lemma huiskenQ_last (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    huiskenQ b x₀ x t (Fin.last 2) = b x + t - x₀ (Fin.last 2) := by
  rw [huiskenQ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    graphImmersion_last, e3]; simp

private lemma norm_sq_huiskenQ (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖huiskenQ b x₀ x t‖ ^ 2 =
      ‖x - horizontalProj x₀‖ ^ 2 + (b x + t - x₀ (Fin.last 2)) ^ 2 := by
  rw [norm_sq_eq_norm_sq_horizontalProj_add_sq_last, horizontalProj_huiskenQ, huiskenQ_last]

private lemma inner_huiskenQ_graphUpwardNormal (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ =
      (-⟪∇ b x, x - horizontalProj x₀⟫_ℝ + (b x + t - x₀ (Fin.last 2))) /
        graphAreaElement b x := by
  rw [real_inner_comm, inner_graphUpwardNormal_eq_div_graphAreaElement,
    horizontalProj_huiskenQ, huiskenQ_last]

private lemma graphMeanCurvature_eq_inv_of_verticalTranslator {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : IsEntireGraphicalTranslator e3 b) (x : EuclideanSpace ℝ (Fin 2)) :
    graphMeanCurvature b x = (graphAreaElement b x)⁻¹ := by
  rw [(isEntireGraphicalTranslator_iff.mp hb).2.2 x,
    inner_graphUpwardNormal_eq_div_graphAreaElement, e3, horizontalProj_single_last,
    inner_zero_right, neg_zero, zero_add]
  have h1 : (EuclideanSpace.single (Fin.last 2) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = 1 := by simp
  rw [h1, one_div]

private lemma hasDerivAt_huiskenRho_time (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (ht : t < t₀) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ huiskenRho b x₀ t₀ x s) (huiskenTimeDeriv b x₀ t₀ x t) t := by
  let τ := t₀ - t; have hτ : 0 < τ := sub_pos.mpr ht
  have hτ_d : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) t := by
    simpa using (hasDerivAt_const t t₀).fun_sub (hasDerivAt_id t)
  have h4π : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * (t₀ - s)) (-(4 * Real.pi)) t := by
    simpa [mul_neg] using hτ_d.const_mul (4 * Real.pi)
  have hpref_d : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi * (t₀ - s))⁻¹)
      ((4 * Real.pi * τ)⁻¹ * τ⁻¹) t :=
    (h4π.inv (by positivity)).congr_deriv (by dsimp [τ]; field_simp [hτ.ne'])
  have hnsq_d : HasDerivAt (fun s : ℝ ↦ ‖huiskenQ b x₀ x s‖ ^ 2)
      (2 * (b x + t - x₀ (Fin.last 2))) t := by
    rw [show (fun s ↦ ‖huiskenQ b x₀ x s‖ ^ 2) = fun s ↦
        ‖x - horizontalProj x₀‖ ^ 2 + (b x + s - x₀ (Fin.last 2)) ^ 2 from
      funext fun s ↦ norm_sq_huiskenQ b x₀ x s]
    have hq3 : HasDerivAt (fun s ↦ b x + s - x₀ (Fin.last 2)) 1 t := by
      simpa using ((hasDerivAt_const t (b x)).fun_add (hasDerivAt_id t)).sub_const (x₀ (Fin.last 2))
    simpa [mul_one] using ((hasDerivAt_pow 2 (b x + t - x₀ (Fin.last 2))).comp t hq3).const_add
      (‖x - horizontalProj x₀‖ ^ 2)
  have h4τ : HasDerivAt (fun s : ℝ ↦ 4 * (t₀ - s)) (-4) t := by simpa using hτ_d.const_mul 4
  have hexp_d : HasDerivAt (fun s ↦ -‖huiskenQ b x₀ x s‖ ^ 2 / (4 * (t₀ - s)))
      (-(b x + t - x₀ (Fin.last 2)) / (2 * τ) - ‖huiskenQ b x₀ x t‖ ^ 2 / (4 * τ ^ 2)) t :=
    (hnsq_d.fun_neg.fun_div h4τ (by positivity : 4 * τ ≠ 0)).congr_deriv
      (by dsimp [τ]; field_simp [hτ.ne']; ring)
  change HasDerivAt (fun s ↦ (4 * Real.pi * (t₀ - s))⁻¹ *
    Real.exp (-‖huiskenQ b x₀ x s‖ ^ 2 / (4 * (t₀ - s)))) _ t
  exact (hpref_d.fun_mul hexp_d.exp).congr_deriv (by dsimp [huiskenTimeDeriv, huiskenRho, τ]; ring)

private lemma hasFDerivAt_huiskenRho_space {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : DifferentiableAt ℝ b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (ht : t < t₀) :
    HasFDerivAt (fun y ↦ huiskenRho b x₀ t₀ y t)
      (-(huiskenRho b x₀ t₀ x t / (2 * (t₀ - t))) • innerSL ℝ (huiskenY b x₀ x t)) x := by
  let τ := t₀ - t; have hτ : 0 < τ := sub_pos.mpr ht
  have hnsq1_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - horizontalProj x₀‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - horizontalProj x₀)) x :=
    ((hasStrictFDerivAt_norm_sq _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const _)).congr_fderiv (by ext v; simp [innerSL_apply_apply])
  have hq3_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ b y + t - x₀ (Fin.last 2))
      (innerSL ℝ (∇ b x)) x :=
    ((hb.hasFDerivAt.add_const t).sub_const _).congr_fderiv
      (by ext v; rw [innerSL_apply_apply, inner_gradient_left])
  have hnsq2_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y + t - x₀ (Fin.last 2)) ^ 2)
      ((2 * (b x + t - x₀ (Fin.last 2))) • innerSL ℝ (∇ b x)) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y + t - x₀ (Fin.last 2)) ^ 2) = fun y ↦
        (b y + t - x₀ (Fin.last 2)) * (b y + t - x₀ (Fin.last 2)) from funext fun y ↦ sq _]
    exact (hq3_d.fun_mul hq3_d).congr_fderiv
      (by ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hnsq_d : HasFDerivAt (fun y ↦ ‖huiskenQ b x₀ y t‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (huiskenY b x₀ x t)) x := by
    rw [show (fun y ↦ ‖huiskenQ b x₀ y t‖ ^ 2) = fun y ↦
        ‖y - horizontalProj x₀‖ ^ 2 + (b y + t - x₀ (Fin.last 2)) ^ 2 from
      funext fun y ↦ norm_sq_huiskenQ b x₀ y t]
    exact (hnsq1_d.add hnsq2_d).congr_fderiv (by ext v; simp [huiskenY]; ring)
  have harg_d : HasFDerivAt (fun y ↦ -‖huiskenQ b x₀ y t‖ ^ 2 / (4 * τ))
      (-(2 * τ)⁻¹ • innerSL ℝ (huiskenY b x₀ x t)) x := by
    rw [show (fun y ↦ -‖huiskenQ b x₀ y t‖ ^ 2 / (4 * τ)) =
        fun y ↦ (4 * τ)⁻¹ * (-‖huiskenQ b x₀ y t‖ ^ 2) by ext y; ring]
    refine (hnsq_d.fun_neg.const_mul (4 * τ)⁻¹).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hτ.ne']; norm_num
  refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt x harg_d).const_mul (4 * Real.pi * τ)⁻¹
    |>.congr_fderiv ?_
  ext v; simp only [huiskenRho, τ, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring

private lemma fderiv_huiskenRho_space_apply {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : DifferentiableAt ℝ b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (ht : t < t₀) (j : Fin 2) :
    fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single j 1) =
      -huiskenRho b x₀ t₀ x t * huiskenY b x₀ x t j / (2 * (t₀ - t)) := by
  rw [(hasFDerivAt_huiskenRho_space hb x₀ ht).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial]; ring

private lemma contDiff_huiskenRho_space {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : ContDiff ℝ ∞ b) (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} :
    ContDiff ℝ ∞ (fun y ↦ huiskenRho b x₀ t₀ y t) := by
  have hq : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖huiskenQ b x₀ y t‖ ^ 2) := by
    rw [show (fun y ↦ ‖huiskenQ b x₀ y t‖ ^ 2) = fun y ↦
        ‖y - horizontalProj x₀‖ ^ 2 + (b y + t - x₀ (Fin.last 2)) ^ 2 from
      funext fun y ↦ norm_sq_huiskenQ b x₀ y t]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add
      (((hb.add contDiff_const).sub contDiff_const).pow 2)
  exact contDiff_const.mul ((hq.neg.div_const _).exp)

private lemma contDiff_gradient_coord {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb2 : ContDiff ℝ 2 b) (l : Fin 2) : ContDiff ℝ 1 (fun y ↦ (∇ b y) l) := by
  rw [show (fun y ↦ (∇ b y) l) = fun y ↦ fderiv ℝ b y (EuclideanSpace.single l 1) from
    funext fun y ↦ gradient_euclidean_apply b y l]
  exact (hb2.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_graphAreaElement {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb2 : ContDiff ℝ 2 b) : ContDiff ℝ 1 (graphAreaElement b) := by
  rw [show graphAreaElement b = fun y ↦ √(1 + ∑ l : Fin 2, (∇ b y l) ^ 2) by
    ext y; rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]]
  exact (contDiff_const.add (ContDiff.sum fun l _ ↦
    (contDiff_gradient_coord hb2 l).pow 2)).sqrt fun y ↦ by positivity

private lemma contDiff_beltramiTranslatorFlux_coord {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : ContDiff ℝ ∞ b) (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (i : Fin 2) :
    ContDiff ℝ 1 (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) := by
  have hb2 : ContDiff ℝ 2 b := hb.of_le (by simp)
  have hB (j : Fin 2) : ContDiff ℝ 1 (fun y ↦ graphBeltramiMatrix (∇ b y) i j) :=
    contDiffOn_univ.mp <|
      contDiffOn_graphBeltramiMatrix_entry (k := 1) isOpen_univ (by simpa using hb2.contDiffOn) i j
  have hrho := contDiff_huiskenRho_space hb x₀ (t₀ := t₀) (t := t)
  have hfrho (j : Fin 2) : ContDiff ℝ 1
      (fun y ↦ fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) y (EuclideanSpace.single j 1)) :=
    ((hrho.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_right le_rfl).clm_apply
      contDiff_const
  rw [show (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) = fun y ↦
      (∑ j : Fin 2, graphBeltramiMatrix (∇ b y) i j *
        fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) y (EuclideanSpace.single j 1)) -
        huiskenRho b x₀ t₀ y t * ((∇ b y) i / graphAreaElement b y) by
      ext y; simp [beltramiTranslatorFlux]]
  exact (ContDiff.sum fun j _ ↦ (hB j).mul (hfrho j)).sub
    ((hrho.of_le (by simp)).mul ((contDiff_gradient_coord hb2 i).div
      (contDiff_graphAreaElement hb2) fun y ↦ graphAreaElement_ne_zero b y))

private lemma hasFDerivAt_huiskenY_coord {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : ContDiffAt ℝ 2 b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 2) :
    HasFDerivAt (fun z ↦ huiskenY b x₀ z t j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (b x + t - x₀ (Fin.last 2)) •
          ((fderiv ℝ (fderiv ℝ b) x).flip (EuclideanSpace.single j 1)) +
        ((∇ b x) j) • innerSL ℝ (∇ b x)) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j - horizontalProj x₀ j)
      (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (horizontalProj x₀ j)
  have hgrad_fd : HasFDerivAt (fun z ↦ (∇ b z) j)
      ((fderiv ℝ (fderiv ℝ b) x).flip (EuclideanSpace.single j 1)) x := by
    rw [funext fun z ↦ gradient_euclidean_apply b z j]
    exact hb.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hq3_d : HasFDerivAt (fun z ↦ b z + t - x₀ (Fin.last 2)) (innerSL ℝ (∇ b x)) x :=
    (((hb.differentiableAt (by norm_num)).hasFDerivAt.add_const t).sub_const _).congr_fderiv
      (by ext v; simp [inner_gradient_left])
  rw [show (fun z ↦ huiskenY b x₀ z t j) =
      fun z ↦ (z j - horizontalProj x₀ j) + (b z + t - x₀ (Fin.last 2)) * (∇ b z) j by
    ext z; simp [huiskenY]]
  exact (h1.fun_add (hq3_d.fun_mul hgrad_fd)).congr_fderiv
    (by ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring)

private lemma fderiv_huiskenY_coord_apply {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : ContDiffAt ℝ 2 b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 2) :
    fderiv ℝ (fun z ↦ huiskenY b x₀ z t j) x (EuclideanSpace.single i 1) =
      graphMetricMatrix (∇ b x) i j +
        (b x + t - x₀ (Fin.last 2)) * graphHessianMatrix b x i j := by
  rw [(hasFDerivAt_huiskenY_coord hb x₀ t j).fderiv]
  have hproj : (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ)) = if i = j then 1 else 0 := by
    change (Pi.single i (1 : ℝ) : Fin 2 → ℝ) j = _; by_cases hij : i = j <;> simp [hij, eq_comm]
  simp only [add_apply, smul_apply, smul_eq_mul, hproj, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
    ← graphHessianMatrix_apply, graphMetricMatrix_apply]; ring

private lemma fderiv_fderiv_huiskenRho_space_apply {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : ContDiffAt ℝ 2 b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (ht : t < t₀) (i j : Fin 2) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) z (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) =
      huiskenRho b x₀ t₀ x t *
        (huiskenY b x₀ x t i * huiskenY b x₀ x t j / (4 * (t₀ - t) ^ 2) -
          (graphMetricMatrix (∇ b x) i j +
            (b x + t - x₀ (Fin.last 2)) * graphHessianMatrix b x i j) / (2 * (t₀ - t))) := by
  let τ := t₀ - t; have hτ : 0 < τ := sub_pos.mpr ht
  have hev : (fun z ↦ fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) z
        (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun z ↦ -(2 * τ)⁻¹ * (huiskenRho b x₀ t₀ z t * huiskenY b x₀ z t j) := by
    filter_upwards [hb.eventually (by simp)] with z hz
    rw [fderiv_huiskenRho_space_apply (hz.differentiableAt (by norm_num)) x₀ ht j]
    dsimp [τ]; ring
  rw [hev.fderiv_eq]
  have hrho_d := hasFDerivAt_huiskenRho_space (hb.differentiableAt (by norm_num)) x₀ ht
  have hy_d := hasFDerivAt_huiskenY_coord hb x₀ t j
  rw [((hrho_d.fun_mul hy_d).const_mul (-(2 * τ)⁻¹)).fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, ← hrho_d.fderiv, ← hy_d.fderiv,
    fderiv_huiskenRho_space_apply (hb.differentiableAt (by norm_num)) x₀ ht i,
    fderiv_huiskenY_coord_apply hb x₀ t i j]
  dsimp [τ]; field_simp [hτ.ne']; ring

private lemma invGraphMetricForm_huiskenY_eq (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    invGraphMetricForm (∇ b x) (huiskenY b x₀ x t) =
      ‖huiskenQ b x₀ x t‖ ^ 2 - ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ ^ 2 := by
  let p := ∇ b x; let u := x - horizontalProj x₀; let q₃ := b x + t - x₀ (Fin.last 2)
  have hv_sq := sq_graphAreaElement b x; have hv_ne := graphAreaElement_ne_zero b x
  have hy_norm : ‖huiskenY b x₀ x t‖ ^ 2 = ‖u‖ ^ 2 + 2 * q₃ * ⟪p, u⟫_ℝ + q₃ ^ 2 * ‖p‖ ^ 2 := by
    dsimp [huiskenY, p, u, q₃]
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm u p]; ring
  have hpy : ⟪p, huiskenY b x₀ x t⟫_ℝ = ⟪p, u⟫_ℝ + q₃ * ‖p‖ ^ 2 := by
    dsimp [huiskenY, p, u, q₃]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [invGraphMetricForm_apply, norm_sq_huiskenQ, inner_huiskenQ_graphUpwardNormal,
    hy_norm, hpy, ← hv_sq, show ‖p‖ ^ 2 = graphAreaElement b x ^ 2 - 1 by linarith [hv_sq]]
  change ‖u‖ ^ 2 + 2 * q₃ * ⟪p, u⟫_ℝ + q₃ ^ 2 * (graphAreaElement b x ^ 2 - 1) -
      (⟪p, u⟫_ℝ + q₃ * (graphAreaElement b x ^ 2 - 1)) ^ 2 / graphAreaElement b x ^ 2 =
    ‖u‖ ^ 2 + q₃ ^ 2 - ((-⟪p, u⟫_ℝ + q₃) / graphAreaElement b x) ^ 2
  field_simp [hv_ne]; ring

private lemma inner_grad_huiskenY_eq (b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪∇ b x, huiskenY b x₀ x t⟫_ℝ =
      (b x + t - x₀ (Fin.last 2)) * graphAreaElement b x ^ 2 -
        graphAreaElement b x * ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ := by
  let p := ∇ b x; let u := x - horizontalProj x₀; let q₃ := b x + t - x₀ (Fin.last 2)
  have hpy : ⟪p, huiskenY b x₀ x t⟫_ℝ = ⟪p, u⟫_ℝ + q₃ * ‖p‖ ^ 2 := by
    dsimp [huiskenY, p, u, q₃]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hpy, inner_huiskenQ_graphUpwardNormal,
    show ‖p‖ ^ 2 = graphAreaElement b x ^ 2 - 1 by linarith [sq_graphAreaElement b x]]
  have hmul := mul_div_cancel₀ (-⟪p, u⟫_ℝ + q₃) (graphAreaElement_ne_zero b x)
  change ⟪p, u⟫_ℝ + q₃ * (graphAreaElement b x ^ 2 - 1) = q₃ * graphAreaElement b x ^ 2 -
    graphAreaElement b x * ((-⟪p, u⟫_ℝ + q₃) / graphAreaElement b x)
  rw [hmul]; ring

private lemma sum_grad_mul_fderiv_huiskenRho {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : DifferentiableAt ℝ b x)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t : ℝ} (ht : t < t₀) :
    (∑ i : Fin 2, (∇ b x) i *
        fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single i 1)) =
      -(huiskenRho b x₀ t₀ x t / (2 * (t₀ - t))) * ⟪∇ b x, huiskenY b x₀ x t⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_huiskenRho_space_apply hb x₀ ht i]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma huisken_divergence_identity_aux
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsEntireGraphicalTranslator e3 b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) {t₀ t : ℝ} (ht : t < t₀) :
    deriv (fun s ↦ huiskenRho b x₀ t₀ x s * graphAreaElement b x) t +
        ∑ i : Fin 2, fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x
          (EuclideanSpace.single i 1) =
      -huiskenRho b x₀ t₀ x t * graphAreaElement b x *
        (graphMeanCurvature b x +
          ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ / (2 * (t₀ - t))) ^ 2 := by
  set τ := t₀ - t; set v := graphAreaElement b x
  set ρ := huiskenRho b x₀ t₀ x t; set q₃ := b x + t - x₀ (Fin.last 2)
  have hτ : 0 < τ := sub_pos.mpr ht; have hv_ne : v ≠ 0 := graphAreaElement_ne_zero b x
  have hb_cd : ContDiff ℝ ∞ b := (isEntireGraphicalTranslator_iff.mp hb).2.1
  have hb2 : ContDiff ℝ 2 b := hb_cd.of_le (by simp)
  have hb_at : ContDiffAt ℝ 2 b x := hb2.contDiffAt
  have hH_eq : graphMeanCurvature b x = v⁻¹ := graphMeanCurvature_eq_inv_of_verticalTranslator hb x
  have htime : deriv (fun s ↦ huiskenRho b x₀ t₀ x s * graphAreaElement b x) t =
      ρ * v * (τ⁻¹ - q₃ / (2 * τ) - ‖huiskenQ b x₀ x t‖ ^ 2 / (4 * τ ^ 2)) := by
    rw [((hasDerivAt_huiskenRho_time b x₀ ht x).mul_const v).deriv]
    dsimp [huiskenTimeDeriv, τ, ρ, q₃]; ring
  have hrho_cd := contDiff_huiskenRho_space hb_cd x₀ (t₀ := t₀) (t := t)
  have hB_diff (i j : Fin 2) : DifferentiableAt ℝ (fun y ↦ graphBeltramiMatrix (∇ b y) i j) x :=
    ((contDiffOn_graphBeltramiMatrix_entry (k := 1) isOpen_univ
      (by simpa using hb2.contDiffOn) i j).differentiableOn one_ne_zero).differentiableAt
      (isOpen_univ.mem_nhds trivial)
  have hfrho_diff (j : Fin 2) : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) y (EuclideanSpace.single j 1)) x :=
    (((hrho_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_right le_rfl).clm_apply
      contDiff_const).differentiable one_ne_zero x
  have hW_term (i : Fin 2) :
      fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1) =
        (∑ j : Fin 2,
          (fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ b y) i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) x (EuclideanSpace.single j 1) +
           graphBeltramiMatrix (∇ b x) i j *
            fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) z
              (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1))) -
        (fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single i 1) * ((∇ b x) i / v) +
         ρ * fderiv ℝ (fun y ↦ (∇ b y) i / graphAreaElement b y) x
           (EuclideanSpace.single i 1)) := by
    have hdiv_area : DifferentiableAt ℝ (fun y ↦ (∇ b y) i / graphAreaElement b y) x := by
      simpa only [div_eq_mul_inv] using
        ((contDiff_gradient_coord hb2 i).differentiable one_ne_zero x).fun_mul
          (((contDiff_graphAreaElement hb2).differentiable one_ne_zero x).fun_inv hv_ne)
    have hs1 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ by
      simpa [add_comm] using (hB_diff i j).hasFDerivAt.fun_mul (hfrho_diff j).hasFDerivAt
    have hs2 := (((hrho_cd.differentiable (by simp)) x).hasFDerivAt.fun_mul
      hdiv_area.hasFDerivAt).congr_fderiv (add_comm _ _)
    have hfun : (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) = fun y ↦
        (∑ j : Fin 2, graphBeltramiMatrix (∇ b y) i j *
          fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) y (EuclideanSpace.single j 1)) -
        huiskenRho b x₀ t₀ y t * ((∇ b y) i / graphAreaElement b y) := by ext y; rfl
    rw [hfun, (hs1.fun_sub hs2).fderiv]
    simp only [sub_apply, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 1; · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · dsimp [v, ρ]; ring
  have hsum_W : (∑ i : Fin 2, fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x
        (EuclideanSpace.single i 1)) =
      (∑ i : Fin 2, ∑ j : Fin 2, graphBeltramiMatrix (∇ b x) i j *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) z
          (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) -
      2 * v⁻¹ * (∑ i : Fin 2, (∇ b x) i *
        fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single i 1)) - ρ * v⁻¹ := by
    simp_rw [hW_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdivB : (∑ i : Fin 2, ∑ j : Fin 2,
          fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ b y) i j) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) x (EuclideanSpace.single j 1)) =
        -v⁻¹ * ∑ j : Fin 2, (∇ b x) j *
          fderiv ℝ (fun z ↦ huiskenRho b x₀ t₀ z t) x (EuclideanSpace.single j 1) := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_fderiv_graphBeltramiMatrix_eq hb_at j, hH_eq]; ring
    have hdivV : (∑ i : Fin 2, ρ * fderiv ℝ (fun y ↦ (∇ b y) i / graphAreaElement b y) x
        (EuclideanSpace.single i 1)) = ρ * v⁻¹ := by
      rw [← Finset.mul_sum, ← graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hb_at, hH_eq]
    have hcomm : (∑ i : Fin 2, fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x
          (EuclideanSpace.single i 1) * ((∇ b x) i / v)) =
        v⁻¹ * ∑ i : Fin 2, (∇ b x) i *
          fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdivB, hdivV, hcomm]; ring
  have hcross : (-2 * v⁻¹ * ∑ i : Fin 2, (∇ b x) i *
        fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single i 1)) =
      ρ * v * (q₃ / τ - ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ / (τ * v)) := by
    rw [sum_grad_mul_fderiv_huiskenRho (hb_at.differentiableAt (by norm_num)) x₀ ht,
      inner_grad_huiskenY_eq]
    change -2 * v⁻¹ * (-(ρ / (2 * τ)) * (q₃ * v ^ 2 -
      v * ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ)) = _
    field_simp [hτ.ne', hv_ne]
  have hhess_sum : (∑ i : Fin 2, ∑ j : Fin 2, graphBeltramiMatrix (∇ b x) i j *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) z
          (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) =
      ρ * v * ((‖huiskenQ b x₀ x t‖ ^ 2 - ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ ^ 2) /
          (4 * τ ^ 2) - τ⁻¹ - q₃ / (2 * τ)) := by
    have hB_eq (i j : Fin 2) :
        graphBeltramiMatrix (∇ b x) i j = v * invGraphMetricMatrix (∇ b x) i j := by
      rw [graphBeltramiMatrix_apply, invGraphMetricMatrix_apply]
      dsimp [v]; rw [graphAreaElement_apply]
      set s := 1 + ‖∇ b x‖ ^ 2; have hne : √s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [show √s * (if i = j then 1 else 0) - (∇ b x) i * (∇ b x) j / √s =
        √s * ((if i = j then 1 else 0) - (∇ b x) i * (∇ b x) j / √s ^ 2) by field_simp [hne],
        Real.sq_sqrt (by positivity)]
    simp_rw [fderiv_fderiv_huiskenRho_space_apply hb_at x₀ ht, hB_eq]
    set ginv := invGraphMetricMatrix (∇ b x); set g := graphMetricMatrix (∇ b x)
    set H := graphHessianMatrix b x; set Y := huiskenY b x₀ x t
    have hsplit : (∑ i : Fin 2, ∑ j : Fin 2, (v * ginv i j) *
          (ρ * (Y i * Y j / (4 * τ ^ 2) - (g i j + q₃ * H i j) / (2 * τ)))) =
        ρ * v * ((∑ i, ∑ j, ginv i j * Y i * Y j) / (4 * τ ^ 2) -
          (∑ i, ∑ j, ginv i j * g i j) / (2 * τ) -
          q₃ * (∑ i, ∑ j, ginv i j * H i j) / (2 * τ)) := by
      simp_rw [show ∀ i j, (v * ginv i j) *
          (ρ * (Y i * Y j / (4 * τ ^ 2) - (g i j + q₃ * H i j) / (2 * τ))) =
          (ρ * v / (4 * τ ^ 2)) * (ginv i j * Y i * Y j) -
          (ρ * v / (2 * τ)) * (ginv i j * g i j) -
          (ρ * v * q₃ / (2 * τ)) * (ginv i j * H i j) by intro i j; ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have htr : (∑ i : Fin 2, ∑ j : Fin 2, ginv i j * g i j) = 2 := by
      have h1 : (∑ i : Fin 2, ∑ j : Fin 2, ginv i j * g i j) = Matrix.trace (ginv * g) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [g]; rw [graphMetricMatrix_apply, graphMetricMatrix_apply]; simp only [eq_comm]; ring
      rw [h1, invGraphMetricMatrix_mul_graphMetricMatrix, Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hHsum : (∑ i : Fin 2, ∑ j : Fin 2, ginv i j * H i j) = 1 := by
      have hgm := graphMeanCurvature_eq_sum hb_at
      rw [hH_eq] at hgm; dsimp [v] at hgm; rw [graphAreaElement_apply] at hgm
      have hv0 : (√(1 + ‖∇ b x‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (mul_left_cancel₀ hv0 (by simpa [ginv, H, graphHessianMatrix_apply] using hgm)).symm
    rw [hsplit, sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm, invGraphMetricForm_huiskenY_eq,
      htr, hHsum]; field_simp [hτ.ne']
  rw [htime, hsum_W, show ∀ a b c d : ℝ, d + (a - 2 * v⁻¹ * b - c) = a + (-2 * v⁻¹ * b) + (d - c) by
      intro _ _ _ _; ring, hhess_sum, hcross, hH_eq]
  field_simp [hτ.ne', hv_ne]; ring

/-- Pointwise Huisken monotonicity divergence identity for an entire 2D vertical graphical
translator `b : EuclideanSpace ℝ (Fin 2) → ℝ` (`IsEntireGraphicalTranslator e₃ b`): for every
center `x₀ : EuclideanSpace ℝ (Fin 3)`, `x : EuclideanSpace ℝ (Fin 2)`, and `t < t₀`, the
time derivative of `ρ(x, s) v_b(x)` plus the horizontal divergence of the Beltrami–translator flux
`W(x, t)` equals `-ρ(x, t) v_b(x) (H_b(x) + ⟪q(x, t), ν_b(x)⟫ / (2 (t₀ - t)))²`. -/
theorem huisken_divergence_identity_verticalTranslator
    {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) {t₀ t : ℝ} (ht : t < t₀) :
    let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) (1 : ℝ)
    let q : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun y s ↦ graphImmersion b y + s • e₃ - x₀
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun y s ↦ (4 * Real.pi * (t₀ - s))⁻¹ * Real.exp (-‖q y s‖ ^ 2 / (4 * (t₀ - s)))
    let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      WithLp.toLp 2 fun i ↦
        (∑ j : Fin 2, graphBeltramiMatrix (∇ b y) i j *
          fderiv ℝ (fun z ↦ ρ z t) y (EuclideanSpace.single j 1)) -
        ρ y t * ((∇ b y) i / graphAreaElement b y)
    deriv (fun s ↦ ρ x s * graphAreaElement b x) t +
        ∑ i : Fin 2, fderiv ℝ (fun y ↦ W y i) x (EuclideanSpace.single i 1) =
      -ρ x t * graphAreaElement b x *
        (graphMeanCurvature b x + ⟪q x t, graphUpwardNormal b x⟫_ℝ / (2 * (t₀ - t))) ^ 2 :=
  huisken_divergence_identity_aux hb x₀ x ht

end PointwiseDivergenceIdentity

section CutoffMonotonicity

private noncomputable def radialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)

private lemma radialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radialCutoff R x := Real.smoothTransition.nonneg _

private lemma radialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCutoff R x ≤ 1 := Real.smoothTransition.le_one _

private lemma contDiff_radialCutoff (R : ℝ) : ContDiff ℝ 1 (radialCutoff R) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

private lemma radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    linarith [(div_le_one (sq_pos_of_pos hR)).mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2)]

private lemma radialCutoff_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : √2 * R ≤ ‖x‖) : radialCutoff R x = 0 :=
  Real.smoothTransition.zero_of_nonpos <| by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ √2 * R) hx 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith [(le_div_iff₀ (sq_pos_of_pos hR)).mpr h1]

private lemma hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff R) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√2 * R))
    fun _ hx ↦ radialCutoff_eq_zero_of_le_norm hR <| by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; exact (not_le.mp hx).le

private lemma hasCompactSupport_fderiv_radialCutoff_apply {R : ℝ} (hR : 0 < R) (i : Fin 2) :
    HasCompactSupport (fun x ↦ fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1)) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√2 * R + 1))
    fun x hx ↦ by
      have hlt : √2 * R < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith [not_le.mp hx]
      have hev : radialCutoff R =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        exact radialCutoff_eq_zero_of_le_norm hR hy.le
      simp [hev.fderiv_eq]

private lemma exists_radialCutoff_deriv_bound :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧ ∀ {R : ℝ}, 0 < R →
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        |fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1)| ≤ C_cut / R := by
  obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * √2 * M, by positivity, fun {R} hR x i ↦ ?_⟩
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 - ‖y‖ ^ 2 / R ^ 2)
      (-(2 / R ^ 2) • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 - ‖y‖ ^ 2 / R ^ 2) =
        fun y ↦ 2 - (R ^ 2)⁻¹ * ‖y‖ ^ 2 by ext y; ring]
    exact (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
      (R ^ 2)⁻¹).fun_neg.const_add 2).congr_fderiv
      (by ext v; simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring)
  rw [show radialCutoff R = fun y ↦ Real.smoothTransition (2 - ‖y‖ ^ 2 / R ^ 2) from rfl,
    hf.smoothTransition.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rcases lt_or_ge ‖x‖ R with hxR | _
  · have hlt := (div_lt_one (sq_pos_of_pos hR)).mpr
      (pow_lt_pow_left₀ hxR (norm_nonneg x) two_ne_zero)
    rw [Real.smoothTransition.deriv_of_one_le (by linarith), zero_mul, abs_zero]; positivity
  · rcases lt_or_ge (√2 * R) ‖x‖ with hxr | hxr
    · have h1 := pow_lt_pow_left₀ hxr (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
      have harg : 2 - ‖x‖ ^ 2 / R ^ 2 < 0 := by linarith [(lt_div_iff₀ (sq_pos_of_pos hR)).mpr h1]
      rw [Real.smoothTransition.deriv_of_nonpos harg.le, zero_mul, abs_zero]; positivity
    · have hinner : |⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ √2 * R :=
        (abs_real_inner_le_norm x (EuclideanSpace.single i (1 : ℝ))).trans (by simpa using hxr)
      have hdM : |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (2 - ‖x‖ ^ 2 / R ^ 2)
      rw [abs_mul, abs_mul, abs_of_neg (neg_lt_zero.mpr (by positivity : 0 < 2 / R ^ 2)), neg_neg]
      calc _ ≤ M * (2 / R ^ 2 * (√2 * R)) := by gcongr
        _ = 2 * √2 * M / R := by field_simp [hR.ne']

private lemma integrable_radialCutoff_mul {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ radialCutoff R x * g x) :=
  ((contDiff_radialCutoff R).continuous.mul hg).integrable_of_hasCompactSupport
    (hasCompactSupport_radialCutoff hR).mul_right

private lemma integrable_fderiv_radialCutoff_mul {R : ℝ} (hR : 0 < R) (i : Fin 2)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) * g x) :=
  ((((contDiff_radialCutoff R).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
    hg).integrable_of_hasCompactSupport (hasCompactSupport_fderiv_radialCutoff_apply hR i).mul_right

private lemma beltramiTranslatorFlux_uniform_bound
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {C_g C_b : ℝ} (hb : ContDiff ℝ ∞ b)
    (hb_grad : ∀ x, ‖∇ b x‖ ≤ C_g * (1 + ‖x‖)) (hb_bound : ∀ x, |b x| ≤ C_b * (1 + ‖x‖ ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ t₂ : ℝ} (_ht₁₂ : t₁ ≤ t₂) (ht₂₀ : t₂ < t₀) :
    ∃ K_W : ℝ, 0 ≤ K_W ∧ ∀ t ∈ Icc t₁ t₂, ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      |beltramiTranslatorFlux b x₀ t₀ x t i| ≤
        K_W * (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2) := by
  have hCg : 0 ≤ C_g := by simpa using (norm_nonneg (∇ b 0)).trans (hb_grad 0)
  have hCb : 0 ≤ C_b := by simpa using (abs_nonneg (b 0)).trans (hb_bound 0)
  have hb_diff := hb.differentiable (by simp)
  set T := max |t₁| |t₂|; set x₀' := horizontalProj x₀; set z₀ := x₀ (Fin.last 2)
  set A₁ := 1 + ‖x₀'‖; set A₂ := C_b + T + |z₀|
  set K_Y := A₁ + A₂ * C_g; set K_B := 2 * (1 + C_g)
  set P := (4 * Real.pi * (t₀ - t₂))⁻¹; set Q := (2 * (t₀ - t₂))⁻¹
  refine ⟨P * (8 * K_B * Q * (4 * K_Y) + 1), by positivity, fun t ht x i ↦ ?_⟩
  have ht0 : t < t₀ := lt_of_le_of_lt ht.2 ht₂₀
  have hτ : 0 < t₀ - t := sub_pos.mpr ht0; have hτ₀ : 0 < t₀ - t₁ := by linarith [ht.1]
  set E := Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - x₀'‖ ^ 2)
  have ht_abs : |t| ≤ T := abs_le.mpr ⟨by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|, ht.1],
    by linarith [le_abs_self t₂, le_max_right |t₁| |t₂|, ht.2]⟩
  have hpow (k n : ℕ) (hk : k ≤ n) : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ n := by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact (pow_le_one₀ (norm_nonneg x) hx).trans (by linarith [pow_nonneg (norm_nonneg x) n])
    · exact (pow_le_pow_right₀ hx.le hk).trans (by linarith)
  have hrho_nn : 0 ≤ huiskenRho b x₀ t₀ x t := mul_nonneg (by positivity) (Real.exp_pos _).le
  have hrho_le : huiskenRho b x₀ t₀ x t ≤ P * E := by
    refine mul_le_mul (by dsimp [P]; gcongr; linarith [ht.2]) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hsq : ‖x - x₀'‖ ^ 2 ≤ ‖huiskenQ b x₀ x t‖ ^ 2 := by
      rw [norm_sq_huiskenQ]; linarith [sq_nonneg (b x + t - z₀)]
    have hdiv := (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by linarith [ht.1] : 4 * (t₀ - t) ≤ 4 * (t₀ - t₁))).trans
      (div_le_div_of_nonneg_right hsq (by positivity))
    rw [neg_div, show -(4 * (t₀ - t₁))⁻¹ * ‖x - x₀'‖ ^ 2 = -(‖x - x₀'‖ ^ 2 / (4 * (t₀ - t₁))) by
      ring]; exact neg_le_neg hdiv
  have hcoord_v (l : Fin 2) : |(∇ b x) l| ≤ graphAreaElement b x :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ b x) l :
      |(∇ b x) l| ≤ ‖∇ b x‖).trans <|
      (Real.le_sqrt_of_sq_le (by linarith)).trans_eq (graphAreaElement_apply b x).symm
  have hB_le (j : Fin 2) : |graphBeltramiMatrix (∇ b x) i j| ≤ K_B * (1 + ‖x‖) := by
    have hv_pos := graphAreaElement_pos b x
    have hsq : √(1 + ‖∇ b x‖ ^ 2) ≤ 1 + ‖∇ b x‖ :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [norm_nonneg (∇ b x)]⟩
    have hv_le : graphAreaElement b x ≤ (1 + C_g) * (1 + ‖x‖) := by
      rw [graphAreaElement_apply]; linarith [hb_grad x, norm_nonneg x]
    rw [graphBeltramiMatrix_apply, ← graphAreaElement_apply]
    have h1 : |graphAreaElement b x * if i = j then 1 else 0| ≤ graphAreaElement b x := by
      rw [abs_mul, abs_of_pos hv_pos]; split_ifs
      · simp
      · rw [abs_zero, mul_zero]; exact hv_pos.le
    have h2 : |(∇ b x) i * (∇ b x) j / graphAreaElement b x| ≤ graphAreaElement b x := by
      rw [abs_div, abs_mul, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
      exact mul_le_mul (hcoord_v i) (hcoord_v j) (abs_nonneg _) hv_pos.le
    calc _ ≤ 2 * graphAreaElement b x := (abs_sub _ _).trans (by linarith)
      _ ≤ K_B * (1 + ‖x‖) := by dsimp [K_B]; linarith
  have hY_le (j : Fin 2) : |huiskenY b x₀ x t j| ≤ 4 * K_Y * (1 + ‖x‖ ^ 3) := by
    have hnorm : |huiskenY b x₀ x t j| ≤ ‖x - x₀'‖ + |b x + t - z₀| * ‖∇ b x‖ :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (huiskenY b x₀ x t) j :
        |huiskenY b x₀ x t j| ≤ ‖huiskenY b x₀ x t‖).trans <|
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
    have hx_le : ‖x - x₀'‖ ≤ A₁ * (1 + ‖x‖) := by
      nlinarith [norm_sub_le x x₀', norm_nonneg x, norm_nonneg x₀']
    have hq3_le : |b x + t - z₀| ≤ A₂ * (1 + ‖x‖ ^ 2) := by
      have hT : 0 ≤ T := (abs_nonneg t₁).trans (le_max_left _ _)
      have h1 : |b x + t - z₀| ≤ |b x| + |t| + |z₀| :=
        (abs_sub _ _).trans (by linarith [abs_add_le (b x) t])
      nlinarith [hb_bound x, ht_abs, abs_nonneg z₀, sq_nonneg ‖x‖]
    have h13 : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 3) := by
      have h := hpow 1 3 (by omega); simp only [pow_one] at h
      linarith [pow_nonneg (norm_nonneg x) 3]
    have hprod : (1 + ‖x‖ ^ 2) * (1 + ‖x‖) ≤ 4 * (1 + ‖x‖ ^ 3) := by
      have ha := hpow 1 3 (by omega); have hb2 := hpow 2 3 (by omega); simp only [pow_one] at ha
      linarith [show (1 + ‖x‖ ^ 2) * (1 + ‖x‖) = 1 + ‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ 3 by ring]
    have h3nn : 0 ≤ 1 + ‖x‖ ^ 3 := by positivity
    calc _ ≤ A₁ * (1 + ‖x‖) + (A₂ * C_g) * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖)) :=
          hnorm.trans (add_le_add hx_le ((mul_le_mul hq3_le (hb_grad x) (norm_nonneg _)
            (by positivity)).trans_eq (by ring)))
      _ ≤ A₁ * (2 * (1 + ‖x‖ ^ 3)) + A₂ * C_g * (4 * (1 + ‖x‖ ^ 3)) := by gcongr
      _ ≤ 4 * K_Y * (1 + ‖x‖ ^ 3) := by
          dsimp [K_Y]; nlinarith [mul_nonneg (by positivity : 0 ≤ A₁) h3nn]
  have hpoly13 : (1 + ‖x‖) * (1 + ‖x‖ ^ 3) ≤ 4 * (1 + ‖x‖ ^ 4) := by
    have ha := hpow 1 4 (by omega); have hb3 := hpow 3 4 (by omega); simp only [pow_one] at ha
    linarith [show (1 + ‖x‖) * (1 + ‖x‖ ^ 3) = 1 + ‖x‖ + ‖x‖ ^ 3 + ‖x‖ ^ 4 by ring,
      pow_nonneg (norm_nonneg x) 4]
  have hterm (j : Fin 2) : |graphBeltramiMatrix (∇ b x) i j *
        fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single j 1)| ≤
      K_B * Q * (4 * K_Y) * (4 * (1 + ‖x‖ ^ 4)) * P * E := by
    rw [abs_mul, fderiv_huiskenRho_space_apply (hb_diff x) x₀ ht0 j, abs_div, abs_mul, abs_neg,
      abs_of_nonneg hrho_nn, abs_of_pos (by positivity : 0 < 2 * (t₀ - t)), div_eq_mul_inv]
    have hinv2 : (2 * (t₀ - t))⁻¹ ≤ Q := by dsimp [Q]; gcongr; linarith [ht.2]
    have hfrho : huiskenRho b x₀ t₀ x t * |huiskenY b x₀ x t j| * (2 * (t₀ - t))⁻¹ ≤
        Q * (4 * K_Y * (1 + ‖x‖ ^ 3)) * (P * E) :=
      (mul_le_mul (mul_le_mul hrho_le (hY_le j) (abs_nonneg _) (by positivity)) hinv2
        (by positivity) (by positivity)).trans_eq (by ring)
    calc _ ≤ (K_B * (1 + ‖x‖)) * (Q * (4 * K_Y * (1 + ‖x‖ ^ 3)) * (P * E)) :=
          mul_le_mul (hB_le j) hfrho (by positivity) (by positivity)
      _ = K_B * Q * (4 * K_Y) * ((1 + ‖x‖) * (1 + ‖x‖ ^ 3)) * P * E := by ring
      _ ≤ K_B * Q * (4 * K_Y) * (4 * (1 + ‖x‖ ^ 4)) * P * E := by gcongr
  have h1 : |∑ j : Fin 2, graphBeltramiMatrix (∇ b x) i j *
        fderiv ℝ (fun y ↦ huiskenRho b x₀ t₀ y t) x (EuclideanSpace.single j 1)| ≤
      2 * (K_B * Q * (4 * K_Y) * (4 * (1 + ‖x‖ ^ 4)) * P * E) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
  have h2 : |huiskenRho b x₀ t₀ x t * ((∇ b x) i / graphAreaElement b x)| ≤
      P * (1 + ‖x‖ ^ 4) * E := by
    have hpi_v : |(∇ b x) i / graphAreaElement b x| ≤ 1 := by
      rw [abs_div, abs_of_pos (graphAreaElement_pos b x), div_le_one (graphAreaElement_pos b x)]
      exact hcoord_v i
    rw [abs_mul, abs_of_nonneg hrho_nn]
    calc _ ≤ (P * E) * 1 := mul_le_mul hrho_le hpi_v (abs_nonneg _) (by positivity)
      _ ≤ (P * E) * (1 + ‖x‖ ^ 4) := mul_le_mul_of_nonneg_left
          (by linarith [pow_nonneg (norm_nonneg x) 4])
          (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = P * (1 + ‖x‖ ^ 4) * E := by ring
  exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma continuous_huiskenTimeDeriv_mul_area {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb_cd : ContDiff ℝ ∞ b) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ t : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      huiskenTimeDeriv b x₀ t₀ x t * graphAreaElement b x) := by
  have hb_c := (hb_cd.differentiable (by simp)).continuous
  have hq : Continuous (fun x ↦ ‖huiskenQ b x₀ x t‖ ^ 2) := by
    rw [show (fun x ↦ ‖huiskenQ b x₀ x t‖ ^ 2) = fun x ↦
        ‖x - horizontalProj x₀‖ ^ 2 + (b x + t - x₀ (Fin.last 2)) ^ 2 from
      funext fun x ↦ norm_sq_huiskenQ b x₀ x t]
    exact ((continuous_id.sub continuous_const).norm.pow 2).add
      (((hb_c.add continuous_const).sub continuous_const).pow 2)
  exact ((contDiff_huiskenRho_space hb_cd x₀).continuous.mul
    ((continuous_const.sub (((hb_c.add continuous_const).sub continuous_const).div_const _)).sub
      (hq.div_const _))).mul (continuous_graphAreaElement (continuous_gradient_of_contDiff hb_cd))

private lemma hasDerivAt_integral_cutoff_huiskenRho
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb_cd : ContDiff ℝ ∞ b)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂₀ : t₂ < t₀)
    {R : ℝ} (hR_pos : 0 < R) :
    ∀ t ∈ Icc t₁ t₂, HasDerivAt (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
        radialCutoff R x * (huiskenRho b x₀ t₀ x s * graphAreaElement b x))
      (∫ x : EuclideanSpace ℝ (Fin 2),
        radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x t * graphAreaElement b x)) t := by
  have hb_c := (hb_cd.differentiable (by simp)).continuous
  have harea_c := continuous_graphAreaElement (continuous_gradient_of_contDiff hb_cd)
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (√2 * R)
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun s x ↦ radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x s * graphAreaElement b x)
  let K_t := Icc (t₁ - 1) ((t₂ + t₀) / 2)
  have htau : ∀ p ∈ K_t ×ˢ K, 0 < t₀ - p.1 := fun p hp ↦ by linarith [hp.1.2]
  have hF'_cont : ContinuousOn (Function.uncurry F') (K_t ×ˢ K) := by
    have htau_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ t₀ - p.1) (K_t ×ˢ K) :=
      (continuous_const.sub continuous_fst).continuousOn
    have hq_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ‖huiskenQ b x₀ p.2 p.1‖ ^ 2) (K_t ×ˢ K) := by
      rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖huiskenQ b x₀ p.2 p.1‖ ^ 2) =
          fun p ↦ ‖p.2 - horizontalProj x₀‖ ^ 2 + (b p.2 + p.1 - x₀ (Fin.last 2)) ^ 2 from
        funext fun p ↦ norm_sq_huiskenQ b x₀ p.2 p.1]
      exact (((continuous_snd.sub continuous_const).norm.pow 2).add
        ((((hb_c.comp continuous_snd).add continuous_fst).sub continuous_const).pow 2)).continuousOn
    have hrho_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        huiskenRho b x₀ t₀ p.2 p.1) (K_t ×ˢ K) :=
      (((continuousOn_const.mul htau_c).inv₀ fun p hp ↦ mul_ne_zero (by positivity)
        (htau p hp).ne').mul (Real.continuous_exp.comp_continuousOn
        (hq_c.neg.div (continuousOn_const.mul htau_c) fun p hp ↦
          mul_ne_zero (by norm_num) (htau p hp).ne')))
    have hfac_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (t₀ - p.1)⁻¹ - (b p.2 + p.1 - x₀ (Fin.last 2)) / (2 * (t₀ - p.1)) -
          ‖huiskenQ b x₀ p.2 p.1‖ ^ 2 / (4 * (t₀ - p.1) ^ 2)) (K_t ×ˢ K) :=
      ((htau_c.inv₀ fun p hp ↦ (htau p hp).ne').sub
        ((((hb_c.comp continuous_snd).add continuous_fst).sub continuous_const).continuousOn.div
          (continuousOn_const.mul htau_c) fun p hp ↦ mul_ne_zero (by norm_num) (htau p hp).ne')).sub
        (hq_c.div (continuousOn_const.mul (htau_c.pow 2)) fun p hp ↦
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (htau p hp).ne'))
    exact (((contDiff_radialCutoff R).continuous.comp continuous_snd).continuousOn.mul
      ((hrho_c.mul hfac_c).mul (harea_c.comp continuous_snd).continuousOn))
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn
    ⟨(t₁, 0), ⟨by linarith, by linarith⟩, by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_zero]; positivity⟩ hF'_cont.norm
  let M_F : ℝ := max 0 ‖Function.uncurry F' p_max‖
  have hbound_all : ∀ s ∈ Ioo (t₁ - 1) ((t₂ + t₀) / 2), ∀ x,
      ‖F' s x‖ ≤ K.indicator (fun _ ↦ M_F) x := fun s hs x ↦ by
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (hp_max (show (s, x) ∈ K_t ×ˢ K from ⟨⟨hs.1.le, hs.2.le⟩, hx⟩)).trans (le_max_right _ _)
    · rw [Set.indicator_of_notMem hx]
      have hzero : radialCutoff R x = 0 := radialCutoff_eq_zero_of_le_norm hR_pos <| by
        dsimp [K] at hx; rw [Metric.mem_closedBall, dist_zero_right] at hx; exact (not_le.mp hx).le
      simp [F', hzero]
  have hbound_int : Integrable (K.indicator (fun _ : EuclideanSpace ℝ (Fin 2) ↦ M_F)) :=
    (integrableOn_const (hs := (isCompact_closedBall _ _).measure_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  intro t ht
  have hcont (s : ℝ) : Continuous (fun x ↦ huiskenRho b x₀ t₀ x s * graphAreaElement b x) :=
    (contDiff_huiskenRho_space hb_cd x₀).continuous.mul harea_c
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (Eventually.of_forall fun s ↦
      ((contDiff_radialCutoff R).continuous.mul (hcont s)).aestronglyMeasurable)
    (integrable_radialCutoff_mul hR_pos (hcont t))
    ((contDiff_radialCutoff R).continuous.mul
      (continuous_huiskenTimeDeriv_mul_area hb_cd x₀ t₀ t)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ hbound_all s hs x) hbound_int
    (Eventually.of_forall fun x s hs ↦ ((hasDerivAt_huiskenRho_time b x₀
      (by linarith [hs.2]) x).mul_const (graphAreaElement b x)).const_mul (radialCutoff R x))).2

private lemma integral_cutoff_mul_fderiv_flux {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb_cd : ContDiff ℝ ∞ b) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ t R : ℝ)
    (hR_pos : 0 < R) (i : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), radialCutoff R x *
        fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1) =
      -∫ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) *
          beltramiTranslatorFlux b x₀ t₀ x t i := by
  have hflux := contDiff_beltramiTranslatorFlux_coord hb_cd x₀ (t₀ := t₀) (t := t) i
  have h0 := integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
    ((contDiff_radialCutoff R).mul hflux) ((hasCompactSupport_radialCutoff hR_pos).mul_right)
    (EuclideanSpace.single i 1)
  have hprod (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ radialCutoff R y * beltramiTranslatorFlux b x₀ t₀ y t i) x
          (EuclideanSpace.single i 1) =
        fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) *
          beltramiTranslatorFlux b x₀ t₀ x t i +
        radialCutoff R x * fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x
          (EuclideanSpace.single i 1) := by
    have h1 := ((contDiff_radialCutoff R).differentiable one_ne_zero x).hasFDerivAt
    have h2 := (hflux.differentiable one_ne_zero x).hasFDerivAt
    rw [(h1.fun_mul h2).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae (Eventually.of_forall hprod),
    integral_add (integrable_fderiv_radialCutoff_mul hR_pos i hflux.continuous)
      (integrable_radialCutoff_mul hR_pos
        ((hflux.continuous_fderiv one_ne_zero).clm_apply continuous_const))] at h0
  linarith

private lemma integral_cutoff_timeDeriv_le {b : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hb : IsEntireGraphicalTranslator e3 b) (x₀ : EuclideanSpace ℝ (Fin 3))
    {t₀ t₁ t₂ t R C_cut K_W C_int : ℝ} (ht : t ∈ Icc t₁ t₂) (ht₂₀ : t₂ < t₀) (hR_pos : 0 < R)
    (hcut_deriv : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      |fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1)| ≤ C_cut / R)
    (hW_bound : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      |beltramiTranslatorFlux b x₀ t₀ x t i| ≤
        K_W * (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2))
    (hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2)))
    (hC_int : C_int = ∫ x : EuclideanSpace ℝ (Fin 2),
      (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x t * graphAreaElement b x) ≤
      (2 * C_cut * K_W * C_int) / R := by
  have hb_cd : ContDiff ℝ ∞ b := (isEntireGraphicalTranslator_iff.mp hb).2.1
  have ht0 : t < t₀ := lt_of_le_of_lt ht.2 ht₂₀
  have hpt_le (x : EuclideanSpace ℝ (Fin 2)) :
      radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x t * graphAreaElement b x) ≤
        -radialCutoff R x * ∑ i : Fin 2, fderiv ℝ
          (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1) := by
    have hdiv := huisken_divergence_identity_aux hb x₀ x ht0
    have hd_eq := ((hasDerivAt_huiskenRho_time b x₀ ht0 x).mul_const (graphAreaElement b x)).deriv
    have hrho_nn : 0 ≤ huiskenRho b x₀ t₀ x t := mul_nonneg (by positivity) (Real.exp_pos _).le
    have hnonpos : -huiskenRho b x₀ t₀ x t * graphAreaElement b x *
        (graphMeanCurvature b x +
          ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ / (2 * (t₀ - t))) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hrho_nn (graphAreaElement_pos b x).le, sq_nonneg
        (graphMeanCurvature b x + ⟪huiskenQ b x₀ x t, graphUpwardNormal b x⟫_ℝ / (2 * (t₀ - t)))]
    have hle_sum : deriv (fun s ↦ huiskenRho b x₀ t₀ x s * graphAreaElement b x) t ≤
        -∑ i : Fin 2, fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x
          (EuclideanSpace.single i 1) := by linarith
    calc _ = radialCutoff R x *
            deriv (fun s ↦ huiskenRho b x₀ t₀ x s * graphAreaElement b x) t := by rw [hd_eq]
      _ ≤ radialCutoff R x * (-∑ i : Fin 2, fderiv ℝ (fun y ↦
            beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1)) :=
            mul_le_mul_of_nonneg_left hle_sum (radialCutoff_nonneg R x)
      _ = _ := by ring
  have hint_F' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x t * graphAreaElement b x)) :=
    integrable_radialCutoff_mul hR_pos (continuous_huiskenTimeDeriv_mul_area hb_cd x₀ t₀ t)
  have hflux_int (i : Fin 2) : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      radialCutoff R x * fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x
        (EuclideanSpace.single i 1)) :=
    integrable_radialCutoff_mul hR_pos
      (((contDiff_beltramiTranslatorFlux_coord hb_cd x₀ (t₀ := t₀) (t := t) i).continuous_fderiv
        one_ne_zero).clm_apply
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦
          EuclideanSpace.single i (1 : ℝ)))
  have hsum_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -radialCutoff R x * ∑ i : Fin 2,
        fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1)) =
      fun x ↦ -(radialCutoff R x * fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t 0) x
        (EuclideanSpace.single 0 1) + radialCutoff R x * fderiv ℝ
          (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t 1) x (EuclideanSpace.single 1 1)) := by
    ext x; rw [Fin.sum_univ_two]; ring
  have hrhs_eq : (∫ x : EuclideanSpace ℝ (Fin 2), -radialCutoff R x * ∑ i : Fin 2,
          fderiv ℝ (fun y ↦ beltramiTranslatorFlux b x₀ t₀ y t i) x (EuclideanSpace.single i 1)) =
        ∑ i : Fin 2, ∫ x : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) *
            beltramiTranslatorFlux b x₀ t₀ x t i := by
    rw [hsum_eq, integral_neg, integral_add (hflux_int 0) (hflux_int 1), Fin.sum_univ_two,
      integral_cutoff_mul_fderiv_flux hb_cd x₀ t₀ t R hR_pos 0,
      integral_cutoff_mul_fderiv_flux hb_cd x₀ t₀ t R hR_pos 1]; ring
  have hterm_le (i : Fin 2) : (∫ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) *
        beltramiTranslatorFlux b x₀ t₀ x t i) ≤ (C_cut * K_W / R) * C_int := by
    refine (integral_mono (integrable_fderiv_radialCutoff_mul hR_pos i
      (contDiff_beltramiTranslatorFlux_coord hb_cd x₀ (t₀ := t₀) (t := t) i).continuous)
      (hint_dom.const_mul _) fun x ↦ ?_).trans_eq (by rw [integral_const_mul, ← hC_int])
    have h1 := le_abs_self (fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) *
      beltramiTranslatorFlux b x₀ t₀ x t i)
    rw [abs_mul] at h1
    exact (h1.trans (mul_le_mul (hcut_deriv x i) (hW_bound x i) (abs_nonneg _)
      ((abs_nonneg _).trans (hcut_deriv x i)))).trans_eq (by ring)
  exact (integral_mono hint_F' (hsum_eq ▸ ((hflux_int 0).add (hflux_int 1)).neg) hpt_le).trans <|
    hrhs_eq ▸ (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (by simp; ring)

private lemma cutoff_integral_diff_le {b : EuclideanSpace ℝ (Fin 2) → ℝ} {C_g C_b : ℝ}
    (hb : IsEntireGraphicalTranslator e3 b) (hb_grad : ∀ x, ‖∇ b x‖ ≤ C_g * (1 + ‖x‖))
    (hb_bound : ∀ x, |b x| ≤ C_b * (1 + ‖x‖ ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (ht₂₀ : t₂ < t₀) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧ ∀ {R : ℝ}, 1 ≤ R →
      (∫ x : EuclideanSpace ℝ (Fin 2),
          radialCutoff R x * (huiskenRho b x₀ t₀ x t₂ * graphAreaElement b x)) -
        (∫ x : EuclideanSpace ℝ (Fin 2),
          radialCutoff R x * (huiskenRho b x₀ t₀ x t₁ * graphAreaElement b x)) ≤ C_err / R := by
  have hb_cd : ContDiff ℝ ∞ b := (isEntireGraphicalTranslator_iff.mp hb).2.1
  obtain ⟨C_cut, _, hcut_deriv⟩ := exists_radialCutoff_deriv_bound
  obtain ⟨K_W, _, hW_bound⟩ :=
    beltramiTranslatorFlux_uniform_bound hb_cd hb_grad hb_bound x₀ ht₁₂.le ht₂₀
  have ha : 0 < (4 * (t₀ - t₁))⁻¹ := inv_pos.mpr (by linarith)
  have hint_dom : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2)) :=
    ((integrable_norm_pow_mul_exp_neg_mul_sq ha (horizontalProj x₀) 0).add
      (integrable_norm_pow_mul_exp_neg_mul_sq ha (horizontalProj x₀) 4)).congr
      (Eventually.of_forall fun x ↦ by simp [add_mul])
  let C_int := ∫ x : EuclideanSpace ℝ (Fin 2),
    (1 + ‖x‖ ^ 4) * Real.exp (-(4 * (t₀ - t₁))⁻¹ * ‖x - horizontalProj x₀‖ ^ 2)
  have hC_int : 0 ≤ C_int :=
    integral_nonneg fun x ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  refine ⟨(t₂ - t₁) * (2 * C_cut * K_W * C_int), by positivity, fun {R} hR ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hI_deriv := hasDerivAt_integral_cutoff_huiskenRho hb_cd x₀ ht₁₂ ht₂₀ hR_pos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      radialCutoff R x * (huiskenRho b x₀ t₀ x s * graphAreaElement b x))
    (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      radialCutoff R x * (huiskenTimeDeriv b x₀ t₀ x s * graphAreaElement b x))
    ht₁₂ (fun t ht ↦ (hI_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hI_deriv t (Ioo_subset_Icc_self ht))
  have hc_le := integral_cutoff_timeDeriv_le hb x₀ (Ioo_subset_Icc_self hc) ht₂₀ hR_pos
    (hcut_deriv hR_pos) (hW_bound c (Ioo_subset_Icc_self hc)) hint_dom rfl
  rw [hslope, div_le_iff₀ (sub_pos.mpr ht₁₂)] at hc_le; exact hc_le.trans_eq (by ring)

/-- **Huisken monotonicity for 2D entire vertical graphical translators of quadratic growth**:
if `b : EuclideanSpace ℝ (Fin 2) → ℝ` solves `IsEntireGraphicalTranslator e₃ b` with linear
gradient growth `‖∇ b x‖ ≤ C_g (1 + ‖x‖)` and quadratic height growth `|b x| ≤ C_b (1 + ‖x‖²)`,
then for every `x₀ : EuclideanSpace ℝ (Fin 3)` and `t₁ ≤ t₂ < t₀`,
`F_{x₀, t₀ - t₂}(X_b + t₂ e₃) ≤ F_{x₀, t₀ - t₁}(X_b + t₁ e₃)`. -/
theorem huiskenMonotone_verticalTranslator_of_growth
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} {C_g C_b : ℝ}
    (hb : IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b)
    (hb_grad : ∀ x, ‖∇ b x‖ ≤ C_g * (1 + ‖x‖))
    (hb_bound : ∀ x, |b x| ≤ C_b * (1 + ‖x‖ ^ 2))
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₀ : t₂ < t₀) :
    hypersurfaceGaussianF x₀ (t₀ - t₂)
      ((fun p ↦ p + t₂ • EuclideanSpace.single (Fin.last 2) (1 : ℝ)) ''
        Set.range (graphImmersion b)) ≤
      hypersurfaceGaussianF x₀ (t₀ - t₁)
        ((fun p ↦ p + t₁ • EuclideanSpace.single (Fin.last 2) (1 : ℝ)) ''
          Set.range (graphImmersion b)) := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · exact le_rfl
  have hb_cd : ContDiff ℝ ∞ b := (isEntireGraphicalTranslator_iff.mp hb).2.1
  have hb_diff := hb_cd.differentiable (by simp)
  have harea_c := continuous_graphAreaElement (continuous_gradient_of_contDiff hb_cd)
  have hint_t (t : ℝ) (ht : t < t₀) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        huiskenRho b x₀ t₀ x t * graphAreaElement b x) := by
    rw [show (fun x ↦ huiskenRho b x₀ t₀ x t * graphAreaElement b x) = fun x ↦
        (4 * Real.pi * (t₀ - t))⁻¹ *
          (Real.exp (-‖graphImmersion b x - (x₀ - t • e3)‖ ^ 2 / (4 * (t₀ - t))) *
            graphAreaElement b x) from funext fun x ↦ by
      dsimp [huiskenRho, huiskenQ]
      rw [show graphImmersion b x + t • e3 - x₀ = graphImmersion b x - (x₀ - t • e3) by abel]; ring]
    exact (integrable_exp_mul_graphAreaElement_of_linearGrad hb_diff hb_grad (x₀ - t • e3)
      (sub_pos.mpr ht)).const_mul _
  obtain ⟨C_err, _, hC_err⟩ := cutoff_integral_diff_le hb hb_grad hb_bound x₀ ht₁₂_lt ht₂₀
  have htend_t (t : ℝ) (ht : t < t₀) :
      Tendsto (fun n : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
          radialCutoff ((n : ℝ) + 1) x * (huiskenRho b x₀ t₀ x t * graphAreaElement b x))
        atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2),
          huiskenRho b x₀ t₀ x t * graphAreaElement b x)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ huiskenRho b x₀ t₀ x t * graphAreaElement b x)
      (fun n ↦ (integrable_radialCutoff_mul (by positivity : (0 : ℝ) < n + 1)
        ((contDiff_huiskenRho_space hb_cd x₀).continuous.mul harea_c)).aestronglyMeasurable)
      (hint_t t ht)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        have hrho_nn : 0 ≤ huiskenRho b x₀ t₀ x t := mul_nonneg (by positivity) (Real.exp_pos _).le
        have hv_nn : 0 ≤ graphAreaElement b x := (graphAreaElement_pos b x).le
        rw [Real.norm_of_nonneg (mul_nonneg (radialCutoff_nonneg _ _) (mul_nonneg hrho_nn hv_nn))]
        exact mul_le_of_le_one_left (mul_nonneg hrho_nn hv_nn) (radialCutoff_le_one _ _))
      (Eventually.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
        refine tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun n hn ↦ ?_
        have hnR : ‖x‖ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))
        dsimp only; rw [radialCutoff_eq_one_of_norm_le (by positivity) hnR, one_mul])
  have hle_diff : (∫ x, huiskenRho b x₀ t₀ x t₂ * graphAreaElement b x) -
      (∫ x, huiskenRho b x₀ t₀ x t₁ * graphAreaElement b x) ≤ 0 :=
    le_of_tendsto_of_tendsto ((htend_t t₂ ht₂₀).sub (htend_t t₁ (ht₁₂_lt.trans ht₂₀)))
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ hC_err (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hrep (t : ℝ) (ht : t < t₀) :
      hypersurfaceGaussianF x₀ (t₀ - t)
          ((fun p ↦ p + t • e3) '' Set.range (graphImmersion b)) =
        ENNReal.ofReal (∫ x, huiskenRho b x₀ t₀ x t * graphAreaElement b x) := by
    rw [hypersurfaceGaussianF_translate,
      hypersurfaceGaussianF_range_graphImmersion_eq_ofReal_integral hb_diff (x₀ - t • e3)
        (sub_pos.mpr ht) (integrable_exp_mul_graphAreaElement_of_linearGrad hb_diff hb_grad
          (x₀ - t • e3) (sub_pos.mpr ht))]
    congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [huiskenRho, huiskenQ]
    rw [show graphImmersion b x + t • e3 - x₀ = graphImmersion b x - (x₀ - t • e3) by abel]; ring
  change hypersurfaceGaussianF x₀ (t₀ - t₂)
      ((fun p ↦ p + t₂ • e3) '' Set.range (graphImmersion b)) ≤
    hypersurfaceGaussianF x₀ (t₀ - t₁)
      ((fun p ↦ p + t₁ • e3) '' Set.range (graphImmersion b))
  rw [hrep t₂ ht₂₀, hrep t₁ (ht₁₂_lt.trans ht₂₀)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CutoffMonotonicity

end PaperLib.GeometricFlow
