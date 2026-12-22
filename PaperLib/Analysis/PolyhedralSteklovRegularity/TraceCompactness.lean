/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multiplicative Sobolev Trace Inequalities, Compactness, and Dense Range on Lipschitz Domains

This module establishes the multiplicative Gagliardo--Ne\v{c}as Sobolev trace inequalities and the
global mapping properties of `TauCeti.W1p.frontierTrace` on bounded Lipschitz domains
`\Omega \subset \mathbb{R} \times E` into `L^2(\partial\Omega, \mu_{\partial\Omega})`:

1. Weighted Young and scale-invariant multiplicative trace inequalities on open right half-spaces
   `\mathbb{R}_+^a = \{(t, y) \in \mathbb{R} \times E : t > a\}` and `K`-Lipschitz epigraphs
   `\Omega_\varphi = \{(t, y) \in \mathbb{R} \times E : t > \varphi(y)\}`.
2. Finiteness, strict positivity (when `\Omega \ne \emptyset`), and infinite-dimensionality of
   `L^2(\partial\Omega, \mu_{\partial\Omega})` (when `\dim E \ge 1`).
3. Global multiplicative trace bound
   `\|\gamma_\Omega u\|_{L^2(\partial\Omega)} \le
   C \|u\|_{L^2(\Omega)}^{1/2} \|u\|_{H^1(\Omega)}^{1/2}`
   obtained by patching Lipschitz boundary charts, Rellich--Kondrachov interpolation compactness of
   `W1p.frontierTrace`, and dense range of `W1p.frontierTrace` in
   `L^2(\partial\Omega, \mu_{\partial\Omega})`.

## Main declarations

* `TauCeti.W1p.norm_halfSpaceTrace_sq_le_young`: weighted Young trace inequality on a half-space.
* `TauCeti.W1p.norm_halfSpaceTrace_sq_le_mul`, `TauCeti.W1p.norm_halfSpaceTrace_sq_le_mul_norm`,
  `TauCeti.W1p.norm_halfSpaceTrace_le_mul_rpow`: scale-invariant multiplicative half-space trace
  inequalities.
* `TauCeti.W1p.norm_normalEpigraphTrace_le_mul_rpow`: multiplicative Gagliardo--Ne\v{c}as trace
  inequality on a `K`-Lipschitz epigraph.
* `TauCeti.frontier_euclideanHausdorffMeasure_lt_top`,
  `TauCeti.isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith`,
  `TauCeti.frontier_nonempty_and_euclideanHausdorffMeasure_pos`,
  `TauCeti.not_finiteDimensional_lp_frontier`: finiteness, strict positivity, and infinite
  `L^2`-dimensionality of the frontier Hausdorff surface measure.
* `TauCeti.W1p.exists_norm_frontierTrace_le_mul_rpow`: global multiplicative Sobolev trace bound on
  a bounded Lipschitz domain.
* `TauCeti.W1p.isCompactOperator_frontierTrace`, `TauCeti.W1p.denseRange_frontierTrace`: compactness
  and dense range of `W1p.frontierTrace` on `H^1(\Omega)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Gradient InnerProductSpace
  NNReal

namespace TauCeti

/-! ### Multiplicative Gagliardo--Nečas trace bounds on half-spaces and epigraphs -/

section HalfSpaceAndEpigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_hyperplane_sq_le_young
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ y : E, (u (WithLp.toLp 2 (a, y))) ^ 2) ≤
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1},
        ε⁻¹ * (u x) ^ 2 + ε * ‖fderiv ℝ u x‖ ^ 2 := by
  set F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ε⁻¹ * (u x) ^ 2 + ε * ‖fderiv ℝ u x‖ ^ 2
  have hFc : Continuous F := (continuous_const.mul (hu.continuous.pow 2)).add
    (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).norm.pow 2))
  have hs : HasCompactSupport F :=
    (hsupp.comp_left (zero_pow two_ne_zero)).mul_left.add
      ((hsupp.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero)).mul_left
  have hint : Integrable F volume := hFc.integrable_of_hasCompactSupport hs
  have hprod : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hint.aestronglyMeasurable |>.mpr hint
  have hprodR : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z))
      ((volume.restrict (Ioi a)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hprod.integrableOn
  have hline (y : E) : (u (WithLp.toLp 2 (a, y))) ^ 2 ≤
      ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) := by
    have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
    have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    set g : ℝ → ℝ := fun t ↦ u (WithLp.toLp 2 (t, y))
    have hg1 : ContDiff ℝ 1 g := hu.comp hpath
    have hg2 : ContDiff ℝ 1 (fun t ↦ (g t) ^ 2) := hg1.pow 2
    have hg2s : HasCompactSupport (fun t ↦ (g t) ^ 2) :=
      (hsupp.comp_isClosedEmbedding he).comp_left (zero_pow two_ne_zero)
    have hdg2 : Integrable (fun t ↦ deriv (fun s ↦ (g s) ^ 2) t) volume :=
      (hg2.continuous_deriv le_rfl).integrable_of_hasCompactSupport hg2s.deriv
    have hd_chain (t : ℝ) : deriv g t =
        fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) := by
      have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, (0 : E))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp).deriv
    have hd_sq (t : ℝ) : deriv (fun s ↦ (g s) ^ 2) t = 2 * g t * deriv g t := by
      have hdt : HasDerivAt (fun s ↦ (g s) ^ 2) ((2 : ℕ) * (g t) ^ (2 - 1) * deriv g t) t :=
        HasDerivAt.pow ((hg1.differentiable one_ne_zero t).hasDerivAt) 2
      simpa [mul_assoc] using hdt.deriv
    calc (g a) ^ 2 = ∫ t in Ioi a, -deriv (fun s ↦ (g s) ^ 2) t := by
          rw [integral_neg, hg2s.integral_Ioi_deriv_eq hg2 a, neg_neg]
      _ ≤ ∫ t in Ioi a, F (WithLp.toLp 2 (t, y)) := by
          refine integral_mono hdg2.neg.integrableOn
            ((hFc.comp he.continuous).integrable_of_hasCompactSupport
              (hs.comp_isClosedEmbedding he)).integrableOn fun t ↦ ?_
          rw [hd_sq t]
          have hb := (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
          simp only [WithLp.norm_toLp_fst, norm_one, mul_one, Real.norm_eq_abs, ← hd_chain t] at hb
          have habs : -(2 * g t * deriv g t) ≤ 2 * |g t| * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ :=
            (neg_le_abs _).trans <| by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; gcongr
          have hexp : ε⁻¹ * (|g t| - ε * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖) ^ 2 =
              ε⁻¹ * (g t) ^ 2 - 2 * |g t| * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ +
                ε * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ 2 := by
            have hga2 : |g t| ^ 2 = (g t) ^ 2 := sq_abs _
            field_simp [hε.ne']; nlinarith [hga2]
          exact habs.trans <| by
            linarith [mul_nonneg (inv_nonneg.2 hε.le)
              (sq_nonneg (|g t| - ε * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖))]
  calc (∫ y : E, (u (WithLp.toLp 2 (a, y))) ^ 2)
      ≤ ∫ y : E, ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hprodR.integral_prod_right (Eventually.of_forall hline)
    _ = ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, F x := by
        rw [← integral_prod_symm _ hprodR, Measure.restrict_prod_eq_prod_univ, Set.prod_univ]
        simpa only [Measure.volume_eq_prod, Set.preimage_ofPred_eq, WithLp.ofLp_toLp, Set.Ioi]
          using (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
            (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F {x | a < (WithLp.ofLp x).1}

private lemma norm_hyperplaneTrace_ofTestFunction_sq_le_young (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 ≤
      ε⁻¹ * ‖W1p.value (W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2 +
      ε * ‖W1p.gradient (W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ))‖ ^ 2 := by
  let v := W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
    (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hu : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hv : W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top φ
  have hg : W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] ∇ φ := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφ := gradientTestFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞) φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have htr : ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 = ∫ y : E, (φ (WithLp.toLp 2 (a, y))) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <|
      (W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top a φ).mono
        fun _ hy ↦ by dsimp only; rw [hy, Real.norm_eq_abs, sq_abs]
  have hval_sq : ‖W1p.value v‖ ^ 2 =
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, (φ x) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    exact (integral_congr_ae (hv.mono fun _ hx ↦ by rw [hx])).trans
      (by rw [coe_normalHalfSpace]; rfl)
  have hgrad_sq : ‖W1p.gradient v‖ ^ 2 =
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact (integral_congr_ae (hg.mono fun _ hx ↦ by rw [hx, norm_gradient_eq_norm_fderiv])).trans
      (by rw [coe_normalHalfSpace]; rfl)
  have hint1 : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦ (φ x) ^ 2)
      {x | a < (WithLp.ofLp x).1} volume :=
    ((hu.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero))).integrableOn
  have hint2 : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2)
      {x | a < (WithLp.ofLp x).1} volume :=
    (((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).norm.comp_left (zero_pow two_ne_zero))).integrableOn
  have key := integral_hyperplane_sq_le_young hu φ.hasCompactSupport a hε
  rwa [integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul, ← hval_sq, ← hgrad_sq, ← htr] at key

/-- **Weighted Young trace inequality on a half-space**: for every `\varepsilon > 0` and every
`u \in H^1(\mathbb{R}_+^a)`,
`\|\gamma_a u\|_{L^2(E)}^2 \le
\varepsilon^{-1} \|u\|_{L^2(\mathbb{R}_+^a)}^2 + \varepsilon \|\nabla u\|_{L^2(\mathbb{R}_+^a)}^2`.
-/
theorem W1p.norm_halfSpaceTrace_sq_le_young (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤
      ε⁻¹ * ‖W1p.value u‖ ^ 2 + ε * ‖W1p.gradient u‖ ^ 2 := by
  let R := W1p.restrictL (mu := volume) (p := 2) (le_top (a := normalHalfSpace (E := E) a))
  have hc0 : Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 ↦
      ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a w‖ ^ 2 := by
    simpa only [Real.rpow_two] using
      ((W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a).continuous.norm).rpow_const
        fun _ ↦ Or.inr zero_le_two
  have hc1 : Continuous fun w ↦ ‖W1p.value (R w)‖ ^ 2 := by
    simpa only [ContinuousLinearMap.comp_apply, Real.rpow_two] using
      ((W1p.value.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr zero_le_two
  have hc2 : Continuous fun w ↦ ‖W1p.gradient (R w)‖ ^ 2 := by
    simpa only [ContinuousLinearMap.comp_apply, Real.rpow_two] using
      ((W1p.gradient.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr zero_le_two
  have hwhole : ∀ w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2,
      ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a w‖ ^ 2 ≤
        ε⁻¹ * ‖W1p.value (R w)‖ ^ 2 + ε * ‖W1p.gradient (R w)‖ ^ 2 := fun w ↦
    (W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top).induction_on w
      (isClosed_le hc0 ((continuous_const.mul hc1).add (continuous_const.mul hc2)))
      (norm_hyperplaneTrace_ofTestFunction_sq_le_young a hε)
  simpa only [R, W1p.restrictL_extendByReflectionL, ← W1p.halfSpaceTrace_apply] using
    hwhole (W1p.extendByReflectionL a u)

/-- **Scale-invariant multiplicative half-space trace inequality**:
`\|\gamma_a u\|_{L^2(E)}^2 \le 2 \|u\|_{L^2(\mathbb{R}_+^a)} \|\nabla u\|_{L^2(\mathbb{R}_+^a)}`
for every `u \in H^1(\mathbb{R}_+^a)`. -/
theorem W1p.norm_halfSpaceTrace_sq_le_mul (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤
      2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (W1p.value u)) with hv0 | hvpos
  · have hu0 : u = 0 := W1p.ext_value <| by
      rw [norm_eq_zero.mp hv0.symm, map_zero]
    rw [hu0, map_zero, norm_zero, zero_pow two_ne_zero, map_zero,
      norm_zero, mul_zero, zero_mul]
  · rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient u)) with hg0 | hgpos
    · rw [← hg0, mul_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      have hy := W1p.norm_halfSpaceTrace_sq_le_young a (div_pos (sq_pos_of_pos hvpos) hδ) u
      rw [← hg0, zero_pow two_ne_zero, mul_zero, add_zero] at hy
      exact hy.trans_eq (by field_simp [(sq_pos_of_pos hvpos).ne', hδ.ne'])
    · refine (W1p.norm_halfSpaceTrace_sq_le_young a (div_pos hvpos hgpos) u).trans_eq ?_
      field_simp [hvpos.ne', hgpos.ne']; ring

/-- Multiplicative half-space trace bound in terms of `\|u\|_{L^2}` and `\|u\|_{H^1}`:
`\|\gamma_a u\|_{L^2(E)}^2 \le 2 \|u\|_{L^2(\mathbb{R}_+^a)} \|u\|_{H^1(\mathbb{R}_+^a)}`. -/
theorem W1p.norm_halfSpaceTrace_sq_le_mul_norm (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖u‖ :=
  (W1p.norm_halfSpaceTrace_sq_le_mul a u).trans
    (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by positivity))

/-- Square-root interpolation form of the multiplicative half-space trace bound:
`\|\gamma_a u\|_{L^2(E)} \le \sqrt{2} \|u\|_{L^2(\mathbb{R}_+^a)}^{1/2} \|u\|_{H^1}^{1/2}`. -/
theorem W1p.norm_halfSpaceTrace_le_mul_rpow (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ≤
      Real.sqrt 2 * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  have hsq := (Real.sqrt_le_sqrt_iff (by positivity)).2 (W1p.norm_halfSpaceTrace_sq_le_mul_norm a u)
  calc ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖
      = Real.sqrt (‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * ‖W1p.value u‖ * ‖u‖) := hsq
    _ = Real.sqrt 2 * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]

/-- **Multiplicative Gagliardo--Nečas trace bound on a `K`-Lipschitz epigraph**:
`\|\gamma_\varphi u\|_{L^2(E)} \le
\sqrt{2(1 + K)} \|u\|_{L^2(\Omega_\varphi)}^{1/2} \|u\|_{H^1(\Omega_\varphi)}^{1/2}`
for every `u \in H^1(\Omega_\varphi)`. -/
theorem W1p.norm_normalEpigraphTrace_le_mul_rpow {φ : C(E, ℝ)} {K : ℝ≥0}
    (hφ : LipschitzWith K φ) (u : W1p volume (normalEpigraph φ) 2) :
    ‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u‖ ≤
      Real.sqrt (2 * (1 + K)) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  let v := W1p.normalEpigraphEquivL hφ u
  have hmp : MeasurePreserving (graphFlattening φ φ.continuous).symm
      (volume.restrict (normalHalfSpace (E := E) 0)) (volume.restrict (normalEpigraph φ)) := by
    have hpre : ((normalHalfSpace (E := E) 0 : Opens _) : Set (WithLp 2 (ℝ × E))) =
        (graphFlattening φ φ.continuous).symm ⁻¹' (normalEpigraph φ : Set _) := by
      rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
      ext x; exact mem_normalHalfSpace 0 x
    exact hpre ▸ (measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
      (normalEpigraph φ).isOpen.measurableSet
  have hv_val : ‖W1p.value v‖ = ‖W1p.value u‖ := by
    rw [← Lp.norm_compMeasurePreserving (W1p.value u) hmp]
    exact congrArg norm <| Lp.ext <| (W1p.value_normalEpigraphEquivL_ae hφ u).trans
      (Lp.coeFn_compMeasurePreserving (W1p.value u) hmp).symm
  have hsq : ‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u‖ ^ 2 ≤
      2 * (1 + K) * ‖W1p.value u‖ * ‖u‖ := by
    rw [W1p.normalEpigraphTrace_apply]
    calc ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v‖ ^ 2
        ≤ 2 * ‖W1p.value v‖ * ‖v‖ := W1p.norm_halfSpaceTrace_sq_le_mul_norm 0 v
      _ ≤ 2 * ‖W1p.value u‖ * ((1 + K) * ‖u‖) := by
          rw [hv_val]
          exact mul_le_mul_of_nonneg_left (W1p.norm_normalEpigraphEquivL_le hφ u) (by positivity)
      _ = 2 * (1 + K) * ‖W1p.value u‖ * ‖u‖ := by ring
  calc ‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u‖
      = Real.sqrt (‖W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (1 + K) * ‖W1p.value u‖ * ‖u‖) :=
        (Real.sqrt_le_sqrt_iff (by positivity)).2 hsq
    _ = Real.sqrt (2 * (1 + K)) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow]

end HalfSpaceAndEpigraph

/-! ### Global multiplicative trace bound, compactness, and dense range on Lipschitz domains -/

section FrontierTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **Finiteness of frontier Hausdorff surface measure**: for every bounded Lipschitz domain
`\Omega \subset \mathbb{R} \times E`, `\mu_{\partial\Omega}(\partial\Omega) < \infty`. -/
theorem frontier_euclideanHausdorffMeasure_lt_top
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    μHE[finrank ℝ E] (frontier (Ω : Set (WithLp 2 (ℝ × E)))) < (∞ : ℝ≥0∞) := by
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e x ⁻¹' normalCylinder (a x) (b x) :=
    fun y hy ↦ let ⟨x, hxt, hyC⟩ := mem_iUnion₂.1 (hcover hy); mem_iUnion₂.2 ⟨x, hxt, hy, hyC⟩
  refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le t _).trans_lt ?_)
  refine ENNReal.sum_lt_top.2 fun x hxt ↦
    (hchart x hxt).2.2.euclideanHausdorffMeasure_frontier_inter_le.trans_lt ?_
  have hball : normalGraphEmbedding (φ x) ⁻¹' normalCylinder (a x) (b x) ⊆ ball (0 : E) (b x) :=
    fun z hz ↦ by simpa [mem_ball, dist_zero_right] using (mem_normalCylinder.1 hz).2.2
  exact ENNReal.mul_lt_top (by finiteness)
    ((measure_mono hball).trans_lt (measure_ball_lt_top (μ := (volume : Measure E))))

/-- Normalized `(\dim E)`-dimensional Euclidean Hausdorff measure restricted to `\partial\Omega` is
a finite measure for every bounded Lipschitz domain `\Omega`. -/
theorem isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  isFiniteMeasure_restrict.2 (frontier_euclideanHausdorffMeasure_lt_top hΩ hb).ne

/-- **Nonemptiness and strict positivity of frontier Hausdorff measure** on a nonempty bounded
Lipschitz domain `\Omega \subset \mathbb{R} \times E`. -/
theorem frontier_nonempty_and_euclideanHausdorffMeasure_pos
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    (frontier (Ω : Set (WithLp 2 (ℝ × E)))).Nonempty ∧
      0 < μHE[finrank ℝ E] (frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by
  have hne_univ : (Ω : Set (WithLp 2 (ℝ × E))) ≠ univ := fun huniv ↦ by
    obtain ⟨R, hR⟩ := (huniv ▸ hb : IsBounded (univ : Set (WithLp 2 (ℝ × E)))).subset_ball 0
    have hmem : WithLp.toLp 2 (max R 0 + 1, (0 : E)) ∈ ball (0 : WithLp 2 (ℝ × E)) R :=
      hR (mem_univ _)
    simp only [mem_ball, dist_zero_right, WithLp.norm_toLp_fst, Real.norm_eq_abs] at hmem
    linarith [le_max_left R 0, le_max_right R 0, le_abs_self (max R 0 + 1)]
  have hfr : (frontier (Ω : Set (WithLp 2 (ℝ × E)))).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, hne_univ⟩
  refine ⟨hfr, ?_⟩
  obtain ⟨p, hp⟩ := hfr
  obtain ⟨e, φ, a, b, _, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).1
    (((Set.isLipschitzDomainWith_iff ..).1 hΩ).2 p hp)
  have hUopen : IsOpen (normalGraphEmbedding φ ⁻¹' normalCylinder a b) :=
    (isOpen_normalCylinder a b).preimage hc.lipschitzWith.normalGraphEmbedding.continuous
  have h0U : (0 : E) ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := by
    change normalGraphEmbedding φ 0 ∈ normalCylinder a b
    simp [hc.apply_zero, hc.toIsLipschitzChart.height_pos, hc.toIsLipschitzChart.radius_pos]
  exact (hUopen.measure_pos volume ⟨0, h0U⟩).trans_le
    (hc.volume_le_euclideanHausdorffMeasure_frontier_inter.trans (measure_mono inter_subset_left))

/-- **Infinite-dimensionality of `L^2(\partial\Omega, \mu_{\partial\Omega})`** for every nonempty
bounded Lipschitz domain `\Omega \subset \mathbb{R} \times E` when `\dim E \ge 1`. -/
theorem not_finiteDimensional_lp_frontier [Nontrivial E]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) := by
  obtain ⟨p, hp⟩ := (frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).1
  obtain ⟨e, φ, a, b, _, hc⟩ := (Set.isLipschitzDomainAtWith_iff ..).1
    (((Set.isLipschitzDomainWith_iff ..).1 hΩ).2 p hp)
  have hUopen : IsOpen (normalGraphEmbedding φ ⁻¹' normalCylinder a b) :=
    (isOpen_normalCylinder a b).preimage hc.lipschitzWith.normalGraphEmbedding.continuous
  have h0U : (0 : E) ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := by
    change normalGraphEmbedding φ 0 ∈ normalCylinder a b
    simp [hc.apply_zero, hc.toIsLipschitzChart.height_pos, hc.toIsLipschitzChart.radius_pos]
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUopen 0 h0U
  let B : ℕ → Set E := fun k ↦ ball (0 : E) (r / (k + 1)) \ closedBall (0 : E) (r / (k + 2))
  have hBU (k : ℕ) : B k ⊆ normalGraphEmbedding φ ⁻¹' normalCylinder a b := fun _ hy ↦
    hrU (ball_subset_ball (div_le_self hr.le (by linarith [k.cast_nonneg (α := ℝ)])) hy.1)
  have hBopen (k : ℕ) : IsOpen (B k) := isOpen_ball.sdiff isClosed_closedBall
  have hBne (k : ℕ) : (B k).Nonempty := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    obtain ⟨v, hv⟩ := exists_norm_eq E (by positivity : 0 ≤ (r / (k + 1) + r / (k + 2)) / 2)
    have hlt := div_lt_div_of_pos_left hr hk (by linarith : (k : ℝ) + 1 < k + 2)
    exact ⟨v, by rw [mem_ball, dist_zero_right, hv]; linarith,
      by rw [mem_closedBall, dist_zero_right, hv, not_le]; linarith⟩
  let patch := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  let A : ℕ → Set (WithLp 2 (ℝ × E)) := fun k ↦ patch ∩ (fun x ↦ (e x).snd) ⁻¹' B k
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (measurableSet_frontier_inter_preimage_normalCylinder _ e a b).inter
      (e.measurable_snd_apply (hBopen k).measurableSet)
  have hfinF := frontier_euclideanHausdorffMeasure_lt_top hΩ hb
  refine not_finiteDimensional_Lp_of_pairwise_disjoint hAmeas (fun k ↦ ?_) (fun k ↦ ?_) ?_
  · rw [Measure.restrict_apply (hAmeas k)]
    exact ((measure_mono inter_subset_right).trans_lt hfinF).ne
  · rw [Measure.restrict_apply (hAmeas k),
      inter_eq_left.2 (inter_subset_left.trans inter_subset_left)]
    have himg : (fun y ↦ e.symm (normalGraphEmbedding φ y)) '' B k ⊆ A k := by
      rintro _ ⟨y, hyB, rfl⟩
      have hmem : e.symm (normalGraphEmbedding φ y) ∈ patch := by
        change e.symm (normalGraphEmbedding φ y) ∈
          frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
        rw [← hc.image_boundaryParametrization]; exact ⟨y, hBU k hyB, rfl⟩
      exact ⟨hmem, by simpa using hyB⟩
    intro h0
    have h0' := measure_mono_null himg h0
    rw [hc.euclideanHausdorffMeasure_image_boundaryParametrization_eq_zero_iff] at h0'
    exact ((hBopen k).measure_pos volume (hBne k)).ne' h0'
  · intro j k hjk
    have hdisjB : Disjoint (B j) (B k) := by
      wlog hlt : j < k generalizing j k
      · exact (this hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
      refine Set.disjoint_left.2 fun y hyj hyk ↦ hyj.2 (ball_subset_closedBall ?_)
      have hjk' : (j : ℝ) + 2 ≤ k + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
      exact ball_subset_ball (div_le_div_of_nonneg_left hr.le (by positivity) hjk') hyk.1
    exact Set.disjoint_left.2 fun _ hxj hxk ↦ Set.disjoint_left.1 hdisjB hxj.2 hxk.2

private lemma norm_value_lipschitzChartLocalizeL_le {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω 2) :
    ‖W1p.value (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u)‖ ≤ M * ‖W1p.value u‖ := by
  let G := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  let loc := W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  let F := (Ω : Set (WithLp 2 (ℝ × E))).indicator (fun x ↦ (W1p.value u x) ^ 2)
  have hFi : Integrable F volume := (integrable_indicator_iff Ω.isOpen.measurableSet).2 <|
    (Lp.memLp (W1p.value u)).norm.integrable_sq.congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hme : MeasurableEmbedding e.symm := e.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hsq : ‖W1p.value loc‖ ^ 2 ≤ (M * ‖W1p.value u‖) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq, mul_pow,
      ← W1p.integral_value_sq_eq_norm_value_sq]
    have hcongr : ∫ z in (G : Set _), (W1p.value loc z) ^ 2 =
        ∫ z in (G : Set _), ((Ω : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)) ^ 2 :=
      integral_congr_ae <| (W1p.value_lipschitzChartLocalizeL_ae h hψ hM hψM hgM hs u).mono
        fun _ hz ↦ by dsimp only [loc]; rw [hz]
    rw [hcongr]
    have hFcomp : Integrable (fun z ↦ M ^ 2 * F (e.symm z)) volume :=
      (e.symm.measurePreserving.integrable_comp_emb hme).2 hFi |>.const_mul _
    calc ∫ z in (G : Set _),
          ((Ω : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)) ^ 2
        ≤ ∫ z in (G : Set _), M ^ 2 * F (e.symm z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hFcomp.integrableOn
            (ae_of_all _ fun z ↦ ?_)
          by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
          · simp only [F, indicator_of_mem hzΩ, smul_eq_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.2 (by rw [abs_of_nonneg hM]; exact hψM _ hzΩ)) (sq_nonneg _)
          · simp [F, hzΩ]
      _ ≤ ∫ z, M ^ 2 * F (e.symm z) := setIntegral_le_integral hFcomp (ae_of_all _ fun _ ↦
            mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
      _ = M ^ 2 * ∫ x in (Ω : Set _), (W1p.value u x) ^ 2 := by
          rw [integral_const_mul, e.symm.measurePreserving.integral_comp hme,
            integral_indicator Ω.isOpen.measurableSet]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private lemma norm_lipschitzChartFrontierTrace_le_chartTrace {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω 2) :
    ‖W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u‖ ≤
      (((L' + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / 2 : ℝ) *
        ‖W1p.lipschitzChartTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u‖ := by
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  have hm := e.measurable_snd_apply
  set g := W1p.lipschitzChartTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u
  set g' := Lp.LpToLpOfMeasureLeSMul (p := 2) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g
  set g'' := extendByZeroLpₗᵢ ℝ (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
    hpatch.nullMeasurableSet inter_subset_left
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ (e x).snd) (hm.measurePreserving _) g')
  have heq : W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u = g'' := by
    apply Lp.ext
    have hcomp : (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ (e x).snd) (hm.measurePreserving _) g' :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)]
          fun x ↦ g (e x).snd := by
      filter_upwards [Lp.coeFn_compMeasurePreserving g' (hm.measurePreserving _),
        ae_of_ae_map hm.aemeasurable (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
          h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g)] with x hx hx'
      rw [Lp.compMeasurePreservingₗᵢ_apply]; exact hx.trans hx'
    exact (W1p.lipschitzChartFrontierTrace_ae_eq ENNReal.ofNat_ne_top h hψ hM hψM hgM hs u).trans
      ((coeFn_extendByZeroLpₗᵢ ℝ hpatch.nullMeasurableSet inter_subset_left _).trans
        (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hpatch).1 hcomp))).symm
  have h1 : ‖g''‖ = ‖g'‖ := by
    dsimp only [g'']; rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  rw [heq, h1]
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num] at hop
  exact (Lp.LpToLpOfMeasureLeSMul (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le).le_opNorm g |>.trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg g))

/-- **Global multiplicative Sobolev trace inequality on bounded Lipschitz domains**: there exists a
constant `C \ge 0` such that
`\|\gamma_\Omega u\|_{L^2(\partial\Omega, \mu_{\partial\Omega})} \le
C \|u\|_{L^2(\Omega)}^{1/2} \|u\|_{H^1(\Omega)}^{1/2}`
for all `u \in H^1(\Omega)`. -/
theorem W1p.exists_norm_frontierTrace_le_mul_rpow
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C ≥ 0, ∀ u : W1p volume Ω 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ≤
        C * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ_data, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_data
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := fun x hx ↦ by
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let Ti := fun i ↦ W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i)
    (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hTeq : ∑ i, Ti i = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb :=
    W1p.eq_frontierTrace ENNReal.ofNat_ne_top hΩ hb (∑ i, Ti i) fun χ ↦
      W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hchart hψ hM
        (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  let Ksurf : ℝ := (((L + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / 2 : ℝ)
  have hKsurf : 0 ≤ Ksurf := by positivity
  let Ci : t → ℝ := fun i ↦
    Ksurf * Real.sqrt (2 * (1 + L)) * (M i) ^ (1 / 2 : ℝ) * (2 * M i) ^ (1 / 2 : ℝ)
  have hCi_nonneg (i : t) : 0 ≤ Ci i := mul_nonneg
    (mul_nonneg (mul_nonneg hKsurf (Real.sqrt_nonneg _)) (Real.rpow_nonneg (hM i) _))
    (Real.rpow_nonneg (by linarith [hM i]) _)
  refine ⟨∑ i, Ci i, Finset.sum_nonneg fun i _ ↦ hCi_nonneg i, fun u ↦ ?_⟩
  rw [← hTeq, sum_apply]
  refine (norm_sum_le Finset.univ fun i ↦ Ti i u).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let loc := W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h1 := norm_lipschitzChartFrontierTrace_le_chartTrace (hchart i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h2 : ‖W1p.lipschitzChartTrace ENNReal.ofNat_ne_top (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u‖ ≤
      Real.sqrt (2 * (1 + L)) * ‖W1p.value loc‖ ^ (1 / 2 : ℝ) * ‖loc‖ ^ (1 / 2 : ℝ) := by
    rw [W1p.lipschitzChartTrace_apply]
    exact W1p.norm_normalEpigraphTrace_le_mul_rpow (hchart i).lipschitzWith loc
  have h3 : ‖W1p.value loc‖ ^ (1 / 2 : ℝ) ≤ (M i) ^ (1 / 2 : ℝ) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (hM i) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_value_lipschitzChartLocalizeL_le (hchart i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u) (by positivity)
  have h4 : ‖loc‖ ^ (1 / 2 : ℝ) ≤ (2 * M i) ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by linarith [hM i]) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (W1p.norm_lipschitzChartLocalizeL_le (hchart i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u) (by positivity)
  have hMi_rpow : 0 ≤ (M i) ^ (1 / 2 : ℝ) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (hM i) _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc ‖Ti i u‖
      ≤ Ksurf * (Real.sqrt (2 * (1 + L)) * ‖W1p.value loc‖ ^ (1 / 2 : ℝ) *
          ‖loc‖ ^ (1 / 2 : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left h2 hKsurf)
    _ ≤ Ksurf * (Real.sqrt (2 * (1 + L)) *
          ((M i) ^ (1 / 2 : ℝ) * ‖W1p.value u‖ ^ (1 / 2 : ℝ)) *
          ((2 * M i) ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
          h4 (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) hMi_rpow)) hKsurf
    _ = Ci i * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by dsimp only [Ci]; ring

/-- **Compactness of the Sobolev boundary trace operator**
`W1p.frontierTrace : H^1(\Omega) \to L^2(\partial\Omega, \mu_{\partial\Omega})` on a bounded
Lipschitz domain `\Omega`. -/
theorem W1p.isCompactOperator_frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) := by
  obtain ⟨C, _, hC⟩ := W1p.exists_norm_frontierTrace_le_mul_rpow hΩ hb
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomainWith (p := 2) hΩ hb
  refine hK.of_norm_le_mul_rpow_mul_rpow
    (T₀ := (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap)
    (ContinuousLinearMap.id ℝ (W1p volume Ω 2))
    (T := (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).toLinearMap)
    (C := C) (θ := 1 / 2) (by norm_num) (by norm_num) fun u ↦ ?_
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, hsub]
    using hC u

/-- **Dense range of the Sobolev boundary trace operator**
`W1p.frontierTrace : H^1(\Omega) \to L^2(\partial\Omega, \mu_{\partial\Omega})` on a bounded
Lipschitz domain `\Omega`. -/
theorem W1p.denseRange_frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    DenseRange (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) := by
  let σ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hfin : IsFiniteMeasure σ := isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith hΩ hb
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hcoe : (LinearMap.range (T : W1p volume Ω 2 →ₗ[ℝ] Lp ℝ 2 σ) : Set (Lp ℝ 2 σ)) =
      Set.range T := by rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hfi : Integrable (f : WithLp 2 (ℝ × E) → ℝ) σ := (Lp.memLp f).integrable one_le_two
  have hsmul_int {u : WithLp 2 (ℝ × E) → ℝ} (hu : Continuous u) (hus : HasCompactSupport u) :
      Integrable (fun x ↦ u x • (f : WithLp 2 (ℝ × E) → ℝ) x) σ := by
    obtain ⟨C, hC⟩ := hu.norm.bddAbove_range_of_hasCompactSupport hus.norm
    exact hfi.bdd_smul C hu.aestronglyMeasurable (ae_of_all _ fun x ↦ hC (mem_range_self x))
  have htest (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
      ∫ x, φ x • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ = 0 := by
    let u := W1p.restrictL (p := 2) (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have horth : ⟪T u, f⟫_ℝ = 0 := hf (T u) ⟨u, rfl⟩
    rw [L2.inner_def] at horth; rw [← horth]
    refine integral_congr_ae ?_
    filter_upwards [W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae (p := 2) le_top φ)]
      with x hx
    change φ x * (f : WithLp 2 (ℝ × E) → ℝ) x = (f : WithLp 2 (ℝ × E) → ℝ) x * T u x
    rw [hx, mul_comm]
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ :=
    hb.isCompact_closure.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hcb (g : WithLp 2 (ℝ × E) →ᵇ ℝ) :
      ∫ x, g x • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ = 0 := by
    let h : WithLp 2 (ℝ × E) → ℝ := fun x ↦ χ x * g x
    have hcont : Continuous h := hχ.continuous.mul g.continuous
    have hcpt : HasCompactSupport h := hχc.mul_right
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    have hnorm1 : 0 < ∫ x, ‖(f : WithLp 2 (ℝ × E) → ℝ) x‖ ∂σ + 1 := by
      linarith [integral_nonneg (μ := σ) (f := fun x ↦ ‖(f : WithLp 2 (ℝ × E) → ℝ) x‖)
        (fun _ ↦ norm_nonneg _)]
    obtain ⟨φ, _, hφ⟩ := hcont.exists_testFunction_dist_le (Ω := ⊤) hcpt.isCompact subset_rfl
      one_pos (subset_univ _) (div_pos hε hnorm1)
    have hhg : ∫ x, g x • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ =
        ∫ x, h x • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ :=
      integral_congr_ae <| (ae_restrict_mem isClosed_frontier.measurableSet).mono fun x hxF ↦ by
        have hχx : χ x = 1 := interior_subset (hχ1 (frontier_subset_closure hxF))
        dsimp only [h]; rw [hχx, one_mul]
    rw [sub_zero, hhg, ← sub_zero (∫ x, h x • (f : _ → ℝ) x ∂σ), ← htest φ,
      ← integral_sub (hsmul_int hcont hcpt) (hsmul_int φ.continuous φ.hasCompactSupport)]
    simp_rw [← sub_smul]
    calc |∫ x, (h x - φ x) • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ|
        = ‖∫ x, (h x - φ x) • (f : WithLp 2 (ℝ × E) → ℝ) x ∂σ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖(h x - φ x) • (f : WithLp 2 (ℝ × E) → ℝ) x‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (ε / (∫ y, ‖(f : WithLp 2 (ℝ × E) → ℝ) y‖ ∂σ + 1)) *
            ‖(f : WithLp 2 (ℝ × E) → ℝ) x‖ ∂σ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hfi.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)
      _ = (ε / (∫ y, ‖(f : WithLp 2 (ℝ × E) → ℝ) y‖ ∂σ + 1)) *
            ∫ x, ‖(f : WithLp 2 (ℝ × E) → ℝ) x‖ ∂σ := integral_const_mul _ _
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ hnorm1]; nlinarith [hε]
  exact Lp.ext ((hfi.ae_eq_zero_of_forall_integral_smul_eq_zero hcb).trans
    (Lp.coeFn_zero ℝ 2 σ).symm)

end FrontierTrace

end TauCeti

end
