/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.EndpointEstimates
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multiplicative $L^p$ Trace Inequalities and Trace Compactness ($1 < p < \infty$)

Under standard Lean axioms, this module establishes weighted Young and multiplicative $L^p$
trace inequalities on half-spaces, Lipschitz epigraphs, and bounded Lipschitz domains for
$1 < p < \infty$, and deduces compactness of `TauCeti.W1p.frontierTrace` by $L^p$ interpolation.

## Main declarations

* `TauCeti.W1p.norm_halfSpaceTrace_rpow_le_young`: weighted Young trace inequality on a
  half-space for $1 < p < \infty$ and $\varepsilon > 0$.
* `TauCeti.W1p.norm_halfSpaceTrace_le_mul_rpow_of_one_lt`: multiplicative half-space trace bound
  `‖halfSpaceTrace hp a u‖ ≤ p^{1/p} ‖u‖_{L^p}^{1 - 1/p} ‖∇u‖_{L^p}^{1/p}`.
* `TauCeti.W1p.norm_halfSpaceTrace_le_mul_rpow_norm`: multiplicative half-space trace bound in
  terms of the full $W^{1,p}$ norm.
* `TauCeti.W1p.norm_normalEpigraphTrace_le_mul_rpow_of_one_lt`: multiplicative trace inequality on a
  $K$-Lipschitz epigraph.
* `TauCeti.W1p.exists_norm_frontierTrace_le`: global $W^{1,p}(\Omega) \to L^p(\partial\Omega)$
  trace bound for $1 \le p < \infty$.
* `TauCeti.W1p.exists_norm_frontierTrace_le_mul_rpow_of_one_lt`: global multiplicative trace
  inequality on a bounded Lipschitz domain for $1 < p < \infty$.
* `TauCeti.W1p.isCompactOperator_frontierTrace_of_one_lt`: compactness of
  `TauCeti.W1p.frontierTrace` ($1 < p < \infty$).

## References

* Emer Lopera, Nsoki Mavinga, Diana Sanchez, *Nonresonance for problems involving
  $(p,q)$-Laplacian equations with nonlinear perturbations*, arXiv:2507.08229 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal

namespace TauCeti.W1p

section MultiplicativeTrace

private lemma integral_Ioi_comp_rescale (F : ℝ → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi a, F (a + ε * (t - a)) = ε⁻¹ * ∫ s in Ioi a, F s := by
  have hi : ∀ c : ℝ, MeasurableSet (Ioi c) := fun _ ↦ measurableSet_Ioi
  rw [← integral_indicator (hi a), ← integral_indicator (hi a)]
  have h1 : ∫ t, (Ioi a).indicator (fun t ↦ F (a + ε * (t - a))) t =
      ∫ u, (Ioi 0).indicator (fun u ↦ F (a + ε * u)) u := by
    rw [← integral_add_right_eq_self _ a]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [indicator, mem_Ioi, lt_add_iff_pos_left, add_sub_cancel_right]
  have h2 : ∫ s, (Ioi a).indicator F s = ∫ v, (Ioi 0).indicator (fun v ↦ F (a + v)) v := by
    rw [← integral_add_right_eq_self _ a]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [indicator, mem_Ioi]
    split_ifs with h1 h2
    · rw [add_comm v a]
    · exact absurd (by linarith) h2
    · exact absurd (by linarith) h1
    · rfl
  rw [h1, h2, integral_indicator (hi 0), integral_indicator (hi 0),
    integral_comp_mul_left_Ioi (fun v ↦ F (a + v)) 0 hε, mul_zero, smul_eq_mul]

private lemma abs_rpow_le_integral_Ioi_young {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport g) (a : ℝ) {r : ℝ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    |g a| ^ r ≤
      ε⁻¹ * (r - 1) * (∫ t in Ioi a, |g t| ^ r) +
        ε ^ (r - 1) * (∫ t in Ioi a, |deriv g t| ^ r) := by
  let τ : ℝ → ℝ := fun t ↦ a + ε * (t - a)
  let h : ℝ → ℝ := g ∘ τ
  have hτ_cd : ContDiff ℝ 1 τ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hh_cd : ContDiff ℝ 1 h := hg.comp hτ_cd
  have hτ_emb : IsClosedEmbedding τ :=
    ({ toFun := τ, invFun := fun s ↦ a + ε⁻¹ * (s - a),
       left_inv := fun t ↦ by dsimp [τ]; field_simp; ring,
       right_inv := fun s ↦ by dsimp [τ]; field_simp; ring,
       continuous_toFun := hτ_cd.continuous,
       continuous_invFun := by fun_prop } : ℝ ≃ₜ ℝ).isClosedEmbedding
  have hh_supp : HasCompactSupport h := hsupp.comp_isClosedEmbedding hτ_emb
  have hderiv : ∀ t, deriv h t = ε * deriv g (τ t) := fun t ↦ by
    have hτd : HasDerivAt τ ε t := by
      have hd := (((hasDerivAt_id t).sub_const a).const_mul ε).const_add a
      simpa [τ] using hd
    rw [((hg.differentiable one_ne_zero _).hasDerivAt.comp t hτd).deriv, mul_comm]
  have key : |h a| ^ r ≤ ∫ t in Ioi a, (r - 1) * |h t| ^ r + |deriv h t| ^ r := by
    simpa only [Real.norm_eq_abs] using hh_cd.norm_rpow_le_integral_Ioi hh_supp a hr
  have ha0 : h a = g a := by simp [h, τ]
  rw [ha0] at key
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hF1_res : IntegrableOn (fun t ↦ |g (τ t)| ^ r) (Ioi a) :=
    ((hh_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hr0).integrable_of_hasCompactSupport
      (hh_supp.abs.rpow_const hr_ne)).integrableOn
  have hF2_res : IntegrableOn (fun t ↦ |deriv g (τ t)| ^ r) (Ioi a) := by
    have hcd : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
    exact (((hcd.comp hτ_cd.continuous).abs.rpow_const fun _ ↦
      Or.inr hr0).integrable_of_hasCompactSupport
      (hsupp.deriv.comp_isClosedEmbedding hτ_emb |>.abs.rpow_const hr_ne)).integrableOn
  have heq : (∫ t in Ioi a, (r - 1) * |h t| ^ r + |deriv h t| ^ r) =
      (r - 1) * (∫ t in Ioi a, |g (τ t)| ^ r) +
        ε ^ r * (∫ t in Ioi a, |deriv g (τ t)| ^ r) := by
    have hpt : ∀ t, (r - 1) * |h t| ^ r + |deriv h t| ^ r =
        (r - 1) * |g (τ t)| ^ r + ε ^ r * |deriv g (τ t)| ^ r := fun t ↦ by
      simp only [h, Function.comp_apply, hderiv, abs_mul, abs_of_pos hε,
        Real.mul_rpow hε.le (abs_nonneg _)]
    simp_rw [hpt]
    rw [integral_add (hF1_res.const_mul _) (hF2_res.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [heq, integral_Ioi_comp_rescale (fun t ↦ |g t| ^ r) a hε,
    integral_Ioi_comp_rescale (fun t ↦ |deriv g t| ^ r) a hε] at key
  have hpow : ε ^ r * (ε⁻¹ * ∫ t in Ioi a, |deriv g t| ^ r) =
      ε ^ (r - 1) * ∫ t in Ioi a, |deriv g t| ^ r := by
    rw [← mul_assoc, mul_comm (ε ^ r) ε⁻¹, ← Real.rpow_neg_one ε, ← Real.rpow_add hε,
      neg_add_eq_sub]
  rw [hpow] at key
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma integral_hyperplane_abs_rpow_le_young
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {r : ℝ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    (∫ y : E, |u (WithLp.toLp 2 (a, y))| ^ r) ≤
      ε⁻¹ * (r - 1) * (∫ x in {x : WithLp 2 (ℝ × E) | a < (WithLp.ofLp x).1}, |u x| ^ r) +
        ε ^ (r - 1) *
          (∫ x in {x : WithLp 2 (ℝ × E) | a < (WithLp.ofLp x).1}, ‖fderiv ℝ u x‖ ^ r) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  set F₁ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ |u x| ^ r
  set F₂ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ‖fderiv ℝ u x‖ ^ r
  have hF₁c : Continuous F₁ := hu.continuous.abs.rpow_const fun _ ↦ Or.inr hr0
  have hF₁s : HasCompactSupport F₁ := hsupp.abs.rpow_const hr_ne
  have hF₂c : Continuous F₂ :=
    (hu.continuous_fderiv (by simp)).norm.rpow_const fun _ ↦ Or.inr hr0
  have hF₂s : HasCompactSupport F₂ := (hsupp.fderiv ℝ).norm.rpow_const hr_ne
  have hi₁ : Integrable F₁ volume := hF₁c.integrable_of_hasCompactSupport hF₁s
  have hi₂ : Integrable F₂ volume := hF₂c.integrable_of_hasCompactSupport hF₂s
  have hp₁ : Integrable (fun z : ℝ × E ↦ F₁ (WithLp.toLp 2 z))
      (((volume : Measure ℝ).restrict (Ioi a)).prod (volume : Measure E)) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure E)) (Ioi a)]
    exact (((WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integrable_comp
      hi₁.aestronglyMeasurable).mpr hi₁).integrableOn
  have hp₂ : Integrable (fun z : ℝ × E ↦ F₂ (WithLp.toLp 2 z))
      (((volume : Measure ℝ).restrict (Ioi a)).prod (volume : Measure E)) := by
    rw [Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure E)) (Ioi a)]
    exact (((WithLp.volume_preserving_toLp (U := ℝ) (V := E)).integrable_comp
      hi₂.aestronglyMeasurable).mpr hi₂).integrableOn
  have hline : ∀ y : E, |u (WithLp.toLp 2 (a, y))| ^ r ≤
      ε⁻¹ * (r - 1) * (∫ t in Ioi a, F₁ (WithLp.toLp 2 (t, y))) +
        ε ^ (r - 1) * (∫ t in Ioi a, F₂ (WithLp.toLp 2 (t, y))) := by
    intro y
    have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
    have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    have h1d := abs_rpow_le_integral_Ioi_young (hu.comp hpath)
      (hsupp.comp_isClosedEmbedding he) a hr hε
    refine h1d.trans (add_le_add (le_of_eq rfl)
      (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ ?_ ?_) (by positivity)))
    · exact ae_of_all _ fun _ ↦ by positivity
    · exact ((hF₂c.comp he.continuous).integrable_of_hasCompactSupport
        (hF₂s.comp_isClosedEmbedding he)).integrableOn
    · refine ae_of_all _ fun t ↦ ?_
      have hp' : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y))
          (WithLp.toLp 2 (1, (0 : E))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      have hd : deriv (u ∘ fun s : ℝ ↦ WithLp.toLp 2 (s, y)) t =
          fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) :=
        ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp').deriv
      have hb := (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
      simp only [WithLp.norm_toLp_fst, norm_one, mul_one, Real.norm_eq_abs] at hb
      change |deriv (u ∘ fun s : ℝ ↦ WithLp.toLp 2 (s, y)) t| ^ r ≤ _
      rw [hd]
      exact Real.rpow_le_rpow (abs_nonneg _) hb hr0
  have hint : Integrable (fun y : E ↦
      ε⁻¹ * (r - 1) * (∫ t in Ioi a, F₁ (WithLp.toLp 2 (t, y))) +
        ε ^ (r - 1) * (∫ t in Ioi a, F₂ (WithLp.toLp 2 (t, y)))) volume :=
    (hp₁.integral_prod_right.const_mul _).add (hp₂.integral_prod_right.const_mul _)
  have hswap : ∀ (F : WithLp 2 (ℝ × E) → ℝ),
      Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z))
        (((volume : Measure ℝ).restrict (Ioi a)).prod (volume : Measure E)) →
      (∫ y : E, ∫ t in Ioi a, F (WithLp.toLp 2 (t, y))) =
        ∫ x in {x : WithLp 2 (ℝ × E) | a < (WithLp.ofLp x).1}, F x := by
    intro F hF
    rw [← integral_prod_symm _ hF,
      Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
        (ν := (volume : Measure E)) (Ioi a), Set.prod_univ]
    simpa only [Measure.volume_eq_prod, Set.preimage_ofPred_eq, WithLp.ofLp_toLp, Set.Ioi] using
      (WithLp.volume_preserving_toLp (U := ℝ) (V := E)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F
        {x | a < (WithLp.ofLp x).1}
  calc
    (∫ y : E, |u (WithLp.toLp 2 (a, y))| ^ r)
      ≤ ∫ y : E, ε⁻¹ * (r - 1) * (∫ t in Ioi a, F₁ (WithLp.toLp 2 (t, y))) +
          ε ^ (r - 1) * (∫ t in Ioi a, F₂ (WithLp.toLp 2 (t, y))) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hint (ae_of_all _ hline)
    _ = ε⁻¹ * (r - 1) * (∫ y : E, ∫ t in Ioi a, F₁ (WithLp.toLp 2 (t, y))) +
          ε ^ (r - 1) * (∫ y : E, ∫ t in Ioi a, F₂ (WithLp.toLp 2 (t, y))) := by
        rw [integral_add (hp₁.integral_prod_right.const_mul _)
          (hp₂.integral_prod_right.const_mul _), integral_const_mul, integral_const_mul]
    _ = _ := by rw [hswap F₁ hp₁, hswap F₂ hp₂]

private lemma norm_hyperplaneTrace_ofTestFunction_rpow_le_young (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖hyperplaneTrace hp a (ofTestFunctionₗ volume ⊤ p φ)‖ ^ p.toReal ≤
      ε⁻¹ * (p.toReal - 1) * ‖value ((restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤))
        (ofTestFunctionₗ volume ⊤ p φ))‖ ^ p.toReal +
      ε ^ (p.toReal - 1) * ‖gradient ((restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤))
        (ofTestFunctionₗ volume ⊤ p φ))‖ ^ p.toReal := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  let H := normalHalfSpace (E := E) a
  let v := (restrictL (le_top : H ≤ ⊤)) (ofTestFunctionₗ volume ⊤ p φ)
  have hv : value v =ᵐ[volume.restrict H] φ := by
    apply (value_restrictL_ae le_top _).trans
    rw [value_ofTestFunctionₗ]
    have hφ := testFunctionLp_apply_ae (mu := volume) p φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have hg : gradient v =ᵐ[volume.restrict H] ∇ (φ : WithLp 2 (ℝ × E) → ℝ) := by
    apply (gradient_restrictL_ae le_top _).trans
    rw [gradient_ofTestFunctionₗ]
    have hφ := gradientTestFunctionLp_apply_ae (mu := volume) p φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have htr : ‖hyperplaneTrace hp a (ofTestFunctionₗ volume ⊤ p φ)‖ ^ p.toReal =
      ∫ y : E, |φ (WithLp.toLp 2 (a, y))| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    refine integral_congr_ae ?_
    filter_upwards [hyperplaneTrace_ofTestFunction_apply_ae hp a φ] with y hy
    rw [hy, Real.norm_eq_abs]
  have hv_norm : ‖value v‖ ^ p.toReal = ∫ x in H, |φ x| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx, Real.norm_eq_abs]
  have hg_norm : ‖gradient v‖ ^ p.toReal =
      ∫ x in H, ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, norm_gradient_eq_norm_fderiv]
  have key := integral_hyperplane_abs_rpow_le_young (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport a hr hε
  have hH : {x : WithLp 2 (ℝ × E) | a < (WithLp.ofLp x).1} = H := Set.ext fun x ↦ by simp [H]
  rw [hH, ← hv_norm, ← hg_norm, ← htr] at key
  exact key

/-- **Weighted Young trace inequality on a half-space.** For `1 < p < ∞`, `a ∈ ℝ`, and `ε > 0`,
the `p`-th power of the `L^p(E)` norm of `halfSpaceTrace hp a u` is controlled by
`ε⁻¹ (p - 1) ‖u‖_{L^p(H)}^p + ε^{p - 1} ‖∇u‖_{L^p(H)}^p`. -/
theorem norm_halfSpaceTrace_rpow_le_young (_hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    ‖halfSpaceTrace hp a u‖ ^ p.toReal ≤
      ε⁻¹ * (p.toReal - 1) * ‖value u‖ ^ p.toReal +
        ε ^ (p.toReal - 1) * ‖gradient u‖ ^ p.toReal := by
  have hr0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  let R := restrictL (mu := volume) (p := p) (le_top : normalHalfSpace (E := E) a ≤ ⊤)
  have hc1 : Continuous fun w ↦ ε⁻¹ * (p.toReal - 1) * ‖value (R w)‖ ^ p.toReal :=
    continuous_const.mul <|
      by simpa only [ContinuousLinearMap.comp_apply] using
        ((value.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr hr0
  have hc2 : Continuous fun w ↦ ε ^ (p.toReal - 1) * ‖gradient (R w)‖ ^ p.toReal :=
    continuous_const.mul <|
      by simpa only [ContinuousLinearMap.comp_apply] using
        ((gradient.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr hr0
  have hwhole : ∀ w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p,
      ‖hyperplaneTrace hp a w‖ ^ p.toReal ≤
        ε⁻¹ * (p.toReal - 1) * ‖value (R w)‖ ^ p.toReal +
          ε ^ (p.toReal - 1) * ‖gradient (R w)‖ ^ p.toReal := by
    intro w
    refine (denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) hp).induction_on w ?_ ?_
    · exact isClosed_le ((hyperplaneTrace hp a).continuous.norm.rpow_const fun _ ↦ Or.inr hr0)
        (hc1.add hc2)
    · exact norm_hyperplaneTrace_ofTestFunction_rpow_le_young hp a hε
  simpa only [R, restrictL_extendByReflectionL, ← halfSpaceTrace_apply] using
    hwhole (extendByReflectionL a u)

/-- **Multiplicative trace inequality on a half-space.** For `1 < p < ∞`,
`‖halfSpaceTrace hp a u‖ ≤ p^{1/p} ‖u‖_{L^p(H)}^{1 - 1/p} ‖∇u‖_{L^p(H)}^{1/p}`. -/
theorem norm_halfSpaceTrace_le_mul_rpow_of_one_lt (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    ‖halfSpaceTrace hp a u‖ ≤
      p.toReal ^ p.toReal⁻¹ * ‖value u‖ ^ (1 - p.toReal⁻¹) *
        ‖gradient u‖ ^ p.toReal⁻¹ := by
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans hr1
  have hinv_pos : 0 < p.toReal⁻¹ := inv_pos.2 hr0
  have hsub_pos : 0 < 1 - p.toReal⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr1)
  set A : ℝ := ‖value u‖
  set B : ℝ := ‖gradient u‖
  rcases eq_or_lt_of_le (norm_nonneg (value u)) with hA | hA
  · have hv0 : value u = 0 := norm_le_zero_iff.mp hA.symm.le
    have hu0 : u = 0 := by
      apply ext_value
      rw [hv0, map_zero]
    have htr0 : ‖halfSpaceTrace hp a u‖ = 0 := by rw [hu0, map_zero, norm_zero]
    have hv0' : ‖value u‖ = 0 := by rw [hv0, norm_zero]
    dsimp [A]
    rw [htr0, hv0', Real.zero_rpow hsub_pos.ne', mul_zero, zero_mul]
  · rcases eq_or_lt_of_le (norm_nonneg (gradient u)) with hB | hB
    · have hB0 : ‖gradient u‖ = 0 := hB.symm
      have htr0 : ‖halfSpaceTrace hp a u‖ ^ p.toReal ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        rw [zero_add]
        have hε : 0 < δ⁻¹ * (p.toReal - 1) * A ^ p.toReal :=
          mul_pos (mul_pos (inv_pos.2 hδ) (sub_pos.2 hr1)) (Real.rpow_pos_of_pos hA _)
        have hy := norm_halfSpaceTrace_rpow_le_young hp1 hp a hε u
        have hBpow : ‖gradient u‖ ^ p.toReal = 0 := by rw [hB0, Real.zero_rpow hr0.ne']
        rw [hBpow, mul_zero, add_zero] at hy
        refine hy.trans_eq ?_
        change (δ⁻¹ * (p.toReal - 1) * A ^ p.toReal)⁻¹ * (p.toReal - 1) * A ^ p.toReal = δ
        have hAr : A ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
        have hr1' : p.toReal - 1 ≠ 0 := (sub_pos.2 hr1).ne'
        field_simp
      have htr_norm : ‖halfSpaceTrace hp a u‖ = 0 :=
        (Real.rpow_eq_zero (norm_nonneg _) hr0.ne').mp
          (le_antisymm htr0 (Real.rpow_nonneg (norm_nonneg _) _))
      have hBpow_inv : ‖gradient u‖ ^ p.toReal⁻¹ = 0 := by
        rw [hB0, Real.zero_rpow hinv_pos.ne']
      rw [htr_norm, hBpow_inv, mul_zero]
    · set ε : ℝ := A / B
      have hy := norm_halfSpaceTrace_rpow_le_young hp1 hp a (div_pos hA hB) u
      have hterm1 : ε⁻¹ * (p.toReal - 1) * A ^ p.toReal =
          (p.toReal - 1) * A ^ (p.toReal - 1) * B := by
        dsimp [ε]
        rw [inv_div, Real.rpow_sub hA p.toReal 1, Real.rpow_one]
        dsimp [A, B]
        field_simp
      have hterm2 : ε ^ (p.toReal - 1) * B ^ p.toReal = A ^ (p.toReal - 1) * B := by
        dsimp [ε]
        rw [Real.div_rpow hA.le hB.le, Real.rpow_sub hB p.toReal 1, Real.rpow_one]
        dsimp [A, B]
        field_simp
      have hpow : ‖halfSpaceTrace hp a u‖ ^ p.toReal ≤ p.toReal * A ^ (p.toReal - 1) * B := by
        have h1 : ε⁻¹ * (p.toReal - 1) * A ^ p.toReal + ε ^ (p.toReal - 1) * B ^ p.toReal =
            p.toReal * A ^ (p.toReal - 1) * B := by
          rw [hterm1, hterm2]
          ring
        exact hy.trans_eq h1
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow hinv_pos.le
      rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr0.ne', Real.rpow_one] at hroot
      refine hroot.trans_eq ?_
      dsimp [A, B]
      rw [Real.mul_rpow (by positivity) hB.le,
        Real.mul_rpow hr0.le (Real.rpow_nonneg hA.le _),
        ← Real.rpow_mul hA.le, show (p.toReal - 1) * p.toReal⁻¹ = 1 - p.toReal⁻¹ by
          field_simp]

/-- **Multiplicative trace inequality on a half-space in terms of the full `W^{1,p}` norm.** For
`1 < p < ∞`, `‖halfSpaceTrace hp a u‖ ≤ p^{1/p} ‖u‖_{L^p(H)}^{1 - 1/p} ‖u‖_{W^{1,p}(H)}^{1/p}`. -/
theorem norm_halfSpaceTrace_le_mul_rpow_norm (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞)) (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p) :
    ‖halfSpaceTrace hp a u‖ ≤
      p.toReal ^ p.toReal⁻¹ * ‖value u‖ ^ (1 - p.toReal⁻¹) * ‖u‖ ^ p.toReal⁻¹ :=
  (norm_halfSpaceTrace_le_mul_rpow_of_one_lt hp1 hp a u).trans (by gcongr; exact norm_gradient_le u)

/-- **Multiplicative trace inequality on a Lipschitz epigraph.** For `1 < p < ∞` and a
`K`-Lipschitz profile `φ`,
`‖normalEpigraphTrace hp hφ u‖ ≤ (p (1 + K))^{1/p} ‖u‖_{L^p}^{1 - 1/p} ‖u‖_{W^{1,p}}^{1/p}`. -/
theorem norm_normalEpigraphTrace_le_mul_rpow_of_one_lt (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞))
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) p) :
    ‖normalEpigraphTrace hp hφ u‖ ≤
      (p.toReal * (1 + K)) ^ p.toReal⁻¹ * ‖value u‖ ^ (1 - p.toReal⁻¹) *
        ‖u‖ ^ p.toReal⁻¹ := by
  set v := normalEpigraphEquivL hφ u
  have hmp : MeasurePreserving (graphFlattening φ φ.continuous).symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalEpigraph φ : Set (WithLp 2 (ℝ × E)))) := by
    have hpre : (graphFlattening φ φ.continuous).symm ⁻¹'
        (normalEpigraph φ : Set (WithLp 2 (ℝ × E))) =
        (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      ext x
      simp [graphFlattening_symm_apply, mem_normalEpigraph, mem_normalHalfSpace]
    rw [← hpre]
    exact (measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
      (normalEpigraph φ).isOpen.measurableSet
  have hval : ‖value v‖ = ‖value u‖ := by
    have heq : value v = Lp.compMeasurePreserving _ hmp (value u) := by
      apply Lp.ext
      exact (value_normalEpigraphEquivL_ae hφ u).trans
        (Lp.coeFn_compMeasurePreserving (value u) hmp).symm
    rw [heq]
    exact Lp.norm_compMeasurePreserving (value u) hmp
  have hK0 : (0 : ℝ) ≤ 1 + K := add_nonneg zero_le_one K.coe_nonneg
  have hp0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  calc
    ‖normalEpigraphTrace hp hφ u‖ = ‖halfSpaceTrace hp 0 v‖ := by
      rw [normalEpigraphTrace_apply]
    _ ≤ p.toReal ^ p.toReal⁻¹ * ‖value v‖ ^ (1 - p.toReal⁻¹) * ‖v‖ ^ p.toReal⁻¹ :=
      norm_halfSpaceTrace_le_mul_rpow_norm hp1 hp 0 v
    _ ≤ p.toReal ^ p.toReal⁻¹ * ‖value u‖ ^ (1 - p.toReal⁻¹) *
          ((1 + K) * ‖u‖) ^ p.toReal⁻¹ := by
      rw [hval]
      gcongr
      exact norm_normalEpigraphEquivL_le hφ u
    _ = (p.toReal * (1 + K)) ^ p.toReal⁻¹ * ‖value u‖ ^ (1 - p.toReal⁻¹) *
          ‖u‖ ^ p.toReal⁻¹ := by
      rw [Real.mul_rpow hK0 (norm_nonneg u), Real.mul_rpow hp0 hK0]
      ring

private lemma norm_value_lipschitzChartLocalizeL_le (hp : p ≠ (∞ : ℝ≥0∞)) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖value (lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u)‖ ≤ M * ‖value u‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set G := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  set loc := lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  have hloc : value loc =ᵐ[volume.restrict G]
      fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator
        (fun x ↦ ψ x • value u x) (e.symm z) :=
    value_lipschitzChartLocalizeL_ae h hψ hM hψM hgM hs u
  have hint_u : Integrable (fun x ↦ ‖value u x‖ ^ p.toReal) (volume.restrict Ω) :=
    (Lp.memLp (value u)).integrable_norm_rpow hp0 hp
  have hint_ind : Integrable
      (fun x ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ |value u y| ^ p.toReal) x) volume := by
    rw [integrable_indicator_iff Ω.isOpen.measurableSet]
    exact hint_u
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have hint_comp : Integrable
      (fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator
        (fun x ↦ |value u x| ^ p.toReal) (e.symm z)) volume :=
    (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).2 hint_ind
  have hpow : ‖value loc‖ ^ p.toReal ≤ (M * ‖value u‖) ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    calc
      ∫ z in G, ‖value loc z‖ ^ p.toReal
        = ∫ z in G, |(Ω : Set (WithLp 2 (ℝ × E))).indicator
            (fun x ↦ ψ x • value u x) (e.symm z)| ^ p.toReal := by
          refine integral_congr_ae ?_
          filter_upwards [hloc] with z hz
          rw [hz, Real.norm_eq_abs]
      _ ≤ ∫ z in G, M ^ p.toReal * (Ω : Set (WithLp 2 (ℝ × E))).indicator
            (fun x ↦ |value u x| ^ p.toReal) (e.symm z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (hint_comp.const_mul _).integrableOn (ae_of_all _ fun z ↦ ?_)
          by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
          · simp only [indicator_of_mem hzΩ, smul_eq_mul, abs_mul]
            rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
            gcongr
            exact hψM (e.symm z) hzΩ
          · simp [indicator_of_notMem hzΩ, Real.zero_rpow hr.ne']
      _ ≤ ∫ z : WithLp 2 (ℝ × E), M ^ p.toReal * (Ω : Set (WithLp 2 (ℝ × E))).indicator
            (fun x ↦ |value u x| ^ p.toReal) (e.symm z) :=
          setIntegral_le_integral (hint_comp.const_mul _)
            (ae_of_all _ fun z ↦ mul_nonneg (Real.rpow_nonneg hM _)
              (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
      _ = M ^ p.toReal * ∫ x : WithLp 2 (ℝ × E), (Ω : Set (WithLp 2 (ℝ × E))).indicator
            (fun y ↦ |value u y| ^ p.toReal) x := by
          rw [integral_const_mul]
          congr 1
          rw [← setIntegral_univ (f := fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator
            (fun x ↦ |value u x| ^ p.toReal) (e.symm z)),
            ← preimage_univ (f := e.symm),
            hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding _ univ,
            setIntegral_univ]
      _ = (M * ‖value u‖) ^ p.toReal := by
          rw [integral_indicator Ω.isOpen.measurableSet]
          have hu_norm : ‖value u‖ ^ p.toReal = ∫ y in Ω, |value u y| ^ p.toReal := by
            rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
            simp only [Real.norm_eq_abs]
          rw [← hu_norm, Real.mul_rpow hM (norm_nonneg _)]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) hr).mp hpow

private lemma norm_lipschitzChartFrontierTrace_le_chartTrace (hp : p ≠ (∞ : ℝ≥0∞)) {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u‖ ≤
      (((L' + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ p.toReal⁻¹ *
        ‖lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u‖ := by
  let g := lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u
  let T₁ := Lp.LpToLpOfMeasureLeSMul (p := p) (E := ℝ) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  let T₂ := Lp.compMeasurePreservingₗᵢ (p := p) (E := ℝ) ℝ (fun x ↦ (e x).snd)
    (e.measurable_snd_apply.measurePreserving
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
          e ⁻¹' normalCylinder a b)))
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  let T₃ := extendByZeroLpₗᵢ (F := ℝ) (p := p) ℝ
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) hpatch.nullMeasurableSet inter_subset_left
  have hnorm1 : ‖T₁ g‖ ≤
      (((L' + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ p.toReal⁻¹ * ‖g‖ := by
    have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (p := p) (E := ℝ) (by simp)
      h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
    rw [one_div, ENNReal.toReal_inv] at hop
    exact (T₁.le_opNorm g).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg g))
  have hcomp : (T₂ (T₁ g) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)]
      fun x ↦ g (e x).snd := by
    filter_upwards
      [Lp.coeFn_compMeasurePreserving (T₁ g) (e.measurable_snd_apply.measurePreserving _),
        ae_of_ae_map e.measurable_snd_apply.aemeasurable
          (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
            h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g)] with x hx1 hx2
    exact hx1.trans hx2
  have heq : lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u = T₃ (T₂ (T₁ g)) := by
    apply Lp.ext
    exact (lipschitzChartFrontierTrace_ae_eq hp h hψ hM hψM hgM hs u).trans
      (EventuallyEq.trans
        (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hpatch).1 hcomp.symm))
        (EventuallyEq.symm
          (coeFn_extendByZeroLpₗᵢ ℝ hpatch.nullMeasurableSet inter_subset_left (T₂ (T₁ g)))))
  rw [heq, T₃.norm_map, T₂.norm_map]
  exact hnorm1

/-- **Global `W^{1,p}` trace inequality on a bounded Lipschitz domain.** For `1 ≤ p < ∞`,
`frontierTrace` is bounded by a constant multiple of the `W^{1,p}(Ω)` norm. -/
theorem exists_norm_frontierTrace_le (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω p, ‖frontierTrace hp hΩ hb u‖ ≤ C * ‖u‖ :=
  ⟨‖frontierTrace hp hΩ hb‖, norm_nonneg _, fun u ↦ (frontierTrace hp hΩ hb).le_opNorm u⟩

/-- **Global multiplicative trace inequality on a bounded Lipschitz domain.** For `1 < p < ∞`,
`‖frontierTrace hp hΩ hb u‖ ≤ C ‖u‖_{L^p(Ω)}^{1 - 1/p} ‖u‖_{W^{1,p}(Ω)}^{1/p}`. -/
theorem exists_norm_frontierTrace_le_mul_rpow_of_one_lt (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω p,
      ‖frontierTrace hp hΩ hb u‖ ≤
        C * ‖value u‖ ^ (1 - p.toReal⁻¹) * ‖u‖ ^ p.toReal⁻¹ := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let T : W1p volume Ω p →L[ℝ]
      Lp ℝ p ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
    ∑ i, lipschitzChartFrontierTrace hp (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hTeq : T = frontierTrace hp hΩ hb :=
    eq_frontierTrace hp hΩ hb T fun χ ↦
      sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp hchart hψ hM
        (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
        (value_restrictL_ofTestFunctionₗ_ae le_top χ)
  let c : t → ℝ := fun i ↦
    (((L + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ p.toReal⁻¹ *
      (p.toReal * (1 + L)) ^ p.toReal⁻¹ * M i ^ (1 - p.toReal⁻¹) * (2 * M i) ^ p.toReal⁻¹
  have hsub_nonneg : 0 ≤ 1 - p.toReal⁻¹ :=
    sub_nonneg.2 (inv_lt_one_of_one_lt₀ (by simpa using ENNReal.toReal_strict_mono hp hp1)).le
  have hinv_nonneg : 0 ≤ p.toReal⁻¹ := by positivity
  refine ⟨∑ i, c i, Finset.sum_nonneg fun i _ ↦ by have := hM i; positivity, fun u ↦ ?_⟩
  rw [← hTeq]
  simp only [T, FunLike.coe_sum, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let loc := lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h1 := norm_lipschitzChartFrontierTrace_le_chartTrace hp (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h2 := norm_normalEpigraphTrace_le_mul_rpow_of_one_lt hp1 hp (hchart i).lipschitzWith loc
  rw [← lipschitzChartTrace_apply hp (hchart i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u] at h2
  have h3 := norm_value_lipschitzChartLocalizeL_le hp (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h4 := norm_lipschitzChartLocalizeL_le (hchart i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have hM0 : 0 ≤ M i := hM i
  have h2' : ‖lipschitzChartTrace hp (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u‖ ≤
      (p.toReal * (1 + L)) ^ p.toReal⁻¹ * (M i * ‖value u‖) ^ (1 - p.toReal⁻¹) *
        (2 * M i * ‖u‖) ^ p.toReal⁻¹ :=
    h2.trans (by gcongr)
  calc
    ‖lipschitzChartFrontierTrace hp (hchart i) (ψ i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u‖
      ≤ (((L + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ p.toReal⁻¹ *
          ((p.toReal * (1 + L)) ^ p.toReal⁻¹ * (M i * ‖value u‖) ^ (1 - p.toReal⁻¹) *
            (2 * M i * ‖u‖) ^ p.toReal⁻¹) :=
        h1.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
    _ = c i * ‖value u‖ ^ (1 - p.toReal⁻¹) * ‖u‖ ^ p.toReal⁻¹ := by
        rw [Real.mul_rpow (hM i) (norm_nonneg _),
          Real.mul_rpow (mul_nonneg zero_le_two (hM i)) (norm_nonneg _)]
        dsimp [c]
        ring

/-- **Compactness of the `W^{1,p}` boundary trace on a bounded Lipschitz domain.** For `1 < p < ∞`,
`frontierTrace : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ)` is a compact operator. -/
theorem isCompactOperator_frontierTrace_of_one_lt (hp1 : 1 < p) (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (frontierTrace hp hΩ hb) := by
  obtain ⟨C, _, hC⟩ := exists_norm_frontierTrace_le_mul_rpow_of_one_lt hp1 hp hΩ hb
  have hr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  exact (isCompactOperator_value_of_isLipschitzDomainWith
    (p := p) hΩ hb).of_norm_le_mul_rpow_mul_rpow
    (ContinuousLinearMap.id ℝ (W1p volume Ω p)) (T := (frontierTrace hp hΩ hb).toLinearMap)
    (C := C) (θ := p.toReal⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hr1) fun u ↦ by
      simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply] using
        hC u

end MultiplicativeTrace

end TauCeti.W1p
