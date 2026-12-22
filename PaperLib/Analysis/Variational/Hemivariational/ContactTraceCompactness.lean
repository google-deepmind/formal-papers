/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
public import TauCeti.MeasureTheory.Function.Lp.PiLp

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multiplicative Sobolev Trace Bound and Compactness of `frontierTraceEuclidL`

Proves compactness of the canonical Euclidean boundary trace
`TauCeti.PDE.frontierTraceEuclidL : W^{1,2}(Ω) →L[ℝ] L²(∂Ω, euclideanSurfaceMeasure Ω)`,
and its vector/partial boundary restrictions, on bounded Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`)
directly under standard Lean axioms.

## Main definitions

* `PaperLib.Variational.Hemivariational.piLpEuclidLpEquiv`: canonical linear isometry equivalence
  `PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ`.
* `PaperLib.Variational.Hemivariational.contactVecTraceL`: Euclidean vector boundary trace
  `H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C; ℝ^d)`.
* `PaperLib.Variational.Hemivariational.lpNormalProjL`,
  `PaperLib.Variational.Hemivariational.lpTangentialProjL`,
  `PaperLib.Variational.Hemivariational.normalTraceL`,
  `PaperLib.Variational.Hemivariational.normalTraceFin1L`,
  `PaperLib.Variational.Hemivariational.tangentialTraceL`: pointwise normal and tangential `L²`
  projections and boundary trace operators.

## Main results

* `PaperLib.Variational.Hemivariational.isCompactOperator_frontierTraceEuclidL`: compactness of
  `frontierTraceEuclidL`.
* `PaperLib.Variational.Hemivariational.isCompactOperator_partialBoundaryTraceL`: compactness of
  `partialBoundaryTraceL`.
* `PaperLib.Variational.Hemivariational.isCompactOperator_vecPartialBoundaryTraceL`: compactness of
  `vecPartialBoundaryTraceL`.
* `PaperLib.Variational.Hemivariational.contactVecTraceL_ae_eq`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_contactVecTraceL`: a.e. characterization
  and compactness of `contactVecTraceL`.
* `PaperLib.Variational.Hemivariational.isCompactOperator_normalTraceL`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_normalTraceFin1L`,
  `PaperLib.Variational.Hemivariational.isCompactOperator_tangentialTraceL`,
  `PaperLib.Variational.Hemivariational.norm_contactVecTraceL_sq_eq_normal_add_tangential`:
  compactness of normal/tangential traces and Pythagorean `L²(Γ_C)` norm identity.

## References

* W. Han, M. Sofonea, and M. Barboteu, *Numerical Analysis of Elliptic Hemivariational
  Inequalities*, SIAM J. Numer. Anal. 55 (2017), no. 2, 640–663, DOI `10.1137/16m1072085`.
* S. Migórski and A. Ochal, *Quasi-Static Hemivariational Inequality via Vanishing Acceleration
  Approach*, SIAM J. Math. Anal. 41 (2009), no. 4, 1415–1435, DOI `10.1137/080733231`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, ISBN `9780387709130`.
* M. Fuchs and G. Seregin, *Variational Methods for Problems from Plasticity Theory and for
  Generalized Newtonian Fluids*, Lecture Notes in Mathematics, Springer, 2000, ISBN `9783540413974`.
* Jianguo Huang, Chunmei Wang, Haoqin Wang, *Adaptive Learning on the Grids for Elliptic
  Hemivariational Inequalities*, arXiv:2104.04881 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Variational.Hemivariational

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Section 1: Canonical `L²` Vector and Scalar Equivalences -/

section LpEquivalences

variable {d : ℕ} {α : Type*} [MeasurableSpace α]

private def toLpEuclidFun (μ : Measure α) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ where
  toFun u := ∑ i : Fin d,
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)
  map_add' u v := by simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by simp only [PiLp.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

private def ofLpEuclidFun (μ : Measure α) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 μ →ₗ[ℝ] PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) where
  toFun f := WithLp.toLp 2 fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ f
  map_add' f g := PiLp.ext fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ).map_add f g
  map_smul' c f := PiLp.ext fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ).map_smul c f

private lemma toLpEuclidFun_apply_ae {μ : Measure α}
    (u : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    (toLpEuclidFun μ u : α → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 fun i ↦ u i x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ fun i : Fin d ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ (u i)
  have hcomp := ae_all_iff.2 fun i : Fin d ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL
      (μ := μ) (u i)
  filter_upwards [hsum, hcomp] with x hx1 hx2
  have hx1' : (toLpEuclidFun μ u : α → EuclideanSpace ℝ (Fin d)) x =
      (∑ i : Fin d,
        ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL
          2 μ (u i) : α → EuclideanSpace ℝ (Fin d))) x := hx1
  rw [hx1', Finset.sum_apply]
  ext j
  simp only [hx2, ContinuousLinearMap.toSpanSingleton_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [EuclideanSpace.single]

private lemma ofLpEuclidFun_apply_ae {μ : Measure α}
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    (ofLpEuclidFun μ f i : α → ℝ) =ᵐ[μ] fun x ↦ f x i := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (μ := μ) f] with x hx
  simpa [ofLpEuclidFun] using hx

/-- Canonical linear isometry equivalence identifying `PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)` with
`Lp (EuclideanSpace ℝ (Fin d)) 2 μ`. -/
def piLpEuclidLpEquiv (μ : Measure α) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ) ≃ₗᵢ[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ where
  toLinearEquiv := LinearEquiv.ofLinearMap (toLpEuclidFun μ) (ofLpEuclidFun μ)
    (by
      ext1 f
      refine Lp.ext ?_
      have hof : ∀ᵐ x ∂μ, ∀ i : Fin d,
          (ofLpEuclidFun μ f i : α → ℝ) x = (f : α → EuclideanSpace ℝ (Fin d)) x i :=
        ae_all_iff.2 fun i ↦ (ofLpEuclidFun_apply_ae f i).eventually
      filter_upwards [toLpEuclidFun_apply_ae (ofLpEuclidFun μ f), hof] with x hx1 hx2
      change (toLpEuclidFun μ (ofLpEuclidFun μ f) : α → EuclideanSpace ℝ (Fin d)) x = f x
      rw [hx1]
      ext i
      exact hx2 i)
    (by
      ext1 u
      refine PiLp.ext fun i ↦ Lp.ext ?_
      filter_upwards [ofLpEuclidFun_apply_ae (toLpEuclidFun μ u) i,
        toLpEuclidFun_apply_ae u] with x hx1 hx2
      change (ofLpEuclidFun μ (toLpEuclidFun μ u) i : α → ℝ) x = u i x
      rw [hx1, hx2])
  norm_map' u := by
    change ‖toLpEuclidFun μ u‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Lp.integral_norm_sq_eq_norm_sq (toLpEuclidFun μ u), PiLp.norm_sq_eq_of_L2]
    have hint : ∀ i : Fin d, Integrable (fun x ↦ (u i x) ^ 2) μ := fun i ↦
      ((Lp.memLp (u i)).norm.integrable_sq).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hcongr : ∫ x, ‖toLpEuclidFun μ u x‖ ^ 2 ∂μ =
        ∫ x, ∑ i : Fin d, (u i x) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [toLpEuclidFun_apply_ae u] with x hx
      rw [hx, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hcongr, integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (u i)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

@[simp]
theorem piLpEuclidLpEquiv_apply_ae {μ : Measure α} (u : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
    (piLpEuclidLpEquiv μ u : α → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ WithLp.toLp 2 fun i ↦ u i x :=
  toLpEuclidFun_apply_ae u

@[simp]
theorem piLpEuclidLpEquiv_symm_apply_ae {μ : Measure α}
    (f : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (i : Fin d) :
    ((piLpEuclidLpEquiv μ).symm f i : α → ℝ) =ᵐ[μ] fun x ↦ f x i :=
  ofLpEuclidFun_apply_ae f i

end LpEquivalences

/-! ### Section 2: Multiplicative Trace Interpolation and Compactness -/

section TraceCompactnessHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_hyperplane_sq_le_young_aux
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ y : E, (u (WithLp.toLp 2 (a, y))) ^ 2) ≤
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1},
        ε⁻¹ * (u x) ^ 2 + ε * ‖fderiv ℝ u x‖ ^ 2 := by
  set F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ ε⁻¹ * (u x) ^ 2 + ε * ‖fderiv ℝ u x‖ ^ 2
  have hFc : Continuous F := (continuous_const.mul (hu.continuous.pow 2)).add
    (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).norm.pow 2))
  have hs : HasCompactSupport F := by
    refine HasCompactSupport.intro hsupp.isCompact fun x hx ↦ ?_
    have hux : u x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hfx : fderiv ℝ u x = 0 := by
      have h0 : u =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport u)ᶜ, (isClosed_tsupport u).isOpen_compl.mem_nhds hx,
            fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz⟩
      exact h0.fderiv_eq.trans (by simp)
    dsimp only [F]; rw [hux, hfx, norm_zero (E := WithLp 2 (ℝ × E) →L[ℝ] ℝ)]; ring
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
          exact habs.trans <| by
            have hga2 : |g t| ^ 2 = (g t) ^ 2 := sq_abs _
            have hexp : ε⁻¹ * (|g t| - ε * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖) ^ 2 =
                ε⁻¹ * (g t) ^ 2 - 2 * |g t| * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ +
                  ε * ‖fderiv ℝ u (WithLp.toLp 2 (t, y))‖ ^ 2 := by
              field_simp [hε.ne']; nlinarith [hga2]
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

private lemma norm_hyperplaneTrace_ofTestFunction_sq_le_young_aux (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 ≤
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
      (by simp only [coe_normalHalfSpace, WithLp.ofLp_fst])
  have hgrad_sq : ‖W1p.gradient v‖ ^ 2 =
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact (integral_congr_ae (hg.mono fun _ hx ↦ by rw [hx, norm_gradient_eq_norm_fderiv])).trans
      (by simp only [coe_normalHalfSpace, WithLp.ofLp_fst])
  have hint1 : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦ (φ x) ^ 2)
      {x | a < (WithLp.ofLp x).1} volume := by
    refine (Continuous.pow hu.continuous 2 |>.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ ?_
    change (φ x) ^ 2 = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero]
  have hint2 : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2)
      {x | a < (WithLp.ofLp x).1} volume := by
    refine (Continuous.pow ((hu.continuous_fderiv one_ne_zero).norm) 2
      |>.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ ?_
    change ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2 = 0
    have h0 : (φ : WithLp 2 (ℝ × E) → ℝ) =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (φ : WithLp 2 (ℝ × E) → ℝ))ᶜ,
          (isClosed_tsupport _).isOpen_compl.mem_nhds hx,
          fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz⟩
    rw [h0.fderiv_eq, fderiv_zero, Pi.zero_apply,
      norm_zero (E := WithLp 2 (ℝ × E) →L[ℝ] ℝ), zero_pow two_ne_zero]
  have key := integral_hyperplane_sq_le_young_aux hu φ.hasCompactSupport a hε
  rwa [integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul, ← hval_sq, ← hgrad_sq, ← htr] at key

private lemma norm_halfSpaceTrace_sq_le_young_aux (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤
      ε⁻¹ * ‖W1p.value u‖ ^ 2 + ε * ‖W1p.gradient u‖ ^ 2 := by
  let R := W1p.restrictL (mu := volume) (p := 2) (le_top (a := normalHalfSpace (E := E) a))
  have hc0 : Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 ↦
      ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a w‖ ^ 2 :=
    Continuous.pow ((W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a).continuous.norm) 2
  have hc1 : Continuous fun w ↦ ‖W1p.value (R w)‖ ^ 2 :=
    Continuous.pow ((W1p.value.comp R).continuous.norm) 2
  have hc2 : Continuous fun w ↦ ‖W1p.gradient (R w)‖ ^ 2 :=
    Continuous.pow ((W1p.gradient.comp R).continuous.norm) 2
  have hwhole : ∀ w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2,
      ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top a w‖ ^ 2 ≤
        ε⁻¹ * ‖W1p.value (R w)‖ ^ 2 + ε * ‖W1p.gradient (R w)‖ ^ 2 := fun w ↦
    (W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top).induction_on w
      (isClosed_le hc0 ((continuous_const.mul hc1).add (continuous_const.mul hc2)))
      (norm_hyperplaneTrace_ofTestFunction_sq_le_young_aux a hε)
  have h1 := hwhole (W1p.extendByReflectionL a u)
  rw [show R (W1p.extendByReflectionL a u) = u from W1p.restrictL_extendByReflectionL a u,
    ← W1p.halfSpaceTrace_apply] at h1
  exact h1

private lemma norm_halfSpaceTrace_sq_le_mul_norm_aux (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) 2) :
    ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖u‖ := by
  have hmul : ‖W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u‖ ^ 2 ≤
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
        have hy := norm_halfSpaceTrace_sq_le_young_aux a (div_pos (sq_pos_of_pos hvpos) hδ) u
        rw [← hg0, zero_pow two_ne_zero, mul_zero, add_zero] at hy
        exact hy.trans_eq (by field_simp [(sq_pos_of_pos hvpos).ne', hδ.ne'])
      · refine (norm_halfSpaceTrace_sq_le_young_aux a (div_pos hvpos hgpos) u).trans_eq ?_
        field_simp [hvpos.ne', hgpos.ne']; ring
  exact hmul.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) (by positivity))

private lemma norm_normalEpigraphTrace_le_mul_rpow_aux {φ : C(E, ℝ)} {K : ℝ≥0}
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
        ≤ 2 * ‖W1p.value v‖ * ‖v‖ := norm_halfSpaceTrace_sq_le_mul_norm_aux 0 v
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

private lemma norm_lipschitzChartFrontierTrace_le_chartTrace_aux
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (h : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω', |ψ x| ≤ M) (hgM : ∀ x ∈ Ω', ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω' 2) :
    ‖W1p.lipschitzChartFrontierTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u‖ ≤
      (((L' + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / 2 : ℝ) *
        ‖W1p.lipschitzChartTrace ENNReal.ofNat_ne_top h ψ hψ hM hψM hgM hs u‖ := by
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω' : Set _) e a b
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
            (frontier (Ω' : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)]
          fun x ↦ g (e x).snd := by
      filter_upwards [Lp.coeFn_compMeasurePreserving g' (hm.measurePreserving _),
        ae_of_ae_map hm.aemeasurable (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
          h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g)] with x hx hx'
      rw [Lp.compMeasurePreservingₗᵢ_apply]; exact hx.trans hx'
    exact (W1p.lipschitzChartFrontierTrace_ae_eq ENNReal.ofNat_ne_top h hψ hM hψM hgM hs u).trans
      ((coeFn_extendByZeroLpₗᵢ ℝ hpatch.nullMeasurableSet inter_subset_left _).trans
        (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hpatch).1 hcomp))).symm
  have hn : ‖g''‖ = ‖g'‖ := by
    dsimp only [g'']; rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  rw [heq, hn]
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  rw [show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num] at hop
  exact (Lp.LpToLpOfMeasureLeSMul (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le).le_opNorm g |>.trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg g))

private lemma norm_value_lipschitzChartLocalizeL_le_aux
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ}
    (h : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω', |ψ x| ≤ M) (hgM : ∀ x ∈ Ω', ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω' 2) :
    ‖W1p.value (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u)‖ ≤ M * ‖W1p.value u‖ := by
  let G := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  let loc := W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  let F := (Ω' : Set (WithLp 2 (ℝ × E))).indicator (fun x ↦ (W1p.value u x) ^ 2)
  have hFi : Integrable F volume := (integrable_indicator_iff Ω'.isOpen.measurableSet).2 <|
    (Lp.memLp (W1p.value u)).norm.integrable_sq.congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hme : MeasurableEmbedding e.symm := e.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hsq : ‖W1p.value loc‖ ^ 2 ≤ (M * ‖W1p.value u‖) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq, mul_pow,
      ← W1p.integral_value_sq_eq_norm_value_sq]
    have hcongr : ∫ z in (G : Set _), (W1p.value loc z) ^ 2 =
        ∫ z in (G : Set _),
          ((Ω' : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)) ^ 2 :=
      integral_congr_ae <| (W1p.value_lipschitzChartLocalizeL_ae h hψ hM hψM hgM hs u).mono
        fun _ hz ↦ by dsimp only [loc]; rw [hz]
    rw [hcongr]
    have hFcomp : Integrable (fun z ↦ M ^ 2 * F (e.symm z)) volume :=
      (e.symm.measurePreserving.integrable_comp_emb hme).2 hFi |>.const_mul _
    calc ∫ z in (G : Set _),
          ((Ω' : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)) ^ 2
        ≤ ∫ z in (G : Set _), M ^ 2 * F (e.symm z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hFcomp.integrableOn
            (ae_of_all _ fun z ↦ ?_)
          by_cases hzΩ : e.symm z ∈ (Ω' : Set (WithLp 2 (ℝ × E)))
          · simp only [F, indicator_of_mem hzΩ, smul_eq_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq.2 (by rw [abs_of_nonneg hM]; exact hψM _ hzΩ)) (sq_nonneg _)
          · simp [F, hzΩ]
      _ ≤ ∫ z, M ^ 2 * F (e.symm z) := setIntegral_le_integral hFcomp (ae_of_all _
            fun _ ↦ mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
      _ = M ^ 2 * ∫ x in (Ω' : Set _), (W1p.value u x) ^ 2 := by
          rw [integral_const_mul, e.symm.measurePreserving.integral_comp hme,
            integral_indicator Ω'.isOpen.measurableSet]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) two_ne_zero).mp hsq

private lemma isCompactOperator_frontierTrace_aux {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω' : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb) := by
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ_data, hsum⟩ :=
    hΩ'.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_data
  have hsumF : ∀ x ∈ frontier (Ω' : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := fun x hx ↦ by
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω'.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let Ti := fun i ↦ W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top (hchart i)
    (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hTeq : ∑ i, Ti i = W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb :=
    W1p.eq_frontierTrace ENNReal.ofNat_ne_top hΩ' hb (∑ i, Ti i) fun χ ↦
      W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hchart hψ hM
        (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  let Ksurf : ℝ := (((L + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / 2 : ℝ)
  have hKsurf : 0 ≤ Ksurf := by positivity
  let Ci : t → ℝ := fun i ↦
    Ksurf * Real.sqrt (2 * (1 + L)) * (M i) ^ (1 / 2 : ℝ) * (2 * M i) ^ (1 / 2 : ℝ)
  have hbound : ∀ u : W1p volume Ω' 2,
      ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb u‖ ≤
        (∑ i, Ci i) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := fun u ↦ by
    rw [← hTeq, sum_apply]
    refine (norm_sum_le Finset.univ fun i ↦ Ti i u).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let loc := W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
    have h1 := norm_lipschitzChartFrontierTrace_le_chartTrace_aux (hchart i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
    have h2 : ‖W1p.lipschitzChartTrace ENNReal.ofNat_ne_top (hchart i) (ψ i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u‖ ≤
        Real.sqrt (2 * (1 + L)) * ‖W1p.value loc‖ ^ (1 / 2 : ℝ) * ‖loc‖ ^ (1 / 2 : ℝ) := by
      rw [W1p.lipschitzChartTrace_apply]
      exact norm_normalEpigraphTrace_le_mul_rpow_aux (hchart i).lipschitzWith loc
    have h3 : ‖W1p.value loc‖ ^ (1 / 2 : ℝ) ≤
        (M i) ^ (1 / 2 : ℝ) * ‖W1p.value u‖ ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow (hM i) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (norm_value_lipschitzChartLocalizeL_le_aux (hchart i) (hψ i) (hM i)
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
            h4 (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) hMi_rpow))
            hKsurf
      _ = Ci i * ‖W1p.value u‖ ^ (1 / 2 : ℝ) * ‖u‖ ^ (1 / 2 : ℝ) := by dsimp only [Ci]; ring
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomainWith (p := 2) hΩ' hb
  refine hK.of_norm_le_mul_rpow_mul_rpow
    (T₀ := (W1p.value (mu := volume) (Omega := Ω') (p := 2)).toLinearMap)
    (ContinuousLinearMap.id ℝ (W1p volume Ω' 2))
    (T := (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb).toLinearMap)
    (C := ∑ i, Ci i) (θ := 1 / 2) (by norm_num) (by norm_num) fun u ↦ ?_
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, hsub]
    using hbound u

end TraceCompactnessHelpers

/-! ### Section 3: Compactness of Euclidean and Vector Boundary Traces -/

section ContactTraces

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- **Compactness of `frontierTraceEuclidL`** on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`).
-/
theorem isCompactOperator_frontierTraceEuclidL :
    IsCompactOperator (frontierTraceEuclidL hd hΩ) := by
  let splitΩ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hpre : (splitΩ : Set _) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hs_eq : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x; exact ⟨fun hx ↦ ⟨_, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hs_eq]; exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹' frontier (splitΩ : Set _) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change (euclideanSplitEquiv hd) ⁻¹'
        frontier ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) = frontier (Ω : Set _)
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  have hmp_surf : MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitΩ : Set _))) := by
    rw [euclideanSurfaceMeasure_def, ← hfr]
    exact hmp_all.restrict_preimage isClosed_frontier.measurableSet
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hpre_inv : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (splitΩ : Set _) :=
    (e.injective.preimage_image _).symm
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := 2) e.symm hpre
  let pushW1pL := W1p.compAffineIsometryEquivL (p := 2) e hpre_inv
  let tr' := W1p.frontierTrace (Ω := splitΩ) (p := 2) ENNReal.ofNat_ne_top
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hd)
    hmp_surf).toContinuousLinearMap
  have heq_split : ((frontierTraceEuclidL hd hΩ).comp pushW1pL) = backL.comp tr' := by
    refine DFunLike.coe_injective <|
      (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top
        hLD.choose_spec.1 hLD.choose_spec.2).equalizer
        ((frontierTraceEuclidL hd hΩ).comp pushW1pL).continuous
        (backL.comp tr').continuous (funext fun ψ ↦ Lp.ext ?_)
    let w₀ := W1p.restrictL (le_top : splitΩ ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    have hcl : MapsTo e (closure (Ω : Set _)) (closure (splitΩ : Set _)) := fun x hx ↦ by
      change e x ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _))
      rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure]
      exact ⟨x, hx, rfl⟩
    have hmp_vol : MeasurePreserving e (volume.restrict (Ω : Set _))
        (volume.restrict (splitΩ : Set _)) :=
      hpre_inv ▸ e.measurePreserving.restrict_preimage splitΩ.isOpen.measurableSet
    have hw_val : W1p.value (pushW1pL w₀) =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ψ (e x) :=
      (W1p.value_compAffineIsometryEquivL_ae e hpre_inv w₀).trans
        (hmp_vol.quasiMeasurePreserving.ae (W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ))
    have h1 := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (ψ.continuous.continuousOn.comp e.continuous.continuousOn hcl) hw_val
    have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitΩ) (p := 2)
      ENNReal.ofNat_ne_top hLD.choose_spec.1 hLD.choose_spec.2
      ψ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ)
    have h2 : backL (tr' w₀) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ ψ (e x) := by
      filter_upwards [Lp.coeFn_compMeasurePreserving (tr' w₀) hmp_surf,
        hmp_surf.quasiMeasurePreserving.ae htr'] with x hx1 hx2
      change (Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp_surf (tr' w₀)) x = ψ (e x)
      rw [hx1, Function.comp_apply, hx2]
      rfl
    exact h1.trans h2.symm
  have hfactor : frontierTraceEuclidL hd hΩ = backL.comp (tr'.comp pullL) := by
    ext1 u
    have hcancel : pushW1pL (pullL u) = u :=
      W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hpre hpre_inv u
    calc frontierTraceEuclidL hd hΩ u
        = ((frontierTraceEuclidL hd hΩ).comp pushW1pL) (pullL u) := by
            rw [ContinuousLinearMap.comp_apply, hcancel]
      _ = (backL.comp tr') (pullL u) := DFunLike.congr_fun heq_split (pullL u)
      _ = (backL.comp (tr'.comp pullL)) u := rfl
  rw [hfactor]
  exact ((isCompactOperator_frontierTrace_aux hLD.choose_spec.1 hLD.choose_spec.2).comp_clm
    pullL).clm_comp backL

/-- **Compactness of `partialBoundaryTraceL`** onto any subset `Γ ⊆ ℝ^d`. -/
theorem isCompactOperator_partialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (partialBoundaryTraceL hd hΩ Γ) := by
  let restL : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
    Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using (Measure.restrict_le_self :
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ ≤ _))
  have hfactor : partialBoundaryTraceL hd hΩ Γ = restL.comp (frontierTraceEuclidL hd hΩ) := by
    ext u
    exact (partialBoundaryTraceL_ae_eq hd hΩ Γ u).trans
      (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top _ _).symm
  rw [hfactor]
  exact (isCompactOperator_frontierTraceEuclidL hd hΩ).clm_comp restL

private def piLpSingleCLM {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Fin m) : Y →L[ℝ] PiLp 2 (fun _ : Fin m ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (fun j ↦ if j = i then y else 0)
      map_add' := fun y₁ y₂ ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj]
      map_smul' := fun c y ↦ PiLp.ext fun j ↦ by by_cases hj : j = i <;> simp [hj] }
    1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ j : Fin m, ‖if j = i then y else (0 : Y)‖ ^ 2) =
          ∑ j : Fin m, if j = i then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp

private theorem isCompactOperator_piLpOfCoords {m : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] PiLp 2 (fun _ : Fin m ↦ Y)}
    (hT : ∀ i : Fin m, IsCompactOperator ((PiLp.proj 2 (fun _ : Fin m ↦ Y) i).comp T)) :
    IsCompactOperator T := by
  have hsum : T = ∑ i : Fin m,
      (piLpSingleCLM (Y := Y) i).comp ((PiLp.proj 2 (fun _ : Fin m ↦ Y) i).comp T) := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    have hfun : ∀ s : Finset (Fin m),
        (∑ i ∈ s, piLpSingleCLM (Y := Y) i (T u i)) j =
          ∑ i ∈ s, if j = i then T u i else 0 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
    rw [hfun Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp
  rw [hsum]
  have hmem : ∀ s : Finset (Fin m), IsCompactOperator (fun u : X ↦
      (∑ i ∈ s, (piLpSingleCLM (Y := Y) i).comp
        ((PiLp.proj 2 (fun _ : Fin m ↦ Y) i).comp T)) u) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      convert isCompactOperator_zero (M₁ := X) (M₂ := PiLp 2 (fun _ : Fin m ↦ Y)) using 1
      funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator (fun u : X ↦
          ((piLpSingleCLM (Y := Y) a).comp
            ((PiLp.proj 2 (fun _ : Fin m ↦ Y) a).comp T)) u) :=
        (hT a).clm_comp (piLpSingleCLM a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  exact hmem Finset.univ

/-- **Compactness of `vecPartialBoundaryTraceL`** onto any subset `Γ ⊆ ℝ^d`. -/
theorem isCompactOperator_vecPartialBoundaryTraceL (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (vecPartialBoundaryTraceL hd hΩ Γ) := by
  refine isCompactOperator_piLpOfCoords fun i ↦ ?_
  have heq : (PiLp.proj 2 _ i).comp (vecPartialBoundaryTraceL hd hΩ Γ) =
      (partialBoundaryTraceL hd hΩ Γ).comp (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i) :=
    ContinuousLinearMap.ext fun u ↦ vecPartialBoundaryTraceL_apply hd hΩ Γ u i
  rw [heq]
  exact (isCompactOperator_partialBoundaryTraceL hd hΩ Γ).comp_clm _

/-- Vector-valued contact boundary trace `γ_{Γ_C} : H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C; ℝ^d)`. -/
def contactVecTraceL (ΓC : Set (EuclideanSpace ℝ (Fin d))) :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (Lp.piLpEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
      ΓC)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (vecPartialBoundaryTraceL hd hΩ ΓC)

/-- Evaluation of `contactVecTraceL` via `Lp.piLpEquiv` and `vecPartialBoundaryTraceL`. -/
theorem contactVecTraceL_apply (ΓC : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) :
    contactVecTraceL hd hΩ ΓC u =
      (Lp.piLpEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC)).symm
        (vecPartialBoundaryTraceL hd hΩ ΓC u) := by
  rfl

/-- Almost-everywhere coordinate evaluation of `contactVecTraceL`. -/
theorem contactVecTraceL_ae_eq (ΓC : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) :
    (contactVecTraceL hd hΩ ΓC u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC]
      fun x ↦ WithLp.toLp 2 fun i ↦ partialBoundaryTraceL hd hΩ ΓC (u i) x := by
  filter_upwards [Lp.coeFn_piLpEquiv_symm (𝕜 := ℝ) (vecPartialBoundaryTraceL hd hΩ ΓC u)] with x hx
  change ((Lp.piLpEquiv 2 ℝ (fun _ : Fin d ↦ ℝ) _).symm
    (vecPartialBoundaryTraceL hd hΩ ΓC u)) x = _
  rw [hx]
  ext i
  simp only [vecPartialBoundaryTraceL_apply]

/-- **Compactness of `contactVecTraceL`**: `H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C; ℝ^d)` is a compact operator. -/
theorem isCompactOperator_contactVecTraceL (ΓC : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (contactVecTraceL hd hΩ ΓC) :=
  (isCompactOperator_vecPartialBoundaryTraceL hd hΩ ΓC).clm_comp
    (Lp.piLpEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        ΓC)).symm.toContinuousLinearEquiv.toContinuousLinearMap

section NormalAndTangential

variable {ΓC : Set (EuclideanSpace ℝ (Fin d))}
  {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private def innerDualMapL :
    EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ innerSL ℝ w
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun z ↦ inner_add_left w₁ w₂ z
      map_smul' := fun c w ↦ ContinuousLinearMap.ext fun z ↦ by simp }
    1 fun w ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun z ↦ ?_
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm w z

private lemma memLp_top_of_ae_norm_le_one {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) :
    MemLp ν ∞ μ :=
  memLp_top_of_bound hν_meas 1 hν_le

/-- Pointwise inner-product operator `L²(μ; ℝ^d) →L[ℝ] L²(μ)` sending `w ↦ (x ↦ ⟪w x, ν x⟫_ℝ)` for
any a.e. measurable vector field `ν` with `‖ν x‖ ≤ 1` a.e. -/
def lpNormalProjL {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  have hdual : MemLp (fun x ↦ innerDualMapL (ν x)) ∞ μ := by
    refine memLp_top_of_bound (innerDualMapL.continuous.comp_aestronglyMeasurable hν_meas) 1 ?_
    filter_upwards [hν_le] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    calc ‖innerDualMapL (ν x) z‖ = |⟪ν x, z⟫_ℝ| := by simp [innerDualMapL, Real.norm_eq_abs]
      _ ≤ ‖ν x‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg z)
  ((ContinuousLinearMap.id ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))).holderL μ ∞ 2 2)
    (hdual.toLp _)

/-- Almost-everywhere formula `(lpNormalProjL w)(x) = ⟪w x, ν x⟫_ℝ`. -/
theorem lpNormalProjL_ae_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    lpNormalProjL hν_meas hν_le w =ᵐ[μ] fun x ↦ ⟪w x, ν x⟫_ℝ := by
  have hdual : MemLp (fun x ↦ innerDualMapL (ν x)) ∞ μ := by
    refine memLp_top_of_bound (innerDualMapL.continuous.comp_aestronglyMeasurable hν_meas) 1 ?_
    filter_upwards [hν_le] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    calc ‖innerDualMapL (ν x) z‖ = |⟪ν x, z⟫_ℝ| := by simp [innerDualMapL, Real.norm_eq_abs]
      _ ≤ ‖ν x‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg z)
  filter_upwards [(ContinuousLinearMap.id ℝ
      (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))).coeFn_holder (r := 2) (hdual.toLp _) w,
    hdual.coeFn_toLp] with x hx1 hx2
  change ((ContinuousLinearMap.id ℝ _).holder 2 (hdual.toLp _) w) x = ⟪w x, ν x⟫_ℝ
  rw [hx1, ContinuousLinearMap.id_apply, hx2]
  simp [innerDualMapL, real_inner_comm]

/-- Characterization of `lpNormalProjL` by almost-everywhere equality. -/
theorem lpNormalProjL_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (g : Lp ℝ 2 μ)
    (hg : g =ᵐ[μ] fun x ↦ ⟪w x, ν x⟫_ℝ) :
    lpNormalProjL hν_meas hν_le w = g :=
  Lp.ext ((lpNormalProjL_ae_eq hν_meas hν_le w).trans hg.symm)

/-- Pointwise tangential projection operator `L²(μ; ℝ^d) →L[ℝ] L²(μ; ℝ^d)` sending
`w ↦ (x ↦ w x - ⟪w x, ν x⟫_ℝ • ν x)` for a.e. measurable `ν` with `‖ν x‖ ≤ 1` a.e. -/
def lpTangentialProjL {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
  let hν_top := memLp_top_of_ae_norm_le_one hν_meas hν_le
  let smulνL : Lp ℝ 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
    ((ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).flip.holderL μ ∞ 2 2)
      (hν_top.toLp ν)
  ContinuousLinearMap.id ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 μ) -
    smulνL.comp (lpNormalProjL hν_meas hν_le)

/-- Almost-everywhere formula `(lpTangentialProjL w)(x) = w x - ⟪w x, ν x⟫_ℝ • ν x`. -/
theorem lpTangentialProjL_ae_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1)
    (w : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) :
    lpTangentialProjL hν_meas hν_le w =ᵐ[μ] fun x ↦ w x - ⟪w x, ν x⟫_ℝ • ν x := by
  let hν_top := memLp_top_of_ae_norm_le_one hν_meas hν_le
  let g := lpNormalProjL hν_meas hν_le w
  let smulMap := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).flip
  filter_upwards [Lp.coeFn_sub w (smulMap.holder 2 (hν_top.toLp ν) g),
    smulMap.coeFn_holder (r := 2) (hν_top.toLp ν) g,
    hν_top.coeFn_toLp, lpNormalProjL_ae_eq hν_meas hν_le w] with x hsub hsmul hν_eq hg
  change (w - smulMap.holder 2 (hν_top.toLp ν) g) x = w x - ⟪w x, ν x⟫_ℝ • ν x
  rw [hsub, Pi.sub_apply, hsmul]
  dsimp only [smulMap, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
  rw [hν_eq, show (g : _ → ℝ) x = ⟪w x, ν x⟫_ℝ from hg]

/-- Characterization of `lpTangentialProjL` by almost-everywhere equality. -/
theorem lpTangentialProjL_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_meas : AEStronglyMeasurable ν μ) (hν_le : ∀ᵐ x ∂μ, ‖ν x‖ ≤ 1)
    (w g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ)
    (hg : g =ᵐ[μ] fun x ↦ w x - ⟪w x, ν x⟫_ℝ • ν x) :
    lpTangentialProjL hν_meas hν_le w = g :=
  Lp.ext ((lpTangentialProjL_ae_eq hν_meas hν_le w).trans hg.symm)

/-- Scalar normal boundary trace `γ_{j_ν} : H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C)` sending `v ↦ v_ν = v · ν`. -/
def normalTraceL
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    SobolevH1Vec Ω →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (lpNormalProjL hν_meas hν_le).comp (contactVecTraceL hd hΩ ΓC)

/-- Evaluation of `normalTraceL` via `lpNormalProjL` and `contactVecTraceL`. -/
theorem normalTraceL_apply
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    normalTraceL hd hΩ hν_meas hν_le u =
      lpNormalProjL hν_meas hν_le (contactVecTraceL hd hΩ ΓC u) := by
  rfl

/-- `Fin 1`-valued normal boundary trace `H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C; ℝ¹)` for direct composition with
`Lp (EuclideanSpace ℝ (Fin m)) 2` abstract HVI theory (`m = 1`). -/
def normalTraceFin1L
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 1)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (lineEquiv.compLpₗᵢ 2
    ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
      ΓC)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (normalTraceL hd hΩ hν_meas hν_le)

/-- Evaluation of `normalTraceFin1L` via `TauCeti.PDE.lineEquiv.compLpₗᵢ` and `normalTraceL`. -/
theorem normalTraceFin1L_apply
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    normalTraceFin1L hd hΩ hν_meas hν_le u =
      lineEquiv.compLpₗᵢ 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC)
        (normalTraceL hd hΩ hν_meas hν_le u) := by
  rfl

/-- Isometric norm equality `‖normalTraceFin1L u‖ = ‖normalTraceL u‖`. -/
@[simp]
theorem norm_normalTraceFin1L
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    ‖normalTraceFin1L hd hΩ hν_meas hν_le u‖ = ‖normalTraceL hd hΩ hν_meas hν_le u‖ :=
  (lineEquiv.compLpₗᵢ 2 _).norm_map (normalTraceL hd hΩ hν_meas hν_le u)

/-- Tangential boundary trace `γ_{j_τ} : H¹(Ω; ℝ^d) →L[ℝ] L²(Γ_C; ℝ^d)` sending
`v ↦ v_τ = v - (v · ν) ν`. -/
def tangentialTraceL
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC) :=
  (lpTangentialProjL hν_meas hν_le).comp (contactVecTraceL hd hΩ ΓC)

/-- Evaluation of `tangentialTraceL` via `lpTangentialProjL` and `contactVecTraceL`. -/
theorem tangentialTraceL_apply
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    tangentialTraceL hd hΩ hν_meas hν_le u =
      lpTangentialProjL hν_meas hν_le (contactVecTraceL hd hΩ ΓC u) := by
  rfl

/-- Almost-everywhere formula `(normalTraceL u)(x) = ⟪contactVecTraceL u x, ν x⟫_ℝ`. -/
theorem normalTraceL_ae_eq
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    normalTraceL hd hΩ hν_meas hν_le u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC]
      fun x ↦ ⟪contactVecTraceL hd hΩ ΓC u x, ν x⟫_ℝ :=
  lpNormalProjL_ae_eq hν_meas hν_le (contactVecTraceL hd hΩ ΓC u)

/-- Almost-everywhere formula `(tangentialTraceL u)(x) = (γ_{Γ_C} u)(x) - ⟪γ_{Γ_C} u x, ν x⟫ • ν x`.
-/
theorem tangentialTraceL_ae_eq
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1)
    (u : SobolevH1Vec Ω) :
    tangentialTraceL hd hΩ hν_meas hν_le u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC]
      fun x ↦ contactVecTraceL hd hΩ ΓC u x - ⟪contactVecTraceL hd hΩ ΓC u x, ν x⟫_ℝ • ν x :=
  lpTangentialProjL_ae_eq hν_meas hν_le (contactVecTraceL hd hΩ ΓC u)

/-- **Compactness of `normalTraceL`**. -/
theorem isCompactOperator_normalTraceL
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator (normalTraceL hd hΩ hν_meas hν_le) :=
  (isCompactOperator_contactVecTraceL hd hΩ ΓC).clm_comp (lpNormalProjL hν_meas hν_le)

/-- **Compactness of `normalTraceFin1L`**. -/
theorem isCompactOperator_normalTraceFin1L
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator (normalTraceFin1L hd hΩ hν_meas hν_le) :=
  (isCompactOperator_normalTraceL hd hΩ hν_meas hν_le).clm_comp
    (lineEquiv.compLpₗᵢ 2
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
        ΓC)).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Compactness of `tangentialTraceL`**. -/
theorem isCompactOperator_tangentialTraceL
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_le : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ ≤ 1) :
    IsCompactOperator (tangentialTraceL hd hΩ hν_meas hν_le) :=
  (isCompactOperator_contactVecTraceL hd hΩ ΓC).clm_comp (lpTangentialProjL hν_meas hν_le)

/-- **Pythagorean normal-tangential decomposition on `L²(Γ_C)`**: whenever `‖ν x‖ = 1` a.e. on
`Γ_C`, `‖contactVecTraceL u‖² = ‖normalTraceL u‖² + ‖tangentialTraceL u‖²`. -/
theorem norm_contactVecTraceL_sq_eq_normal_add_tangential
    (hν_meas : AEStronglyMeasurable ν
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC))
    (hν_unit : ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
      ‖ν x‖ = 1)
    (u : SobolevH1Vec Ω) :
    have hν_le :
        ∀ᵐ x ∂((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict ΓC),
          ‖ν x‖ ≤ 1 := hν_unit.mono fun _ hx ↦ hx.le
    ‖contactVecTraceL hd hΩ ΓC u‖ ^ 2 =
      ‖normalTraceL hd hΩ hν_meas hν_le u‖ ^ 2 +
        ‖tangentialTraceL hd hΩ hν_meas hν_le u‖ ^ 2 := by
  intro hν_le
  let w := contactVecTraceL hd hΩ ΓC u
  let wν := normalTraceL hd hΩ hν_meas hν_le u
  let wτ := tangentialTraceL hd hΩ hν_meas hν_le u
  rw [← Lp.integral_norm_sq_eq_norm_sq w, ← Lp.integral_norm_sq_eq_norm_sq wν,
    ← Lp.integral_norm_sq_eq_norm_sq wτ,
    ← integral_add (Lp.memLp wν).norm.integrable_sq (Lp.memLp wτ).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [hν_unit, normalTraceL_ae_eq hd hΩ hν_meas hν_le u,
    tangentialTraceL_ae_eq hd hΩ hν_meas hν_le u] with x hunit hn ht
  change ‖w x‖ ^ 2 = ‖wν x‖ ^ 2 + ‖wτ x‖ ^ 2
  rw [hn, ht, Real.norm_eq_abs, sq_abs]
  have hsub_sq : ‖w x - ⟪w x, ν x⟫_ℝ • ν x‖ ^ 2 =
      ‖w x‖ ^ 2 - 2 * ⟪w x, ⟪w x, ν x⟫_ℝ • ν x⟫_ℝ + ‖⟪w x, ν x⟫_ℝ • ν x‖ ^ 2 :=
    norm_sub_sq_real (w x) (⟪w x, ν x⟫_ℝ • ν x)
  rw [hsub_sq, inner_smul_right, norm_smul, Real.norm_eq_abs, hunit, mul_one, sq_abs]
  ring

end NormalAndTangential

end ContactTraces

end PaperLib.Variational.Hemivariational

end
