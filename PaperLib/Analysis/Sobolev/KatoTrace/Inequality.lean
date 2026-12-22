module

public import PaperLib.Analysis.Sobolev.KatoTrace.Supersolution
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kato's Sharp Trace Hardy Inequality on Half-Spaces and Lipschitz Epigraphs

This module proves **Kato's sharp trace Hardy inequality** on the upper half-space
`TauCeti.normalHalfSpace (E := E) 0 = {x : WithLp 2 (ℝ × E) | 0 < x.fst}` for any
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E` (total dimension
`n = Module.finrank ℝ E + 1 ≥ 3`), together with its Lipschitz epigraph corollary and concrete
four-dimensional (`K₄ = 2 / π`) active witnesses.

The proof combines:
1. the half-space divergence theorem (`TauCeti.setIntegral_normalHalfSpace_fderiv_apply`) applied to
   a globally `C¹`, compactly supported cutoff of the Picone vector field
   `(φ ^ 2 / w_ε) • ∇ w_ε`, where `w_ε(x) = katoSupersolution E (x + (ε, 0))` is positive, `C²`,
   and harmonic on `{x | -ε < x.fst}`;
2. Fatou's lemma as `ε → 0⁺` using the exact boundary logarithmic normal derivative limit
   `katoTraceConst (dim E + 1) / ‖x'‖` from
   `PaperLib.Analysis.Sobolev.KatoTrace.Supersolution`;
3. `H¹` reflection-extension and test-function density on the whole space
   (`W1p.extendByReflectionL`, `W1p.denseRange_ofTestFunctionₗ_top`) plus Fatou's lemma along an
   a.e.-convergent subsequence;
4. graph flattening (`W1p.normalEpigraphEquivL`, `W1p.normalEpigraphTrace`) for a `K`-Lipschitz
   epigraph `TauCeti.normalEpigraph φ`.

## Main declarations

* `MeasureTheory.kato_picone_identity_testFunction`: exact ε-regularized Picone ground-state
  remainder identity on the half-space for `φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)` and `ε > 0`.
* `MeasureTheory.integrable_testFunction_halfSpace_sq_div_norm`,
  `MeasureTheory.kato_testFunction_halfSpace_trace_inequality`: weighted integrability of
  `φ(0, ·)² / ‖·‖` and Kato's sharp inequality on test functions.
* `TauCeti.W1p.integrable_halfSpaceTrace_sq_div_norm`,
  `TauCeti.W1p.kato_halfSpace_trace_inequality`: Kato's sharp trace Hardy inequality for all
  `u : W1p volume (normalHalfSpace 0) 2` when `2 ≤ Module.finrank ℝ E`.
* `TauCeti.W1p.integrable_normalEpigraphTrace_sq_div_norm`,
  `TauCeti.W1p.kato_normalEpigraph_trace_inequality`: Lipschitz epigraph trace Hardy inequality
  with constant `katoTraceConst (Module.finrank ℝ E + 1) / (1 + K) ^ 2`.
* `MeasureTheory.exists_kato_halfSpace_witness_fin_three`,
  `MeasureTheory.exists_kato_normalEpigraph_witness_fin_three`: active non-degenerate
  four-dimensional (`K₄ = 2 / π`) witnesses on `EuclideanSpace ℝ (Fin 3)` with strictly positive
  weighted trace integrals.

## References

* Gian Paolo Leonardi, Giacomo Vianello, *Stability of axial free-boundary hyperplanes in
  circular cones*, arXiv:2502.21205 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter InnerProductSpace Laplacian Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

section HalfSpaceTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_normalHalfSpace_trace_fderiv
    {G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    ∫ x in normalHalfSpace (E := E) 0,
        LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G x : _ →ₗ[ℝ] _) =
      -∫ x' : E, (G (WithLp.toLp 2 (0, x'))).fst := by
  set b := (OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)
  have htr (x : WithLp 2 (ℝ × E)) :
      LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ G x : _ →ₗ[ℝ] _) =
        ∑ i, fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x (b i) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : HasFDerivAt (fun y ↦ ⟪G y, b i⟫_ℝ)
        ((innerSL ℝ (b i)).comp (fderiv ℝ G x)) x := by
      have h1 : HasFDerivAt (fun y ↦ (innerSL ℝ (b i)) (G y))
          ((innerSL ℝ (b i)).comp (fderiv ℝ G x)) x :=
        (innerSL ℝ (b i)).hasFDerivAt.comp x
          ((hG.differentiable one_ne_zero x).hasFDerivAt)
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      simp [WithLp.prod_inner_apply, real_inner_comm, mul_comm]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    simp only [ContinuousLinearMap.coe_coe]
  have hg_eq (i : Unit ⊕ Fin (Module.finrank ℝ E)) :
      (fun y ↦ ⟪G y, b i⟫_ℝ) = (innerSL ℝ (b i)) ∘ G := by
    ext y
    simp [WithLp.prod_inner_apply, real_inner_comm, mul_comm]
  have hint (i : Unit ⊕ Fin (Module.finrank ℝ E)) :
      IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x (b i))
        (normalHalfSpace (E := E) 0) := by
    have hg : ContDiff ℝ 1 (fun y ↦ ⟪G y, b i⟫_ℝ) :=
      (hg_eq i).symm ▸ ((innerSL ℝ (b i)).contDiff (n := 1)).comp hG
    have hgc : HasCompactSupport (fun y ↦ ⟪G y, b i⟫_ℝ) :=
      hGc.mono' fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])
    have hc : Continuous fun x ↦ fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x (b i) :=
      (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x (b i)) := by
      refine (hgc.fderiv ℝ).mono' fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnx
      have h0 : fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnx
      apply hx
      rw [h0, zero_apply]
    exact (hc.integrable_of_hasCompactSupport hcs).integrableOn
  simp_rw [htr]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm (i : Unit ⊕ Fin (Module.finrank ℝ E)) :
      ∫ x in normalHalfSpace (E := E) 0, fderiv ℝ (fun y ↦ ⟪G y, b i⟫_ℝ) x (b i) =
        -((b i).fst * ∫ x' : E, ⟪G (WithLp.toLp 2 (0, x')), b i⟫_ℝ) :=
    setIntegral_normalHalfSpace_fderiv_apply
      ((hg_eq i).symm ▸ ((innerSL ℝ (b i)).contDiff (n := 1)).comp hG)
      (hGc.mono' fun x hx ↦ by
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])) 0 (b i)
  simp_rw [hterm, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hfst : (b (Sum.inl ())).fst = 1 := by
    simp [b, OrthonormalBasis.prod_apply]
  have hip (x' : E) : ⟪G (WithLp.toLp 2 (0, x')), b (Sum.inl ())⟫_ℝ =
      (G (WithLp.toLp 2 (0, x'))).fst := by
    simp [b, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]
  have htang : ∑ j : Fin (Module.finrank ℝ E),
      -((b (Sum.inr j)).fst * ∫ x' : E, ⟪G (WithLp.toLp 2 (0, x')), b (Sum.inr j)⟫_ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [b, OrthonormalBasis.prod_apply]
  rw [htang, add_zero, hfst, one_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hip)

private lemma smoothTransition_cutoff_one {ε t : ℝ} (hε : 0 < ε) (ht : -ε / 4 ≤ t) :
    Real.smoothTransition (4 * t / ε + 2) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : -1 ≤ 4 * t / ε := by
    rw [le_div_iff₀ hε]
    linarith
  linarith

private lemma smoothTransition_cutoff_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε / 2) :
    Real.smoothTransition (4 * t / ε + 2) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 * t / ε ≤ -2 := by
    rw [div_le_iff₀ hε]
    linarith
  linarith

/-- **Regularized Picone identity on the half-space for test functions.** For `2 ≤ dim E`,
`ε > 0`, and `φ ∈ 𝓓(ℝ × E, ℝ)`, letting `w_ε(x) = katoSupersolution E (x + (ε, 0))`,
`∫_H ‖∇φ - (φ / w_ε) • ∇w_ε‖² + ∫_E φ(0, x')² (-∂₁w(ε, x') / w(ε, x')) = ∫_H ‖∇φ‖²`. -/
theorem kato_picone_identity_testFunction (hm : 2 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    (∫ x in normalHalfSpace (E := E) 0,
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x -
          ((φ x) / katoSupersolution E (x + WithLp.toLp 2 (ε, (0 : E)))) •
            ∇ (fun y ↦ katoSupersolution E (y + WithLp.toLp 2 (ε, (0 : E)))) x‖ ^ 2) +
      (∫ x' : E, (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
        (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
          katoSupersolution E (WithLp.toLp 2 (ε, x')))) =
      ∫ x in normalHalfSpace (E := E) 0, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2 := by
  set X := WithLp 2 (ℝ × E)
  set wε : X → ℝ := fun x ↦ katoSupersolution E (x + WithLp.toLp 2 (ε, (0 : E)))
  set η : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t / ε + 2)
  set G : X → X := fun x ↦ (η x.fst * ((φ x) ^ 2 / wε x)) • ∇ wε x
  have hfst_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : X ↦ x.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).contDiff
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : X ↦ η x.fst) :=
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const ε).add contDiff_const)).comp hfst_cd
  have hw_pos : ∀ {x : X}, -ε < x.fst → 0 < wε x := fun {x} hx ↦ by
    refine katoSupersolution_pos_of_fst_pos hm ?_
    rw [WithLp.add_fst, WithLp.toLp_fst]
    change -ε < x.ofLp.1 at hx
    change 0 < x.ofLp.1 + ε
    linarith
  have hw_c2 : ∀ {x : X}, -ε < x.fst → ContDiffAt ℝ 2 wε x := fun hx ↦
    contDiffAt_katoSupersolution_add hm hx
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : X → ℝ) := φ.contDiff
  have hG_cd : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge x.fst (-ε / 2) with hx | hx
    · have hev : G =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ E).fst
          continuous_const).mem_nhds hx] with y (hy : y.fst < -ε / 2)
        simp [G, η, smoothTransition_cutoff_zero hε hy.le]
      exact (contDiffAt_const (c := (0 : X))).congr_of_eventuallyEq hev
    · have hxε : -ε < x.fst := by linarith
      have hsc : ContDiffAt ℝ 1 (fun y : X ↦ η y.fst * ((φ y) ^ 2 / wε y)) x :=
        ((hη_cd.contDiffAt.of_le (by simp)).mul
          (((hφ_cd.contDiffAt.of_le (by simp)).pow 2).div
            ((hw_c2 hxε).of_le (by simp)) (hw_pos hxε).ne'))
      have hgr : ContDiffAt ℝ 1 (∇ wε) x := (hw_c2 hxε).gradient_right (m := 1) (by norm_num)
      exact hsc.smul hgr
  have hGc : HasCompactSupport G := by
    refine .of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ ?_
    by_contra hnx
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hnx
    exact hx (by simp [G, h0])
  have hdiv_ibp := setIntegral_normalHalfSpace_trace_fderiv hG_cd hGc
  have hη_one_nhds : ∀ {x : X}, -ε / 4 < x.fst → (fun y : X ↦ η y.fst) =ᶠ[𝓝 x] fun _ ↦ 1 := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_const
      (WithLp.prod_continuous_ofLp 2 ℝ E).fst).mem_nhds hx] with y (hy : -ε / 4 < y.fst)
    exact smoothTransition_cutoff_one hε hy.le
  have hG_eq_on_half : ∀ x ∈ (normalHalfSpace (E := E) 0 : Set X),
      LinearMap.trace ℝ X (fderiv ℝ G x : X →ₗ[ℝ] X) =
        ‖∇ (φ : X → ℝ) x‖ ^ 2 - ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2 := by
    intro x hx
    rw [SetLike.mem_coe, mem_normalHalfSpace] at hx
    change 0 < x.fst at hx
    have hxε : -ε < x.fst := by linarith
    have hx4 : -ε / 4 < x.fst := by linarith
    have hevG : G =ᶠ[𝓝 x] fun y ↦ ((φ y) ^ 2 / wε y) • ∇ wε y := by
      filter_upwards [hη_one_nhds hx4] with y hy
      simp [G, hy]
    rw [hevG.fderiv_eq]
    have hφd : DifferentiableAt ℝ (φ : X → ℝ) x := hφ_cd.differentiable (by simp) x
    have hwd : DifferentiableAt ℝ wε x := (hw_c2 hxε).differentiableAt (by simp)
    have hw0 : wε x ≠ 0 := (hw_pos hxε).ne'
    have hgd : DifferentiableAt ℝ (∇ wε) x :=
      ((hw_c2 hxε).gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hΔ0 : LinearMap.trace ℝ X (fderiv ℝ (∇ wε) x : X →ₗ[ℝ] X) = 0 := by
      have h1 := laplacian_eq_trace_iteratedGradientChain_one wε x
      rw [iteratedGradientChain_succ, iteratedGradientChain_zero] at h1
      rw [← h1, laplacian_katoSupersolution_add hm hxε]
    have hfh : HasFDerivAt (fun y ↦ (φ y) ^ 2 / wε y)
        (((wε x) ^ 2)⁻¹ • (wε x • ((2 * φ x) • fderiv ℝ (φ : X → ℝ) x) -
          (φ x) ^ 2 • fderiv ℝ wε x)) x := by
      have hsq : HasFDerivAt (fun y ↦ (φ y) ^ 2) ((2 * φ x) • fderiv ℝ (φ : X → ℝ) x) x := by
        refine (hφd.hasFDerivAt.pow 2).congr_fderiv ?_
        ext v
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
        ring
      have hinv : HasFDerivAt (fun y ↦ (wε y)⁻¹) (-((wε x) ^ 2)⁻¹ • fderiv ℝ wε x) x :=
        (hasDerivAt_inv hw0).comp_hasFDerivAt x hwd.hasFDerivAt
      have heq_div : (fun y ↦ (φ y) ^ 2 / wε y) = fun y ↦ (φ y) ^ 2 * (wε y)⁻¹ := by
        ext y; exact div_eq_mul_inv _ _
      rw [heq_div]
      refine (hsq.mul hinv).congr_fderiv ?_
      ext v
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      field_simp [hw0]
      ring
    have hhd : DifferentiableAt ℝ (fun y ↦ (φ y) ^ 2 / wε y) x := hfh.differentiableAt
    rw [trace_fderiv_smul hhd hgd, hΔ0, mul_zero, zero_add, hfh.fderiv]
    simp only [smul_apply, sub_apply, smul_eq_mul, ← toDual_gradient]
    rw [toDual_apply_apply, toDual_apply_apply, real_inner_self_eq_norm_sq]
    have hsq_exp : ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2 =
        ‖∇ (φ : X → ℝ) x‖ ^ 2 - 2 * (φ x / wε x) * ⟪∇ (φ : X → ℝ) x, ∇ wε x⟫_ℝ +
          (φ x / wε x) ^ 2 * ‖∇ wε x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hsq_exp]
    field_simp [hw0]
    ring
  have hbdry : -∫ x' : E, (G (WithLp.toLp 2 (0, x'))).fst =
      ∫ x' : E, (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
        (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
          katoSupersolution E (WithLp.toLp 2 (ε, x'))) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x' ↦ ?_)
    have h0 : (WithLp.toLp 2 ((0 : ℝ), x')).fst = 0 := WithLp.toLp_fst _
    have hη0 : η 0 = 1 := smoothTransition_cutoff_one hε (by linarith)
    have hgrad_fst : (∇ wε (WithLp.toLp 2 (0, x'))).fst =
        fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) := by
      have h1 : (∇ wε (WithLp.toLp 2 (0, x'))).fst =
          ⟪∇ wε (WithLp.toLp 2 (0, x')), WithLp.toLp 2 (1, (0 : E))⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, inner_zero_right, add_zero, one_mul]
        rfl
      rw [h1, real_inner_comm, inner_gradient_right, conj_trivial]
      have htr : fderiv ℝ wε (WithLp.toLp 2 (0, x')) =
          fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (0, x') + WithLp.toLp 2 (ε, (0 : E))) :=
        fderiv_comp_add_right (WithLp.toLp 2 (ε, (0 : E))) (f := katoSupersolution E)
          (x := WithLp.toLp 2 (0, x'))
      have hpt : WithLp.toLp 2 ((0 : ℝ), x') + WithLp.toLp 2 (ε, (0 : E)) =
          WithLp.toLp 2 (ε, x') := by
        apply (WithLp.ext_iff 2).2
        rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        exact Prod.ext (zero_add ε) (add_zero x')
      rw [hpt] at htr
      rw [htr]
    have hw_pt : wε (WithLp.toLp 2 (0, x')) = katoSupersolution E (WithLp.toLp 2 (ε, x')) := by
      dsimp [wε]
      congr 1
      apply (WithLp.ext_iff 2).2
      rw [WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
      exact Prod.ext (zero_add ε) (add_zero x')
    dsimp only [G]
    rw [h0, hη0, one_mul, WithLp.smul_fst, smul_eq_mul, hgrad_fst, hw_pt]
    ring
  have hG_int : IntegrableOn (fun x ↦ LinearMap.trace ℝ X (fderiv ℝ G x : X →ₗ[ℝ] X))
      (normalHalfSpace (E := E) 0) := by
    have heq_tr : (fun x ↦ LinearMap.trace ℝ X (fderiv ℝ G x : X →ₗ[ℝ] X)) =
        fun x ↦ traceCLM ℝ X (fderiv ℝ G x) := by
      ext x; rw [traceCLM_apply]
    rw [heq_tr]
    exact (((traceCLM ℝ X).continuous.comp
      (hG_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (by
        refine .of_support_subset_isCompact (hGc.fderiv ℝ) fun x hx ↦ ?_
        by_contra hnx
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx]))).integrableOn
  have hgrad_cont : Continuous (∇ (φ : X → ℝ)) := hφ_cd.continuous_gradient (by simp)
  have hgrad_int : IntegrableOn (fun x ↦ ‖∇ (φ : X → ℝ) x‖ ^ 2) (normalHalfSpace (E := E) 0) :=
    ((hgrad_cont.norm.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.gradient.norm.comp_left (zero_pow two_ne_zero))).integrableOn
  have hpic_eq : ∫ x in normalHalfSpace (E := E) 0,
        LinearMap.trace ℝ X (fderiv ℝ G x : X →ₗ[ℝ] X) =
      (∫ x in normalHalfSpace (E := E) 0, ‖∇ (φ : X → ℝ) x‖ ^ 2) -
        ∫ x in normalHalfSpace (E := E) 0,
          ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2 := by
    have hsub_int : IntegrableOn
        (fun x ↦ ‖∇ (φ : X → ℝ) x‖ ^ 2 - ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2)
        (normalHalfSpace (E := E) 0) :=
      hG_int.congr_fun hG_eq_on_half (normalHalfSpace (E := E) 0).isOpen.measurableSet
    have hrem_int : IntegrableOn (fun x ↦ ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2)
        (normalHalfSpace (E := E) 0) := by
      have heq : (fun x ↦ ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2) =
          fun x ↦ ‖∇ (φ : X → ℝ) x‖ ^ 2 -
            (‖∇ (φ : X → ℝ) x‖ ^ 2 - ‖∇ (φ : X → ℝ) x - (φ x / wε x) • ∇ wε x‖ ^ 2) := by
        ext x; ring
      rw [heq]
      exact hgrad_int.sub hsub_int
    rw [setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet hG_eq_on_half,
      integral_sub hgrad_int hrem_int]
  rw [hdiv_ibp, hbdry] at hpic_eq
  linarith

private lemma kato_reg_inequality_testFunction (hm : 2 ≤ Module.finrank ℝ E) {ε : ℝ}
    (hε : 0 < ε) (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Integrable (fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
        (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
          katoSupersolution E (WithLp.toLp 2 (ε, x')))) volume ∧
      ∫ x' : E, (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
        (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
          katoSupersolution E (WithLp.toLp 2 (ε, x'))) ≤
        ∫ x in normalHalfSpace (E := E) 0, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2 := by
  have he : IsClosedEmbedding (fun y : E ↦ WithLp.toLp 2 ((0 : ℝ), y)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
      (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight 0) (isClosedMap_prodMk_left 0))
  have hφ_c : Continuous fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 :=
    (φ.continuous.comp he.continuous).pow 2
  have hφ_supp : HasCompactSupport fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 :=
    (φ.hasCompactSupport.comp_isClosedEmbedding he).comp_left (zero_pow two_ne_zero)
  have hslice : Continuous fun x' : E ↦ WithLp.toLp 2 (ε, x') :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hw_cont : Continuous fun x' : E ↦ katoSupersolution E (WithLp.toLp 2 (ε, x')) := by
    refine continuous_iff_continuousAt.2 fun x' ↦ ?_
    have hca : ContinuousAt (katoSupersolution E) (WithLp.toLp 2 (ε, x')) :=
      (contDiffAt_katoSupersolution hm (x := WithLp.toLp 2 (ε, x'))
        (by simpa using hε)).continuousAt
    exact ContinuousAt.comp (g := katoSupersolution E) hca hslice.continuousAt
  have hfd_cont : Continuous fun x' : E ↦
      fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) := by
    refine continuous_iff_continuousAt.2 fun x' ↦ ?_
    have hca : ContinuousAt (fun z ↦ fderiv ℝ (katoSupersolution E) z (WithLp.toLp 2 (1, (0 : E))))
        (WithLp.toLp 2 (ε, x')) :=
      ((contDiffAt_katoSupersolution hm (x := WithLp.toLp 2 (ε, x'))
        (by simpa using hε)).fderiv_right (m := 1) le_rfl).continuousAt.clm_apply
          continuousAt_const
    exact ContinuousAt.comp
      (g := fun z ↦ fderiv ℝ (katoSupersolution E) z (WithLp.toLp 2 (1, (0 : E))))
      hca hslice.continuousAt
  have hcont : Continuous fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
      (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
        katoSupersolution E (WithLp.toLp 2 (ε, x'))) :=
    hφ_c.mul (hfd_cont.neg.div hw_cont fun x' ↦
      (katoSupersolution_pos_of_fst_pos hm (x := WithLp.toLp 2 (ε, x'))
        (by simpa using hε)).ne')
  have hint : Integrable (fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
      (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (ε, x')) (WithLp.toLp 2 (1, (0 : E))) /
        katoSupersolution E (WithLp.toLp 2 (ε, x')))) volume :=
    hcont.integrable_of_hasCompactSupport hφ_supp.mul_right
  refine ⟨hint, ?_⟩
  have hid := kato_picone_identity_testFunction hm hε φ
  have hnonneg : 0 ≤ ∫ x in normalHalfSpace (E := E) 0,
      ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x -
        ((φ x) / katoSupersolution E (x + WithLp.toLp 2 (ε, (0 : E)))) •
          ∇ (fun y ↦ katoSupersolution E (y + WithLp.toLp 2 (ε, (0 : E)))) x‖ ^ 2 :=
    setIntegral_nonneg (normalHalfSpace (E := E) 0).isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

private lemma integrable_and_mul_le_of_lintegral_le {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ x', 0 ≤ f x')
    {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hfatou : ∫⁻ x' : E, ENNReal.ofReal (K * f x') ≤ ENNReal.ofReal B) :
    Integrable f volume ∧ K * ∫ x' : E, f x' ≤ B := by
  have hfin : ∫⁻ x' : E, ENNReal.ofReal (f x') < ⊤ := by
    have hmul_eq : ∫⁻ x' : E, ENNReal.ofReal (K * f x') =
        ENNReal.ofReal K * ∫⁻ x' : E, ENNReal.ofReal (f x') := by
      simp_rw [ENNReal.ofReal_mul hK.le]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hlt : ENNReal.ofReal K * ∫⁻ x' : E, ENNReal.ofReal (f x') < ⊤ := by
      rw [← hmul_eq]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by simp [hK])] at hlt
    exact lt_irrefl ⊤ hlt
  have hint : Integrable f volume := by
    refine ⟨hf_meas, ?_⟩
    have hae : (fun x' ↦ ‖f x'‖ₑ) = fun x' ↦ ENNReal.ofReal (f x') := by
      ext x'; simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn x')]
    simpa only [HasFiniteIntegral, hae] using hfin
  refine ⟨hint, ?_⟩
  have hlhs : ENNReal.ofReal (K * ∫ x' : E, f x') = ∫⁻ x' : E, ENNReal.ofReal (K * f x') := by
    rw [← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Eventually.of_forall fun x' ↦ mul_nonneg hK.le (hf_nn x'))
  rw [← hlhs] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hfatou

private lemma lintegral_kato_testFunction_le (hm : 2 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∫⁻ x' : E, ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
        ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖)) ≤
      ENNReal.ofReal (∫ x in normalHalfSpace (E := E) 0,
        ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) := by
  have hnpos : 0 < Module.finrank ℝ E := by omega
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  have hnull : ∀ᵐ x' : E ∂volume, x' ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  let εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεpos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let g : ℕ → E → ℝ := fun k x' ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 *
    (-fderiv ℝ (katoSupersolution E) (WithLp.toLp 2 (εseq k, x')) (WithLp.toLp 2 (1, (0 : E))) /
      katoSupersolution E (WithLp.toLp 2 (εseq k, x')))
  let F : ℕ → E → ℝ≥0∞ := fun k x' ↦ ENNReal.ofReal (g k x')
  have hg_int (k : ℕ) : Integrable (g k) volume :=
    (kato_reg_inequality_testFunction hm (hεpos k) φ).1
  have hg_nonneg (k : ℕ) (x' : E) : 0 ≤ g k x' :=
    mul_nonneg (sq_nonneg _) (neg_fderiv_katoSupersolution_div_nonneg hm (hεpos k) x')
  have hF_meas (k : ℕ) : AEMeasurable (F k) volume :=
    (hg_int k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ x' : E ∂volume,
      Tendsto (fun k ↦ F k x') atTop
        (𝓝 (ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
          ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖)))) := by
    filter_upwards [hnull] with x' hx'
    have hε_gt : Tendsto εseq atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within εseq hεlim
        (Eventually.of_forall hεpos)
    have hratio := (tendsto_neg_fderiv_katoSupersolution_div_nhdsGT_zero hm hx').comp hε_gt
    have hmul :=
      ((tendsto_const_nhds (x := (φ (WithLp.toLp 2 (0, x'))) ^ 2)).mul hratio).congr
        (fun k ↦ by dsimp only [Function.comp_def])
    rw [show (φ (WithLp.toLp 2 (0, x'))) ^ 2 * (katoTraceConst (Module.finrank ℝ E + 1) / ‖x'‖) =
        katoTraceConst (Module.finrank ℝ E + 1) * ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) by
      ring] at hmul
    exact ENNReal.tendsto_ofReal hmul
  have hae_eq : (fun x' : E ↦ ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
        ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖))) =ᵐ[volume]
      fun x' ↦ atTop.liminf fun k ↦ F k x' := by
    filter_upwards [hlim_ae] with x' hx'
    exact hx'.liminf_eq.symm
  calc ∫⁻ x' : E, ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
          ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖))
      = ∫⁻ x' : E, atTop.liminf fun k ↦ F k x' := lintegral_congr_ae hae_eq
    _ ≤ atTop.liminf fun k ↦ ∫⁻ x' : E, F k x' := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (∫ x in normalHalfSpace (E := E) 0,
          ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨k, hkb⟩ := hb.exists
        have hk_eq : ∫⁻ x' : E, F k x' = ENNReal.ofReal (∫ x' : E, g k x') :=
          (ofReal_integral_eq_lintegral_ofReal (hg_int k)
            (Eventually.of_forall (hg_nonneg k))).symm
        have hk_le : ENNReal.ofReal (∫ x' : E, g k x') ≤
            ENNReal.ofReal (∫ x in normalHalfSpace (E := E) 0,
              ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (kato_reg_inequality_testFunction hm (hεpos k) φ).2
        exact hkb.trans (hk_eq ▸ hk_le)

private lemma integrable_and_kato_testFunction (hm : 2 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Integrable (fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) volume ∧
      katoTraceConst (Module.finrank ℝ E + 1) *
          ∫ x' : E, (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖ ≤
        ∫ x in normalHalfSpace (E := E) 0, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2 := by
  have he : Continuous fun y : E ↦ WithLp.toLp 2 ((0 : ℝ), y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) volume :=
    ((φ.continuous.comp he).pow 2).measurable.div measurable_norm |>.aestronglyMeasurable
  exact integrable_and_mul_le_of_lintegral_le hmeas
    (fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _))
    (katoTraceConst_pos (by omega))
    (setIntegral_nonneg (normalHalfSpace (E := E) 0).isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
    (lintegral_kato_testFunction_le hm φ)

/-- For every test function `φ ∈ 𝓓(ℝ × E, ℝ)` in dimension `2 ≤ dim E`,
`x' ↦ φ(0, x')² / ‖x'‖` is integrable on `E`. -/
theorem integrable_testFunction_halfSpace_sq_div_norm (hm : 2 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Integrable (fun x' : E ↦ (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) volume :=
  (integrable_and_kato_testFunction hm φ).1

/-- **Kato's sharp trace Hardy inequality for smooth compactly supported test functions** on the
half-space `normalHalfSpace 0`, for `2 ≤ dim E`. -/
theorem kato_testFunction_halfSpace_trace_inequality (hm : 2 ≤ Module.finrank ℝ E)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    katoTraceConst (Module.finrank ℝ E + 1) *
        ∫ x' : E, (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖ ≤
      ∫ x in normalHalfSpace (E := E) 0, ‖∇ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2 :=
  (integrable_and_kato_testFunction hm φ).2

end HalfSpaceTest

end MeasureTheory

/-! ### 2. Extension to `H¹(normalHalfSpace 0)` and `H¹(normalEpigraph φ)` -/

namespace TauCeti.W1p

open Filter InnerProductSpace MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

section SobolevExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_seq_testFunction_halfSpace
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∃ χ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      (∀ᵐ x' : E ∂volume,
        Tendsto (fun i ↦ (χ i : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (0, x')))
          atTop (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x'))) ∧
      Tendsto (fun i ↦ ∫ x in normalHalfSpace (E := E) 0,
          ‖∇ (χ i : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2)
        atTop (𝓝 (∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2)) := by
  set w := W1p.extendByReflectionL (E := E) (p := 2) 0 u
  have hdense := W1p.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨φ, hφ_mem, hφ_lim⟩ := mem_closure_iff_seq_limit.mp
    (hdense.closure_eq ▸ Set.mem_univ w)
  choose ψ hψ using hφ_mem
  have hψ_lim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)) atTop (𝓝 w) := by
    simpa only [hψ] using hφ_lim
  have htr_lim : Tendsto
      (fun k ↦ W1p.hyperplaneTrace ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)))
      atTop (𝓝 (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u)) := by
    rw [W1p.halfSpaceTrace_apply]
    exact ((W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).continuous.tendsto
      w).comp hψ_lim
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htr_lim).exists_seq_tendsto_ae
  refine ⟨fun i ↦ ψ (ns i), ?_, ?_⟩
  · have htrace_ae (i : ℕ) :
        W1p.hyperplaneTrace ENNReal.ofNat_ne_top 0
            (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns i))) =ᵐ[volume]
          fun x' : E ↦ (ψ (ns i) : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (0, x')) :=
      W1p.hyperplaneTrace_ofTestFunction_apply_ae ENNReal.ofNat_ne_top 0 (ψ (ns i))
    filter_upwards [hae, ae_all_iff.mpr htrace_ae] with x' hx' hi
    exact hx'.congr fun i ↦ hi i
  · have hres : Tendsto (fun k ↦ W1p.restrictL (mu := volume) (p := 2)
          (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k))) atTop (𝓝 u) := by
      have h1 := ((W1p.restrictL (mu := volume) (p := 2)
        (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)).continuous.tendsto
        (W1p.extendByReflectionL (E := E) (p := 2) 0 u)).comp hψ_lim
      simpa only [W1p.restrictL_extendByReflectionL, Function.comp_def] using h1
    let Gmap := (W1p.gradient (mu := volume) (Omega := normalHalfSpace (E := E) 0) (p := 2))
    have hGu : ‖Gmap u‖ ^ 2 =
        ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2 := by
      dsimp only [Gmap]
      rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hg : Tendsto (fun k ↦ ‖Gmap (W1p.restrictL (mu := volume) (p := 2)
          (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ k)))‖ ^ 2)
        atTop (𝓝 (‖Gmap u‖ ^ 2)) :=
      ((Gmap.continuous.norm.pow 2).tendsto u).comp hres
    have hsub := hg.comp hns.tendsto_atTop
    rw [← hGu]
    refine hsub.congr' (Eventually.of_forall fun i ↦ ?_)
    have heq_grad : W1p.gradient (W1p.restrictL (mu := volume) (p := 2)
          (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (ψ (ns i)))) =ᵐ[
          volume.restrict (normalHalfSpace (E := E) 0)]
        ∇ (ψ (ns i) : WithLp 2 (ℝ × E) → ℝ) := by
      apply (W1p.gradient_restrictL_ae le_top _).trans
      rw [W1p.gradient_ofTestFunctionₗ]
      have hφg := gradientTestFunctionLp_apply_ae (mu := volume) 2 (ψ (ns i))
      simp only [Opens.coe_top, Measure.restrict_univ] at hφg
      exact hφg.filter_mono (ae_mono Measure.restrict_le_self)
    dsimp only [Gmap, Function.comp_def]
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (heq_grad.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma integrable_and_kato_halfSpace_of_w1p (hm : 2 ≤ Module.finrank ℝ E)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    Integrable (fun x' : E ↦
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖) volume ∧
      katoTraceConst (Module.finrank ℝ E + 1) *
          ∫ x' : E, (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ ≤
        ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2 := by
  obtain ⟨χ, hlim_pt, hgrad_lim⟩ := exists_seq_testFunction_halfSpace u
  have hK : 0 < katoTraceConst (Module.finrank ℝ E + 1) := katoTraceConst_pos (by omega)
  let F : ℕ → E → ℝ≥0∞ := fun i x' ↦
    ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
      (((χ i : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖))
  have hF_meas (i : ℕ) : AEMeasurable (F i) volume :=
    ((integrable_testFunction_halfSpace_sq_div_norm hm (χ i)).const_mul
      _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlim_F : ∀ᵐ x' : E ∂volume,
      Tendsto (fun i ↦ F i x') atTop
        (𝓝 (ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
          ((W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖)))) := by
    filter_upwards [hlim_pt] with x' hx'
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.mul ((hx'.pow 2).div_const ‖x'‖))
  have hae_F : (fun x' : E ↦ ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
        ((W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖))) =ᵐ[volume]
      fun x' ↦ atTop.liminf fun i ↦ F i x' := by
    filter_upwards [hlim_F] with x' hx'
    exact hx'.liminf_eq.symm
  have hfatou : ∫⁻ x' : E, ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
        ((W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖)) ≤
      ENNReal.ofReal (∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2) := by
    calc ∫⁻ x' : E, ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
            ((W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖))
        = ∫⁻ x' : E, atTop.liminf fun i ↦ F i x' := lintegral_congr_ae hae_F
      _ ≤ atTop.liminf fun i ↦ ∫⁻ x' : E, F i x' := lintegral_liminf_le' hF_meas
      _ ≤ atTop.liminf fun i ↦ ENNReal.ofReal
            (∫ x in normalHalfSpace (E := E) 0, ‖∇ (χ i : WithLp 2 (ℝ × E) → ℝ) x‖ ^ 2) := by
          refine liminf_le_liminf (.of_forall fun i ↦ ?_)
          have hi_eq : ∫⁻ x' : E, F i x' = ENNReal.ofReal (katoTraceConst (Module.finrank ℝ E + 1) *
              ∫ x' : E, ((χ i : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) := by
            rw [← integral_const_mul]
            exact (ofReal_integral_eq_lintegral_ofReal
              ((integrable_testFunction_halfSpace_sq_div_norm hm (χ i)).const_mul _)
              (Eventually.of_forall fun x' ↦
                mul_nonneg hK.le (div_nonneg (sq_nonneg _) (norm_nonneg _)))).symm
          rw [hi_eq]
          exact ENNReal.ofReal_le_ofReal (kato_testFunction_halfSpace_trace_inequality hm (χ i))
      _ = ENNReal.ofReal (∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2) :=
          (ENNReal.tendsto_ofReal hgrad_lim).liminf_eq
  have hmeas : AEStronglyMeasurable
      (fun x' : E ↦ (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖) volume :=
    ((Lp.aestronglyMeasurable _).pow 2).mul measurable_norm.inv.aestronglyMeasurable |>.congr
      (Eventually.of_forall fun x' ↦ (div_eq_mul_inv _ _).symm)
  exact integrable_and_mul_le_of_lintegral_le hmeas
    (fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)) hK
    (setIntegral_nonneg (normalHalfSpace (E := E) 0).isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
    hfatou

/-- For `2 ≤ dim E` and any `u ∈ W^{1,2}(normalHalfSpace 0)`, the boundary trace quotient
`x' ↦ (halfSpaceTrace u x')² / ‖x'‖` is integrable on `E`. -/
theorem integrable_halfSpaceTrace_sq_div_norm (hm : 2 ≤ Module.finrank ℝ E)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    Integrable (fun x' : E ↦
      (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖) volume :=
  (integrable_and_kato_halfSpace_of_w1p hm u).1

/-- **Kato's sharp trace Hardy inequality on the half-space.** For `2 ≤ dim E` and every
`u ∈ W^{1,2}(normalHalfSpace 0)`,
`katoTraceConst (dim E + 1) * ∫_E (Tr u x')² / ‖x'‖ ≤ ∫_{normalHalfSpace 0} ‖∇u‖²`. -/
theorem kato_halfSpace_trace_inequality (hm : 2 ≤ Module.finrank ℝ E)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    katoTraceConst (Module.finrank ℝ E + 1) *
        ∫ x' : E, (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ ≤
      ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u x‖ ^ 2 :=
  (integrable_and_kato_halfSpace_of_w1p hm u).2

/-- For `2 ≤ dim E`, a `K`-Lipschitz continuous graph height `φ : C(E, ℝ)`, and any
`u ∈ W^{1,2}(normalEpigraph φ)`, the boundary trace quotient
`x' ↦ (normalEpigraphTrace u x')² / ‖x'‖` is integrable on `E`. -/
theorem integrable_normalEpigraphTrace_sq_div_norm (hm : 2 ≤ Module.finrank ℝ E)
    {K : ℝ≥0} {φ : C(E, ℝ)} (hφ : LipschitzWith K φ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) 2) :
    Integrable (fun x' : E ↦
      (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u x') ^ 2 / ‖x'‖) volume := by
  simpa only [W1p.normalEpigraphTrace_apply] using
    W1p.integrable_halfSpaceTrace_sq_div_norm hm (W1p.normalEpigraphEquivL hφ u)

/-- **Kato's trace Hardy inequality on a Lipschitz epigraph.** For `2 ≤ dim E`, a `K`-Lipschitz
continuous function `φ : C(E, ℝ)`, and every `u ∈ W^{1,2}(normalEpigraph φ)`,
`katoTraceConst (dim E + 1) / (1 + K)² * ∫_E (Tr u x')² / ‖x'‖ ≤ ∫_{normalEpigraph φ} ‖∇u‖²`. -/
theorem kato_normalEpigraph_trace_inequality (hm : 2 ≤ Module.finrank ℝ E)
    {K : ℝ≥0} {φ : C(E, ℝ)} (hφ : LipschitzWith K φ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) 2) :
    katoTraceConst (Module.finrank ℝ E + 1) / (1 + (K : ℝ)) ^ 2 *
        ∫ x' : E, (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u x') ^ 2 / ‖x'‖ ≤
      ∫ x in normalEpigraph φ, ‖W1p.gradient u x‖ ^ 2 := by
  set v := W1p.normalEpigraphEquivL (p := 2) hφ u
  have hv_kato := W1p.kato_halfSpace_trace_inequality hm v
  have htr_eq : W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u =
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v :=
    W1p.normalEpigraphTrace_apply ENNReal.ofNat_ne_top hφ u
  set T := (graphFlattening φ φ.continuous).symm
  have hT_lip : LipschitzWith (1 + K) T := lipschitzWith_graphFlattening_symm hφ
  have hT_pre : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      T ⁻¹' (normalEpigraph φ : Set (WithLp 2 (ℝ × E))) := by
    rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
    ext x
    exact mem_normalHalfSpace 0 x
  have hT_mp : MeasurePreserving T (volume.restrict (normalHalfSpace (E := E) 0))
      (volume.restrict (normalEpigraph φ)) :=
    hT_pre ▸ (measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
      (normalEpigraph φ).isOpen.measurableSet
  have hgrad_ae := W1p.gradient_normalEpigraphEquivL_ae hφ u
  have hpt_bound : (fun x ↦ ‖W1p.gradient v x‖ ^ 2) ≤ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
      fun x ↦ (1 + (K : ℝ)) ^ 2 * ‖W1p.gradient u (T x)‖ ^ 2 := by
    filter_upwards [hgrad_ae] with x hx
    rw [hx]
    have h1 : ‖ContinuousLinearMap.adjoint (fderiv ℝ T x) (W1p.gradient u (T x))‖ ≤
        (1 + (K : ℝ)) * ‖W1p.gradient u (T x)‖ := by
      refine ((ContinuousLinearMap.adjoint (fderiv ℝ T x)).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      have hfd : ‖fderiv ℝ T x‖ ≤ (1 + (K : ℝ)) := by
        simpa using norm_fderiv_le_of_lipschitz ℝ hT_lip
      exact mul_le_mul_of_nonneg_right hfd (norm_nonneg _)
    calc ‖ContinuousLinearMap.adjoint (fderiv ℝ T x) (W1p.gradient u (T x))‖ ^ 2
        ≤ ((1 + (K : ℝ)) * ‖W1p.gradient u (T x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + (K : ℝ)) ^ 2 * ‖W1p.gradient u (T x)‖ ^ 2 := by ring
  have hint_v : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ 2)
      (volume.restrict (normalHalfSpace (E := E) 0)) :=
    (Lp.memLp (W1p.gradient v)).integrable_norm_pow two_ne_zero
  have hint_u : Integrable (fun y ↦ ‖W1p.gradient u y‖ ^ 2)
      (volume.restrict (normalEpigraph φ)) :=
    (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero
  have hint_uT : Integrable (fun x ↦ (1 + (K : ℝ)) ^ 2 * ‖W1p.gradient u (T x)‖ ^ 2)
      (volume.restrict (normalHalfSpace (E := E) 0)) :=
    (hT_mp.integrable_comp_of_integrable hint_u).const_mul _
  have hgrad_int_le : ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient v x‖ ^ 2 ≤
      (1 + (K : ℝ)) ^ 2 * ∫ y in normalEpigraph φ, ‖W1p.gradient u y‖ ^ 2 := by
    calc ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient v x‖ ^ 2
        ≤ ∫ x in normalHalfSpace (E := E) 0,
            (1 + (K : ℝ)) ^ 2 * ‖W1p.gradient u (T x)‖ ^ 2 :=
          integral_mono_ae hint_v hint_uT hpt_bound
      _ = (1 + (K : ℝ)) ^ 2 * ∫ x in normalHalfSpace (E := E) 0, ‖W1p.gradient u (T x)‖ ^ 2 :=
          integral_const_mul _ _
      _ = (1 + (K : ℝ)) ^ 2 * ∫ y in normalEpigraph φ, ‖W1p.gradient u y‖ ^ 2 := by
          congr 1
          exact hT_mp.integral_comp' (f := (graphFlattening φ φ.continuous).symm.toMeasurableEquiv)
            (fun y ↦ ‖W1p.gradient u y‖ ^ 2)
  have h1K : 0 < (1 + (K : ℝ)) ^ 2 := by positivity
  rw [htr_eq]
  rw [div_mul_eq_mul_div, div_le_iff₀' h1K]
  exact hv_kato.trans hgrad_int_le

end SobolevExtension

end TauCeti.W1p

/-! ### 3. Concrete four-dimensional active witnesses (`K₄ = 2 / π`) -/

namespace MeasureTheory

open Filter InnerProductSpace Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal

section Witness

private lemma positive_weighted_trace_of_bump
    (χ : ContDiffBump (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))))
    (hχ1 : χ.rIn = 1) :
    let φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))), ℝ) :=
      ⟨χ, χ.contDiff, χ.hasCompactSupport, by simp⟩
    0 < ∫ x' : EuclideanSpace ℝ (Fin 3),
      ((φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖) := by
  intro φ
  have hm : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hint := integrable_testFunction_halfSpace_sq_div_norm hm φ
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x' ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)) hint]
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0} ⊆
      Function.support fun x' : EuclideanSpace ℝ (Fin 3) ↦
        (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖ := by
    intro x' ⟨hx1, hx0⟩
    have hnorm : ‖WithLp.toLp 2 ((0 : ℝ), x')‖ ≤ χ.rIn := by
      rw [hχ1, WithLp.prod_norm_eq_of_L2]
      simpa using (mem_ball_zero_iff.mp hx1).le
    have hval : φ (WithLp.toLp 2 (0, x')) = 1 :=
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hnorm)
    have hpos : 0 < ‖x'‖ := norm_pos_iff.mpr (by simpa using hx0)
    simp [hval, hpos.ne']
  have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \
      {(0 : EuclideanSpace ℝ (Fin 3))}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \
      {(0 : EuclideanSpace ℝ (Fin 3))}).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_, ?_⟩
    · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      rw [Real.sqrt_lt' one_pos]
      norm_num [Fin.sum_univ_three]
    · intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp at this
  exact (hopen.measure_pos volume hne).trans_le (measure_mono hsub)

/-- Active four-dimensional (`E = EuclideanSpace ℝ (Fin 3)`, `n = 4`, `katoTraceConst 4 = 2 / π`)
witness in `W^{1,2}(normalHalfSpace 0)` with strictly positive weighted trace integral and
Kato's inequality holding with constant `2 / π`. -/
theorem exists_kato_halfSpace_witness_fin_three :
    ∃ u : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))))
        (normalHalfSpace 0) 2,
      katoTraceConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) = 2 / Real.pi ∧
      0 < ∫ x' : EuclideanSpace ℝ (Fin 3),
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ ∧
      (2 / Real.pi) * ∫ x' : EuclideanSpace ℝ (Fin 3),
          (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ ≤
        ∫ x in normalHalfSpace (E := EuclideanSpace ℝ (Fin 3)) 0, ‖W1p.gradient u x‖ ^ 2 := by
  let χ : ContDiffBump (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)))), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, by simp⟩
  let u := W1p.restrictL (le_top : normalHalfSpace
    (E := EuclideanSpace ℝ (Fin 3)) 0 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hm : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hconst : katoTraceConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) = 2 / Real.pi := by
    rw [finrank_euclideanSpace_fin]
    exact katoTraceConst_four
  have htr_ae : W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u =ᵐ[volume]
      fun x' : EuclideanSpace ℝ (Fin 3) ↦ φ (WithLp.toLp 2 (0, x')) := by
    dsimp [u]
    rw [W1p.halfSpaceTrace_restrictL]
    exact W1p.hyperplaneTrace_ofTestFunction_apply_ae ENNReal.ofNat_ne_top 0 φ
  have hint_eq : ∫ x' : EuclideanSpace ℝ (Fin 3),
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ =
      ∫ x' : EuclideanSpace ℝ (Fin 3), (φ (WithLp.toLp 2 (0, x'))) ^ 2 / ‖x'‖ :=
    integral_congr_ae (htr_ae.mono fun x' hx' ↦ by dsimp only; rw [hx'])
  have hpos : 0 < ∫ x' : EuclideanSpace ℝ (Fin 3),
      (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u x') ^ 2 / ‖x'‖ := by
    rw [hint_eq]
    exact positive_weighted_trace_of_bump χ rfl
  have hineq := W1p.kato_halfSpace_trace_inequality hm u
  rw [hconst] at hineq
  exact ⟨u, hconst, hpos, hineq⟩

/-- Active four-dimensional witness for the `1`-Lipschitz epigraph `t > ‖x'‖` on
`EuclideanSpace ℝ (Fin 3)`, with non-zero weighted trace integral and Kato constant
`(2 / π) / 4`. -/
theorem exists_kato_normalEpigraph_witness_fin_three :
    let ψ : C(EuclideanSpace ℝ (Fin 3), ℝ) := ⟨norm, continuous_norm⟩
    ∃ (hψ : LipschitzWith 1 ψ)
      (v : W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))))
        (normalEpigraph ψ) 2),
      0 < ∫ x' : EuclideanSpace ℝ (Fin 3),
        (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hψ v x') ^ 2 / ‖x'‖ ∧
      (2 / Real.pi) / (1 + (1 : ℝ)) ^ 2 * ∫ x' : EuclideanSpace ℝ (Fin 3),
          (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hψ v x') ^ 2 / ‖x'‖ ≤
        ∫ x in normalEpigraph ψ, ‖W1p.gradient v x‖ ^ 2 := by
  intro ψ
  have hψ : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [ψ, Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  obtain ⟨u, _, hpos, _⟩ := exists_kato_halfSpace_witness_fin_three
  let v := (W1p.normalEpigraphEquivL (p := 2) hψ).symm u
  have hv_tr : W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hψ v =
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u := by
    rw [W1p.normalEpigraphTrace_apply]
    simp [v]
  have hm : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hineq := W1p.kato_normalEpigraph_trace_inequality hm hψ v
  have hconst : katoTraceConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) = 2 / Real.pi := by
    rw [finrank_euclideanSpace_fin]
    exact katoTraceConst_four
  rw [hconst] at hineq
  refine ⟨hψ, v, ?_, ?_⟩
  · simpa [hv_tr] using hpos
  · simpa using hineq

end Witness

end MeasureTheory
