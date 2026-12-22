/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.TotalVariation
public import TauCeti.Analysis.Convex.LogConcave

import PaperLib.Analysis.Sobolev.OptimalPoincare.Interval
import PaperLib.Analysis.Sobolev.OptimalPoincare.PlanarBisection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Optimal Convex-Domain Log-Concave Weighted $C^1$ $L^1$ Poincaré Inequality

This module establishes the multi-dimensional log-concave weighted $C^1$ $L^1$ Poincaré
inequality with optimal constant $\mathrm{diam}(U) / 2$ on bounded convex open subsets of
finite-dimensional real inner product spaces, proved in Lean with standard axioms by dimension
induction via planar bisection (`PaperLib.Analysis.Sobolev.OptimalPoincare.PlanarBisection`) and
Prékopa–Leindler marginalization.

## Main declarations

* `MeasureTheory.integrableOn_toReal_and_pos_of_logConcave`: integrability and positivity of a
  bounded positive measurable weight on a nonempty bounded open set.
* `MeasureTheory.setIntegral_norm_mul_le_half_diam_of_logConcave`: zero-mean weighted $C^1$ $L^1$
  Poincaré inequality on bounded convex open sets with sharp constant $\mathrm{diam}(U) / 2$.
* `MeasureTheory.setIntegral_norm_sub_avg_mul_le_half_diam_of_logConcave`: weighted-average form of
  the optimal weighted $C^1$ $L^1$ Poincaré inequality.

## References

* William Ford, *Quantitative Stability, Coercivity and Uniqueness of Optimal Transport Plans*,
  arXiv:2609.35574 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace Module TauCeti
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient

namespace MeasureTheory

private theorem norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ f x)

private theorem gradient_sub_const_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (c : ℝ) (x : E) :
    ∇ (fun y ↦ f y - c) x = ∇ f x := by
  simp [gradient, fderiv_sub_const]

private theorem integrableOn_toReal_of_iSup_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {w : E → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_sup : (⨆ x ∈ U, w x) ≠ ⊤) :
    IntegrableOn (fun x ↦ (w x).toReal) U μ := by
  refine IntegrableOn.of_bound hU_bdd.measure_lt_top hw_meas.ennreal_toReal.aestronglyMeasurable
    (⨆ x ∈ U, w x).toReal (ae_restrict_of_forall_mem hU_open.measurableSet fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hw_sup (le_iSup₂ (f := fun y _ ↦ w y) x hx)

/-- On a nonempty bounded open subset `U`, a measurable weight `w : E → ℝ≥0∞` that is positive on
`U` and satisfies `⨆ x ∈ U, w x ≠ ⊤` has finite, strictly positive Haar integral on `U`. -/
theorem integrableOn_toReal_and_pos_of_logConcave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty) {w : E → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_pos : ∀ x ∈ U, w x ≠ 0) (hw_sup : (⨆ x ∈ U, w x) ≠ ⊤) :
    IntegrableOn (fun x ↦ (w x).toReal) U μ ∧ 0 < ∫ x in U, (w x).toReal ∂μ := by
  have hint := integrableOn_toReal_of_iSup_ne_top (μ := μ) hU_open hU_bdd hw_meas hw_sup
  refine ⟨hint, (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hint).2 ?_⟩
  have hsupp_m : MeasurableSet (Function.support fun x ↦ (w x).toReal) :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage hw_meas.ennreal_toReal
  rw [Measure.restrict_apply hsupp_m]
  refine (hU_open.measure_pos μ hU_ne).trans_le (measure_mono fun x hx ↦ ⟨?_, hx⟩)
  exact Function.mem_support.2 (ENNReal.toReal_pos (hw_pos x hx)
    (ne_top_of_le_ne_top hw_sup (le_iSup₂ (f := fun y _ ↦ w y) x hx))).ne'

private theorem integrableOn_mul_toReal_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {w : E → ℝ≥0∞} (hint_w : IntegrableOn (fun x ↦ (w x).toReal) U μ)
    {f : E → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x ↦ f x * (w x).toReal) U μ := by
  obtain ⟨C, hC⟩ := hU_bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.bdd_mul hint_w
    (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (ae_restrict_of_forall_mem hU_open.measurableSet fun x hx ↦ hC x (subset_closure hx))

private theorem setIntegral_eq_sum_of_pairwise_disjoint_ae_cover
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {U : Set α} {P : ι → Set α}
    (hP_sub : ∀ i, P i ⊆ U) (hP_meas : ∀ i, MeasurableSet (P i))
    (hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hnull : μ (U \ ⋃ i, P i) = 0)
    {f : α → ℝ} (hf : IntegrableOn f U μ) :
    ∫ x in U, f x ∂μ = ∑ i : ι, ∫ x in P i, f x ∂μ := by
  have hae : (⋃ i, P i : Set α) =ᵐ[μ] U :=
    ae_eq_set.2 ⟨measure_mono_null (fun x hx ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
      exact hx.2 (hP_sub i hi)) measure_empty, hnull⟩
  have hunion : (⋃ i, P i) = ⋃ i ∈ (Finset.univ : Finset ι), P i := by simp
  rw [← setIntegral_congr_set hae, hunion]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ hP_meas i)
    (fun i _ j _ hij ↦ hP_disj hij) (fun i _ ↦ hf.mono_set (hP_sub i))

/-- One-dimensional base case (`finrank ℝ E = 1`) of the weighted `C^1` Poincaré inequality. -/
private theorem poincare_logConcave_volume_finrank_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : finrank ℝ E = 1) {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) {w : E → ℝ≥0∞} (hw_lc : LogConcave w)
    (hw_pos : ∀ x ∈ U, w x ≠ 0) (hw_sup : (⨆ x ∈ U, w x) ≠ ⊤)
    {v : E → ℝ} (hv : ContDiff ℝ 1 v) (hmean : ∫ x in U, v x * (w x).toReal = 0) :
    ∫ x in U, |v x| * (w x).toReal ≤
      Metric.diam U / 2 * ∫ x in U, ‖∇ v x‖ * (w x).toReal := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp
  let b : OrthonormalBasis (Fin 1) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  let e₀ : E := b 0
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 0
  let Φ : ℝ ≃ₗᵢ[ℝ] E :=
    { toFun := fun t ↦ t • e₀
      map_add' := fun s t ↦ add_smul s t e₀
      map_smul' := fun r t ↦ by simp [mul_smul]
      invFun := fun x ↦ ⟪e₀, x⟫
      left_inv := fun t ↦ by simp [real_inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
      right_inv := fun x ↦ by
        have hrepr := b.sum_repr' x
        rw [Fin.sum_univ_one] at hrepr
        exact hrepr
      norm_map' := fun t ↦ by simp [norm_smul, he₀] }
  let S : Set ℝ := Φ ⁻¹' U
  have hS_ne : S.Nonempty := hU_ne.preimage Φ.surjective
  have hS_open : IsOpen S := hU_open.preimage Φ.continuous
  have hS_conv : Convex ℝ S := hU_conv.linear_preimage Φ.toLinearMap
  have hS_bdd : Bornology.IsBounded S := Φ.isometry.antilipschitzWith.isBounded_preimage hU_bdd
  let a : ℝ := sInf S
  let b_end : ℝ := sSup S
  have hS_eq : S = Ioo a b_end := by
    ext t
    constructor
    · intro ht
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS_open t ht
      have hL : t - δ / 2 ∈ S := hball <| by
        rw [mem_ball, Real.dist_eq, show (t - δ / 2) - t = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ)]
        linarith
      have hR : t + δ / 2 ∈ S := hball <| by
        rw [mem_ball, Real.dist_eq, show (t + δ / 2) - t = δ / 2 by ring, abs_of_pos (half_pos hδ)]
        linarith
      exact ⟨(csInf_le hS_bdd.bddBelow hL).trans_lt (by linarith),
        (by linarith : t < t + δ / 2).trans_le (le_csSup hS_bdd.bddAbove hR)⟩
    · rintro ⟨hat, htb⟩
      obtain ⟨x, hxS, hxt⟩ := exists_lt_of_csInf_lt hS_ne hat
      obtain ⟨y, hyS, hty⟩ := exists_lt_of_lt_csSup hS_ne htb
      exact hS_conv.ordConnected.out hxS hyS ⟨hxt.le, hty.le⟩
  obtain ⟨t₀, ht₀⟩ := hS_ne
  have hab : a < b_end := (hS_eq ▸ ht₀).1.trans (hS_eq ▸ ht₀).2
  have hba_le_diam : b_end - a ≤ Metric.diam U := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 3) ((b_end - a) / 3)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ_le1 : δ ≤ ε / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ (b_end - a) / 3 := min_le_right _ _
    have h1S : a + δ ∈ S := by rw [hS_eq]; exact ⟨by linarith, by linarith⟩
    have h2S : b_end - δ ∈ S := by rw [hS_eq]; exact ⟨by linarith, by linarith⟩
    have hdist : b_end - a - 2 * δ = dist (Φ (b_end - δ)) (Φ (a + δ)) := by
      rw [Φ.isometry.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
      ring
    have hle := Metric.dist_le_diam_of_mem hU_bdd h2S h1S
    linarith
  have htrans : ∀ f : E → ℝ, ∫ x in U, f x = ∫ t in Ioo a b_end, f (Φ t) := fun f ↦ by
    rw [← hS_eq]
    exact (Φ.measurePreserving.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding f U).symm
  let v₁ : ℝ → ℝ := v ∘ Φ
  let w₁ : ℝ → ℝ≥0∞ := w ∘ Φ
  have hv₁ : ContDiff ℝ 1 v₁ := hv.comp Φ.contDiff
  have hw₁_lc : LogConcave w₁ := hw_lc.comp_affineMap Φ.toLinearMap.toAffineMap
  have hw₁_0 : ∀ t ∈ Ioo a b_end, w₁ t ≠ 0 := fun t ht ↦ by
    have hmem : Φ t ∈ U := by change t ∈ S; rwa [hS_eq]
    exact hw_pos (Φ t) hmem
  have hw₁_top : ∀ t ∈ Ioo a b_end, w₁ t ≠ ⊤ := fun t ht ↦ by
    have hmem : Φ t ∈ U := by change t ∈ S; rwa [hS_eq]
    exact ne_top_of_le_ne_top hw_sup (le_iSup₂ (f := fun y _ ↦ w y) (Φ t) hmem)
  have hmean₁ : ∫ t in Ioo a b_end, v₁ t * (w₁ t).toReal = 0 := by
    have heq := htrans fun x ↦ v x * (w x).toReal
    simpa [v₁, w₁, hmean] using heq.symm
  have h1D := setIntegral_Ioo_abs_mul_le_half_sub_of_logConcave hv₁ hw₁_lc hw₁_0 hw₁_top hmean₁
  have hdv_le : ∀ t : ℝ, |deriv v₁ t| ≤ ‖∇ v (Φ t)‖ := fun t ↦ by
    have hΦ_d : HasDerivAt Φ e₀ t := by simpa [Φ] using (hasDerivAt_id t).smul_const e₀
    have hv₁_d : HasDerivAt v₁ (fderiv ℝ v (Φ t) e₀) t :=
      ((hv.differentiable one_ne_zero (Φ t)).hasFDerivAt).comp_hasDerivAt t hΦ_d
    rw [hv₁_d.deriv, norm_gradient_eq_norm_fderiv]
    calc |fderiv ℝ v (Φ t) e₀| = ‖fderiv ℝ v (Φ t) e₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ v (Φ t)‖ * ‖e₀‖ := (fderiv ℝ v (Φ t)).le_opNorm e₀
      _ = ‖fderiv ℝ v (Φ t)‖ := by rw [he₀, mul_one]
  obtain ⟨hint_w₁, _⟩ := hw₁_lc.integrableOn_toReal_Ioo_and_pos hab hw₁_0 hw₁_top
  have hcont_grad : Continuous fun t ↦ ‖∇ v (Φ t)‖ := by
    simp_rw [norm_gradient_eq_norm_fderiv]
    exact ((hv.continuous_fderiv one_ne_zero).comp Φ.continuous).norm
  have hint_dv₁ : IntegrableOn (fun t ↦ |deriv v₁ t| * (w₁ t).toReal) (Ioo a b_end) volume :=
    integrableOn_mul_toReal_of_continuous isOpen_Ioo (Metric.isBounded_Ioo a b_end) hint_w₁
      hv₁.continuous_deriv_one.abs
  have hint_gv₁ : IntegrableOn (fun t ↦ ‖∇ v (Φ t)‖ * (w₁ t).toReal) (Ioo a b_end) volume :=
    integrableOn_mul_toReal_of_continuous isOpen_Ioo (Metric.isBounded_Ioo a b_end) hint_w₁
      hcont_grad
  have hint_le : ∫ t in Ioo a b_end, |deriv v₁ t| * (w₁ t).toReal ≤
      ∫ t in Ioo a b_end, ‖∇ v (Φ t)‖ * (w₁ t).toReal :=
    setIntegral_mono_on hint_dv₁ hint_gv₁ measurableSet_Ioo fun t _ ↦
      mul_le_mul_of_nonneg_right (hdv_le t) ENNReal.toReal_nonneg
  have hRHS_nn : 0 ≤ ∫ t in Ioo a b_end, ‖∇ v (Φ t)‖ * (w₁ t).toReal :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  rw [htrans fun x ↦ |v x| * (w x).toReal, htrans fun x ↦ ‖∇ v x‖ * (w x).toReal]
  calc ∫ t in Ioo a b_end, |v₁ t| * (w₁ t).toReal
      ≤ (b_end - a) / 2 * ∫ t in Ioo a b_end, |deriv v₁ t| * (w₁ t).toReal := h1D
    _ ≤ (b_end - a) / 2 * ∫ t in Ioo a b_end, ‖∇ v (Φ t)‖ * (w₁ t).toReal :=
        mul_le_mul_of_nonneg_left hint_le (by linarith)
    _ ≤ Metric.diam U / 2 * ∫ t in Ioo a b_end, ‖∇ v (Φ t)‖ * (w₁ t).toReal :=
        mul_le_mul_of_nonneg_right (by linarith) hRHS_nn

/-- Dimension induction on `n = finrank ℝ E` for the zero-mean weighted `C^1` Poincaré inequality
with respect to canonical Euclidean `volume`. -/
private theorem poincare_logConcave_volume_finrank :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E],
      finrank ℝ E = n →
      ∀ {U : Set E}, IsOpen U → Convex ℝ U → Bornology.IsBounded U →
      ∀ {w : E → ℝ≥0∞}, Measurable w → LogConcave w →
        (∀ x ∈ U, w x ≠ 0) → (⨆ x ∈ U, w x) ≠ ⊤ →
      ∀ {v : E → ℝ}, ContDiff ℝ 1 v → (∫ x in U, v x * (w x).toReal = 0) →
        ∫ x in U, |v x| * (w x).toReal ≤
          Metric.diam U / 2 * ∫ x in U, ‖∇ v x‖ * (w x).toReal
  | 0, E, _, _, _, _, _, hn, U, _, _, _, w, _, _, _, _, v, _, hmean => by
      have hsub : Subsingleton E := Module.finrank_zero_iff.1 hn
      have hconst_v : (fun x ↦ v x * (w x).toReal) = fun _ ↦ v 0 * (w 0).toReal := by
        ext x; rw [hsub.elim x 0]
      have hconst_av : (fun x ↦ |v x| * (w x).toReal) = fun _ ↦ |v 0| * (w 0).toReal := by
        ext x; rw [hsub.elim x 0]
      rw [hconst_v, setIntegral_const, smul_eq_mul] at hmean
      have hLHS0 : ∫ x in U, |v x| * (w x).toReal = 0 := by
        rw [hconst_av, setIntegral_const, smul_eq_mul]
        have habs : volume.real U * (|v 0| * (w 0).toReal) =
            |volume.real U * (v 0 * (w 0).toReal)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_nonneg ENNReal.toReal_nonneg]
        rw [habs, hmean, abs_zero]
      rw [hLHS0]
      exact mul_nonneg (div_nonneg Metric.diam_nonneg (by norm_num))
        (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)
  | 1, _, _, _, _, _, _, hn, _, hU_open, hU_conv, hU_bdd, _, _, hw_lc, hw_pos, hw_sup,
      _, hv, hmean =>
      poincare_logConcave_volume_finrank_one hn hU_open hU_conv hU_bdd hw_lc hw_pos hw_sup
        hv hmean
  | m + 2, E, _, _, _, _, _, hn, U, hU_open, hU_conv, hU_bdd, w, hw_meas, hw_lc, hw_pos, hw_sup,
      v, hv, hmean => by
      rcases U.eq_empty_or_nonempty with rfl | hU_ne
      · simp
      obtain ⟨hint_w, hM_tot_pos⟩ :=
        integrableOn_toReal_and_pos_of_logConcave (μ := (volume : Measure E))
          hU_open hU_bdd hU_ne hw_meas hw_pos hw_sup
      let M_tot : ℝ := ∫ x in U, (w x).toReal
      have hint_vw : IntegrableOn (fun x ↦ v x * (w x).toReal) U volume :=
        integrableOn_mul_toReal_of_continuous hU_open hU_bdd hint_w hv.continuous
      have hint_avw : IntegrableOn (fun x ↦ |v x| * (w x).toReal) U volume :=
        integrableOn_mul_toReal_of_continuous hU_open hU_bdd hint_w hv.continuous.abs
      have hcont_grad : Continuous fun x : E ↦ ‖∇ v x‖ := by
        simp_rw [norm_gradient_eq_norm_fderiv]
        exact (hv.continuous_fderiv one_ne_zero).norm
      have hint_gvw : IntegrableOn (fun x ↦ ‖∇ v x‖ * (w x).toReal) U volume :=
        integrableOn_mul_toReal_of_continuous hU_open hU_bdd hint_w hcont_grad
      -- Split `E ≃ₗᵢ[ℝ] ℝ² ×ₗ₂ ℝᵐ` to obtain a 2D orthogonal projection `π_P : E →L[ℝ] ℝ²`.
      let b : OrthonormalBasis (Fin (m + 2)) ℝ E :=
        (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
      let e_split : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
        finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))
      let b' : OrthonormalBasis (Fin 2 ⊕ Fin m) ℝ E := b.reindex e_split.symm
      let bProd : OrthonormalBasis (Fin 2 ⊕ Fin m) ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin m))) :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).prod (EuclideanSpace.basisFun (Fin m) ℝ)
      let Ψ : E ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin m)) :=
        b'.repr.trans bProd.repr.symm
      let Φ₂ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] E :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin m))).symm.trans
          Ψ.symm.toContinuousLinearEquiv
      have hΦ₂_mp : MeasurePreserving Φ₂ (volume.prod volume) volume :=
        Ψ.symm.measurePreserving.comp
          (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin m)))
      let π_P : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin m))).comp
          Φ₂.symm.toContinuousLinearMap
      have hπ_P_Φ₂ : ∀ p, π_P (Φ₂ p) = p.1 := fun p ↦ by simp [π_P]
      let D : Set (EuclideanSpace ℝ (Fin 2)) := π_P '' U
      have hD_ne : D.Nonempty := hU_ne.image π_P
      have hD_conv : Convex ℝ D := hU_conv.linear_image π_P.toLinearMap
      have hD_bdd : Bornology.IsBounded D := π_P.lipschitzWith.isBounded_image hU_bdd
      have hD_open : IsOpen D := by
        have heq : D = Prod.fst '' (Φ₂.symm '' U) := by
          ext z; simp [D, π_P]
        rw [heq]
        exact isOpenMap_fst _ (Φ₂.symm.toHomeomorph.isOpenMap U hU_open)
      -- Pushforward density `F(z) = ∫ y, (U.indicator (v * w.toReal)) (Φ₂ (z, y))` on `ℝ²`.
      let g_ind : E → ℝ := U.indicator fun x ↦ v x * (w x).toReal
      have hg_int : Integrable g_ind volume :=
        (integrable_indicator_iff hU_open.measurableSet).2 hint_vw
      have hgΦ₂_int : Integrable (g_ind ∘ Φ₂) (volume.prod volume) :=
        hΦ₂_mp.integrable_comp_of_integrable hg_int
      let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
        ∫ y : EuclideanSpace ℝ (Fin m), g_ind (Φ₂ (z, y))
      have hF_int : IntegrableOn F D volume := hgΦ₂_int.integral_prod_left.integrableOn
      have hF_preimage : ∀ {A : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet A →
          ∫ z in A, F z = ∫ x in U ∩ π_P ⁻¹' A, v x * (w x).toReal := fun {A} hA ↦ by
        have hUA_m : MeasurableSet (U ∩ π_P ⁻¹' A) :=
          hU_open.measurableSet.inter (hA.preimage π_P.continuous.measurable)
        have hUA_int : Integrable ((U ∩ π_P ⁻¹' A).indicator fun x ↦ v x * (w x).toReal)
            volume :=
          (integrable_indicator_iff hUA_m).2 (hint_vw.mono_set inter_subset_left)
        have hcomp_int := hΦ₂_mp.integrable_comp_of_integrable hUA_int
        have hpt : ∀ z y,
            (U ∩ π_P ⁻¹' A).indicator (fun x ↦ v x * (w x).toReal) (Φ₂ (z, y)) =
              A.indicator (fun z ↦ g_ind (Φ₂ (z, y))) z := fun z y ↦ by
          by_cases hz : z ∈ A <;> by_cases hx : Φ₂ (z, y) ∈ U <;>
            simp [g_ind, hz, hx, hπ_P_Φ₂]
        have hchg : ∫ x : E, (U ∩ π_P ⁻¹' A).indicator (fun x ↦ v x * (w x).toReal) x =
            ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin m),
              (U ∩ π_P ⁻¹' A).indicator (fun x ↦ v x * (w x).toReal) (Φ₂ p) :=
          (hΦ₂_mp.integral_comp Φ₂.toHomeomorph.measurableEmbedding
            ((U ∩ π_P ⁻¹' A).indicator fun x ↦ v x * (w x).toReal)).symm
        have hfub : ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin m),
              (U ∩ π_P ⁻¹' A).indicator (fun x ↦ v x * (w x).toReal) (Φ₂ p) =
            ∫ z : EuclideanSpace ℝ (Fin 2), ∫ y : EuclideanSpace ℝ (Fin m),
              (U ∩ π_P ⁻¹' A).indicator (fun x ↦ v x * (w x).toReal) (Φ₂ (z, y)) :=
          integral_prod _ hcomp_int
        rw [← integral_indicator hUA_m, hchg, hfub, ← integral_indicator hA]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp_rw [hpt z]
        by_cases hz : z ∈ A <;> simp [F, hz]
      have hF_zero : ∫ z in D, F z = 0 := by
        rw [hF_preimage hD_open.measurableSet]
        have hUD : U ∩ π_P ⁻¹' D = U := inter_eq_left.2 (subset_preimage_image π_P U)
        rwa [hUD]
      -- Ambient compact ball `K = closedBall 0 (R_U + 1)` for uniform continuity of `fderiv ℝ v`.
      obtain ⟨r_U, hr_U⟩ := hU_bdd.subset_ball 0
      let R_U : ℝ := max r_U 1
      have hU_ball : ∀ x ∈ U, ‖x‖ < R_U := fun x hx ↦
        (mem_ball_zero_iff.1 (hr_U hx)).trans_le (le_max_left r_U 1)
      let K : Set E := Metric.closedBall 0 (R_U + 1)
      have hK_comp : IsCompact K := isCompact_closedBall 0 (R_U + 1)
      have hK_conv : Convex ℝ K := convex_closedBall 0 (R_U + 1)
      have hfderiv_cont : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
      obtain ⟨G₀, hG₀⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
      let G_sup : ℝ := max G₀ 0
      have hG_nn : 0 ≤ G_sup := le_max_right G₀ 0
      have hG_bd : ∀ x ∈ K, ‖fderiv ℝ v x‖ ≤ G_sup := fun x hx ↦
        (hG₀ x hx).trans (le_max_left G₀ 0)
      have hfderiv_uc : UniformContinuousOn (fderiv ℝ v) K :=
        hK_comp.uniformContinuousOn_of_continuous hfderiv_cont.continuousOn
      -- Suffices to bound within `+ δ` for every `δ > 0`.
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hfac_pos : 0 < (Metric.diam U / 2 + 2) * M_tot :=
        mul_pos (by linarith [Metric.diam_nonneg (s := U)]) hM_tot_pos
      let η : ℝ := δ / ((Metric.diam U / 2 + 2) * M_tot)
      have hη_pos : 0 < η := div_pos hδ hfac_pos
      obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hfderiv_uc η hη_pos
      -- Choose bisection depth `k` so `ε_k = √(2 * Area(D) / 2^k)` is sufficiently small.
      let ε_seq : ℕ → ℝ := fun k ↦ Real.sqrt (2 * (volume.real D / 2 ^ k))
      have hε_lim : Tendsto ε_seq atTop (𝓝 0) := by
        have hpow : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have harg : Tendsto (fun k : ℕ ↦ 2 * (volume.real D * (1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
          simpa using (hpow.const_mul (volume.real D)).const_mul 2
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp harg
        rw [Function.comp_def, Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun k ↦ ?_
        simp [ε_seq, div_eq_mul_inv, inv_pow]
      have hev1 : ∀ᶠ k in atTop, ε_seq k < 1 :=
        (tendsto_order.1 hε_lim).2 1 zero_lt_one
      have hev2 : ∀ᶠ k in atTop, ε_seq k < δ_uc :=
        (tendsto_order.1 hε_lim).2 δ_uc hδ_uc_pos
      have hev3 : ∀ᶠ k in atTop, G_sup * ε_seq k < η := by
        have hmul : Tendsto (fun k ↦ G_sup * ε_seq k) atTop (𝓝 0) := by
          simpa using hε_lim.const_mul G_sup
        exact (tendsto_order.1 hmul).2 η hη_pos
      obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hev1.and hev2).and hev3).exists
      have hk_small : ε_seq k ≤ 1 ∧ ε_seq k < δ_uc ∧ G_sup * ε_seq k ≤ η :=
        ⟨hk1.le, hk2, hk3.le⟩
      -- Apply `k`-step planar bisection on `(D, F)`.
      obtain ⟨D_piece, hD_sub, hD_pne, hD_pconv, hD_popen, hD_pdisj, hD_pnull, hD_parea,
        hD_pint0⟩ := exists_planar_bisection_iterated hD_ne hD_bdd hD_conv hD_open
          hF_int hF_zero k
      let U_piece : (Fin k → Bool) → Set E := fun σ ↦ U ∩ π_P ⁻¹' D_piece σ
      have hU_psub : ∀ σ, U_piece σ ⊆ U := fun _ ↦ inter_subset_left
      have hU_popen : ∀ σ, IsOpen (U_piece σ) := fun σ ↦
        hU_open.inter ((hD_popen σ).preimage π_P.continuous)
      have hU_pconv : ∀ σ, Convex ℝ (U_piece σ) := fun σ ↦
        hU_conv.inter ((hD_pconv σ).linear_preimage π_P.toLinearMap)
      have hU_pbdd : ∀ σ, Bornology.IsBounded (U_piece σ) := fun σ ↦
        hU_bdd.subset (hU_psub σ)
      have hU_pne : ∀ σ, (U_piece σ).Nonempty := fun σ ↦ by
        obtain ⟨z, hz⟩ := hD_pne σ
        obtain ⟨x, hxU, rfl⟩ := hD_sub σ hz
        exact ⟨x, hxU, hz⟩
      have hU_pdisj : Pairwise fun σ₁ σ₂ ↦ Disjoint (U_piece σ₁) (U_piece σ₂) :=
        fun σ₁ σ₂ hne ↦ ((hD_pdisj hne).preimage π_P).mono inter_subset_right inter_subset_right
      have hU_pnull : volume (U \ ⋃ σ, U_piece σ) = 0 := by
        have hsub_null : U \ (⋃ σ, U_piece σ) ⊆ Φ₂ '' ((D \ ⋃ σ, D_piece σ) ×ˢ univ) := by
          intro x hx
          have hxD : π_P x ∈ D := ⟨x, hx.1, rfl⟩
          have hx_not : π_P x ∉ ⋃ σ, D_piece σ := fun hmem ↦ by
            obtain ⟨σ, hσ⟩ := mem_iUnion.1 hmem
            exact hx.2 (mem_iUnion.2 ⟨σ, hx.1, hσ⟩)
          exact ⟨Φ₂.symm x, ⟨⟨hxD, hx_not⟩, trivial⟩, Φ₂.apply_symm_apply x⟩
        refine measure_mono_null hsub_null ?_
        have hpre_eq : Φ₂ '' ((D \ ⋃ σ, D_piece σ) ×ˢ univ) =
            Φ₂.symm ⁻¹' ((D \ ⋃ σ, D_piece σ) ×ˢ univ) := Φ₂.toEquiv.image_eq_preimage_symm _
        have hnull_m :
            NullMeasurableSet
              ((D \ ⋃ σ, D_piece σ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin m))))
              (volume.prod volume) := by
          refine NullMeasurableSet.of_null ?_
          rw [Measure.prod_prod, hD_pnull, zero_mul]
        have hΦ₂_symm_mp : MeasurePreserving Φ₂.symm volume (volume.prod volume) :=
          MeasurePreserving.symm Φ₂.toHomeomorph.toMeasurableEquiv hΦ₂_mp
        rw [hpre_eq, hΦ₂_symm_mp.measure_preimage hnull_m, Measure.prod_prod, hD_pnull, zero_mul]
      -- Piece-by-piece estimate via `(m + 1)`-dimensional induction hypothesis.
      have hpiece_est : ∀ σ : Fin k → Bool,
          ∫ x in U_piece σ, |v x| * (w x).toReal ≤
            Metric.diam U / 2 * (∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) +
              η * (Metric.diam U / 2 + 2) * ∫ x in U_piece σ, (w x).toReal := fun σ ↦ by
        have hv_zero_σ : ∫ x in U_piece σ, v x * (w x).toReal = 0 := by
          rw [← hF_preimage (hD_popen σ).measurableSet, hD_pint0 σ]
        obtain ⟨e₂_P, he₂_P_norm, z_σ, _, hz_strip⟩ :=
          exists_planar_strip_width_le_sqrt_two_mul_area (hD_pne σ)
            (hD_bdd.subset (hD_sub σ)) (hD_pconv σ)
        have hstrip_ε : Real.sqrt (2 * volume.real (D_piece σ)) = ε_seq k := by
          simp [ε_seq, hD_parea σ]
        -- Lift `e₂_P ∈ ℝ²` to unit vector `e₂ ∈ E` with `⟪e₂, x⟫ = ⟪e₂_P, π_P x⟫`.
        let e₂ : E := Ψ.symm (WithLp.toLp 2 (e₂_P, 0))
        have he₂_norm : ‖e₂‖ = 1 := by
          rw [Ψ.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
            WithLp.prod_norm_sq_eq_of_L2]
          simp [he₂_P_norm]
        have he₂_ne : e₂ ≠ 0 := by intro h0; simp [h0] at he₂_norm
        have he₂_inner : ∀ x : E, ⟪e₂, x⟫ = ⟪e₂_P, π_P x⟫ := fun x ↦ by
          have hpair : ⟪WithLp.toLp 2 (e₂_P, (0 : EuclideanSpace ℝ (Fin m))), Ψ x⟫ =
              ⟪e₂_P, (Ψ x).fst⟫ + ⟪(0 : EuclideanSpace ℝ (Fin m)), (Ψ x).snd⟫ := rfl
          calc ⟪e₂, x⟫ = ⟪Ψ e₂, Ψ x⟫ := (Ψ.inner_map_map e₂ x).symm
            _ = ⟪WithLp.toLp 2 (e₂_P, (0 : EuclideanSpace ℝ (Fin m))), Ψ x⟫ := by simp [e₂]
            _ = ⟪e₂_P, (Ψ x).fst⟫ + ⟪(0 : EuclideanSpace ℝ (Fin m)), (Ψ x).snd⟫ := hpair
            _ = ⟪e₂_P, π_P x⟫ := by simp [π_P, Φ₂]
        let c_σ : ℝ := ⟪z_σ, e₂_P⟫
        have hU_strip : ∀ x ∈ U_piece σ, |⟪e₂, x⟫ - c_σ| ≤ ε_seq k := fun x hx ↦ by
          have h1 : ⟪e₂, x⟫ - c_σ = ⟪π_P x - z_σ, e₂_P⟫ := calc
            ⟪e₂, x⟫ - c_σ = ⟪π_P x, e₂_P⟫ - ⟪z_σ, e₂_P⟫ := by
                rw [he₂_inner x, real_inner_comm]
              _ = ⟪π_P x - z_σ, e₂_P⟫ := (inner_sub_left (π_P x) z_σ e₂_P).symm
          rw [h1, ← hstrip_ε]
          exact hz_strip (π_P x) hx.2
        -- Orthogonal hyperplane `E' = (ℝ ∙ e₂)ᗮ` of dimension `m + 1`.
        let E' := ↥(ℝ ∙ e₂)ᗮ
        have hfr' : finrank ℝ E' = m + 1 := by
          have hfr := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₂)
          change finrank ℝ (ℝ ∙ e₂) + finrank ℝ E' = finrank ℝ E at hfr
          rw [finrank_span_singleton he₂_ne, hn] at hfr
          omega
        let L : (E' × ℝ) ≃L[ℝ] E := orthogonalLineEquiv e₂ he₂_norm
        have hL_mp : MeasurePreserving L (volume.prod volume) volume :=
          measurePreserving_orthogonalLineEquiv e₂ he₂_norm
        let π' : E →L[ℝ] E' := (ContinuousLinearMap.fst ℝ E' ℝ).comp L.symm.toContinuousLinearMap
        have hπ'_L : ∀ y s, π' (L (y, s)) = y := fun y s ↦ by simp [π']
        have hπ'_decomp : ∀ x : E, (π' x : E) + ⟪e₂, x⟫ • e₂ = x := fun x ↦ by
          have h1 : (π' x : E) = x - ⟪e₂, x⟫ • e₂ := orthogonalLineEquiv_symm_fst e₂ he₂_norm x
          rw [h1, sub_add_cancel]
        have hπ'_lip : LipschitzWith 1 π' := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
          set dvec := x₁ - x₂
          have hpyth : ‖(π' dvec : E)‖ ^ 2 + ⟪e₂, dvec⟫ ^ 2 = ‖dvec‖ ^ 2 := by
            have hn2 := norm_add_smul_sq e₂ he₂_norm (π' dvec) ⟪e₂, dvec⟫
            rw [hπ'_decomp dvec] at hn2
            exact hn2.symm
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
          have hsub_norm : ‖π' dvec‖ = ‖(π' dvec : E)‖ := rfl
          nlinarith [sq_nonneg ⟪e₂, dvec⟫, hsub_norm, norm_nonneg (π' dvec), norm_nonneg dvec]
        let U' : Set E' := π' '' U_piece σ
        have hU'_ne : U'.Nonempty := (hU_pne σ).image π'
        have hU'_conv : Convex ℝ U' := (hU_pconv σ).linear_image π'.toLinearMap
        have hU'_bdd : Bornology.IsBounded U' := hπ'_lip.isBounded_image (hU_pbdd σ)
        have hU'_open : IsOpen U' := by
          have heq : U' = Prod.fst '' (L.symm '' U_piece σ) := by ext y; simp [U', π']
          rw [heq]
          exact isOpenMap_fst _ (L.symm.toHomeomorph.isOpenMap _ (hU_popen σ))
        have hdiam_U' : Metric.diam U' ≤ Metric.diam U := by
          calc Metric.diam U' ≤ (1 : ℝ≥0) * Metric.diam (U_piece σ) :=
                hπ'_lip.diam_image_le (U_piece σ) (hU_pbdd σ)
            _ = Metric.diam (U_piece σ) := one_mul _
            _ ≤ Metric.diam U := Metric.diam_mono (hU_psub σ) hU_bdd
        -- Marginal log-concave weight `w'(y) = ∫⁻ s, (U_piece σ).indicator w (L (y, s))`.
        let W_σ : E → ℝ≥0∞ := (U_piece σ).indicator w
        have hW_σ_meas : Measurable W_σ := hw_meas.indicator (hU_popen σ).measurableSet
        have hW_σ_lc : LogConcave W_σ := by
          have hprod : W_σ = ((U_piece σ).indicator fun _ ↦ (1 : ℝ≥0∞)) * w := by
            ext x; by_cases hx : x ∈ U_piece σ <;> simp [W_σ, hx]
          rw [hprod]
          exact ((hU_pconv σ).logConcave_indicator 1).mul hw_lc
        let w' : E' → ℝ≥0∞ := fun y ↦ ∫⁻ s : ℝ, W_σ (L (y, s))
        have hw'_meas : Measurable w' :=
          (hW_σ_meas.comp L.continuous.measurable).lintegral_prod_right'
        have hw'_lc : LogConcave w' :=
          (hW_σ_lc.comp_affineMap L.toLinearMap.toAffineMap).lintegral_prod_right
            (fun _ h0 h1 ↦ Real.hasPrekopaLeindler_volume h0 h1)
            (hW_σ_meas.comp L.continuous.measurable)
        have hw'_pos : ∀ y ∈ U', w' y ≠ 0 := by
          rintro y ⟨x, hx, rfl⟩
          let I_y : Set ℝ := {s : ℝ | L (π' x, s) ∈ U_piece σ}
          have hIy_open : IsOpen I_y :=
            (hU_popen σ).preimage (L.continuous.comp (continuous_const.prodMk continuous_id))
          have hIy_mem : ⟪e₂, x⟫ ∈ I_y := by
            change L (π' x, ⟪e₂, x⟫) ∈ U_piece σ
            rw [orthogonalLineEquiv_apply]
            rwa [hπ'_decomp x]
          have hm_y : Measurable fun s : ℝ ↦ W_σ (L (π' x, s)) :=
            hW_σ_meas.comp (L.continuous.comp (continuous_const.prodMk continuous_id)).measurable
          refine ((lintegral_pos_iff_support hm_y).2 ?_).ne'
          refine (hIy_open.measure_pos volume ⟨⟪e₂, x⟫, hIy_mem⟩).trans_le
            (measure_mono fun s hs ↦ ?_)
          have hs' : L (π' x, s) ∈ U_piece σ := hs
          change (U_piece σ).indicator w (L (π' x, s)) ≠ 0
          rw [indicator_of_mem hs']
          exact hw_pos _ (hU_psub σ hs')
        let B_sup : ℝ≥0∞ := ⨆ x ∈ U, w x
        have hW_σ_le : ∀ y : E', ∀ s : ℝ,
            W_σ (L (y, s)) ≤
              (Icc (c_σ - ε_seq k) (c_σ + ε_seq k)).indicator (fun _ ↦ B_sup) s := fun y s ↦ by
          dsimp [W_σ]
          by_cases hs : L (y, s) ∈ U_piece σ
          · have hstr := hU_strip (L (y, s)) hs
            have hinner_s : ⟪e₂, L (y, s)⟫ = s := by
              rw [orthogonalLineEquiv_apply]
              exact inner_add_smul e₂ he₂_norm y s
            rw [hinner_s, abs_le] at hstr
            have hmem_Icc : s ∈ Icc (c_σ - ε_seq k) (c_σ + ε_seq k) :=
              ⟨by linarith, by linarith⟩
            rw [indicator_of_mem hs, indicator_of_mem hmem_Icc]
            exact le_iSup₂ (f := fun z _ ↦ w z) (L (y, s)) (hU_psub σ hs)
          · simp [hs]
        have hw'_le_unif : ∀ y : E', w' y ≤ B_sup * ENNReal.ofReal (2 * ε_seq k) := fun y ↦ by
          calc w' y ≤ ∫⁻ s : ℝ,
                (Icc (c_σ - ε_seq k) (c_σ + ε_seq k)).indicator (fun _ ↦ B_sup) s :=
              lintegral_mono (hW_σ_le y)
            _ = B_sup * volume (Icc (c_σ - ε_seq k) (c_σ + ε_seq k)) :=
              lintegral_indicator_const measurableSet_Icc B_sup
            _ = B_sup * ENNReal.ofReal (2 * ε_seq k) := by
              rw [Real.volume_Icc]
              congr 2
              linarith
        have hw'_sup : (⨆ y ∈ U', w' y) ≠ ⊤ := by
          refine ne_top_of_le_ne_top
            (ENNReal.mul_ne_top hw_sup (ENNReal.ofReal_ne_top (r := 2 * ε_seq k))) ?_
          exact iSup₂_le fun y _ ↦ hw'_le_unif y
        have hw'_toReal : ∀ y : E', (w' y).toReal = ∫ s : ℝ, (W_σ (L (y, s))).toReal := fun y ↦ by
          have hm_y : Measurable fun s : ℝ ↦ W_σ (L (y, s)) :=
            hW_σ_meas.comp (L.continuous.comp (continuous_const.prodMk continuous_id)).measurable
          have hlt_top : ∀ᵐ s : ℝ, W_σ (L (y, s)) < ⊤ := ae_of_all _ fun s ↦
            (hW_σ_le y s).trans_lt <| by
              by_cases hs : s ∈ Icc (c_σ - ε_seq k) (c_σ + ε_seq k)
              · simp [hs, B_sup, hw_sup.lt_top]
              · simp [hs]
          exact (integral_toReal hm_y.aemeasurable hlt_top).symm
        have hw'_out : ∀ y ∉ U', (w' y).toReal = 0 := fun y hy ↦ by
          have h0 : w' y = 0 := by
            simp only [w', W_σ]
            refine lintegral_eq_zero_iff
              (hW_σ_meas.comp (L.continuous.comp
                (continuous_const.prodMk continuous_id)).measurable) |>.2
              (ae_of_all _ fun s ↦ indicator_of_notMem (fun hs ↦ hy ⟨L (y, s), hs, hπ'_L y s⟩) _)
          simp [h0]
        -- Fubini bridge:
        -- `∫ x in U_piece σ, φ (π' x) * (w x).toReal = ∫ y in U', φ y * (w' y).toReal`.
        have hfub_w' : ∀ {φ : E' → ℝ}, Continuous φ →
            ∫ x in U_piece σ, φ (π' x) * (w x).toReal =
              ∫ y in U', φ y * (w' y).toReal := fun {φ} hφ ↦ by
          have hint_LHS : IntegrableOn (fun x ↦ φ (π' x) * (w x).toReal) (U_piece σ) volume :=
            integrableOn_mul_toReal_of_continuous (hU_popen σ) (hU_pbdd σ)
              (hint_w.mono_set (hU_psub σ)) (hφ.comp π'.continuous)
          have hLHS_ind : (U_piece σ).indicator (fun x ↦ φ (π' x) * (w x).toReal) =
              fun x ↦ φ (π' x) * (W_σ x).toReal := by
            ext x; by_cases hx : x ∈ U_piece σ <;> simp [W_σ, hx]
          have hint_glob : Integrable (fun x ↦ φ (π' x) * (W_σ x).toReal) volume := by
            rw [← hLHS_ind]
            exact (integrable_indicator_iff (hU_popen σ).measurableSet).2 hint_LHS
          have hcomp_int : Integrable (fun p : E' × ℝ ↦ φ (π' (L p)) * (W_σ (L p)).toReal)
              (volume.prod volume) :=
            hL_mp.integrable_comp_of_integrable hint_glob
          rw [← integral_indicator (hU_popen σ).measurableSet, hLHS_ind]
          have hchg : ∫ x : E, φ (π' x) * (W_σ x).toReal =
              ∫ p : E' × ℝ, φ (π' (L p)) * (W_σ (L p)).toReal :=
            (hL_mp.integral_comp L.toHomeomorph.measurableEmbedding
              (fun x ↦ φ (π' x) * (W_σ x).toReal)).symm
          have hfub : ∫ p : E' × ℝ, φ (π' (L p)) * (W_σ (L p)).toReal =
              ∫ y : E', ∫ s : ℝ, φ (π' (L (y, s))) * (W_σ (L (y, s))).toReal :=
            integral_prod _ hcomp_int
          rw [hchg, hfub, ← integral_indicator hU'_open.measurableSet]
          have hinner : ∀ y : E',
              (∫ s : ℝ, φ (π' (L (y, s))) * (W_σ (L (y, s))).toReal) =
                U'.indicator (fun y ↦ φ y * (w' y).toReal) y := fun y ↦ by
            simp_rw [hπ'_L y, integral_const_mul, ← hw'_toReal y]
            by_cases hy : y ∈ U'
            · simp [hy]
            · simp [hy, hw'_out y hy]
          exact integral_congr_ae (ae_of_all _ hinner)
        -- Slice restriction `v_σ(y) = v(y + c_σ • e₂)` on `E'`.
        let ι' : E' →L[ℝ] E := Submodule.subtypeL (ℝ ∙ e₂)ᗮ
        let v_σ : E' → ℝ := fun y ↦ v (ι' y + c_σ • e₂)
        have hv_σ : ContDiff ℝ 1 v_σ := hv.comp (ι'.contDiff.add contDiff_const)
        have hgrad_v_σ : ∀ y : E', ‖∇ v_σ y‖ ≤ ‖fderiv ℝ v ((y : E) + c_σ • e₂)‖ := fun y ↦ by
          have hincl_d : HasFDerivAt (fun z : E' ↦ ι' z + c_σ • e₂) ι' y :=
            ι'.hasFDerivAt.add_const (c_σ • e₂)
          have hv_σ_d : HasFDerivAt v_σ
              ((fderiv ℝ v (ι' y + c_σ • e₂)).comp ι') y :=
            ((hv.differentiable one_ne_zero _).hasFDerivAt).comp y hincl_d
          rw [norm_gradient_eq_norm_fderiv, hv_σ_d.fderiv]
          have hsub_norm : ‖ι'‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
              change ‖(z : E)‖ ≤ 1 * ‖z‖
              rw [one_mul]
              rfl
          calc ‖(fderiv ℝ v (ι' y + c_σ • e₂)).comp ι'‖
              ≤ ‖fderiv ℝ v (ι' y + c_σ • e₂)‖ * ‖ι'‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖fderiv ℝ v (ι' y + c_σ • e₂)‖ * 1 :=
                mul_le_mul_of_nonneg_left hsub_norm (norm_nonneg _)
            _ = ‖fderiv ℝ v (ι' y + c_σ • e₂)‖ := mul_one _
            _ = ‖fderiv ℝ v ((y : E) + c_σ • e₂)‖ := rfl
        -- Pointwise comparisons on `U_piece σ` via MVT and uniform continuity on `K`.
        have hpt_diff : ∀ x ∈ U_piece σ,
            |v_σ (π' x) - v x| ≤ η ∧ ‖∇ v_σ (π' x)‖ ≤ ‖∇ v x‖ + η := fun x hx ↦ by
          let x' : E := (π' x : E) + c_σ • e₂
          have hdiff_vec : x' - x = (c_σ - ⟪e₂, x⟫) • e₂ := by
            calc x' - x
                = ((π' x : E) + c_σ • e₂) - ((π' x : E) + ⟪e₂, x⟫ • e₂) := by
                    rw [hπ'_decomp x]
              _ = c_σ • e₂ - ⟪e₂, x⟫ • e₂ := by abel
              _ = (c_σ - ⟪e₂, x⟫) • e₂ := (sub_smul c_σ ⟪e₂, x⟫ e₂).symm
          have hnorm_xx' : ‖x' - x‖ ≤ ε_seq k := by
            rw [hdiff_vec, norm_smul, Real.norm_eq_abs, he₂_norm, mul_one, abs_sub_comm]
            exact hU_strip x hx
          have hx_K : x ∈ K := by
            rw [mem_closedBall_zero_iff]
            linarith [hU_ball x (hU_psub σ hx)]
          have hx'_K : x' ∈ K := by
            rw [mem_closedBall_zero_iff]
            have htri : ‖x'‖ ≤ ‖x‖ + ‖x' - x‖ := norm_le_insert' x' x
            linarith [hU_ball x (hU_psub σ hx), hk_small.1]
          have hmvt : |v x' - v x| ≤ η := by
            have hmv := hK_conv.norm_image_sub_le_of_norm_fderiv_le
              (fun z _ ↦ hv.differentiable one_ne_zero z) hG_bd hx_K hx'_K
            rw [Real.norm_eq_abs] at hmv
            exact hmv.trans ((mul_le_mul_of_nonneg_left hnorm_xx' hG_nn).trans hk_small.2.2)
          have huc : ‖fderiv ℝ v x' - fderiv ℝ v x‖ < η := by
            rw [← dist_eq_norm, dist_comm]
            exact hδ_uc x hx_K x' hx'_K
              (by rw [dist_eq_norm, norm_sub_rev]; exact hnorm_xx'.trans_lt hk_small.2.1)
          have hgrad_bd : ‖∇ v_σ (π' x)‖ ≤ ‖∇ v x‖ + η := by
            rw [norm_gradient_eq_norm_fderiv v x]
            have htri : ‖fderiv ℝ v x'‖ ≤ ‖fderiv ℝ v x‖ + ‖fderiv ℝ v x' - fderiv ℝ v x‖ :=
              norm_le_insert' _ _
            linarith [hgrad_v_σ (π' x)]
          exact ⟨hmvt, hgrad_bd⟩
        -- Bound `|v̄_σ| ≤ η` and apply the `(m + 1)`-dimensional IH on `(E', U', w')`.
        obtain ⟨hint_w', hM_σ_pos⟩ := integrableOn_toReal_and_pos_of_logConcave
          (μ := (volume : Measure E')) hU'_open hU'_bdd hU'_ne hw'_meas hw'_pos hw'_sup
        let M_σ : ℝ := ∫ x in U_piece σ, (w x).toReal
        have hM_σ_eq : M_σ = ∫ y in U', (w' y).toReal := by
          simpa using hfub_w' (φ := fun _ ↦ (1 : ℝ)) continuous_const
        have hM_σ_pos' : 0 < M_σ := hM_σ_eq ▸ hM_σ_pos
        let v_bar : ℝ := M_σ⁻¹ * ∫ y in U', v_σ y * (w' y).toReal
        have hv_bar_le : |v_bar| ≤ η := by
          have hint_vσ_U : IntegrableOn (fun x ↦ v_σ (π' x) * (w x).toReal) (U_piece σ) volume :=
            integrableOn_mul_toReal_of_continuous (hU_popen σ) (hU_pbdd σ)
              (hint_w.mono_set (hU_psub σ)) (hv_σ.continuous.comp π'.continuous)
          have hint_diff_U : IntegrableOn (fun x ↦ |v_σ (π' x) - v x| * (w x).toReal)
              (U_piece σ) volume :=
            integrableOn_mul_toReal_of_continuous (hU_popen σ) (hU_pbdd σ)
              (hint_w.mono_set (hU_psub σ))
              ((hv_σ.continuous.comp π'.continuous).sub hv.continuous).abs
          have heq_sub : ∫ y in U', v_σ y * (w' y).toReal =
              ∫ x in U_piece σ, (v_σ (π' x) - v x) * (w x).toReal := by
            rw [← hfub_w' hv_σ.continuous]
            have hfn : (fun x ↦ (v_σ (π' x) - v x) * (w x).toReal) =
                fun x ↦ v_σ (π' x) * (w x).toReal - v x * (w x).toReal := by ext x; ring
            rw [hfn, integral_sub hint_vσ_U (hint_vw.mono_set (hU_psub σ)), hv_zero_σ, sub_zero]
          have habs_int : |∫ y in U', v_σ y * (w' y).toReal| ≤ η * M_σ := by
            calc |∫ y in U', v_σ y * (w' y).toReal|
                = |∫ x in U_piece σ, (v_σ (π' x) - v x) * (w x).toReal| := by rw [heq_sub]
              _ ≤ ∫ x in U_piece σ, |(v_σ (π' x) - v x) * (w x).toReal| := by
                  simpa only [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm
                      (fun x ↦ (v_σ (π' x) - v x) * (w x).toReal)
              _ = ∫ x in U_piece σ, |v_σ (π' x) - v x| * (w x).toReal := by
                  refine setIntegral_congr_fun (hU_popen σ).measurableSet fun x _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              _ ≤ ∫ x in U_piece σ, η * (w x).toReal :=
                  setIntegral_mono_on hint_diff_U
                    ((hint_w.mono_set (hU_psub σ)).const_mul η) (hU_popen σ).measurableSet
                    fun x hx ↦ mul_le_mul_of_nonneg_right (hpt_diff x hx).1 ENNReal.toReal_nonneg
              _ = η * M_σ := integral_const_mul η _
          dsimp [v_bar]
          rw [abs_mul, abs_of_pos (inv_pos.2 hM_σ_pos')]
          calc M_σ⁻¹ * |∫ y in U', v_σ y * (w' y).toReal|
              ≤ M_σ⁻¹ * (η * M_σ) :=
                mul_le_mul_of_nonneg_left habs_int (inv_nonneg.2 hM_σ_pos'.le)
            _ = η := by field_simp [hM_σ_pos'.ne']
        -- Apply `(m + 1)`-dimensional IH to `y ↦ v_σ y - v_bar`.
        have hint_vσ_w' : IntegrableOn (fun y ↦ v_σ y * (w' y).toReal) U' volume :=
          integrableOn_mul_toReal_of_continuous hU'_open hU'_bdd hint_w' hv_σ.continuous
        have hmean_U' : ∫ y in U', (v_σ y - v_bar) * (w' y).toReal = 0 := by
          have hfn : (fun y ↦ (v_σ y - v_bar) * (w' y).toReal) =
              fun y ↦ v_σ y * (w' y).toReal - v_bar * (w' y).toReal := by ext y; ring
          rw [hfn, integral_sub hint_vσ_w' (hint_w'.const_mul v_bar),
            integral_const_mul, ← hM_σ_eq]
          dsimp [v_bar]
          field_simp [hM_σ_pos'.ne']
          ring
        have hIH := poincare_logConcave_volume_finrank (m + 1) hfr' hU'_open hU'_conv hU'_bdd
          hw'_meas hw'_lc hw'_pos hw'_sup (hv_σ.sub contDiff_const) hmean_U'
        simp_rw [gradient_sub_const_apply] at hIH
        have hcont_gvσ : Continuous fun y : E' ↦ ‖∇ v_σ y‖ := by
          simp_rw [norm_gradient_eq_norm_fderiv]
          exact (hv_σ.continuous_fderiv one_ne_zero).norm
        have hIH_σ : ∫ x in U_piece σ, |v_σ (π' x) - v_bar| * (w x).toReal ≤
            Metric.diam U' / 2 * ∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal := by
          have hL_fub : ∫ x in U_piece σ, |v_σ (π' x) - v_bar| * (w x).toReal =
              ∫ y in U', |v_σ y - v_bar| * (w' y).toReal :=
            hfub_w' (φ := fun y ↦ |v_σ y - v_bar|) (hv_σ.continuous.sub continuous_const).abs
          have hR_fub : ∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal =
              ∫ y in U', ‖∇ v_σ y‖ * (w' y).toReal :=
            hfub_w' (φ := fun y ↦ ‖∇ v_σ y‖) hcont_gvσ
          rw [hL_fub, hR_fub]
          exact hIH
        -- Combine pointwise oscillations and gradient bounds on `U_piece σ`.
        have hint_osc_σ : IntegrableOn (fun x ↦ |v_σ (π' x) - v_bar| * (w x).toReal)
            (U_piece σ) volume :=
          integrableOn_mul_toReal_of_continuous (hU_popen σ) (hU_pbdd σ)
            (hint_w.mono_set (hU_psub σ))
            ((hv_σ.continuous.comp π'.continuous).sub continuous_const).abs
        have hint_gvσ_σ : IntegrableOn (fun x ↦ ‖∇ v_σ (π' x)‖ * (w x).toReal)
            (U_piece σ) volume :=
          integrableOn_mul_toReal_of_continuous (hU_popen σ) (hU_pbdd σ)
            (hint_w.mono_set (hU_psub σ)) (hcont_gvσ.comp π'.continuous)
        have hLHS_step : ∫ x in U_piece σ, |v x| * (w x).toReal ≤
            (∫ x in U_piece σ, |v_σ (π' x) - v_bar| * (w x).toReal) + 2 * η * M_σ := by
          have hpt_le : ∀ x ∈ U_piece σ,
              |v x| * (w x).toReal ≤
                |v_σ (π' x) - v_bar| * (w x).toReal + (2 * η) * (w x).toReal := fun x hx ↦ by
            rw [← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            have h1 := (hpt_diff x hx).1
            have htri : |v x| ≤ |v_σ (π' x) - v_bar| + |v_σ (π' x) - v x| + |v_bar| := by
              have h_inner : |v x - v_bar| ≤ |v_σ (π' x) - v_bar| + |v_σ (π' x) - v x| := by
                calc |v x - v_bar|
                    = |(v_σ (π' x) - v_bar) - (v_σ (π' x) - v x)| := congrArg abs (by ring)
                  _ ≤ |v_σ (π' x) - v_bar| + |v_σ (π' x) - v x| := abs_sub _ _
              have h_outer : |v x| ≤ |v x - v_bar| + |v_bar| := by
                calc |v x| = |(v x - v_bar) + v_bar| := congrArg abs (by ring)
                  _ ≤ |v x - v_bar| + |v_bar| := abs_add_le _ _
              linarith
            linarith [hv_bar_le]
          calc ∫ x in U_piece σ, |v x| * (w x).toReal
              ≤ ∫ x in U_piece σ,
                  (|v_σ (π' x) - v_bar| * (w x).toReal + (2 * η) * (w x).toReal) :=
                setIntegral_mono_on (hint_avw.mono_set (hU_psub σ))
                  (hint_osc_σ.add ((hint_w.mono_set (hU_psub σ)).const_mul (2 * η)))
                  (hU_popen σ).measurableSet hpt_le
            _ = (∫ x in U_piece σ, |v_σ (π' x) - v_bar| * (w x).toReal) + 2 * η * M_σ := by
                rw [integral_add hint_osc_σ ((hint_w.mono_set (hU_psub σ)).const_mul (2 * η)),
                  integral_const_mul]
        have hRHS_step : ∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal ≤
            (∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) + η * M_σ := by
          calc ∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal
              ≤ ∫ x in U_piece σ, (‖∇ v x‖ * (w x).toReal + η * (w x).toReal) :=
                setIntegral_mono_on hint_gvσ_σ
                  ((hint_gvw.mono_set (hU_psub σ)).add ((hint_w.mono_set (hU_psub σ)).const_mul η))
                  (hU_popen σ).measurableSet fun x hx ↦ by
                    rw [← add_mul]
                    exact mul_le_mul_of_nonneg_right (hpt_diff x hx).2 ENNReal.toReal_nonneg
            _ = (∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) + η * M_σ := by
                rw [integral_add (hint_gvw.mono_set (hU_psub σ))
                  ((hint_w.mono_set (hU_psub σ)).const_mul η), integral_const_mul]
        have hgvσ_nn : 0 ≤ ∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal :=
          integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
        have hdU_nn : 0 ≤ Metric.diam U / 2 := div_nonneg Metric.diam_nonneg (by norm_num)
        calc ∫ x in U_piece σ, |v x| * (w x).toReal
            ≤ (∫ x in U_piece σ, |v_σ (π' x) - v_bar| * (w x).toReal) + 2 * η * M_σ := hLHS_step
          _ ≤ Metric.diam U' / 2 * (∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal) +
                2 * η * M_σ := by gcongr
          _ ≤ Metric.diam U / 2 * (∫ x in U_piece σ, ‖∇ v_σ (π' x)‖ * (w x).toReal) +
                2 * η * M_σ := by gcongr
          _ ≤ Metric.diam U / 2 * ((∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) + η * M_σ) +
                2 * η * M_σ := by gcongr
          _ = Metric.diam U / 2 * (∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) +
                η * (Metric.diam U / 2 + 2) * M_σ := by ring
      -- Sum `hpiece_est` over all `2^k` pieces `σ : Fin k → Bool`.
      have hsum_LHS := setIntegral_eq_sum_of_pairwise_disjoint_ae_cover
        hU_psub (fun σ ↦ (hU_popen σ).measurableSet) hU_pdisj hU_pnull hint_avw
      have hsum_grad := setIntegral_eq_sum_of_pairwise_disjoint_ae_cover
        hU_psub (fun σ ↦ (hU_popen σ).measurableSet) hU_pdisj hU_pnull hint_gvw
      have hsum_M := setIntegral_eq_sum_of_pairwise_disjoint_ae_cover
        hU_psub (fun σ ↦ (hU_popen σ).measurableSet) hU_pdisj hU_pnull hint_w
      calc ∫ x in U, |v x| * (w x).toReal
          = ∑ σ : Fin k → Bool, ∫ x in U_piece σ, |v x| * (w x).toReal := hsum_LHS
        _ ≤ ∑ σ : Fin k → Bool,
              (Metric.diam U / 2 * (∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) +
                η * (Metric.diam U / 2 + 2) * ∫ x in U_piece σ, (w x).toReal) :=
            Finset.sum_le_sum fun σ _ ↦ hpiece_est σ
        _ = Metric.diam U / 2 * (∑ σ : Fin k → Bool, ∫ x in U_piece σ, ‖∇ v x‖ * (w x).toReal) +
              η * (Metric.diam U / 2 + 2) * ∑ σ : Fin k → Bool, ∫ x in U_piece σ, (w x).toReal := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = Metric.diam U / 2 * (∫ x in U, ‖∇ v x‖ * (w x).toReal) +
              η * (Metric.diam U / 2 + 2) * M_tot := by
            rw [← hsum_grad, ← hsum_M]
        _ = Metric.diam U / 2 * (∫ x in U, ‖∇ v x‖ * (w x).toReal) + δ := by
            congr 1
            dsimp [η]
            rw [mul_assoc, div_mul_cancel₀ _ hfac_pos.ne']

/-- **Multi-dimensional log-concave weighted $C^1$ $L^1$ Poincaré inequality (zero-mean form).**
Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`U ⊆ E` be a bounded convex open set, and let `w : E → ℝ≥0∞` be a measurable log-concave weight
that is nonzero on `U` and satisfies `⨆ x ∈ U, w x ≠ ⊤`. For every `v ∈ C^1(E)` with
`∫ x in U, v x * (w x).toReal ∂μ = 0`,
`∫ x in U, |v x| * (w x).toReal ∂μ ≤ (diam U / 2) * ∫ x in U, ‖∇ v x‖ * (w x).toReal ∂μ`. -/
theorem setIntegral_norm_mul_le_half_diam_of_logConcave
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    {w : E → ℝ≥0∞} (hw_meas : Measurable w) (hw_lc : LogConcave w)
    (hw_pos : ∀ x ∈ U, w x ≠ 0) (hw_sup : (⨆ x ∈ U, w x) ≠ ⊤)
    {v : E → ℝ} (hv : ContDiff ℝ 1 v)
    (hmean : ∫ x in U, v x * (w x).toReal ∂μ = 0) :
    ∫ x in U, |v x| * (w x).toReal ∂μ ≤
      Metric.diam U / 2 * ∫ x in U, ‖∇ v x‖ * (w x).toReal ∂μ := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume : Measure E)
  have hc_pos : 0 < (c : ℝ) :=
    NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (volume : Measure E))
  have hμ_eq : μ = c • (volume : Measure E) :=
    Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)
  have hsmul_int : ∀ f : E → ℝ, ∫ x in U, f x ∂μ = (c : ℝ) * ∫ x in U, f x := fun f ↦ by
    conv_lhs => rw [hμ_eq]
    rw [Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hmean_vol : ∫ x in U, v x * (w x).toReal = 0 := by
    rw [hsmul_int] at hmean
    exact (mul_eq_zero.1 hmean).resolve_left hc_pos.ne'
  have hvol := poincare_logConcave_volume_finrank (finrank ℝ E) rfl hU_open hU_conv hU_bdd
    hw_meas hw_lc hw_pos hw_sup hv hmean_vol
  rw [hsmul_int, hsmul_int, ← mul_left_comm (c : ℝ)]
  exact mul_le_mul_of_nonneg_left hvol hc_pos.le

/-- **Multi-dimensional log-concave weighted $C^1$ $L^1$ Poincaré inequality (weighted-average
form).** Let `E` be a finite-dimensional real inner product space with an additive Haar measure
`μ`, let `U ⊆ E` be a bounded convex open set, and let `w : E → ℝ≥0∞` be a measurable log-concave
weight with `w x ≠ 0` on `U` and `⨆ x ∈ U, w x ≠ ⊤`. For every `u ∈ C^1(E)`,
`∫ x in U, |u x - (∫ y in U, w y ∂μ)⁻¹ * ∫ y in U, u y * w y ∂μ| * w x ∂μ ≤
  (diam U / 2) * ∫ x in U, ‖∇ u x‖ * w x ∂μ`. -/
theorem setIntegral_norm_sub_avg_mul_le_half_diam_of_logConcave
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    {w : E → ℝ≥0∞} (hw_meas : Measurable w) (hw_lc : LogConcave w)
    (hw_pos : ∀ x ∈ U, w x ≠ 0) (hw_sup : (⨆ x ∈ U, w x) ≠ ⊤)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    ∫ x in U,
        |u x - (∫ y in U, (w y).toReal ∂μ)⁻¹ * ∫ y in U, u y * (w y).toReal ∂μ| *
          (w x).toReal ∂μ ≤
      Metric.diam U / 2 * ∫ x in U, ‖∇ u x‖ * (w x).toReal ∂μ := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp
  obtain ⟨hint_w, hM_pos⟩ :=
    integrableOn_toReal_and_pos_of_logConcave (μ := μ)
      hU_open hU_bdd hU_ne hw_meas hw_pos hw_sup
  let M : ℝ := ∫ y in U, (w y).toReal ∂μ
  let u_bar : ℝ := M⁻¹ * ∫ y in U, u y * (w y).toReal ∂μ
  let v : E → ℝ := fun x ↦ u x - u_bar
  have hint_uw : IntegrableOn (fun y ↦ u y * (w y).toReal) U μ :=
    integrableOn_mul_toReal_of_continuous hU_open hU_bdd hint_w hu.continuous
  have hmean : ∫ x in U, v x * (w x).toReal ∂μ = 0 := by
    have hfn : (fun x ↦ v x * (w x).toReal) =
        fun x ↦ u x * (w x).toReal - u_bar * (w x).toReal := by ext x; simp [v, sub_mul]
    rw [hfn, integral_sub hint_uw (hint_w.const_mul u_bar), integral_const_mul]
    change (∫ y in U, u y * (w y).toReal ∂μ) -
      (M⁻¹ * ∫ y in U, u y * (w y).toReal ∂μ) * M = 0
    calc (∫ y in U, u y * (w y).toReal ∂μ) - (M⁻¹ * ∫ y in U, u y * (w y).toReal ∂μ) * M
        = (∫ y in U, u y * (w y).toReal ∂μ) * (1 - M⁻¹ * M) := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hM_pos.ne', sub_self, mul_zero]
  have hpoinc := setIntegral_norm_mul_le_half_diam_of_logConcave hU_open hU_conv hU_bdd
    hw_meas hw_lc hw_pos hw_sup (hu.sub contDiff_const) hmean
  simpa only [v, u_bar, M, gradient_sub_const_apply] using hpoinc

end MeasureTheory
