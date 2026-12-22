/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Space

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Rellich–Kondrachov Compactness and Sobolev Embeddings on Compact Boundaryless Manifolds

This module proves Rellich–Kondrachov sequential compactness, weak lower semicontinuity of the
`p`-Dirichlet energy, and the global Sobolev embedding `W^{1,p}(M) ↪ L^{p'}(M)` (including the
critical Sobolev exponent `p^* = np / (n - p)` for `1 < p < n`) on compact `C^1` boundaryless
Riemannian manifolds `M`, built on `TauCeti.Manifold.HasWeakMGradientLp I p u g` and the closed
Sobolev subspace API from `PaperLib.Geometry.Riemannian.SphereSobolev.Space`.

## Main declarations

* `TauCeti.Manifold.exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp`:
  Rellich–Kondrachov compactness and weak lower semicontinuity of `∫ ‖g‖^p dV` on compact
  boundaryless Riemannian manifolds (`1 < p`).
* `TauCeti.Manifold.exists_eLpNorm_le_mul_of_hasWeakMGradientLp`: global Sobolev embedding
  `W^{1,p}(M) ↪ L^{p'}(M)` for `1 < p < dim M` and `1 ≤ p' ≤ np / (n - p)`.
* `TauCeti.Manifold.exists_critical_sobolev_embedding_of_hasWeakMGradientLp`: non-sharp critical
  Sobolev embedding `(∫ |u|^{p^*} dV)^{1/p^*} ≤ C ((∫ ‖g‖^p dV)^{1/p} + (∫ |u|^p dV)^{1/p})`
  for `p^* = np / (n - p)`.
-/

public section

noncomputable section

open Bornology Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

section BoundarylessCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def restrictW1pValL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (V : Set M) :
    w1pSub (I := I) (M := M) p →L[ℝ]
      Lp ℝ (ENNReal.ofReal p) ((TauCeti.riemannianVolume I M).restrict V) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := ENNReal.ofReal p)
      (μ := (TauCeti.riemannianVolume I M).restrict V)
      (ν := TauCeti.riemannianVolume I M) (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_le_self)).comp
    ((w1pValL (I := I) (M := M)).comp (w1pSub (I := I) (M := M) p).subtypeL)

private lemma exists_nhds_isCompactOperator_restrictW1pValL {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (c : M) :
    ∃ V : Set M, IsOpen V ∧ c ∈ V ∧
      IsCompactOperator (restrictW1pValL (I := I) (M := M) p V) := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  have _ : BorelSpace E := extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  let dV := TauCeti.riemannianVolume I M
  let pE := ENNReal.ofReal p
  let φ := extChartAt I c
  obtain ⟨_, _, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
  let Ω₂ : Opens E := ⟨ball (φ c) (r / 2), isOpen_ball⟩
  let Ω₁ : Opens E := ⟨ball (φ c) (r / 4), isOpen_ball⟩
  have hΩ₂_sub : closure (Ω₂ : Set E) ⊆ φ.target :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      ((closedBall_subset_ball (half_lt_self hr)).trans hrt)
  have hΩ₂_cpt : IsCompact (closure (Ω₂ : Set E)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hΩ₁_sub : closure (Ω₁ : Set E) ⊆ (Ω₂ : Set E) :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have hΩ₁_cpt : IsCompact (closure (Ω₁ : Set E)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hΩ₁_t : (Ω₁ : Set E) ⊆ φ.target :=
    (subset_closure.trans hΩ₁_sub).trans (subset_closure.trans hΩ₂_sub)
  obtain ⟨T, hTc1, _⟩ :=
    exists_chartPullback_clm (I := I) (M := M) (μ := μ) hp c Ω₂ hΩ₂_cpt hΩ₂_sub
  let V : Set M := φ.source ∩ φ ⁻¹' (Ω₁ : Set E)
  obtain ⟨chartFwd, hV_open, hcV, hfwd, hmeas, hmap⟩ := exists_chartFwd_map_le (I := I) c
    (by positivity) hΩ₁_t fun y hy ↦ (hball y (ball_subset_ball (by linarith) hy)).2.2.le
  have hΩ₁_le : Ω₁ ≤ Ω₂ := SetLike.coe_subset_coe.mp (subset_closure.trans hΩ₁_sub)
  let valResL : TauCeti.W1p μ Ω₂ pE →L[ℝ] Lp ℝ pE (μ.restrict (Ω₁ : Set E)) :=
    (TauCeti.W1p.value (mu := μ) (Omega := Ω₁) (p := pE)).comp (TauCeti.W1p.restrictL hΩ₁_le)
  have hcomp_loc : IsCompactOperator valResL :=
    TauCeti.W1p.isCompactOperator_value_restrictL hΩ₁_cpt hΩ₁_sub
  let Q : Lp ℝ pE (μ.restrict (Ω₁ : Set E)) →L[ℝ] Lp ℝ pE (dV.restrict V) :=
    Lp.compOfMapLeSmul ℝ hmeas.aemeasurable ENNReal.ofReal_ne_top hmap
  have hqmp := QuasiMeasurePreserving.of_map_le_smul hmeas.aemeasurable hmap
  have hfac : restrictW1pValL (I := I) (M := M) p V = Q.comp (valResL.comp T) := by
    refine ContinuousLinearMap.ext fun w ↦
      (denseRange_ofC1ToW1p (I := I) (M := M) (p := p)).induction_on w
        (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
        fun u ↦ Lp.ext ?_
    have hL : restrictW1pValL (I := I) (M := M) p V
        (ofC1ToW1p (I := I) (M := M) (p := p) u) =ᵐ[dV.restrict V] u.val := by
      change (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE) (μ := dV.restrict V) (ν := dV)
          (c := 1) (by simp) (by simpa only [one_smul] using Measure.restrict_le_self))
            (w1pValL (I := I) (M := M) (ofC1ToW1p (I := I) (M := M) (p := p) u).val)
          =ᵐ[dV.restrict V] u.val
      rw [coe_ofC1ToW1p]
      exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
        ((w1pValL_ofC1_ae (I := I) (M := M) (p := p) u).filter_mono
          (ae_mono Measure.restrict_le_self))
    let valRes := valResL (T (ofC1ToW1p (I := I) (M := M) (p := p) u))
    have hvalRes : valRes =ᵐ[μ.restrict (Ω₁ : Set E)] fun y ↦ u.val ((extChartAt I c).symm y) := by
      dsimp only [valRes, valResL, ContinuousLinearMap.comp_apply]
      exact (TauCeti.W1p.value_restrictL_ae hΩ₁_le _).trans
        ((hTc1 u).1.filter_mono
          (ae_mono (Measure.restrict_mono (subset_closure.trans hΩ₁_sub) le_rfl)))
    have hR : Q valRes =ᵐ[dV.restrict V] u.val := by
      filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := pE) hmeas.aemeasurable
          ENNReal.ofReal_ne_top hmap valRes,
        hqmp.ae_eq_comp hvalRes, ae_restrict_mem hV_open.measurableSet] with x h1 h2 hx
      have heq := h1.trans h2
      simp only [Function.comp_apply, hfwd x hx, (extChartAt I c).left_inv hx.1] at heq
      exact heq
    exact hL.trans hR.symm
  exact ⟨V, hV_open, hcV, hfac ▸ (hcomp_loc.comp_clm T).clm_comp Q⟩

private lemma exists_subseq_tendsto_w1pValL_of_bounded {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {wSeq : ℕ → w1pSub (I := I) (M := M) p} {B : ℝ}
    (hB : ∀ k, ‖wSeq k‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (v : Lp ℝ (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)),
      StrictMono φ ∧
      Tendsto (fun j ↦ w1pValL (I := I) (M := M) (wSeq (φ j)).val) atTop (𝓝 v) := by
  let dV := TauCeti.riemannianVolume I M
  let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  choose V hV_open hcV hV_comp using fun c : M ↦
    exists_nhds_isCompactOperator_restrictW1pValL (I := I) (M := M) hp c
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun c _ ↦ mem_iUnion.mpr ⟨c, hcV c⟩)
  have hsub_fin : ∀ t : Finset M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ c ∈ t, ∃ vc : Lp ℝ pE (dV.restrict (V c)),
        Tendsto (fun j ↦ restrictW1pValL (I := I) (M := M) p (V c) (wSeq (φ j)))
          atTop (𝓝 vc) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a t hat ih =>
      obtain ⟨φ₁, hφ₁, hih⟩ := ih
      have hK : IsCompact (closure (restrictW1pValL (I := I) (M := M) p (V a) ''
          closedBall 0 (max B 1))) :=
        (hV_comp a).isCompact_closure_image_closedBall (max B 1)
      have hmem (j : ℕ) : restrictW1pValL (I := I) (M := M) p (V a) (wSeq (φ₁ j)) ∈
          closure (restrictW1pValL (I := I) (M := M) p (V a) '' closedBall 0 (max B 1)) :=
        subset_closure ⟨wSeq (φ₁ j),
          mem_closedBall_zero_iff.mpr ((hB (φ₁ j)).trans (le_max_left B 1)), rfl⟩
      obtain ⟨va, _, ψ, hψ, hconv_a⟩ := hK.isSeqCompact hmem
      refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun c hc ↦ ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hct
      · exact ⟨va, hconv_a⟩
      · obtain ⟨vc, hvc⟩ := hih c hct
        exact ⟨vc, hvc.comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hconv_s⟩ := hsub_fin s
  have hcauchy : CauchySeq (fun j ↦ w1pValL (I := I) (M := M) (wSeq (φ j)).val) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hM_empty : (univ : Set M) = ∅ := subset_empty_iff.mp (hs_cov.trans (by simp))
      refine ⟨0, fun m _ n _ ↦ ?_⟩
      have h0 : w1pValL (I := I) (M := M) (wSeq (φ m)).val =
          w1pValL (I := I) (M := M) (wSeq (φ n)).val := Lp.ext <| Eventually.of_forall fun x ↦
        (show x ∈ (∅ : Set M) from hM_empty ▸ mem_univ x).elim
      rw [h0, dist_self]; exact hε
    · have hsc_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs_ne.card_pos
      let δ : ℝ := (ε ^ p / (s.card : ℝ)) ^ (1 / p)
      have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hε p) hsc_pos) _
      have hexN : ∀ c ∈ s, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
          dist (restrictW1pValL (I := I) (M := M) p (V c) (wSeq (φ m)))
            (restrictW1pValL (I := I) (M := M) p (V c) (wSeq (φ n))) < δ := fun c hc ↦ by
        obtain ⟨_, hvc⟩ := hconv_s c hc
        exact Metric.cauchySeq_iff.mp hvc.cauchySeq δ hδ
      choose Nc hNc using hexN
      let N : ℕ := s.attach.sup fun c ↦ Nc c.val c.property
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      let f := w1pValL (I := I) (M := M) (wSeq (φ m)).val - w1pValL (I := I) (M :=
          M) (wSeq (φ n)).val
      have hint_f : Integrable (fun x ↦ ‖f x‖ ^ p) dV := by
        simpa only [ENNReal.toReal_ofReal hp0.le] using
          (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have hpt : ∀ x : M, ‖f x‖ ^ p ≤ ∑ c ∈ s, (V c).indicator (fun y ↦ ‖f y‖ ^ p) x := fun x ↦ by
        rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, hxc⟩
        calc ‖f x‖ ^ p = (V c).indicator (fun y ↦ ‖f y‖ ^ p) x :=
              (Set.indicator_of_mem hxc (fun y ↦ ‖f y‖ ^ p)).symm
          _ ≤ ∑ c' ∈ s, (V c').indicator (fun y ↦ ‖f y‖ ^ p) x :=
            Finset.single_le_sum (fun c' _ ↦
              Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _) hcs
      have hterm_lt : ∀ c ∈ s, ∫ x in V c, ‖f x‖ ^ p ∂dV < δ ^ p := fun c hc ↦ by
        have hNc_le : Nc c hc ≤ N :=
          Finset.le_sup (f :=
              fun x : {x // x ∈ s} ↦ Nc x.val x.property) (Finset.mem_attach s ⟨c, hc⟩)
        have hdist := hNc c hc m (hNc_le.trans hm) n (hNc_le.trans hn)
        rw [dist_eq_norm, ← map_sub] at hdist
        have hrc_eq : ∫ x in V c, ‖f x‖ ^ p ∂dV =
            ‖restrictW1pValL (I := I) (M := M) p (V c) (wSeq (φ m) - wSeq (φ n))‖ ^ p := by
          rw [lp_norm_rpow_eq_integral hp0]
          have hsub : restrictW1pValL (I := I) (M := M) p (V c) (wSeq (φ m) - wSeq (φ n)) =
              (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := pE) (μ := dV.restrict (V c)) (ν := dV)
                (c := 1) (by simp)
                (by simpa only [one_smul] using Measure.restrict_le_self)) f := by
            simp [restrictW1pValL, f, map_sub]
          rw [hsub]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := pE)
            (μ := dV.restrict (V c)) (ν := dV) (c := 1) (by simp)
            (by simpa only [one_smul] using Measure.restrict_le_self) f] with x hx
          rw [hx]
        rw [hrc_eq]
        exact Real.rpow_lt_rpow (norm_nonneg _) hdist hp0
      have hpow_lt : ‖f‖ ^ p < ε ^ p := by
        rw [lp_norm_rpow_eq_integral hp0]
        have hbiUnion : ∀ t : Finset M,
            ∫⁻ x in ⋃ c ∈ t, V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV ≤
              ∑ c ∈ t, ∫⁻ x in V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := by
          classical
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        have hsum_le : ∫ x, ‖f x‖ ^ p ∂dV ≤ ∑ c ∈ s, ∫ x in V c, ‖f x‖ ^ p ∂dV := by
          rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦
              integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
            ofReal_integral_eq_lintegral_ofReal hint_f
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
              integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
          calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂dV
              = ∫⁻ x in (univ : Set M), ENNReal.ofReal (‖f x‖ ^ p) ∂dV := by simp
            _ ≤ ∫⁻ x in ⋃ c ∈ s, V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := lintegral_mono_set hs_cov
            _ ≤ ∑ c ∈ s, ∫⁻ x in V c, ENNReal.ofReal (‖f x‖ ^ p) ∂dV := hbiUnion s
            _ = ∑ c ∈ s, ENNReal.ofReal (∫ x in V c, ‖f x‖ ^ p ∂dV) :=
                Finset.sum_congr rfl fun c _ ↦ (ofReal_integral_eq_lintegral_ofReal
                  hint_f.integrableOn
                  (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm
        calc ∫ x, ‖f x‖ ^ p ∂dV
            ≤ ∑ c ∈ s, ∫ x in V c, ‖f x‖ ^ p ∂dV := hsum_le
          _ < ∑ _c ∈ s, δ ^ p := Finset.sum_lt_sum_of_nonempty hs_ne hterm_lt
          _ = (s.card : ℝ) * δ ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ε ^ p := by
              have hδp : δ ^ p = ε ^ p / (s.card : ℝ) := by
                simp only [δ, one_div]
                exact Real.rpow_inv_rpow (div_nonneg (Real.rpow_nonneg hε.le p) hsc_pos.le) hp0.ne'
              rw [hδp, mul_div_cancel₀ _ hsc_pos.ne']
      rw [dist_eq_norm]
      by_contra hnot
      exact (not_le_of_gt hpow_lt) (Real.rpow_le_rpow hε.le (le_of_not_gt hnot) hp0.le)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨φ, v, hφ, hv⟩

/-- **Rellich–Kondrachov compactness and weak lower semicontinuity of `p`-Dirichlet energy** on a
compact boundaryless Riemannian manifold (`1 < p`): every sequence `(uSeq k, gSeq k)` in
`W^{1,p}(M)` with uniformly bounded `L^p` value and gradient norms admits a subsequence converging
strongly in `L^p(M)` to some `(u, g)` satisfying `HasWeakMGradientLp I p u g` and
`∫ ‖g‖^p dV ≤ liminf_j ∫ ‖gSeq (φ j)‖^p dV`. -/
theorem exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    (hW : ∀ k, HasWeakMGradientLp I p (uSeq k) (gSeq k)) {C : ℝ}
    (hC_u : ∀ k, ∫ x, |uSeq k x| ^ p ∂(TauCeti.riemannianVolume I M) ≤ C)
    (hC_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ p ∂(TauCeti.riemannianVolume I M) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : M → ℝ) (g : (x : M) → TangentSpace I x),
      StrictMono φ ∧ HasWeakMGradientLp I p u g ∧
      Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ p ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 0) ∧
      ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) ≤
        liminf (fun j ↦ ENNReal.ofReal (∫ x, ‖gSeq (φ j) x‖ ^ p ∂(TauCeti.riemannianVolume I M)))
          atTop := by
  let _ := fact_one_le_ofReal hp
  let dV := TauCeti.riemannianVolume I M
  let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1ltpE : (1 : ℝ≥0∞) < pE := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W1pAmbientJet (I := I) (M := M) p)) :=
    Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := TauCeti.Sobolev1Jet E) (μ := dV)
      (p := pE) h1ltpE ENNReal.ofReal_ne_top
  choose wSeq hwv hwg using fun k ↦
    exists_mem_w1pSub_of_hasWeakMGradientLp (I := I) (M := M) hp (hW k)
  let B : ℝ := 2 * (max C 0) ^ (1 / p)
  have hwSeq_bd : ∀ k, ‖wSeq k‖ ≤ B := fun k ↦ by
    have hval_le : ‖w1pValL (I := I) (M := M) (wSeq k).val‖ ≤ (max C 0) ^ (1 / p) := by
      have h1 : ‖w1pValL (I := I) (M := M) (wSeq k).val‖ ^ p ≤ max C 0 := by
        rw [lp_norm_rpow_eq_integral hp0]
        exact ((integral_congr_ae ((hwv k).mono fun _ hx ↦ by
          rw [hx, Real.norm_eq_abs])).trans_le (hC_u k)).trans (le_max_left _ _)
      calc ‖w1pValL (I := I) (M := M) (wSeq k).val‖
          = (‖w1pValL (I := I) (M := M) (wSeq k).val‖ ^ p) ^ (1 / p) := by
            rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
        _ ≤ (max C 0) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1 (by positivity)
    have hgrad_le : ‖w1pGradL (I := I) (M := M) (wSeq k).val‖ ≤ (max C 0) ^ (1 / p) := by
      have h1 : ‖w1pGradL (I := I) (M := M) (wSeq k).val‖ ^ p ≤ max C 0 := by
        rw [lp_norm_rpow_eq_integral hp0]
        exact ((integral_congr_ae ((hwg k).mono fun _ hx ↦ by
          rw [hx, LinearIsometryEquiv.norm_map])).trans_le (hC_g k)).trans (le_max_left _ _)
      calc ‖w1pGradL (I := I) (M := M) (wSeq k).val‖
          = (‖w1pGradL (I := I) (M := M) (wSeq k).val‖ ^ p) ^ (1 / p) := by
            rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp0.ne']
        _ ≤ (max C 0) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h1 (by positivity)
    exact (norm_le_norm_w1pValL_add_norm_w1pGradL (wSeq k).val).trans (by linarith)
  obtain ⟨φ₁, v, hφ₁, hv_conv⟩ := exists_subseq_tendsto_w1pValL_of_bounded hp hwSeq_bd
  have hwball_seq : IsSeqCompact
      (toWeakSpace ℝ (W1pAmbientJet (I := I) (M := M) p) '' closedBall 0 B) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 B)
  obtain ⟨_, ⟨w_lim, _, rfl⟩, ψ, hψ, hw_weak⟩ := hwball_seq
    (x := fun j ↦ toWeakSpace ℝ (W1pAmbientJet (I := I) (M := M) p) (wSeq (φ₁ j)).val)
    (fun j ↦ ⟨(wSeq (φ₁ j)).val, mem_closedBall_zero_iff.mpr (hwSeq_bd (φ₁ j)), rfl⟩)
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hφ : StrictMono φ := hφ₁.comp hψ
  have hw_mem : w_lim ∈ w1pSub (I := I) (M := M) p := by
    have hclosed_weak : IsClosed (toWeakSpace ℝ (W1pAmbientJet (I := I) (M := M) p) ''
        (w1pSub (I := I) (M := M) p : Set (W1pAmbientJet (I := I) (M := M) p))) := by
      rw [← (isClosed_w1pSub (I := I) (M := M) p).closure_eq,
        (w1pSub (I := I) (M := M) p).convex.toWeakSpace_closure ℝ]
      exact isClosed_closure
    exact ((toWeakSpace ℝ _).injective.mem_set_image).mp <|
      hclosed_weak.mem_of_tendsto hw_weak (Eventually.of_forall fun j ↦
        mem_image_of_mem _ (wSeq (φ j)).property)
  have hv_eq : w1pValL (I := I) (M := M) w_lim = v := by
    by_contra hne
    obtain ⟨ℓ, _, hℓ_apply⟩ := exists_dual_vector'' ℝ (w1pValL (I := I) (M := M) w_lim - v)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    have h1 : Tendsto (fun j ↦ ℓ (w1pValL (I := I) (M := M) (wSeq (φ j)).val))
        atTop (𝓝 (ℓ (w1pValL (I := I) (M := M) w_lim))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak
        (ℓ.comp (w1pValL (I := I) (M := M) (p := p)))
    have h2 : Tendsto (fun j ↦ ℓ (w1pValL (I := I) (M := M) (wSeq (φ j)).val)) atTop (𝓝 (ℓ v)) :=
      (ℓ.continuous.tendsto v).comp (hv_conv.comp hψ.tendsto_atTop)
    have h0 : ‖w1pValL (I := I) (M := M) w_lim - v‖ = 0 := by
      rw [← hℓ_apply, map_sub, tendsto_nhds_unique h1 h2, sub_self]
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp h0))
  let u : M → ℝ := fun x ↦ w1pValL (I := I) (M := M) w_lim x
  let g : (x : M) → TangentSpace I x :=
    fun x ↦ (w1pFrame (I := I) (M := M) x).symm (w1pGradL (I := I) (M := M) w_lim x)
  have hw_lim_W : HasWeakMGradientLp I p u g :=
    hasWeakMGradientLp_of_mem_w1pSub hp ⟨w_lim, hw_mem⟩ EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ by simp [g])
  have hstrong_u : Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ p ∂dV) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun j ↦ ‖w1pValL (I := I) (M := M) (wSeq (φ j)).val -
        w1pValL (I := I) (M := M) w_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hv_eq ▸ hv_conv.comp hψ.tendsto_atTop)
    have hpow : Tendsto (fun j ↦ ‖w1pValL (I := I) (M := M) (wSeq (φ j)).val -
        w1pValL (I := I) (M := M) w_lim‖ ^ p) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp0.ne'] using hnorm.rpow_const (Or.inr hp0.le)
    refine hpow.congr fun j ↦ ?_
    rw [lp_norm_rpow_eq_integral hp0]
    exact integral_congr_ae <| by
      filter_upwards [Lp.coeFn_sub (w1pValL (I := I) (M := M) (wSeq (φ j)).val)
        (w1pValL (I := I) (M := M) w_lim), hwv (φ j)] with x hs h1
      rw [hs, Pi.sub_apply, h1, Real.norm_eq_abs]
  have hlsc : ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂dV) ≤
      liminf (fun j ↦ ENNReal.ofReal (∫ x, ‖gSeq (φ j) x‖ ^ p ∂dV)) atTop := by
    have hg_int : ∫ x, ‖g x‖ ^ p ∂dV = ‖w1pGradL (I := I) (M := M) w_lim‖ ^ p := by
      rw [lp_norm_rpow_eq_integral hp0]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [g])
    have hgSeq_int (j : ℕ) : ∫ x, ‖gSeq (φ j) x‖ ^ p ∂dV =
        ‖w1pGradL (I := I) (M := M) (wSeq (φ j)).val‖ ^ p := by
      rw [lp_norm_rpow_eq_integral hp0]
      exact integral_congr_ae ((hwg (φ j)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, LinearIsometryEquiv.norm_map])
    rw [hg_int]
    simp_rw [hgSeq_int]
    obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (w1pGradL (I := I) (M := M) w_lim)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    have hℓ_tend : Tendsto (fun j ↦ ℓ (w1pGradL (I := I) (M := M) (wSeq (φ j)).val))
        atTop (𝓝 ‖w1pGradL (I := I) (M := M) w_lim‖) := by
      rw [← hℓ_apply]
      exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak
        (ℓ.comp (w1pGradL (I := I) (M := M) (p := p)))
    have hℓ_pow : Tendsto (fun j ↦ ENNReal.ofReal ((max (ℓ (w1pGradL (I := I) (M := M)
        (wSeq (φ j)).val)) 0) ^ p)) atTop
        (𝓝 (ENNReal.ofReal (‖w1pGradL (I := I) (M := M) w_lim‖ ^ p))) := by
      have hmax : Tendsto (fun j ↦ max (ℓ (w1pGradL (I := I) (M := M) (wSeq (φ j)).val)) 0)
          atTop (𝓝 ‖w1pGradL (I := I) (M := M) w_lim‖) := by
        simpa only [max_eq_left (norm_nonneg _)] using
          hℓ_tend.max (tendsto_const_nhds (x := (0 : ℝ)))
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hmax.rpow_const (Or.inr hp0.le))
    rw [← hℓ_pow.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun j ↦ ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow (le_max_right _ _) (max_le ?_ (norm_nonneg _)) hp0.le
    calc ℓ (w1pGradL (I := I) (M := M) (wSeq (φ j)).val)
        ≤ ‖ℓ (w1pGradL (I := I) (M := M) (wSeq (φ j)).val)‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖w1pGradL (I := I) (M := M) (wSeq (φ j)).val‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖w1pGradL (I := I) (M := M) (wSeq (φ j)).val‖ :=
          mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
      _ = ‖w1pGradL (I := I) (M := M) (wSeq (φ j)).val‖ := one_mul _
  exact ⟨φ, u, g, hφ, hw_lim_W, hstrong_u, hlsc⟩

/-- **Global Sobolev embedding on compact boundaryless Riemannian manifolds**: if `1 < p < dim M`
and `1 ≤ p' ≤ dim M * p / (dim M - p)`, there exists a constant `C : ℝ≥0` depending only on
`(M, g, p, p')` such that every `(u, g)` with `HasWeakMGradientLp I p u g` belongs to `L^{p'}(M)`
with `eLpNorm u p' dV ≤ C * (eLpNorm (‖g ·‖) p dV + eLpNorm u p dV)`. -/
theorem exists_eLpNorm_le_mul_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    (hpn : p < finrank ℝ E) {p' : ℝ≥0} (hp'1 : (1 : ℝ≥0) ≤ p')
    (hp'le : (p' : ℝ) ≤ (finrank ℝ E : ℝ) * p / ((finrank ℝ E : ℝ) - p)) :
    ∃ C : ℝ≥0, ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g →
      MemLp u (p' : ℝ≥0∞) (TauCeti.riemannianVolume I M) ∧
        eLpNorm u (p' : ℝ≥0∞) (TauCeti.riemannianVolume I M) ≤
          C * (eLpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) +
            eLpNorm u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M)) := by
  let _ := fact_one_le_ofReal hp
  let dV := TauCeti.riemannianVolume I M
  let pE := ENNReal.ofReal p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : 0 < finrank ℝ E := by
    have : (0 : ℝ) < finrank ℝ E := hp0.trans hpn
    exact_mod_cast this
  have hnp : 0 < (finrank ℝ E : ℝ) - p := sub_pos.mpr hpn
  let pStarR : ℝ := (finrank ℝ E : ℝ) * p / ((finrank ℝ E : ℝ) - p)
  have hpStar_pos : 0 < pStarR := div_pos (mul_pos (by exact_mod_cast hn_pos) hp0) hnp
  let pStar_nn : ℝ≥0 := ⟨pStarR, hpStar_pos.le⟩
  have hpE_eq : pE = (p.toNNReal : ℝ≥0∞) := by simp only [pE, ENNReal.ofReal, Real.toNNReal]
  have hp1_nn : (1 : ℝ≥0) ≤ p.toNNReal := by
    have : (1 : ℝ) ≤ (p.toNNReal : ℝ) := by rw [Real.coe_toNNReal p hp0.le]; exact hp.le
    exact_mod_cast this
  have hpStar_inv : (pStar_nn : ℝ)⁻¹ = (p.toNNReal : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    change pStarR⁻¹ = (p.toNNReal : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹
    rw [Real.coe_toNNReal p hp0.le]
    have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    dsimp only [pStarR]
    field_simp [hp0.ne', hn0, hnp.ne']
  obtain ⟨C₀, hC₀_c1⟩ := TauCeti.Manifold.exists_eLpNorm_le_mul_eLpNorm_mgradient_add
    (I := I) (M := M) (p := p.toNNReal) (p' := pStar_nn) hp1_nn hn_pos hpStar_inv
  have hp'le_star : (p' : ℝ≥0∞) ≤ (pStar_nn : ℝ≥0∞) := by
    exact_mod_cast (show (p' : ℝ) ≤ (pStar_nn : ℝ) from hp'le)
  have hvol_fin : dV Set.univ ≠ ⊤ := measure_ne_top dV Set.univ
  have hexp_nn : 0 ≤ 1 / (p' : ℝ≥0∞).toReal - 1 / (pStar_nn : ℝ≥0∞).toReal := by
    have hp'pos : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hp'1)
    simp only [ENNReal.coe_toReal, one_div]
    exact sub_nonneg.mpr ((inv_le_inv₀ hpStar_pos hp'pos).mpr hp'le)
  let K_vol : ℝ≥0∞ := (dV Set.univ) ^ (1 / (p' : ℝ≥0∞).toReal - 1 / (pStar_nn : ℝ≥0∞).toReal)
  have hK_vol_ne_top : K_vol ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hexp_nn hvol_fin
  let C : ℝ≥0 := K_vol.toNNReal * C₀
  refine ⟨C, fun {u} {g} hW ↦ ?_⟩
  obtain ⟨hu_lp, hg_lp, uSeq, huSeq, hint_u, _, hconv_u, hconv_g⟩ :=
    (hasWeakMGradientLp_iff ..).mp hW
  obtain ⟨ψ, hψ, hae⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint_u hconv_u
  have hae_u : ∀ᵐ x ∂dV, Tendsto (fun j ↦ uSeq (ψ j) x) atTop (𝓝 (u x)) :=
    hae.mono fun _ hx ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs])
  have hfatou : eLpNorm u (p' : ℝ≥0∞) dV ≤
      liminf (fun j ↦ eLpNorm (uSeq (ψ j)) (p' : ℝ≥0∞) dV) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j ↦ (huSeq (ψ j)).continuous.aestronglyMeasurable) u
      hu_lp.aestronglyMeasurable hae_u
  have hbound_j : ∀ j, eLpNorm (uSeq (ψ j)) (p' : ℝ≥0∞) dV ≤
      C * (eLpNorm (fun x ↦ ‖mgradient I (uSeq (ψ j)) x‖) pE dV +
        eLpNorm (uSeq (ψ j)) pE dV) := fun j ↦ by
    have hholder : eLpNorm (uSeq (ψ j)) (p' : ℝ≥0∞) dV ≤
        K_vol * eLpNorm (uSeq (ψ j)) (pStar_nn : ℝ≥0∞) dV := by
      rw [mul_comm]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp'le_star
        (huSeq (ψ j)).continuous.aestronglyMeasurable
    have hCeq : (C : ℝ≥0∞) = K_vol * (C₀ : ℝ≥0∞) := by
      simp only [C, ENNReal.coe_mul, ENNReal.coe_toNNReal hK_vol_ne_top]
    calc eLpNorm (uSeq (ψ j)) (p' : ℝ≥0∞) dV
        ≤ K_vol * eLpNorm (uSeq (ψ j)) (pStar_nn : ℝ≥0∞) dV := hholder
      _ ≤ K_vol * (C₀ * (eLpNorm (fun x ↦ ‖mgradient I (uSeq (ψ j)) x‖) pE dV +
            eLpNorm (uSeq (ψ j)) pE dV)) := by
          rw [hpE_eq]; exact mul_le_mul_of_nonneg_left (hC₀_c1 _ (huSeq (ψ j))) bot_le
      _ = C * (eLpNorm (fun x ↦ ‖mgradient I (uSeq (ψ j)) x‖) pE dV +
            eLpNorm (uSeq (ψ j)) pE dV) := by rw [hCeq, mul_assoc]
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp hW
  let cSeq (j : ℕ) : c1Sub (I := I) (M := M) := ⟨uSeq (ψ j), (mem_c1Sub_iff).mpr (huSeq (ψ j))⟩
  have hconv_val_eLp :
      Tendsto (fun j ↦ eLpNorm (uSeq (ψ j)) pE dV) atTop (𝓝 (eLpNorm u pE dV)) := by
    have hval_tend : Tendsto
        (fun j ↦ w1pValL (I := I) (M := M) (ofC1W1pJet (p := p) (cSeq j)))
        atTop (𝓝 (w1pValL (I := I) (M := M) w.val)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) ?_
      refine (hconv_u.comp hψ.tendsto_atTop).congr fun j ↦ ?_
      rw [lp_norm_rpow_eq_integral hp0]
      exact integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (w1pValL (ofC1W1pJet (p := p) (cSeq j))) (w1pValL w.val),
          w1pValL_ofC1_ae (p := p) (cSeq j), hwv] with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    have h1 :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hval_tend)
    refine h1.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
    · simp only [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal
        (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_ae (w1pValL_ofC1_ae (p := p) (cSeq j))
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top, eLpNorm_congr_ae hwv]
  have hconv_grad_eLp : Tendsto (fun j ↦ eLpNorm (fun x ↦ ‖mgradient I (uSeq (ψ j)) x‖) pE dV)
      atTop (𝓝 (eLpNorm (fun x ↦ ‖g x‖) pE dV)) := by
    have hgrad_tend : Tendsto
        (fun j ↦ w1pGradL (I := I) (M := M) (ofC1W1pJet (p := p) (cSeq j)))
        atTop (𝓝 (w1pGradL (I := I) (M := M) w.val)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) ?_
      refine (hconv_g.comp hψ.tendsto_atTop).congr fun j ↦ ?_
      rw [lp_norm_rpow_eq_integral hp0]
      exact integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (w1pGradL (ofC1W1pJet (p := p) (cSeq j))) (w1pGradL w.val),
          w1pGradL_ofC1_ae (p := p) (cSeq j), hwg] with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, ← map_sub, LinearIsometryEquiv.norm_map]
    have h1 :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_norm.tendsto _).comp hgrad_tend)
    refine h1.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans ?_
    · simp only [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal
        (Lp.memLp _).eLpNorm_ne_top]
      exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        (continuous_norm_mgradient (huSeq (ψ j))).aestronglyMeasurable
        ((w1pGradL_ofC1_ae (p := p) (cSeq j)).mono fun _ hx ↦ by
          dsimp only at hx ⊢
          rw [hx, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)])
    · rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      have hge : eLpNorm (w1pGradL (I := I) (M := M) w.val) pE dV =
          eLpNorm (fun x ↦ ‖g x‖) pE dV :=
        eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hg_lp.aestronglyMeasurable
          (hwg.mono fun _ hx ↦ by
            dsimp only at hx ⊢
            rw [hx, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (norm_nonneg _)])
      rw [hge]
  have hrhs_tend : Tendsto (fun j ↦ (C : ℝ≥0∞) *
      (eLpNorm (fun x ↦ ‖mgradient I (uSeq (ψ j)) x‖) pE dV + eLpNorm (uSeq (ψ j)) pE dV))
      atTop (𝓝 ((C : ℝ≥0∞) * (eLpNorm (fun x ↦ ‖g x‖) pE dV + eLpNorm u pE dV))) :=
    ENNReal.Tendsto.const_mul (hconv_grad_eLp.add hconv_val_eLp) (Or.inr ENNReal.coe_ne_top)
  have hbound : eLpNorm u (p' : ℝ≥0∞) dV ≤
      C * (eLpNorm (fun x ↦ ‖g x‖) pE dV + eLpNorm u pE dV) :=
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall hbound_j)).trans_eq hrhs_tend.liminf_eq)
  have hlt : eLpNorm u (p' : ℝ≥0∞) dV < ⊤ := hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨hg_lp.eLpNorm_lt_top,
      hu_lp.eLpNorm_lt_top⟩))
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.mpr hlt, hbound⟩

/-- **Non-sharp critical Sobolev embedding on compact boundaryless Riemannian manifolds**: if
`1 < p < dim M` and `pStar = dim M * p / (dim M - p)`, there exists `C > 0` depending only on
`(M, g, p)` such that every `(u, g)` with `HasWeakMGradientLp I p u g` satisfies
`(∫ |u|^{p^*} dV)^{1/p^*} ≤ C * ((∫ ‖g‖^p dV)^{1/p} + (∫ |u|^p dV)^{1/p})`. -/
theorem exists_critical_sobolev_embedding_of_hasWeakMGradientLp {p : ℝ} (hp : 1 < p)
    (hpn : p < finrank ℝ E) :
    let pStar : ℝ := (finrank ℝ E : ℝ) * p / ((finrank ℝ E : ℝ) - p)
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g →
      Integrable (fun x ↦ |u x| ^ pStar) (TauCeti.riemannianVolume I M) ∧
        (∫ x, |u x| ^ pStar ∂(TauCeti.riemannianVolume I M)) ^ (1 / pStar) ≤
          C * ((∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) +
            (∫ x, |u x| ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p)) := by
  intro pStar
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnp : 0 < (finrank ℝ E : ℝ) - p := sub_pos.mpr hpn
  have hpStar_gt : p < pStar := by rw [lt_div_iff₀ hnp]; nlinarith
  have hpStar1 : (1 : ℝ) ≤ pStar := (hp.trans hpStar_gt).le
  have hpStar0 : 0 < pStar := zero_lt_one.trans_le hpStar1
  let pStar_nn : ℝ≥0 := ⟨pStar, hpStar0.le⟩
  have hpStar_coe : (pStar_nn : ℝ) = pStar := rfl
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_le_mul_of_hasWeakMGradientLp (I := I) (M := M) hp hpn
    (p' := pStar_nn) (by exact_mod_cast hpStar1) le_rfl
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun {u} {g} hW ↦ ?_⟩
  obtain ⟨hmem_star, hle⟩ := hC₀ hW
  obtain ⟨hu_lp, hg_lp, _⟩ := (hasWeakMGradientLp_iff ..).mp hW
  have hpStar_ne0 : (pStar_nn : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hpStar0.ne')
  have hint_star : Integrable (fun x ↦ |u x| ^ pStar) dV := by
    simpa only [ENNReal.coe_toReal, hpStar_coe, Real.norm_eq_abs] using
      hmem_star.integrable_norm_rpow hpStar_ne0 ENNReal.coe_ne_top
  refine ⟨hint_star, ?_⟩
  have heq_star : (eLpNorm u (pStar_nn : ℝ≥0∞) dV).toReal =
      (∫ x, |u x| ^ pStar ∂dV) ^ (1 / pStar) := by
    have h1 := hmem_star.eLpNorm_eq_integral_rpow_norm hpStar_ne0 ENNReal.coe_ne_top
    simpa only [ENNReal.coe_toReal, hpStar_coe, Real.norm_eq_abs, one_div, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] using
      congrArg ENNReal.toReal h1
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have heq_u : (eLpNorm u (ENNReal.ofReal p) dV).toReal = (∫ x, |u x| ^ p ∂dV) ^ (1 / p) := by
    have h1 := hu_lp.eLpNorm_eq_integral_rpow_norm hpE0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, one_div, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] using
      congrArg ENNReal.toReal h1
  have heq_g : (eLpNorm (fun x ↦ ‖g x‖) (ENNReal.ofReal p) dV).toReal =
      (∫ x, ‖g x‖ ^ p ∂dV) ^ (1 / p) := by
    have h1 := hg_lp.eLpNorm_eq_integral_rpow_norm hpE0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (norm_nonneg _), one_div,
      ENNReal.toReal_ofReal
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)] using
      congrArg ENNReal.toReal h1
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.add_ne_top.mpr ⟨hg_lp.eLpNorm_ne_top, hu_lp.eLpNorm_ne_top⟩)) hle
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add hg_lp.eLpNorm_ne_top
    hu_lp.eLpNorm_ne_top, heq_star, heq_g, heq_u] at hreal
  have hsum_nn : 0 ≤ (∫ x, ‖g x‖ ^ p ∂dV) ^ (1 / p) + (∫ x, |u x| ^ p ∂dV) ^ (1 / p) :=
    add_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) hsum_nn)

end BoundarylessCompactness

end TauCeti.Manifold

end
