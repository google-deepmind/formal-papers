/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Convergence
public import TauCeti.MeasureTheory.Measure.Vague

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Vague Continuity, Weighted Monge–Ampère Measures, and Superadditivity

Let `E` be a finite-dimensional real inner product space equipped with its Borel σ-algebra and
Lebesgue measure `volume`. This module establishes three core measure-theoretic tools for the
Aleksandrov theory of the unweighted and gradient-weighted Monge–Ampère equations on an open
domain `Ω ⊆ E`:

1. **Portmanteau equivalence for vague convergence on open domains**: for Borel measures finite on
   compact subsets of `Ω`, vague convergence against `C_c(E, ℝ)` functions supported in `Ω`,
   upper/lower semicontinuity on compact/open subsets of `Ω`, and convergence on relatively compact
   Borel continuity sets are mutually equivalent.
2. **Gradient-weighted Monge–Ampère measures and weak continuity**:
   `weightedMongeAmpereMeasure ϑ Ω u` pulls back the weighted Lebesgue measure `ϑ(p) dp` along the
   subdifferential of `u` on `Ω`, satisfies the comparison `ENNReal.ofReal c • MA_u ≤ μ_u^ϑ` when
   `c ≤ ϑ` a.e., and is weakly (vaguely) continuous under locally uniform convergence of convex
   functions on `Ω` for any locally integrable weight `ϑ`.
3. **Superadditivity of the unweighted Monge–Ampère measure**: from determinant superadditivity for
   positive operators (`A.det + B.det ≤ (A + B).det`), smooth mollification, and weak continuity,
   the Aleksandrov Monge–Ampère measure obeys `MA_u + MA_v ≤ MA_{u + v}` on any open domain `Ω` in
   a nontrivial finite-dimensional real inner product space `E`.

## Main declarations

* `TauCeti.forall_isOpen_measure_le_liminf_iff`: reduction of open-set lower semicontinuity on `Ω`
  to relatively compact open subsets.
* `TauCeti.vague_tendsto_locallyFinite_tfae`: Portmanteau TFAE for vague convergence of locally
  finite Borel measures on an open domain `Ω`.
* `TauCeti.weightedMongeAmpereMeasure`, `TauCeti.weightedMongeAmpereMeasure_def`,
  `TauCeti.weightedMongeAmpereMeasure_apply`, `TauCeti.weightedMongeAmpereMeasure_compl`,
  `TauCeti.weightedMongeAmpereMeasure_one_eq`: gradient-weighted Aleksandrov Monge–Ampère measure
  and its evaluation, support, and unit-weight API.
* `TauCeti.isLocallyFiniteMeasure_withDensity_ofReal`: local finiteness of `ϑ(p) dp` for locally
  integrable `ϑ`.
* `TauCeti.smul_mongeAmpereMeasure_le_withDensity`,
  `TauCeti.smul_mongeAmpereMeasure_ite_le_weightedMongeAmpereMeasure`: lower comparison between
  unweighted and gradient-weighted Monge–Ampère measures.
* `TauCeti.tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn`,
  `TauCeti.tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn`: weak (vague)
  continuity of gradient-weighted and unweighted Monge–Ampère measures under locally uniform
  convergence of convex functions.
* `TauCeti.det_add_det_le_det_add`: determinant superadditivity for positive linear operators on
  nontrivial finite-dimensional inner product spaces.
* `TauCeti.mongeAmpereMeasure_ite_add_le`: superadditivity `MA_u + MA_v ≤ MA_{u + v}` of the
  unweighted Aleksandrov Monge–Ampère measure on open domains.

## References

* Fernanda M. Baêta, Monika Ludwig, *On the Semicontinuity of Functionals on Function Spaces*,
  arXiv:2509.17426 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module ProbabilityTheory
open scoped Topology ENNReal NNReal Gradient CompactlySupported RealInnerProductSpace Pointwise
  Convolution ContDiff

namespace TauCeti

/-! ### Vague convergence of locally finite Borel measures on open sets -/

section VaguePortmanteau

section BorelNormed

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Compactly supported continuous functions with `tsupport φ ⊆ Ω` are integrable with respect to
every Borel measure that is finite on compact subsets of `Ω`. -/
private theorem integrable_of_tsupport_subset {Ω : Set E} {ν : Measure E}
    (hν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤) (φ : C_c(E, ℝ)) (hφ : tsupport φ ⊆ Ω) :
    Integrable φ ν :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).mp <|
    φ.continuous.continuousOn.integrableOn_of_subset_isCompact φ.hasCompactSupport
      (isClosed_tsupport φ).measurableSet Subset.rfl (hν (tsupport φ) φ.hasCompactSupport hφ).ne

/-- From Portmanteau compact/open bounds on `Ω` to convergence of integrals against nonnegative
`ψ : C_c(E, ℝ)` supported in `Ω`, via layer-cake integration. -/
private theorem tendsto_integral_nonneg_of_limsup_le_of_le_liminf {Ω : Set E}
    {νs : ℕ → Measure E} {ν : Measure E}
    (hν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤)
    (hK_le : ∀ K, IsCompact K → K ⊆ Ω → limsup (fun k ↦ νs k K) atTop ≤ ν K)
    (hU_le : ∀ U, IsOpen U → U ⊆ Ω → ν U ≤ liminf (fun k ↦ νs k U) atTop)
    (ψ : C_c(E, ℝ)) (hψ0 : ∀ x, 0 ≤ ψ x) (hψΩ : tsupport ψ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x, ψ x ∂νs k) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
  set K := tsupport ψ
  have hKc : IsCompact K := ψ.hasCompactSupport
  have hνK : ν K < ⊤ := hν K hKc hψΩ
  -- Layer-cake lower bound on open superlevel sets `{x | t < ψ x} ⊆ K ⊆ Ω`.
  have hlower : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂νs k) atTop := by
    have hcake (μ : Measure E) :
        ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ψ x} := by
      rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hψ0) ψ.continuous.aemeasurable]
    simp_rw [hcake]
    calc ∫⁻ t in Ioi (0 : ℝ), ν {x | t < ψ x}
        ≤ ∫⁻ t in Ioi (0 : ℝ), liminf (fun k ↦ νs k {x | t < ψ x}) atTop := by
          refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
          refine hU_le _ (isOpen_lt continuous_const ψ.continuous) fun x (hx : t < ψ x) ↦ ?_
          exact hψΩ (subset_tsupport ψ (ne_of_gt (ht.trans hx)))
      _ ≤ liminf (fun k ↦ ∫⁻ t in Ioi (0 : ℝ), νs k {x | t < ψ x}) atTop :=
          lintegral_liminf_le fun k ↦ Antitone.measurable fun a b (hab : a ≤ b) ↦
            measure_mono fun x (hx : b < ψ x) ↦ lt_of_le_of_lt hab hx
  -- Layer-cake upper bound on compact superlevel sets `{x | t ≤ ψ x} ⊆ K ⊆ Ω`.
  set M : ℝ := ‖ψ.toBoundedContinuousFunction‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hψM : ∀ x, ψ x ≤ M := fun x ↦
    (le_abs_self _).trans (ψ.toBoundedContinuousFunction.norm_coe_le_norm x)
  have hcake_le (μ : Measure E) :
      ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ = ∫⁻ t in Ioc 0 M, μ {x | t ≤ ψ x} := by
    rw [lintegral_eq_lintegral_meas_le μ (Eventually.of_forall hψ0) ψ.continuous.aemeasurable]
    have hzero : ∀ t : ℝ, M < t → μ {x | t ≤ ψ x} = 0 := fun t ht ↦ by
      suffices {x | t ≤ ψ x} = ∅ by simp [this]
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (hψM x).trans_lt ht
    rw [show Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ le_or_gt t M |>.imp_left (⟨h, ·⟩),
        fun h ↦ h.elim And.left (lt_of_le_of_lt hM0)⟩,
      lintegral_union measurableSet_Ioi (disjoint_iff.2 (by ext t; simp))]
    have h2 : ∫⁻ t in Ioi M, μ {x | t ≤ ψ x} = 0 :=
      (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hzero t ht).trans lintegral_zero
    rw [h2, add_zero]
  have hbdd : ∀ᶠ k in atTop, νs k K ≤ ν K + 1 :=
    (eventually_lt_of_limsup_lt
      ((hK_le K hKc hψΩ).trans_lt (ENNReal.lt_add_right hνK.ne one_ne_zero))).mono fun _ hk ↦ hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbdd
  have hsub_K : ∀ {t : ℝ}, 0 < t → {x | t ≤ ψ x} ⊆ K := fun ht x hx ↦
    subset_tsupport ψ (ne_of_gt (lt_of_lt_of_le ht hx))
  have hanti_meas : ∀ k, Measurable fun t : ℝ ↦ νs (k + N) {x | t ≤ ψ x} := fun k ↦ by
    refine Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ ?_
    exact le_trans hab hx
  have hupper : limsup (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂νs k) atTop ≤
      ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν := by
    simp_rw [hcake_le]
    rw [← limsup_nat_add (fun k ↦ ∫⁻ t in Ioc 0 M, νs k {x | t ≤ ψ x}) N]
    have hdom : ∫⁻ _ in Ioc 0 M, (ν K + 1) ≠ ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hνK.ne, ENNReal.one_ne_top⟩)
        measure_Ioc_lt_top.ne
    have hae_le : ∀ k, (fun t : ℝ ↦ νs (k + N) {x | t ≤ ψ x}) ≤ᵐ[volume.restrict (Ioc 0 M)]
        fun _ ↦ ν K + 1 := fun k ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        (measure_mono (hsub_K ht.1)).trans (hN (k + N) (Nat.le_add_left N k))
    calc limsup (fun k ↦ ∫⁻ t in Ioc 0 M, νs (k + N) {x | t ≤ ψ x}) atTop
        ≤ ∫⁻ t in Ioc 0 M, limsup (fun k ↦ νs (k + N) {x | t ≤ ψ x}) atTop :=
          limsup_lintegral_le (fun _ ↦ ν K + 1) hanti_meas hae_le hdom
      _ ≤ ∫⁻ t in Ioc 0 M, ν {x | t ≤ ψ x} := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          rw [limsup_nat_add (fun k ↦ νs k {x | t ≤ ψ x}) N]
          exact hK_le _
            (hKc.of_isClosed_subset (isClosed_le continuous_const ψ.continuous) (hsub_K ht.1))
            ((hsub_K ht.1).trans hψΩ)
  have hlt_top : ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν ≠ ⊤ := by
    rw [hcake_le]
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t ht ↦
      measure_mono (hsub_K ht.1)) ?_)
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hνK measure_Ioc_lt_top
  have htend_lint : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (ψ x) ∂νs k) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (ψ x) ∂ν)) :=
    tendsto_of_le_liminf_of_limsup_le hlower hupper
  have hint_eq (μ : Measure E) :
      ∫ x, ψ x ∂μ = (∫⁻ x, ENNReal.ofReal (ψ x) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hψ0)
      ψ.continuous.aestronglyMeasurable
  simp_rw [fun k ↦ hint_eq (νs k), hint_eq ν]
  exact (ENNReal.tendsto_toReal hlt_top).comp htend_lint

end BorelNormed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Exhaustion of an open set `U ⊆ Ω` by relatively compact open subsets `V n` with
`closure (V n) ⊆ U`, reducing open-set lower bounds on `Ω` to relatively compact open subsets. -/
theorem forall_isOpen_measure_le_liminf_iff {ι : Type*} {l : Filter ι} {Ω : Set E}
    {νs : ι → Measure E} {ν : Measure E} :
    (∀ U, IsOpen U → U ⊆ Ω → ν U ≤ liminf (fun k ↦ νs k U) l) ↔
      ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
        ν U ≤ liminf (fun k ↦ νs k U) l := by
  refine ⟨fun h U hU _ hUΩ ↦ h U hU (subset_closure.trans hUΩ), fun h U hU hUΩ ↦ ?_⟩
  set V : ℕ → Set E := fun n ↦ ball 0 n ∩ (fun x ↦ infEDist x Uᶜ) ⁻¹' Ioi ((n : ℝ≥0∞) + 1)⁻¹
  have hVmono : Monotone V := fun n m hnm ↦ inter_subset_inter
    (ball_subset_ball (by exact_mod_cast hnm)) fun x hx ↦ by
      refine lt_of_le_of_lt ?_ (show ((n : ℝ≥0∞) + 1)⁻¹ < infEDist x Uᶜ from hx)
      gcongr
  have hVU : ∀ n, closure (V n) ⊆ U := fun n x hx ↦ by
    by_contra hxU
    have := closure_lt_subset_le continuous_const continuous_infEDist
      (closure_mono inter_subset_right hx)
    rw [mem_ofPred_eq, infEDist_zero_of_mem hxU] at this
    simp at this
  have hUV : ⋃ n, V n = U := by
    refine Subset.antisymm (iUnion_subset fun n ↦ subset_closure.trans (hVU n)) fun x hx ↦ ?_
    have hd : infEDist x Uᶜ ≠ 0 := by
      rw [← pos_iff_ne_zero, infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
      exact not_not.2 hx
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hd
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.2 ⟨max N M, mem_ball_zero_iff.2 (hM.trans_le ?_), lt_of_le_of_lt ?_ hN⟩
    · exact_mod_cast le_max_right N M
    · gcongr
      exact_mod_cast (le_max_left N M).trans (Nat.le_succ _)
  calc ν U = ⨆ n, ν (V n) := by rw [← hVmono.measure_iUnion, hUV]
    _ ≤ _ := iSup_le fun n ↦
      (h (V n) (isOpen_ball.inter (isOpen_Ioi.preimage continuous_infEDist))
        (isBounded_ball.subset inter_subset_left).isCompact_closure ((hVU n).trans hUΩ)).trans
        (liminf_le_liminf (Eventually.of_forall fun k ↦
          measure_mono (subset_closure.trans (hVU n))))

variable [BorelSpace E]

/-- **Portmanteau theorem for vague convergence of locally finite Borel measures on an open set.**
For an open set `Ω ⊆ E` and Borel measures `νs k` and `ν` that are finite on compact subsets of `Ω`,
the following three properties are equivalent:
1. Vague (`weak-*`) convergence `∫ φ dνs k → ∫ φ dν` for all `φ : C_c(E, ℝ)` with
   `tsupport φ ⊆ Ω`;
2. Upper semicontinuity `limsup (νs k K) ≤ ν K` on compact `K ⊆ Ω` together with lower
   semicontinuity `ν U ≤ liminf (νs k U)` on open `U ⊆ Ω`;
3. Setwise convergence `νs k B → ν B` on every Borel set `B` with `closure B` compact in `Ω` and
   `ν (frontier B) = 0`. -/
theorem vague_tendsto_locallyFinite_tfae {Ω : Set E} (hΩ : IsOpen Ω)
    {νs : ℕ → Measure E} {ν : Measure E}
    (hνs : ∀ k K, IsCompact K → K ⊆ Ω → νs k K < ⊤)
    (hν : ∀ K, IsCompact K → K ⊆ Ω → ν K < ⊤) :
    List.TFAE
      [∀ φ : C_c(E, ℝ), tsupport φ ⊆ Ω →
          Tendsto (fun k ↦ ∫ x, φ x ∂νs k) atTop (𝓝 (∫ x, φ x ∂ν)),
       (∀ K, IsCompact K → K ⊆ Ω → limsup (fun k ↦ νs k K) atTop ≤ ν K) ∧
          (∀ U, IsOpen U → U ⊆ Ω → ν U ≤ liminf (fun k ↦ νs k U) atTop),
       ∀ B, MeasurableSet B → IsCompact (closure B) → closure B ⊆ Ω → ν (frontier B) = 0 →
          Tendsto (fun k ↦ νs k B) atTop (𝓝 (ν B))] := by
  tfae_have 2 → 3 := fun ⟨hK, hU⟩ B _ hBc hBΩ hfr ↦
    tendsto_measure_of_le_liminf_measure_of_limsup_measure_le interior_subset subset_closure hfr
      (hU (interior B) isOpen_interior (interior_subset.trans (subset_closure.trans hBΩ)))
      (hK (closure B) hBc hBΩ)
  tfae_have 3 → 2 := by
    intro h3
    constructor
    · -- Compact upper bound via null-frontier thickenings inside `Ω`.
      intro K hK hKΩ
      obtain ⟨δ, hδ, hcthick⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
      have hct_comp : IsCompact (cthickening δ K) :=
        isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
      let μ₀ : Measure E := ν.restrict (cthickening δ K)
      have : IsFiniteMeasure μ₀ := ⟨by
        rw [restrict_apply_univ]
        exact hν _ hct_comp hcthick⟩
      have hle_thick : ∀ r ∈ Ioo 0 δ, μ₀ (frontier (thickening r K)) = 0 →
          limsup (fun k ↦ νs k K) atTop ≤ ν (cthickening r K) := by
        intro r hr hfr₀
        have hcl_sub : closure (thickening r K) ⊆ cthickening r K :=
          closure_thickening_subset_cthickening r K
        have hct_sub : cthickening r K ⊆ cthickening δ K := cthickening_mono hr.2.le K
        have hfr : ν (frontier (thickening r K)) = 0 := by
          have hfr_sub : frontier (thickening r K) ⊆ cthickening δ K :=
            frontier_subset_closure.trans (hcl_sub.trans hct_sub)
          have hfr_eq : μ₀ (frontier (thickening r K)) = ν (frontier (thickening r K)) := by
            rw [Measure.restrict_apply' hct_comp.isClosed.measurableSet,
              inter_eq_left.2 hfr_sub]
          exact hfr_eq ▸ hfr₀
        have htend := h3 (thickening r K) isOpen_thickening.measurableSet
          (hct_comp.of_isClosed_subset isClosed_closure (hcl_sub.trans hct_sub))
          ((hcl_sub.trans hct_sub).trans hcthick) hfr
        calc limsup (fun k ↦ νs k K) atTop
            ≤ limsup (fun k ↦ νs k (thickening r K)) atTop :=
              limsup_le_limsup (Eventually.of_forall fun k ↦
                measure_mono (self_subset_thickening hr.1 K))
          _ = ν (thickening r K) := htend.limsup_eq
          _ ≤ ν (cthickening r K) := measure_mono (thickening_subset_cthickening r K)
      obtain ⟨rs, hrs_pos, hrs_lim, hrs_fr⟩ :
          ∃ rs : ℕ → ℝ, (∀ n, rs n ∈ Ioo 0 δ) ∧ Tendsto rs atTop (𝓝 0) ∧
            ∀ n, μ₀ (frontier (thickening (rs n) K)) = 0 := by
        have hex : ∀ n : ℕ, ∃ r ∈ Ioo 0 (min δ (1 / ((n : ℝ) + 1))),
            μ₀ (frontier (thickening r K)) = 0 := fun n ↦
          exists_null_frontier_thickening μ₀ K (lt_min hδ Nat.one_div_pos_of_nat)
        choose rs hrs hfr using hex
        refine ⟨rs, fun n ↦ ⟨(hrs n).1, (hrs n).2.trans_le (min_le_left _ _)⟩,
          squeeze_zero (fun n ↦ (hrs n).1.le)
            (fun n ↦ (hrs n).2.le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat,
          hfr⟩
      have hK_lim : Tendsto (fun n ↦ ν (cthickening (rs n) K)) atTop (𝓝 (ν K)) :=
        (tendsto_measure_cthickening_of_isClosed ⟨δ, hδ, (hν _ hct_comp hcthick).ne⟩
          hK.isClosed).comp hrs_lim
      exact ge_of_tendsto hK_lim (Eventually.of_forall fun n ↦
        hle_thick (rs n) (hrs_pos n) (hrs_fr n))
    · -- Open lower bound via relatively compact open subsets and inner compact thickenings.
      rw [forall_isOpen_measure_le_liminf_iff]
      intro U hU hUc hUΩ
      let μU : Measure E := ν.restrict (closure U)
      have : IsFiniteMeasure μU := ⟨by
        rw [restrict_apply_univ]
        exact hν _ hUc hUΩ⟩
      -- Exhaust `U` by compact sets `L m := {x ∈ closure U | 1/(m+1) ≤ infEDist x Uᶜ}`.
      set L : ℕ → Set E := fun m ↦
        closure U ∩ (fun x ↦ infEDist x Uᶜ) ⁻¹' Ici ((m : ℝ≥0∞) + 1)⁻¹
      have hLmono : Monotone L := fun n m hnm ↦ inter_subset_inter_right _ fun x hx ↦ by
        refine le_trans ?_ (show ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Uᶜ from hx)
        gcongr
      have hLU : ∀ m, L m ⊆ U := fun m x ⟨_, hx⟩ ↦ by
        by_contra hxU
        rw [mem_preimage, mem_Ici, infEDist_zero_of_mem hxU] at hx
        simp at hx
      have hLc : ∀ m, IsCompact (L m) := fun m ↦
        hUc.of_isClosed_subset (isClosed_closure.inter
          (isClosed_Ici.preimage continuous_infEDist)) inter_subset_left
      have hUL : ⋃ m, L m = U := by
        refine Subset.antisymm (iUnion_subset hLU) fun x hx ↦ ?_
        have hd : infEDist x Uᶜ ≠ 0 := by
          rw [← pos_iff_ne_zero, infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
          exact not_not.2 hx
        obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hd
        refine mem_iUnion.2 ⟨m, subset_closure hx, le_trans ?_ hm.le⟩
        gcongr
        exact_mod_cast Nat.le_succ m
      have hU_sup : ν U = ⨆ m, ν (L m) := by rw [← hUL, hLmono.measure_iUnion]
      rw [hU_sup]
      refine iSup_le fun m ↦ ?_
      obtain ⟨δ, hδ, hct⟩ := (hLc m).exists_cthickening_subset_open hU (hLU m)
      obtain ⟨r, hr, hfr₀⟩ := exists_null_frontier_thickening μU (L m) hδ
      have hcl_sub : closure (thickening r (L m)) ⊆ U :=
        (closure_thickening_subset_cthickening r (L m)).trans
          ((cthickening_mono hr.2.le (L m)).trans hct)
      have hfr : ν (frontier (thickening r (L m))) = 0 := by
        have hfr_sub : frontier (thickening r (L m)) ⊆ closure U :=
          frontier_subset_closure.trans (hcl_sub.trans subset_closure)
        have hfr_eq : μU (frontier (thickening r (L m))) = ν (frontier (thickening r (L m))) := by
          rw [Measure.restrict_apply' isClosed_closure.measurableSet, inter_eq_left.2 hfr_sub]
        exact hfr_eq ▸ hfr₀
      have htend := h3 (thickening r (L m)) isOpen_thickening.measurableSet
        (hUc.of_isClosed_subset isClosed_closure (hcl_sub.trans subset_closure))
        ((hcl_sub.trans subset_closure).trans hUΩ) hfr
      calc ν (L m) ≤ ν (thickening r (L m)) :=
            measure_mono (self_subset_thickening hr.1 (L m))
        _ = liminf (fun k ↦ νs k (thickening r (L m))) atTop := htend.liminf_eq.symm
        _ ≤ liminf (fun k ↦ νs k U) atTop :=
            liminf_le_liminf (Eventually.of_forall fun k ↦
              measure_mono (subset_closure.trans hcl_sub))
  tfae_have 2 → 1 := by
    rintro ⟨hK, hU⟩ φ hφΩ
    have hsupp_pos : Function.support (fun x ↦ max (φ x) 0) ⊆ tsupport φ := fun x hx ↦
      subset_tsupport φ fun h0 ↦ hx (by simp [h0])
    have hsupp_neg : Function.support (fun x ↦ max (-φ x) 0) ⊆ tsupport φ := fun x hx ↦
      subset_tsupport φ fun h0 ↦ hx (by simp [h0])
    let φpos : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ max (φ x) 0, φ.continuous.max continuous_const⟩,
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hsupp_pos⟩
    let φneg : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ max (-φ x) 0, φ.continuous.neg.max continuous_const⟩,
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hsupp_neg⟩
    have hposΩ : tsupport φpos ⊆ Ω :=
      (closure_mono hsupp_pos).trans ((isClosed_tsupport φ).closure_eq.subset.trans hφΩ)
    have hnegΩ : tsupport φneg ⊆ Ω :=
      (closure_mono hsupp_neg).trans ((isClosed_tsupport φ).closure_eq.subset.trans hφΩ)
    have hdecomp : ∀ x, (φ x : ℝ) = φpos x - φneg x := fun x ↦ by
      simp only [φpos, φneg, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
      rcases le_total 0 (φ x) with hx | hx
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx), sub_zero]
      · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx), zero_sub, neg_neg]
    have hint_sub (μ : Measure E) (hμ : ∀ L, IsCompact L → L ⊆ Ω → μ L < ⊤) :
        ∫ x, φ x ∂μ = ∫ x, φpos x ∂μ - ∫ x, φneg x ∂μ := by
      simp_rw [hdecomp]
      exact integral_sub (integrable_of_tsupport_subset hμ φpos hposΩ)
        (integrable_of_tsupport_subset hμ φneg hnegΩ)
    simp_rw [fun k ↦ hint_sub (νs k) (hνs k), hint_sub ν hν]
    exact (tendsto_integral_nonneg_of_limsup_le_of_le_liminf hν hK hU φpos
      (fun _ ↦ le_max_right _ _) hposΩ).sub
      (tendsto_integral_nonneg_of_limsup_le_of_le_liminf hν hK hU φneg
        (fun _ ↦ le_max_right _ _) hnegΩ)
  tfae_have 1 → 3 := by
    intro h1 B hBm hBc hBΩ hfr
    -- Localize with a compactly supported cutoff equal to `1` on `closure B` and supported in `Ω`.
    obtain ⟨χ, hχone, hχcomp, hχsupp, hχrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hBc hΩ hBΩ
    let χc : C_c(E, ℝ) := ⟨χ, hχcomp⟩
    let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (χ x)
    have hw : Measurable w := χ.continuous.measurable.ennreal_ofReal
    have hfinite (ρ : Measure E) (hρ : ∀ L, IsCompact L → L ⊆ Ω → ρ L < ⊤) :
        IsFiniteMeasure (ρ.withDensity w) := by
      apply isFiniteMeasure_withDensity
      exact (lintegral_ofReal_ne_top_iff_integrable χ.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (hχrange x).1)).2 (integrable_of_tsupport_subset hρ χc hχsupp)
    let μs : ℕ → FiniteMeasure E := fun k ↦ ⟨(νs k).withDensity w, hfinite (νs k) (hνs k)⟩
    let μ₀ : FiniteMeasure E := ⟨ν.withDensity w, hfinite ν hν⟩
    have hint (ρ : Measure E) (f : E → ℝ) :
        ∫ x, f x ∂ρ.withDensity w = ∫ x, χ x * f x ∂ρ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      simp only [w, ENNReal.toReal_ofReal (hχrange _).1, smul_eq_mul]
    have hn : Tendsto μs atTop (𝓝 μ₀) := by
      apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
      intro f
      let g : C_c(E, ℝ) := ⟨χ * f.toContinuousMap, HasCompactSupport.mul_right hχcomp⟩
      have hgΩ : tsupport g ⊆ Ω :=
        (tsupport_mul_subset_left (f := χ) (g := f.toContinuousMap)).trans hχsupp
      simpa only [μs, μ₀, FiniteMeasure.toMeasure_mk, hint, g,
        CompactlySupportedContinuousMap.coe_mk,
        mul_apply, BoundedContinuousFunction.coe_toContinuousMap] using h1 g hgΩ
    have heq (ρ : Measure E) : ρ.withDensity w B = ρ B := by
      rw [withDensity_apply _ hBm]
      calc ∫⁻ x in B, w x ∂ρ = ∫⁻ _ in B, 1 ∂ρ :=
            setLIntegral_congr_fun hBm fun x hx ↦ by simp [w, hχone (subset_closure hx)]
        _ = ρ B := by simp
    simpa only [μs, μ₀, FiniteMeasure.toMeasure_mk, heq] using
      FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hn
        ((withDensity_absolutelyContinuous ν w) hfr)
  tfae_finish

end VaguePortmanteau

/-! ### Gradient-weighted Monge–Ampère measures and weak continuity -/

section WeightedMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Gradient-weighted Aleksandrov Monge–Ampère measure.** Given a weight `ϑ : E → ℝ` on slope
space, an open domain `Ω ⊆ E`, and `u : E → ℝ`, `weightedMongeAmpereMeasure ϑ Ω u` is the
Monge–Ampère measure of `u` (extended by `⊤` outside `Ω`) with respect to the weighted Lebesgue
measure `ϑ(p) dp`. -/
@[expose]
def weightedMongeAmpereMeasure (ϑ : E → ℝ) (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) :
    Measure E :=
  mongeAmpereMeasure (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p))
    (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)

/-- Unfolding identity for `weightedMongeAmpereMeasure`. -/
theorem weightedMongeAmpereMeasure_def (ϑ : E → ℝ) (Ω : Set E) [DecidablePred (· ∈ Ω)]
    (u : E → ℝ) :
    weightedMongeAmpereMeasure ϑ Ω u =
      mongeAmpereMeasure (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p))
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) :=
  rfl

/-- Evaluation of `weightedMongeAmpereMeasure` on a measurable set `s`: it integrates `ϑ` over the
relative subgradient image of `s ∩ Ω`. -/
@[simp, grind =]
theorem weightedMongeAmpereMeasure_apply {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) {s : Set E} (hs : MeasurableSet s) :
    weightedMongeAmpereMeasure ϑ Ω u s =
      (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p))
        (⋃ x ∈ s ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'}) :=
  mongeAmpereMeasure_ite_apply _ hΩ hu (withDensity_absolutelyContinuous volume _) hs

/-- `weightedMongeAmpereMeasure ϑ Ω u` vanishes outside the open domain `Ω`. -/
@[simp, grind =]
theorem weightedMongeAmpereMeasure_compl {ϑ : E → ℝ} {Ω : Set E} [DecidablePred (· ∈ Ω)]
    {u : E → ℝ} (hΩ : IsOpen Ω) :
    weightedMongeAmpereMeasure ϑ Ω u Ωᶜ = 0 := by
  have hD : interior {x | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    rw [setOf_ite_ne_top, hΩ.interior_eq]
  simpa only [weightedMongeAmpereMeasure_def, hD] using
    mongeAmpereMeasure_compl_interior (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p))
      (f := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)

/-- At unit weight `ϑ = 1`, `weightedMongeAmpereMeasure` reduces to the unweighted Aleksandrov
Monge–Ampère measure. -/
@[simp, grind =]
theorem weightedMongeAmpereMeasure_one_eq (Ω : Set E) [DecidablePred (· ∈ Ω)] (u : E → ℝ) :
    weightedMongeAmpereMeasure (fun _ ↦ (1 : ℝ)) Ω u =
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) := by
  simp [weightedMongeAmpereMeasure_def]

/-- For a locally integrable weight `ϑ : E → ℝ`, `volume.withDensity (ENNReal.ofReal ∘ ϑ)` is a
locally finite measure. -/
theorem isLocallyFiniteMeasure_withDensity_ofReal {ϑ : E → ℝ}
    (hϑ : LocallyIntegrable ϑ volume) :
    IsLocallyFiniteMeasure (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, hV, hint⟩ := hϑ x
  obtain ⟨ε, hε, hUV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ball x ε, isOpen_ball.mem_nhds (mem_ball_self hε), ?_⟩
  rw [withDensity_apply _ isOpen_ball.measurableSet]
  have hle : ∀ p : E, ENNReal.ofReal (ϑ p) ≤ ‖ϑ p‖ₑ := fun p ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact lt_of_le_of_lt (setLIntegral_mono' isOpen_ball.measurableSet fun p _ ↦ hle p)
    (hint.mono_set hUV).2

/-- Lower bound comparison for weighted Monge–Ampère measures: if `c ≤ ϑ p` almost everywhere for
`0 ≤ c`, then `ENNReal.ofReal c • MA_f ≤ MA_{f, ϑ dp}`. -/
theorem smul_mongeAmpereMeasure_le_withDensity {ϑ : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcϑ : ∀ᵐ p ∂(volume : Measure E), c ≤ ϑ p) (f : E → EReal) :
    ENNReal.ofReal c • mongeAmpereMeasure volume f ≤
      mongeAmpereMeasure (volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)) f := by
  have hmono : ENNReal.ofReal c • (volume : Measure E) ≤
      volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p) := by
    rw [← withDensity_const]
    exact withDensity_mono (hcϑ.mono fun p hp ↦
      ENNReal.ofReal_le_ofReal_iff (hc.trans hp) |>.2 hp)
  by_cases hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ ∀ x, f x ≠ ⊥
  · rw [Measure.le_iff]
    intro s hs
    rw [smul_apply, smul_eq_mul,
      mongeAmpereMeasure_apply (ν := volume) volume hf.1 hf.2 AbsolutelyContinuous.rfl hs,
      mongeAmpereMeasure_apply (ν := volume) _ hf.1 hf.2
        (withDensity_absolutelyContinuous volume _) hs]
    simpa only [smul_apply, smul_eq_mul] using
      hmono (subgradientImage (innerₗ E) f (s ∩ interior {x | f x ≠ ⊤}))
  · have h0 (μ : Measure E) : mongeAmpereMeasure μ f = 0 := by
      by_cases h1 : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}
      · have h2 : ¬∀ x, f x ≠ ⊥ := fun h2 ↦ hf ⟨h1, h2⟩
        push Not at h2
        obtain ⟨x, hx⟩ := h2
        exact mongeAmpereMeasure_eq_zero_of_eq_bot μ hx
      · exact mongeAmpereMeasure_eq_zero_of_not_convex μ h1
    simp [h0]

/-- Domain-restricted lower bound comparison for `weightedMongeAmpereMeasure`: if `c ≤ ϑ p` a.e.
with `0 ≤ c`, then `ENNReal.ofReal c • MA_u ≤ μ_u^ϑ`. -/
theorem smul_mongeAmpereMeasure_ite_le_weightedMongeAmpereMeasure {ϑ : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hcϑ : ∀ᵐ p ∂(volume : Measure E), c ≤ ϑ p) (Ω : Set E)
    [DecidablePred (· ∈ Ω)] (u : E → ℝ) :
    ENNReal.ofReal c • mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) ≤
      weightedMongeAmpereMeasure ϑ Ω u :=
  smul_mongeAmpereMeasure_le_withDensity hc hcϑ _

/-- **Weak continuity of gradient-weighted Monge–Ampère measures.**
If `u_k → u` locally uniformly on an open set `Ω` with `u_k` convex on `Ω`, and `ϑ` is locally
integrable, then `∫ φ dμ_{u_k}^ϑ → ∫ φ dμ_u^ϑ` for every `φ : C_c(E, ℝ)` with `tsupport φ ⊆ Ω`. -/
theorem tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn
    {ϑ : E → ℝ} (hϑ : LocallyIntegrable ϑ volume) {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩ : IsOpen Ω) {us : ℕ → E → ℝ} {u : E → ℝ}
    (hus : ∀ k, ConvexOn ℝ Ω (us k)) (hlim : TendstoLocallyUniformlyOn us u atTop Ω)
    (φ : C_c(E, ℝ)) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto (fun k ↦ ∫ x, φ x ∂weightedMongeAmpereMeasure ϑ Ω (us k)) atTop
      (𝓝 (∫ x, φ x ∂weightedMongeAmpereMeasure ϑ Ω u)) := by
  let μϑ := volume.withDensity fun p ↦ ENNReal.ofReal (ϑ p)
  have : IsLocallyFiniteMeasure μϑ := isLocallyFiniteMeasure_withDensity_ofReal hϑ
  have hac : μϑ ≪ (volume : Measure E) := withDensity_absolutelyContinuous volume _
  have hu : ConvexOn ℝ Ω u := convexOn_of_tendsto (Eventually.of_forall hus)
    fun x hx ↦ hlim.tendsto_at hx
  have hfin (v : E → ℝ) (hv : ConvexOn ℝ Ω v) (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      weightedMongeAmpereMeasure ϑ Ω v K < ⊤ := by
    have hD : interior {x | (if x ∈ Ω then (v x : EReal) else ⊤) ≠ ⊤} = Ω := by
      rw [setOf_ite_ne_top, hΩ.interior_eq]
    exact mongeAmpereMeasure_lt_top μϑ (convexOn_iff_convex_epigraph_ite.1 hv) ite_ne_bot hac hK
      (hD.symm ▸ hKΩ)
  have htfae := (vague_tendsto_locallyFinite_tfae hΩ (fun k ↦ hfin (us k) (hus k))
    (hfin u hu)).out 2 1
  exact htfae.mp ⟨fun K hK hKΩ ↦ limsup_mongeAmpereMeasure_le μϑ hac hΩ
      (Eventually.of_forall hus) hlim hK hKΩ,
    fun U hU hUΩ ↦ mongeAmpereMeasure_le_liminf μϑ hac hΩ
      (Eventually.of_forall hus) hlim hU hUΩ⟩ φ hφΩ

/-- **Weak continuity of unweighted Monge–Ampère measures.**
If `u_k → u` locally uniformly on an open set `Ω` with `u_k` convex on `Ω`, then
`∫ φ dMA_{u_k} → ∫ φ dMA_u` for every `φ : C_c(E, ℝ)` with `tsupport φ ⊆ Ω`. -/
theorem tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {us : ℕ → E → ℝ} {u : E → ℝ}
    (hus : ∀ k, ConvexOn ℝ Ω (us k)) (hlim : TendstoLocallyUniformlyOn us u atTop Ω)
    (φ : C_c(E, ℝ)) (hφΩ : tsupport φ ⊆ Ω) :
    Tendsto
      (fun k ↦ ∫ x, φ x ∂mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (us k x : EReal) else ⊤))
      atTop
      (𝓝 (∫ x, φ x ∂mongeAmpereMeasure volume
        (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))) := by
  simpa only [weightedMongeAmpereMeasure_one_eq] using
    tendsto_integral_weightedMongeAmpereMeasure_of_tendstoLocallyUniformlyOn
      (locallyIntegrable_const 1) hΩ hus hlim φ hφΩ

/-- For open `Ω`, the domain-restricted Monge–Ampère measure vanishes outside `Ω`. -/
private theorem mongeAmpereMeasure_ite_compl (μ : Measure E) {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩ : IsOpen Ω) (u : E → ℝ) :
    mongeAmpereMeasure μ (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) Ωᶜ = 0 := by
  have hD : interior {x | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    rw [setOf_ite_ne_top, hΩ.interior_eq]
  simpa only [hD] using mongeAmpereMeasure_compl_interior μ
    (f := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)

end WeightedMongeAmpere

/-! ### Superadditivity of the unweighted Monge–Ampère measure -/

section Superadditivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Superadditivity `a ^ n + b ^ n ≤ (a + b) ^ n` for nonnegative reals and `1 ≤ n`. -/
private theorem add_pow_ge_pow_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    a ^ n + b ^ n ≤ (a + b) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simp
  | succ k ih =>
    have hak : 0 ≤ a ^ (1 + k) := pow_nonneg ha _
    have hbk : 0 ≤ b ^ (1 + k) := pow_nonneg hb _
    calc a ^ (1 + (k + 1)) + b ^ (1 + (k + 1))
        = a * a ^ (1 + k) + b * b ^ (1 + k) := by ring
      _ ≤ (a + b) * (a ^ (1 + k) + b ^ (1 + k)) := by nlinarith
      _ ≤ (a + b) * (a + b) ^ (1 + k) := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
      _ = (a + b) ^ (1 + (k + 1)) := by ring

/-- **Determinant superadditivity for positive operators.** On a nontrivial finite-dimensional real
inner product space, `A.det + B.det ≤ (A + B).det` for positive operators `A, B : E →ₗ[ℝ] E`. -/
theorem det_add_det_le_det_add [Nontrivial E] {A B : E →ₗ[ℝ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    A.det + B.det ≤ (A + B).det := by
  have hn : 1 ≤ finrank ℝ E := Module.finrank_pos
  have hn0 : finrank ℝ E ≠ 0 := Nat.one_le_iff_ne_zero.1 hn
  have hmink := hA.det_rpow_add_det_rpow_le hB
  have ha0 : 0 ≤ A.det ^ (finrank ℝ E : ℝ)⁻¹ := Real.rpow_nonneg hA.det_nonneg _
  have hb0 : 0 ≤ B.det ^ (finrank ℝ E : ℝ)⁻¹ := Real.rpow_nonneg hB.det_nonneg _
  calc A.det + B.det
      = (A.det ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E +
          (B.det ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E := by
        rw [Real.rpow_inv_natCast_pow hA.det_nonneg hn0,
          Real.rpow_inv_natCast_pow hB.det_nonneg hn0]
    _ ≤ (A.det ^ (finrank ℝ E : ℝ)⁻¹ + B.det ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E :=
        add_pow_ge_pow_add_pow ha0 hb0 hn
    _ ≤ ((A + B).det ^ (finrank ℝ E : ℝ)⁻¹) ^ finrank ℝ E :=
        pow_le_pow_left₀ (add_nonneg ha0 hb0) hmink _
    _ = (A + B).det := Real.rpow_inv_natCast_pow (hA.add hB).det_nonneg hn0

variable [MeasurableSpace E] [BorelSpace E]

/-- Two finite Borel measures on `E` concentrated on an open set `B` obey `μ₁ ≤ μ₂` whenever
`∫ φ dμ₁ ≤ ∫ φ dμ₂` for every nonnegative `φ : C_c(E, ℝ)` supported in `B`. -/
private theorem measure_le_of_forall_integral_nonneg_le {B : Set E} (hB : IsOpen B)
    {μ₁ μ₂ : Measure E} (hfin₁ : IsFiniteMeasure μ₁) (hfin₂ : IsFiniteMeasure μ₂)
    (hμ₁B : μ₁ Bᶜ = 0)
    (hle : ∀ φ : C_c(E, ℝ), (∀ x, 0 ≤ φ x) → tsupport φ ⊆ B → ∫ x, φ x ∂μ₁ ≤ ∫ x, φ x ∂μ₂) :
    μ₁ ≤ μ₂ := by
  have hK : ∀ K, IsCompact K → K ⊆ B → μ₁ K ≤ μ₂ K := by
    intro K hKc hKB
    rw [show μ₂ K = ⨅ (U : Set E) (_ : K ⊆ U) (_ : IsOpen U), μ₂ U from
      Set.measure_eq_iInf_isOpen K μ₂]
    refine le_iInf₂ fun U hKU ↦ le_iInf fun hUo ↦ ?_
    obtain ⟨χ, hχ1, hχc, hχsupp, hχr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hKc (hUo.inter hB) (subset_inter hKU hKB)
    let φ : C_c(E, ℝ) := ⟨χ, hχc⟩
    have hφB : tsupport φ ⊆ B := hχsupp.trans inter_subset_right
    have hφU : tsupport φ ⊆ U := hχsupp.trans inter_subset_left
    have h1 : (μ₁ K).toReal ≤ ∫ x, φ x ∂μ₁ := by
      have hint : Integrable φ μ₁ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      calc (μ₁ K).toReal = ∫ _ in K, (1 : ℝ) ∂μ₁ := by simp [measureReal_def]
        _ ≤ ∫ x in K, φ x ∂μ₁ := setIntegral_mono_on (integrableOn_const (measure_ne_top μ₁ K))
            hint.integrableOn hKc.measurableSet fun x hx ↦ (hχ1 hx).ge
        _ ≤ ∫ x, φ x ∂μ₁ := setIntegral_le_integral hint (Eventually.of_forall fun x ↦ (hχr x).1)
    have h2 : ∫ x, φ x ∂μ₂ ≤ (μ₂ U).toReal := by
      have hint : Integrable φ μ₂ :=
        φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hsupp : Function.support φ ⊆ U := (subset_tsupport φ).trans hφU
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        by_contra fun h0 ↦ hx (hsupp h0)]
      calc ∫ x in U, φ x ∂μ₂ ≤ ∫ _ in U, (1 : ℝ) ∂μ₂ :=
            setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top μ₂ U))
              hUo.measurableSet fun x _ ↦ (hχr x).2
        _ = (μ₂ U).toReal := by simp [measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top μ₁ K) ▸
      ENNReal.ofReal_toReal (measure_ne_top μ₂ U) ▸
      ENNReal.ofReal_le_ofReal (h1.trans ((hle φ (fun x ↦ (hχr x).1) hφB).trans h2))
  have hU : ∀ U, IsOpen U → U ⊆ B → μ₁ U ≤ μ₂ U := by
    intro U hUo hUB
    rw [hUo.measurableSet.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ₁ U)]
    exact iSup₂_le fun K hKU ↦ iSup_le fun hKc ↦
      (hK K hKc (hKU.trans hUB)).trans (measure_mono hKU)
  rw [Measure.le_iff]
  intro s _
  have h0 : μ₁ (s \ B) = 0 := measure_mono_null (fun _ (hx : _ ∈ s \ B) ↦ hx.2) hμ₁B
  have hs_split : μ₁ s = μ₁ (s ∩ B) := by
    rw [← measure_inter_add_sdiff s hB.measurableSet, h0, add_zero]
  rw [hs_split]
  refine le_trans ?_ (measure_mono (inter_subset_left : s ∩ B ⊆ s))
  rw [Set.measure_eq_iInf_isOpen (s ∩ B) μ₂]
  refine le_iInf₂ fun V hsV ↦ le_iInf fun hVo ↦ ?_
  calc μ₁ (s ∩ B) ≤ μ₁ (V ∩ B) := measure_mono (subset_inter hsV inter_subset_right)
    _ ≤ μ₂ (V ∩ B) := hU (V ∩ B) (hVo.inter hB) inter_subset_right
    _ ≤ μ₂ V := measure_mono inter_subset_left

/-- Smooth normalized-bump mollification of a convex function on `ball x₀ (3 * r)` restricts to a
smooth convex function on `ball x₀ r`. -/
private theorem contDiff_and_convexOn_mollification {x₀ : E} {r : ℝ} (hr : 0 < r)
    {u : E → ℝ} (hu : ConvexOn ℝ (ball x₀ (3 * r)) u) (ρ : ContDiffBump (0 : E))
    (hρ : ρ.rOut ≤ r) :
    ContDiff ℝ ∞ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (ball x₀ (2 * r)).indicator u) ∧
      ConvexOn ℝ (ball x₀ r) (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (ball x₀ (2 * r)).indicator u) := by
  set B₂ := ball x₀ (2 * r)
  set g := B₂.indicator u
  have hint_g : Integrable g volume := by
    rw [integrable_indicator_iff isOpen_ball.measurableSet]
    exact (((hu.continuousOn isOpen_ball).mono (closedBall_subset_ball (by linarith)))
      |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsmooth : ContDiff ℝ ∞ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hint_g.locallyIntegrable
  refine ⟨hsmooth, convex_ball x₀ r, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hsub_mem : ∀ {x : E}, x ∈ ball x₀ r → ∀ {y : E}, y ∈ ball (0 : E) ρ.rOut → x - y ∈ B₂ := by
    intro x hx y hy
    rw [mem_ball, dist_eq_norm] at hx hy ⊢
    rw [sub_zero] at hy
    calc ‖x - y - x₀‖ = ‖(x - x₀) - y‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
      _ < r + ρ.rOut := add_lt_add hx hy
      _ ≤ 2 * r := by linarith
  have hex : ConvolutionExists (ρ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.continuous_normed hint_g.locallyIntegrable
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint₁ : Integrable (fun y ↦ ρ.normed volume y * g (x₁ - y)) volume := hex x₁
  have hint₂ : Integrable (fun y ↦ ρ.normed volume y * g (x₂ - y)) volume := hex x₂
  have hint₁₂ : Integrable (fun y ↦ ρ.normed volume y * g ((a • x₁ + b • x₂) - y)) volume :=
    hex (a • x₁ + b • x₂)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint₁.const_mul a)
    (hint₂.const_mul b)]
  refine integral_mono hint₁₂ ((hint₁.const_mul a).add (hint₂.const_mul b)) fun y ↦ ?_
  by_cases hy : y ∈ Function.support (ρ.normed volume)
  · have hy_ball : y ∈ ball (0 : E) ρ.rOut := by rwa [ρ.support_normed_eq] at hy
    have hx₁₂ : a • x₁ + b • x₂ ∈ ball x₀ r := convex_ball x₀ r hx₁ hx₂ ha hb hab
    have hm₁ := hsub_mem hx₁ hy_ball
    have hm₂ := hsub_mem hx₂ hy_ball
    have hm₁₂ := hsub_mem hx₁₂ hy_ball
    simp only [g, indicator_of_mem hm₁, indicator_of_mem hm₂, indicator_of_mem hm₁₂]
    have hlin : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
      calc a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • (x₁ - y) + b • (x₂ - y) := by rw [add_smul]; module
    have hB₂₃ : B₂ ⊆ ball x₀ (3 * r) := ball_subset_ball (by linarith)
    have hconv_pt := (hu.subset hB₂₃ (convex_ball _ _)).2 hm₁ hm₂ ha hb hab
    rw [← hlin, smul_eq_mul, smul_eq_mul] at hconv_pt
    have hρ0 : 0 ≤ ρ.normed volume y := ρ.nonneg_normed y
    nlinarith
  · rw [Function.notMem_support.1 hy]
    simp

/-- Local superadditivity of `mongeAmpereMeasure` on `ball x₀ r` when `u, v` are convex on
`ball x₀ (3 * r)`. -/
private theorem mongeAmpereMeasure_ite_ball_add_le [Nontrivial E] {x₀ : E} {r : ℝ} (hr : 0 < r)
    {u v : E → ℝ} (hu : ConvexOn ℝ (ball x₀ (3 * r)) u) (hv : ConvexOn ℝ (ball x₀ (3 * r)) v)
    [DecidablePred (· ∈ ball x₀ r)] :
    mongeAmpereMeasure volume (fun x ↦ if x ∈ ball x₀ r then (u x : EReal) else ⊤) +
        mongeAmpereMeasure volume (fun x ↦ if x ∈ ball x₀ r then (v x : EReal) else ⊤) ≤
      mongeAmpereMeasure volume
        (fun x ↦ if x ∈ ball x₀ r then ((u x + v x : ℝ) : EReal) else ⊤) := by
  let B := ball x₀ r
  let B₂ := ball x₀ (2 * r)
  let B₃ := ball x₀ (3 * r)
  let φk : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hr
  let uk : ℕ → E → ℝ := fun k ↦ (φk k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    B₂.indicator u
  let vk : ℕ → E → ℝ := fun k ↦ (φk k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    B₂.indicator v
  let w : E → ℝ := fun x ↦ u x + v x
  let wk : ℕ → E → ℝ := fun k ↦ (φk k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    B₂.indicator w
  have hw : ConvexOn ℝ B₃ w := hu.add hv
  have hφ_le : ∀ k, (φk k).rOut ≤ r := fun k ↦ by
    simp only [φk, ContDiffBump.rOut_shrinking]
    exact div_le_self hr.le (by linarith)
  have huk : ∀ k, ContDiff ℝ ∞ (uk k) ∧ ConvexOn ℝ B (uk k) :=
    fun k ↦ contDiff_and_convexOn_mollification hr hu (φk k) (hφ_le k)
  have hvk : ∀ k, ContDiff ℝ ∞ (vk k) ∧ ConvexOn ℝ B (vk k) :=
    fun k ↦ contDiff_and_convexOn_mollification hr hv (φk k) (hφ_le k)
  have hwk : ∀ k, ContDiff ℝ ∞ (wk k) ∧ ConvexOn ℝ B (wk k) :=
    fun k ↦ contDiff_and_convexOn_mollification hr hw (φk k) (hφ_le k)
  have hloc_int : ∀ {f₀ : E → ℝ}, ConvexOn ℝ B₃ f₀ → LocallyIntegrable (B₂.indicator f₀) volume :=
    fun hf₀ ↦ Integrable.locallyIntegrable <| (integrable_indicator_iff isOpen_ball.measurableSet).2
      ((((hf₀.continuousOn isOpen_ball).mono (closedBall_subset_ball (by linarith)))
        |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have hwk_eq : ∀ k, wk k = uk k + vk k := fun k ↦ by
    ext x
    have hind : B₂.indicator w = B₂.indicator u + B₂.indicator v := by
      ext z; by_cases hz : z ∈ B₂ <;> simp [B₂, w, hz]
    have hex_u : ConvolutionExists ((φk k).normed volume) (B₂.indicator u)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      (φk k).hasCompactSupport_normed.convolutionExists_left _ (φk k).continuous_normed
        (hloc_int hu)
    have hex_v : ConvolutionExists ((φk k).normed volume) (B₂.indicator v)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      (φk k).hasCompactSupport_normed.convolutionExists_left _ (φk k).continuous_normed
        (hloc_int hv)
    simpa only [wk, uk, vk, hind, Pi.add_apply] using congrFun (hex_u.distrib_add hex_v) x
  have hk_le : ∀ k,
      mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (uk k x : EReal) else ⊤) +
        mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (vk k x : EReal) else ⊤) ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (wk k x : EReal) else ⊤) := by
    intro k
    have hd_uk : Differentiable ℝ (uk k) := (huk k).1.differentiable (by simp)
    have hd_vk : Differentiable ℝ (vk k) := (hvk k).1.differentiable (by simp)
    have hd_wk : Differentiable ℝ (wk k) := (hwk k).1.differentiable (by simp)
    have hd2_uk : Differentiable ℝ (∇ (uk k)) :=
      ((huk k).1.gradient_right (m := 1) (by simp)).differentiable one_ne_zero
    have hd2_vk : Differentiable ℝ (∇ (vk k)) :=
      ((hvk k).1.gradient_right (m := 1) (by simp)).differentiable one_ne_zero
    have hd2_wk : Differentiable ℝ (∇ (wk k)) :=
      ((hwk k).1.gradient_right (m := 1) (by simp)).differentiable one_ne_zero
    have hmeas_uk : Measurable fun x ↦ ENNReal.ofReal (fderiv ℝ (∇ (uk k)) x).det :=
      ENNReal.measurable_ofReal.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ (∇ (uk k))))
    rw [mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball (huk k).2
        hd_uk.differentiableOn hd2_uk.differentiableOn,
      mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball (hvk k).2
        hd_vk.differentiableOn hd2_vk.differentiableOn,
      mongeAmpereMeasure_ite_eq_withDensity_det volume isOpen_ball (hwk k).2
        hd_wk.differentiableOn hd2_wk.differentiableOn,
      ← withDensity_add_left hmeas_uk]
    refine withDensity_mono (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun x hx ↦ ?_)
    simp only [Pi.add_apply]
    have hgrad_add : ∇ (wk k) = fun z ↦ ∇ (uk k) z + ∇ (vk k) z := by
      ext z
      rw [hwk_eq k]
      exact gradient_add (hd_uk z) (hd_vk z)
    have hfderiv_add : fderiv ℝ (∇ (wk k)) x = fderiv ℝ (∇ (uk k)) x + fderiv ℝ (∇ (vk k)) x := by
      rw [hgrad_add]
      exact fderiv_add (hd2_uk x) (hd2_vk x)
    have hpos_u : (fderiv ℝ (∇ (uk k)) x : E →ₗ[ℝ] E).IsPositive :=
      (huk k).2.isPositive_of_hasFDerivAt_gradient (isOpen_ball.mem_nhds hx)
        (Eventually.of_forall hd_uk) (hd2_uk x).hasFDerivAt
    have hpos_v : (fderiv ℝ (∇ (vk k)) x : E →ₗ[ℝ] E).IsPositive :=
      (hvk k).2.isPositive_of_hasFDerivAt_gradient (isOpen_ball.mem_nhds hx)
        (Eventually.of_forall hd_vk) (hd2_vk x).hasFDerivAt
    have hdet_le : (fderiv ℝ (∇ (uk k)) x).det + (fderiv ℝ (∇ (vk k)) x).det ≤
        (fderiv ℝ (∇ (wk k)) x).det := by
      rw [hfderiv_add]
      exact det_add_det_le_det_add hpos_u hpos_v
    rw [← ENNReal.ofReal_add hpos_u.det_nonneg hpos_v.det_nonneg]
    exact ENNReal.ofReal_le_ofReal hdet_le
  have hlim_fn : ∀ {f₀ : E → ℝ}, ConvexOn ℝ B₃ f₀ →
      TendstoLocallyUniformlyOn
        (fun k ↦ (φk k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B₂.indicator f₀)
        f₀ atTop B := by
    intro f₀ hf₀
    have hcont₂ : ContinuousOn (B₂.indicator f₀) B₂ :=
      ((hf₀.continuousOn isOpen_ball).mono (ball_subset_ball (by linarith))).congr
        fun x hx ↦ indicator_of_mem hx f₀
    have hunif := ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn
      (μ := volume) (ContDiffBump.tendsto_rOut_shrinking hr)
      (isCompact_closedBall x₀ r)
      (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball (by linarith))) hcont₂
    exact ((hunif.mono ball_subset_closedBall).congr_right fun x hx ↦ indicator_of_mem
      (ball_subset_ball (by linarith) hx) f₀).tendstoLocallyUniformlyOn
  have hfin_ball : ∀ {f₀ : E → ℝ}, ConvexOn ℝ B₃ f₀ →
      IsFiniteMeasure
        (mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (f₀ x : EReal) else ⊤)) := by
    intro f₀ hf₀
    classical
    rw [mongeAmpereMeasure_ite_eq_restrict volume isOpen_ball
      (convex_ball _ _) (ball_subset_ball (by linarith)) hf₀]
    refine ⟨lt_of_le_of_lt ?_ (mongeAmpereMeasure_lt_top (ν := volume) volume
      (convexOn_iff_convex_epigraph_ite.1 hf₀) ite_ne_bot AbsolutelyContinuous.rfl
      (isCompact_closedBall x₀ r) ?_)⟩
    · rw [restrict_apply_univ]
      exact measure_mono ball_subset_closedBall
    · rw [setOf_ite_ne_top, isOpen_ball.interior_eq]
      exact closedBall_subset_ball (by linarith)
  have hfin_u := hfin_ball hu
  have hfin_v := hfin_ball hv
  have hfin_uv : IsFiniteMeasure
      (mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (u x : EReal) else ⊤) +
        mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (v x : EReal) else ⊤)) := by
    refine ⟨?_⟩
    rw [add_apply]
    exact ENNReal.add_lt_top.2 ⟨hfin_u.measure_univ_lt_top, hfin_v.measure_univ_lt_top⟩
  have hfin_w : IsFiniteMeasure (mongeAmpereMeasure volume
      (fun x ↦ if x ∈ B then (w x : EReal) else ⊤)) := hfin_ball hw
  refine measure_le_of_forall_integral_nonneg_le (B := B) isOpen_ball hfin_uv hfin_w ?_
    fun φ hφ0 hφB ↦ ?_
  · rw [add_apply, mongeAmpereMeasure_ite_compl volume isOpen_ball u,
      mongeAmpereMeasure_ite_compl volume isOpen_ball v, add_zero]
  · have ht_u := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn isOpen_ball
      (fun k ↦ (huk k).2) (hlim_fn hu) φ hφB
    have ht_v := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn isOpen_ball
      (fun k ↦ (hvk k).2) (hlim_fn hv) φ hφB
    have ht_w := tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn isOpen_ball
      (fun k ↦ (hwk k).2) (hlim_fn hw) φ hφB
    have : IsFiniteMeasure
        (mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (u x : EReal) else ⊤)) := hfin_u
    have : IsFiniteMeasure
        (mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (v x : EReal) else ⊤)) := hfin_v
    rw [integral_add_measure
      ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport)
      ((map_continuous φ).integrable_of_hasCompactSupport φ.hasCompactSupport)]
    refine le_of_tendsto_of_tendsto (ht_u.add ht_v) ht_w (Eventually.of_forall fun k ↦ ?_)
    have hfin_k (f₀ : E → ℝ) (hf₀ : ConvexOn ℝ B f₀) :
        ∀ K, IsCompact K → K ⊆ B →
          mongeAmpereMeasure volume (fun x ↦ if x ∈ B then (f₀ x : EReal) else ⊤) K < ⊤ := by
      intro K hKc hKB
      have hD : interior {x | (if x ∈ B then (f₀ x : EReal) else ⊤) ≠ ⊤} = B := by
        rw [setOf_ite_ne_top, isOpen_ball.interior_eq]
      exact mongeAmpereMeasure_lt_top (ν := volume) volume
        (convexOn_iff_convex_epigraph_ite.1 hf₀) ite_ne_bot AbsolutelyContinuous.rfl
        hKc (hD.symm ▸ hKB)
    have hint_uk := integrable_of_tsupport_subset (hfin_k (uk k) (huk k).2) φ hφB
    have hint_vk := integrable_of_tsupport_subset (hfin_k (vk k) (hvk k).2) φ hφB
    have hint_wk := integrable_of_tsupport_subset (hfin_k (wk k) (hwk k).2) φ hφB
    dsimp only
    rw [← integral_add_measure hint_uk hint_vk]
    exact integral_mono_measure (hk_le k) (Eventually.of_forall hφ0) hint_wk

/-- **Superadditivity of the unweighted Monge–Ampère measure.**
On a nontrivial finite-dimensional real inner product space `E`, for an open set `Ω ⊆ E` and convex
functions `u, v : E → ℝ` on `Ω`, `MA_u + MA_v ≤ MA_{u + v}`. -/
theorem mongeAmpereMeasure_ite_add_le [Nontrivial E] {Ω : Set E} [DecidablePred (· ∈ Ω)]
    (hΩ : IsOpen Ω) {u v : E → ℝ} (hu : ConvexOn ℝ Ω u) (hv : ConvexOn ℝ Ω v) :
    mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) +
        mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤) ≤
      mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then ((u x + v x : ℝ) : EReal) else ⊤) := by
  set μ₁ := mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) +
    mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤)
  set μ₂ := mongeAmpereMeasure volume (fun x ↦ if x ∈ Ω then ((u x + v x : ℝ) : EReal) else ⊤)
  have hμ₁_Ωc : μ₁ Ωᶜ = 0 := by
    simp [μ₁, mongeAmpereMeasure_ite_compl volume hΩ]
  have hrad : ∀ x : Ω, ∃ r > 0, ball (x : E) (3 * r) ⊆ Ω := by
    rintro ⟨x, hx⟩
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨R / 3, by positivity, by simpa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hRΩ⟩
  choose r hr_pos hrΩ using hrad
  obtain ⟨T, hTc, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : Ω ↦ ball (x : E) (r x)) (fun _ ↦ isOpen_ball)
  have hΩ_eq : Ω = ⋃ x : T, ball (x.val : E) (r x.val) := by
    rw [biUnion_eq_iUnion] at hT_cov
    rw [hT_cov]
    exact Subset.antisymm (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
      (iUnion_subset fun x ↦ (ball_subset_ball (by linarith [hr_pos x])).trans (hrΩ x))
  rcases isEmpty_or_nonempty T with hTe | hTne
  · have hΩ_empty : Ω = ∅ := by simp [hΩ_eq]
    rw [hΩ_empty, compl_empty, measure_univ_eq_zero] at hμ₁_Ωc
    rw [hμ₁_Ωc]
    exact bot_le
  have : Countable T := hTc.to_subtype
  obtain ⟨e, he_surj⟩ := exists_surjective_nat T
  set B : ℕ → Set E := fun n ↦ ball ((e n).val : E) (r (e n).val)
  have hΩ_B : Ω = ⋃ n, B n := by
    rw [hΩ_eq]
    exact (he_surj.iUnion_comp (fun x : T ↦ ball (x.val : E) (r x.val))).symm
  have hB_le : ∀ n, μ₁.restrict (B n) ≤ μ₂.restrict (B n) := by
    intro n
    classical
    have hsub₁ : B n ⊆ Ω :=
      (ball_subset_ball (by linarith [hr_pos (e n).val])).trans (hrΩ (e n).val)
    have hsub₃ : ball ((e n).val : E) (3 * r (e n).val) ⊆ Ω := hrΩ (e n).val
    have hrest_uv : mongeAmpereMeasure volume
        (fun x ↦ if x ∈ B n then ((u x + v x : ℝ) : EReal) else ⊤) = μ₂.restrict (B n) :=
      mongeAmpereMeasure_ite_eq_restrict volume isOpen_ball (convex_ball _ _) hsub₁ (hu.add hv)
    rw [Measure.restrict_add,
      ← mongeAmpereMeasure_ite_eq_restrict volume isOpen_ball (convex_ball _ _) hsub₁ hu,
      ← mongeAmpereMeasure_ite_eq_restrict volume isOpen_ball (convex_ball _ _) hsub₁ hv,
      ← hrest_uv]
    exact mongeAmpereMeasure_ite_ball_add_le (hr_pos (e n).val)
      (hu.subset hsub₃ (convex_ball _ _)) (hv.subset hsub₃ (convex_ball _ _))
  rw [Measure.le_iff]
  intro s hs
  have hμ₁_compl : μ₁ (s \ Ω) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ₁_Ωc
  have hs_eq : s ∩ Ω = ⋃ n, s ∩ disjointed B n := by
    rw [← inter_iUnion, iUnion_disjointed, ← hΩ_B]
  have hdisj_m : ∀ n, MeasurableSet (disjointed B n) :=
    MeasurableSet.disjointed fun _ ↦ isOpen_ball.measurableSet
  have hdisj_s : Pairwise (Function.onFun Disjoint fun n ↦ s ∩ disjointed B n) :=
    fun _ _ hij ↦ (disjoint_disjointed B hij).mono inter_subset_right inter_subset_right
  have hstep1 : μ₁ s = ∑' n, μ₁ (s ∩ disjointed B n) := by
    rw [← measure_inter_add_sdiff s hΩ.measurableSet, hμ₁_compl, add_zero, hs_eq,
      measure_iUnion hdisj_s fun n ↦ hs.inter (hdisj_m n)]
  have hstep2 : ∑' n, μ₁ (s ∩ disjointed B n) ≤ ∑' n, μ₂ (s ∩ disjointed B n) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable CompleteLattice.summable
    have hsub_d : s ∩ disjointed B n ⊆ B n :=
      inter_subset_right.trans (disjointed_subset B n)
    have h1 : μ₁ (s ∩ disjointed B n) = (μ₁.restrict (B n)) (s ∩ disjointed B n) := by
      rw [Measure.restrict_apply (hs.inter (hdisj_m n)), inter_eq_left.2 hsub_d]
    have h2 : μ₂ (s ∩ disjointed B n) = (μ₂.restrict (B n)) (s ∩ disjointed B n) := by
      rw [Measure.restrict_apply (hs.inter (hdisj_m n)), inter_eq_left.2 hsub_d]
    rw [h1, h2]
    exact hB_le n (s ∩ disjointed B n)
  have hstep3 : ∑' n, μ₂ (s ∩ disjointed B n) = μ₂ (s ∩ Ω) := by
    rw [← measure_iUnion hdisj_s fun n ↦ hs.inter (hdisj_m n), ← hs_eq]
  exact (hstep1.trans_le (hstep2.trans_eq hstep3)).trans (measure_mono inter_subset_left)

end Superadditivity

end TauCeti

end
