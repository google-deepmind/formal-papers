module

public import PaperLib.Analysis.NonlinearKineticDecoupling.TransportMollification

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# DiPerna–Lions Renormalization of Weak Transport Solutions

This module proves that every bounded weak solution of the linear transport equation driven by a
$W^{1, 1}_{\mathrm{loc}}$ velocity field $(b, Db)$ over a finite-dimensional real inner product
space $E$ with additive Haar measure $\mu$ is a **renormalized** solution (DiPerna–Lions 1989):
for every $\beta \in C^1(\mathbb{R})$, $\beta \circ u$ solves the same transport equation weakly
with initial datum $\beta \circ u_0$.

## Main declarations

- `TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_trace_of_contDiff_one`:
  divergence integration by parts $\int_E \langle \nabla f, b \rangle\, d\mu = -\int_E f\,
  \mathrm{tr}(Db)\, d\mu$ extended from $\mathcal{D}(E)$ to compactly supported $C^1$ functions.
- `MeasureTheory.transport_isRenormalized_of_isWeak`: every bounded weak transport solution driven
  by a $W^{1, 1}_{\mathrm{loc}}$ velocity field satisfies the weak transport equation after
  post-composition with any $\beta \in C^1(\mathbb{R})$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology Gradient InnerProductSpace RealInnerProductSpace
open scoped Distributions Convolution Pointwise

namespace MeasureTheory
section SpatialIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Divergence integration by parts for a $W^{1, 1}_{\mathrm{loc}}$ vector field $(b, Db)$
against any compactly supported $C^1$ scalar function $f : E \to \mathbb{R}$. -/
theorem _root_.TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_trace_of_contDiff_one
    {μ : Measure E} [μ.IsAddHaarMeasure] {b : E → E} {Db : E → E →L[ℝ] E}
    (hb : TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) b Db)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ x, ⟪∇ f x, b x⟫_ℝ ∂μ = -∫ x, f x * LinearMap.trace ℝ E (Db x) ∂μ := by
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let fn : ℕ → E → ℝ := fun n ↦ (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  have hφ_le : ∀ n, (φ n).rOut ≤ 1 := fun n ↦ by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  set K : Set E := Metric.closedBall (0 : E) 1 + tsupport f
  have hK : IsCompact K := (isCompact_closedBall (0 : E) 1).add hfc
  have hfn_supp : ∀ n, tsupport (fn n) ⊆ K := fun n ↦
    ((φ n).tsupport_normed_convolution_subset).trans
      (Set.add_subset_add_right (Metric.closedBall_subset_closedBall (hφ_le n)))
  have hfn_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fn n) := fun n ↦
    ((φ n).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ n).contDiff_normed (μ := μ)) hf.continuous.locallyIntegrable
  have hfn_ibp : ∀ n,
      ∫ x, ⟪∇ (fn n) x, b x⟫_ℝ ∂μ = -∫ x, fn n x * LinearMap.trace ℝ E (Db x) ∂μ := fun n ↦ by
    let Φ : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨fn n, hfn_cd n, HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport _).trans (hfn_supp n)), subset_univ _⟩
    simpa [Φ, smul_eq_mul] using hb.integral_inner_gradient_eq_neg_integral_smul_trace Φ
  have hf_fderiv : ∀ n x, fderiv ℝ (fn n) x = ((φ n).normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    intro n x
    have hpre : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR E = lsmul ℝ ℝ := by
      ext c L; simp
    have hfd := hfc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      (((φ n).continuous_normed (μ := μ)).locallyIntegrable (μ := μ)) hf x
    simpa [fn, hpre] using hfd.fderiv
  have hfn_unif : TendstoUniformly fn f atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hφ_rOut
      (hfc.uniformContinuous_of_continuous hf.continuous)
  have hdf_unif : TendstoUniformly (fun n ↦ fderiv ℝ (fn n)) (fderiv ℝ f) atTop := by
    have h1 := ContDiffBump.tendstoUniformly_normed_convolution (μ := μ) hφ_rOut
      ((hfc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero))
    exact fun u hu ↦ (h1 u hu).mono fun n hn x ↦ by dsimp only; rw [hf_fderiv n x]; exact hn x
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨Cg, hCg⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hfn_bdd : ∀ᶠ n in atTop, ∀ x, ‖fn n x‖ ≤ max Cf 0 + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hfn_unif 1 zero_lt_one] with n hn x
    have h1 := hn x
    rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [norm_sub_norm_le (fn n x) (f x), (hCf x).trans (le_max_left Cf 0)]
  have hgrad_bdd : ∀ᶠ n in atTop, ∀ x, ‖∇ (fn n) x‖ ≤ max Cg 0 + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hdf_unif 1 zero_lt_one] with n hn x
    have h1 := hn x
    rw [dist_eq_norm, norm_sub_rev] at h1
    have h2 : ‖∇ (fn n) x‖ = ‖fderiv ℝ (fn n) x‖ := by simp [gradient]
    rw [h2]
    linarith [norm_sub_norm_le (fderiv ℝ (fn n) x) (fderiv ℝ f x), (hCg x).trans (le_max_left Cg 0)]
  have hb_intK : Integrable (K.indicator (fun x ↦ (max Cg 0 + 1) * ‖b x‖)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (((locallyIntegrableOn_univ.mp hb.locallyIntegrableOn).integrableOn_isCompact
        hK).norm.const_mul _)
  have hDb_intK : Integrable
      (K.indicator (fun x ↦ (max Cf 0 + 1) * ‖LinearMap.trace ℝ E (Db x)‖)) μ := by
    have htr : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (Db x)) K μ := by
      simp_rw [← TauCeti.traceCLM_apply]
      exact (TauCeti.traceCLM ℝ E).integrable_comp
        ((locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv).integrableOn_isCompact hK)
    exact (integrable_indicator_iff hK.measurableSet).mpr (htr.norm.const_mul _)
  have hLHS : Tendsto (fun n ↦ ∫ x, ⟪∇ (fn n) x, b x⟫_ℝ ∂μ) atTop
      (𝓝 (∫ x, ⟪∇ f x, b x⟫_ℝ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun x ↦ (max Cg 0 + 1) * ‖b x‖)) ?_ ?_ hb_intK ?_
    · refine Eventually.of_forall fun n ↦
        continuous_inner.comp_aestronglyMeasurable
          ((((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hfn_cd n).continuous_fderiv (by simp))).aestronglyMeasurable).prodMk
            (locallyIntegrableOn_univ.mp hb.locallyIntegrableOn).aestronglyMeasurable)
    · filter_upwards [hgrad_bdd] with n hn
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _))
      · rw [indicator_of_notMem hx]
        have h0 : ∇ (fn n) x = 0 := by
          simp [gradient, image_eq_zero_of_notMem_tsupport
            fun h ↦ hx (hfn_supp n (tsupport_fderiv_subset ℝ h))]
        simp [h0]
    · refine ae_of_all _ fun x ↦ ?_
      have hfd_pt : Tendsto (fun n ↦ fderiv ℝ (fn n) x) atTop (𝓝 (fderiv ℝ f x)) :=
        hdf_unif.tendsto_at x
      have hgr_pt : Tendsto (fun n ↦ ∇ (fn n) x) atTop (𝓝 (∇ f x)) :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto _).comp hfd_pt
      exact (continuous_inner.tendsto _).comp (hgr_pt.prodMk_nhds tendsto_const_nhds)
  have hRHS : Tendsto (fun n ↦ -∫ x, fn n x * LinearMap.trace ℝ E (Db x) ∂μ) atTop
      (𝓝 (-∫ x, f x * LinearMap.trace ℝ E (Db x) ∂μ)) := by
    refine Tendsto.neg (tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun x ↦ (max Cf 0 + 1) * ‖LinearMap.trace ℝ E (Db x)‖)) ?_ ?_ hDb_intK ?_)
    · refine Eventually.of_forall fun n ↦ ?_
      have htr_m : AEStronglyMeasurable (fun x ↦ LinearMap.trace ℝ E (Db x)) μ := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact (TauCeti.traceCLM ℝ E).continuous.comp_aestronglyMeasurable
          (locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv).aestronglyMeasurable
      exact (hfn_cd n).continuous.aestronglyMeasurable.mul htr_m
    · filter_upwards [hfn_bdd] with n hn
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (hn x) (norm_nonneg _)
      · rw [indicator_of_notMem hx]
        have h0 : fn n x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfn_supp n h)
        simp [h0]
    · refine ae_of_all _ fun x ↦ (hfn_unif.tendsto_at x).mul_const _
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ hfn_ibp n) hRHS

end SpatialIBP

section Renormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_top_ae_norm_le' {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f ∞ ν) : ∀ᵐ x ∂ν, ‖f x‖ ≤ (eLpNorm f ∞ ν).toReal := by
  have hlt : eLpNorm f ∞ ν ≠ ∞ := hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_essSup (f := fun x ↦ ‖f x‖ₑ) (μ := ν)] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hlt,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact hx

private lemma memLp_top_comp_of_continuous' {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ ν) {β : ℝ → ℝ} (hβ : Continuous β) : MemLp (β ∘ f) ∞ ν := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℝ) (eLpNorm f ∞ ν).toReal).exists_bound_of_continuousOn
      hβ.continuousOn
  refine memLp_top_of_bound (hβ.comp_aestronglyMeasurable hf.aestronglyMeasurable) C ?_
  filter_upwards [memLp_top_ae_norm_le' hf] with x hx
  exact hC (f x) (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

private lemma mollified_renormalized_pde_identity {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu₀ : MemLp u₀ ∞ μ) (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ)) :
    (∫ p in Ioo 0 T ×ˢ univ,
        β (mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2) *
          (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
      (∫ x, β (mollifySpace μ ε hε u₀ x) * (ψ : ℝ × E → ℝ) (0, x) ∂μ) =
      -∫ p in Ioo 0 T ×ˢ univ,
        deriv β (mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2) *
          friedrichsCommutator μ ε hε (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y))
            (fun y ↦ u (p.1, y)) p.2 * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  set U₀ := (eLpNorm u₀ ∞ μ).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hU₀ : 0 ≤ U₀ := ENNReal.toReal_nonneg
  set uε : ℝ × E → ℝ := fun p ↦ mollifySpace μ ε hε (fun y ↦ u (p.1, y)) p.2
  set u₀ε : E → ℝ := mollifySpace μ ε hε u₀
  set Rε : ℝ × E → ℝ := fun p ↦ friedrichsCommutator μ ε hε (fun y ↦ b (p.1, y))
    (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2
  set gε : ℝ × E → ℝ := fun p ↦ -⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ + Rε p
  set vε : ℝ × E → ℝ := fun p ↦ u₀ε p.2 + ∫ s in (0 : ℝ)..p.1, gε (s, p.2)
  have hu_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun y ↦ u (t, y)) μ ∧ (∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu)] with t ht1 ht2
    exact ⟨⟨fun y ↦ hu.aestronglyMeasurable.mk u (t, y),
      hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht1⟩,
      ht2⟩
  have hu_loc_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), LocallyIntegrable (fun y ↦ u (t, y)) μ :=
    hu_slice.mono fun t ⟨hm, hle⟩ ↦ (memLp_top_of_bound hm U hle).locallyIntegrable le_top
  have huε_le : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖uε p‖ ≤ U := by
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T)) (ν := μ)).ae
      hu_slice
    filter_upwards [hlift] with ⟨t, x⟩ ⟨_, hle⟩
    exact norm_mollifySpace_le ε hε hU hle x
  have hu₀ε_le : ∀ x : E, ‖u₀ε x‖ ≤ U₀ := fun x ↦
    norm_mollifySpace_le ε hε hU₀ (memLp_top_ae_norm_le' hu₀) x
  have huε_meas : AEStronglyMeasurable uε ((volume.restrict (Ioo 0 T)).prod μ) :=
    aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable ε hε
  have huε_memLp : MemLp uε ∞ ((volume.restrict (Ioo 0 T)).prod μ) :=
    memLp_top_of_bound huε_meas U huε_le
  have hu₀ε_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ε :=
    mollifySpace_contDiff ε hε (hu₀.locallyIntegrable le_top)
  have hu₀ε_memLp : MemLp u₀ε ∞ μ :=
    memLp_top_of_bound hu₀ε_cd.continuous.aestronglyMeasurable U₀ (ae_of_all _ hu₀ε_le)
  have hgε_int : ∀ K : Set E, IsCompact K → IntegrableOn gε (Ioo 0 T ×ˢ K) (volume.prod μ) :=
    fun K hK ↦ integrableOn_mollified_rhs hb_meas hDb_meas hDb_weak hb_int hDb_int hu hK hε hε1
  have huε_eq_vε : uε =ᵐ[(volume.restrict (Ioo 0 T)).prod μ] vε :=
    mollified_ae_eq_primitive hT hb_meas hDb_meas hDb_weak hb_int hDb_int hu₀ hu hweak hε hε1
  -- Step C: Apply 1D chain rule to β ∘ vε, replace vε by uε, and apply C¹_c spatial IBP
  set K := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_snd
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  obtain ⟨Cdt, hCdt⟩ := (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
    fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport ψ h).2.1
    ).exists_bound_of_continuous (continuous_deriv_fst_testFunction ψ)
  obtain ⟨Mβ', hMβ'⟩ := (isCompact_closedBall (0 : ℝ) U).exists_bound_of_continuousOn
    (hβ.continuous_deriv le_rfl).continuousOn
  have hβuε_memLp : MemLp (β ∘ uε) ∞ ((volume.restrict (Ioo 0 T)).prod μ) :=
    memLp_top_comp_of_continuous' huε_memLp hβ.continuous
  have hβu₀ε_memLp : MemLp (β ∘ u₀ε) ∞ μ :=
    memLp_top_comp_of_continuous' hu₀ε_memLp hβ.continuous
  have hβ'_uε_le : ∀ᵐ p ∂(volume.restrict (Ioo 0 T)).prod μ, ‖deriv β (uε p)‖ ≤ max Mβ' 0 :=
    huε_le.mono fun p hp ↦
      (hMβ' (uε p) (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)).trans
        (le_max_left _ _)
  have hgK : Integrable gε ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
    simpa [IntegrableOn, ← Measure.prod_restrict] using hgε_int K hK
  have hβuε_dt_K : IntegrableOn
      (fun p : ℝ × E ↦ β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    have := integrableOn_transport_integrand (b := 0) (Db := 0)
      (fun _ _ ↦ integrableOn_zero) (fun _ _ ↦ integrableOn_zero) hβuε_memLp ψ
    simpa using this.mono_set (prod_mono le_rfl (subset_univ K))
  have hβ'g_K : IntegrableOn
      (fun p : ℝ × E ↦ deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    refine (hgK.norm.const_mul (max Mβ' 0 * max Cψ 0)).mono'
      ((((hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (huε_meas.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))))).mul
        hgK.aestronglyMeasurable).mul ψ.contDiff.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
      hβ'_uε_le] with p hp
    rw [norm_mul, norm_mul]
    calc ‖deriv β (uε p)‖ * ‖gε p‖ * ‖(ψ : ℝ × E → ℝ) p‖
        ≤ max Mβ' 0 * ‖gε p‖ * max Cψ 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
            ((hCψ p).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = max Mβ' 0 * max Cψ 0 * ‖gε p‖ := by ring
  have htime : (∫ p in Ioo 0 T ×ˢ univ,
        β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ)) +
      (∫ p in Ioo 0 T ×ˢ univ, deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ)) +
      ∫ x, β (u₀ε x) * (ψ : ℝ × E → ℝ) (0, x) ∂μ = 0 := by
    have hβuε_dt_K' : Integrable
        (fun p : ℝ × E ↦ β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1)
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hβuε_dt_K
    have hβ'g_K' : Integrable (fun p : ℝ × E ↦ deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p)
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hβ'g_K
    have h1 : ∫ p in Ioo 0 T ×ˢ univ,
          β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ) =
        ∫ x in K, (∫ t in Ioo 0 T,
          β (uε (t, x)) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, x)) t ∂volume) ∂μ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
          have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          rw [(testFunction_derivs_zero_of_notMem_tsupport ψ hnt).2.1, mul_zero],
        ← Measure.prod_restrict]
      exact integral_prod_symm _ hβuε_dt_K'
    have h2 : ∫ p in Ioo 0 T ×ˢ univ,
          deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) =
        ∫ x in K, (∫ t in Ioo 0 T,
          deriv β (uε (t, x)) * gε (t, x) * (ψ : ℝ × E → ℝ) (t, x) ∂volume) ∂μ := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
          have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero],
        ← Measure.prod_restrict]
      exact integral_prod_symm _ hβ'g_K'
    have h3 : ∫ x, β (u₀ε x) * (ψ : ℝ × E → ℝ) (0, x) ∂μ =
        ∫ x in K, β (u₀ε x) * (ψ : ℝ × E → ℝ) (0, x) ∂μ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have h0 : (ψ : ℝ × E → ℝ) (0, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(0, x), h, rfl⟩
      simp [h0]
    rw [h1, h2, h3]
    have hi1 := hβuε_dt_K'.integral_prod_right
    have hi2 := hβ'g_K'.integral_prod_right
    have hi12 : IntegrableOn (fun x ↦ (∫ t in Ioo 0 T,
          β (uε (t, x)) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, x)) t ∂volume) +
        ∫ t in Ioo 0 T, deriv β (uε (t, x)) * gε (t, x) * (ψ : ℝ × E → ℝ) (t, x) ∂volume)
        K μ := hi1.add hi2
    have hi3 : IntegrableOn (fun x ↦ β (u₀ε x) * (ψ : ℝ × E → ℝ) (0, x)) K μ :=
      (integrable_init_mul_testFunction hβu₀ε_memLp ψ).integrableOn
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine integral_eq_zero_of_ae ?_
    have hae_eq_x : ∀ᵐ x ∂μ.restrict K,
        (fun t ↦ uε (t, x)) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ vε (t, x) :=
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          (ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))) huε_eq_vε))
    filter_upwards [hgK.prod_left_ae, hae_eq_x] with x hgx heqx
    have hfT : (ψ : ℝ × E → ℝ) (T, x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl T) (ψ.tsupport_subset h).1
    have h1d := integral_comp_primitive_mul_deriv_eq hT (c := u₀ε x) hgx hβ
      (ψ.contDiff.comp (contDiff_id.prodMk contDiff_const)) hfT
    have hc1 : ∫ t in Ioo 0 T, β (uε (t, x)) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, x)) t ∂volume =
        ∫ t in Ioo 0 T, β (vε (t, x)) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, x)) t ∂volume :=
      integral_congr_ae (heqx.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
    have hc2 : ∫ t in Ioo 0 T, deriv β (uε (t, x)) * gε (t, x) * (ψ : ℝ × E → ℝ) (t, x) ∂volume =
        ∫ t in Ioo 0 T, deriv β (vε (t, x)) * gε (t, x) * (ψ : ℝ × E → ℝ) (t, x) ∂volume :=
      integral_congr_ae (heqx.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
    rw [hc1, hc2]; exact h1d
  -- Split gε = -⟪b, ∇uε⟫ + Rε and apply C¹_c spatial IBP
  have hR_intK : IntegrableOn
      (fun p : ℝ × E ↦ deriv β (uε p) * Rε p * (ψ : ℝ × E → ℝ) p)
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    have hR := integrableOn_friedrichsCommutator_spacetime hb_meas hDb_meas hDb_weak hDb_int hu
      hK hε hε1
    rw [IntegrableOn, ← Measure.prod_restrict] at hR ⊢
    refine (hR.norm.const_mul (max Mβ' 0 * max Cψ 0)).mono'
      ((((hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (huε_meas.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K))))).mul
        hR.aestronglyMeasurable).mul ψ.contDiff.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_mono (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
      hβ'_uε_le] with p hp
    rw [norm_mul, norm_mul]
    calc ‖deriv β (uε p)‖ * ‖Rε p‖ * ‖(ψ : ℝ × E → ℝ) p‖
        ≤ max Mβ' 0 * ‖Rε p‖ * max Cψ 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
            ((hCψ p).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = max Mβ' 0 * max Cψ 0 * ‖Rε p‖ := by ring
  have hβ'b_K : IntegrableOn
      (fun p : ℝ × E ↦ deriv β (uε p) * (-⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ) *
        (ψ : ℝ × E → ℝ) p) (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    refine (hβ'g_K.sub hR_intK).congr_fun (fun p _ ↦ by simp only [Pi.sub_apply, gε]; ring)
      (measurableSet_Ioo.prod hK.measurableSet)
  have hβ_sp_K : IntegrableOn
      (fun p : ℝ × E ↦ β (uε p) * (⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
        LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p))
      (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    have hfull := (integrableOn_transport_integrand hb_int hDb_int hβuε_memLp ψ).mono_set
      (prod_mono le_rfl (subset_univ K))
    refine (hfull.sub hβuε_dt_K).congr_fun
      (fun p _ ↦ by simp only [Pi.sub_apply, Function.comp_apply]; ring)
      (measurableSet_Ioo.prod hK.measurableSet)
  have hspatial_ibp :
      ∫ p in Ioo 0 T ×ˢ K,
        deriv β (uε p) * (-⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ) * (ψ : ℝ × E → ℝ) p
        ∂(volume.prod μ) =
      ∫ p in Ioo 0 T ×ˢ K,
        β (uε p) * (⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
    have hβ'b_K' : Integrable
        (fun p : ℝ × E ↦ deriv β (uε p) * (-⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ) *
          (ψ : ℝ × E → ℝ) p) ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hβ'b_K
    have hβ_sp_K' : Integrable
        (fun p : ℝ × E ↦ β (uε p) * (⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p))
        ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      rwa [IntegrableOn, ← Measure.prod_restrict] at hβ_sp_K
    have hbK' : Integrable b ((volume.restrict (Ioo 0 T)).prod (μ.restrict K)) := by
      simpa [IntegrableOn, ← Measure.prod_restrict] using hb_int K hK
    rw [← Measure.prod_restrict, integral_prod _ hβ'b_K', integral_prod _ hβ_sp_K']
    refine integral_congr_ae ?_
    filter_upwards [hDb_weak, hu_loc_ae, hβ'b_K'.prod_right_ae, hβ_sp_K'.prod_right_ae,
      hbK'.prod_right_ae] with t htw hu_tloc h_ibp1 h_ibp2 hb_t
    set ft : E → ℝ := fun x ↦ β (uε (t, x)) * (ψ : ℝ × E → ℝ) (t, x)
    have huε_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ uε (t, x)) :=
      mollifySpace_contDiff ε hε hu_tloc
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (ψ : ℝ × E → ℝ) (t, x)) :=
      ψ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hft_cd : ContDiff ℝ 1 ft := (hβ.comp (huε_cd.of_le (by simp))).mul (hψ_cd.of_le (by simp))
    have hft_cs : HasCompactSupport ft :=
      HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK
        have h0 : (ψ : ℝ × E → ℝ) (t, x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hxK ⟨(t, x), h, rfl⟩
        exact hx (by simp [ft, h0])
    have hft_grad : ∀ x : E, ∇ ft x =
        (deriv β (uε (t, x)) * (ψ : ℝ × E → ℝ) (t, x)) • ∇ (fun y ↦ uε (t, y)) x +
          β (uε (t, x)) • ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x := fun x ↦ by
      have h1 := (huε_cd.differentiable (by simp) x).hasFDerivAt
      have h2 := (hψ_cd.differentiable (by simp) x).hasFDerivAt
      have h3 : HasFDerivAt ft
          (β (uε (t, x)) • fderiv ℝ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x +
            (ψ : ℝ × E → ℝ) (t, x) •
              (deriv β (uε (t, x)) • fderiv ℝ (fun y ↦ uε (t, y)) x)) x :=
        ((hβ.differentiable one_ne_zero (uε (t, x))).hasDerivAt.comp_hasFDerivAt x h1).mul h2
      rw [gradient, h3.fderiv, map_add, map_smul, map_smul, map_smul, add_comm]
      simp only [gradient, smul_smul, mul_comm (deriv β _)]
    have hibp := htw.integral_inner_gradient_eq_neg_trace_of_contDiff_one hft_cd hft_cs
    have hft_LHS : ∫ x, ⟪∇ ft x, b (t, x)⟫_ℝ ∂μ =
        ∫ x in K, (deriv β (uε (t, x)) * (ψ : ℝ × E → ℝ) (t, x) *
            ⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ +
          β (uε (t, x)) * ⟪b (t, x), ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x⟫_ℝ) ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        have hnt : (t, x) ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hx ⟨(t, x), h, rfl⟩
        obtain ⟨h0, _, h0'⟩ := testFunction_derivs_zero_of_notMem_tsupport ψ hnt
        simp [hft_grad x, h0, h0']]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ ?_
      rw [hft_grad x, inner_add_left, inner_smul_left, inner_smul_left,
        real_inner_comm (∇ (fun y ↦ uε (t, y)) x),
        real_inner_comm (∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x)]
      simp
    have hft_RHS : ∫ x, ft x * LinearMap.trace ℝ E (Db (t, x)) ∂μ =
        ∫ x in K, β (uε (t, x)) * (LinearMap.trace ℝ E (Db (t, x)) *
          (ψ : ℝ × E → ℝ) (t, x)) ∂μ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by
        have h0 : (ψ : ℝ × E → ℝ) (t, x) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, x), h, rfl⟩
        simp [ft, h0]]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ by dsimp only [ft]; ring
    rw [hft_LHS, hft_RHS] at hibp
    obtain ⟨Cgψ, hCgψ⟩ := (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport
      fun p hp ↦ by by_contra h; exact hp (testFunction_derivs_zero_of_notMem_tsupport ψ h).2.2
      ).exists_bound_of_continuous (continuous_gradient_snd_testFunction ψ)
    have hi_term1 : IntegrableOn (fun x ↦ deriv β (uε (t, x)) * (ψ : ℝ × E → ℝ) (t, x) *
        ⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ) K μ :=
      h_ibp1.neg.congr (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply]; ring)
    have hi_term2 : IntegrableOn (fun x ↦ β (uε (t, x)) *
        ⟪b (t, x), ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x⟫_ℝ) K μ := by
      obtain ⟨Cu, hCu⟩ :=
        hK.exists_bound_of_continuousOn (hβ.continuous.comp huε_cd.continuous).continuousOn
      refine (hb_t.norm.const_mul (max Cu 0 * max Cgψ 0)).mono'
        (((hβ.continuous.comp huε_cd.continuous).aestronglyMeasurable).mul
          (continuous_inner.comp_aestronglyMeasurable
            (hb_t.aestronglyMeasurable.prodMk
              ((continuous_gradient_snd_testFunction ψ).comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable))) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [norm_mul]
      calc ‖β (uε (t, x))‖ * ‖⟪b (t, x), ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x⟫_ℝ‖
          ≤ max Cu 0 * (‖b (t, x)‖ * max Cgψ 0) :=
            mul_le_mul ((hCu x hx).trans (le_max_left _ _))
              ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                ((hCgψ (t, x)).trans (le_max_left _ _)) (norm_nonneg _)))
              (norm_nonneg _) (le_max_right _ _)
        _ = max Cu 0 * max Cgψ 0 * ‖b (t, x)‖ := by ring
    have hi_term3 : IntegrableOn (fun x ↦ β (uε (t, x)) *
        (LinearMap.trace ℝ E (Db (t, x)) * (ψ : ℝ × E → ℝ) (t, x))) K μ :=
      (h_ibp2.sub hi_term2).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
    rw [integral_add hi_term1 hi_term2] at hibp
    have hL_neg : ∫ x in K, deriv β (uε (t, x)) * (-⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ) *
          (ψ : ℝ × E → ℝ) (t, x) ∂μ =
        -∫ x in K, deriv β (uε (t, x)) * (ψ : ℝ × E → ℝ) (t, x) *
          ⟪b (t, x), ∇ (fun y ↦ uε (t, y)) x⟫_ℝ ∂μ := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hK.measurableSet fun x _ ↦ by ring
    have hR_add : ∫ x in K, β (uε (t, x)) * (⟪b (t, x), ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x⟫_ℝ +
          LinearMap.trace ℝ E (Db (t, x)) * (ψ : ℝ × E → ℝ) (t, x)) ∂μ =
        (∫ x in K, β (uε (t, x)) * ⟪b (t, x), ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (t, y)) x⟫_ℝ ∂μ) +
        ∫ x in K, β (uε (t, x)) *
          (LinearMap.trace ℝ E (Db (t, x)) * (ψ : ℝ × E → ℝ) (t, x)) ∂μ := by
      simp_rw [mul_add]; exact integral_add hi_term2 hi_term3
    linarith [hibp, hL_neg, hR_add]
  -- Assemble the final identity over Ioo 0 T ×ˢ univ
  have h1 : ∫ p in Ioo 0 T ×ˢ univ,
        β (uε p) * (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
      (∫ p in Ioo 0 T ×ˢ univ,
        β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ)) +
      ∫ p in Ioo 0 T ×ˢ K,
        β (uε p) * (⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
    have hK_eq1 : ∫ p in Ioo 0 T ×ˢ univ,
          β (uε p) * (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
            ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
            LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K,
          (β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
            β (uε p) * (⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p)) ∂(volume.prod μ) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
          have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          obtain ⟨h0, h0', h0''⟩ := testFunction_derivs_zero_of_notMem_tsupport ψ hnt
          simp [h0, h0', h0'']]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun p _ ↦ by ring
    have hK_eq2 : ∫ p in Ioo 0 T ×ˢ univ,
          β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K,
          β (uε p) * deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 ∂(volume.prod μ) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
      have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
      rw [(testFunction_derivs_zero_of_notMem_tsupport ψ hnt).2.1, mul_zero]
    rw [hK_eq1, integral_add hβuε_dt_K hβ_sp_K, hK_eq2]
  have h2 : ∫ p in Ioo 0 T ×ˢ univ,
        deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) =
      (∫ p in Ioo 0 T ×ˢ K,
        deriv β (uε p) * (-⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ) * (ψ : ℝ × E → ℝ) p
        ∂(volume.prod μ)) +
      ∫ p in Ioo 0 T ×ˢ univ, deriv β (uε p) * Rε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
    have hK_eq1 : ∫ p in Ioo 0 T ×ˢ univ,
          deriv β (uε p) * gε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K,
          (deriv β (uε p) * (-⟪b p, ∇ (fun y ↦ uε (p.1, y)) p.2⟫_ℝ) * (ψ : ℝ × E → ℝ) p +
            deriv β (uε p) * Rε p * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ by
          have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
          rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]]
      exact setIntegral_congr_fun (measurableSet_Ioo.prod hK.measurableSet) fun p _ ↦ by
        dsimp only [gε]; ring
    have hK_eq2 : ∫ p in Ioo 0 T ×ˢ univ,
          deriv β (uε p) * Rε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K,
          deriv β (uε p) * Rε p * (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
      have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
      rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
    rw [hK_eq1, integral_add hβ'b_K hR_intK, hK_eq2]
  linarith [htime, h1, h2, hspatial_ibp]

private lemma tendstoInMeasure_mollifySpace_init {μ : Measure E} [μ.IsAddHaarMeasure]
    {u₀ : E → ℝ} (hu₀ : MemLp u₀ ∞ μ) {K : Set E} (hK : IsCompact K) :
    TendstoInMeasure (μ.restrict K)
      (fun n : ℕ ↦ mollifySpace μ (mollifierScale n) (mollifierScale_pos n) u₀) atTop u₀ := by
  set K₁ : Set E := Metric.closedBall (0 : E) 1 + K
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : E) 1).add hK
  have hK_sub : K ⊆ K₁ := fun x hx ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, x, hx, by simp⟩
  have hloc : Integrable (K₁.indicator u₀) μ :=
    (integrable_indicator_iff hK₁.measurableSet).mpr
      ((hu₀.locallyIntegrable le_top).integrableOn_isCompact hK₁)
  have hconv : Tendsto (fun n : ℕ ↦
      eLpNorm ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
        ⋆[lsmul ℝ ℝ, μ] (K₁.indicator u₀) - K₁.indicator u₀) 1 μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top
      (by simpa [mollifierBump_rOut] using tendsto_mollifierScale)
      (memLp_one_iff_integrable.mpr hloc)
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
    (fun _ ↦ bot_le) fun n ↦ ?_
  calc eLpNorm (mollifySpace μ (mollifierScale n) (mollifierScale_pos n) u₀ - u₀) 1 (μ.restrict K)
      = eLpNorm ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
          ⋆[lsmul ℝ ℝ, μ] (K₁.indicator u₀) - K₁.indicator u₀) 1 (μ.restrict K) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        simp only [Pi.sub_apply, indicator_of_mem (hK_sub hx)]
        congr 1
        rw [← mollifySpace_eq_convolution]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        by_cases hy : y ∈ K₁
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy, zero_mul]
          have hnt : x - y ∉ tsupport
              ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) := fun hm ↦ by
            have hsub : tsupport
                ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) ⊆
                Metric.closedBall 0 (mollifierScale n) := by
              rw [tsupport, (mollifierBump _ _).support_normed_eq, mollifierBump_rOut]
              exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
            have hball := hsub hm
            rw [Metric.mem_closedBall, dist_zero_right] at hball
            have h1 : y - x ∈ Metric.closedBall (0 : E) 1 := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
              exact hball.trans (mollifierScale_le_one n)
            exact hy ⟨y - x, h1, x, hx, sub_add_cancel y x⟩
          rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
    _ ≤ eLpNorm ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
          ⋆[lsmul ℝ ℝ, μ] (K₁.indicator u₀) - K₁.indicator u₀) 1 μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma tendstoInMeasure_mollifySpace_spacetime {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} {u : ℝ × E → ℝ} (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    {K : Set E} (hK : IsCompact K) :
    TendstoInMeasure ((volume.restrict (Ioo 0 T)).prod (μ.restrict K))
      (fun n : ℕ ↦ fun p : ℝ × E ↦
        mollifySpace μ (mollifierScale n) (mollifierScale_pos n) (fun y ↦ u (p.1, y)) p.2)
      atTop u := by
  set K₁ : Set E := Metric.closedBall (0 : E) 1 + K
  have hK₁ : IsCompact K₁ := (isCompact_closedBall (0 : E) 1).add hK
  have hK_sub : K ⊆ K₁ := fun x hx ↦ ⟨0, Metric.mem_closedBall_self zero_le_one, x, hx, by simp⟩
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  have hF_meas : ∀ n : ℕ, AEMeasurable (fun t : ℝ ↦ ∫⁻ x in K,
      ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n) (fun y ↦ u (t, y)) x -
        u (t, x)‖ₑ ∂μ) (volume.restrict (Ioo 0 T)) := fun n ↦ by
    have hm := ((aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable
      (mollifierScale n) (mollifierScale_pos n)).sub hu.aestronglyMeasurable).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
    exact hm.eNorm.lintegral_prod_right'
  have hu_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      AEStronglyMeasurable (fun y ↦ u (t, y)) μ ∧ (∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu.aestronglyMeasurable.ae_eq_mk,
      Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu)] with t ht1 ht2
    exact ⟨⟨fun y ↦ hu.aestronglyMeasurable.mk u (t, y),
      hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, ht1⟩,
      ht2⟩
  have hF_le : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in K, ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n)
          (fun y ↦ u (t, y)) x - u (t, x)‖ₑ ∂μ) ≤ ENNReal.ofReal (2 * U) * μ K := fun n ↦ by
    filter_upwards [hu_slice] with t ⟨_, hle⟩
    calc ∫⁻ x in K, ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n)
            (fun y ↦ u (t, y)) x - u (t, x)‖ₑ ∂μ
        ≤ ∫⁻ _ in K, ENNReal.ofReal (2 * U) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hle] with x hx
          have hm := norm_mollifySpace_le (mollifierScale n) (mollifierScale_pos n) hU hle x
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
      _ = ENNReal.ofReal (2 * U) * μ K := by simp
  have hG_fin : ∫⁻ _ in Ioo 0 T, ENNReal.ofReal (2 * U) * μ K ∂volume ≠ ∞ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne)
      measure_Ioo_lt_top.ne
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Tendsto (fun n : ℕ ↦ ∫⁻ x in K,
        ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n) (fun y ↦ u (t, y)) x -
          u (t, x)‖ₑ ∂μ) atTop (𝓝 0) := by
    filter_upwards [hu_slice] with t ⟨hm, hle⟩
    have hloc : Integrable (K₁.indicator (fun y ↦ u (t, y))) μ :=
      (integrable_indicator_iff hK₁.measurableSet).mpr
        (((memLp_top_of_bound hm U hle).locallyIntegrable le_top).integrableOn_isCompact hK₁)
    have hconv : Tendsto (fun n : ℕ ↦
        ∫⁻ x, ‖((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
          ⋆[lsmul ℝ ℝ, μ] (K₁.indicator (fun y ↦ u (t, y)))) x -
          K₁.indicator (fun y ↦ u (t, y)) x‖ₑ ∂μ) atTop (𝓝 0) :=
      TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
        (by simpa [mollifierBump_rOut] using tendsto_mollifierScale) hloc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ bot_le) fun n ↦ ?_
    calc ∫⁻ x in K, ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n)
            (fun y ↦ u (t, y)) x - u (t, x)‖ₑ ∂μ
        = ∫⁻ x in K, ‖((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
            ⋆[lsmul ℝ ℝ, μ] (K₁.indicator (fun y ↦ u (t, y)))) x -
            K₁.indicator (fun y ↦ u (t, y)) x‖ₑ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          rw [indicator_of_mem (hK_sub hx)]
          congr 2
          rw [← mollifySpace_eq_convolution]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ K₁
          · rw [indicator_of_mem hy]
          · rw [indicator_of_notMem hy, zero_mul]
            have hnt : x - y ∉ tsupport
                ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) := fun hm ↦ by
              have hsub : tsupport
                  ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ) ⊆
                  Metric.closedBall 0 (mollifierScale n) := by
                rw [tsupport, (mollifierBump _ _).support_normed_eq, mollifierBump_rOut]
                exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
              have hball := hsub hm
              rw [Metric.mem_closedBall, dist_zero_right] at hball
              have h1 : y - x ∈ Metric.closedBall (0 : E) 1 := by
                rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
                exact hball.trans (mollifierScale_le_one n)
              exact hy ⟨y - x, h1, x, hx, sub_add_cancel y x⟩
            rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
      _ ≤ ∫⁻ x, ‖((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed μ
            ⋆[lsmul ℝ ℝ, μ] (K₁.indicator (fun y ↦ u (t, y)))) x -
            K₁.indicator (fun y ↦ u (t, y)) x‖ₑ ∂μ :=
          setLIntegral_le_lintegral K _
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ t in Ioo 0 T, (∫⁻ x in K,
      ‖mollifySpace μ (mollifierScale n) (mollifierScale_pos n) (fun y ↦ u (t, y)) x -
        u (t, x)‖ₑ ∂μ) ∂volume) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' _ hF_meas hF_le hG_fin hF_lim
  refine hlim.congr fun n ↦ ?_
  have hm := ((aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable
    (mollifierScale n) (mollifierScale_pos n)).sub hu.aestronglyMeasurable).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  exact (lintegral_prod _ hm.eNorm).symm

/-- **DiPerna–Lions Renormalization Theorem**: if $(b, Db)$ is a $W^{1, 1}_{\mathrm{loc}}$
velocity field with $b, Db \in L^1((0, T) \times K)$ for compact $K \subseteq E$ and
$(u_0, u) \in L^\infty(E) \times L^\infty((0, T) \times E)$ is a weak transport solution, then
for every $\beta \in C^1(\mathbb{R})$, $(\beta \circ u_0, \beta \circ u)$ is again a weak
transport solution. -/
theorem transport_isRenormalized_of_isWeak {μ : Measure E} [μ.IsAddHaarMeasure]
    {T : ℝ} (hT : 0 < T) {b : ℝ × E → E} {Db : ℝ × E → E →L[ℝ] E}
    (hb_meas : AEStronglyMeasurable b ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_meas : AEStronglyMeasurable Db ((volume.restrict (Ioo 0 T)).prod μ))
    (hDb_weak : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      TauCeti.HasWeakFDerivOn μ (⊤ : Opens E) (fun x ↦ b (t, x)) (fun x ↦ Db (t, x)))
    (hb_int : ∀ K : Set E, IsCompact K → IntegrableOn b (Ioo 0 T ×ˢ K) (volume.prod μ))
    (hDb_int : ∀ K : Set E, IsCompact K → IntegrableOn Db (Ioo 0 T ×ˢ K) (volume.prod μ))
    {u₀ : E → ℝ} {u : ℝ × E → ℝ}
    (hu₀ : MemLp u₀ ∞ μ) (hu : MemLp u ∞ ((volume.restrict (Ioo 0 T)).prod μ))
    (hweak : ∀ φ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
      (∫ p in Ioo 0 T ×ˢ univ, u p * (deriv (fun s ↦ (φ : ℝ × E → ℝ) (s, p.2)) p.1 +
          ⟪b p, ∇ (fun y ↦ (φ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
          LinearMap.trace ℝ E (Db p) * (φ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
        ∫ x, u₀ x * (φ : ℝ × E → ℝ) (0, x) ∂μ = 0)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) :
    MemLp (β ∘ u₀) ∞ μ ∧ MemLp (β ∘ u) ∞ ((volume.restrict (Ioo 0 T)).prod μ) ∧
      ∀ ψ : 𝓓(⟨Iio T ×ˢ univ, isOpen_Iio.prod isOpen_univ⟩, ℝ),
        IntegrableOn (fun p : ℝ × E ↦ (β ∘ u) p *
            (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p))
          (Ioo 0 T ×ˢ univ) (volume.prod μ) ∧
        Integrable (fun x : E ↦ (β ∘ u₀) x * (ψ : ℝ × E → ℝ) (0, x)) μ ∧
        (∫ p in Ioo 0 T ×ˢ univ, (β ∘ u) p *
            (deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
              ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
              LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p) ∂(volume.prod μ)) +
          ∫ x, (β ∘ u₀) x * (ψ : ℝ × E → ℝ) (0, x) ∂μ = 0 := by
  have hβu₀ : MemLp (β ∘ u₀) ∞ μ := memLp_top_comp_of_continuous' hu₀ hβ.continuous
  have hβu : MemLp (β ∘ u) ∞ ((volume.restrict (Ioo 0 T)).prod μ) :=
    memLp_top_comp_of_continuous' hu hβ.continuous
  refine ⟨hβu₀, hβu, fun ψ ↦ ⟨integrableOn_transport_integrand hb_int hDb_int hβu ψ,
    integrable_init_mul_testFunction hβu₀ ψ, ?_⟩⟩
  set K : Set E := Prod.snd '' tsupport (ψ : ℝ × E → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport.image continuous_snd
  set U := (eLpNorm u ∞ ((volume.restrict (Ioo 0 T)).prod μ)).toReal
  set U₀ := (eLpNorm u₀ ∞ μ).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hU₀ : 0 ≤ U₀ := ENNReal.toReal_nonneg
  obtain ⟨Mβ, hMβ⟩ := (isCompact_closedBall (0 : ℝ) (max U U₀)).exists_bound_of_continuousOn
    hβ.continuous.continuousOn
  obtain ⟨Mβ', hMβ'⟩ := (isCompact_closedBall (0 : ℝ) U).exists_bound_of_continuousOn
    (hβ.continuous_deriv le_rfl).continuousOn
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.contDiff.continuous
  -- Extract a common subsequence converging a.e. on (0, T) × K and on K
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
    (tendstoInMeasure_mollifySpace_spacetime hu hK).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
    ((tendstoInMeasure_mollifySpace_init hu₀ hK).comp hns₁_mono.tendsto_atTop).exists_seq_tendsto_ae
  set ns : ℕ → ℕ := ns₁ ∘ ns₂
  have hns_mono : StrictMono ns := hns₁_mono.comp hns₂_mono
  set Lψ : ℝ × E → ℝ := fun p ↦ deriv (fun s ↦ (ψ : ℝ × E → ℝ) (s, p.2)) p.1 +
    ⟪b p, ∇ (fun y ↦ (ψ : ℝ × E → ℝ) (p.1, y)) p.2⟫_ℝ +
    LinearMap.trace ℝ E (Db p) * (ψ : ℝ × E → ℝ) p
  have hLψ_int : IntegrableOn Lψ (Ioo 0 T ×ˢ K) (volume.prod μ) := by
    have h1 := integrableOn_transport_integrand hb_int hDb_int
      (memLp_top_const (1 : ℝ)) ψ
    simpa [Lψ] using h1.mono_set (prod_mono le_rfl (subset_univ K))
  have hu_slice_le : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ y ∂μ, ‖u (t, y)‖ ≤ U :=
    Measure.ae_ae_of_ae_prod (memLp_top_ae_norm_le' hu)
  have huε_le : ∀ k : ℕ, ∀ᵐ p ∂(volume.prod μ).restrict (Ioo 0 T ×ˢ K),
      ‖mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
        (fun y ↦ u (p.1, y)) p.2‖ ≤ U := fun k ↦ by
    rw [← Measure.prod_restrict]
    have hlift := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioo 0 T))
      (ν := μ.restrict K)).ae hu_slice_le
    filter_upwards [hlift] with ⟨t, x⟩ hle
    exact norm_mollifySpace_le _ _ hU hle x
  have hLHS1 : Tendsto (fun k : ℕ ↦
      ∫ p in Ioo 0 T ×ˢ univ,
        β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2) * Lψ p ∂(volume.prod μ))
      atTop (𝓝 (∫ p in Ioo 0 T ×ˢ univ, (β ∘ u) p * Lψ p ∂(volume.prod μ))) := by
    have hred : ∀ (f : ℝ × E → ℝ),
        ∫ p in Ioo 0 T ×ˢ univ, f p * Lψ p ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K, f p * Lψ p ∂(volume.prod μ) := fun f ↦ by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
      have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
      obtain ⟨h0, h0', h0''⟩ := testFunction_derivs_zero_of_notMem_tsupport ψ hnt
      dsimp only [Lψ]; rw [h0, h0', h0'']; simp
    simp_rw [hred]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ max Mβ 0 * ‖Lψ p‖) ?_
      (hLψ_int.norm.const_mul _) ?_ ?_
    · intro k
      have hm := (aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable
        (mollifierScale (ns k)) (mollifierScale_pos (ns k))).mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
      rw [Measure.prod_restrict] at hm
      exact (hβ.continuous.comp_aestronglyMeasurable hm).mul hLψ_int.aestronglyMeasurable
    · intro k
      filter_upwards [huε_le k] with p hp
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hmem : mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2 ∈ Metric.closedBall (0 : ℝ) (max U U₀) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hp.trans (le_max_left U U₀)
      exact (hMβ _ hmem).trans (le_max_left _ _)
    · rw [← Measure.prod_restrict]
      filter_upwards [hns₁_ae] with p hp
      exact ((hβ.continuous.tendsto _).comp (hp.comp hns₂_mono.tendsto_atTop)).mul_const _
  have hLHS2 : Tendsto (fun k : ℕ ↦
      ∫ x, β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k)) u₀ x) *
        (ψ : ℝ × E → ℝ) (0, x) ∂μ)
      atTop (𝓝 (∫ x, (β ∘ u₀) x * (ψ : ℝ × E → ℝ) (0, x) ∂μ)) := by
    have hred : ∀ (f : E → ℝ),
        ∫ x, f x * (ψ : ℝ × E → ℝ) (0, x) ∂μ =
        ∫ x in K, f x * (ψ : ℝ × E → ℝ) (0, x) ∂μ := fun f ↦ by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have h0 : (ψ : ℝ × E → ℝ) (0, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(0, x), h, rfl⟩
      simp [h0]
    simp_rw [hred]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max Mβ 0 * max Cψ 0) ?_
      (integrableOn_const hK.measure_lt_top.ne) ?_ ?_
    · intro k
      exact (hβ.continuous.comp (mollifySpace_contDiff _ _
        (hu₀.locallyIntegrable le_top)).continuous).aestronglyMeasurable.mul
        (ψ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul]
      have hle := norm_mollifySpace_le (mollifierScale (ns k)) (mollifierScale_pos (ns k))
        hU₀ (memLp_top_ae_norm_le' hu₀) x
      have hmem : mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k)) u₀ x ∈
          Metric.closedBall (0 : ℝ) (max U U₀) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hle.trans (le_max_right U U₀)
      exact mul_le_mul ((hMβ _ hmem).trans (le_max_left _ _))
        ((hCψ (0, x)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · filter_upwards [hns₂_ae] with x hx
      exact ((hβ.continuous.tendsto _).comp hx).mul_const _
  have hRHS : Tendsto (fun k : ℕ ↦
      -∫ p in Ioo 0 T ×ˢ univ,
        deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2) *
          friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
          (ψ : ℝ × E → ℝ) p ∂(volume.prod μ)) atTop (𝓝 0) := by
    have hcomm := (tendsto_integral_norm_friedrichsCommutator_spacetime hb_meas hDb_meas
      hDb_weak hDb_int hu hK).comp hns_mono.tendsto_atTop
    have hscaled : Tendsto (fun k : ℕ ↦ (max Mβ' 0 * max Cψ 0) *
        ∫ p in Ioo 0 T ×ˢ K,
          ‖friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2‖
          ∂(volume.prod μ)) atTop (𝓝 0) := by
      simpa using hcomm.const_mul (max Mβ' 0 * max Cψ 0)
    refine squeeze_zero_norm (fun k ↦ ?_) hscaled
    rw [norm_neg]
    have hred : ∫ p in Ioo 0 T ×ˢ univ,
          deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ u (p.1, y)) p.2) *
            friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
              (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
            (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) =
        ∫ p in Ioo 0 T ×ˢ K,
          deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ u (p.1, y)) p.2) *
            friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
              (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
            (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioo.prod MeasurableSet.univ)
        (prod_mono le_rfl (subset_univ K)) fun p ⟨hp, hpK⟩ ↦ ?_
      have hnt : p ∉ tsupport (ψ : ℝ × E → ℝ) := fun h ↦ hpK ⟨hp.1, ⟨p, h, rfl⟩⟩
      rw [image_eq_zero_of_notMem_tsupport hnt, mul_zero]
    rw [hred]
    have hRk := integrableOn_friedrichsCommutator_spacetime hb_meas hDb_meas hDb_weak hDb_int hu
      hK (mollifierScale_pos (ns k)) (mollifierScale_le_one (ns k))
    have hdom := hRk.norm.const_mul (max Mβ' 0 * max Cψ 0)
    have hint_k : IntegrableOn (fun p : ℝ × E ↦
        deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2) *
          friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
          (ψ : ℝ × E → ℝ) p) (Ioo 0 T ×ˢ K) (volume.prod μ) := by
      have hm := (aestronglyMeasurable_mollifySpace_spacetime hu.aestronglyMeasurable
        (mollifierScale (ns k)) (mollifierScale_pos (ns k))).mono_measure
        (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := K)))
      rw [Measure.prod_restrict] at hm
      refine hdom.mono'
        ((((hβ.continuous_deriv le_rfl).comp_aestronglyMeasurable hm).mul
          hRk.aestronglyMeasurable).mul ψ.contDiff.continuous.aestronglyMeasurable) ?_
      filter_upwards [huε_le k] with p hp
      rw [norm_mul, norm_mul]
      calc ‖deriv β _‖ * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ * ‖(ψ : ℝ × E → ℝ) p‖
          ≤ max Mβ' 0 * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ * max Cψ 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              ((hMβ' _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)).trans
                (le_max_left _ _)) (norm_nonneg _))
              ((hCψ p).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = max Mβ' 0 * max Cψ 0 * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ := by ring
    calc ‖∫ p in Ioo 0 T ×ˢ K,
            deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
              (fun y ↦ u (p.1, y)) p.2) *
              friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
                (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
              (ψ : ℝ × E → ℝ) p ∂(volume.prod μ)‖
        ≤ ∫ p in Ioo 0 T ×ˢ K,
            ‖deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
              (fun y ↦ u (p.1, y)) p.2) *
              friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
                (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
              (ψ : ℝ × E → ℝ) p‖ ∂(volume.prod μ) := norm_integral_le_integral_norm _
      _ ≤ ∫ p in Ioo 0 T ×ˢ K,
            (max Mβ' 0 * max Cψ 0) *
              ‖friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
                (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2‖
            ∂(volume.prod μ) := by
          refine integral_mono_ae hint_k.norm hdom ?_
          filter_upwards [huε_le k] with p hp
          rw [norm_mul, norm_mul]
          calc ‖deriv β _‖ * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ * ‖(ψ : ℝ × E → ℝ) p‖
              ≤ max Mβ' 0 * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ * max Cψ 0 :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  ((hMβ' _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)).trans
                    (le_max_left _ _)) (norm_nonneg _))
                  ((hCψ p).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
            _ = max Mβ' 0 * max Cψ 0 * ‖friedrichsCommutator _ _ _ _ _ _ p.2‖ := by ring
      _ = (max Mβ' 0 * max Cψ 0) * ∫ p in Ioo 0 T ×ˢ K,
            ‖friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
              (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2‖
            ∂(volume.prod μ) := integral_const_mul _ _
  have hEq : ∀ k : ℕ,
      (∫ p in Ioo 0 T ×ˢ univ,
        β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2) * Lψ p ∂(volume.prod μ)) +
      (∫ x, β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k)) u₀ x) *
        (ψ : ℝ × E → ℝ) (0, x) ∂μ) =
      -∫ p in Ioo 0 T ×ˢ univ,
        deriv β (mollifySpace μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
          (fun y ↦ u (p.1, y)) p.2) *
          friedrichsCommutator μ (mollifierScale (ns k)) (mollifierScale_pos (ns k))
            (fun y ↦ b (p.1, y)) (fun y ↦ Db (p.1, y)) (fun y ↦ u (p.1, y)) p.2 *
          (ψ : ℝ × E → ℝ) p ∂(volume.prod μ) := fun k ↦
    mollified_renormalized_pde_identity hT hb_meas hDb_meas hDb_weak hb_int hDb_int hu₀ hu hweak
      (mollifierScale_pos (ns k)) (mollifierScale_le_one (ns k)) hβ ψ
  exact tendsto_nhds_unique ((hLHS1.add hLHS2).congr hEq) hRHS

end Renormalization

end MeasureTheory
