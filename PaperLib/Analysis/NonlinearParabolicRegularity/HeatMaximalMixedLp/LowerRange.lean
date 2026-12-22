module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.Currying

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Lower-Range Mixed-Norm `L^m_t L^r_x` Regularity (`1 < m ≤ r < ∞`)

Verifies the off-support operator-valued kernel representation of the heat resolvent spatial
Hessian operator on `L^r(Fin 1 → ℝ; L^r(ℝ^N))` via truncated space-time convolutions and Bochner
Fubini, and combines it with `eLpNorm_le_of_hormander_lp` and `exists_hormander_hessTimeKernelOp`
to prove the uniform-in-`λ` mixed-norm estimate `exists_mixedLp_hessOp_le_of_le`
(`1 < m ≤ r < ∞`).

## Main declarations

* `PDE.exists_mixedLp_hessOp_le_of_le`: uniform-in-`λ` mixed-norm `L^r_x L^m_t` bound for
  the heat resolvent spatial Hessian operator in the lower range `1 < m ≤ r < ∞`.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE Real TopologicalSpace
open scoped Convolution ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

section LowerRange

/-- Truncated space-time convolution agrees a.e. with `S f` on `ℝ^N × {t | rad + δ < |t - y₀|}`
for any `f ∈ L^2 ∩ L^r` supported in `ℝ^N × [y₀ - rad, y₀ + rad]`. -/
private lemma hessOp_eq_truncConv_off_band_of_memLp_two {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    {S : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ))}
    (hS_eq : ∀ {f : Euc N × ℝ → ℝ}
      (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
      (hfr : MemLp f r volume),
      (fun z : ST N => ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hf2.toLp _))
    {f : Euc N × ℝ → ℝ}
    (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
    (hfr : MemLp f r volume) {y₀ rad δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ᵐ z : Euc N × ℝ, |z.2 - y₀| > rad → f z = 0) :
    ∀ᵐ z : Euc N × ℝ, rad + δ < |z.2 - y₀| →
      S (hfr.toLp f) z =
        convolutionLp (F := ℝ) (p := r) hrt
          (heatResolventHessKernelTrunc lam (δ / 2) v w) volume (hfr.toLp f) z := by
  have hmp_of := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
  have hmp_to := WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)
  have hε : 0 < δ / 2 := half_pos hδ
  have hk_ε : Integrable (heatResolventHessKernelTrunc (E := Euc N) lam (δ / 2) v w) volume :=
    integrable_heatResolventHessKernelTrunc hlam hε v w
  let fC : ST N → ℂ := fun z => (f (WithLp.ofLp z) : ℂ)
  let Fn : ℕ → Lp ℂ 2 (volume : Measure (ST N)) := fun n =>
    convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      (fun q : ST N => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q))
      (volume : Measure (ST N)) (hf2.toLp fC)
  have hL2_lim : Tendsto Fn atTop (𝓝 (heatResolventHessOpL2 hlam v w (hf2.toLp fC))) :=
    tendsto_convolutionLp_heatResolventHessKernelTrunc hlam v w (hf2.toLp fC)
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  have hFn_conv : ∀ n : ℕ, (Fn n : ST N → ℂ) =ᵐ[volume]
      (fun q : ST N => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fC := by
    intro n
    have hk_n : Integrable (fun q : ST N =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q)) volume :=
      hmp_of.integrable_comp_of_integrable
        (integrable_heatResolventHessKernelTrunc hlam (by positivity) v w)
    exact convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top hk_n hf2
  have hconv_r : (convolutionLp (F := ℝ) (p := r) hrt
      (heatResolventHessKernelTrunc lam (δ / 2) v w) volume (hfr.toLp f) : Euc N × ℝ → ℝ) =ᵐ[volume]
      heatResolventHessKernelTrunc lam (δ / 2) v w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f :=
    convolutionLp_ae_eq_convolution hrt hk_ε hfr
  have h0_base : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h0 : Tendsto (fun k : ℕ => ((ns k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    h0_base.comp hns_mono.tendsto_atTop
  have hev : ∀ᶠ k : ℕ in atTop, ((ns k : ℝ) + 1)⁻¹ < δ := h0.eventually (Iio_mem_nhds hδ)
  have hST : ∀ᵐ z : ST N, rad + δ < |(WithLp.ofLp z).2 - y₀| →
      ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ) =
        (((convolutionLp (F := ℝ) (p := r) hrt
          (heatResolventHessKernelTrunc lam (δ / 2) v w) volume (hfr.toLp f)
            (WithLp.ofLp z) : ℝ) : ℂ)) := by
    filter_upwards [hS_eq hf2 hfr, hns_ae, ae_all_iff.2 fun k => hFn_conv (ns k),
      hmp_of.quasiMeasurePreserving.ae_eq_comp hconv_r] with z hS hlim hFn hcr hband
    have hcr' : convolutionLp (F := ℝ) (p := r) hrt
        (heatResolventHessKernelTrunc lam (δ / 2) v w) volume (hfr.toLp f) (WithLp.ofLp z) =
        (heatResolventHessKernelTrunc lam (δ / 2) v w
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (WithLp.ofLp z) := hcr
    rw [hS, hcr']
    have hconst : ∀ᶠ k : ℕ in atTop,
        Fn (ns k) z = (((heatResolventHessKernelTrunc lam (δ / 2) v w
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) (WithLp.ofLp z) : ℝ) : ℂ) := by
      filter_upwards [hev] with k hk
      rw [hFn k, convolution_def, convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, fC, Complex.real_smul]
      have hsupp_shift : ∀ᵐ q : ST N,
          |((WithLp.ofLp z).2 - (WithLp.ofLp q).2) - y₀| > rad →
            f (WithLp.ofLp z - WithLp.ofLp q) = 0 := by
        have hmp_sub := (Measure.measurePreserving_sub_left (volume : Measure (Euc N × ℝ))
          (WithLp.ofLp z)).comp hmp_of
        filter_upwards [hmp_sub.quasiMeasurePreserving.ae hsupp] with q hq
        exact hq
      have hagree : (fun q : ST N =>
          ((heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) : ℝ) : ℂ) *
            (f (WithLp.ofLp (z - q)) : ℂ)) =ᵐ[volume]
          fun q : ST N =>
            ((heatResolventHessKernelTrunc lam (δ / 2) v w (WithLp.ofLp q) *
              f (WithLp.ofLp z - WithLp.ofLp q) : ℝ) : ℂ) := by
        filter_upwards [hsupp_shift] with q hq
        by_cases hband_q : |((WithLp.ofLp z).2 - (WithLp.ofLp q).2) - y₀| > rad
        · rw [show WithLp.ofLp (z - q) = WithLp.ofLp z - WithLp.ofLp q from rfl, hq hband_q]
          simp
        · push Not at hband_q
          have hq2_abs : δ < |(WithLp.ofLp q).2| := by
            have htri := abs_sub_le ((WithLp.ofLp z).2 - y₀)
              (((WithLp.ofLp z).2 - (WithLp.ofLp q).2) - y₀) 0
            have hsub_eq : ((WithLp.ofLp z).2 - y₀) -
                (((WithLp.ofLp z).2 - (WithLp.ofLp q).2) - y₀) = (WithLp.ofLp q).2 := by ring
            rw [hsub_eq, sub_zero, sub_zero] at htri
            linarith
          have hker_eq :
              heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) =
                heatResolventHessKernelTrunc lam (δ / 2) v w (WithLp.ofLp q) := by
            set p : Euc N × ℝ := WithLp.ofLp q
            rcases lt_abs.1 hq2_abs with hpos | hneg
            · have h1 : ((ns k : ℝ) + 1)⁻¹ < p.2 := hk.trans hpos
              have h2 : δ / 2 < p.2 := by linarith
              simp only [heatResolventHessKernelTrunc_apply, h1, h2, ↓reduceIte]
            · have h1 : ¬ (((ns k : ℝ) + 1)⁻¹ < p.2) := by
                have : (0 : ℝ) < ((ns k : ℝ) + 1)⁻¹ := by positivity
                linarith
              have h2 : ¬ (δ / 2 < p.2) := by linarith
              simp only [heatResolventHessKernelTrunc_apply, h1, h2, ↓reduceIte]
          rw [show WithLp.ofLp (z - q) = WithLp.ofLp z - WithLp.ofLp q from rfl, hker_eq,
            Complex.ofReal_mul]
      rw [integral_congr_ae hagree, integral_complex_ofReal]
      congr 1
      exact hmp_of.integral_comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).toHomeomorph.measurableEmbedding
        (fun q : Euc N × ℝ =>
          heatResolventHessKernelTrunc lam (δ / 2) v w q * f (WithLp.ofLp z - q))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun k hk => hk.symm))
  filter_upwards [hmp_to.quasiMeasurePreserving.ae hST] with z hz hband
  exact Complex.ofReal_injective (hz hband)

/-- Truncated space-time convolution agrees a.e. with `S f` on `ℝ^N × {t | rad + δ < |t - y₀|}`
for ANY `f ∈ L^r(ℝ^N × ℝ)` supported in `ℝ^N × [y₀ - rad, y₀ + rad]`. -/
private lemma hessOp_eq_truncConv_off_band {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    {S : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ))}
    (hS_eq : ∀ {f : Euc N × ℝ → ℝ}
      (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
      (hfr : MemLp f r volume),
      (fun z : ST N => ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hf2.toLp _))
    (f : Lp ℝ r (volume : Measure (Euc N × ℝ))) {y₀ rad δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ᵐ z : Euc N × ℝ, |z.2 - y₀| > rad → f z = 0) :
    ∀ᵐ z : Euc N × ℝ, rad + δ < |z.2 - y₀| →
      S f z = convolutionLp (F := ℝ) (p := r) hrt
        (heatResolventHessKernelTrunc lam (δ / 2) v w) volume f z := by
  set Tε : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
    convolutionLp (F := ℝ) (p := r) hrt (heatResolventHessKernelTrunc lam (δ / 2) v w) volume
  let fk : ℕ → Euc N × ℝ → ℝ := fun k z =>
    if ‖z.1‖ ≤ k ∧ |z.2| ≤ k ∧ |(f : Euc N × ℝ → ℝ) z| ≤ k then f z else 0
  have hfk_meas : ∀ k, AEStronglyMeasurable (fk k) (volume : Measure (Euc N × ℝ)) := fun k => by
    have hset1 : MeasurableSet {z : Euc N × ℝ | ‖z.1‖ ≤ (k : ℝ)} :=
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
    have hset2 : MeasurableSet {z : Euc N × ℝ | |z.2| ≤ (k : ℝ)} :=
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
    have hset3 : MeasurableSet {z : Euc N × ℝ | |(f : Euc N × ℝ → ℝ) z| ≤ (k : ℝ)} :=
      measurableSet_le (Lp.stronglyMeasurable f).norm.measurable measurable_const
    have hset : MeasurableSet {z : Euc N × ℝ |
        ‖z.1‖ ≤ (k : ℝ) ∧ |z.2| ≤ (k : ℝ) ∧ |(f : Euc N × ℝ → ℝ) z| ≤ (k : ℝ)} :=
      hset1.inter (hset2.inter hset3)
    exact ((Lp.stronglyMeasurable f).ite hset stronglyMeasurable_const).aestronglyMeasurable
  have hfk_le : ∀ k z, ‖fk k z‖ ≤ ‖(f : Euc N × ℝ → ℝ) z‖ := fun k z => by
    dsimp only [fk]; split_ifs <;> simp
  have hfk_memr : ∀ k, MemLp (fk k) r (volume : Measure (Euc N × ℝ)) := fun k =>
    (Lp.memLp f).norm.mono' (hfk_meas k) (ae_of_all _ (hfk_le k))
  have hfk_mem2 : ∀ k, MemLp (fun z : ST N => (fk k (WithLp.ofLp z) : ℂ)) 2
      (volume : Measure (ST N)) := fun k => by
    have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
    let K : Set (Euc N × ℝ) := closedBall (0 : Euc N) k ×ˢ Icc (-(k : ℝ)) k
    have hK_fin : (volume : Measure (Euc N × ℝ)) K < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_closedBall_lt_top (by simp [Real.volume_Icc])
    have hfk_r2 : MemLp (fk k) 2 (volume : Measure (Euc N × ℝ)) := by
      have htop : MemLp (fk k) ⊤ (volume : Measure (Euc N × ℝ)) :=
        memLp_top_of_bound (hfk_meas k) k (ae_of_all _ fun z => by
          dsimp only [fk]; split_ifs with h
          · exact h.2.2
          · simp)
      refine htop.mono_exponent_of_measure_support_ne_top (s := K) (fun z hz => ?_) hK_fin.ne le_top
      dsimp only [fk]
      split_ifs with h
      · exfalso; apply hz
        refine ⟨by simpa [mem_closedBall_zero_iff] using h.1, abs_le.1 h.2.1⟩
      · rfl
    exact Complex.ofRealCLM.comp_memLp' (hfk_r2.comp_measurePreserving hmp)
  have hfk_supp : ∀ k, ∀ᵐ z : Euc N × ℝ, |z.2 - y₀| > rad → fk k z = 0 := fun k =>
    hsupp.mono fun z hz hband => by dsimp only [fk]; split_ifs <;> simp [hz hband]
  have hfk_tend_ae : ∀ z : Euc N × ℝ, Tendsto (fun k : ℕ => fk k z) atTop (𝓝 (f z)) := fun z => by
    obtain ⟨K, hK⟩ := exists_nat_gt (max (max ‖z.1‖ |z.2|) |f z|)
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
    have h1 : ‖z.1‖ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans
      (hK.le.trans (Nat.cast_le.2 hk))
    have h2 : |z.2| ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans
      (hK.le.trans (Nat.cast_le.2 hk))
    have h3 : |f z| ≤ k := (le_max_right _ _).trans (hK.le.trans (Nat.cast_le.2 hk))
    simp [fk, h1, h2, h3]
  have hfk_tend_Lp : Tendsto (fun k : ℕ => (hfk_memr k).toLp (fk k)) atTop (𝓝 f) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have h1 := tendsto_eLpNorm_sub_of_ae_tendsto (q := r) (C := (2 : ℝ≥0)) hrt
      (Eventually.of_forall hfk_meas) (Lp.memLp f)
      (Eventually.of_forall fun k => ae_of_all _ fun z => by
        calc ‖fk k z - (f : Euc N × ℝ → ℝ) z‖ₑ
            ≤ ‖fk k z‖ₑ + ‖(f : Euc N × ℝ → ℝ) z‖ₑ := eNorm_sub_le
          _ ≤ ‖(f : Euc N × ℝ → ℝ) z‖ₑ + ‖(f : Euc N × ℝ → ℝ) z‖ₑ :=
              add_le_add_left (eNorm_le_iff_norm_le.2 (hfk_le k z)) _
          _ = (2 : ℝ≥0) * ‖(f : Euc N × ℝ → ℝ) z‖ₑ := by rw [← two_mul]; rfl)
      (ae_of_all _ hfk_tend_ae)
    refine h1.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [(hfk_memr k).coeFn_toLp] with z hz
    simp [hz]
  have hdiff_tend : Tendsto (fun k : ℕ =>
      S ((hfk_memr k).toLp (fk k)) - Tε ((hfk_memr k).toLp (fk k)))
      atTop (𝓝 (S f - Tε f)) :=
    ((S.continuous.tendsto f).comp hfk_tend_Lp).sub ((Tε.continuous.tendsto f).comp hfk_tend_Lp)
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hdiff_tend).exists_seq_tendsto_ae
  have hzero_k : ∀ k : ℕ, ∀ᵐ z : Euc N × ℝ, rad + δ < |z.2 - y₀| →
      (S ((hfk_memr k).toLp (fk k)) - Tε ((hfk_memr k).toLp (fk k))) z = 0 := fun k => by
    filter_upwards [Lp.coeFn_sub (S ((hfk_memr k).toLp (fk k))) (Tε ((hfk_memr k).toLp (fk k))),
      hessOp_eq_truncConv_off_band_of_memLp_two hlam hrt v w hS_eq (hfk_mem2 k) (hfk_memr k)
        hδ (hfk_supp k)] with z hsub heq hband
    rw [hsub, Pi.sub_apply, heq hband, sub_self]
  filter_upwards [hns_ae, ae_all_iff.2 fun k => hzero_k (ns k), Lp.coeFn_sub (S f) (Tε f)]
    with z hlim hzk hsub hband
  have h0 : (S f - Tε f) z = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (hzk k hband).symm)
  rw [hsub, Pi.sub_apply] at h0
  exact sub_eq_zero.1 h0

/-- Slice evaluation helper for `uncurryFinOneEquiv_symm_truncConv_eq_integral`. -/
private lemma uncurryFinOneEquiv_symm_truncConv_slice {N : ℕ} {lam ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ))) (τ : ℝ) :
    ∫ y' : Euc N, heatResolventHessKernelTrunc lam ε v w (y', τ) •
      (uncurryFinOneEquiv N r hrt).symm
        ((volume : Measure (Euc N × ℝ)).translateLp r (-(y', τ))
          (uncurryFinOneEquiv N r hrt b)) =
      ((if ε < τ then hessTimeKernelOp lam v w hrt τ else 0).compLpL r
        (volume : Measure (Fin 1 → ℝ)))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b) := by
  by_cases hτ : ε < τ
  · have hτ0 : 0 < τ := hε.trans hτ
    have hslice_eq : (fun y' : Euc N => heatResolventHessKernelTrunc lam ε v w (y', τ) •
          (uncurryFinOneEquiv N r hrt).symm
            ((volume : Measure (Euc N × ℝ)).translateLp r (-(y', τ))
              (uncurryFinOneEquiv N r hrt b))) =
        fun y' : Euc N => hessSliceKernel lam v w τ y' •
          ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ))
            ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) := by
      funext y'
      have hk_eq : heatResolventHessKernelTrunc lam ε v w (y', τ) =
          hessSliceKernel lam v w τ y' := by
        simp [hessSliceKernel_apply, heatResolventHessKernelTrunc_apply,
          heatResolventHessKernel_apply, hτ, hτ0]
      have htr_tau := uncurryFinOneEquiv_symm_translateLp hrt (y', τ) b
      exact congrArg₂ (· • ·) hk_eq htr_tau
    let tr_b := (volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b
    have h1 := compLpL_convolutionLp_eq_integral hrt
      (integrable_hessSliceKernel (lam := lam) v w τ) tr_b
    have hif : (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0) =
        convolutionLp (F := ℝ) (p := r) hrt (hessSliceKernel lam v w τ) volume :=
      (ite_eq_left hτ).trans (hessTimeKernelOp_eq lam v w hrt τ)
    let F_lhs : Euc N → Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) :=
      fun y' => heatResolventHessKernelTrunc lam ε v w (y', τ) •
        (uncurryFinOneEquiv N r hrt).symm
          ((volume : Measure (Euc N × ℝ)).translateLp r (-(y', τ))
            (uncurryFinOneEquiv N r hrt b))
    let F_rhs : Euc N → Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) :=
      fun y' => hessSliceKernel lam v w τ y' •
        ((spatialTranslateCLM r (-y')).compLpL r (volume : Measure (Fin 1 → ℝ)) tr_b)
    have hLHS : ∫ y' : Euc N, F_lhs y' = ∫ y' : Euc N, F_rhs y' :=
      integral_congr_ae (ae_of_all _ fun y' => congrFun hslice_eq y')
    have hRHS : (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0).compLpL r
        (volume : Measure (Fin 1 → ℝ)) tr_b =
        (convolutionLp (F := ℝ) (p := r) hrt (hessSliceKernel lam v w τ) volume).compLpL r
          (volume : Measure (Fin 1 → ℝ)) tr_b :=
      congrFun (congrArg (fun (T : Lp ℝ r (volume : Measure (Euc N)) →L[ℝ]
        Lp ℝ r (volume : Measure (Euc N))) =>
          (T.compLpL r (volume : Measure (Fin 1 → ℝ)) :
            Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) →
              Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))) hif) tr_b
    exact hLHS.trans (h1.symm.trans hRHS.symm)
  · have hk0 : (fun y' : Euc N => heatResolventHessKernelTrunc lam ε v w (y', τ) •
        (uncurryFinOneEquiv N r hrt).symm
          ((volume : Measure (Euc N × ℝ)).translateLp r (-(y', τ))
            (uncurryFinOneEquiv N r hrt b))) =
        fun _ : Euc N => (0 : Lp (Lp ℝ r (volume : Measure (Euc N))) r
          (volume : Measure (Fin 1 → ℝ))) := by
      funext y'
      have hz : heatResolventHessKernelTrunc lam ε v w (y', τ) = 0 := by
        simp [heatResolventHessKernelTrunc_apply, hτ]
      rw [hz, zero_smul]
    have hLHS : ∫ y' : Euc N, heatResolventHessKernelTrunc lam ε v w (y', τ) •
          (uncurryFinOneEquiv N r hrt).symm
            ((volume : Measure (Euc N × ℝ)).translateLp r (-(y', τ))
              (uncurryFinOneEquiv N r hrt b)) = 0 :=
      (congrArg (integral (volume : Measure (Euc N))) hk0).trans
        (integral_zero (Euc N) _)
    have hif : (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0) = 0 := ite_eq_right hτ
    let tr_b := (volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b
    have hcomp0 : (0 : Lp ℝ r (volume : Measure (Euc N)) →L[ℝ]
        Lp ℝ r (volume : Measure (Euc N))).compLpL r (volume : Measure (Fin 1 → ℝ)) tr_b = 0 := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (0 : Lp ℝ r (volume : Measure (Euc N)) →L[ℝ]
          Lp ℝ r (volume : Measure (Euc N))) tr_b,
        Lp.coeFn_zero (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ))]
        with t ht1 ht2
      rw [ht1, ht2]; rfl
    have hRHS : (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0).compLpL r
        (volume : Measure (Fin 1 → ℝ)) tr_b = 0 := by
      have hc := congrFun (congrArg (fun (T : Lp ℝ r (volume : Measure (Euc N)) →L[ℝ]
        Lp ℝ r (volume : Measure (Euc N))) =>
          (T.compLpL r (volume : Measure (Fin 1 → ℝ)) :
            Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) →
              Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))) hif) tr_b
      exact hc.trans hcomp0
    exact hLHS.trans hRHS.symm

/-- Bochner-integral factorization of the conjugated truncated convolution operator
`E.symm (convolutionLp (heatResolventHessKernelTrunc lam ε v w) (E b))` over time `τ : ℝ`. -/
private lemma uncurryFinOneEquiv_symm_truncConv_eq_integral {N : ℕ} {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ))) :
    (uncurryFinOneEquiv N r hrt).symm
        (convolutionLp (F := ℝ) (p := r) hrt
          (heatResolventHessKernelTrunc lam ε v w) volume (uncurryFinOneEquiv N r hrt b)) =
      ∫ τ : ℝ,
        ((if ε < τ then hessTimeKernelOp lam v w hrt τ else 0).compLpL r
          (volume : Measure (Fin 1 → ℝ)))
          ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b) := by
  let E := uncurryFinOneEquiv N r hrt
  let f : Lp ℝ r (volume : Measure (Euc N × ℝ)) := E b
  let kε : Euc N × ℝ → ℝ := heatResolventHessKernelTrunc lam ε v w
  have hkε : Integrable kε (volume : Measure (Euc N × ℝ)) :=
    integrable_heatResolventHessKernelTrunc hlam hε v w
  have hint_q : Integrable (fun q : Euc N × ℝ =>
      kε q • (volume : Measure (Euc N × ℝ)).translateLp r (-q) f) volume :=
    integrable_smul_translateLp hrt hkε f
  let EsL : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ]
      Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) :=
    E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Gq : Euc N × ℝ → Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) :=
    fun q => kε q • EsL ((volume : Measure (Euc N × ℝ)).translateLp r (-q) f)
  have hcomm : EsL (∫ q : Euc N × ℝ,
        kε q • (volume : Measure (Euc N × ℝ)).translateLp r (-q) f) =
      ∫ q : Euc N × ℝ, Gq q := by
    rw [← EsL.integral_comp_comm hint_q]
    exact integral_congr_ae (ae_of_all _ fun q => map_smul EsL (kε q) _)
  have hint_Gq_vol : Integrable Gq (volume : Measure (Euc N × ℝ)) :=
    (EsL.integrable_comp hint_q).congr (ae_of_all _ fun q => map_smul EsL (kε q) _)
  have hconv : E.symm (convolutionLp (F := ℝ) (p := r) hrt kε volume f) =
      EsL (∫ q : Euc N × ℝ, kε q • (volume : Measure (Euc N × ℝ)).translateLp r (-q) f) :=
    congrArg EsL (convolutionLp_apply hrt hkε f)
  have hprod_eq : ∫ q : Euc N × ℝ, Gq q = ∫ τ : ℝ, ∫ y' : Euc N, Gq (y', τ) := by
    have hv : (volume : Measure (Euc N × ℝ)) = (volume : Measure (Euc N)).prod volume :=
      Measure.volume_eq_prod (Euc N) ℝ
    have hmp : MeasurePreserving id (volume : Measure (Euc N × ℝ))
        ((volume : Measure (Euc N)).prod volume) :=
      ⟨measurable_id, by rw [Measure.map_id, hv]⟩
    have hint_Gq_prod : Integrable Gq ((volume : Measure (Euc N)).prod volume) :=
      (hmp.integrable_comp_emb MeasurableEmbedding.id).2 hint_Gq_vol
    have h1 := integral_prod_symm Gq hint_Gq_prod
    have h2 : ∫ q : Euc N × ℝ, Gq q =
        ∫ q : Euc N × ℝ, Gq q ∂((volume : Measure (Euc N)).prod volume) :=
      congrArg (fun μ => ∫ q : Euc N × ℝ, Gq q ∂μ) hv
    exact h2.trans h1
  exact hconv.trans (hcomm.trans (hprod_eq.trans
    (integral_congr_ae (ae_of_all _ fun τ =>
      uncurryFinOneEquiv_symm_truncConv_slice hε hrt v w b τ))))

/-- Integrability of `(t, τ) ↦ Kε τ (b (t - (fun _ => τ)))` on `B × ℝ` for any finite-measure
`B ⊆ Fin 1 → ℝ`. -/
private lemma truncConv_fubini_integrable {N : ℕ} {lam ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂ : ∀ τ : ℝ, ε < τ →
      ‖if ε < τ then hessTimeKernelOp lam v w hrt τ else 0‖ ≤
        C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ))
    (hKε_sm : StronglyMeasurable fun τ : ℝ =>
      if ε < τ then hessTimeKernelOp lam v w hrt τ else 0)
    (hKε_int_norm : Integrable (fun τ : ℝ =>
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) volume)
    (B : Set (Fin 1 → ℝ)) (hB : volume B < ⊤) :
    Integrable (Function.uncurry fun (t : Fin 1 → ℝ) (τ : ℝ) =>
      (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0) (b (t - fun _ : Fin 1 => τ)))
      ((volume.restrict B).prod (volume : Measure ℝ)) := by
  let Kε : ℝ → Lp ℝ r (volume : Measure (Euc N)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N)) :=
    fun τ => if ε < τ then hessTimeKernelOp lam v w hrt τ else 0
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
  let R_B := Set.LpToL1RestrictCLM (𝕜 := ℝ)
    (F := Lp ℝ r (volume : Measure (Euc N))) (p := r)
    (μ := (volume : Measure (Fin 1 → ℝ))) B hB
  have hmeas_b : AEStronglyMeasurable
      (fun p : (Fin 1 → ℝ) × ℝ => (b : (Fin 1 → ℝ) → Lp ℝ r (volume : Measure (Euc N)))
        (p.1 - fun _ : Fin 1 => p.2))
      ((volume.restrict B).prod (volume : Measure ℝ)) := by
    have hmf : Measurable (fun p : (Fin 1 → ℝ) × ℝ => (p.1 - fun _ : Fin 1 => p.2, p.2)) :=
      (measurable_fst.sub (Measurable.of_eval fun _ => measurable_snd)).prodMk measurable_snd
    have hmp_sub : MeasurePreserving (fun p : (Fin 1 → ℝ) × ℝ =>
        (p.1 - fun _ : Fin 1 => p.2, p.2))
        ((volume : Measure (Fin 1 → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure (Fin 1 → ℝ)).prod (volume : Measure ℝ)) := by
      refine ⟨hmf, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
      rw [Measure.map_apply hmf (hs.prod ht), Measure.prod_apply_symm (hmf (hs.prod ht))]
      have hsec : ∀ y : ℝ,
          volume ((fun x : Fin 1 → ℝ => (x, y)) ⁻¹'
            ((fun p : (Fin 1 → ℝ) × ℝ => (p.1 - fun _ : Fin 1 => p.2, p.2)) ⁻¹' (s ×ˢ t))) =
            t.indicator (fun _ => volume s) y := fun y => by
        by_cases hy : y ∈ t
        · have hpre : ((fun x : Fin 1 → ℝ => (x, y)) ⁻¹'
              ((fun p : (Fin 1 → ℝ) × ℝ => (p.1 - fun _ : Fin 1 => p.2, p.2)) ⁻¹' (s ×ˢ t))) =
              (fun x : Fin 1 → ℝ => x - fun _ : Fin 1 => y) ⁻¹' s := by
            ext x; simp [hy]
          rw [hpre, Set.indicator_of_mem hy]
          exact (measurePreserving_sub_right volume (fun _ : Fin 1 => y)).measure_preimage
            hs.nullMeasurableSet
        · have hempty : ((fun x : Fin 1 → ℝ => (x, y)) ⁻¹'
              ((fun p : (Fin 1 → ℝ) × ℝ => (p.1 - fun _ : Fin 1 => p.2, p.2)) ⁻¹'
                (s ×ˢ t))) = ∅ := by
            ext x; simp [hy]
          rw [hempty, measure_empty, Set.indicator_of_notMem hy]
      rw [lintegral_congr hsec, lintegral_indicator_const ht, mul_comm]
    exact ((Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hmp_sub.quasiMeasurePreserving)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : Fin 1 → ℝ) (τ : ℝ) =>
      Kε τ (b (t - fun _ : Fin 1 => τ)))
      ((volume.restrict B).prod (volume : Measure ℝ)) :=
    (ContinuousLinearMap.apply ℝ (Lp ℝ r (volume : Measure (Euc N)))).aestronglyMeasurable_comp₂
      hmeas_b (hKε_sm.comp_measurable measurable_snd).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun τ => ?_, ?_⟩
  · exact (Kε τ).integrable_comp
      ((((Lp.memLp b).comp_measurePreserving
        (measurePreserving_sub_right volume (fun _ : Fin 1 => τ))).restrict B).integrable
        Fact.out)
  · have hbd : ∀ τ : ℝ, ∫ t in B, ‖b (t - fun _ : Fin 1 => τ)‖ ≤ ‖R_B‖ * ‖b‖ := fun τ => by
      let tr_b := (volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b
      have h1 : ∫ t in B, ‖b (t - fun _ : Fin 1 => τ)‖ = ‖R_B tr_b‖ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) B hB tr_b,
          ae_restrict_of_ae (Measure.coeFn_translateLp (-(fun _ : Fin 1 => τ)) b)]
          with t ht1 ht2
        rw [ht1, ht2, Function.comp_apply, sub_eq_add_neg]
      have h2 : ‖R_B tr_b‖ ≤ ‖R_B‖ * ‖tr_b‖ := R_B.le_opNorm tr_b
      have h3 : ‖tr_b‖ = ‖b‖ := LinearIsometryEquiv.norm_map _ b
      exact h1.le.trans (h2.trans_eq (by rw [h3]))
    have hKε_norm : ∀ τ : ℝ, ‖Kε τ‖ ≤
        (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ := fun τ => by
      by_cases hτ : ε < τ
      · rw [Set.indicator_of_mem hτ]; exact hC₂ τ hτ
      · rw [Set.indicator_of_notMem hτ]; simp [Kε, hτ]
    refine (hKε_int_norm.mul_const (‖R_B‖ * ‖b‖)).mono'
      hmeas.prod_swap.norm.integral_prod_right' (ae_of_all _ fun τ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ t in B, ‖Kε τ (b (t - fun _ : Fin 1 => τ))‖
        ≤ ∫ t in B, ‖Kε τ‖ * ‖b (t - fun _ : Fin 1 => τ)‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (((((Lp.memLp b).comp_measurePreserving
              (measurePreserving_sub_right volume (fun _ : Fin 1 => τ))).restrict B).integrable
              Fact.out).norm.const_mul _)
            (ae_of_all _ fun t => (Kε τ).le_opNorm _)
      _ = ‖Kε τ‖ * ∫ t in B, ‖b (t - fun _ : Fin 1 => τ)‖ := integral_const_mul _ _
      _ ≤ ((Ioi ε).indicator
            (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) * (‖R_B‖ * ‖b‖) :=
          mul_le_mul (hKε_norm τ) (hbd τ) (integral_nonneg fun _ => norm_nonneg _)
            (Set.indicator_nonneg (fun _ _ => by positivity) _)

private lemma compLpL_add_left_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (A₁ A₂ : X →L[ℝ] X) (g : Lp X r μ) :
    (A₁ + A₂).compLpL r μ g = A₁.compLpL r μ g + A₂.compLpL r μ g := by
  have h1 := ContinuousLinearMap.coeFn_compLpL (A₁ + A₂) g
  have h2 := Lp.coeFn_add (A₁.compLpL r μ g) (A₂.compLpL r μ g)
  have h3 := ContinuousLinearMap.coeFn_compLpL A₁ g
  have h4 := ContinuousLinearMap.coeFn_compLpL A₂ g
  apply Lp.ext
  filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, Pi.add_apply, ht3, ht4]; rfl

private lemma compLpL_smul_left_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (c : ℝ) (A : X →L[ℝ] X) (g : Lp X r μ) :
    (c • A).compLpL r μ g = c • A.compLpL r μ g := by
  have h1 := ContinuousLinearMap.coeFn_compLpL (c • A) g
  have h2 := Lp.coeFn_smul c (A.compLpL r μ g)
  have h3 := ContinuousLinearMap.coeFn_compLpL A g
  apply Lp.ext
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  rw [ht1, ht2, Pi.smul_apply, ht3]; rfl

private def compLpLBilinear (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (X →L[ℝ] X) →L[ℝ] Lp X r μ →L[ℝ] Lp X r μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : X →L[ℝ] X) (g : Lp X r μ) => A.compLpL r μ g)
      (compLpL_add_left_aux (μ := μ) (r := r))
      (compLpL_smul_left_aux (μ := μ) (r := r))
      (fun A g₁ g₂ => map_add (A.compLpL r μ) g₁ g₂)
      (fun c A g => map_smul (A.compLpL r μ) c g))
    1 (fun A g => by rw [one_mul]; exact ContinuousLinearMap.norm_compLp_le A g)

/-- Helper: Bochner integrability of the `L^r(Fin 1 → ℝ; L^r(ℝ^N))`-valued time-kernel
integrand `τ ↦ (Kε τ).compLpL (translateLp (-τ) b)`. -/
private lemma truncConv_bochner_integrable {N : ℕ} {lam ε : ℝ}
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    {C₂ : ℝ} (hC₂ : ∀ τ : ℝ, ε < τ →
      ‖if ε < τ then hessTimeKernelOp lam v w hrt τ else 0‖ ≤
        C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ))
    (hKε_sm : StronglyMeasurable fun τ : ℝ =>
      if ε < τ then hessTimeKernelOp lam v w hrt τ else 0)
    (hKε_int_norm : Integrable (fun τ : ℝ =>
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) volume) :
    Integrable (fun τ : ℝ =>
      ((if ε < τ then hessTimeKernelOp lam v w hrt τ else 0).compLpL r
        (volume : Measure (Fin 1 → ℝ)))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) volume := by
  let Kε : ℝ → Lp ℝ r (volume : Measure (Euc N)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N)) :=
    fun τ => if ε < τ then hessTimeKernelOp lam v w hrt τ else 0
  let B := compLpLBilinear (Lp ℝ r (volume : Measure (Euc N))) (volume : Measure (Fin 1 → ℝ)) r
  have htr_cont : Continuous (fun τ : ℝ =>
      (volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b) :=
    (Measure.continuous_translateLp hrt b).comp (continuous_pi fun _ => continuous_neg)
  have hsm : StronglyMeasurable (fun τ : ℝ =>
      (Kε τ).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) :=
    B.continuous₂.comp_stronglyMeasurable (hKε_sm.prodMk htr_cont.stronglyMeasurable)
  have hKε_norm : ∀ τ : ℝ, ‖Kε τ‖ ≤
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ := fun τ => by
    by_cases hτ : ε < τ
    · rw [Set.indicator_of_mem hτ]; exact hC₂ τ hτ
    · rw [Set.indicator_of_notMem hτ]; simp [Kε, hτ]
  refine (hKε_int_norm.mul_const ‖b‖).mono' hsm.aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (hKε_norm τ) (norm_nonneg _)

/-- Set-integral identity for the conjugated truncated convolution operator on any finite-measure
`B ⊆ Fin 1 → ℝ`. -/
private lemma truncConv_setIntegral_eq {N : ℕ} {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂_bd : ∀ τ : ℝ, ε < τ →
      ‖if ε < τ then hessTimeKernelOp lam v w hrt τ else 0‖ ≤
        C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ))
    (hKε_sm : StronglyMeasurable fun τ : ℝ =>
      if ε < τ then hessTimeKernelOp lam v w hrt τ else 0)
    (hKε_int_norm : Integrable (fun τ : ℝ =>
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) volume)
    (B : Set (Fin 1 → ℝ)) (hB : volume B < ⊤) :
    ∫ t in B, ((uncurryFinOneEquiv N r hrt).symm
        (convolutionLp (F := ℝ) (p := r) hrt
          (heatResolventHessKernelTrunc lam ε v w) volume (uncurryFinOneEquiv N r hrt b))) t =
      ∫ t in B, ∫ s : Fin 1 → ℝ,
        (if ε < t 0 - s 0 then hessTimeKernelOp lam v w hrt (t 0 - s 0) else 0) (b s) := by
  let E := uncurryFinOneEquiv N r hrt
  let Tεf : Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
    convolutionLp (F := ℝ) (p := r) hrt (heatResolventHessKernelTrunc lam ε v w) volume (E b)
  let Kε : ℝ → Lp ℝ r (volume : Measure (Euc N)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N)) :=
    fun τ => if ε < τ then hessTimeKernelOp lam v w hrt τ else 0
  have hE_Tεf := uncurryFinOneEquiv_symm_truncConv_eq_integral hlam hε hrt v w b
  have hL2_int := truncConv_bochner_integrable hrt v w b hC₂_bd hKε_sm hKε_int_norm
  have hmp_e := volume_preserving_funUnique (Fin 1) ℝ
  have hB_fin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
  let S_B : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)) →L[ℝ]
      Lp ℝ r (volume : Measure (Euc N)) :=
    Set.setIntegralLp (𝕜 := ℝ) (F := Lp ℝ r (volume : Measure (Euc N))) (p := r)
      (μ := (volume : Measure (Fin 1 → ℝ))) B hB
  have hFubB := truncConv_fubini_integrable hε hrt v w b hC₂_nn hC₂_bd hKε_sm hKε_int_norm B hB
  have hsub1 : ∫ t in B, (E.symm Tεf) t = S_B (E.symm Tεf) :=
    (Set.setIntegralLp_apply (𝕜 := ℝ) B hB (E.symm Tεf)).symm
  have hsub2 : S_B (E.symm Tεf) = S_B (∫ τ : ℝ,
      (Kε τ).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) :=
    congrArg S_B hE_Tεf
  have hsub3 : S_B (∫ τ : ℝ,
      (Kε τ).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) =
      ∫ τ : ℝ, S_B ((Kε τ).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b)) :=
    (S_B.integral_comp_comm hL2_int).symm
  have h1_rhs : (fun τ : ℝ => S_B ((Kε τ).compLpL r (volume : Measure (Fin 1 → ℝ))
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b))) =
      fun τ : ℝ => ∫ t in B, Kε τ (b (t - fun _ : Fin 1 => τ)) := by
    funext τ
    rw [Set.setIntegralLp_apply (𝕜 := ℝ) B hB]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(Kε τ).coeFn_compLpL
        ((volume : Measure (Fin 1 → ℝ)).translateLp r (-(fun _ : Fin 1 => τ)) b),
      Measure.coeFn_translateLp (mu := (volume : Measure (Fin 1 → ℝ))) (p := r)
        (-(fun _ : Fin 1 => τ)) b] with t ht1 ht2
    rw [ht1, ht2, Function.comp_apply, sub_eq_add_neg]
  have h1 : ∫ t in B, (E.symm Tεf) t =
      ∫ τ : ℝ, ∫ t in B, Kε τ (b (t - fun _ : Fin 1 => τ)) := by
    rw [hsub1, hsub2, hsub3, h1_rhs]
  have h2 : ∫ t in B, ∫ τ : ℝ, Kε τ (b (t - fun _ : Fin 1 => τ)) =
      ∫ t in B, ∫ s : Fin 1 → ℝ, Kε (t 0 - s 0) (b s) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    have hmp_sub : MeasurePreserving (fun s : Fin 1 → ℝ => t 0 - s 0) volume volume :=
      (Measure.measurePreserving_sub_left volume (t 0)).comp hmp_e
    have hme_sub : MeasurableEmbedding (fun s : Fin 1 → ℝ => t 0 - s 0) :=
      (MeasurableEquiv.subLeft (t 0)).measurableEmbedding.comp
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    rw [← hmp_sub.integral_comp hme_sub (fun τ : ℝ => Kε τ (b (t - fun _ : Fin 1 => τ)))]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    have hs_eq : t - (fun _ : Fin 1 => t 0 - s 0) = s := by ext i; fin_cases i; simp
    rw [hs_eq]
  exact h1.trans ((integral_integral_swap hFubB).symm.trans h2)

/-- Integrability of `t ↦ ∫ s, Kε (t 0 - s 0) (b s)` on `B` for finite-measure `B`. -/
private lemma truncConv_rhs_integrable {N : ℕ} {lam ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    {C₂ : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂_bd : ∀ τ : ℝ, ε < τ →
      ‖if ε < τ then hessTimeKernelOp lam v w hrt τ else 0‖ ≤
        C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ))
    (hKε_sm : StronglyMeasurable fun τ : ℝ =>
      if ε < τ then hessTimeKernelOp lam v w hrt τ else 0)
    (hKε_int_norm : Integrable (fun τ : ℝ =>
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) volume)
    (B : Set (Fin 1 → ℝ)) (hB : volume B < ⊤) :
    Integrable (fun t : Fin 1 → ℝ => ∫ s : Fin 1 → ℝ,
      (if ε < t 0 - s 0 then hessTimeKernelOp lam v w hrt (t 0 - s 0) else 0) (b s))
      (volume.restrict B) := by
  have hmp_e := volume_preserving_funUnique (Fin 1) ℝ
  have h1 := (truncConv_fubini_integrable hε hrt v w b hC₂_nn hC₂_bd hKε_sm
    hKε_int_norm B hB).integral_prod_left
  refine h1.congr (ae_of_all _ fun t => ?_)
  dsimp only [Function.uncurry_apply_pair]
  have hmp_sub : MeasurePreserving (fun s : Fin 1 → ℝ => t 0 - s 0) volume volume :=
    (Measure.measurePreserving_sub_left volume (t 0)).comp hmp_e
  have hme_sub : MeasurableEmbedding (fun s : Fin 1 → ℝ => t 0 - s 0) :=
    (MeasurableEquiv.subLeft (t 0)).measurableEmbedding.comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
  rw [← hmp_sub.integral_comp hme_sub (fun τ : ℝ =>
    (if ε < τ then hessTimeKernelOp lam v w hrt τ else 0) (b (t - fun _ : Fin 1 => τ)))]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  have hs_eq : t - (fun _ : Fin 1 => t 0 - s 0) = s := by ext i; fin_cases i; simp
  rw [hs_eq]

/-- Norm bound for the time-truncated kernel `if ε < τ then hessTimeKernelOp τ else 0`. -/
private lemma hessTimeKernelOp_trunc_norm_bound {N : ℕ} {lam ε : ℝ} (hε : 0 < ε)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ τ : ℝ, ε < τ →
      ‖if ε < τ then hessTimeKernelOp lam v w hrt τ else 0‖ ≤
        C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ) := by
  obtain ⟨C₂_raw, hC₂_raw⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Euc N) 2
  refine ⟨max C₂_raw 1, le_trans zero_le_one (le_max_right _ _), fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hε.trans hτ
  rw [ite_eq_left hτ, hessTimeKernelOp_eq]
  refine (norm_convolutionLp_le hrt _).trans ?_
  have hpt : ∀ x : Euc N, ‖hessSliceKernel lam v w τ x‖ ≤
      Real.exp (-lam * τ) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ := fun x => by
    simp only [hessSliceKernel_apply, heatResolventHessKernel_apply, hτ0, ↓reduceIte, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (heatKernel τ) x) ![v, w]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    calc Real.exp (-lam * τ) * ‖iteratedFDeriv ℝ 2 (heatKernel τ) x ![v, w]‖
        ≤ Real.exp (-lam * τ) * (‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ * (‖v‖ * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-lam * τ) * (‖v‖ * ‖w‖) * ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ := by ring
  calc ∫ x : Euc N, ‖hessSliceKernel lam v w τ x‖
      ≤ ∫ x : Euc N, Real.exp (-lam * τ) * (‖v‖ * ‖w‖) *
          ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_iteratedFDeriv_heatKernel hτ0 2).norm.const_mul _) (ae_of_all _ hpt)
    _ = Real.exp (-lam * τ) * (‖v‖ * ‖w‖) *
          ∫ x : Euc N, ‖iteratedFDeriv ℝ 2 (heatKernel τ) x‖ := integral_const_mul _ _
    _ ≤ Real.exp (-lam * τ) * (‖v‖ * ‖w‖) * (max C₂_raw 1 * τ⁻¹) := by
        gcongr
        have h1 := hC₂_raw τ hτ0
        rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, rpow_neg_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ ≤ Real.exp (-lam * τ) * (‖v‖ * ‖w‖) * (max C₂_raw 1 * ε⁻¹) := by gcongr
    _ = max C₂_raw 1 * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ) := by ring

/-- Pointwise Bochner-integral representative of the conjugated truncated convolution operator
`E.symm (convolutionLp (heatResolventHessKernelTrunc lam ε v w) (E b))`. -/
private lemma uncurryFinOneEquiv_symm_truncConv_ae_eq {N : ℕ} {lam ε : ℝ} (hlam : 0 < lam)
    (hε : 0 < ε) {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ))) :
    ((uncurryFinOneEquiv N r hrt).symm
        (convolutionLp (F := ℝ) (p := r) hrt
          (heatResolventHessKernelTrunc lam ε v w) volume (uncurryFinOneEquiv N r hrt b)) :
      (Fin 1 → ℝ) → Lp ℝ r (volume : Measure (Euc N))) =ᵐ[volume]
      fun t : Fin 1 → ℝ =>
        ∫ s : Fin 1 → ℝ, (if ε < t 0 - s 0 then hessTimeKernelOp lam v w hrt (t 0 - s 0) else 0)
          (b s) := by
  obtain ⟨C₂, hC₂_nn, hC₂_bd⟩ := hessTimeKernelOp_trunc_norm_bound (lam := lam) hε hrt v w
  have hKε_int_norm : Integrable (fun τ : ℝ =>
      (Ioi ε).indicator (fun τ => C₂ * (‖v‖ * ‖w‖) * ε⁻¹ * Real.exp (-lam * τ)) τ) :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hlam) ε).const_mul _)
  have hKε_sm : StronglyMeasurable fun τ : ℝ =>
      if ε < τ then hessTimeKernelOp lam v w hrt τ else 0 := by
    have hsub := stronglyMeasurable_hessTimeKernelOp_sub hlam v w hrt
    have h1 : StronglyMeasurable (hessTimeKernelOp lam v w hrt) := by
      have hm : Measurable (fun τ : ℝ => ((fun _ : Fin 1 => τ), (0 : Fin 1 → ℝ))) :=
        (Measurable.of_eval fun _ => measurable_id).prodMk measurable_const
      have hcomp : StronglyMeasurable (fun τ : ℝ =>
          hessTimeKernelOp lam v w hrt ((fun _ : Fin 1 => τ) 0 - (0 : Fin 1 → ℝ) 0)) :=
        hsub.comp_measurable hm
      simpa only [Pi.zero_apply, sub_zero] using hcomp
    exact h1.ite measurableSet_Ioi stronglyMeasurable_const
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun B _ hB => by
      have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hB.ne
      exact ((Lp.memLp _).restrict B).integrable Fact.out)
    (fun B _ hB =>
      truncConv_rhs_integrable hε hrt v w b hC₂_nn hC₂_bd hKε_sm hKε_int_norm B hB)
    (fun B _ hB =>
      truncConv_setIntegral_eq hlam hε hrt v w b hC₂_nn hC₂_bd hKε_sm hKε_int_norm B hB)

/-- Step 1 helper: `uncurryFinOneEquiv b` vanishes a.e. outside `|z.2 - y 0| ≤ rad`. -/
private lemma uncurryFinOneEquiv_vanish_off_band {N : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤)
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    (y : Fin 1 → ℝ) (rad : ℝ)
    (hsupp : ∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad → b t = 0) :
    ∀ᵐ z : Euc N × ℝ, |z.2 - y 0| > rad →
      (uncurryFinOneEquiv N r hrt b : Euc N × ℝ → ℝ) z = 0 := by
  let f : Lp ℝ r (volume : Measure (Euc N × ℝ)) := uncurryFinOneEquiv N r hrt b
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hslice : ∀ᵐ s : ℝ, |s - y 0| > rad →
      (fun x : Euc N => (f : Euc N × ℝ → ℝ) (x, s)) =ᵐ[volume] (0 : Euc N → ℝ) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hsupp,
      hmp.quasiMeasurePreserving.ae (coeFn_uncurryFinOneEquiv_slice hrt b)] with s hs1 hs2 hgt
    have hnot : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm s ∉ closedBall y rad := by
      rw [mem_closedBall, not_le]
      have hd : dist ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) y = |s - y 0| := by
        have := (IsometryEquiv.funUnique (ι := Fin 1) (α := ℝ)).dist_eq
          ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) y
        simpa [Real.dist_eq] using this.symm
      rwa [hd]
    have hb0 : b ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) = 0 := hs1 hnot
    have h0eq : (b ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) : Euc N → ℝ) =ᵐ[volume]
        (0 : Euc N → ℝ) := by
      rw [hb0]; exact Lp.coeFn_zero ℝ r volume
    have hs2' : (b ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm s) : Euc N → ℝ) =ᵐ[volume]
        fun x : Euc N => (f : Euc N × ℝ → ℝ) (x, s) := by
      simpa [f] using hs2
    exact hs2'.symm.trans h0eq
  set Sband : Set (Euc N × ℝ) := {z : Euc N × ℝ | |z.2 - y 0| > rad}
  have hset_m : MeasurableSet Sband :=
    (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_snd.sub continuous_const))).measurableSet
  have h0 : eLpNorm (Sband.indicator (f : Euc N × ℝ → ℝ)) r
      ((volume : Measure (Euc N)).prod volume) = 0 := by
    have hm : AEStronglyMeasurable (Sband.indicator (f : Euc N × ℝ → ℝ))
        ((volume : Measure (Euc N)).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (Lp.aestronglyMeasurable f).indicator hset_m
    rw [← eMixedLpNorm_eq_eLpNorm_prod hm r, eMixedLpNorm_def]
    refine eLpNorm_eq_zero_of_ae_zero (hslice.mono fun s hs => ?_)
    by_cases hgt : |s - y 0| > rad
    · exact eLpNorm_eq_zero_of_ae_zero ((hs hgt).mono fun x hx => by
        have hmem : (x, s) ∈ Sband := hgt
        simp [Set.indicator_of_mem hmem, hx])
    · exact eLpNorm_eq_zero_of_ae_zero (ae_of_all _ fun x => by
        have hnot : (x, s) ∉ Sband := hgt
        simp [Set.indicator_of_notMem hnot])
  rw [← Measure.volume_eq_prod] at h0
  filter_upwards [(eLpNorm_eq_zero_iff hr0).1 h0] with z hz hgt
  have hmem : z ∈ Sband := hgt
  simpa [Set.indicator_of_mem hmem] using hz

/-- Off-support kernel representation for the conjugated operator
`E⁻¹ ∘ S ∘ E` on `L^r(Fin 1 → ℝ; L^r(ℝ^N))`. -/
private lemma hessOp_finOne_kernel_rep {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrt : r ≠ ⊤) (v w : Euc N)
    {S : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ))}
    (hS_eq : ∀ {f : Euc N × ℝ → ℝ}
      (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
      (hfr : MemLp f r volume),
      (fun z : ST N => ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
        heatResolventHessOpL2 hlam v w (hf2.toLp _))
    (b : Lp (Lp ℝ r (volume : Measure (Euc N))) r (volume : Measure (Fin 1 → ℝ)))
    (y : Fin 1 → ℝ) (rad : ℝ)
    (hsupp : ∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad → b t = 0) :
    ∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad →
      ((uncurryFinOneEquiv N r hrt).symm (S (uncurryFinOneEquiv N r hrt b))) t =
        ∫ s : Fin 1 → ℝ, hessTimeKernelOp lam v w hrt (t 0 - s 0) (b s) := by
  let E := uncurryFinOneEquiv N r hrt
  let f : Lp ℝ r (volume : Measure (Euc N × ℝ)) := E b
  have hf_supp := uncurryFinOneEquiv_vanish_off_band hrt b y rad hsupp
  have hband_n : ∀ n : ℕ, ∀ᵐ t : Fin 1 → ℝ, rad + ((n : ℝ) + 1)⁻¹ < dist t y →
      (E.symm (S f)) t = ∫ s : Fin 1 → ℝ, hessTimeKernelOp lam v w hrt (t 0 - s 0) (b s) := by
    intro n
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hε : 0 < δ / 2 := half_pos hδ
    let Tεf : Lp ℝ r (volume : Measure (Euc N × ℝ)) :=
      convolutionLp (F := ℝ) (p := r) hrt (heatResolventHessKernelTrunc lam (δ / 2) v w) volume f
    have hS_Tε_t : ∀ᵐ t : Fin 1 → ℝ, rad + δ < dist t y →
        (E.symm (S f)) t = (E.symm Tεf) t := by
      have hprod' : ∀ᵐ z ∂(volume : Measure (Euc N)).prod volume, rad + δ < |z.2 - y 0| →
          (S f : Euc N × ℝ → ℝ) z = (Tεf : Euc N × ℝ → ℝ) z :=
        Measure.volume_eq_prod (Euc N) ℝ ▸
          hessOp_eq_truncConv_off_band hlam hrt v w hS_eq f hδ hf_supp
      have hswap : ∀ᵐ s : ℝ, ∀ᵐ x : Euc N, rad + δ < |s - y 0| →
          (S f : Euc N × ℝ → ℝ) (x, s) = (Tεf : Euc N × ℝ → ℝ) (x, s) :=
        Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod')
      have hmp := volume_preserving_funUnique (Fin 1) ℝ
      filter_upwards [coeFn_uncurryFinOneEquiv_symm_slice hrt (S f),
        coeFn_uncurryFinOneEquiv_symm_slice hrt Tεf,
        hmp.quasiMeasurePreserving.ae hswap] with t ht1 ht2 ht3 hgt_d
      have hgt : rad + δ < |t 0 - y 0| := by
        have := (IsometryEquiv.funUnique (ι := Fin 1) (α := ℝ)).dist_eq t y
        rwa [← (by simpa [Real.dist_eq] using this.symm : dist t y = |t 0 - y 0|)]
      apply Lp.ext
      filter_upwards [ht1, ht2, ht3] with x hx1 hx2 hx3
      have hfu : (MeasurableEquiv.funUnique (Fin 1) ℝ) t = t 0 := rfl
      rw [hfu] at hx3
      rw [hx1, hx2, hx3 hgt]
    filter_upwards [hS_Tε_t, uncurryFinOneEquiv_symm_truncConv_ae_eq hlam hε hrt v w b]
      with t ht1 ht2 hgt_d
    rw [ht1 hgt_d, ht2]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with s hs
    by_cases hmem : s ∈ closedBall y rad
    · have hdist_ts : δ < dist t s := by
        have htri := dist_triangle t s y
        have hsy : dist s y ≤ rad := mem_closedBall.1 hmem
        linarith
      have habs : δ < |t 0 - s 0| := by
        have := (IsometryEquiv.funUnique (ι := Fin 1) (α := ℝ)).dist_eq t s
        rwa [show dist t s = |t 0 - s 0| by simpa [Real.dist_eq] using this.symm] at hdist_ts
      rcases lt_abs.1 habs with hpos | hneg
      · have hgt_e : δ / 2 < t 0 - s 0 := by linarith
        simp [hgt_e]
      · have hnot_e : ¬ (δ / 2 < t 0 - s 0) := by linarith
        have hnonpos : t 0 - s 0 ≤ 0 := by linarith [hδ]
        simp [hnot_e, hessTimeKernelOp_of_nonpos lam v w hrt hnonpos]
    · rw [hs hmem, map_zero, map_zero]
  filter_upwards [ae_all_iff.2 hband_n] with t ht hnot
  have hlt : rad < dist t y := not_le.1 (mt mem_closedBall.2 hnot)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  exact ht n (by rw [one_div] at hn; linarith)

/-- Helper: `eMixedLpNorm` of the zero element of `Lp ℝ r (Euc N × ℝ)` is `0`. -/
private lemma eMixedLpNorm_lp_zero {N : ℕ} {r m : ℝ≥0∞} :
    eMixedLpNorm ((0 : Lp ℝ r (volume : Measure (Euc N × ℝ))) : Euc N × ℝ → ℝ) r m volume volume =
      0 := by
  have hz : ((0 : Lp ℝ r (volume : Measure (Euc N × ℝ))) : Euc N × ℝ → ℝ) =ᵐ[
      (volume : Measure (Euc N)).prod volume] (0 : Euc N × ℝ → ℝ) := by
    rw [← Measure.volume_eq_prod]; exact Lp.coeFn_zero ℝ r volume
  rw [eMixedLpNorm_congr_ae hz r m, eMixedLpNorm_zero]

/-- Constant monotonicity helper for `mixedLp_hessOp_unit_le_of_lt`. -/
private lemma mixedLp_hessOp_unit_const_le {r m : ℝ≥0∞} (hr1 : 1 < r) (hm1 : 1 < m) (hmr_lt : m < r)
    (hrt : r < ⊤) {C_diag : ℝ} {B : ℝ≥0∞} (hB_ne : B ≠ ⊤) {Tn : ℝ≥0∞}
    (hTn : Tn ≤ ENNReal.ofReal C_diag) :
    (ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
        (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) * Tn ^ r.toReal +
          2 ^ Fintype.card (Fin 1) + 4 * B)) +
      ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) * (2 ^ r.toReal * Tn ^ r.toReal)) ^
        (1 / m.toReal) ≤
    ENNReal.ofReal
      (((ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
          (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) *
            (ENNReal.ofReal C_diag) ^ r.toReal + 2 ^ Fintype.card (Fin 1) + 4 * B)) +
        ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) *
          (2 ^ r.toReal * (ENNReal.ofReal C_diag) ^ r.toReal)) ^ (1 / m.toReal)).toReal + 1) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm1).ne'
  have hmt : m ≠ ⊤ := (hmr_lt.trans hrt).ne
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt.ne
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  have hr1_real : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt.ne hr1.le
  let C_raw : ℝ≥0∞ :=
    (ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
        (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) *
          (ENNReal.ofReal C_diag) ^ r.toReal + 2 ^ Fintype.card (Fin 1) + 4 * B)) +
      ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) *
        (2 ^ r.toReal * (ENNReal.ofReal C_diag) ^ r.toReal)) ^ (1 / m.toReal)
  have hC_enorm : C_raw ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hm_pos.le) ?_
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_⟩
    · refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, by simp⟩,
          ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB_ne⟩)
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofNat_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr1_real) (by simp)))
        (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofNat_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
  have hpow : Tn ^ r.toReal ≤ (ENNReal.ofReal C_diag) ^ r.toReal :=
    ENNReal.rpow_le_rpow hTn hr_pos.le
  have hstep : (ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
        (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) * Tn ^ r.toReal +
          2 ^ Fintype.card (Fin 1) + 4 * B)) +
      ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) * (2 ^ r.toReal * Tn ^ r.toReal)) ^
        (1 / m.toReal) ≤ C_raw := by
    refine ENNReal.rpow_le_rpow (add_le_add ?_ ?_) (one_div_nonneg.2 hm_pos.le)
    · exact mul_le_mul_right (mul_le_mul_right (add_le_add_left (add_le_add_left
        (mul_le_mul_right hpow _) _) _) _) _
    · exact mul_le_mul_right (mul_le_mul_right hpow _) _
  have hle_plus : C_raw ≤ ENNReal.ofReal (C_raw.toReal + 1) := by
    calc C_raw = ENNReal.ofReal C_raw.toReal := (ENNReal.ofReal_toReal hC_enorm).symm
      _ ≤ ENNReal.ofReal (C_raw.toReal + 1) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  exact hstep.trans hle_plus

/-- Operator-norm bound for the conjugated operator `E⁻¹ ∘ S' ∘ E`. -/
private lemma mixedLp_hessOp_unit_op_norm_le
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup V]
    (E : X ≃ₗᵢ[ℝ] Y)
    {C_diag : ℝ} (hC_diag0 : 0 < C_diag) {v' w' : V} (hv' : ‖v'‖ = 1) (hw' : ‖w'‖ = 1)
    (S' : Y →L[ℝ] Y) (hS'_norm : ‖S'‖ ≤ C_diag * ‖v'‖ * ‖w'‖) :
    ‖E.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S' ∘L
        E.toContinuousLinearEquiv.toContinuousLinearMap‖ₑ ≤
      ENNReal.ofReal C_diag := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hC_diag0.le fun F => ?_
  change ‖E.symm (S' (E F))‖ ≤ C_diag * ‖F‖
  rw [LinearIsometryEquiv.norm_map]
  refine (S'.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  have hS'1 : ‖S'‖ ≤ C_diag := by simpa [hv', hw'] using hS'_norm
  exact mul_le_mul_of_nonneg_right hS'1 (norm_nonneg _)

/-- Strictly lower-range (`1 < m < r < ∞`) unit-vector mixed-norm bound for a single operator `S'`,
parameterized over abstract Banach spaces `X`, `Y` so `whnf` never unfolds nested `Lp` instances. -/
private lemma mixedLp_hessOp_unit_le_of_lt
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup V]
    {r m : ℝ≥0∞} [Fact (1 ≤ r)]
    (hm1 : 1 < m) (hmr_lt : m < r) (hrt : r < ⊤)
    (E : Lp X r (volume : Measure (Fin 1 → ℝ)) ≃ₗᵢ[ℝ] Y)
    {N_m : Y → ℝ≥0∞}
    (hE_norm : ∀ g : Y, eLpNorm (E.symm g) m (volume : Measure (Fin 1 → ℝ)) = N_m g)
    {C_diag : ℝ} (hC_diag0 : 0 < C_diag) {B : ℝ≥0∞} (hB_ne : B ≠ ⊤)
    {v' w' : V} (hv' : ‖v'‖ = 1) (hw' : ‖w'‖ = 1)
    (K : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (X →L[ℝ] X))
    (hMeas : StronglyMeasurable (Function.uncurry K))
    (hB : ∀ s s₀ : Fin 1 → ℝ,
      ∫⁻ t in {t : Fin 1 → ℝ | 2 * dist s s₀ < dist t s₀},
        ‖K t s - K t s₀‖ₑ ≤ B * ‖v'‖ₑ * ‖w'‖ₑ)
    (S' : Y →L[ℝ] Y)
    (hS'_norm : ‖S'‖ ≤ C_diag * ‖v'‖ * ‖w'‖)
    (hE_rep : ∀ (b : Lp X r (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (rad : ℝ),
      (∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad → b t = 0) →
      ∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad →
        (E.symm (S' (E b))) t = ∫ s : Fin 1 → ℝ, K t s (b s))
    (f : Y) :
    N_m (S' f) ≤
      ENNReal.ofReal
        (((ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
            (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) *
              (ENNReal.ofReal C_diag) ^ r.toReal + 2 ^ Fintype.card (Fin 1) + 4 * B)) +
          ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) *
            (2 ^ r.toReal * (ENNReal.ofReal C_diag) ^ r.toReal)) ^ (1 / m.toReal)).toReal + 1) *
        N_m f := by
  have hr1 : 1 < r := hm1.trans hmr_lt
  obtain ⟨T', hT'_apply, hT'_norm⟩ :
      ∃ T' : Lp X r (volume : Measure (Fin 1 → ℝ)) →L[ℝ] Lp X r (volume : Measure (Fin 1 → ℝ)),
        (∀ F, T' F = E.symm (S' (E F))) ∧ ‖T'‖ₑ ≤ ENNReal.ofReal C_diag :=
    ⟨E.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L S' ∘L
        E.toContinuousLinearEquiv.toContinuousLinearMap,
      fun _ => rfl, mixedLp_hessOp_unit_op_norm_le E hC_diag0 hv' hw' S' hS'_norm⟩
  have hB' : ∀ s s₀ : Fin 1 → ℝ,
      ∫⁻ t in {t : Fin 1 → ℝ | 2 * dist s s₀ < dist t s₀}, ‖K t s - K t s₀‖ₑ ≤ B := fun s s₀ => by
    simpa [← ofReal_norm, hv', hw'] using hB s s₀
  have hrep' : ∀ (b : Lp X r (volume : Measure (Fin 1 → ℝ))) (y : Fin 1 → ℝ) (rad : ℝ),
      (∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad → b t = 0) →
      ∀ᵐ t : Fin 1 → ℝ, t ∉ closedBall y rad → T' b t = ∫ s : Fin 1 → ℝ, K t s (b s) := by
    intro b y rad hs
    rw [hT'_apply b]
    exact hE_rep b y rad hs
  have hCZ := eLpNorm_le_of_hormander_lp hm1 hmr_lt hrt.ne T' hMeas hB' hrep' (E.symm f)
  have hT'f_eq : T' (E.symm f) = E.symm (S' f) := by
    rw [hT'_apply, E.apply_symm_apply]
  rw [hT'f_eq, hE_norm (S' f), hE_norm f] at hCZ
  have hconst_le := mixedLp_hessOp_unit_const_le hr1 hm1 hmr_lt hrt hB_ne hT'_norm
  exact hCZ.trans (mul_le_mul_left hconst_le _)

/-- Scaling helper: lifts the unit-vector mixed-norm bound on `S'` to `((‖v‖ * ‖w‖) • S')`. -/
private lemma mixedLp_hessOp_scaled_bound {N : ℕ} {r m : ℝ≥0∞} [Fact (1 ≤ r)]
    (v w : Euc N) (C : ℝ)
    (S' : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ] Lp ℝ r (volume : Measure (Euc N × ℝ)))
    (hS' : ∀ f : Lp ℝ r (volume : Measure (Euc N × ℝ)),
      eMixedLpNorm (S' f : Euc N × ℝ → ℝ) r m volume volume ≤
        ENNReal.ofReal C * eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume)
    (f : Lp ℝ r (volume : Measure (Euc N × ℝ))) :
    eMixedLpNorm (((‖v‖ * ‖w‖) • S') f : Euc N × ℝ → ℝ) r m volume volume ≤
      ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ *
        eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume := by
  let c : ℝ := ‖v‖ * ‖w‖
  have hc0 : 0 ≤ c := mul_nonneg (norm_nonneg v) (norm_nonneg w)
  have hSf_ae : (((c • S') f : Lp ℝ r volume) : Euc N × ℝ → ℝ) =ᵐ[
      (volume : Measure (Euc N)).prod volume]
      c • (S' f : Euc N × ℝ → ℝ) :=
    Measure.volume_eq_prod (Euc N) ℝ ▸ Lp.coeFn_smul c (S' f)
  have hS'f_meas : AEStronglyMeasurable (S' f : Euc N × ℝ → ℝ)
      ((volume : Measure (Euc N)).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable (S' f)
  have hnorm_c : ‖c‖ₑ = ‖v‖ₑ * ‖w‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg hc0, ENNReal.ofReal_mul (norm_nonneg v),
      ofReal_norm, ofReal_norm]
  have h1 : eMixedLpNorm (((c • S') f : Lp ℝ r volume) : Euc N × ℝ → ℝ) r m volume volume =
      ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm (S' f : Euc N × ℝ → ℝ) r m volume volume := by
    rw [eMixedLpNorm_congr_ae hSf_ae r m, eMixedLpNorm_const_smul c hS'f_meas r m, hnorm_c]
  have h2 : ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm (S' f : Euc N × ℝ → ℝ) r m volume volume ≤
      ‖v‖ₑ * ‖w‖ₑ * (ENNReal.ofReal C * eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume) :=
    mul_le_mul_right (hS' f) _
  have h3 : ‖v‖ₑ * ‖w‖ₑ * (ENNReal.ofReal C *
        eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume) =
      ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ *
        eMixedLpNorm (f : Euc N × ℝ → ℝ) r m volume volume := by ring
  exact (h1.le.trans h2).trans_eq h3

/-- Agreement helper for `((‖v‖ * ‖w‖) • S')` with `heatResolventHessOpL2 hlam v w`. -/
private lemma mixedLp_hessOp_scaled_ae_eq {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (v w v' w' : Euc N) (S' : Lp ℝ r (volume : Measure (Euc N × ℝ)) →L[ℝ]
      Lp ℝ r (volume : Measure (Euc N × ℝ)))
    (hOp_scale : heatResolventHessOpL2 hlam v w =
      ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w')
    {f : Euc N × ℝ → ℝ}
    (hf2 : MemLp (fun z : ST N => (f (WithLp.ofLp z) : ℂ)) 2 volume)
    (hfr : MemLp f r volume)
    (hS'_eq : (fun z : ST N => ((S' (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
      heatResolventHessOpL2 hlam v' w' (hf2.toLp _)) :
    (fun z : ST N => ((((‖v‖ * ‖w‖) • S') (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
      heatResolventHessOpL2 hlam v w (hf2.toLp _) := by
  have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
  have h1_ae := hmp.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_smul (‖v‖ * ‖w‖) (S' (hfr.toLp f)))
  have h3_ae := Lp.coeFn_smul ((‖v‖ * ‖w‖ : ℝ) : ℂ)
    (heatResolventHessOpL2 hlam v' w' (hf2.toLp _))
  have hS_app : ((‖v‖ * ‖w‖) • S') (hfr.toLp f) = (‖v‖ * ‖w‖) • S' (hfr.toLp f) := rfl
  have hOp_app : heatResolventHessOpL2 hlam v w (hf2.toLp _) =
      ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' (hf2.toLp _) :=
    congrArg (fun (T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume) => T (hf2.toLp _)) hOp_scale
  filter_upwards [h1_ae, hS'_eq, h3_ae] with z h1 h2 h3
  have h1a : (((‖v‖ * ‖w‖) • S') (hfr.toLp f) : Euc N × ℝ → ℝ) (WithLp.ofLp z) =
      (((‖v‖ * ‖w‖) • S' (hfr.toLp f) : Lp ℝ r volume) : Euc N × ℝ → ℝ) (WithLp.ofLp z) :=
    congrFun (congrArg (fun (u : Lp ℝ r (volume : Measure (Euc N × ℝ))) =>
      (u : Euc N × ℝ → ℝ)) hS_app) (WithLp.ofLp z)
  have h1b : (((‖v‖ * ‖w‖) • S' (hfr.toLp f) : Lp ℝ r volume) : Euc N × ℝ → ℝ) (WithLp.ofLp z) =
      ‖v‖ * ‖w‖ * S' (hfr.toLp f) (WithLp.ofLp z) := by
    have h1' : (((‖v‖ * ‖w‖) • S' (hfr.toLp f) : Lp ℝ r volume) : Euc N × ℝ → ℝ)
        (WithLp.ofLp z) =
        ((‖v‖ * ‖w‖) • (S' (hfr.toLp f) : Euc N × ℝ → ℝ)) (WithLp.ofLp z) := h1
    rw [h1', Pi.smul_apply, smul_eq_mul]
  have h3a : (heatResolventHessOpL2 hlam v w (hf2.toLp _) : ST N → ℂ) z =
      ((((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' (hf2.toLp _) :
        Lp ℂ 2 volume) : ST N → ℂ) z :=
    congrFun (congrArg (fun (u : Lp ℂ 2 (volume : Measure (ST N))) => (u : ST N → ℂ)) hOp_app) z
  have h3b : ((((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' (hf2.toLp _) :
        Lp ℂ 2 volume) : ST N → ℂ) z =
      ((‖v‖ * ‖w‖ : ℝ) : ℂ) * heatResolventHessOpL2 hlam v' w' (hf2.toLp _) z := by
    have h3' : ((((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' (hf2.toLp _) :
          Lp ℂ 2 volume) : ST N → ℂ) z =
        (((‖v‖ * ‖w‖ : ℝ) : ℂ) • (heatResolventHessOpL2 hlam v' w' (hf2.toLp _) : ST N → ℂ)) z :=
      h3
    rw [h3', Pi.smul_apply, smul_eq_mul]
  calc ((((‖v‖ * ‖w‖) • S') (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)
      = ((‖v‖ * ‖w‖ * S' (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ) :=
          congrArg Complex.ofReal (h1a.trans h1b)
    _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * ((S' (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ) :=
          Complex.ofReal_mul _ _
    _ = ((‖v‖ * ‖w‖ : ℝ) : ℂ) * heatResolventHessOpL2 hlam v' w' (hf2.toLp _) z :=
          congrArg _ h2
    _ = heatResolventHessOpL2 hlam v w (hf2.toLp _) z := (h3a.trans h3b).symm

/-- **Uniform-in-`λ` lower-range mixed-norm bound** (`1 < m ≤ r < ∞`) for the space-time Hessian
operator `S` from `exists_heatResolventHessOp_lp`. -/
theorem exists_mixedLp_hessOp_le_of_le (N : ℕ) {r m : ℝ≥0∞} [Fact (1 ≤ r)]
    (hm1 : 1 < m) (hmr : m ≤ r) (hrt : r < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam) (v w : EuclideanSpace ℝ (Fin N)),
      ∃ S : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)) →L[ℝ]
          Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)),
        (∀ {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
          (hf2 : MemLp (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
            (f (WithLp.ofLp z) : ℂ)) 2 volume)
          (hfr : MemLp f r volume),
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) =>
              ((S (hfr.toLp f) (WithLp.ofLp z) : ℝ) : ℂ)) =ᵐ[volume]
            heatResolventHessOpL2 hlam v w (hf2.toLp _)) ∧
        ∀ f : Lp ℝ r (volume : Measure (EuclideanSpace ℝ (Fin N) × ℝ)),
          eMixedLpNorm (S f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) r m volume volume ≤
            ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ *
              eMixedLpNorm (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) r m volume volume := by
  have hr1 : 1 < r := hm1.trans_le hmr
  obtain ⟨C_diag, hC_diag0, hC_diag⟩ := exists_heatResolventHessOp_lp N hr1 hrt
  rcases hmr.eq_or_lt with rfl | hmr_lt
  · refine ⟨C_diag, hC_diag0, fun {lam} hlam v w => ?_⟩
    obtain ⟨S, hS_norm, hS_eq⟩ := hC_diag hlam v w
    refine ⟨S, hS_eq, fun f => ?_⟩
    have hmSf : AEStronglyMeasurable (S f : Euc N × ℝ → ℝ)
        ((volume : Measure (Euc N)).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable (S f)
    have hmf : AEStronglyMeasurable (f : Euc N × ℝ → ℝ)
        ((volume : Measure (Euc N)).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact Lp.aestronglyMeasurable f
    rw [eMixedLpNorm_eq_eLpNorm_prod hmSf m, eMixedLpNorm_eq_eLpNorm_prod hmf m,
      ← Measure.volume_eq_prod, ← Lp.eNorm_def, ← Lp.eNorm_def]
    have hSe : ‖S‖ₑ ≤ ENNReal.ofReal C_diag * ‖v‖ₑ * ‖w‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm v, ← ofReal_norm w,
        ← ENNReal.ofReal_mul hC_diag0.le,
        ← ENNReal.ofReal_mul (mul_nonneg hC_diag0.le (norm_nonneg v))]
      exact ENNReal.ofReal_le_ofReal hS_norm
    exact (S.le_opENorm f).trans (mul_le_mul_left hSe _)
  · obtain ⟨B, hB_ne, hB⟩ := exists_hormander_hessTimeKernelOp N
    let C_raw : ℝ≥0∞ :=
      (ENNReal.ofReal (m.toReal / (m.toReal - 1)) *
          (2 * (2 ^ r.toReal * (2 ^ Fintype.card (Fin 1)) ^ (r.toReal - 1) *
            (ENNReal.ofReal C_diag) ^ r.toReal + 2 ^ Fintype.card (Fin 1) + 4 * B)) +
        ENNReal.ofReal (m.toReal / (r.toReal - m.toReal)) *
          (2 ^ r.toReal * (ENNReal.ofReal C_diag) ^ r.toReal)) ^ (1 / m.toReal)
    refine ⟨C_raw.toReal + 1, by positivity, fun {lam} hlam v w => ?_⟩
    by_cases hv : v = 0
    · subst hv
      refine ⟨0, fun {f} hf2 hfr => ?_, fun f => by
        simp only [zero_apply, eMixedLpNorm_lp_zero, zero_le]⟩
      have hsym0 : heatResolventHessSymbolLp hlam (0 : Euc N) w = 0 := by
        apply Lp.ext
        filter_upwards [coeFn_heatResolventHessSymbolLp hlam (0 : Euc N) w,
          Lp.coeFn_zero ℂ ⊤ (volume : Measure (ST N))] with z h1 h2
        rw [h1, h2]; simp [heatResolventHessSymbol_apply]
      have hOp0 : heatResolventHessOpL2 hlam (0 : Euc N) w = 0 := by
        rw [heatResolventHessOpL2_eq, hsym0, Lp.fourierMultiplierCLM_zero]
      rw [hOp0, zero_apply, zero_apply]
      have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_zero ℝ r (volume : Measure (Euc N × ℝ))),
        Lp.coeFn_zero ℂ 2 (volume : Measure (ST N))] with z h1 h2
      simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
      rw [h1, h2, Complex.ofReal_zero]
    by_cases hw : w = 0
    · subst hw
      refine ⟨0, fun {f} hf2 hfr => ?_, fun f => by
        simp only [zero_apply, eMixedLpNorm_lp_zero, zero_le]⟩
      have hsym0 : heatResolventHessSymbolLp hlam v (0 : Euc N) = 0 := by
        apply Lp.ext
        filter_upwards [coeFn_heatResolventHessSymbolLp hlam v (0 : Euc N),
          Lp.coeFn_zero ℂ ⊤ (volume : Measure (ST N))] with z h1 h2
        rw [h1, h2]; simp [heatResolventHessSymbol_apply]
      have hOp0 : heatResolventHessOpL2 hlam v (0 : Euc N) = 0 := by
        rw [heatResolventHessOpL2_eq, hsym0, Lp.fourierMultiplierCLM_zero]
      rw [hOp0, zero_apply, zero_apply]
      have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_zero ℝ r (volume : Measure (Euc N × ℝ))),
        Lp.coeFn_zero ℂ 2 (volume : Measure (ST N))] with z h1 h2
      simp only [Function.comp_apply, Pi.zero_apply] at h1 h2
      rw [h1, h2, Complex.ofReal_zero]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
    let v' : Euc N := ‖v‖⁻¹ • v
    let w' : Euc N := ‖w‖⁻¹ • w
    have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hw'_norm : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨S', hS'_norm, hS'_eq⟩ := hC_diag hlam v' w'
    have hsym_scale : heatResolventHessSymbolLp hlam v w =
        ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessSymbolLp hlam v' w' := by
      apply Lp.ext
      filter_upwards [coeFn_heatResolventHessSymbolLp hlam v w,
        Lp.coeFn_smul ((‖v‖ * ‖w‖ : ℝ) : ℂ) (heatResolventHessSymbolLp hlam v' w'),
        coeFn_heatResolventHessSymbolLp hlam v' w'] with z h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
      simp only [heatResolventHessSymbol_apply, v', w', inner_smul_right]
      push_cast; field_simp [hv_pos.ne', hw_pos.ne']
    have hOp_scale : heatResolventHessOpL2 hlam v w =
        ((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessOpL2 hlam v' w' := by
      have h1 : heatResolventHessOpL2 hlam v w =
          Lp.fourierMultiplierCLM ℂ
            (((‖v‖ * ‖w‖ : ℝ) : ℂ) • heatResolventHessSymbolLp hlam v' w') :=
        (heatResolventHessOpL2_eq hlam v w).trans
          (congrArg (Lp.fourierMultiplierCLM ℂ) hsym_scale)
      have h2 := Lp.fourierMultiplierCLM_smul (E := ST N) (F := ℂ)
        (heatResolventHessSymbolLp hlam v' w') ((‖v‖ * ‖w‖ : ℝ) : ℂ)
      exact h1.trans (h2.trans (congrArg (((‖v‖ * ‖w‖ : ℝ) : ℂ) • ·)
        (heatResolventHessOpL2_eq hlam v' w').symm))
    exact ⟨(‖v‖ * ‖w‖) • S',
      fun {f} hf2 hfr =>
        mixedLp_hessOp_scaled_ae_eq hlam v w v' w' S' hOp_scale hf2 hfr (hS'_eq hf2 hfr),
      fun f => mixedLp_hessOp_scaled_bound v w (C_raw.toReal + 1) S'
        (mixedLp_hessOp_unit_le_of_lt hm1 hmr_lt hrt (uncurryFinOneEquiv N r hrt.ne)
          (eLpNorm_uncurryFinOneEquiv_symm hrt.ne) hC_diag0 hB_ne hv'_norm hw'_norm
          (fun t s => hessTimeKernelOp lam v' w' hrt.ne (t 0 - s 0))
          (stronglyMeasurable_hessTimeKernelOp_sub hlam v' w' hrt.ne)
          (hB hlam v' w' hrt.ne) S' hS'_norm
          (fun b y rad hs => hessOp_finOne_kernel_rep hlam hrt.ne v' w' hS'_eq b y rad hs)) f⟩

end LowerRange

end PDE
