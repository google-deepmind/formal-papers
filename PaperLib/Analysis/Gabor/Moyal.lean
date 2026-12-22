module

public import PaperLib.Analysis.Gabor.Euclidean

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Moyal Orthogonality and Continuous Short-Time Fourier Transform Inversion

Moyal's Plancherel and orthogonality identities, bounded STFT analysis and synthesis operators, the
phase-space reproducing kernel identity, and pointwise $L^1(E \times E)$ signal reconstruction on an
arbitrary finite-dimensional real inner product space $E$.

## Main declarations

- Moyal Plancherel and orthogonality (`Gabor.Euclidean`): `memLp_stft`, `integrable_norm_stft_sq`,
  `integral_norm_stft_sq`, `stftCLM`, `coeFn_stftCLM`, `norm_stftCLM_apply`, `stftIsometry`,
  `integrable_stft_mul_star`, `inner_stftCLM`, `integral_stft_mul_star`.
- Continuous STFT synthesis and inversion (`Gabor.Euclidean`): `stftSynthesis`,
  `inner_stftSynthesis_right`, `inner_stftSynthesis_eq_integral`, `norm_stftSynthesis_le`,
  `stftSynthesis_stftCLM_apply`, `stftSynthesis_comp_stftCLM`, `stftSynthesis_stftCLM_inv`,
  `stftSynthesis_stftCLM_of_norm_eq_one`, `stft_reproducing`, `stftSynthesisFun`,
  `continuous_stftSynthesisFun`, `stftSynthesisFun_stft_ae_eq`,
  `stftSynthesisFun_stft_eq_of_continuous`.

## References

* Philipp Grohs, Lukas Liehr, *Phaseless sampling on square-root lattices*, arXiv:2209.11127
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Real SchwartzMap

namespace Gabor.Euclidean

/-! ### Moyal's Plancherel and orthogonality identities on `E × E` -/

section Moyal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have h2 : eLpNorm f 2 μ = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  have heq : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  rw [← heq, h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ := by
  have hu : MemLp (u : α → ℂ) 2 μ := Lp.memLp u
  have hint : Integrable (fun a : α ↦ ‖(u : α → ℂ) a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp hu
  have h_eq : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq hu
    rw [show hu.toLp (u : α → ℂ) = u from Lp.ext hu.coeFn_toLp] at h1
    rw [← h1]
    refine lintegral_congr fun a ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_eq

private lemma integrable_norm_stft_sq_schwartz (φ ψ : 𝓢(E, ℂ)) :
    Integrable (fun p : E × E ↦ ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2)
      (volume : Measure (E × E)) ∧
    (∫ p : E × E, ‖stft (φ.toLp 2 volume) (ψ.toLp 2 volume) p.1 p.2‖ ^ 2) =
      ‖ψ.toLp 2 (volume : Measure E)‖ ^ 2 * ‖φ.toLp 2 (volume : Measure E)‖ ^ 2 := by
  let gLp := φ.toLp 2 (volume : Measure E)
  let fLp := ψ.toLp 2 (volume : Measure E)
  have hg2 : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have hf2 : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 two_ne_zero volume
  have hg_eq : gLp = hg2.toLp φ := φ.toLp_of_ne_zero two_ne_zero
  have hf_eq : fLp = hf2.toLp ψ := ψ.toLp_of_ne_zero two_ne_zero
  have hcont : Continuous fun p : E × E ↦ ‖stft gLp fLp p.1 p.2‖ ^ 2 :=
    (continuous_stft gLp fLp).norm.pow 2
  have hstft_ft : ∀ x ω : E, stft gLp fLp x ω =
      𝓕 (fun t : E ↦ (ψ : E → ℂ) t * star ((φ : E → ℂ) (t - x))) ω := fun x ω ↦ by
    rw [hg_eq, hf_eq, stft_toLp_eq_stftFun hg2 hf2, stftFun_eq_fourier]
  have hslice_eq : ∀ x : E,
      ∫⁻ ω : E, ‖stft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : E, ‖(ψ : E → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : E → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := fun x ↦ by
    let Φx : E → ℂ := fun t ↦ (ψ : E → ℂ) t * star ((φ : E → ℂ) (t - x))
    have hΦ1 : Integrable Φx volume := by
      have hφ_sub : MemLp (fun t : E ↦ star ((φ : E → ℂ) (t - x))) 2 volume :=
        (hg2.comp_measurePreserving (measurePreserving_sub_right volume x)).norm.mono'
          (continuous_star.comp
            (φ.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
          (.of_forall fun t ↦ by simp)
      exact hf2.integrable_mul hφ_sub
    have hΦ2 : MemLp Φx 2 volume := by
      refine (hf2.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
        (ψ.continuous.mul (continuous_star.comp
          (φ.continuous.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
        (.of_forall fun t ↦ ?_)
      have hbd : ‖(φ : E → ℂ) (t - x)‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
        simpa [pow_zero, one_mul] using SchwartzMap.norm_le_seminorm ℝ φ (t - x)
      dsimp only [Φx]
      rw [norm_mul, norm_star, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hl1 : ∫⁻ ω : E, ‖stft gLp fLp x ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ ω : E, ‖(Lp.fourierTransformₗᵢ E ℂ (hΦ2.toLp Φx) : E → ℂ) ω‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae ((hΦ1.coeFn_fourier_toLp hΦ2).mono fun ω hω ↦ ?_)
      dsimp only; rw [hstft_ft x ω]
      exact congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ (2 : ℝ)) hω.symm
    have hl2 : ∫⁻ ω : E, ‖(Lp.fourierTransformₗᵢ E ℂ (hΦ2.toLp Φx) : E → ℂ) ω‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : E, ‖(hΦ2.toLp Φx : E → ℂ) t‖ₑ ^ (2 : ℝ) := by
      have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq
        (Lp.memLp (Lp.fourierTransformₗᵢ E ℂ (hΦ2.toLp Φx)))
      have h2 := lintegral_enorm_sq_eq_ofReal_norm_sq (Lp.memLp (hΦ2.toLp Φx))
      rw [show (Lp.memLp _).toLp _ = Lp.fourierTransformₗᵢ E ℂ (hΦ2.toLp Φx) from
        Lp.ext (Lp.memLp _).coeFn_toLp] at h1
      rw [show (Lp.memLp _).toLp _ = hΦ2.toLp Φx from Lp.ext (Lp.memLp _).coeFn_toLp] at h2
      rw [(Lp.fourierTransformₗᵢ E ℂ).norm_map] at h1
      exact h1.trans h2.symm
    have hl3 : ∫⁻ t : E, ‖(hΦ2.toLp Φx : E → ℂ) t‖ₑ ^ (2 : ℝ) =
        ∫⁻ t : E, ‖(ψ : E → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : E → ℂ) (t - x)‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr_ae (hΦ2.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; simp
    rw [hl1, hl2, hl3]
  have hprod_lint : ∫⁻ p : E × E, ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    have hmeas1 : Measurable fun p : E × E ↦ ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) :=
      ((continuous_stft gLp fLp).measurable.eNorm).pow_const (2 : ℝ)
    have hmeas2 : Measurable fun p : E × E ↦
        ‖(ψ : E → ℂ) p.2‖ₑ ^ (2 : ℝ) * ‖(φ : E → ℂ) (p.2 - p.1)‖ₑ ^ (2 : ℝ) :=
      ((ψ.continuous.measurable.comp measurable_snd).eNorm.pow_const 2).mul
        ((φ.continuous.measurable.comp (measurable_snd.sub measurable_fst)).eNorm.pow_const 2)
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas1.aemeasurable]
    simp_rw [hslice_eq]
    rw [← lintegral_prod _ hmeas2.aemeasurable, lintegral_prod_symm _ hmeas2.aemeasurable]
    have hinner : ∀ t : E,
        ∫⁻ x : E, ‖(ψ : E → ℂ) t‖ₑ ^ (2 : ℝ) * ‖(φ : E → ℂ) (t - x)‖ₑ ^ (2 : ℝ) =
          ‖(ψ : E → ℂ) t‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖gLp‖ ^ 2) := fun t ↦ by
      have hm_sub : Measurable fun x : E ↦ ‖(φ : E → ℂ) (t - x)‖ₑ ^ (2 : ℝ) :=
        ((φ.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm).pow_const 2
      rw [lintegral_const_mul _ hm_sub]
      congr 1
      have hmp := (volume : Measure E).measurePreserving_sub_left t
      rw [hmp.lintegral_comp_emb (measurableEmbedding_subLeft t)
        (fun y : E ↦ ‖(φ : E → ℂ) y‖ₑ ^ (2 : ℝ)),
        lintegral_enorm_sq_eq_ofReal_norm_sq hg2, ← hg_eq]
    simp_rw [hinner]
    rw [lintegral_mul_const _ ((ψ.continuous.measurable.eNorm).pow_const 2),
      lintegral_enorm_sq_eq_ofReal_norm_sq hf2, ← ENNReal.ofReal_mul (sq_nonneg _), ← hf_eq]
  have hint : Integrable (fun p : E × E ↦ ‖stft gLp fLp p.1 p.2‖ ^ 2)
      (volume : Measure (E × E)) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    change ∫⁻ p : E × E, ‖‖stft gLp fLp p.1 p.2‖ ^ 2‖ₑ < ⊤
    have hpt : (fun p : E × E ↦ ‖‖stft gLp fLp p.1 p.2‖ ^ 2‖ₑ) =
        fun p : E × E ↦ ‖stft gLp fLp p.1 p.2‖ₑ ^ (2 : ℝ) := by
      ext p
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hpt, hprod_lint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ p : E × E, ‖stft gLp fLp p.1 p.2‖ ^ 2) =
      ENNReal.ofReal (‖fLp‖ ^ 2 * ‖gLp‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), ← hprod_lint]
    refine lintegral_congr fun p ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (by positivity)).mp hofReal

private lemma memLp_stft_limit
    (T : Lp ℂ 2 (volume : Measure E) → E × E → ℂ)
    (hsub : ∀ u v p, T (u - v) p = T u p - T v p)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ u p, ‖T u p‖ ≤ C * ‖u‖)
    (hsch : ∀ φ : 𝓢(E, ℂ),
      MemLp (T (φ.toLp 2 volume)) 2 (volume : Measure (E × E)) ∧
      (∫ p : E × E, ‖T (φ.toLp 2 volume) p‖ ^ 2) =
        C ^ 2 * ‖φ.toLp 2 (volume : Measure E)‖ ^ 2)
    (x : Lp ℂ 2 (volume : Measure E)) :
    MemLp (T x) 2 (volume : Measure (E × E)) ∧
    (∫ p : E × E, ‖T x p‖ ^ 2) = C ^ 2 * ‖x‖ ^ 2 := by
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2)
    (μ := (volume : Measure E)) ENNReal.ofNat_ne_top x
  have hex : ∀ n : ℕ, ∃ φ : 𝓢(E, ℂ),
      dist ((φ.toLp 2 (volume : Measure E))) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense
      (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ_dist using hex
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2 (volume : Measure E)) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hφ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let u : ℕ → Lp ℂ 2 (volume : Measure (E × E)) := fun n ↦
    (hsch (φ n)).1.toLp (T ((φ n).toLp 2 volume))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_lp : (φ m - φ n).toLp 2 (volume : Measure E) =
        (φ m).toLp 2 volume - (φ n).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_sub]; rfl
    have hm_lp : MemLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume := by
      simpa only [hsub_lp] using (hsch (φ m - φ n)).1
    have hsub_u : u m - u n =
        hm_lp.toLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) := Lp.ext (by
      filter_upwards [Lp.coeFn_sub (u m) (u n), (hsch (φ m)).1.coeFn_toLp,
        (hsch (φ n)).1.coeFn_toLp, hm_lp.coeFn_toLp] with p h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, hsub])
    rw [dist_eq_norm, hsub_u, Lp.norm_toLp]
    have hsq_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal ^ 2 =
        C ^ 2 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ ^ 2 := by
      rw [← Lp.norm_toLp _ hm_lp, lp_norm_sq_eq_integral_sq]
      have h_ae : (fun p ↦ ‖(hm_lp.toLp _ : E × E → ℂ) p‖ ^ 2) =ᵐ[volume]
          fun p ↦ ‖T ((φ m).toLp 2 volume - (φ n).toLp 2 volume) p‖ ^ 2 :=
        hm_lp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp]
      rw [integral_congr_ae h_ae]
      simpa only [hsub_lp] using (hsch (φ m - φ n)).2
    have hnorm_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal =
        C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ :=
      (sq_eq_sq₀ ENNReal.toReal_nonneg (mul_nonneg hC (norm_nonneg _))).mp
        (by rw [hsq_eq, mul_pow])
    rw [hnorm_eq]
    calc C * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖
        ≤ (C + 1) * dist ((φ m).toLp 2 volume) ((φ n).toLp 2 volume) := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_lim).exists_seq_tendsto_ae
  have hpt : ∀ p : E × E, Tendsto (fun n ↦ T ((φ n).toLp 2 volume) p) atTop (𝓝 (T x p)) :=
    fun p ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / (C + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← hsub]
      calc ‖T ((φ n).toLp 2 volume - x) p‖
          ≤ C * ‖(φ n).toLp 2 volume - x‖ := hbd _ _
        _ ≤ (C + 1) * dist ((φ n).toLp 2 volume) x := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hU_ae : (⇑U : E × E → ℂ) =ᵐ[volume] T x := by
    have hu_ae : ∀ k : ℕ, (⇑(u (ns k)) : E × E → ℂ) =ᵐ[volume] T ((φ (ns k)).toLp 2 volume) :=
      fun k ↦ (hsch (φ (ns k))).1.coeFn_toLp
    filter_upwards [hns_ae, ae_all_iff.mpr hu_ae] with p hp hpk
    exact tendsto_nhds_unique hp (((hpt p).comp hns_mono.tendsto_atTop).congr fun k ↦ (hpk k).symm)
  refine ⟨(Lp.memLp U).ae_eq hU_ae, ?_⟩
  have heq_n : ∀ n : ℕ, ‖u n‖ ^ 2 = C ^ 2 * ‖(φ n).toLp 2 (volume : Measure E)‖ ^ 2 := fun n ↦ by
    rw [lp_norm_sq_eq_integral_sq,
      integral_congr_ae ((hsch (φ n)).1.coeFn_toLp.mono fun p hp ↦
        congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
      (hsch (φ n)).2]
  have hnorm_U : ‖U‖ ^ 2 = C ^ 2 * ‖x‖ ^ 2 :=
    tendsto_nhds_unique (((hU_lim.norm).pow 2).congr fun n ↦ heq_n n)
      (tendsto_const_nhds.mul ((hφ_lim.norm).pow 2))
  rw [lp_norm_sq_eq_integral_sq U,
    integral_congr_ae (hU_ae.mono fun p hp ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp)] at hnorm_U
  exact hnorm_U

private lemma memLp_and_integral_stft (g f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun p : E × E ↦ stft g f p.1 p.2) 2 (volume : Measure (E × E)) ∧
      (∫ p : E × E, ‖stft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  have hleft : ∀ φ : 𝓢(E, ℂ),
      MemLp (fun p : E × E ↦ stft (φ.toLp 2 volume) f p.1 p.2) 2 volume ∧
      (∫ p : E × E, ‖stft (φ.toLp 2 volume) f p.1 p.2‖ ^ 2) =
        ‖f‖ ^ 2 * ‖φ.toLp 2 (volume : Measure E)‖ ^ 2 := fun φ ↦ by
    have := memLp_stft_limit (fun u p ↦ stft (φ.toLp 2 volume) u p.1 p.2)
      (fun u v p ↦ stft_sub_right _ u v p.1 p.2)
      ‖φ.toLp 2 (volume : Measure E)‖ (norm_nonneg _) (fun u p ↦ norm_stft_le _ u p.1 p.2)
      (fun ψ ↦ ⟨(memLp_two_iff_integrable_sq_norm
        (continuous_stft _ _).aestronglyMeasurable).mpr
        (integrable_norm_stft_sq_schwartz φ ψ).1,
        by rw [(integrable_norm_stft_sq_schwartz φ ψ).2, mul_comm]⟩) f
    rwa [mul_comm (‖φ.toLp 2 (volume : Measure E)‖ ^ 2)] at this
  exact memLp_stft_limit (fun u p ↦ stft u f p.1 p.2)
    (fun u v p ↦ stft_sub_left u v f p.1 p.2)
    ‖f‖ (norm_nonneg _) (fun u p ↦ by rw [mul_comm]; exact norm_stft_le u f p.1 p.2)
    hleft g

/-- For `g, f ∈ L²(E, ℂ)`, `stft g f` belongs to `L²(E × E, ℂ)`. -/
theorem memLp_stft (g f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun p : E × E ↦ stft g f p.1 p.2) 2 (volume : Measure (E × E)) :=
  (memLp_and_integral_stft g f).1

/-- Integrability of the spectrogram `p ↦ ‖stft g f p.1 p.2‖ ^ 2` on `E × E`. -/
theorem integrable_norm_stft_sq (g f : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ ‖stft g f p.1 p.2‖ ^ 2) (volume : Measure (E × E)) :=
  (memLp_two_iff_integrable_sq_norm (continuous_stft g f).aestronglyMeasurable).mp
    (memLp_stft g f)

/-- **Moyal's Plancherel identity** on `E × E`:
`∫ p : E × E, ‖stft g f p.1 p.2‖ ^ 2 = ‖f‖ ^ 2 * ‖g‖ ^ 2`. -/
theorem integral_norm_stft_sq (g f : Lp ℂ 2 (volume : Measure E)) :
    (∫ p : E × E, ‖stft g f p.1 p.2‖ ^ 2) = ‖f‖ ^ 2 * ‖g‖ ^ 2 :=
  (memLp_and_integral_stft g f).2

/-- Bounded linear short-time Fourier transform operator
`stftCLM g : L²(E, ℂ) →L[ℂ] L²(E × E, ℂ)` with fixed window `g ∈ L²(E, ℂ)`. -/
def stftCLM (g : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure (E × E)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_stft g f).toLp (fun p ↦ stft g f p.1 p.2)
      map_add' := fun f₁ f₂ ↦ Lp.ext (by
        filter_upwards [(memLp_stft g (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_stft g f₁).toLp _) ((memLp_stft g f₂).toLp _),
          (memLp_stft g f₁).coeFn_toLp, (memLp_stft g f₂).coeFn_toLp] with p hp hadd h₁ h₂
        rw [hp, hadd, Pi.add_apply, h₁, h₂, stft_add_right])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(memLp_stft g (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_stft g f).toLp _),
          (memLp_stft g f).coeFn_toLp] with p hp hsmul h₁
        rw [RingHom.id_apply, hp, hsmul, Pi.smul_apply, h₁, smul_eq_mul, stft_smul_right]) }
    ‖g‖
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(memLp_stft g f).toLp (fun p : E × E ↦ stft g f p.1 p.2)‖ ^ 2 =
          (‖g‖ * ‖f‖) ^ 2 := by
        rw [lp_norm_sq_eq_integral_sq,
          integral_congr_ae ((memLp_stft g f).coeFn_toLp.mono fun p hp ↦
            congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
          integral_norm_stft_sq, mul_pow, mul_comm]
      exact ((sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg g) (norm_nonneg f))).mp hsq).le)

theorem stftCLM_def (g f : Lp ℂ 2 (volume : Measure E)) :
    stftCLM g f = (memLp_stft g f).toLp (fun p ↦ stft g f p.1 p.2) := by rfl

/-- Almost-everywhere evaluation of `stftCLM`. -/
theorem coeFn_stftCLM (g f : Lp ℂ 2 (volume : Measure E)) :
    (⇑(stftCLM g f) : E × E → ℂ) =ᵐ[volume] fun p ↦ stft g f p.1 p.2 :=
  (memLp_stft g f).coeFn_toLp

/-- Exact `L²` norm identity `‖stftCLM g f‖ = ‖g‖ * ‖f‖`. -/
@[simp, grind =]
theorem norm_stftCLM_apply (g f : Lp ℂ 2 (volume : Measure E)) :
    ‖stftCLM g f‖ = ‖g‖ * ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg g) (norm_nonneg f))).mp ?_
  rw [lp_norm_sq_eq_integral_sq,
    integral_congr_ae ((coeFn_stftCLM g f).mono fun p hp ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hp),
    integral_norm_stft_sq, mul_pow, mul_comm]

/-- Linear isometry `L²(E, ℂ) →ₗᵢ[ℂ] L²(E × E, ℂ)` induced by a unit-norm window `‖g‖ = 1`. -/
def stftIsometry {g : Lp ℂ 2 (volume : Measure E)} (hg : ‖g‖ = 1) :
    Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (E × E)) where
  toLinearMap := (stftCLM g).toLinearMap
  norm_map' f := by simp [hg]

theorem stftIsometry_def {g : Lp ℂ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    stftIsometry hg f = stftCLM g f := by rfl

@[simp, grind =]
theorem stftIsometry_apply {g : Lp ℂ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    stftIsometry hg f = stftCLM g f := by rfl

/-- Integrability of `p ↦ stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2)` on `E × E`. -/
theorem integrable_stft_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun p : E × E ↦ stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2))
      (volume : Measure (E × E)) :=
  (L2.integrable_inner (𝕜 := ℂ) (stftCLM g₂ f₂) (stftCLM g₁ f₁)).congr (by
    filter_upwards [coeFn_stftCLM g₁ f₁, coeFn_stftCLM g₂ f₂] with p h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply])

private lemma complex_polarization {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B₁ B₂ : V → V → ℂ)
    (h₁_add_l : ∀ x y z, B₁ (x + y) z = B₁ x z + B₁ y z)
    (h₁_add_r : ∀ x y z, B₁ x (y + z) = B₁ x y + B₁ x z)
    (h₁_smul_l : ∀ (c : ℂ) x y, B₁ (c • x) y = star c * B₁ x y)
    (h₁_smul_r : ∀ (c : ℂ) x y, B₁ x (c • y) = c * B₁ x y)
    (h₂_add_l : ∀ x y z, B₂ (x + y) z = B₂ x z + B₂ y z)
    (h₂_add_r : ∀ x y z, B₂ x (y + z) = B₂ x y + B₂ x z)
    (h₂_smul_l : ∀ (c : ℂ) x y, B₂ (c • x) y = star c * B₂ x y)
    (h₂_smul_r : ∀ (c : ℂ) x y, B₂ x (c • y) = c * B₂ x y)
    (hdiag : ∀ x, B₁ x x = B₂ x x) (x y : V) : B₁ x y = B₂ x y := by
  have expand : ∀ (B : V → V → ℂ)
      (ha_l : ∀ a b c, B (a + b) c = B a c + B b c)
      (ha_r : ∀ a b c, B a (b + c) = B a b + B a c)
      (hs_l : ∀ (c : ℂ) a b, B (c • a) b = star c * B a b)
      (hs_r : ∀ (c : ℂ) a b, B a (c • b) = c * B a b),
      4 * B x y = B (x + y) (x + y) - B (x - y) (x - y) +
        (-Complex.I) * B (x + Complex.I • y) (x + Complex.I • y) -
        (-Complex.I) * B (x - Complex.I • y) (x - Complex.I • y) := by
    intro B ha_l ha_r hs_l hs_r
    have hsub_l : ∀ a b c, B (a - b) c = B a c - B b c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_l, ← neg_one_smul ℂ b, hs_l]; simp [sub_eq_add_neg]
    have hsub_r : ∀ a b c, B a (b - c) = B a b - B a c := fun a b c ↦ by
      rw [sub_eq_add_neg, ha_r, ← neg_one_smul ℂ c, hs_r]; simp [sub_eq_add_neg]
    simp only [ha_l, ha_r, hsub_l, hsub_r, hs_l, hs_r, Complex.star_def, Complex.conj_I]
    linear_combination (2 * B x y - 2 * B y x) * Complex.I_sq
  have h1 := expand B₁ h₁_add_l h₁_add_r h₁_smul_l h₁_smul_r
  have h2 := expand B₂ h₂_add_l h₂_add_r h₂_smul_l h₂_smul_r
  rw [hdiag, hdiag, hdiag, hdiag] at h1
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (h1.trans h2.symm)

/-- Polarized `L²(E × E)` inner product identity for `stftCLM`:
`⟪stftCLM g₂ f₂, stftCLM g₁ f₁⟫_ℂ = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ`. -/
theorem inner_stftCLM (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) :
    ⟪stftCLM g₂ f₂, stftCLM g₁ f₁⟫_ℂ = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  have hS_add_l : ∀ u v f : Lp ℂ 2 (volume : Measure E),
      stftCLM (u + v) f = stftCLM u f + stftCLM v f := fun u v f ↦
    Lp.ext (by
      filter_upwards [coeFn_stftCLM (u + v) f, Lp.coeFn_add (stftCLM u f) (stftCLM v f),
        coeFn_stftCLM u f, coeFn_stftCLM v f] with p h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4, stft_add_left])
  have hS_smul_l : ∀ (c : ℂ) (u f : Lp ℂ 2 (volume : Measure E)),
      stftCLM (c • u) f = star c • stftCLM u f := fun c u f ↦
    Lp.ext (by
      filter_upwards [coeFn_stftCLM (c • u) f, Lp.coeFn_smul (star c) (stftCLM u f),
        coeFn_stftCLM u f] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, stft_smul_left])
  have hdiag_f : ∀ g f : Lp ℂ 2 (volume : Measure E),
      ⟪stftCLM g f, stftCLM g f⟫_ℂ = ⟪f, f⟫_ℂ * ⟪g, g⟫_ℂ := fun g f ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      norm_stftCLM_apply]
    push_cast; ring
  have hfixed_g : ∀ g u v : Lp ℂ 2 (volume : Measure E),
      ⟪stftCLM g u, stftCLM g v⟫_ℂ = ⟪u, v⟫_ℂ * ⟪g, g⟫_ℂ := fun g u v ↦
    complex_polarization (fun x y ↦ ⟪stftCLM g x, stftCLM g y⟫_ℂ)
      (fun x y ↦ ⟪x, y⟫_ℂ * ⟪g, g⟫_ℂ)
      (fun x y z ↦ by rw [map_add, inner_add_left])
      (fun x y z ↦ by rw [map_add, inner_add_right])
      (fun c x y ↦ by rw [map_smul, inner_smul_left, starRingEnd_apply])
      (fun c x y ↦ by rw [map_smul, inner_smul_right])
      (fun x y z ↦ by rw [inner_add_left, add_mul])
      (fun x y z ↦ by rw [inner_add_right, add_mul])
      (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_assoc])
      (fun c x y ↦ by rw [inner_smul_right, mul_assoc])
      (hdiag_f g) u v
  exact complex_polarization (fun x y ↦ ⟪stftCLM y f₂, stftCLM x f₁⟫_ℂ)
    (fun x y ↦ ⟪f₂, f₁⟫_ℂ * ⟪x, y⟫_ℂ)
    (fun x y z ↦ by rw [hS_add_l, inner_add_right])
    (fun x y z ↦ by rw [hS_add_l, inner_add_left])
    (fun c x y ↦ by rw [hS_smul_l, inner_smul_right])
    (fun c x y ↦ by rw [hS_smul_l, inner_smul_left, starRingEnd_apply, star_star])
    (fun x y z ↦ by rw [inner_add_left, mul_add])
    (fun x y z ↦ by rw [inner_add_right, mul_add])
    (fun c x y ↦ by rw [inner_smul_left, starRingEnd_apply, mul_left_comm])
    (fun c x y ↦ by rw [inner_smul_right, mul_left_comm])
    (fun g ↦ hfixed_g g f₂ f₁) g₁ g₂

/-- **Moyal's orthogonality relation** on `E × E`:
`∫ p : E × E, stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2) = ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ`. -/
theorem integral_stft_mul_star (g₁ f₁ g₂ f₂ : Lp ℂ 2 (volume : Measure E)) :
    (∫ p : E × E, stft g₁ f₁ p.1 p.2 * star (stft g₂ f₂ p.1 p.2)) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  rw [← inner_stftCLM g₁ f₁ g₂ f₂, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stftCLM g₁ f₁, coeFn_stftCLM g₂ f₂] with p h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply]

end Moyal

/-! ### Continuous STFT synthesis, reproducing kernel, and pointwise reconstruction -/

section Inversion

section JointCont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_timeFreqShiftFun_joint {γ : E → ℂ} (hγ : Continuous γ) :
    Continuous fun q : (E × E) × E ↦ timeFreqShiftFun q.1.1 q.1.2 γ q.2 := by
  have hexp : Continuous fun q : (E × E) × E ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪q.2, q.1.2⟫_ℝ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_snd.inner (continuous_snd.comp continuous_fst))))
  exact (hexp.mul (hγ.comp (continuous_snd.sub (continuous_fst.comp continuous_fst)))).congr
    fun q ↦ (timeFreqShiftFun_apply q.1.1 q.1.2 γ q.2).symm

private lemma star_exp_neg_two_pi_I_inner' (x ω : E) :
    star (Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ω⟫_ℝ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

end JointCont

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Hilbert-space STFT synthesis operator `stftSynthesis γ = (stftCLM γ)†` mapping
`L²(E × E, ℂ)` boundedly into `L²(E, ℂ)`. -/
def stftSynthesis (γ : Lp ℂ 2 (volume : Measure E)) :
    Lp ℂ 2 (volume : Measure (E × E)) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (stftCLM γ).adjoint

theorem stftSynthesis_def (γ : Lp ℂ 2 (volume : Measure E)) :
    stftSynthesis γ = (stftCLM γ).adjoint := by rfl

/-- Weak characterization of `stftSynthesis γ F` against any test vector `h ∈ L²(E, ℂ)`. -/
theorem inner_stftSynthesis_right (γ : Lp ℂ 2 (volume : Measure E))
    (F : Lp ℂ 2 (volume : Measure (E × E))) (h : Lp ℂ 2 (volume : Measure E)) :
    ⟪h, stftSynthesis γ F⟫_ℂ = ⟪stftCLM γ h, F⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (stftCLM γ) h F

/-- Integral formula for the `L²(E)` pairing with `stftSynthesis γ F`. -/
theorem inner_stftSynthesis_eq_integral (γ : Lp ℂ 2 (volume : Measure E))
    (F : Lp ℂ 2 (volume : Measure (E × E))) (h : Lp ℂ 2 (volume : Measure E)) :
    ⟪h, stftSynthesis γ F⟫_ℂ =
      ∫ p : E × E, (F : E × E → ℂ) p * star (stft γ h p.1 p.2) := by
  rw [inner_stftSynthesis_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stftCLM γ h] with p hp
  rw [hp, RCLike.inner_apply, starRingEnd_apply]

/-- Operator-norm bound `‖stftSynthesis γ‖ ≤ ‖γ‖`. -/
theorem norm_stftSynthesis_le (γ : Lp ℂ 2 (volume : Measure E)) :
    ‖stftSynthesis γ‖ ≤ ‖γ‖ := by
  rw [stftSynthesis_def, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg γ) fun f ↦
    (norm_stftCLM_apply γ f).le

/-- **Continuous STFT resolution of the identity**:
`stftSynthesis γ (stftCLM g f) = ⟪g, γ⟫_ℂ • f` for all `g, γ, f ∈ L²(E, ℂ)`. -/
@[simp, grind =]
theorem stftSynthesis_stftCLM_apply (g γ f : Lp ℂ 2 (volume : Measure E)) :
    stftSynthesis γ (stftCLM g f) = ⟪g, γ⟫_ℂ • f := by
  apply ext_inner_left ℂ
  intro h
  rw [inner_stftSynthesis_right, inner_stftCLM, inner_smul_right, mul_comm]

/-- Operator-level resolution of the identity `(stftSynthesis γ) ∘L (stftCLM g) = ⟪g, γ⟫_ℂ • id`. -/
theorem stftSynthesis_comp_stftCLM (g γ : Lp ℂ 2 (volume : Measure E)) :
    (stftSynthesis γ).comp (stftCLM g) =
      ⟪g, γ⟫_ℂ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure E)) :=
  ContinuousLinearMap.ext fun f ↦ stftSynthesis_stftCLM_apply g γ f

/-- **Two-window continuous STFT inversion** in `L²(E, ℂ)` whenever `⟪g, γ⟫_ℂ ≠ 0`. -/
theorem stftSynthesis_stftCLM_inv {g γ : Lp ℂ 2 (volume : Measure E)} (hinner : ⟪g, γ⟫_ℂ ≠ 0)
    (f : Lp ℂ 2 (volume : Measure E)) :
    (⟪g, γ⟫_ℂ)⁻¹ • stftSynthesis γ (stftCLM g f) = f := by
  rw [stftSynthesis_stftCLM_apply, inv_smul_smul₀ hinner]

/-- Canonical single-window STFT inversion for a unit-norm window `‖g‖ = 1`. -/
theorem stftSynthesis_stftCLM_of_norm_eq_one {g : Lp ℂ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (f : Lp ℂ 2 (volume : Measure E)) :
    stftSynthesis g (stftCLM g f) = f := by
  rw [stftSynthesis_stftCLM_apply, inner_self_eq_norm_sq_to_K, hg]; simp

/-- **Reproducing kernel formula** for the short-time Fourier transform on `E × E`:
when `⟪g, γ⟫_ℂ ≠ 0`, `V_η f(x, ω)` is reproduced by integrating `V_g f` against the phase-space
kernel `p ↦ ⟪M_ω T_x η, M_{p.2} T_{p.1} γ⟫_ℂ`. -/
theorem stft_reproducing {g γ : Lp ℂ 2 (volume : Measure E)} (hinner : ⟪g, γ⟫_ℂ ≠ 0)
    (η f : Lp ℂ 2 (volume : Measure E)) (x ω : E) :
    stft η f x ω =
      (⟪g, γ⟫_ℂ)⁻¹ * ∫ p : E × E,
        stft g f p.1 p.2 * ⟪timeFreqShiftLp x ω η, timeFreqShiftLp p.1 p.2 γ⟫_ℂ := by
  have heq : (fun p : E × E ↦
      stft g f p.1 p.2 * ⟪timeFreqShiftLp x ω η, timeFreqShiftLp p.1 p.2 γ⟫_ℂ) =
      fun p ↦ stft g f p.1 p.2 * star (stft γ (timeFreqShiftLp x ω η) p.1 p.2) := by
    funext p; rw [stft_apply γ, ← inner_conj_symm (timeFreqShiftLp x ω η), starRingEnd_apply]
  rw [heq, integral_stft_mul_star, ← stft_apply, mul_comm (stft η f x ω),
    inv_mul_cancel_left₀ hinner]

/-- Pointwise Bochner synthesis integral
`stftSynthesisFun γ F t = ∫ p : E × E, F p * (M_{p.2} T_{p.1} γ)(t)`. -/
def stftSynthesisFun (γ : E → ℂ) (F : E × E → ℂ) (t : E) : ℂ :=
  ∫ p : E × E, F p * timeFreqShiftFun p.1 p.2 γ t

theorem stftSynthesisFun_def (γ : E → ℂ) (F : E × E → ℂ) (t : E) :
    stftSynthesisFun γ F t = ∫ p : E × E, F p * timeFreqShiftFun p.1 p.2 γ t := by rfl

@[simp, grind =]
theorem stftSynthesisFun_apply (γ : E → ℂ) (F : E × E → ℂ) (t : E) :
    stftSynthesisFun γ F t = ∫ p : E × E, F p * timeFreqShiftFun p.1 p.2 γ t := by rfl

/-- Continuity of `stftSynthesisFun γ F` when `F ∈ L¹(E × E)` and `γ` is bounded and continuous. -/
theorem continuous_stftSynthesisFun {γ : E → ℂ} (hγ_cont : Continuous γ)
    (hγ_bdd : ∃ C : ℝ, ∀ u : E, ‖γ u‖ ≤ C) {F : E × E → ℂ}
    (hF : Integrable F (volume : Measure (E × E))) :
    Continuous (stftSynthesisFun γ F) := by
  obtain ⟨C, hC⟩ := hγ_bdd
  refine continuous_of_dominated
    (fun t ↦ hF.aestronglyMeasurable.mul
      ((continuous_timeFreqShiftFun_joint hγ_cont).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun t ↦ .of_forall fun p ↦ ?_)
    (hF.norm.mul_const C)
    (.of_forall fun p ↦ continuous_const.mul
      ((continuous_timeFreqShiftFun_joint hγ_cont).comp
        (continuous_const.prodMk continuous_id)))
  rw [norm_mul, norm_timeFreqShiftFun_apply]
  exact mul_le_mul_of_nonneg_left (hC (t - p.1)) (norm_nonneg _)

/-- **Pointwise a.e. STFT reconstruction** for `stft g f ∈ L¹(E × E)` and a bounded continuous
synthesis window `γ ∈ L²(E)`:
`stftSynthesisFun γ (stft g f) =ᵐ[volume] ⟪g, γ⟫_ℂ • f`. -/
theorem stftSynthesisFun_stft_ae_eq {g f : Lp ℂ 2 (volume : Measure E)} {γ : E → ℂ}
    (hγ2 : MemLp γ 2 (volume : Measure E)) (hγ_cont : Continuous γ)
    (hγ_bdd : ∃ C : ℝ, ∀ u : E, ‖γ u‖ ≤ C)
    (hint : Integrable (fun p : E × E ↦ stft g f p.1 p.2) (volume : Measure (E × E))) :
    stftSynthesisFun γ (fun p ↦ stft g f p.1 p.2) =ᵐ[volume]
      ⇑(⟪g, hγ2.toLp γ⟫_ℂ • f) := by
  let F : E × E → ℂ := fun p ↦ stft g f p.1 p.2
  obtain ⟨C, hC⟩ := hγ_bdd
  have hcont_syn : Continuous (stftSynthesisFun γ F) :=
    continuous_stftSynthesisFun hγ_cont ⟨C, hC⟩ hint
  have hbdd_syn : ∀ t : E, ‖stftSynthesisFun γ F t‖ ≤ (∫ p : E × E, ‖F p‖) * C := by
    intro t
    rw [stftSynthesisFun_apply, ← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hint.norm.mul_const C)
      (.of_forall fun p ↦ by
        dsimp only
        rw [norm_mul, norm_timeFreqShiftFun_apply]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)))
  have hint_rhs : ∀ s : Set E, MeasurableSet s → volume s < ∞ →
      IntegrableOn (⇑(⟪g, hγ2.toLp γ⟫_ℂ • f)) s volume := by
    intro s hs hμs
    let χs : Lp ℂ 2 (volume : Measure E) :=
      (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr hμs.ne)).toLp
        (s.indicator fun _ ↦ 1)
    rw [← integrable_indicator_iff hs]
    refine (L2.integrable_inner (𝕜 := ℂ) χs (⟪g, hγ2.toLp γ⟫_ℂ • f)).congr ?_
    filter_upwards [(memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ)
      (Or.inr hμs.ne)).coeFn_toLp] with t ht
    change ⟪(χs : E → ℂ) t, (⟪g, hγ2.toLp γ⟫_ℂ • f : Lp ℂ 2 volume) t⟫_ℂ =
      s.indicator (fun u ↦ (⟪g, hγ2.toLp γ⟫_ℂ • f : Lp ℂ 2 volume) u) t
    rw [ht, RCLike.inner_apply, starRingEnd_apply]
    by_cases hts : t ∈ s <;> simp [hts]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμs ↦ (integrableOn_const (C := (∫ p : E × E, ‖F p‖) * C) hμs.ne).mono'
      hcont_syn.aestronglyMeasurable.restrict (.of_forall hbdd_syn))
    hint_rhs
    fun s hs hμs ↦ ?_
  let χFun : E → ℂ := s.indicator fun _ ↦ 1
  have hχ_int : Integrable χFun volume := (integrableOn_const hμs.ne).integrable_indicator hs
  have hχ_mem : MemLp χFun 2 volume :=
    memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hμs.ne)
  let χ : Lp ℂ 2 (volume : Measure E) := hχ_mem.toLp χFun
  let K : (E × E) × E → ℂ := fun q ↦ χFun q.2 * (F q.1 * timeFreqShiftFun q.1.1 q.1.2 γ q.2)
  have hK_meas : AEStronglyMeasurable K ((volume : Measure (E × E)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hχ_int.aestronglyMeasurable.comp_snd).mul
      ((hint.aestronglyMeasurable.comp_fst).mul
        (continuous_timeFreqShiftFun_joint hγ_cont).aestronglyMeasurable)
  have hF_int_prod : Integrable F (volume : Measure (E × E)) := hint
  have hK_int : Integrable K ((volume : Measure (E × E)).prod volume) := by
    refine ((hF_int_prod.norm.mul_const C).mul_prod hχ_int.norm).mono' hK_meas
      (.of_forall fun q ↦ ?_)
    dsimp only [K]
    rw [norm_mul, norm_mul, norm_timeFreqShiftFun_apply]
    calc ‖χFun q.2‖ * (‖F q.1‖ * ‖γ (q.2 - q.1.1)‖)
        ≤ ‖χFun q.2‖ * (‖F q.1‖ * C) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖F q.1‖ * C * ‖χFun q.2‖ := mul_comm _ _
  have hLHS : ∫ t in s, stftSynthesisFun γ F t = ∫ t : E, ∫ p : E × E, K (p, t) := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [K]
    rw [integral_const_mul, ← stftSynthesisFun_apply]
    by_cases ht : t ∈ s <;> simp [χFun, ht]
  have hslice_p : ∀ p : E × E,
      (∫ t : E, K (p, t)) = F p * star (stft (hγ2.toLp γ) χ p.1 p.2) := by
    intro p
    have hK_eq : (fun t : E ↦ K (p, t)) =
        fun t ↦ F p * (χFun t * timeFreqShiftFun p.1 p.2 γ t) := by
      funext t; dsimp only [K]; ring
    rw [hK_eq, integral_const_mul]
    congr 1
    rw [stft_toLp_eq_stftFun hγ2 hχ_mem, stftFun_apply, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hχ_star : star (χFun t) = χFun t := by
      by_cases ht : t ∈ s <;> simp [χFun, ht]
    rw [starRingEnd_apply, star_mul', star_mul', starRingEnd_apply, star_star, hχ_star,
      star_exp_neg_two_pi_I_inner', timeFreqShiftFun_apply]
    ring
  have hRHS : ∫ t in s, (⟪g, hγ2.toLp γ⟫_ℂ • f : Lp ℂ 2 (volume : Measure E)) t =
      ⟪χ, ⟪g, hγ2.toLp γ⟫_ℂ • f⟫_ℂ := by
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hχ_mem.coeFn_toLp] with t ht
    change s.indicator (fun u ↦ (⟪g, hγ2.toLp γ⟫_ℂ • f : Lp ℂ 2 volume) u) t =
      ⟪(χ : E → ℂ) t, (⟪g, hγ2.toLp γ⟫_ℂ • f : Lp ℂ 2 volume) t⟫_ℂ
    rw [ht, RCLike.inner_apply, starRingEnd_apply]
    by_cases hts : t ∈ s <;> simp [χFun, hts]
  rw [hLHS, ← integral_prod_symm K hK_int, integral_prod K hK_int]
  simp_rw [hslice_p]
  rw [show (∫ p : E × E, F p * star (stft (hγ2.toLp γ) χ p.1 p.2)) =
    ⟪χ, f⟫_ℂ * ⟪g, hγ2.toLp γ⟫_ℂ from integral_stft_mul_star g f (hγ2.toLp γ) χ,
    hRHS, inner_smul_right, mul_comm]

/-- **Everywhere pointwise continuous STFT reconstruction**: if `f₀ : E → ℂ` is continuous and
square-integrable, `stft g (hf₀.toLp f₀) ∈ L¹(E × E)`, `γ` is bounded, continuous, and in `L²(E)`,
and `⟪g, hγ2.toLp γ⟫_ℂ ≠ 0`, then the normalized synthesis integral equals `f₀ t` at every `t : E`.
-/
theorem stftSynthesisFun_stft_eq_of_continuous {g : Lp ℂ 2 (volume : Measure E)}
    {f₀ γ : E → ℂ} (hf₀ : MemLp f₀ 2 (volume : Measure E)) (hf₀_cont : Continuous f₀)
    (hγ2 : MemLp γ 2 (volume : Measure E)) (hγ_cont : Continuous γ)
    (hγ_bdd : ∃ C : ℝ, ∀ u : E, ‖γ u‖ ≤ C) (hinner : ⟪g, hγ2.toLp γ⟫_ℂ ≠ 0)
    (hint : Integrable (fun p : E × E ↦ stft g (hf₀.toLp f₀) p.1 p.2)
      (volume : Measure (E × E))) (t : E) :
    (⟪g, hγ2.toLp γ⟫_ℂ)⁻¹ *
      stftSynthesisFun γ (fun p ↦ stft g (hf₀.toLp f₀) p.1 p.2) t = f₀ t := by
  have hae : (fun u : E ↦ (⟪g, hγ2.toLp γ⟫_ℂ)⁻¹ *
      stftSynthesisFun γ (fun p ↦ stft g (hf₀.toLp f₀) p.1 p.2) u) =ᵐ[volume] f₀ := by
    filter_upwards [stftSynthesisFun_stft_ae_eq hγ2 hγ_cont hγ_bdd hint,
      Lp.coeFn_smul ⟪g, hγ2.toLp γ⟫_ℂ (hf₀.toLp f₀), hf₀.coeFn_toLp] with u hu hsmul hf
    rw [hu, hsmul, Pi.smul_apply, smul_eq_mul, hf, inv_mul_cancel_left₀ hinner]
  have hcont_lhs : Continuous fun u : E ↦ (⟪g, hγ2.toLp γ⟫_ℂ)⁻¹ *
      stftSynthesisFun γ (fun p ↦ stft g (hf₀.toLp f₀) p.1 p.2) u :=
    continuous_const.mul (continuous_stftSynthesisFun hγ_cont hγ_bdd hint)
  exact congrFun ((hcont_lhs.ae_eq_iff_eq volume hf₀_cont).mp hae) t

end Inversion

end Gabor.Euclidean
