module

public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.UpperGradientSobolev

import PaperLib.Geometry.Riemannian.UpperGradientChart
import PaperLib.Geometry.Riemannian.UpperGradientLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Newton–Sobolev and Manifold `W^{1,p}` Equivalence and Minimal Weak Upper Gradients

This module completes the equivalence between the Newton–Sobolev space `N^{1,p}(M, d_g, dV_g)`
and the manifold Sobolev space `W^{1,p}(M)` (`TauCeti.Manifold.HasWeakMGradientLp`) on
compact boundaryless `C¹` Riemannian manifolds `(M, g)` for every exponent `1 ≤ p`, and
identifies the minimal `p`-weak upper gradient with the Riemannian norm of the weak gradient.

## Main declarations

* `RiemannianManifold.norm_mgradient_le_ae_of_isWeakUpperGradient`,
  `RiemannianManifold.isMinimalWeakUpperGradient_norm_mgradient`:
  for `1 ≤ p` and `C¹` functions `f : M → ℝ`, `‖mgradient I f‖ₑ` is the minimal `p`-weak upper
  gradient of `f`.
* `RiemannianManifold.exists_ae_eq_isMinimalWeakUpperGradient_of_hasWeakMGradientLp`,
  `RiemannianManifold.isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous`:
  for `1 ≤ p` and `HasWeakMGradientLp I p u g`, `u` admits a `dV`-a.e. representative (and `u`
  itself when `u` is continuous) whose minimal `p`-weak upper gradient is `‖g‖ₑ`.
* `RiemannianManifold.exists_hasWeakMGradientLp_and_isMinimalWeakUpperGradient_of_memNewtonSobolev`:
  for `1 ≤ p`, every Newton–Sobolev function `u ∈ N^{1,p}(M)` has a manifold weak `W^{1,p}`
  gradient `g` whose Riemannian norm `‖g‖ₑ` is the minimal `p`-weak upper gradient of `u`.
* `RiemannianManifold.exists_ae_eq_memNewtonSobolev_iff_exists_hasWeakMGradientLp`,
  `RiemannianManifold.memNewtonSobolev_iff_exists_hasWeakMGradientLp_of_continuous`:
  exact equivalence between `N^{1,p}(M)` (up to `dV`-a.e. equivalence, and literally for continuous
  functions) and `W^{1,p}(M)` for every `1 ≤ p`.
* `RiemannianManifold.exists_minimalWeakUpperGradient_witness_flatTorus3`:
  concrete non-degenerate witness on the flat `3`-torus `UnitAddTorus (Fin 3)` at `p = 2`.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti.Manifold
  RiemannianManifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace RiemannianManifold

/-! ### 1. Uniqueness of weak `W^{1,p}` gradients via local weak line derivatives -/

section WeakGradUniqueness

private lemma ae_tendsto_zero_of_lintegral_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp0 : 0 < p) {f : ℕ → α → ℝ} (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_m : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (f k x) ^ p) μ)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbd : ∀ k, ∫⁻ x, ENNReal.ofReal (f k x) ^ p ∂μ ≤ C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 0) := by
  have htsum : ∫⁻ x, ∑' k, ENNReal.ofReal (f k x) ^ p ∂μ < ⊤ := by
    rw [lintegral_tsum hf_m]
    calc ∑' k, ∫⁻ x, ENNReal.ofReal (f k x) ^ p ∂μ
        ≤ ∑' k, C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := tsum_le_tsum hbd
      _ = C * ∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top hC.lt_top <| by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
          exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf_m) htsum.ne] with x hx
  have ht0 : Tendsto (fun k ↦ ENNReal.ofReal (f k x) ^ p) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (half_pos hε)) ENNReal.ofReal_ne_top
  have hδ_lt : ENNReal.ofReal (ε / 2) ^ p < ENNReal.ofReal ε ^ p :=
    ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)) hp0
  obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.1 ht0) (ENNReal.ofReal (ε / 2) ^ p) hδ_pos
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn k x)]
  by_contra hge; push Not at hge
  have h1 : ENNReal.ofReal ε ^ p ≤ ENNReal.ofReal (f k x) ^ p :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hp0.le
  exact (h1.trans (hK k hk)).not_gt hδ_lt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private lemma hasWeakMGradientLp_congr_ae {p : ℝ} {u₁ u₂ : M → ℝ}
    {g : (x : M) → TangentSpace I x} (hu : u₁ =ᵐ[TauCeti.riemannianVolume I M] u₂)
    (h : HasWeakMGradientLp I p u₁ g) : HasWeakMGradientLp I p u₂ g := by
  obtain ⟨hu_lp, hg_lp, uSeq, hc1, hiu, hig, htu, htg⟩ := (hasWeakMGradientLp_iff I p u₁ g).1 h
  refine (hasWeakMGradientLp_iff I p u₂ g).2 ⟨hu_lp.ae_eq hu, hg_lp, uSeq, hc1, ?_, hig, ?_, htg⟩
  · intro k
    refine (hiu k).congr ?_
    filter_upwards [hu] with x hx; rw [hx]
  · refine htu.congr fun k ↦ integral_congr_ae ?_
    filter_upwards [hu] with x hx; rw [hx]

private lemma hasWeakMGradientLp_chartBall_weakLineDeriv {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g)
    (α : M) {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hball : closure (Metric.ball z₀ (2 * r)) ⊆ chartEuclidTarget (I := I) α)
    {e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (he : ‖e‖ = 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨Metric.ball z₀ r, isOpen_ball⟩
    TauCeti.HasWeakLineDerivOn volume Ω (fun z ↦ u (chartEuclidParam (I := I) α z))
      (fun z ↦ inner ℝ (g (chartEuclidParam (I := I) α z)) (chartEuclidDeriv (I := I) α z e)) e :=
  by
  intro Ω
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let dV := TauCeti.riemannianVolume I M
  let Φ := chartEuclidParam (I := I) α
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have h2r_cpt : IsCompact (closure (Metric.ball z₀ (2 * r))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have h2r_t : Metric.ball z₀ (2 * r) ⊆ chartEuclidTarget (I := I) α := subset_closure.trans hball
  have hr_sub : Metric.ball z₀ r ⊆ Metric.ball z₀ (2 * r) := Metric.ball_subset_ball (by linarith)
  obtain ⟨m_ρ, hm_ρ, _, _, C_v, hCv_pos, _, _, hρ_bd, hfwd_bd, _⟩ :=
    exists_chartEuclidParam_bounds (I := I) α h2r_cpt hball
  obtain ⟨hu_lp, hg_lp, uSeq, hc1, hiu, hig, htu, htg⟩ := (hasWeakMGradientLp_iff I p u g).1 h
  have hex_sub (k : ℕ) : ∃ n : ℕ,
      ∫ x, ‖mgradient I (uSeq n) x - g x‖ ^ p ∂dV < (2 : ℝ)⁻¹ ^ k ∧
      ∫ x, |uSeq n x - u x| ^ p ∂dV < (2 : ℝ)⁻¹ ^ k := by
    have h1 := htg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k))
    have h2 := htu.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k))
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact ⟨n, hn1, hn2⟩
  choose sub hsub_g hsub_u using hex_sub
  have hg_lint (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal ‖mgradient I (uSeq (sub k)) x - g x‖ ^ p ∂dV ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    have h1 := integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (hig (sub k)).aestronglyMeasurable
    have heq : (fun x ↦ ENNReal.ofReal (‖mgradient I (uSeq (sub k)) x - g x‖ ^ p)) =
        fun x ↦ ENNReal.ofReal ‖mgradient I (uSeq (sub k)) x - g x‖ ^ p :=
      funext fun x ↦ (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm
    rw [heq] at h1
    have hlt : ∫⁻ x, ENNReal.ofReal ‖mgradient I (uSeq (sub k)) x - g x‖ ^ p ∂dV < ⊤ := by
      have hfin := (hig (sub k)).2
      rw [HasFiniteIntegral] at hfin
      have hfn : (fun x ↦ ENNReal.ofReal ‖mgradient I (uSeq (sub k)) x - g x‖ ^ p) =
          fun x ↦ ‖‖mgradient I (uSeq (sub k)) x - g x‖ ^ p‖ₑ := funext fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hfn]; exact hfin
    rw [← ENNReal.ofReal_toReal hlt.ne, ← h1]
    exact ENNReal.ofReal_le_ofReal (hsub_g k).le
  have hsub_ae : ∀ᵐ x ∂dV, Tendsto (fun k ↦ ‖mgradient I (uSeq (sub k)) x - g x‖) atTop (𝓝 0) :=
    ae_tendsto_zero_of_lintegral_rpow_le hp0 (fun _ _ ↦ norm_nonneg _)
      (fun k ↦ by
        have h1 := (hig (sub k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
        refine h1.congr (Eventually.of_forall fun x ↦ ?_)
        exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le).symm)
      ENNReal.one_ne_top (fun k ↦ by simpa only [one_mul] using hg_lint k)
  have hsub_ae_Ω : ∀ᵐ z ∂(volume.restrict (Ω : Set F)),
      Tendsto (fun k ↦ ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖) atTop (𝓝 0) :=
    ae_restrict_of_ae_restrict_of_subset hr_sub
      (ae_chartEuclidParam_of_ae (I := I) α isOpen_ball h2r_cpt hball hsub_ae)
  have hvk_inner_cont (k : ℕ) : ContinuousOn
      (fun z ↦ inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e))
      (Ω : Set F) := by
    have hcomp_c1 : ContDiffOn ℝ 1 (uSeq (sub k) ∘ Φ) (chartEuclidTarget (I := I) α) :=
      contMDiffOn_iff_contDiffOn.1
        ((hc1 (sub k)).comp_contMDiffOn (contMDiffOn_chartEuclidParam (I := I) α))
    have hcont : ContinuousOn (fun z ↦ fderiv ℝ (uSeq (sub k) ∘ Φ) z e) (Ω : Set F) :=
      ((hcomp_c1.continuousOn_fderiv_of_isOpen (isOpen_chartEuclidTarget (I := I) α) le_rfl).mono
        (hr_sub.trans h2r_t)).clm_apply continuousOn_const
    refine hcont.congr fun z hz ↦ ?_
    have hz_t : z ∈ chartEuclidTarget (I := I) α := h2r_t (hr_sub hz)
    rw [mgradient_eq_liftChartGrad (I := I) α hz_t ((hc1 (sub k)).mdifferentiable one_ne_zero _),
      inner_liftChartGrad_chartEuclidDeriv (I := I) α hz_t]
    simp [_root_.gradient, InnerProductSpace.toDual_symm_apply]; rfl
  have hg_loc_aesm : AEStronglyMeasurable
      (fun z ↦ inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e))
      (volume.restrict (Ω : Set F)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hvk_inner_cont k).aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [hsub_ae_Ω, ae_restrict_mem isOpen_ball.measurableSet] with z hz hmem
    have hle : ∀ k, |inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) -
        inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)| ≤
        C_v * ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ := fun k ↦ by
      rw [← inner_sub_left]
      have h1 := abs_real_inner_le_norm (mgradient I (uSeq (sub k)) (Φ z) - g (Φ z))
        (chartEuclidDeriv (I := I) α z e)
      have h2 := hfwd_bd z (subset_closure (hr_sub hmem)) e; rw [he, mul_one] at h2
      calc _ ≤ ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ *
              ‖chartEuclidDeriv (I := I) α z e‖ := h1
        _ ≤ ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ * C_v :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = C_v * ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ := mul_comm _ _
    exact tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using hle k)
        (by simpa only [mul_zero] using hz.const_mul C_v)
  have hu_loc_aesm : AEStronglyMeasurable (fun z ↦ u (Φ z)) (volume.restrict (Ω : Set F)) := by
    have hΦ_m : AEMeasurable Φ (volume.restrict (Ω : Set F)) :=
      ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
        (hr_sub.trans h2r_t)).aemeasurable isOpen_ball.measurableSet
    exact (hu_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp_aemeasurable
      hΦ_m).aestronglyMeasurable.congr (ae_eq_symm (ae_restrict_of_ae_restrict_of_subset hr_sub
        (ae_chartEuclidParam_of_ae (I := I) α isOpen_ball h2r_cpt hball
          hu_lp.aestronglyMeasurable.ae_eq_mk)))
  have hu_loc_lp : MemLp (fun z ↦ u (Φ z)) (ENNReal.ofReal p) (volume.restrict (Ω : Set F)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hu_loc_aesm, ENNReal.toReal_ofReal hp0.le]
    have hfin := hu_lp.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hfin
    exact (lintegral_mono_set hr_sub).trans_lt
      ((setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
        (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ‖u x‖ₑ ^ p)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  have hg_loc_lp : MemLp (fun z ↦ inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set F)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hg_loc_aesm, ENNReal.toReal_ofReal hp0.le]
    have hfin := hg_lp.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hg_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hfin
    have hfin' : ∫⁻ x, ‖g x‖ₑ ^ p ∂dV < ⊤ := by simpa only [eNorm_norm] using hfin
    have hle1 : ∫⁻ z in (Ω : Set F),
        ‖inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal C_v ^ p * ∫⁻ z in Metric.ball z₀ (2 * r), ‖g (Φ z)‖ₑ ^ p ∂volume := by
      calc ∫⁻ z in (Ω : Set F),
            ‖inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)‖ₑ ^ p ∂volume
          ≤ ∫⁻ z in (Ω : Set F), (ENNReal.ofReal C_v * ‖g (Φ z)‖ₑ) ^ p ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hmem
            refine ENNReal.rpow_le_rpow ?_ hp0.le
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCv_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := abs_real_inner_le_norm (g (Φ z)) (chartEuclidDeriv (I := I) α z e)
            have h2 := hfwd_bd z (subset_closure (hr_sub hmem)) e; rw [he, mul_one] at h2
            rw [Real.norm_eq_abs]
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (mul_comm _ _))
        _ = ENNReal.ofReal C_v ^ p * ∫⁻ z in (Ω : Set F), ‖g (Φ z)‖ₑ ^ p ∂volume := by
            rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
            exact lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        _ ≤ ENNReal.ofReal C_v ^ p * ∫⁻ z in Metric.ball z₀ (2 * r), ‖g (Φ z)‖ₑ ^ p ∂volume :=
            mul_le_mul_right (lintegral_mono_set hr_sub) _
    exact hle1.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      ((setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
        (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ‖g x‖ₑ ^ p)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin')))
  have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu_int : IntegrableOn (fun z ↦ u (Φ z)) (Ω : Set F) volume := hu_loc_lp.integrable hp1
  have hg_int : IntegrableOn (fun z ↦ inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e))
      (Ω : Set F) volume := hg_loc_lp.integrable hp1
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hu_int.locallyIntegrableOn, hg_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hibp_k (k : ℕ) :
      ∫ z, lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z) ∂volume =
        -∫ z, (φ : F → ℝ) z •
          inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) ∂volume := by
    have hcomp_c1 : ContDiffOn ℝ 1 (uSeq (sub k) ∘ Φ) (chartEuclidTarget (I := I) α) :=
      contMDiffOn_iff_contDiffOn.1
        ((hc1 (sub k)).comp_contMDiffOn (contMDiffOn_chartEuclidParam (I := I) α))
    obtain ⟨V, hVv, hVg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p)
      (isOpen_chartEuclidTarget (I := I) α) hcomp_c1 (isCompact_closedBall z₀ r)
      Metric.ball_subset_closedBall (fun z hz ↦
        hball (subset_closure (Metric.closedBall_subset_ball (by linarith) hz)))
    have hwk := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1
      ((TauCeti.W1p.hasWeakFDerivOn V).hasWeakLineDerivOn e)).2.2.2 φ
    have hLHS_eq : ∫ z, lineDeriv ℝ (φ : F → ℝ) z e • (TauCeti.W1p.value V : F → ℝ) z ∂volume =
        ∫ z, lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z) ∂volume := by
      have hld0 : ∀ z ∉ (Ω : Set F), lineDeriv ℝ (φ : F → ℝ) z e = 0 := fun z hz ↦
        (((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.1
            fun ht ↦ hz (φ.tsupport_subset ht))).hasLineDerivAt e).lineDeriv
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
        fun z hz ↦ by simp [hld0 z hz]).symm.trans ?_
      refine Eq.trans (setIntegral_congr_ae isOpen_ball.measurableSet ?_)
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
          fun z hz ↦ by simp [hld0 z hz])
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).1 hVv] with z hz hm
      rw [hz hm]; rfl
    have hRHS_eq : ∫ z, (φ : F → ℝ) z • innerSL ℝ (TauCeti.W1p.gradient V z) e ∂volume =
        ∫ z, (φ : F → ℝ) z •
          inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) ∂volume := by
      have hφ0 : ∀ z ∉ (Ω : Set F), (φ : F → ℝ) z = 0 := fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun ht ↦ hz (φ.tsupport_subset ht)
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
        fun z hz ↦ by simp only [hφ0 z hz, zero_smul]).symm.trans ?_
      refine Eq.trans (setIntegral_congr_ae isOpen_ball.measurableSet ?_)
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
          fun z hz ↦ by simp only [hφ0 z hz, zero_smul])
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).1 hVg] with z hz hm
      rw [hz hm, innerSL_apply_apply]
      have hz_t : z ∈ chartEuclidTarget (I := I) α := h2r_t (hr_sub hm)
      rw [mgradient_eq_liftChartGrad (I := I) α hz_t ((hc1 (sub k)).mdifferentiable one_ne_zero _),
        inner_liftChartGrad_chartEuclidDeriv (I := I) α hz_t]
    rw [← hLHS_eq, ← hRHS_eq]; exact hwk
  have hbound_L1 : ∀ {f : F → ℝ} {ε : ℝ}, 0 ≤ ε →
      AEStronglyMeasurable f (volume.restrict (Ω : Set F)) →
      ∫⁻ z in (Ω : Set F), ‖f z‖ₑ ^ p ∂volume ≤ ENNReal.ofReal ε →
      ∫ z in (Ω : Set F), ‖f z‖ ∂volume ≤
        (volume (Ω : Set F)).toReal ^ (1 - 1 / p) * ε ^ (1 / p) := fun {f ε} hε hfm hbd ↦ by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (Ω : Set F)) hp1 hfm
    rw [eLpNorm_one_eq_lintegral_eNorm hfm, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_one, div_one, one_div, Measure.restrict_apply_univ] at h1
    have h2 : ∫⁻ z in (Ω : Set F), ‖f z‖ₑ ∂volume ≤
        ENNReal.ofReal ε ^ p⁻¹ * volume (Ω : Set F) ^ (1 - p⁻¹) :=
      h1.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hbd (inv_nonneg.2 hp0.le)) _)
    have hfin_v : volume (Ω : Set F) ≠ ⊤ := measure_ball_lt_top.ne
    have hne : ENNReal.ofReal ε ^ p⁻¹ * volume (Ω : Set F) ^ (1 - p⁻¹) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp0.le) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp) hfin_v)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _) hfm.norm]
    have hof : (fun z ↦ ENNReal.ofReal ‖f z‖) = fun z ↦ ‖f z‖ₑ := funext fun z ↦ ofReal_norm _
    rw [hof]
    calc (∫⁻ z in (Ω : Set F), ‖f z‖ₑ ∂volume).toReal
        ≤ (ENNReal.ofReal ε ^ p⁻¹ * volume (Ω : Set F) ^ (1 - p⁻¹)).toReal :=
            ENNReal.toReal_mono hne h2
      _ = (volume (Ω : Set F)).toReal ^ (1 - 1 / p) * ε ^ (1 / p) := by
            rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
              ENNReal.toReal_ofReal hε, one_div, mul_comm]
  have hLHS_lim : Tendsto (fun k ↦ ∫ z, lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z) ∂volume)
      atTop (𝓝 (∫ z, lineDeriv ℝ (φ : F → ℝ) z e • u (Φ z) ∂volume)) := by
    have hld_cont : Continuous (fun z ↦ lineDeriv ℝ (φ : F → ℝ) z e) := by
      have heq : (fun z ↦ lineDeriv ℝ (φ : F → ℝ) z e) = fun z ↦ fderiv ℝ (φ : F → ℝ) z e :=
        funext fun z ↦
          (((φ.contDiff.differentiable (by simp) z).hasFDerivAt).hasLineDerivAt e).lineDeriv
      rw [heq]; exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ :=
      φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn hld_cont.continuousOn
    set Mφ := max C 0
    have hMφ : 0 ≤ Mφ := le_max_right _ _
    have hbound : ∀ z, |lineDeriv ℝ (φ : F → ℝ) z e| ≤ Mφ := fun z ↦ by
      by_cases hz : z ∈ tsupport (φ : F → ℝ)
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC z hz) (le_max_left _ _)
      · have h0 : lineDeriv ℝ (φ : F → ℝ) z e = 0 :=
          (((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
            (notMem_tsupport_iff_eventuallyEq.1 hz)).hasLineDerivAt e).lineDeriv
        rw [h0, abs_zero]; exact hMφ
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun k ↦ Mφ * ((volume (Ω : Set F)).toReal ^ (1 - 1 / p) *
          (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p))) (Eventually.of_forall fun k ↦ ?_) ?_
    · have h1 : Integrable (fun z ↦ lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z)) volume :=
        TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
          (((hc1 (sub k)).continuous.comp_continuousOn
            ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
              (hr_sub.trans h2r_t))).locallyIntegrableOn
                (μ := volume) isOpen_ball.measurableSet) φ e
      have h2 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        hu_int.locallyIntegrableOn φ e
      rw [← integral_sub h1 h2,
        ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
          fun z hz ↦ by
            have hnt : z ∉ tsupport (φ : F → ℝ) := fun ht ↦ hz (φ.tsupport_subset ht)
            have h0 : lineDeriv ℝ (φ : F → ℝ) z e = 0 :=
              (((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
                (notMem_tsupport_iff_eventuallyEq.1 hnt)).hasLineDerivAt e).lineDeriv
            simp [h0]]
      have hsub_int : IntegrableOn (fun z ↦ uSeq (sub k) (Φ z) - u (Φ z)) (Ω : Set F) volume :=
        (((hc1 (sub k)).continuous.comp_continuousOn
          ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
            (fun z hz ↦ hball (subset_closure (Metric.closedBall_subset_ball (by linarith) hz))))
          ).integrableOn_compact
              (isCompact_closedBall z₀ r) |>.mono_set Metric.ball_subset_closedBall).sub hu_int
      calc ‖∫ z in (Ω : Set F), (lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z) -
              lineDeriv ℝ (φ : F → ℝ) z e • u (Φ z)) ∂volume‖
          ≤ ∫ z in (Ω : Set F), ‖lineDeriv ℝ (φ : F → ℝ) z e • uSeq (sub k) (Φ z) -
              lineDeriv ℝ (φ : F → ℝ) z e • u (Φ z)‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ z in (Ω : Set F), Mφ * ‖uSeq (sub k) (Φ z) - u (Φ z)‖ ∂volume := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hsub_int.norm.const_mul Mφ) (Eventually.of_forall fun z ↦ ?_)
            simp only [smul_eq_mul, ← mul_sub, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)
        _ = Mφ * ∫ z in (Ω : Set F), ‖uSeq (sub k) (Φ z) - u (Φ z)‖ ∂volume :=
            integral_const_mul _ _
        _ ≤ Mφ * ((volume (Ω : Set F)).toReal ^ (1 - 1 / p) *
              (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p)) := by
            refine mul_le_mul_of_nonneg_left (hbound_L1 (by positivity)
              hsub_int.aestronglyMeasurable ?_) hMφ
            have hu_l : ∫⁻ x, ‖uSeq (sub k) x - u x‖ₑ ^ p ∂dV ≤
                ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
              have h1' := integral_eq_lintegral_of_nonneg_ae
                (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)
                (hiu (sub k)).aestronglyMeasurable
              have heq : (fun x ↦ ENNReal.ofReal (|uSeq (sub k) x - u x| ^ p)) =
                  fun x ↦ ‖uSeq (sub k) x - u x‖ₑ ^ p := funext fun x ↦ by
                rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.norm_eq_abs,
                  ofReal_norm]
              rw [heq] at h1'
              have hfin : ∫⁻ x, ‖uSeq (sub k) x - u x‖ₑ ^ p ∂dV < ⊤ := by
                have h2' := (hiu (sub k)).2; rw [HasFiniteIntegral] at h2'
                have hfn : (fun x ↦ ‖uSeq (sub k) x - u x‖ₑ ^ p) =
                    fun x ↦ ‖|uSeq (sub k) x - u x| ^ p‖ₑ := funext fun x ↦ by
                  rw [← ofReal_norm (|uSeq (sub k) x - u x| ^ p),
                    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
                  exact (congrFun heq x).symm
                rw [hfn]; exact h2'
              rw [← ENNReal.ofReal_toReal hfin.ne, ← h1']
              exact ENNReal.ofReal_le_ofReal (hsub_u k).le
            calc ∫⁻ z in (Ω : Set F), ‖uSeq (sub k) (Φ z) - u (Φ z)‖ₑ ^ p ∂volume
                ≤ ∫⁻ z in Metric.ball z₀ (2 * r), ‖uSeq (sub k) (Φ z) - u (Φ z)‖ₑ ^ p ∂volume :=
                    lintegral_mono_set hr_sub
              _ ≤ ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, ‖uSeq (sub k) x - u x‖ₑ ^ p ∂dV :=
                    setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
                      (fun z hz ↦ (hρ_bd z (subset_closure hz)).1)
                      (fun x ↦ ‖uSeq (sub k) x - u x‖ₑ ^ p)
              _ ≤ ENNReal.ofReal m_ρ⁻¹ * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
                    mul_le_mul_right hu_l _
              _ = ENNReal.ofReal (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) :=
                    (ENNReal.ofReal_mul (inv_nonneg.2 hm_ρ.le)).symm
    · have h0 : Tendsto (fun k : ℕ ↦ (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p)) atTop
          (𝓝 ((m_ρ⁻¹ * 0) ^ (1 / p))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          m_ρ⁻¹).rpow_const (Or.inr (by positivity))
      rw [mul_zero, Real.zero_rpow (by positivity)] at h0
      simpa only [mul_zero] using
        (h0.const_mul ((volume (Ω : Set F)).toReal ^ (1 - 1 / p))).const_mul Mφ
  have hRHS_lim : Tendsto (fun k ↦ -∫ z, (φ : F → ℝ) z •
        inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) ∂volume)
      atTop (𝓝 (-∫ z, (φ : F → ℝ) z •
        inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e) ∂volume)) := by
    refine Tendsto.neg ?_
    obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      φ.contDiff.continuous.continuousOn
    set Mφ := max C 0
    have hMφ : 0 ≤ Mφ := le_max_right _ _
    have hbound : ∀ z, |(φ : F → ℝ) z| ≤ Mφ := fun z ↦ by
      by_cases hz : z ∈ tsupport (φ : F → ℝ)
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC z hz) (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact hMφ
    refine tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun k ↦ (Mφ * C_v) * ((volume (Ω : Set F)).toReal ^ (1 - 1 / p) *
          (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p))) (Eventually.of_forall fun k ↦ ?_) ?_
    · have h1 : Integrable (fun z ↦ (φ : F → ℝ) z •
          inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e)) volume := by
        rw [← integrableOn_iff_integrable_of_support_subset (s := (Ω : Set F)) fun z hz ↦
          φ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_smul hz))]
        have hcomp_c1 : ContDiffOn ℝ 1 (uSeq (sub k) ∘ Φ) (chartEuclidTarget (I := I) α) :=
          contMDiffOn_iff_contDiffOn.1
            ((hc1 (sub k)).comp_contMDiffOn (contMDiffOn_chartEuclidParam (I := I) α))
        have hcont : ContinuousOn (fun z ↦ (φ : F → ℝ) z • fderiv ℝ (uSeq (sub k) ∘ Φ) z e)
            (Metric.closedBall z₀ r) :=
          φ.contDiff.continuous.continuousOn.smul
            (((hcomp_c1.continuousOn_fderiv_of_isOpen (isOpen_chartEuclidTarget (I := I) α)
              le_rfl).mono fun z hz ↦
                hball (subset_closure (Metric.closedBall_subset_ball (by linarith) hz))).clm_apply
              continuousOn_const)
        refine ((hcont.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
          Metric.ball_subset_closedBall).congr_fun (fun z hz ↦ ?_) isOpen_ball.measurableSet
        have hz_t : z ∈ chartEuclidTarget (I := I) α := h2r_t (hr_sub hz)
        rw [mgradient_eq_liftChartGrad (I := I) α hz_t
            ((hc1 (sub k)).mdifferentiable one_ne_zero _),
          inner_liftChartGrad_chartEuclidDeriv (I := I) α hz_t]
        simp only [_root_.gradient, InnerProductSpace.toDual_symm_apply]
        rfl
      have h2 : Integrable (fun z ↦ (φ : F → ℝ) z •
          inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)) volume := by
        rw [← integrableOn_iff_integrable_of_support_subset (s := (Ω : Set F)) fun z hz ↦
          φ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_smul hz))]
        exact hg_int.bdd_mul (c := Mφ) φ.contDiff.continuous.aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hbound z)
      rw [← integral_sub h1 h2,
        ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set F))
          fun z hz ↦ by
            simp only [image_eq_zero_of_notMem_tsupport fun ht ↦ hz (φ.tsupport_subset ht),
              zero_smul, sub_self]]
      have hdiff_aesm : AEStronglyMeasurable (fun z ↦ ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖)
          (volume.restrict (Ω : Set F)) := by
        have hΦ_m : AEMeasurable Φ (volume.restrict (Ω : Set F)) :=
          ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
            (hr_sub.trans h2r_t)).aemeasurable isOpen_ball.measurableSet
        have hmk : AEStronglyMeasurable (fun x ↦ ‖mgradient I (uSeq (sub k)) x - g x‖) dV := by
          have hpow := (continuous_id.rpow_const fun _ ↦
            Or.inr (by positivity : (0 : ℝ) ≤ 1 / p)).comp_aestronglyMeasurable
              (hig (sub k)).aestronglyMeasurable
          refine hpow.congr (Eventually.of_forall fun x ↦ ?_)
          dsimp only [Function.comp_apply, id_eq]
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
        exact (hmk.stronglyMeasurable_mk.measurable.comp_aemeasurable
          hΦ_m).aestronglyMeasurable.congr (ae_eq_symm (ae_restrict_of_ae_restrict_of_subset hr_sub
            (ae_chartEuclidParam_of_ae (I := I) α isOpen_ball h2r_cpt hball hmk.ae_eq_mk)))
      have hdiff_int : IntegrableOn (fun z ↦ ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖)
          (Ω : Set F) volume := by
        refine MemLp.integrable hp1 ?_
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
          ENNReal.ofReal_ne_top hdiff_aesm, ENNReal.toReal_ofReal hp0.le]
        have hfin : ∫⁻ z in (Ω : Set F),
            ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ₑ ^ p ∂volume ≤
            ENNReal.ofReal (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) := by
          calc ∫⁻ z in (Ω : Set F), ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ₑ ^ p ∂volume
              ≤ ∫⁻ z in Metric.ball z₀ (2 * r),
                  ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ₑ ^ p ∂volume :=
                lintegral_mono_set hr_sub
            _ ≤ ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, ‖mgradient I (uSeq (sub k)) x - g x‖ₑ ^ p ∂dV :=
                setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
                  (fun z hz ↦ (hρ_bd z (subset_closure hz)).1)
                  (fun x ↦ ‖mgradient I (uSeq (sub k)) x - g x‖ₑ ^ p)
            _ ≤ ENNReal.ofReal m_ρ⁻¹ * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
                refine mul_le_mul_right ?_ _
                simpa only [ofReal_norm] using hg_lint k
            _ = ENNReal.ofReal (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) :=
                (ENNReal.ofReal_mul (inv_nonneg.2 hm_ρ.le)).symm
        simpa only [eNorm_norm] using hfin.trans_lt ENNReal.ofReal_lt_top
      calc ‖∫ z in (Ω : Set F), ((φ : F → ℝ) z •
              inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) -
              (φ : F → ℝ) z • inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)) ∂volume‖
          ≤ ∫ z in (Ω : Set F), ‖(φ : F → ℝ) z •
              inner ℝ (mgradient I (uSeq (sub k)) (Φ z)) (chartEuclidDeriv (I := I) α z e) -
              (φ : F → ℝ) z • inner ℝ (g (Φ z)) (chartEuclidDeriv (I := I) α z e)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in (Ω : Set F), (Mφ * C_v) *
              ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ ∂volume := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hdiff_int.const_mul (Mφ * C_v)) ?_
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hmem
            simp only [smul_eq_mul, ← mul_sub, ← inner_sub_left, Real.norm_eq_abs, abs_mul]
            have h1' := abs_real_inner_le_norm (mgradient I (uSeq (sub k)) (Φ z) - g (Φ z))
              (chartEuclidDeriv (I := I) α z e)
            have h2' := hfwd_bd z (subset_closure (hr_sub hmem)) e; rw [he, mul_one] at h2'
            calc |(φ : F → ℝ) z| *
                  |inner ℝ (mgradient I (uSeq (sub k)) (Φ z) - g (Φ z))
                    (chartEuclidDeriv (I := I) α z e)|
                ≤ Mφ * (‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ * C_v) :=
                  mul_le_mul (hbound z)
                    (h1'.trans (mul_le_mul_of_nonneg_left h2' (norm_nonneg _)))
                    (abs_nonneg _) hMφ
              _ = Mφ * C_v * ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ := by ring
        _ = (Mφ * C_v) * ∫ z in (Ω : Set F),
              ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ ∂volume :=
            integral_const_mul _ _
        _ ≤ (Mφ * C_v) * ((volume (Ω : Set F)).toReal ^ (1 - 1 / p) *
              (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMφ hCv_pos.le)
            have hnorm_eq : ∫ z in (Ω : Set F),
                  ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ ∂volume =
                ∫ z in (Ω : Set F), ‖‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖‖ ∂volume :=
              integral_congr_ae (Eventually.of_forall fun z ↦ (norm_norm _).symm)
            rw [hnorm_eq]
            refine hbound_L1 (by positivity) hdiff_aesm ?_
            simp only [eNorm_norm]
            calc ∫⁻ z in (Ω : Set F), ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ₑ ^ p ∂volume
                ≤ ∫⁻ z in Metric.ball z₀ (2 * r),
                    ‖mgradient I (uSeq (sub k)) (Φ z) - g (Φ z)‖ₑ ^ p ∂volume :=
                  lintegral_mono_set hr_sub
              _ ≤ ENNReal.ofReal m_ρ⁻¹ * ∫⁻ x, ‖mgradient I (uSeq (sub k)) x - g x‖ₑ ^ p ∂dV :=
                  setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
                    (fun z hz ↦ (hρ_bd z (subset_closure hz)).1)
                    (fun x ↦ ‖mgradient I (uSeq (sub k)) x - g x‖ₑ ^ p)
              _ ≤ ENNReal.ofReal m_ρ⁻¹ * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
                  refine mul_le_mul_right ?_ _; simpa only [ofReal_norm] using hg_lint k
              _ = ENNReal.ofReal (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) :=
                  (ENNReal.ofReal_mul (inv_nonneg.2 hm_ρ.le)).symm
    · have h0 : Tendsto (fun k : ℕ ↦ (m_ρ⁻¹ * (2 : ℝ)⁻¹ ^ k) ^ (1 / p)) atTop
          (𝓝 ((m_ρ⁻¹ * 0) ^ (1 / p))) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
          m_ρ⁻¹).rpow_const (Or.inr (by positivity))
      rw [mul_zero, Real.zero_rpow (by positivity)] at h0
      simpa only [mul_zero] using
        (h0.const_mul ((volume (Ω : Set F)).toReal ^ (1 - 1 / p))).const_mul (Mφ * C_v)
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun k ↦ (hibp_k k).symm)

private lemma hasWeakMGradientLp_ae_eq_gradient {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace I x} (h₁ : HasWeakMGradientLp I p u g₁)
    (h₂ : HasWeakMGradientLp I p u g₂) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), g₁ x = g₂ x := by
  let dV := TauCeti.riemannianVolume I M
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨N, α, z₀, r, χ, hr_pos, hball, _, _, hχ_sum, hχ_supp⟩ :=
    exists_c1_chartBall_partitionOfUnity (I := I) (M := M)
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hj_ae (j : Fin N) : ∀ᵐ x ∂dV,
      x ∈ chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4) →
        g₁ x = g₂ x := by
    let Ω : Opens F := ⟨Metric.ball (z₀ j) (r j), isOpen_ball⟩
    have hKsub : Metric.closedBall (z₀ j) (3 * r j / 4) ⊆ Metric.ball (z₀ j) (r j) :=
      Metric.closedBall_subset_ball (by linarith [hr_pos j])
    have hK_t : Metric.closedBall (z₀ j) (3 * r j / 4) ⊆ chartEuclidTarget (I := I) (α j) :=
      fun z hz ↦ hball j
        (subset_closure (Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz))
    have hi (i : Fin (Module.finrank ℝ E)) :
        ∀ᵐ z ∂(volume.restrict (Ω : Set F)),
          inner ℝ (g₁ (chartEuclidParam (I := I) (α j) z))
            (chartEuclidDeriv (I := I) (α j) z (b i)) =
          inner ℝ (g₂ (chartEuclidParam (I := I) (α j) z))
            (chartEuclidDeriv (I := I) (α j) z (b i)) :=
      (hasWeakMGradientLp_chartBall_weakLineDeriv (I := I) hp h₁ (α j) (hr_pos j) (hball j)
        (b.orthonormal.1 i)).ae_eq
        (hasWeakMGradientLp_chartBall_weakLineDeriv (I := I) hp h₂ (α j) (hr_pos j) (hball j)
          (b.orthonormal.1 i))
    refine ae_chartEuclidParam_image_of_ae (I := I) (α j) isClosed_closedBall.measurableSet
      hK_t ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKsub (ae_all_iff.2 hi),
      ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hmem
    refine ext_inner_right ℝ fun w ↦ ?_
    let v : F := chartEuclidDerivInv (I := I) (α j) z w
    have hw : chartEuclidDeriv (I := I) (α j) z v = w :=
      (chartEuclidDeriv_inv (I := I) (α j) (hK_t hmem)).1 w
    rw [← hw, ← b.sum_repr' v, map_sum, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_right, inner_smul_right, hz i]
  filter_upwards [ae_all_iff.2 hj_ae] with x hx
  have hex : ∃ j : Fin N, χ j x ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := hχ_sum x; simp [hall] at h1
  obtain ⟨j, hj⟩ := hex
  exact hx j (hχ_supp j (subset_tsupport _ (Function.mem_support.2 hj)))

end WeakGradUniqueness

/-! ### 2. Main public theorems: minimality and `N^{1,p} ↔ W^{1,p}` equivalence -/

public section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact boundaryless `C¹` Riemannian manifold, the Riemannian gradient norm
`‖mgradient I f‖ₑ` of a `C¹` function `f : M → ℝ` lies `dV`-a.e. below every `L^p` `p`-weak upper
gradient of `f` (`1 ≤ p`). -/
theorem norm_mgradient_le_ae_of_isWeakUpperGradient {p : ℝ} (hp : 1 ≤ p) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) {h : M → ℝ≥0∞}
    (hh_meas : AEMeasurable h (TauCeti.riemannianVolume I M))
    (hh_lp : eLpNorm h (ENNReal.ofReal p) (TauCeti.riemannianVolume I M) < ⊤)
    (hh_wug : IsWeakUpperGradient p (TauCeti.riemannianVolume I M) f h) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖mgradient I f x‖ₑ ≤ h x := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfm := hasWeakMGradientLp_of_contMDiff (I := I) hp0 hf
  let h_m : M → ℝ≥0∞ := hh_meas.mk h
  have hhm_lp : ∫⁻ x, h_m x ^ p ∂dV < ⊤ := by
    have h1 := hh_lp
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
    refine (lintegral_congr_ae ?_).trans_lt h1
    filter_upwards [hh_meas.ae_eq_mk] with x hx; simp [h_m, ← hx]
  have hhm_wug : IsWeakUpperGradient p dV f h_m :=
    hh_wug.congr_ae hp0 hh_meas.ae_eq_mk
  obtain ⟨g, hg_wk, hg_le⟩ := exists_hasWeakMGradientLp_and_le_ae_of_isWeakUpperGradient (I := I)
    hp (hasWeakMGradientLp_iff I p f _ |>.1 hfm).1 hh_meas.measurable_mk hhm_lp hhm_wug
  filter_upwards [hasWeakMGradientLp_ae_eq_gradient (I := I) hp hfm hg_wk, hg_le,
    hh_meas.ae_eq_mk] with x hxg hle hmk
  rw [hxg, hmk]; exact hle

/-- On a compact boundaryless `C¹` Riemannian manifold, the Riemannian gradient norm
`‖mgradient I f‖ₑ` of a `C¹` function `f : M → ℝ` is its minimal `p`-weak upper gradient for
every `1 ≤ p`. -/
theorem isMinimalWeakUpperGradient_norm_mgradient {p : ℝ} (hp : 1 ≤ p) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    IsMinimalWeakUpperGradient p (TauCeti.riemannianVolume I M) f (fun x ↦ ‖mgradient I f x‖ₑ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfm := (hasWeakMGradientLp_iff I p f _).1 (hasWeakMGradientLp_of_contMDiff (I := I) hp0 hf)
  rw [isMinimalWeakUpperGradient_iff]
  have haesm : AEStronglyMeasurable (fun x ↦ ‖mgradient I f x‖ₑ)
      (TauCeti.riemannianVolume I M) :=
    ((continuous_norm_mgradient hf).measurable.eNorm.aemeasurable.congr
      (Eventually.of_forall fun x ↦ by simp)).aestronglyMeasurable
  refine ⟨haesm.aemeasurable, ?_,
    isWeakUpperGradient_norm_mgradient (I := I) hp0 hf,
    fun h hm hlp hw ↦ norm_mgradient_le_ae_of_isWeakUpperGradient (I := I) hp hf hm hlp hw⟩
  have hlp := hfm.2.1.eLpNorm_lt_top
  refine (eLpNorm_congr_eNorm_ae haesm hfm.2.1.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simp)).trans_lt hlp

/-- Every function `u` with weak `W^{1,p}` gradient `g` (`1 ≤ p`) on a compact boundaryless `C¹`
Riemannian manifold agrees `dV`-a.e. with a representative `u'` whose minimal `p`-weak upper
gradient is `‖g‖ₑ`. -/
theorem exists_ae_eq_isMinimalWeakUpperGradient_of_hasWeakMGradientLp {p : ℝ} (hp : 1 ≤ p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (h : HasWeakMGradientLp I p u g) :
    ∃ u' : M → ℝ, u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      IsMinimalWeakUpperGradient p (TauCeti.riemannianVolume I M) u' (fun x ↦ ‖g x‖ₑ) := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨u', hu', hw'⟩ := exists_ae_eq_isWeakUpperGradient_of_hasWeakMGradientLp hp h
  have hgn := (hasWeakMGradientLp_iff I p u g).1 h
  have hg_enorm_m : AEMeasurable (fun x ↦ ‖g x‖ₑ) dV :=
    hgn.2.1.aestronglyMeasurable.eNorm.congr (Eventually.of_forall fun x ↦ by simp)
  refine ⟨u', hu', isMinimalWeakUpperGradient_iff.2 ⟨hg_enorm_m, ?_, hw', ?_⟩⟩
  · exact (eLpNorm_congr_eNorm_ae hg_enorm_m.aestronglyMeasurable hgn.2.1.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp)).trans_lt hgn.2.1.eLpNorm_lt_top
  · intro h_w hwm hwlp hww
    let h_m : M → ℝ≥0∞ := hwm.mk h_w
    have hhm_lp : ∫⁻ x, h_m x ^ p ∂dV < ⊤ := by
      have h1 := hwlp
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top hwm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
      refine (lintegral_congr_ae ?_).trans_lt h1
      filter_upwards [hwm.ae_eq_mk] with x hx; simp [h_m, ← hx]
    obtain ⟨g', hg'_wk, hg'_le⟩ := exists_hasWeakMGradientLp_and_le_ae_of_isWeakUpperGradient
      (I := I) hp (hgn.1.ae_eq hu'.symm) hwm.measurable_mk hhm_lp (hww.congr_ae hp0 hwm.ae_eq_mk)
    have hg'_u : HasWeakMGradientLp I p u g' :=
      hasWeakMGradientLp_congr_ae (E := E) (I := I) hu' hg'_wk
    filter_upwards [hasWeakMGradientLp_ae_eq_gradient (I := I) hp h hg'_u, hg'_le,
      hwm.ae_eq_mk] with x hxg hle hmk
    rw [hxg, hmk]; exact hle

/-- For a continuous function `u` with weak `W^{1,p}` gradient `g` (`1 ≤ p`) on a compact
boundaryless `C¹` Riemannian manifold, `‖g‖ₑ` is directly the minimal `p`-weak upper gradient of
`u`. -/
theorem isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous {p : ℝ} (hp : 1 ≤ p)
    {u : M → ℝ} (hu : Continuous u) {g : (x : M) → TangentSpace I x}
    (h : HasWeakMGradientLp I p u g) :
    IsMinimalWeakUpperGradient p (TauCeti.riemannianVolume I M) u (fun x ↦ ‖g x‖ₑ) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw := isWeakUpperGradient_of_hasWeakMGradientLp_continuous hp hu h
  have hgn := (hasWeakMGradientLp_iff I p u g).1 h
  have hg_enorm_m : AEMeasurable (fun x ↦ ‖g x‖ₑ) (TauCeti.riemannianVolume I M) :=
    hgn.2.1.aestronglyMeasurable.eNorm.congr (Eventually.of_forall fun x ↦ by simp)
  obtain ⟨u', hu', hmin'⟩ := exists_ae_eq_isMinimalWeakUpperGradient_of_hasWeakMGradientLp hp h
  exact hmin'.congr_ae_fun hp0 hu' hg_enorm_m
    ((eLpNorm_congr_eNorm_ae hg_enorm_m.aestronglyMeasurable hgn.2.1.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp)).trans_lt hgn.2.1.eLpNorm_lt_top) hw

/-- Converse `N^{1,p} → W^{1,p}` and minimal weak upper gradient identification on compact
boundaryless `C¹` Riemannian manifolds: every `u ∈ N^{1,p}(M)` (`1 ≤ p`) possesses a weak `W^{1,p}`
gradient `g` whose Riemannian norm `‖g‖ₑ` is the minimal `p`-weak upper gradient of `u`. -/
theorem exists_hasWeakMGradientLp_and_isMinimalWeakUpperGradient_of_memNewtonSobolev {p : ℝ}
    (hp : 1 ≤ p) {u : M → ℝ} (hu : MemNewtonSobolev p (TauCeti.riemannianVolume I M) u) :
    ∃ g : (x : M) → TangentSpace I x,
      HasWeakMGradientLp I p u g ∧
      IsMinimalWeakUpperGradient p (TauCeti.riemannianVolume I M) u (fun x ↦ ‖g x‖ₑ) := by
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hu_lp, h₀, hh₀_m, hh₀_lp, hh₀_wug⟩ := memNewtonSobolev_iff.1 hu
  let h_m : M → ℝ≥0∞ := hh₀_m.mk h₀
  have hhm_lp : ∫⁻ x, h_m x ^ p ∂dV < ⊤ := by
    have h1 := hh₀_lp
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hh₀_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
    refine (lintegral_congr_ae ?_).trans_lt h1
    filter_upwards [hh₀_m.ae_eq_mk] with x hx; simp [h_m, ← hx]
  obtain ⟨g, hg_wk, _⟩ := exists_hasWeakMGradientLp_and_le_ae_of_isWeakUpperGradient (I := I)
    hp hu_lp hh₀_m.measurable_mk hhm_lp (hh₀_wug.congr_ae hp0 hh₀_m.ae_eq_mk)
  obtain ⟨u', hu', hmin'⟩ :=
    exists_ae_eq_isMinimalWeakUpperGradient_of_hasWeakMGradientLp hp hg_wk
  exact ⟨g, hg_wk, hmin'.congr_ae_fun hp0 hu' hh₀_m hh₀_lp hh₀_wug⟩

/-- On a compact boundaryless `C¹` Riemannian manifold, membership in `W^{1,p}(M)` (`1 ≤ p`) is
equivalent to agreeing `dV`-a.e. with a Newton–Sobolev function `u' ∈ N^{1,p}(M)`. -/
theorem exists_ae_eq_memNewtonSobolev_iff_exists_hasWeakMGradientLp {p : ℝ} (hp : 1 ≤ p)
    {u : M → ℝ} :
    (∃ u' : M → ℝ, u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      MemNewtonSobolev p (TauCeti.riemannianVolume I M) u') ↔
    ∃ g : (x : M) → TangentSpace I x, HasWeakMGradientLp I p u g := by
  constructor
  · rintro ⟨u', hu', hN⟩
    obtain ⟨g, hg, _⟩ :=
      exists_hasWeakMGradientLp_and_isMinimalWeakUpperGradient_of_memNewtonSobolev (I := I) hp hN
    exact ⟨g, hasWeakMGradientLp_congr_ae (E := E) (I := I) hu' hg⟩
  · rintro ⟨g, hg⟩
    obtain ⟨u', hu', hmin⟩ := exists_ae_eq_isMinimalWeakUpperGradient_of_hasWeakMGradientLp hp hg
    exact ⟨u', hu', MemNewtonSobolev.of_isMinimalWeakUpperGradient
      (((hasWeakMGradientLp_iff I p u g).1 hg).1.ae_eq hu'.symm) hmin⟩

/-- For continuous functions `u : M → ℝ` on a compact boundaryless `C¹` Riemannian manifold,
membership in `N^{1,p}(M)` (`1 ≤ p`) is directly equivalent to possessing a weak `W^{1,p}`
gradient. -/
theorem memNewtonSobolev_iff_exists_hasWeakMGradientLp_of_continuous {p : ℝ} (hp : 1 ≤ p)
    {u : M → ℝ} (hu : Continuous u) :
    MemNewtonSobolev p (TauCeti.riemannianVolume I M) u ↔
    ∃ g : (x : M) → TangentSpace I x, HasWeakMGradientLp I p u g := by
  constructor
  · intro hN
    obtain ⟨g, hg, _⟩ :=
      exists_hasWeakMGradientLp_and_isMinimalWeakUpperGradient_of_memNewtonSobolev (I := I) hp hN
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact MemNewtonSobolev.of_isMinimalWeakUpperGradient
      (hasWeakMGradientLp_iff I p u g |>.1 hg).1
      (isMinimalWeakUpperGradient_of_hasWeakMGradientLp_continuous hp hu hg)

end MainTheorems

/-! ### 3. Concrete non-degenerate witness on the flat `3`-torus -/

public section FlatTorusWitness

/-- Non-degenerate witness on the flat `3`-torus `UnitAddTorus (Fin 3)` with its flat Riemannian
metric and geodesic distance: there exists a `C¹` function `f` whose minimal `2`-weak upper
gradient equals `‖mgradient f‖ₑ` and is strictly positive at a point. -/
theorem exists_minimalWeakUpperGradient_witness_flatTorus3 :
    let I3 := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
      UnitAddTorus.flatRiemannianBundle 3
    let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
        (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
      UnitAddTorus.flatIsContinuousRiemannianBundle 3
    let m : MetricSpace (UnitAddTorus (Fin 3)) :=
      TauCeti.MetricSpace.ofRiemannianMetric I3 (UnitAddTorus (Fin 3))
    ∃ f : UnitAddTorus (Fin 3) → ℝ,
      ContMDiff I3 𝓘(ℝ) 1 f ∧
      @IsMinimalWeakUpperGradient (UnitAddTorus (Fin 3)) m.toPseudoMetricSpace _ 2
        (TauCeti.riemannianVolume I3 (UnitAddTorus (Fin 3))) f
        (fun x ↦ ‖mgradient I3 f x‖ₑ) ∧
      ∃ x₀ : UnitAddTorus (Fin 3), ‖mgradient I3 f x₀‖ₑ ≠ 0 := by
  intro I3
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatRiemannianBundle 3
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ)
      (fun x : UnitAddTorus (Fin 3) ↦ TangentSpace I3 x) :=
    UnitAddTorus.flatIsContinuousRiemannianBundle 3
  let _ : MetricSpace (UnitAddTorus (Fin 3)) :=
    TauCeti.MetricSpace.ofRiemannianMetric I3 (UnitAddTorus (Fin 3))
  let f : UnitAddTorus (Fin 3) → ℝ :=
    fun x ↦ ((AddCircle.toCircle (x 0) : ℂ)).re
  have hcomp : f ∘ UnitAddTorus.ofEuclidean 3 =
      fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (2 * Real.pi * y.ofLp 0) := by
    ext y
    simp only [Function.comp_apply, f, UnitAddTorus.ofEuclidean_apply,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, add_zero]
  have hf_c1 : ContMDiff I3 𝓘(ℝ) 1 f := by
    rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, hcomp]
    have hcoord : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff
    exact Real.contDiff_cos.comp (contDiff_const.mul hcoord)
  refine ⟨f, hf_c1,
    isMinimalWeakUpperGradient_norm_mgradient (I := I3) (p := 2) (by norm_num) hf_c1, ?_⟩
  let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 4, 0, 0]
  refine ⟨UnitAddTorus.ofEuclidean 3 y₀, ?_⟩
  rw [← ofReal_norm, UnitAddTorus.norm_mgradient_ofEuclidean (hf_c1.mdifferentiable one_ne_zero _),
    _root_.gradient, LinearIsometryEquiv.norm_map]
  have hderiv : HasFDerivAt (f ∘ UnitAddTorus.ofEuclidean 3)
      ((-Real.sin (2 * Real.pi * y₀.ofLp 0) * (2 * Real.pi)) •
        ((ContinuousLinearMap.proj (R := ℝ) 0).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)) y₀ := by
    rw [hcomp]
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 2 * Real.pi * y.ofLp 0)
        ((2 * Real.pi) • L) y₀ := (L.hasFDerivAt).const_mul (2 * Real.pi)
    have h2 := (Real.hasDerivAt_cos (2 * Real.pi * y₀.ofLp 0)).comp_hasFDerivAt y₀ h1
    simpa only [Function.comp_def, smul_smul] using h2
  have hval : fderiv ℝ (f ∘ UnitAddTorus.ofEuclidean 3) y₀ (EuclideanSpace.single 0 1) =
      -(2 * Real.pi) := by
    have harg : 2 * Real.pi * y₀.ofLp 0 = Real.pi / 2 := by
      simp only [y₀, Matrix.cons_val_zero]; ring
    rw [hderiv.fderiv]
    simp [harg, Real.sin_pi_div_two]
  have hne : fderiv ℝ (f ∘ UnitAddTorus.ofEuclidean 3) y₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_apply] at hval
    linarith [Real.pi_pos]
  exact (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hne)).ne'

end FlatTorusWitness

end RiemannianManifold

end
