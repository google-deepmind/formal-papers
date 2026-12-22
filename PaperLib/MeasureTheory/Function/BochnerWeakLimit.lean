module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.MeasureTheory.Function.BochnerDuality
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak Limits of Truncated Bochner Sequences via $L^1$–$L^\infty$ Duality

This module establishes the weak-limit identification step for truncated sequences in Bochner
$L^1(\mu; E)$ when $E$ is a reflexive real Banach space on a finite measure space
$(\Omega, \Sigma, \mu)$:

1. **Weak convergence from truncated setwise weak limits
   (`MeasureTheory.Lp.tendsto_toWeakSpace_of_trunc_approx`)**:
   If uniformly bounded truncations `f_trunc M (σ n)` converge uniformly in $L^1$ to `f (σ n)`
   and converge weakly on every measurable set to a bounded density `g_raw M` whose $L^1$
   classes converge to `g`, then `u (σ n)` converges weakly to `g` in `Lp E 1 μ` by Bochner
   $L^1$–$L^\infty$ duality and simple-function approximation of the dual density.
2. **Weak subsequence limit from $\Sigma_0$-Radon–Nikodým differentiation
   (`MeasureTheory.Lp.exists_weak_subseq_of_radonNikodym_trunc`)**:
   Given weak setwise limits on a sub-$\sigma$-algebra $\Sigma_0 \subseteq \Sigma$ and bounded
   $\Sigma_0$-measurable Radon–Nikodým densities `g_raw M`, the $L^1$ classes `g_lp M` form a
   Cauchy sequence converging to `g : Lp E 1 μ`, and conditioning on $\Sigma_0$ extends setwise
   weak convergence from $\Sigma_0$ to all sets in $\Sigma$.

## Main declarations

* `MeasureTheory.Lp.tendsto_toWeakSpace_of_trunc_approx`
* `MeasureTheory.Lp.exists_weak_subseq_of_radonNikodym_trunc`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section Helpers

private lemma integrable_norm_lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : Integrable (fun ω ↦ ‖g ω‖) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp g)).norm

private lemma lp_one_norm_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : ‖g‖ = ∫ ω, ‖g ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]

private lemma ae_norm_le_lp_top {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E ⊤ μ) : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ ‖g‖ := by
  have h1 : ∀ᵐ ω ∂μ, ‖g ω‖ₑ ≤ eLpNorm (g : Ω → E) ⊤ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact ae_le_eLpNormEssSup
  filter_upwards [h1] with ω hω
  rw [Lp.norm_def]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    ((ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)).symm ▸ (ofReal_norm (g ω) ▸ hω))

private lemma aestronglyMeasurable_dual_apply {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Ω → StrongDual ℝ E}
    (hφ : AEStronglyMeasurable φ μ) {g : Ω → E} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ φ ω (g ω)) μ :=
  (ContinuousLinearMap.apply ℝ ℝ).flip.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
    (hφ.prodMk hg)

private def dualNormingVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : StrongDual ℝ E :=
  if hv : ‖v‖ = 0 then 0 else Classical.choose (exists_dual_vector ℝ v hv)

private lemma norm_dualNormingVector_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖dualNormingVector v‖ ≤ 1 := by
  unfold dualNormingVector; split_ifs with hv
  · simp
  · exact (Classical.choose_spec (exists_dual_vector ℝ v hv)).1.le

private lemma dualNormingVector_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : dualNormingVector v v = ‖v‖ := by
  unfold dualNormingVector; split_ifs with hv
  · simp [hv]
  · exact (Classical.choose_spec (exists_dual_vector ℝ v hv)).2

private lemma tendsto_finset_sum_nhds {ι Z : Type*} [AddCommMonoid Z] [TopologicalSpace Z]
    [ContinuousAdd Z] (s : Finset ι) {f : ι → ℕ → Z} {a : ι → Z}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma simpleFunc_eq_sum_indicator {Ω α β : Type*} {mΩ : MeasurableSpace Ω}
    [AddCommMonoid β] (s : @SimpleFunc Ω mΩ α) (f : α → Ω → β) (ω : Ω) :
    f (s ω) ω = ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (f y) ω := by
  rw [Finset.sum_eq_single (s ω)]
  · simp
  · intro y _ hne
    exact indicator_of_notMem (s := s ⁻¹' {y})
      (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _
  · intro hnot; exact absurd (s.mem_range_self ω) hnot

end Helpers

/-! ### 1. Weak Convergence in $L^1(\mu; E)$ from Truncated Setwise Limits -/

/-- If uniformly bounded truncations `f_trunc M (σ n)` approximate `f (σ n)` uniformly in
$L^1(\mu; E)$ and converge weakly on every measurable set to `g_raw M`, whose $L^1$ classes
`g_lp M` converge in norm to `g`, then `u (σ n)` converges weakly to `g` in `Lp E 1 μ`. -/
theorem tendsto_toWeakSpace_of_trunc_approx
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (u : ℕ → Lp E 1 μ) (f : ℕ → Ω → E) (hf_ae : ∀ n, (u n : Ω → E) =ᵐ[μ] f n)
    (f_trunc : ℕ → ℕ → Ω → E) (hf_trunc_meas : ∀ M n, StronglyMeasurable (f_trunc M n))
    (hf_trunc_norm : ∀ M n ω, ‖f_trunc M n ω‖ ≤ (M : ℝ))
    (hf_trunc_tail : ∀ r : ℝ, 0 < r → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ n,
      ∫ ω, ‖f n ω - f_trunc M n ω‖ ∂μ ≤ r)
    (σ : ℕ → ℕ) (g_raw : ℕ → Ω → E) (hg_raw_meas : ∀ M, StronglyMeasurable (g_raw M))
    (hg_raw_bound : ∀ M ω, ‖g_raw M ω‖ ≤ (M : ℝ))
    (g_lp : ℕ → Lp E 1 μ) (hg_lp_ae : ∀ M, (g_lp M : Ω → E) =ᵐ[μ] g_raw M)
    {g : Lp E 1 μ} (hg_lim : Tendsto g_lp atTop (𝓝 g))
    (h_gen_set_weak : ∀ (M : ℕ) (B : Set Ω), MeasurableSet B →
      Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in B, f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (toWeakSpace ℝ E (∫ ω in B, g_raw M ω ∂μ)))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u (σ n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 1 μ) g)) := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Λ ↦ ?_
  obtain ⟨G, hG⟩ := exists_bochnerDual_eq_of_isReflexive hE Λ
  rw [Metric.tendsto_atTop]; intro ε hε
  let K_G : ℝ := ‖G‖ + 1
  have hKG_pos : 0 < K_G := by positivity
  obtain ⟨M₁, hM₁⟩ := hf_trunc_tail (ε / (5 * K_G)) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hg_lim (ε / (5 * K_G)) (by positivity)
  let M : ℕ := max M₁ M₂
  let g_G : Ω → StrongDual ℝ E := (Lp.aestronglyMeasurable G).mk G
  have hgG_meas : StronglyMeasurable g_G := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk
  have hgG_ae : (G : Ω → StrongDual ℝ E) =ᵐ[μ] g_G := (Lp.aestronglyMeasurable G).ae_eq_mk
  have hgG_bnd : ∀ᵐ ω ∂μ, ‖g_G ω‖ ≤ ‖G‖ := by
    filter_upwards [ae_norm_le_lp_top G, hgG_ae] with ω hGω hae
    rwa [← hae]
  have hG_ap_lim :
      Tendsto (fun k ↦ ∫ ω, ‖G ω - hgG_meas.approxBounded ‖G‖ k ω‖ ∂μ) atTop (𝓝 0) := by
    have hdom : Integrable (fun _ : Ω ↦ 2 * ‖G‖) μ :=
      integrableOn_univ.mp (integrableOn_const (hs := measure_ne_top μ univ))
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence
        (F := fun k ω ↦ ‖G ω - hgG_meas.approxBounded ‖G‖ k ω‖)
        (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ 2 * ‖G‖)
        (fun k ↦ ((Lp.aestronglyMeasurable G).sub
          (hgG_meas.approxBounded ‖G‖ k).stronglyMeasurable.aestronglyMeasurable).norm)
        hdom
        (fun k ↦ by
          filter_upwards [ae_norm_le_lp_top G] with ω hGω
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          have h1 := norm_sub_le (G ω) (hgG_meas.approxBounded ‖G‖ k ω)
          have h2 := hgG_meas.norm_approxBounded_le (norm_nonneg G) k ω
          linarith)
        (by
          filter_upwards [hgG_ae, hgG_meas.tendsto_approxBounded_ae hgG_bnd] with ω hae ht
          rw [hae]
          simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp ht)
  let K_M : ℝ := (M : ℝ) + 1
  have hKM_pos : 0 < K_M := by positivity
  obtain ⟨K_G_ap, hKG_ap⟩ := Metric.tendsto_atTop.mp hG_ap_lim (ε / (5 * K_M)) (by positivity)
  let ψ : SimpleFunc Ω (StrongDual ℝ E) := hgG_meas.approxBounded ‖G‖ K_G_ap
  have hψ_bnd : ∀ ω, ‖ψ ω‖ ≤ ‖G‖ := hgG_meas.norm_approxBounded_le (norm_nonneg G) K_G_ap
  have hψ_err : ∫ ω, ‖G ω - ψ ω‖ ∂μ < ε / (5 * K_M) := by
    have h1 := hKG_ap K_G_ap le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
    exact h1
  have hf_trunc_intOn : ∀ n (S : Set Ω), IntegrableOn (f_trunc M n) S μ := fun n S ↦
    (integrableOn_const (hs := measure_ne_top μ S)).mono'
      (hf_trunc_meas M n).aestronglyMeasurable.restrict
      (Eventually.of_forall (hf_trunc_norm M n))
  have h_un_trunc : ∀ n, |Λ (u (σ n)) - ∫ ω, G ω (f_trunc M (σ n) ω) ∂μ| ≤ ε / 5 := fun n ↦ by
    rw [hG (u (σ n))]
    have h_ae : (fun ω ↦ G ω ((u (σ n) : Ω → E) ω)) =ᵐ[μ] fun ω ↦ G ω (f (σ n) ω) :=
      (hf_ae (σ n)).mono fun _ h ↦ by dsimp only; rw [h]
    have h_int1 : Integrable (fun ω ↦ G ω (f (σ n) ω)) μ := by
      refine ((integrable_norm_lp (u (σ n))).const_mul ‖G‖).mono'
        (aestronglyMeasurable_dual_apply (Lp.aestronglyMeasurable G)
          ((Lp.aestronglyMeasurable (u (σ n))).congr (hf_ae (σ n)))) ?_
      filter_upwards [ae_norm_le_lp_top G, hf_ae (σ n)] with ω hGω hfω
      rw [← hfω]
      exact ((G ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right hGω (norm_nonneg _))
    have h_int2 : Integrable (fun ω ↦ G ω (f_trunc M (σ n) ω)) μ :=
      Integrable.of_bound (aestronglyMeasurable_dual_apply (Lp.aestronglyMeasurable G)
        (hf_trunc_meas M (σ n)).aestronglyMeasurable) (‖G‖ * (M : ℝ))
        ((ae_norm_le_lp_top G).mono fun ω hGω ↦
          ((G ω).le_opNorm _).trans (mul_le_mul hGω (hf_trunc_norm M (σ n) ω)
            (norm_nonneg _) (norm_nonneg G)))
    rw [integral_congr_ae h_ae, ← integral_sub h_int1 h_int2, ← Real.norm_eq_abs]
    calc ‖∫ ω, (G ω (f (σ n) ω) - G ω (f_trunc M (σ n) ω)) ∂μ‖
      _ ≤ ∫ ω, ‖G ω (f (σ n) ω) - G ω (f_trunc M (σ n) ω)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ K_G * ∫ ω, ‖f (σ n) ω - f_trunc M (σ n) ω‖ ∂μ := by
          rw [← integral_const_mul]
          refine integral_mono_ae (h_int1.sub h_int2).norm
            ((((L1.integrable_coeFn (u (σ n))).congr (hf_ae (σ n))).sub
              (integrableOn_univ.mp (hf_trunc_intOn (σ n) univ))).norm.const_mul K_G) ?_
          filter_upwards [ae_norm_le_lp_top G] with ω hGω
          rw [← map_sub, Real.norm_eq_abs]
          calc |G ω (f (σ n) ω - f_trunc M (σ n) ω)|
            _ ≤ ‖G ω‖ * ‖f (σ n) ω - f_trunc M (σ n) ω‖ := (G ω).le_opNorm _
            _ ≤ K_G * ‖f (σ n) ω - f_trunc M (σ n) ω‖ :=
                mul_le_mul_of_nonneg_right (by dsimp [K_G]; linarith) (norm_nonneg _)
      _ ≤ K_G * (ε / (5 * K_G)) :=
          mul_le_mul_of_nonneg_left (hM₁ M (le_max_left M₁ M₂) (σ n)) hKG_pos.le
      _ = ε / 5 := by field_simp [hKG_pos.ne']
  have h_g_trunc : |Λ g - ∫ ω, G ω (g_raw M ω) ∂μ| ≤ ε / 5 := by
    have h1 : |Λ g - Λ (g_lp M)| ≤ ε / 5 := by
      rw [← map_sub]
      calc |Λ (g - g_lp M)| ≤ ‖Λ‖ * ‖g - g_lp M‖ := Λ.le_opNorm _
        _ ≤ K_G * ‖g_lp M - g‖ := by
            rw [norm_sub_rev]
            have hΛG : ‖Λ‖ ≤ K_G := by
              have h_op : ‖Λ‖ ≤ ‖G‖ := by
                refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg G) fun h ↦ ?_
                rw [hG h]
                have h_int_Gh : Integrable (fun ω ↦ G ω (h ω)) μ := by
                  refine ((integrable_norm_lp h).const_mul ‖G‖).mono'
                    (aestronglyMeasurable_dual_apply (Lp.aestronglyMeasurable G)
                      (Lp.aestronglyMeasurable h)) ?_
                  filter_upwards [ae_norm_le_lp_top G] with ω hGω
                  exact ((G ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right hGω (norm_nonneg _))
                calc |∫ ω, G ω (h ω) ∂μ|
                  _ ≤ ∫ ω, ‖G ω (h ω)‖ ∂μ := by
                      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
                  _ ≤ ∫ ω, ‖G‖ * ‖h ω‖ ∂μ := by
                      refine integral_mono_ae h_int_Gh.norm
                        ((integrable_norm_lp h).const_mul ‖G‖) ?_
                      filter_upwards [ae_norm_le_lp_top G] with ω hGω
                      rw [Real.norm_eq_abs]
                      exact ((G ω).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right hGω (norm_nonneg _))
                  _ = ‖G‖ * ‖h‖ := by rw [integral_const_mul, ← lp_one_norm_eq_integral]
              dsimp [K_G]; linarith
            exact mul_le_mul_of_nonneg_right hΛG (norm_nonneg _)
        _ ≤ K_G * (ε / (5 * K_G)) := by
            refine mul_le_mul_of_nonneg_left ?_ hKG_pos.le
            have h2 := hM₂ M (le_max_right M₁ M₂)
            rw [dist_eq_norm_sub] at h2; exact h2.le
        _ = ε / 5 := by field_simp [hKG_pos.ne']
    have h2 : Λ (g_lp M) = ∫ ω, G ω (g_raw M ω) ∂μ := by
      rw [hG (g_lp M)]
      exact integral_congr_ae ((hg_lp_ae M).mono fun _ h ↦ by dsimp only; rw [h])
    rwa [h2] at h1
  have h_psi_bound : ∀ (w : Ω → E), StronglyMeasurable w → (∀ ω, ‖w ω‖ ≤ (M : ℝ)) →
      |∫ ω, G ω (w ω) ∂μ - ∫ ω, ψ ω (w ω) ∂μ| ≤ ε / 5 := fun w hw_meas hw_bnd ↦ by
    have h_int1 : Integrable (fun ω ↦ G ω (w ω)) μ :=
      Integrable.of_bound (aestronglyMeasurable_dual_apply (Lp.aestronglyMeasurable G)
        hw_meas.aestronglyMeasurable) (‖G‖ * (M : ℝ))
        ((ae_norm_le_lp_top G).mono fun ω hGω ↦
          ((G ω).le_opNorm _).trans (mul_le_mul hGω (hw_bnd ω) (norm_nonneg _) (norm_nonneg G)))
    have h_int2 : Integrable (fun ω ↦ ψ ω (w ω)) μ :=
      Integrable.of_bound
        (aestronglyMeasurable_dual_apply ψ.stronglyMeasurable.aestronglyMeasurable
          hw_meas.aestronglyMeasurable) (‖G‖ * (M : ℝ))
        (Eventually.of_forall fun ω ↦
          ((ψ ω).le_opNorm _).trans (mul_le_mul (hψ_bnd ω) (hw_bnd ω) (norm_nonneg _)
            (norm_nonneg G)))
    have hG_int : Integrable (G : Ω → StrongDual ℝ E) μ :=
      Integrable.of_bound (Lp.aestronglyMeasurable G) ‖G‖ (ae_norm_le_lp_top G)
    have hψ_int : Integrable (ψ : Ω → StrongDual ℝ E) μ :=
      Integrable.of_bound ψ.stronglyMeasurable.aestronglyMeasurable ‖G‖
        (Eventually.of_forall hψ_bnd)
    rw [← integral_sub h_int1 h_int2, ← Real.norm_eq_abs]
    calc ‖∫ ω, (G ω (w ω) - ψ ω (w ω)) ∂μ‖
      _ ≤ ∫ ω, ‖G ω (w ω) - ψ ω (w ω)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ K_M * ∫ ω, ‖G ω - ψ ω‖ ∂μ := by
          rw [← integral_const_mul]
          refine integral_mono_ae (h_int1.sub h_int2).norm
            ((hG_int.sub hψ_int).norm.const_mul K_M) (Eventually.of_forall fun ω ↦ ?_)
          have h_sub_eval : G ω (w ω) - ψ ω (w ω) = (G ω - ψ ω) (w ω) := rfl
          dsimp only
          rw [h_sub_eval, Real.norm_eq_abs]
          calc |(G ω - ψ ω) (w ω)| ≤ ‖G ω - ψ ω‖ * ‖w ω‖ := (G ω - ψ ω).le_opNorm _
            _ ≤ K_M * ‖G ω - ψ ω‖ := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (by dsimp [K_M]; linarith [hw_bnd ω]) (norm_nonneg _)
      _ ≤ K_M * (ε / (5 * K_M)) := mul_le_mul_of_nonneg_left hψ_err.le hKM_pos.le
      _ = ε / 5 := by field_simp [hKM_pos.ne']
  have h_psi_lim : Tendsto (fun n ↦ ∫ ω, ψ ω (f_trunc M (σ n) ω) ∂μ) atTop
      (𝓝 (∫ ω, ψ ω (g_raw M ω) ∂μ)) := by
    have h_expand : ∀ (w : Ω → E), StronglyMeasurable w → (∀ ω, ‖w ω‖ ≤ (M : ℝ)) →
        ∫ ω, ψ ω (w ω) ∂μ = ∑ y ∈ ψ.range, y (∫ ω in ψ ⁻¹' {y}, w ω ∂μ) :=
      fun w hw_meas hw_bnd ↦ by
        have h_pt : (fun ω ↦ ψ ω (w ω)) =
            fun ω ↦ ∑ y ∈ ψ.range, (ψ ⁻¹' {y}).indicator (fun ω ↦ y (w ω)) ω :=
          funext (simpleFunc_eq_sum_indicator ψ fun y ω ↦ y (w ω))
        rw [h_pt, MeasureTheory.integral_finsetSum _ fun y _ ↦
          Integrable.indicator
            (Integrable.of_bound (y.continuous.comp_aestronglyMeasurable
              hw_meas.aestronglyMeasurable) (‖y‖ * (M : ℝ))
              (Eventually.of_forall fun ω ↦
                (y.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (hw_bnd ω) (norm_nonneg y))))
            (ψ.measurableSet_fiber y)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [integral_indicator (ψ.measurableSet_fiber y),
          ContinuousLinearMap.integral_comp_comm y
            (Integrable.of_bound hw_meas.aestronglyMeasurable.restrict (M : ℝ)
              (Eventually.of_forall hw_bnd))]
    simp_rw [h_expand (f_trunc M _) (hf_trunc_meas M _) (hf_trunc_norm M _),
      h_expand (g_raw M) (hg_raw_meas M) (hg_raw_bound M)]
    refine tendsto_finset_sum_nhds ψ.range fun y _ ↦ ?_
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (h_gen_set_weak M (ψ ⁻¹' {y}) (ψ.measurableSet_fiber y)) y
  obtain ⟨N_fin, hN_fin⟩ := Metric.tendsto_atTop.mp h_psi_lim (ε / 5) (by positivity)
  refine ⟨N_fin, fun n hn ↦ ?_⟩
  simp_rw [Real.dist_eq] at hN_fin; rw [Real.dist_eq]
  have h1 := h_un_trunc n
  have h2 := h_psi_bound (f_trunc M (σ n)) (hf_trunc_meas M (σ n)) (hf_trunc_norm M (σ n))
  have h3 := hN_fin n hn
  have h4 := h_psi_bound (g_raw M) (hg_raw_meas M) (hg_raw_bound M)
  calc |Λ (u (σ n)) - Λ g|
    _ ≤ |Λ (u (σ n)) - ∫ ω, G ω (f_trunc M (σ n) ω) ∂μ| +
          |∫ ω, G ω (f_trunc M (σ n) ω) ∂μ - ∫ ω, ψ ω (f_trunc M (σ n) ω) ∂μ| +
          |∫ ω, ψ ω (f_trunc M (σ n) ω) ∂μ - ∫ ω, ψ ω (g_raw M ω) ∂μ| +
          |∫ ω, ψ ω (g_raw M ω) ∂μ - ∫ ω, G ω (g_raw M ω) ∂μ| +
          |∫ ω, G ω (g_raw M ω) ∂μ - Λ g| := by
        have htri1 := abs_sub_le (Λ (u (σ n))) (∫ ω, G ω (f_trunc M (σ n) ω) ∂μ) (Λ g)
        have htri2 := abs_sub_le (∫ ω, G ω (f_trunc M (σ n) ω) ∂μ)
          (∫ ω, ψ ω (f_trunc M (σ n) ω) ∂μ) (Λ g)
        have htri3 := abs_sub_le (∫ ω, ψ ω (f_trunc M (σ n) ω) ∂μ)
          (∫ ω, ψ ω (g_raw M ω) ∂μ) (Λ g)
        have htri4 := abs_sub_le (∫ ω, ψ ω (g_raw M ω) ∂μ) (∫ ω, G ω (g_raw M ω) ∂μ) (Λ g)
        linarith
    _ < ε / 5 + ε / 5 + ε / 5 + ε / 5 + ε / 5 := by
        rw [abs_sub_comm (∫ ω, ψ ω (g_raw M ω) ∂μ) (∫ ω, G ω (g_raw M ω) ∂μ),
          abs_sub_comm (∫ ω, G ω (g_raw M ω) ∂μ) (Λ g)]
        linarith
    _ = ε := by ring

/-! ### 2. Weak Subsequence Limit from $\Sigma_0$-Radon–Nikodým Differentiation -/

/-- Given truncated sequences `f_trunc M (σ n)` converging weakly on every `m₀`-measurable set
to Radon–Nikodým integrals `ν_val M S` of uniformly bounded `m₀`-strongly measurable densities
`g_raw M`, their `Lp E 1 μ` classes converge to a weak limit `g : Lp E 1 μ` of `u (σ n)`. -/
theorem exists_weak_subseq_of_radonNikodym_trunc
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (u : ℕ → Lp E 1 μ) (f : ℕ → Ω → E) (hf_ae : ∀ n, (u n : Ω → E) =ᵐ[μ] f n)
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    (f_trunc : ℕ → ℕ → Ω → E) (hf_trunc_m₀ : ∀ M n, StronglyMeasurable[m₀] (f_trunc M n))
    (hf_trunc_norm : ∀ M n ω, ‖f_trunc M n ω‖ ≤ (M : ℝ))
    (hf_trunc_tail : ∀ r : ℝ, 0 < r → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ n,
      ∫ ω, ‖f n ω - f_trunc M n ω‖ ∂μ ≤ r)
    (σ : ℕ → ℕ) (ν_val : ℕ → Set Ω → E)
    (hν_lim : ∀ M S, MeasurableSet[m₀] S →
      Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in S, f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (toWeakSpace ℝ E (ν_val M S))))
    (g_raw : ℕ → Ω → E) (hg_raw_meas : ∀ M, StronglyMeasurable[m₀] (g_raw M))
    (hg_raw_bound : ∀ M ω, ‖g_raw M ω‖ ≤ (M : ℝ))
    (hg_raw_int : ∀ M (S : Set Ω), MeasurableSet[m₀] S → ∫ ω in S, g_raw M ω ∂μ = ν_val M S) :
    ∃ g : Lp E 1 μ,
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u (σ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp E 1 μ) g)) := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  let μ₀ : @Measure Ω m₀ := μ.trim hm₀
  have hμ₀_fin : @IsFiniteMeasure Ω m₀ μ₀ :=
    ⟨by rw [trim_measurableSet_eq hm₀ MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  have hf_trunc_intOn : ∀ M n (S : Set Ω), IntegrableOn (f_trunc M n) S μ := fun M n S ↦
    (integrableOn_const (hs := measure_ne_top μ S)).mono'
      (((hf_trunc_m₀ M n).mono hm₀).aestronglyMeasurable.restrict)
      (Eventually.of_forall (hf_trunc_norm M n))
  let g_lp : ℕ → Lp E 1 μ := fun M ↦
    (MemLp.of_bound ((hg_raw_meas M).mono hm₀).aestronglyMeasurable (M : ℝ)
      (Eventually.of_forall (hg_raw_bound M)) : MemLp (g_raw M) 1 μ).toLp (g_raw M)
  have hg_lp_ae : ∀ M, (g_lp M : Ω → E) =ᵐ[μ] g_raw M := fun M ↦ MemLp.coeFn_toLp _
  have hg_lp_int : ∀ M (S : Set Ω), MeasurableSet[m₀] S →
      ∫ ω in S, g_lp M ω ∂μ = ν_val M S := fun M S hS ↦ by
    rw [integral_congr_ae (ae_restrict_of_ae (hg_lp_ae M))]; exact hg_raw_int M S hS
  have hg_lp_cauchy : CauchySeq g_lp := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := hf_trunc_tail (ε / 4) (by positivity)
    refine ⟨M₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    rw [dist_eq_norm_sub]
    let d_raw : Ω → E := fun ω ↦ g_raw M₁ ω - g_raw M₂ ω
    have hd_meas : StronglyMeasurable[m₀] d_raw := (hg_raw_meas M₁).sub (hg_raw_meas M₂)
    have hd_ae : ((g_lp M₁ - g_lp M₂ : Lp E 1 μ) : Ω → E) =ᵐ[μ] d_raw := by
      filter_upwards [Lp.coeFn_sub (g_lp M₁) (g_lp M₂), hg_lp_ae M₁, hg_lp_ae M₂] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hd_norm : ‖g_lp M₁ - g_lp M₂‖ = ∫ ω, ‖d_raw ω‖ ∂μ := by
      rw [@lp_one_norm_eq_integral Ω E mΩ μ _]
      exact integral_congr_ae (hd_ae.mono fun _ h ↦ by dsimp only; rw [h])
    let C_d : ℝ := (M₁ : ℝ) + (M₂ : ℝ)
    have hCd_nonneg : 0 ≤ C_d := by positivity
    have hd_bnd : ∀ ω, ‖d_raw ω‖ ≤ C_d := fun ω ↦
      (norm_sub_le _ _).trans (add_le_add (hg_raw_bound M₁ ω) (hg_raw_bound M₂ ω))
    have h_approx_lim :
        Tendsto (fun k ↦ ∫ ω, ‖d_raw ω - hd_meas.approxBounded C_d k ω‖ ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence
          (F := fun k ω ↦ ‖d_raw ω - hd_meas.approxBounded C_d k ω‖)
          (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ 2 * C_d)
          (fun k ↦ ((hd_meas.sub (@SimpleFunc.stronglyMeasurable Ω E m₀ _
            (hd_meas.approxBounded C_d k))).mono hm₀).norm.aestronglyMeasurable)
          (integrableOn_univ.mp (integrableOn_const (hs := measure_ne_top μ univ)))
          (fun k ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            have h1 := norm_sub_le (d_raw ω) (hd_meas.approxBounded C_d k ω)
            have h2 := hd_meas.norm_approxBounded_le hCd_nonneg k ω
            have h3 := hd_bnd ω; linarith)
          (Eventually.of_forall fun ω ↦ by
            simpa only [norm_sub_rev] using
              (tendsto_iff_norm_sub_tendsto_zero.mp
                (hd_meas.tendsto_approxBounded_of_norm_le (hd_bnd ω))))
    obtain ⟨K_ap, hK_ap⟩ := Metric.tendsto_atTop.mp h_approx_lim (ε / 8) (by positivity)
    let s : @SimpleFunc Ω m₀ E := hd_meas.approxBounded C_d K_ap
    have hs_m₀ : ∀ y : E, MeasurableSet[m₀] (s ⁻¹' {y}) := fun y ↦
      SimpleFunc.measurableSet_fiber (f := s) y
    have hs_int : Integrable s μ := by
      rw [← memLp_one_iff_integrable]
      exact MemLp.of_bound
        ((@SimpleFunc.stronglyMeasurable Ω E m₀ _ s).mono hm₀).aestronglyMeasurable
        (∑ y ∈ s.range, ‖y‖)
        (Eventually.of_forall fun ω ↦ Finset.single_le_sum (f := fun y : E ↦ ‖y‖)
          (fun _ _ ↦ norm_nonneg _) (s.mem_range_self ω))
    have h_s_err : ∫ ω, ‖d_raw ω - s ω‖ ∂μ < ε / 8 := by
      have h1 := hK_ap K_ap le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
      exact h1
    have h_norm_le_sum : ‖g_lp M₁ - g_lp M₂‖ ≤
        (∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ)) +
          2 * ∫ ω, ‖d_raw ω - s ω‖ ∂μ := by
      have h_int_d : Integrable d_raw μ := (L1.integrable_coeFn (g_lp M₁ - g_lp M₂)).congr hd_ae
      have h_int_s : Integrable (fun ω ↦ ‖s ω‖) μ := hs_int.norm
      have h_int_diff : Integrable (fun ω ↦ ‖d_raw ω - s ω‖) μ := (h_int_d.sub hs_int).norm
      have h_tri1 : ∫ ω, ‖d_raw ω‖ ∂μ ≤ ∫ ω, ‖s ω‖ ∂μ + ∫ ω, ‖d_raw ω - s ω‖ ∂μ := by
        rw [← integral_add h_int_s h_int_diff]
        refine integral_mono (h_int_d.norm) (h_int_s.add h_int_diff) fun ω ↦ ?_
        simpa only [add_sub_cancel] using norm_add_le (s ω) (d_raw ω - s ω)
      have h_s_eq : ∫ ω, ‖s ω‖ ∂μ =
          ∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, s ω ∂μ) := by
        have h_pt : (fun ω ↦ ‖s ω‖) =
            fun ω ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖) ω :=
          funext (simpleFunc_eq_sum_indicator s fun c _ ↦ ‖c‖)
        rw [h_pt, MeasureTheory.integral_finsetSum _ fun c _ ↦
          (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator (hm₀ _ (hs_m₀ c))]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_indicator (hm₀ _ (hs_m₀ c)), setIntegral_const, Measure.real,
          setIntegral_congr_fun (hm₀ _ (hs_m₀ c)) (fun _ hω ↦ Set.mem_singleton_iff.mp hω),
          setIntegral_const, Measure.real, map_smul, dualNormingVector_apply]
      have h_piece_diff : ∑ c ∈ s.range,
          |(dualNormingVector c) (∫ ω in s ⁻¹' {c}, s ω ∂μ) -
            (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ)| ≤ ∫ ω, ‖d_raw ω - s ω‖ ∂μ := by
        have h_disj_s : (s.range : Set E).PairwiseDisjoint fun c ↦ s ⁻¹' {c} :=
          fun c₁ _ c₂ _ hne ↦
            Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ((Set.mem_singleton_iff.mp h1).symm.trans h2)
        calc ∑ c ∈ s.range,
            |(dualNormingVector c) (∫ ω in s ⁻¹' {c}, s ω ∂μ) -
              (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ)|
          _ ≤ ∑ c ∈ s.range, ∫ ω in s ⁻¹' {c}, ‖d_raw ω - s ω‖ ∂μ :=
              Finset.sum_le_sum fun c _ ↦ by
                rw [← map_sub, ← integral_sub hs_int.integrableOn h_int_d.integrableOn]
                calc |(dualNormingVector c) (∫ ω in s ⁻¹' {c}, (s ω - d_raw ω) ∂μ)|
                  _ ≤ ‖dualNormingVector c‖ * ‖∫ ω in s ⁻¹' {c}, (s ω - d_raw ω) ∂μ‖ :=
                      (dualNormingVector c).le_opNorm _
                  _ ≤ 1 * ∫ ω in s ⁻¹' {c}, ‖s ω - d_raw ω‖ ∂μ :=
                      mul_le_mul (norm_dualNormingVector_le c) (norm_integral_le_integral_norm _)
                        (norm_nonneg _) zero_le_one
                  _ = ∫ ω in s ⁻¹' {c}, ‖d_raw ω - s ω‖ ∂μ := by
                      rw [one_mul]; simp_rw [norm_sub_rev]
          _ = ∫ ω in ⋃ c ∈ s.range, s ⁻¹' {c}, ‖d_raw ω - s ω‖ ∂μ :=
              (integral_biUnion_finset s.range (fun c _ ↦ hm₀ _ (hs_m₀ c)) h_disj_s
                (fun c _ ↦ (h_int_d.sub hs_int).norm.integrableOn)).symm
          _ ≤ ∫ ω, ‖d_raw ω - s ω‖ ∂μ :=
              setIntegral_le_integral (h_int_d.sub hs_int).norm
                (Eventually.of_forall fun _ ↦ norm_nonneg _)
      have h_sum_diff : (∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, s ω ∂μ)) -
          (∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ)) ≤
          ∫ ω, ‖d_raw ω - s ω‖ ∂μ := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans h_piece_diff
      linarith
    have h_lim_sum : Tendsto (fun n ↦
        ∑ c ∈ s.range, (dualNormingVector c)
          ((∫ ω in s ⁻¹' {c}, f_trunc M₁ (σ n) ω ∂μ) -
            (∫ ω in s ⁻¹' {c}, f_trunc M₂ (σ n) ω ∂μ))) atTop
        (𝓝 (∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ))) := by
      refine tendsto_finset_sum_nhds s.range fun c _ ↦ ?_
      have h_int_eq :
          ∫ ω in s ⁻¹' {c}, d_raw ω ∂μ = ν_val M₁ (s ⁻¹' {c}) - ν_val M₂ (s ⁻¹' {c}) := by
        rw [← hg_lp_int M₁ _ (hs_m₀ c), ← hg_lp_int M₂ _ (hs_m₀ c), ← integral_sub
          (L1.integrable_coeFn _).integrableOn (L1.integrable_coeFn _).integrableOn]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hg_lp_ae M₁, hg_lp_ae M₂] with ω h1 h2; simp [d_raw, h1, h2]
      rw [h_int_eq]
      have ht1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hν_lim M₁ _ (hs_m₀ c)) (dualNormingVector c)
      have ht2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hν_lim M₂ _ (hs_m₀ c)) (dualNormingVector c)
      simpa only [map_sub] using ht1.sub ht2
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp h_lim_sum (ε / 4) (by positivity)
    have h_approx_n₀ : ∑ c ∈ s.range, (dualNormingVector c) (∫ ω in s ⁻¹' {c}, d_raw ω ∂μ) ≤
        (∑ c ∈ s.range, (dualNormingVector c)
          ((∫ ω in s ⁻¹' {c}, f_trunc M₁ (σ n₀) ω ∂μ) -
            (∫ ω in s ⁻¹' {c}, f_trunc M₂ (σ n₀) ω ∂μ))) + ε / 4 := by
      have h1 := hn₀ n₀ le_rfl; rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
    have h_trunc_diff_le : ∑ c ∈ s.range, (dualNormingVector c)
        ((∫ ω in s ⁻¹' {c}, f_trunc M₁ (σ n₀) ω ∂μ) -
          (∫ ω in s ⁻¹' {c}, f_trunc M₂ (σ n₀) ω ∂μ)) ≤ ε / 2 := by
      have h_disj_s : (s.range : Set E).PairwiseDisjoint fun c ↦ s ⁻¹' {c} :=
        fun c₁ _ c₂ _ hne ↦
          Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ((Set.mem_singleton_iff.mp h1).symm.trans h2)
      calc ∑ c ∈ s.range, (dualNormingVector c)
            ((∫ ω in s ⁻¹' {c}, f_trunc M₁ (σ n₀) ω ∂μ) -
              (∫ ω in s ⁻¹' {c}, f_trunc M₂ (σ n₀) ω ∂μ))
        _ ≤ ∑ c ∈ s.range, ∫ ω in s ⁻¹' {c}, ‖f_trunc M₁ (σ n₀) ω - f_trunc M₂ (σ n₀) ω‖ ∂μ :=
            Finset.sum_le_sum fun c _ ↦ by
              rw [← integral_sub (hf_trunc_intOn M₁ (σ n₀) _) (hf_trunc_intOn M₂ (σ n₀) _)]
              exact (Real.le_norm_self _).trans (((dualNormingVector c).le_opNorm _).trans
                ((mul_le_mul (norm_dualNormingVector_le c) (norm_integral_le_integral_norm _)
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
        _ = ∫ ω in ⋃ c ∈ s.range, s ⁻¹' {c}, ‖f_trunc M₁ (σ n₀) ω - f_trunc M₂ (σ n₀) ω‖ ∂μ :=
            (integral_biUnion_finset s.range (fun c _ ↦ hm₀ _ (hs_m₀ c)) h_disj_s
              (fun c _ ↦ ((hf_trunc_intOn M₁ (σ n₀) _).sub
                (hf_trunc_intOn M₂ (σ n₀) _)).norm)).symm
        _ ≤ ∫ ω, ‖f_trunc M₁ (σ n₀) ω - f_trunc M₂ (σ n₀) ω‖ ∂μ :=
            setIntegral_le_integral (integrableOn_univ.mp
              ((hf_trunc_intOn M₁ (σ n₀) univ).sub (hf_trunc_intOn M₂ (σ n₀) univ)).norm)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
        _ ≤ ∫ ω, ‖f (σ n₀) ω - f_trunc M₁ (σ n₀) ω‖ ∂μ +
              ∫ ω, ‖f (σ n₀) ω - f_trunc M₂ (σ n₀) ω‖ ∂μ := by
            have h_int1 : Integrable (fun ω ↦ ‖f (σ n₀) ω - f_trunc M₁ (σ n₀) ω‖) μ :=
              (((L1.integrable_coeFn (u (σ n₀))).congr (hf_ae (σ n₀))).sub
                (integrableOn_univ.mp (hf_trunc_intOn M₁ (σ n₀) univ))).norm
            have h_int2 : Integrable (fun ω ↦ ‖f (σ n₀) ω - f_trunc M₂ (σ n₀) ω‖) μ :=
              (((L1.integrable_coeFn (u (σ n₀))).congr (hf_ae (σ n₀))).sub
                (integrableOn_univ.mp (hf_trunc_intOn M₂ (σ n₀) univ))).norm
            rw [← integral_add h_int1 h_int2]
            refine integral_mono (integrableOn_univ.mp
              ((hf_trunc_intOn M₁ (σ n₀) univ).sub (hf_trunc_intOn M₂ (σ n₀) univ)).norm)
              (h_int1.add h_int2) fun ω ↦ ?_
            have h1 := norm_sub_le (f (σ n₀) ω - f_trunc M₂ (σ n₀) ω)
              (f (σ n₀) ω - f_trunc M₁ (σ n₀) ω)
            simpa only [sub_sub_sub_cancel_left] using h1.trans_eq (add_comm _ _)
        _ ≤ ε / 4 + ε / 4 := add_le_add (hM₀ M₁ hM₁ (σ n₀)) (hM₀ M₂ hM₂ (σ n₀))
        _ = ε / 2 := by ring
    linarith
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hg_lp_cauchy
  have hℝ_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) :=
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
  have h_gen_set_weak : ∀ (M : ℕ) (B : Set Ω), MeasurableSet[mΩ] B →
      Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in B, f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (toWeakSpace ℝ E (∫ ω in B, g_raw M ω ∂μ))) := fun M B hB ↦ by
    classical
    let ν_B : @VectorMeasure Ω m₀ ℝ _ _ :=
      { measureOf' := fun S ↦ if MeasurableSet[m₀] S then (μ (S ∩ B)).toReal else 0
        empty' := by simp
        not_measurable' := fun _ hS ↦ ite_eq_right hS
        m_iUnion' := fun A hA hdisj ↦ by
          have hU : MeasurableSet[m₀] (⋃ i, A i) := MeasurableSet.iUnion hA
          have heq_U : (if MeasurableSet[m₀] (⋃ i, A i) then (μ ((⋃ i, A i) ∩ B)).toReal else 0) =
              (μ ((⋃ i, A i) ∩ B)).toReal := ite_eq_left hU
          have heq_A : ∀ i, (if MeasurableSet[m₀] (A i) then (μ (A i ∩ B)).toReal else 0) =
              (μ (A i ∩ B)).toReal := fun i ↦ ite_eq_left (hA i)
          rw [heq_U]; simp_rw [heq_A]
          have hAB : ∀ i, MeasurableSet[mΩ] (A i ∩ B) := fun i ↦ (hm₀ _ (hA i)).inter hB
          have hdisjB : Pairwise (Disjoint on fun i ↦ A i ∩ B) := fun i j hij ↦
            (hdisj hij).mono inter_subset_left inter_subset_left
          have h_summ : Summable (fun i ↦ (μ (A i ∩ B)).toReal) :=
            ENNReal.summable_toReal
              (by rw [← measure_iUnion (m0 := mΩ) hdisjB hAB]; exact measure_ne_top μ _)
          have h_eq : ∑' i, (μ (A i ∩ B)).toReal = (μ ((⋃ i, A i) ∩ B)).toReal := by
            rw [Set.iUnion_inter, ← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _),
              ← measure_iUnion (m0 := mΩ) hdisjB hAB]
          exact h_eq ▸ h_summ.hasSum }
    obtain ⟨h_B, hhB_meas, hhB_bound, hhB_int⟩ :=
      @exists_stronglyMeasurable_radonNikodym_of_le Ω ℝ m₀ μ₀ hμ₀_fin _ _ hℝ_refl
        1 zero_le_one ν_B fun S hS ↦ by
          have h_v : ν_B S = (μ (S ∩ B)).toReal := ite_eq_left hS
          rw [h_v, one_mul, @trim_measurableSet_eq Ω m₀ mΩ μ S hm₀ hS, Real.norm_eq_abs,
            abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono inter_subset_left)
    have hhB_int_eq : ∀ S, MeasurableSet[m₀] S →
        ∫ ω in S, h_B ω ∂μ = (μ (S ∩ B)).toReal := fun S hS ↦ by
      rw [← integral_indicator (hm₀ S hS), integral_trim hm₀ (hhB_meas.indicator hS),
        integral_indicator (mX := m₀) hS]; simpa [ν_B, hS] using hhB_int S hS
    have h_cond_id : ∀ (w : Ω → E), StronglyMeasurable[m₀] w → (∀ ω, ‖w ω‖ ≤ (M : ℝ)) →
        ∫ ω in B, w ω ∂μ = ∫ ω, h_B ω • w ω ∂μ := fun w hw_m₀ hw_bnd ↦ by
      have h_ap_lim : Tendsto (fun k ↦ ∫ ω in B, hw_m₀.approxBounded (M : ℝ) k ω ∂μ) atTop
          (𝓝 (∫ ω in B, w ω ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (M : ℝ))
          (fun k ↦ ((@SimpleFunc.stronglyMeasurable Ω E m₀ _
            (hw_m₀.approxBounded (M : ℝ) k)).mono hm₀).aestronglyMeasurable.restrict)
          (integrableOn_const (hs := measure_ne_top μ B))
          (fun k ↦ Eventually.of_forall (hw_m₀.norm_approxBounded_le (Nat.cast_nonneg M) k))
          (Eventually.of_forall fun ω ↦ hw_m₀.tendsto_approxBounded_of_norm_le (hw_bnd ω))
      have h_ap_rhs : Tendsto (fun k ↦ ∫ ω, h_B ω • hw_m₀.approxBounded (M : ℝ) k ω ∂μ) atTop
          (𝓝 (∫ ω, h_B ω • w ω ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (M : ℝ))
          (fun k ↦ ((hhB_meas.mono hm₀).smul
            ((@SimpleFunc.stronglyMeasurable Ω E m₀ _
              (hw_m₀.approxBounded (M : ℝ) k)).mono hm₀)).aestronglyMeasurable)
          (integrableOn_univ.mp (integrableOn_const (hs := measure_ne_top μ univ)))
          (fun k ↦ Eventually.of_forall fun ω ↦ by
            rw [norm_smul]
            exact (mul_le_mul (hhB_bound ω) (hw_m₀.norm_approxBounded_le (Nat.cast_nonneg M) k ω)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
          (Eventually.of_forall fun ω ↦
            tendsto_const_nhds.smul (hw_m₀.tendsto_approxBounded_of_norm_le (hw_bnd ω)))
      have h_step_eq : ∀ k, ∫ ω in B, hw_m₀.approxBounded (M : ℝ) k ω ∂μ =
          ∫ ω, h_B ω • hw_m₀.approxBounded (M : ℝ) k ω ∂μ := fun k ↦ by
        let sk : @SimpleFunc Ω m₀ E := hw_m₀.approxBounded (M : ℝ) k
        have hsk_m₀ : ∀ y : E, MeasurableSet[m₀] (sk ⁻¹' {y}) := fun y ↦
          SimpleFunc.measurableSet_fiber (f := sk) y
        have h_pt1 : (sk : Ω → E) =
            fun ω ↦ ∑ y ∈ sk.range, (sk ⁻¹' {y}).indicator (fun _ ↦ y) ω :=
          funext (simpleFunc_eq_sum_indicator sk fun y _ ↦ y)
        have h_pt2 : (fun ω ↦ h_B ω • sk ω) =
            fun ω ↦ ∑ y ∈ sk.range, (sk ⁻¹' {y}).indicator (fun ω ↦ h_B ω • y) ω :=
          funext (simpleFunc_eq_sum_indicator sk fun y ω ↦ h_B ω • y)
        conv_lhs => rw [h_pt1]
        conv_rhs => rw [h_pt2]
        rw [MeasureTheory.integral_finsetSum _ (fun y _ ↦
            Integrable.indicator (integrableOn_const (hs := measure_ne_top μ B))
              (hm₀ _ (hsk_m₀ y))),
          MeasureTheory.integral_finsetSum
            (f := fun y ω ↦ (sk ⁻¹' {y}).indicator (fun ω ↦ h_B ω • y) ω) _ (fun y _ ↦
            Integrable.indicator
              (Integrable.of_bound
                (((hhB_meas.mono hm₀).smul
                  (stronglyMeasurable_const (b := y))).aestronglyMeasurable)
                ‖y‖ (Eventually.of_forall fun ω ↦ by
                  rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg y) (hhB_bound ω)))
              (hm₀ _ (hsk_m₀ y)))]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [setIntegral_indicator (mX := mΩ) (hm₀ _ (hsk_m₀ y)),
          integral_indicator (mX := mΩ) (hm₀ _ (hsk_m₀ y)),
          setIntegral_const, Measure.real, @integral_smul_const Ω E mΩ,
          hhB_int_eq _ (hsk_m₀ y), inter_comm]
      simp_rw [h_step_eq] at h_ap_lim; exact tendsto_nhds_unique h_ap_lim h_ap_rhs
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Λ; rw [Metric.tendsto_atTop]; intro ε hε
    let K_Λ : ℝ := (‖Λ‖ + 1) * ((M : ℝ) + 1)
    have hKΛ_pos : 0 < K_Λ := by positivity
    have h_r_lim :
        Tendsto (fun k ↦ ∫ ω, ‖h_B ω - hhB_meas.approxBounded 1 k ω‖ ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence
          (F := fun k ω ↦ ‖h_B ω - hhB_meas.approxBounded 1 k ω‖)
          (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ (2 : ℝ))
          (fun k ↦ ((hhB_meas.sub (@SimpleFunc.stronglyMeasurable Ω ℝ m₀ _
            (hhB_meas.approxBounded 1 k))).mono hm₀).norm.aestronglyMeasurable)
          (integrableOn_univ.mp (integrableOn_const (hs := measure_ne_top μ univ)))
          (fun k ↦ Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            have h1 := norm_sub_le (h_B ω) (hhB_meas.approxBounded 1 k ω)
            have h2 := hhB_meas.norm_approxBounded_le zero_le_one k ω
            have h3 := hhB_bound ω; linarith)
          (Eventually.of_forall fun ω ↦ by
            simpa only [norm_sub_rev] using
              (tendsto_iff_norm_sub_tendsto_zero.mp
                (hhB_meas.tendsto_approxBounded_of_norm_le (hhB_bound ω))))
    obtain ⟨K_r, hK_r⟩ := Metric.tendsto_atTop.mp h_r_lim (ε / (3 * K_Λ)) (by positivity)
    let r : @SimpleFunc Ω m₀ ℝ := hhB_meas.approxBounded 1 K_r
    have hr_m₀ : ∀ c : ℝ, MeasurableSet[m₀] (r ⁻¹' {c}) := fun c ↦
      SimpleFunc.measurableSet_fiber (f := r) c
    have hr_err : ∫ ω, ‖h_B ω - r ω‖ ∂μ < ε / (3 * K_Λ) := by
      have h1 := hK_r K_r le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
      exact h1
    have h_w_approx : ∀ (w : Ω → E), StronglyMeasurable[m₀] w → (∀ ω, ‖w ω‖ ≤ (M : ℝ)) →
        |Λ (∫ ω in B, w ω ∂μ) - Λ (∫ ω, r ω • w ω ∂μ)| < ε / 3 := fun w hw_m₀ hw_bnd ↦ by
      rw [h_cond_id w hw_m₀ hw_bnd, ← map_sub, ← Real.norm_eq_abs]
      have h_int1 : Integrable (fun ω ↦ h_B ω • w ω) μ :=
        Integrable.of_bound (((hhB_meas.mono hm₀).smul (hw_m₀.mono hm₀)).aestronglyMeasurable)
          (M : ℝ) (Eventually.of_forall fun ω ↦ by
            rw [norm_smul]
            exact (mul_le_mul (hhB_bound ω) (hw_bnd ω) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul _))
      have h_int2 : Integrable (fun ω ↦ r ω • w ω) μ :=
        Integrable.of_bound ((((@SimpleFunc.stronglyMeasurable Ω ℝ m₀ _ r).mono hm₀).smul
          (hw_m₀.mono hm₀)).aestronglyMeasurable) (M : ℝ) (Eventually.of_forall fun ω ↦ by
            rw [norm_smul]
            exact (mul_le_mul (hhB_meas.norm_approxBounded_le zero_le_one K_r ω)
              (hw_bnd ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have h_int_diff : Integrable (fun ω ↦ ‖h_B ω - r ω‖) μ :=
        Integrable.of_bound ((((hhB_meas.sub (@SimpleFunc.stronglyMeasurable Ω ℝ m₀ _ r)).mono
          hm₀).norm).aestronglyMeasurable) 2 (Eventually.of_forall fun ω ↦ by
            have h1 := norm_sub_le (h_B ω) (r ω)
            have h2 := hhB_meas.norm_approxBounded_le zero_le_one K_r ω
            have h3 := hhB_bound ω
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; linarith)
      rw [← integral_sub h_int1 h_int2]
      calc ‖Λ (∫ ω, (h_B ω • w ω - r ω • w ω) ∂μ)‖
        _ ≤ ‖Λ‖ * ‖∫ ω, (h_B ω • w ω - r ω • w ω) ∂μ‖ := Λ.le_opNorm _
        _ ≤ ‖Λ‖ * ∫ ω, ‖h_B ω • w ω - r ω • w ω‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg Λ)
        _ ≤ ‖Λ‖ * ((M : ℝ) * ∫ ω, ‖h_B ω - r ω‖ ∂μ) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg Λ)
            rw [← integral_const_mul]
            refine integral_mono (h_int1.sub h_int2).norm (h_int_diff.const_mul (M : ℝ))
              (fun ω ↦ ?_)
            rw [← sub_smul, norm_smul]
            exact (mul_le_mul_of_nonneg_left (hw_bnd ω) (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ ≤ K_Λ * ∫ ω, ‖h_B ω - r ω‖ ∂μ := by
            have h1 : ‖Λ‖ * (M : ℝ) ≤ K_Λ := by
              dsimp [K_Λ]; nlinarith [norm_nonneg Λ, Nat.cast_nonneg (α := ℝ) M]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ ↦ norm_nonneg _)
        _ < K_Λ * (ε / (3 * K_Λ)) := mul_lt_mul_of_pos_left hr_err hKΛ_pos
        _ = ε / 3 := by field_simp [hKΛ_pos.ne']
    have h_r_weak : Tendsto (fun n ↦ Λ (∫ ω, r ω • f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (Λ (∫ ω, r ω • g_raw M ω ∂μ))) := by
      have h_expand : ∀ (w : Ω → E), StronglyMeasurable[m₀] w → (∀ ω, ‖w ω‖ ≤ (M : ℝ)) →
          Λ (∫ ω, r ω • w ω ∂μ) = ∑ c ∈ r.range, c * Λ (∫ ω in r ⁻¹' {c}, w ω ∂μ) :=
        fun w hw_m₀ hw_bnd ↦ by
          have h_pt : (fun ω ↦ r ω • w ω) =
              fun ω ↦ ∑ c ∈ r.range, (r ⁻¹' {c}).indicator (fun ω ↦ c • w ω) ω :=
            funext (simpleFunc_eq_sum_indicator r fun c ω ↦ c • w ω)
          have h_int_ind : ∀ c ∈ r.range,
              Integrable ((r ⁻¹' {c}).indicator fun ω ↦ c • w ω) μ := fun c _ ↦
            Integrable.indicator
              (Integrable.of_bound (((stronglyMeasurable_const (b := c)).smul
                (hw_m₀.mono hm₀)).aestronglyMeasurable) (‖c‖ * (M : ℝ))
                (Eventually.of_forall fun ω ↦ by
                  rw [norm_smul]
                  exact mul_le_mul_of_nonneg_left (hw_bnd ω) (norm_nonneg c)))
              (hm₀ _ (hr_m₀ c))
          rw [h_pt, MeasureTheory.integral_finsetSum _ h_int_ind, map_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [integral_indicator (hm₀ _ (hr_m₀ c)), integral_smul, map_smul, smul_eq_mul]
      simp_rw [h_expand (f_trunc M _) (hf_trunc_m₀ M _) (hf_trunc_norm M _),
        h_expand (g_raw M) (hg_raw_meas M) (hg_raw_bound M)]
      refine tendsto_finset_sum_nhds r.range fun c _ ↦ tendsto_const_nhds.mul ?_
      rw [hg_raw_int M _ (hr_m₀ c)]
      exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hν_lim M _ (hr_m₀ c)) Λ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h_r_weak (ε / 3) (by positivity)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    simp_rw [Real.dist_eq] at hN₁; rw [Real.dist_eq]
    have h1 := h_w_approx (f_trunc M (σ n)) (hf_trunc_m₀ M (σ n)) (hf_trunc_norm M (σ n))
    have h2 := h_w_approx (g_raw M) (hg_raw_meas M) (hg_raw_bound M)
    have h3 := hN₁ n hn
    have h_tri : |Λ (∫ ω in B, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in B, g_raw M ω ∂μ)| ≤
        |Λ (∫ ω in B, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω, r ω • f_trunc M (σ n) ω ∂μ)| +
        |Λ (∫ ω, r ω • f_trunc M (σ n) ω ∂μ) - Λ (∫ ω, r ω • g_raw M ω ∂μ)| +
        |Λ (∫ ω, r ω • g_raw M ω ∂μ) - Λ (∫ ω in B, g_raw M ω ∂μ)| :=
      (abs_sub_le _ (Λ (∫ ω, r ω • g_raw M ω ∂μ)) _).trans
        (add_le_add_left (abs_sub_le _ _ _) _)
    rw [abs_sub_comm (Λ (∫ ω, r ω • g_raw M ω ∂μ)) (Λ (∫ ω in B, g_raw M ω ∂μ))] at h_tri
    linarith
  exact ⟨g, @tendsto_toWeakSpace_of_trunc_approx Ω E mΩ μ _ _ _ hE u f hf_ae
    f_trunc (fun M n ↦ (hf_trunc_m₀ M n).mono hm₀) hf_trunc_norm hf_trunc_tail
    σ g_raw (fun M ↦ (hg_raw_meas M).mono hm₀) hg_raw_bound g_lp hg_lp_ae g hg_lim
    h_gen_set_weak⟩

end MeasureTheory.Lp

end
