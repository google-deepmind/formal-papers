module

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Moments.Basic

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalSampling
import TauCeti.Probability.Process.StoppedValue

/-!
# Wald's Second Identity

This module establishes Abraham Wald's quadratic (`L²`) stopping-time identity
 on probability spaces, building on `partialSumProcess` and
`prefixFiltration` from `PaperLib.Statistics.Sequential.WaldIdentity`:

- **Quadratic martingale compensation and bounded stopping**: `(S_n) ^ 2 - n * σ_sq` is a
  martingale when `P[X k | ℱ k] =ᵐ[P] 0` and `P[X k ^ 2 | ℱ k] =ᵐ[P] σ_sq`, yielding
  `∫ (S_τ) ^ 2 ∂P = σ_sq * E[τ]` for bounded stopping times `τ ≤ N`.
- **Unbounded integrable stopping times**: when `∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤`, the truncated
  stopped sums `S_{τ ∧ N}` converge `P`-almost everywhere
  (`ae_tendsto_stoppedValue_partialSumProcess`)
  and in `L²(P)` (`tendsto_eLpNorm_stoppedValue_partialSumProcess`) to `S_τ ∈ L²(P)`, with
  `∫ (S_τ) ^ 2 ∂P = σ_sq * E[τ]`.
- **General-mean and centered independent/i.i.d. specializations**: step-independent and
  `prefixFiltration` i.i.d. versions for `S_τ - τ * ∫ X 0 ∂P` and `ProbabilityTheory.variance`.

Wald's exponential fundamental identity, upper-tilt
sharpness, and the joint `[Nontrivial]` witness
`exists_nontrivial_wald_identities_witness` spanning all three Wald identities are developed in
`PaperLib.Statistics.Sequential.WaldExponential`.

## Main declarations

* `ProbabilityTheory.martingale_partialSumProcess_sq_sub`,
  `ProbabilityTheory.ae_tendsto_stoppedValue_partialSumProcess`,
  `ProbabilityTheory.memLp_stoppedValue_partialSumProcess`,
  `ProbabilityTheory.tendsto_eLpNorm_stoppedValue_partialSumProcess`,
  `ProbabilityTheory.integral_stoppedValue_partialSumProcess_sq`: quadratic martingale,
  `P`-almost-sure and `L²(P)` truncation convergence, and Wald's second identity.
* `ProbabilityTheory.memLp_stoppedValue_partialSumProcess_sub_mean_of_indep`,
  `ProbabilityTheory.integral_stoppedValue_partialSumProcess_sub_mean_sq_of_indep`,
  `ProbabilityTheory.memLp_stoppedValue_partialSumProcess_sub_mean_of_iIndepFun`,
  `ProbabilityTheory.integral_stoppedValue_partialSumProcess_sub_mean_sq_of_iIndepFun`:
  step-independent and i.i.d. `prefixFiltration` specializations.
-/

@[expose] public section

open TopologicalSpace MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have henorm : (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal ((f ω) ^ 2) := by
    ext ω
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [henorm]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)]

/-! ### Wald's Second Identity -/

/-- **Wald's Second Identity (`P`-almost-sure truncation convergence).** For any stopping time `τ`
with finite expectation `∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤`, the truncated stopped partial sums
`stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') N)` converge `P`-almost everywhere to
`stoppedValue (partialSumProcess X) τ` as `N → ∞`. -/
theorem ae_tendsto_stoppedValue_partialSumProcess {Ω M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (X : ℕ → Ω → M) (hτ : IsStoppingTime ℱ τ)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ stoppedValue (partialSumProcess X) (fun ω' ↦ min (τ ω') N) ω)
      atTop (𝓝 (stoppedValue (partialSumProcess X) τ ω)) :=
  hτ.ae_tendsto_stoppedValue_min_atTop (partialSumProcess X) hτ_int

section WaldSecond

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

/-- **Quadratic martingale compensation.** Under `ℱ (k + 1)`-measurable `X k ∈ L²(P)` with
`P[X k | ℱ k] =ᵐ[P] 0` and `P[X k ^ 2 | ℱ k] =ᵐ[P] σ_sq`, `(S_n) ^ 2 - n * σ_sq` is a martingale. -/
theorem martingale_partialSumProcess_sq_sub {σ_sq : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq) :
    Martingale (fun n ω ↦ (partialSumProcess X n ω) ^ 2 - n * σ_sq) ℱ P := by
  have hS_adp := stronglyAdapted_partialSumProcess hX_meas
  have hS_L2 : ∀ n, MemLp (partialSumProcess X n) 2 P := memLp_partialSumProcess hX_L2
  have hadp : StronglyAdapted ℱ (fun n ω ↦ (partialSumProcess X n ω) ^ 2 - n * σ_sq) :=
    fun n ↦ ((hS_adp n).pow 2).sub stronglyMeasurable_const
  have hint : ∀ n, Integrable (fun ω ↦ (partialSumProcess X n ω) ^ 2 - n * σ_sq) P :=
    fun n ↦ (hS_L2 n).integrable_sq.sub (integrable_const _)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hdiff : (fun ω ↦ (partialSumProcess X (k + 1) ω) ^ 2 - ↑(k + 1) * σ_sq) -
      (fun ω ↦ (partialSumProcess X k ω) ^ 2 - ↑k * σ_sq) =
      ((fun ω ↦ 2 * partialSumProcess X k ω) * X k) +
        (fun ω ↦ (X k ω) ^ 2 - σ_sq) := by
    ext ω; simp [partialSumProcess_succ]; ring
  rw [hdiff]
  have hcross_int : Integrable ((fun ω ↦ 2 * partialSumProcess X k ω) * X k) P := by
    refine ((memLp_one_iff_integrable.mp ((hS_L2 k).fun_mul (hX_L2 k))).const_mul 2).congr
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply]; ring
  have hsq_int : Integrable (fun ω ↦ (X k ω) ^ 2 - σ_sq) P :=
    (hX_L2 k).integrable_sq.sub (integrable_const _)
  refine (condExp_add hcross_int hsq_int (ℱ k)).trans ?_
  have hcross_ce : P[(fun ω ↦ 2 * partialSumProcess X k ω) * X k | ℱ k] =ᵐ[P] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left ((hS_adp k).const_mul 2)
      hcross_int ((hX_L2 k).integrable one_le_two)).trans ?_
    filter_upwards [hmean k] with ω hω; simp [hω]
  have hsq_ce : P[fun ω ↦ (X k ω) ^ 2 - σ_sq | ℱ k] =ᵐ[P] 0 := by
    refine (condExp_sub (hX_L2 k).integrable_sq (integrable_const σ_sq) (ℱ k)).trans ?_
    rw [condExp_const (ℱ.le k)]; filter_upwards [hvar k] with ω hω; simp [hω]
  filter_upwards [hcross_ce, hsq_ce] with ω h1 h2; simp [h1, h2]

/-- **Wald's Second Identity (bounded stopping time).** Under centered `L²(P)` increments with
conditional second moment `σ_sq` and `τ ≤ N`, `∫ (S_τ) ^ 2 ∂P = σ_sq * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sq_of_le {σ_sq : ℝ} {N : ℕ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq)
    (hτ : IsStoppingTime ℱ τ) (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P =
      σ_sq * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  have heq := (martingale_partialSumProcess_sq_sub hX_meas hX_L2 hmean
    hvar).expected_stoppedValue_eq_zero hτ hbdd
  simp only [partialSumProcess_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Nat.cast_zero, zero_mul, sub_zero, integral_zero] at heq
  obtain ⟨hcast_int, hcast_eq⟩ := hτ.integral_untopA_eq_toReal_lintegral_of_le (P := P) hbdd
  have hS_L2 := memLp_stoppedValue hτ (memLp_partialSumProcess hX_L2) hbdd
  have hsplit : stoppedValue (fun n ω ↦ (partialSumProcess X n ω) ^ 2 - n * σ_sq) τ =
      fun ω ↦ (stoppedValue (partialSumProcess X) τ ω) ^ 2 - ((τ ω).untopA : ℝ) * σ_sq := rfl
  rw [hsplit, integral_sub hS_L2.integrable_sq (hcast_int.mul_const σ_sq), integral_mul_const,
    hcast_eq] at heq
  linarith

private lemma integral_stoppedValue_martingale_increment_orthog
    {S : ℕ → Ω → ℝ} (hS_mart : Martingale S ℱ P)
    (hS_L2 : ∀ n, MemLp (S n) 2 P) (hτ : IsStoppingTime ℱ τ)
    {N M : ℕ} (hNM : N ≤ M) :
    ∫ ω, (stoppedValue S (fun ω' ↦ min (τ ω') M) ω -
        stoppedValue S (fun ω' ↦ min (τ ω') N) ω) ^ 2 ∂P =
      ∫ ω, (stoppedValue S (fun ω' ↦ min (τ ω') M) ω) ^ 2 ∂P -
        ∫ ω, (stoppedValue S (fun ω' ↦ min (τ ω') N) ω) ^ 2 ∂P := by
  set τN : Ω → WithTop ℕ := fun ω ↦ min (τ ω) N
  set τM : Ω → WithTop ℕ := fun ω ↦ min (τ ω) M
  have hτN := hτ.min_const N; have hτM := hτ.min_const M
  have hbddN : ∀ ω, τN ω ≤ N := fun _ ↦ min_le_right _ _
  have hbddM : ∀ ω, τM ω ≤ M := fun _ ↦ min_le_right _ _
  have hSN_L2 : MemLp (stoppedValue S τN) 2 P := memLp_stoppedValue hτN hS_L2 hbddN
  have hSM_L2 : MemLp (stoppedValue S τM) 2 P := memLp_stoppedValue hτM hS_L2 hbddM
  have hSN_meas : StronglyMeasurable[hτN.measurableSpace] (stoppedValue S τN) :=
    hS_mart.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      hτN (Set.to_countable _)
  have hprod_int : Integrable (fun ω ↦ stoppedValue S τN ω * stoppedValue S τM ω) P :=
    memLp_one_iff_integrable.mp (hSN_L2.fun_mul hSM_L2)
  have hce : stoppedValue S τN =ᵐ[P] P[stoppedValue S τM | hτN.measurableSpace] :=
    hS_mart.stoppedValue_ae_eq_condExp_of_le hτM hτN
      (fun ω ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr hNM)) hbddM
  have hpull : P[stoppedValue S τN * stoppedValue S τM | hτN.measurableSpace] =ᵐ[P]
      fun ω ↦ (stoppedValue S τN ω) ^ 2 := by
    refine (condExp_mul_of_stronglyMeasurable_left hSN_meas hprod_int
      (hSM_L2.integrable one_le_two)).trans ?_
    filter_upwards [hce] with ω hω
    simp only [Pi.mul_apply, sq, ← hω]
  have hint_prod : ∫ ω, stoppedValue S τN ω * stoppedValue S τM ω ∂P =
      ∫ ω, (stoppedValue S τN ω) ^ 2 ∂P := by
    calc ∫ ω, stoppedValue S τN ω * stoppedValue S τM ω ∂P
        = ∫ ω, P[stoppedValue S τN * stoppedValue S τM | hτN.measurableSpace] ω ∂P :=
          (integral_condExp hτN.measurableSpace_le).symm
      _ = ∫ ω, (stoppedValue S τN ω) ^ 2 ∂P := integral_congr_ae hpull
  have hexp : ∀ ω, (stoppedValue S τM ω - stoppedValue S τN ω) ^ 2 =
      ((stoppedValue S τM ω) ^ 2 - 2 * (stoppedValue S τN ω * stoppedValue S τM ω)) +
        (stoppedValue S τN ω) ^ 2 := fun ω ↦ by ring
  have hsub_int : Integrable
      (fun ω ↦ (stoppedValue S τM ω) ^ 2 - 2 * (stoppedValue S τN ω * stoppedValue S τM ω)) P :=
    hSM_L2.integrable_sq.sub (hprod_int.const_mul 2)
  simp_rw [hexp]
  rw [integral_add hsub_int hSN_L2.integrable_sq,
    integral_sub hSM_L2.integrable_sq (hprod_int.const_mul 2),
    integral_const_mul, hint_prod]
  ring

private lemma wald_second_cauchy_and_limit {σ_sq : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (stoppedValue (partialSumProcess X) τ) 2 P ∧
      Tendsto (fun N : ℕ ↦ eLpNorm
        (stoppedValue (partialSumProcess X) (fun ω ↦ min (τ ω) N) -
          stoppedValue (partialSumProcess X) τ) 2 P) atTop (𝓝 0) ∧
      ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P =
        σ_sq * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  let F : ℕ → Ω → ℝ := fun N ↦ stoppedValue (partialSumProcess X) (fun ω ↦ min (τ ω) N)
  have hS_L2 : ∀ n, MemLp (partialSumProcess X n) 2 P := memLp_partialSumProcess hX_L2
  have hF_L2 : ∀ N, MemLp (F N) 2 P := fun N ↦
    memLp_stoppedValue (hτ.min_const N) hS_L2 fun _ ↦ min_le_right _ _
  have hS_mart : Martingale (partialSumProcess X) ℱ P := by
    have hm := martingale_partialSumProcess_sub_mul (μ := 0)
      hX_meas (fun k ↦ (hX_L2 k).integrable one_le_two) fun k ↦ hmean k
    simpa only [mul_zero, sub_zero] using hm
  have hF_sq : ∀ N : ℕ, ∫ ω, (F N ω) ^ 2 ∂P =
      σ_sq * (∫⁻ ω, ENat.toENNReal (min (τ ω) (N : WithTop ℕ)) ∂P).toReal :=
    fun N ↦ integral_stoppedValue_partialSumProcess_sq_of_le hX_meas hX_L2 hmean hvar
      (hτ.min_const N) fun _ ↦ min_le_right _ _
  have h_num_conv : Tendsto (fun N : ℕ ↦ ∫ ω, (F N ω) ^ 2 ∂P)
      atTop (𝓝 (σ_sq * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal)) := by
    simp_rw [hF_sq]
    exact tendsto_const_nhds.mul (hτ.tendsto_toReal_lintegral_min_toENNReal hτ_int)
  have h_orth : ∀ {N M : ℕ}, N ≤ M →
      ∫ ω, (F M ω - F N ω) ^ 2 ∂P = ∫ ω, (F M ω) ^ 2 ∂P - ∫ ω, (F N ω) ^ 2 ∂P :=
    fun hNM ↦ integral_stoppedValue_martingale_increment_orthog hS_mart hS_L2 hτ hNM
  have hcau : CauchySeq (fun N : ℕ ↦ (hF_L2 N).toLp (F N)) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have h_diff_eq : ∀ p : ℕ × ℕ,
        eLpNorm (⇑((hF_L2 p.1).toLp (F p.1)) - ⇑((hF_L2 p.2).toLp (F p.2))) 2 P =
          ENNReal.ofReal (Real.sqrt |∫ ω, (F p.1 ω) ^ 2 ∂P - ∫ ω, (F p.2 ω) ^ 2 ∂P|) := by
      rintro ⟨n, m⟩
      rw [eLpNorm_congr_ae ((hF_L2 n).coeFn_toLp.sub (hF_L2 m).coeFn_toLp),
        eLpNorm_two_eq_ofReal_sqrt_integral_sq ((hF_L2 n).sub (hF_L2 m))]
      congr 2; change ∫ ω, (F n ω - F m ω) ^ 2 ∂P = |∫ ω, (F n ω) ^ 2 ∂P - ∫ ω, (F m ω) ^ 2 ∂P|
      rcases le_total m n with hmn | hnm
      · have hnn : 0 ≤ ∫ ω, (F n ω - F m ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        rw [h_orth hmn] at hnn ⊢; exact (abs_of_nonneg hnn).symm
      · have hnn : 0 ≤ ∫ ω, (F m ω - F n ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        have hsymm : ∫ ω, (F n ω - F m ω) ^ 2 ∂P = ∫ ω, (F m ω - F n ω) ^ 2 ∂P := by
          congr 1; ext ω; ring
        rw [hsymm, h_orth hnm, ← abs_neg, neg_sub]
        rw [h_orth hnm] at hnn; exact (abs_of_nonneg hnn).symm
    simp_rw [h_diff_eq]
    have h_cau_real : Tendsto (fun p : ℕ × ℕ ↦ |∫ ω, (F p.1 ω) ^ 2 ∂P - ∫ ω, (F p.2 ω) ^ 2 ∂P|)
        atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa [sub_self] using ((h_num_conv.comp tendsto_fst).sub (h_num_conv.comp tendsto_snd)).norm
    simpa [Real.sqrt_zero] using ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp
      h_cau_real)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim_eLp : Tendsto (fun N ↦ eLpNorm (F N - ⇑g) 2 P) atTop (𝓝 0) := by
    rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF_L2 (⇑g) (Lp.memLp g), Lp.toLp_coeFn]
    exact hg
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero hlim_eLp).exists_seq_tendsto_ae
  have hfg_ae : stoppedValue (partialSumProcess X) τ =ᵐ[P] ⇑g := by
    filter_upwards [ae_tendsto_stoppedValue_partialSumProcess X hτ hτ_int, hns_ae]
      with ω h1 h2
    exact tendsto_nhds_unique (h1.comp hns_mono.tendsto_atTop) h2
  have hf_L2 : MemLp (stoppedValue (partialSumProcess X) τ) 2 P := (Lp.memLp g).ae_eq hfg_ae.symm
  have hg_eq : g = hf_L2.toLp (stoppedValue (partialSumProcess X) τ) :=
    Lp.ext (hfg_ae.symm.trans hf_L2.coeFn_toLp.symm)
  rw [hg_eq] at hg
  have hlim_f := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF_L2 _ hf_L2).mp hg
  have hinner := Filter.Tendsto.inner (𝕜 := ℝ) hg hg
  have hsq_eq : ∀ (u : Ω → ℝ) (hu : MemLp u 2 P),
      ⟪hu.toLp u, hu.toLp u⟫_ℝ = ∫ ω, (u ω) ^ 2 ∂P := fun u hu ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with ω hω; simp [hω, sq]
  simp_rw [hsq_eq] at hinner
  exact ⟨hf_L2, hlim_f, tendsto_nhds_unique hinner h_num_conv⟩

/-- **Wald's Second Identity (`L²` integrability of `S_τ`).** Under centered `L²(P)` increments
with conditional second moment `σ_sq` and `E[τ] < ∞`, `S_τ` belongs to `L²(P)`. -/
theorem memLp_stoppedValue_partialSumProcess {σ_sq : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (stoppedValue (partialSumProcess X) τ) 2 P :=
  (wald_second_cauchy_and_limit hX_meas hX_L2 hmean hvar hτ hτ_int).1

/-- **Wald's Second Identity (`L²` convergence of `S_{τ ∧ N}`).** Under centered `L²(P)` increments
with conditional second moment `σ_sq` and `E[τ] < ∞`, `S_{τ ∧ N} → S_τ` in `L²(P)`. -/
theorem tendsto_eLpNorm_stoppedValue_partialSumProcess {σ_sq : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ eLpNorm
      (stoppedValue (partialSumProcess X) (fun ω ↦ min (τ ω) N) -
        stoppedValue (partialSumProcess X) τ) 2 P) atTop (𝓝 0) :=
  (wald_second_cauchy_and_limit hX_meas hX_L2 hmean hvar hτ hτ_int).2.1

/-- **Wald's Second Identity (unbounded stopping time).** Under centered `L²` increments with
conditional second moment `σ_sq` and `E[τ] < ∞`, `∫ (S_τ) ^ 2 ∂P = σ_sq * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sq {σ_sq : ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) (hX_L2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k, P[fun ω ↦ (X k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ σ_sq)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P =
      σ_sq * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal :=
  (wald_second_cauchy_and_limit hX_meas hX_L2 hmean hvar hτ hτ_int).2.2

private lemma centered_indep_L2_props
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_L2 : MemLp (X 0) 2 P) :
    let μ := ∫ ω', X 0 ω' ∂P
    let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k)) ∧ (∀ k, MemLp (Y k) 2 P) ∧
      (∀ k, P[Y k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k, P[fun ω ↦ (Y k ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ variance (X 0) P) := by
  intro μ Y
  refine ⟨fun k ↦ (hX_meas k).sub stronglyMeasurable_const,
    fun k ↦ ((hident k).symm.memLp_snd hX0_L2).sub (memLp_const μ), fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk_int : Integrable (X k) P := ((hident k).symm.memLp_snd hX0_L2).integrable one_le_two
    have hce := condExp_comp_of_indep hX_meas hindep (fun x ↦ x - μ) (measurable_id.sub_const μ) k
    have hint0 : ∫ ω, (X k ω - μ) ∂P = 0 := by
      rw [integral_sub hk_int (integrable_const μ), (hident k).integral_eq]; simp [μ]
    filter_upwards [hce] with ω hω; simp [Y, hω, hint0]
  · have hk_L2 : MemLp (X k) 2 P := (hident k).symm.memLp_snd hX0_L2
    have hce := condExp_comp_of_indep hX_meas hindep (fun x ↦ (x - μ) ^ 2)
      ((measurable_id.sub_const μ).pow_const 2) k
    have hint_var : ∫ ω, (X k ω - μ) ^ 2 ∂P = variance (X 0) P := by
      rw [← (hident k).variance_eq, variance_eq_integral hk_L2.aemeasurable, (hident k).integral_eq]
    filter_upwards [hce] with ω hω; simp [Y, hω, hint_var]

/-- **Wald's Second Identity (general-mean independent-filtration `L²` integrability).** Under
independent i.d. `L²(P)` increments and `E[τ] < ∞`, `S_τ - τ * ∫ X 0 ∂P ∈ L²(P)`. -/
theorem memLp_stoppedValue_partialSumProcess_sub_mean_of_indep
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_L2 : MemLp (X 0) 2 P)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (fun ω ↦ stoppedValue (partialSumProcess X) τ ω -
      ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P) 2 P := by
  obtain ⟨hY_meas, hY_L2, hY_mean, hY_var⟩ :=
    centered_indep_L2_props hX_meas hindep hident hX0_L2
  have hmem := memLp_stoppedValue_partialSumProcess hY_meas hY_L2 hY_mean hY_var hτ hτ_int
  have heq : stoppedValue (partialSumProcess fun k ω ↦ X k ω - ∫ ω', X 0 ω' ∂P) τ =
      fun ω ↦ stoppedValue (partialSumProcess X) τ ω -
        ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P := by
    ext ω; simp [stoppedValue, partialSumProcess_sub, partialSumProcess_const]
  rwa [heq] at hmem

/-- **Wald's Second Identity (general-mean independent-filtration second moment).** Under
independent i.d. `L²` increments and `E[τ] < ∞`, `∫ (S_τ - τ * μ) ^ 2 ∂P = Var[X 0; P] * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sub_mean_sq_of_indep
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_L2 : MemLp (X 0) 2 P)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω -
        ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P) ^ 2 ∂P =
      variance (X 0) P * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  obtain ⟨hY_meas, hY_L2, hY_mean, hY_var⟩ :=
    centered_indep_L2_props hX_meas hindep hident hX0_L2
  have hsq := integral_stoppedValue_partialSumProcess_sq hY_meas hY_L2 hY_mean hY_var hτ hτ_int
  have heq : ∀ ω, stoppedValue (partialSumProcess fun k ω ↦ X k ω - ∫ ω', X 0 ω' ∂P) τ ω =
      stoppedValue (partialSumProcess X) τ ω -
        ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P := fun ω ↦ by
    simp [stoppedValue, partialSumProcess_sub, partialSumProcess_const]
  simpa only [heq] using hsq

/-- **Wald's Second Identity (centered independent-filtration `L²` integrability).** Under
centered independent i.d. `L²(P)` increments and `E[τ] < ∞`, `S_τ ∈ L²(P)`. -/
theorem memLp_stoppedValue_partialSumProcess_of_indep
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_L2 : MemLp (X 0) 2 P) (hX0_mean : ∫ ω, X 0 ω ∂P = 0)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (stoppedValue (partialSumProcess X) τ) 2 P := by
  simpa [hX0_mean] using
    memLp_stoppedValue_partialSumProcess_sub_mean_of_indep hX_meas hindep hident hX0_L2 hτ hτ_int

/-- **Wald's Second Identity (centered independent-filtration second moment).** Under centered
independent i.d. `L²(P)` increments and `E[τ] < ∞`, `∫ (S_τ) ^ 2 ∂P = Var[X 0; P] * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sq_of_indep
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hindep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (X k) inferInstance) P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_L2 : MemLp (X 0) 2 P) (hX0_mean : ∫ ω, X 0 ω ∂P = 0)
    (hτ : IsStoppingTime ℱ τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P =
      variance (X 0) P * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal := by
  simpa [hX0_mean] using
    integral_stoppedValue_partialSumProcess_sub_mean_sq_of_indep
      hX_meas hindep hident hX0_L2 hτ hτ_int

/-- **Wald's Second Identity (general-mean i.i.d. `prefixFiltration` `L²` integrability).** For
i.i.d. `L²(P)` observations stopped at `τ` with `E[τ] < ∞`, `S_τ - τ * ∫ X 0 ∂P ∈ L²(P)`. -/
theorem memLp_stoppedValue_partialSumProcess_sub_mean_of_iIndepFun
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_L2 : MemLp (X 0) 2 P)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (fun ω ↦ stoppedValue (partialSumProcess X) τ ω -
      ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P) 2 P :=
  memLp_stoppedValue_partialSumProcess_sub_mean_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_L2 hτ hτ_int

/-- **Wald's Second Identity (general-mean i.i.d. `prefixFiltration` second moment).** For i.i.d.
`L²(P)` observations with `E[τ] < ∞`, `∫ (S_τ - τ * ∫ X 0 ∂P) ^ 2 ∂P = Var[X 0; P] * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sub_mean_sq_of_iIndepFun
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX0_L2 : MemLp (X 0) 2 P)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω -
        ((τ ω).untopA : ℝ) * ∫ ω', X 0 ω' ∂P) ^ 2 ∂P =
      variance (X 0) P * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal :=
  integral_stoppedValue_partialSumProcess_sub_mean_sq_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_L2 hτ hτ_int

/-- **Wald's Second Identity (centered i.i.d. `prefixFiltration` `L²` integrability).** For
centered i.i.d. `L²(P)` observations stopped at `τ` with `E[τ] < ∞`, `S_τ ∈ L²(P)`. -/
theorem memLp_stoppedValue_partialSumProcess_of_iIndepFun
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_L2 : MemLp (X 0) 2 P) (hX0_mean : ∫ ω, X 0 ω ∂P = 0)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    MemLp (stoppedValue (partialSumProcess X) τ) 2 P :=
  memLp_stoppedValue_partialSumProcess_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_L2 hX0_mean hτ hτ_int

/-- **Wald's Second Identity (centered i.i.d. `prefixFiltration` second moment).** For centered
i.i.d. `L²(P)` observations with `E[τ] < ∞`, `∫ (S_τ) ^ 2 ∂P = Var[X 0; P] * E[τ]`. -/
theorem integral_stoppedValue_partialSumProcess_sq_of_iIndepFun
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0_L2 : MemLp (X 0) 2 P) (hX0_mean : ∫ ω, X 0 ω ∂P = 0)
    (hτ : IsStoppingTime (prefixFiltration X hX) τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    ∫ ω, (stoppedValue (partialSumProcess X) τ ω) ^ 2 ∂P =
      variance (X 0) P * (∫⁻ ω, ENat.toENNReal (τ ω) ∂P).toReal :=
  integral_stoppedValue_partialSumProcess_sq_of_indep
    (fun k ↦ (measurable_prefixFiltration_succ X hX k).stronglyMeasurable)
    (hindep.indep_prefixFiltration hX) hident hX0_L2 hX0_mean hτ hτ_int

end WaldSecond

end ProbabilityTheory
