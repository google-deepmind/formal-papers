module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conditional Cantelli Escape, Stopped Martingale $L^2$ Identities, and Reinforcement Power Growth

Conditional event Cauchy–Schwarz and one-sided conditional Cantelli escape inequalities, tail
quadratic and general $p$-series comparison bounds, $L^2$ optional stopping for stopped
martingale-difference sums, conditional-expectation upper bounds from set integrals, and
reciprocal-supermartingale power-growth lower bounds for reinforced counting processes.

## Main declarations

* `ProbabilityTheory.sq_condExp_indicator_le_mul_condExp_sq`,
  `ProbabilityTheory.condExp_cantelli_escape_mul_le`,
  `ProbabilityTheory.condExp_cantelli_escape_ge_of_pos`: conditional event Cauchy–Schwarz and
  Renlund's conditional one-sided Cantelli escape inequality.
* `ProbabilityTheory.summable_inv_sq_nat_add_real`,
  `ProbabilityTheory.tsum_inv_sq_nat_add_real_le`,
  `ProbabilityTheory.tsum_inv_sq_nat_add_le`,
  `ProbabilityTheory.summable_rpow_neg_one_sub`,
  `ProbabilityTheory.tsum_rpow_neg_one_sub_le`,
  `ProbabilityTheory.exists_stopped_martingaleSum_memLp_two`,
  `ProbabilityTheory.condExp_le_of_forall_setIntegral_le`: tail quadratic and $p$-series comparison
  bounds, $L^2$ optional stopping for stopped martingale sums, and conditional-expectation upper
  bounds from set integrals.
* `ProbabilityTheory.supermartingale_rpow_div_of_reinforcement_lower`: reciprocal-supermartingale
  power-growth lower bound for reinforced counting processes.
* `ProbabilityTheory.exists_supermartingale_rpow_div_bool`: non-vacuity witness on `Bool` for
  `ProbabilityTheory.supermartingale_rpow_div_of_reinforcement_lower`.
-/

public section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Conditional one-sided Cantelli escape inequality -/

section ConditionalCantelli

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Conditional Cauchy–Schwarz inequality for an event indicator**: for any `U ∈ L²(μ)` on a
finite measure space, any sub-σ-algebra `m`, and any measurable event `B`,
`(μ[B.indicator U | m])² ≤ᵐ[μ] μ[B.indicator 1 | m] * μ[B.indicator (U²) | m]`. -/
theorem sq_condExp_indicator_le_mul_condExp_sq [IsFiniteMeasure μ]
    {U : Ω → ℝ} (hU : MemLp U 2 μ) {B : Set Ω} (hB : MeasurableSet B) :
    (fun ω ↦ (μ[B.indicator U | m] ω) ^ 2) ≤ᵐ[μ]
      fun ω ↦ μ[B.indicator 1 | m] ω * μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω := by
  let UB : Ω → ℝ := B.indicator U
  let IB : Ω → ℝ := B.indicator 1
  have hUB_int : Integrable UB μ := (hU.indicator hB.nullMeasurableSet).integrable one_le_two
  have hIB_int : Integrable IB μ :=
    ((memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet).integrable one_le_two
  have hUB2_eq : (fun ω ↦ (UB ω) ^ 2) = B.indicator (fun ω ↦ (U ω) ^ 2) := by
    ext ω; dsimp only [UB]; by_cases hω : ω ∈ B <;> simp [hω]
  have hquad_rat : ∀ r : ℚ, ∀ᵐ ω ∂μ,
      0 ≤ (r : ℝ) ^ 2 * μ[IB | m] ω + 2 * (r : ℝ) * μ[UB | m] ω +
        μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω := fun r ↦ by
    have hsq_nn : 0 ≤ᵐ[μ] μ[fun ω ↦ ((r : ℝ) * IB ω + UB ω) ^ 2 | m] :=
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hexp : (fun ω ↦ ((r : ℝ) * IB ω + UB ω) ^ 2) =
        ((fun ω ↦ (r : ℝ) ^ 2 * IB ω) + fun ω ↦ 2 * (r : ℝ) * UB ω) +
          B.indicator (fun ω' ↦ (U ω') ^ 2) := by
      ext ω; dsimp only [UB, IB]; by_cases hω : ω ∈ B <;> simp [hω]; ring
    have ht1 : Integrable (fun ω ↦ (r : ℝ) ^ 2 * IB ω) μ := hIB_int.const_mul _
    have ht2 : Integrable (fun ω ↦ 2 * (r : ℝ) * UB ω) μ := hUB_int.const_mul _
    have ht3 : Integrable (B.indicator fun ω' ↦ (U ω') ^ 2) μ :=
      hUB2_eq ▸ (hU.indicator hB.nullMeasurableSet).integrable_sq
    rw [hexp] at hsq_nn
    filter_upwards [hsq_nn,
      (condExp_add (ht1.add ht2) ht3 m).trans ((condExp_add ht1 ht2 m).add EventuallyEq.rfl),
      condExp_smul ((r : ℝ) ^ 2) IB m, condExp_smul (2 * (r : ℝ)) UB m] with ω h0 ha h1 h2
    simp only [Pi.zero_apply, Pi.add_apply] at h0 ha
    change μ[fun ω ↦ (r : ℝ) ^ 2 * IB ω | m] ω = ((r : ℝ) ^ 2) * μ[IB | m] ω at h1
    change μ[fun ω ↦ 2 * (r : ℝ) * UB ω | m] ω = (2 * (r : ℝ)) * μ[UB | m] ω at h2
    linarith
  have hp_nn : 0 ≤ᵐ[μ] μ[IB | m] := condExp_nonneg (ae_of_all _ fun ω ↦ by
    dsimp only [IB]; by_cases hω : ω ∈ B <;> simp [hω])
  have hv_nn : 0 ≤ᵐ[μ] μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω, sq_nonneg])
  filter_upwards [ae_all_iff.mpr hquad_rat, hp_nn, hv_nn] with ω hrat hp hv
  simp only [Pi.zero_apply] at hp hv
  have hreal : ∀ t : ℝ, 0 ≤ t ^ 2 * μ[IB | m] ω + 2 * t * μ[UB | m] ω +
      μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω := fun t ↦ by
    let f : ℝ → ℝ := fun x ↦ x ^ 2 * μ[IB | m] ω + 2 * x * μ[UB | m] ω +
      μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω
    have hcl : IsClosed (f ⁻¹' Set.Ici 0) := isClosed_Ici.preimage (by dsimp only [f]; fun_prop)
    have huniv : Set.univ ⊆ f ⁻¹' Set.Ici 0 := by
      rw [← (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq]
      exact closure_minimal (by rintro _ ⟨q, rfl⟩; exact hrat q) hcl
    exact huniv (Set.mem_univ t)
  rcases hp.eq_or_lt with hp0 | hp_pos
  · have hq0 : μ[UB | m] ω = 0 := by
      by_contra hne
      have htest := hreal (-(μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω + 1) / (2 * μ[UB | m] ω))
      rw [← hp0, mul_zero, zero_add] at htest
      have hsimp : 2 * (-(μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω + 1) / (2 * μ[UB | m] ω)) *
          μ[UB | m] ω = -(μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω + 1) := by field_simp [hne]
      linarith
    rw [hq0, ← hp0]; norm_num
  · have hmul := mul_le_mul_of_nonneg_left (hreal (-μ[UB | m] ω / μ[IB | m] ω)) hp_pos.le
    have hident : μ[IB | m] ω *
        ((-μ[UB | m] ω / μ[IB | m] ω) ^ 2 * μ[IB | m] ω +
          2 * (-μ[UB | m] ω / μ[IB | m] ω) * μ[UB | m] ω +
          μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω) =
        μ[IB | m] ω * μ[B.indicator (fun ω' ↦ (U ω') ^ 2) | m] ω - (μ[UB | m] ω) ^ 2 := by
      field_simp [hp_pos.ne']; ring
    linarith

/-- **Conditional one-sided Cantelli escape inequality (division-free product form)**: let
`Y ∈ L²(μ)` on a finite measure space satisfy `μ[Y | m] =ᵐ[μ] 0` for a sub-σ-algebra `m ≤ mΩ`, let
`B` be a measurable event, and let `b : Ω → ℝ` be strongly `m`-measurable with `0 ≤ᵐ[μ] b` and
`∀ᵐ ω ∂μ, ω ∈ Bᶜ → Y ω ≤ -b ω`. Then almost everywhere:
`b ω ^ 2 * μ[Bᶜ.indicator 1 | m] ω ≤ μ[B.indicator 1 | m] ω * μ[Y ^ 2 | m] ω`. -/
theorem condExp_cantelli_escape_mul_le [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {Y b : Ω → ℝ} (hY : MemLp Y 2 μ) (hY_zero : μ[Y | m] =ᵐ[μ] 0)
    (hb_meas : StronglyMeasurable[m] b) (hb_nn : 0 ≤ᵐ[μ] b)
    {B : Set Ω} (hB : MeasurableSet B)
    (hY_le : ∀ᵐ ω ∂μ, ω ∈ Bᶜ → Y ω ≤ -b ω) :
    (fun ω ↦ b ω ^ 2 * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω) ≤ᵐ[μ]
      fun ω ↦ μ[B.indicator (1 : Ω → ℝ) | m] ω * μ[fun ω' ↦ (Y ω') ^ 2 | m] ω := by
  let UB : Ω → ℝ := B.indicator Y
  let WB : Ω → ℝ := Bᶜ.indicator Y
  have hY_int : Integrable Y μ := hY.integrable one_le_two
  have hUB_int : Integrable UB μ := hY_int.indicator hB
  have hWB_int : Integrable WB μ := hY_int.indicator hB.compl
  have hcond_sum : μ[UB | m] + μ[WB | m] =ᵐ[μ] 0 :=
    (condExp_add hUB_int hWB_int m).symm.trans
      (by rw [Set.indicator_self_add_compl B Y]; exact hY_zero)
  have hIB_int : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hIBc_int : Integrable (Bᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB.compl
  have hp_sum : μ[B.indicator (1 : Ω → ℝ) | m] + μ[Bᶜ.indicator (1 : Ω → ℝ) | m] =ᵐ[μ] 1 := by
    refine (condExp_add hIB_int hIBc_int m).symm.trans ?_
    rw [Set.indicator_self_add_compl B (1 : Ω → ℝ)]
    exact EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
  have hp_nn : 0 ≤ᵐ[μ] μ[B.indicator (1 : Ω → ℝ) | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ B <;> simp [hω])
  have hpc_nn : 0 ≤ᵐ[μ] μ[Bᶜ.indicator (1 : Ω → ℝ) | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ Bᶜ <;> simp [hω])
  have hY2_split : μ[B.indicator (fun ω' ↦ (Y ω') ^ 2) | m] +
      μ[Bᶜ.indicator (fun ω' ↦ (Y ω') ^ 2) | m] =ᵐ[μ] μ[fun ω' ↦ (Y ω') ^ 2 | m] := by
    refine (condExp_add (hY.integrable_sq.indicator hB)
      (hY.integrable_sq.indicator hB.compl) m).symm.trans ?_
    rw [Set.indicator_self_add_compl B (fun ω' ↦ (Y ω') ^ 2)]
  have hcs := sq_condExp_indicator_le_mul_condExp_sq (m := m) hY hB
  suffices ∀ K : ℕ, ∀ᵐ ω ∂μ, b ω ≤ (K : ℝ) →
      b ω ^ 2 * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω ≤
        μ[B.indicator (1 : Ω → ℝ) | m] ω * μ[fun ω' ↦ (Y ω') ^ 2 | m] ω by
    filter_upwards [ae_all_iff.mpr this] with ω hω
    obtain ⟨K, hK⟩ := exists_nat_ge (b ω); exact hω K hK
  intro K
  let SK : Set Ω := {ω | 0 ≤ b ω ∧ b ω ≤ (K : ℝ)}
  have hSK_meas : MeasurableSet[m] SK :=
    (stronglyMeasurable_const.measurableSet_le hb_meas).inter
      (hb_meas.measurableSet_le stronglyMeasurable_const)
  let bK : Ω → ℝ := SK.indicator b
  have hbK_meas : StronglyMeasurable[m] bK := hb_meas.indicator hSK_meas
  have hbK_bdd : ∀ ω, |bK ω| ≤ (K : ℝ) := fun ω ↦ by
    dsimp only [bK]; by_cases hω : ω ∈ SK
    · rw [Set.indicator_of_mem hω, abs_of_nonneg hω.1]; exact hω.2
    · simp [hω]
  have hbK_ind_int : Integrable (fun ω ↦ bK ω * Bᶜ.indicator (1 : Ω → ℝ) ω) μ :=
    hIBc_int.bdd_mul (hbK_meas.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hbK_bdd ω)
  have hbK2_ind_int : Integrable (fun ω ↦ bK ω ^ 2 * Bᶜ.indicator (1 : Ω → ℝ) ω) μ :=
    hIBc_int.bdd_mul ((hbK_meas.pow 2).mono hm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbK_bdd ω) 2)
  have hnegWB_ge : (fun ω ↦ bK ω * Bᶜ.indicator (1 : Ω → ℝ) ω) ≤ᵐ[μ] -WB := by
    filter_upwards [hY_le, hb_nn] with ω hω hb0
    simp only [Pi.zero_apply] at hb0; dsimp only [WB, bK]
    by_cases hBc : ω ∈ Bᶜ
    · rw [Pi.neg_apply, Set.indicator_of_mem hBc, Set.indicator_of_mem hBc, Pi.one_apply, mul_one]
      by_cases hS : ω ∈ SK <;> [rw [Set.indicator_of_mem hS]; rw [Set.indicator_of_notMem hS]] <;>
        linarith [hω hBc]
    · simp [hBc]
  have hWB2_ge : (fun ω ↦ bK ω ^ 2 * Bᶜ.indicator (1 : Ω → ℝ) ω) ≤ᵐ[μ]
      Bᶜ.indicator (fun ω' ↦ (Y ω') ^ 2) := by
    filter_upwards [hY_le, hb_nn] with ω hω hb0
    simp only [Pi.zero_apply] at hb0; dsimp only [bK]
    by_cases hBc : ω ∈ Bᶜ
    · rw [Set.indicator_of_mem hBc, Set.indicator_of_mem hBc, Pi.one_apply, mul_one]
      by_cases hS : ω ∈ SK
      · rw [Set.indicator_of_mem hS]
        nlinarith [hω hBc, sq_nonneg (Y ω + b ω), sq_nonneg (Y ω - b ω)]
      · rw [Set.indicator_of_notMem hS, zero_pow two_ne_zero]; exact sq_nonneg _
    · simp [hBc]
  filter_upwards [hb_nn, hcond_sum, hp_sum, hp_nn, hpc_nn, hY2_split, hcs,
      (condExp_mono hbK_ind_int hWB_int.neg hnegWB_ge).trans (condExp_neg WB m).le,
      condExp_mul_of_stronglyMeasurable_left hbK_meas hbK_ind_int hIBc_int,
      condExp_mono (m := m) hbK2_ind_int (hY.integrable_sq.indicator hB.compl) hWB2_ge,
      condExp_mul_of_stronglyMeasurable_left (hbK_meas.pow 2) hbK2_ind_int hIBc_int] with
    ω hb0 hsum hpsum hp0 hpc0 hy2 hcsω hc1 hp_1 hc2 hp_2 hbK_le
  simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.one_apply]
    at hb0 hsum hpsum hp0 hpc0 hy2 hc1
  have hbK_eq : bK ω = b ω := Set.indicator_of_mem (show ω ∈ SK from ⟨hb0, hbK_le⟩) b
  change μ[(bK * Bᶜ.indicator (1 : Ω → ℝ)) | m] ω ≤ -μ[WB | m] ω at hc1
  change μ[(bK ^ 2 * Bᶜ.indicator (1 : Ω → ℝ)) | m] ω ≤ _ at hc2
  rw [hp_1] at hc1; rw [hp_2] at hc2
  simp only [Pi.mul_apply, Pi.pow_apply, hbK_eq] at hc1 hc2
  have hsq1 := (pow_le_pow_left₀ (mul_nonneg hb0 hpc0) (by linarith) 2).trans hcsω
  have hsq2 := mul_le_mul_of_nonneg_left hc2 hp0
  have hfactor : (b ω * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω) ^ 2 +
      μ[B.indicator (1 : Ω → ℝ) | m] ω * (b ω ^ 2 * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω) =
      b ω ^ 2 * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω := by
    linear_combination b ω ^ 2 * μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω * hpsum
  have hrhs : μ[B.indicator (1 : Ω → ℝ) | m] ω * μ[B.indicator (fun ω' ↦ (Y ω') ^ 2) | m] ω +
      μ[B.indicator (1 : Ω → ℝ) | m] ω * μ[Bᶜ.indicator (fun ω' ↦ (Y ω') ^ 2) | m] ω =
      μ[B.indicator (1 : Ω → ℝ) | m] ω * μ[fun ω' ↦ (Y ω') ^ 2 | m] ω := by
    linear_combination μ[B.indicator (1 : Ω → ℝ) | m] ω * hy2
  linarith [add_le_add hsq1 hsq2]

/-- **Conditional one-sided Cantelli escape inequality (ratio lower-bound form)**: under the
hypotheses of `condExp_cantelli_escape_mul_le`, at every sample point `ω` where `0 < b ω`,
`1 - μ[Y ^ 2 | m] ω / (b ω ^ 2 + μ[Y ^ 2 | m] ω) ≤ μ[B.indicator 1 | m] ω`, and hence
`1 - μ[Y ^ 2 | m] ω / b ω ^ 2 ≤ μ[B.indicator 1 | m] ω`. -/
theorem condExp_cantelli_escape_ge_of_pos [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {Y b : Ω → ℝ} (hY : MemLp Y 2 μ) (hY_zero : μ[Y | m] =ᵐ[μ] 0)
    (hb_meas : StronglyMeasurable[m] b) (hb_nn : 0 ≤ᵐ[μ] b)
    {B : Set Ω} (hB : MeasurableSet B)
    (hY_le : ∀ᵐ ω ∂μ, ω ∈ Bᶜ → Y ω ≤ -b ω) :
    ∀ᵐ ω ∂μ, 0 < b ω →
      1 - μ[fun ω' ↦ (Y ω') ^ 2 | m] ω / (b ω ^ 2 + μ[fun ω' ↦ (Y ω') ^ 2 | m] ω) ≤
        μ[B.indicator (1 : Ω → ℝ) | m] ω ∧
      1 - μ[fun ω' ↦ (Y ω') ^ 2 | m] ω / b ω ^ 2 ≤
        μ[B.indicator (1 : Ω → ℝ) | m] ω := by
  have hmul := condExp_cantelli_escape_mul_le hm hY hY_zero hb_meas hb_nn hB hY_le
  have hIB_int : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hIBc_int : Integrable (Bᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB.compl
  have hp_sum : μ[B.indicator (1 : Ω → ℝ) | m] + μ[Bᶜ.indicator (1 : Ω → ℝ) | m] =ᵐ[μ] 1 := by
    refine (condExp_add hIB_int hIBc_int m).symm.trans ?_
    rw [Set.indicator_self_add_compl B (1 : Ω → ℝ)]
    exact EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
  filter_upwards [hmul, hp_sum, condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg (Y ω'))] with
    ω hmω hps hv0 hb_pos
  simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hps hv0
  let p := μ[B.indicator (1 : Ω → ℝ) | m] ω
  let q := μ[Bᶜ.indicator (1 : Ω → ℝ) | m] ω
  let v := μ[fun ω' ↦ (Y ω') ^ 2 | m] ω
  change b ω ^ 2 * q ≤ p * v at hmω; change p + q = 1 at hps; change 0 ≤ v at hv0
  have hb2_pos : 0 < b ω ^ 2 := sq_pos_of_pos hb_pos
  have hden_pos : 0 < b ω ^ 2 + v := by linarith
  have h1 : 1 - v / (b ω ^ 2 + v) ≤ p := by
    have : q ≤ v / (b ω ^ 2 + v) := (le_div_iff₀ hden_pos).mpr (by nlinarith)
    linarith
  exact ⟨h1, by
    linarith [div_le_div_of_nonneg_left hv0 hb2_pos (by linarith : b ω ^ 2 ≤ b ω ^ 2 + v)]⟩

end ConditionalCantelli

/-! ### Stopped martingale $L^2$ optional stopping -/

section StoppedMartingaleL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Summability of the real-shifted quadratic tail series `k ↦ ((k + M : ℝ) + d)⁻¹ ^ 2` whenever
`1 < (M : ℝ) + d`. -/
theorem summable_inv_sq_nat_add_real {M : ℕ} {d : ℝ} (hMd : 1 < (M : ℝ) + d) :
    Summable (fun k : ℕ ↦ (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (-d)
  have htail : Summable (fun k : ℕ ↦ (((k + m₀ + M : ℕ) : ℝ) + d)⁻¹ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_nat_add_iff 1).mpr
        (by simpa only [inv_pow] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)))
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + m₀ + M : ℕ) : ℝ) + d := by
      have hm₀' : 0 ≤ (m₀ : ℝ) + d := by linarith
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      by_cases hk0 : k = 0
      · subst hk0; push_cast; linarith
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
        push_cast; linarith
    simpa only [inv_pow] using inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith)
  exact (summable_nat_add_iff m₀).mp (htail.congr fun k ↦ by push_cast; ring_nf)

/-- General real-shifted tail quadratic-series telescoping bound: for every `M : ℕ` and `d : ℝ`
satisfying `1 < (M : ℝ) + d`, `∑' k : ℕ, (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2 ≤ ((M : ℝ) + d - 1)⁻¹`. -/
theorem tsum_inv_sq_nat_add_real_le {M : ℕ} {d : ℝ} (hMd : 1 < (M : ℝ) + d) :
    (∑' k : ℕ, (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2) ≤ ((M : ℝ) + d - 1)⁻¹ := by
  have htele_sum : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2 ≤ ((M : ℝ) + d - 1)⁻¹ := fun m ↦ by
    let g (j : ℕ) : ℝ := (((j + M : ℕ) : ℝ) + d - 1)⁻¹
    have hstep : ∀ k : ℕ, (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2 ≤ g k - g (k + 1) := fun k ↦ by
      have ha : 0 < ((k + M : ℕ) : ℝ) + d - 1 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; linarith
      have hb : ((k + 1 + M : ℕ) : ℝ) + d - 1 = ((k + M : ℕ) : ℝ) + d := by push_cast; ring
      dsimp only [g]; rw [hb, inv_sub_inv ha.ne' (by linarith),
        show ((k + M : ℕ) : ℝ) + d - (((k + M : ℕ) : ℝ) + d - 1) = 1 by ring, inv_pow, one_div]
      exact inv_anti₀ (mul_pos ha (by linarith)) (by nlinarith)
    calc ∑ k ∈ Finset.range m, (((k + M : ℕ) : ℝ) + d)⁻¹ ^ 2
        ≤ ∑ k ∈ Finset.range m, (g k - g (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = g 0 - g m := Finset.sum_range_sub' g m
      _ ≤ ((M : ℝ) + d - 1)⁻¹ := by
          dsimp only [g]; simp only [zero_add, sub_le_self_iff]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          exact inv_nonneg.mpr (by push_cast; linarith)
  exact (summable_inv_sq_nat_add_real hMd).tsum_le_of_sum_range_le htele_sum

/-- Tail quadratic-series telescoping bound: for every `N ≥ 2`,
`∑' k : ℕ, ((k + N : ℕ) : ℝ)⁻¹ ^ 2 ≤ ((N - 1 : ℕ) : ℝ)⁻¹`. -/
theorem tsum_inv_sq_nat_add_le {N : ℕ} (hN : 2 ≤ N) :
    (∑' k : ℕ, ((k + N : ℕ) : ℝ)⁻¹ ^ 2) ≤ ((N - 1 : ℕ) : ℝ)⁻¹ := by
  have h1 : 1 < (N : ℝ) + 0 := by exact_mod_cast (by omega : 1 < N + 0)
  simpa only [add_zero, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] using
    tsum_inv_sq_nat_add_real_le (M := N) (d := 0) h1

/-- Truncated tail series identity: for any summable `g : ℕ → ℝ`, `M : ℕ`, and `a : ℝ`,
`j ↦ if M ≤ j then g j * a else 0` is summable with sum `a * ∑' j : ℕ, g (j + M)`. -/
theorem summable_and_tsum_if_ge_mul (M : ℕ) {g : ℕ → ℝ} (hg : Summable g) (a : ℝ) :
    Summable (fun j : ℕ ↦ if M ≤ j then g j * a else 0) ∧
      (∑' j : ℕ, if M ≤ j then g j * a else 0) = a * ∑' j : ℕ, g (j + M) := by
  have hshift : Summable (fun j : ℕ ↦ g (j + M) * a) :=
    ((summable_nat_add_iff M).mpr hg).mul_right a
  have hsum : Summable (fun j : ℕ ↦ if M ≤ j then g j * a else 0) :=
    (summable_nat_add_iff M).mp (hshift.congr fun j ↦ by rw [ite_eq_left (Nat.le_add_left M j)])
  refine ⟨hsum, ?_⟩
  rw [← hsum.sum_add_tsum_nat_add M,
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_add]
  exact (tsum_congr fun j ↦ by rw [ite_eq_left (Nat.le_add_left M j), mul_comm]).trans tsum_mul_left

/-- Summability of the shifted $p$-series `j ↦ ((M : ℝ) + (j : ℝ)) ^ (-(1 + β))` for `0 < β`. -/
theorem summable_rpow_neg_one_sub {M : ℕ} {β : ℝ} (hβ : 0 < β) :
    Summable (fun j : ℕ ↦ ((M : ℝ) + (j : ℝ)) ^ (-(1 + β))) := by
  have hbase : Summable (fun j : ℕ ↦ ((j + M : ℕ) : ℝ) ^ (-(1 + β))) :=
    (summable_nat_add_iff M).mpr (Real.summable_nat_rpow.mpr (by linarith))
  exact hbase.congr fun j ↦ by push_cast; ring_nf

/-- General tail $p$-series telescoping comparison bound: for every `2 ≤ M` and `0 < β`,
`∑' j : ℕ, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β)) ≤ (1 / β) * ((M : ℝ) - 1) ^ (-β)`. -/
theorem tsum_rpow_neg_one_sub_le {M : ℕ} (hM : 2 ≤ M) {β : ℝ} (hβ : 0 < β) :
    (∑' j : ℕ, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β))) ≤ (1 / β) * ((M : ℝ) - 1) ^ (-β) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hstep : ∀ j : ℕ, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β)) ≤
      (1 / β) * (((M : ℝ) - 1 + (j : ℝ)) ^ (-β) -
        ((M : ℝ) - 1 + ((j + 1 : ℕ) : ℝ)) ^ (-β)) := fun j ↦ by
    set x : ℝ := (M : ℝ) - 1 + (j : ℝ)
    have hx : 0 < x := by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hx1 : 0 < x + 1 := by linarith
    have hu : 0 < (x + 1) / x := div_pos hx1 hx
    have hlog_ge : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
      have hexp := Real.add_one_le_exp (-Real.log ((x + 1) / x))
      rw [Real.exp_neg, Real.exp_log hu, inv_div] at hexp
      have hsub : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [hx1.ne']; ring
      linarith
    have hrpow_ge : 1 + β / (x + 1) ≤ (x + 1) ^ β / x ^ β := by
      calc 1 + β / (x + 1)
          = β * (1 / (x + 1)) + 1 := by ring
        _ ≤ β * Real.log ((x + 1) / x) + 1 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hlog_ge hβ.le) 1
        _ ≤ Real.exp (β * Real.log ((x + 1) / x)) := Real.add_one_le_exp _
        _ = ((x + 1) / x) ^ β := by rw [Real.rpow_def_of_pos hu, mul_comm]
        _ = (x + 1) ^ β / x ^ β := Real.div_rpow hx1.le hx.le β
    have hxβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx β
    have hx1β_pos : 0 < (x + 1) ^ β := Real.rpow_pos_of_pos hx1 β
    have hdiv : ((x + 1) * (x + 1) ^ β)⁻¹ ≤ (1 / β) * ((x ^ β)⁻¹ - ((x + 1) ^ β)⁻¹) := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hrpow_ge 1)
        (div_nonneg zero_le_one (mul_pos hβ hx1β_pos).le)
      have hlhs : 1 / (β * (x + 1) ^ β) * (1 + β / (x + 1) - 1) =
          ((x + 1) * (x + 1) ^ β)⁻¹ := by
        field_simp [hβ.ne', hx1.ne', hx1β_pos.ne']; ring
      have hrhs : 1 / (β * (x + 1) ^ β) * ((x + 1) ^ β / x ^ β - 1) =
          (1 / β) * ((x ^ β)⁻¹ - ((x + 1) ^ β)⁻¹) := by
        field_simp [hβ.ne', hxβ_pos.ne', hx1β_pos.ne']
      linarith
    have hx1_eq : x + 1 = (M : ℝ) + (j : ℝ) := by dsimp only [x]; ring
    have hx_next : x + 1 = (M : ℝ) - 1 + ((j + 1 : ℕ) : ℝ) := by
      dsimp only [x]; push_cast; ring
    have hlhs_rpow : ((M : ℝ) + (j : ℝ)) ^ (-(1 + β)) = ((x + 1) * (x + 1) ^ β)⁻¹ := by
      rw [← hx1_eq, Real.rpow_neg hx1.le, Real.rpow_add hx1 1 β, Real.rpow_one]
    rw [hlhs_rpow, Real.rpow_neg hx.le, ← hx_next, Real.rpow_neg hx1.le]
    exact hdiv
  have htele_sum : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β)) ≤
      (1 / β) * ((M : ℝ) - 1) ^ (-β) := fun m ↦ by
    calc ∑ j ∈ Finset.range m, ((M : ℝ) + (j : ℝ)) ^ (-(1 + β))
        ≤ ∑ j ∈ Finset.range m, (1 / β) *
            (((M : ℝ) - 1 + (j : ℝ)) ^ (-β) - ((M : ℝ) - 1 + ((j + 1 : ℕ) : ℝ)) ^ (-β)) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (1 / β) * (((M : ℝ) - 1 + ((0 : ℕ) : ℝ)) ^ (-β) -
            ((M : ℝ) - 1 + (m : ℝ)) ^ (-β)) := by
          rw [← Finset.mul_sum,
            Finset.sum_range_sub' (fun j : ℕ ↦ ((M : ℝ) - 1 + (j : ℝ)) ^ (-β)) m]
      _ ≤ (1 / β) * ((M : ℝ) - 1) ^ (-β) := by
          rw [Nat.cast_zero, add_zero]
          refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (by positivity)
          exact Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) _
  exact (summable_rpow_neg_one_sub hβ).tsum_le_of_sum_range_le htele_sum

private lemma stoppedMartingaleSum_condExp_eq_zero [IsFiniteMeasure μ]
    {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ)
    {τ T : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hT : IsStoppingTime ℱ T)
    {ΔM : Ω → ℝ} (hΔM_L2 : MemLp ΔM 2 μ)
    (hw_L2 : ∀ k : ℕ, MemLp (fun ω ↦
      ({ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ) ω) • d k ω)
      2 μ)
    (hS_L2 : ∀ n, MemLp (weightedNoiseSum (fun k ↦
      {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ)) d n) 2 μ)
    (hg_lim : Tendsto (fun n ↦ (hS_L2 n).toLp (weightedNoiseSum (fun k ↦
      {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ)) d n))
      atTop (𝓝 (hΔM_L2.toLp ΔM))) :
    μ[ΔM | hτ.measurableSpace] =ᵐ[μ] 0 := by
  let I : ℕ → Set Ω := fun k ↦ {ω | τ ω ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω}
  let w : ℕ → Ω → ℝ := fun k ↦ (I k).indicator (1 : Ω → ℝ)
  let S : ℕ → Ω → ℝ := weightedNoiseSum w d
  refine (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le
    (hΔM_L2.integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun A hA hμA ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hA_m0 : MeasurableSet A := hτ.measurableSpace_le A hA
  have hSn_zero : ∀ n : ℕ, ∫ ω in A, S n ω ∂μ = 0 := fun n ↦ by
    simp_rw [show ∀ ω, S n ω = ∑ k ∈ Finset.range n, w k ω • d k ω from
      fun ω ↦ weightedNoiseSum_def w d n ω]
    rw [integral_finsetSum _ fun k _ ↦ ((hw_L2 k).integrable one_le_two).integrableOn]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hAI_meas : MeasurableSet[ℱ k] (A ∩ I k) := by
      have heq : A ∩ I k = (A ∩ {ω | τ ω ≤ (k : WithTop ℕ)}) ∩ {ω | (k : WithTop ℕ) < T ω} := by
        ext ω; simp [I, and_assoc]
      exact heq ▸ (hA.2 k).inter (hT.measurableSet_gt k)
    have hind : A.indicator (fun ω ↦ w k ω • d k ω) = (A ∩ I k).indicator (d k) := by
      ext ω; dsimp only [w]
      by_cases hωA : ω ∈ A
      · by_cases hωI : ω ∈ I k
        · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωI,
            Set.indicator_of_mem (show ω ∈ A ∩ I k from ⟨hωA, hωI⟩), Pi.one_apply, one_smul]
        · rw [Set.indicator_of_mem hωA, Set.indicator_of_notMem hωI, zero_smul,
            Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωI h.2)]
      · rw [Set.indicator_of_notMem hωA,
          Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωA h.1)]
    rw [← integral_indicator hA_m0, hind, integral_indicator (ℱ.le k _ hAI_meas),
      ← setIntegral_condExp (ℱ.le k) (hd.integrable k) hAI_meas,
      setIntegral_congr_ae (ℱ.le k _ hAI_meas) ((hd.condExp_ae_eq_zero k).mono fun _ h _ ↦ h)]
    simp
  have hlim_int : Tendsto (fun n ↦ ∫ ω in A, S n ω ∂μ) atTop (𝓝 (∫ ω in A, ΔM ω ∂μ)) := by
    have h1 := Filter.Tendsto.inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := indicatorConstLp 2 hA_m0 hμA.ne (1 : ℝ))) hg_lim
    rw [L2.inner_indicatorConstLp_one hA_m0 hμA.ne,
      setIntegral_congr_ae hA_m0 (hΔM_L2.coeFn_toLp.mono fun _ h _ ↦ h)] at h1
    exact h1.congr fun n ↦ by
      rw [L2.inner_indicatorConstLp_one hA_m0 hμA.ne]
      exact setIntegral_congr_ae hA_m0 ((hS_L2 n).coeFn_toLp.mono fun _ h _ ↦ h)
  simp_rw [hSn_zero] at hlim_int
  simpa only [integral_zero] using (tendsto_nhds_unique hlim_int tendsto_const_nhds).symm

private lemma stoppedMartingaleSum_setIntegral_sq_eq [IsFiniteMeasure μ]
    {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ k, MemLp (d k) 2 μ)
    {τ T : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hT : IsStoppingTime ℱ T)
    (hsum : Summable (fun k : ℕ ↦
      ∫ ω, {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator
        (fun ω' ↦ (d k ω') ^ 2) ω ∂μ))
    {ΔM : Ω → ℝ} (hΔM_L2 : MemLp ΔM 2 μ)
    (hS_L2 : ∀ n, MemLp (weightedNoiseSum (fun k ↦
      {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ)) d n) 2 μ)
    (hΔM_L2_lim : Tendsto (fun n ↦ eLpNorm (weightedNoiseSum (fun k ↦
      {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ)) d n - ΔM)
      2 μ) atTop (𝓝 0))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A, (ΔM ω) ^ 2 ∂μ =
      ∑' k : ℕ, ∫ ω in A ∩ {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'},
        (d k ω) ^ 2 ∂μ := by
  let I : ℕ → Set Ω := fun k ↦ {ω | τ ω ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω}
  have hI_meas : ∀ k, MeasurableSet[ℱ k] (I k) := fun k ↦ (hτ k).inter (hT.measurableSet_gt k)
  let w : ℕ → Ω → ℝ := fun k ↦ (I k).indicator (1 : Ω → ℝ)
  let S : ℕ → Ω → ℝ := weightedNoiseSum w d
  have hA_m0 : MeasurableSet A := hτ.measurableSpace_le A hA
  let wA : ℕ → Ω → ℝ := fun k ↦ (A ∩ I k).indicator (1 : Ω → ℝ)
  have hAI_meas : ∀ k, MeasurableSet[ℱ k] (A ∩ I k) := fun k ↦ by
    have heq : A ∩ I k = (A ∩ {ω | τ ω ≤ (k : WithTop ℕ)}) ∩ {ω | (k : WithTop ℕ) < T ω} := by
      ext ω; simp [I, and_assoc]
    exact heq ▸ (hA.2 k).inter (hT.measurableSet_gt k)
  have hwA_adp : StronglyAdapted ℱ wA := fun k ↦ stronglyMeasurable_const.indicator (hAI_meas k)
  have hwA_L2 : ∀ k, MemLp (fun ω ↦ wA k ω • d k ω) 2 μ := fun k ↦
    (hd_L2 k).of_le_mul (c := 1)
      (((hwA_adp k).mono (ℱ.le k)).aestronglyMeasurable.smul (hd_L2 k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul]
        dsimp only [wA]
        by_cases hω : ω ∈ A ∩ I k
        · rw [Set.indicator_of_mem hω, Pi.one_apply, abs_one, one_mul]
        · rw [Set.indicator_of_notMem hω, abs_zero, zero_mul]
          exact abs_nonneg _)
  have hSnA_eq : ∀ n ω, A.indicator (S n) ω = weightedNoiseSum wA d n ω := fun n ω ↦ by
    dsimp only [S]
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, weightedNoiseSum_def, weightedNoiseSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w, wA]
      by_cases hωI : ω ∈ I k
      · rw [Set.indicator_of_mem hωI,
          Set.indicator_of_mem (show ω ∈ A ∩ I k from ⟨hωA, hωI⟩)]
      · rw [Set.indicator_of_notMem hωI,
          Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωI h.2)]
    · rw [Set.indicator_of_notMem hωA, weightedNoiseSum_def]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [wA]
        rw [Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωA h.1), zero_smul]
  have hSn_sq : ∀ n, ∫ ω in A, (S n ω) ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ∫ ω in A ∩ I k, (d k ω) ^ 2 ∂μ := fun n ↦ by
    have h1 : ∫ ω in A, (S n ω) ^ 2 ∂μ = ∫ ω, ‖weightedNoiseSum wA d n ω‖ ^ 2 ∂μ := by
      rw [← integral_indicator hA_m0]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← hSnA_eq n ω, Real.norm_eq_abs, sq_abs]
      by_cases hωA : ω ∈ A <;> simp [hωA]
    rw [h1, hd.integral_norm_weightedNoiseSum_sq_eq hwA_adp hwA_L2 n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← integral_indicator (ℱ.le k _ (hAI_meas k))]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [wA]
    by_cases hω : ω ∈ A ∩ I k
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, one_pow, one_mul,
        Real.norm_eq_abs, sq_abs]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_pow two_ne_zero, zero_mul]
  have hsumA : Summable (fun k : ℕ ↦ ∫ ω in A ∩ I k, (d k ω) ^ 2 ∂μ) := by
    refine Summable.of_nonneg_of_le (fun k ↦ setIntegral_nonneg (ℱ.le k _ (hAI_meas k))
      fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum
    rw [← integral_indicator (ℱ.le k _ (hAI_meas k))]
    refine integral_mono ((hd_L2 k).integrable_sq.indicator (ℱ.le k _ (hAI_meas k)))
      ((hd_L2 k).integrable_sq.indicator (ℱ.le k _ (hI_meas k))) fun ω ↦ ?_
    change (A ∩ I k).indicator (fun ω' ↦ d k ω' ^ 2) ω ≤ (I k).indicator (fun ω' ↦ d k ω' ^ 2) ω
    by_cases hωI : ω ∈ I k
    · rw [Set.indicator_of_mem hωI]
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ I k from ⟨hωA, hωI⟩)]
      · rw [Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωA h.1)]; exact sq_nonneg _
    · rw [Set.indicator_of_notMem hωI,
        Set.indicator_of_notMem (show ω ∉ A ∩ I k from fun h ↦ hωI h.2)]
  have hlim_rhs : Tendsto (fun n ↦ ∫ ω in A, (S n ω) ^ 2 ∂μ) atTop
      (𝓝 (∑' k : ℕ, ∫ ω in A ∩ I k, (d k ω) ^ 2 ∂μ)) := by
    simp_rw [hSn_sq]; exact hsumA.hasSum.tendsto_sum_nat
  have hSnA_lim : Tendsto (fun n ↦ ((hS_L2 n).indicator hA_m0.nullMeasurableSet).toLp
      (A.indicator (S n))) atTop (𝓝 ((hΔM_L2.indicator hA_m0.nullMeasurableSet).toLp
      (A.indicator ΔM))) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ (hS_L2 n).indicator
      hA_m0.nullMeasurableSet) (A.indicator ΔM) (hΔM_L2.indicator hA_m0.nullMeasurableSet)).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔM_L2_lim
        (fun _ ↦ bot_le) fun n ↦ ?_)
    have heq : A.indicator (S n) - A.indicator ΔM = A.indicator (S n - ΔM) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [heq]; exact eLpNorm_indicator_le (S n - ΔM) hA_m0.nullMeasurableSet
  have hlim_lhs : Tendsto (fun n ↦ ∫ ω in A, (S n ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω in A, (ΔM ω) ^ 2 ∂μ)) := by
    have hinner := Filter.Tendsto.inner (𝕜 := ℝ) hSnA_lim hSnA_lim
    have hval : ∀ (f : Ω → ℝ) (hf : MemLp f 2 μ),
        inner ℝ ((hf.indicator hA_m0.nullMeasurableSet).toLp (A.indicator f))
          ((hf.indicator hA_m0.nullMeasurableSet).toLp (A.indicator f)) =
          ∫ ω in A, (f ω) ^ 2 ∂μ := fun f hf ↦ by
      rw [L2.inner_def, ← integral_indicator hA_m0]
      refine integral_congr_ae
        ((hf.indicator hA_m0.nullMeasurableSet).coeFn_toLp.mono fun ω hω ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial, hω]
      by_cases hAω : ω ∈ A <;> simp [hAω, sq]
    rw [hval ΔM hΔM_L2] at hinner
    exact hinner.congr fun n ↦ hval (S n) (hS_L2 n)
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Stopped martingale $L^2$ optional stopping**: let `d : ℕ → Ω → ℝ` be a real
martingale-difference sequence with respect to `(ℱ, μ)` on a finite measure space, with
`d k ∈ L²(μ)` for every `k`. Let `τ ≤ T` be `ℱ`-stopping times such that
`∑ k, ∫ 1_{τ ≤ k < T} (d k)² < ∞`. Then there exists `ΔM ∈ L²(μ)` such that:
1. on `{T ≠ ⊤}`, `ΔM ω = ∑ k ∈ Finset.Ico (τ ω).untopA (T ω).untopA, d k ω` `μ`-a.e.;
2. `μ[ΔM | hτ.measurableSpace] =ᵐ[μ] 0`;
3. for every `hτ`-measurable set `A`,
   `∫ ω in A, (ΔM ω) ^ 2 ∂μ = ∑' k : ℕ, ∫ ω in A ∩ {τ ≤ k < T}, (d k ω) ^ 2 ∂μ`. -/
theorem exists_stopped_martingaleSum_memLp_two [IsFiniteMeasure μ]
    {d : ℕ → Ω → ℝ} (hd : IsMartingaleDifference d ℱ μ) (hd_L2 : ∀ k, MemLp (d k) 2 μ)
    {τ T : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hT : IsStoppingTime ℱ T) (hτT : τ ≤ T)
    (hsum : Summable (fun k : ℕ ↦
      ∫ ω, {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'}.indicator
        (fun ω' ↦ (d k ω') ^ 2) ω ∂μ)) :
    ∃ ΔM : Ω → ℝ, MemLp ΔM 2 μ ∧
      (∀ᵐ ω ∂μ, T ω ≠ ⊤ →
        ΔM ω = ∑ k ∈ Finset.Ico (τ ω).untopA (T ω).untopA, d k ω) ∧
      μ[ΔM | hτ.measurableSpace] =ᵐ[μ] 0 ∧
      ∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
        ∫ ω in A, (ΔM ω) ^ 2 ∂μ =
          ∑' k : ℕ, ∫ ω in A ∩ {ω' | τ ω' ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω'},
            (d k ω) ^ 2 ∂μ := by
  let I : ℕ → Set Ω := fun k ↦ {ω | τ ω ≤ (k : WithTop ℕ) ∧ (k : WithTop ℕ) < T ω}
  have hI_meas : ∀ k, MeasurableSet[ℱ k] (I k) := fun k ↦ (hτ k).inter (hT.measurableSet_gt k)
  let w : ℕ → Ω → ℝ := fun k ↦ (I k).indicator (1 : Ω → ℝ)
  have hw_adp : StronglyAdapted ℱ w := fun k ↦ stronglyMeasurable_const.indicator (hI_meas k)
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 μ := fun k ↦
    (hd_L2 k).of_le_mul (c := 1)
      (((hw_adp k).mono (ℱ.le k)).aestronglyMeasurable.smul (hd_L2 k).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul]
        dsimp only [w]
        by_cases hω : ω ∈ I k
        · rw [Set.indicator_of_mem hω, Pi.one_apply, abs_one, one_mul]
        · rw [Set.indicator_of_notMem hω, abs_zero, zero_mul]
          exact abs_nonneg _)
  have hsum_w : Summable (fun k ↦ ∫ ω, w k ω ^ 2 * ‖d k ω‖ ^ 2 ∂μ) :=
    hsum.congr fun k ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [w]
      by_cases hω : ω ∈ I k
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, one_pow, one_mul,
          Real.norm_eq_abs, sq_abs]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_pow two_ne_zero,
          zero_mul])
  let S : ℕ → Ω → ℝ := weightedNoiseSum w d
  have hS_L2 : ∀ n, MemLp (S n) 2 μ := memLp_weightedNoiseSum hw_L2
  obtain ⟨ΔM, hΔM_L2, hΔM_L2_lim, hΔM_ae_lim⟩ :=
    hd.exists_memLp_two_and_ae_tendsto_weightedNoiseSum hw_adp hw_L2 hsum_w
  have hg_lim : Tendsto (fun n ↦ (hS_L2 n).toLp (S n)) atTop (𝓝 (hΔM_L2.toLp ΔM)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hS_L2 ΔM hΔM_L2).mpr hΔM_L2_lim
  have hsubseq_ae : ∀ᵐ ω ∂μ, T ω ≠ ⊤ →
      ΔM ω = ∑ k ∈ Finset.Ico (τ ω).untopA (T ω).untopA, d k ω := by
    filter_upwards [hΔM_ae_lim] with ω hω hT_ne
    have hτ_ne : τ ω ≠ ⊤ := ne_top_of_le_ne_top hT_ne (hτT ω)
    refine tendsto_nhds_unique hω
      (tendsto_atTop_of_eventually_const (i₀ := (T ω).untopA) fun n hn ↦ ?_)
    rw [weightedNoiseSum_def]
    have hsub : Finset.Ico (τ ω).untopA (T ω).untopA ⊆ Finset.range n := fun k hk ↦
      Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hn)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hk_mem : ω ∈ I k :=
        ⟨(WithTop.untopA_le_iff hτ_ne).mp hk1, (WithTop.lt_untopA_iff hT_ne).mp hk2⟩
      rw [show w k ω = 1 from Set.indicator_of_mem hk_mem _, one_smul]
    · intro k _ hnot
      have hk_not : ω ∉ I k := fun hmem ↦ hnot (Finset.mem_Ico.mpr
        ⟨(WithTop.untopA_le_iff hτ_ne).mpr hmem.1, (WithTop.lt_untopA_iff hT_ne).mpr hmem.2⟩)
      rw [show w k ω = 0 from Set.indicator_of_notMem hk_not _, zero_smul]
  exact ⟨ΔM, hΔM_L2, hsubseq_ae,
    stoppedMartingaleSum_condExp_eq_zero hd hτ hT hΔM_L2 hw_L2 hS_L2 hg_lim,
    fun _ hA ↦ stoppedMartingaleSum_setIntegral_sq_eq hd hd_L2 hτ hT hsum hΔM_L2 hS_L2
      hΔM_L2_lim hA⟩

/-- Pointwise a.e. conditional-expectation upper bound from set integrals: if `f` and `V` are
integrable, `V` is `m`-strongly measurable (`m ≤ mΩ`), and `∫_A f ≤ ∫_A V` for every
`m`-measurable set `A`, then `μ[f | m] ≤ᵐ[μ] V`. -/
theorem condExp_le_of_forall_setIntegral_le [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f V : Ω → ℝ}
    (hf : Integrable f μ) (hV_meas : StronglyMeasurable[m] V) (hV_int : Integrable V μ)
    (hle : ∀ A : Set Ω, MeasurableSet[m] A → ∫ ω in A, f ω ∂μ ≤ ∫ ω in A, V ω ∂μ) :
    μ[f | m] ≤ᵐ[μ] V := by
  have hsm : StronglyMeasurable[m] (V - μ[f | m]) := hV_meas.sub stronglyMeasurable_condExp
  have hint_trim : Integrable (V - μ[f | m]) (μ.trim hm) :=
    (hV_int.sub integrable_condExp).trim hm hsm
  have hnn_trim : 0 ≤ᵐ[μ.trim hm] V - μ[f | m] :=
    ae_nonneg_of_forall_setIntegral_nonneg hint_trim fun A hA _ ↦ by
      rw [← setIntegral_trim hm hsm hA,
        integral_sub' hV_int.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp hm hf hA]
      linarith [hle A hA]
  exact (ae_le_of_ae_le_trim hnn_trim).mono fun ω hω ↦ by
    simp only [Pi.zero_apply, Pi.sub_apply] at hω; linarith

end StoppedMartingaleL2

/-! ### Reciprocal-supermartingale power-growth lower bound for reinforced counting processes -/

section ReinforcementPowerGrowth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma supermartingale_rpow_div_step [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℝ} {c d β : ℝ}
    (hW_adp : StronglyAdapted ℱ W)
    (hW_ge1 : ∀ n ω, 1 ≤ W n ω)
    (hW_step : ∀ n ω, W (n + 1) ω = W n ω ∨ W (n + 1) ω = W n ω + 1)
    (hc : 0 < c) (hd : 1 ≤ d)
    (hβ_pos : 0 < β) (hβ_le : β ≤ min (c / 4) (1 / 2))
    (hcond_step : ∀ n,
      (fun ω ↦ c * W n ω / ((n : ℝ) + d)) ≤ᵐ[μ] μ[fun ω ↦ W (n + 1) ω - W n ω | ℱ n])
    (hW_int : ∀ n, Integrable (fun ω ↦ W (n + 1) ω - W n ω) μ) (n : ℕ) :
    μ[fun ω ↦ (((n + 1 : ℕ) : ℝ) + d) ^ β / W (n + 1) ω | ℱ n] ≤ᵐ[μ]
      fun ω ↦ ((n : ℝ) + d) ^ β / W n ω := by
  have hrec_inv : ∀ ω, (W (n + 1) ω)⁻¹ =
      (W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ * (W (n + 1) ω - W n ω) := fun ω ↦ by
    have hWn : (0 : ℝ) < W n ω := by linarith [hW_ge1 n ω]
    have hWn1 : (0 : ℝ) < W n ω + 1 := by linarith
    rcases hW_step n ω with h | h <;> [rw [h]; (rw [h]; field_simp [hWn.ne', hWn1.ne'])] <;> ring
  have hcoeff_meas : StronglyMeasurable[ℱ n] (fun ω ↦ (W n ω * (W n ω + 1))⁻¹) :=
    (((hW_adp n).measurable.mul
      ((hW_adp n).measurable.add measurable_const)).inv).stronglyMeasurable
  have hinv_meas : StronglyMeasurable[ℱ n] (fun ω ↦ (W n ω)⁻¹) :=
    (hW_adp n).measurable.inv.stronglyMeasurable
  have hprod_int : Integrable (fun ω ↦ (W n ω * (W n ω + 1))⁻¹ * (W (n + 1) ω - W n ω)) μ :=
    (hW_int n).bdd_mul (hcoeff_meas.mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      have h1 := hW_ge1 n ω
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by nlinarith))]
      exact inv_le_one_of_one_le₀ (by nlinarith))
  have hinv_int : Integrable (fun ω ↦ (W n ω)⁻¹) μ :=
    (integrable_const (1 : ℝ)).mono' (hinv_meas.mono (ℱ.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [hW_ge1 n ω]))]
        exact inv_le_one_of_one_le₀ (hW_ge1 n ω))
  have hcond_inv : μ[fun ω ↦ (W (n + 1) ω)⁻¹ | ℱ n] =ᵐ[μ]
      fun ω ↦ (W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ *
        μ[fun ω' ↦ W (n + 1) ω' - W n ω' | ℱ n] ω := by
    rw [show (fun ω ↦ (W (n + 1) ω)⁻¹) =
      (fun ω ↦ (W n ω)⁻¹) - fun ω ↦ (W n ω * (W n ω + 1))⁻¹ * (W (n + 1) ω - W n ω) from
      funext hrec_inv]
    have hself := condExp_of_stronglyMeasurable (ℱ.le n) hinv_meas hinv_int
    filter_upwards [condExp_sub hinv_int hprod_int (ℱ n),
      condExp_mul_of_stronglyMeasurable_left hcoeff_meas hprod_int (hW_int n)] with ω hs hp
    simp only [Pi.sub_apply] at hs ⊢
    change μ[(fun ω ↦ (W n ω * (W n ω + 1))⁻¹) * fun ω ↦ W (n + 1) ω - W n ω | ℱ n] ω = _ at hp
    rw [hs, congrFun hself ω]
    change (W n ω)⁻¹ -
      μ[(fun ω ↦ (W n ω * (W n ω + 1))⁻¹) * fun ω ↦ W (n + 1) ω - W n ω | ℱ n] ω = _
    rw [hp, Pi.mul_apply]
  have hcond_inv_nn : 0 ≤ᵐ[μ] μ[fun ω ↦ (W (n + 1) ω)⁻¹ | ℱ n] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ inv_nonneg.mpr (by linarith [hW_ge1 (n + 1) ω]))
  have hcond_Un1 : μ[fun ω ↦ (((n + 1 : ℕ) : ℝ) + d) ^ β / W (n + 1) ω | ℱ n] =ᵐ[μ]
      fun ω ↦ (((n + 1 : ℕ) : ℝ) + d) ^ β *
        ((W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ *
          μ[fun ω' ↦ W (n + 1) ω' - W n ω' | ℱ n] ω) := by
    rw [show (fun ω ↦ (((n + 1 : ℕ) : ℝ) + d) ^ β / W (n + 1) ω) =
        (((n + 1 : ℕ) : ℝ) + d) ^ β • fun ω ↦ (W (n + 1) ω)⁻¹ by
      ext ω; simp [div_eq_mul_inv, smul_eq_mul]]
    filter_upwards [condExp_smul ((((n + 1 : ℕ) : ℝ) + d) ^ β) (fun ω ↦ (W (n + 1) ω)⁻¹) (ℱ n),
      hcond_inv] with ω hsm hi
    simp only [Pi.smul_apply, smul_eq_mul] at hsm ⊢; rw [hsm, hi]
  have hnd_pos : (0 : ℝ) < (n : ℝ) + d := by positivity
  have hbeta_le1 : β ≤ 1 := (hβ_le.trans (min_le_right _ _)).trans (by norm_num)
  have hrpow_ratio : (((n + 1 : ℕ) : ℝ) + d) ^ β ≤
      ((n : ℝ) + d) ^ β * (1 + β / ((n : ℝ) + d)) := by
    rw [show ((n + 1 : ℕ) : ℝ) + d = ((n : ℝ) + d) * (1 + 1 / ((n : ℝ) + d)) by
      push_cast; field_simp [hnd_pos.ne']; ring, Real.mul_rpow hnd_pos.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnd_pos.le β)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hβ_pos.le (sub_nonneg.mpr hbeta_le1)
      (by positivity : 0 ≤ 1 + 1 / ((n : ℝ) + d)) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at hamgm
    have hrhs_eq : β * (1 + 1 / ((n : ℝ) + d)) + (1 - β) = 1 + β / ((n : ℝ) + d) := by ring
    linarith
  have hβ_c4 : β ≤ c / 4 := hβ_le.trans (min_le_left _ _)
  filter_upwards [hcond_Un1, hcond_inv, hcond_inv_nn, hcond_step n] with ω hUn1 hci hnn hstep
  have hWn : (1 : ℝ) ≤ W n ω := hW_ge1 n ω
  have hprod_pos : (0 : ℝ) < W n ω * (W n ω + 1) := by positivity
  have hfactor_nn : 0 ≤ (W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ *
      μ[fun ω' ↦ W (n + 1) ω' - W n ω' | ℱ n] ω := hci ▸ hnn
  have hbracket : (W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ *
      μ[fun ω' ↦ W (n + 1) ω' - W n ω' | ℱ n] ω ≤
      (W n ω)⁻¹ * (1 - c / (2 * ((n : ℝ) + d))) := by
    have h1 := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hprod_pos.le)
    have h2 : c / (2 * ((n : ℝ) + d)) * (W n ω)⁻¹ ≤
        (W n ω * (W n ω + 1))⁻¹ * (c * W n ω / ((n : ℝ) + d)) := by
      rw [← div_eq_mul_inv, inv_mul_eq_div, div_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 < c * ((n : ℝ) + d) * W n ω by positivity]
    linarith
  have hprod_le1 : (1 + β / ((n : ℝ) + d)) * (1 - c / (2 * ((n : ℝ) + d))) ≤ 1 := by
    have h1 : β / ((n : ℝ) + d) ≤ c / (4 * ((n : ℝ) + d)) := by
      rw [div_le_div_iff₀ hnd_pos (by positivity)]; nlinarith
    have h2 : c / (2 * ((n : ℝ) + d)) = 2 * (c / (4 * ((n : ℝ) + d))) := by
      field_simp [hnd_pos.ne']; ring
    rw [h2]; nlinarith [show 0 ≤ β / ((n : ℝ) + d) by positivity,
      show 0 < c / (4 * ((n : ℝ) + d)) by positivity]
  rw [hUn1, show ((n : ℝ) + d) ^ β / W n ω = ((n : ℝ) + d) ^ β * (W n ω)⁻¹ from
    div_eq_mul_inv _ _]
  calc (((n + 1 : ℕ) : ℝ) + d) ^ β *
        ((W n ω)⁻¹ - (W n ω * (W n ω + 1))⁻¹ * μ[fun ω' ↦ W (n + 1) ω' - W n ω' | ℱ n] ω)
      ≤ ((n : ℝ) + d) ^ β * (1 + β / ((n : ℝ) + d)) *
        ((W n ω)⁻¹ * (1 - c / (2 * ((n : ℝ) + d)))) :=
        (mul_le_mul_of_nonneg_right hrpow_ratio hfactor_nn).trans
          (mul_le_mul_of_nonneg_left hbracket (by positivity))
    _ = ((n : ℝ) + d) ^ β * (W n ω)⁻¹ *
        ((1 + β / ((n : ℝ) + d)) * (1 - c / (2 * ((n : ℝ) + d)))) := by ring
    _ ≤ ((n : ℝ) + d) ^ β * (W n ω)⁻¹ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod_le1 (by positivity)

/-- **Reciprocal-supermartingale power-growth theorem**: let `W : ℕ → Ω → ℝ` be strongly adapted
to `(ℱ, μ)` on a finite measure space with `1 ≤ W n ω`, unit-or-zero increments
`W (n + 1) ω = W n ω ∨ W (n + 1) ω = W n ω + 1`, and conditional reinforcement lower bound
`μ[fun ω ↦ W (n + 1) ω - W n ω | ℱ n] ≥ᵐ[μ] fun ω ↦ c * W n ω / (n + d)` with constants
`0 < c` and `1 ≤ d`. Then for every exponent `β` satisfying `0 < β ≤ min (c / 4) (1 / 2)`, the
rescaled reciprocal process `U n ω := ((n : ℝ) + d) ^ β / W n ω` is a nonnegative
`(ℱ, μ)`-supermartingale, and consequently for `μ`-almost every `ω`:
1. `∃ C > 0, ∀ n : ℕ, C * ((n : ℝ) + d) ^ β ≤ W n ω`;
2. `Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log ((n : ℝ) + 1)) / W n ω) atTop (𝓝 0)`. -/
theorem supermartingale_rpow_div_of_reinforcement_lower [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℝ} {c d β : ℝ}
    (hW_adp : StronglyAdapted ℱ W)
    (hW_ge1 : ∀ n ω, 1 ≤ W n ω)
    (hW_step : ∀ n ω, W (n + 1) ω = W n ω ∨ W (n + 1) ω = W n ω + 1)
    (hc : 0 < c) (hd : 1 ≤ d)
    (hβ_pos : 0 < β) (hβ_le : β ≤ min (c / 4) (1 / 2))
    (hcond_step : ∀ n,
      (fun ω ↦ c * W n ω / ((n : ℝ) + d)) ≤ᵐ[μ] μ[fun ω ↦ W (n + 1) ω - W n ω | ℱ n]) :
    Supermartingale (fun (n : ℕ) ω ↦ ((n : ℝ) + d) ^ β / W n ω) ℱ μ ∧
      (∀ (n : ℕ) ω, 0 ≤ ((n : ℝ) + d) ^ β / W n ω) ∧
      (∀ᵐ ω ∂μ, ∃ C > 0, ∀ n : ℕ, C * ((n : ℝ) + d) ^ β ≤ W n ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log ((n : ℝ) + 1)) / W n ω)
        atTop (𝓝 0)) := by
  let U : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) + d) ^ β / W n ω
  have hU_nn : ∀ n ω, 0 ≤ U n ω := fun n ω ↦
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith [hW_ge1 n ω])
  have hU_adp : StronglyAdapted ℱ U := fun n ↦ stronglyMeasurable_const.div (hW_adp n)
  have hU_int : ∀ n, Integrable (U n) μ := fun n ↦
    (integrable_const (((n : ℝ) + d) ^ β)).mono' ((hU_adp n).mono (ℱ.le n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hU_nn n ω)]
        exact div_le_self (Real.rpow_nonneg (by positivity) _) (hW_ge1 n ω))
  have hW_int : ∀ n, Integrable (fun ω ↦ W (n + 1) ω - W n ω) μ := fun n ↦
    (integrable_const (1 : ℝ)).mono'
      ((((hW_adp (n + 1)).mono (ℱ.le (n + 1))).sub
        ((hW_adp n).mono (ℱ.le n))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; rcases hW_step n ω with h | h <;> simp [h])
  have hU_super : Supermartingale U ℱ μ :=
    supermartingale_nat hU_adp hU_int
      (supermartingale_rpow_div_step hW_adp hW_ge1 hW_step hc hd hβ_pos hβ_le hcond_step hW_int)
  have hpow : ∀ᵐ ω ∂μ, ∃ C > 0, ∀ n : ℕ, C * ((n : ℝ) + d) ^ β ≤ W n ω := by
    filter_upwards [hU_super.exists_nonneg_ae_tendsto (fun n ↦ ae_of_all _ (hU_nn n))] with
      ω ⟨_, _, hz⟩
    obtain ⟨K, hK⟩ := hz.bddAbove_range
    have hK'_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨(max K 1)⁻¹, inv_pos.mpr hK'_pos, fun n ↦ ?_⟩
    have hmul := (div_le_iff₀ (by linarith [hW_ge1 n ω] : (0 : ℝ) < W n ω)).mp
      ((hK ⟨n, rfl⟩).trans (le_max_left K 1))
    rw [inv_mul_le_iff₀ hK'_pos]; linarith
  have hlog : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log ((n : ℝ) + 1)) / W n ω)
      atTop (𝓝 0) := by
    filter_upwards [hpow] with ω ⟨C, hC_pos, hC⟩
    have hlim_log : Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log ((n : ℝ) + 1)) /
        (C * ((n : ℝ) + 1) ^ β)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ β) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hβ_pos).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ β)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβ_pos).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hcomb := (h3.const_mul C⁻¹).add (h2.const_mul (2 * C⁻¹))
      rw [mul_zero, mul_zero, add_zero] at hcomb
      refine hcomb.congr fun n ↦ ?_
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ β := Real.rpow_pos_of_pos (by positivity) _
      field_simp [hC_pos.ne', hpos.ne']
    refine squeeze_zero (fun n ↦ div_nonneg (by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith)])
      (by linarith [hW_ge1 n ω])) (fun n ↦ ?_) hlim_log
    exact div_le_div_of_nonneg_left
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith)])
      (mul_pos hC_pos (Real.rpow_pos_of_pos (by positivity) _))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hβ_pos.le)
        hC_pos.le).trans (hC n))
  exact ⟨hU_super, hU_nn, hpow, hlog⟩

end ReinforcementPowerGrowth

/-! ### Stopping-time hitting, monotone measure limits, and piecewise stopping times -/

section StoppingTimeHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- First time `j ≥ τ ω` at which `ω ∈ P (τ ω).untopA j`, or `⊤` if `τ ω = ⊤` or no such `j`
exists. -/
noncomputable def hittingAfter (τ : Ω → WithTop ℕ) (P : ℕ → ℕ → Set Ω) (ω : Ω) :
    WithTop ℕ := by
  classical exact if τ ω = ⊤ then ⊤
    else sInf ((WithTop.some '' {j : ℕ | (τ ω).untopA ≤ j ∧ ω ∈ P (τ ω).untopA j}) ∪ {⊤})

/-- Definitional expansion of `ProbabilityTheory.hittingAfter`. -/
theorem hittingAfter_def (τ : Ω → WithTop ℕ) (P : ℕ → ℕ → Set Ω) (ω : Ω) :
    hittingAfter τ P ω = if τ ω = ⊤ then ⊤
      else sInf ((WithTop.some '' {j : ℕ | (τ ω).untopA ≤ j ∧ ω ∈ P (τ ω).untopA j}) ∪ {⊤}) := by
  unfold hittingAfter; split_ifs <;> rfl

/-- If `τ` is an `ℱ`-stopping time and `P i j` is `ℱ j`-measurable whenever `i ≤ j`, then
`hittingAfter τ P` is an `ℱ`-stopping time. -/
theorem _root_.PaperLib.ProbabilityTheory.isStoppingTime_hittingAfter {τ : Ω → WithTop ℕ}
  (hτ : IsStoppingTime ℱ τ)
    {P : ℕ → ℕ → Set Ω} (hP : ∀ i j, i ≤ j → MeasurableSet[ℱ j] (P i j)) :
    IsStoppingTime ℱ (hittingAfter τ P) := by
  classical intro m
  have heq : {ω | hittingAfter τ P ω ≤ (m : WithTop ℕ)} = ⋃ i ∈ Finset.range (m + 1),
      ({ω | τ ω = (i : WithTop ℕ)} ∩ ⋃ j ∈ Finset.Icc i m, P i j) := by
    ext ω; simp only [hittingAfter, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Finset.mem_Icc, Set.mem_inter_iff]
    refine ⟨fun hle ↦ ?_, fun ⟨i, _, hτi, j, ⟨hij, hjm⟩, hPij⟩ ↦ ?_⟩
    · by_cases htop : τ ω = ⊤
      · simp [htop] at hle
      · rw [ite_eq_right htop] at hle
        rcases csInf_mem (s := (WithTop.some ''
            {j : ℕ | (τ ω).untopA ≤ j ∧ ω ∈ P (τ ω).untopA j}) ∪ {⊤})
          ⟨⊤, Or.inr rfl⟩ with ⟨j, ⟨hj1, hj2⟩, hj_eq⟩ | h_eq_top
        · rw [← hj_eq] at hle; have hjm : j ≤ m := WithTop.coe_le_coe.mp hle
          exact ⟨(τ ω).untopA, Nat.lt_succ_of_le (hj1.trans hjm),
            ((WithTop.untopA_le_iff htop).mp le_rfl).antisymm
              ((WithTop.le_untopA_iff htop).mp le_rfl), j, ⟨hj1, hjm⟩, hj2⟩
        · exact absurd (h_eq_top ▸ hle.trans_lt (WithTop.coe_lt_top m)) (lt_irrefl ⊤)
    · have htop : τ ω ≠ ⊤ := by rw [hτi]; exact WithTop.coe_ne_top
      have huntop : (τ ω).untopA = i := by rw [hτi]; rfl
      rw [ite_eq_right htop]; exact (csInf_le (OrderBot.bddBelow _)
        (Or.inl ⟨j, ⟨huntop ▸ hij, huntop ▸ hPij⟩, rfl⟩)).trans (WithTop.coe_le_coe.mpr hjm)
  change MeasurableSet[ℱ m] {ω | hittingAfter τ P ω ≤ (m : WithTop ℕ)}; rw [heq]
  exact Finset.measurableSet_biUnion _ fun i hi ↦
    (hτ.measurableSet_eq_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).inter
      (Finset.measurableSet_biUnion _ fun j hj ↦
        ℱ.mono (Finset.mem_Icc.mp hj).2 _ (hP i j (Finset.mem_Icc.mp hj).1))

/-- Pointwise monotonicity `τ ω ≤ hittingAfter τ P ω`. -/
theorem le_hittingAfter (τ : Ω → WithTop ℕ) (P : ℕ → ℕ → Set Ω) (ω : Ω) :
    τ ω ≤ hittingAfter τ P ω := by
  classical dsimp only [hittingAfter]; by_cases htop : τ ω = ⊤
  · simp [htop]
  · simp only [htop, ↓reduceIte]; refine le_csInf ⟨⊤, Or.inr rfl⟩ ?_
    rintro _ (⟨j, ⟨hj, _⟩, rfl⟩ | rfl); exacts [(WithTop.untopA_le_iff htop).mp hj, le_top]

/-- When `hittingAfter τ P ω ≠ ⊤`, `τ ω ≠ ⊤`, `(τ ω).untopA ≤ (hittingAfter τ P ω).untopA`, and
`ω` satisfies the predicate `P` at `(hittingAfter τ P ω).untopA`. -/
theorem hittingAfter_mem_of_ne_top {τ : Ω → WithTop ℕ} {P : ℕ → ℕ → Set Ω} {ω : Ω}
    (h : hittingAfter τ P ω ≠ ⊤) : τ ω ≠ ⊤ ∧ (τ ω).untopA ≤ (hittingAfter τ P ω).untopA ∧
      ω ∈ P (τ ω).untopA (hittingAfter τ P ω).untopA := by
  classical have hτ : τ ω ≠ ⊤ := fun htop ↦ h (by simp [hittingAfter, htop])
  have hdef : hittingAfter τ P ω =
      sInf ((WithTop.some '' {j : ℕ | (τ ω).untopA ≤ j ∧ ω ∈ P (τ ω).untopA j}) ∪ {⊤}) := by
    simp [hittingAfter, hτ]
  rcases csInf_mem (s := (WithTop.some ''
      {j : ℕ | (τ ω).untopA ≤ j ∧ ω ∈ P (τ ω).untopA j}) ∪ {⊤})
    ⟨⊤, Or.inr rfl⟩ with ⟨j, ⟨hj1, hj2⟩, hj_eq⟩ | h_eq
  · have heq : (hittingAfter τ P ω).untopA = j := by rw [hdef, ← hj_eq]; rfl
    exact ⟨hτ, heq ▸ hj1, heq ▸ hj2⟩
  · exact absurd (hdef.trans h_eq) h

/-- Minimality of `hittingAfter`: for `τ ω ≤ j < hittingAfter τ P ω`, `ω ∉ P (τ ω).untopA j`. -/
theorem notMem_of_lt_hittingAfter {τ : Ω → WithTop ℕ} {P : ℕ → ℕ → Set Ω} {ω : Ω} {j : ℕ}
    (hj1 : τ ω ≤ (j : WithTop ℕ)) (hj2 : (j : WithTop ℕ) < hittingAfter τ P ω) :
    ω ∉ P (τ ω).untopA j := by
  classical have hτ : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hj1
  exact fun hmem ↦ not_lt_of_ge (by
    simp only [hittingAfter, hτ, ↓reduceIte]; exact csInf_le (OrderBot.bddBelow _)
      (Or.inl ⟨j, ⟨(WithTop.untopA_le_iff hτ).mpr hj1, hmem⟩, rfl⟩)) hj2

/-- Monotone union continuity of `μ.real` on a finite measure space. -/
theorem tendsto_measureReal_iUnion [IsFiniteMeasure μ] {s : ℕ → Set Ω} (hs : Monotone s) :
    Tendsto (fun m : ℕ ↦ μ.real (s m)) atTop (𝓝 (μ.real (⋃ m : ℕ, s m))) :=
  ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop hs)).congr fun _ ↦ rfl

/-- Measurability of `{ω | τ ω = ⊤}` for an `ℱ`-stopping time `τ`. -/
theorem measurableSet_stoppingTime_eq_top {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet {ω | τ ω = ⊤} := by
  have heq : {ω | τ ω = ⊤} = (⋃ m : ℕ, {ω | τ ω ≤ (m : WithTop ℕ)})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    cases τ ω with
    | top => simp
    | coe m => simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]; exact ⟨m, le_rfl⟩
  exact heq ▸ (MeasurableSet.iUnion fun m ↦ ℱ.le m _ (hτ m)).compl

/-- Piecewise combination `s.piecewise σ τ` of stopping times `τ ≤ σ` along an `ℱ_τ`-measurable
event `s` is an `ℱ`-stopping time. -/
theorem isStoppingTime_piecewise_hitting {τ σ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hσ : IsStoppingTime ℱ σ) (hle : τ ≤ σ) {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet[hτ.measurableSpace] s) : IsStoppingTime ℱ (s.piecewise σ τ) := fun n ↦ by
  have heq : {ω | s.piecewise σ τ ω ≤ (n : WithTop ℕ)} =
      ((s ∩ {ω | τ ω ≤ (n : WithTop ℕ)}) ∩ {ω | σ ω ≤ (n : WithTop ℕ)}) ∪
        (sᶜ ∩ {ω | τ ω ≤ (n : WithTop ℕ)}) := by
    ext ω; simp only [Set.piecewise, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases hω : ω ∈ s
    · simp only [hω, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun hσn ↦ ⟨(hle ω).trans hσn, hσn⟩, And.right⟩
    · simp [hω]
  have hs_c : MeasurableSet[hτ.measurableSpace] sᶜ := hs.compl
  change MeasurableSet[ℱ n] {ω | s.piecewise σ τ ω ≤ (n : WithTop ℕ)}; rw [heq]
  exact ((hs.2 n).inter (hσ n)).union (hs_c.2 n)

end StoppingTimeHelpers

/-! ### Non-vacuity witness on `Bool` -/

section Witness

/-- Two-step filtration `(⊥, ⊤, ⊤, ...)` on `Bool` for stochastic-approximation witnesses. -/
noncomputable def cantelliFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

/-- Definitional expansion of `ProbabilityTheory.cantelliFairCoinFiltration`. -/
theorem cantelliFairCoinFiltration_def :
    cantelliFairCoinFiltration.seq = fun n : ℕ ↦ match n with | 0 => ⊥ | _ + 1 => ⊤ := by rfl

@[simp, grind =]
theorem cantelliFairCoinFiltration_apply_zero : cantelliFairCoinFiltration 0 = ⊥ := by
  unfold cantelliFairCoinFiltration; rfl

@[simp, grind =]
theorem cantelliFairCoinFiltration_apply_succ (n : ℕ) :
    cantelliFairCoinFiltration (n + 1) = ⊤ := by
  unfold cantelliFairCoinFiltration; rfl

/-- Fair-coin probability measure `(1 / 2) • δ_true + (1 / 2) • δ_false` on `Bool`. -/
noncomputable def cantelliFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `ProbabilityTheory.cantelliFairCoinMeasure`. -/
theorem cantelliFairCoinMeasure_def :
    cantelliFairCoinMeasure =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

@[simp]
theorem cantelliFairCoinMeasure_apply (s : Set Bool) :
    cantelliFairCoinMeasure s = (2⁻¹ : ℝ≥0∞) * s.indicator 1 true +
      (2⁻¹ : ℝ≥0∞) * s.indicator 1 false := by
  simp [cantelliFairCoinMeasure]

/-- `cantelliFairCoinMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_cantelliFairCoinMeasure :
    IsProbabilityMeasure cantelliFairCoinMeasure where
  measure_univ := by
    simp only [cantelliFairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Non-vacuity witness on `Bool` for `supermartingale_rpow_div_of_reinforcement_lower`: the unit
counting process `W n _ = n + 1` satisfies all reinforcement hypotheses with `c = 1`, `d = 1`, and
`β = 1 / 4`, yielding a nonnegative supermartingale and power-growth lower bound. -/
theorem exists_supermartingale_rpow_div_bool :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (W : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Supermartingale (fun (n : ℕ) ω ↦ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / W n ω) ℱ μ ∧
      (∀ᵐ ω ∂μ, ∃ C > 0, ∀ n : ℕ, C * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ W n ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 + 2 * Real.log ((n : ℝ) + 1)) / W n ω) atTop (𝓝 0)) := by
  let : IsProbabilityMeasure cantelliFairCoinMeasure :=
    isProbabilityMeasure_cantelliFairCoinMeasure
  let W : ℕ → Bool → ℝ := fun n _ ↦ (n : ℝ) + 1
  have hmain := supermartingale_rpow_div_of_reinforcement_lower
    (ℱ := cantelliFairCoinFiltration) (μ := cantelliFairCoinMeasure) (W := W)
    (c := 1) (d := 1) (β := 1 / 4)
    (fun _ ↦ stronglyMeasurable_const)
    (fun n _ ↦ by dsimp only [W]; linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n _ ↦ Or.inr (by dsimp only [W]; push_cast; ring))
    zero_lt_one le_rfl (by norm_num) (by norm_num)
    (fun n ↦ by
      have hdiff : (fun ω : Bool ↦ W (n + 1) ω - W n ω) = fun _ ↦ (1 : ℝ) := by
        ext; dsimp only [W]; push_cast; ring
      rw [hdiff, condExp_const (cantelliFairCoinFiltration.le n)]
      exact ae_of_all _ fun _ ↦ by dsimp only [W]; rw [mul_div_cancel_right₀ 1 (by positivity)])
  exact ⟨cantelliFairCoinMeasure, cantelliFairCoinFiltration, W,
    isProbabilityMeasure_cantelliFairCoinMeasure, hmain.1, hmain.2.2.1, hmain.2.2.2⟩

end Witness

end ProbabilityTheory
