module

public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

/-!
# Burkholder–Davis–Gundy $L^p$ Inequality for A.E.-Continuous Martingales and Multi-Itô Integrals

This module lifts the everywhere-continuous martingale Burkholder–Davis–Gundy $L^p$ upper bound
(`p > 0`) from `PaperLib.Probability.ParabolicSPDE.MartingaleBDG` to $P$-a.e. continuous
martingales via `Filtration.ambientNullAugmentation`, and specializes it to multidimensional
Brownian Itô integrals `ProbabilityTheory.indepMultiIto` with quadratic variation
`ProbabilityTheory.multiItoQuadVar` (`p > 0`, `MemLp`/`Integrable` for `1 ≤ p`, and explicit
fourth-moment bounds at `p = 4`), together with a nontrivial Wiener-space positivity witness.

## Main declarations

* `ProbabilityTheory.lintegral_enorm_sSup_rpow_le_of_ae_continuous_martingale_quadVar`
* `ProbabilityTheory.lintegral_enorm_rpow_le_of_ae_continuous_martingale_quadVar`
* `ProbabilityTheory.lintegral_enorm_sSup_abs_indepMultiIto_rpow_le`
* `ProbabilityTheory.lintegral_enorm_indepMultiIto_rpow_le`
* `ProbabilityTheory.memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow`
* `ProbabilityTheory.memLp_indepMultiIto_of_integrable_quadVar_rpow`
* `ProbabilityTheory.integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar`
* `ProbabilityTheory.integral_abs_indepMultiIto_rpow_le_of_integrable_quadVar`
* `ProbabilityTheory.integral_pow_four_indepMultiIto_le`
* `ProbabilityTheory.integral_sSup_pow_four_indepMultiIto_le`
* `ProbabilityTheory.exists_indepMultiIto_pow_four_pos`

## References

* Shingyu Leung, *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
  Exponent Computation in Stochastic Flows*, arXiv:2606.19681 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Null-augmentation lift for a.e.-continuous martingales (`p > 0`) -/

private lemma martingale_ambientNullAugmentation_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : Martingale X ℱ P) {N : Set Ω} (hN_meas : MeasurableSet N) (hN_null : P N = 0) :
    Martingale (fun t ω ↦ Nᶜ.indicator (X t) ω) (ℱ.ambientNullAugmentation P) P := by
  classical
  let ℱ' := ℱ.ambientNullAugmentation P
  have hN_comp (t : ℝ≥0) : MeasurableSet[ℱ' t] Nᶜ :=
    (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
  have hsa : StronglyAdapted ℱ' (fun t ω ↦ Nᶜ.indicator (X t) ω) := fun t ↦
    (((hX.stronglyAdapted t).mono
      ((Filtration.ambientNullAugmentation P).le_closure ℱ t)).measurable.indicator
      (hN_comp t)).stronglyMeasurable
  have hae (t : ℝ≥0) : (fun ω ↦ Nᶜ.indicator (X t) ω) =ᵐ[P] X t :=
    Filter.Eventually.mono (compl_mem_ae_iff.mpr hN_null) fun ω hω ↦ indicator_of_mem hω _
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ Nᶜ.indicator (X t) ω) P :=
    (hX.integrable t).congr (hae t).symm
  refine ⟨hsa, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ'.le s) (hint t)
    (fun u _ _ ↦ (hint s).integrableOn) ?_
    ((hsa s).aestronglyMeasurable)).symm
  intro u hu _
  obtain ⟨_, v, hv, huv⟩ := (ℱ.measurableSet_ambientNullAugmentation_iff P s u).mp hu
  calc ∫ ω in u, Nᶜ.indicator (X s) ω ∂P
      = ∫ ω in u, X s ω ∂P := setIntegral_congr_ae (ℱ'.le s u hu)
          ((hae s).mono fun ω hω _ ↦ hω)
    _ = ∫ ω in v, X s ω ∂P := setIntegral_congr_set huv
    _ = ∫ ω in v, X t ω ∂P := hX.setIntegral_eq hst hv
    _ = ∫ ω in u, X t ω ∂P := setIntegral_congr_set huv.symm
    _ = ∫ ω in u, Nᶜ.indicator (X t) ω ∂P := setIntegral_congr_ae (ℱ'.le s u hu)
          ((hae t).symm.mono fun ω hω _ ↦ hω)

/-- **Burkholder–Davis–Gundy upper $L^p$ maximal inequality (`p > 0`) for `P`-a.e. continuous
martingales**: extends `lintegral_enorm_sSup_rpow_le_of_martingale_quadVar` from everywhere
continuous `(M, A)` starting at `0` to processes satisfying path continuity, monotonicity, and
zero initialization `P`-almost everywhere. -/
theorem lintegral_enorm_sSup_rpow_le_of_ae_continuous_martingale_quadVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM0 : M 0 =ᵐ[P] 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hA_mono : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω)) (hA0 : A 0 =ᵐ[P] 0)
    (hQV : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  classical
  have hgood : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) ∧ M 0 ω = 0 ∧
      Continuous (fun t ↦ A t ω) ∧ Monotone (fun t ↦ A t ω) ∧ A 0 ω = 0 :=
    hM_cont.and (hM0.and (hA_cont.and (hA_mono.and hA0)))
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hgood
  let ℱ' := ℱ.ambientNullAugmentation P
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ Nᶜ.indicator (M t) ω
  let A' : ℝ≥0 → Ω → ℝ := fun t ω ↦ Nᶜ.indicator (A t) ω
  have hM'_mart : Martingale M' ℱ' P :=
    martingale_ambientNullAugmentation_indicator hM hN_meas hN_null
  have hM'_cont : ∀ ω, Continuous (fun t ↦ M' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Nᶜ
    · simp only [M', indicator_of_mem hω]
      exact (not_not.mp fun h ↦ hω (hN_sub h)).1
    · simp only [M', indicator_of_notMem hω]; exact continuous_const
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ Nᶜ
    · simp only [M', indicator_of_mem hω]
      exact (not_not.mp fun h ↦ hω (hN_sub h)).2.1
    · simp only [M', indicator_of_notMem hω]
  have hA'_sa : StronglyAdapted ℱ' A' := fun t ↦
    (((hA_sa t).mono
      ((Filtration.ambientNullAugmentation P).le_closure ℱ t)).measurable.indicator
      (ℱ.measurableSet_ambientNullAugmentation_of_null P t hN_meas hN_null).compl
      ).stronglyMeasurable
  have hA'_cont : ∀ ω, Continuous (fun t ↦ A' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Nᶜ
    · simp only [A', indicator_of_mem hω]
      exact (not_not.mp fun h ↦ hω (hN_sub h)).2.2.1
    · simp only [A', indicator_of_notMem hω]; exact continuous_const
  have hA'_mono : ∀ ω, Monotone (fun t ↦ A' t ω) := fun ω ↦ by
    by_cases hω : ω ∈ Nᶜ
    · simp only [A', indicator_of_mem hω]
      exact (not_not.mp fun h ↦ hω (hN_sub h)).2.2.2.1
    · simp only [A', indicator_of_notMem hω]; exact monotone_const
  have hA'0 : ∀ ω, A' 0 ω = 0 := fun ω ↦ by
    by_cases hω : ω ∈ Nᶜ
    · simp only [A', indicator_of_mem hω]
      exact (not_not.mp fun h ↦ hω (hN_sub h)).2.2.2.2
    · simp only [A', indicator_of_notMem hω]
  have hQV_eq : (fun t ω ↦ M' t ω ^ 2 - A' t ω) =
      fun t ω ↦ Nᶜ.indicator (fun ω' ↦ M t ω' ^ 2 - A t ω') ω := by
    ext t ω
    by_cases hω : ω ∈ Nᶜ <;> simp [M', A', indicator_of_mem, indicator_of_notMem, hω]
  have hQV'_mart : Martingale (fun t ω ↦ M' t ω ^ 2 - A' t ω) ℱ' P := by
    rw [hQV_eq]
    exact martingale_ambientNullAugmentation_indicator hQV hN_meas hN_null
  have hbdg := lintegral_enorm_sSup_rpow_le_of_martingale_quadVar hM'_mart hM'_cont hM'0
    hA'_sa hA'_cont hA'_mono hA'0 hQV'_mart T hp
  have hNc : ∀ᵐ ω ∂P, ω ∈ Nᶜ := compl_mem_ae_iff.mpr hN_null
  have hL : (∫⁻ ω, ‖sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P) =
      ∫⁻ ω, ‖sSup ((fun t ↦ |M' t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P := by
    refine lintegral_congr_ae (hNc.mono fun ω hω ↦ ?_)
    have heq : ∀ t, M' t ω = M t ω := fun t ↦ indicator_of_mem hω _
    simp only [heq]
  have hR : (∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (A' T ω) ^ (p / 2) ∂P := by
    refine lintegral_congr_ae (hNc.mono fun ω hω ↦ ?_)
    have heq : A' T ω = A T ω := indicator_of_mem hω _
    dsimp only
    rw [heq]
  rw [hL, hR]
  exact hbdg

/-- **Burkholder–Davis–Gundy upper $L^p$ inequality (`p > 0`) at a fixed horizon `T`** for
`P`-a.e. continuous martingales. -/
theorem lintegral_enorm_rpow_le_of_ae_continuous_martingale_quadVar
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {M A : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hM0 : M 0 =ᵐ[P] 0) (hA_sa : StronglyAdapted ℱ A)
    (hA_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω))
    (hA_mono : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω)) (hA0 : A 0 =ᵐ[P] 0)
    (hQV : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) ℱ P)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) * ∫⁻ ω, ENNReal.ofReal (A T ω) ^ (p / 2) ∂P := by
  refine (lintegral_mono_ae (hM_cont.mono fun ω hω ↦ ?_)).trans
    (lintegral_enorm_sSup_rpow_le_of_ae_continuous_martingale_quadVar hM hM_cont hM0 hA_sa
      hA_cont hA_mono hA0 hQV T hp)
  have hle : |M T ω| ≤ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal ((abs_nonneg _).trans hle)]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Section 2: Burkholder–Davis–Gundy $L^p$ estimates for `indepMultiIto` -/

section MultiItoBDG

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- **Burkholder–Davis–Gundy $L^p$ maximal bound (`p > 0`) in `ℝ≥0∞`** for multidimensional
Brownian Itô integrals `indepMultiIto`. -/
theorem lintegral_enorm_sSup_abs_indepMultiIto_rpow_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P := by
  have := hB.isProbabilityMeasure
  exact lintegral_enorm_sSup_rpow_le_of_ae_continuous_martingale_quadVar
    (hB.martingale_indepMultiIto hc hH) (hB.ae_continuous_indepMultiIto hc hH)
    (hB.indepMultiIto_zero_time_ae_eq hc hH)
    ((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH i).isStronglyPredictable).stronglyAdapted)
    (ae_continuous_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable)
    (ae_monotone_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable)
    (.of_forall fun ω ↦ multiItoQuadVar_zero_time H ω)
    (hB.martingale_sq_indepMultiIto_sub_quadVar hc hH) T hp

/-- **Burkholder–Davis–Gundy $L^p$ fixed-time bound (`p > 0`) in `ℝ≥0∞`** for multidimensional
Brownian Itô integrals `indepMultiIto`. -/
theorem lintegral_enorm_indepMultiIto_rpow_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P := by
  have := hB.isProbabilityMeasure
  exact lintegral_enorm_rpow_le_of_ae_continuous_martingale_quadVar
    (hB.martingale_indepMultiIto hc hH) (hB.ae_continuous_indepMultiIto hc hH)
    (hB.indepMultiIto_zero_time_ae_eq hc hH)
    ((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH i).isStronglyPredictable).stronglyAdapted)
    (ae_continuous_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable)
    (ae_monotone_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable)
    (.of_forall fun ω ↦ multiItoQuadVar_zero_time H ω)
    (hB.martingale_sq_indepMultiIto_sub_quadVar hc hH) T hp

private lemma lintegral_ofReal_quadVar_rpow_eq (H : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {p : ℝ}
    (hp : 0 < p) :
    (∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω ^ (p / 2)) ∂P := by
  refine lintegral_congr fun ω ↦ ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (multiItoQuadVar_nonneg H T ω) (half_pos hp).le]

private lemma lintegral_ofReal_quadVar_rpow_lt_top (H : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) {p : ℝ}
    (hp : 0 < p) (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P < ⊤ := by
  rw [lintegral_ofReal_quadVar_rpow_eq H T hp,
    ← ofReal_integral_eq_lintegral_ofReal hQV_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (multiItoQuadVar_nonneg H T ω) _)]
  exact ENNReal.ofReal_lt_top

/-- If `(multiItoQuadVar H T) ^ (p / 2)` is `P`-integrable (`1 ≤ p`), then the running supremum
`sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Icc 0 T)` lies in `L^p(P)`. -/
theorem memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T))
      (ENNReal.ofReal p) P := by
  have := hB.isProbabilityMeasure
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hS_sm : AEStronglyMeasurable
      (fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)) P :=
    ((hB.martingale_indepMultiIto hc hH).memLp_sSup_abs_Icc
      (hB.ae_continuous_indepMultiIto hc hH) T
      (hB.memLp_indepMultiIto hc hH T)).aestronglyMeasurable
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop hS_sm).mpr ?_
  rw [ENNReal.toReal_ofReal hp_pos.le]
  exact (lintegral_enorm_sSup_abs_indepMultiIto_rpow_le hB hc hH T hp_pos).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_ofReal_quadVar_rpow_lt_top H T hp_pos
      hQV_int))

/-- If `(multiItoQuadVar H T) ^ (p / 2)` is `P`-integrable (`1 ≤ p`), then `indepMultiIto hB H T`
lies in `L^p(P)`. -/
theorem memLp_indepMultiIto_of_integrable_quadVar_rpow
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    MemLp (indepMultiIto hB H T) (ENNReal.ofReal p) P := by
  have := hB.isProbabilityMeasure
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_sm : AEStronglyMeasurable (indepMultiIto hB H T) P :=
    (hB.memLp_indepMultiIto hc hH T).aestronglyMeasurable
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne0 hp_neTop hM_sm).mpr ?_
  rw [ENNReal.toReal_ofReal hp_pos.le]
  exact (lintegral_enorm_indepMultiIto_rpow_le hB hc hH T hp_pos).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_ofReal_quadVar_rpow_lt_top H T hp_pos
      hQV_int))

/-- **Bochner $L^p$ BDG maximal inequality (`1 ≤ p`)** for `indepMultiIto`:
`∫ ω, (sSup_{t ∈ [0, T]} |M_t|) ^ p ∂P ≤ bdgConst p * ∫ ω, (multiItoQuadVar H T) ^ (p / 2) ∂P`.
-/
theorem integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    ∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ p ∂P ≤
      bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hS_lp : MemLp S (ENNReal.ofReal p) P :=
    memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow hB hc hH T hp hQV_int
  have hSp_int : Integrable (fun ω ↦ S ω ^ p) P := by
    have hnorm := hS_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hnorm
    refine hnorm.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hS_nn ω)]
  have hLHS : ∫⁻ ω, ‖S ω‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, S ω ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSp_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (hS_nn ω) p)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal (hS_nn ω), ENNReal.ofReal_rpow_of_nonneg (hS_nn ω) hp_pos.le]
  have hRHS : ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P =
      ENNReal.ofReal (bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P) := by
    rw [lintegral_ofReal_quadVar_rpow_eq H T hp_pos,
      ← ofReal_integral_eq_lintegral_ofReal hQV_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (multiItoQuadVar_nonneg H T ω) _),
      ← ENNReal.ofReal_mul (bdgConst_nonneg p)]
  have hbdg := lintegral_enorm_sSup_abs_indepMultiIto_rpow_le hB hc hH T hp_pos
  change ∫⁻ ω, ‖S ω‖ₑ ^ p ∂P ≤ _ at hbdg
  rw [hLHS, hRHS] at hbdg
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (bdgConst_nonneg p)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (multiItoQuadVar_nonneg H T ω) _))).mp hbdg

/-- **Bochner $L^p$ BDG fixed-time inequality (`1 ≤ p`)** for `indepMultiIto`:
`∫ ω, |M_T| ^ p ∂P ≤ bdgConst p * ∫ ω, (multiItoQuadVar H T) ^ (p / 2) ∂P`. -/
theorem integral_abs_indepMultiIto_rpow_le_of_integrable_quadVar
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {p : ℝ} (hp : 1 ≤ p)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ (p / 2)) P) :
    ∫ ω, |indepMultiIto hB H T ω| ^ p ∂P ≤
      bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hM_lp : MemLp (indepMultiIto hB H T) (ENNReal.ofReal p) P :=
    memLp_indepMultiIto_of_integrable_quadVar_rpow hB hc hH T hp hQV_int
  have hMp_int : Integrable (fun ω ↦ |indepMultiIto hB H T ω| ^ p) P := by
    have hnorm := hM_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hnorm
    simpa only [Real.norm_eq_abs] using hnorm
  have hLHS : ∫⁻ ω, ‖indepMultiIto hB H T ω‖ₑ ^ p ∂P =
      ENNReal.ofReal (∫ ω, |indepMultiIto hB H T ω| ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hMp_int
      (.of_forall fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hRHS : ENNReal.ofReal (bdgConst p) *
        ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar H T ω) ^ (p / 2) ∂P =
      ENNReal.ofReal (bdgConst p * ∫ ω, multiItoQuadVar H T ω ^ (p / 2) ∂P) := by
    rw [lintegral_ofReal_quadVar_rpow_eq H T hp_pos,
      ← ofReal_integral_eq_lintegral_ofReal hQV_int
        (.of_forall fun ω ↦ Real.rpow_nonneg (multiItoQuadVar_nonneg H T ω) _),
      ← ENNReal.ofReal_mul (bdgConst_nonneg p)]
  have hbdg := lintegral_enorm_indepMultiIto_rpow_le hB hc hH T hp_pos
  rw [hLHS, hRHS] at hbdg
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (bdgConst_nonneg p)
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (multiItoQuadVar_nonneg H T ω) _))).mp hbdg

/-- **BDG fourth-moment inequality at a fixed horizon `T`**:
`∫ ω, (indepMultiIto hB H T ω) ^ 4 ∂P ≤ bdgConst 4 * ∫ ω, (multiItoQuadVar H T ω) ^ 2 ∂P`. -/
theorem integral_pow_four_indepMultiIto_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ 2) P) :
    ∫ ω, indepMultiIto hB H T ω ^ 4 ∂P ≤
      bdgConst 4 * ∫ ω, multiItoQuadVar H T ω ^ 2 ∂P := by
  have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ ((4 : ℝ) / 2)) P := by
    simpa only [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast] using hQV_int
  have h := integral_abs_indepMultiIto_rpow_le_of_integrable_quadVar hB hc hH T
    (by norm_num : (1 : ℝ) ≤ 4) hQV_rpow
  have hrew_l : (fun ω ↦ |indepMultiIto hB H T ω| ^ (4 : ℝ)) =
      fun ω ↦ indepMultiIto hB H T ω ^ 4 := by
    ext ω
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (by decide : Even 4).pow_abs _
  have hrew_r : (fun ω ↦ multiItoQuadVar H T ω ^ ((4 : ℝ) / 2)) =
      fun ω ↦ multiItoQuadVar H T ω ^ 2 := by
    ext ω
    rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [hrew_l, hrew_r] at h

/-- **BDG running-supremum fourth-moment inequality**:
`∫ ω, (sSup_{t ∈ [0, T]} |indepMultiIto hB H t ω|) ^ 4 ∂P ≤ bdgConst 4 * ∫ ω, (QV T) ^ 2 ∂P`. -/
theorem integral_sSup_pow_four_indepMultiIto_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0)
    (hQV_int : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ 2) P) :
    ∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ 4 ∂P ≤
      bdgConst 4 * ∫ ω, multiItoQuadVar H T ω ^ 2 ∂P := by
  have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar H T ω ^ ((4 : ℝ) / 2)) P := by
    simpa only [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast] using hQV_int
  have h := integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar hB hc hH T
    (by norm_num : (1 : ℝ) ≤ 4) hQV_rpow
  have hrew_l : (fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ (4 : ℝ)) =
      fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ^ 4 := by
    ext ω; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrew_r : (fun ω ↦ multiItoQuadVar H T ω ^ ((4 : ℝ) / 2)) =
      fun ω ↦ multiItoQuadVar H T ω ^ 2 := by
    ext ω; rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rwa [hrew_l, hrew_r] at h

end MultiItoBDG

/-! ### Section 3: Non-vacuity fourth-moment witness on Wiener space -/

/-- **Non-vacuity witness for fourth-moment BDG**: on the glued Wiener space
`Fin 1 → ℕ → C(unitInterval, ℝ)`, taking `H ≡ 1` yields a `BrownianIntegrable` integrand with
`multiItoQuadVar H 1 ≡ 1`, strictly positive fourth moment
`0 < ∫ ω, (indepMultiIto hB H 1 ω) ^ 4 ∂P`, and finite upper bound `≤ bdgConst 4`. -/
theorem exists_indepMultiIto_pow_four_pos :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B H : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P),
      Nontrivial Ω ∧ (∀ i ω, Continuous (fun t ↦ B i t ω)) ∧
      (∀ i, BrownianIntegrable ℱ P (H i)) ∧
      Integrable (fun ω ↦ multiItoQuadVar H 1 ω ^ 2) P ∧
      0 < ∫ ω, indepMultiIto hB H 1 ω ^ 4 ∂P ∧
      ∫ ω, indepMultiIto hB H 1 ω ^ 4 ∂P ≤
        bdgConst 4 * ∫ ω, multiItoQuadVar H 1 ω ^ 2 ∂P := by
  let Ω := Fin 1 → ℕ → C(unitInterval, ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := piGluedWienerMeasure (Fin 1)
  let ℱ : Filtration ℝ≥0 mΩ :=
    Filtration.natural (fun u ω (i : Fin 1) ↦ piGluedWienerProcess (Fin 1) i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let B : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
  let H : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ _ _ ↦ 1
  have hnt : Nontrivial Ω := ⟨⟨0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩⟩
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  have hc : ∀ i ω, Continuous (fun t ↦ B i t ω) :=
    fun i ω ↦ continuous_gluedWienerProcess (ω i)
  have hc_ae : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) := fun i ↦ .of_forall (hc i)
  have hH : ∀ i, BrownianIntegrable ℱ P (H i) := fun _ ↦
    brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hqv_eq : ∀ ω, multiItoQuadVar H 1 ω = 1 := fun ω ↦ by
    simp only [multiItoQuadVar_apply, Fin.sum_univ_one, itoQuadVar_apply, H, one_pow,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_one, ENNReal.toReal_one]
  have hqv_int : Integrable (fun ω ↦ multiItoQuadVar H 1 ω ^ 2) P := by
    simp_rw [hqv_eq]; exact integrable_const _
  have hbdg := integral_pow_four_indepMultiIto_le hB hc_ae hH 1 hqv_int
  have hM_lp4 : MemLp (indepMultiIto hB H 1) (ENNReal.ofReal 4) P :=
    memLp_indepMultiIto_of_integrable_quadVar_rpow hB hc_ae hH 1 (by norm_num : (1 : ℝ) ≤ 4)
      (by simpa only [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast] using hqv_int)
  have hM4_int : Integrable (fun ω ↦ indepMultiIto hB H 1 ω ^ 4) P := by
    have hn := hM_lp4.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by positivity)] at hn
    refine hn.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (by decide : Even 4).pow_abs _
  have hM4_nn : 0 ≤ᵐ[P] fun ω ↦ indepMultiIto hB H 1 ω ^ 4 :=
    .of_forall fun ω ↦ by positivity
  have hM4_pos : 0 < ∫ ω, indepMultiIto hB H 1 ω ^ 4 ∂P := by
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ by positivity) fun h0 ↦ ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae hM4_nn hM4_int).mp h0.symm
    have hsq0 : (fun ω ↦ indepMultiIto hB H 1 ω ^ 2) =ᵐ[P] 0 :=
      hz.mono fun ω hω ↦ by
        change indepMultiIto hB H 1 ω ^ 4 = 0 at hω
        change indepMultiIto hB H 1 ω ^ 2 = 0
        have h4 : (indepMultiIto hB H 1 ω ^ 2) ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (by norm_num) |>.mp h4
    have hiso := hB.integral_sq_indepMultiIto hc_ae hH 1
    rw [integral_congr_ae hsq0] at hiso
    simp_rw [hqv_eq] at hiso
    simp at hiso
  exact ⟨Ω, mΩ, P, inferInstance, ℱ, B, H, hB, hnt, hc, hH, hqv_int, hM4_pos, hbdg⟩

end ProbabilityTheory

end
end
