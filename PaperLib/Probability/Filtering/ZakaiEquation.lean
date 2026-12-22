module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import PaperLib.Probability.StochasticIntegration.WienerIntegral.ExponentialStability
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Zakai Stochastic Partial Differential Equation and Feynman–Kac Functional

Measure-theoretic and stochastic-analytic foundations for nonlinear continuous-time stochastic
filtering and the Zakai SPDE (Zakai 1969; Pardoux 1979; Kunita 1982; Benth, Deck, Potthoff, and
Våge 1998; Janson 1997).

## Main declarations

* `MeasureTheory.eLpNorm_toReal_integral_le`, `MeasureTheory.condExp_integral_comm_of_ae_eq`,
  `MeasureTheory.condExp_integral_comm`: Minkowski `L^q` inequality and `condExp` Fubini theorem.
* `ProbabilityTheory.IsPreBrownianReal.parametricWienerIntegral`,
  `ProbabilityTheory.aestronglyMeasurable_parametricWienerIntegral`,
  `ProbabilityTheory.memLp_uncurry_parametricWienerIntegral`,
  `ProbabilityTheory.parametricWienerIntegral_ae_eq`,
  `ProbabilityTheory.parametricWienerIntegral_const_ae_eq`: parametric Wiener integral.
* `ProbabilityTheory.zakaiSignalGenerator`, `ProbabilityTheory.zakaiAdjointDrift`,
  `ProbabilityTheory.zakaiAdjointPotential`, `ProbabilityTheory.zakaiFormalAdjoint`,
  `ProbabilityTheory.zakaiAdjointPotential_id_zero`, `ProbabilityTheory.IsZakaiSPDESolution`:
  Zakai operators and weak SPDE solutions.
* `ProbabilityTheory.toLpTimeMeasure`, `ProbabilityTheory.zakaiTimeRevIntegrand`,
  `ProbabilityTheory.norm_sq_toLpTimeMeasure_timeRev_eq`,
  `ProbabilityTheory.memLp_zakaiTimeRevIntegrand`, `ProbabilityTheory.zakaiFeynmanKac`,
  `ProbabilityTheory.eLpNorm_toReal_zakaiFeynmanKac_le`,
  `ProbabilityTheory.memLp_zakaiFeynmanKac`, `ProbabilityTheory.isZakaiSPDESolution_zero`:
  Zakai Feynman–Kac functional, time-reversal `L²` identity, `L^q` bounds, and zero benchmark.

## References

* Alberto Lanconelli, Ramiro Scorolli, *A small time approximation for the solution to the Zakai
  Equation*, arXiv:2105.12416 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix InnerProductSpace

namespace MeasureTheory

/-- **Minkowski's `L^q` integral inequality** (`1 ≤ q < ∞`) on `SFinite` product spaces. -/
theorem eLpNorm_toReal_integral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} [SFinite ν] [SFinite μ] {F : α → β → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν.prod μ))
    (hF_lp : ∀ᵐ x ∂ν, MemLp (F x) (ENNReal.ofReal q) μ)
    (hF_int : Integrable (fun x ↦ (eLpNorm (F x) (ENNReal.ofReal q) μ).toReal) ν) :
    MemLp (fun y ↦ ∫ x, F x y ∂ν) (ENNReal.ofReal q) μ ∧
      (eLpNorm (fun y ↦ ∫ x, F x y ∂ν) (ENNReal.ofReal q) μ).toReal ≤
        ∫ x, (eLpNorm (F x) (ENNReal.ofReal q) μ).toReal ∂ν := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq_pos
  have h_mink : eLpNorm (fun y ↦ ∫ x, F x y ∂ν) (ENNReal.ofReal q) μ ≤
      ∫⁻ x, eLpNorm (F x) (ENNReal.ofReal q) μ ∂ν :=
    TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top (F := fun y x ↦ F x y)
      (hF_meas.comp_quasiMeasurePreserving hswap) (by simpa using ENNReal.ofReal_le_ofReal hq)
      ENNReal.ofReal_ne_top
  have h_le := h_mink.trans_eq <|
    (lintegral_congr_ae (hF_lp.mono fun _ hx ↦ ENNReal.ofReal_toReal hx.eLpNorm_lt_top.ne)).symm
      |>.trans (ofReal_integral_eq_lintegral_ofReal hF_int
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)).symm
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).mpr (h_le.trans_lt ENNReal.ofReal_lt_top),
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) h_le⟩

/-- **Conditional expectation Fubini theorem** with a jointly measurable representative. -/
theorem condExp_integral_comm_of_ae_eq {α Ω : Type*} [MeasurableSpace α]
    {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ) {ν : Measure α} {P : @Measure Ω mΩ}
    [IsFiniteMeasure ν] [IsFiniteMeasure P] {F G : α → Ω → ℝ}
    (hF : Integrable (Function.uncurry F) (ν.prod P))
    (hG_meas : AEStronglyMeasurable[MeasurableSpace.prod inferInstance m]
      (Function.uncurry G) (ν.prod P)) (hFG : ∀ᵐ x ∂ν, P[F x | m] =ᵐ[P] G x) :
    P[fun ω ↦ ∫ x, F x ω ∂ν | m] =ᵐ[P] fun ω ↦ ∫ x, G x ω ∂ν := by
  have hG_aesm : AEStronglyMeasurable (Function.uncurry G) (ν.prod P) :=
    hG_meas.mono (MeasurableSpace.prod_mono le_rfl hm)
  have hG_int : Integrable (Function.uncurry G) (ν.prod P) := by
    refine ⟨hG_aesm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hG_aesm.eNorm]
    have hslice_le : ∀ᵐ x ∂ν, (∫⁻ ω, ‖G x ω‖ₑ ∂P) ≤ ∫⁻ ω, ‖F x ω‖ₑ ∂P := by
      filter_upwards [hFG, hF.aestronglyMeasurable.prodMk_left] with x hx_eq hx_meas
      have hce := (stronglyMeasurable_condExp (f := F x) (μ := P) (m := m)).mono hm
      rw [lintegral_congr_ae (hx_eq.symm.mono fun _ hω ↦ congr_arg (‖·‖ₑ) hω),
        ← eLpNorm_one_eq_lintegral_eNorm hce.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm (f := F x) hx_meas]
      exact eLpNorm_condExp_le_eLpNorm (F x) le_rfl
    exact (lintegral_mono_ae hslice_le).trans_lt
      ((lintegral_prod _ hF.aestronglyMeasurable.eNorm).symm ▸ hF.hasFiniteIntegral)
  let G₀ : α × Ω → ℝ := hG_meas.mk (Function.uncurry G)
  have hG₀_int_m : StronglyMeasurable[m] (fun ω ↦ ∫ x, G₀ (x, ω) ∂ν) :=
    @StronglyMeasurable.integral_prod_left' α Ω ℝ _ m ν _ _ _ G₀ hG_meas.stronglyMeasurable_mk
  have hswap := (Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving
  have hG_aesm_m : AEStronglyMeasurable[m] (fun ω ↦ ∫ x, G x ω ∂ν) P :=
    ⟨fun ω ↦ ∫ x, G₀ (x, ω) ∂ν, hG₀_int_m,
      (Measure.ae_ae_of_ae_prod (hswap.ae hG_meas.ae_eq_mk)).mono fun _ hω ↦ integral_congr_ae hω⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hF.integral_prod_right
    (fun _ _ _ ↦ hG_int.integral_prod_right.integrableOn) (fun s hs _ ↦ ?_) hG_aesm_m
  have h_restr := Measure.prod_mono (le_rfl : ν ≤ ν) (Measure.restrict_le_self (μ := P) (s := s))
  rw [(integral_integral_swap (hG_int.mono_measure h_restr)).symm,
    ← integral_integral_swap (hF.mono_measure h_restr)]
  refine integral_congr_ae (hFG.and hF.prod_right_ae |>.mono fun x ⟨hx_eq, hx_int⟩ ↦ ?_)
  dsimp only; rw [setIntegral_congr_ae (hm s hs) (hx_eq.symm.mono fun _ hω _ ↦ hω),
    setIntegral_condExp (f := F x) hm hx_int hs]

/-- **Conditional expectation Fubini theorem** when `(x, ω) ↦ P[F x | m] ω` is jointly
`(MeasurableSpace.prod inferInstance m)`-a.e. strongly measurable under `ν.prod P`. -/
theorem condExp_integral_comm {α Ω : Type*} [MeasurableSpace α] {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {ν : Measure α} {P : @Measure Ω mΩ} [IsFiniteMeasure ν] [IsFiniteMeasure P]
    {F : α → Ω → ℝ} (hF : Integrable (Function.uncurry F) (ν.prod P))
    (hPF : AEStronglyMeasurable[MeasurableSpace.prod inferInstance m]
      (Function.uncurry fun x ω ↦ P[F x | m] ω) (ν.prod P)) :
    P[fun ω ↦ ∫ x, F x ω ∂ν | m] =ᵐ[P] fun ω ↦ ∫ x, P[F x | m] ω ∂ν :=
  condExp_integral_comm_of_ae_eq hm hF hPF (ae_of_all _ fun _ ↦ EventuallyEq.rfl)

end MeasureTheory

namespace ProbabilityTheory

section ParametricWienerIntegral

variable {Ω₀ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  {P₀ : Measure Ω₀} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}

private lemma eLpNorm_prod_eq_of_slice_wienerIntegralL2 (hY : IsPreBrownianReal Y P) (T : ℝ≥0)
    {f : Ω₀ → Lp ℝ 2 (timeMeasure T)} (hf : AEStronglyMeasurable f P₀) (J : Lp ℝ 2 (P₀.prod P))
    (hJ : ∀ᵐ ω₀ ∂P₀, (fun ω ↦ (J : Ω₀ × Ω → ℝ) (ω₀, ω)) =ᵐ[P] hY.wienerIntegralL2 T (f ω₀)) :
    eLpNorm (⇑J) 2 (P₀.prod P) = eLpNorm f 2 P₀ := by
  have := hY.isGaussianProcess.isProbabilityMeasure
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (Lp.aestronglyMeasurable J)]
  have hcongr : (fun ω₀ ↦ eLpNorm (fun ω ↦ (J : Ω₀ × Ω → ℝ) (ω₀, ω)) 2 P) =ᵐ[P₀] (‖f ·‖ₑ) :=
    hJ.mono fun _ hω₀ ↦ by
      dsimp only; rw [eLpNorm_congr_ae hω₀, ← Lp.eNorm_def, LinearIsometry.eNorm_map]
  rw [eLpNorm_congr_ae hcongr, eLpNorm_eNorm]; exact hf

private lemma exists_parametricWienerIntegral_lp [IsFiniteMeasure P₀]
    (hY : IsPreBrownianReal Y P) (T : ℝ≥0) {f : Ω₀ → Lp ℝ 2 (timeMeasure T)} (hf : MemLp f 2 P₀) :
    ∃ J : Lp ℝ 2 (P₀.prod P),
      ∀ᵐ ω₀ ∂P₀, (fun ω ↦ (J : Ω₀ × Ω → ℝ) (ω₀, ω)) =ᵐ[P] hY.wienerIntegralL2 T (f ω₀) := by
  have := hY.isGaussianProcess.isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  refine MemLp.induction (p := 2) (μ := P₀) (by norm_num) (motive := fun g ↦ ∃ J : Lp ℝ 2 _,
    ∀ᵐ ω₀ ∂P₀, (fun ω ↦ (J : Ω₀ × Ω → ℝ) (ω₀, ω)) =ᵐ[P] hY.wienerIntegralL2 T (g ω₀))
    ?_ ?_ ?_ ?_ hf
  · intro c s hs _
    let φ : Ω₀ × Ω → ℝ := fun p ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.1 * hY.wienerIntegralL2 T c p.2
    have hind : MemLp (s.indicator fun _ : Ω₀ ↦ (1 : ℝ)) 2 P₀ :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top P₀ s))
    have hW : MemLp (⇑(hY.wienerIntegralL2 T c)) 2 P := Lp.memLp _
    have hφ_lp : MemLp φ 2 (P₀.prod P) := by
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        show φ = fun p : Ω₀ × Ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) p.1 •
          (hY.wienerIntegralL2 T c : Ω → ℝ) p.2 from rfl,
        TauCeti.eLpNorm_prod_smul hind.aestronglyMeasurable hW.aestronglyMeasurable]
      exact ENNReal.mul_lt_top hind.eLpNorm_lt_top hW.eLpNorm_lt_top
    refine ⟨hφ_lp.toLp φ, (Measure.ae_ae_of_ae_prod hφ_lp.coeFn_toLp).mono fun ω₀ hω₀ ↦ ?_⟩
    by_cases hmem : ω₀ ∈ s
    · exact hω₀.mono fun _ hω ↦ by simpa [φ, Set.indicator_of_mem hmem] using hω
    · filter_upwards [hω₀, Lp.coeFn_zero ℝ 2 P] with ω hω hz
      rw [hω, Set.indicator_of_notMem hmem, map_zero, hz]; simp [φ, Set.indicator_of_notMem hmem]
  · intro g₁ g₂ _ _ _ ⟨J₁, hJ₁⟩ ⟨J₂, hJ₂⟩
    refine ⟨J₁ + J₂, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_add J₁ J₂), hJ₁, hJ₂] with ω₀ hadd h₁ h₂
    filter_upwards [hadd, h₁, h₂, Lp.coeFn_add (hY.wienerIntegralL2 T (g₁ ω₀))
      (hY.wienerIntegralL2 T (g₂ ω₀))] with ω hωadd hω₁ hω₂ hWadd
    simp only [Pi.add_apply, map_add] at hωadd hWadd ⊢; rw [hωadd, hω₁, hω₂, ← hWadd]
  · rw [← isSeqClosed_iff_isClosed]; intro F_seq F hF_mem hF_lim; choose J_seq hJ_seq using hF_mem
    have hJ_cauchy : CauchySeq J_seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF_lim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff_ae : ∀ᵐ ω₀ ∂P₀,
          (fun ω ↦ ((J_seq m - J_seq n : Lp ℝ 2 (P₀.prod P)) : Ω₀ × Ω → ℝ) (ω₀, ω)) =ᵐ[P]
            hY.wienerIntegralL2 T ((F_seq m - F_seq n : Lp _ 2 P₀) ω₀) := by
        filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub (J_seq m) (J_seq n)),
          Lp.coeFn_sub (F_seq m) (F_seq n), hJ_seq m, hJ_seq n] with ω₀ hJsub hFsub hm' hn'
        filter_upwards [hJsub, hm', hn', Lp.coeFn_sub (hY.wienerIntegralL2 T (F_seq m ω₀))
          (hY.wienerIntegralL2 T (F_seq n ω₀))] with ω hωJ hωm hωn hWsub
        simp only [Pi.sub_apply] at hωJ hFsub hWsub ⊢; rw [hωJ, hωm, hωn, ← hWsub, hFsub, map_sub]
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_prod_eq_of_slice_wienerIntegralL2 hY T
        (Lp.aestronglyMeasurable (F_seq m - F_seq n)) (J_seq m - J_seq n) hdiff_ae,
        ← Lp.norm_def, ← dist_eq_norm]; exact hN m hm n hn
    obtain ⟨J, hJ_lim⟩ := cauchySeq_tendsto_of_complete hJ_cauchy
    obtain ⟨n₁, hn₁_mono, hn₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF_lim).exists_seq_tendsto_ae
    obtain ⟨n₂, hn₂_mono, hn₂_ae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hJ_lim.comp hn₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨J, ?_⟩
    filter_upwards [hn₁_ae, Measure.ae_ae_of_ae_prod hn₂_ae,
      ae_all_iff.mpr fun k ↦ hJ_seq (n₁ (n₂ k))] with ω₀ hF_pt hJ_pt hseq_eq
    have hW_lp : Tendsto (fun k ↦ hY.wienerIntegralL2 T (F_seq (n₁ (n₂ k)) ω₀))
        atTop (𝓝 (hY.wienerIntegralL2 T (F ω₀))) :=
      (hY.wienerIntegralL2 T).continuous.tendsto _ |>.comp (hF_pt.comp hn₂_mono.tendsto_atTop)
    obtain ⟨n₃, hn₃_mono, hn₃_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hW_lp).exists_seq_tendsto_ae
    filter_upwards [hJ_pt, hn₃_ae, ae_all_iff.mpr fun j ↦ hseq_eq (n₃ j)] with ω hJω hWω h_eq
    exact tendsto_nhds_unique (hJω.comp hn₃_mono.tendsto_atTop) (hWω.congr fun j ↦ (h_eq j).symm)
  · intro g₁ g₂ hg_eq _ ⟨J, hJ⟩
    exact ⟨J, by filter_upwards [hg_eq, hJ] with ω₀ hω₀ hJω₀; rwa [← hω₀]⟩

/-- **Jointly measurable parametric deterministic Wiener integral** `(ω₀, ω) ↦ I_T^Y(f(ω₀))(ω)`
when `IsFiniteMeasure P₀ ∧ MemLp f 2 P₀`, and `0` otherwise. -/
def IsPreBrownianReal.parametricWienerIntegral (hY : IsPreBrownianReal Y P) (P₀ : Measure Ω₀)
    (T : ℝ≥0) (f : Ω₀ → Lp ℝ 2 (timeMeasure T)) : Ω₀ → Ω → ℝ := by
  classical exact if h : IsFiniteMeasure P₀ ∧ MemLp f 2 P₀ then
    have := h.1; Function.curry ⇑(exists_parametricWienerIntegral_lp hY T h.2).choose
  else fun _ _ ↦ 0

/-- Joint `(P₀.prod P)`-a.e. strong measurability of `hY.parametricWienerIntegral P₀ T f`. -/
theorem aestronglyMeasurable_parametricWienerIntegral [IsFiniteMeasure P₀]
    (hY : IsPreBrownianReal Y P) {T : ℝ≥0} {f : Ω₀ → Lp ℝ 2 (timeMeasure T)} (hf : MemLp f 2 P₀) :
    AEStronglyMeasurable (Function.uncurry (hY.parametricWienerIntegral P₀ T f)) (P₀.prod P) := by
  have hcond : IsFiniteMeasure P₀ ∧ MemLp f 2 P₀ := ⟨inferInstance, hf⟩
  simp only [IsPreBrownianReal.parametricWienerIntegral, hcond]; exact Lp.aestronglyMeasurable _

/-- Joint `L²(P₀.prod P)` membership of `hY.parametricWienerIntegral P₀ T f`. -/
theorem memLp_uncurry_parametricWienerIntegral [IsFiniteMeasure P₀]
    (hY : IsPreBrownianReal Y P) {T : ℝ≥0} {f : Ω₀ → Lp ℝ 2 (timeMeasure T)} (hf : MemLp f 2 P₀) :
    MemLp (Function.uncurry (hY.parametricWienerIntegral P₀ T f)) 2 (P₀.prod P) := by
  have hcond : IsFiniteMeasure P₀ ∧ MemLp f 2 P₀ := ⟨inferInstance, hf⟩
  simp only [IsPreBrownianReal.parametricWienerIntegral, hcond]; exact Lp.memLp _

/-- Slicewise `P`-a.e. agreement of `parametricWienerIntegral` with `wienerIntegralL2`. -/
theorem parametricWienerIntegral_ae_eq [IsFiniteMeasure P₀]
    (hY : IsPreBrownianReal Y P) {T : ℝ≥0} {f : Ω₀ → Lp ℝ 2 (timeMeasure T)} (hf : MemLp f 2 P₀) :
    ∀ᵐ ω₀ ∂P₀, hY.parametricWienerIntegral P₀ T f ω₀ =ᵐ[P] hY.wienerIntegralL2 T (f ω₀) := by
  have hcond : IsFiniteMeasure P₀ ∧ MemLp f 2 P₀ := ⟨inferInstance, hf⟩
  simp only [IsPreBrownianReal.parametricWienerIntegral, hcond]
  exact (exists_parametricWienerIntegral_lp hY T hf).choose_spec

/-- Specialization of `parametricWienerIntegral_ae_eq` to a constant integrand `fun _ ↦ g`. -/
theorem parametricWienerIntegral_const_ae_eq [IsFiniteMeasure P₀]
    (hY : IsPreBrownianReal Y P) (T : ℝ≥0) (g : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ ω₀ ∂P₀, hY.parametricWienerIntegral P₀ T (fun _ ↦ g) ω₀ =ᵐ[P] hY.wienerIntegralL2 T g :=
  parametricWienerIntegral_ae_eq hY (memLp_const g)

end ParametricWienerIntegral

section ZakaiOperators

variable {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Second-order elliptic diffusion generator `ℒ φ` with drift `b` and dispersion `σ`. -/
def zakaiSignalGenerator : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
    ∑ i : Fin d, (b x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Function-level unfolding formula for `zakaiSignalGenerator`. -/
theorem zakaiSignalGenerator_def : zakaiSignalGenerator b σ φ = fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
      ∑ i : Fin d, (b x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem zakaiSignalGenerator_apply : zakaiSignalGenerator b σ φ x =
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
      ∑ i : Fin d, (b x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

/-- Drift vector field `f(x)` of the formal `L²(ℝ^d)` adjoint `ℒ*`. -/
def zakaiAdjointDrift : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) x (EuclideanSpace.single j 1)) -
      (b x).ofLp i

/-- Function-level unfolding formula for `zakaiAdjointDrift`. -/
theorem zakaiAdjointDrift_def : zakaiAdjointDrift b σ = fun x ↦ WithLp.toLp 2 fun i ↦
    (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) x (EuclideanSpace.single j 1)) -
      (b x).ofLp i := by rfl

@[simp, grind =] theorem zakaiAdjointDrift_apply : zakaiAdjointDrift b σ x =
    WithLp.toLp 2 fun i ↦
      (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) x (EuclideanSpace.single j 1)) -
        (b x).ofLp i := by rfl

/-- Coordinate evaluation of `zakaiAdjointDrift`. -/
@[grind =] theorem zakaiAdjointDrift_ofLp (i : Fin d) : (zakaiAdjointDrift b σ x).ofLp i =
    (∑ j : Fin d, fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) x (EuclideanSpace.single j 1)) -
      (b x).ofLp i := by rfl

/-- Zero-order potential `c(x)` of the formal `L²(ℝ^d)` adjoint `ℒ*`. -/
def zakaiAdjointPotential : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) -
    ∑ i : Fin d, fderiv ℝ (fun y ↦ (b y).ofLp i) x (EuclideanSpace.single i 1)

/-- Function-level unfolding formula for `zakaiAdjointPotential`. -/
theorem zakaiAdjointPotential_def : zakaiAdjointPotential b σ = fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) -
      ∑ i : Fin d, fderiv ℝ (fun y ↦ (b y).ofLp i) x (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem zakaiAdjointPotential_apply : zakaiAdjointPotential b σ x =
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ (σ y * (σ y)ᵀ) i j) z (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) -
      ∑ i : Fin d, fderiv ℝ (fun y ↦ (b y).ofLp i) x (EuclideanSpace.single i 1) := by rfl

/-- Formal `L²(ℝ^d)` Fokker–Planck adjoint `ℒ* φ` of `zakaiSignalGenerator b σ`. -/
def zakaiFormalAdjoint : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
    (∑ i : Fin d, (zakaiAdjointDrift b σ x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
    zakaiAdjointPotential b σ x * φ x

/-- Function-level unfolding formula for `zakaiFormalAdjoint`. -/
theorem zakaiFormalAdjoint_def : zakaiFormalAdjoint b σ φ = fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
      (∑ i : Fin d, (zakaiAdjointDrift b σ x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
      zakaiAdjointPotential b σ x * φ x := by rfl

@[simp, grind =] theorem zakaiFormalAdjoint_apply : zakaiFormalAdjoint b σ φ x =
    (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (σ x * (σ x)ᵀ) i j *
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) +
      (∑ i : Fin d, (zakaiAdjointDrift b σ x).ofLp i * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
      zakaiAdjointPotential b σ x * φ x := by rfl

/-- For outward linear drift `b = id` and `σ = 0`, `zakaiAdjointPotential id 0 x = -(d : ℝ)`. -/
theorem zakaiAdjointPotential_id_zero :
    zakaiAdjointPotential (id : EuclideanSpace ℝ (Fin d) → _) 0 x = -(d : ℝ) := by
  have hdiff (i : Fin d) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) x
      (EuclideanSpace.single i 1) = 1 := by
    change fderiv ℝ (EuclideanSpace.proj i) x (EuclideanSpace.single i 1) = 1
    rw [ContinuousLinearMap.fderiv]; simp
  simp [zakaiAdjointPotential_apply, hdiff]

end ZakaiOperators

section ZakaiSPDESolution

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Weak test-function solution of the Zakai SPDE** on `[0, 1] × ℝ^d`. -/
def IsZakaiSPDESolution (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : IsFilteredPreBrownianReal ℱY Y P₁)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  (∀ t ≤ (1 : ℝ≥0), ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
  (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ (1 : ℝ≥0), ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
  (∀ t ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ x₀,
    Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
  (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) ∧
    ∀ t ≤ (1 : ℝ≥0), (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
      (∫ s in Set.Ioc 0 t, (∫ x, u s x ω * zakaiSignalGenerator b σ φ x) ∂nnvolume) +
      hY₁.itoIntegral (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) t ω)

/-- Unfolding formula for `IsZakaiSPDESolution`. -/
theorem isZakaiSPDESolution_def (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P₁ : Measure Ω)
    (hY₁ : IsFilteredPreBrownianReal ℱY Y P₁)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u =
      ((∀ t ≤ (1 : ℝ≥0), ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
      (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ (1 : ℝ≥0), ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ x₀,
        Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
      (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) ∧
        ∀ t ≤ (1 : ℝ≥0), (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
          (∫ s in Set.Ioc 0 t, (∫ x, u s x ω * zakaiSignalGenerator b σ φ x) ∂nnvolume) +
        hY₁.itoIntegral (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) t ω)) := by rfl

@[simp, grind =] theorem isZakaiSPDESolution_iff {ℱY : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    {P₁ : Measure Ω} {hY₁ : IsFilteredPreBrownianReal ℱY Y P₁}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ} :
    IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ u₀ h u ↔
      (∀ t ≤ (1 : ℝ≥0), ∀ x, StronglyMeasurable[ℱY t] (u t x) ∧ MemLp (u t x) 2 P₁) ∧
      (∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ t ≤ (1 : ℝ≥0), ∀ x, ∫ ω, (u t x ω) ^ 2 ∂P₁ ≤ C_u * (1 + ‖x‖ ^ 2)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ x₀,
        Filter.Tendsto (fun x ↦ eLpNorm (u t x - u t x₀) 2 P₁) (nhds x₀) (nhds 0)) ∧
      (∀ φ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        BrownianIntegrable ℱY P₁ (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) ∧
        ∀ t ≤ (1 : ℝ≥0), (fun ω ↦ ∫ x, u t x ω * φ x) =ᵐ[P₁] fun ω ↦ (∫ x, u₀ x * φ x) +
          (∫ s in Set.Ioc 0 t, (∫ x, u s x ω * zakaiSignalGenerator b σ φ x) ∂nnvolume) +
          hY₁.itoIntegral (fun s ω ↦ if s ≤ 1 then ∫ x, h x * u s x ω * φ x else 0) t ω) := by rfl

end ZakaiSPDESolution

section ZakaiFeynmanKac

/-- Totalized projection of `φ : ℝ≥0 → ℝ` into `Lp ℝ 2 (timeMeasure T)`. -/
def toLpTimeMeasure (T : ℝ≥0) (φ : ℝ≥0 → ℝ) : Lp ℝ 2 (timeMeasure T) := by
  classical exact if hφ : MemLp φ 2 (timeMeasure T) then hφ.toLp φ else 0

/-- Unfolding formula for `toLpTimeMeasure`. -/
theorem toLpTimeMeasure_def (T : ℝ≥0) (φ : ℝ≥0 → ℝ) : toLpTimeMeasure T φ =
    by classical exact if hφ : MemLp φ 2 (timeMeasure T) then hφ.toLp φ else 0 := by rfl

@[simp, grind =] theorem toLpTimeMeasure_of_memLp {T : ℝ≥0} {φ : ℝ≥0 → ℝ}
    (hφ : MemLp φ 2 (timeMeasure T)) : toLpTimeMeasure T φ = hφ.toLp φ := by
  simp [toLpTimeMeasure_def, hφ]

/-- Projection of the zero function under `toLpTimeMeasure` is `0`. -/
@[grind =] theorem toLpTimeMeasure_zero (T : ℝ≥0) : toLpTimeMeasure T 0 = 0 := by
  rw [toLpTimeMeasure_of_memLp MemLp.zero, MemLp.toLp_zero]

/-- Almost-everywhere evaluation of `toLpTimeMeasure T φ` under `MemLp φ 2 (timeMeasure T)`. -/
theorem coeFn_toLpTimeMeasure {T : ℝ≥0} {φ : ℝ≥0 → ℝ} (hφ : MemLp φ 2 (timeMeasure T)) :
    ⇑(toLpTimeMeasure T φ) =ᵐ[timeMeasure T] φ :=
  toLpTimeMeasure_of_memLp hφ ▸ hφ.coeFn_toLp

variable {d : ℕ} {Ω₀ Ω : Type*}

/-- Time-reversed observation integrand `s ↦ h(ξ_x(T - s, ω₀))` in `Lp ℝ 2 (timeMeasure T)`. -/
def zakaiTimeRevIntegrand (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω₀ : Ω₀) : Lp ℝ 2 (timeMeasure T) :=
  toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀))

/-- Unfolding formula for `zakaiTimeRevIntegrand`. -/
theorem zakaiTimeRevIntegrand_def (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    zakaiTimeRevIntegrand h ξ T x = fun ω₀ ↦ toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀)) := by
  rfl

@[simp, grind =] theorem zakaiTimeRevIntegrand_apply (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω₀ : Ω₀) :
    zakaiTimeRevIntegrand h ξ T x ω₀ = toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀)) := by rfl

private lemma integral_timeMeasure_eq_intervalIntegral_real (T : ℝ≥0) (g : ℝ → ℝ) :
    ∫ s, g (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), g u := by
  rw [integral_timeMeasure]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le T.coe_nonneg] at hu
  rw [Real.coe_toNNReal u hu.1]

/-- **Time-reversal `L²` norm identity**: when `h` and `t ↦ ξ x t ω₀` are continuous, the squared
`L²(timeMeasure T)` norm of `s ↦ h(ξ_x(T - s, ω₀))` equals `∫ s in 0..T, (h(ξ_x(s, ω₀)))² ds`. -/
theorem norm_sq_toLpTimeMeasure_timeRev_eq {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    {T : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} {ω₀ : Ω₀}
    (hh : Continuous h) (hξ : Continuous (fun t ↦ ξ x t ω₀)) :
    ‖toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀))‖ ^ 2 =
      ∫ s in (0 : ℝ)..(T : ℝ), (h (ξ x s.toNNReal ω₀)) ^ 2 := by
  have hlp : MemLp (fun s : ℝ≥0 ↦ h (ξ x (T - s) ω₀)) 2 (timeMeasure T) :=
    IsPreBrownianReal.memLp_continuous_timeMeasure T (by fun_prop)
  rw [toLpTimeMeasure_of_memLp hlp, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae_mem : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hint_congr : ∫ s, ⟪(hlp.toLp (fun s ↦ h (ξ x (T - s) ω₀))) s,
        (hlp.toLp (fun s ↦ h (ξ x (T - s) ω₀))) s⟫_ℝ ∂timeMeasure T =
      ∫ s, (h (ξ x ((T : ℝ) - (s : ℝ)).toNNReal ω₀)) ^ 2 ∂timeMeasure T := by
    refine integral_congr_ae (hlp.coeFn_toLp.and hae_mem |>.mono fun s ⟨hs, hs_mem⟩ ↦ ?_)
    have hts : T - s = ((T : ℝ) - (s : ℝ)).toNNReal := by
      ext; rw [NNReal.coe_sub hs_mem.2,
        Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_mem.2))]
    simp only [RCLike.inner_apply, conj_trivial]; rw [hs]; dsimp only; rw [hts, sq, mul_comm]
  let hfn := fun u : ℝ ↦ (h (ξ x u.toNNReal ω₀)) ^ 2
  rw [hint_congr, integral_timeMeasure_eq_intervalIntegral_real T (fun u ↦ hfn ((T : ℝ) - u)),
    intervalIntegral.integral_comp_sub_left (d := (T : ℝ)) hfn, sub_self, sub_zero]

private lemma tendsto_step_lp_of_continuous (T : ℝ≥0) {φ : ℝ≥0 → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), φ ((k : ℝ≥0) * T / (n + 1)) •
      indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc ((k : ℝ≥0) * T / (n + 1)) (((k + 1 : ℕ) : ℝ≥0) * T / (n + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) atTop (𝓝 (toLpTimeMeasure T φ)) := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hφ_lp : MemLp φ 2 (timeMeasure T) := IsPreBrownianReal.memLp_continuous_timeMeasure T hφ
  rw [toLpTimeMeasure_of_memLp hφ_lp, Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_lp_le_sqrt_time_mul_of_ae_le 0 _ (M := 0) (by simp [timeMeasure_zero])).trans_lt
      (by simpa using hε)
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn)
    (ε / (2 * √(T : ℝ))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  let τ (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / (n + 1)
  have hτ_mono : Monotone τ := fun _ _ hij ↦ by dsimp only [τ]; gcongr
  have hτ_end : τ (n + 1) = T := by
    ext; simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ (T : ℝ) (by positivity)
  let step (k : ℕ) : Lp ℝ 2 (timeMeasure T) := indicatorConstLp (μ := timeMeasure T) 2
    (s := Ioc (τ k) (τ (k + 1))) measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  let S_n : Lp ℝ 2 (timeMeasure T) := ∑ k ∈ Finset.range (n + 1), φ (τ k) • step k
  have hcoe_S : ⇑S_n =ᵐ[timeMeasure T] fun s ↦ ∑ k ∈ Finset.range (n + 1),
      (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ φ (τ k)) s := by
    have hterms : ∀ᶠ s in ae (timeMeasure T), ∀ k ∈ Finset.range (n + 1),
        (φ (τ k) • step k : Lp ℝ 2 (timeMeasure T)) s =
          (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ φ (τ k)) s := by
      refine (eventually_all_finset (Finset.range (n + 1))).mpr fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (φ (τ k)) (step k),
        indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := measurableSet_Ioc)
          (hμs := measure_ne_top _ _) (c := (1 : ℝ))] with s hsmul hind
      rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
      by_cases hs : s ∈ Ioc (τ k) (τ (k + 1)) <;> simp [hs]
    filter_upwards [Lp.coeFn_finsetSum (Finset.range (n + 1)) (fun k ↦ φ (τ k) • step k), hterms]
      with s hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
  have hae_bdd : ∀ᵐ s ∂timeMeasure T, |((S_n - hφ_lp.toLp φ : Lp _ 2 _) : ℝ≥0 → ℝ) s| ≤
      ε / (2 * √(T : ℝ)) := by
    have hae_mem : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Lp.coeFn_sub S_n (hφ_lp.toLp φ), hcoe_S, hφ_lp.coeFn_toLp, hae_mem]
      with s hsub hs_step hs_φ hs_mem
    obtain ⟨k, hk_lt, hk_s⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc
      (show s ∈ Ioc (τ 0) (τ (n + 1)) by simpa [τ, hτ_end] using hs_mem)
    have hsh : (∑ j ∈ Finset.range (n + 1),
        (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ φ (τ j)) s) = φ (τ k) := by
      simpa only [simpleHolding_def] using simpleHolding_of_mem_Ioc (Ω := Unit)
        (a := fun j _ ↦ φ (τ j)) (hτ_mono.monotoneOn _) hk_lt hk_s ()
    rw [hsub, Pi.sub_apply, hs_step, hs_φ, hsh, ← Real.dist_eq]
    have hdist_s : dist (τ k) s < δ := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hk_s.1.le)),
        neg_sub]
      have hle := NNReal.coe_le_coe.mpr hk_s.2
      simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
        NNReal.coe_one, Nat.cast_add, Nat.cast_one] at hle ⊢
      have hlt_δ : (T : ℝ) / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
        have hn' : (N : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
        nlinarith
      linarith [show ((k : ℝ) + 1) * T / (n + 1) - k * T / (n + 1) = T / (n + 1) by ring]
    exact (hδ (τ k) ⟨zero_le, (hτ_mono hk_lt.le).trans_eq hτ_end⟩ s
      (Ioc_subset_Icc_self hs_mem) hdist_s).le
  change dist S_n (hφ_lp.toLp φ) < ε; rw [dist_eq_norm]
  have hnorm_le := norm_lp_le_sqrt_time_mul_of_ae_le T (S_n - hφ_lp.toLp φ) hae_bdd
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hrhs : √(T : ℝ) * (ε / (2 * √(T : ℝ))) = ε / 2 := by field_simp [hsqrt_pos.ne']
  linarith

variable [MeasurableSpace Ω₀] [MeasurableSpace Ω]

private lemma aestronglyMeasurable_toLpTimeMeasure_comp {P₀ : Measure Ω₀} (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω₀ → ℝ} (hΦ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (Φ t) P₀)
    (hΦ_cont : ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ Φ t ω₀)) :
    AEStronglyMeasurable (fun ω₀ ↦ toLpTimeMeasure T (fun s ↦ Φ s ω₀)) P₀ := by
  let step (n k : ℕ) : Lp ℝ 2 (timeMeasure T) := indicatorConstLp (μ := timeMeasure T) 2
    (s := Ioc ((k : ℝ≥0) * T / (n + 1)) (((k + 1 : ℕ) : ℝ≥0) * T / (n + 1)))
    measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)
  have hsum_meas (n m : ℕ) : AEStronglyMeasurable (fun ω₀ : Ω₀ ↦ ∑ k ∈ Finset.range m,
      Φ ((k : ℝ≥0) * T / (n + 1)) ω₀ • step n k) P₀ := by
    induction m with
    | zero => simpa using aestronglyMeasurable_const
    | succ m ih =>
      refine (ih.add ((hΦ_meas ((m : ℝ≥0) * T / (n + 1))).smul_const (step n m))).congr ?_
      exact .of_forall fun _ ↦ (Finset.sum_range_succ _ m).symm
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hsum_meas n (n + 1))
    (hΦ_cont.mono fun _ hω₀ ↦ tendsto_step_lp_of_continuous T hω₀)

/-- `MemLp` membership of `zakaiTimeRevIntegrand` under bounded continuous `h` and `P₀`-a.e.
continuous paths of `ξ x`. -/
theorem memLp_zakaiTimeRevIntegrand {P₀ : Measure Ω₀} [IsFiniteMeasure P₀]
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)} (T : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (hh_cont : Continuous h) (hh_bdd : ∃ H₀ : ℝ, ∀ y, |h y| ≤ H₀)
    (hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀)
    (hξ_cont : ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ ξ x t ω₀)) :
    MemLp (zakaiTimeRevIntegrand h ξ T x) 2 P₀ := by
  obtain ⟨H₀, hH₀⟩ := hh_bdd
  refine MemLp.of_bound (aestronglyMeasurable_toLpTimeMeasure_comp T
    (fun t ↦ hh_cont.comp_aestronglyMeasurable (hξ_meas (T - t)))
    (hξ_cont.mono fun ω₀ hω₀ ↦ by fun_prop)) (√(T : ℝ) * max H₀ 0) ?_
  filter_upwards [hξ_cont] with ω₀ hω₀
  have hlp : MemLp (fun s : ℝ≥0 ↦ h (ξ x (T - s) ω₀)) 2 (timeMeasure T) :=
    IsPreBrownianReal.memLp_continuous_timeMeasure T (by fun_prop)
  rw [zakaiTimeRevIntegrand_apply, toLpTimeMeasure_of_memLp hlp]
  exact norm_lp_le_sqrt_time_mul_of_ae_le T _
    (hlp.coeFn_toLp.mono fun _ hs ↦ hs ▸ (hH₀ _).trans (le_max_left H₀ 0))

private lemma aestronglyMeasurable_intervalIntegral_comp_ae_continuous {P₀ : Measure Ω₀}
    {c : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)} (T : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (hc_cont : Continuous c)
    (hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀)
    (hξ_cont : ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ ξ x t ω₀)) :
    AEStronglyMeasurable (fun ω₀ ↦ ∫ s in (0 : ℝ)..(T : ℝ), c (ξ x s.toNNReal ω₀)) P₀ := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let oneLp : Lp ℝ 2 (timeMeasure T) := Lp.const 2 (timeMeasure T) 1
  refine ((innerSL ℝ oneLp).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_toLpTimeMeasure_comp T
      (fun t ↦ hc_cont.comp_aestronglyMeasurable (hξ_meas t))
      (hξ_cont.mono fun _ hω₀ ↦ hc_cont.comp hω₀))).congr ?_
  filter_upwards [hξ_cont] with ω₀ hω₀
  have hlp : MemLp (fun s ↦ c (ξ x s ω₀)) 2 (timeMeasure T) :=
    IsPreBrownianReal.memLp_continuous_timeMeasure T (hc_cont.comp hω₀)
  change (innerSL ℝ oneLp) (toLpTimeMeasure T (fun s ↦ c (ξ x s ω₀))) = _
  rw [innerSL_apply_apply, toLpTimeMeasure_of_memLp hlp, L2.inner_def,
    ← integral_timeMeasure_eq_intervalIntegral_real T (fun u ↦ c (ξ x u.toNNReal ω₀))]
  refine integral_congr_ae ((Lp.coeFn_const 2 (timeMeasure T) (1 : ℝ)).and hlp.coeFn_toLp |>.mono
    fun s ⟨h1, hs⟩ ↦ ?_)
  dsimp only; rw [h1, hs, Real.toNNReal_coe]; simp

/-- **Zakai stochastic Feynman–Kac functional** (Kunita 1982; Pardoux 1979). -/
def zakaiFeynmanKac (P₀ : Measure Ω₀) {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPreBrownianReal Y P₁) (c u₀ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  ∫ ω₀, u₀ (ξ x T ω₀) * Real.exp (∫ s in (0 : ℝ)..(T : ℝ), c (ξ x s.toNNReal ω₀)) *
    Real.exp (hY.parametricWienerIntegral P₀ T
      (fun ω₀' ↦ toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀'))) ω₀ ω -
      ‖toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀))‖ ^ 2 / 2) ∂P₀

/-- Function-level unfolding formula for `zakaiFeynmanKac`. -/
theorem zakaiFeynmanKac_def (P₀ : Measure Ω₀) {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPreBrownianReal Y P₁) (c u₀ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : zakaiFeynmanKac P₀ hY c u₀ h ξ T x = fun ω ↦
      ∫ ω₀, u₀ (ξ x T ω₀) * Real.exp (∫ s in (0 : ℝ)..(T : ℝ), c (ξ x s.toNNReal ω₀)) *
        Real.exp (hY.parametricWienerIntegral P₀ T
          (fun ω₀' ↦ toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀'))) ω₀ ω -
          ‖toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀))‖ ^ 2 / 2) ∂P₀ := by rfl

@[simp, grind =] theorem zakaiFeynmanKac_apply (P₀ : Measure Ω₀) {P₁ : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P₁) (c u₀ h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) : zakaiFeynmanKac P₀ hY c u₀ h ξ T x ω =
      ∫ ω₀, u₀ (ξ x T ω₀) * Real.exp (∫ s in (0 : ℝ)..(T : ℝ), c (ξ x s.toNNReal ω₀)) *
        Real.exp (hY.parametricWienerIntegral P₀ T
          (fun ω₀' ↦ toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀'))) ω₀ ω -
          ‖toLpTimeMeasure T (fun s ↦ h (ξ x (T - s) ω₀))‖ ^ 2 / 2) ∂P₀ := by rfl

/-- Evaluation of `zakaiFeynmanKac` with zero initial profile `u₀ = 0` vanishes identically. -/
@[grind =] theorem zakaiFeynmanKac_zero_init (P₀ : Measure Ω₀) {P₁ : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P₁) (c h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    zakaiFeynmanKac P₀ hY c 0 h ξ T x ω = 0 := by simp [zakaiFeynmanKac_apply]

/-- **`L^q(P₁)` membership and quantitative norm bound for `zakaiFeynmanKac`** (`1 ≤ q`). -/
theorem eLpNorm_toReal_zakaiFeynmanKac_le (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P₁)
    {c u₀ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)} (T : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) {U₀ C₀ H₀ q : ℝ} (hq : 1 ≤ q) (hu₀_meas : Measurable u₀)
    (hU₀ : 0 ≤ U₀) (hu₀_bdd : ∀ y, |u₀ y| ≤ U₀) (hc_cont : Continuous c)
    (hc_bdd : ∀ y, |c y| ≤ C₀) (hh_cont : Continuous h) (hH₀ : 0 ≤ H₀) (hh_bdd : ∀ y, |h y| ≤ H₀)
    (hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀)
    (hξ_cont : ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ ξ x t ω₀)) :
    MemLp (zakaiFeynmanKac P₀ hY c u₀ h ξ T x) (ENNReal.ofReal q) P₁ ∧
      (eLpNorm (zakaiFeynmanKac P₀ hY c u₀ h ξ T x) (ENNReal.ofReal q) P₁).toReal ≤
        U₀ * Real.exp ((T : ℝ) * (C₀ + (q - 1) * H₀ ^ 2 / 2)) := by
  have := hY.isGaussianProcess.isProbabilityMeasure
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hf_lp := memLp_zakaiTimeRevIntegrand T x hh_cont ⟨H₀, hh_bdd⟩ hξ_meas hξ_cont
  let A (ω₀ : Ω₀) : ℝ := u₀ (ξ x T ω₀) * Real.exp (∫ s in (0 : ℝ)..(T : ℝ), c (ξ x s.toNNReal ω₀))
  let F (ω₀ : Ω₀) (ω : Ω) : ℝ :=
    A ω₀ * Real.exp (hY.parametricWienerIntegral P₀ T (zakaiTimeRevIntegrand h ξ T x) ω₀ ω -
      ‖zakaiTimeRevIntegrand h ξ T x ω₀‖ ^ 2 / 2)
  have hA_meas : AEStronglyMeasurable A P₀ :=
    (hu₀_meas.comp_aemeasurable (hξ_meas T).aemeasurable).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_aestronglyMeasurable
        (aestronglyMeasurable_intervalIntegral_comp_ae_continuous T x hc_cont hξ_meas hξ_cont))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (P₀.prod P₁) :=
    hA_meas.comp_fst.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_parametricWienerIntegral hY hf_lp).sub
        ((((continuous_norm.pow 2).div_const 2).comp_aestronglyMeasurable
          hf_lp.aestronglyMeasurable).comp_fst)))
  let B : ℝ := U₀ * Real.exp ((T : ℝ) * (C₀ + (q - 1) * H₀ ^ 2 / 2))
  have hF_slice : ∀ᵐ ω₀ ∂P₀, MemLp (F ω₀) (ENNReal.ofReal q) P₁ ∧
      (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal ≤ B := by
    filter_upwards [parametricWienerIntegral_ae_eq hY hf_lp, hξ_cont] with ω₀ hW_eq hω₀_cont
    let f₀ : Lp ℝ 2 (timeMeasure T) := zakaiTimeRevIntegrand h ξ T x ω₀
    have hE_eq : (fun ω ↦ Real.exp (hY.parametricWienerIntegral P₀ T
          (zakaiTimeRevIntegrand h ξ T x) ω₀ ω - ‖f₀‖ ^ 2 / 2)) =ᵐ[P₁]
        fun ω ↦ Real.exp (1 * hY.wienerIntegralL2 T f₀ ω - 1 ^ 2 * ‖f₀‖ ^ 2 / 2) :=
      hW_eq.mono fun ω hω ↦ by dsimp only; congr 1; rw [hω]; ring
    refine ⟨((hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq T 1 f₀
      (q := ENNReal.ofReal q) ENNReal.ofReal_ne_top).ae_eq hE_eq.symm).const_mul (A ω₀), ?_⟩
    have hnorm_F : (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal =
        |A ω₀| * Real.exp ((q - 1) * ‖f₀‖ ^ 2 / 2) := by
      change (eLpNorm (A ω₀ • _) (ENNReal.ofReal q) P₁).toReal = _
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
        eLpNorm_congr_ae hE_eq,
        hY.eLpNorm_toReal_exp_wienerIntegralL2_sub_half_norm_sq T 1 f₀ hq_pos]; ring_nf
    have hA_le : |A ω₀| ≤ U₀ * Real.exp ((T : ℝ) * C₀) := by
      rw [abs_mul, Real.abs_exp]
      refine mul_le_mul (hu₀_bdd _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hU₀
      exact (intervalIntegral.integral_mono_on T.coe_nonneg
        ((by fun_prop : Continuous fun s : ℝ ↦ c (ξ x s.toNNReal ω₀)).intervalIntegrable _ _)
        intervalIntegrable_const fun _ _ ↦ (le_abs_self _).trans (hc_bdd _)).trans_eq (by simp)
    have hf₀_sq : ‖f₀‖ ^ 2 ≤ (T : ℝ) * H₀ ^ 2 := by
      dsimp only [f₀]
      rw [zakaiTimeRevIntegrand_apply, norm_sq_toLpTimeMeasure_timeRev_eq hh_cont hω₀_cont]
      have hh_int : IntervalIntegrable (fun s : ℝ ↦ (h (ξ x s.toNNReal ω₀)) ^ 2) volume 0 T :=
        (by fun_prop : Continuous fun s : ℝ ↦ (h (ξ x s.toNNReal ω₀)) ^ 2).intervalIntegrable _ _
      exact (intervalIntegral.integral_mono_on T.coe_nonneg hh_int
        (intervalIntegrable_const (c := H₀ ^ 2)) fun _ _ ↦
        sq_le_sq.mpr (by rw [abs_of_nonneg hH₀]; exact hh_bdd _)).trans_eq (by simp)
    have hexp_le : Real.exp ((q - 1) * ‖f₀‖ ^ 2 / 2) ≤
        Real.exp ((q - 1) * ((T : ℝ) * H₀ ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by have := sub_nonneg.mpr hq; nlinarith)
    rw [hnorm_F]
    exact (mul_le_mul hA_le hexp_le (Real.exp_nonneg _)
      (mul_nonneg hU₀ (Real.exp_nonneg _))).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hnorm_int : Integrable (fun ω₀ ↦ (eLpNorm (F ω₀) (ENNReal.ofReal q) P₁).toReal) P₀ :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp_aemeasurable
      hF_meas.eLpNorm_prod_right.aemeasurable).aestronglyMeasurable B
      (hF_slice.mono fun _ hω₀ ↦ (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le hω₀.2)
  obtain ⟨hmem, hle⟩ :=
    eLpNorm_toReal_integral_le hq hF_meas (hF_slice.mono fun _ h ↦ h.1) hnorm_int
  exact ⟨hmem, hle.trans ((integral_mono_ae hnorm_int (integrable_const B)
    (hF_slice.mono fun _ h ↦ h.2)).trans_eq (by simp [B]))⟩

/-- **`L^q(P₁)` integrability of `zakaiFeynmanKac`** for all `1 ≤ q` under bounded `u₀, c, h` and
`P₀`-a.e. continuous paths of `ξ x` on a probability space `(Ω₀, P₀)`. -/
theorem memLp_zakaiFeynmanKac (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {P₁ : Measure Ω} {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P₁)
    {c u₀ h : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)} (T : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 1 ≤ q) (hu₀_meas : Measurable u₀)
    (hu₀_bdd : ∃ U₀ : ℝ, ∀ y, |u₀ y| ≤ U₀) (hc_cont : Continuous c)
    (hc_bdd : ∃ C₀ : ℝ, ∀ y, |c y| ≤ C₀) (hh_cont : Continuous h)
    (hh_bdd : ∃ H₀ : ℝ, ∀ y, |h y| ≤ H₀) (hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀)
    (hξ_cont : ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ ξ x t ω₀)) :
    MemLp (zakaiFeynmanKac P₀ hY c u₀ h ξ T x) (ENNReal.ofReal q) P₁ := by
  obtain ⟨U₀, hU₀⟩ := hu₀_bdd; obtain ⟨C₀, hC₀⟩ := hc_bdd; obtain ⟨H₀, hH₀⟩ := hh_bdd
  exact (eLpNorm_toReal_zakaiFeynmanKac_le P₀ hY T x hq
    hu₀_meas (le_max_right U₀ 0) (fun y ↦ (hU₀ y).trans (le_max_left U₀ 0)) hc_cont hC₀
    hh_cont (le_max_right H₀ 0) (fun y ↦ (hH₀ y).trans (le_max_left H₀ 0)) hξ_meas hξ_cont).1

end ZakaiFeynmanKac

/-- **Zero-state consistency of `IsZakaiSPDESolution` and `zakaiFeynmanKac`**: for `u₀ = 0`,
`u = 0` solves `IsZakaiSPDESolution` and coincides with `zakaiFeynmanKac P₀ hY c 0 h ξ`. -/
theorem isZakaiSPDESolution_zero {d : ℕ} {Ω₀ Ω : Type*} [MeasurableSpace Ω₀]
    {mΩ : MeasurableSpace Ω} (P₀ : Measure Ω₀) (ℱY : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (P₁ : Measure Ω) (hY₁ : IsFilteredPreBrownianReal ℱY Y P₁)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (c h : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) :
    IsZakaiSPDESolution ℱY Y P₁ hY₁ b σ 0 h 0 ∧
      ∀ (T : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω),
        zakaiFeynmanKac P₀ hY₁.toIsPreBrownianReal c 0 h ξ T x ω = 0 := by
  have := hY₁.isGaussianProcess.isProbabilityMeasure
  refine ⟨⟨fun _ _ _ ↦ ⟨stronglyMeasurable_zero, MemLp.zero⟩, ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩,
    fun _ _ _ ↦ by simp only [Pi.zero_apply, sub_zero, eLpNorm_zero]; exact tendsto_const_nhds,
    fun φ _ _ ↦ ?_⟩, zakaiFeynmanKac_zero_init P₀ hY₁.toIsPreBrownianReal c h ξ⟩
  have hint_eq : (fun (s : ℝ≥0) (ω : Ω) ↦
      if s ≤ 1 then ∫ x, h x * (0 : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ) s x ω * φ x else 0) =
      (0 : ℝ≥0 → Ω → ℝ) := by ext; simp
  rw [hint_eq]
  refine ⟨(TauCeti.brownianIntegrable_const_iff (ξ := 0)).mpr
    ⟨stronglyMeasurable_zero, MemLp.zero⟩, fun t _ ↦ ?_⟩
  by_cases hc : ∀ᵐ ω ∂P₁, Continuous (fun s ↦ Y s ω)
  · exact (hY₁.itoIntegral_zero_indist hc).mono fun ω hω ↦ by simp [hω t]
  · exact .of_forall fun ω ↦ by simp [IsFilteredPreBrownianReal.itoIntegral_def, hc]

end ProbabilityTheory
