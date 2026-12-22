module

public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Decision.ShortfallStability

/-!
# Bounded Risk Localization and Dual Density Representation of Expected Shortfall

This module extends the Rockafellar–Uryasev variational formula, $L^1$ coherence calculus,
compact threshold localization, and Radon–Nikodym dual density representation of Expected
Shortfall ($\mathrm{CVaR}$) across the entire half-open confidence interval $\beta \in [0, 1)$
(unifying the expectation boundary $\beta = 0$ with interior tail levels $\beta \in (0, 1)$)
without atomless or continuity assumptions:

1. **Boundary $\beta = 0$ and $[0, 1)$ calculus**: establishes
   $\mathrm{ES}_0(X) = \mathbb{E}[X]$ (`ProbabilityTheory.rvExpectedShortfall_zero_eq_integral`),
   the expectation lower bound $\mathbb{E}[X] \le \mathrm{ES}_\beta(X)$, the Rockafellar–Uryasev
   upper bound $\mathrm{ES}_\beta(X) \le t + (1 - \beta)^{-1} \mathbb{E}[\max(X - t, 0)]$, and all
   four Artzner–Delbaen–Eber–Heath coherence axioms on $L^1(P)$ across $\beta \in [0, 1)$.
2. **Compact $[a, b]$ threshold localization for bounded losses**: for random variables satisfying
   $X \in [a, b]$ $P$-almost everywhere, proves $\mathrm{VaR}_\beta(X) \in [a, b]$ for
   $\beta \in (0, 1)$, uses `ProbabilityTheory.rvExpectedShortfall_mem_Icc_of_ae_mem_Icc` (from
   `PaperLib.Probability.Decision.ShortfallStability`) for $\mathrm{ES}_\beta(X) \in [a, b]$,
   and establishes compact minimization of the Rockafellar–Uryasev excess-loss objective over
   $t \in [a, b]$ (`ProbabilityTheory.isLeast_rockafellarUryasev_Icc_of_bounded`).
3. **Dual Radon–Nikodym density representation on $L^1(P)$**: for every $\beta \in [0, 1)$ and
   $X \in \mathcal{L}^1(P)$, proves $\mathbb{E}[X Z] \le \mathrm{ES}_\beta(X)$ for every
   measurable density $0 \le Z \le (1 - \beta)^{-1}$ a.e. with $\mathbb{E}[Z] = 1$, constructs an
   attaining measurable density $Z^*$ via fractional mass splitting on the quantile atom
   $\{X' = \mathrm{VaR}_\beta(X')\}$
   (`ProbabilityTheory.exists_dualDensity_integral_mul_eq_rvExpectedShortfall`), and derives the
   exact `IsGreatest` and `sSup` dual representations.
4. **Sharpness witnesses**: constructs two-point uniform witnesses showing that restricting the
   Rockafellar–Uryasev threshold interval to a proper subinterval of $[a, b]$ can create a strict
   minimization gap, and that $\{0, (1 - \beta)^{-1}\}$-valued binary densities without fractional
   quantile-atom splitting fail to exist on atomic probability spaces.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.rvExpectedShortfall_zero_eq_integral`,
  `ProbabilityTheory.integral_le_rvExpectedShortfall`,
  `ProbabilityTheory.rvExpectedShortfall_mono_ae_Ico`,
  `ProbabilityTheory.rvExpectedShortfall_le_rockafellarUryasev`,
  `ProbabilityTheory.isCoherentRiskMeasure_l1ExpectedShortfall_Ico`: boundary expectation identity,
  Rockafellar–Uryasev inequality, and $L^1$ coherence across $\beta \in [0, 1)$.
* `ProbabilityTheory.valueAtRisk_mem_Icc_of_ae_mem_Icc`,
  `ProbabilityTheory.rvValueAtRisk_mem_Icc_of_ae_mem_Icc`,
  `ProbabilityTheory.isLeast_rockafellarUryasev_Icc_of_bounded`,
  `ProbabilityTheory.rvExpectedShortfall_eq_sInf_rockafellarUryasev_Icc_of_bounded`: compact
  $[a, b]$ quantile and variational localization for bounded random losses.
* `ProbabilityTheory.integral_mul_le_rvExpectedShortfall`,
  `ProbabilityTheory.exists_dualDensity_integral_mul_eq_rvExpectedShortfall`,
  `ProbabilityTheory.isGreatest_dual_rvExpectedShortfall`,
  `ProbabilityTheory.rvExpectedShortfall_eq_sSup_dual`: dual density inequality, quantile-atom
  attainment, and supremum representation across $\beta \in [0, 1)$ on $\mathcal{L}^1(P)$.
* `ProbabilityTheory.exists_bounded_strict_gap_subinterval_rockafellarUryasev`,
  `ProbabilityTheory.not_exists_binary_dualDensity_uniformOn_bool`: sharpness witnesses for compact
  threshold localization and fractional atom splitting.

## References

* Raghav Bongole, Tobias J. Oechtering, Mikael Skoglund, *Instantiating Bayesian CVaR lower
  bounds in Interactive Decision Making Problems*, arXiv:2604.12519 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Boundary `β = 0` and `[0, 1)` calculus of Expected Shortfall -/

section HalfOpenCalculus

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›

private lemma integrable_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X P) : Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma integrable_excess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (t : ℝ) :
    Integrable (fun ω ↦ max (X ω - t) 0) P := by
  have hcall : Integrable (fun y : ℝ ↦ max (y - t) 0) (P.map X) :=
    callPayoff_def t ▸ integrable_callPayoff_of_integrable_id (integrable_id_map hX) t
  exact (integrable_map_measure
    (Continuous.aestronglyMeasurable (by fun_prop)) hX.aemeasurable).mp hcall

/-- At confidence level `0`, random-variable Expected Shortfall equals the expectation
`∫ ω, X ω ∂P`. -/
theorem rvExpectedShortfall_zero_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) :
    rvExpectedShortfall P 0 X = ∫ ω, X ω ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  rw [rvExpectedShortfall_apply, expectedShortfall_zero,
    integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]

/-- Expectation lower bound for Expected Shortfall across `β ∈ Set.Ico 0 1`:
`∫ ω, X ω ∂P ≤ rvExpectedShortfall P β X`. -/
theorem integral_le_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, X ω ∂P ≤ rvExpectedShortfall P β X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  rw [← integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
    rvExpectedShortfall_apply]
  exact integral_le_expectedShortfall (integrable_id_map hX) hβ

/-- Almost-everywhere monotonicity of Expected Shortfall on `L¹(P)` across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_mono_ae_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hXY : X ≤ᵐ[P] Y) :
    rvExpectedShortfall P β X ≤ rvExpectedShortfall P β Y := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable,
      rvExpectedShortfall_zero_eq_integral hY.aestronglyMeasurable]
    exact integral_mono_ae hX hY hXY
  · exact rvExpectedShortfall_mono_ae ⟨hβ_pos, hβ.2⟩ hX hY hXY

/-- **Rockafellar–Uryasev upper bound across `Set.Ico 0 1`**: for every `β ∈ Set.Ico 0 1`,
`X ∈ L¹(P)`, and threshold `t : ℝ`, `rvExpectedShortfall P β X` is bounded above by
`t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P`. -/
theorem rvExpectedShortfall_le_rockafellarUryasev {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) (t : ℝ) :
    rvExpectedShortfall P β X ≤ t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable, sub_zero, inv_one, one_mul]
    have hpt : ∀ ω, X ω ≤ t + max (X ω - t) 0 := fun ω ↦ by
      linarith [le_max_left (X ω - t) 0]
    have hadd_int : Integrable (fun ω ↦ t + max (X ω - t) 0) P :=
      (integrable_const t).add (integrable_excess hX t)
    have hint := integral_mono hX hadd_int hpt
    rw [integral_add (integrable_const t) (integrable_excess hX t), integral_const,
      probReal_univ, one_smul] at hint
    exact hint
  · let _ : IsProbabilityMeasure (P.map X) :=
      isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
    rw [rvExpectedShortfall_apply,
      ← integral_map hX.aemeasurable (f := fun x : ℝ ↦ max (x - t) 0)
        (Continuous.aestronglyMeasurable (by fun_prop)),
      ← rockafellarUryasevObj_apply]
    exact expectedShortfall_le_rockafellarUryasevObj (integrable_id_map hX) ⟨hβ_pos, hβ.2⟩ t

/-- Cash-translation equivariance of Expected Shortfall across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_add_const_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    rvExpectedShortfall P β (fun ω ↦ X ω + c) = rvExpectedShortfall P β X + c := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · have hXc : Integrable (fun ω ↦ X ω + c) P := hX.add (integrable_const c)
    rw [rvExpectedShortfall_zero_eq_integral hXc.aestronglyMeasurable,
      rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable,
      integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
  · exact rvExpectedShortfall_add_const ⟨hβ_pos, hβ.2⟩ hX c

/-- Expected Shortfall of `0` vanishes across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_zero_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    rvExpectedShortfall P β 0 = 0 := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral (integrable_zero Ω ℝ P).aestronglyMeasurable,
      Pi.zero_def, integral_zero]
  · exact rvExpectedShortfall_zero ⟨hβ_pos, hβ.2⟩

/-- Expected Shortfall of a constant `c` equals `c` across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_const_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) (c : ℝ) :
    rvExpectedShortfall P β (fun _ ↦ c) = c := by
  have h := rvExpectedShortfall_add_const_Ico (P := P) hβ (integrable_zero Ω ℝ P) c
  rw [rvExpectedShortfall_zero_Ico hβ, zero_add] at h
  simpa only [Pi.zero_apply, zero_add] using h

/-- Positive homogeneity of Expected Shortfall for `0 ≤ c` across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_const_smul_of_nonneg_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvExpectedShortfall P β (c • X) = c * rvExpectedShortfall P β X := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral (hX.smul c).aestronglyMeasurable,
      rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable, Pi.smul_def,
      integral_smul, smul_eq_mul]
  · exact rvExpectedShortfall_const_smul_of_nonneg ⟨hβ_pos, hβ.2⟩ hX hc

/-- Pointwise multiplication form of positive homogeneity across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_const_mul_of_nonneg_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} (hc : 0 ≤ c) :
    rvExpectedShortfall P β (fun ω ↦ c * X ω) = c * rvExpectedShortfall P β X :=
  rvExpectedShortfall_const_smul_of_nonneg_Ico hβ hX hc

/-- Subadditivity of Expected Shortfall on `L¹(P)` across `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_add_le_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    rvExpectedShortfall P β (X + Y) ≤ rvExpectedShortfall P β X + rvExpectedShortfall P β Y := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · rw [rvExpectedShortfall_zero_eq_integral (hX.add hY).aestronglyMeasurable,
      rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable,
      rvExpectedShortfall_zero_eq_integral hY.aestronglyMeasurable, Pi.add_def,
      integral_add hX hY]
  · exact rvExpectedShortfall_add_le ⟨hβ_pos, hβ.2⟩ hX hY

/-- Bundled coherence of `l1ExpectedShortfall P β` on `Lp ℝ 1 P` across `β ∈ Set.Ico 0 1`. -/
theorem isCoherentRiskMeasure_l1ExpectedShortfall_Ico {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1ExpectedShortfall P β) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply]
    exact rvExpectedShortfall_mono_ae_Ico hβ (L1.integrable_coeFn f)
      (L1.integrable_coeFn g) ((Lp.coeFn_le f g).mpr hfg)
  · have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)]
        with ω hadd hsmul hconst
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
        smul_eq_mul, mul_one]
    rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply, rvExpectedShortfall_congr_ae hae,
      rvExpectedShortfall_add_const_Ico hβ (L1.integrable_coeFn f) c]
  · rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply,
      rvExpectedShortfall_congr_ae (Lp.coeFn_smul c f),
      rvExpectedShortfall_const_smul_of_nonneg_Ico hβ (L1.integrable_coeFn f) hc]
  · rw [l1ExpectedShortfall_apply, l1ExpectedShortfall_apply, l1ExpectedShortfall_apply,
      rvExpectedShortfall_congr_ae (Lp.coeFn_add f g)]
    exact rvExpectedShortfall_add_le_Ico hβ (L1.integrable_coeFn f) (L1.integrable_coeFn g)

end HalfOpenCalculus

/-! ### Compact `[a, b]` quantile and Rockafellar–Uryasev localization for bounded losses -/

section BoundedLocalization

private lemma integrable_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a b : ℝ} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) : Integrable X P := by
  refine Integrable.of_bound hX.aestronglyMeasurable (max |a| |b|) (hbdd.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hω.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hω.2]⟩

/-- **Compact localization of Value-at-Risk**: if `X` takes values in `Set.Icc a b` `P`-almost
everywhere and `β ∈ Set.Ioo 0 1`, then `valueAtRisk (P.map X) β ∈ Set.Icc a b`. -/
theorem valueAtRisk_mem_Icc_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β a b : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    valueAtRisk (P.map X) β ∈ Set.Icc a b := by
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX
  rw [valueAtRisk_apply]
  exact ordConnected_Icc.quantile_mem ((ae_map_iff hX measurableSet_Icc).mpr hbdd) hβ.1 hβ.2

/-- Random-variable form of `valueAtRisk_mem_Icc_of_ae_mem_Icc`: for `β ∈ Set.Ioo 0 1` and `X`
valued `P`-almost everywhere in `Set.Icc a b`, `rvValueAtRisk P β X ∈ Set.Icc a b`. -/
theorem rvValueAtRisk_mem_Icc_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β a b : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    rvValueAtRisk P β X ∈ Set.Icc a b := by
  rw [rvValueAtRisk_apply]
  exact valueAtRisk_mem_Icc_of_ae_mem_Icc hβ hX hbdd

/-- **Compact Rockafellar–Uryasev localization (`IsLeast` form)**: for `β ∈ Set.Ico 0 1`, `a ≤ b`,
and `X` valued `P`-almost everywhere in `Set.Icc a b`, Expected Shortfall
`rvExpectedShortfall P β X` is the least value of the Rockafellar–Uryasev objective over the
compact threshold interval `Set.Icc a b`. -/
theorem isLeast_rockafellarUryasev_Icc_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β a b : ℝ} (hβ : β ∈ Set.Ico 0 1)
    (hab : a ≤ b) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    IsLeast ((fun t ↦ t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P) '' Set.Icc a b)
      (rvExpectedShortfall P β X) := by
  have hX_int : Integrable X P := integrable_of_ae_mem_Icc hX hbdd
  refine ⟨?_, ?_⟩
  · rcases hβ.1.eq_or_lt with rfl | hβ_pos
    · refine ⟨a, left_mem_Icc.mpr hab, ?_⟩
      dsimp only
      have hmax : (fun ω ↦ max (X ω - a) 0) =ᵐ[P] fun ω ↦ X ω - a :=
        hbdd.mono fun ω hω ↦ max_eq_left (sub_nonneg.mpr hω.1)
      rw [sub_zero, inv_one, one_mul, integral_congr_ae hmax,
        integral_sub hX_int (integrable_const a), integral_const, probReal_univ, one_smul,
        add_sub_cancel, rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable]
    · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
      let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX
      refine ⟨valueAtRisk (P.map X) β, valueAtRisk_mem_Icc_of_ae_mem_Icc hβ_oo hX hbdd, ?_⟩
      dsimp only
      rw [← integral_map hX (f := fun x : ℝ ↦ max (x - valueAtRisk (P.map X) β) 0)
          (Continuous.aestronglyMeasurable (by fun_prop)),
        ← rockafellarUryasevObj_apply,
        rockafellarUryasevObj_valueAtRisk (integrable_id_map hX_int) hβ_oo,
        rvExpectedShortfall_apply]
  · rintro _ ⟨t, _, rfl⟩
    exact rvExpectedShortfall_le_rockafellarUryasev hβ hX_int t

/-- **Compact Rockafellar–Uryasev localization (`sInf` form)** on `Set.Icc a b` for `P`-almost
everywhere `[a, b]`-bounded random variables and `β ∈ Set.Ico 0 1`. -/
theorem rvExpectedShortfall_eq_sInf_rockafellarUryasev_Icc_of_bounded {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β a b : ℝ}
    (hβ : β ∈ Set.Ico 0 1) (hab : a ≤ b) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    rvExpectedShortfall P β X =
      sInf ((fun t ↦ t + (1 - β)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P) '' Set.Icc a b) :=
  (isLeast_rockafellarUryasev_Icc_of_bounded hβ hab hX hbdd).csInf_eq.symm

end BoundedLocalization

/-! ### Dual Radon–Nikodym density representation of Expected Shortfall on `L¹(P)` -/

section DualRepresentation

/-- **Dual density upper bound for Expected Shortfall**: for `β ∈ Set.Ico 0 1`, `X ∈ L¹(P)`, and
any `P`-almost-everywhere strongly measurable density `Z : Ω → ℝ` satisfying `0 ≤ Z ≤ (1 - β)⁻¹`
`P`-almost everywhere and `∫ ω, Z ω ∂P = 1`, one has
`∫ ω, X ω * Z ω ∂P ≤ rvExpectedShortfall P β X`. -/
theorem integral_mul_le_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X Z : Ω → ℝ} (hX : Integrable X P) (hZ_meas : AEStronglyMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (hZ1 : ∀ᵐ ω ∂P, Z ω ≤ (1 - β)⁻¹)
    (hZint : ∫ ω, Z ω ∂P = 1) :
    ∫ ω, X ω * Z ω ∂P ≤ rvExpectedShortfall P β X := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hZ_norm : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ (1 - β)⁻¹ := by
    filter_upwards [hZ0, hZ1] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas (1 - β)⁻¹ hZ_norm
  have hXZ_int : Integrable (fun ω ↦ X ω * Z ω) P :=
    Integrable.mono' (hX.norm.mul_const (1 - β)⁻¹) (hX.aestronglyMeasurable.mul hZ_meas)
      (hZ_norm.mono fun ω hω ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hω (norm_nonneg (X ω)))
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · have hsub_nn : 0 ≤ᵐ[P] fun ω ↦ 1 - Z ω :=
      hZ1.mono fun ω hω ↦ by
        rw [sub_zero, inv_one] at hω
        exact sub_nonneg.mpr hω
    have hsub_int : Integrable (fun ω ↦ 1 - Z ω) P := (integrable_const 1).sub hZ_int
    have hsub_zero : ∫ ω, (1 - Z ω) ∂P = 0 := by
      rw [integral_sub (integrable_const 1) hZ_int, integral_const, probReal_univ, one_smul,
        hZint, sub_self]
    have hZ_eq_one : Z =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg_ae hsub_nn hsub_int).mp hsub_zero).mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        linarith
    have hXZ_eq : (fun ω ↦ X ω * Z ω) =ᵐ[P] X :=
      hZ_eq_one.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω, mul_one]
    rw [integral_congr_ae hXZ_eq, rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable]
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    let _ : IsProbabilityMeasure (P.map X) :=
      isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
    set t : ℝ := valueAtRisk (P.map X) β
    have hpt : ∀ᵐ ω ∂P, X ω * Z ω ≤ t * Z ω + (1 - β)⁻¹ * max (X ω - t) 0 := by
      filter_upwards [hZ0, hZ1] with ω h0 h1
      rcases le_or_gt (X ω) t with hXt | hXt
      · have hle0 : (X ω - t) * Z ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hXt) h0
        have hnn : 0 ≤ (1 - β)⁻¹ * max (X ω - t) 0 :=
          mul_nonneg (inv_nonneg.mpr h1β.le) (le_max_right (X ω - t) 0)
        linarith
      · have hle1 : (X ω - t) * Z ω ≤ (1 - β)⁻¹ * (X ω - t) := by
          have h := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hXt).le
          linarith
        rw [max_eq_left (sub_pos.mpr hXt).le]
        linarith
    have hrhs_int : Integrable (fun ω ↦ t * Z ω + (1 - β)⁻¹ * max (X ω - t) 0) P :=
      (hZ_int.const_mul t).add ((integrable_excess hX t).const_mul (1 - β)⁻¹)
    have hint := integral_mono_ae hXZ_int hrhs_int hpt
    rw [integral_add (hZ_int.const_mul t) ((integrable_excess hX t).const_mul (1 - β)⁻¹),
      integral_const_mul, integral_const_mul, hZint, mul_one,
      ← integral_map hX.aemeasurable (f := fun x : ℝ ↦ max (x - t) 0)
        (Continuous.aestronglyMeasurable (by fun_prop)),
      ← rockafellarUryasevObj_apply,
      rockafellarUryasevObj_valueAtRisk (integrable_id_map hX) hβ_oo,
      ← rvExpectedShortfall_apply] at hint
    exact hint

/-- **Existence of an attaining dual Radon–Nikodym density**: for every `β ∈ Set.Ico 0 1` and
`X ∈ L¹(P)`, there exists a measurable density `Z : Ω → ℝ` satisfying `0 ≤ Z ω ≤ (1 - β)⁻¹`
everywhere, `∫ ω, Z ω ∂P = 1`, and `∫ ω, X ω * Z ω ∂P = rvExpectedShortfall P β X`. -/
theorem exists_dualDensity_integral_mul_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ (1 - β)⁻¹) ∧
      (∫ ω, Z ω ∂P = 1) ∧ ∫ ω, X ω * Z ω ∂P = rvExpectedShortfall P β X := by
  rcases hβ.1.eq_or_lt with rfl | hβ_pos
  · refine ⟨fun _ ↦ 1, measurable_const, fun _ ↦ by norm_num, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul]
    · simp only [mul_one]
      exact (rvExpectedShortfall_zero_eq_integral hX.aestronglyMeasurable).symm
  · have hβ_oo : β ∈ Set.Ioo 0 1 := ⟨hβ_pos, hβ.2⟩
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    set X' : Ω → ℝ := hX.aemeasurable.mk X
    have hX'_meas : Measurable X' := hX.aemeasurable.measurable_mk
    have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
    have hX'_int : Integrable X' P := hX.congr hXX'
    let _ : IsProbabilityMeasure (P.map X') :=
      isProbabilityMeasure_map_of_aemeasurable hX'_meas.aemeasurable
    set q : ℝ := valueAtRisk (P.map X') β
    have hq_eq : q = (P.map X').quantile β := valueAtRisk_apply (P.map X') β
    set A : Set Ω := {ω | X' ω < q}
    set B : Set Ω := {ω | X' ω = q}
    set C : Set Ω := {ω | q < X' ω}
    have hB_meas : MeasurableSet B := hX'_meas (measurableSet_singleton q)
    have hC_meas : MeasurableSet C := hX'_meas measurableSet_Ioi
    have hAB_eq : A ∪ B = {ω | X' ω ≤ q} := by ext ω; simp [A, B, le_iff_lt_or_eq]
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne h2
    have hpA_le : P.real A ≤ β := by
      rw [measureReal_def, show A = X' ⁻¹' Set.Iio q from rfl,
        ← Measure.map_apply hX'_meas measurableSet_Iio, hq_eq]
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio
        (Measure.quantile_le_upperQuantile (P.map X') hβ_oo.1 hβ_oo.2)))).trans
        (Measure.measureReal_Iio_upperQuantile_le (P.map X') hβ_oo.1)
    have hpAB_ge : β ≤ P.real A + P.real B := by
      rw [← measureReal_union hAB_disj hB_meas, measureReal_def,
        show A ∪ B = X' ⁻¹' Set.Iic q by rw [hAB_eq]; rfl,
        ← Measure.map_apply hX'_meas measurableSet_Iic,
        ← measureReal_def, ← cdf_eq_real, hq_eq]
      exact Measure.le_cdf_quantile (P.map X') hβ_oo.2
    have hpABC_sum : P.real A + P.real B + P.real C = 1 := by
      have hABC_eq : (A ∪ B) ∪ C = Set.univ := by
        ext ω
        simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases lt_trichotomy (X' ω) q with h | h | h <;> simp [h]
      have hABC_disj : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [hAB_eq] at h1
        change X' _ ≤ q at h1
        change q < X' _ at h2
        exact not_lt_of_ge h1 h2
      rw [← measureReal_union hAB_disj hB_meas, ← measureReal_union hABC_disj hC_meas,
        hABC_eq, probReal_univ]
    set θ : ℝ := if P.real B = 0 then 0 else (1 - β - P.real C) / P.real B
    have hθ_nn : 0 ≤ θ := by
      dsimp only [θ]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (by linarith) measureReal_nonneg
    have hθ_le : θ ≤ 1 := by
      dsimp only [θ]
      split_ifs with hBz
      · exact zero_le_one
      · rw [div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm hBz))]
        linarith
    have hθ_sum : θ * P.real B + P.real C = 1 - β := by
      dsimp only [θ]
      split_ifs with hBz
      · linarith
      · rw [div_mul_cancel₀ _ hBz]; ring
    set Z : Ω → ℝ := fun ω ↦ if X' ω < q then 0 else if X' ω = q then (1 - β)⁻¹ * θ else (1 - β)⁻¹
    have hZ_meas : Measurable Z :=
      Measurable.ite (hX'_meas measurableSet_Iio) measurable_const
        (Measurable.ite hB_meas measurable_const measurable_const)
    have hZ_bdd : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ (1 - β)⁻¹ := fun ω ↦ by
      dsimp only [Z]
      split_ifs
      · exact ⟨le_rfl, inv_nonneg.mpr h1β.le⟩
      · exact ⟨mul_nonneg (inv_nonneg.mpr h1β.le) hθ_nn,
          mul_le_of_le_one_right (inv_nonneg.mpr h1β.le) hθ_le⟩
      · exact ⟨inv_nonneg.mpr h1β.le, le_rfl⟩
    have hZ_ind : Z = B.indicator (fun _ ↦ (1 - β)⁻¹ * θ) + C.indicator (fun _ ↦ (1 - β)⁻¹) := by
      ext ω
      simp only [Z, Pi.add_apply, Set.indicator_apply]
      rcases lt_trichotomy (X' ω) q with h1 | h2 | h3
      · simp [h1, show ω ∉ B from h1.ne, show ω ∉ C from h1.asymm]
      · simp [h2, show ω ∈ B from h2, show ω ∉ C from fun h ↦ h.ne' h2]
      · simp [h3.not_gt, h3.ne', show ω ∉ B from h3.ne', show ω ∈ C from h3]
    have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable (1 - β)⁻¹
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_bdd ω).1]
        exact (hZ_bdd ω).2)
    have hZ_sum : ∫ ω, Z ω ∂P = 1 := by
      have hadd_ind :
          ∫ ω, (B.indicator (fun _ ↦ (1 - β)⁻¹ * θ) ω + C.indicator (fun _ ↦ (1 - β)⁻¹) ω) ∂P =
            P.real B * ((1 - β)⁻¹ * θ) + P.real C * (1 - β)⁻¹ := by
        rw [integral_add ((integrable_const ((1 - β)⁻¹ * θ)).indicator hB_meas)
            ((integrable_const (1 - β)⁻¹).indicator hC_meas),
          integral_indicator_const _ hB_meas, integral_indicator_const _ hC_meas,
          smul_eq_mul, smul_eq_mul]
      rw [hZ_ind]
      change ∫ ω, (B.indicator (fun _ ↦ (1 - β)⁻¹ * θ) ω +
        C.indicator (fun _ ↦ (1 - β)⁻¹) ω) ∂P = 1
      rw [hadd_ind, show P.real B * ((1 - β)⁻¹ * θ) + P.real C * (1 - β)⁻¹ =
        (1 - β)⁻¹ * (θ * P.real B + P.real C) by ring, hθ_sum, inv_mul_cancel₀ h1β.ne']
    refine ⟨Z, hZ_meas, hZ_bdd, hZ_sum, ?_⟩
    have hXZ_congr : (fun ω ↦ X ω * Z ω) =ᵐ[P] fun ω ↦ X' ω * Z ω :=
      hXX'.mono fun ω hω ↦ by dsimp only; rw [hω]
    have hpt_eq : ∀ ω, X' ω * Z ω = q * Z ω + (1 - β)⁻¹ * max (X' ω - q) 0 := fun ω ↦ by
      dsimp only [Z]
      rcases lt_trichotomy (X' ω) q with h1 | h2 | h3
      · simp [h1, max_eq_right (sub_nonpos.mpr h1.le)]
      · simp [h2]
      · simp only [h3.not_gt, ite_false, h3.ne', max_eq_left (sub_nonneg.mpr h3.le)]
        ring
    rw [integral_congr_ae hXZ_congr, integral_congr_ae (ae_of_all _ hpt_eq),
      integral_add (hZ_int.const_mul q) ((integrable_excess hX'_int q).const_mul (1 - β)⁻¹),
      integral_const_mul, integral_const_mul, hZ_sum, mul_one,
      ← integral_map hX'_meas.aemeasurable (f := fun x : ℝ ↦ max (x - q) 0)
        (Continuous.aestronglyMeasurable (by fun_prop)),
      ← rockafellarUryasevObj_apply,
      rockafellarUryasevObj_valueAtRisk (integrable_id_map hX'_int) hβ_oo,
      ← rvExpectedShortfall_apply, rvExpectedShortfall_congr_ae hXX']

/-- **Dual density representation of Expected Shortfall (`IsGreatest` form)** across
`β ∈ Set.Ico 0 1` and `X ∈ L¹(P)`. -/
theorem isGreatest_dual_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    IsGreatest {v : ℝ | ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ (1 - β)⁻¹) ∧
      (∫ ω, Z ω ∂P = 1) ∧ v = ∫ ω, X ω * Z ω ∂P} (rvExpectedShortfall P β X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, hZm, hZb, hZi, hZv⟩ := exists_dualDensity_integral_mul_eq_rvExpectedShortfall hβ hX
    exact ⟨Z, hZm, hZb, hZi, hZv.symm⟩
  · rintro _ ⟨Z, hZm, hZb, hZi, rfl⟩
    exact integral_mul_le_rvExpectedShortfall hβ hX hZm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (hZb ω).1) (ae_of_all _ fun ω ↦ (hZb ω).2) hZi

/-- **Dual density representation of Expected Shortfall (`sSup` form)** across
`β ∈ Set.Ico 0 1` and `X ∈ L¹(P)`. -/
theorem rvExpectedShortfall_eq_sSup_dual {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ico 0 1)
    {X : Ω → ℝ} (hX : Integrable X P) :
    rvExpectedShortfall P β X =
      sSup {v : ℝ | ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ (1 - β)⁻¹) ∧
        (∫ ω, Z ω ∂P = 1) ∧ v = ∫ ω, X ω * Z ω ∂P} :=
  (isGreatest_dual_rvExpectedShortfall hβ hX).csSup_eq.symm

end DualRepresentation

/-! ### Sharpness witnesses for threshold localization and fractional atom splitting -/

section SharpnessWitnesses

private lemma integral_uniformOn_bool (f : Bool → ℝ) :
    ∫ b, f b ∂(uniformOn (Set.univ : Set Bool)) = (f true + f false) / 2 := by
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : P.real {true} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton', Fintype.card_bool]
    · norm_num
    · exact measurableSet_singleton true
  have hf : P.real {false} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton', Fintype.card_bool]
    · norm_num
    · exact measurableSet_singleton false
  simp only [smul_eq_mul]
  change P.real {true} * f true + P.real {false} * f false = (f true + f false) / 2
  rw [ht, hf]
  ring

/-- **Strictness of shrinking the localization interval `[a, b]`**: on `Bool` equipped with the
uniform probability measure, the `[0, 1]`-valued loss `X b = if b then 1 else 0` satisfies
`rvExpectedShortfall P (1 / 4) X = 2 / 3`, whereas restricting the Rockafellar–Uryasev threshold
to the subinterval `Set.Icc (1 / 2) 1` forces every objective value to be at least `5 / 6 > 2 / 3`.
-/
theorem exists_bounded_strict_gap_subinterval_rockafellarUryasev :
    let P : Measure Bool := uniformOn (Set.univ : Set Bool)
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∀ b, X b ∈ Set.Icc (0 : ℝ) 1) ∧
    rvExpectedShortfall P (1 / 4) X = 2 / 3 ∧
    ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      5 / 6 ≤ t + (1 - 1 / 4)⁻¹ * ∫ b, max (X b - t) 0 ∂P := by
  dsimp only
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  have hX_meas : Measurable X := measurable_of_finite X
  have hX_int : Integrable X P := Integrable.of_finite
  have hvar : valueAtRisk (P.map X) (1 / 4) = 0 := by
    rw [valueAtRisk_apply,
      TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff X (by constructor <;> norm_num)]
    have hf1 : (Finset.univ.filter fun b : Bool ↦ X b < 0) = ∅ := by
      ext b; cases b <;> simp [X]
    have hf2 : (Finset.univ.filter fun b : Bool ↦ X b ≤ 0) = {false} := by
      ext b; cases b <;> simp [X]
    rw [hf1, hf2, Fintype.card_bool]
    norm_num
  have hes : rvExpectedShortfall P (1 / 4) X = 2 / 3 := by
    let _ : IsProbabilityMeasure (P.map X) :=
      isProbabilityMeasure_map_of_aemeasurable hX_meas.aemeasurable
    rw [rvExpectedShortfall_apply,
      ← rockafellarUryasevObj_valueAtRisk (integrable_id_map hX_int) (by constructor <;> norm_num),
      rockafellarUryasevObj_apply, hvar,
      integral_map hX_meas.aemeasurable (f := fun x : ℝ ↦ max (x - 0) 0)
        (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_uniformOn_bool]
    norm_num [X]
  refine ⟨fun b ↦ by cases b <;> norm_num [X], hes, fun t ht ↦ ?_⟩
  rw [integral_uniformOn_bool]
  have htrue : max (X true - t) 0 = 1 - t := max_eq_left (by simp [X]; linarith [ht.2])
  have hfalse : max (X false - t) 0 = 0 := max_eq_right (by simp [X]; linarith [ht.1])
  rw [htrue, hfalse]
  linarith [ht.1]

/-- **Necessity of fractional quantile-atom splitting in the dual representation**: on `Bool`
with the uniform probability measure `P` at confidence level `β = 3 / 4` (where
`(1 - β)⁻¹ = 4`), no `{0, 4}`-valued density `Z : Bool → ℝ` satisfies `∫ b, Z b ∂P = 1`, even
though `exists_dualDensity_integral_mul_eq_rvExpectedShortfall` constructs a `[0, 4]`-valued
density achieving unit integral via fractional weight `Z true = 2`. -/
theorem not_exists_binary_dualDensity_uniformOn_bool :
    ¬ ∃ Z : Bool → ℝ, (∀ b, Z b = 0 ∨ Z b = (1 - (3 / 4 : ℝ))⁻¹) ∧
      ∫ b, Z b ∂(uniformOn (Set.univ : Set Bool)) = 1 := by
  rintro ⟨Z, hZ, hint⟩
  rw [integral_uniformOn_bool] at hint
  rcases hZ true with ht | ht <;> rcases hZ false with hf | hf <;>
    (rw [ht, hf] at hint; norm_num at hint)

end SharpnessWitnesses

end ProbabilityTheory
