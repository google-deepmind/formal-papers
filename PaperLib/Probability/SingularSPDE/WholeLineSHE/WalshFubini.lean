module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

/-!
# Bochner–Walsh Stochastic Fubini and Mild-Integrand $L^2$-Continuity

Under standard Lean axioms, stochastic Fubini theorem commuting Bochner integration over any
$\sigma$-finite
parameter space with `IsLineWalshIntegralFor`, together with $L^2$-continuity and exponential-weight
bounds for the whole-line and narrow-wedge mild Duhamel integrands in the spatial variable.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Pointwise Evaluation of Bochner Integrals in $L^2$ and Walsh Stochastic Fubini -/

section WalshFubini

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Pointwise a.e. evaluation of a Bochner integral in `Lp ℝ 2 ρ`: if $F : \alpha \times \beta \to
\mathbb{R}$ is jointly `AEStronglyMeasurable`, each slice $F(a, \cdot) \in L^2(\rho)$, and
$a \mapsto F(a, \cdot) \in L^2(\rho)$ is Bochner integrable on $(\alpha, \sigma)$, then the
Bochner integral in $L^2(\rho)$ agrees $\rho$-a.e. with $b \mapsto \int F(a, b)\,d\sigma(a)$. -/
theorem lp_integral_coeFn_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {σ : Measure α} {ρ : Measure β} [SigmaFinite σ] [SigmaFinite ρ]
    {F : α → β → ℝ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (σ.prod ρ))
    (hF_lp : ∀ a, MemLp (F a) 2 ρ)
    (hφ_int : Integrable (fun a ↦ (hF_lp a).toLp (F a)) σ) :
    ((∫ a, (hF_lp a).toLp (F a) ∂σ : Lp ℝ 2 ρ) : β → ℝ) =ᵐ[ρ] fun b ↦ ∫ a, F a b ∂σ := by
  let φ : α → Lp ℝ 2 ρ := fun a ↦ (hF_lp a).toLp (F a)
  have hmem_int : ∀ (u : Lp ℝ 2 ρ) (s : Set β), MeasurableSet s → ρ s < ∞ →
      IntegrableOn (u : β → ℝ) s ρ := fun u s hs hρs ↦ by
    have h1 : MemLp (s.indicator fun _ : β ↦ (1 : ℝ)) 2 ρ :=
      memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hρs.ne)
    have hmul : Integrable (fun b ↦ s.indicator (fun _ : β ↦ (1 : ℝ)) b * u b) ρ :=
      h1.integrable_mul (Lp.memLp u)
    refine (integrable_indicator_iff hs).mp (hmul.congr (.of_forall fun b ↦ ?_))
    dsimp only
    by_cases hb : b ∈ s <;> simp [hb]
  have hprod_int : ∀ (s : Set β), MeasurableSet s → ρ s < ∞ →
      Integrable (Function.uncurry F) (σ.prod (ρ.restrict s)) := fun s hs hρs ↦ by
    let e_s : Lp ℝ 2 ρ :=
      (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr hρs.ne)).toLp _
    have hFm_s : AEStronglyMeasurable (Function.uncurry F) (σ.prod (ρ.restrict s)) :=
      hF_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    refine ⟨hFm_s, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hFm_s.aemeasurable.eNorm]
    have hslice : ∀ a : α, ∫⁻ b in s, ‖F a b‖ₑ ∂ρ ≤ ENNReal.ofReal ‖e_s‖ * ‖φ a‖ₑ := fun a ↦ by
      have habs_int : IntegrableOn (fun b ↦ |F a b|) s ρ := by
        have h1 := hmem_int ((hF_lp a).norm.toLp (fun b ↦ ‖F a b‖)) s hs hρs
        refine h1.congr_fun_ae ?_
        filter_upwards [ae_restrict_of_ae (hF_lp a).norm.coeFn_toLp] with b hb
        rw [hb, Real.norm_eq_abs]
      have hnorm_eq : ‖(hF_lp a).norm.toLp (fun b ↦ ‖F a b‖)‖ = ‖φ a‖ := by
        rw [Lp.norm_toLp _ (hF_lp a).norm, Lp.norm_toLp _ (hF_lp a), eLpNorm_norm]
        exact (hF_lp a).aestronglyMeasurable
      have hcs : ∫ b in s, |F a b| ∂ρ ≤ ‖e_s‖ * ‖φ a‖ := by
        rw [← hnorm_eq]
        have hinner : ∫ b in s, |F a b| ∂ρ =
            ⟪e_s, (hF_lp a).norm.toLp (fun b ↦ ‖F a b‖)⟫_ℝ := by
          rw [L2.inner_def]
          rw [← integral_indicator hs]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
            (Or.inr hρs.ne)).coeFn_toLp, (hF_lp a).norm.coeFn_toLp] with b h1 h2
          rw [Real.inner_apply, h1, h2, Real.norm_eq_abs]
          by_cases hb : b ∈ s <;> simp [hb]
        rw [hinner]
        exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have heq_l : ∫⁻ b in s, ‖F a b‖ₑ ∂ρ = ENNReal.ofReal (∫ b in s, |F a b| ∂ρ) := by
        rw [ofReal_integral_eq_lintegral_ofReal habs_int (.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun b ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
      rw [heq_l]
      refine (ENNReal.ofReal_le_ofReal hcs).trans_eq ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      exact ofReal_norm (φ a)
    calc ∫⁻ a, ∫⁻ b in s, ‖F a b‖ₑ ∂ρ ∂σ
        ≤ ∫⁻ a, ENNReal.ofReal ‖e_s‖ * ‖φ a‖ₑ ∂σ := lintegral_mono hslice
      _ = ENNReal.ofReal ‖e_s‖ * ∫⁻ a, ‖φ a‖ₑ ∂σ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ_int.2
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hρs ↦ hmem_int (∫ a, φ a ∂σ) s hs hρs)
    (fun s hs hρs ↦ (hprod_int s hs hρs).integral_prod_right)
    (fun s hs hρs ↦ ?_)
  let e_s : Lp ℝ 2 ρ :=
    (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (Or.inr hρs.ne)).toLp _
  let L_s : Lp ℝ 2 ρ →L[ℝ] ℝ := innerSL ℝ e_s
  have hLs_apply : ∀ u : Lp ℝ 2 ρ, L_s u = ∫ b in s, u b ∂ρ := fun u ↦ by
    change ⟪e_s, u⟫_ℝ = ∫ b in s, u b ∂ρ
    rw [L2.inner_def, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ)
      (Or.inr hρs.ne)).coeFn_toLp] with b hb
    rw [Real.inner_apply, hb]
    by_cases hb' : b ∈ s <;> simp [hb']
  rw [← hLs_apply (∫ a, φ a ∂σ), ← L_s.integral_comp_comm hφ_int]
  have hcongr : (fun a ↦ L_s (φ a)) = fun a ↦ ∫ b in s, F a b ∂ρ := funext fun a ↦ by
    rw [hLs_apply (φ a)]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [(hF_lp a).coeFn_toLp] with b hb _; exact hb
  rw [hcongr]
  exact integral_integral_swap (hprod_int s hs hρs)

/-- **Bochner–Walsh Stochastic Fubini Theorem**: if $H : \alpha \to (\mathbb{R} \times \mathbb{R})
\to \Omega \to \mathbb{R}$ is a family of predictable Walsh integrands whose $L^2(\nu \otimes \mu)$
classes are Bochner integrable over $(\alpha, \sigma)$, and $G : \alpha \to \Omega \to \mathbb{R}$
is a jointly `AEStronglyMeasurable` representative with $G(a) =^{\mathrm{a.e.}} J(H(a))$ for each
$a$, then $(z, \omega) \mapsto \int H(a, z, \omega)\,d\sigma(a)$ is predictable and
$\int G(a, \cdot)\,d\sigma(a) =^{\mathrm{a.e.}} J(\int H(a)\,d\sigma(a))$. -/
theorem walsh_fubini_ae {α : Type*} [MeasurableSpace α] {σ : Measure α} [SigmaFinite σ]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : α → ℝ × ℝ → Ω → ℝ} {G : α → Ω → ℝ}
    (hH_pred : ∀ a, IsLinePredictableWalshIntegrand μ ℱ T (H a))
    (hH_meas : AEStronglyMeasurable (fun p : α × ((ℝ × ℝ) × Ω) ↦ H p.1 p.2.1 p.2.2)
      (σ.prod (posHalfLineSpaceTimeMeasure.prod μ)))
    (hG_meas : AEStronglyMeasurable (Function.uncurry G) (σ.prod μ))
    (hG_eq : ∀ a, G a =ᵐ[μ] J (H a))
    (hφ_int : Integrable (fun a ↦
      (⟨(hH_pred a).memLp.toLp (Function.uncurry (H a)), (hH_pred a).choose_spec⟩ :
        lineWalshPredictableSubspace μ ℱ T)) σ) :
    IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ∫ a, H a z om ∂σ) ∧
      (fun om ↦ ∫ a, G a om ∂σ) =ᵐ[μ] J (fun z om ↦ ∫ a, H a z om ∂σ) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let P := lineWalshPredictableSubspace μ ℱ T
  let φ : α → P := fun a ↦
    ⟨(hH_pred a).memLp.toLp (Function.uncurry (H a)), (hH_pred a).choose_spec⟩
  let u : P := ∫ a, φ a ∂σ
  have hsub_int : Integrable (fun a ↦ (hH_pred a).memLp.toLp (Function.uncurry (H a))) σ :=
    P.subtypeₗᵢ.toContinuousLinearMap.integrable_comp hφ_int
  have hu_eq : (u : Lp ℝ 2 (ν.prod μ)) =
      ∫ a, (hH_pred a).memLp.toLp (Function.uncurry (H a)) ∂σ :=
    (P.subtypeₗᵢ.integral_comp_comm φ).symm
  have hu_ae : ((u : Lp ℝ 2 (ν.prod μ)) : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod μ]
      Function.uncurry (fun z om ↦ ∫ a, H a z om ∂σ) := by
    rw [hu_eq]
    exact lp_integral_coeFn_ae (F := fun (a : α) (p : (ℝ × ℝ) × Ω) ↦ H a p.1 p.2) hH_meas
      (fun a ↦ (hH_pred a).memLp) hsub_int
  have hint_lp : MemLp (Function.uncurry fun z om ↦ ∫ a, H a z om ∂σ) 2 (ν.prod μ) :=
    (Lp.memLp (u : Lp ℝ 2 (ν.prod μ))).ae_eq hu_ae
  have hint_toLp : hint_lp.toLp (Function.uncurry fun z om ↦ ∫ a, H a z om ∂σ) = u.val := by
    refine Lp.ext ?_
    filter_upwards [hint_lp.coeFn_toLp, hu_ae] with p h1 h2
    exact h1.trans h2.symm
  have hint_pred : IsLinePredictableWalshIntegrand μ ℱ T (fun z om ↦ ∫ a, H a z om ∂σ) :=
    ⟨hint_lp, by rw [hint_toLp]; exact u.property⟩
  refine ⟨hint_pred, ?_⟩
  have hG_lp : ∀ a, MemLp (G a) 2 μ := fun a ↦ (hJ.isometry _ (hH_pred a)).1.ae_eq (hG_eq a).symm
  have hG_toLp : ∀ a, (hG_lp a).toLp (G a) = hJ.toLpIsometry (φ a) := fun a ↦ by
    refine Lp.ext ?_
    filter_upwards [(hG_lp a).coeFn_toLp, hG_eq a,
      hJ.toLpIsometry_coeFn_ae (hH_pred a).memLp (hH_pred a).choose_spec] with om h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hG_int : Integrable (fun a ↦ (hG_lp a).toLp (G a)) σ := by
    simp_rw [hG_toLp]
    exact hJ.toLpIsometry.toContinuousLinearMap.integrable_comp hφ_int
  have hLHS : ((∫ a, (hG_lp a).toLp (G a) ∂σ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      fun om ↦ ∫ a, G a om ∂σ := lp_integral_coeFn_ae hG_meas hG_lp hG_int
  have hcomm : (∫ a, (hG_lp a).toLp (G a) ∂σ : Lp ℝ 2 μ) = hJ.toLpIsometry u := by
    simp_rw [hG_toLp]; exact hJ.integral_comp_comm φ
  have hRHS : ((hJ.toLpIsometry u : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] J (fun z om ↦ ∫ a, H a z om ∂σ) := by
    have hu_eq' : u = ⟨hint_lp.toLp (Function.uncurry fun z om ↦ ∫ a, H a z om ∂σ),
        hint_pred.choose_spec⟩ := Subtype.ext hint_toLp.symm
    rw [hu_eq']
    exact hJ.toLpIsometry_coeFn_ae hint_lp hint_pred.choose_spec
  rw [hcomm] at hLHS
  exact hLHS.symm.trans hRHS

end WalshFubini

/-! ### 2. $L^2$-Continuity and Bounds for Whole-Line and Narrow-Wedge Mild Integrands -/

section MildIntegrandContinuity

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Joint measurability of `((s, y), om) ↦ Z om s y` for measurable $C([0, T], C(\mathbb{R}))$
processes. -/
lemma measurable_eval_Icc_path {T : ℝ} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) :
    Measurable (fun p : (Icc (0 : ℝ) T × ℝ) × Ω ↦ Z p.2 p.1.1 p.1.2) := by
  have hev1 : Continuous (fun q : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) × Icc (0 : ℝ) T ↦ q.1 q.2) :=
    continuous_eval
  have hev2 : Continuous (fun q : C(ℝ, ℝ) × ℝ ↦ q.1 q.2) := continuous_eval
  have h1 : Measurable (fun p : (Icc (0 : ℝ) T × ℝ) × Ω ↦ Z p.2 p.1.1) :=
    hev1.measurable.comp ((hZ.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  exact hev2.measurable.comp (h1.prodMk (measurable_snd.comp measurable_fst))

/-- Joint measurability of `((s, y), om) ↦ Z om s y` for measurable $C((0, T], C(\mathbb{R}))$
processes. -/
lemma measurable_eval_Ioc_path {T : ℝ} {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) :
    Measurable (fun p : (Ioc (0 : ℝ) T × ℝ) × Ω ↦ Z p.2 p.1.1 p.1.2) := by
  have hev1 : Continuous (fun q : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ioc (0 : ℝ) T ↦ q.1 q.2) :=
    continuous_eval
  have hev2 : Continuous (fun q : C(ℝ, ℝ) × ℝ ↦ q.1 q.2) := continuous_eval
  have h1 : Measurable (fun p : (Ioc (0 : ℝ) T × ℝ) × Ω ↦ Z p.2 p.1.1) :=
    hev1.measurable.comp ((hZ.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))
  exact hev2.measurable.comp (h1.prodMk (measurable_snd.comp measurable_fst))

/-- Joint measurability of `Function.uncurry (lineSheMildIntegrand α lam Z t x)`. -/
lemma measurable_lineSheMildIntegrand {T : ℝ} (α lam : ℝ)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z) (t : Icc (0 : ℝ) T) (x : ℝ) :
    Measurable (Function.uncurry (lineSheMildIntegrand α lam Z t x)) := by
  have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | 0 < p.1.1 ∧ p.1.1 ≤ t.val} :=
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
  let clampT : ℝ → Icc (0 : ℝ) T := fun s ↦
    ⟨max 0 (min T s), le_max_left _ _, max_le (t.property.1.trans t.property.2) (min_le_left _ _)⟩
  have hclamp : Measurable clampT := by fun_prop
  have hbody : Measurable (fun p : (ℝ × ℝ) × Ω ↦
      lam * lineHeatKernel α (t.val - p.1.1) (x - p.1.2) * Z p.2 (clampT p.1.1) p.1.2) := by
    have hK : Measurable (fun p : (ℝ × ℝ) × Ω ↦ lineHeatKernel α (t.val - p.1.1) (x - p.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have hZm : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (clampT p.1.1) p.1.2) :=
      (measurable_eval_Icc_path hZ).comp
        (((hclamp.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact (measurable_const.mul hK).mul hZm
  have heq : Function.uncurry (lineSheMildIntegrand α lam Z t x) =
      fun p ↦ if 0 < p.1.1 ∧ p.1.1 ≤ t.val then
        lam * lineHeatKernel α (t.val - p.1.1) (x - p.1.2) * Z p.2 (clampT p.1.1) p.1.2 else 0 := by
    ext p; dsimp only [Function.uncurry]; rw [lineSheMildIntegrand_def]
    by_cases h : 0 < p.1.1 ∧ p.1.1 ≤ t.val
    · rw [dite_eq_left h, ite_eq_left h]
      have hcl : clampT p.1.1 = ⟨p.1.1, ⟨h.1.le, h.2.trans t.property.2⟩⟩ := by
        ext; dsimp only [clampT]; rw [min_eq_right (h.2.trans t.property.2), max_eq_right h.1.le]
      rw [hcl]
    · rw [dite_eq_right h, ite_eq_right h]
  rw [heq]; exact hbody.ite hset measurable_const

/-- $L^2(\nu \otimes \mu)$ membership and explicit exponential-weight norm bound for
`lineSheMildIntegrand` under `HasExpGrowthBound`. -/
theorem memLp_lineSheMildIntegrand {μ : Measure Ω} [IsProbabilityMeasure μ] {T α lam : ℝ}
    (hα : 0 < α) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hbd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (a * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    MemLp (Function.uncurry (lineSheMildIntegrand α lam Z t x)) 2
        (posHalfLineSpaceTimeMeasure.prod μ) ∧
      ∫ p, (lineSheMildIntegrand α lam Z t x p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) ≤
        (lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) * (2 * √t.val) / √(Real.pi * α)) *
          Real.exp (a * |x|) := by
  let ν := posHalfLineSpaceTimeMeasure
  let H := lineSheMildIntegrand α lam Z t x
  have hHm : Measurable (Function.uncurry H) := measurable_lineSheMildIntegrand α lam hZ t x
  have hB_nn : 0 ≤
      (lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) * (2 * √t.val) / √(Real.pi * α)) *
      Real.exp (a * |x|) := by positivity
  have hlint : ∫⁻ p, ENNReal.ofReal ((H p.1 p.2) ^ 2) ∂(ν.prod μ) ≤
      ENNReal.ofReal ((lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) * (2 * √t.val) /
        √(Real.pi * α)) * Real.exp (a * |x|)) := by
    have hHsq_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((H p.1 p.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hHm.pow_const 2)
    rw [lintegral_prod _ hHsq_m.aemeasurable]
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
    have hinner_m : Measurable (fun z : ℝ × ℝ ↦ ∫⁻ om, ENNReal.ofReal ((H z om) ^ 2) ∂μ) :=
      hHsq_m.lintegral_prod_right'
    rw [lintegral_prod _ hinner_m.aemeasurable]
    have hset : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ =
        ∫⁻ s in Ioo (0 : ℝ) t.val, ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr_ae ?_
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t.val := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hs_ne
      by_cases hs : s ∈ Ioo (0 : ℝ) t.val
      · rw [indicator_of_mem (Ioo_subset_Ioi_self hs), indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        by_cases hpos : 0 < s
        · rw [indicator_of_mem hpos]
          have hnot : ¬ (0 < s ∧ s ≤ t.val) := fun h ↦ hs ⟨h.1, lt_of_le_of_ne h.2 hs_ne⟩
          have h0 : ∀ y om, H (s, y) om = 0 := fun y om ↦ by
            dsimp only [H]; rw [lineSheMildIntegrand_def, dite_eq_right hnot]
          simp [h0]
        · rw [indicator_of_notMem hpos]
    rw [hset]
    have hstep_s : ∀ s ∈ Ioo (0 : ℝ) t.val,
        (∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ) ≤
          ENNReal.ofReal ((lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) *
            Real.exp (a * |x|) * (√(t.val - s))⁻¹) := fun s hs ↦ by
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hstep_y : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H (s, y) om) ^ 2) ∂μ ≤
          ENNReal.ofReal ((lam ^ 2 * C) *
            (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|))) := fun y ↦ by
        have hcongr_om : (fun om ↦ (H (s, y) om) ^ 2) =
            fun om ↦ (lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2) *
              (Z om ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ y) ^ 2 := by
          ext om; dsimp only [H]; rw [lineSheMildIntegrand_def, dite_eq_left ⟨hs.1, hs.2.le⟩]; ring
        have hint : Integrable (fun om ↦ (H (s, y) om) ^ 2) μ := by
          rw [hcongr_om]
          exact (hbd ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ y).1.integrable_sq.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
          hcongr_om, integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        calc lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 *
              ∫ om, (Z om ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ y) ^ 2 ∂μ
            ≤ lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 * (C * Real.exp (a * |y|)) :=
              mul_le_mul_of_nonneg_left (hbd _ y).2 (by positivity)
          _ = lam ^ 2 * C * (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)) := by
              ring
      refine (lintegral_mono hstep_y).trans ?_
      have hint_y := (integrable_lineHeatKernel_sq_mul_exp_abs hα hts a x).const_mul (lam ^ 2 * C)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun _ ↦ by positivity), MeasureTheory.integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts ha x
      have hexp : Real.exp (a ^ 2 * α * (t.val - s) / 4) ≤ Real.exp (a ^ 2 * α * t.val / 4) :=
        Real.exp_le_exp.mpr (by
          have hpos : 0 ≤ a ^ 2 * α := by positivity
          nlinarith [hs.1])
      calc lam ^ 2 * C * ∫ y : ℝ, lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (a * |y|)
          ≤ lam ^ 2 * C * ((Real.exp (a ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp (a * |x|)) := mul_le_mul_of_nonneg_left hk (by positivity)
        _ ≤ lam ^ 2 * C * ((Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp (a * |x|)) := by gcongr
        _ = (lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) *
              Real.exp (a * |x|) * (√(t.val - s))⁻¹ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
            field_simp
    refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ hstep_s s hs).trans ?_
    have hint_s : IntegrableOn (fun s : ℝ ↦
        (lam ^ 2 * C * Real.exp (a ^ 2 * α * t.val / 4) / √(Real.pi * α)) *
          Real.exp (a * |x|) * (√(t.val - s))⁻¹) (Ioo 0 t.val) :=
      (integrableOn_inv_sqrt_sub t.property.1).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity),
      MeasureTheory.integral_const_mul, integral_Ioo_inv_sqrt_sub t.property.1]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have hsq_int : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (H p.1 p.2) ^ 2) (ν.prod μ) := by
    refine ⟨(hHm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp (Function.uncurry H) 2 (ν.prod μ) :=
    (memLp_two_iff_integrable_sq hHm.aestronglyMeasurable).mpr hsq_int
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB_nn,
    ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact hlint

/-- **$L^2$-continuity in the spatial variable** of the whole-line mild Duhamel integrand
$x \mapsto \mathrm{lineSheMildIntegrand}\,\alpha\,\lambda\,Z\,t\,x$ as a map
$\mathbb{R} \to \mathcal{P}_T$. -/
theorem continuous_lineSheMildIntegrand_toLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    (hZ_ad : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      ∃ Y : Ω → ℝ, Measurable[ℱ s.val] Y ∧ (fun om ↦ Z om s y) =ᵐ[μ] Y)
    (hZ_growth : HasExpGrowthBound μ T Z) (t : Icc (0 : ℝ) T) :
    ∃ (hpred : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x)),
      Continuous (fun x : ℝ ↦
        (⟨(hpred x).memLp.toLp (Function.uncurry (lineSheMildIntegrand α lam Z t x)),
          (hpred x).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T)) := by
  rcases hZ_growth with ⟨C, hC, a, ha, hbd⟩
  have hpred : ∀ x : ℝ, IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) :=
    fun x ↦ isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ_ad
      (memLp_lineSheMildIntegrand hα hZ hC ha hbd t x).1
  refine ⟨hpred, ?_⟩
  let ν := posHalfLineSpaceTimeMeasure
  let φ : ℝ → lineWalshPredictableSubspace μ ℱ T := fun x ↦
    ⟨(hpred x).memLp.toLp (Function.uncurry (lineSheMildIntegrand α lam Z t x)),
      (hpred x).choose_spec⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let K_tail : ℝ := 4 * lam ^ 2 * C * Real.exp ((a + 1) ^ 2 * α * t.val / 4) * (2 * √t.val) /
      √(Real.pi * α) * Real.exp ((a + 1) * (|x| + 1))
  have hKt_nn : 0 ≤ K_tail := by positivity
  obtain ⟨M, hM_pos, hM_small⟩ : ∃ M : ℝ, 0 < M ∧ K_tail * Real.exp (-M) < ε ^ 2 / 2 := by
    have hlim : Tendsto (fun M : ℝ ↦ K_tail * Real.exp (-M)) atTop (𝓝 (K_tail * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [mul_zero] at hlim
    obtain ⟨M₀, hM₀⟩ := (Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity :
      0 < ε ^ 2 / 2))))
    exact ⟨max M₀ 1, by positivity, hM₀ (max M₀ 1) (le_max_left _ _)⟩
  let K_core : ℝ := lam ^ 2 * C * Real.exp (a * M) * (9 / (2 * α * √(2 * Real.pi)))
  have hKc_nn : 0 ≤ K_core := by positivity
  let δ : ℝ := min 1 (ε ^ 2 / (2 * (K_core + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  have hyx : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have hyx1 : |y - x| ≤ 1 := hyx.le.trans (min_le_left _ _)
  have hy_abs : |y| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub y x]
  have hdist_sq : dist (φ y) (φ x) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm]
    have hnorm_sq : ‖φ y - φ x‖ ^ 2 =
        ∫ p, (lineSheMildIntegrand α lam Z t y p.1 p.2 -
          lineSheMildIntegrand α lam Z t x p.1 p.2) ^ 2 ∂(ν.prod μ) := by
      change ‖((φ y).val - (φ x).val : Lp ℝ 2 (ν.prod μ))‖ ^ 2 = _
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (φ y).val (φ x).val, (hpred y).memLp.coeFn_toLp,
        (hpred x).memLp.coeFn_toLp] with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; rfl
    rw [hnorm_sq]
    have hdiff_lp : MemLp (Function.uncurry fun z om ↦
        lineSheMildIntegrand α lam Z t y z om - lineSheMildIntegrand α lam Z t x z om) 2
        (ν.prod μ) := (hpred y).memLp.sub (hpred x).memLp
    have hdiff_sq : Integrable (fun p : (ℝ × ℝ) × Ω ↦
        (lineSheMildIntegrand α lam Z t y p.1 p.2 -
          lineSheMildIntegrand α lam Z t x p.1 p.2) ^ 2) (ν.prod μ) := hdiff_lp.integrable_sq
    have hint_z : Integrable (fun z : ℝ × ℝ ↦
        ∫ om, (lineSheMildIntegrand α lam Z t y z om -
          lineSheMildIntegrand α lam Z t x z om) ^ 2 ∂μ)
        ((volume.restrict (Ioi 0)).prod volume) := hdiff_sq.integral_prod_left
    have hlhs_eq : (∫ p, (lineSheMildIntegrand α lam Z t y p.1 p.2 -
          lineSheMildIntegrand α lam Z t x p.1 p.2) ^ 2 ∂(ν.prod μ)) =
        ∫ s in Ioo 0 t.val, ∫ z : ℝ, ∫ om, (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ := by
      rw [integral_prod _ hdiff_sq]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z,
        ← Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
      by_cases hst : 0 < s ∧ s ≤ t.val
      · have hs_eq : s = t.val := le_antisymm hst.2 (not_lt.mp fun hlt ↦ hs ⟨hst.1, hlt⟩)
        have hsub : t.val - s = 0 := sub_eq_zero.mpr hs_eq.symm
        have h0 : ∀ z om, lineSheMildIntegrand α lam Z t y (s, z) om = 0 ∧
            lineSheMildIntegrand α lam Z t x (s, z) om = 0 := fun z om ↦ by
          rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def, dite_eq_left hst,
            dite_eq_left hst, hsub, lineHeatKernel_of_time_nonpos le_rfl]
          simp
        simp [h0]
      · have h0 : ∀ z om, lineSheMildIntegrand α lam Z t y (s, z) om = 0 ∧
            lineSheMildIntegrand α lam Z t x (s, z) om = 0 := fun z om ↦ by
          rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def, dite_eq_right hst,
            dite_eq_right hst]; exact ⟨rfl, rfl⟩
        simp [h0]
    rw [hlhs_eq]
    -- Pointwise bound inside s ∈ (0, t.1): core |z| ≤ M + tail |z| > M
    let fCore : ℝ → ℝ → ℝ := fun s z ↦
      lam ^ 2 * C * Real.exp (a * M) *
        (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2
    let fTail : ℝ → ℝ → ℝ := fun s z ↦
      2 * lam ^ 2 * C * Real.exp (-M) *
        (lineHeatKernel α (t.val - s) (y - z) ^ 2 + lineHeatKernel α (t.val - s) (x - z) ^ 2) *
        Real.exp ((a + 1) * |z|)
    have hpt_z : ∀ s ∈ Ioo (0 : ℝ) t.val, ∀ z : ℝ,
        (∫ om, (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) ≤ fCore s z + fTail s z := by
      intro s hs z
      have hcongr_om : (fun om ↦ (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2) =
          fun om ↦ (lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2) *
            (Z om ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ z) ^ 2 := by
        ext om
        rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def, dite_eq_left ⟨hs.1, hs.2.le⟩,
          dite_eq_left ⟨hs.1, hs.2.le⟩]; ring
      rw [hcongr_om, integral_const_mul]
      have hZbd := (hbd ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ z).2
      have h1 : lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 *
            ∫ om, (Z om ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ z) ^ 2 ∂μ ≤
          lam ^ 2 * C * Real.exp (a * |z|) *
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 := by
        calc lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2 *
              ∫ om, (Z om ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩ z) ^ 2 ∂μ
            ≤ lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2 * (C * Real.exp (a * |z|)) :=
              mul_le_mul_of_nonneg_left hZbd (by positivity)
          _ = lam ^ 2 * C * Real.exp (a * |z|) *
              (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x -
                  z)) ^ 2 := by
              ring
      refine h1.trans ?_
      by_cases hz : |z| ≤ M
      · have hex : Real.exp (a * |z|) ≤ Real.exp (a * M) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ha)
        have hle_core : lam ^ 2 * C * Real.exp (a * |z|) *
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
            fCore s z := by dsimp only [fCore]; gcongr
        have htail_nn : 0 ≤ fTail s z := by dsimp only [fTail]; positivity
        linarith
      · have hgt : M < |z| := not_le.mp hz
        have hex : Real.exp (a * |z|) ≤ Real.exp (-M) * Real.exp ((a + 1) * |z|) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hsq2 : (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
            2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
              lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
          nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
            lineHeatKernel α (t.val - s) (x - z))]
        have hle_tail : lam ^ 2 * C * Real.exp (a * |z|) *
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
            fTail s z := by
          dsimp only [fTail]
          calc lam ^ 2 * C * Real.exp (a * |z|) *
                (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2
              ≤ lam ^ 2 * C * (Real.exp (-M) * Real.exp ((a + 1) * |z|)) *
                  (2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                    lineHeatKernel α (t.val - s) (x - z) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hex (by positivity)) hsq2 (sq_nonneg _)
                  (by positivity)
            _ = 2 * lam ^ 2 * C * Real.exp (-M) *
                  (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                    lineHeatKernel α (t.val - s) (x - z) ^ 2) *
                  Real.exp ((a + 1) * |z|) := by ring
        have hcore_nn : 0 ≤ fCore s z := by dsimp only [fCore]; positivity
        linarith
    have hint_core_z : ∀ s ∈ Ioo (0 : ℝ) t.val, Integrable (fCore s) := fun s hs ↦ by
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hdom : Integrable (fun z : ℝ ↦ (2 * lam ^ 2 * C * Real.exp (a * M)) *
          (lineHeatKernel α (t.val - s) (y - z) ^ 2 + lineHeatKernel α (t.val - s) (x - z) ^ 2)) :=
        ((integrable_lineHeatKernel_sq hα hts y).add
          (integrable_lineHeatKernel_sq hα hts x)).const_mul _
      refine hdom.mono' ?_ (.of_forall fun z ↦ ?_)
      · exact (measurable_const.mul ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2))
          |>.aestronglyMeasurable
      · dsimp only [fCore]
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq2 : (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
            2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
              lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
          nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
            lineHeatKernel α (t.val - s) (x - z))]
        calc lam ^ 2 * C * Real.exp (a * M) *
              (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2
            ≤ lam ^ 2 * C * Real.exp (a * M) *
                (2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                  lineHeatKernel α (t.val - s) (x - z) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq2 (by positivity)
          _ = _ := by ring
    have hint_tail_z : ∀ s ∈ Ioo (0 : ℝ) t.val, Integrable (fTail s) := fun s hs ↦ by
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hcongr : fTail s = fun z ↦ (2 * lam ^ 2 * C * Real.exp (-M)) *
          (lineHeatKernel α (t.val - s) (y - z) ^ 2 * Real.exp ((a + 1) * |z|) +
            lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((a + 1) * |z|)) := by
        ext z; dsimp only [fTail]; ring
      rw [hcongr]
      exact ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts (a + 1) y).add
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts (a + 1) x)).const_mul _
    have htail_s_le : ∀ s ∈ Ioo (0 : ℝ) t.val,
        (∫ z : ℝ, fTail s z) ≤
          (4 * lam ^ 2 * C * Real.exp (-M) * Real.exp ((a + 1) ^ 2 * α * t.val / 4) /
            √(Real.pi * α) * Real.exp ((a + 1) * (|x| + 1))) * (√(t.val - s))⁻¹ := fun s hs ↦ by
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have hcongr : fTail s = fun z ↦ (2 * lam ^ 2 * C * Real.exp (-M)) *
          (lineHeatKernel α (t.val - s) (y - z) ^ 2 * Real.exp ((a + 1) * |z|) +
            lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((a + 1) * |z|)) := by
        ext z; dsimp only [fTail]; ring
      rw [hcongr, MeasureTheory.integral_const_mul, integral_add
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts (a + 1) y)
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts (a + 1) x)]
      have hky := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts (by positivity : 0 ≤ a + 1) y
      have hkx := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts (by positivity : 0 ≤ a + 1) x
      have hex_y : Real.exp ((a + 1) * |y|) ≤ Real.exp ((a + 1) * (|x| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_abs (by positivity))
      have hex_x : Real.exp ((a + 1) * |x|) ≤ Real.exp ((a + 1) * (|x| + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hex_t : Real.exp ((a + 1) ^ 2 * α * (t.val - s) / 4) ≤
          Real.exp ((a + 1) ^ 2 * α * t.val / 4) :=
        Real.exp_le_exp.mpr (by
          have hpos : 0 ≤ (a + 1) ^ 2 * α := by positivity
          nlinarith [hs.1])
      have hsum : (∫ z : ℝ, lineHeatKernel α (t.val - s) (y - z) ^ 2 * Real.exp ((a + 1) * |z|)) +
          (∫ z : ℝ, lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((a + 1) * |z|)) ≤
          2 * (Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
            Real.exp ((a + 1) * (|x| + 1)) := by
        have h1 : (Real.exp ((a + 1) ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp ((a + 1) * |y|) ≤
            (Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp ((a + 1) * (|x| + 1)) := by gcongr
        have h2 : (Real.exp ((a + 1) ^ 2 * α * (t.val - s) / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp ((a + 1) * |x|) ≤
            (Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
              Real.exp ((a + 1) * (|x| + 1)) := by gcongr
        linarith
      calc 2 * lam ^ 2 * C * Real.exp (-M) *
            ((∫ z : ℝ, lineHeatKernel α (t.val - s) (y - z) ^ 2 * Real.exp ((a + 1) * |z|)) +
              (∫ z : ℝ, lineHeatKernel α (t.val - s) (x - z) ^ 2 * Real.exp ((a + 1) * |z|)))
          ≤ 2 * lam ^ 2 * C * Real.exp (-M) *
              (2 * (Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α * (t.val - s))) *
                Real.exp ((a + 1) * (|x| + 1))) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (4 * lam ^ 2 * C * Real.exp (-M) * Real.exp ((a + 1) ^ 2 * α * t.val / 4) /
              √(Real.pi * α) * Real.exp ((a + 1) * (|x| + 1))) * (√(t.val - s))⁻¹ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
            field_simp
            ring
    have hint_core_s : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ, fCore s z) (Ioo 0 t.val) := by
      have hdom : IntegrableOn (fun s : ℝ ↦
          (2 * lam ^ 2 * C * Real.exp (a * M) / √(Real.pi * α)) * (√(t.val - s))⁻¹) (Ioo 0 t.val) :=
        (integrableOn_inv_sqrt_sub t.property.1).const_mul _
      refine hdom.mono' ?_ ?_
      · have hmeas_fc : Measurable (Function.uncurry fCore) :=
          measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).sub
            ((measurable_lineHeatKernel α).comp
              ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd)))).pow_const 2)
        exact hmeas_fc.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t.val - s := sub_pos.mpr hs.2
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ by dsimp only [fCore]; positivity)]
        have h2 : (∫ z : ℝ, fCore s z) ≤
            (2 * lam ^ 2 * C * Real.exp (a * M)) *
              ((∫ z : ℝ, lineHeatKernel α (t.val - s) (y - z) ^ 2) +
                ∫ z : ℝ, lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
          rw [← integral_add (integrable_lineHeatKernel_sq hα hts y)
              (integrable_lineHeatKernel_sq hα hts x), ← MeasureTheory.integral_const_mul]
          refine integral_mono (hint_core_z s hs) (((integrable_lineHeatKernel_sq hα hts y).add
            (integrable_lineHeatKernel_sq hα hts x)).const_mul _) fun z ↦ ?_
          dsimp only [fCore]
          have hsq2 : (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
              2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
            nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
              lineHeatKernel α (t.val - s) (x - z))]
          calc lam ^ 2 * C * Real.exp (a * M) *
                (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2
              ≤ lam ^ 2 * C * Real.exp (a * M) *
                  (2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                    lineHeatKernel α (t.val - s) (x - z) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = _ := by ring
        refine h2.trans (le_of_eq ?_)
        rw [integral_lineHeatKernel_sq hα hts y, integral_lineHeatKernel_sq hα hts x,
          Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
        have hpa : √(Real.pi * α) ≠ 0 := by positivity
        have hts' : √(t.val - s) ≠ 0 := by positivity
        field_simp [hpa, hts']; ring
    have hint_tail_s : IntegrableOn (fun s : ℝ ↦
        (4 * lam ^ 2 * C * Real.exp (-M) * Real.exp ((a + 1) ^ 2 * α * t.val / 4) /
          √(Real.pi * α) * Real.exp ((a + 1) * (|x| + 1))) * (√(t.val - s))⁻¹) (Ioo 0 t.val) :=
      (integrableOn_inv_sqrt_sub t.property.1).const_mul _
    have hint_lhs : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ, ∫ om,
        (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) (Ioo 0 t.val) :=
      IntegrableOn.mono_set hint_z.integral_prod_left Ioo_subset_Ioi_self
    have htot : (∫ s in Ioo 0 t.val, ∫ z : ℝ, ∫ om,
        (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) ≤
        (∫ s in Ioo 0 t.val, ∫ z : ℝ, fCore s z) +
          ∫ s in Ioo 0 t.val, (4 * lam ^ 2 * C * Real.exp (-M) *
            Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α) *
            Real.exp ((a + 1) * (|x| + 1))) * (√(t.val - s))⁻¹ := by
      rw [← integral_add hint_core_s hint_tail_s]
      refine setIntegral_mono_on hint_lhs (hint_core_s.add hint_tail_s) measurableSet_Ioo
        fun s hs ↦ ?_
      have hsub_z : Integrable (fun z : ℝ ↦ ∫ om, (lineSheMildIntegrand α lam Z t y (s, z) om -
          lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) := by
        refine ((hint_core_z s hs).add (hint_tail_z s hs)).mono' ?_ (.of_forall fun z ↦ ?_)
        · let ts : Icc (0 : ℝ) T := ⟨s, ⟨hs.1.le, hs.2.le.trans t.property.2⟩⟩
          have hcongr_z : ∀ z : ℝ, (∫ om, (lineSheMildIntegrand α lam Z t y (s, z) om -
              lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) =
              lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ts z) ^ 2 ∂μ := fun z ↦ by
            have hcongr_om : (fun om ↦ (lineSheMildIntegrand α lam Z t y (s, z) om -
                lineSheMildIntegrand α lam Z t x (s, z) om) ^ 2) =
                fun om ↦ (lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                  lineHeatKernel α (t.val - s) (x - z)) ^ 2) * (Z om ts z) ^ 2 := by
              ext om
              rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def, dite_eq_left ⟨hs.1, hs.2.le⟩,
                dite_eq_left ⟨hs.1, hs.2.le⟩]; ring
            rw [hcongr_om, integral_const_mul]
          have hjoint_z : Measurable (fun p : ℝ × Ω ↦ (Z p.2 ts p.1) ^ 2) :=
            (continuous_eval.measurable.comp
              (((continuous_eval_const ts).measurable.comp hZ).comp measurable_snd
                |>.prodMk measurable_fst)).pow_const 2
          have hsm : StronglyMeasurable (fun z : ℝ ↦
              lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ts z) ^ 2 ∂μ) :=
            (measurable_const.mul ((((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
              ((measurable_lineHeatKernel α).comp
                (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)
              |>.stronglyMeasurable).mul hjoint_z.stronglyMeasurable.integral_prod_right
          simpa only [← funext hcongr_z] using hsm.aestronglyMeasurable
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hpt_z s hs z
      have hmono_z := integral_mono hsub_z ((hint_core_z s hs).add (hint_tail_z s hs)) (hpt_z s hs)
      dsimp only [Pi.add_apply] at hmono_z
      rw [integral_add (hint_core_z s hs) (hint_tail_z s hs)] at hmono_z
      exact hmono_z.trans (add_le_add le_rfl (htail_s_le s hs))
    have hcore_bd : (∫ s in Ioo 0 t.val, ∫ z : ℝ, fCore s z) ≤ K_core * |y - x| := by
      have hpull : (∫ s in Ioo 0 t.val, ∫ z : ℝ, fCore s z) =
          (lam ^ 2 * C * Real.exp (a * M)) * ∫ s in Ioc 0 t.val, ∫ z : ℝ,
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp only [fCore]; rw [MeasureTheory.integral_const_mul]
      rw [hpull]
      calc (lam ^ 2 * C * Real.exp (a * M)) * ∫ s in Ioc 0 t.val, ∫ z : ℝ,
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2
          ≤ (lam ^ 2 * C * Real.exp (a * M)) * ((9 / (2 * α * √(2 * Real.pi))) * |y - x|) :=
            mul_le_mul_of_nonneg_left (integral_lineHeatKernel_spatial_inc_le hα t.property.1 y x)
              (by positivity)
        _ = K_core * |y - x| := by dsimp only [K_core]; ring
    have htail_bd : (∫ s in Ioo 0 t.val, (4 * lam ^ 2 * C * Real.exp (-M) *
        Real.exp ((a + 1) ^ 2 * α * t.val / 4) / √(Real.pi * α) *
        Real.exp ((a + 1) * (|x| + 1))) * (√(t.val - s))⁻¹) = K_tail * Real.exp (-M) := by
      rw [MeasureTheory.integral_const_mul, integral_Ioo_inv_sqrt_sub t.property.1]
      dsimp only [K_tail]; ring
    have hcore_small : K_core * |y - x| < ε ^ 2 / 2 := by
      have h1 : |y - x| < ε ^ 2 / (2 * (K_core + 1)) := lt_of_lt_of_le hyx (min_le_right _ _)
      calc K_core * |y - x|
          ≤ (K_core + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K_core + 1) * (ε ^ 2 / (2 * (K_core + 1))) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε ^ 2 / 2 := by field_simp
    linarith
  nlinarith [dist_nonneg (x := φ y) (y := φ x)]

/-- **$L^2$-continuity in the spatial variable** of the narrow-wedge mild Duhamel integrand
$x \mapsto \mathrm{lineNarrowWedgeMildIntegrand}\,\alpha\,\lambda\,Z\,t\,x$ as a map
$\mathbb{R} \to \mathcal{P}_T$. -/
theorem continuous_lineNarrowWedgeMildIntegrand_toLp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ : Measurable Z)
    (hZ_growth : ∃ M ≥ (0 : ℝ), ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val y ^ 2)
    (t : Ioc (0 : ℝ) T)
    (hpred : ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x)) :
    Continuous (fun x : ℝ ↦
      (⟨(hpred x).memLp.toLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)),
        (hpred x).choose_spec⟩ : lineWalshPredictableSubspace μ ℱ T)) := by
  rcases hZ_growth with ⟨M, hM, hbd⟩
  let ν := posHalfLineSpaceTimeMeasure
  let φ : ℝ → lineWalshPredictableSubspace μ ℱ T := fun x ↦
    ⟨(hpred x).memLp.toLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)),
      (hpred x).choose_spec⟩
  rw [Metric.continuous_iff]
  intro x ε hε
  let G_max : ℝ := ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2
  let C_init : ℝ := 4 * lam ^ 2 * M * (√t.val / (2 * √(Real.pi * α))) * G_max
  have hCi_nn : 0 ≤ C_init := by positivity
  have hinv_int : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 t.val) := by
    simpa only [sub_zero] using integrableOn_inv_sqrt_mul_sqrt t.property.1
  -- Pick η ∈ (0, t.1 / 2) so that C_init * ∫_0^η ((t-s)s)^{-1/2} ds < ε^2 / 2
  have htail_small : ∃ η : ℝ, 0 < η ∧ η < t.val / 2 ∧
      C_init * ∫ s in Ioo 0 η, (√((t.val - s) * s))⁻¹ < ε ^ 2 / 2 := by
    have hbound : ∀ η : ℝ, 0 < η → η < t.val / 2 →
        ∫ s in Ioo 0 η, (√((t.val - s) * s))⁻¹ ≤ (√(t.val / 2))⁻¹ * (2 * √η) := fun η hη hηt ↦ by
      have hint_l : IntegrableOn (fun s : ℝ ↦ (√((t.val - s) * s))⁻¹) (Ioo 0 η) :=
        hinv_int.mono_set (Ioo_subset_Ioo_right (by linarith [t.property.1]))
      have hint_r : IntegrableOn (fun s : ℝ ↦ (√(t.val / 2))⁻¹ * (√s)⁻¹) (Ioo 0 η) :=
        (integrableOn_inv_sqrt hη.le).const_mul _
      refine (setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun s hs ↦ ?_).trans_eq ?_
      · have hts_ge : t.val / 2 ≤ t.val - s := by linarith [hs.2]
        rw [Real.sqrt_mul (by linarith [hs.2, t.property.1]), mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [t.property.1])) (Real.sqrt_le_sqrt hts_ge)
      · rw [MeasureTheory.integral_const_mul]
        have hswap := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := η)
          (f := fun s : ℝ ↦ (√s)⁻¹) η
        rw [sub_self, sub_zero] at hswap
        have hsqrt_int : ∫ s in Ioo (0 : ℝ) η, (√s)⁻¹ = 2 * √η := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hη.le, ← hswap,
            intervalIntegral.integral_of_le hη.le, integral_Ioc_eq_integral_Ioo]
          exact integral_Ioo_inv_sqrt_sub hη.le
        rw [hsqrt_int]
    let η : ℝ := min (t.val / 4) ((ε ^ 2 / (4 * (C_init * (√(t.val / 2))⁻¹ * 2 + 1))) ^ 2)
    have hη_pos : 0 < η := lt_min (by linarith [t.property.1]) (by positivity)
    have hη_lt : η < t.val / 2 := (min_le_left _ _).trans_lt (by linarith [t.property.1])
    refine ⟨η, hη_pos, hη_lt, ?_⟩
    have hsqrt_le : √η ≤ ε ^ 2 / (4 * (C_init * (√(t.val / 2))⁻¹ * 2 + 1)) := by
      have hsq : η ≤ (ε ^ 2 / (4 * (C_init * (√(t.val / 2))⁻¹ * 2 + 1))) ^ 2 := min_le_right _ _
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc C_init * ∫ s in Ioo 0 η, (√((t.val - s) * s))⁻¹
        ≤ C_init * ((√(t.val / 2))⁻¹ * (2 * √η)) :=
          mul_le_mul_of_nonneg_left (hbound η hη_pos hη_lt) hCi_nn
      _ = (C_init * (√(t.val / 2))⁻¹ * 2) * √η := by ring
      _ ≤ (C_init * (√(t.val / 2))⁻¹ * 2 + 1) *
            (ε ^ 2 / (4 * (C_init * (√(t.val / 2))⁻¹ * 2 + 1))) :=
          mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = ε ^ 2 / 4 := by field_simp
      _ < ε ^ 2 / 2 := by linarith [sq_pos_of_pos hε]
  obtain ⟨η, hη_pos, hη_lt, hη_bd⟩ := htail_small
  have hηt : η < t.val := hη_lt.trans (by linarith [t.property.1])
  let K_core : ℝ := lam ^ 2 * M * ((2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ))) ^ 2 *
      (9 / (2 * α * √(2 * Real.pi)))
  have hKc_nn : 0 ≤ K_core := by positivity
  let δ : ℝ := ε ^ 2 / (2 * (K_core + 1))
  refine ⟨δ, by positivity, fun y hy ↦ ?_⟩
  have hyx : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have hdist_sq : dist (φ y) (φ x) ^ 2 < ε ^ 2 := by
    rw [dist_eq_norm]
    have hnorm_sq : ‖φ y - φ x‖ ^ 2 =
        ∫ p, (lineNarrowWedgeMildIntegrand α lam Z t y p.1 p.2 -
          lineNarrowWedgeMildIntegrand α lam Z t x p.1 p.2) ^ 2 ∂(ν.prod μ) := by
      change ‖((φ y).val - (φ x).val : Lp ℝ 2 (ν.prod μ))‖ ^ 2 = _
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (φ y).val (φ x).val, (hpred y).memLp.coeFn_toLp,
        (hpred x).memLp.coeFn_toLp] with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; rfl
    rw [hnorm_sq]
    have hdiff_lp : MemLp (Function.uncurry fun z om ↦
        lineNarrowWedgeMildIntegrand α lam Z t y z om -
          lineNarrowWedgeMildIntegrand α lam Z t x z om) 2 (ν.prod μ) :=
      (hpred y).memLp.sub (hpred x).memLp
    have hdiff_sq : Integrable (fun p : (ℝ × ℝ) × Ω ↦
        (lineNarrowWedgeMildIntegrand α lam Z t y p.1 p.2 -
          lineNarrowWedgeMildIntegrand α lam Z t x p.1 p.2) ^ 2) (ν.prod μ) :=
      hdiff_lp.integrable_sq
    have hint_z : Integrable (fun z : ℝ × ℝ ↦
        ∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y z om -
          lineNarrowWedgeMildIntegrand α lam Z t x z om) ^ 2 ∂μ)
        ((volume.restrict (Ioi 0)).prod volume) := hdiff_sq.integral_prod_left
    have hlhs_eq : (∫ p, (lineNarrowWedgeMildIntegrand α lam Z t y p.1 p.2 -
          lineNarrowWedgeMildIntegrand α lam Z t x p.1 p.2) ^ 2 ∂(ν.prod μ)) =
        ∫ s in Ioo 0 t.val, ∫ z : ℝ, ∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
          lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ := by
      rw [integral_prod _ hdiff_sq]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, integral_prod _ hint_z,
        ← Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
      have h0 : ∀ z om, lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om = 0 ∧
          lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om = 0 := fun z om ↦
        ⟨by rw [lineNarrowWedgeMildIntegrand_def]; exact dite_eq_right hs,
          by rw [lineNarrowWedgeMildIntegrand_def]; exact dite_eq_right hs⟩
      simp [h0]
    rw [hlhs_eq]
    let gS : ℝ → ℝ := fun s ↦ ∫ z : ℝ, ∫ om,
      (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
        lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ
    have hgS_int : IntegrableOn gS (Ioo 0 t.val) :=
      IntegrableOn.mono_set hint_z.integral_prod_left Ioo_subset_Ioi_self
    have hsplit_Ioo : ∫ s in Ioo 0 t.val, gS s =
        (∫ s in Ioo 0 η, gS s) + ∫ s in Ioo η t.val, gS s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc (hgS_int.mono_set (Ioo_subset_Ioo_right hηt.le)
            |>.congr_set_ae Ioo_ae_eq_Ioc.symm)
          (hgS_int.mono_set (Ioo_subset_Ioo_left hη_pos.le)
            |>.congr_set_ae Ioo_ae_eq_Ioc.symm),
        Ioc_union_Ioc_eq_Ioc hη_pos.le hηt.le]
    rw [show (∫ s in Ioo 0 t.val, ∫ z : ℝ, ∫ om,
        (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
          lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) =
        ∫ s in Ioo 0 t.val, gS s from rfl, hsplit_Ioo]
    have hmeas_z : ∀ s ∈ Ioo (0 : ℝ) t.val,
        AEStronglyMeasurable (fun z : ℝ ↦ ∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om
          - lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) volume := fun s hs ↦ by
      let ts : Ioc (0 : ℝ) T := ⟨s, ⟨hs.1, hs.2.le.trans t.property.2⟩⟩
      have hcongr_z : ∀ z : ℝ, (∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
          lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) =
          lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ts z) ^ 2 ∂μ := fun z ↦ by
        have hcongr_om : (fun om ↦ (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
            lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2) =
            fun om ↦ (lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2) * (Z om ts z) ^ 2 := by
          ext om
          rw [lineNarrowWedgeMildIntegrand_def, lineNarrowWedgeMildIntegrand_def,
            dite_eq_left ⟨hs.1, hs.2⟩, dite_eq_left ⟨hs.1, hs.2⟩]; ring
        rw [hcongr_om, integral_const_mul]
      have hjoint_z : Measurable (fun p : ℝ × Ω ↦ (Z p.2 ts p.1) ^ 2) :=
        (continuous_eval.measurable.comp
          (((continuous_eval_const ts).measurable.comp hZ).comp measurable_snd
            |>.prodMk measurable_fst)).pow_const 2
      have hsm : StronglyMeasurable (fun z : ℝ ↦
          lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ts z) ^ 2 ∂μ) :=
        (measurable_const.mul ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)
          |>.stronglyMeasurable).mul hjoint_z.stronglyMeasurable.integral_prod_right
      simpa only [← funext hcongr_z] using hsm.aestronglyMeasurable
    -- Part 1: s ∈ (0, η)
    have hpart1 : ∫ s in Ioo 0 η, gS s ≤ C_init * ∫ s in Ioo 0 η, (√((t.val - s) * s))⁻¹ := by
      have hint_r : IntegrableOn (fun s : ℝ ↦ C_init * (√((t.val - s) * s))⁻¹) (Ioo 0 η) :=
        (hinv_int.mono_set (Ioo_subset_Ioo_right hηt.le)).const_mul _
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (hgS_int.mono_set (Ioo_subset_Ioo_right hηt.le)) hint_r
        measurableSet_Ioo fun s hs ↦ ?_
      have hst : s < t.val := hs.2.trans hηt
      have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs.1, hst.le.trans t.property.2⟩
      have hdom_z : Integrable (fun z : ℝ ↦ (2 * lam ^ 2 * M) *
          (lineHeatKernel α (t.val - s) (y - z) ^ 2 * lineHeatKernel α s z ^ 2 +
            lineHeatKernel α (t.val - s) (x - z) ^ 2 * lineHeatKernel α s z ^ 2)) :=
        ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst y).add
          (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst x)).const_mul _
      have hle_z : ∀ z : ℝ, (∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
          lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) ≤
          (2 * lam ^ 2 * M) *
            (lineHeatKernel α (t.val - s) (y - z) ^ 2 * lineHeatKernel α s z ^ 2 +
              lineHeatKernel α (t.val - s) (x - z) ^ 2 * lineHeatKernel α s z ^ 2) := fun z ↦ by
        have hcongr_om : (fun om ↦ (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
            lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2) =
            fun om ↦ (lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2) * (Z om ⟨s, hsIoc⟩ z) ^ 2 := by
          ext om
          rw [lineNarrowWedgeMildIntegrand_def, lineNarrowWedgeMildIntegrand_def,
            dite_eq_left ⟨hs.1, hst⟩, dite_eq_left ⟨hs.1, hst⟩]; ring
        rw [hcongr_om, integral_const_mul]
        have hsq2 : (lineHeatKernel α (t.val - s) (y - z) -
            lineHeatKernel α (t.val - s) (x - z)) ^ 2 ≤
            2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
              lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
          nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
            lineHeatKernel α (t.val - s) (x - z))]
        calc lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ⟨s, hsIoc⟩ z) ^ 2 ∂μ
            ≤ lam ^ 2 * (2 * (lineHeatKernel α (t.val - s) (y - z) ^ 2 +
                lineHeatKernel α (t.val - s) (x - z) ^ 2)) * (M * lineHeatKernel α s z ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)) (hbd ⟨s, hsIoc⟩ z).2
                (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = _ := by ring
      have hsub_z : Integrable (fun z : ℝ ↦
          ∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
            lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) :=
        hdom_z.mono' (hmeas_z s ⟨hs.1, hst⟩) (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hle_z z)
      calc gS s ≤ ∫ z : ℝ, (2 * lam ^ 2 * M) *
              (lineHeatKernel α (t.val - s) (y - z) ^ 2 * lineHeatKernel α s z ^ 2 +
                lineHeatKernel α (t.val - s) (x - z) ^ 2 * lineHeatKernel α s z ^ 2) :=
            integral_mono hsub_z hdom_z hle_z
        _ = (2 * lam ^ 2 * M) *
              ((√t.val / (2 * √(Real.pi * α) * √((t.val - s) * s))) * lineHeatKernel α t.val y ^ 2 +
                (√t.val / (2 * √(Real.pi * α) * √((t.val - s) * s))) *
                  lineHeatKernel α t.val x ^ 2) := by
            rw [MeasureTheory.integral_const_mul, integral_add
              (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst y)
              (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hst x),
              integral_lineHeatKernel_sq_mul_sq hα hs.1 hst y,
              integral_lineHeatKernel_sq_mul_sq hα hs.1 hst x]
        _ ≤ (2 * lam ^ 2 * M) *
              ((√t.val / (2 * √(Real.pi * α) * √((t.val - s) * s))) * G_max +
                (√t.val / (2 * √(Real.pi * α) * √((t.val - s) * s))) * G_max) := by
            have hGy : lineHeatKernel α t.val y ^ 2 ≤ G_max :=
              pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le hα t.property.1 y) 2
            have hGx : lineHeatKernel α t.val x ^ 2 ≤ G_max :=
              pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) (lineHeatKernel_le hα t.property.1 x) 2
            gcongr
        _ = C_init * (√((t.val - s) * s))⁻¹ := by dsimp only [C_init]; ring
    -- Part 2: s ∈ (η, t.1)
    have hpart2 : ∫ s in Ioo η t.val, gS s ≤ K_core * |y - x| := by
      let c_η : ℝ := lam ^ 2 * M * ((2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ))) ^ 2
      have hle_s : ∀ s ∈ Ioo η t.val, gS s ≤ c_η * ∫ z : ℝ,
          (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 := by
        intro s hs
        have hs_pos : 0 < s := hη_pos.trans hs.1
        have hts : 0 < t.val - s := sub_pos.mpr hs.2
        have hsIoc : s ∈ Ioc (0 : ℝ) T := ⟨hs_pos, hs.2.le.trans t.property.2⟩
        have hG_le : ∀ z : ℝ, lineHeatKernel α s z ^ 2 ≤
            ((2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ))) ^ 2 := fun z ↦ by
          refine pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _)
            ((lineHeatKernel_le hα hs_pos z).trans ?_) 2
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left hs.1.le (by positivity)) (by norm_num))
        have hint_diff : Integrable (fun z : ℝ ↦
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2) := by
          refine (((integrable_lineHeatKernel_sq hα hts y).add
            (integrable_lineHeatKernel_sq hα hts x)).const_mul 2).mono' ?_ (.of_forall fun z ↦ ?_)
          · exact ((((measurable_lineHeatKernel α).comp
              (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
              ((measurable_lineHeatKernel α).comp
                (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)
              |>.aestronglyMeasurable
          · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
              lineHeatKernel α (t.val - s) (x - z))]
        have hle_z : ∀ z : ℝ, (∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
            lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) ≤
            c_η * (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2 := fun z ↦ by
          have hcongr_om : (fun om ↦ (lineNarrowWedgeMildIntegrand α lam Z t y (s, z) om -
              lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2) =
              fun om ↦ (lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                lineHeatKernel α (t.val - s) (x - z)) ^ 2) * (Z om ⟨s, hsIoc⟩ z) ^ 2 := by
            ext om
            rw [lineNarrowWedgeMildIntegrand_def, lineNarrowWedgeMildIntegrand_def,
              dite_eq_left ⟨hs_pos, hs.2⟩, dite_eq_left ⟨hs_pos, hs.2⟩]; ring
          rw [hcongr_om, integral_const_mul]
          calc lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                lineHeatKernel α (t.val - s) (x - z)) ^ 2 * ∫ om, (Z om ⟨s, hsIoc⟩ z) ^ 2 ∂μ
              ≤ lam ^ 2 * (lineHeatKernel α (t.val - s) (y - z) -
                lineHeatKernel α (t.val - s) (x - z)) ^ 2 *
                (M * ((2 * Real.pi * α * η) ^ (-(1 / 2 : ℝ))) ^ 2) :=
                mul_le_mul_of_nonneg_left ((hbd ⟨s, hsIoc⟩ z).2.trans
                  (mul_le_mul_of_nonneg_left (hG_le z) hM)) (by positivity)
            _ = _ := by dsimp only [c_η]; ring
        have hsub_z : Integrable (fun z : ℝ ↦ ∫ om, (lineNarrowWedgeMildIntegrand α lam Z t y (s, z)
            om - lineNarrowWedgeMildIntegrand α lam Z t x (s, z) om) ^ 2 ∂μ) :=
          (hint_diff.const_mul c_η).mono' (hmeas_z s ⟨hs_pos, hs.2⟩) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hle_z z)
        rw [← MeasureTheory.integral_const_mul]
        exact integral_mono hsub_z (hint_diff.const_mul c_η) hle_z
      have hint_inc : IntegrableOn (fun s : ℝ ↦ ∫ z : ℝ,
          (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2)
          (Ioo 0 t.val) := by
        refine ((integrableOn_inv_sqrt_sub t.property.1.le).const_mul
            (2 / √(Real.pi * α))).mono' ?_ ?_
        · have hm : Measurable (Function.uncurry fun s z : ℝ ↦
              (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2) :=
            ((((measurable_lineHeatKernel α).comp
              ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd))).sub
              ((measurable_lineHeatKernel α).comp
                ((measurable_const.sub measurable_fst).prodMk
                  (measurable_const.sub measurable_snd)))).pow_const 2)
          exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < t.val - s := sub_pos.mpr hs.2
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          have h2 : (∫ z : ℝ, (lineHeatKernel α (t.val - s) (y - z) -
              lineHeatKernel α (t.val - s) (x - z)) ^ 2) ≤
              2 * ((∫ z : ℝ, lineHeatKernel α (t.val - s) (y - z) ^ 2) +
                ∫ z : ℝ, lineHeatKernel α (t.val - s) (x - z) ^ 2) := by
            rw [← integral_add (integrable_lineHeatKernel_sq hα hts y)
                (integrable_lineHeatKernel_sq hα hts x), ← MeasureTheory.integral_const_mul]
            refine integral_mono ?_ (((integrable_lineHeatKernel_sq hα hts y).add
              (integrable_lineHeatKernel_sq hα hts x)).const_mul 2) fun z ↦ ?_
            · refine (((integrable_lineHeatKernel_sq hα hts y).add
                (integrable_lineHeatKernel_sq hα hts x)).const_mul 2).mono' ?_
                (.of_forall fun z ↦ ?_)
              · exact ((((measurable_lineHeatKernel α).comp
                  (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
                  ((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)
                  |>.aestronglyMeasurable
              · dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
                nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
                  lineHeatKernel α (t.val - s) (x - z))]
            · dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (lineHeatKernel α (t.val - s) (y - z) +
                lineHeatKernel α (t.val - s) (x - z))]
          refine h2.trans (le_of_eq ?_)
          rw [integral_lineHeatKernel_sq hα hts y, integral_lineHeatKernel_sq hα hts x,
            Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
          have hpa : √(Real.pi * α) ≠ 0 := by positivity
          have hts' : √(t.val - s) ≠ 0 := by positivity
          field_simp [hpa, hts']; ring
      have hmono2 : ∫ s in Ioo η t.val, gS s ≤ c_η * ∫ s in Ioo η t.val, ∫ z : ℝ,
          (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 := by
        rw [← MeasureTheory.integral_const_mul]
        exact setIntegral_mono_on (hgS_int.mono_set (Ioo_subset_Ioo_left hη_pos.le))
          ((hint_inc.mono_set (Ioo_subset_Ioo_left hη_pos.le)).const_mul c_η)
          measurableSet_Ioo hle_s
      have hsub_dom : (∫ s in Ioo η t.val, ∫ z : ℝ,
          (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2) ≤
          ∫ s in Ioc 0 t.val, ∫ z : ℝ,
            (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set hint_inc (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (Ioo_subset_Ioo_left hη_pos.le))
      calc ∫ s in Ioo η t.val, gS s
          ≤ c_η * ∫ s in Ioc 0 t.val, ∫ z : ℝ,
              (lineHeatKernel α (t.val - s) (y - z) - lineHeatKernel α (t.val - s) (x - z)) ^ 2 :=
            hmono2.trans (mul_le_mul_of_nonneg_left hsub_dom (by positivity))
        _ ≤ c_η * ((9 / (2 * α * √(2 * Real.pi))) * |y - x|) :=
            mul_le_mul_of_nonneg_left
                (integral_lineHeatKernel_spatial_inc_le hα t.property.1.le y x)
              (by positivity)
        _ = K_core * |y - x| := by dsimp only [K_core, c_η]; ring
    have hcore_small : K_core * |y - x| < ε ^ 2 / 2 := by
      calc K_core * |y - x|
          ≤ (K_core + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K_core + 1) * δ := mul_lt_mul_of_pos_left hyx (by positivity)
        _ = ε ^ 2 / 2 := by dsimp only [δ]; field_simp
    linarith
  nlinarith [dist_nonneg (x := φ y) (y := φ x)]

end MildIntegrandContinuity

end ProbabilityTheory
