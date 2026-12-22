module

public import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Power
public import PaperLib.Probability.LevyProcess.BernsteinInverseSubordinator

import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Laplace
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Killed Inverse Subordinators and Bernstein Time-Change Calculus

Develops killed inverse subordinators `min (inverseSubordinator H t ω) (ζ ω)` with independent
exponential killing time `ζ ~ Exp(a)` (`a > 0`), establishes their exponential-horizon law
`Exp(a + b λ + ∫ (1 - exp (-λ x)) dν(x))`, derives unilateral Laplace transform identities for
time-changed expectations, and proves both the unconditional Volterra convolution equation and the
pointwise Caputo–Bernstein fractional differential equation for `t ↦ 𝔼[g (L_f t)]`, accompanied by
constructive $\frac{1}{2}$-stable Volterra and killed-drift Caputo–Bernstein witnesses.

## Main declarations

- `ProbabilityTheory.killedInverseSubordinator`,
  `ProbabilityTheory.IsSubordinator.aemeasurable_uncurry_killedInverseSubordinator`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.ae_continuousOn_killedInverseSubordinator`,
  `HasBernsteinSubordinatorLaw.continuousOn_integral_comp_killedInverseSubordinator`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.map_prod_expMeasure_killedInverseSubordinator`:
  exponentially killed inverse subordinators, measurability, path and expectation continuity, and
  the killed exponential-horizon distribution identity.
- `ProbabilityTheory.integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure`,
  `ProbabilityTheory.integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure`,
  `ProbabilityTheory.integral_bernsteinTail_expectation_eq_of_map_prod_expMeasure`,
  `ProbabilityTheory.bernsteinCaputoDeriv_expectation_eq_of_map_prod_expMeasure`: general
  Laplace, Volterra, and Caputo–Bernstein time-change theorems under an exponential-horizon law.
- `ProbabilityTheory.HasBernsteinSubordinatorLaw.integral_bernsteinTail_expectation_eq`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.bernsteinCaputoDeriv_expectation_eq`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.integral_bernsteinTail_expectation_killed_eq`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.bernsteinCaputoDeriv_expectation_killed_eq`:
  specializations to unkilled (`a = 0`) and killed (`a > 0`) inverse Bernstein subordinators.
- `ProbabilityTheory.exists_hasBernsteinSubordinatorLaw_half_stable_volterra`,
  `ProbabilityTheory.bernsteinCaputoDeriv_expectation_killed_exp_witness`: concrete
  $\frac{1}{2}$-stable Volterra witness and killed unit-drift Caputo–Bernstein witness.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Killed Inverse Subordinators (`a > 0`) -/

section KilledInverseSubordinator

variable {Ω : Type*}

/-- Inverse subordinator killed at an independent exponential time `ζ`, defined as
`min (inverseSubordinator H t ω) (ζ ω)`. -/
@[expose]
def killedInverseSubordinator (H : ℝ → Ω → ℝ) (ζ : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  min (inverseSubordinator H t ω) (ζ ω)

/-- Definitional unfolding of `ProbabilityTheory.killedInverseSubordinator`. -/
lemma killedInverseSubordinator_def (H : ℝ → Ω → ℝ) (ζ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    killedInverseSubordinator H ζ t ω = min (inverseSubordinator H t ω) (ζ ω) := rfl

@[simp, grind =]
lemma killedInverseSubordinator_apply (H : ℝ → Ω → ℝ) (ζ : Ω → ℝ) (t : ℝ) (ω : Ω) :
    killedInverseSubordinator H ζ t ω = min (inverseSubordinator H t ω) (ζ ω) := rfl

/-- At `t = 0`, `killedInverseSubordinator H ζ 0 ω = 0` whenever `H 0 ω = 0` and `0 ≤ ζ ω`. -/
theorem killedInverseSubordinator_zero {H : ℝ → Ω → ℝ} {ζ : Ω → ℝ} {ω : Ω}
    (h0 : H 0 ω = 0) (hζ : 0 ≤ ζ ω) :
    killedInverseSubordinator H ζ 0 ω = 0 := by
  rw [killedInverseSubordinator_apply, inverseSubordinator_zero h0, min_eq_left hζ]

variable [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → Ω → ℝ}

/-- Joint almost-everywhere measurability of `(t, ω) ↦ killedInverseSubordinator H ζ t ω`
against `μ.prod P` for any measure `μ` on `ℝ` whenever `ζ` is `AEMeasurable` under `P`. -/
theorem IsSubordinator.aemeasurable_uncurry_killedInverseSubordinator (hH : IsSubordinator P H)
    {μ : Measure ℝ} {ζ : Ω → ℝ} (hζ : AEMeasurable ζ P) :
    AEMeasurable (fun p : ℝ × Ω ↦ killedInverseSubordinator H ζ p.1 p.2) (μ.prod P) := by
  have hS := hH.isLevyProcess.isProbabilityMeasure
  exact hH.measurable_uncurry_inverseSubordinator.aemeasurable.min
    (hζ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- Almost-sure sample-path continuity on `[0, ∞)` of `t ↦ killedInverseSubordinator H ζ t ω`
under `0 < b ∨ ν (Ioi 0) = ⊤`. -/
theorem HasBernsteinSubordinatorLaw.ae_continuousOn_killedInverseSubordinator {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (ζ : Ω → ℝ) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ killedInverseSubordinator H ζ t ω) (Ici 0) := by
  filter_upwards [hH.ae_continuousOn_inverseSubordinator hne] with ω hcont
  exact continuous_min.comp_continuousOn (hcont.prodMk continuousOn_const)

/-- Continuity on `[0, ∞)` of `t ↦ ∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P` for bounded
continuous functions `g` on `[0, ∞)` whenever `ζ ~ expMeasure a` (`a > 0`). -/
theorem HasBernsteinSubordinatorLaw.continuousOn_integral_comp_killedInverseSubordinator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (_ha : 0 < a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    {g : ℝ → E} (hg_sm : StronglyMeasurable g) (hg_cont : ContinuousOn g (Ici 0))
    {C : ℝ} (hg_bdd : ∀ x ≥ 0, ‖g x‖ ≤ C) :
    ContinuousOn (fun t ↦ ∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P) (Ici 0) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hae_pos : ∀ᵐ ω ∂P, 0 < ζ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ
  obtain ⟨ζ', hζ'_meas, hζ'_ae⟩ := hζ.aemeasurable
  intro t₀ (ht₀ : 0 ≤ t₀)
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun t ↦
      (hg_sm.comp_measurable
        ((hH.1.measurable_inverseSubordinator t).min hζ'_meas)).aestronglyMeasurable.congr ?_)
    (eventually_nhdsWithin_of_forall fun t _ ↦ ?_) (integrable_const C) ?_
  · filter_upwards [hζ'_ae] with ω hω
    change g (min (inverseSubordinator H t ω) (ζ' ω)) = g (killedInverseSubordinator H ζ t ω)
    rw [killedInverseSubordinator_apply, hω]
  · filter_upwards [hae_pos] with ω hω_pos
    exact hg_bdd _ (le_min (inverseSubordinator_nonneg H t ω) hω_pos.le)
  · filter_upwards [hH.ae_continuousOn_inverseSubordinator hne, hae_pos] with ω hcont hω_pos
    exact (hg_cont.comp (continuous_min.comp_continuousOn (hcont.prodMk continuousOn_const))
      fun t _ ↦ le_min (inverseSubordinator_nonneg H t ω) hω_pos.le) t₀ ht₀

/-- **Exponential-horizon distribution identity for killed inverse subordinators**: for `a > 0`,
`b ≥ 0`, `0 < b ∨ ν (Ioi 0) ≠ 0`, an independent exponential killing time `ζ ~ Exp(a)`, and
`τ ~ Exp(λ)` (`λ > 0`), `min (L_H(τ)) ζ ~ Exp(a + b λ + ∫ (1 - exp (-λ x)) dν(x))`. -/
theorem HasBernsteinSubordinatorLaw.map_prod_expMeasure_killedInverseSubordinator
    {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ P) {lam : ℝ} (hlam : 0 < lam) :
    ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ killedInverseSubordinator H ζ p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hExp := isProbabilityMeasure_expMeasure hlam
  have hExp_a := isProbabilityMeasure_expMeasure ha
  have hf₀_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam :=
    bernsteinLevyKhintchineExponent_pos le_rfl hH.2.1 hH.2.2.1 (Or.inr hne) hlam
  have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam :=
    bernsteinLevyKhintchineExponent_pos ha.le hH.2.1 hH.2.2.1 (Or.inl ha) hlam
  have hExp_f := isProbabilityMeasure_expMeasure hf_pos
  obtain ⟨ζ', hζ'_meas, hζ'_ae⟩ := hζ.aemeasurable
  have hζ'_law : HasLaw ζ' (expMeasure a) P := hζ.congr hζ'_ae.symm
  have hae_eq : (fun p : ℝ × Ω ↦ killedInverseSubordinator H ζ p.1 p.2) =ᵐ[(expMeasure lam).prod P]
      fun p : ℝ × Ω ↦ min (inverseSubordinator H p.1 p.2) (ζ' p.2) := by
    have h2 : (fun p : ℝ × Ω ↦ ζ p.2) =ᵐ[(expMeasure lam).prod P] fun p : ℝ × Ω ↦ ζ' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hζ'_ae
    filter_upwards [h2] with p hp
    rw [killedInverseSubordinator_apply, hp]
  have hm_k : Measurable (fun p : ℝ × Ω ↦ min (inverseSubordinator H p.1 p.2) (ζ' p.2)) :=
    hH.1.measurable_uncurry_inverseSubordinator.min (hζ'_meas.comp measurable_snd)
  rw [Measure.map_congr hae_eq]
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hIoi : (((expMeasure lam).prod P).map
      (fun p : ℝ × Ω ↦ min (inverseSubordinator H p.1 p.2) (ζ' p.2))) (Ioi x) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam) (Ioi x) := by
    rw [Measure.map_apply hm_k measurableSet_Ioi]
    rcases lt_or_ge x 0 with hx | hx
    · have hae_nn : ∀ᵐ p ∂((expMeasure lam).prod P),
          0 ≤ min (inverseSubordinator H p.1 p.2) (ζ' p.2) := by
        have hpos : ∀ᵐ p ∂((expMeasure lam).prod P), 0 < ζ' p.2 :=
          Measure.quasiMeasurePreserving_snd.ae
            (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ'_law)
        filter_upwards [hpos] with p hp
        exact le_min (inverseSubordinator_nonneg H p.1 p.2) hp.le
      have huniv : ((expMeasure lam).prod P)
          ((fun p : ℝ × Ω ↦ min (inverseSubordinator H p.1 p.2) (ζ' p.2)) ⁻¹' Ioi x) = 1 := by
        rw [← measure_univ (μ := (expMeasure lam).prod P)]
        refine measure_congr ?_
        filter_upwards [hae_nn] with p hp
        exact iff_true_intro (hx.trans_le hp)
      rw [huniv, TauCeti.Probability.measure_Ioi_expMeasure hf_pos x]
      simp [not_le.mpr hx]
    · rw [Measure.prod_apply (measurableSet_Ioi.preimage hm_k)]
      have hslice : ∀ t : ℝ, 0 ≤ t →
          P {ω | x < min (inverseSubordinator H t ω) (ζ' ω)} =
            P {ω | x < inverseSubordinator H t ω} * ENNReal.ofReal (Real.exp (-(a * x))) := by
        intro t ht
        have hind_t : IndepFun (inverseSubordinator H t) ζ' P :=
          (hind t ht).congr .rfl hζ'_ae
        have hinter : {ω | x < min (inverseSubordinator H t ω) (ζ' ω)} =
            (inverseSubordinator H t ⁻¹' Ioi x) ∩ (ζ' ⁻¹' Ioi x) := by
          ext ω; simp [lt_min_iff]
        rw [hinter, hind_t.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
          ← Measure.map_apply hζ'_meas measurableSet_Ioi, hζ'_law.map_eq,
          TauCeti.Probability.measure_Ioi_expMeasure ha x]
        simp only [hx, ↓reduceIte]
        rfl
      have hcongr_t : ∀ᵐ t ∂expMeasure lam,
          P ((fun ω ↦ (t, ω)) ⁻¹'
              ((fun p : ℝ × Ω ↦ min (inverseSubordinator H p.1 p.2) (ζ' p.2)) ⁻¹' Ioi x)) =
            P {ω | x < inverseSubordinator H t ω} * ENNReal.ofReal (Real.exp (-(a * x))) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with t ht
        exact hslice t ht.le
      have hm₀ := hH.1.measurable_uncurry_inverseSubordinator
      have hmap₀ := congrArg (fun μ : Measure ℝ ↦ μ (Ioi x))
        (hH.map_prod_expMeasure_inverseSubordinator hne hlam)
      rw [Measure.map_apply hm₀ measurableSet_Ioi,
        Measure.prod_apply (measurableSet_Ioi.preimage hm₀),
        TauCeti.Probability.measure_Ioi_expMeasure hf₀_pos x] at hmap₀
      simp only [hx, ↓reduceIte] at hmap₀
      have hm₀_eq : (∫⁻ t, P ((fun ω ↦ (t, ω)) ⁻¹'
          ((fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) ⁻¹' Ioi x)) ∂expMeasure lam) =
          ∫⁻ t, P {ω | x < inverseSubordinator H t ω} ∂expMeasure lam := rfl
      rw [hm₀_eq] at hmap₀
      rw [lintegral_congr_ae hcongr_t,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        hmap₀, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        TauCeti.Probability.measure_Ioi_expMeasure hf_pos x]
      simp only [hx, ↓reduceIte]
      congr 2
      simp only [TauCeti.bernsteinLevyKhintchineExponent_apply]
      ring
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, hIoi]

/-- Product-space realization of independent killing time `Prod.snd` with `Exp(a)` law. -/
theorem hasLaw_prod_expMeasure_snd {a : ℝ} (ha : 0 < a) [IsProbabilityMeasure P] :
    HasLaw (fun p : Ω × ℝ ↦ p.2) (expMeasure a) (P.prod (expMeasure a)) :=
  have := isProbabilityMeasure_expMeasure ha
  ⟨measurable_snd.aemeasurable, by simp⟩

/-- Independence between `inverseSubordinator H t ∘ Prod.fst` and `Prod.snd` on `P.prod Q`. -/
theorem IsSubordinator.indepFun_inverseSubordinator_prod_snd {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hH : IsSubordinator P H) (t : ℝ) :
    IndepFun (fun p : Ω × ℝ ↦ inverseSubordinator H t p.1) (fun p : Ω × ℝ ↦ p.2) (P.prod Q) := by
  have := hH.isLevyProcess.isProbabilityMeasure
  exact indepFun_prod (hH.measurable_inverseSubordinator t) measurable_id

end KilledInverseSubordinator

/-! ### Laplace Transforms, Volterra Equations, and Caputo–Bernstein Calculus -/

section TimeChangeCalculus

private lemma bernsteinLevyKhintchineExponent_monotoneOn {a b : ℝ} (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : TauCeti.IsBernsteinLevyMeasure ν) :
    MonotoneOn (TauCeti.bernsteinLevyKhintchineExponent a b ν) (Ici 0) := by
  intro r (hr : 0 ≤ r) s _ hrs
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyKhintchineExponent_apply,
    TauCeti.bernsteinLevyJumpExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply]
  have hint_r := TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one
    hν.integrable_min_one hr
  have hint_s := TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one
    hν.integrable_min_one (hr.trans hrs)
  have hjump_le : ∫ w : ℝ≥0, (1 - Real.exp (-(r * (w : ℝ)))) ∂ν ≤
      ∫ w : ℝ≥0, (1 - Real.exp (-(s * (w : ℝ)))) ∂ν := by
    refine integral_mono hint_r hint_s fun w ↦ ?_
    have hexp : Real.exp (-(s * (w : ℝ))) ≤ Real.exp (-(r * (w : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrs w.coe_nonneg))
    linarith
  nlinarith

private lemma integrableOn_and_integral_Ioi_conv_aux {F₁ F₂ : ℝ → ℝ}
    (h₁ : IntegrableOn F₁ (Ioi 0)) (h₂ : IntegrableOn F₂ (Ioi 0)) :
    IntegrableOn (fun t ↦ ∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) (Ioi 0) ∧
      (∫ t in Ioi 0, ∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) =
        (∫ r in Ioi 0, F₁ r) * ∫ s in Ioi 0, F₂ s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g₁ : ℝ → ℝ := h₁.aestronglyMeasurable.mk F₁
  let g₂ : ℝ → ℝ := h₂.aestronglyMeasurable.mk F₂
  have hg₁_meas : Measurable g₁ := h₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₂_meas : Measurable g₂ := h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF₁_ae : F₁ =ᵐ[μ] g₁ := h₁.aestronglyMeasurable.ae_eq_mk
  have hF₂_ae : F₂ =ᵐ[μ] g₂ := h₂.aestronglyMeasurable.ae_eq_mk
  have hg₁_int : Integrable g₁ μ := h₁.congr hF₁_ae
  have hg₂_int : Integrable g₂ μ := h₂.congr hF₂_ae
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then g₁ (p.1 - p.2) * g₂ p.2 else 0
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hK_meas : Measurable K :=
    Measurable.ite hS ((hg₁_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg₂_meas.comp measurable_snd)) measurable_const
  have hshift : ∀ s : ℝ, (IntegrableOn (fun t ↦ g₁ (t - s)) (Ioi s)) ∧
      (∫ t in Ioi s, g₁ (t - s) = ∫ r in Ioi 0, g₁ r) ∧
      (∫ t in Ioi s, ‖g₁ (t - s)‖ = ∫ r in Ioi 0, ‖g₁ r‖) := by
    intro s
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - s) volume volume :=
      measurePreserving_sub_right volume s
    have hemb : MeasurableEmbedding (fun t : ℝ ↦ t - s) :=
      (Homeomorph.subRight s).measurableEmbedding
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' Ioi 0 = Ioi s := by ext t; simp
    refine ⟨?_, ?_, ?_⟩
    · have hi := (hmp.integrableOn_comp_preimage hemb).mpr hg₁_int
      rwa [hpre] at hi
    · have hi := hmp.setIntegral_preimage_emb hemb g₁ (Ioi 0)
      rwa [hpre] at hi
    · have hi := hmp.setIntegral_preimage_emb hemb (fun r ↦ ‖g₁ r‖) (Ioi 0)
      rwa [hpre] at hi
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hint_s : Integrable ((Ioi s).indicator fun t ↦ g₁ (t - s) * g₂ s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hshift s).1.mul_const (g₂ s)
      refine hint_s.congr (ae_restrict_of_ae (Eventually.of_forall fun t ↦ ?_))
      dsimp only [K]; split_ifs with hst
      · rw [indicator_of_mem hst]
      · rw [indicator_of_notMem hst]
    · have hdom : Integrable (fun s ↦ (∫ r in Ioi 0, ‖g₁ r‖) * ‖g₂ s‖) μ :=
        hg₂_int.norm.const_mul _
      refine hdom.mono'
        (hK_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hslice : (fun t ↦ ‖K (t, s)‖) =
          (Ioi s).indicator (fun t ↦ ‖g₁ (t - s)‖ * ‖g₂ s‖) := by
        ext t; dsimp only [K]; split_ifs with hst
        · rw [indicator_of_mem hst, norm_mul]
        · rw [indicator_of_notMem hst, norm_zero]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t, ‖K (t, s)‖ ∂μ) = ∫ t in Ioi s, ‖g₁ (t - s)‖ * ‖g₂ s‖ by
          rw [hslice, integral_indicator measurableSet_Ioi,
            Measure.restrict_restrict_of_subset hsub],
        integral_mul_const, (hshift s).2.2]
  have hslice_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) = ∫ s, K (t, s) ∂μ := by
    intro t _
    have hsub : Ioo 0 t ⊆ Ioi 0 := Ioo_subset_Ioi_self
    have hmp_t : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
      Measure.measurePreserving_sub_left volume t
    have hF₁_t : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₁ (t - s) = g₁ (t - s) := by
      let N : Set ℝ := {r | F₁ r ≠ g₁ r} ∩ Ioi 0
      have hN_zero : volume N = 0 := by
        have hae : μ {r | F₁ r ≠ g₁ r} = 0 := ae_iff.mp hF₁_ae
        rwa [Measure.restrict_apply' measurableSet_Ioi] at hae
      have hpre_zero : volume ((fun s : ℝ ↦ t - s) ⁻¹' N) = 0 := by
        rw [hmp_t.measure_preimage (NullMeasurableSet.of_null hN_zero), hN_zero]
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null ?_ hpre_zero
      intro s hs
      exact ⟨hs.1, sub_pos.mpr hs.2.2⟩
    have hF₂_t : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₂ s = g₂ s :=
      ae_restrict_of_ae_restrict_of_subset hsub hF₂_ae
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₁ (t - s) * F₂ s = g₁ (t - s) * g₂ s :=
      hF₁_t.mp (hF₂_t.mono fun s hs₂ hs₁ ↦ by rw [hs₁, hs₂])
    have hind : ∫ s, K (t, s) ∂μ = ∫ s in Ioo 0 t, g₁ (t - s) * g₂ s := by
      have hK_ind : (fun s ↦ K (t, s)) =ᵐ[μ]
          (Ioo 0 t).indicator (fun s ↦ g₁ (t - s) * g₂ s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        dsimp only [K]; split_ifs with hst
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨hs, hst⟩)]
        · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hst h.2)]
      rw [integral_congr_ae hK_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub]
    rw [integral_congr_ae hae, hind]
  refine ⟨?_, ?_⟩
  · exact hK_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hslice_eq t ht).symm)
  · have hswap : ∫ t, (∫ s, K (t, s) ∂μ) ∂μ = ∫ s, (∫ t, K (t, s) ∂μ) ∂μ :=
      integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int
    have hcongr_t : ∫ t in Ioi 0, (∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) =
        ∫ t, (∫ s, K (t, s) ∂μ) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi hslice_eq
    have hrhs_s : ∀ᵐ s ∂μ, (∫ t, K (t, s) ∂μ) = (∫ r in Ioi 0, F₁ r) * F₂ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hF₂_ae] with s (hs : 0 < s) hs₂
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hK_ind : (fun t ↦ K (t, s)) = (Ioi s).indicator (fun t ↦ g₁ (t - s) * g₂ s) := by
        ext t; dsimp only [K]; split_ifs with hst
        · rw [indicator_of_mem hst]
        · rw [indicator_of_notMem hst]
      rw [hK_ind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, (hshift s).2.1, ← integral_congr_ae hF₁_ae, ← hs₂, mul_comm]
    rw [hcongr_t, hswap, integral_congr_ae hrhs_s, integral_const_mul]

private lemma integral_Ioi_exp_neg_mul_deriv_eq_aux {g : ℝ → ℝ} {r : ℝ}
    (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg : IntegrableOn (fun x ↦ Real.exp (-(r * x)) * g x) (Ioi 0))
    (hg' : IntegrableOn (fun x ↦ Real.exp (-(r * x)) * deriv g x) (Ioi 0)) :
    ∫ x in Ioi 0, Real.exp (-(r * x)) * deriv g x =
      r * (∫ x in Ioi 0, Real.exp (-(r * x)) * g x) - g 0 := by
  let e : ℝ → ℝ := fun x ↦ Real.exp (-(r * x))
  let e' : ℝ → ℝ := fun x ↦ -r * Real.exp (-(r * x))
  have he_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt e (e' x) x := fun x _ ↦ by
    have hd := ((hasDerivAt_id' x).const_mul (-r)).exp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp only [e]; ring_nf
    · dsimp only [e']; rw [neg_mul]; ring
  have hg_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (deriv g x) x := fun x hx ↦
    (hg_diff x (mem_Ioi.mp hx)).hasDerivAt
  have he'g_int : IntegrableOn (fun x ↦ e' x * g x) (Ioi 0) :=
    (hg.const_mul (-r)).congr (Eventually.of_forall fun x ↦ by dsimp only [e']; ring)
  have htop : Tendsto (fun x ↦ e x * g x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun x hx ↦ (he_deriv x hx).mul (hg_deriv x hx)) (he'g_int.add hg') hg
  have hzero : Tendsto (fun x ↦ e x * g x) (𝓝[>] 0) (𝓝 (g 0)) := by
    have he0 : Tendsto e (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
      simpa [e] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hg_cont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa only [one_mul] using he0.mul hg0
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul he_deriv hg_deriv hg' he'g_int hzero htop
  rw [hibp, zero_sub]
  have heq : ∫ x in Ioi 0, e' x * g x = -r * ∫ x in Ioi 0, Real.exp (-(r * x)) * g x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by dsimp only [e']; ring
  rw [heq]
  ring

private lemma continuousOn_conv_bernsteinTail_aux {a T : ℝ} {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) {w : ℝ → ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn w (Icc 0 T)) :
    ContinuousOn (fun τ ↦ ∫ s in Ioc 0 τ, w (τ - s) * bernsteinTail a ν s) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | _
  · simp [continuousOn_singleton]
  · let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
    have hmem : ∀ t, clamp t ∈ Icc 0 T := fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    let wext : ℝ → ℝ := fun t ↦ w (clamp t)
    have hwext_cont : Continuous wext :=
      hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
    have hwext_eq : EqOn wext w (Icc 0 T) := fun t ht ↦ by
      simp [wext, clamp, min_eq_right ht.2, max_eq_right ht.1]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    have hM_nn : 0 ≤ M := (norm_nonneg (w 0)).trans (hM 0 ⟨le_rfl, hT⟩)
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let F : ℝ → ℝ → ℝ := fun τ s ↦
      (Ioc 0 τ).indicator (fun s ↦ wext (τ - s) * bernsteinTail a ν s) s
    have hdom : Integrable (fun s ↦ M * |bernsteinTail a ν s|) μ :=
      (integrableOn_bernsteinTail_Ioc a hν T).norm.const_mul M
    have hcont : Continuous fun τ ↦ ∫ s, F τ s ∂μ := by
      rw [continuous_iff_continuousAt]; intro τ₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun τ ↦ AEStronglyMeasurable.indicator
          ((hwext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (aestronglyMeasurable_bernsteinTail a ν μ)) measurableSet_Ioc
      · refine Eventually.of_forall fun τ ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        by_cases hsτ : s ∈ Ioc 0 τ
        · simp only [F, indicator_of_mem hsτ, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [wext, Real.norm_eq_abs] using hM (clamp (τ - s)) (hmem _)) (abs_nonneg _)
        · simp only [F, indicator_of_notMem hsτ, norm_zero]
          exact mul_nonneg hM_nn (abs_nonneg _)
      · have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ₀ := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have h_lim : ContinuousAt (fun τ ↦ wext (τ - s) * bernsteinTail a ν s) τ₀ :=
            (hwext_cont.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
              continuousAt_const
          refine h_lim.congr ?_
          filter_upwards [Ioi_mem_nhds hlt] with τ hτ
          dsimp only [F]; rw [indicator_of_mem (s := Ioc 0 τ) ⟨hs.1, (mem_Ioi.mp hτ).le⟩]
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [Iio_mem_nhds hgt] with τ hτ
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioc 0 τ) fun h ↦ by linarith [h.2, mem_Iio.mp hτ]]
    refine hcont.continuousOn.congr fun τ hτ ↦ ?_
    have hsub : Ioc 0 τ ⊆ Ioc 0 T := Ioc_subset_Ioc_right hτ.2
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hwext_eq ⟨sub_nonneg.mpr hs.2, (sub_le_self τ hs.1.le).trans hτ.2⟩]

private lemma integrableOn_exp_neg_mul_bounded_Ici_aux {r C : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) :
    IntegrableOn (fun x ↦ Real.exp (-(r * x)) * g x) (Ioi 0) := by
  let gext : ℝ → ℝ := fun x ↦ g (max 0 x)
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hexp_int : IntegrableOn (fun x ↦ Real.exp (-(r * x)) * C) (Ioi 0) := by
    have h_base : IntegrableOn (fun x ↦ Real.exp (-r * x) * C) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const C
    exact h_base.congr_fun (fun x _ ↦ by simp only [neg_mul]) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.exp (-(r * x)) * gext x)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).mul hgext_cont).aestronglyMeasurable
  have hgext_int : IntegrableOn (fun x ↦ Real.exp (-(r * x)) * gext x) (Ioi 0) := by
    refine hexp_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [gext, max_eq_right hx.le] using hg_bdd x hx.le) (Real.exp_pos _).le
  exact hgext_int.congr_fun (fun x (hx : 0 < x) ↦ by simp [gext, max_eq_right hx.le])
    measurableSet_Ioi

section GenericExpMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Laplace transform under an exponential-horizon identity**: if `L : ℝ → Ω → ℝ` satisfies
`((expMeasure lam).prod P).map (fun p ↦ L p.1 p.2) = expMeasure (f lam)` for `f lam > 0`, and
`x ↦ exp (-f lam * x) * g x` is integrable on `(0, ∞)`, then `t ↦ exp (-lam * t) * 𝔼[g (L t)]`
is integrable on `(0, ∞)` and
`∫_0^∞ exp (-lam * t) 𝔼[g (L t)] dt = (f lam / lam) ∫_0^∞ exp (-f lam * x) g(x) dx`. -/
theorem integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure [IsProbabilityMeasure P]
    {L : ℝ → Ω → ℝ} {a b lam : ℝ} {ν : Measure ℝ≥0} (hlam : 0 < lam)
    (hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam)
    (hL_aem : AEMeasurable (fun p : ℝ × Ω ↦ L p.1 p.2) ((expMeasure lam).prod P))
    (hmap : ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ L p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam))
    {g : ℝ → ℝ} (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P) =
        (TauCeti.bernsteinLevyKhintchineExponent a b ν lam / lam) *
          ∫ x in Ioi 0,
            Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x := by
  let fx := TauCeti.bernsteinLevyKhintchineExponent a b ν lam
  have hExp := isProbabilityMeasure_expMeasure hlam
  have hg_exp : Integrable g (expMeasure fx) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hf_pos]
    have h_base : IntegrableOn (fun x ↦ fx * (Real.exp (-(fx * x)) * g x)) (Ioi 0) :=
      hg_int.const_mul fx
    exact h_base.congr_fun (fun x _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_Ioi
  have hprod_int : Integrable (fun p : ℝ × Ω ↦ g (L p.1 p.2)) ((expMeasure lam).prod P) :=
    (integrable_map_measure (by rw [hmap]; exact hg_exp.aestronglyMeasurable) hL_aem).mp
      (by rw [hmap]; exact hg_exp)
  have hint_outer : Integrable (fun t ↦ ∫ ω, g (L t ω) ∂P) (expMeasure lam) :=
    hprod_int.integral_prod_left
  have hint_Ioi : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P) (Ioi 0) := by
    rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam] at hint_outer
    have h_base : IntegrableOn
        (fun t ↦ lam⁻¹ * ((lam * Real.exp (-(lam * t))) • ∫ ω, g (L t ω) ∂P)) (Ioi 0) :=
      hint_outer.const_mul lam⁻¹
    exact h_base.congr_fun
      (fun t _ ↦ by simp only [smul_eq_mul]; field_simp [hlam.ne']) measurableSet_Ioi
  have heq_exp : ∫ t, (∫ ω, g (L t ω) ∂P) ∂expMeasure lam = ∫ x, g x ∂expMeasure fx := by
    rw [← integral_prod (fun p : ℝ × Ω ↦ g (L p.1 p.2)) hprod_int,
      ← hmap, integral_map hL_aem (by rw [hmap]; exact hg_exp.aestronglyMeasurable)]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hf_pos] at heq_exp
  have hscale_L : ∫ t in Ioi 0, (lam * Real.exp (-(lam * t))) • ∫ ω, g (L t ω) ∂P =
      lam * ∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp only [smul_eq_mul]; ring
  have hscale_R : ∫ x in Ioi 0, (fx * Real.exp (-(fx * x))) • g x =
      fx * ∫ x in Ioi 0, Real.exp (-(fx * x)) * g x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [smul_eq_mul]; ring
  rw [hscale_L, hscale_R] at heq_exp
  refine ⟨hint_Ioi, ?_⟩
  calc ∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P
      = lam⁻¹ * (lam * ∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P) := by
        field_simp [hlam.ne']
    _ = (fx / lam) * ∫ x in Ioi 0, Real.exp (-(fx * x)) * g x := by
        rw [heq_exp]; ring

/-- **Laplace-IBP identity under an exponential-horizon identity**: for `g` continuous at `0⁺`
and differentiable on `(0, ∞)` with exponentially integrable `g` and `g'` at rate `f lam`,
`∫_0^∞ exp (-lam * t) 𝔼[g' (L t)] dt =
  f lam ∫_0^∞ exp (-lam * t) 𝔼[g (L t)] dt - (f lam / lam) g 0`. -/
theorem integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure [IsProbabilityMeasure P]
    {L : ℝ → Ω → ℝ} {a b lam : ℝ} {ν : Measure ℝ≥0} (hlam : 0 < lam)
    (hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam)
    (hL_aem : AEMeasurable (fun p : ℝ × Ω ↦ L p.1 p.2) ((expMeasure lam).prod P))
    (hmap : ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ L p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam))
    {g : ℝ → ℝ} (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0))
    (hg'_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * deriv g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ ω, deriv g (L t ω) ∂P) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, deriv g (L t ω) ∂P) =
        TauCeti.bernsteinLevyKhintchineExponent a b ν lam *
            (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (L t ω) ∂P) -
          (TauCeti.bernsteinLevyKhintchineExponent a b ν lam / lam) * g 0 := by
  have hg := integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hlam hf_pos hL_aem hmap
    hg_int
  have hg' := integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hlam hf_pos hL_aem hmap
    hg'_int
  refine ⟨hg'.1, ?_⟩
  rw [hg'.2, integral_Ioi_exp_neg_mul_deriv_eq_aux hg_cont hg_diff hg_int hg'_int, hg.2]
  field_simp [hlam.ne']

/-- **Unconditional Volterra time-change equation under an exponential-horizon identity**: for any
nontrivial Bernstein triplet `(a, b, ν)` and process `L` satisfying the exponential-horizon identity
for `lam ≥ s₀`, if `t ↦ 𝔼[g (L t)]` and `t ↦ 𝔼[g' (L t)]` are continuous on `[0, ∞)` with
`𝔼[g (L 0)] = g 0` and exponential integrability at `f s₀`, then for every `t ≥ 0`,
`b (𝔼[g (L t)] - g 0) + ∫_{(0, t]} (𝔼[g (L (t - s))] - g 0) ν_f(s) ds = ∫_{(0, t]} 𝔼[g' (L s)] ds`.
-/
theorem integral_bernsteinTail_expectation_eq_of_map_prod_expMeasure [IsProbabilityMeasure P]
    {L : ℝ → Ω → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) (hne : 0 < a ∨ 0 < b ∨ ν (Ioi 0) ≠ 0)
    (hs₀ : 0 < s₀)
    (hL_aem : ∀ lam ≥ s₀, AEMeasurable (fun p : ℝ × Ω ↦ L p.1 p.2) ((expMeasure lam).prod P))
    (hmap : ∀ lam ≥ s₀, ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ L p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam))
    {g : ℝ → ℝ} (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hu0 : ∫ ω, g (L 0 ω) ∂P = g 0)
    (hu_cont : ContinuousOn (fun t ↦ ∫ ω, g (L t ω) ∂P) (Ici 0))
    (hv_cont : ContinuousOn (fun t ↦ ∫ ω, deriv g (L t ω) ∂P) (Ici 0))
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ * x)) * g x) (Ioi 0))
    (hg'_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ * x)) * deriv g x) (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    b * ((∫ ω, g (L t ω) ∂P) - g 0) +
        ∫ s in Ioc 0 t, ((∫ ω, g (L (t - s) ω) ∂P) - g 0) * bernsteinTail a ν s =
      ∫ s in Ioc 0 t, ∫ ω, deriv g (L s ω) ∂P := by
  let u : ℝ → ℝ := fun r ↦ ∫ ω, g (L r ω) ∂P
  let v : ℝ → ℝ := fun r ↦ ∫ ω, deriv g (L r ω) ∂P
  let LHS : ℝ → ℝ := fun r ↦ b * (u r - g 0) +
    ∫ s in Ioc 0 r, (u (r - s) - g 0) * bernsteinTail a ν s
  let RHS : ℝ → ℝ := fun r ↦ ∫ s in Ioc 0 r, v s
  have hLHS_cont : ContinuousOn LHS (Ici 0) := by
    intro r₀ (hr₀ : 0 ≤ r₀)
    let T : ℝ := r₀ + 1
    have hT0 : 0 ≤ T := by linarith
    have hw_cont : ContinuousOn (fun r ↦ u r - g 0) (Icc 0 T) :=
      (hu_cont.mono Icc_subset_Ici_self).sub continuousOn_const
    have hconv_cont := continuousOn_conv_bernsteinTail_aux (a := a) hν hT0 hw_cont
    have htot : ContinuousOn LHS (Icc 0 T) := (hw_cont.const_mul b).add hconv_cont
    have hnhds : Icc 0 T ∈ 𝓝[Ici 0] r₀ := by
      refine mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr (lt_add_one r₀), ?_⟩
      intro y hy; exact ⟨hy.2, hy.1.le⟩
    exact (htot r₀ ⟨hr₀, by linarith⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))
  have hRHS_cont : ContinuousOn RHS (Ici 0) := by
    intro r₀ (hr₀ : 0 ≤ r₀)
    let T : ℝ := r₀ + 1
    let clamp : ℝ → ℝ := fun r ↦ max 0 (min T r)
    have hmem : ∀ r, clamp r ∈ Ici 0 := fun r ↦ le_max_left _ _
    let vext : ℝ → ℝ := fun r ↦ v (clamp r)
    have hvext_cont : Continuous vext :=
      hv_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
    have hc : Continuous fun r ↦ ∫ s in (0 : ℝ)..r, vext s :=
      intervalIntegral.continuous_primitive (fun a b ↦ hvext_cont.intervalIntegrable a b) 0
    have hcongr : ContinuousOn RHS (Icc 0 T) := by
      refine hc.continuousOn.congr fun r hr ↦ ?_
      dsimp only [RHS]
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp [vext, clamp, min_eq_right (hs.2.le.trans hr.2), max_eq_right hs.1.le]
    have hnhds : Icc 0 T ∈ 𝓝[Ici 0] r₀ := by
      refine mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr (lt_add_one r₀), ?_⟩
      intro y hy; exact ⟨hy.2, hy.1.le⟩
    exact (hcongr r₀ ⟨hr₀, by linarith⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))
  have hstep : ∀ lam ≥ s₀,
      IntegrableOn (fun r ↦ Real.exp (-(lam * r)) * LHS r) (Ioi 0) ∧
      IntegrableOn (fun r ↦ Real.exp (-(lam * r)) * RHS r) (Ioi 0) ∧
      (∫ r in Ioi 0, Real.exp (-(lam * r)) * LHS r) =
        ∫ r in Ioi 0, Real.exp (-(lam * r)) * RHS r := by
    intro lam hlam_ge
    have hlam : 0 < lam := hs₀.trans_le hlam_ge
    have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam :=
      bernsteinLevyKhintchineExponent_pos ha hb hν hne hlam
    have hf_le : TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ ≤
        TauCeti.bernsteinLevyKhintchineExponent a b ν lam :=
      bernsteinLevyKhintchineExponent_monotoneOn hb hν hs₀.le (hs₀.le.trans hlam_ge) hlam_ge
    have hg_int_lam : IntegrableOn (fun x ↦
        Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_le hg_int hf_le
    have hg'_int_lam : IntegrableOn (fun x ↦
        Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * deriv g x) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_le hg'_int hf_le
    have hu_lap := integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hlam hf_pos
      (hL_aem lam hlam_ge) (hmap lam hlam_ge) hg_int_lam
    have hv_lap := integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure hlam hf_pos
      (hL_aem lam hlam_ge) (hmap lam hlam_ge) hg_cont hg_diff hg_int_lam hg'_int_lam
    have hexp_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(lam * r))) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).congr_fun
        (fun r _ ↦ by simp only [neg_mul]) measurableSet_Ioi
    have hexp_val : ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r)) = 1 / lam := by
      have h := integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0
      simp only [mul_zero, Real.exp_zero] at h
      calc ∫ r in Ioi (0 : ℝ), Real.exp (-(lam * r))
          = ∫ r in Ioi (0 : ℝ), Real.exp (-lam * r) :=
            setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring_nf
        _ = -1 / -lam := h
        _ = 1 / lam := by ring
    have hw_int : IntegrableOn (fun r ↦ Real.exp (-(lam * r)) * (u r - g 0)) (Ioi 0) :=
      (hu_lap.1.sub (hexp_int.mul_const (g 0))).congr_fun
        (fun r _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hw_val : ∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0) =
        (∫ r in Ioi 0, Real.exp (-(lam * r)) * u r) - g 0 / lam := by
      rw [show (fun r ↦ Real.exp (-(lam * r)) * (u r - g 0)) =
          fun r ↦ Real.exp (-(lam * r)) * u r - Real.exp (-(lam * r)) * g 0 from
          funext fun _ ↦ by ring,
        integral_sub hu_lap.1 (hexp_int.mul_const (g 0)), integral_mul_const, hexp_val]
      ring
    have hconv_L := integrableOn_and_integral_Ioi_conv_aux hw_int
      (integrableOn_exp_neg_mul_bernsteinTail a hν hlam)
    have hconv_R := integrableOn_and_integral_Ioi_conv_aux hexp_int hv_lap.1
    have hLHS_int : IntegrableOn (fun r ↦ Real.exp (-(lam * r)) * LHS r) (Ioi 0) := by
      have h_base : IntegrableOn
          (fun r ↦ b * (Real.exp (-(lam * r)) * (u r - g 0)) +
            ∫ s in Ioo 0 r, Real.exp (-(lam * (r - s))) * (u (r - s) - g 0) *
              (Real.exp (-(lam * s)) * bernsteinTail a ν s)) (Ioi 0) :=
        (hw_int.const_mul b).add hconv_L.1
      refine h_base.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only [LHS]; rw [mul_add, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      congr 1
      · ring
      · refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [show Real.exp (-(lam * r)) =
            Real.exp (-(lam * (r - s))) * Real.exp (-(lam * s)) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
    have hRHS_int : IntegrableOn (fun r ↦ Real.exp (-(lam * r)) * RHS r) (Ioi 0) := by
      refine hconv_R.1.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
      dsimp only [RHS]; rw [integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [show Real.exp (-(lam * r)) =
          Real.exp (-(lam * (r - s))) * Real.exp (-(lam * s)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    refine ⟨hLHS_int, hRHS_int, ?_⟩
    have hLHS_eq : ∫ r in Ioi 0, Real.exp (-(lam * r)) * LHS r =
        b * (∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0)) +
          (∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0)) *
            ∫ s in Ioi 0, Real.exp (-(lam * s)) * bernsteinTail a ν s := by
      rw [← hconv_L.2, ← integral_const_mul,
        ← integral_add (hw_int.const_mul b) hconv_L.1]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [LHS]; rw [mul_add, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      congr 1
      · ring
      · refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [show Real.exp (-(lam * r)) =
            Real.exp (-(lam * (r - s))) * Real.exp (-(lam * s)) by
            rw [← Real.exp_add]; congr 1; ring]
        ring
    have hRHS_eq : ∫ r in Ioi 0, Real.exp (-(lam * r)) * RHS r =
        (1 / lam) * ∫ s in Ioi 0, Real.exp (-(lam * s)) * v s := by
      rw [← hexp_val, ← hconv_R.2]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [RHS]; rw [integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [show Real.exp (-(lam * r)) =
          Real.exp (-(lam * (r - s))) * Real.exp (-(lam * s)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
    have htail := laplace_bernsteinTail_eq a b hν hlam
    rw [hLHS_eq, hRHS_eq,
      show b * (∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0)) +
          (∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0)) *
            ∫ s in Ioi 0, Real.exp (-(lam * s)) * bernsteinTail a ν s =
        (b + ∫ s in Ioi 0, Real.exp (-(lam * s)) * bernsteinTail a ν s) *
          (∫ r in Ioi 0, Real.exp (-(lam * r)) * (u r - g 0)) by ring,
      show b + ∫ s in Ioi 0, Real.exp (-(lam * s)) * bernsteinTail a ν s =
        TauCeti.bernsteinLevyKhintchineExponent a b ν lam / lam by
        rw [← htail]; field_simp [hlam.ne'],
      hw_val, hv_lap.2]
    field_simp [hlam.ne']
    ring
  have hlerch := eq_of_laplace_eq_of_continuousOn (hLHS_cont.mono Ioi_subset_Ici_self)
    (hRHS_cont.mono Ioi_subset_Ici_self) (hstep s₀ le_rfl).1 (hstep s₀ le_rfl).2.1
    fun lam hlam ↦ (hstep lam hlam).2.2
  rcases eq_or_lt_of_le ht with rfl | htp
  · simp [hu0]
  · exact hlerch htp

/-- **Pointwise Caputo–Bernstein fractional equation under an exponential-horizon identity**: if
`u(t) = 𝔼[g (L t)]` has `ContinuousWithinAt u (Ici 0) 0`, `u 0 = g 0`,
`∀ t > 0, DifferentiableAt ℝ u t`, continuous `bernsteinCaputoDeriv a b ν u` and
`t ↦ 𝔼[g' (L t)]` on `(0, ∞)`, and `exp (-s₀ t) * u'(t) ∈ L^1(0, ∞)`, then
`bernsteinCaputoDeriv a b ν u t = 𝔼[g' (L t)]` for every `t > 0`. -/
theorem bernsteinCaputoDeriv_expectation_eq_of_map_prod_expMeasure [IsProbabilityMeasure P]
    {L : ℝ → Ω → ℝ} {a b s₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) (hne : 0 < a ∨ 0 < b ∨ ν (Ioi 0) ≠ 0)
    (hs₀ : 0 < s₀)
    (hL_aem : ∀ lam ≥ s₀, AEMeasurable (fun p : ℝ × Ω ↦ L p.1 p.2) ((expMeasure lam).prod P))
    (hmap : ∀ lam ≥ s₀, ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ L p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent a b ν lam))
    {g : ℝ → ℝ} (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hu0 : ∫ ω, g (L 0 ω) ∂P = g 0)
    (hu_cont : ContinuousWithinAt (fun t ↦ ∫ ω, g (L t ω) ∂P) (Ici 0) 0)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ (fun r ↦ ∫ ω, g (L r ω) ∂P) t)
    (hu'_int : IntegrableOn
      (fun t ↦ Real.exp (-(s₀ * t)) * deriv (fun r ↦ ∫ ω, g (L r ω) ∂P) t) (Ioi 0))
    (hD_cont : ContinuousOn
      (bernsteinCaputoDeriv a b ν (fun r ↦ ∫ ω, g (L r ω) ∂P)) (Ioi 0))
    (hv_cont : ContinuousOn (fun t ↦ ∫ ω, deriv g (L t ω) ∂P) (Ioi 0))
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ * x)) * g x) (Ioi 0))
    (hg'_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ * x)) * deriv g x) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν (fun r ↦ ∫ ω, g (L r ω) ∂P) t =
      ∫ ω, deriv g (L t ω) ∂P := by
  let u : ℝ → ℝ := fun r ↦ ∫ ω, g (L r ω) ∂P
  let v : ℝ → ℝ := fun r ↦ ∫ ω, deriv g (L r ω) ∂P
  have hf_pos₀ : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ :=
    bernsteinLevyKhintchineExponent_pos ha hb hν hne hs₀
  have hu_lap₀ := integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hs₀ hf_pos₀
    (hL_aem s₀ le_rfl) (hmap s₀ le_rfl) hg_int
  have hv_lap₀ := integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure hs₀ hf_pos₀
    (hL_aem s₀ le_rfl) (hmap s₀ le_rfl) hg_cont hg_diff hg_int hg'_int
  have hD_int₀ : IntegrableOn (fun r ↦ Real.exp (-(s₀ * r)) * bernsteinCaputoDeriv a b ν u r)
      (Ioi 0) :=
    integrableOn_exp_neg_mul_bernsteinCaputoDeriv a b hν hs₀ hu'_int
  refine eq_of_laplace_eq_of_continuousOn hD_cont hv_cont hD_int₀ hv_lap₀.1 (fun lam hlam_ge ↦ ?_)
    ht
  have hlam : 0 < lam := hs₀.trans_le hlam_ge
  have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam :=
    bernsteinLevyKhintchineExponent_pos ha hb hν hne hlam
  have hf_le : TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ ≤
      TauCeti.bernsteinLevyKhintchineExponent a b ν lam :=
    bernsteinLevyKhintchineExponent_monotoneOn hb hν hs₀.le (hs₀.le.trans hlam_ge) hlam_ge
  have hg_int_lam : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le hg_int hf_le
  have hg'_int_lam : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * deriv g x) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le hg'_int hf_le
  have hu_int_lam := integrableOn_exp_neg_mul_of_le hu_lap₀.1 hlam_ge
  have hu'_int_lam := integrableOn_exp_neg_mul_of_le hu'_int hlam_ge
  rw [laplace_bernsteinCaputoDeriv a b hν hlam hu_cont hu_diff hu_int_lam hu'_int_lam, hu0]
  exact (integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure hlam hf_pos
    (hL_aem lam hlam_ge) (hmap lam hlam_ge) hg_cont hg_diff hg_int_lam hg'_int_lam).2.symm

end GenericExpMeasure

section BernsteinInverseSpecializations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → Ω → ℝ}

private lemma continuousOn_expectation_comp_inverseSubordinator_aux {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) :
    ContinuousOn (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P) (Ici 0) := by
  let gext : ℝ → ℝ := fun x ↦ g (max 0 x)
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hu_eq : (fun r ↦ ∫ ω, gext (inverseSubordinator H r ω) ∂P) =
      (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P) := funext fun r ↦ by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [gext, max_eq_right (inverseSubordinator_nonneg H r ω)]
  exact hu_eq ▸ hH.continuousOn_integral_comp_inverseSubordinator hne hgext_cont.stronglyMeasurable
    hgext_cont.continuousOn fun x hx ↦ by simpa [gext, max_eq_right hx] using hg_bdd x hx

private lemma continuousOn_expectation_comp_killedInverseSubordinator_aux {a b : ℝ} (ha : 0 < a)
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) :
    ContinuousOn (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P) (Ici 0) := by
  have hae_pos : ∀ᵐ ω ∂P, 0 < ζ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ
  let gext : ℝ → ℝ := fun x ↦ g (max 0 x)
  have hgext_cont : Continuous gext :=
    hg_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hu_eq : (fun r ↦ ∫ ω, gext (killedInverseSubordinator H ζ r ω) ∂P) =
      (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P) := funext fun r ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with ω hω
    dsimp only [gext]
    rw [killedInverseSubordinator_apply,
      max_eq_right (le_min (inverseSubordinator_nonneg H r ω) hω.le)]
  exact hu_eq ▸ hH.continuousOn_integral_comp_killedInverseSubordinator ha hne hζ
    hgext_cont.stronglyMeasurable hgext_cont.continuousOn
    fun x hx ↦ by simpa [gext, max_eq_right hx] using hg_bdd x hx

/-- Unilateral Laplace transform of `t ↦ 𝔼[g (inverseSubordinator H t)]`. -/
theorem HasBernsteinSubordinatorLaw.integral_exp_neg_mul_expectation_eq {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam * x)) * g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ ω, g (inverseSubordinator H t ω) ∂P) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (inverseSubordinator H t ω) ∂P) =
        (TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam / lam) *
          ∫ x in Ioi 0,
            Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam * x)) * g x :=
  have := hH.1.isLevyProcess.isProbabilityMeasure
  integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hlam
    (bernsteinLevyKhintchineExponent_pos le_rfl hH.2.1 hH.2.2.1 (Or.inr hne) hlam)
    hH.1.measurable_uncurry_inverseSubordinator.aemeasurable
    (hH.map_prod_expMeasure_inverseSubordinator hne hlam) hg_int

/-- Unilateral Laplace transform of `t ↦ 𝔼[g' (inverseSubordinator H t)]`. -/
theorem HasBernsteinSubordinatorLaw.integral_exp_neg_mul_expectation_eq_deriv {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ} (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam * x)) * g x) (Ioi 0))
    (hg'_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam * x)) * deriv g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ ω, deriv g (inverseSubordinator H t ω) ∂P)
        (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, deriv g (inverseSubordinator H t ω) ∂P) =
        TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam *
            (∫ t in Ioi 0, Real.exp (-(lam * t)) * ∫ ω, g (inverseSubordinator H t ω) ∂P) -
          (TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam / lam) * g 0 :=
  have := hH.1.isLevyProcess.isProbabilityMeasure
  integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure hlam
    (bernsteinLevyKhintchineExponent_pos le_rfl hH.2.1 hH.2.2.1 (Or.inr hne) hlam)
    hH.1.measurable_uncurry_inverseSubordinator.aemeasurable
    (hH.map_prod_expMeasure_inverseSubordinator hne hlam) hg_cont hg_diff hg_int hg'_int

/-- **Unconditional Volterra time-change equation for inverse Bernstein subordinators**:
under `0 < b ∨ ν (Ioi 0) = ⊤`, for any `g` continuous on `[0, ∞)` and differentiable on `(0, ∞)`
with `g` and `deriv g` continuous and uniformly bounded on `[0, ∞)`,
`b (𝔼[g (L t)] - g 0) + ∫_{(0, t]} (𝔼[g (L (t - s))] - g 0) ν_f(s) ds =
∫_{(0, t]} 𝔼[g' (L s)] ds` holds for every `t ≥ 0` without assuming differentiability of
`t ↦ 𝔼[g (L t)]`. -/
theorem HasBernsteinSubordinatorLaw.integral_bernsteinTail_expectation_eq {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0))
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x) (hg'_cont : ContinuousOn (deriv g) (Ici 0))
    {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) (hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    b * ((∫ ω, g (inverseSubordinator H t ω) ∂P) - g 0) +
        ∫ s in Ioc 0 t,
          ((∫ ω, g (inverseSubordinator H (t - s) ω) ∂P) - g 0) * bernsteinTail 0 ν s =
      ∫ s in Ioc 0 t, ∫ ω, deriv g (inverseSubordinator H s ω) ∂P := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  have hf1_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1 :=
    bernsteinLevyKhintchineExponent_pos le_rfl hH.2.1 hH.2.2.1 (Or.inr hne') one_pos
  have hu_cont := continuousOn_expectation_comp_inverseSubordinator_aux hH hne hg_cont hg_bdd
  have hv_cont := continuousOn_expectation_comp_inverseSubordinator_aux hH hne hg'_cont hg'_bdd
  exact integral_bernsteinTail_expectation_eq_of_map_prod_expMeasure le_rfl hH.2.1 hH.2.2.1
    (Or.inr hne') one_pos
    (fun _ _ ↦ hH.1.measurable_uncurry_inverseSubordinator.aemeasurable)
    (fun lam hlam ↦ hH.map_prod_expMeasure_inverseSubordinator hne' (one_pos.trans_le hlam))
    (hg_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hg_diff
    (integral_comp_inverseSubordinator_zero g hH.1.isLevyProcess.zero_apply)
    hu_cont hv_cont
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf1_pos hg_cont hg_bdd)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf1_pos hg'_cont hg'_bdd)
    ht

/-- **Pointwise Caputo–Bernstein equation for inverse Bernstein subordinators**: if moreover
`u(t) = 𝔼[g (inverseSubordinator H t)]` is differentiable on `(0, ∞)` with exponentially
integrable derivative and continuous `bernsteinCaputoDeriv 0 b ν u` on `(0, ∞)`, then
`(mathcal{D}_t^f u)(t) = 𝔼[g' (inverseSubordinator H t)]` for every `t > 0`. -/
theorem HasBernsteinSubordinatorLaw.bernsteinCaputoDeriv_expectation_eq {b s₀ : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Ici 0))
    {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) (hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ C)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P) t)
    (hu'_int : IntegrableOn
      (fun t ↦ Real.exp (-(s₀ * t)) *
        deriv (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P) t) (Ioi 0))
    (hD_cont : ContinuousOn
      (bernsteinCaputoDeriv 0 b ν (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv 0 b ν (fun r ↦ ∫ ω, g (inverseSubordinator H r ω) ∂P) t =
      ∫ ω, deriv g (inverseSubordinator H t ω) ∂P := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν s₀ :=
    bernsteinLevyKhintchineExponent_pos le_rfl hH.2.1 hH.2.2.1 (Or.inr hne') hs₀
  have hu_cont := continuousOn_expectation_comp_inverseSubordinator_aux hH hne hg_cont hg_bdd
  have hv_cont := continuousOn_expectation_comp_inverseSubordinator_aux hH hne hg'_cont hg'_bdd
  exact bernsteinCaputoDeriv_expectation_eq_of_map_prod_expMeasure le_rfl hH.2.1 hH.2.2.1
    (Or.inr hne') hs₀
    (fun _ _ ↦ hH.1.measurable_uncurry_inverseSubordinator.aemeasurable)
    (fun lam hlam ↦ hH.map_prod_expMeasure_inverseSubordinator hne' (hs₀.trans_le hlam))
    (hg_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hg_diff
    (integral_comp_inverseSubordinator_zero g hH.1.isLevyProcess.zero_apply)
    (hu_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hu_diff hu'_int hD_cont
    (hv_cont.mono Ioi_subset_Ici_self)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf_pos hg_cont hg_bdd)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf_pos hg'_cont hg'_bdd)
    ht

/-- Unilateral Laplace transform of `t ↦ 𝔼[g (killedInverseSubordinator H ζ t)]`. -/
theorem HasBernsteinSubordinatorLaw.integral_exp_neg_mul_expectation_killed_eq
    {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ P) {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) *
        ∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) *
          ∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P) =
        (TauCeti.bernsteinLevyKhintchineExponent a b ν lam / lam) *
          ∫ x in Ioi 0,
            Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x :=
  have := hH.1.isLevyProcess.isProbabilityMeasure
  integral_exp_neg_mul_expectation_eq_of_map_prod_expMeasure hlam
    (bernsteinLevyKhintchineExponent_pos ha.le hH.2.1 hH.2.2.1 (Or.inl ha) hlam)
    (hH.1.aemeasurable_uncurry_killedInverseSubordinator hζ.aemeasurable)
    (hH.map_prod_expMeasure_killedInverseSubordinator ha hne hζ hind hlam) hg_int

/-- Unilateral Laplace transform of `t ↦ 𝔼[g' (killedInverseSubordinator H ζ t)]`. -/
theorem HasBernsteinSubordinatorLaw.integral_exp_neg_mul_expectation_killed_eq_deriv
    {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ P) {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg_cont : ContinuousWithinAt g (Ici 0) 0)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * g x) (Ioi 0))
    (hg'_int : IntegrableOn (fun x ↦
      Real.exp (-(TauCeti.bernsteinLevyKhintchineExponent a b ν lam * x)) * deriv g x) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(lam * t)) *
        ∫ ω, deriv g (killedInverseSubordinator H ζ t ω) ∂P) (Ioi 0) ∧
      (∫ t in Ioi 0, Real.exp (-(lam * t)) *
          ∫ ω, deriv g (killedInverseSubordinator H ζ t ω) ∂P) =
        TauCeti.bernsteinLevyKhintchineExponent a b ν lam *
            (∫ t in Ioi 0, Real.exp (-(lam * t)) *
              ∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P) -
          (TauCeti.bernsteinLevyKhintchineExponent a b ν lam / lam) * g 0 :=
  have := hH.1.isLevyProcess.isProbabilityMeasure
  integral_exp_neg_mul_expectation_deriv_eq_of_map_prod_expMeasure hlam
    (bernsteinLevyKhintchineExponent_pos ha.le hH.2.1 hH.2.2.1 (Or.inl ha) hlam)
    (hH.1.aemeasurable_uncurry_killedInverseSubordinator hζ.aemeasurable)
    (hH.map_prod_expMeasure_killedInverseSubordinator ha hne hζ hind hlam)
    hg_cont hg_diff hg_int hg'_int

/-- **Unconditional Volterra time-change equation for killed inverse Bernstein subordinators**:
for `a > 0`, `0 < b ∨ ν (Ioi 0) = ⊤`, independent `ζ ~ Exp(a)`, and bounded continuous `g, g'`
on `[0, ∞)`, `b (𝔼[g (L_k t)] - g 0) + ∫_{(0, t]} (𝔼[g (L_k (t - s))] - g 0) ν_f(s) ds =
∫_{(0, t]} 𝔼[g' (L_k s)] ds` for all `t ≥ 0`. -/
theorem HasBernsteinSubordinatorLaw.integral_bernsteinTail_expectation_killed_eq
    {a b : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ P) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Ici 0))
    {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) (hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    b * ((∫ ω, g (killedInverseSubordinator H ζ t ω) ∂P) - g 0) +
        ∫ s in Ioc 0 t,
          ((∫ ω, g (killedInverseSubordinator H ζ (t - s) ω) ∂P) - g 0) * bernsteinTail a ν s =
      ∫ s in Ioc 0 t, ∫ ω, deriv g (killedInverseSubordinator H ζ s ω) ∂P := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  have hf1_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν 1 :=
    bernsteinLevyKhintchineExponent_pos ha.le hH.2.1 hH.2.2.1 (Or.inl ha) one_pos
  have hae_pos : ∀ᵐ ω ∂P, 0 < ζ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ
  have hu_cont :=
    continuousOn_expectation_comp_killedInverseSubordinator_aux ha hH hne hζ hg_cont hg_bdd
  have hv_cont :=
    continuousOn_expectation_comp_killedInverseSubordinator_aux ha hH hne hζ hg'_cont hg'_bdd
  have hu0 : ∫ ω, g (killedInverseSubordinator H ζ 0 ω) ∂P = g 0 := by
    calc ∫ ω, g (killedInverseSubordinator H ζ 0 ω) ∂P
        = ∫ _ : Ω, g 0 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hae_pos] with ω hω
          rw [killedInverseSubordinator_zero (hH.1.isLevyProcess.zero_apply ω) hω.le]
      _ = g 0 := by simp
  exact integral_bernsteinTail_expectation_eq_of_map_prod_expMeasure ha.le hH.2.1 hH.2.2.1
    (Or.inl ha) one_pos
    (fun _ _ ↦ hH.1.aemeasurable_uncurry_killedInverseSubordinator hζ.aemeasurable)
    (fun lam hlam ↦
      hH.map_prod_expMeasure_killedInverseSubordinator ha hne' hζ hind (one_pos.trans_le hlam))
    (hg_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hg_diff hu0 hu_cont hv_cont
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf1_pos hg_cont hg_bdd)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf1_pos hg'_cont hg'_bdd)
    ht

/-- **Pointwise Caputo–Bernstein equation for killed inverse Bernstein subordinators**:
for `a > 0`, `0 < b ∨ ν (Ioi 0) = ⊤`, and independent `ζ ~ Exp(a)`, if
`u(t) = 𝔼[g (killedInverseSubordinator H ζ t)]` is differentiable on `(0, ∞)` with exponentially
integrable derivative and continuous `bernsteinCaputoDeriv a b ν u` on `(0, ∞)`, then
`(mathcal{D}_t^f u)(t) = 𝔼[g' (killedInverseSubordinator H ζ t)]` for every `t > 0`. -/
theorem HasBernsteinSubordinatorLaw.bernsteinCaputoDeriv_expectation_killed_eq
    {a b s₀ : ℝ} (ha : 0 < a) {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) (hs₀ : 0 < s₀) {ζ : Ω → ℝ} (hζ : HasLaw ζ (expMeasure a) P)
    (hind : ∀ t ≥ 0, IndepFun (inverseSubordinator H t) ζ P) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Ici 0))
    {C : ℝ} (hg_bdd : ∀ x ≥ 0, |g x| ≤ C) (hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ C)
    (hu_diff : ∀ t > 0,
      DifferentiableAt ℝ (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P) t)
    (hu'_int : IntegrableOn
      (fun t ↦ Real.exp (-(s₀ * t)) *
        deriv (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P) t) (Ioi 0))
    (hD_cont : ContinuousOn
      (bernsteinCaputoDeriv a b ν
        (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P)) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    bernsteinCaputoDeriv a b ν
        (fun r ↦ ∫ ω, g (killedInverseSubordinator H ζ r ω) ∂P) t =
      ∫ ω, deriv g (killedInverseSubordinator H ζ t ω) ∂P := by
  have := hH.1.isLevyProcess.isProbabilityMeasure
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent a b ν s₀ :=
    bernsteinLevyKhintchineExponent_pos ha.le hH.2.1 hH.2.2.1 (Or.inl ha) hs₀
  have hae_pos : ∀ᵐ ω ∂P, 0 < ζ ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hζ
  have hu_cont :=
    continuousOn_expectation_comp_killedInverseSubordinator_aux ha hH hne hζ hg_cont hg_bdd
  have hv_cont :=
    continuousOn_expectation_comp_killedInverseSubordinator_aux ha hH hne hζ hg'_cont hg'_bdd
  have hu0 : ∫ ω, g (killedInverseSubordinator H ζ 0 ω) ∂P = g 0 := by
    calc ∫ ω, g (killedInverseSubordinator H ζ 0 ω) ∂P
        = ∫ _ : Ω, g 0 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hae_pos] with ω hω
          rw [killedInverseSubordinator_zero (hH.1.isLevyProcess.zero_apply ω) hω.le]
      _ = g 0 := by simp
  exact bernsteinCaputoDeriv_expectation_eq_of_map_prod_expMeasure ha.le hH.2.1 hH.2.2.1
    (Or.inl ha) hs₀
    (fun _ _ ↦ hH.1.aemeasurable_uncurry_killedInverseSubordinator hζ.aemeasurable)
    (fun lam hlam ↦
      hH.map_prod_expMeasure_killedInverseSubordinator ha hne' hζ hind (hs₀.trans_le hlam))
    (hg_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hg_diff hu0
    (hu_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hu_diff hu'_int hD_cont
    (hv_cont.mono Ioi_subset_Ici_self)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf_pos hg_cont hg_bdd)
    (integrableOn_exp_neg_mul_bounded_Ici_aux hf_pos hg'_cont hg'_bdd)
    ht

end BernsteinInverseSpecializations

/-! ### Concrete Fractional-Stable and Killed-Drift Witnesses -/

section Witnesses

/-- Positive `1/2`-stable inverse subordinator witness (`b = 0`,
`ν = alphaStableBernsteinMeasure (1 / 2)`): constructs a canonical infinite-activity inverse
subordinator satisfying `ae_continuousOn_inverseSubordinator`, the exponential-horizon law
`Exp(lam ^ (1/2))`, and the Volterra fractional integral equation for `g(x) = exp (-x)`. -/
theorem exists_hasBernsteinSubordinatorLaw_half_stable_volterra :
    let ν := alphaStableBernsteinMeasure (1 / 2)
    let Q := ν.map ((↑) : ℝ≥0 → ℝ)
    let _ : SigmaFinite Q := sigmaFinite_map_coe_of_isBernsteinLevyMeasure
      (isBernsteinLevyMeasure_alphaStableBernsteinMeasure (by norm_num) (by norm_num))
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
    let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun t ω ↦ prmSubordinator Q t ω + 0 * t
    HasBernsteinSubordinatorLaw P H 0 ν ∧ ν (Ioi 0) = ⊤ ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ inverseSubordinator H t ω) (Ici 0)) ∧
      (∀ {lam : ℝ}, 0 < lam →
        ((expMeasure lam).prod P).map
            (fun p : ℝ × Measure (ℝ × ℝ) ↦ inverseSubordinator H p.1 p.2) =
          expMeasure (lam ^ (1 / 2 : ℝ))) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        ∫ s in Ioc 0 t,
          ((∫ ω, Real.exp (-inverseSubordinator H (t - s) ω) ∂P) - 1) *
            (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
          ∫ s in Ioc 0 t, ∫ ω, -Real.exp (-inverseSubordinator H s ω) ∂P) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hν : TauCeti.IsBernsteinLevyMeasure (alphaStableBernsteinMeasure (1 / 2)) :=
    isBernsteinLevyMeasure_alphaStableBernsteinMeasure hα0 hα1
  let ν := alphaStableBernsteinMeasure (1 / 2)
  let Q := ν.map ((↑) : ℝ≥0 → ℝ)
  let _ : SigmaFinite Q := sigmaFinite_map_coe_of_isBernsteinLevyMeasure hν
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun t ω ↦ prmSubordinator Q t ω + 0 * t
  have hH : HasBernsteinSubordinatorLaw P H 0 ν :=
    hasBernsteinSubordinatorLaw_prmSubordinator_add_mul le_rfl hν
  have htop : ν (Ioi 0) = ⊤ := alphaStableBernsteinMeasure_half_Ioi_zero_eq_top.1
  refine ⟨hH, htop, hH.ae_continuousOn_inverseSubordinator (Or.inr htop), ?_, ?_⟩
  · intro lam hlam
    have hmap := hH.map_prod_expMeasure_inverseSubordinator (Or.inr (htop ▸ ENNReal.top_ne_zero))
      hlam
    rwa [bernsteinLevyKhintchineExponent_alphaStableBernsteinMeasure hα0 hα1 hlam.le] at hmap
  · intro t ht
    let g : ℝ → ℝ := fun x ↦ Real.exp (-x)
    have hg_cont : ContinuousOn g (Ici 0) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    have hg_diff : ∀ x > 0, DifferentiableAt ℝ g x := fun x _ ↦
      (hasDerivAt_neg x).exp.differentiableAt
    have hderiv : ∀ x, deriv g x = -Real.exp (-x) := fun x ↦
      ((hasDerivAt_neg x).exp.congr_deriv (by ring)).deriv
    have hg'_cont : ContinuousOn (deriv g) (Ici 0) := by
      rw [show deriv g = fun x ↦ -Real.exp (-x) from funext hderiv]
      exact (Real.continuous_exp.comp continuous_neg).neg.continuousOn
    have hg_bdd : ∀ x ≥ 0, |g x| ≤ 1 := fun x hx ↦ by
      dsimp only [g]
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith
    have hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ 1 := fun x hx ↦ by
      rw [hderiv, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith
    have hvolt := hH.integral_bernsteinTail_expectation_eq (Or.inr htop) hg_cont hg_diff hg'_cont
      hg_bdd hg'_bdd ht
    rw [zero_mul, zero_add] at hvolt
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0] at hvolt
    have hLHS : ∫ s in Ioc 0 t,
        ((∫ ω, Real.exp (-inverseSubordinator H (t - s) ω) ∂P) - 1) *
          (s ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 - 1 / 2)) =
        ∫ s in Ioc 0 t,
          ((∫ ω, g (inverseSubordinator H (t - s) ω) ∂P) - 1) * bernsteinTail 0 ν s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [bernsteinTail_alphaStableBernsteinMeasure hα0 hα1 hs.1]
    have hRHS : ∫ s in Ioc 0 t, ∫ ω, deriv g (inverseSubordinator H s ω) ∂P =
        ∫ s in Ioc 0 t, ∫ ω, -Real.exp (-inverseSubordinator H s ω) ∂P := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [hderiv]
    rw [hLHS, hvolt, hRHS]

/-- Positive killed-drift witness (`a = 1`, `b = 1`, `ν = 0`): on `(ℝ, expMeasure 1)` with
unit-rate deterministic subordinator `H t ω = t`, independent killing time `ζ = id ~ Exp(1)`,
and `g(x) = exp (-x)`, `bernsteinCaputoDeriv_expectation_killed_eq` evaluates explicitly at every
`t > 0` to `-(1 + exp (-2 * t)) / 2`. -/
theorem bernsteinCaputoDeriv_expectation_killed_exp_witness {t : ℝ} (ht : 0 < t) :
    let P : Measure ℝ := expMeasure 1
    let H : ℝ → ℝ → ℝ := fun s _ ↦ s
    let g : ℝ → ℝ := fun x ↦ Real.exp (-x)
    HasBernsteinSubordinatorLaw P H 1 0 ∧
      HasLaw (id : ℝ → ℝ) (expMeasure 1) P ∧
      bernsteinCaputoDeriv 1 1 0
          (fun r ↦ ∫ z, g (killedInverseSubordinator H id r z) ∂P) t =
        ∫ z, deriv g (killedInverseSubordinator H id t z) ∂P ∧
      (∫ z, deriv g (killedInverseSubordinator H id t z) ∂P) = -(1 + Real.exp (-2 * t)) / 2 := by
  let P : Measure ℝ := expMeasure 1
  let H : ℝ → ℝ → ℝ := fun s _ ↦ s
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have := isProbabilityMeasure_expMeasure one_pos
  have hν0 : TauCeti.IsBernsteinLevyMeasure (0 : Measure ℝ≥0) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]
    exact ⟨by simp, integrable_zero_measure⟩
  have hLevy : IsLevyProcess P H := by
    simpa [H, smul_eq_mul] using isLevyProcess_mul_const (P := P) (1 : ℝ)
  have hH : HasBernsteinSubordinatorLaw P H 1 0 := by
    refine ⟨⟨hLevy, fun _ _ _ _ _ hst ↦ hst⟩, zero_le_one, hν0, fun r _ lam _ ↦ ?_⟩
    simp [H, TauCeti.bernsteinLevyKhintchineExponent_apply,
      TauCeti.bernsteinLevyJumpExponent_apply, mul_comm lam r]
  have hζ : HasLaw (id : ℝ → ℝ) (expMeasure 1) P := ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hind : ∀ r ≥ 0, IndepFun (inverseSubordinator H r) (id : ℝ → ℝ) P := fun r _ ↦ by
    have hconst : inverseSubordinator H r = fun _ ↦ max 0 r := by
      ext z
      rw [inverseSubordinator_apply]
      have hset : {x : ℝ | 0 ≤ x ∧ r ≤ x} = Ici (max 0 r) := by
        ext x; simp [max_le_iff]
      rw [hset, csInf_Ici]
    rw [hconst]
    exact indepFun_const_left (max 0 r) id
  have hval : ∀ r ≥ 0,
      ∫ z, g (killedInverseSubordinator H id r z) ∂P = (1 + Real.exp (-2 * r)) / 2 := by
    intro r hr
    have hL_eq : ∀ z : ℝ, inverseSubordinator H r z = r := fun z ↦ by
      rw [inverseSubordinator_apply]
      have hset : {x : ℝ | 0 ≤ x ∧ r ≤ x} = Ici r := by
        ext x; simp only [mem_ofPred_eq, mem_Ici, and_iff_right_iff_imp]; exact hr.trans
      rw [hset, csInf_Ici]
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    have hcongr : ∫ z in Ioi 0, (1 * Real.exp (-(1 * z))) •
        g (killedInverseSubordinator H id r z) =
        ∫ z in Ioi 0, if z ≤ r then Real.exp (-2 * z) else Real.exp (-z) * Real.exp (-r) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      simp only [killedInverseSubordinator_apply, hL_eq z, id_eq, g, smul_eq_mul, one_mul]
      split_ifs with hzr
      · rw [min_eq_right hzr, ← Real.exp_add]; congr 1; ring
      · rw [min_eq_left (not_le.mp hzr).le]
    rw [hcongr]
    have hint_tail : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) * Real.exp (-r)) (Ioi r) := by
      have h_base : IntegrableOn (fun z : ℝ ↦ Real.exp (-1 * z) * Real.exp (-r)) (Ioi r) :=
        (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) r).mul_const (Real.exp (-r))
      exact h_base.congr_fun (fun z _ ↦ by simp only [neg_one_mul]) measurableSet_Ioi
    have hint_full : IntegrableOn
        (fun z : ℝ ↦ if z ≤ r then Real.exp (-2 * z) else Real.exp (-z) * Real.exp (-r))
        (Ioi 0) := by
      have hint1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-2 * z)) (Ioc 0 r) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      rw [← Ioc_union_Ioi_eq_Ioi hr]
      refine IntegrableOn.union ?_ ?_
      · exact hint1.congr_fun (fun z hz ↦ by simp [hz.2]) measurableSet_Ioc
      · exact hint_tail.congr_fun
          (fun z hz ↦ by simp [not_le.mpr (mem_Ioi.mp hz)]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hr,
      setIntegral_union (Set.disjoint_left.mpr fun _ (hx : _ ∈ Ioc 0 r) (hy : _ ∈ Ioi r) ↦
          not_lt.mpr hx.2 hy)
        measurableSet_Ioi (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi hr))]
    have h1 : ∫ z in Ioc 0 r,
        (if z ≤ r then Real.exp (-2 * z) else Real.exp (-z) * Real.exp (-r)) =
        (1 - Real.exp (-2 * r)) / 2 := by
      have hderiv_1 : ∀ z ∈ uIcc 0 r,
          HasDerivAt (fun x ↦ Real.exp (-2 * x) / (-2)) (Real.exp (-2 * z)) z := fun z _ ↦ by
        refine (((hasDerivAt_id' z).const_mul (-2 : ℝ)).exp.div_const (-2)).congr_deriv ?_
        ring
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun z ↦ Real.exp (-2 * z))
          (fun z hz ↦ by simp [hz.2]), ← intervalIntegral.integral_of_le hr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_1
          (Continuous.intervalIntegrable (by fun_prop) 0 r)]
      simp only [mul_zero, Real.exp_zero]
      ring
    have h2 : ∫ z in Ioi r,
        (if z ≤ r then Real.exp (-2 * z) else Real.exp (-z) * Real.exp (-r)) =
        Real.exp (-2 * r) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z ↦ Real.exp (-z) * Real.exp (-r))
          (fun z hz ↦ by simp [not_le.mpr (mem_Ioi.mp hz)]), integral_mul_const]
      have hI := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) r
      simp only [neg_one_mul] at hI
      rw [hI, show -(Real.exp (-r)) / -1 = Real.exp (-r) by ring, ← Real.exp_add]
      congr 1; ring
    rw [h1, h2]
    ring
  have hg_cont : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg_diff : ∀ x > 0, DifferentiableAt ℝ g x := fun x _ ↦
    (hasDerivAt_neg x).exp.differentiableAt
  have hderiv_g : ∀ x, deriv g x = -Real.exp (-x) := fun x ↦
    ((hasDerivAt_neg x).exp.congr_deriv (by ring)).deriv
  have hg'_cont : ContinuousOn (deriv g) (Ici 0) := by
    rw [show deriv g = fun x ↦ -Real.exp (-x) from funext hderiv_g]
    exact (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have hg_bdd : ∀ x ≥ 0, |g x| ≤ 1 := fun x hx ↦ by
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  have hg'_bdd : ∀ x ≥ 0, |deriv g x| ≤ 1 := fun x hx ↦ by
    rw [hderiv_g, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  let u : ℝ → ℝ := fun r ↦ ∫ z, g (killedInverseSubordinator H id r z) ∂P
  let φ : ℝ → ℝ := fun r ↦ (1 + Real.exp (-2 * r)) / 2
  have hφ_deriv : ∀ r, HasDerivAt φ (-Real.exp (-2 * r)) r := fun r ↦ by
    have hd := (((hasDerivAt_id' r).const_mul (-2 : ℝ)).exp.const_add 1).div_const 2
    refine hd.congr_deriv ?_
    ring
  have hu_eqOn : Set.EqOn u φ (Ioi 0) := fun r (hr : 0 < r) ↦ hval r hr.le
  have hu_diff : ∀ r > 0, DifferentiableAt ℝ u r := fun r hr ↦
    ((hφ_deriv r).differentiableAt.congr_of_eventuallyEq
      (hu_eqOn.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr)))
  have hu_deriv_eq : ∀ r > 0, deriv u r = -Real.exp (-2 * r) := fun r hr ↦ by
    have hhd := (hφ_deriv r).congr_of_eventuallyEq
      (hu_eqOn.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr))
    exact hhd.deriv
  have hu'_int : IntegrableOn (fun r ↦ Real.exp (-(1 * r)) * deriv u r) (Ioi 0) := by
    have hexp3 : IntegrableOn (fun r : ℝ ↦ -Real.exp (-3 * r)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) 0).neg
    refine hexp3.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
    rw [hu_deriv_eq r hr, mul_neg, ← Real.exp_add, show -(1 * r) + -2 * r = -3 * r by ring]
  have hD_eval : ∀ r > 0, bernsteinCaputoDeriv 1 1 0 u r = -(1 + Real.exp (-2 * r)) / 2 := by
    intro r hr
    rw [bernsteinCaputoDeriv_def]
    have hcongr : ∫ s in Ioc 0 r, deriv u (r - s) * bernsteinTail 1 0 s =
        ∫ s in Ioc 0 r, -Real.exp (-2 * (r - s)) := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hu_deriv_eq (r - s) (sub_pos.mpr hs.2), bernsteinTail_zero_measure, mul_one]
    have hI : ∫ s in Ioc 0 r, -Real.exp (-2 * (r - s)) = (Real.exp (-2 * r) - 1) / 2 := by
      rw [← intervalIntegral.integral_of_le hr.le]
      have hderiv_s : ∀ s ∈ uIcc 0 r,
          HasDerivAt (fun x ↦ -Real.exp (-2 * (r - x)) / 2) (-Real.exp (-2 * (r - s))) s := by
        intro s _
        have hs' : HasDerivAt (fun x ↦ -2 * (r - x)) 2 s := by
          have h1 := (hasDerivAt_const s r).sub (hasDerivAt_id' s)
          refine (h1.const_mul (-2 : ℝ)).congr_deriv ?_
          ring
        refine (hs'.exp.neg.div_const 2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
        (Continuous.intervalIntegrable (by fun_prop) 0 r)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
      ring
    rw [hu_deriv_eq r hr, one_mul, hcongr, hI]
    ring
  have hD_cont : ContinuousOn (bernsteinCaputoDeriv 1 1 0 u) (Ioi 0) := by
    have hc : Continuous fun r : ℝ ↦ -(1 + Real.exp (-2 * r)) / 2 := by fun_prop
    exact hc.continuousOn.congr fun r hr ↦ hD_eval r hr
  have hcap := hH.bernsteinCaputoDeriv_expectation_killed_eq one_pos (Or.inl one_pos) one_pos
    hζ hind hg_cont hg_diff hg'_cont hg_bdd hg'_bdd hu_diff hu'_int hD_cont ht
  refine ⟨hH, hζ, hcap, ?_⟩
  rw [← hcap, hD_eval t ht]

end Witnesses

end TimeChangeCalculus

end ProbabilityTheory
