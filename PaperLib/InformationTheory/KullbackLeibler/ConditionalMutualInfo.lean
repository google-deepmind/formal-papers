module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Independence.Conditional

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional Mutual Information, Decoupled Laws, Chain Rule, and Finite-Alphabet Bounds

This module extends `InformationTheory.condMutualInfoRV` from
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation` on general standard
Borel spaces via regular conditional distributions (`ProbabilityTheory.condDistrib`) and
Kullback–Leibler divergence (`InformationTheory.klDiv`).

Given random elements $X : \Omega \to \alpha$, $Y : \Omega \to \beta$, and $U : \Omega \to \gamma$
under a finite measure $P$, the sample conditional mutual information
$u \mapsto I_P(X; Y \mid U = u)$ is the mutual information of the conditional law
$\mathcal{L}_P((X, Y) \mid U = u)$, and under almost-everywhere measurability the random-variable
conditional mutual information $I_P(X; Y \mid U)$ equals its integral against $U_\# P$.
Using `ProbabilityTheory.Kernel.measurable_klDiv` and `TauCeti.klDiv_compProd_right`, we identify
$I_P(X; Y \mid U)$ with the relative entropy against the conditionally decoupled law
$(U_\# P) \otimes_m (\mathcal{L}_P(X \mid U) \times_k \mathcal{L}_P(Y \mid U))$, establish
samplewise symmetry, Gibbs' characterization of `ProbabilityTheory.CondIndepFun`, two-sided
data processing, the mutual-information chain rule
$I_P(X; (U, Y)) = I_P(X; U) + I_P(X; Y \mid U)$ without finiteness assumptions on $\gamma$, and
finite-alphabet upper bounds when $\beta$ is finite.

## Main declarations

* `InformationTheory.sampleCondMutualInfo`, `InformationTheory.sampleCondMutualInfo_def`,
  `InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo`,
  `InformationTheory.condMutualInfoRV_zero_measure`,
  `InformationTheory.measurable_sampleCondMutualInfo`: samplewise conditional mutual information in
  `[0, ∞]`, integral identification with `InformationTheory.condMutualInfoRV`, zero-measure
  vanishing, and measurability.
* `InformationTheory.sampleCondMutualInfo_eq_klDiv_ae`,
  `InformationTheory.condMutualInfoRV_eq_klDiv_compProd`,
  `InformationTheory.condMutualInfoRV_eq_klDiv_bind`: almost-everywhere and joint-law KL-divergence
  identifications against the conditionally independent kernel product.
* `InformationTheory.IsCondDecoupled`, `InformationTheory.isCondDecoupled_def`,
  `InformationTheory.condDecoupledLaw`, `InformationTheory.condDecoupledLaw_def`,
  `InformationTheory.instIsProbabilityMeasureCondDecoupledLaw`,
  `InformationTheory.isCondDecoupled_condDecoupledLaw`,
  `InformationTheory.isCondDecoupled_iff_condIndepFun`,
  `InformationTheory.IsCondDecoupled.sampleCondMutualInfo_eq_klDiv_ae`,
  `InformationTheory.IsCondDecoupled.condMutualInfoRV_eq_klDiv`: conditionally decoupled comparison
  laws, canonical decoupled measure on $\gamma \times \alpha \times \beta$, and KL reduction.
* `InformationTheory.sampleCondMutualInfo_comm_ae`,
  `InformationTheory.condMutualInfoRV_eq_zero_iff_ae_eq`,
  `InformationTheory.condMutualInfoRV_eq_zero_iff_condDistrib_ae_eq`,
  `InformationTheory.condMutualInfoRV_eq_zero_iff_map_eq`,
  `InformationTheory.condMutualInfoRV_eq_zero_iff_condIndepFun`,
  `InformationTheory.sampleCondMutualInfo_comp_le_ae`, `InformationTheory.condMutualInfoRV_comp_le`,
  `InformationTheory.condMutualInfoRV_comp_equiv`: samplewise symmetry, characterization of
  conditional independence, and two-sided data processing.
* `InformationTheory.mutualInfoRV_prod_right_eq_add_condMutualInfoRV`,
  `InformationTheory.condMutualInfoRV_le_mutualInfoRV_prod_right`,
  `InformationTheory.condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun`,
  `InformationTheory.condMutualInfoRV_comp_cond_le_of_indepFun`,
  `InformationTheory.mutualInfoRV_prod_right_of_indepFun`: chain rule and conditioning inequalities.
* `InformationTheory.mutualInfo_le_log_card`, `InformationTheory.mutualInfo_ne_top_of_finite_right`,
  `InformationTheory.sampleCondMutualInfo_le_log_card`,
  `InformationTheory.sampleCondMutualInfo_ne_top_of_finite_right`,
  `InformationTheory.condMutualInfoRV_le_log_card`,
  `InformationTheory.condMutualInfoRV_ne_top_of_finite_right`: finite-alphabet upper bounds and
  finiteness with an arbitrary left factor $\alpha$.
* `InformationTheory.condMutualInfoRV_xor_bool`,
  `InformationTheory.exists_condMutualInfoRV_xor_and_indep_witness`,
  `InformationTheory.exists_isCondDecoupled_xor_witness`: domain-authentic witnesses on
  `Bool × Bool` and `Bool × Bool × Bool`.

## References

* Ruida Zhou, Chao Tian, Tie Liu, *Individually Conditional Individual Mutual Information Bound
  on Generalization Error*, arXiv:2012.09922 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section DefinitionsAndKLDiv

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- The **sample conditional mutual information** $I_P(X; Y \mid U = u)$ at a conditioning value
`u : γ`, defined as the mutual information of the regular conditional joint distribution
`ProbabilityTheory.condDistrib (fun ω ↦ (X ω, Y ω)) U P u`. -/
noncomputable def sampleCondMutualInfo (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] (u : γ) : ℝ≥0∞ :=
  mutualInfo (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)

/-- Definitional unfolding of `sampleCondMutualInfo`. -/
theorem sampleCondMutualInfo_def (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] (u : γ) :
    sampleCondMutualInfo X Y U P u = mutualInfo (condDistrib (fun ω ↦ (X ω, Y ω)) U P u) :=
  (rfl)

/-- Under almost-everywhere measurability of `X`, `Y`, and `U`, `InformationTheory.condMutualInfoRV`
equals the Lebesgue integral of `sampleCondMutualInfo X Y U P` with respect to `P.map U`. -/
theorem condMutualInfoRV_eq_lintegral_sampleCondMutualInfo {X : Ω → α} {Y : Ω → β}
    {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P = ∫⁻ u, sampleCondMutualInfo X Y U P u ∂(P.map U) := by
  let ρ := P.map fun ω ↦ (U ω, (X ω, Y ω))
  have hρ_fst : ρ.fst = P.map U := Measure.fst_map_prodMk₀ hU (hX.prodMk hY)
  have hae : condDistrib (fun ω ↦ (X ω, Y ω)) U P =ᵐ[P.map U] ρ.condKernel := by
    have hdis := compProd_map_condDistrib (μ := P) hU (hX.prodMk hY)
    have hdis' : ρ = ρ.fst ⊗ₘ condDistrib (fun ω ↦ (X ω, Y ω)) U P := by
      rw [hρ_fst]; exact hdis.symm
    exact hρ_fst ▸ eq_condKernel_of_measure_eq_compProd _ hdis'
  rw [condMutualInfoRV_def]
  change ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst = _
  rw [hρ_fst]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with u hu
  rw [sampleCondMutualInfo_def, hu]

/-- Conditional mutual information under the zero measure vanishes. -/
@[simp, grind =]
theorem condMutualInfoRV_zero_measure (X : Ω → α) (Y : Ω → β) (U : Ω → γ) :
    condMutualInfoRV X Y U (0 : Measure Ω) = 0 := by
  simp [condMutualInfoRV_def]

/-- Measurability of the sample conditional mutual information `u ↦ sampleCondMutualInfo X Y U P u`.
-/
@[fun_prop]
theorem measurable_sampleCondMutualInfo {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] : Measurable (sampleCondMutualInfo X Y U P) := by
  let κ := condDistrib (fun ω ↦ (X ω, Y ω)) U P
  have h : sampleCondMutualInfo X Y U P = fun u ↦ klDiv (κ u) ((κ.fst ×ₖ κ.snd) u) := by
    funext u
    rw [sampleCondMutualInfo_def, mutualInfo_def, Kernel.prod_apply,
      Kernel.fst_apply, Kernel.snd_apply]
    rfl
  rw [h]
  exact Kernel.measurable_klDiv κ (κ.fst ×ₖ κ.snd)

private lemma condDistrib_fst_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condDistrib X U P =ᵐ[P.map U] Kernel.fst (condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
  have h := condDistrib_comp (μ := P) hU (hX.prodMk hY) measurable_fst
  rwa [Kernel.fst_eq]

private lemma condDistrib_snd_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condDistrib Y U P =ᵐ[P.map U] Kernel.snd (condDistrib (fun ω ↦ (X ω, Y ω)) U P) := by
  have h := condDistrib_comp (μ := P) hU (hX.prodMk hY) measurable_snd
  rwa [Kernel.snd_eq]

private lemma kernel_prod_congr_ae {δ₁ δ₂ δ₃ : Type*} [MeasurableSpace δ₁]
    [MeasurableSpace δ₂] [MeasurableSpace δ₃] {μ : Measure δ₁}
    {κ₁ κ₂ : Kernel δ₁ δ₂} {η₁ η₂ : Kernel δ₁ δ₃}
    [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] [IsSFiniteKernel η₁] [IsSFiniteKernel η₂]
    (hκ : κ₁ =ᵐ[μ] κ₂) (hη : η₁ =ᵐ[μ] η₂) :
    κ₁ ×ₖ η₁ =ᵐ[μ] κ₂ ×ₖ η₂ := by
  filter_upwards [hκ, hη] with u huκ huη
  rw [Kernel.prod_apply, Kernel.prod_apply, huκ, huη]

/-- Almost everywhere with respect to `P.map U`, `sampleCondMutualInfo X Y U P u` equals the
relative entropy between the conditional joint law `condDistrib (fun ω ↦ (X ω, Y ω)) U P u` and
the product of the conditional marginals `(condDistrib X U P ×ₖ condDistrib Y U P) u`. -/
theorem sampleCondMutualInfo_eq_klDiv_ae {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    ∀ᵐ u ∂(P.map U),
      sampleCondMutualInfo X Y U P u =
        klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)
          ((condDistrib X U P ×ₖ condDistrib Y U P) u) := by
  filter_upwards [condDistrib_fst_ae_eq hX hY hU, condDistrib_snd_ae_eq hX hY hU] with u hu₁ hu₂
  rw [sampleCondMutualInfo_def, mutualInfo_def, Kernel.prod_apply, hu₁, hu₂,
    Kernel.fst_apply, Kernel.snd_apply]
  rfl

/-- **Composition-product KL divergence identity** for conditional mutual information:
`condMutualInfoRV X Y U P` equals the relative entropy of `P.map (fun ω ↦ (U ω, (X ω, Y ω)))`
against `(P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)`. -/
theorem condMutualInfoRV_eq_klDiv_compProd {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P =
      klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
        ((P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)) := by
  calc condMutualInfoRV X Y U P
      = ∫⁻ u, sampleCondMutualInfo X Y U P u ∂(P.map U) :=
        condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU
    _ = ∫⁻ u, klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)
          ((condDistrib X U P ×ₖ condDistrib Y U P) u) ∂(P.map U) :=
        lintegral_congr_ae (sampleCondMutualInfo_eq_klDiv_ae hX hY hU)
    _ = klDiv ((P.map U) ⊗ₘ condDistrib (fun ω ↦ (X ω, Y ω)) U P)
          ((P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)) :=
        TauCeti.klDiv_compProd_right.symm
    _ = klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
          ((P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)) := by
        rw [compProd_map_condDistrib hU (hX.prodMk hY)]

/-- **Kernel-bind KL divergence identity** for conditional mutual information:
`condMutualInfoRV X Y U P` equals the relative entropy of `P.map (fun ω ↦ (U ω, (X ω, Y ω)))`
against `(Kernel.id ×ₖ (condDistrib X U P ×ₖ condDistrib Y U P)) ∘ₘ (P.map U)`. -/
theorem condMutualInfoRV_eq_klDiv_bind {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P =
      klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
        ((Kernel.id ×ₖ (condDistrib X U P ×ₖ condDistrib Y U P)) ∘ₘ (P.map U)) := by
  rw [condMutualInfoRV_eq_klDiv_compProd hX hY hU, Measure.compProd_eq_comp_prod]

/-- Conditioning on a constant left variable gives zero conditional mutual information. -/
@[simp]
theorem condMutualInfoRV_const_left (a : α) {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV (fun _ : Ω ↦ a) Y U P = 0 := by
  rw [condMutualInfoRV_eq_klDiv_compProd aemeasurable_const hY hU]
  let f : β → α × β := fun y ↦ (a, y)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have h1 : condDistrib (fun _ : Ω ↦ a) U P ×ₖ condDistrib Y U P =ᵐ[P.map U]
      (condDistrib Y U P).map f := by
    filter_upwards [condDistrib_const (μ := P) hU a] with u hu
    rw [Kernel.prod_apply, hu, Kernel.deterministic_apply, Kernel.map_apply _ hf]
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply hf hs]
  rw [Measure.compProd_congr h1, Measure.compProd_map hf, compProd_map_condDistrib hU hY,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hf).aemeasurable (hU.prodMk hY)]
  exact klDiv_self _

/-- Conditioning on a constant right variable gives zero conditional mutual information. -/
@[simp]
theorem condMutualInfoRV_const_right {X : Ω → α} (b : β) {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hU : AEMeasurable U P) :
    condMutualInfoRV X (fun _ : Ω ↦ b) U P = 0 := by
  rw [condMutualInfoRV_eq_klDiv_compProd hX aemeasurable_const hU]
  let f : α → α × β := fun x ↦ (x, b)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have h1 : condDistrib X U P ×ₖ condDistrib (fun _ : Ω ↦ b) U P =ᵐ[P.map U]
      (condDistrib X U P).map f := by
    filter_upwards [condDistrib_const (μ := P) hU b] with u hu
    rw [Kernel.prod_apply, hu, Kernel.deterministic_apply, Kernel.map_apply _ hf]
    ext s hs
    rw [Measure.prod_apply_symm hs, lintegral_dirac, Measure.map_apply hf hs]
  rw [Measure.compProd_congr h1, Measure.compProd_map hf, compProd_map_condDistrib hU hX,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hf).aemeasurable (hU.prodMk hX)]
  exact klDiv_self _

/-- Conditioning on a constant variable recovers unconditional mutual information when singletons
in the conditioning space are measurable. -/
@[simp]
theorem condMutualInfoRV_const_cond [MeasurableSingletonClass γ] {X : Ω → α} {Y : Ω → β}
    (c : γ) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condMutualInfoRV X Y (fun _ : Ω ↦ c) P = mutualInfoRV X Y P := by
  let Z : Ω → α × β := fun ω ↦ (X ω, Y ω)
  have hZ : AEMeasurable Z P := hX.prodMk hY
  have hmap : P.map (fun _ : Ω ↦ c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hcd : condDistrib Z (fun _ : Ω ↦ c) P =ᵐ[Measure.dirac c] Kernel.const γ (P.map Z) := by
    rw [← hmap]
    refine condDistrib_ae_eq_of_measure_eq_compProd aemeasurable_const hZ ?_
    rw [hmap, Measure.compProd_const]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk hZ) (hs.prod ht),
      Measure.map_apply_of_aemeasurable hZ ht, Measure.dirac_apply' _ hs]
    by_cases hc : c ∈ s <;> simp [hc, Set.mk_preimage_prod]
  have hcdc : condDistrib Z (fun _ : Ω ↦ c) P c = P.map Z := by
    simp only [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure,
      Kernel.const_apply] at hcd
    exact hcd
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY aemeasurable_const, hmap,
    lintegral_dirac' _ measurable_sampleCondMutualInfo,
    sampleCondMutualInfo_def, hcdc, mutualInfoRV_def]

end DefinitionsAndKLDiv

section CondDecoupled

variable {Ω Ω' α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- Two triples `(X, Y, U)` under `P` and `(X', Y', U')` under `P'` satisfy `IsCondDecoupled` when
`(X', U')` has the same law as `(X, U)`, `(Y', U')` has the same law as `(Y, U)`, and `X'` and
`Y'` are conditionally independent given `U'` under `P'`. -/
def IsCondDecoupled (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    (X' : Ω' → α) (Y' : Ω' → β) (U' : Ω' → γ) (P' : Measure Ω') [IsFiniteMeasure P'] : Prop :=
  P'.map (fun ω' ↦ (X' ω', U' ω')) = P.map (fun ω ↦ (X ω, U ω)) ∧
    P'.map (fun ω' ↦ (Y' ω', U' ω')) = P.map (fun ω ↦ (Y ω, U ω)) ∧
    P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) =
      (P'.map U') ⊗ₘ (condDistrib X' U' P' ×ₖ condDistrib Y' U' P')

/-- Definitional characterization of `IsCondDecoupled`. -/
theorem isCondDecoupled_def (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    (X' : Ω' → α) (Y' : Ω' → β) (U' : Ω' → γ) (P' : Measure Ω') [IsFiniteMeasure P'] :
    IsCondDecoupled X Y U P X' Y' U' P' ↔
      P'.map (fun ω' ↦ (X' ω', U' ω')) = P.map (fun ω ↦ (X ω, U ω)) ∧
        P'.map (fun ω' ↦ (Y' ω', U' ω')) = P.map (fun ω ↦ (Y ω, U ω)) ∧
        P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) =
          (P'.map U') ⊗ₘ (condDistrib X' U' P' ×ₖ condDistrib Y' U' P') :=
  Iff.rfl

/-- The canonical **conditionally decoupled law** on `γ × α × β` associated with `(X, Y, U)` under
`P`, defined as `(P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)`. -/
noncomputable def condDecoupledLaw (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : Measure (γ × α × β) :=
  (P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)

/-- Definitional unfolding of `condDecoupledLaw`. -/
theorem condDecoupledLaw_def (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condDecoupledLaw X Y U P = (P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P) :=
  (rfl)

/-- `condDecoupledLaw X Y U P` is a finite measure whenever `P` is finite. -/
instance instIsFiniteMeasureCondDecoupledLaw (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : IsFiniteMeasure (condDecoupledLaw X Y U P) := by
  rw [condDecoupledLaw_def]
  infer_instance

/-- `condDecoupledLaw X Y U P` is a probability measure whenever `P` is a probability measure. -/
instance instIsProbabilityMeasureCondDecoupledLaw (X : Ω → α) (Y : Ω → β) (U : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure (condDecoupledLaw X Y U P) := by
  rw [condDecoupledLaw_def]
  infer_instance

/-- The first marginal of `condDecoupledLaw X Y U P` is `P.map U`. -/
@[simp]
theorem fst_condDecoupledLaw (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    (condDecoupledLaw X Y U P).fst = P.map U := by
  rw [condDecoupledLaw_def, Measure.fst_compProd]

/-- Under `IsCondDecoupled`, the conditioning marginals `P'.map U'` and `P.map U` coincide. -/
theorem IsCondDecoupled.map_cond_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'} [IsFiniteMeasure P']
    (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hU' : AEMeasurable U' P') :
    P'.map U' = P.map U := by
  rw [← Measure.snd_map_prodMk₀ hX' hU', h.1, Measure.snd_map_prodMk₀ hX hU]

/-- Under `IsCondDecoupled`, the conditional distribution of `X'` given `U'` under `P'` agrees
`P.map U`-almost everywhere with `condDistrib X U P`. -/
theorem IsCondDecoupled.condDistrib_left_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'}
    [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hU' : AEMeasurable U' P') :
    condDistrib X' U' P' =ᵐ[P.map U] condDistrib X U P := by
  have hmapU : P'.map U' = P.map U := h.map_cond_eq hX hU hX' hU'
  have hswap : P.map (fun ω ↦ (U ω, X ω)) = P'.map (fun ω' ↦ (U' ω', X' ω')) := by
    rw [show (fun ω ↦ (U ω, X ω)) = Prod.swap ∘ (fun ω ↦ (X ω, U ω)) from rfl,
      show (fun ω' ↦ (U' ω', X' ω')) = Prod.swap ∘ (fun ω' ↦ (X' ω', U' ω')) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX.prodMk hU),
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hX'.prodMk hU'), h.1]
  refine (condDistrib_ae_eq_of_measure_eq_compProd hU hX ?_).symm
  rw [hswap, ← hmapU, compProd_map_condDistrib hU' hX']

/-- Under `IsCondDecoupled`, the conditional distribution of `Y'` given `U'` under `P'` agrees
`P.map U`-almost everywhere with `condDistrib Y U P`. -/
theorem IsCondDecoupled.condDistrib_right_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'}
    [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    condDistrib Y' U' P' =ᵐ[P.map U] condDistrib Y U P := by
  have hmapU : P'.map U' = P.map U := by
    rw [← Measure.snd_map_prodMk₀ hY' hU', h.2.1, Measure.snd_map_prodMk₀ hY hU]
  have hswap : P.map (fun ω ↦ (U ω, Y ω)) = P'.map (fun ω' ↦ (U' ω', Y' ω')) := by
    rw [show (fun ω ↦ (U ω, Y ω)) = Prod.swap ∘ (fun ω ↦ (Y ω, U ω)) from rfl,
      show (fun ω' ↦ (U' ω', Y' ω')) = Prod.swap ∘ (fun ω' ↦ (Y' ω', U' ω')) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hY.prodMk hU),
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hY'.prodMk hU'), h.2.1]
  refine (condDistrib_ae_eq_of_measure_eq_compProd hU hY ?_).symm
  rw [hswap, ← hmapU, compProd_map_condDistrib hU' hY']

/-- Under `IsCondDecoupled`, the joint law `P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω')))` equals the
composition-product `(P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)`. -/
theorem IsCondDecoupled.map_prod_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'}
    [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) =
      (P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P) := by
  have hmapU : P'.map U' = P.map U := h.map_cond_eq hX hU hX' hU'
  have hcdL : condDistrib X' U' P' =ᵐ[P.map U] condDistrib X U P :=
    h.condDistrib_left_ae_eq hX hU hX' hU'
  have hcdR : condDistrib Y' U' P' =ᵐ[P.map U] condDistrib Y U P :=
    h.condDistrib_right_ae_eq hY hU hY' hU'
  have hprod : condDistrib X' U' P' ×ₖ condDistrib Y' U' P' =ᵐ[P.map U]
      condDistrib X U P ×ₖ condDistrib Y U P :=
    kernel_prod_congr_ae hcdL hcdR
  rw [h.2.2, hmapU, Measure.compProd_congr hprod]

/-- Under `IsCondDecoupled`, `P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω')))` equals
`condDecoupledLaw X Y U P`. -/
theorem IsCondDecoupled.map_prod_eq_condDecoupledLaw {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ}
    {P' : Measure Ω'} [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) = condDecoupledLaw X Y U P :=
  h.map_prod_eq hX hY hU hX' hY' hU'

/-- Under `IsCondDecoupled`, the conditional pair kernel of `(X', Y')` given `U'` under `P'` agrees
`P.map U`-almost everywhere with `condDistrib X U P ×ₖ condDistrib Y U P`. -/
theorem IsCondDecoupled.condDistrib_pair_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'}
    [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P' =ᵐ[P.map U]
      condDistrib X U P ×ₖ condDistrib Y U P := by
  have hmapU : P'.map U' = P.map U := h.map_cond_eq hX hU hX' hU'
  rw [← hmapU]
  refine condDistrib_ae_eq_of_measure_eq_compProd hU' (hX'.prodMk hY') ?_
  rw [h.map_prod_eq hX hY hU hX' hY' hU', hmapU]

/-- Under `IsCondDecoupled`, `sampleCondMutualInfo X Y U P u` equals `P.map U`-almost everywhere
the relative entropy `klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)
(condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P' u)`. -/
theorem IsCondDecoupled.sampleCondMutualInfo_eq_klDiv_ae {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ}
    {P' : Measure Ω'} [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    ∀ᵐ u ∂(P.map U),
      sampleCondMutualInfo X Y U P u =
        klDiv (condDistrib (fun ω ↦ (X ω, Y ω)) U P u)
          (condDistrib (fun ω' ↦ (X' ω', Y' ω')) U' P' u) := by
  filter_upwards [InformationTheory.sampleCondMutualInfo_eq_klDiv_ae hX hY hU,
    h.condDistrib_pair_ae_eq hX hY hU hX' hY' hU'] with u hu₁ hu₂
  rw [hu₁, hu₂]

/-- Under `IsCondDecoupled`, `condMutualInfoRV X Y U P` equals the joint relative entropy
`klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω))) (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω')))`. -/
theorem IsCondDecoupled.condMutualInfoRV_eq_klDiv {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P] {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ}
    {P' : Measure Ω'} [IsFiniteMeasure P'] (h : IsCondDecoupled X Y U P X' Y' U' P')
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P') (hU' : AEMeasurable U' P') :
    condMutualInfoRV X Y U P =
      klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
        (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω'))) := by
  rw [condMutualInfoRV_eq_klDiv_compProd hX hY hU, h.map_prod_eq hX hY hU hX' hY' hU']

/-- The canonical coordinate maps `(fun p ↦ p.2.1, fun p ↦ p.2.2, Prod.fst)` on
`condDecoupledLaw X Y U P` satisfy `IsCondDecoupled X Y U P`. -/
theorem isCondDecoupled_condDecoupledLaw {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    IsCondDecoupled X Y U P
      (fun p : γ × α × β ↦ p.2.1) (fun p ↦ p.2.2) Prod.fst (condDecoupledLaw X Y U P) := by
  let Q := condDecoupledLaw X Y U P
  have hQ_fst : Q.map Prod.fst = P.map U := fst_condDecoupledLaw X Y U P
  have hQ_UX : Q.map (fun p : γ × α × β ↦ (p.1, p.2.1)) = P.map (fun ω ↦ (U ω, X ω)) := by
    dsimp only [Q]
    rw [show (fun p : γ × α × β ↦ (p.1, p.2.1)) = Prod.map id Prod.fst from rfl,
      condDecoupledLaw_def, ← Measure.compProd_map measurable_fst, ← Kernel.fst_eq,
      Kernel.fst_prod, compProd_map_condDistrib hU hX]
  have hQ_UY : Q.map (fun p : γ × α × β ↦ (p.1, p.2.2)) = P.map (fun ω ↦ (U ω, Y ω)) := by
    dsimp only [Q]
    rw [show (fun p : γ × α × β ↦ (p.1, p.2.2)) = Prod.map id Prod.snd from rfl,
      condDecoupledLaw_def, ← Measure.compProd_map measurable_snd, ← Kernel.snd_eq,
      Kernel.snd_prod, compProd_map_condDistrib hU hY]
  have hQ_XU : Q.map (fun p : γ × α × β ↦ (p.2.1, p.1)) = P.map (fun ω ↦ (X ω, U ω)) := by
    rw [show (fun p : γ × α × β ↦ (p.2.1, p.1)) = Prod.swap ∘ (fun p ↦ (p.1, p.2.1)) from rfl,
      show (fun ω ↦ (X ω, U ω)) = Prod.swap ∘ (fun ω ↦ (U ω, X ω)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hQ_UX,
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hU.prodMk hX)]
  have hQ_YU : Q.map (fun p : γ × α × β ↦ (p.2.2, p.1)) = P.map (fun ω ↦ (Y ω, U ω)) := by
    rw [show (fun p : γ × α × β ↦ (p.2.2, p.1)) = Prod.swap ∘ (fun p ↦ (p.1, p.2.2)) from rfl,
      show (fun ω ↦ (Y ω, U ω)) = Prod.swap ∘ (fun ω ↦ (U ω, Y ω)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hQ_UY,
      ← AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hU.prodMk hY)]
  have hcdX : condDistrib (fun p : γ × α × β ↦ p.2.1) Prod.fst Q =ᵐ[P.map U] condDistrib X U P := by
    rw [← hQ_fst]
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable ?_
    rw [show (fun a : γ × α × β ↦ (a.1, (Prod.fst ∘ Prod.snd) a)) = fun p ↦ (p.1, p.2.1) from rfl,
      hQ_fst, hQ_UX, compProd_map_condDistrib hU hX]
  have hcdY : condDistrib (fun p : γ × α × β ↦ p.2.2) Prod.fst Q =ᵐ[P.map U] condDistrib Y U P := by
    rw [← hQ_fst]
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
      (measurable_snd.comp measurable_snd).aemeasurable ?_
    rw [show (fun a : γ × α × β ↦ (a.1, (Prod.snd ∘ Prod.snd) a)) = fun p ↦ (p.1, p.2.2) from rfl,
      hQ_fst, hQ_UY, compProd_map_condDistrib hU hY]
  refine ⟨hQ_XU, hQ_YU, ?_⟩
  rw [show (fun p : γ × α × β ↦ (p.1, (p.2.1, p.2.2))) = id from rfl, Measure.map_id, hQ_fst,
    Measure.compProd_congr (kernel_prod_congr_ae hcdX hcdY)]
  exact condDecoupledLaw_def X Y U P

/-- On a standard Borel space `Ω'` with measurable maps `X'`, `Y'`, `U'`, `IsCondDecoupled` is
equivalent to matching `(X, U)` and `(Y, U)` marginal pair laws together with conditional
independence `X' ⟂ᵢ[U', hU'; P'] Y'`. -/
theorem isCondDecoupled_iff_condIndepFun [StandardBorelSpace Ω']
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    {X' : Ω' → α} {Y' : Ω' → β} {U' : Ω' → γ} {P' : Measure Ω'} [IsFiniteMeasure P']
    (hX' : Measurable X') (hY' : Measurable Y') (hU' : Measurable U') :
    IsCondDecoupled X Y U P X' Y' U' P' ↔
      P'.map (fun ω' ↦ (X' ω', U' ω')) = P.map (fun ω ↦ (X ω, U ω)) ∧
        P'.map (fun ω' ↦ (Y' ω', U' ω')) = P.map (fun ω ↦ (Y ω, U ω)) ∧
        X' ⟂ᵢ[U', hU'; P'] Y' := by
  rw [isCondDecoupled_def, Measure.compProd_eq_comp_prod,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX' hY' hU']

/-- A triple `(X, Y, U)` on a standard Borel space `Ω` is conditionally decoupled against itself
if and only if `X` and `Y` are conditionally independent given `U` under `P`. -/
theorem isCondDecoupled_self_iff_condIndepFun [StandardBorelSpace Ω]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) :
    IsCondDecoupled X Y U P X Y U P ↔ X ⟂ᵢ[U, hU; P] Y := by
  rw [isCondDecoupled_iff_condIndepFun hX hY hU]
  simp

end CondDecoupled

section SymmetryZeroAndDataProcessing

variable {Ω α β γ α' β' γ' : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  [MeasurableSpace γ']

/-- `P.map U`-almost everywhere, `sampleCondMutualInfo` is symmetric in `X` and `Y`. -/
theorem sampleCondMutualInfo_comm_ae {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    ∀ᵐ u ∂(P.map U), sampleCondMutualInfo X Y U P u = sampleCondMutualInfo Y X U P u := by
  have hswap := condDistrib_comp (μ := P) hU (hX.prodMk hY) measurable_swap
  filter_upwards [hswap] with u hu
  rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def,
    show (fun ω ↦ (Y ω, X ω)) = Prod.swap ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    hu, Kernel.map_apply _ measurable_swap, mutualInfo_swap]

/-- Conditional mutual information vanishes if and only if `sampleCondMutualInfo X Y U P u = 0`
for `P.map U`-almost every `u`. -/
theorem condMutualInfoRV_eq_zero_iff_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P = 0 ↔ ∀ᵐ u ∂(P.map U), sampleCondMutualInfo X Y U P u = 0 := by
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU,
    lintegral_eq_zero_iff measurable_sampleCondMutualInfo]
  rfl

/-- Conditional mutual information vanishes if and only if the conditional pair kernel agrees
`P.map U`-almost everywhere with the product of the conditional marginal kernels. -/
theorem condMutualInfoRV_eq_zero_iff_condDistrib_ae_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P = 0 ↔
      condDistrib (fun ω ↦ (X ω, Y ω)) U P =ᵐ[P.map U]
        condDistrib X U P ×ₖ condDistrib Y U P := by
  rw [condMutualInfoRV_eq_zero_iff_ae_eq hX hY hU]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, sampleCondMutualInfo_eq_klDiv_ae hX hY hU] with u hu₀ hukl
    rw [hukl, klDiv_eq_zero_iff] at hu₀
    exact hu₀
  · filter_upwards [h, sampleCondMutualInfo_eq_klDiv_ae hX hY hU] with u hu hukl
    rw [hukl, hu, klDiv_self]

/-- Conditional mutual information vanishes if and only if the joint pushforward law of
`(U, (X, Y))` coincides with the conditionally decoupled law
`(P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P)`. -/
theorem condMutualInfoRV_eq_zero_iff_map_eq {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P = 0 ↔
      P.map (fun ω ↦ (U ω, (X ω, Y ω))) =
        (P.map U) ⊗ₘ (condDistrib X U P ×ₖ condDistrib Y U P) := by
  rw [condMutualInfoRV_eq_klDiv_compProd hX hY hU, klDiv_eq_zero_iff]

/-- **Gibbs' characterization of conditional independence**: on a standard Borel probability or
finite measure space, `condMutualInfoRV X Y U P = 0` if and only if `X` and `Y` are
conditionally independent given `U` under `P`. -/
theorem condMutualInfoRV_eq_zero_iff_condIndepFun [StandardBorelSpace Ω]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) :
    condMutualInfoRV X Y U P = 0 ↔ X ⟂ᵢ[U, hU; P] Y := by
  rw [condMutualInfoRV_eq_zero_iff_map_eq hX.aemeasurable hY.aemeasurable hU.aemeasurable,
    Measure.compProd_eq_comp_prod,
    condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hU]

/-- **Two-sided samplewise data processing inequality**: applying measurable maps `f` and `g` to
`X` and `Y` cannot increase `sampleCondMutualInfo` `P.map U`-almost everywhere. -/
theorem sampleCondMutualInfo_comp_le_ae {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g) :
    ∀ᵐ u ∂(P.map U),
      sampleCondMutualInfo (f ∘ X) (g ∘ Y) U P u ≤ sampleCondMutualInfo X Y U P u := by
  have hcomp := condDistrib_comp (μ := P) hU (hX.prodMk hY) (hf.prodMap hg)
  filter_upwards [hcomp] with u hu
  rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def,
    show (fun ω ↦ ((f ∘ X) ω, (g ∘ Y) ω)) = Prod.map f g ∘ (fun ω ↦ (X ω, Y ω)) from rfl,
    hu, Kernel.map_apply _ (hf.prodMap hg)]
  exact mutualInfo_map_prodMap_le _ hf hg

/-- **Two-sided data processing inequality** for conditional mutual information: applying
measurable post-processing maps `f` and `g` to `X` and `Y` cannot increase
`condMutualInfoRV X Y U P`. -/
theorem condMutualInfoRV_comp_le {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    {f : α → α'} {g : β → β'} (hf : Measurable f) (hg : Measurable g) :
    condMutualInfoRV (f ∘ X) (g ∘ Y) U P ≤ condMutualInfoRV X Y U P := by
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo
      (hf.comp_aemeasurable hX) (hg.comp_aemeasurable hY) hU,
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU]
  exact lintegral_mono_ae (sampleCondMutualInfo_comp_le_ae hX hY hU hf hg)

/-- Conditional mutual information is invariant under measurable equivalences on both target
arguments. -/
theorem condMutualInfoRV_comp_equiv (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β')
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) U P = condMutualInfoRV X Y U P := by
  refine le_antisymm (condMutualInfoRV_comp_le hX hY hU e₁.measurable e₂.measurable) ?_
  have hback := condMutualInfoRV_comp_le (e₁.measurable.comp_aemeasurable hX)
    (e₂.measurable.comp_aemeasurable hY) hU e₁.symm.measurable e₂.symm.measurable
  have hXeq : e₁.symm ∘ (e₁ ∘ X) = X := by ext ω; simp
  have hYeq : e₂.symm ∘ (e₂ ∘ Y) = Y := by ext ω; simp
  rwa [hXeq, hYeq] at hback

/-- Conditional mutual information is invariant under a measurable equivalence of the conditioning
variable. -/
theorem condMutualInfoRV_comp_cond_equiv (e : γ ≃ᵐ γ')
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y (e ∘ U) P = condMutualInfoRV X Y U P := by
  let Z : Ω → α × β := fun ω ↦ (X ω, Y ω)
  let κ : Kernel γ (α × β) := condDistrib Z U P
  let κ' : Kernel γ' (α × β) := κ.comap e.symm e.symm.measurable
  have hcomap : κ'.comap e e.measurable = κ := by
    ext u s _
    simp [κ']
  have hmapU : P.map (e ∘ U) = (P.map U).map e :=
    (AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hU).symm
  have hcomp : P.map (fun ω ↦ ((e ∘ U) ω, Z ω)) = P.map (e ∘ U) ⊗ₘ κ' := by
    rw [show (fun ω ↦ ((e ∘ U) ω, Z ω)) = Prod.map e id ∘ (fun ω ↦ (U ω, Z ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (e.measurable.prodMap measurable_id).aemeasurable
        (hU.prodMk (hX.prodMk hY)),
      ← compProd_map_condDistrib hU (hX.prodMk hY)]
    change ((P.map U) ⊗ₘ κ).map (Prod.map e id) = _
    rw [← hcomap, Measure.map_prodMap_compProd_comap (P.map U) κ' e.measurable, hmapU]
  have hcd : condDistrib Z (e ∘ U) P =ᵐ[(P.map U).map e] κ' := by
    rw [← hmapU]
    exact condDistrib_ae_eq_of_measure_eq_compProd (e.measurable.comp_aemeasurable hU)
      (hX.prodMk hY) hcomp
  have hae : ∀ᵐ u ∂(P.map U),
      sampleCondMutualInfo X Y (e ∘ U) P (e u) = sampleCondMutualInfo X Y U P u := by
    filter_upwards [ae_of_ae_map e.measurable.aemeasurable hcd] with u hu
    rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def]
    change mutualInfo (condDistrib Z (e ∘ U) P (e u)) = mutualInfo (κ u)
    rw [hu]
    simp [κ', κ]
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY (e.measurable.comp_aemeasurable hU),
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU, hmapU,
    lintegral_map measurable_sampleCondMutualInfo e.measurable]
  exact lintegral_congr_ae hae

end SymmetryZeroAndDataProcessing

section ChainRuleAndInequalities

private lemma map_prod_compProd_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ) (η : Kernel γ β)
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel η] :
    (μ.prod (ν ⊗ₘ η)).map (fun p : α × (γ × β) ↦ (p.2.1, (p.1, p.2.2))) =
      ν ⊗ₘ (Kernel.const γ μ ×ₖ η) := by
  let f : α × (γ × β) → γ × (α × β) := fun p ↦ (p.2.1, (p.1, p.2.2))
  have hf : Measurable f := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  ext s hs
  rw [Measure.map_apply hf hs, Measure.compProd_apply hs,
    ← lintegral_indicator_one (hs.preimage hf)]
  change ∫⁻ p, (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ.prod (ν ⊗ₘ η)) = _
  rw [lintegral_prod _ ((measurable_indicator_const_iff 1).mpr (hs.preimage hf)).aemeasurable]
  have hind : ∀ (x : α), (fun uy : γ × β ↦ (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, uy)) =
      fun uy ↦ s.indicator 1 (uy.1, (x, uy.2)) := fun x ↦ by
    funext uy
    rfl
  simp_rw [hind]
  have h1 : ∀ (x : α), ∫⁻ uy : γ × β, s.indicator 1 (uy.1, (x, uy.2)) ∂(ν ⊗ₘ η) =
      ∫⁻ u : γ, ∫⁻ y : β, s.indicator 1 (u, (x, y)) ∂(η u) ∂ν := fun x ↦ by
    refine Measure.lintegral_compProd ?_
    exact (measurable_indicator_const_iff 1).mpr
      (hs.preimage (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  simp_rw [h1]
  have hmeas_int : Measurable (fun p : α × γ ↦ ∫⁻ y : β, s.indicator 1 (p.2, (p.1, y)) ∂(η p.2)) :=
    Measurable.lintegral_kernel_prod_right' (κ := η.comap Prod.snd measurable_snd)
      ((measurable_indicator_const_iff 1).mpr
        (hs.preimage ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  rw [lintegral_lintegral_swap hmeas_int.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  symm
  rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
  change ∫⁻ p, (Prod.mk u ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂((Kernel.const γ μ ×ₖ η) u) = _
  rw [Kernel.prod_apply, Kernel.const_apply, lintegral_prod _
    ((measurable_indicator_const_iff 1).mpr (measurable_prodMk_left hs)).aemeasurable]
  rfl

/-- **Chain rule for mutual information** on general standard Borel target spaces:
`mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P = mutualInfoRV X U P + condMutualInfoRV X Y U P`. -/
theorem mutualInfoRV_prod_right_eq_add_condMutualInfoRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P =
      mutualInfoRV X U P + condMutualInfoRV X Y U P := by
  have he_to : Measurable (fun p : α × (γ × β) ↦ (p.2.1, (p.1, p.2.2))) := by fun_prop
  have he_inv : Measurable (fun q : γ × (α × β) ↦ (q.2.1, (q.1, q.2.2))) := by fun_prop
  let e : α × (γ × β) ≃ᵐ γ × (α × β) :=
    ⟨⟨fun p ↦ (p.2.1, (p.1, p.2.2)), fun q ↦ (q.2.1, (q.1, q.2.2)),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩, he_to, he_inv⟩
  let κ : Kernel γ (α × β) := condDistrib (fun ω ↦ (X ω, Y ω)) U P
  let η : Kernel γ (α × β) := Kernel.const γ (P.map X) ×ₖ condDistrib Y U P
  have h1 : (P.map fun ω ↦ (X ω, (U ω, Y ω))).map e = (P.map U) ⊗ₘ κ := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hX.prodMk (hU.prodMk hY))]
    exact (compProd_map_condDistrib hU (hX.prodMk hY)).symm
  have h2 : ((P.map X).prod (P.map fun ω ↦ (U ω, Y ω))).map e = (P.map U) ⊗ₘ η := by
    rw [← compProd_map_condDistrib hU hY]
    exact map_prod_compProd_assoc (P.map X) (P.map U) (condDistrib Y U P)
  have he_kl : klDiv (P.map fun ω ↦ (X ω, (U ω, Y ω)))
        ((P.map X).prod (P.map fun ω ↦ (U ω, Y ω))) =
      klDiv ((P.map U) ⊗ₘ κ) ((P.map U) ⊗ₘ η) := by
    refine le_antisymm ?_ ?_
    · rw [← h1, ← h2]
      exact (klDiv_map_le _ _ e.symm.measurable).trans' (by
        simp only [MeasurableEquiv.map_symm_map]
        exact le_rfl)
    · rw [← h1, ← h2]
      exact klDiv_map_le _ _ e.measurable
  have h_ae : ∀ᵐ u ∂(P.map U),
      klDiv (κ u) (η u) =
        sampleCondMutualInfo X Y U P u +
          klDiv (condDistrib X U P u) ((Kernel.const γ (P.map X)) u) := by
    filter_upwards [condDistrib_fst_ae_eq hX hY hU, condDistrib_snd_ae_eq hX hY hU] with u hu₁ hu₂
    have hηu : η u = (P.map X).prod (κ u).snd := by
      dsimp only [η]
      rw [Kernel.prod_apply, Kernel.const_apply, hu₂, Kernel.snd_apply]
      rfl
    have hfst : condDistrib X U P u = (κ u).fst := hu₁
    rw [hηu, klDiv_prod_snd_eq_mutualInfo_add (κ u) (P.map X), ← sampleCondMutualInfo_def,
      ← hfst, Kernel.const_apply]
  have h_chain_XU : ∫⁻ u, klDiv (condDistrib X U P u) ((Kernel.const γ (P.map X)) u) ∂(P.map U) =
      mutualInfoRV X U P := by
    rw [← TauCeti.klDiv_compProd_right, compProd_map_condDistrib hU hX, Measure.compProd_const,
      mutualInfoRV_comm hX hU, mutualInfoRV_def, mutualInfo_def,
      Measure.fst_map_prodMk₀ hU hX, Measure.snd_map_prodMk₀ hU hX]
  calc mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P
      = klDiv (P.map fun ω ↦ (X ω, (U ω, Y ω)))
          ((P.map X).prod (P.map fun ω ↦ (U ω, Y ω))) := by
          rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX (hU.prodMk hY),
            Measure.snd_map_prodMk₀ hX (hU.prodMk hY)]
    _ = klDiv ((P.map U) ⊗ₘ κ) ((P.map U) ⊗ₘ η) := he_kl
    _ = ∫⁻ u, klDiv (κ u) (η u) ∂(P.map U) := TauCeti.klDiv_compProd_right
    _ = ∫⁻ u, (sampleCondMutualInfo X Y U P u +
          klDiv (condDistrib X U P u) ((Kernel.const γ (P.map X)) u)) ∂(P.map U) :=
        lintegral_congr_ae h_ae
    _ = condMutualInfoRV X Y U P +
          ∫⁻ u, klDiv (condDistrib X U P u) ((Kernel.const γ (P.map X)) u) ∂(P.map U) := by
        rw [lintegral_add_left measurable_sampleCondMutualInfo,
          condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hX hY hU]
    _ = mutualInfoRV X U P + condMutualInfoRV X Y U P := by
        rw [h_chain_XU, add_comm]

/-- Left-argument chain rule for mutual information:
`mutualInfoRV (fun ω ↦ (U ω, X ω)) Y P = mutualInfoRV U Y P + condMutualInfoRV X Y U P`. -/
theorem mutualInfoRV_prod_left_eq_add_condMutualInfoRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    mutualInfoRV (fun ω ↦ (U ω, X ω)) Y P =
      mutualInfoRV U Y P + condMutualInfoRV X Y U P := by
  rw [mutualInfoRV_comm (hU.prodMk hX) hY, mutualInfoRV_comm hU hY,
    condMutualInfoRV_comm hX hY hU]
  exact mutualInfoRV_prod_right_eq_add_condMutualInfoRV hY hX hU

/-- Conditional mutual information `I_P(X; Y | U)` is at most `I_P(X; (U, Y))`. -/
theorem condMutualInfoRV_le_mutualInfoRV_prod_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P) :
    condMutualInfoRV X Y U P ≤ mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P := by
  rw [mutualInfoRV_prod_right_eq_add_condMutualInfoRV hX hY hU]
  exact le_add_self

/-- When `Y` is independent of `U` under `P`, `I_P(X; Y | U) = I_P(Y; (U, X))`. -/
theorem condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hYU : Y ⟂ᵢ[P] U) :
    condMutualInfoRV X Y U P = mutualInfoRV Y (fun ω ↦ (U ω, X ω)) P := by
  rw [mutualInfoRV_prod_right_eq_add_condMutualInfoRV hY hX hU,
    (mutualInfoRV_eq_zero_iff_indepFun hY hU).mpr hYU, zero_add,
    condMutualInfoRV_comm hX hY hU]

/-- **Conditioning coarsening inequality** under marginal independence: if `Y ⟂ᵢ[P] V` and
`φ : δ → γ` is measurable, then `I_P(X; Y | φ ∘ V) ≤ I_P(X; Y | V)`. -/
theorem condMutualInfoRV_comp_cond_le_of_indepFun {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {V : Ω → δ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hV : AEMeasurable V P)
    (hYV : Y ⟂ᵢ[P] V) {φ : δ → γ} (hφ : Measurable φ) :
    condMutualInfoRV X Y (φ ∘ V) P ≤ condMutualInfoRV X Y V P := by
  have hYφV : Y ⟂ᵢ[P] (φ ∘ V) := hYV.comp₀ hY hV measurable_id.aemeasurable hφ.aemeasurable
  rw [condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun hX hY (hφ.comp_aemeasurable hV) hYφV,
    condMutualInfoRV_eq_mutualInfoRV_prod_of_indepFun hX hY hV hYV]
  simpa [Function.comp_def] using
    mutualInfoRV_comp_le hY (hV.prodMk hX) measurable_id (hφ.prodMap measurable_id)

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- If `(X, U)` is independent of `Y` under `P` on arbitrary measurable spaces, then
`mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P = mutualInfoRV X U P`. -/
theorem mutualInfoRV_prod_right_of_indepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hIndep : (fun ω ↦ (X ω, U ω)) ⟂ᵢ[P] Y) :
    mutualInfoRV X (fun ω ↦ (U ω, Y ω)) P = mutualInfoRV X U P := by
  have hUY : U ⟂ᵢ[P] Y := hIndep.comp₀ (hX.prodMk hU) hY measurable_snd.aemeasurable
    measurable_id.aemeasurable
  have hjoint : P.map (fun ω ↦ (X ω, (U ω, Y ω))) =
      ((P.map fun ω ↦ (X ω, U ω)).prod (P.map Y)).map MeasurableEquiv.prodAssoc := by
    rw [← hIndep.map_prod_eq_prod_map_map (hX.prodMk hU) hY,
      AEMeasurable.map_map_of_aemeasurable MeasurableEquiv.prodAssoc.measurable.aemeasurable
        ((hX.prodMk hU).prodMk hY)]
    rfl
  have hmarg : (P.map X).prod (P.map fun ω ↦ (U ω, Y ω)) =
      (((P.map X).prod (P.map U)).prod (P.map Y)).map MeasurableEquiv.prodAssoc := by
    rw [hUY.map_prod_eq_prod_map_map hU hY, Measure.prodAssoc_prod]
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX (hU.prodMk hY),
    Measure.snd_map_prodMk₀ hX (hU.prodMk hY), hjoint, hmarg,
    klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc,
    Measure.klDiv_prod_left (P.map Y), measure_univ, one_mul,
    ← Measure.fst_map_prodMk₀ hX hU, ← Measure.snd_map_prodMk₀ hX hU, ← mutualInfo_def,
    ← mutualInfoRV_def]

end ChainRuleAndInequalities

section FiniteAlphabetBounds

/-- **Finite-alphabet mutual information upper bound**: for any measurable space `α`, any finite
nonempty measurable singleton space `β`, and any probability measure `ρ` on `α × β`,
`mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card β))`. -/
theorem mutualInfo_le_log_card {α β : Type*} [MeasurableSpace α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    mutualInfo ρ ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
  let c : ℝ≥0 := Fintype.card β
  have hc_pos : (0 : ℝ≥0) < c := Nat.cast_pos.mpr Fintype.card_pos
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
  let ν₂ : Measure β := (c : ℝ≥0∞)⁻¹ • Measure.count
  have hν₂_univ : ν₂ Set.univ = 1 := by
    simp only [ν₂, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hc_ne ENNReal.coe_ne_top
  have hν₂ : IsProbabilityMeasure ν₂ := ⟨hν₂_univ⟩
  let σ : Measure (α × β) := ρ.fst.prod ν₂
  have hle : ρ ≤ (c : ℝ≥0∞) • σ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have hs_cov : s ⊆ ⋃ b : β, ((fun a : α ↦ (a, b)) ⁻¹' s) ×ˢ {b} := by
      rintro ⟨a, b⟩ hab
      exact Set.mem_iUnion.mpr ⟨b, ⟨hab, rfl⟩⟩
    have hρ_le : ρ s ≤ ∑ b : β, ρ.fst ((fun a : α ↦ (a, b)) ⁻¹' s) := by
      calc ρ s
          ≤ ρ (⋃ b : β, ((fun a : α ↦ (a, b)) ⁻¹' s) ×ˢ {b}) := measure_mono hs_cov
        _ ≤ ∑' b : β, ρ (((fun a : α ↦ (a, b)) ⁻¹' s) ×ˢ {b}) := measure_iUnion_le _
        _ = ∑ b : β, ρ (((fun a : α ↦ (a, b)) ⁻¹' s) ×ˢ {b}) := tsum_fintype _
        _ ≤ ∑ b : β, ρ (((fun a : α ↦ (a, b)) ⁻¹' s) ×ˢ Set.univ) :=
            Finset.sum_le_sum fun b _ ↦ measure_mono (Set.prod_mono_right (Set.subset_univ _))
        _ = ∑ b : β, ρ.fst ((fun a : α ↦ (a, b)) ⁻¹' s) := by
            have hpre : ∀ b : β, MeasurableSet ((fun a : α ↦ (a, b)) ⁻¹' s) := fun b ↦
              hs.preimage (by fun_prop)
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Set.prod_univ, ← Measure.fst_apply (hpre b)]
    have hσ_eq : (c : ℝ≥0∞) * σ s = ∑ b : β, ρ.fst ((fun a : α ↦ (a, b)) ⁻¹' s) := by
      simp only [σ, Measure.prod_apply_symm hs, ν₂, lintegral_smul_measure, lintegral_count,
        tsum_fintype, smul_eq_mul]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne ENNReal.coe_ne_top, one_mul]
    simpa only [smul_apply, smul_eq_mul, hσ_eq] using hρ_le
  have hinv_le : (c⁻¹ : ℝ≥0) • ρ ≤ σ := fun s ↦ by
    have hs := hle s
    simp only [smul_apply, smul_eq_mul, ENNReal.smul_def] at hs ⊢
    calc ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ s
        ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((c : ℝ≥0∞) * σ s) := by gcongr
      _ = σ s := by
          rw [← mul_assoc, ENNReal.coe_inv hc_pos.ne',
            ENNReal.inv_mul_cancel hc_ne ENNReal.coe_ne_top, one_mul]
  have hac : ρ ≪ σ := Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦
    nonpos_iff_eq_zero.mp (by simpa [smul_apply, smul_eq_mul, hs0] using hle s)
  have hrn_le : ∀ᵐ x ∂σ, (ρ.rnDeriv σ x).toReal ≤ (c : ℝ) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hinv_le,
      Measure.rnDeriv_smul_left ρ σ c⁻¹] with x hx1 hxsm
    have hx1' : (c⁻¹ • ρ).rnDeriv σ x ≤ 1 := hx1
    rw [hxsm] at hx1'
    have hmul : (c⁻¹ : ℝ≥0∞) * ρ.rnDeriv σ x ≤ 1 := by
      simpa [ENNReal.smul_def, ENNReal.coe_inv hc_pos.ne'] using hx1'
    have hle_c : ρ.rnDeriv σ x ≤ (c : ℝ≥0∞) := by
      calc ρ.rnDeriv σ x
          = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * ρ.rnDeriv σ x) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hc_ne ENNReal.coe_ne_top, one_mul]
        _ ≤ (c : ℝ≥0∞) * 1 := by gcongr
        _ = c := mul_one _
    exact ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg c) (by simpa using hle_c)
  let t : α × β → ℝ := fun x ↦ (ρ.rnDeriv σ x).toReal
  have ht_int : Integrable t σ := Measure.integrable_toReal_rnDeriv
  have ht_sum : ∫ x, t x ∂σ = 1 := by rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  let g : α × β → ℝ := fun x ↦ t x * Real.log (Fintype.card β) + 1 - t x
  have hg_int : Integrable g σ := ((ht_int.mul_const _).add (integrable_const 1)).sub ht_int
  have hg_val : ∫ x, g x ∂σ = Real.log (Fintype.card β) := by
    have h1 := ht_int.mul_const (Real.log (Fintype.card β))
    have h2 : Integrable (fun _ : α × β ↦ (1 : ℝ)) σ := integrable_const 1
    have hmul : ∫ x, t x * Real.log (Fintype.card β) ∂σ = Real.log (Fintype.card β) := by
      rw [integral_mul_const, ht_sum, one_mul]
    have hone : ∫ _x : α × β, (1 : ℝ) ∂σ = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    have h12 : Integrable (fun x ↦ t x * Real.log (Fintype.card β) + 1) σ := h1.add h2
    have hsub := integral_sub h12 ht_int
    have hadd := integral_add h1 h2
    rw [show ∫ x, g x ∂σ = ∫ x, (t x * Real.log (Fintype.card β) + 1 - t x) ∂σ from rfl,
      hsub, hadd, hmul, hone, ht_sum]
    ring
  have hkl_le_g : ∀ᵐ x ∂σ, klFun (t x) ≤ g x := by
    filter_upwards [hrn_le] with x hx
    have hx' : (ρ.rnDeriv σ x).toReal ≤ Fintype.card β := by simpa [c] using hx
    dsimp only [t, g]
    rw [klFun_apply]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (ρ.rnDeriv σ x).toReal) with ht0 | ht_pos
    · simp [← ht0]
    · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log ht_pos hx') ht_pos.le]
  have hkl_int : Integrable (fun x ↦ klFun (t x)) σ :=
    integrable_of_le_of_le (by fun_prop)
      (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg) hkl_le_g
      (integrable_const 0) hg_int
  have hkl_div_le : klDiv ρ σ ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
    rw [klDiv_eq_lintegral_klFun_of_ac hac, ← ofReal_integral_eq_lintegral_ofReal hkl_int
      (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal ((integral_mono_ae hkl_int hg_int hkl_le_g).trans_eq hg_val)
  exact (mutualInfo_le_klDiv_fst_prod ρ ν₂).trans hkl_div_le

/-- Mutual information of any finite measure on `α × β` is finite whenever `β` is a finite
measurable singleton space, for an arbitrary measurable space `α`. -/
theorem mutualInfo_ne_top_of_finite_right {α β : Type*} [MeasurableSpace α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] :
    mutualInfo ρ ≠ ∞ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [mutualInfo_zero]
  have hne : Nonempty (α × β) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hρ (Measure.eq_zero_of_isEmpty ρ)
  have hneβ : Nonempty β := ⟨(Classical.arbitrary (α × β)).2⟩
  let _ : Fintype β := Fintype.ofFinite β
  let c : ℝ≥0 := (ρ Set.univ).toNNReal
  have hc_ne : c ≠ 0 := (ENNReal.toNNReal_pos (by simp [hρ]) (measure_ne_top ρ Set.univ)).ne'
  let ρ₁ : Measure (α × β) := (c : ℝ≥0∞)⁻¹ • ρ
  have hρ₁_prob : IsProbabilityMeasure ρ₁ :=
    ⟨by simpa [ρ₁, smul_apply, smul_eq_mul, c, ENNReal.coe_toNNReal (measure_ne_top ρ Set.univ)]
      using ENNReal.inv_mul_cancel (by simp [hρ]) (measure_ne_top ρ Set.univ)⟩
  have hρ_eq : ρ = c • ρ₁ := by
    rw [← Measure.coe_nnreal_smul, ← smul_assoc, smul_eq_mul,
      ENNReal.coe_toNNReal (measure_ne_top ρ Set.univ),
      ENNReal.mul_inv_cancel (by simp [hρ]) (measure_ne_top ρ Set.univ), one_smul]
  have hmi₁ : mutualInfo ρ₁ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfo_le_log_card ρ₁)
  rw [mutualInfo_def] at hmi₁ ⊢
  obtain ⟨hac₁, hint₁⟩ := klDiv_ne_top_iff.1 hmi₁
  have hfst_eq : ρ.fst = (c : ℝ≥0∞) • ρ₁.fst := by
    ext s hs; simp [Measure.fst_apply hs, hρ_eq, Measure.coe_nnreal_smul]
  have hsnd_eq : ρ.snd = (c : ℝ≥0∞) • ρ₁.snd := by
    ext s hs; simp [Measure.snd_apply hs, hρ_eq, Measure.coe_nnreal_smul]
  have hprod_eq : ρ.fst.prod ρ.snd = (c * c : ℝ≥0) • (ρ₁.fst.prod ρ₁.snd) := by
    rw [hfst_eq, hsnd_eq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.coe_mul, Measure.coe_nnreal_smul]
  have hac : ρ ≪ ρ.fst.prod ρ.snd := by
    conv_lhs => rw [hρ_eq]
    conv_rhs => rw [hprod_eq]
    exact (hac₁.smul_left (c : ℝ≥0∞)).smul_right
      (ENNReal.coe_ne_zero.mpr (mul_ne_zero hc_ne hc_ne))
  have hint : Integrable (llr ρ (ρ.fst.prod ρ.snd)) ρ := by
    have hsm1 := llr_smul_nnreal_left (μ := ρ₁) (ν := ρ₁.fst.prod ρ₁.snd) hac₁ c hc_ne
    have hsm2 := llr_smul_nnreal_right (μ := c • ρ₁) (ν := ρ₁.fst.prod ρ₁.snd)
      (hac₁.smul_left (c : ℝ≥0∞)) (c * c) (mul_ne_zero hc_ne hc_ne)
    rw [← hρ_eq] at hsm1 hsm2
    have hsm1' : llr ρ (ρ₁.fst.prod ρ₁.snd) =ᵐ[ρ]
        fun x ↦ llr ρ₁ (ρ₁.fst.prod ρ₁.snd) x + Real.log c :=
      (by
        rw [hρ_eq, ← Measure.coe_nnreal_smul]
        exact Measure.AbsolutelyContinuous.rfl.smul_left _ : ρ ≪ ρ₁).ae_eq hsm1
    have hEq : llr ρ (ρ.fst.prod ρ.snd) =ᵐ[ρ] fun x ↦
        llr ρ₁ (ρ₁.fst.prod ρ₁.snd) x + Real.log c - Real.log ((c * c : ℝ≥0) : ℝ) := by
      filter_upwards [hsm2, hsm1'] with x hx2 hx1
      rw [hprod_eq, hx2, hx1]
    rw [integrable_congr hEq]
    exact (((hρ_eq ▸ hint₁.smul_measure_nnreal)).add (integrable_const _)).sub (integrable_const _)
  exact klDiv_ne_top hac hint

/-- **Finite-alphabet samplewise bound**: for any standard Borel `α` and finite nonempty
measurable singleton space `β`, `sampleCondMutualInfo X Y U P u ≤ ENNReal.ofReal (Real.log |β|)`
for every `u : γ`. -/
theorem sampleCondMutualInfo_le_log_card {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] (u : γ) :
    sampleCondMutualInfo X Y U P u ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
  rw [sampleCondMutualInfo_def]
  exact mutualInfo_le_log_card _

/-- Sample conditional mutual information is finite everywhere when `β` is finite with measurable
singletons. -/
theorem sampleCondMutualInfo_ne_top_of_finite_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] (u : γ) :
    sampleCondMutualInfo X Y U P u ≠ ∞ := by
  rw [sampleCondMutualInfo_def]
  exact mutualInfo_ne_top_of_finite_right _

/-- **Finite-alphabet upper bound** for conditional mutual information under a probability measure:
`condMutualInfoRV X Y U P ≤ ENNReal.ofReal (Real.log (Fintype.card β))`. -/
theorem condMutualInfoRV_le_log_card {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    condMutualInfoRV X Y U P ≤ ENNReal.ofReal (Real.log (Fintype.card β)) := by
  rw [condMutualInfoRV_def]
  let ρ := P.map fun ω ↦ (U ω, (X ω, Y ω))
  have hfst_le : ρ.fst Set.univ ≤ 1 := by
    rw [Measure.fst_univ]
    by_cases hm : AEMeasurable (fun ω ↦ (U ω, (X ω, Y ω))) P
    · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · dsimp only [ρ]
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hm (IsProbabilityMeasure.ne_zero P),
        measure_univ]
  calc ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
      ≤ ∫⁻ _, ENNReal.ofReal (Real.log (Fintype.card β)) ∂ρ.fst :=
        lintegral_mono fun z ↦ mutualInfo_le_log_card _
    _ = ENNReal.ofReal (Real.log (Fintype.card β)) * ρ.fst Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (Real.log (Fintype.card β)) * 1 := by gcongr
    _ = ENNReal.ofReal (Real.log (Fintype.card β)) := mul_one _

/-- Conditional mutual information under a finite measure is finite whenever `β` is a finite
nonempty measurable singleton space. -/
theorem condMutualInfoRV_ne_top_of_finite_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Finite β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (U : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    condMutualInfoRV X Y U P ≠ ∞ := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [condMutualInfoRV_def]
  let ρ := P.map fun ω ↦ (U ω, (X ω, Y ω))
  have hle : ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst ≤
      ENNReal.ofReal (Real.log (Fintype.card β)) * ρ.fst Set.univ := by
    calc ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
        ≤ ∫⁻ _, ENNReal.ofReal (Real.log (Fintype.card β)) ∂ρ.fst :=
          lintegral_mono fun z ↦ mutualInfo_le_log_card _
      _ = ENNReal.ofReal (Real.log (Fintype.card β)) * ρ.fst Set.univ := lintegral_const _
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ρ.fst Set.univ)) hle

end FiniteAlphabetBounds

section Witnesses

private lemma map_xor_uniformBool :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ xor p.1 p.2) =
      uniformBoolMeasure := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton u)]
  have hpre : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {u} =
      {(false, u)} ∪ {(true, !u)} := by
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases u <;> simp
  rw [hpre, measure_union (by cases u <;> simp) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  have hsum : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ =
        ((2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      show (2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ : ℝ≥0) = 2⁻¹ by norm_num]
    push_cast
    rfl
  exact hsum

private lemma map_diag_uniformBool :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ (p.1, p.1)) =
      diagonalBoolMeasure := by
  rw [diagonalBoolMeasure_def, show (fun p : Bool × Bool ↦ (p.1, p.1)) =
      (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_fst_xor_uniformBool :
    (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, u⟩ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (fun p : Bool × Bool ↦ (p.1, xor p.1 p.2)) ⁻¹' {(a, u)} = {(a, xor a u)} := by
    ext ⟨x, y⟩; cases x <;> cases y <;> cases a <;> cases u <;> simp
  rw [hpre, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  simp only [uniformBoolMeasure_singleton]

private lemma indepFun_fst_xor_uniformBool :
    Prod.fst ⟂ᵢ[uniformBoolMeasure.prod uniformBoolMeasure]
      (fun p : Bool × Bool ↦ xor p.1 p.2) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  refine (indepFun_iff_map_prod_eq_prod_map_map (μ := P) measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr ?_
  rw [show P.map Prod.fst = uniformBoolMeasure by rw [Measure.map_fst_prod, measure_univ, one_smul],
    map_xor_uniformBool, map_fst_xor_uniformBool]

/-- Exact evaluation of conditional mutual information for the XOR parity channel on `Bool × Bool`:
for independent fair coins `X = Prod.fst` and `Y = Prod.snd`, conditioning on `U = xor X Y` yields
`condMutualInfoRV X Y U (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2)`.
-/
theorem condMutualInfoRV_xor_bool :
    condMutualInfoRV Prod.fst Prod.snd (fun p : Bool × Bool ↦ xor p.1 p.2)
      (uniformBoolMeasure.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  let P := uniformBoolMeasure.prod uniformBoolMeasure
  let U : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  have hle : condMutualInfoRV Prod.fst Prod.snd U P ≤ ENNReal.ofReal (Real.log 2) := by
    simpa [Fintype.card_bool] using condMutualInfoRV_le_log_card Prod.fst Prod.snd U P
  have hge : ENNReal.ofReal (Real.log 2) ≤ condMutualInfoRV Prod.fst Prod.snd U P := by
    have hcomp : Prod.fst = (fun uy : Bool × Bool ↦ xor uy.1 uy.2) ∘
        (fun p : Bool × Bool ↦ (U p, p.2)) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [U]
    have hdpi := mutualInfoRV_comp_le (P := P) (X := Prod.fst) (Y := fun p ↦ (U p, p.2))
      measurable_fst.aemeasurable
      ((Measurable.of_discrete : Measurable U).prodMk measurable_snd).aemeasurable
      measurable_id (Measurable.of_discrete : Measurable fun uy : Bool × Bool ↦ xor uy.1 uy.2)
    have hdiag : mutualInfoRV Prod.fst Prod.fst P = ENNReal.ofReal (Real.log 2) := by
      rw [mutualInfoRV_def, map_diag_uniformBool, mutualInfo_diagonalBoolMeasure]
    have hchain := mutualInfoRV_prod_right_eq_add_condMutualInfoRV (P := P)
      (X := Prod.fst) (Y := Prod.snd) (U := U)
      measurable_fst.aemeasurable measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
    have hIU : mutualInfoRV Prod.fst U P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable
        Measurable.of_discrete.aemeasurable).mpr indepFun_fst_xor_uniformBool
    rw [show (id ∘ Prod.fst) = Prod.fst from rfl, ← hcomp, hdiag, hchain, hIU, zero_add] at hdpi
    exact hdpi
  exact le_antisymm hle hge

/-- **Domain-authentic non-vacuity witnesses on `Bool × Bool`**:
(1) independent fair coins `X, Y` conditioned on their XOR parity `U = xor X Y` satisfy
`I(X; Y) = 0` yet `0 < I(X; Y | U) < ∞`;
(2) conditioning on a shared cause `X = Y = U = Prod.fst` satisfies `0 < I(X; Y)` yet
`I(X; Y | U) = 0`. -/
theorem exists_condMutualInfoRV_xor_and_indep_witness :
    (∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (X Y U : Bool × Bool → Bool),
      Measurable X ∧ Measurable Y ∧ Measurable U ∧
        mutualInfoRV X Y P = 0 ∧ 0 < condMutualInfoRV X Y U P ∧
        condMutualInfoRV X Y U P ≠ ∞) ∧
    (∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (X Y U : Bool × Bool → Bool),
      Measurable X ∧ Measurable Y ∧ Measurable U ∧
        0 < mutualInfoRV X Y P ∧ condMutualInfoRV X Y U P = 0) := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨⟨P, hP, Prod.fst, Prod.snd, fun p ↦ xor p.1 p.2, measurable_fst, measurable_snd,
      Measurable.of_discrete, ?_, ?_, ?_⟩,
    ⟨P, hP, Prod.fst, Prod.fst, Prod.fst, measurable_fst, measurable_fst,
      measurable_fst, ?_, ?_⟩⟩
  · rw [mutualInfoRV_def, show P.map (fun p : Bool × Bool ↦ (p.1, p.2)) = P from Measure.map_id]
    exact mutualInfo_prod uniformBoolMeasure uniformBoolMeasure
  · rw [condMutualInfoRV_xor_bool, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · rw [condMutualInfoRV_xor_bool]; exact ENNReal.ofReal_ne_top
  · rw [mutualInfoRV_def, map_diag_uniformBool, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [condMutualInfoRV_eq_zero_iff_condIndepFun measurable_fst measurable_fst measurable_fst]
    exact condIndepFun_self_left measurable_fst measurable_fst

/-- **Concrete `IsCondDecoupled` witness**: comparing the XOR parity triple
`(Prod.fst, Prod.snd, xor)` under two fair coins with three independent fair coins on
`Bool × Bool × Bool` gives `IsCondDecoupled`, strictly distinct triple laws, and exact KL
identification `I_P(X; Y | U) = D((U, (X, Y))_# P ‖ (U', (X', Y'))_# P') = log 2`. -/
theorem exists_isCondDecoupled_xor_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (P' : Measure (Bool × Bool × Bool)) (_hP' : IsProbabilityMeasure P')
      (X Y U : Bool × Bool → Bool) (X' Y' U' : Bool × Bool × Bool → Bool),
      Measurable X ∧ Measurable Y ∧ Measurable U ∧
        Measurable X' ∧ Measurable Y' ∧ Measurable U' ∧
        IsCondDecoupled X Y U P X' Y' U' P' ∧
        P.map (fun ω ↦ (U ω, (X ω, Y ω))) ≠ P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) ∧
        condMutualInfoRV X Y U P =
          klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
            (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω'))) ∧
        0 < klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
          (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω'))) ∧
        klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
          (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω'))) ≠ ∞ := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let P' : Measure (Bool × Bool × Bool) :=
    uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)
  have hP : IsProbabilityMeasure P := inferInstance
  have hP' : IsProbabilityMeasure P' := inferInstance
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let U : Bool × Bool → Bool := fun p ↦ xor p.1 p.2
  let X' : Bool × Bool × Bool → Bool := fun t ↦ t.1
  let Y' : Bool × Bool × Bool → Bool := fun t ↦ t.2.1
  let U' : Bool × Bool × Bool → Bool := fun t ↦ t.2.2
  have hX' : Measurable X' := measurable_fst
  have hY' : Measurable Y' := measurable_fst.comp measurable_snd
  have hU' : Measurable U' := measurable_snd.comp measurable_snd
  have hP'_XU : P'.map (fun t ↦ (X' t, U' t)) = P := by
    rw [show (fun t : Bool × Bool × Bool ↦ (X' t, U' t)) = Prod.map id Prod.snd from rfl,
      ← Measure.map_prod_map uniformBoolMeasure P measurable_id measurable_snd,
      Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul]
  have hP'_YU : P'.map (fun t ↦ (Y' t, U' t)) = P := by
    rw [show (fun t : Bool × Bool × Bool ↦ (Y' t, U' t)) = Prod.snd from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hP_YU : P.map (fun p ↦ (Y p, U p)) = P := by
    have hcomp : (fun p : Bool × Bool ↦ (Y p, U p)) =
        (fun p : Bool × Bool ↦ (X p, U p)) ∘ Prod.swap := by
      funext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Y, U]
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap,
      Measure.prod_swap, map_fst_xor_uniformBool]
  have hP'_U : P'.map U' = uniformBoolMeasure := by
    rw [show U' = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hP'_UX : P'.map (fun t ↦ (U' t, X' t)) = P := by
    rw [show (fun t ↦ (U' t, X' t)) = Prod.swap ∘ (fun t ↦ (X' t, U' t)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hP'_XU, Measure.prod_swap]
  have hP'_UY : P'.map (fun t ↦ (U' t, Y' t)) = P := by
    rw [show (fun t ↦ (U' t, Y' t)) = Prod.swap ∘ (fun t ↦ (Y' t, U' t)) from rfl,
      ← Measure.map_map measurable_swap (by fun_prop), hP'_YU, Measure.prod_swap]
  have hcdX' : condDistrib X' U' P' =ᵐ[P'.map U'] Kernel.const Bool uniformBoolMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd hU'.aemeasurable hX'.aemeasurable
      (by rw [hP'_U, hP'_UX, Measure.compProd_const])
  have hcdY' : condDistrib Y' U' P' =ᵐ[P'.map U'] Kernel.const Bool uniformBoolMeasure :=
    condDistrib_ae_eq_of_measure_eq_compProd hU'.aemeasurable hY'.aemeasurable
      (by rw [hP'_U, hP'_UY, Measure.compProd_const])
  have hP'_triple : P'.map (fun t ↦ (U' t, (X' t, Y' t))) = P' := by
    refine Measure.ext_of_singleton fun ⟨u, x, y⟩ ↦ ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have hpre : (fun t : Bool × Bool × Bool ↦ (U' t, (X' t, Y' t))) ⁻¹' {(u, (x, y))} =
        {(x, (y, u))} := by
      ext ⟨a, b, c⟩; simp [X', Y', U', Prod.ext_iff, and_comm, and_assoc]
    rw [hpre]
    simp only [P', ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton]
  have hdec : IsCondDecoupled X Y U P X' Y' U' P' := by
    refine ⟨hP'_XU.trans map_fst_xor_uniformBool.symm, hP'_YU.trans hP_YU.symm, ?_⟩
    rw [Measure.compProd_congr (kernel_prod_congr_ae hcdX' hcdY'), Kernel.prod_const,
      Measure.compProd_const, hP'_U, hP'_triple]
  have hne_law :
      P.map (fun ω ↦ (U ω, (X ω, Y ω))) ≠ P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) := by
    intro heq
    have happ := congrArg (fun ν : Measure (Bool × Bool × Bool) ↦ ν {(false, (false, true))}) heq
    have hlhs : P.map (fun ω ↦ (U ω, (X ω, Y ω))) {(false, (false, true))} = 0 := by
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      have hpre :
          (fun ω : Bool × Bool ↦ (U ω, (X ω, Y ω))) ⁻¹' {(false, (false, true))} = ∅ := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [X, Y, U]
      rw [hpre, measure_empty]
    have hrhs : P'.map (fun ω' ↦ (U' ω', (X' ω', Y' ω'))) {(false, (false, true))} =
        (8 : ℝ≥0∞)⁻¹ := by
      rw [hP'_triple]
      simp only [P', ← Set.singleton_prod_singleton, Measure.prod_prod,
        uniformBoolMeasure_singleton]
      rw [show (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) =
          ((2⁻¹ * (2⁻¹ * 2⁻¹) : ℝ≥0) : ℝ≥0∞) by simp,
        show (2⁻¹ * (2⁻¹ * 2⁻¹) : ℝ≥0) = 8⁻¹ by norm_num]
      simp
    rw [hlhs, hrhs] at happ
    exact ENNReal.inv_ne_zero.mpr (by norm_num) happ.symm
  have hkl : condMutualInfoRV X Y U P =
      klDiv (P.map fun ω ↦ (U ω, (X ω, Y ω)))
        (P'.map fun ω' ↦ (U' ω', (X' ω', Y' ω'))) :=
    hdec.condMutualInfoRV_eq_klDiv measurable_fst.aemeasurable measurable_snd.aemeasurable
      Measurable.of_discrete.aemeasurable hX'.aemeasurable hY'.aemeasurable hU'.aemeasurable
  refine ⟨P, hP, P', hP', X, Y, U, X', Y', U', measurable_fst, measurable_snd,
    Measurable.of_discrete, hX', hY', hU', hdec, hne_law, hkl, ?_, ?_⟩
  · rw [← hkl, condMutualInfoRV_xor_bool, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  · rw [← hkl, condMutualInfoRV_xor_bool]; exact ENNReal.ofReal_ne_top

end Witnesses

end InformationTheory
