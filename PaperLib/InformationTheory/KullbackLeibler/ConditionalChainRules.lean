module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Conditional Mutual Information: Finite-Measure Chain Rules, Invariance, and Absorption

This module extends the conditional mutual information API in
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo` and
`PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation` with:

- positive scaling under finite measures (`InformationTheory.condMutualInfoRV_smul`);
- constant conditioning removal without singleton measurability assumptions
  (`InformationTheory.condMutualInfoRV_const_cond_of_measurable`);
- finite-measure conditional chain rules following the second-factor-first convention
  (`InformationTheory.condMutualInfoRV_prod_right`, `InformationTheory.condMutualInfoRV_prod_left`);
- one-sided equivalence invariance, conditioning reassociation, and deterministic redundancy
  invariance (`InformationTheory.condMutualInfoRV_comp_equiv_left`,
  `InformationTheory.condMutualInfoRV_comp_equiv_right`,
  `InformationTheory.condMutualInfoRV_cond_comp`,
  `InformationTheory.condMutualInfoRV_cond_pair_const`,
  `InformationTheory.condMutualInfoRV_reassoc_cond`);
- deterministic vanishing and exogenous-noise Markov-chain conditional independence
  (`InformationTheory.condMutualInfoRV_eq_zero_of_comp_right`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_comp_left`,
  `InformationTheory.condMutualInfoRV_prod_comp_right`,
  `InformationTheory.condMutualInfoRV_prod_comp_left`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun_comp_right`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun_comp_cond`).

## Main declarations

* `InformationTheory.condMutualInfoRV_smul`: scaling law
  $I_{c P}(X; Y \mid Z) = c\, I_P(X; Y \mid Z)$ for non-negative finite weights $c$.
* `InformationTheory.condMutualInfoRV_const_cond_of_measurable`: constant conditioning reduction
  $I_P(X; Y \mid c) = I_P(X; Y)$ on arbitrary measurable conditioning spaces.
* `InformationTheory.condMutualInfoRV_prod_right`,
  `InformationTheory.condMutualInfoRV_prod_left`: finite-measure conditional chain rules
  $I_P(X; (Y, W) \mid Z) = I_P(X; W \mid Z) + I_P(X; Y \mid (W, Z))$ and left-argument analogue.
* `InformationTheory.condMutualInfoRV_comp_equiv_left`,
  `InformationTheory.condMutualInfoRV_comp_equiv_right`,
  `InformationTheory.condMutualInfoRV_cond_comp`,
  `InformationTheory.condMutualInfoRV_cond_pair_const`,
  `InformationTheory.condMutualInfoRV_reassoc_cond`: equivalence and deterministic conditioning
  invariances.
* `InformationTheory.condMutualInfoRV_eq_zero_of_comp_right`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_comp_left`,
  `InformationTheory.condMutualInfoRV_prod_comp_right`,
  `InformationTheory.condMutualInfoRV_prod_comp_left`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun_comp_right`,
  `InformationTheory.condMutualInfoRV_eq_zero_of_indepFun_comp_cond`: deterministic vanishing and
  exogenous-noise Markov conditioning identities.

## References

* Milan S. Derpich, Eduardo I. Silva, Jan Østergaard, *Fundamental Inequalities and Identities
  Involving Mutual and Directed Informations in Closed-Loop Systems*, arXiv:1301.6427 (2013)
  (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section ScalingAndChainRules

variable {Ω α β γ δ η : Type*}
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]

/-- Conditional mutual information scales linearly under non-negative `NNReal` rescaling of a
finite ambient measure: $I_{c P}(X; Y \mid Z) = c\, I_P(X; Y \mid Z)$. -/
theorem condMutualInfoRV_smul (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    {P : Measure Ω} [IsFiniteMeasure P] (c : ℝ≥0) :
    condMutualInfoRV X Y Z (c • P) = (c : ℝ≥0∞) * condMutualInfoRV X Y Z P := by
  by_cases hc : c = 0
  · subst hc
    simp
  by_cases hP0 : P = 0
  · subst hP0
    simp
  by_cases hmeas : AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) P
  · let ρ : Measure (γ × (α × β)) := P.map fun ω ↦ (Z ω, (X ω, Y ω))
    let ρsmul : Measure (γ × (α × β)) := (c • P).map fun ω ↦ (Z ω, (X ω, Y ω))
    have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ρsmul := Measure.isFiniteMeasure_map _ _
    have hρ_smul : ρsmul = (c : ℝ≥0∞) • ρ := by
      dsimp only [ρsmul, ρ]
      rw [← Measure.coe_nnreal_smul, Measure.map_smul (c : ℝ≥0∞) hmeas]
    have hfst : ρsmul.fst = (c : ℝ≥0∞) • ρ.fst := by
      ext s hs
      rw [Measure.fst_apply hs, hρ_smul, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
        Measure.fst_apply hs]
    have hcomp : ρsmul = ρsmul.fst ⊗ₘ ρ.condKernel := by
      rw [hfst, hρ_smul]
      conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
      ext s hs
      rw [smul_apply, smul_eq_mul, Measure.compProd_apply hs, Measure.compProd_apply hs,
        lintegral_smul_measure, smul_eq_mul]
    have hae := eq_condKernel_of_measure_eq_compProd ρ.condKernel hcomp
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    change ∫⁻ z, mutualInfo (ρsmul.condKernel z) ∂ρsmul.fst =
      (c : ℝ≥0∞) * ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
    rw [lintegral_congr_ae (by filter_upwards [hae] with z hz; rw [← hz]), hfst,
      lintegral_smul_measure, smul_eq_mul]
  · have hPc : P = c⁻¹ • (c • P) := by
      rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_smul,
        ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one, one_smul]
    have hP_ac : P ≪ c • P := by
      conv_lhs => rw [hPc, ← Measure.coe_nnreal_smul]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have hnot_smul : ¬ AEMeasurable (fun ω ↦ (Z ω, (X ω, Y ω))) (c • P) :=
      fun h ↦ hmeas (h.mono_ac hP_ac)
    have hsmul_ne : c • P ≠ 0 := by
      intro h0
      apply hP0
      rw [hPc, h0, smul_zero]
    have hmapP := Measure.map_of_not_aemeasurable_of_ne_zero hmeas hP0
    have hmapS := Measure.map_of_not_aemeasurable_of_ne_zero hnot_smul hsmul_ne
    have hdirac_rv : ∀ {Q : Measure Ω} [IsFiniteMeasure Q] (p : γ × (α × β)),
        Q.map (fun ω ↦ (Z ω, (X ω, Y ω))) = Measure.dirac p →
        condMutualInfoRV X Y Z Q = 0 := by
      intro Q _ p hmap
      rw [condMutualInfoRV_def]
      have hcong : ∀ {μ₁ μ₂ : Measure (γ × (α × β))} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
          μ₁ = μ₂ → (∫⁻ z, mutualInfo (μ₁.condKernel z) ∂μ₁.fst) =
            ∫⁻ z, mutualInfo (μ₂.condKernel z) ∂μ₂.fst := by
        intro μ₁ μ₂ _ _ h; subst h; rfl
      refine (hcong hmap).trans ?_
      have hfst_p : (Measure.dirac p).fst = Measure.dirac p.1 := by
        ext s hs
        rw [Measure.fst_apply hs, Measure.dirac_apply' _ (measurable_fst hs),
          Measure.dirac_apply' _ hs]
        rfl
      have hfst_p2 : (Measure.dirac p.2).fst = Measure.dirac p.2.1 := by
        ext s hs
        rw [Measure.fst_apply hs, Measure.dirac_apply' _ (measurable_fst hs),
          Measure.dirac_apply' _ hs]
        rfl
      have hsnd_p2 : (Measure.dirac p.2).snd = Measure.dirac p.2.2 := by
        ext s hs
        rw [Measure.snd_apply hs, Measure.dirac_apply' _ (measurable_snd hs),
          Measure.dirac_apply' _ hs]
        rfl
      have hcomp : Measure.dirac p =
          (Measure.dirac p).fst ⊗ₘ Kernel.const γ (Measure.dirac p.2) := by
        rw [hfst_p, Measure.compProd_const, Measure.dirac_prod_dirac]
      have hae := eq_condKernel_of_measure_eq_compProd (Kernel.const γ (Measure.dirac p.2)) hcomp
      refine (lintegral_congr_ae (by filter_upwards [hae] with z hz; rw [← hz])).trans ?_
      simp [mutualInfo_def, hfst_p2, hsnd_p2, Measure.dirac_prod_dirac, klDiv_self]
    rw [hdirac_rv _ hmapS, hdirac_rv _ hmapP, mul_zero]

/-- Conditioning on a constant random variable recovers unconditional mutual information on any
measurable conditioning space without requiring measurable singletons. -/
theorem condMutualInfoRV_const_cond_of_measurable {X : Ω → α} {Y : Ω → β} (c : γ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    condMutualInfoRV X Y (fun _ : Ω ↦ c) P = mutualInfoRV X Y P := by
  let Z : Ω → α × β := fun ω ↦ (X ω, Y ω)
  have hZ : AEMeasurable Z P := hX.prodMk hY
  have hmap : P.map (fun _ : Ω ↦ c) = Measure.dirac c := by
    rw [Measure.map_const, measure_univ, one_smul]
  have hcdX : condDistrib X (fun _ : Ω ↦ c) P =ᵐ[Measure.dirac c] Kernel.const γ (P.map X) := by
    rw [← hmap]
    refine condDistrib_ae_eq_of_measure_eq_compProd aemeasurable_const hX ?_
    rw [hmap, Measure.compProd_const]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk hX) (hs.prod ht),
      Measure.map_apply_of_aemeasurable hX ht, Measure.dirac_apply' _ hs]
    by_cases hc : c ∈ s <;> simp [hc, Set.mk_preimage_prod]
  have hcdY : condDistrib Y (fun _ : Ω ↦ c) P =ᵐ[Measure.dirac c] Kernel.const γ (P.map Y) := by
    rw [← hmap]
    refine condDistrib_ae_eq_of_measure_eq_compProd aemeasurable_const hY ?_
    rw [hmap, Measure.compProd_const]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk hY) (hs.prod ht),
      Measure.map_apply_of_aemeasurable hY ht, Measure.dirac_apply' _ hs]
    by_cases hc : c ∈ s <;> simp [hc, Set.mk_preimage_prod]
  have hprod :
      (Measure.dirac c) ⊗ₘ (condDistrib X (fun _ : Ω ↦ c) P ×ₖ condDistrib Y (fun _ : Ω ↦ c) P) =
        (Measure.dirac c).prod ((P.map X).prod (P.map Y)) := by
    have hker :
        condDistrib X (fun _ : Ω ↦ c) P ×ₖ condDistrib Y (fun _ : Ω ↦ c) P =ᵐ[Measure.dirac c]
          Kernel.const γ ((P.map X).prod (P.map Y)) := by
      filter_upwards [hcdX, hcdY] with u huX huY
      rw [Kernel.prod_apply, Kernel.const_apply, huX, huY, Kernel.const_apply, Kernel.const_apply]
    rw [Measure.compProd_congr hker, Measure.compProd_const]
  have hjoint :
      P.map (fun ω ↦ (c, Z ω)) = (Measure.dirac c).prod (P.map Z) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_const.prodMk hZ) (hs.prod ht),
      Measure.map_apply_of_aemeasurable hZ ht, Measure.dirac_apply' _ hs]
    by_cases hc : c ∈ s <;> simp [hc, Set.mk_preimage_prod]
  have hfst_eq : (P.map Z).fst = P.map X := Measure.fst_map_prodMk₀ hX hY
  have hsnd_eq : (P.map Z).snd = P.map Y := Measure.snd_map_prodMk₀ hX hY
  rw [condMutualInfoRV_eq_klDiv_compProd hX hY aemeasurable_const, hmap, hprod, hjoint,
    mutualInfoRV_def, mutualInfo_def, hfst_eq, hsnd_eq]
  refine le_antisymm ?_ ?_
  · have hm : Measurable (fun p : α × β ↦ (c, p)) := measurable_const.prodMk measurable_id
    have h := klDiv_map_le (P.map Z) ((P.map X).prod (P.map Y)) hm
    have hmapL : (P.map Z).map (fun p : α × β ↦ (c, p)) = (Measure.dirac c).prod (P.map Z) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hm (hs.prod ht), Measure.dirac_apply' _ hs]
      by_cases hc : c ∈ s <;> simp [hc]
    have hmapR : ((P.map X).prod (P.map Y)).map (fun p : α × β ↦ (c, p)) =
        (Measure.dirac c).prod ((P.map X).prod (P.map Y)) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [Measure.map_apply hm (hs.prod ht), Measure.dirac_apply' _ hs]
      by_cases hc : c ∈ s <;> simp [hc]
    rwa [hmapL, hmapR] at h
  · have h := klDiv_map_le ((Measure.dirac c).prod (P.map Z))
      ((Measure.dirac c).prod ((P.map X).prod (P.map Y))) measurable_snd
    simp_rw [Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma condMutualInfoRV_eq_of_measure_eq
    {δ₁ δ₂ δ₃ : Type*} [MeasurableSpace δ₁] [StandardBorelSpace δ₁] [Nonempty δ₁]
    [MeasurableSpace δ₂] [StandardBorelSpace δ₂] [Nonempty δ₂] [MeasurableSpace δ₃]
    (A : Ω → δ₁) (B : Ω → δ₂) (C : Ω → δ₃) {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P = Q) :
    condMutualInfoRV A B C P = condMutualInfoRV A B C Q := by
  subst hPQ
  rfl

/-- **Conditional chain rule (right argument)** for finite measures, pulling out the second factor
first: $I_P(X; (Y, W) \mid Z) = I_P(X; W \mid Z) + I_P(X; Y \mid (W, Z))$. -/
theorem condMutualInfoRV_prod_right {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hW : AEMeasurable W P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P =
      condMutualInfoRV X W Z P + condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P := by
  by_cases hP0 : P = 0
  · subst hP0
    simp
  let c : ℝ≥0 := (P Set.univ).toNNReal
  have hc_pos : 0 < c := ENNReal.toNNReal_pos (by simp [hP0]) (measure_ne_top P Set.univ)
  let P₁ : Measure Ω := c⁻¹ • P
  have hP₁ : IsProbabilityMeasure P₁ :=
    ⟨by
      dsimp only [P₁]
      rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
        ENNReal.coe_inv hc_pos.ne', ENNReal.coe_toNNReal (measure_ne_top P Set.univ)]
      exact ENNReal.inv_mul_cancel (by simp [hP0]) (measure_ne_top P Set.univ)⟩
  have hP_eq : P = c • P₁ := by
    dsimp only [P₁]
    rw [← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_smul,
      ← ENNReal.coe_mul, mul_inv_cancel₀ hc_pos.ne', ENNReal.coe_one, one_smul]
  have hP₁_ac : P₁ ≪ P := by
    dsimp only [P₁]
    rw [← Measure.coe_nnreal_smul]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hX₁ : AEMeasurable X P₁ := hX.mono_ac hP₁_ac
  have hY₁ : AEMeasurable Y P₁ := hY.mono_ac hP₁_ac
  have hW₁ : AEMeasurable W P₁ := hW.mono_ac hP₁_ac
  have hZ₁ : AEMeasurable Z P₁ := hZ.mono_ac hP₁_ac
  have hswap :
      condMutualInfoRV X (fun ω ↦ (W ω, Y ω)) Z P₁ =
        condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P₁ :=
    condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α) MeasurableEquiv.prodComm
      hX₁ (hY₁.prodMk hW₁) hZ₁
  have hprob :
      condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P₁ =
        condMutualInfoRV X W Z P₁ + condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P₁ := by
    rw [← hswap]
    exact condMutualInfoRV_prod_right_eq_add hX₁ hW₁ hY₁ hZ₁
  rw [condMutualInfoRV_eq_of_measure_eq X (fun ω ↦ (Y ω, W ω)) Z hP_eq,
    condMutualInfoRV_eq_of_measure_eq X W Z hP_eq,
    condMutualInfoRV_eq_of_measure_eq X Y (fun ω ↦ (W ω, Z ω)) hP_eq,
    condMutualInfoRV_smul _ _ _ (P := P₁) c, condMutualInfoRV_smul _ _ _ (P := P₁) c,
    condMutualInfoRV_smul _ _ _ (P := P₁) c, hprob, mul_add]

/-- **Conditional chain rule (left argument)** for finite measures, pulling out the second factor
first: $I_P((X, W); Y \mid Z) = I_P(W; Y \mid Z) + I_P(X; Y \mid (W, Z))$. -/
theorem condMutualInfoRV_prod_left {X : Ω → α} {W : Ω → δ} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hW : AEMeasurable W P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoRV (fun ω ↦ (X ω, W ω)) Y Z P =
      condMutualInfoRV W Y Z P + condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P := by
  rw [condMutualInfoRV_comm (hX.prodMk hW) hY hZ,
    condMutualInfoRV_prod_right hY hX hW hZ,
    condMutualInfoRV_comm hY hW hZ,
    condMutualInfoRV_comm hY hX (hW.prodMk hZ)]

end ScalingAndChainRules

section InvarianceAndAbsorption

variable {Ω α α' β β' γ γ₁ γ₂ γ₃ δ η ξ : Type*}
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  [MeasurableSpace γ] [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace γ₃]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
  [MeasurableSpace ξ]

/-- Invariance of `condMutualInfoRV` under a measurable equivalence in the first argument. -/
theorem condMutualInfoRV_comp_equiv_left (e : α ≃ᵐ α')
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV (e ∘ A) B C P = condMutualInfoRV A B C P :=
  condMutualInfoRV_comp_equiv e (MeasurableEquiv.refl β) hA hB hC

/-- Invariance of `condMutualInfoRV` under a measurable equivalence in the second argument. -/
theorem condMutualInfoRV_comp_equiv_right (e : β ≃ᵐ β')
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV A (e ∘ B) C P = condMutualInfoRV A B C P :=
  condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α) e hA hB hC

/-- Augmenting the conditioning variable by a measurable deterministic function of itself leaves
conditional mutual information unchanged: $I_P(A; B \mid (C, f(C))) = I_P(A; B \mid C)$. -/
theorem condMutualInfoRV_cond_comp
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {f : γ → ξ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) (hf : Measurable f) :
    condMutualInfoRV A B (fun ω ↦ (C ω, f (C ω))) P = condMutualInfoRV A B C P := by
  let φ : γ → γ × ξ := fun c ↦ (c, f c)
  have hφ : Measurable φ := measurable_id.prodMk hf
  have hAB : AEMeasurable (fun ω ↦ (A ω, B ω)) P := hA.prodMk hB
  let κA : Kernel (γ × ξ) α := (condDistrib A C P).comap Prod.fst measurable_fst
  let κB : Kernel (γ × ξ) β := (condDistrib B C P).comap Prod.fst measurable_fst
  have hcdA : condDistrib A (φ ∘ C) P =ᵐ[P.map (φ ∘ C)] κA := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hφ.comp_aemeasurable hC) hA ?_
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hpre : (fun ω ↦ ((φ ∘ C) ω, A ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (C ω, A ω)) ⁻¹' ((φ ⁻¹' s) ×ˢ t) := by
      ext ω; simp [φ]
    rw [Measure.compProd_apply_prod hs ht,
      show P.map (φ ∘ C) = (P.map C).map φ from
        (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hC).symm,
      ← lintegral_indicator hs,
      lintegral_map ((Kernel.measurable_coe κA ht).indicator hs) hφ,
      Measure.map_apply_of_aemeasurable ((hφ.comp_aemeasurable hC).prodMk hA) (hs.prod ht), hpre,
      ← Measure.map_apply_of_aemeasurable (hC.prodMk hA) ((hφ hs).prod ht),
      ← compProd_map_condDistrib hC hA,
      Measure.compProd_apply_prod (hφ hs) ht,
      ← lintegral_indicator (hφ hs)]
    refine lintegral_congr fun c ↦ ?_
    by_cases hc : φ c ∈ s <;> simp [hc, κA, φ]
  have hcdB : condDistrib B (φ ∘ C) P =ᵐ[P.map (φ ∘ C)] κB := by
    refine condDistrib_ae_eq_of_measure_eq_compProd (hφ.comp_aemeasurable hC) hB ?_
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hpre : (fun ω ↦ ((φ ∘ C) ω, B ω)) ⁻¹' (s ×ˢ t) =
        (fun ω ↦ (C ω, B ω)) ⁻¹' ((φ ⁻¹' s) ×ˢ t) := by
      ext ω; simp [φ]
    rw [Measure.compProd_apply_prod hs ht,
      show P.map (φ ∘ C) = (P.map C).map φ from
        (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hC).symm,
      ← lintegral_indicator hs,
      lintegral_map ((Kernel.measurable_coe κB ht).indicator hs) hφ,
      Measure.map_apply_of_aemeasurable ((hφ.comp_aemeasurable hC).prodMk hB) (hs.prod ht), hpre,
      ← Measure.map_apply_of_aemeasurable (hC.prodMk hB) ((hφ hs).prod ht),
      ← compProd_map_condDistrib hC hB,
      Measure.compProd_apply_prod (hφ hs) ht,
      ← lintegral_indicator (hφ hs)]
    refine lintegral_congr fun c ↦ ?_
    by_cases hc : φ c ∈ s <;> simp [hc, κB, φ]
  have hprod_ae : condDistrib A (φ ∘ C) P ×ₖ condDistrib B (φ ∘ C) P =ᵐ[P.map (φ ∘ C)]
      (κA ×ₖ κB) := by
    filter_upwards [hcdA, hcdB] with p hpA hpB
    rw [Kernel.prod_apply, Kernel.prod_apply, hpA, hpB]
  have hprod :
      (P.map (φ ∘ C)) ⊗ₘ (κA ×ₖ κB) =
        ((P.map C) ⊗ₘ (condDistrib A C P ×ₖ condDistrib B C P)).map (Prod.map φ id) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hpre : Prod.map φ id ⁻¹' (s ×ˢ t) = (φ ⁻¹' s) ×ˢ t := by
      ext ⟨c, p⟩; rfl
    rw [Measure.compProd_apply_prod hs ht,
      show P.map (φ ∘ C) = (P.map C).map φ from
        (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hC).symm,
      ← lintegral_indicator hs,
      lintegral_map ((Kernel.measurable_coe (κA ×ₖ κB) ht).indicator hs) hφ,
      Measure.map_apply (hφ.prodMap measurable_id) (hs.prod ht), hpre,
      Measure.compProd_apply_prod (hφ hs) ht, ← lintegral_indicator (hφ hs)]
    refine lintegral_congr fun c ↦ ?_
    by_cases hc : φ c ∈ s <;> simp [hc, Kernel.prod_apply, κA, κB, φ]
  have hjoint :
      P.map (fun ω ↦ ((φ ∘ C) ω, (A ω, B ω))) =
        (P.map fun ω ↦ (C ω, (A ω, B ω))).map (Prod.map φ id) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hφ.prodMap measurable_id).aemeasurable
      (hC.prodMk hAB)]
    rfl
  change condMutualInfoRV A B (φ ∘ C) P = condMutualInfoRV A B C P
  rw [condMutualInfoRV_eq_klDiv_compProd hA hB (hφ.comp_aemeasurable hC),
    condMutualInfoRV_eq_klDiv_compProd hA hB hC, hjoint,
    Measure.compProd_congr hprod_ae, hprod]
  refine le_antisymm (klDiv_map_le _ _ (hφ.prodMap measurable_id)) ?_
  have hback := klDiv_map_le
    ((P.map fun ω ↦ (C ω, (A ω, B ω))).map (Prod.map φ id))
    (((P.map C) ⊗ₘ (condDistrib A C P ×ₖ condDistrib B C P)).map (Prod.map φ id))
    (measurable_fst.prodMap measurable_id)
  have hcomp : (Prod.map (Prod.fst : γ × ξ → γ) (id : α × β → α × β)) ∘
      Prod.map φ id = id := by
    ext ⟨c, p⟩ <;> rfl
  rwa [Measure.map_map (measurable_fst.prodMap measurable_id) (hφ.prodMap measurable_id),
    Measure.map_map (measurable_fst.prodMap measurable_id) (hφ.prodMap measurable_id),
    hcomp, Measure.map_id, Measure.map_id] at hback

/-- Adjoining a constant to the right of the conditioning statistic does not change conditional
mutual information. -/
theorem condMutualInfoRV_cond_pair_const
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} (c : ξ) {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    condMutualInfoRV A B (fun ω ↦ (C ω, c)) P = condMutualInfoRV A B C P :=
  condMutualInfoRV_cond_comp hA hB hC (measurable_const : Measurable fun _ : γ ↦ c)

/-- Reassociating and swapping the first two coordinates of a triple conditioning variable leaves
`condMutualInfoRV` unchanged. -/
theorem condMutualInfoRV_reassoc_cond
    {A : Ω → α} {B : Ω → β} {C₁ : Ω → γ₁} {C₂ : Ω → γ₂} {C₃ : Ω → γ₃}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC₁ : AEMeasurable C₁ P)
    (hC₂ : AEMeasurable C₂ P) (hC₃ : AEMeasurable C₃ P) :
    condMutualInfoRV A B (fun ω ↦ (C₁ ω, (C₂ ω, C₃ ω))) P =
      condMutualInfoRV A B (fun ω ↦ (C₂ ω, C₁ ω, C₃ ω)) P := by
  let e : γ₁ × (γ₂ × γ₃) ≃ᵐ γ₂ × (γ₁ × γ₃) :=
    { toFun := fun p ↦ (p.2.1, (p.1, p.2.2))
      invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      measurable_toFun :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun :=
        (measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
  exact (condMutualInfoRV_comp_cond_equiv e hA hB (hC₁.prodMk (hC₂.prodMk hC₃))).symm

/-- Conditional mutual information vanishes when the second variable is a measurable deterministic
function of the conditioning variable: $I_P(A; f(C) \mid C) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_comp_right
    {A : Ω → α} {C : Ω → γ} {f : γ → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hC : AEMeasurable C P) (hf : Measurable f) :
    condMutualInfoRV A (f ∘ C) C P = 0 := by
  have hcd : condDistrib (f ∘ C) C P =ᵐ[P.map C] Kernel.deterministic f hf := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hC (hf.comp_aemeasurable hC) ?_
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hpre : (fun ω ↦ (C ω, (f ∘ C) ω)) ⁻¹' (s ×ˢ t) = C ⁻¹' (s ∩ f ⁻¹' t) := by
      ext ω; simp [Function.comp_apply]
    rw [Measure.map_apply_of_aemeasurable (hC.prodMk (hf.comp_aemeasurable hC)) (hs.prod ht), hpre,
      ← Measure.map_apply_of_aemeasurable hC (hs.inter (hf ht)),
      Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
    have hdet : ∀ c : γ, s.indicator (fun c ↦ Kernel.deterministic f hf c t) c =
        (s ∩ f ⁻¹' t).indicator 1 c := fun c ↦ by
      by_cases hc : c ∈ s <;> by_cases hfc : f c ∈ t <;>
        simp [hc, hfc, Kernel.deterministic_apply' hf c ht]
    simp_rw [hdet]
    rw [lintegral_indicator (hs.inter (hf ht))]
    simp
  have hprod :
      (P.map C) ⊗ₘ (condDistrib A C P ×ₖ condDistrib (f ∘ C) C P) =
        P.map fun ω ↦ (C ω, (A ω, (f ∘ C) ω)) := by
    have hker :
        condDistrib A C P ×ₖ condDistrib (f ∘ C) C P =ᵐ[P.map C]
          condDistrib A C P ×ₖ Kernel.deterministic f hf := by
      filter_upwards [hcd] with c hc
      rw [Kernel.prod_apply, Kernel.prod_apply, hc]
    rw [Measure.compProd_congr hker]
    refine (Measure.ext_prod fun {s t} hs ht ↦ ?_).symm
    let ψ : γ × α → γ × (α × β) := fun p ↦ (p.1, (p.2, f p.1))
    have hψ : Measurable ψ :=
      measurable_fst.prodMk (measurable_snd.prodMk (hf.comp measurable_fst))
    have hmap : P.map (fun ω ↦ (C ω, (A ω, (f ∘ C) ω))) =
        (P.map fun ω ↦ (C ω, A ω)).map ψ :=
      (AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hC.prodMk hA)).symm
    rw [hmap, ← compProd_map_condDistrib hC hA,
      Measure.map_apply hψ (hs.prod ht),
      Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs,
      Measure.compProd_apply (hψ (hs.prod ht))]
    refine lintegral_congr fun c ↦ ?_
    by_cases hc : c ∈ s
    · simp only [hc, Set.indicator_of_mem]
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.prod_dirac]
      let g : α → α × β := fun a ↦ (a, f c)
      have hg : Measurable g := measurable_id.prodMk measurable_const
      have hset : g ⁻¹' t = Prod.mk c ⁻¹' (ψ ⁻¹' (s ×ˢ t)) := by
        ext a; simp [g, ψ, hc]
      change ((condDistrib A C P) c) (Prod.mk c ⁻¹' (ψ ⁻¹' (s ×ˢ t))) =
        (((condDistrib A C P) c).map g) t
      rw [Measure.map_apply hg ht, hset]
    · rw [Set.indicator_of_notMem hc]
      have hset : Prod.mk c ⁻¹' (ψ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext a; simp [ψ, hc]
      rw [hset, measure_empty]
  rw [condMutualInfoRV_eq_klDiv_compProd hA (hf.comp_aemeasurable hC) hC, hprod, klDiv_self]

/-- Conditional mutual information vanishes when the first variable is a measurable deterministic
function of the conditioning variable: $I_P(f(C); B \mid C) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_comp_left
    {B : Ω → β} {C : Ω → γ} {f : γ → α} {P : Measure Ω} [IsFiniteMeasure P]
    (hB : AEMeasurable B P) (hC : AEMeasurable C P) (hf : Measurable f) :
    condMutualInfoRV (f ∘ C) B C P = 0 := by
  rw [condMutualInfoRV_comm (hf.comp_aemeasurable hC) hB hC]
  exact condMutualInfoRV_eq_zero_of_comp_right hB hC hf

/-- Appending a measurable deterministic function of `(B, C)` to the second argument leaves
conditional mutual information unchanged:
$I_P(A; (B, f(B, C)) \mid C) = I_P(A; B \mid C)$. -/
theorem condMutualInfoRV_prod_comp_right
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {f : β × γ → δ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hf : Measurable f) :
    condMutualInfoRV A (fun ω ↦ (B ω, f (B ω, C ω))) C P = condMutualInfoRV A B C P := by
  refine le_antisymm ?_ ?_
  · exact condMutualInfoRV_comp_right_le hA hB hC (measurable_fst.prodMk hf)
  · have hproj :
        condMutualInfoRV A
            (fun ω ↦ ((fun q : (β × δ) × γ ↦ q.1.1) ((B ω, f (B ω, C ω)), C ω))) C P ≤
          condMutualInfoRV A (fun ω ↦ (B ω, f (B ω, C ω))) C P :=
      condMutualInfoRV_comp_right_le hA (hB.prodMk (hf.comp_aemeasurable (hB.prodMk hC))) hC
        (measurable_fst.comp measurable_fst)
    exact hproj

/-- Appending a measurable deterministic function of `(A, C)` to the first argument leaves
conditional mutual information unchanged:
$I_P((A, f(A, C)); B \mid C) = I_P(A; B \mid C)$. -/
theorem condMutualInfoRV_prod_comp_left
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {f : α × γ → δ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hf : Measurable f) :
    condMutualInfoRV (fun ω ↦ (A ω, f (A ω, C ω))) B C P = condMutualInfoRV A B C P := by
  have hAC : AEMeasurable (fun ω ↦ (A ω, f (A ω, C ω))) P :=
    hA.prodMk (hf.comp_aemeasurable (hA.prodMk hC))
  rw [condMutualInfoRV_comm hAC hB hC,
    condMutualInfoRV_prod_comp_right hB hA hC hf, condMutualInfoRV_comm hB hA hC]

/-- **Exogenous-noise conditional independence**: if $(A, B) \perp_P C$ and $f$ is measurable,
then $I_P(B; f(A, C) \mid A) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_indepFun_comp_right
    {A : Ω → α} {B : Ω → β} {C : Ω → δ} {f : α × δ → η} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) (hf : Measurable f)
    (hindep : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    condMutualInfoRV B (fun ω ↦ f (A ω, C ω)) A P = 0 := by
  have hindep' : (fun ω ↦ (B ω, A ω)) ⟂ᵢ[P] C := by
    have hswap : (fun ω ↦ (B ω, A ω)) = Prod.swap ∘ fun ω ↦ (A ω, B ω) := rfl
    rw [hswap]
    exact hindep.comp₀ (hA.prodMk hB) hC measurable_swap.aemeasurable measurable_id.aemeasurable
  have hmi : mutualInfoRV (fun ω ↦ (B ω, A ω)) C P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun (hB.prodMk hA) hC).2 hindep'
  rw [mutualInfoRV_prod_left_eq_add hB hC hA, add_eq_zero] at hmi
  have hAC : condMutualInfoRV B (fun ω ↦ (A ω, C ω)) A P = 0 := by
    rw [condMutualInfoRV_prod_right hB hA hC hA, hmi.2, zero_add]
    exact condMutualInfoRV_eq_zero_of_comp_right hB (hC.prodMk hA) measurable_snd
  have hdp := condMutualInfoRV_comp_le (P := P) hB (hA.prodMk hC) hA measurable_id hf
  exact le_antisymm (hdp.trans_eq hAC) zero_le

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace δ] [Nonempty δ] in
/-- **Exogenous-noise Markov conditioning**: if $(A, B) \perp_P C$ and $f, g$ are measurable, then
$I_P(B; g(A, C) \mid (A, f(A, C))) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_indepFun_comp_cond
    {A : Ω → α} {B : Ω → β} {C : Ω → δ} {f : α × δ → γ} {g : α × δ → η}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hf : Measurable f) (hg : Measurable g) (hindep : (fun ω ↦ (A ω, B ω)) ⟂ᵢ[P] C) :
    condMutualInfoRV B (fun ω ↦ g (A ω, C ω)) (fun ω ↦ (A ω, f (A ω, C ω))) P = 0 := by
  let Z : Ω → α × γ := fun ω ↦ (A ω, f (A ω, C ω))
  let G : Ω → η := fun ω ↦ g (A ω, C ω)
  have hZ : AEMeasurable Z P := hA.prodMk (hf.comp_aemeasurable (hA.prodMk hC))
  have hG : AEMeasurable G P := hg.comp_aemeasurable (hA.prodMk hC)
  let K : Kernel α β := condDistrib B A P
  have hAC_indep : A ⟂ᵢ[P] C :=
    hindep.comp₀ (hA.prodMk hB) hC measurable_fst.aemeasurable measurable_id.aemeasurable
  have hAC : P.map (fun ω ↦ (A ω, C ω)) = (P.map A).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA hC).1 hAC_indep
  have hAB_C : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      (P.map fun ω ↦ (A ω, B ω)).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB) hC).1 hindep
  have hAB_K : P.map (fun ω ↦ (A ω, B ω)) = (P.map A) ⊗ₘ K :=
    (compProd_map_condDistrib hA hB).symm
  have : IsFiniteMeasure (P.map A) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map C) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map Z) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (P.map fun ω ↦ (A ω, B ω)) := Measure.isFiniteMeasure_map _ _
  let K₁ : Kernel (α × γ) β := K.comap Prod.fst measurable_fst
  have hcdB : condDistrib B Z P =ᵐ[P.map Z] K₁ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hZ hB ?_
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    let ψ₁ : (α × β) × δ → (α × γ) × β := fun q ↦ ((q.1.1, f (q.1.1, q.2)), q.1.2)
    have hψ₁ : Measurable ψ₁ :=
      ((measurable_fst.comp measurable_fst).prodMk
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
        (measurable_snd.comp measurable_fst)
    have hmap₁ : P.map (fun ω ↦ (Z ω, B ω)) =
        (P.map fun ω ↦ ((A ω, B ω), C ω)).map ψ₁ := by
      rw [AEMeasurable.map_map_of_aemeasurable hψ₁.aemeasurable ((hA.prodMk hB).prodMk hC)]
      rfl
    let φ₁ : α × δ → α × γ := fun p ↦ (p.1, f p)
    have hφ₁ : Measurable φ₁ := measurable_fst.prodMk hf
    have hmapZ : P.map Z = (P.map fun ω ↦ (A ω, C ω)).map φ₁ := by
      rw [AEMeasurable.map_map_of_aemeasurable hφ₁.aemeasurable (hA.prodMk hC)]
      rfl
    have hL : (P.map fun ω ↦ (Z ω, B ω)) (s ×ˢ t) =
        ∫⁻ a : α, ∫⁻ c : δ, s.indicator (fun z ↦ K z.1 t) (a, f (a, c))
          ∂(P.map C) ∂(P.map A) := by
      have hind₁ : Measurable fun q : (α × β) × δ ↦
          (s ×ˢ t).indicator (1 : (α × γ) × β → ℝ≥0∞) (ψ₁ q) :=
        (measurable_one.indicator (hs.prod ht)).comp hψ₁
      rw [hmap₁, hAB_C, ← lintegral_indicator_one (hs.prod ht),
        lintegral_map (measurable_one.indicator (hs.prod ht)) hψ₁,
        lintegral_prod (fun q : (α × β) × δ ↦
          (s ×ˢ t).indicator (1 : (α × γ) × β → ℝ≥0∞) (ψ₁ q)) hind₁.aemeasurable,
        hAB_K, Measure.lintegral_compProd hind₁.lintegral_prod_right']
      refine lintegral_congr fun a ↦ ?_
      have hswap : Measurable fun q : β × δ ↦
          (s ×ˢ t).indicator (1 : (α × γ) × β → ℝ≥0∞) (ψ₁ ((a, q.1), q.2)) :=
        (measurable_one.indicator (hs.prod ht)).comp
          (((measurable_const.prodMk (hf.comp (measurable_const.prodMk measurable_snd))).prodMk
            measurable_fst))
      rw [lintegral_lintegral_swap hswap.aemeasurable]
      refine lintegral_congr fun c ↦ ?_
      by_cases hmem : (a, f (a, c)) ∈ s
      · have hpre : (fun b : β ↦
            ((s ×ˢ t).indicator (1 : (α × γ) × β → ℝ≥0∞)) (ψ₁ ((a, b), c))) =
            t.indicator (1 : β → ℝ≥0∞) := by
          funext b
          by_cases hb : b ∈ t <;> simp [ψ₁, hmem, hb]
        rw [hpre, lintegral_indicator_one ht, Set.indicator_of_mem hmem]
      · have hpre : (fun b : β ↦
            ((s ×ˢ t).indicator (1 : (α × γ) × β → ℝ≥0∞)) (ψ₁ ((a, b), c))) = fun _ ↦ 0 := by
          funext b
          simp [ψ₁, hmem]
        rw [hpre, lintegral_zero, Set.indicator_of_notMem hmem]
    have hR : ((P.map Z) ⊗ₘ K₁) (s ×ˢ t) =
        ∫⁻ a : α, ∫⁻ c : δ, s.indicator (fun z ↦ K z.1 t) (a, f (a, c))
          ∂(P.map C) ∂(P.map A) := by
      rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs, hmapZ, hAC,
        lintegral_map ((Kernel.measurable_coe K₁ ht).indicator hs) hφ₁,
        lintegral_prod (fun p : α × δ ↦ s.indicator (fun z ↦ K₁ z t) (φ₁ p))
          (((Kernel.measurable_coe K₁ ht).indicator hs).comp hφ₁).aemeasurable]
      rfl
    exact hL.trans hR.symm
  have hprod :
      (P.map Z) ⊗ₘ (condDistrib B Z P ×ₖ condDistrib G Z P) =
        P.map fun ω ↦ (Z ω, (B ω, G ω)) := by
    have hker : condDistrib B Z P ×ₖ condDistrib G Z P =ᵐ[P.map Z]
        (K₁ ×ₖ condDistrib G Z P) := by
      filter_upwards [hcdB] with z hz
      rw [Kernel.prod_apply, Kernel.prod_apply, hz]
    rw [Measure.compProd_congr hker]
    let e : ((α × γ) × (β × η)) ≃ᵐ (((α × γ) × η) × β) :=
      { toFun := fun p ↦ ((p.1, p.2.2), p.2.1)
        invFun := fun q ↦ (q.1.1, (q.2, q.1.2))
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        measurable_toFun :=
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
            (measurable_fst.comp measurable_snd)
        measurable_invFun :=
          (measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst)) }
    suffices hmap_e :
        ((P.map Z) ⊗ₘ (K₁ ×ₖ condDistrib G Z P)).map e =
          (P.map fun ω ↦ (Z ω, (B ω, G ω))).map e by
      have hsymm := congrArg (Measure.map e.symm) hmap_e
      rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hsymm
    refine (Measure.ext_prod fun {w t} hw ht ↦ ?_).symm
    let ψ₂ : (α × β) × δ → ((α × γ) × η) × β :=
      fun q ↦ (((q.1.1, f (q.1.1, q.2)), g (q.1.1, q.2)), q.1.2)
    have hψ₂ : Measurable ψ₂ :=
      (((measurable_fst.comp measurable_fst).prodMk
        (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
        (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
        (measurable_snd.comp measurable_fst)
    let Φ₂ : α × δ → (α × γ) × η := fun p ↦ ((p.1, f p), g p)
    have hΦ₂ : Measurable Φ₂ := (measurable_fst.prodMk hf).prodMk hg
    have hZG_law : (P.map Z) ⊗ₘ condDistrib G Z P = ((P.map A).prod (P.map C)).map Φ₂ := by
      rw [compProd_map_condDistrib hZ hG, ← hAC,
        AEMeasurable.map_map_of_aemeasurable hΦ₂.aemeasurable (hA.prodMk hC)]
      rfl
    let F : (α × γ) × η → ℝ≥0∞ := w.indicator fun q ↦ K q.1.1 t
    have hF : Measurable F :=
      ((Kernel.measurable_coe K ht).comp (measurable_fst.comp measurable_fst)).indicator hw
    have hL :
        ((P.map fun ω ↦ (Z ω, (B ω, G ω))).map e) (w ×ˢ t) =
          ∫⁻ u : (α × γ) × η, F u ∂((P.map Z) ⊗ₘ condDistrib G Z P) := by
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
          (hZ.prodMk (hB.prodMk hG))]
      have heq : (e ∘ fun ω ↦ (Z ω, (B ω, G ω))) = ψ₂ ∘ fun ω ↦ ((A ω, B ω), C ω) := rfl
      have hind₂ : Measurable fun q : (α × β) × δ ↦
          (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (ψ₂ q) :=
        (measurable_one.indicator (hw.prod ht)).comp hψ₂
      rw [heq, ← AEMeasurable.map_map_of_aemeasurable hψ₂.aemeasurable ((hA.prodMk hB).prodMk hC),
        hAB_C, ← lintegral_indicator_one (hw.prod ht),
        lintegral_map (measurable_one.indicator (hw.prod ht)) hψ₂,
        lintegral_prod (fun q : (α × β) × δ ↦
          (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (ψ₂ q)) hind₂.aemeasurable,
        hAB_K, Measure.lintegral_compProd hind₂.lintegral_prod_right',
        hZG_law, lintegral_map hF hΦ₂,
        lintegral_prod (fun p : α × δ ↦ F (Φ₂ p)) (hF.comp hΦ₂).aemeasurable]
      refine lintegral_congr fun a ↦ ?_
      have hswap : Measurable fun q : β × δ ↦
          (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (ψ₂ ((a, q.1), q.2)) :=
        (measurable_one.indicator (hw.prod ht)).comp
          ((((measurable_const.prodMk (hf.comp (measurable_const.prodMk measurable_snd))).prodMk
            (hg.comp (measurable_const.prodMk measurable_snd))).prodMk measurable_fst))
      rw [lintegral_lintegral_swap hswap.aemeasurable]
      refine lintegral_congr fun c ↦ ?_
      by_cases hmem : (((a, f (a, c)), g (a, c))) ∈ w
      · have hpre : (fun b : β ↦
            ((w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞)) (ψ₂ ((a, b), c))) =
            t.indicator (1 : β → ℝ≥0∞) := by
          funext b
          by_cases hb : b ∈ t <;> simp [ψ₂, hmem, hb]
        rw [hpre, lintegral_indicator_one ht]
        simp [F, Φ₂, hmem]
      · have hpre : (fun b : β ↦
            ((w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞)) (ψ₂ ((a, b), c))) =
            fun _ ↦ 0 := by
          funext b
          simp [ψ₂, hmem]
        rw [hpre, lintegral_zero]
        simp [F, Φ₂, hmem]
    have hR :
        (((P.map Z) ⊗ₘ (K₁ ×ₖ condDistrib G Z P)).map e) (w ×ˢ t) =
          ∫⁻ u : (α × γ) × η, F u ∂((P.map Z) ⊗ₘ condDistrib G Z P) := by
      have hind_e : Measurable fun p : (α × γ) × (β × η) ↦
          (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (e p) :=
        (measurable_one.indicator (hw.prod ht)).comp e.measurable
      rw [← lintegral_indicator_one (hw.prod ht),
        lintegral_map (measurable_one.indicator (hw.prod ht)) e.measurable,
        Measure.lintegral_compProd hind_e]
      have hsec : ∀ z : α × γ,
          (∫⁻ p : β × η,
            (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (e (z, p))
            ∂((K₁ ×ₖ condDistrib G Z P) z)) =
            ∫⁻ y : η, F (z, y) ∂(condDistrib G Z P z) := fun z ↦ by
        have hcomp : Measurable fun p : β × η ↦
            (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (e (z, p)) :=
          (measurable_one.indicator (hw.prod ht)).comp (e.measurable.comp measurable_prodMk_left)
        rw [Kernel.prod_apply, Kernel.comap_apply,
          lintegral_prod (fun p : β × η ↦
            (w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞) (e (z, p))) hcomp.aemeasurable,
          lintegral_lintegral_swap hcomp.aemeasurable]
        refine lintegral_congr fun y ↦ ?_
        by_cases hmem : (z, y) ∈ w
        · have hpre : (fun b : β ↦
              ((w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞)) (e (z, (b, y)))) =
              t.indicator (1 : β → ℝ≥0∞) := by
            funext b
            by_cases hb : b ∈ t <;> simp [e, hmem, hb]
          rw [hpre, lintegral_indicator_one ht]
          simp [F, hmem]
        · have hpre : (fun b : β ↦
              ((w ×ˢ t).indicator (1 : ((α × γ) × η) × β → ℝ≥0∞)) (e (z, (b, y)))) =
              fun _ ↦ 0 := by
            funext b
            simp [e, hmem]
          rw [hpre, lintegral_zero]
          simp [F, hmem]
      simp_rw [hsec]
      rw [Measure.lintegral_compProd hF]
    exact hL.trans hR.symm
  rw [condMutualInfoRV_eq_klDiv_compProd hB hG hZ, hprod, klDiv_self]

end InvarianceAndAbsorption

end InformationTheory
