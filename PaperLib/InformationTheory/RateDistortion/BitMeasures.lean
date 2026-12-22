module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bit-Scaled Mutual Information, Entropy, and Conditioning

Base-$2$ mutual information `bitMutualInfo` and `bitMutualInfoRV`, base-$2$ Shannon entropy
`bitEntropyRV`, conditional entropy `bitCondEntropyRV`, and conditional mutual information
`bitCondMutualInfoRV` for finite-valued random variables on arbitrary measurable spaces, together
with mixture convexity of `bitMutualInfo` under common marginals and finite-partition KL additivity.

## Main declarations

- `InformationTheory.bitMutualInfo`, `InformationTheory.bitMutualInfo_def`,
  `InformationTheory.bitMutualInfoRV`, `InformationTheory.bitMutualInfoRV_def`,
  `InformationTheory.bitMutualInfo_zero`, `InformationTheory.bitMutualInfoRV_zero`,
  `InformationTheory.bitMutualInfo_prod`,
  `InformationTheory.bitMutualInfo_eq_zero_iff`, `InformationTheory.bitMutualInfo_swap`,
  `InformationTheory.bitMutualInfoRV_comm`,
  `InformationTheory.bitMutualInfoRV_const_left`,
  `InformationTheory.bitMutualInfoRV_const_right`,
  `InformationTheory.bitMutualInfoRV_eq_zero_iff_indepFun`,
  `InformationTheory.bitMutualInfo_map_prodMap_le`, `InformationTheory.bitMutualInfoRV_comp_le`,
  `InformationTheory.bitMutualInfoRV_ne_top_of_fintype`,
  `InformationTheory.bitMutualInfo_channelJointPMF`,
  `InformationTheory.toReal_bitMutualInfo`, `InformationTheory.toReal_bitMutualInfoRV`,
  `InformationTheory.toReal_bitMutualInfoRV_eq_sub`,
  `InformationTheory.klDiv_eq_sum_restrict`,
  `InformationTheory.bitMutualInfo_smul_add_smul_le`.
- `InformationTheory.bitEntropyRV`, `InformationTheory.bitEntropyRV_def`,
  `InformationTheory.bitEntropyRV_ne_top`, `InformationTheory.toReal_bitEntropyRV`,
  `InformationTheory.bitEntropyRV_eq_pmfEntropyBase`,
  `InformationTheory.bitEntropyRV_le_logb_card`.
- `InformationTheory.bitCondEntropyRV`, `InformationTheory.bitCondEntropyRV_def`,
  `InformationTheory.bitCondEntropyRV_ne_top`, `InformationTheory.bitCondEntropyRV_comp_self`,
  `InformationTheory.bitCondEntropyRV_eq_bitEntropyRV_of_indepFun`,
  `InformationTheory.bitCondMutualInfoRV`, `InformationTheory.bitCondMutualInfoRV_def`,
  `InformationTheory.bitCondMutualInfoRV_zero`,
  `InformationTheory.bitCondMutualInfoRV_comm_of_aemeasurable`,
  `InformationTheory.bitCondMutualInfoRV_comm`,
  `InformationTheory.bitCondMutualInfoRV_const_left`,
  `InformationTheory.bitCondMutualInfoRV_const_right`,
  `InformationTheory.bitCondMutualInfoRV_ne_top`,
  `InformationTheory.toReal_bitCondMutualInfoRV`,
  `InformationTheory.toReal_bitCondMutualInfoRV_eq_div`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section BitMutualInfo

variable {α β γ δ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSpace Ω]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma ofReal_log_two_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos).ne'

/-- Base-$2$ mutual information (in bits)
$I_{\mathrm{bits}}(\rho) = I(\rho) / \log 2 \in [0, \infty]$ of a joint measure $\rho$. -/
def bitMutualInfo (ρ : Measure (α × β)) : ℝ≥0∞ :=
  mutualInfo ρ / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `bitMutualInfo`. -/
lemma bitMutualInfo_def (ρ : Measure (α × β)) :
    bitMutualInfo ρ = mutualInfo ρ / ENNReal.ofReal (Real.log 2) := by rfl

/-- Base-$2$ mutual information (in bits) $I_{P,\mathrm{bits}}(X; Y)$ of two random variables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ under $P$. -/
def bitMutualInfoRV (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  bitMutualInfo (P.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `bitMutualInfoRV`. -/
lemma bitMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    bitMutualInfoRV X Y P = bitMutualInfo (P.map fun ω ↦ (X ω, Y ω)) := by rfl

/-- `bitMutualInfo` of the zero measure is zero. -/
@[simp, grind =]
theorem bitMutualInfo_zero : bitMutualInfo (0 : Measure (α × β)) = 0 := by
  simp [bitMutualInfo_def]

/-- `bitMutualInfoRV` of the zero measure is zero. -/
@[simp, grind =]
theorem bitMutualInfoRV_zero (X : Ω → α) (Y : Ω → β) :
    bitMutualInfoRV X Y (0 : Measure Ω) = 0 := by
  simp [bitMutualInfoRV_def]

/-- `bitMutualInfo` of an independent product of probability measures vanishes. -/
@[simp, grind =]
theorem bitMutualInfo_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : bitMutualInfo (μ.prod ν) = 0 := by
  simp [bitMutualInfo_def]

/-- `bitMutualInfo ρ = 0` iff `ρ = ρ.fst.prod ρ.snd` for a probability measure `ρ`. -/
@[simp, grind =]
theorem bitMutualInfo_eq_zero_iff {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] :
    bitMutualInfo ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [bitMutualInfo_def, ENNReal.div_eq_zero_iff]
  simp

/-- Coordinate-swap invariance of `bitMutualInfo`. -/
theorem bitMutualInfo_swap (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    bitMutualInfo (ρ.map Prod.swap) = bitMutualInfo ρ := by
  rw [bitMutualInfo_def, bitMutualInfo_def, mutualInfo_swap]

/-- Symmetry of `bitMutualInfoRV` in its two random-variable arguments. -/
theorem bitMutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    bitMutualInfoRV X Y P = bitMutualInfoRV Y X P := by
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def, bitMutualInfo_def, bitMutualInfo_def,
    ← mutualInfoRV_def, ← mutualInfoRV_def, mutualInfoRV_comm hX hY]

/-- Two a.e.-measurable random variables under `P` are independent iff `bitMutualInfoRV X Y P = 0`.
-/
theorem bitMutualInfoRV_eq_zero_iff_indepFun {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    bitMutualInfoRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [bitMutualInfoRV_def, bitMutualInfo_def, ← mutualInfoRV_def, ENNReal.div_eq_zero_iff]
  simp [mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- `bitMutualInfoRV` of a constant random variable on the left vanishes. -/
@[simp]
theorem bitMutualInfoRV_const_left (c : α) {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    bitMutualInfoRV (fun _ : Ω ↦ c) Y P = 0 :=
  (bitMutualInfoRV_eq_zero_iff_indepFun aemeasurable_const hY).2 (indepFun_const_left c Y)

/-- `bitMutualInfoRV` of a constant random variable on the right vanishes. -/
@[simp]
theorem bitMutualInfoRV_const_right {X : Ω → α} (c : β) {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    bitMutualInfoRV X (fun _ : Ω ↦ c) P = 0 :=
  (bitMutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).2 (indepFun_const_right X c)

/-- Two-sided data processing inequality for `bitMutualInfo` under product measurable maps. -/
theorem bitMutualInfo_map_prodMap_le (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    bitMutualInfo (ρ.map (Prod.map f g)) ≤ bitMutualInfo ρ := by
  rw [bitMutualInfo_def, bitMutualInfo_def]
  exact ENNReal.div_le_div_right (mutualInfo_map_prodMap_le ρ hf hg) _

/-- Two-sided data processing inequality for `bitMutualInfoRV` under measurable post-compositions.
-/
theorem bitMutualInfoRV_comp_le {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {f : α → γ} {g : β → δ}
    (hf : Measurable f) (hg : Measurable g) :
    bitMutualInfoRV (f ∘ X) (g ∘ Y) P ≤ bitMutualInfoRV X Y P := by
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def, bitMutualInfo_def, bitMutualInfo_def,
    ← mutualInfoRV_def, ← mutualInfoRV_def]
  exact ENNReal.div_le_div_right (mutualInfoRV_comp_le hX hY hf hg) _

/-- `bitMutualInfoRV X Y P` is finite whenever `X` and `Y` take values in finite singleton spaces.
-/
theorem bitMutualInfoRV_ne_top_of_fintype [Finite α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : bitMutualInfoRV X Y P ≠ ∞ := by
  rw [bitMutualInfoRV_def, bitMutualInfo_def]
  exact ENNReal.div_ne_top (mutualInfo_ne_top_of_fintype _) ofReal_log_two_ne_zero

/-- Bridge between `bitMutualInfo` of `(channelJointPMF p W).toMeasure` and `channelMutualInfo`.
-/
theorem bitMutualInfo_channelJointPMF [Fintype α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β] (p : PMF α) (W : DiscreteChannel α β) :
    bitMutualInfo (channelJointPMF p W).toMeasure = ENNReal.ofReal (channelMutualInfo p W) := by
  rw [bitMutualInfo_def, ← toReal_mutualInfo_channelJointPMF p W,
    ENNReal.ofReal_div_of_pos log_two_pos,
    ENNReal.ofReal_toReal (mutualInfo_ne_top_of_fintype _)]

/-- Real-valued bridge `(bitMutualInfo ρ).toReal = (mutualInfo ρ).toReal / Real.log 2`. -/
theorem toReal_bitMutualInfo (ρ : Measure (α × β)) :
    (bitMutualInfo ρ).toReal = (mutualInfo ρ).toReal / Real.log 2 := by
  rw [bitMutualInfo_def, ENNReal.toReal_div, ENNReal.toReal_ofReal log_two_pos.le]

/-- Real-valued bridge `(bitMutualInfoRV X Y P).toReal = (mutualInfoRV X Y P).toReal / Real.log 2`.
-/
theorem toReal_bitMutualInfoRV (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    (bitMutualInfoRV X Y P).toReal = (mutualInfoRV X Y P).toReal / Real.log 2 := by
  rw [bitMutualInfoRV_def, toReal_bitMutualInfo, mutualInfoRV_def]

/-- Real-valued entropy-reduction identity for `bitMutualInfoRV` on finite singleton spaces. -/
theorem toReal_bitMutualInfoRV_eq_sub [Fintype α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (bitMutualInfoRV X Y P).toReal =
      (shannonEntropyRVReal X P - condEntropyRVReal X Y P) / Real.log 2 := by
  rw [toReal_bitMutualInfoRV, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY]

end BitMutualInfo

section PartitionConvexity

private lemma restrict_rnDeriv_ae_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) {E : Set α} :
    (μ.restrict E).rnDeriv (ν.restrict E) =ᵐ[ν.restrict E] μ.rnDeriv ν := by
  have h_ac_E : μ.restrict E ≪ ν.restrict E := hμν.restrict E
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := ν.restrict E)
    (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _) fun A hA _ ↦ ?_
  rw [Measure.setLIntegral_rnDeriv h_ac_E, Measure.restrict_apply hA,
    Measure.restrict_restrict hA, Measure.setLIntegral_rnDeriv hμν]

private lemma sum_restrict_eq_self {α Z : Type*} [MeasurableSpace α] [Countable Z]
    (μ : Measure α) {E : Z → Set α} (hE_meas : ∀ z, MeasurableSet (E z))
    (hE_disj : Pairwise (Disjoint on E)) (hE_univ : (⋃ z, E z) = Set.univ) :
    Measure.sum (fun z ↦ μ.restrict (E z)) = μ := by
  ext A hA
  rw [Measure.sum_apply _ hA]
  have hpart : (⋃ z, E z ∩ A) = A := by
    rw [← Set.iUnion_inter, hE_univ, Set.univ_inter]
  have hdisj' : Pairwise (Disjoint on fun z ↦ E z ∩ A) :=
    fun i j hij ↦ (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  conv_rhs => rw [← hpart]
  rw [measure_iUnion hdisj' (fun z ↦ (hE_meas z).inter hA)]
  exact tsum_congr fun z ↦ by rw [Measure.restrict_apply hA, Set.inter_comm]

/-- Disjoint finite measurable partition identity for Kullback–Leibler divergence:
`klDiv μ ν = ∑ z : Z, klDiv (μ.restrict (E z)) (ν.restrict (E z))`. -/
theorem klDiv_eq_sum_restrict {α Z : Type*} [MeasurableSpace α] [Fintype Z]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Z → Set α} (hE_meas : ∀ z, MeasurableSet (E z)) (hE_disj : Pairwise (Disjoint on E))
    (hE_univ : (⋃ z, E z) = Set.univ) :
    klDiv μ ν = ∑ z : Z, klDiv (μ.restrict (E z)) (ν.restrict (E z)) := by
  by_cases hμν : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac hμν]
    have hsum_ν : Measure.sum (fun z ↦ ν.restrict (E z)) = ν :=
      sum_restrict_eq_self ν hE_meas hE_disj hE_univ
    have hlint_ν : (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal)
          ∂(Measure.sum fun z ↦ ν.restrict (E z)) := by
      rw [hsum_ν]
    rw [hlint_ν, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [klDiv_eq_lintegral_klFun_of_ac (hμν.restrict (E z))]
    refine lintegral_congr_ae ?_
    filter_upwards [restrict_rnDeriv_ae_eq hμν] with x hx
    rw [hx]
  · rw [klDiv_of_not_ac hμν, eq_comm, ENNReal.sum_eq_top]
    have hex : ∃ z : Z, ¬ (μ.restrict (E z) ≪ ν.restrict (E z)) := by
      by_contra hall
      push Not at hall
      refine hμν (Measure.AbsolutelyContinuous.mk fun A hA hνA ↦ ?_)
      have hpart : (⋃ z, E z ∩ A) = A := by
        rw [← Set.iUnion_inter, hE_univ, Set.univ_inter]
      rw [← hpart, measure_iUnion_null_iff]
      intro z
      have h0 : (ν.restrict (E z)) A = 0 := by
        rw [Measure.restrict_apply hA]
        exact measure_mono_null Set.inter_subset_left hνA
      have hm0 := hall z h0
      rwa [Measure.restrict_apply hA, Set.inter_comm] at hm0
    obtain ⟨z₀, hz₀⟩ := hex
    exact ⟨z₀, Finset.mem_univ z₀, klDiv_of_not_ac hz₀⟩

/-- Convexity of `bitMutualInfo` under mixtures of joint laws sharing a common first marginal. -/
theorem bitMutualInfo_smul_add_smul_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {a b : ℝ≥0} (hab : a + b = 1)
    {π₁ π₂ : Measure (X × Y)} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) :
    bitMutualInfo (a • π₁ + b • π₂) ≤ a * bitMutualInfo π₁ + b * bitMutualInfo π₂ := by
  rw [bitMutualInfo_def, bitMutualInfo_def, bitMutualInfo_def]
  have hdiv :
      (a : ℝ≥0∞) * (mutualInfo π₁ / ENNReal.ofReal (Real.log 2)) +
        (b : ℝ≥0∞) * (mutualInfo π₂ / ENNReal.ofReal (Real.log 2)) =
      (a * mutualInfo π₁ + b * mutualInfo π₂) / ENNReal.ofReal (Real.log 2) := by
    rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc]
  rw [hdiv]
  refine ENNReal.div_le_div_right ?_ _
  rw [mutualInfo_def, mutualInfo_def, mutualInfo_def]
  set μ := π₁.fst
  have hfst_mix : (a • π₁ + b • π₂).fst = μ := by
    change ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂).map Prod.fst = μ
    rw [Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable]
    change (a : ℝ≥0∞) • π₁.fst + (b : ℝ≥0∞) • π₂.fst = μ
    rw [← hfst, ← add_smul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_smul]
  have hsnd_mix : (a • π₁ + b • π₂).snd = a • π₁.snd + b • π₂.snd := by
    change ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable]
    rfl
  rw [hfst_mix, hsnd_mix, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
  let jointMix : Measure (Bool × (X × Y)) :=
    a • (Measure.dirac true).prod π₁ + b • (Measure.dirac false).prod π₂
  let prodMix : Measure (Bool × (X × Y)) :=
    a • (Measure.dirac true).prod (μ.prod π₁.snd) +
      b • (Measure.dirac false).prod (μ.prod π₂.snd)
  have hsnd_dirac : ∀ (c : Bool) (ν : Measure (X × Y)) [SFinite ν],
      ((Measure.dirac c).prod ν).map Prod.snd = ν := fun _ _ _ ↦ Measure.snd_prod
  have hjoint_snd : jointMix.map Prod.snd = a • π₁ + b • π₂ := by
    dsimp [jointMix]
    rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      hsnd_dirac, hsnd_dirac]
  have hprod_snd : prodMix.map Prod.snd = a • (μ.prod π₁.snd) + b • (μ.prod π₂.snd) := by
    dsimp [prodMix]
    rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      hsnd_dirac, hsnd_dirac]
  let E : Bool → Set (Bool × (X × Y)) := fun c ↦ ({c} : Set Bool) ×ˢ Set.univ
  have hE_meas : ∀ c, MeasurableSet (E c) := fun c ↦
    (measurableSet_singleton c).prod MeasurableSet.univ
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    Set.disjoint_left.mpr fun ⟨c, _⟩ hc₁ hc₂ ↦
      hij (by
        have h1 : c = i := hc₁.1
        have h2 : c = j := hc₂.1
        exact h1.symm.trans h2)
  have hE_univ : (⋃ c, E c) = Set.univ := by ext ⟨c, p⟩; cases c <;> simp [E]
  have hrest_dirac : ∀ (c₁ c₂ : Bool) (ν : Measure (X × Y)) [SFinite ν],
      ((Measure.dirac c₁).prod ν).restrict (E c₂) =
        if c₁ = c₂ then (Measure.dirac c₁).prod ν else 0 := by
    intro c₁ c₂ ν _
    ext A hA
    rw [Measure.restrict_apply hA, Measure.prod_apply (hA.inter (hE_meas c₂))]
    split_ifs with hc
    · subst hc
      rw [Measure.prod_apply hA, lintegral_dirac, lintegral_dirac]
      congr 1; ext p; simp [E]
    · rw [lintegral_dirac]
      have hemp : Prod.mk c₁ ⁻¹' (A ∩ E c₂) = ∅ := by ext p; simp [E, hc]
      simp [hemp]
  have hjoint_true : jointMix.restrict (E true) = (Measure.dirac true).prod (a • π₁) := by
    dsimp [jointMix]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hrest_dirac true true, hrest_dirac false true]
    simp [Measure.prod_smul_right]
  have hjoint_false : jointMix.restrict (E false) = (Measure.dirac false).prod (b • π₂) := by
    dsimp [jointMix]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hrest_dirac true false, hrest_dirac false false]
    simp [Measure.prod_smul_right]
  have hprod_true :
      prodMix.restrict (E true) = (Measure.dirac true).prod (a • (μ.prod π₁.snd)) := by
    dsimp [prodMix]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hrest_dirac true true, hrest_dirac false true]
    simp [Measure.prod_smul_right]
  have hprod_false :
      prodMix.restrict (E false) = (Measure.dirac false).prod (b • (μ.prod π₂.snd)) := by
    dsimp [prodMix]
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hrest_dirac true false, hrest_dirac false false]
    simp [Measure.prod_smul_right]
  calc klDiv (a • π₁ + b • π₂) (a • (μ.prod π₁.snd) + b • (μ.prod π₂.snd))
      = klDiv (jointMix.map Prod.snd) (prodMix.map Prod.snd) := by rw [hjoint_snd, hprod_snd]
    _ ≤ klDiv jointMix prodMix := klDiv_map_le jointMix prodMix measurable_snd
    _ = ∑ c : Bool, klDiv (jointMix.restrict (E c)) (prodMix.restrict (E c)) :=
        klDiv_eq_sum_restrict jointMix prodMix hE_meas hE_disj hE_univ
    _ = klDiv (jointMix.restrict (E true)) (prodMix.restrict (E true)) +
          klDiv (jointMix.restrict (E false)) (prodMix.restrict (E false)) := Fintype.sum_bool _
    _ = klDiv (a • π₁) (a • (μ.prod π₁.snd)) + klDiv (b • π₂) (b • (μ.prod π₂.snd)) := by
        rw [hjoint_true, hprod_true, hjoint_false, hprod_false,
          Measure.klDiv_prod_right, Measure.klDiv_prod_right]
        simp
    _ = a * klDiv π₁ (π₁.fst.prod π₁.snd) + b * klDiv π₂ (π₂.fst.prod π₂.snd) := by
        rw [klDiv_smul_same, klDiv_smul_same]
        conv_lhs => arg 2; rw [hfst]

end PartitionConvexity

section BitEntropyAndConditioning

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [Fintype γ]

/-- Base-$2$ Shannon entropy $H_{P,\mathrm{bits}}(Z) = H_{P,\mathbb{R}}(Z) / \log 2 \in [0, \infty]$
of a finite-valued random variable $Z : \Omega \to \gamma$. -/
def bitEntropyRV [MeasurableSpace γ] (Z : Ω → γ) (P : Measure Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (shannonEntropyRVReal Z P / Real.log 2)

/-- Definitional unfolding of `bitEntropyRV`. -/
lemma bitEntropyRV_def [MeasurableSpace γ] (Z : Ω → γ) (P : Measure Ω) :
    bitEntropyRV Z P = ENNReal.ofReal (shannonEntropyRVReal Z P / Real.log 2) := by rfl

/-- `bitEntropyRV Z P` is always finite (`≠ ∞`). -/
theorem bitEntropyRV_ne_top [MeasurableSpace γ] (Z : Ω → γ) (P : Measure Ω) :
    bitEntropyRV Z P ≠ ∞ :=
  ENNReal.ofReal_ne_top

/-- Real value of `bitEntropyRV Z P` for a probability measure `P`. -/
theorem toReal_bitEntropyRV [MeasurableSpace γ] (Z : Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (bitEntropyRV Z P).toReal = shannonEntropyRVReal Z P / Real.log 2 := by
  have hnonneg : 0 ≤ shannonEntropyRVReal Z P := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_nonneg (P.map Z)
  rw [bitEntropyRV_def, ENNReal.toReal_ofReal (div_nonneg hnonneg log_two_pos.le)]

/-- Bridge between `bitEntropyRV Z P` and `pmfEntropyBase 2` of the pushforward PMF. -/
theorem bitEntropyRV_eq_pmfEntropyBase [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    bitEntropyRV Z P = ENNReal.ofReal (pmfEntropyBase 2 (P.map Z).toPMF) := by
  rw [bitEntropyRV_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    ← shannonEntropyReal_toMeasure, Measure.toPMF_toMeasure, shannonEntropyRVReal_def]

/-- Alphabet-size upper bound `bitEntropyRV Z P ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card γ))`.
-/
theorem bitEntropyRV_le_logb_card [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (Z : Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P] :
    bitEntropyRV Z P ≤ ENNReal.ofReal (Real.logb 2 (Fintype.card γ)) := by
  have hle : shannonEntropyRVReal Z P ≤ Real.log (Fintype.card γ) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_le_log_card (P.map Z)
  rw [bitEntropyRV_def, Real.logb]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle log_two_pos.le)

/-- Base-$2$ conditional Shannon entropy $H_{P,\mathrm{bits}}(Z \mid Y)$ of a finite-valued
random variable $Z : \Omega \to \gamma$ given an arbitrary measurable random variable
$Y : \Omega \to \beta$. -/
def bitCondEntropyRV (Z : Ω → γ) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  (∫⁻ y, ENNReal.ofReal
    (∑ z : γ, Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal)
    ∂(P.map Y)) / ENNReal.ofReal (Real.log 2)

/-- Definitional unfolding of `bitCondEntropyRV`. -/
lemma bitCondEntropyRV_def (Z : Ω → γ) (Y : Ω → β) (P : Measure Ω) :
    bitCondEntropyRV Z Y P =
      (∫⁻ y, ENNReal.ofReal
        (∑ z : γ, Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal)
        ∂(P.map Y)) / ENNReal.ofReal (Real.log 2) := by rfl

/-- `bitCondEntropyRV Z Y P` is always finite (`≠ ∞`). -/
theorem bitCondEntropyRV_ne_top (Z : Ω → γ) {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : Measurable Y) :
    bitCondEntropyRV Z Y P ≠ ∞ := by
  rw [bitCondEntropyRV_def]
  refine ENNReal.div_ne_top (ne_of_lt ?_) ofReal_log_two_ne_zero
  have hae : ∀ᵐ y ∂(P.map Y),
      ENNReal.ofReal (∑ z : γ,
        Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal) ≤
        ENNReal.ofReal (Fintype.card γ : ℝ) := by
    have hall : ∀ z : γ, ∀ᵐ y ∂(P.map Y),
        (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal ≤ 1 := fun z ↦ by
      have hle := Measure.map_mono (Measure.restrict_le_self (μ := P) (s := Z ⁻¹' {z})) hY
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hy)
    rw [← ae_all_iff] at hall
    filter_upwards [hall] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ z : γ, Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal
        ≤ ∑ _z : γ, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ by
          set r := (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal
          rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a :=
            ((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y)) with hr0 | hr_pos
          · dsimp only [r]; rw [← hr0, Real.negMulLog_zero]; norm_num
          · have hlog : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le (hy z)
            have hinv : -Real.log r = Real.log r⁻¹ := (Real.log_inv r).symm
            have hle1 : Real.log r⁻¹ ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
            rw [Real.negMulLog_def]
            calc -r * Real.log r = r * (-Real.log r) := by ring
              _ = r * Real.log r⁻¹ := by rw [hinv]
              _ ≤ r * (r⁻¹ - 1) := mul_le_mul_of_nonneg_left hle1 hr_pos.le
              _ = 1 - r := by rw [mul_sub, mul_inv_cancel₀ hr_pos.ne', mul_one]
              _ ≤ 1 := by linarith
      _ = Fintype.card γ := by simp
  calc (∫⁻ y, ENNReal.ofReal (∑ z : γ,
          Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal)
          ∂(P.map Y))
      ≤ ∫⁻ _y, ENNReal.ofReal (Fintype.card γ : ℝ) ∂(P.map Y) := lintegral_mono_ae hae
    _ = ENNReal.ofReal (Fintype.card γ : ℝ) := by simp
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Conditional entropy of a measurable function `g ∘ Y` given `Y` vanishes. -/
theorem bitCondEntropyRV_comp_self [MeasurableSpace γ] [MeasurableSingletonClass γ] {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : β → γ} (hg : Measurable g) (hY : Measurable Y) :
    bitCondEntropyRV (g ∘ Y) Y P = 0 := by
  rw [bitCondEntropyRV_def, ENNReal.div_eq_zero_iff]
  left
  have hae : ∀ z : γ, ∀ᵐ y ∂(P.map Y),
      Real.negMulLog (((P.restrict ((g ∘ Y) ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal = 0 := by
    intro z
    have hrest : (P.restrict ((g ∘ Y) ⁻¹' {z})).map Y = (P.map Y).restrict (g ⁻¹' {z}) := by
      ext B hB
      rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB),
        Measure.restrict_apply hB, Measure.map_apply hY (hB.inter (hg (measurableSet_singleton z)))]
      rfl
    have hrn : ((P.map Y).restrict (g ⁻¹' {z})).rnDeriv (P.map Y) =ᵐ[P.map Y]
        (g ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        (measurable_const.indicator (hg (measurableSet_singleton z))) fun B hB _ ↦ ?_
      rw [Measure.setLIntegral_rnDeriv
          (Measure.absolutelyContinuous_of_le Measure.restrict_le_self),
        Measure.restrict_apply hB,
        lintegral_indicator (hg (measurableSet_singleton z)), setLIntegral_const, one_mul,
        Measure.restrict_apply (hg (measurableSet_singleton z)), Set.inter_comm]
    filter_upwards [hrn] with y hy
    rw [hrest, hy]
    by_cases hym : y ∈ g ⁻¹' {z}
    · simp [hym]
    · simp [hym]
  rw [← ae_all_iff] at hae
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hae] with y hy
  simp [hy]

/-- Conditional entropy of `Z` given an independent random variable `Y` equals `bitEntropyRV Z P`.
-/
theorem bitCondEntropyRV_eq_bitEntropyRV_of_indepFun [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {Z : Ω → γ} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hY : Measurable Y) (hind : Z ⟂ᵢ[P] Y) :
    bitCondEntropyRV Z Y P = bitEntropyRV Z P := by
  rw [bitCondEntropyRV_def, bitEntropyRV_def, ENNReal.ofReal_div_of_pos log_two_pos]
  congr 1
  have hae : ∀ z : γ, ∀ᵐ y ∂(P.map Y),
      (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal = P.real (Z ⁻¹' {z}) := by
    intro z
    have hsmul : (P.restrict (Z ⁻¹' {z})).map Y = P (Z ⁻¹' {z}) • (P.map Y) := by
      ext B hB
      rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), smul_apply,
        smul_eq_mul, Measure.map_apply hY hB]
      rw [Set.inter_comm]
      exact hind.measure_inter_preimage_eq_mul {z} B (measurableSet_singleton z) hB
    have hrn : (P (Z ⁻¹' {z}) • (P.map Y)).rnDeriv (P.map Y) =ᵐ[P.map Y]
        fun _ ↦ P (Z ⁻¹' {z}) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
        measurable_const fun B hB _ ↦ ?_
      rw [Measure.setLIntegral_rnDeriv
          (Measure.absolutelyContinuous_of_le
            (by rw [← hsmul]; exact Measure.map_mono Measure.restrict_le_self hY)),
        smul_apply, smul_eq_mul, setLIntegral_const]
    filter_upwards [hrn] with y hy
    rw [hsmul, hy]
    rfl
  rw [← ae_all_iff] at hae
  have hconst : (∫⁻ y, ENNReal.ofReal
      (∑ z : γ, Real.negMulLog (((P.restrict (Z ⁻¹' {z})).map Y).rnDeriv (P.map Y) y).toReal)
      ∂(P.map Y)) =
      ∫⁻ _y, ENNReal.ofReal (shannonEntropyRVReal Z P) ∂(P.map Y) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with y hy
    congr 1
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [Measure.real]
    rw [hy z]
    dsimp only [Measure.real]
    rw [Measure.map_apply hZ (measurableSet_singleton z)]
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Base-$2$ conditional mutual information
$I_{P,\mathrm{bits}}(X; Y \mid Z) =
\sum_{z \in \gamma} P(Z = z) I_{P[\cdot \mid Z = z],\mathrm{bits}}(X; Y)$
given a finite-valued random variable $Z : \Omega \to \gamma$. -/
def bitCondMutualInfoRV (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ≥0∞ :=
  ∑ z : γ, P (Z ⁻¹' {z}) * bitMutualInfoRV X Y (P[|Z ⁻¹' {z}])

/-- Definitional unfolding of `bitCondMutualInfoRV`. -/
lemma bitCondMutualInfoRV_def (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    bitCondMutualInfoRV X Y Z P =
      ∑ z : γ, P (Z ⁻¹' {z}) * bitMutualInfoRV X Y (P[|Z ⁻¹' {z}]) := by rfl

/-- `bitCondMutualInfoRV` under the zero measure vanishes. -/
@[simp, grind =]
theorem bitCondMutualInfoRV_zero (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    bitCondMutualInfoRV X Y Z (0 : Measure Ω) = 0 := by
  simp [bitCondMutualInfoRV_def]

private lemma aemeasurable_cond {P : Measure Ω} {s : Set Ω} {f : Ω → α}
    (hf : AEMeasurable f P) : AEMeasurable f (P[|s]) :=
  (hf.mono_measure Measure.restrict_le_self).smul_measure _

/-- Symmetry of `bitCondMutualInfoRV` in its first two a.e.-measurable arguments for any
measure `P`. -/
theorem bitCondMutualInfoRV_comm_of_aemeasurable {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    bitCondMutualInfoRV X Y Z P = bitCondMutualInfoRV Y X Z P := by
  rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases eq_or_ne (P (Z ⁻¹' {z})) 0 with hz | hz
  · simp [hz]
  · rcases eq_or_ne (P (Z ⁻¹' {z})) ∞ with htop | htop
    · have hcond0 : P[|Z ⁻¹' {z}] = 0 := by simp [ProbabilityTheory.cond, htop]
      simp [hcond0]
    · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure_of_finite hz htop
      rw [bitMutualInfoRV_comm (aemeasurable_cond hX) (aemeasurable_cond hY)]

/-- Symmetry of `bitCondMutualInfoRV` in its first two random-variable arguments. -/
theorem bitCondMutualInfoRV_comm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y) :
    bitCondMutualInfoRV X Y Z P = bitCondMutualInfoRV Y X Z P := by
  rw [bitCondMutualInfoRV_def, bitCondMutualInfoRV_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases eq_or_ne (P (Z ⁻¹' {z})) 0 with hz | hz
  · simp [hz]
  · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
    rw [bitMutualInfoRV_comm hX.aemeasurable hY.aemeasurable]

/-- `bitCondMutualInfoRV` with a constant first argument vanishes. -/
@[simp]
theorem bitCondMutualInfoRV_const_left (c : α) {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) :
    bitCondMutualInfoRV (fun _ : Ω ↦ c) Y Z P = 0 := by
  rw [bitCondMutualInfoRV_def]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rcases eq_or_ne (P (Z ⁻¹' {z})) 0 with hz | hz
  · simp [hz]
  · rcases eq_or_ne (P (Z ⁻¹' {z})) ∞ with htop | htop
    · have hcond0 : P[|Z ⁻¹' {z}] = 0 := by simp [ProbabilityTheory.cond, htop]
      simp [hcond0]
    · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure_of_finite hz htop
      rw [bitMutualInfoRV_const_left c (aemeasurable_cond hY), mul_zero]

/-- `bitCondMutualInfoRV` with a constant second argument vanishes. -/
@[simp]
theorem bitCondMutualInfoRV_const_right {X : Ω → α} (c : β) {Z : Ω → γ} {P : Measure Ω}
    (hX : AEMeasurable X P) :
    bitCondMutualInfoRV X (fun _ : Ω ↦ c) Z P = 0 := by
  rw [bitCondMutualInfoRV_comm_of_aemeasurable hX aemeasurable_const,
    bitCondMutualInfoRV_const_left c hX]

/-- `bitCondMutualInfoRV X Y Z P` is finite whenever `X` and `Y` take values in finite singleton
spaces and `P` is a finite measure. -/
theorem bitCondMutualInfoRV_ne_top [Finite α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] : bitCondMutualInfoRV X Y Z P ≠ ∞ := by
  rw [bitCondMutualInfoRV_def, ne_eq, ENNReal.sum_eq_top]
  rintro ⟨z, -, htop⟩
  refine ENNReal.mul_ne_top (measure_ne_top P _) ?_ htop
  exact bitMutualInfoRV_ne_top_of_fintype X Y (P[|Z ⁻¹' {z}])

/-- Fiberwise `.toReal` expansion of `bitCondMutualInfoRV` for finite-valued `X, Y` and finite
measure `P`. -/
theorem toReal_bitCondMutualInfoRV [Finite α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] :
    (bitCondMutualInfoRV X Y Z P).toReal =
      ∑ z : γ, (P (Z ⁻¹' {z})).toReal * (bitMutualInfoRV X Y (P[|Z ⁻¹' {z}])).toReal := by
  rw [bitCondMutualInfoRV_def, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul
  · intro z _
    exact ENNReal.mul_ne_top (measure_ne_top P _) (bitMutualInfoRV_ne_top_of_fintype _ _ _)

private lemma condEntropyRVReal_eq_sum_cond [Fintype α] [MeasurableSingletonClass α]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) :
    condEntropyRVReal U Z P =
      ∑ z : γ, P.real (Z ⁻¹' {z}) * shannonEntropyRVReal U (P[|Z ⁻¹' {z}]) := by
  let U' := hU.mk U
  let Z' := hZ.mk Z
  have hU'_m : Measurable U' := hU.measurable_mk
  have hZ'_m : Measurable Z' := hZ.measurable_mk
  have hU'_ae : U =ᵐ[P] U' := hU.ae_eq_mk
  have hZ'_ae : Z =ᵐ[P] Z' := hZ.ae_eq_mk
  have hUZ_ae : (fun ω ↦ (U ω, Z ω)) =ᵐ[P] (fun ω ↦ (U' ω, Z' ω)) :=
    hU'_ae.prodMk hZ'_ae
  have hce_eq : condEntropyRVReal U Z P = condEntropyRVReal U' Z' P := by
    rw [condEntropyRVReal_def, condEntropyRVReal_def, Measure.map_congr hUZ_ae]
  have hsum_eq :
      (∑ z : γ, P.real (Z ⁻¹' {z}) * shannonEntropyRVReal U (P[|Z ⁻¹' {z}])) =
      ∑ z : γ, P.real (Z' ⁻¹' {z}) * shannonEntropyRVReal U' (P[|Z' ⁻¹' {z}]) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hz_ae : Z ⁻¹' {z} =ᵐ[P] Z' ⁻¹' {z} := hZ'_ae.mono fun ω hω ↦ by simp [hω]
    have hp_eq : P (Z ⁻¹' {z}) = P (Z' ⁻¹' {z}) := measure_congr hz_ae
    have hcond_eq : P[|Z ⁻¹' {z}] = P[|Z' ⁻¹' {z}] := cond_congr_ae hz_ae
    have hac : P[|Z' ⁻¹' {z}] ≪ P :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
    have hU'_cond : U =ᵐ[P[|Z' ⁻¹' {z}]] U' :=
      hU'_ae.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac)
    rw [measureReal_def, hp_eq, ← measureReal_def, hcond_eq, shannonEntropyRVReal_def,
      shannonEntropyRVReal_def, Measure.map_congr hU'_cond]
  rw [hce_eq, hsum_eq, condEntropyRVReal_def, condEntropyReal_def,
    Measure.snd_map_prodMk hU'_m hZ'_m]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hmz : (P.map Z').real {z} = P.real (Z' ⁻¹' {z}) := by
    rw [measureReal_def, Measure.map_apply hZ'_m (measurableSet_singleton z), ← measureReal_def]
  rw [hmz]
  rcases eq_or_ne (P (Z' ⁻¹' {z})) 0 with hz | hz
  · have hzr : P.real (Z' ⁻¹' {z}) = 0 := by simp [Measure.real, hz]
    rw [hzr, zero_mul]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx_zero : (P.map fun ω ↦ (U' ω, Z' ω)) {(x, z)} = 0 := by
      rw [Measure.map_apply (hU'_m.prodMk hZ'_m) (measurableSet_singleton (x, z))]
      exact measure_mono_null (fun ω hω ↦ (Prod.ext_iff.mp hω).2) hz
    simp [Measure.real, hx_zero]
  · have hpz_pos : 0 < P.real (Z' ⁻¹' {z}) := ENNReal.toReal_pos hz (measure_ne_top P _)
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpair :
        (P.map fun ω ↦ (U' ω, Z' ω)).real {(x, z)} =
          P.real (Z' ⁻¹' {z}) * ((P[|Z' ⁻¹' {z}]).map U').real {x} := by
      simp only [measureReal_def,
        Measure.map_apply (hU'_m.prodMk hZ'_m) (measurableSet_singleton (x, z)),
        Measure.map_apply hU'_m (measurableSet_singleton x),
        cond_apply' (hU'_m (measurableSet_singleton x)),
        ENNReal.toReal_mul, ENNReal.toReal_inv]
      rw [← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_pos hz (measure_ne_top P _)).ne', one_mul]
      congr 2
      ext ω
      simp [and_comm]
    rw [hpair]
    set q := ((P[|Z' ⁻¹' {z}]).map U').real {x}
    rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have hdiv : P.real (Z' ⁻¹' {z}) / (P.real (Z' ⁻¹' {z}) * q) = q⁻¹ := by
        rw [div_mul_eq_div_div, div_self hpz_pos.ne', one_div]
      rw [hdiv, Real.log_inv, Real.negMulLog_def]
      ring

/-- Real-valued bridge between `bitCondMutualInfoRV` and `condMutualInfoRVReal / Real.log 2` for
finite-valued random variables under any finite measure. -/
theorem toReal_bitCondMutualInfoRV_eq_div
    [Fintype α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    (bitCondMutualInfoRV X Y Z P).toReal = condMutualInfoRVReal X Y Z P / Real.log 2 := by
  rw [toReal_bitCondMutualInfoRV, condMutualInfoRVReal_def,
    condEntropyRVReal_eq_sum_cond hX hZ, condEntropyRVReal_eq_sum_cond hY hZ,
    condEntropyRVReal_eq_sum_cond (hX.prodMk hY) hZ,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases eq_or_ne (P (Z ⁻¹' {z})) 0 with hz | hz
  · have hzr : P.real (Z ⁻¹' {z}) = 0 := by simp [Measure.real, hz]
    simp [hz, hzr]
  · have : IsProbabilityMeasure (P[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
    have hX' := aemeasurable_cond (s := Z ⁻¹' {z}) hX
    have hY' := aemeasurable_cond (s := Z ⁻¹' {z}) hY
    rw [toReal_bitMutualInfoRV, toReal_mutualInfoRV_eq_add_sub_joint hX' hY', ← measureReal_def]
    ring

end BitEntropyAndConditioning

end InformationTheory

end
