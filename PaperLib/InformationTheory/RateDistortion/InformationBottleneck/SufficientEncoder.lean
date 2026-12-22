module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.Entropy.FiniteImage
import PaperLib.InformationTheory.KullbackLeibler.DataProcessing
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Sufficient Encoders and Information Bottleneck Representation Attainment

Mutual information upper bounds and deterministic recovery characterizations on finite alphabets,
Markov-kernel encoder joint laws, deterministic extremality over stochastic encoders, and the
characterization of maximal target mutual information $\sup_\kappa I(Z; Y) = H(Y)$ via sufficient
encoder representations.

## Main declarations

- `PaperLib.InformationTheory.toReal_mutualInfoRV_le_shannonEntropyRVReal`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero`,
  `PaperLib.InformationTheory.condEntropyRVReal_eq_zero_iff_ae_deterministic`,
  `PaperLib.InformationTheory.toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff`,
  `PaperLib.InformationTheory.sufficient_statistic_of_condEntropy_eq_zero`: mutual information
  target entropy upper bound, deterministic functional recovery characterizations, and sufficient
  statistic implications under Markov chains.
- `PaperLib.InformationTheory.encoderJointMeasure`,
  `PaperLib.InformationTheory.encoderJointMeasure_def`,
  `PaperLib.InformationTheory.instIsProbabilityMeasureEncoderJointMeasure`,
  `PaperLib.InformationTheory.shannonEntropyRVReal_snd_encoderJointMeasure`,
  `PaperLib.InformationTheory.condMutualInfoRV_encoder_markov`: joint law induced by a
  source-target distribution and a stochastic encoder kernel, target entropy invariance, and Markov
  property.
- `PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_le`,
  `PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_iff`,
  `PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient`,
  `PaperLib.InformationTheory.iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero`: supremum
  over Markov encoders, finite-alphabet attainment, sufficient-encoder equivalence, and injective
  deterministic attainment when $H(Y \mid X) = 0$.

## References

* Charles Westphal, Stephen Hailes, Mirco Musolesi, *A Generalized Information Bottleneck Theory
  of Deep Learning*, arXiv:2509.26327 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section MutualInformationSufficiency

/-- Real-valued mutual information between random variables into measurable singleton spaces
never exceeds the Shannon entropy of the target variable:
$(I_P(Z; Y))_{\mathbb{R}} \le H_{P,\mathbb{R}}(Y)$. -/
theorem toReal_mutualInfoRV_le_shannonEntropyRVReal {Ω η ζ : Type*} [MeasurableSpace Ω]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    {Z : Ω → ζ} {Y : Ω → η} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal ≤ shannonEntropyRVReal Y P := by
  let _ : Fintype ζ := Fintype.ofFinite ζ
  rw [mutualInfoRV_comm hZ hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hZ]
  linarith [condEntropyRVReal_nonneg Y Z P]

/-- Real-valued mutual information $(I_P(Z; Y))_{\mathbb{R}}$ attains $H_{P,\mathbb{R}}(Y)$ if
and only if the conditional Shannon entropy $H_{P,\mathbb{R}}(Y \mid Z)$ vanishes. -/
theorem toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero
    {Ω η ζ : Type*} [MeasurableSpace Ω]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Fintype ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    {Z : Ω → ζ} {Y : Ω → η} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal = shannonEntropyRVReal Y P ↔ condEntropyRVReal Y Z P = 0 := by
  rw [mutualInfoRV_comm hZ hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hZ, sub_eq_self]

/-- Vanishing conditional Shannon entropy $H_{P,\mathbb{R}}(Y \mid Z) = 0$ on finite measurable
singleton spaces is equivalent to $Y$ agreeing $P$-almost everywhere with $g \circ Z$ for some
deterministic function $g : \zeta \to \eta$. -/
theorem condEntropyRVReal_eq_zero_iff_ae_deterministic
    {Ω η ζ : Type*} [MeasurableSpace Ω]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Fintype ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    {Y : Ω → η} {Z : Ω → ζ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condEntropyRVReal Y Z P = 0 ↔ ∃ g : ζ → η, Y =ᵐ[P] g ∘ Z :=
  condEntropyRVReal_eq_zero_iff_ae_eq hY hZ

/-- Real-valued mutual information $(I_P(Z; Y))_{\mathbb{R}}$ attains $H_{P,\mathbb{R}}(Y)$ if
and only if $Y$ agrees $P$-almost everywhere with $g \circ Z$ for some deterministic function
$g : \zeta \to \eta$. -/
theorem toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff
    {Ω η ζ : Type*} [MeasurableSpace Ω]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    {Z : Ω → ζ} {Y : Ω → η} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    (mutualInfoRV Z Y P).toReal = shannonEntropyRVReal Y P ↔ ∃ g : ζ → η, Y =ᵐ[P] g ∘ Z := by
  let _ : Fintype ζ := Fintype.ofFinite ζ
  exact (toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero hZ hY).trans
    (condEntropyRVReal_eq_zero_iff_ae_deterministic hY hZ)

/-- Along a Markov chain $Y \leftrightarrow X \leftrightarrow Z$ ($I_P(Y; Z \mid X) = 0$), if
$H_{P,\mathbb{R}}(Y \mid Z) = 0$, then $Z$ is a sufficient statistic for $Y$ given $X$:
$I_P(X; Y \mid Z) = 0$ and $I_P(Z; Y) = I_P(X; Y)$. -/
theorem sufficient_statistic_of_condEntropy_eq_zero
    {Ω α η ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [StandardBorelSpace η] [Nonempty η]
    [Fintype ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [StandardBorelSpace ζ] [Nonempty ζ]
    {X : Ω → α} {Y : Ω → η} {Z : Ω → ζ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hmarkov : condMutualInfoRV Y Z X P = 0)
    (hH : condEntropyRVReal Y Z P = 0) :
    condMutualInfoRV X Y Z P = 0 ∧ mutualInfoRV Z Y P = mutualInfoRV X Y P := by
  obtain ⟨g, hg_ae⟩ := (condEntropyRVReal_eq_zero_iff_ae_deterministic hY hZ).1 hH
  have hg_meas : Measurable g := Measurable.of_discrete
  have hcomp0 : condMutualInfoRV (g ∘ Z) X Z P = 0 :=
    condMutualInfoRV_comp_eq_zero hZ hg_meas hX
  have hYXZ : condMutualInfoRV Y X Z P = 0 := by
    rw [condMutualInfoRV_congr hg_ae .rfl .rfl, hcomp0]
  have hXYZ : condMutualInfoRV X Y Z P = 0 := by
    rw [condMutualInfoRV_comm hX hY hZ, hYXZ]
  have hle₁ : mutualInfoRV X Y P ≤ mutualInfoRV Z Y P :=
    mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hZ hY hX hYXZ
  have hle₂ : mutualInfoRV Z Y P ≤ mutualInfoRV X Y P :=
    mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hX hY hZ hmarkov
  exact ⟨hXYZ, le_antisymm hle₂ hle₁⟩

end MutualInformationSufficiency

section EncoderJointMeasure

/-- The joint measure on `(α × η) × ζ` induced by a source-target joint distribution
`ρ : Measure (α × η)` and a stochastic encoder kernel `κ : Kernel α ζ`, given by
`ρ ⊗ₘ (κ.comap Prod.fst measurable_fst)`. -/
def encoderJointMeasure {α η ζ : Type*} [MeasurableSpace α] [MeasurableSpace η]
    [MeasurableSpace ζ] (ρ : Measure (α × η)) (κ : Kernel α ζ) : Measure ((α × η) × ζ) :=
  ρ ⊗ₘ (κ.comap Prod.fst measurable_fst)

/-- Definitional unfolding of `encoderJointMeasure`. -/
theorem encoderJointMeasure_def {α η ζ : Type*} [MeasurableSpace α] [MeasurableSpace η]
    [MeasurableSpace ζ] (ρ : Measure (α × η)) (κ : Kernel α ζ) :
    encoderJointMeasure ρ κ = ρ ⊗ₘ (κ.comap Prod.fst measurable_fst) := by
  rfl

/-- `encoderJointMeasure ρ κ` is a probability measure whenever `ρ` is a probability measure
and `κ` is a Markov kernel. -/
instance instIsProbabilityMeasureEncoderJointMeasure {α η ζ : Type*}
    [MeasurableSpace α] [MeasurableSpace η] [MeasurableSpace ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ]
    (κ : Kernel α ζ) [IsMarkovKernel κ] :
    IsProbabilityMeasure (encoderJointMeasure ρ κ) := by
  rw [encoderJointMeasure_def]
  infer_instance

/-- Under `encoderJointMeasure ρ κ`, the Shannon entropy of the target coordinate `ω ↦ ω.1.2`
equals `shannonEntropyReal ρ.snd`. -/
theorem shannonEntropyRVReal_snd_encoderJointMeasure {α η ζ : Type*}
    [MeasurableSpace α] [Fintype η] [MeasurableSpace η] [MeasurableSpace ζ]
    (ρ : Measure (α × η)) [IsFiniteMeasure ρ]
    (κ : Kernel α ζ) [IsMarkovKernel κ] :
    shannonEntropyRVReal (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) =
      shannonEntropyReal ρ.snd := by
  rw [shannonEntropyRVReal_def]
  have hmap : (encoderJointMeasure ρ κ).map (fun ω : (α × η) × ζ ↦ ω.1.2) = ρ.snd := by
    have hcomp : (fun ω : (α × η) × ζ ↦ ω.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
      encoderJointMeasure_def, Measure.fst_compProd]
    rfl
  rw [hmap]

/-- Under `encoderJointMeasure ρ κ`, the target `ω ↦ ω.1.2` and encoder representation
`ω ↦ ω.2` are conditionally independent given the input `ω ↦ ω.1.1`:
$I(Y; Z \mid X) = 0$. -/
theorem condMutualInfoRV_encoder_markov {α η ζ : Type*}
    [MeasurableSpace α]
    [MeasurableSpace η] [StandardBorelSpace η] [Nonempty η]
    [MeasurableSpace ζ] [StandardBorelSpace ζ] [Nonempty ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ]
    (κ : Kernel α ζ) [IsMarkovKernel κ] :
    condMutualInfoRV (fun ω : (α × η) × ζ ↦ ω.1.2) (fun ω ↦ ω.2) (fun ω ↦ ω.1.1)
      (encoderJointMeasure ρ κ) = 0 := by
  let P := encoderJointMeasure ρ κ
  let e : (α × η) × ζ ≃ᵐ α × (η × ζ) := MeasurableEquiv.prodAssoc
  let μ := P.map e
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hfst : μ.fst = ρ.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst e.measurable]
    have hcomp : (Prod.fst ∘ (e : (α × η) × ζ → α × (η × ζ))) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst]
    change P.fst.fst = ρ.fst
    dsimp only [P]
    rw [encoderJointMeasure_def, Measure.fst_compProd]
  let ηKer : Kernel α (η × ζ) := ρ.condKernel ×ₖ κ
  have hηKer : IsMarkovKernel ηKer := inferInstance
  have hcomp : μ = μ.fst ⊗ₘ ηKer := by
    rw [hfst]
    ext s hs
    dsimp only [μ, P]
    rw [Measure.map_apply e.measurable hs, encoderJointMeasure_def,
      Measure.compProd_apply (e.measurable hs), Measure.compProd_apply hs]
    simp only [Kernel.comap_apply]
    let F : α × η → ℝ≥0∞ := fun p ↦ κ p.1 {z : ζ | (p.1, (p.2, z)) ∈ s}
    have hF_meas : Measurable F := by
      have hset : MeasurableSet ((fun q : (α × η) × ζ ↦ (q.1.1, (q.1.2, q.2))) ⁻¹' s) :=
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) hs
      exact (κ.comap (Prod.fst : α × η → α) measurable_fst).measurable_kernel_prodMk_left hset
    change (∫⁻ p : α × η, κ p.1 (Prod.mk p ⁻¹' (⇑e ⁻¹' s)) ∂ρ) = _
    have hlhs : (∫⁻ p : α × η, κ p.1 (Prod.mk p ⁻¹' (⇑e ⁻¹' s)) ∂ρ) =
        ∫⁻ p : α × η, F p ∂ρ := rfl
    rw [hlhs]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.lintegral_compProd hF_meas]
    refine lintegral_congr fun x ↦ ?_
    dsimp [ηKer]
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    refine lintegral_congr fun y ↦ ?_
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd ηKer hcomp
  rw [condMutualInfoRV_def]
  change ∫⁻ x, mutualInfo (μ.condKernel x) ∂μ.fst = 0
  refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
  rw [← hx]
  dsimp [ηKer]
  rw [Kernel.prod_apply, mutualInfo_prod]

end EncoderJointMeasure

section SupremumAndSufficiency

private lemma iSup_markovKernel_le {α ζ : Type*} [MeasurableSpace α] [MeasurableSpace ζ]
    {f : Kernel α ζ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ κ : Kernel α ζ, IsMarkovKernel κ → f κ ≤ B) :
    (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ), f κ) ≤ B := by
  refine ciSup_le fun κ ↦ ?_
  by_cases hκ : IsMarkovKernel κ
  · have : Unique (IsMarkovKernel κ) := ⟨⟨hκ⟩, fun _ ↦ rfl⟩
    rw [ciSup_unique]
    exact hf κ hκ
  · have : IsEmpty (IsMarkovKernel κ) := ⟨hκ⟩
    rw [Real.iSup_of_isEmpty]
    exact hB

private lemma le_iSup_markovKernel {α ζ : Type*} [MeasurableSpace α] [MeasurableSpace ζ]
    {f : Kernel α ζ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ κ : Kernel α ζ, IsMarkovKernel κ → f κ ≤ B)
    {κ₀ : Kernel α ζ} (hκ₀ : IsMarkovKernel κ₀) :
    f κ₀ ≤ ⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ), f κ := by
  have hbdd : BddAbove (Set.range fun κ : Kernel α ζ ↦ ⨆ (_ : IsMarkovKernel κ), f κ) := by
    refine ⟨B, Set.forall_mem_range.2 fun κ ↦ ?_⟩
    by_cases hκ : IsMarkovKernel κ
    · have : Unique (IsMarkovKernel κ) := ⟨⟨hκ⟩, fun _ ↦ rfl⟩
      rw [ciSup_unique]
      exact hf κ hκ
    · have : IsEmpty (IsMarkovKernel κ) := ⟨hκ⟩
      rw [Real.iSup_of_isEmpty]
      exact hB
  have hle := le_ciSup hbdd κ₀
  have : Unique (IsMarkovKernel κ₀) := ⟨⟨hκ₀⟩, fun _ ↦ rfl⟩
  rwa [ciSup_unique] at hle

private lemma kernel_apply_singleton_eq_sum_pi {α ζ : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [Fintype ζ] [DecidableEq ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    (κ : Kernel α ζ) [IsMarkovKernel κ] (x₀ : α) (z₀ : ζ) :
    κ x₀ {z₀} = ∑ f : α → ζ, if f x₀ = z₀ then ∏ x : α, κ x {f x} else 0 := by
  let g : α → ζ → ℝ≥0∞ := fun x z ↦
    if x = x₀ then (if z = z₀ then κ x₀ {z₀} else 0) else κ x {z}
  have hprod : ∏ x : α, ∑ z : ζ, g x z = κ x₀ {z₀} := by
    rw [Finset.prod_eq_single x₀]
    · simp [g]
    · intro x _ hx
      have hsum1 : ∑ z : ζ, κ x {z} = 1 := by
        rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
      simp [g, hx, hsum1]
    · intro hx
      exact absurd (Finset.mem_univ x₀) hx
  rw [← hprod, Fintype.prod_sum g]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hfx : f x₀ = z₀
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hfx h]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hxx : x = x₀
    · subst hxx
      simp [g, hfx]
    · simp [g, hxx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfx]
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [g, hfx])

private lemma exists_deterministic_encoder_ge {α η ζ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [Nonempty ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ]
    (κ : Kernel α ζ) [IsMarkovKernel κ] :
    ∃ f : α → ζ,
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal ≤
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ (Kernel.deterministic f Measurable.of_discrete))).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype η := Fintype.ofFinite η
  let _ : Fintype ζ := Fintype.ofFinite ζ
  let w : (α → ζ) → ℝ≥0 := fun f ↦ ∏ x : α, (κ x {f x}).toNNReal
  have hw_coe : ∀ f : α → ζ, (w f : ℝ≥0∞) = ∏ x : α, κ x {f x} := fun f ↦ by
    dsimp [w]
    rw [ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun x _ ↦ ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hw_sum : ∑ f : α → ζ, w f = 1 := by
    apply ENNReal.coe_injective
    rw [ENNReal.ofNNReal_finsetSum, ENNReal.coe_one]
    simp_rw [hw_coe]
    rw [← Fintype.prod_sum fun x z ↦ κ x {z}]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  let hmeas : Measurable (fun ω : (α × η) × ζ ↦ (ω.2, ω.1.2)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  let Q : Kernel α ζ → Measure (ζ × η) := fun κ' ↦
    (encoderJointMeasure ρ κ').map (fun ω ↦ (ω.2, ω.1.2))
  have hQ_prob : ∀ κ' : Kernel α ζ, IsMarkovKernel κ' → IsProbabilityMeasure (Q κ') :=
    fun κ' _ ↦ (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hQ_sing : ∀ (κ' : Kernel α ζ) [IsMarkovKernel κ'] (z : ζ) (y : η),
      Q κ' {(z, y)} = ∑ x : α, ρ {(x, y)} * κ' x {z} := fun κ' _ z y ↦ by
    dsimp [Q]
    rw [Measure.map_apply hmeas (measurableSet_singleton (z, y)),
      encoderJointMeasure_def, Measure.compProd_apply]
    · simp only [Kernel.comap_apply]
      have hpre : ∀ p : α × η,
          κ' p.1 (Prod.mk p ⁻¹' ((fun ω : (α × η) × ζ ↦ (ω.2, ω.1.2)) ⁻¹' {(z, y)})) =
            if p.2 = y then κ' p.1 {z} else 0 := fun p ↦ by
        by_cases hpy : p.2 = y
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpy h]
          congr 1
          ext z'
          simp [hpy]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpy]
          have hemp : Prod.mk p ⁻¹'
              ((fun ω : (α × η) × ζ ↦ (ω.2, ω.1.2)) ⁻¹' {(z, y)}) = ∅ := by
            ext z'
            simp [hpy]
          rw [hemp, measure_empty]
      simp_rw [hpre]
      rw [lintegral_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [mul_comm]
      · intro y' _ hy'
        simp [hy']
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · exact hmeas (measurableSet_singleton (z, y))
  let detK : (α → ζ) → Kernel α ζ := fun f ↦ Kernel.deterministic f Measurable.of_discrete
  have hQ_eq : Q κ = ∑ f : α → ζ, w f • Q (detK f) := by
    ext s _
    have hs_eq : s = ((Finset.univ.filter (· ∈ s) : Finset (ζ × η)) : Set (ζ × η)) := by
      ext p
      simp
    rw [hs_eq]
    simp only [sum_apply, smul_apply, Measure.nnreal_smul_coe_apply]
    simp_rw [← sum_measure_singleton, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨z, y⟩
    rw [hQ_sing κ z y]
    simp_rw [hw_coe, hQ_sing (detK _) z y, detK, Kernel.deterministic_apply]
    have hdet_sing : ∀ (f : α → ζ) (x : α),
        (Measure.dirac (f x) {z} : ℝ≥0∞) = if f x = z then 1 else 0 := fun f x ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
      by_cases hfx : f x = z
      · simp [hfx]
      · simp [hfx]
    simp_rw [hdet_sing, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [kernel_apply_singleton_eq_sum_pi κ x z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hfx : f x = z
    · simp [hfx, mul_comm]
    · simp [hfx]
  have hQ_fst : Q κ = ∑ f : α → ζ, w f • Q (detK f) := hQ_eq
  have hfst_eq : (Q κ).fst = ∑ f : α → ζ, w f • (Q (detK f)).fst := by
    ext s hs
    rw [Measure.fst_apply hs, hQ_fst]
    simp only [sum_apply, smul_apply, Measure.fst_apply hs]
  have hsnd_eq : ∀ κ' : Kernel α ζ, IsMarkovKernel κ' → (Q κ').snd = ρ.snd := fun κ' _ ↦ by
    dsimp [Q]
    rw [Measure.snd, Measure.map_map measurable_snd hmeas]
    have hcomp : (Prod.snd ∘ fun ω : (α × η) × ζ ↦ (ω.2, ω.1.2)) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst,
      encoderJointMeasure_def, Measure.fst_compProd]
    rfl
  have hprod_eq : (Q κ).fst.prod (Q κ).snd =
      ∑ f : α → ζ, w f • ((Q (detK f)).fst.prod (Q (detK f)).snd) := by
    rw [hfst_eq, hsnd_eq κ inferInstance]
    ext s _
    have hs_eq : s = ((Finset.univ.filter (· ∈ s) : Finset (ζ × η)) : Set (ζ × η)) := by
      ext p
      simp
    rw [hs_eq]
    simp only [sum_apply, smul_apply, Measure.nnreal_smul_coe_apply]
    simp_rw [← sum_measure_singleton, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨z, y⟩ _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp only [sum_apply, smul_apply, Measure.nnreal_smul_coe_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [hsnd_eq (detK f) inferInstance, Measure.prod_prod, mul_assoc]
  have : ∀ f : α → ζ, IsProbabilityMeasure (Q (detK f)) := fun f ↦ hQ_prob (detK f) inferInstance
  have hkl_le : mutualInfo (Q κ) ≤ ∑ f : α → ζ, (w f : ℝ≥0∞) * mutualInfo (Q (detK f)) := by
    rw [mutualInfo_def, hprod_eq, hQ_eq]
    simpa only [mutualInfo_def] using
      (klDiv_finset_sum_le hw_sum (μ := fun f ↦ Q (detK f))
        (ν := fun f ↦ (Q (detK f)).fst.prod (Q (detK f)).snd))
  have hfin_sum : (∑ f : α → ζ, (w f : ℝ≥0∞) * mutualInfo (Q (detK f))) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro f _
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype (Q (detK f)))
  have hreal_le : (mutualInfo (Q κ)).toReal ≤
      ∑ f : α → ζ, (w f : ℝ) * (mutualInfo (Q (detK f))).toReal := by
    have h1 := ENNReal.toReal_mono hfin_sum hkl_le
    rw [ENNReal.toReal_sum fun f _ ↦
        ENNReal.mul_ne_top ENNReal.coe_ne_top (mutualInfo_ne_top_of_fintype _)] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun f _ ↦ ?_)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hne : (Finset.univ : Finset (α → ζ)).Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary ζ, Finset.mem_univ _⟩
  obtain ⟨fStar, _, hfStar⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (α → ζ))
      (fun f ↦ (mutualInfo (Q (detK f))).toReal) hne
  refine ⟨fStar, ?_⟩
  rw [mutualInfoRV_def, mutualInfoRV_def]
  change (mutualInfo (Q κ)).toReal ≤ (mutualInfo (Q (detK fStar))).toReal
  calc (mutualInfo (Q κ)).toReal
      ≤ ∑ f : α → ζ, (w f : ℝ) * (mutualInfo (Q (detK f))).toReal := hreal_le
    _ ≤ ∑ f : α → ζ, (w f : ℝ) * (mutualInfo (Q (detK fStar))).toReal :=
        Finset.sum_le_sum fun f hf ↦ mul_le_mul_of_nonneg_left (hfStar f hf) (w f).coe_nonneg
    _ = (mutualInfo (Q (detK fStar))).toReal := by
        rw [← Finset.sum_mul, ← NNReal.coe_sum, hw_sum, NNReal.coe_one, one_mul]

/-- The supremum of $(I(Z; Y))_{\mathbb{R}}$ over all Markov encoder kernels
$\kappa : \alpha \leadsto \zeta$ never exceeds $H_{\mathbb{R}}(\rho_Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_le {α η ζ : Type*}
    [MeasurableSpace α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal) ≤
        shannonEntropyReal ρ.snd := by
  refine iSup_markovKernel_le (shannonEntropyReal_nonneg ρ.snd) fun κ _ ↦ ?_
  have hY : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) :=
    (measurable_snd.comp measurable_fst).aemeasurable
  have hle := toReal_mutualInfoRV_le_shannonEntropyRVReal
    (P := encoderJointMeasure ρ κ) measurable_snd.aemeasurable hY
  rwa [shannonEntropyRVReal_snd_encoderJointMeasure ρ κ] at hle

/-- On finite spaces with nonempty encoder alphabet $\zeta$, the supremum of
$(I(Z; Y))_{\mathbb{R}}$ over all Markov kernels $\kappa : \alpha \leadsto \zeta$ equals
$H_{\mathbb{R}}(\rho_Y)$ if and only if some Markov kernel $\kappa$ attains
$(I(Z; Y))_{\mathbb{R}} = H_{\mathbb{R}}(\rho_Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_iff {α η ζ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ] [Nonempty ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal) =
        shannonEntropyReal ρ.snd ↔
      ∃ κ : Kernel α ζ, IsMarkovKernel κ ∧
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal =
          shannonEntropyReal ρ.snd := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype ζ := Fintype.ofFinite ζ
  have hpoint_le : ∀ κ : Kernel α ζ, IsMarkovKernel κ →
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal ≤
        shannonEntropyReal ρ.snd := fun κ _ ↦ by
    have hY : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) :=
      (measurable_snd.comp measurable_fst).aemeasurable
    have hle := toReal_mutualInfoRV_le_shannonEntropyRVReal
      (P := encoderJointMeasure ρ κ) measurable_snd.aemeasurable hY
    rwa [shannonEntropyRVReal_snd_encoderJointMeasure ρ κ] at hle
  constructor
  · intro hsup
    let detK : (α → ζ) → Kernel α ζ := fun f ↦ Kernel.deterministic f Measurable.of_discrete
    have hne : (Finset.univ : Finset (α → ζ)).Nonempty :=
      ⟨fun _ ↦ Classical.arbitrary ζ, Finset.mem_univ _⟩
    obtain ⟨fStar, _, hfStar⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (α → ζ))
        (fun f ↦
          (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
            (encoderJointMeasure ρ (detK f))).toReal) hne
    have hsup_le : (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal) ≤
        (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2)
          (encoderJointMeasure ρ (detK fStar))).toReal := by
      refine iSup_markovKernel_le ENNReal.toReal_nonneg fun κ _ ↦ ?_
      obtain ⟨f, hf⟩ := exists_deterministic_encoder_ge ρ κ
      exact hf.trans (hfStar f (Finset.mem_univ f))
    refine ⟨detK fStar, inferInstance, le_antisymm (hpoint_le (detK fStar) inferInstance) ?_⟩
    linarith
  · rintro ⟨κ, hκ, hEq⟩
    refine le_antisymm (iSup_encoder_toReal_mutualInfoRV_le ρ) ?_
    rw [← hEq]
    exact le_iSup_markovKernel (shannonEntropyReal_nonneg ρ.snd) hpoint_le hκ

/-- **Sufficient encoder characterization of maximal target information**: on finite standard
Borel spaces with nonempty alphabets, $\sup_\kappa (I(Z; Y))_{\mathbb{R}} = H_{\mathbb{R}}(\rho_Y)$
holds if and only if there exists a Markov encoder $\kappa : \alpha \leadsto \zeta$ under which
$H(Y \mid Z) = 0$, $Y =_{\mathrm{a.e.}} g \circ Z$ for some $g : \zeta \to \eta$,
$I(X; Y \mid Z) = 0$, and $I(Z; Y) = I(X; Y)$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_iff_exists_sufficient {α η ζ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [StandardBorelSpace α] [Nonempty α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [StandardBorelSpace η] [Nonempty η]
    [Fintype ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    [StandardBorelSpace ζ] [Nonempty ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ] :
    (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal) =
        shannonEntropyReal ρ.snd ↔
      ∃ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
        condEntropyRVReal (fun ω ↦ ω.1.2) (fun ω ↦ ω.2) (encoderJointMeasure ρ κ) = 0 ∧
        (∃ g : ζ → η,
          (fun ω ↦ ω.1.2) =ᵐ[encoderJointMeasure ρ κ] g ∘ fun ω ↦ ω.2) ∧
        condMutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.1.2) (fun ω ↦ ω.2)
          (encoderJointMeasure ρ κ) = 0 ∧
        mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ) =
          mutualInfoRV (fun ω ↦ ω.1.1) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ) := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [iSup_encoder_toReal_mutualInfoRV_eq_iff ρ]
  constructor
  · rintro ⟨κ, hκ, hI⟩
    have hX : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.1) (encoderJointMeasure ρ κ) :=
      (measurable_fst.comp measurable_fst).aemeasurable
    have hY : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) :=
      (measurable_snd.comp measurable_fst).aemeasurable
    have hZ : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.2) (encoderJointMeasure ρ κ) :=
      measurable_snd.aemeasurable
    rw [← shannonEntropyRVReal_snd_encoderJointMeasure ρ κ,
      toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero hZ hY] at hI
    obtain ⟨g, hg⟩ := (condEntropyRVReal_eq_zero_iff_ae_deterministic hY hZ).1 hI
    have hmarkov := condMutualInfoRV_encoder_markov ρ κ
    obtain ⟨hCMI, hMI⟩ := sufficient_statistic_of_condEntropy_eq_zero hX hY hZ hmarkov hI
    exact ⟨κ, hκ, hI, ⟨g, hg⟩, hCMI, hMI⟩
  · rintro ⟨κ, hκ, hH, _, _, _⟩
    refine ⟨κ, hκ, ?_⟩
    have hY : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) :=
      (measurable_snd.comp measurable_fst).aemeasurable
    have hZ : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.2) (encoderJointMeasure ρ κ) :=
      measurable_snd.aemeasurable
    rw [← shannonEntropyRVReal_snd_encoderJointMeasure ρ κ,
      toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff_condEntropy_eq_zero hZ hY]
    exact hH

/-- If $H_\rho(Y \mid X) = 0$ and $e : \eta \to \zeta$ is injective, then the supremum of
$(I(Z; Y))_{\mathbb{R}}$ over all Markov encoder kernels $\kappa : \alpha \leadsto \zeta$ equals
$H_{\mathbb{R}}(\rho_Y)$, attained by the deterministic encoder $\kappa = \delta_{e \circ g}$
where $Y =_{\mathrm{a.e.}[\rho]} g \circ X$. -/
theorem iSup_encoder_toReal_mutualInfoRV_eq_of_condEntropy_eq_zero {α η ζ : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype η] [MeasurableSpace η] [MeasurableSingletonClass η]
    [Finite ζ] [MeasurableSpace ζ] [MeasurableSingletonClass ζ]
    (ρ : Measure (α × η)) [IsProbabilityMeasure ρ]
    (hH : condEntropyRVReal (fun ω ↦ ω.2) (fun ω ↦ ω.1) ρ = 0)
    {e : η → ζ} (he : Function.Injective e) :
    (⨆ (κ : Kernel α ζ) (_ : IsMarkovKernel κ),
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal) =
        shannonEntropyReal ρ.snd := by
  let _ : Fintype ζ := Fintype.ofFinite ζ
  obtain ⟨g, hg_ae⟩ := (condEntropyRVReal_eq_zero_iff_ae_deterministic
    measurable_snd.aemeasurable measurable_fst.aemeasurable).1 hH
  let κ₀ : Kernel α ζ := Kernel.deterministic (e ∘ g) Measurable.of_discrete
  have hκ₀ : IsMarkovKernel κ₀ := inferInstance
  let P := encoderJointMeasure ρ κ₀
  have hy₀ : Nonempty η := ⟨(MeasureTheory.nonempty_of_isProbabilityMeasure ρ).some.2⟩
  let d : ζ → η := Function.invFun e
  have hd_left : ∀ y : η, d (e y) = y := Function.leftInverse_invFun he
  have hY_ae : (fun ω : (α × η) × ζ ↦ ω.1.2) =ᵐ[P] d ∘ fun ω : (α × η) × ζ ↦ ω.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    let S : Set ((α × η) × ζ) := {ω | ω.1.2 ≠ d ω.2}
    have hS : MeasurableSet S := MeasurableSet.of_discrete
    change P S = 0
    dsimp only [P]
    rw [encoderJointMeasure_def, Measure.compProd_apply hS]
    simp only [Kernel.comap_apply]
    have hae_zero : ∀ᵐ p : α × η ∂ρ, κ₀ p.1 (Prod.mk p ⁻¹' S) = 0 := by
      filter_upwards [hg_ae] with p hp
      dsimp [κ₀]
      rw [Kernel.deterministic_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      have hnot : e (g p.1) ∉ Prod.mk p ⁻¹' S := by
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hd_left, not_not]
        exact hp
      simp [hnot]
    exact (lintegral_congr_ae hae_zero).trans lintegral_zero
  have hY : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) P :=
    (measurable_snd.comp measurable_fst).aemeasurable
  have hZ : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.2) P := measurable_snd.aemeasurable
  have hI : (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) P).toReal =
      shannonEntropyReal ρ.snd := by
    rw [← shannonEntropyRVReal_snd_encoderJointMeasure ρ κ₀,
      toReal_mutualInfoRV_eq_shannonEntropyRVReal_iff hZ hY]
    exact ⟨d, hY_ae⟩
  refine le_antisymm (iSup_encoder_toReal_mutualInfoRV_le ρ) ?_
  rw [← hI]
  exact le_iSup_markovKernel
    (f := fun κ : Kernel α ζ ↦
      (mutualInfoRV (fun ω ↦ ω.2) (fun ω ↦ ω.1.2) (encoderJointMeasure ρ κ)).toReal)
    (shannonEntropyReal_nonneg ρ.snd) (fun κ _ ↦ by
      have hY' : AEMeasurable (fun ω : (α × η) × ζ ↦ ω.1.2) (encoderJointMeasure ρ κ) :=
        (measurable_snd.comp measurable_fst).aemeasurable
      have hle := toReal_mutualInfoRV_le_shannonEntropyRVReal
        (P := encoderJointMeasure ρ κ) measurable_snd.aemeasurable hY'
      rwa [shannonEntropyRVReal_snd_encoderJointMeasure ρ κ] at hle) hκ₀

end SupremumAndSufficiency

end PaperLib.InformationTheory

end
