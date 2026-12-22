module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.Independence.Conditional

/-!
# Markov-Chain Data Processing Inequalities for Random Variables

Measure-theoretic data processing inequalities along three-variable Markov chains
$Y \leftrightarrow X \leftrightarrow T$ on standard Borel probability spaces:

1. **Conditional independence and deterministic vanishing**: vanishing of
   `condMutualInfoRV Y T X P` from `CondIndepFun` (`Y ⟂ᵢ[X, hX; P] T`) and from deterministic
   functional dependence $Y = f \circ X$.
2. **Symmetric mutual-information bounds**: $I_P(T; Y) \le I_P(X; T)$ and $I_P(T; Y) \le I_P(X; Y)$
   under either conditional-mutual-information vanishing `condMutualInfoRV Y T X P = 0` or
   `CondIndepFun`, together with the deterministic target specialization
   $I_P(T; f \circ X) \le I_P(X; f \circ X)$.

## Main declarations

* `InformationTheory.condMutualInfoRV_eq_zero_of_condIndepFun`,
  `InformationTheory.condMutualInfoRV_comp_eq_zero`,
  `InformationTheory.mutualInfoRV_le_left_of_condMutualInfoRV_eq_zero`,
  `InformationTheory.mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero`,
  `InformationTheory.mutualInfoRV_le_left_of_condIndepFun`,
  `InformationTheory.mutualInfoRV_le_right_of_condIndepFun`,
  `InformationTheory.mutualInfoRV_comp_left_le_self`.

## References

* Borja Rodríguez-Gálvez, Ragnar Thobaben, Mikael Skoglund, *The Convex Information Bottleneck
  Lagrangian*, arXiv:1911.11000 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Measure-theoretic Markov-chain data processing inequality -/

section MarkovDataProcessing

variable {α β γ Ω : Type*}

/-- If $Y$ and $T$ are conditionally independent given $X$ under a probability measure $P$, then
their conditional mutual information $I_P(Y; T \mid X)$ vanishes. -/
theorem condMutualInfoRV_eq_zero_of_condIndepFun
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : Measurable X)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} (hY : Measurable Y)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : Measurable T)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y T P) :
    condMutualInfoRV Y T X P = 0 := by
  have hlaw := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hT hX).1 hmarkov
  let ρ := P.map fun ω ↦ (X ω, (Y ω, T ω))
  have hmρ : Measurable fun ω ↦ (X ω, (Y ω, T ω)) := hX.prodMk (hY.prodMk hT)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hmρ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcomp : ρ = ρ.fst ⊗ₘ (condDistrib Y X P ×ₖ condDistrib T X P) := by
    change P.map (fun ω ↦ (X ω, (Y ω, T ω))) =
      (P.map fun ω ↦ (X ω, (Y ω, T ω))).fst ⊗ₘ (condDistrib Y X P ×ₖ condDistrib T X P)
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable (hY.prodMk hT).aemeasurable,
      Measure.compProd_eq_comp_prod]
    exact hlaw
  have hae := eq_condKernel_of_measure_eq_compProd (condDistrib Y X P ×ₖ condDistrib T X P) hcomp
  rw [condMutualInfoRV_def]
  refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
  rw [← hx, Kernel.prod_apply, mutualInfo_prod]

/-- Conditioning on $X$ kills the conditional mutual information $I_P(f \circ X; T \mid X)$ for
any measurable function $f$. -/
theorem condMutualInfoRV_comp_eq_zero
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : AEMeasurable X P)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {f : α → β} (hf : Measurable f)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : AEMeasurable T P) :
    condMutualInfoRV (f ∘ X) T X P = 0 := by
  let ρ := P.map fun ω ↦ (X ω, (f (X ω), T ω))
  have hmρ : AEMeasurable (fun ω ↦ (X ω, (f (X ω), T ω))) P :=
    hX.prodMk ((hf.comp_aemeasurable hX).prodMk hT)
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmρ MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let E : Set (α × (β × γ)) := {q | q.2.1 ≠ f q.1}
  have hE_meas : MeasurableSet E :=
    (measurableSet_eq_fun measurable_snd.fst (hf.comp measurable_fst)).compl
  have hE_null : ρ E = 0 := by
    rw [Measure.map_apply_of_aemeasurable hmρ hE_meas]
    have hpre : (fun ω ↦ (X ω, (f (X ω), T ω))) ⁻¹' E = ∅ := by
      ext ω; simp [E]
    rw [hpre, measure_empty]
  have hdisj := ρ.disintegrate ρ.condKernel
  have hint_zero : ∫⁻ x, ρ.condKernel x {p : β × γ | p.1 ≠ f x} ∂ρ.fst = 0 := by
    have hcomp := congrArg (fun m : Measure (α × (β × γ)) ↦ m E) hdisj
    rw [Measure.compProd_apply hE_meas, hE_null] at hcomp
    have hcongr : (∫⁻ x, ρ.condKernel x (Prod.mk x ⁻¹' E) ∂ρ.fst) =
        ∫⁻ x, ρ.condKernel x {p : β × γ | p.1 ≠ f x} ∂ρ.fst :=
      lintegral_congr fun x ↦ congrArg (ρ.condKernel x) rfl
    exact hcongr.symm.trans hcomp
  have hae_null : ∀ᵐ x ∂ρ.fst, ρ.condKernel x {p : β × γ | p.1 ≠ f x} = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hE_meas)).1 hint_zero
  rw [condMutualInfoRV_def]
  change ∫⁻ x, mutualInfo (ρ.condKernel x) ∂ρ.fst = 0
  refine (lintegral_congr_ae (hae_null.mono fun x hx ↦ ?_)).trans lintegral_zero
  have hprod : ρ.condKernel x = (Measure.dirac (f x)).prod (ρ.condKernel x).snd := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    by_cases hfx : f x ∈ A
    · have hdiff : (ρ.condKernel x) (univ ×ˢ B) = (ρ.condKernel x) (A ×ˢ B) := by
        refine le_antisymm ?_ (measure_mono (Set.prod_mono (subset_univ A) Subset.rfl))
        have hu : univ ×ˢ B ⊆ (A ×ˢ B) ∪ {p : β × γ | p.1 ≠ f x} := by
          rintro ⟨y, t⟩ ⟨_, ht⟩
          by_cases hyA : y ∈ A
          · exact Or.inl ⟨hyA, ht⟩
          · exact Or.inr fun (hy : y = f x) ↦ hyA (hy.symm ▸ hfx)
        calc (ρ.condKernel x) (univ ×ˢ B)
            ≤ (ρ.condKernel x) ((A ×ˢ B) ∪ {p : β × γ | p.1 ≠ f x}) := measure_mono hu
          _ ≤ (ρ.condKernel x) (A ×ˢ B) + (ρ.condKernel x) {p : β × γ | p.1 ≠ f x} :=
              measure_union_le _ _
          _ = (ρ.condKernel x) (A ×ˢ B) := by rw [hx, add_zero]
      rw [← hdiff, Measure.snd_apply hB, Measure.dirac_apply' _ hA, indicator_of_mem hfx,
        Pi.one_apply, one_mul]
      congr 1; ext ⟨y, t⟩; simp
    · have hsub : A ×ˢ B ⊆ {p : β × γ | p.1 ≠ f x} := by
        rintro ⟨y, t⟩ ⟨hy, _⟩ (hfy : y = f x)
        exact hfx (hfy ▸ hy)
      have hzero : (ρ.condKernel x) (A ×ˢ B) = 0 := measure_mono_null hsub hx
      rw [hzero, Measure.dirac_apply' _ hA, indicator_of_notMem hfx, zero_mul]
  rw [hprod, mutualInfo_prod]

/-- **Data processing inequality (encoder side)**: if $I_P(Y; T \mid X) = 0$ (i.e.,
$Y \leftrightarrow X \leftrightarrow T$ forms a Markov chain), then $I_P(T; Y) \le I_P(X; T)$. -/
theorem mutualInfoRV_le_left_of_condMutualInfoRV_eq_zero
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : AEMeasurable X P)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} (hY : AEMeasurable Y P)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : AEMeasurable T P)
    (hmarkov : condMutualInfoRV Y T X P = 0) :
    mutualInfoRV T Y P ≤ mutualInfoRV X T P := by
  have hcomm : condMutualInfoRV T Y X P = 0 := by
    rw [condMutualInfoRV_comm hT hY hX, hmarkov]
  have hchain := mutualInfoRV_prod_right_eq_add hT hY hX
  rw [hcomm, add_zero] at hchain
  have hcomp : mutualInfoRV (id ∘ T) (Prod.fst ∘ fun ω ↦ (Y ω, X ω)) P ≤
      mutualInfoRV T (fun ω ↦ (Y ω, X ω)) P :=
    mutualInfoRV_comp_le hT (hY.prodMk hX) measurable_id measurable_fst
  have hid : (id ∘ T : Ω → γ) = T := rfl
  have hfst : (Prod.fst ∘ fun ω ↦ (Y ω, X ω)) = Y := rfl
  rw [hid, hfst, hchain, mutualInfoRV_comm hT hX] at hcomp
  exact hcomp

/-- **Data processing inequality (target side)**: if $I_P(Y; T \mid X) = 0$ (i.e.,
$Y \leftrightarrow X \leftrightarrow T$ forms a Markov chain), then $I_P(T; Y) \le I_P(X; Y)$. -/
theorem mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : AEMeasurable X P)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} (hY : AEMeasurable Y P)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : AEMeasurable T P)
    (hmarkov : condMutualInfoRV Y T X P = 0) :
    mutualInfoRV T Y P ≤ mutualInfoRV X Y P := by
  have hchain := mutualInfoRV_prod_right_eq_add hY hT hX
  rw [hmarkov, add_zero] at hchain
  have hcomp : mutualInfoRV (id ∘ Y) (Prod.fst ∘ fun ω ↦ (T ω, X ω)) P ≤
      mutualInfoRV Y (fun ω ↦ (T ω, X ω)) P :=
    mutualInfoRV_comp_le hY (hT.prodMk hX) measurable_id measurable_fst
  have hid : (id ∘ Y : Ω → β) = Y := rfl
  have hfst : (Prod.fst ∘ fun ω ↦ (T ω, X ω)) = T := rfl
  rw [hid, hfst, hchain, mutualInfoRV_comm hY hT, mutualInfoRV_comm hY hX] at hcomp
  exact hcomp

/-- **Data processing inequality (encoder side, `CondIndepFun` form)**: if
$Y \perp\!\!\!\perp_P T \mid X$, then $I_P(T; Y) \le I_P(X; T)$. -/
theorem mutualInfoRV_le_left_of_condIndepFun
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : Measurable X)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} (hY : Measurable Y)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : Measurable T)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y T P) :
    mutualInfoRV T Y P ≤ mutualInfoRV X T P :=
  mutualInfoRV_le_left_of_condMutualInfoRV_eq_zero hX.aemeasurable hY.aemeasurable hT.aemeasurable
    (condMutualInfoRV_eq_zero_of_condIndepFun hX hY hT hmarkov)

/-- **Data processing inequality (target side, `CondIndepFun` form)**: if
$Y \perp\!\!\!\perp_P T \mid X$, then $I_P(T; Y) \le I_P(X; Y)$. -/
theorem mutualInfoRV_le_right_of_condIndepFun
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : Measurable X)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω → β} (hY : Measurable Y)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : Measurable T)
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y T P) :
    mutualInfoRV T Y P ≤ mutualInfoRV X Y P :=
  mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hX.aemeasurable hY.aemeasurable hT.aemeasurable
    (condMutualInfoRV_eq_zero_of_condIndepFun hX hY hT hmarkov)

/-- **Deterministic target data processing inequality**: when $Y = f \circ X$ is a measurable
function of $X$, any random variable $T$ satisfies $I_P(T; f \circ X) \le I_P(X; f \circ X)$. -/
theorem mutualInfoRV_comp_left_le_self
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace α] {X : Ω → α} (hX : AEMeasurable X P)
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {f : α → β} (hf : Measurable f)
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] {T : Ω → γ} (hT : AEMeasurable T P) :
    mutualInfoRV T (f ∘ X) P ≤ mutualInfoRV X (f ∘ X) P :=
  mutualInfoRV_le_right_of_condMutualInfoRV_eq_zero hX (hf.comp_aemeasurable hX) hT
    (condMutualInfoRV_comp_eq_zero hX hf hT)

end MarkovDataProcessing

end InformationTheory
