module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Disintegration.Unique
import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import PaperLib.InformationTheory.KullbackLeibler.SelfMutualInfo

/-!
# BROJA Partial Information Decomposition and Monotonicity

BROJA partial information decomposition (PID) on standard Borel spaces and finite alphabets in nats
(`ℝ≥0∞` and `ℝ`): measure-level conditional mutual information (`condMutualInfoMeasure`, factored
onto canonical `condMutualInfoRV`), marginal couplings (`brojaCouplings`), unique/redundant/
synergistic information (`brojaUniqueInfo`, `brojaRedundantInfoReal`, `brojaSynergisticInfoReal`,
and `*RV*` variants), nonnegativity, symmetry, the four-way PID decomposition, local-processing
and side-information monotonicities, measurable equivalence invariance, and concrete `Bool`
witnesses.

## References

* N. Bertschinger, J. Rauh, E. Olbrich, J. Jost, and N. Ay, "Quantifying unique information,"
  *Entropy* 16(4):2161--2183, 2014.
* P. K. Banerjee, J. Rauh, and G. Montúfar, "Computing the unique information,"
  *Proc. IEEE Int. Symp. Information Theory (ISIT)*, pp. 41--45, 2018.
* Barproda Halder, Faisal Hamman, Pasan Dissanayake, Qiuyi Zhang, Ilia Sucholutsky, et al.,
  *Towards Formalizing Spuriousness of Biased Datasets Using Partial Information Decomposition*,
  arXiv:2407.00482 (2024) (source licensed under CC BY 4.0).

## Main declarations

* `InformationTheory.condMutualInfoMeasure`, `InformationTheory.brojaCouplings`,
  `InformationTheory.mutualInfo_eq_add_condMutualInfoMeasure`,
  `InformationTheory.toReal_condMutualInfoMeasure_eq_condMutualInfoRVReal`.
* `InformationTheory.brojaUniqueInfo`, `InformationTheory.brojaUniqueInfoReal`,
  `InformationTheory.brojaUniqueInfoRV`, `InformationTheory.brojaUniqueInfoRVReal`,
  `InformationTheory.brojaRedundantInfoReal`, `InformationTheory.brojaRedundantInfoRVReal`,
  `InformationTheory.brojaSynergisticInfoReal`, `InformationTheory.brojaSynergisticInfoRVReal`.
* `InformationTheory.brojaUniqueInfo_le_condMutualInfoMeasure`,
  `InformationTheory.brojaUniqueInfo_le_mutualInfo_fst`,
  `InformationTheory.add_brojaUniqueInfo_eq_swap`,
  `InformationTheory.brojaRedundantInfoReal_swap`,
  `InformationTheory.brojaSynergisticInfoReal_swap`,
  `InformationTheory.four_way_broja_pid_decomposition`,
  `InformationTheory.four_way_broja_pid_decomposition_rv`.
* `InformationTheory.brojaUniqueInfoRV_comp_mid_le`,
  `InformationTheory.brojaUniqueInfoRV_prod_right_le`,
  `InformationTheory.brojaUniqueInfoRV_comp_equiv_left`,
  `InformationTheory.brojaUniqueInfoRV_comp_equiv_mid`,
  `InformationTheory.brojaUniqueInfoRV_comp_equiv_right`.
* `InformationTheory.exists_bool_brojaUniqueInfoReal_pos`,
  `InformationTheory.exists_bool_brojaRedundantInfoReal_pos`,
  `InformationTheory.exists_bool_brojaSynergisticInfoReal_pos`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Private Helpers -/

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance

private lemma map_compProd_fst_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    {f : X → Z} (hf : Measurable f) : (μ ⊗ₘ κ).map (fun q : X × Y ↦ f q.1) = μ.map f := by
  ext s hs
  have hcomp : Measurable fun q : X × Y ↦ f q.1 := hf.comp measurable_fst
  rw [Measure.map_apply hcomp hs, Measure.map_apply hf hs, Measure.compProd_apply (hcomp hs)]
  refine (lintegral_congr fun x ↦ ?_).trans (lintegral_indicator_one (hf hs))
  by_cases hx : f x ∈ s
  · rw [show Prod.mk x ⁻¹' ((fun q : X × Y ↦ f q.1) ⁻¹' s) = Set.univ by ext; simp [hx]]
    simp [hx]
  · rw [show Prod.mk x ⁻¹' ((fun q : X × Y ↦ f q.1) ⁻¹' s) = ∅ by ext; simp [hx]]
    simp [hx]

private lemma lintegral_mutualInfo_condKernel_congr {Z X V : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {ρ₁ ρ₂ : Measure (Z × X × V)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    (∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst) =
      ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h; rfl

/-- Shared Markov-extension conditional-independence lemma: for `Q` on `Z × X` and a Markov kernel
`κ : Kernel Z W`, the coordinates `X` and `W` are conditionally independent given `Z` under
`(Q ⊗ₘ κ.comap Prod.fst)`. -/
private lemma condMutualInfoRV_compProd_comap_fst_eq_zero {Z X W : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (Q : Measure (Z × X)) [IsProbabilityMeasure Q] (κ : Kernel Z W) [IsMarkovKernel κ] :
    condMutualInfoRV (fun q : (Z × X) × W ↦ q.1.2) (fun q ↦ q.2) (fun q ↦ q.1.1)
      (Q ⊗ₘ Kernel.comap κ Prod.fst measurable_fst) = 0 := by
  let μ := Q ⊗ₘ Kernel.comap κ Prod.fst measurable_fst
  let ρ := μ.map fun q : (Z × X) × W ↦ (q.1.1, (q.1.2, q.2))
  have : IsProbabilityMeasure ρ := isProb_map (by fun_prop)
  have hfst : ρ.fst = Q.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact map_compProd_fst_comp Q _ measurable_fst
  let η : Kernel Z (X × W) := Kernel.prod Q.condKernel κ
  have hdis : ρ = ρ.fst ⊗ₘ η := by
    rw [hfst]; ext s hs
    have hψ : Measurable fun q : (Z × X) × W ↦ (q.1.1, (q.1.2, q.2)) := by fun_prop
    rw [Measure.map_apply hψ hs, Measure.compProd_apply hs, Measure.compProd_apply (hψ hs)]
    conv_lhs => rw [← Q.disintegrate Q.condKernel]
    rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hψ hs))]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left hs)]
    exact lintegral_congr fun x ↦ by rw [Kernel.comap_apply]; rfl
  have hae := eq_condKernel_of_measure_eq_compProd η hdis
  rw [condMutualInfoRV_def]
  exact (lintegral_congr_ae (hae.mono fun z hz ↦ by
    rw [← hz, Kernel.prod_apply, mutualInfo_prod])).trans lintegral_zero

/-! ### Section 1: Measure-Level Conditional Mutual Information and BROJA Couplings -/

section MeasureCMI

variable {Y A B : Type*}
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B]

/-- Measure-level conditional mutual information $I_\mu(Y; A \mid B) \in [0, \infty]$ of a finite
measure $\mu$ on $Y \times A \times B$, defined as the canonical `condMutualInfoRV` on the
coordinate projections. -/
def condMutualInfoMeasure (μ : Measure (Y × A × B)) [IsFiniteMeasure μ] : ℝ≥0∞ :=
  condMutualInfoRV (fun p : Y × A × B ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ

/-- Definitional unfolding of `condMutualInfoMeasure`. -/
theorem condMutualInfoMeasure_def (μ : Measure (Y × A × B)) [IsFiniteMeasure μ] :
    condMutualInfoMeasure μ =
      let ρ := μ.map fun p ↦ (p.2.2, (p.1, p.2.1))
      ∫⁻ b, mutualInfo (ρ.condKernel b) ∂ρ.fst := by rfl

/-- Measure-level `condMutualInfoMeasure` agrees with `condMutualInfoRV` on coordinate
projections. -/
theorem condMutualInfoMeasure_eq_condMutualInfoRV (μ : Measure (Y × A × B)) [IsFiniteMeasure μ] :
    condMutualInfoMeasure μ =
      condMutualInfoRV (fun p : Y × A × B ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ := by rfl

private lemma condMutualInfoMeasure_congr {μ₁ μ₂ : Measure (Y × A × B)}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) :
    condMutualInfoMeasure μ₁ = condMutualInfoMeasure μ₂ := by subst h; rfl

/-- Pushforward invariance identifying `condMutualInfoMeasure` of the joint law with
`condMutualInfoRV`. -/
theorem condMutualInfoMeasure_map_eq_condMutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {Y' : Ω → Y} {A' : Ω → A} {B' : Ω → B} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y' P) (hA : AEMeasurable A' P) (hB : AEMeasurable B' P) :
    condMutualInfoMeasure (P.map fun ω ↦ (Y' ω, A' ω, B' ω)) = condMutualInfoRV Y' A' B' P := by
  have hmap :
      (P.map fun ω ↦ (Y' ω, A' ω, B' ω)).map (fun p : Y × A × B ↦ (p.2.2, (p.1, p.2.1))) =
        P.map fun ω ↦ (B' ω, (Y' ω, A' ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl
  rw [condMutualInfoMeasure_def, condMutualInfoRV_def, lintegral_mutualInfo_condKernel_congr hmap]

/-- Measure-level mutual information chain rule:
$I_\mu(Y; (A, B)) = I_\mu(Y; B) + I_\mu(Y; A \mid B)$. -/
theorem mutualInfo_eq_add_condMutualInfoMeasure (μ : Measure (Y × A × B)) [IsProbabilityMeasure μ] :
    mutualInfo μ = mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) + condMutualInfoMeasure μ := by
  have h := mutualInfoRV_prod_right_eq_add (P := μ)
    (X := fun p : Y × A × B ↦ p.1) (Y := fun p ↦ p.2.1) (Z := fun p ↦ p.2.2)
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
  rw [mutualInfoRV_def, mutualInfoRV_def, ← condMutualInfoMeasure_eq_condMutualInfoRV] at h
  rwa [show (μ.map fun p : Y × A × B ↦ (p.1, p.2.1, p.2.2)) = μ from Measure.map_id] at h

omit [StandardBorelSpace A] [Nonempty A] in
/-- Swapped measure-level mutual information chain rule:
$I_\mu(Y; (A, B)) = I_\mu(Y; A) + I_\mu(Y; B \mid A)$. -/
theorem mutualInfo_eq_add_condMutualInfoMeasure_swap [StandardBorelSpace B] [Nonempty B]
    (μ : Measure (Y × A × B)) [IsProbabilityMeasure μ] :
    mutualInfo μ = mutualInfo (μ.map fun p ↦ (p.1, p.2.1)) +
      condMutualInfoMeasure (μ.map fun p ↦ (p.1, p.2.2, p.2.1)) := by
  let σ : Y × A × B → Y × B × A := fun p ↦ (p.1, p.2.2, p.2.1)
  have hσ : Measurable σ := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have : IsProbabilityMeasure (μ.map σ) := isProb_map hσ.aemeasurable
  have hswap : mutualInfo (μ.map σ) = mutualInfo μ := le_antisymm
    (mutualInfo_map_prodMap_le μ measurable_id measurable_swap) <| by
      have hid : μ = (μ.map σ).map (Prod.map id Prod.swap) := by
        rw [Measure.map_map (by fun_prop) hσ]; exact Measure.map_id.symm
      conv_lhs => rw [hid]
      exact mutualInfo_map_prodMap_le (μ.map σ) measurable_id measurable_swap
  have hproj : (μ.map σ).map (fun q : Y × B × A ↦ (q.1, q.2.2)) =
      μ.map fun p : Y × A × B ↦ (p.1, p.2.1) := by rw [Measure.map_map (by fun_prop) hσ]; rfl
  rw [← hswap, mutualInfo_eq_add_condMutualInfoMeasure (μ.map σ), hproj]

end MeasureCMI

section FiniteBridge

/-- On finite singleton spaces, `condMutualInfoMeasure μ` is finite for every probability measure
$\mu$. -/
theorem condMutualInfoMeasure_ne_top_of_fintype {Y A B : Type*}
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure (Y × A × B)) [IsProbabilityMeasure μ] : condMutualInfoMeasure μ ≠ ∞ := by
  have hfin : mutualInfo μ ≠ ∞ := mutualInfo_ne_top_of_fintype μ
  rw [mutualInfo_eq_add_condMutualInfoMeasure μ, ENNReal.add_ne_top] at hfin; exact hfin.2

/-- Real-valued finite-alphabet bridge equating `(condMutualInfoMeasure μ).toReal` with
`condMutualInfoRVReal`. -/
theorem toReal_condMutualInfoMeasure_eq_condMutualInfoRVReal {Y A B : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure (Y × A × B)) [IsProbabilityMeasure μ] :
    (condMutualInfoMeasure μ).toReal =
      condMutualInfoRVReal (fun p : Y × A × B ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ :=
  toReal_condMutualInfoRV_eq_condMutualInfoRVReal measurable_fst.aemeasurable
    measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable

/-- Extended-real finite-alphabet bridge expressing `condMutualInfoMeasure μ` via
`condMutualInfoRVReal`. -/
theorem condMutualInfoMeasure_eq_ofReal_condMutualInfoRVReal {Y A B : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure (Y × A × B)) [IsProbabilityMeasure μ] :
    condMutualInfoMeasure μ = ENNReal.ofReal
      (condMutualInfoRVReal (fun p : Y × A × B ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ) :=
  condMutualInfoRV_eq_ofReal_condMutualInfoRVReal measurable_fst.aemeasurable
    measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable

end FiniteBridge

section Couplings

variable {Y A B : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]

/-- The **BROJA coupling set** $\Delta_P$ of probability measures $Q$ on $Y \times A \times B$
preserving the $(Y, A)$ and $(Y, B)$ marginals of $P$. -/
def brojaCouplings (P : Measure (Y × A × B)) : Set (Measure (Y × A × B)) :=
  {Q | IsProbabilityMeasure Q ∧
    Q.map (fun p ↦ (p.1, p.2.1)) = P.map (fun p ↦ (p.1, p.2.1)) ∧
    Q.map (fun p ↦ (p.1, p.2.2)) = P.map (fun p ↦ (p.1, p.2.2))}

/-- Definitional unfolding of `brojaCouplings`. -/
theorem brojaCouplings_def (P : Measure (Y × A × B)) :
    brojaCouplings P =
      {Q | IsProbabilityMeasure Q ∧
        Q.map (fun p ↦ (p.1, p.2.1)) = P.map (fun p ↦ (p.1, p.2.1)) ∧
        Q.map (fun p ↦ (p.1, p.2.2)) = P.map (fun p ↦ (p.1, p.2.2))} := by rfl

@[simp, grind =]
theorem mem_brojaCouplings_iff {P Q : Measure (Y × A × B)} :
    Q ∈ brojaCouplings P ↔
      IsProbabilityMeasure Q ∧
      Q.map (fun p ↦ (p.1, p.2.1)) = P.map (fun p ↦ (p.1, p.2.1)) ∧
      Q.map (fun p ↦ (p.1, p.2.2)) = P.map (fun p ↦ (p.1, p.2.2)) := by rfl

/-- Every probability measure belongs to its own BROJA coupling set. -/
theorem self_mem_brojaCouplings (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    P ∈ brojaCouplings P := ⟨inferInstance, rfl, rfl⟩

/-- The BROJA coupling set of a probability measure is nonempty. -/
theorem brojaCouplings_nonempty (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    (brojaCouplings P).Nonempty := ⟨P, self_mem_brojaCouplings P⟩

/-- Swapping the two sources $(A, B) \mapsto (B, A)$ preserves membership in `brojaCouplings`. -/
theorem map_swap_mem_brojaCouplings_iff {P Q : Measure (Y × A × B)} :
    Q.map (fun p ↦ (p.1, p.2.2, p.2.1)) ∈ brojaCouplings (P.map fun p ↦ (p.1, p.2.2, p.2.1)) ↔
      Q ∈ brojaCouplings P := by
  let σ : Y × A × B → Y × B × A := fun p ↦ (p.1, p.2.2, p.2.1)
  let τ : Y × B × A → Y × A × B := fun q ↦ (q.1, q.2.2, q.2.1)
  have hσ : Measurable σ := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have hτ : Measurable τ := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have h1 : ∀ R : Measure (Y × A × B),
      (R.map σ).map (fun q ↦ (q.1, q.2.1)) = R.map (fun p ↦ (p.1, p.2.2)) := fun R ↦ by
    rw [Measure.map_map (by fun_prop) hσ]; rfl
  have h2 : ∀ R : Measure (Y × A × B),
      (R.map σ).map (fun q ↦ (q.1, q.2.2)) = R.map (fun p ↦ (p.1, p.2.1)) := fun R ↦ by
    rw [Measure.map_map (by fun_prop) hσ]; rfl
  simp only [mem_brojaCouplings_iff]
  refine ⟨fun ⟨hprob, hB, hA⟩ ↦ ?_, fun ⟨hprob, hA, hB⟩ ↦ ?_⟩
  · rw [h1 Q, h1 P] at hB; rw [h2 Q, h2 P] at hA
    have : IsProbabilityMeasure (Q.map σ) := hprob
    have hinv : Q = (Q.map σ).map τ := by rw [Measure.map_map hτ hσ]; exact Measure.map_id.symm
    exact ⟨hinv ▸ isProb_map hτ.aemeasurable, hA, hB⟩
  · have : IsProbabilityMeasure Q := hprob
    exact ⟨isProb_map hσ.aemeasurable, by rw [h1 Q, h1 P, hB], by rw [h2 Q, h2 P, hA]⟩

/-- For any coupling $Q \in \Delta_P$, $I_P(Y; B) + I_Q(Y; A \mid B) = I_Q(Y; (A, B))$. -/
theorem mutualInfo_add_eq_of_mem_brojaCouplings [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace A] [Nonempty A] {P Q : Measure (Y × A × B)} [IsProbabilityMeasure Q]
    (hQ : Q ∈ brojaCouplings P) :
    mutualInfo (P.map fun p ↦ (p.1, p.2.2)) + condMutualInfoMeasure Q = mutualInfo Q := by
  rw [← hQ.2.2]; exact (mutualInfo_eq_add_condMutualInfoMeasure Q).symm

/-- Swapped coupling identity: for $Q \in \Delta_P$,
$I_P(Y; A) + I_Q(Y; B \mid A) = I_Q(Y; (A, B))$. -/
theorem mutualInfo_add_swap_eq_of_mem_brojaCouplings [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] {P Q : Measure (Y × A × B)} [IsProbabilityMeasure Q]
    (hQ : Q ∈ brojaCouplings P) :
    mutualInfo (P.map fun p ↦ (p.1, p.2.1)) +
      condMutualInfoMeasure (Q.map fun p ↦ (p.1, p.2.2, p.2.1)) = mutualInfo Q := by
  rw [← hQ.2.1]; exact (mutualInfo_eq_add_condMutualInfoMeasure_swap Q).symm

end Couplings

/-! ### Section 2: BROJA Partial Information Decomposition Definitions -/

section PIDDefs

variable {Y A B Ω α β γ : Type*}
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ]

/-- **BROJA unique information** $\mathrm{UI}_P(Y : A \setminus B) \coloneqq
\inf_{Q \in \Delta_P} I_Q(Y; A \mid B) \in [0, \infty]$. -/
def brojaUniqueInfo (P : Measure (Y × A × B)) : ℝ≥0∞ :=
  ⨅ (Q : Measure (Y × A × B)) (hQ : Q ∈ brojaCouplings P),
    @condMutualInfoMeasure Y A B _ _ _ _ _ _ _ Q (by have := hQ.1; infer_instance)

/-- Definitional unfolding of `brojaUniqueInfo`. -/
theorem brojaUniqueInfo_def (P : Measure (Y × A × B)) :
    brojaUniqueInfo P = ⨅ (Q : Measure (Y × A × B)) (hQ : Q ∈ brojaCouplings P),
      @condMutualInfoMeasure Y A B _ _ _ _ _ _ _ Q (by have := hQ.1; infer_instance) := by rfl

/-- Real-valued BROJA unique information in nats. -/
def brojaUniqueInfoReal (P : Measure (Y × A × B)) : ℝ := (brojaUniqueInfo P).toReal

/-- Definitional unfolding of `brojaUniqueInfoReal`. -/
theorem brojaUniqueInfoReal_def (P : Measure (Y × A × B)) :
    brojaUniqueInfoReal P = (brojaUniqueInfo P).toReal := by rfl

/-- Random-variable BROJA unique information $\mathrm{UI}_P(Y : A \setminus B) \in [0, \infty]$. -/
def brojaUniqueInfoRV (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) : ℝ≥0∞ :=
  brojaUniqueInfo (P.map fun ω ↦ (Y ω, A ω, B ω))

/-- Definitional unfolding of `brojaUniqueInfoRV`. -/
theorem brojaUniqueInfoRV_def (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) :
    brojaUniqueInfoRV Y A B P = brojaUniqueInfo (P.map fun ω ↦ (Y ω, A ω, B ω)) := by rfl

/-- Real-valued random-variable BROJA unique information in nats. -/
def brojaUniqueInfoRVReal (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) : ℝ :=
  (brojaUniqueInfoRV Y A B P).toReal

/-- Definitional unfolding of `brojaUniqueInfoRVReal`. -/
theorem brojaUniqueInfoRVReal_def (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) :
    brojaUniqueInfoRVReal Y A B P = (brojaUniqueInfoRV Y A B P).toReal := by rfl

/-- **BROJA redundant information** in nats:
$\mathrm{SI}_P(Y : A; B) \coloneqq I_P(Y; A) - \mathrm{UI}_P(Y : A \setminus B)$. -/
def brojaRedundantInfoReal (P : Measure (Y × A × B)) : ℝ :=
  (mutualInfo (P.map fun p ↦ (p.1, p.2.1))).toReal - brojaUniqueInfoReal P

/-- Definitional unfolding of `brojaRedundantInfoReal`. -/
theorem brojaRedundantInfoReal_def (P : Measure (Y × A × B)) :
    brojaRedundantInfoReal P =
      (mutualInfo (P.map fun p ↦ (p.1, p.2.1))).toReal - brojaUniqueInfoReal P := by rfl

/-- Random-variable BROJA redundant information in nats. -/
def brojaRedundantInfoRVReal (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) : ℝ :=
  brojaRedundantInfoReal (P.map fun ω ↦ (Y ω, A ω, B ω))

/-- Definitional unfolding of `brojaRedundantInfoRVReal`. -/
theorem brojaRedundantInfoRVReal_def (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) :
    brojaRedundantInfoRVReal Y A B P =
      brojaRedundantInfoReal (P.map fun ω ↦ (Y ω, A ω, B ω)) := by rfl

/-- **BROJA synergistic information** in nats:
$\mathrm{CI}_P(Y : A; B) \coloneqq I_P(Y; A \mid B) - \mathrm{UI}_P(Y : A \setminus B)$. -/
def brojaSynergisticInfoReal (P : Measure (Y × A × B)) [IsFiniteMeasure P] : ℝ :=
  (condMutualInfoMeasure P).toReal - brojaUniqueInfoReal P

/-- Definitional unfolding of `brojaSynergisticInfoReal`. -/
theorem brojaSynergisticInfoReal_def (P : Measure (Y × A × B)) [IsFiniteMeasure P] :
    brojaSynergisticInfoReal P = (condMutualInfoMeasure P).toReal - brojaUniqueInfoReal P := by rfl

/-- Random-variable BROJA synergistic information in nats. -/
def brojaSynergisticInfoRVReal (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ :=
  @brojaSynergisticInfoReal α β γ _ _ _ _ _ _ _ (P.map fun ω ↦ (Y ω, A ω, B ω))
    (Measure.isFiniteMeasure_map _ _)

/-- Definitional unfolding of `brojaSynergisticInfoRVReal`. -/
theorem brojaSynergisticInfoRVReal_def (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    brojaSynergisticInfoRVReal Y A B P =
      @brojaSynergisticInfoReal α β γ _ _ _ _ _ _ _ (P.map fun ω ↦ (Y ω, A ω, B ω))
        (Measure.isFiniteMeasure_map _ _) := by rfl

/-- Real-valued unique information is nonnegative. -/
theorem brojaUniqueInfoReal_nonneg (P : Measure (Y × A × B)) : 0 ≤ brojaUniqueInfoReal P :=
  ENNReal.toReal_nonneg

/-- Random-variable unique information is nonnegative. -/
theorem brojaUniqueInfoRVReal_nonneg (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (P : Measure Ω) :
    0 ≤ brojaUniqueInfoRVReal Y A B P := ENNReal.toReal_nonneg

/-- Sum of unique and redundant information equals pairwise mutual information $I_P(Y; A)$. -/
theorem brojaUniqueInfoReal_add_brojaRedundantInfoReal (P : Measure (Y × A × B)) :
    brojaUniqueInfoReal P + brojaRedundantInfoReal P =
      (mutualInfo (P.map fun p ↦ (p.1, p.2.1))).toReal := by rw [brojaRedundantInfoReal_def]; ring

/-- Sum of unique and synergistic information equals $I_P(Y; A \mid B)$. -/
theorem brojaUniqueInfoReal_add_brojaSynergisticInfoReal (P : Measure (Y × A × B))
    [IsFiniteMeasure P] :
    brojaUniqueInfoReal P + brojaSynergisticInfoReal P = (condMutualInfoMeasure P).toReal := by
  rw [brojaSynergisticInfoReal_def]; ring

/-- Unique information is bounded above by conditional mutual information:
$\mathrm{UI}_P(Y : A \setminus B) \le I_P(Y; A \mid B)$. -/
theorem brojaUniqueInfo_le_condMutualInfoMeasure (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] :
    brojaUniqueInfo P ≤ condMutualInfoMeasure P := iInf₂_le P (self_mem_brojaCouplings P)

/-- For any coupling $Q \in \Delta_P$, $\mathrm{UI}_P(Y : A \setminus B) \le I_Q(Y; A \mid B)$. -/
theorem brojaUniqueInfo_le_of_mem_brojaCouplings {P Q : Measure (Y × A × B)}
    [IsProbabilityMeasure Q] (hQ : Q ∈ brojaCouplings P) :
    brojaUniqueInfo P ≤ condMutualInfoMeasure Q :=
  iInf₂_le Q hQ

/-- Synergistic information is nonnegative whenever $I_P(Y; A \mid B) < \infty$. -/
theorem brojaSynergisticInfoReal_nonneg (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : condMutualInfoMeasure P ≠ ∞) : 0 ≤ brojaSynergisticInfoReal P := by
  rw [brojaSynergisticInfoReal_def, sub_nonneg, brojaUniqueInfoReal_def]
  exact ENNReal.toReal_mono hfin (brojaUniqueInfo_le_condMutualInfoMeasure P)

end PIDDefs

/-! ### Section 3: Nonnegativity, Symmetry, and Four-Way Decomposition -/

section Decomposition

variable {Y A B Ω α β γ : Type*}
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]

/-- Unique information is bounded above by $I_P(Y; A)$ via the conditionally independent coupling
$Q_{\mathrm{ci}} = P_Y \otimes (P_{A|Y} \times P_{B|Y})$. -/
theorem brojaUniqueInfo_le_mutualInfo_fst (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    brojaUniqueInfo P ≤ mutualInfo (P.map fun p ↦ (p.1, p.2.1)) := by
  let PYA := P.map fun p : Y × A × B ↦ (p.1, p.2.1)
  let PYB := P.map fun p : Y × A × B ↦ (p.1, p.2.2)
  have : IsProbabilityMeasure PYA := isProb_map (by fun_prop)
  have : IsProbabilityMeasure PYB := isProb_map (by fun_prop)
  have hfstA : PYA.fst = P.fst := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
  have hfstB : PYB.fst = P.fst := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
  let κ : Kernel Y (A × B) := Kernel.prod PYA.condKernel PYB.condKernel
  let Q : Measure (Y × A × B) := P.fst ⊗ₘ κ
  have hQA : Q.map (fun p ↦ (p.1, p.2.1)) = PYA := by
    have h1 : Q.map (fun p ↦ (p.1, p.2.1)) = P.fst ⊗ₘ PYA.condKernel := by
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
        Measure.compProd_apply ((by fun_prop : Measurable fun p : Y × A × B ↦ (p.1, p.2.1)) hs)]
      refine lintegral_congr fun y ↦ ?_
      change κ y {q : A × B | (y, q.1) ∈ s} = _
      rw [show {q : A × B | (y, q.1) ∈ s} = (Prod.mk y ⁻¹' s) ×ˢ Set.univ by ext ⟨a, b⟩; simp,
        Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
    rw [h1, ← hfstA, PYA.disintegrate PYA.condKernel]
  have hQB : Q.map (fun p ↦ (p.1, p.2.2)) = PYB := by
    have h1 : Q.map (fun p ↦ (p.1, p.2.2)) = P.fst ⊗ₘ PYB.condKernel := by
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
        Measure.compProd_apply ((by fun_prop : Measurable fun p : Y × A × B ↦ (p.1, p.2.2)) hs)]
      refine lintegral_congr fun y ↦ ?_
      change κ y {q : A × B | (y, q.2) ∈ s} = _
      rw [show {q : A × B | (y, q.2) ∈ s} = Set.univ ×ˢ (Prod.mk y ⁻¹' s) by ext ⟨a, b⟩; simp,
        Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
    rw [h1, ← hfstB, PYB.disintegrate PYB.condKernel]
  have hci : condMutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ p.2.2) (fun p ↦ p.1) Q = 0 := by
    have hid : (Q.map fun ω : Y × A × B ↦ (ω.1, ω.2.1, ω.2.2)) = Q := Measure.map_id
    have hae : ∀ᵐ y ∂Q.fst, κ y = Q.condKernel y :=
      eq_condKernel_of_measure_eq_compProd κ (by rw [Measure.fst_compProd])
    rw [condMutualInfoRV_def]
    refine (lintegral_mutualInfo_condKernel_congr hid).trans ?_
    exact (lintegral_congr_ae (hae.mono fun y hy ↦ by
      rw [← hy, Kernel.prod_apply, mutualInfo_prod])).trans lintegral_zero
  have hch1 := mutualInfoRV_prod_right_eq_add (P := Q)
    (X := fun p : Y × A × B ↦ p.2.1) (Y := fun p ↦ p.2.2) (Z := fun p ↦ p.1)
    measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable measurable_fst.aemeasurable
  have hch2 := mutualInfoRV_prod_right_eq_add (P := Q)
    (X := fun p : Y × A × B ↦ p.2.1) (Y := fun p ↦ p.1) (Z := fun p ↦ p.2.2)
    measurable_snd.fst.aemeasurable measurable_fst.aemeasurable measurable_snd.snd.aemeasurable
  have hswap : mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ (p.2.2, p.1)) Q =
      mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ (p.1, p.2.2)) Q := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    have : IsProbabilityMeasure (Q.map fun p : Y × A × B ↦ (p.2.1, p.1, p.2.2)) :=
      isProb_map (by fun_prop)
    have : IsProbabilityMeasure (Q.map fun p : Y × A × B ↦ (p.2.1, p.2.2, p.1)) :=
      isProb_map (by fun_prop)
    refine le_antisymm ?_ ?_
    · rw [show (Q.map fun p : Y × A × B ↦ (p.2.1, p.2.2, p.1)) =
        (Q.map fun p : Y × A × B ↦ (p.2.1, p.1, p.2.2)).map (Prod.map id Prod.swap) by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap
    · rw [show (Q.map fun p : Y × A × B ↦ (p.2.1, p.1, p.2.2)) =
        (Q.map fun p : Y × A × B ↦ (p.2.1, p.2.2, p.1)).map (Prod.map id Prod.swap) by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap
  have hAY : mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ p.1) Q = mutualInfo PYA := by
    rw [mutualInfoRV_comm measurable_snd.fst.aemeasurable measurable_fst.aemeasurable,
      mutualInfoRV_def, hQA]
  have hQcmi : condMutualInfoMeasure Q =
      condMutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ p.1) (fun p ↦ p.2.2) Q := by
    rw [condMutualInfoMeasure_eq_condMutualInfoRV, condMutualInfoRV_comm measurable_fst.aemeasurable
      measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable]
  calc brojaUniqueInfo P ≤ condMutualInfoMeasure Q :=
        brojaUniqueInfo_le_of_mem_brojaCouplings ⟨inferInstance, hQA, hQB⟩
    _ ≤ mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ p.2.2) Q +
        condMutualInfoMeasure Q := le_add_self
    _ = mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ (p.1, p.2.2)) Q := by rw [hQcmi, ← hch2]
    _ = mutualInfoRV (fun p : Y × A × B ↦ p.2.1) (fun p ↦ (p.2.2, p.1)) Q := hswap.symm
    _ = mutualInfo PYA := by rw [hch1, hci, add_zero, hAY]

/-- Redundant information is nonnegative whenever $I_P(Y; A) < \infty$. -/
theorem brojaRedundantInfoReal_nonneg (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfo (P.map fun p ↦ (p.1, p.2.1)) ≠ ∞) : 0 ≤ brojaRedundantInfoReal P := by
  rw [brojaRedundantInfoReal_def, sub_nonneg, brojaUniqueInfoReal_def]
  exact ENNReal.toReal_mono hfin (brojaUniqueInfo_le_mutualInfo_fst P)

/-- Extended-real symmetry law:
$I_P(Y; B) + \mathrm{UI}_P(Y : A \setminus B) = I_P(Y; A) + \mathrm{UI}_P(Y : B \setminus A)$. -/
theorem add_brojaUniqueInfo_eq_swap (P : Measure (Y × A × B)) :
    mutualInfo (P.map fun p ↦ (p.1, p.2.2)) + brojaUniqueInfo P =
      mutualInfo (P.map fun p ↦ (p.1, p.2.1)) +
        brojaUniqueInfo (P.map fun p ↦ (p.1, p.2.2, p.2.1)) := by
  let σ : Y × A × B → Y × B × A := fun p ↦ (p.1, p.2.2, p.2.1)
  let τ : Y × B × A → Y × A × B := fun q ↦ (q.1, q.2.2, q.2.1)
  have hσ : Measurable σ := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have hτ : Measurable τ := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have hL : mutualInfo (P.map fun p ↦ (p.1, p.2.2)) + brojaUniqueInfo P =
      ⨅ (Q : Measure (Y × A × B)) (_ : Q ∈ brojaCouplings P), mutualInfo Q := by
    rw [brojaUniqueInfo_def, ENNReal.add_iInf₂]
    refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
    have : IsProbabilityMeasure Q := hQ.1
    exact mutualInfo_add_eq_of_mem_brojaCouplings hQ
  have hR : mutualInfo (P.map fun p ↦ (p.1, p.2.1)) + brojaUniqueInfo (P.map σ) =
      ⨅ (Q : Measure (Y × A × B)) (_ : Q ∈ brojaCouplings P), mutualInfo Q := by
    rw [brojaUniqueInfo_def, ENNReal.add_iInf₂]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun Q hQ ↦ ?_
      have : IsProbabilityMeasure Q := hQ.1
      exact (iInf₂_le (Q.map σ) (map_swap_mem_brojaCouplings_iff.mpr hQ)).trans_eq
        (mutualInfo_add_swap_eq_of_mem_brojaCouplings hQ)
    · refine le_iInf₂ fun R hR ↦ ?_
      have : IsProbabilityMeasure R := hR.1
      have hback : (R.map τ).map σ = R := by rw [Measure.map_map hσ hτ]; exact Measure.map_id
      have hRτ : R.map τ ∈ brojaCouplings P :=
        map_swap_mem_brojaCouplings_iff.mp (hback.symm ▸ hR)
      have : IsProbabilityMeasure (R.map τ) := hRτ.1
      refine (iInf₂_le (R.map τ) hRτ).trans_eq ?_
      have hsw := mutualInfo_add_swap_eq_of_mem_brojaCouplings hRτ
      exact hsw.symm.trans (by rw [condMutualInfoMeasure_congr hback])
  rw [hL, hR]

/-- Finiteness propagation: if $I_P(Y; (A, B)) < \infty$, then both pairwise and both conditional
mutual informations are finite. -/
theorem mutualInfo_marginals_and_condMutualInfoMeasure_ne_top {P : Measure (Y × A × B)}
    [IsProbabilityMeasure P] (hfin : mutualInfo P ≠ ∞) :
    mutualInfo (P.map fun p ↦ (p.1, p.2.1)) ≠ ∞ ∧
      mutualInfo (P.map fun p ↦ (p.1, p.2.2)) ≠ ∞ ∧
      condMutualInfoMeasure P ≠ ∞ ∧
      condMutualInfoMeasure (P.map fun p ↦ (p.1, p.2.2, p.2.1)) ≠ ∞ := by
  have h1 := hfin; rw [mutualInfo_eq_add_condMutualInfoMeasure P, ENNReal.add_ne_top] at h1
  have h2 := hfin; rw [mutualInfo_eq_add_condMutualInfoMeasure_swap P, ENNReal.add_ne_top] at h2
  exact ⟨h2.1, h1.1, h1.2, h2.2⟩

private lemma pid_toReal_identities (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfo P ≠ ∞) :
    (mutualInfo (P.map fun p ↦ (p.1, p.2.2))).toReal + (condMutualInfoMeasure P).toReal =
        (mutualInfo P).toReal ∧
      (mutualInfo (P.map fun p ↦ (p.1, p.2.1))).toReal +
          (condMutualInfoMeasure (P.map fun p ↦ (p.1, p.2.2, p.2.1))).toReal =
        (mutualInfo P).toReal ∧
      (mutualInfo (P.map fun p ↦ (p.1, p.2.2))).toReal + brojaUniqueInfoReal P =
        (mutualInfo (P.map fun p ↦ (p.1, p.2.1))).toReal +
          brojaUniqueInfoReal (P.map fun p ↦ (p.1, p.2.2, p.2.1)) := by
  have ⟨hA, hB, hC1, hC2⟩ := mutualInfo_marginals_and_condMutualInfoMeasure_ne_top hfin
  have hU1 : brojaUniqueInfo P ≠ ∞ := ne_top_of_le_ne_top hA (brojaUniqueInfo_le_mutualInfo_fst P)
  have : IsProbabilityMeasure (P.map fun p : Y × A × B ↦ (p.1, p.2.2, p.2.1)) :=
    isProb_map (by fun_prop)
  have hproj : (P.map fun p : Y × A × B ↦ (p.1, p.2.2, p.2.1)).map (fun q ↦ (q.1, q.2.1)) =
      P.map fun p ↦ (p.1, p.2.2) := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hU2 : brojaUniqueInfo (P.map fun p ↦ (p.1, p.2.2, p.2.1)) ≠ ∞ :=
    ne_top_of_le_ne_top (hproj ▸ hB) (brojaUniqueInfo_le_mutualInfo_fst _)
  exact ⟨by rw [← ENNReal.toReal_add hB hC1, ← mutualInfo_eq_add_condMutualInfoMeasure P],
    by rw [← ENNReal.toReal_add hA hC2, ← mutualInfo_eq_add_condMutualInfoMeasure_swap P],
    by rw [brojaUniqueInfoReal_def, brojaUniqueInfoReal_def, ← ENNReal.toReal_add hB hU1,
      ← ENNReal.toReal_add hA hU2, add_brojaUniqueInfo_eq_swap P]⟩

/-- Symmetry of redundant information in the two sources $A$ and $B$. -/
theorem brojaRedundantInfoReal_swap (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfo P ≠ ∞) :
    brojaRedundantInfoReal (P.map fun p ↦ (p.1, p.2.2, p.2.1)) = brojaRedundantInfoReal P := by
  have ⟨_, _, hs⟩ := pid_toReal_identities P hfin
  have hproj : (P.map fun p : Y × A × B ↦ (p.1, p.2.2, p.2.1)).map (fun q ↦ (q.1, q.2.1)) =
      P.map fun p ↦ (p.1, p.2.2) := by rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [brojaRedundantInfoReal_def, brojaRedundantInfoReal_def, hproj]; linarith

/-- Symmetry of synergistic information in the two sources $A$ and $B$. -/
theorem brojaSynergisticInfoReal_swap (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfo P ≠ ∞) :
    brojaSynergisticInfoReal (P.map fun p ↦ (p.1, p.2.2, p.2.1)) = brojaSynergisticInfoReal P := by
  have ⟨hc1, hc2, hs⟩ := pid_toReal_identities P hfin
  rw [brojaSynergisticInfoReal_def, brojaSynergisticInfoReal_def]; linarith

/-- **Four-way BROJA PID decomposition**: whenever $I_P(Y; (A, B)) < \infty$,
$\mathrm{UI}(Y : B \setminus A) + \mathrm{UI}(Y : A \setminus B) + \mathrm{SI}(Y : A; B) +
\mathrm{CI}(Y : A; B) = I_P(Y; (A, B))$. -/
theorem four_way_broja_pid_decomposition (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfo P ≠ ∞) :
    brojaUniqueInfoReal (P.map fun p ↦ (p.1, p.2.2, p.2.1)) +
      brojaUniqueInfoReal P + brojaRedundantInfoReal P + brojaSynergisticInfoReal P =
      (mutualInfo P).toReal := by
  have ⟨hc1, _, hs⟩ := pid_toReal_identities P hfin
  rw [brojaRedundantInfoReal_def, brojaSynergisticInfoReal_def]; linarith

/-- Random-variable redundant information is nonnegative whenever $I_P(Y; A) < \infty$. -/
theorem brojaRedundantInfoRVReal_nonneg {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hfin : mutualInfoRV Y A P ≠ ∞) :
    0 ≤ brojaRedundantInfoRVReal Y A B P := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  have hproj : (P.map fun ω ↦ (Y ω, A ω, B ω)).map (fun p : α × β × γ ↦ (p.1, p.2.1)) =
      P.map fun ω ↦ (Y ω, A ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl
  exact brojaRedundantInfoReal_nonneg _ (by rwa [hproj, ← mutualInfoRV_def])

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Random-variable synergistic information is nonnegative whenever $I_P(Y; A \mid B) < \infty$. -/
theorem brojaSynergisticInfoRVReal_nonneg {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hfin : condMutualInfoRV Y A B P ≠ ∞) :
    0 ≤ brojaSynergisticInfoRVReal Y A B P := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  exact brojaSynergisticInfoReal_nonneg _
    (by rwa [condMutualInfoMeasure_map_eq_condMutualInfoRV hY hA hB])

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
  [StandardBorelSpace γ] [Nonempty γ] in
private lemma map_prod_swap_snd {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    P.map (fun ω ↦ (Y ω, B ω, A ω)) =
      (P.map fun ω ↦ (Y ω, A ω, B ω)).map (fun p : α × β × γ ↦ (p.1, p.2.2, p.2.1)) := by
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl

/-- Symmetry of random-variable redundant information in $(A, B)$. -/
theorem brojaRedundantInfoRVReal_comm {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hfin : mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P ≠ ∞) :
    brojaRedundantInfoRVReal Y B A P = brojaRedundantInfoRVReal Y A B P := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  rw [brojaRedundantInfoRVReal_def, brojaRedundantInfoRVReal_def, map_prod_swap_snd hY hA hB]
  exact brojaRedundantInfoReal_swap _ (by rwa [← mutualInfoRV_def])

/-- Symmetry of random-variable synergistic information in $(A, B)$. -/
theorem brojaSynergisticInfoRVReal_comm {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hfin : mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P ≠ ∞) :
    brojaSynergisticInfoRVReal Y B A P = brojaSynergisticInfoRVReal Y A B P := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  have hswap := map_prod_swap_snd hY hA hB
  rw [brojaSynergisticInfoRVReal_def, brojaSynergisticInfoRVReal_def]
  convert brojaSynergisticInfoReal_swap (P.map fun ω ↦ (Y ω, A ω, B ω))
    (by rwa [← mutualInfoRV_def])

/-- **Four-way BROJA PID decomposition for random variables**. -/
theorem four_way_broja_pid_decomposition_rv {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hfin : mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P ≠ ∞) :
    brojaUniqueInfoRVReal Y B A P + brojaUniqueInfoRVReal Y A B P +
      brojaRedundantInfoRVReal Y A B P + brojaSynergisticInfoRVReal Y A B P =
      (mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P).toReal := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  rw [brojaUniqueInfoRVReal_def, brojaUniqueInfoRV_def, ← brojaUniqueInfoReal_def,
    map_prod_swap_snd hY hA hB, brojaUniqueInfoRVReal_def, brojaUniqueInfoRV_def,
    ← brojaUniqueInfoReal_def, brojaRedundantInfoRVReal_def, brojaSynergisticInfoRVReal_def,
    mutualInfoRV_def]
  exact four_way_broja_pid_decomposition _ (by rwa [← mutualInfoRV_def])

/-- Hypothesis-free finite-target four-way PID decomposition. -/
theorem four_way_broja_pid_decomposition_rv_of_fintype_left [Finite α] [MeasurableSingletonClass α]
    {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    brojaUniqueInfoRVReal Y B A P + brojaUniqueInfoRVReal Y A B P +
      brojaRedundantInfoRVReal Y A B P + brojaSynergisticInfoRVReal Y A B P =
      (mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P).toReal := by
  cases nonempty_fintype α
  have hfin : mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P ≠ ∞ := by
    have hle := condMutualInfoRV_le_ofReal_shannonEntropyRVReal (Z := fun _ : Ω ↦ ()) hY
      (hA.prodMk hB) measurable_const.aemeasurable
    have hchain := mutualInfoRV_prod_right_eq_add hY (hA.prodMk hB)
      (Z := fun _ : Ω ↦ ()) measurable_const.aemeasurable
    have h0 : mutualInfoRV Y (fun _ : Ω ↦ ()) P = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hY measurable_const.aemeasurable).2
        (indepFun_const_right Y ())
    have hle' : mutualInfoRV Y (fun ω ↦ (A ω, B ω)) P ≤
        mutualInfoRV Y (fun ω ↦ ((A ω, B ω), ())) P := by
      rw [mutualInfoRV_def, mutualInfoRV_def]
      have hmap : (P.map fun ω ↦ (Y ω, A ω, B ω)) =
          (P.map fun ω ↦ (Y ω, (A ω, B ω), ())).map (Prod.map id Prod.fst) := by
        rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          (hY.prodMk ((hA.prodMk hB).prodMk measurable_const.aemeasurable))]; rfl
      have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, (A ω, B ω), ())) :=
        isProb_map (hY.prodMk ((hA.prodMk hB).prodMk measurable_const.aemeasurable))
      rw [hmap]; exact mutualInfo_map_prodMap_le _ measurable_id measurable_fst
    rw [hchain, h0, zero_add] at hle'
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle'.trans hle)
  exact four_way_broja_pid_decomposition_rv hY hA hB hfin

/-- If $A$ is independent of $Y$ under $P$, then $\mathrm{UI}_P(Y : A \setminus B) = 0$. -/
theorem brojaUniqueInfoRV_eq_zero_of_indepFun {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] Y) : brojaUniqueInfoRV Y A B P = 0 := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, B ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hB))
  have hproj : (P.map fun ω ↦ (Y ω, A ω, B ω)).map (fun p : α × β × γ ↦ (p.1, p.2.1)) =
      P.map fun ω ↦ (Y ω, A ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl
  have h0 : mutualInfo (P.map fun ω ↦ (Y ω, A ω)) = 0 := by
    rw [← mutualInfoRV_def]; exact (mutualInfoRV_eq_zero_iff_indepFun hY hA).2 hind.symm
  rw [brojaUniqueInfoRV_def, ← nonpos_iff_eq_zero]
  exact (brojaUniqueInfo_le_mutualInfo_fst _).trans (by rw [hproj, h0])

/-- Duplicate source has zero unique information: $\mathrm{UI}_P(Y : A \setminus A) = 0$. -/
theorem brojaUniqueInfoRV_self_right {Y : Ω → α} {A : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P) :
    brojaUniqueInfoRV Y A A P = 0 := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (Y ω, A ω, A ω)) :=
    isProb_map (hY.prodMk (hA.prodMk hA))
  have hle := brojaUniqueInfo_le_condMutualInfoMeasure (P.map fun ω ↦ (Y ω, A ω, A ω))
  rw [condMutualInfoMeasure_map_eq_condMutualInfoRV hY hA hA] at hle
  have h0 : condMutualInfoRV Y A A P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun_of_comp (A := Y) (B := A) (N := fun _ : Ω ↦ ())
      hY hA measurable_const.aemeasurable (g := Prod.fst) measurable_fst (indepFun_const_left () _)
  rw [brojaUniqueInfoRV_def, ← nonpos_iff_eq_zero]; exact hle.trans (le_of_eq h0)

end Decomposition

/-! ### Section 4: Monotonicity and Equivalence Invariance -/

section Monotonicity

variable {Ω α β β' γ δ α' γ' : Type*}
  [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace β'] [StandardBorelSpace β'] [Nonempty β']
  [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
  [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace γ'] [StandardBorelSpace γ'] [Nonempty γ']

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- **Local data processing on the evaluated source**: for measurable $f : \beta' \to \beta$,
$\mathrm{UI}_P(Y : f(A') \setminus B) \le \mathrm{UI}_P(Y : A' \setminus B)$. -/
theorem brojaUniqueInfoRV_comp_mid_le {Y : Ω → α} {A' : Ω → β'} {B : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA' : AEMeasurable A' P) (hB : AEMeasurable B P)
    {f : β' → β} (hf : Measurable f) :
    brojaUniqueInfoRV Y (fun ω ↦ f (A' ω)) B P ≤ brojaUniqueInfoRV Y A' B P := by
  let ψ : α × β' × γ → α × β × γ := fun p ↦ (p.1, f p.2.1, p.2.2)
  have hψ : Measurable ψ :=
    measurable_fst.prodMk ((hf.comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hPmap : (P.map fun ω ↦ (Y ω, f (A' ω), B ω)) =
      (P.map fun ω ↦ (Y ω, A' ω, B ω)).map ψ := by
    rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hY.prodMk (hA'.prodMk hB))]; rfl
  rw [brojaUniqueInfoRV_def, brojaUniqueInfoRV_def, hPmap, brojaUniqueInfo_def, brojaUniqueInfo_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := hQ.1
  have hQψ : Q.map ψ ∈ brojaCouplings ((P.map fun ω ↦ (Y ω, A' ω, B ω)).map ψ) := by
    refine ⟨isProb_map hψ.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]
      have h1 : ∀ R : Measure (α × β' × γ),
          R.map ((fun p : α × β × γ ↦ (p.1, p.2.1)) ∘ ψ) =
            (R.map fun p ↦ (p.1, p.2.1)).map (Prod.map id f) := fun R ↦ by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [h1 Q, h1 _, hQ.2.1]
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]; exact hQ.2.2
  refine (iInf₂_le (Q.map ψ) hQψ).trans ?_
  have hcm := condMutualInfoMeasure_map_eq_condMutualInfoRV (P := Q)
    (Y' := fun p : α × β' × γ ↦ p.1) (A' := fun p ↦ f p.2.1) (B' := fun p ↦ p.2.2)
    measurable_fst.aemeasurable (by fun_prop) measurable_snd.snd.aemeasurable
  rw [condMutualInfoMeasure_congr (show Q.map ψ = Q.map fun p : α × β' × γ ↦ (p.1, f p.2.1, p.2.2)
    from rfl), hcm, condMutualInfoMeasure_eq_condMutualInfoRV]
  exact condMutualInfoRV_comp_right_le measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
    measurable_snd.snd.aemeasurable (g := fun p : β' × γ ↦ f p.1) (hf.comp measurable_fst)

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Real-valued local data processing on the evaluated source. -/
theorem brojaUniqueInfoRVReal_comp_mid_le {Y : Ω → α} {A' : Ω → β'} {B : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA' : AEMeasurable A' P) (hB : AEMeasurable B P)
    {f : β' → β} (hf : Measurable f) (hfin : brojaUniqueInfoRV Y A' B P ≠ ∞) :
    brojaUniqueInfoRVReal Y (fun ω ↦ f (A' ω)) B P ≤ brojaUniqueInfoRVReal Y A' B P :=
  ENNReal.toReal_mono hfin (brojaUniqueInfoRV_comp_mid_le hY hA' hB hf)

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- **Adversarial side-information monotonicity**:
$\mathrm{UI}_P(Y : A \setminus (B, W)) \le \mathrm{UI}_P(Y : A \setminus B)$. -/
theorem brojaUniqueInfoRV_prod_right_le {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {W : Ω → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hW : AEMeasurable W P) :
    brojaUniqueInfoRV Y A (fun ω ↦ (B ω, W ω)) P ≤ brojaUniqueInfoRV Y A B P := by
  let PYBW : Measure ((α × γ) × δ) := P.map fun ω ↦ ((Y ω, B ω), W ω)
  have : IsProbabilityMeasure PYBW := isProb_map ((hY.prodMk hB).prodMk hW)
  let φ : ((α × γ) × β) × δ → α × β × γ × δ := fun q ↦ (q.1.1.1, q.1.2, q.1.1.2, q.2)
  have hφ : Measurable φ :=
    measurable_fst.fst.fst.prodMk
      (measurable_fst.snd.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))
  rw [brojaUniqueInfoRV_def, brojaUniqueInfoRV_def, brojaUniqueInfo_def, brojaUniqueInfo_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := hQ.1
  let ρYB_A : Measure ((α × γ) × β) := Q.map fun p ↦ ((p.1, p.2.2), p.2.1)
  have : IsProbabilityMeasure ρYB_A := isProb_map (by fun_prop)
  let μ : Measure (((α × γ) × β) × δ) :=
    ρYB_A ⊗ₘ Kernel.comap PYBW.condKernel Prod.fst measurable_fst
  let Qext : Measure (α × β × γ × δ) := μ.map φ
  have : IsProbabilityMeasure Qext := isProb_map hφ.aemeasurable
  have hQ_eq_proj : Qext.map (fun p : α × β × γ × δ ↦ (p.1, p.2.1, p.2.2.1)) = Q := by
    rw [Measure.map_map (by fun_prop) hφ]
    change μ.map (fun q : ((α × γ) × β) × δ ↦ (q.1.1.1, q.1.2, q.1.1.2)) = Q
    rw [map_compProd_fst_comp ρYB_A _
      (f := fun r : (α × γ) × β ↦ (r.1.1, r.2, r.1.2)) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hQext_YA : Qext.map (fun p : α × β × γ × δ ↦ (p.1, p.2.1)) =
      (P.map fun ω ↦ (Y ω, A ω, B ω, W ω)).map (fun p ↦ (p.1, p.2.1)) := by
    have hproj1 : Qext.map (fun p : α × β × γ × δ ↦ (p.1, p.2.1)) =
        (Qext.map fun p : α × β × γ × δ ↦ (p.1, p.2.1, p.2.2.1)).map
          (fun p : α × β × γ ↦ (p.1, p.2.1)) := by
      rw [Measure.map_map (μ := Qext) (by fun_prop) (by fun_prop)]; rfl
    rw [hproj1, hQ_eq_proj, hQ.2.1,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk (hB.prodMk hW))),
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl
  have hQext_YBW : Qext.map (fun p : α × β × γ × δ ↦ (p.1, p.2.2)) =
      (P.map fun ω ↦ (Y ω, A ω, B ω, W ω)).map (fun p ↦ (p.1, p.2.2)) := by
    have hfst : ρYB_A.fst = PYBW.fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop),
        show (Q.map (Prod.fst ∘ fun p : α × β × γ ↦ ((p.1, p.2.2), p.2.1))) =
          Q.map (fun p ↦ (p.1, p.2.2)) from rfl, hQ.2.2, Measure.fst_map_prodMk₀ (hY.prodMk hB) hW,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk hB))]; rfl
    let e_ybw : (α × γ) × δ → α × γ × δ := fun q ↦ (q.1.1, q.1.2, q.2)
    have he : Measurable e_ybw :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    rw [show (P.map fun ω ↦ (Y ω, A ω, B ω, W ω)).map (fun p ↦ (p.1, p.2.2)) = PYBW.map e_ybw by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY.prodMk (hA.prodMk (hB.prodMk hW))),
        AEMeasurable.map_map_of_aemeasurable he.aemeasurable ((hY.prodMk hB).prodMk hW)]; rfl]
    conv_rhs => rw [← PYBW.disintegrate PYBW.condKernel]
    rw [Measure.map_map (by fun_prop) hφ]; ext s hs
    have hm : Measurable ((fun p : α × β × γ × δ ↦ (p.1, p.2.2)) ∘ φ) := by fun_prop
    rw [Measure.map_apply hm hs, Measure.map_apply he hs,
      Measure.compProd_apply (hm hs), Measure.compProd_apply (he hs), ← hfst, Measure.fst,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (he hs)) measurable_fst]
    exact lintegral_congr fun r ↦ by rw [Kernel.comap_apply]; rfl
  refine (iInf₂_le Qext ⟨inferInstance, hQext_YA, hQext_YBW⟩).trans ?_
  have hci : condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.2.2.2)
      (fun p ↦ (p.1, p.2.2.1)) Qext = 0 := by
    have h0 := condMutualInfoRV_compProd_comap_fst_eq_zero ρYB_A PYBW.condKernel
    rw [← condMutualInfoMeasure_map_eq_condMutualInfoRV (P := μ)
      (Y' := fun q : ((α × γ) × β) × δ ↦ q.1.2) (A' := fun q ↦ q.2) (B' := fun q ↦ q.1.1)
      (by fun_prop) (by fun_prop) (by fun_prop)] at h0
    rw [← condMutualInfoMeasure_map_eq_condMutualInfoRV (P := Qext)
      (Y' := fun p : α × β × γ × δ ↦ p.2.1) (A' := fun p ↦ p.2.2.2)
      (B' := fun p ↦ (p.1, p.2.2.1)) (by fun_prop) (by fun_prop) (by fun_prop)]
    have hmap : Qext.map (fun p : α × β × γ × δ ↦ (p.2.1, p.2.2.2, (p.1, p.2.2.1))) =
        μ.map fun q : ((α × γ) × β) × δ ↦ (q.1.2, q.2, q.1.1) := by
      rw [Measure.map_map (by fun_prop) hφ]; rfl
    exact (condMutualInfoMeasure_congr hmap).trans h0
  have hch1 := condMutualInfoRV_prod_right_eq_add (P := Qext)
    (X := fun p : α × β × γ × δ ↦ p.2.1) (Y := fun p ↦ p.1) (W := fun p ↦ p.2.2.2)
    (Z := fun p ↦ p.2.2.1) measurable_snd.fst.aemeasurable measurable_fst.aemeasurable
    measurable_snd.snd.snd.aemeasurable measurable_snd.snd.fst.aemeasurable
  have hch2 := condMutualInfoRV_prod_right_eq_add (P := Qext)
    (X := fun p : α × β × γ × δ ↦ p.2.1) (Y := fun p ↦ p.2.2.2) (W := fun p ↦ p.1)
    (Z := fun p ↦ p.2.2.1) measurable_snd.fst.aemeasurable measurable_snd.snd.snd.aemeasurable
    measurable_fst.aemeasurable measurable_snd.snd.fst.aemeasurable
  have hswap1 : condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1)
      (fun p ↦ (p.2.2.2, p.1)) (fun p ↦ p.2.2.1) Qext =
      condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1)
        (fun p ↦ (p.1, p.2.2.2)) (fun p ↦ p.2.2.1) Qext := le_antisymm
    (condMutualInfoRV_comp_right_le measurable_snd.fst.aemeasurable
      (measurable_fst.prodMk measurable_snd.snd.snd).aemeasurable
      measurable_snd.snd.fst.aemeasurable (g := fun r : (α × δ) × γ ↦ (r.1.2, r.1.1))
      (by fun_prop))
    (condMutualInfoRV_comp_right_le measurable_snd.fst.aemeasurable
      (measurable_snd.snd.snd.prodMk measurable_fst).aemeasurable
      measurable_snd.snd.fst.aemeasurable (g := fun r : (δ × α) × γ ↦ (r.1.2, r.1.1))
      (by fun_prop))
  have hQ_cmi : condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.1)
      (fun p ↦ p.2.2.1) Qext = condMutualInfoMeasure Q := by
    rw [condMutualInfoRV_comm measurable_snd.fst.aemeasurable measurable_fst.aemeasurable
      measurable_snd.snd.fst.aemeasurable, ← condMutualInfoMeasure_map_eq_condMutualInfoRV
      measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
      measurable_snd.snd.fst.aemeasurable]
    exact condMutualInfoMeasure_congr hQ_eq_proj
  have hQext_cmi : condMutualInfoMeasure Qext =
      condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.1)
        (fun p ↦ (p.2.2.2, p.2.2.1)) Qext := by
    rw [condMutualInfoMeasure_eq_condMutualInfoRV, condMutualInfoRV_comm measurable_fst.aemeasurable
      measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable]
    exact (condMutualInfoRV_comp_cond_equiv MeasurableEquiv.prodComm
      (U := fun p : α × β × γ × δ ↦ p.2.2) measurable_snd.fst.aemeasurable
      measurable_fst.aemeasurable measurable_snd.snd.aemeasurable).symm
  calc condMutualInfoMeasure Qext
      = condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.1)
          (fun p ↦ (p.2.2.2, p.2.2.1)) Qext := hQext_cmi
    _ ≤ condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.2.2.2) (fun p ↦ p.2.2.1) Qext +
        condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ p.1)
          (fun p ↦ (p.2.2.2, p.2.2.1)) Qext := le_add_self
    _ = condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ (p.2.2.2, p.1))
          (fun p ↦ p.2.2.1) Qext := hch2.symm
    _ = condMutualInfoRV (fun p : α × β × γ × δ ↦ p.2.1) (fun p ↦ (p.1, p.2.2.2))
          (fun p ↦ p.2.2.1) Qext := hswap1
    _ = condMutualInfoMeasure Q := by rw [hch1, hci, add_zero, hQ_cmi]

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Real-valued monotonicity under adversarial side information. -/
theorem brojaUniqueInfoRVReal_prod_right_le {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {W : Ω → δ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hW : AEMeasurable W P) (hfin : brojaUniqueInfoRV Y A B P ≠ ∞) :
    brojaUniqueInfoRVReal Y A (fun ω ↦ (B ω, W ω)) P ≤ brojaUniqueInfoRVReal Y A B P :=
  ENNReal.toReal_mono hfin (brojaUniqueInfoRV_prod_right_le hY hA hB hW)

omit [StandardBorelSpace γ] [Nonempty γ] in
private lemma brojaUniqueInfoRV_comp_left_le {Y : Ω → α} {A : Ω → β} {B : Ω → γ} {P : Measure Ω}
    (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) {f : α → α'} (hf : Measurable f) :
    brojaUniqueInfoRV (fun ω ↦ f (Y ω)) A B P ≤ brojaUniqueInfoRV Y A B P := by
  let ψ : α × β × γ → α' × β × γ := fun p ↦ (f p.1, p.2.1, p.2.2)
  have hψ : Measurable ψ :=
    (hf.comp measurable_fst).prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
  have hPmap : (P.map fun ω ↦ (f (Y ω), A ω, B ω)) =
      (P.map fun ω ↦ (Y ω, A ω, B ω)).map ψ := by
    rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hY.prodMk (hA.prodMk hB))]; rfl
  rw [brojaUniqueInfoRV_def, brojaUniqueInfoRV_def, hPmap, brojaUniqueInfo_def, brojaUniqueInfo_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := hQ.1
  have hQψ : Q.map ψ ∈ brojaCouplings ((P.map fun ω ↦ (Y ω, A ω, B ω)).map ψ) := by
    refine ⟨isProb_map hψ.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]
      have h1 : ∀ R : Measure (α × β × γ),
          R.map ((fun p : α' × β × γ ↦ (p.1, p.2.1)) ∘ ψ) =
            (R.map fun p ↦ (p.1, p.2.1)).map (Prod.map f id) := fun R ↦ by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [h1 Q, h1 _, hQ.2.1]
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]
      have h2 : ∀ R : Measure (α × β × γ),
          R.map ((fun p : α' × β × γ ↦ (p.1, p.2.2)) ∘ ψ) =
            (R.map fun p ↦ (p.1, p.2.2)).map (Prod.map f id) := fun R ↦ by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [h2 Q, h2 _, hQ.2.2]
  refine (iInf₂_le (Q.map ψ) hQψ).trans ?_
  have hcm := condMutualInfoMeasure_map_eq_condMutualInfoRV (P := Q)
    (Y' := fun p : α × β × γ ↦ f p.1) (A' := fun p ↦ p.2.1) (B' := fun p ↦ p.2.2)
    (by fun_prop) measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
  rw [condMutualInfoMeasure_congr (show Q.map ψ = Q.map fun p : α × β × γ ↦ (f p.1, p.2.1, p.2.2)
    from rfl), hcm, condMutualInfoMeasure_eq_condMutualInfoRV]
  exact condMutualInfoRV_comp_left_le measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
    measurable_snd.snd.aemeasurable (f := fun p : α × γ ↦ f p.1) (hf.comp measurable_fst)

omit [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace γ'] [Nonempty γ'] in
private lemma brojaUniqueInfoRV_comp_equiv_right_le (e : γ ≃ᵐ γ') {Y : Ω → α} {A : Ω → β}
    {B : Ω → γ} {P : Measure Ω} (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) : brojaUniqueInfoRV Y A (e ∘ B) P ≤ brojaUniqueInfoRV Y A B P := by
  let ψ : α × β × γ → α × β × γ' := fun p ↦ (p.1, p.2.1, e p.2.2)
  have hψ : Measurable ψ :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (e.measurable.comp measurable_snd.snd))
  have hPmap : (P.map fun ω ↦ (Y ω, A ω, (e ∘ B) ω)) =
      (P.map fun ω ↦ (Y ω, A ω, B ω)).map ψ := by
    rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hY.prodMk (hA.prodMk hB))]; rfl
  rw [brojaUniqueInfoRV_def, brojaUniqueInfoRV_def, hPmap, brojaUniqueInfo_def, brojaUniqueInfo_def]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : IsProbabilityMeasure Q := hQ.1
  have hQψ : Q.map ψ ∈ brojaCouplings ((P.map fun ω ↦ (Y ω, A ω, B ω)).map ψ) := by
    refine ⟨isProb_map hψ.aemeasurable, ?_, ?_⟩
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]; exact hQ.2.1
    · rw [Measure.map_map (by fun_prop) hψ, Measure.map_map (by fun_prop) hψ]
      have h2 : ∀ R : Measure (α × β × γ),
          R.map ((fun p : α × β × γ' ↦ (p.1, p.2.2)) ∘ ψ) =
            (R.map fun p ↦ (p.1, p.2.2)).map (Prod.map id e) := fun R ↦ by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
      rw [h2 Q, h2 _, hQ.2.2]
  refine (iInf₂_le (Q.map ψ) hQψ).trans_eq ?_
  have hcm := condMutualInfoMeasure_map_eq_condMutualInfoRV (P := Q)
    (Y' := fun p : α × β × γ ↦ p.1) (A' := fun p ↦ p.2.1) (B' := e ∘ fun p ↦ p.2.2)
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable
    (e.measurable.comp measurable_snd.snd).aemeasurable
  rw [condMutualInfoMeasure_congr
    (show Q.map ψ = Q.map fun p : α × β × γ ↦ (p.1, p.2.1, (e ∘ fun p ↦ p.2.2) p) from rfl), hcm,
    condMutualInfoMeasure_eq_condMutualInfoRV]
  exact condMutualInfoRV_comp_cond_equiv e measurable_fst.aemeasurable
    measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Unique information is invariant under measurable equivalences of the target $Y$. -/
theorem brojaUniqueInfoRV_comp_equiv_left (e : α ≃ᵐ α') {Y : Ω → α} {A : Ω → β} {B : Ω → γ}
    {P : Measure Ω} (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) : brojaUniqueInfoRV (e ∘ Y) A B P = brojaUniqueInfoRV Y A B P :=
  le_antisymm (brojaUniqueInfoRV_comp_left_le hY hA hB e.measurable) <| by
    have h :=
      brojaUniqueInfoRV_comp_left_le (e.measurable.comp_aemeasurable hY) hA hB e.symm.measurable
    rwa [show (fun ω ↦ e.symm ((e ∘ Y) ω)) = Y from funext fun ω ↦ e.symm_apply_apply (Y ω)] at h

omit [StandardBorelSpace γ] [Nonempty γ] in
/-- Unique information is invariant under measurable equivalences of the evaluated source $A$. -/
theorem brojaUniqueInfoRV_comp_equiv_mid (e : β ≃ᵐ β') {Y : Ω → α} {A : Ω → β} {B : Ω → γ}
    {P : Measure Ω} (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) : brojaUniqueInfoRV Y (e ∘ A) B P = brojaUniqueInfoRV Y A B P :=
  le_antisymm (brojaUniqueInfoRV_comp_mid_le hY hA hB e.measurable) <| by
    have h :=
      brojaUniqueInfoRV_comp_mid_le hY (e.measurable.comp_aemeasurable hA) hB e.symm.measurable
    rwa [show (fun ω ↦ e.symm ((e ∘ A) ω)) = A from funext fun ω ↦ e.symm_apply_apply (A ω)] at h

omit [StandardBorelSpace γ] [Nonempty γ] [StandardBorelSpace γ'] [Nonempty γ'] in
/-- Unique information is invariant under measurable equivalences of the reference source $B$. -/
theorem brojaUniqueInfoRV_comp_equiv_right (e : γ ≃ᵐ γ') {Y : Ω → α} {A : Ω → β} {B : Ω → γ}
    {P : Measure Ω} (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) : brojaUniqueInfoRV Y A (e ∘ B) P = brojaUniqueInfoRV Y A B P :=
  le_antisymm (brojaUniqueInfoRV_comp_equiv_right_le e hY hA hB) <| by
    have h := brojaUniqueInfoRV_comp_equiv_right_le e.symm hY hA (e.measurable.comp_aemeasurable hB)
    rwa [show e.symm ∘ e ∘ B = B from funext fun ω ↦ e.symm_apply_apply (B ω)] at h

end Monotonicity

/-! ### Section 5: Concrete `Bool` Witnesses -/

section BoolWitnesses

/-- Non-degenerate `Bool` witness with strictly positive unique information:
$Y = A \sim \mathrm{Unif}(\mathrm{Bool})$ and $B$ constant. -/
theorem exists_bool_brojaUniqueInfoReal_pos :
    ∃ P : Measure (Bool × Bool × Bool), IsProbabilityMeasure P ∧ 0 < brojaUniqueInfoReal P := by
  let P : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun y ↦ (y, y, false)
  have : IsProbabilityMeasure P := isProb_map (by fun_prop)
  refine ⟨P, inferInstance, ?_⟩
  have hQB : ∀ Q ∈ brojaCouplings P, Q.map (fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) =
      uniformBoolMeasure.prod (Measure.dirac false) := fun Q hQ ↦ by
    rw [hQ.2.2, Measure.map_map (by fun_prop) (by fun_prop)]
    ext s hs
    have hm : Measurable fun y : Bool ↦ (y, false) := measurable_id.prodMk measurable_const
    change (uniformBoolMeasure.map fun y : Bool ↦ (y, false)) s = _
    rw [Measure.map_apply hm hs, Measure.prod_apply hs, ← lintegral_indicator_one (hm hs)]
    refine lintegral_congr fun y ↦ ?_
    rw [Measure.dirac_apply' false (measurable_prodMk_left hs)]; rfl
  have hQA_mi : mutualInfo (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) =
      ENNReal.ofReal (Real.log 2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    change mutualInfo (uniformBoolMeasure.map fun y ↦ (y, y)) = _
    rw [← diagonalBoolMeasure_def]; exact mutualInfo_diagonalBoolMeasure
  have hU_eq : brojaUniqueInfo P = ENNReal.ofReal (Real.log 2) := le_antisymm
    ((brojaUniqueInfo_le_mutualInfo_fst P).trans_eq hQA_mi) <| by
      rw [brojaUniqueInfo_def]; refine le_iInf₂ fun Q hQ ↦ ?_
      have : IsProbabilityMeasure Q := hQ.1
      have hchain := mutualInfo_eq_add_condMutualInfoMeasure Q
      rw [hQB Q hQ, mutualInfo_prod, zero_add] at hchain
      rw [← hchain, ← hQA_mi, ← hQ.2.1]
      exact mutualInfo_map_prodMap_le Q measurable_id measurable_fst
  rw [brojaUniqueInfoReal_def, hU_eq, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  exact Real.log_pos one_lt_two

/-- Non-degenerate `Bool` witness with strictly positive redundant information:
$Y = A = B \sim \mathrm{Unif}(\mathrm{Bool})$. -/
theorem exists_bool_brojaRedundantInfoReal_pos :
    ∃ P : Measure (Bool × Bool × Bool), IsProbabilityMeasure P ∧ 0 < brojaRedundantInfoReal P := by
  let P : Measure (Bool × Bool × Bool) := uniformBoolMeasure.map fun y ↦ (y, y, y)
  have : IsProbabilityMeasure P := isProb_map (by fun_prop)
  refine ⟨P, inferInstance, ?_⟩
  have hU0 : brojaUniqueInfo P = 0 :=
    brojaUniqueInfoRV_self_right (P := uniformBoolMeasure) (Y := id) (A := id)
      measurable_id.aemeasurable measurable_id.aemeasurable
  have hQA : mutualInfo (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) =
      ENNReal.ofReal (Real.log 2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    change mutualInfo (uniformBoolMeasure.map fun y ↦ (y, y)) = _
    rw [← diagonalBoolMeasure_def]; exact mutualInfo_diagonalBoolMeasure
  rw [brojaRedundantInfoReal_def, hQA, brojaUniqueInfoReal_def, hU0, ENNReal.toReal_zero, sub_zero,
    ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]
  exact Real.log_pos one_lt_two

/-- Non-degenerate `Bool` witness with strictly positive synergistic information:
the XOR gate $Y = A \oplus B$ with independent uniform $A, B \sim \mathrm{Unif}(\mathrm{Bool})$. -/
theorem exists_bool_brojaSynergisticInfoReal_pos :
    ∃ (P : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure P),
      0 < brojaSynergisticInfoReal P := by
  let μ := uniformBoolMeasure.prod uniformBoolMeasure
  let P : Measure (Bool × Bool × Bool) := μ.map fun ab ↦ (xor ab.1 ab.2, ab.1, ab.2)
  have : IsProbabilityMeasure P := isProb_map (by fun_prop)
  refine ⟨P, inferInstance, ?_⟩
  have hYA_ind : (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.ext_iff_singleton]; intro ⟨y, a⟩
    change (μ.map fun ab : Bool × Bool ↦ (xor ab.1 ab.2, ab.1)) {(y, a)} =
      (uniformBoolMeasure.prod uniformBoolMeasure) {(y, a)}
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show (fun ab : Bool × Bool ↦ (xor ab.1 ab.2, ab.1)) ⁻¹' ({(y, a)} : Set (Bool × Bool)) =
        {(a, xor a y)} by
          ext ⟨a', b'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
          cases a' <;> cases b' <;> cases y <;> cases a <;> decide,
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod]
    simp only [uniformBoolMeasure_singleton]
  have hYB_ind : (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) = μ := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.ext_iff_singleton]; intro ⟨y, b⟩
    change (μ.map fun ab : Bool × Bool ↦ (xor ab.1 ab.2, ab.2)) {(y, b)} =
      (uniformBoolMeasure.prod uniformBoolMeasure) {(y, b)}
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      show (fun ab : Bool × Bool ↦ (xor ab.1 ab.2, ab.2)) ⁻¹' ({(y, b)} : Set (Bool × Bool)) =
        {(xor b y, b)} by
          ext ⟨a', b'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
          cases a' <;> cases b' <;> cases y <;> cases b <;> decide,
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod]
    simp only [uniformBoolMeasure_singleton]
  have hU0 : brojaUniqueInfo P = 0 := by
    rw [← nonpos_iff_eq_zero]
    exact (brojaUniqueInfo_le_mutualInfo_fst P).trans_eq (by rw [hYA_ind, mutualInfo_prod])
  have hY_unif : P.fst = uniformBoolMeasure := by
    have h1 : (P.map fun p : Bool × Bool × Bool ↦ (p.1, p.2.1)).fst = P.fst := by
      rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
    rw [← h1, hYA_ind, Measure.fst_prod]
  have hAB_unif : P.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  have hH_Y : shannonEntropyReal P.fst = Real.log 2 := by
    rw [hY_unif, shannonEntropyReal_def, Fintype.sum_bool]
    simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, Real.negMulLog, Real.log_inv]; ring
  have hH_AB : shannonEntropyReal P.snd = 2 * Real.log 2 := by
    have hμ : ∀ p : Bool × Bool, μ.real {p} = (4 : ℝ)⁻¹ := fun ⟨a, b⟩ ↦ by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
        uniformBoolMeasure_singleton, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [hAB_unif, shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [hμ, Fintype.sum_bool, Real.negMulLog]
    rw [show (4 : ℝ)⁻¹ = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
  have hH_P : shannonEntropyReal P = 2 * Real.log 2 := by
    let e : (Bool × Bool) → (Bool × Bool × Bool) := fun ab ↦ (xor ab.1 ab.2, ab.1, ab.2)
    have hsing : ∀ y a b : Bool,
        P.real {(y, a, b)} = if y = xor a b then (4 : ℝ)⁻¹ else 0 := fun y a b ↦ by
      rw [Measure.real, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      by_cases hy : y = xor a b
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim),
          show e ⁻¹' ({(y, a, b)} : Set (Bool × Bool × Bool)) = {(a, b)} by
            ext ⟨a', b'⟩; subst hy; simp only [Set.mem_preimage, Set.mem_singleton_iff,
              Prod.mk.injEq, e]
            exact ⟨fun h ↦ h.2, fun ⟨ha, hb⟩ ↦ ⟨by rw [ha, hb], ha, hb⟩⟩,
          ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
          show e ⁻¹' ({(y, a, b)} : Set (Bool × Bool × Bool)) = ∅ by
            ext ⟨a', b'⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false, not_and, e]
            intro h1 ha hb; exact hy (h1.symm.trans (by rw [ha, hb]))]
        simp
    rw [shannonEntropyReal_def, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hsing, Fintype.sum_bool]
    have h4 : (4 : ℝ)⁻¹ = (2 ^ 2 : ℝ)⁻¹ := by norm_num
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Real.negMulLog, h4, Real.log_inv, Real.log_pow]
    ring
  have hcmi_P : (condMutualInfoMeasure P).toReal = Real.log 2 := by
    have hchain := mutualInfo_eq_add_condMutualInfoMeasure P
    rw [hYB_ind, mutualInfo_prod, zero_add] at hchain
    rw [← hchain, toReal_mutualInfo_eq P, hH_Y, hH_AB, hH_P]; ring
  rw [brojaSynergisticInfoReal_def, hcmi_P, brojaUniqueInfoReal_def, hU0, ENNReal.toReal_zero,
    sub_zero]
  exact Real.log_pos one_lt_two

end BoolWitnesses

end InformationTheory
end
