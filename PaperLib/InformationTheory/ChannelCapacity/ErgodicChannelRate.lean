module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Ergodic.ProductErgodicity
public import PaperLib.InformationTheory.ChannelCapacity.InformationSpectrumExt
public import PaperLib.InformationTheory.RateDistortion.Defs
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Entropy Rate of Ergodic Processes and AEP for Stationary Memoryless Channels

Prefix probability mass functions `InformationTheory.processPrefixPMF`, Shannon entropy rate
`InformationTheory.pathLawEntropyRate`, stationary memoryless channel action on path-space
measures `InformationTheory.channelJointProcessMeasure`, preservation of shift ergodicity under
stationary discrete memoryless channels (`InformationTheory.ergodic_channelJointProcessMeasure`),
and the Shannon–McMillan–Breiman asymptotic equipartition property equating spectral inf-mutual
information rate with the limiting normalized mutual information rate
(`InformationTheory.tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo`).

## Main declarations

- `InformationTheory.processPrefixPMF`, `InformationTheory.processPrefixPMF_def`,
  `InformationTheory.processPrefixPMF_apply`, `InformationTheory.toReal_processPrefixPMF_apply`.
- `InformationTheory.coordZeroPartition`, `InformationTheory.pathLawEntropyRate`,
  `InformationTheory.tendsto_pmfShannonEntropyReal_processPrefixPMF_div`,
  `InformationTheory.ae_tendsto_neg_log_processPrefixPMF_div`.
- `InformationTheory.channelPathApply`, `InformationTheory.channelJointProcessMeasure`,
  `InformationTheory.isProbabilityMeasure_channelJointProcessMeasure`,
  `InformationTheory.measurePreserving_shift_channelJointProcessMeasure`,
  `InformationTheory.ergodic_channelJointProcessMeasure`,
  `InformationTheory.processPrefixPMF_channelJointProcessMeasure`.
- `InformationTheory.spectralInfMutualInfo_eq_entropyRate_sub_of_ergodic`,
  `InformationTheory.tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo`,
  `InformationTheory.tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo_of_dmc`.

## References

* Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, Baoming Bai, *An information spectrum approach
  to the capacity region of GIFC*, arXiv:1310.1536 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace InformationTheory

section PrefixAndEntropyRate

/-- The length-`n` prefix probability mass function of a path-space probability measure
`μ : Measure (ℕ → A)` on a countable measurable singleton alphabet `A`. -/
def processPrefixPMF {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (n : ℕ) : PMF (Fin n → A) :=
  (μ.map (prefixProj A n)).toPMF

/-- Definitional unfolding of `InformationTheory.processPrefixPMF`. -/
lemma processPrefixPMF_def {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (n : ℕ) :
    processPrefixPMF μ n = (μ.map (prefixProj A n)).toPMF := by rfl

/-- Pointwise evaluation of `processPrefixPMF μ n w`. -/
@[simp] theorem processPrefixPMF_apply {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (n : ℕ)
    (w : Fin n → A) :
    processPrefixPMF μ n w = μ (prefixProj A n ⁻¹' {w}) := by
  rw [processPrefixPMF_def, Measure.toPMF_apply,
    Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton w)]

/-- Real-valued cylinder probability `(processPrefixPMF μ n w).toReal`. -/
theorem toReal_processPrefixPMF_apply {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (n : ℕ)
    (w : Fin n → A) :
    (processPrefixPMF μ n w).toReal = μ.real (prefixProj A n ⁻¹' {w}) := by
  rw [processPrefixPMF_apply, Measure.real]

/-- The time-zero coordinate partition `Finpartition.ofFibers (fun ω : ℕ → A ↦ ω 0)` of
one-sided trajectory space `ℕ → A` over a finite alphabet `A`. -/
def coordZeroPartition (A : Type*) [Finite A] : Finpartition (Set.univ : Set (ℕ → A)) :=
  Finpartition.ofFibers (fun ω : ℕ → A ↦ ω 0)

/-- Definitional unfolding of `InformationTheory.coordZeroPartition`. -/
lemma coordZeroPartition_def (A : Type*) [Finite A] :
    coordZeroPartition A = Finpartition.ofFibers (fun ω : ℕ → A ↦ ω 0) := by rfl

private lemma measurableSet_of_mem_coordZeroPartition {A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {s : Set (ℕ → A)} (hs : s ∈ (coordZeroPartition A).parts) :
    MeasurableSet s := by
  rw [coordZeroPartition_def, Finpartition.mem_ofFibers_parts] at hs
  obtain ⟨ω, rfl⟩ := hs
  exact (measurable_pi_apply 0) (measurableSet_singleton (ω 0))

private lemma preimage_ofFibers_eq {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B
  simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts,
    Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf_eq {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (g₁ : X → κ₁) (g₂ : X → κ₂) :
    Finpartition.ofFibers g₁ ⊓ Finpartition.ofFibers g₂ =
      Finpartition.ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, Finpartition.mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hC
  exact ⟨x, by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; ext; simp [hx₁, hx₂]⟩

private lemma ofFibers_comp_inj {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {e : κ₁ → κ₂}
    (he : Function.Injective e) (g : X → κ₁) :
    Finpartition.ofFibers (e ∘ g) = Finpartition.ofFibers g := by
  ext s
  simp only [Finpartition.mem_ofFibers_parts, Function.comp_apply]
  refine exists_congr fun x ↦ ?_
  rw [show (e ∘ g) ⁻¹' {e (g x)} = g ⁻¹' {g x} by ext; simp [he.eq_iff]]

private lemma dynamicalRefinement_coordZeroPartition_shift {A : Type*} [Finite A] [Nonempty A]
    (n : ℕ) :
    (coordZeroPartition A).dynamicalRefinement (shift A) n =
      Finpartition.ofFibers (prefixProj A n) := by
  rw [coordZeroPartition_def]
  induction n with
  | zero =>
    have huniv : (Set.univ : Set (ℕ → A)) ≠ ⊥ :=
      Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ Classical.arbitrary A, Set.mem_univ _⟩
    ext B
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
      Finset.mem_singleton, Finpartition.mem_ofFibers_parts]
    have h0 (ω₁ ω₂ : ℕ → A) : prefixProj A 0 ω₁ = prefixProj A 0 ω₂ := funext fun i ↦ i.elim0
    exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ Classical.arbitrary A,
        Set.eq_univ_of_forall fun ω ↦ h0 ω (fun _ ↦ Classical.arbitrary A)⟩,
      fun ⟨ω₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun ω ↦ h0 ω ω₀)⟩
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, preimage_ofFibers_eq,
      @ofFibers_inf_eq (ℕ → A) A (Fin n → A) _ _ (fun ω ↦ ω 0) ((prefixProj A n) ∘ (shift A)),
      show prefixProj A (n + 1) =
        (Fin.consEquiv fun _ : Fin (n + 1) ↦ A) ∘ fun ω : ℕ → A ↦ (ω 0, prefixProj A n (shift A ω))
        from funext fun ω ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i]
    exact (ofFibers_comp_inj (Fin.consEquiv fun _ : Fin (n + 1) ↦ A).injective _).symm

private lemma sum_erase_empty_image_fin {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma partitionEntropy_ofFibers_eq {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts =
      (Finset.univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ := by
    ext B
    simp only [Finpartition.mem_ofFibers_parts, Finset.mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
    exact ⟨x, by simpa using hx ▸ rfl⟩
  rw [partitionEntropy_def, hparts]
  exact sum_erase_empty_image_fin Finset.univ (fun w : κ ↦ g ⁻¹' {w})
    (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g) _ (by simp)

private lemma partitionEntropy_dynamicalRefinement_coordZeroPartition {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (n : ℕ) :
    partitionEntropy μ ((coordZeroPartition A).dynamicalRefinement (shift A) n) =
      pmfShannonEntropyReal (processPrefixPMF μ n) := by
  have _ : Nonempty A := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact ⟨ω 0⟩
  rw [dynamicalRefinement_coordZeroPartition_shift, partitionEntropy_ofFibers_eq,
    pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [toReal_processPrefixPMF_apply]

/-- The Shannon entropy rate
$h(\mathbf{X}) = \lim_{n \to \infty} \frac{1}{n} H(X_0, \ldots, X_{n-1})$ (in nats per symbol)
of a path-space measure `μ : Measure (ℕ → A)` with respect to the one-sided shift `shift A` and the
time-zero coordinate partition `coordZeroPartition A`. -/
def pathLawEntropyRate {A : Type*} [Finite A] [MeasurableSpace A] (μ : Measure (ℕ → A)) : ℝ :=
  dynamicalPartitionEntropy (shift A) μ (coordZeroPartition A)

/-- Definitional unfolding of `InformationTheory.pathLawEntropyRate`. -/
lemma pathLawEntropyRate_def {A : Type*} [Finite A] [MeasurableSpace A] (μ : Measure (ℕ → A)) :
    pathLawEntropyRate μ = dynamicalPartitionEntropy (shift A) μ (coordZeroPartition A) := by rfl

/-- For a strictly stationary finite-alphabet path-space measure `μ`, the normalized prefix
Shannon entropy `H(X_0, ..., X_{n-1}) / n` converges to `pathLawEntropyRate μ`. -/
theorem tendsto_pmfShannonEntropyReal_processPrefixPMF_div {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (shift A) μ μ) :
    Tendsto (fun n : ℕ ↦ pmfShannonEntropyReal (processPrefixPMF μ n) / (n : ℝ))
      atTop (𝓝 (pathLawEntropyRate μ)) := by
  rw [pathLawEntropyRate_def]
  refine (hμ.tendsto_partitionEntropy_div
    (fun _ hs ↦ @measurableSet_of_mem_coordZeroPartition A _ _ _ _ hs)).congr fun n ↦ ?_
  rw [partitionEntropy_dynamicalRefinement_coordZeroPartition]

/-- **Shannon–McMillan–Breiman Theorem for Finite-Alphabet Ergodic Processes**: for an ergodic
shift-invariant probability measure `μ` on `ℕ → A`, the normalized negative log-probability
`-(1 / n) * Real.log (processPrefixPMF μ n (prefixProj A n ω)).toReal` converges `μ`-almost
everywhere to `pathLawEntropyRate μ`. -/
theorem ae_tendsto_neg_log_processPrefixPMF_div {A : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : Ergodic (shift A) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      -(1 / (n : ℝ)) * Real.log (processPrefixPMF μ n (prefixProj A n ω)).toReal)
      atTop (𝓝 (pathLawEntropyRate μ)) := by
  let _ := Fintype.ofFinite A
  have _ : Nonempty A := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact ⟨ω 0⟩
  rw [pathLawEntropyRate_def]
  filter_upwards [hμ.ae_tendsto_infoFun_dynamicalRefinement_div
    (fun _ hs ↦ @measurableSet_of_mem_coordZeroPartition A _ _ _ _ hs)] with ω hω
  refine hω.congr fun n ↦ ?_
  have hmem : prefixProj A n ⁻¹' {prefixProj A n ω} ∈
      ((coordZeroPartition A).dynamicalRefinement (shift A) n).parts := by
    rw [dynamicalRefinement_coordZeroPartition_shift, Finpartition.mem_ofFibers_parts]
    exact ⟨ω, rfl⟩
  rw [infoFun_apply_of_mem μ hmem (Set.mem_preimage.mpr rfl),
    ← toReal_processPrefixPMF_apply]
  ring

end PrefixAndEntropyRate

section StationaryDMCProcess

/-- Trajectory coupling map sending an input path `x : ℕ → A` and noise-function sequence
`f : ℕ → A → B` to the joint input-output path `t ↦ (x t, f t (x t))`. -/
def channelPathApply {A B : Type*} (p : (ℕ → A) × (ℕ → A → B)) (t : ℕ) : A × B :=
  (p.1 t, p.2 t (p.1 t))

/-- Definitional unfolding of `InformationTheory.channelPathApply`. -/
lemma channelPathApply_def {A B : Type*} (p : (ℕ → A) × (ℕ → A → B)) (t : ℕ) :
    channelPathApply p t = (p.1 t, p.2 t (p.1 t)) := by rfl

/-- Pointwise evaluation of `InformationTheory.channelPathApply`. -/
@[simp] theorem channelPathApply_apply {A B : Type*} (x : ℕ → A) (f : ℕ → A → B) (t : ℕ) :
    channelPathApply (x, f) t = (x t, f t (x t)) := by rfl

private lemma measurable_channelPathApply {A B : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] :
    Measurable (channelPathApply (A := A) (B := B)) := by
  let _ := Fintype.ofFinite A
  refine Measurable.of_eval fun t ↦ (measurable_pi_apply t).comp measurable_fst |>.prodMk ?_
  have heval : Measurable (fun q : (A → B) × A ↦ q.1 q.2) := by
    intro s hs
    have hpre : (fun q : (A → B) × A ↦ q.1 q.2) ⁻¹' s =
        ⋃ a : A, ((fun g : A → B ↦ g a) ⁻¹' s) ×ˢ {a} := by
      ext ⟨g, a⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun hga ↦ ⟨a, hga, rfl⟩, fun ⟨a', hga', ha'⟩ ↦ ha' ▸ hga'⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      ((measurable_pi_apply a) hs).prod (measurableSet_singleton a)
  have hpair : Measurable (fun p : (ℕ → A) × (ℕ → A → B) ↦ (p.2 t, p.1 t)) :=
    ((measurable_pi_apply t).comp measurable_snd).prodMk
      ((measurable_pi_apply t).comp measurable_fst)
  exact heval.comp hpair

private def channelNoiseMeasure (A : Type*) [Finite A] {B : Type*} [MeasurableSpace B]
    (W : DiscreteChannel A B) : Measure (ℕ → A → B) :=
  let _ := Fintype.ofFinite A
  Measure.infinitePi fun _ : ℕ ↦ (PMF.pi W).toMeasure

private instance isProbabilityMeasure_channelNoiseMeasure (A : Type*) [Finite A]
    {B : Type*} [MeasurableSpace B] (W : DiscreteChannel A B) :
    IsProbabilityMeasure (channelNoiseMeasure A W) := by
  unfold channelNoiseMeasure
  infer_instance

/-- Joint input-output path measure on `ℕ → A × B` induced by an input path measure
`μ : Measure (ℕ → A)` and a stationary discrete memoryless channel `W : DiscreteChannel A B`. -/
def channelJointProcessMeasure {A B : Type*} [Finite A] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure (ℕ → A)) (W : DiscreteChannel A B) : Measure (ℕ → A × B) :=
  (μ.prod (channelNoiseMeasure A W)).map channelPathApply

/-- Definitional unfolding of `InformationTheory.channelJointProcessMeasure`. -/
lemma channelJointProcessMeasure_def {A B : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure (ℕ → A)) (W : DiscreteChannel A B) :
    channelJointProcessMeasure μ W =
      let _ := Fintype.ofFinite A
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ (PMF.pi W).toMeasure)).map channelPathApply := by
  rfl

/-- If `μ` is a probability measure on `ℕ → A`, then `channelJointProcessMeasure μ W` is a
probability measure on `ℕ → A × B`. -/
instance isProbabilityMeasure_channelJointProcessMeasure {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (W : DiscreteChannel A B) :
    IsProbabilityMeasure (channelJointProcessMeasure μ W) :=
  ⟨by rw [channelJointProcessMeasure,
    Measure.map_apply measurable_channelPathApply MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma semiconj_channelPathApply_shift (A B : Type*) :
    Function.Semiconj (channelPathApply (A := A) (B := B))
      (Prod.map (shift A) (shift (A → B))) (shift (A × B)) := by
  intro ⟨x, f⟩
  ext t : 1
  rfl

/-- Passing a strictly stationary input process through a stationary discrete memoryless channel
produces a strictly stationary joint input-output process. -/
theorem measurePreserving_shift_channelJointProcessMeasure {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (shift A) μ μ)
    (W : DiscreteChannel A B) :
    MeasurePreserving (shift (A × B))
      (channelJointProcessMeasure μ W) (channelJointProcessMeasure μ W) := by
  let ν : Measure (ℕ → A → B) := channelNoiseMeasure A W
  have hν : MeasurePreserving (shift (A → B)) ν ν := measurePreserving_shift_infinitePi _
  have hprod : MeasurePreserving (Prod.map (shift A) (shift (A → B))) (μ.prod ν) (μ.prod ν) :=
    hμ.prod hν
  have hprod_meas : Measurable (Prod.map (shift A) (shift (A → B))) :=
    measurable_shift.prodMap measurable_shift
  have hcomp : shift (A × B) ∘ channelPathApply =
      channelPathApply ∘ Prod.map (shift A) (shift (A → B)) :=
    funext fun ⟨x, f⟩ ↦ rfl
  refine ⟨measurable_shift, ?_⟩
  change Measure.map (shift (A × B)) (Measure.map channelPathApply (μ.prod ν)) =
    Measure.map channelPathApply (μ.prod ν)
  rw [Measure.map_map measurable_shift measurable_channelPathApply, hcomp,
    ← Measure.map_map measurable_channelPathApply hprod_meas, hprod.map_eq]

/-- **Ergodicity Preservation under Stationary Discrete Memoryless Channels**: if `μ` is a
shift-ergodic input probability measure on `ℕ → A` (with finite alphabet `A`) and
`W : DiscreteChannel A B` is a stationary discrete memoryless channel, then
`channelJointProcessMeasure μ W` is shift-ergodic on `ℕ → A × B`. -/
theorem ergodic_channelJointProcessMeasure {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : Ergodic (shift A) μ)
    (W : DiscreteChannel A B) :
    Ergodic (shift (A × B)) (channelJointProcessMeasure μ W) := by
  let ν : Measure (ℕ → A → B) := channelNoiseMeasure A W
  have hν_wm : IsWeaklyMixing (shift (A → B)) ν :=
    Measure.isWeaklyMixing_shift_infinitePi_const _
  have hprod_erg : Ergodic (Prod.map (shift A) (shift (A → B))) (μ.prod ν) :=
    hμ.ergodic_prod_of_isWeaklyMixing hν_wm
  exact MeasurePreserving.ergodic_of_ergodic_semiconj
    ⟨measurable_channelPathApply, rfl⟩ hprod_erg measurable_shift
    (semiconj_channelPathApply_shift A B)

private lemma pi_pmf_eval_singleton {A B : Type*} [Fintype A] [MeasurableSpace B]
    [MeasurableSingletonClass B] (W : DiscreteChannel A B) (a : A) (b : B) :
    (PMF.pi W).toMeasure {g : A → B | g a = b} = W a b := by
  classical
  have hset : {g : A → B | g a = b} = (fun g : A → B ↦ g a) ⁻¹' {b} := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply a) (measurableSet_singleton b),
    PMF.toMeasure_map _ _ (measurable_pi_apply a)]
  have hmap : (PMF.pi W).map (fun g : A → B ↦ g a) = W a := by
    ext y
    rw [PMF.map_apply]
    let eqv := (Equiv.piSplitAt a (fun _ : A ↦ B)).symm
    rw [← eqv.tsum_eq, _root_.tsum_prod']
    have hsplit : ∀ (y' : B) (rest : {k : A // k ≠ a} → B),
        (if y = eqv (y', rest) a then PMF.pi W (eqv (y', rest)) else 0) =
          (if y = y' then W a y else 0) *
            PMF.pi (fun k : {k : A // k ≠ a} ↦ W k.val) rest := fun y' rest ↦ by
      have ha : eqv (y', rest) a = y' := by simp [eqv]
      rw [ha, PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ha]
      have hprod_rest : (∏ j ∈ Finset.univ.erase a, W j (eqv (y', rest) j)) =
          ∏ k : {k : A // k ≠ a}, W k.val (rest k) := by
        rw [← Finset.prod_coe_sort (Finset.univ.erase a)]
        let esub : ↥(Finset.univ.erase a) ≃ {k : A // k ≠ a} :=
          { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
            invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← esub.symm.prod_comp]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk : eqv (y', rest) k.val = rest k := by simp [eqv, k.property]
        change W k.val (eqv (y', rest) k.val) = W k.val (rest k)
        rw [hk]
      rw [hprod_rest]
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy]
    simp_rw [hsplit, ENNReal.tsum_mul_left,
      (PMF.pi fun k : {k : A // k ≠ a} ↦ W k.val).tsum_coe, mul_one]
    rw [tsum_eq_single y]
    · exact ite_eq_left rfl
    · intro y' hy'
      exact ite_eq_right hy'.symm
  rw [hmap, (W a).toMeasure_apply_singleton b (measurableSet_singleton b)]

/-- Finite-horizon prefix PMF of `channelJointProcessMeasure μ W` equals `channelJointPMF` of
`processPrefixPMF μ n` and the `n`-fold memoryless extension `dmcExtend n W`. -/
theorem processPrefixPMF_channelJointProcessMeasure {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (W : DiscreteChannel A B)
    (n : ℕ) (z : Fin n → A × B) :
    processPrefixPMF (channelJointProcessMeasure μ W) n z =
      channelJointPMF (processPrefixPMF μ n) (dmcExtend n W)
        (fun i ↦ (z i).1, fun i ↦ (z i).2) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have hpre_eq : channelPathApply ⁻¹' (prefixProj (A × B) n ⁻¹' {z}) =
      (prefixProj A n ⁻¹' {fun i ↦ (z i).1}) ×ˢ
        ((Finset.range n : Set ℕ).pi fun j ↦
          if h : j < n then {g : A → B | g (z ⟨j, h⟩).1 = (z ⟨j, h⟩).2} else Set.univ) := by
    ext ⟨x, f⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, funext_iff, prefixProj_apply, channelPathApply_apply, Prod.ext_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ (h i).1, fun j hj ↦ ?_⟩
      rw [dite_eq_left hj, Set.mem_ofPred_eq, ← (h ⟨j, hj⟩).1]
      exact (h ⟨j, hj⟩).2
    · rintro ⟨hx, hf⟩ i
      have hfi := hf i.val i.isLt
      rw [dite_eq_left i.isLt, Set.mem_ofPred_eq] at hfi
      exact ⟨hx i, (hx i).symm ▸ hfi⟩
  have hmeas_cyl : ∀ j ∈ (Finset.range n : Set ℕ),
      MeasurableSet
        (if h : j < n then {g : A → B | g (z ⟨j, h⟩).1 = (z ⟨j, h⟩).2} else Set.univ) := by
    intro j hj
    have hlt : j < n := Finset.mem_range.mp hj
    rw [dite_eq_left hlt]
    exact (measurable_pi_apply (z ⟨j, hlt⟩).1) (measurableSet_singleton _)
  rw [processPrefixPMF_apply, channelJointProcessMeasure_def,
    Measure.map_apply measurable_channelPathApply
      ((measurable_prefixProj n) (measurableSet_singleton z)),
    hpre_eq, Measure.prod_prod, ← processPrefixPMF_apply,
    Measure.infinitePi_pi _ hmeas_cyl, ← Fin.prod_univ_eq_prod_range,
    channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.isLt, pi_pmf_eval_singleton]

end StationaryDMCProcess

section MutualInfoAEP

private def tupleSplitEquiv (n : ℕ) (A B : Type*) :
    (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma map_fst_processPrefixPMF {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (ℕ → A × B)) [IsProbabilityMeasure P] (n : ℕ) :
    (processPrefixPMF P n).map (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).1) =
      processPrefixPMF (P.map fun ω t ↦ (ω t).1) n := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  ext x
  rw [PMF.map_apply, tsum_fintype, processPrefixPMF_apply]
  have hmeas_fst : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  rw [Measure.map_apply hmeas_fst ((measurable_prefixProj n) (measurableSet_singleton x))]
  have hpre_union : (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).1) ⁻¹' (prefixProj A n ⁻¹' {x}) =
      ⋃ y ∈ (Finset.univ : Finset (Fin n → B)),
        prefixProj (A × B) n ⁻¹' {fun i ↦ (x i, y i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, funext_iff, prefixProj_apply, Prod.ext_iff]
    exact ⟨fun hx ↦ ⟨fun i ↦ (ω i.val).2, fun i ↦ ⟨hx i, rfl⟩⟩, fun ⟨_, h⟩ i ↦ (h i).1⟩
  have hdisj : ((Finset.univ : Finset (Fin n → B)) : Set (Fin n → B)).PairwiseDisjoint
      fun y : Fin n → B ↦ prefixProj (A × B) n ⁻¹' {fun i ↦ (x i, y i)} := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; ext i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    exact (congrArg Prod.snd h1i).symm.trans (congrArg Prod.snd h2i)
  rw [hpre_union, measure_biUnion_finset hdisj
    fun _ _ ↦ (measurable_prefixProj n) (measurableSet_singleton _)]
  rw [← (tupleSplitEquiv n A B).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [tupleSplitEquiv, processPrefixPMF_apply]
  · intro x' _ hx'
    simp [tupleSplitEquiv, hx'.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma map_snd_processPrefixPMF {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (ℕ → A × B)) [IsProbabilityMeasure P] (n : ℕ) :
    (processPrefixPMF P n).map (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).2) =
      processPrefixPMF (P.map fun ω t ↦ (ω t).2) n := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  ext y
  rw [PMF.map_apply, tsum_fintype, processPrefixPMF_apply]
  have hmeas_snd : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  rw [Measure.map_apply hmeas_snd ((measurable_prefixProj n) (measurableSet_singleton y))]
  have hpre_union : (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).2) ⁻¹' (prefixProj B n ⁻¹' {y}) =
      ⋃ x ∈ (Finset.univ : Finset (Fin n → A)),
        prefixProj (A × B) n ⁻¹' {fun i ↦ (x i, y i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, funext_iff, prefixProj_apply, Prod.ext_iff]
    exact ⟨fun hy ↦ ⟨fun i ↦ (ω i.val).1, fun i ↦ ⟨rfl, hy i⟩⟩, fun ⟨_, h⟩ i ↦ (h i).2⟩
  have hdisj : ((Finset.univ : Finset (Fin n → A)) : Set (Fin n → A)).PairwiseDisjoint
      fun x : Fin n → A ↦ prefixProj (A × B) n ⁻¹' {fun i ↦ (x i, y i)} := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne; ext i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    exact (congrArg Prod.fst h1i).symm.trans (congrArg Prod.fst h2i)
  rw [hpre_union, measure_biUnion_finset hdisj
    fun _ _ ↦ (measurable_prefixProj n) (measurableSet_singleton _)]
  rw [← (tupleSplitEquiv n A B).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp [tupleSplitEquiv, processPrefixPMF_apply]
  · intro y' _ hy'
    simp [tupleSplitEquiv, hy'.symm]
  · intro hy; exact False.elim (hy (Finset.mem_univ y))

private lemma ergodic_map_proj_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure (ℕ → A × B)) (hP : Ergodic (shift (A × B)) P) :
    Ergodic (shift A) (P.map fun ω t ↦ (ω t).1) := by
  have hmeas : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  exact MeasurePreserving.ergodic_of_ergodic_semiconj ⟨hmeas, rfl⟩ hP measurable_shift
    fun ω ↦ by ext t; rfl

private lemma ergodic_map_proj_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure (ℕ → A × B)) (hP : Ergodic (shift (A × B)) P) :
    Ergodic (shift B) (P.map fun ω t ↦ (ω t).2) := by
  have hmeas : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  exact MeasurePreserving.ergodic_of_ergodic_semiconj ⟨hmeas, rfl⟩ hP measurable_shift
    fun ω ↦ by ext t; rfl

private lemma pmfShannonEntropyReal_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (e : α ≃ β) :
    pmfShannonEntropyReal (q.map e) = pmfShannonEntropyReal q := by
  rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, ← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    simp [ha'.symm]

private lemma channelMutualInfoNat_eq_entropy_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfoNat p W =
      pmfShannonEntropyReal p + pmfShannonEntropyReal (channelOutputPMF p W) -
        pmfShannonEntropyReal (channelJointPMF p W) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_channelJointPMF]
  ring

private lemma info_density_eq_log_pmf_sub {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (ℕ → A × B)) [IsProbabilityMeasure P]
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → A) (Fin n → B))
    (p : ∀ n : ℕ, PMF (Fin n → A))
    (hjoint : ∀ n (x : Fin n → A) (y : Fin n → B),
      channelJointPMF (p n) (W n) (x, y) = processPrefixPMF P n fun i ↦ (x i, y i))
    {n : ℕ} (ω : ℕ → A × B)
    (hpos_xy : 0 < (processPrefixPMF P n (prefixProj (A × B) n ω)).toReal) :
    generalInfoDensity W p n (fun i ↦ (ω i.val).1, fun i ↦ (ω i.val).2) =
      (-(1 / (n : ℝ)) * Real.log (processPrefixPMF (P.map fun u t ↦ (u t).1) n
          (prefixProj A n fun t ↦ (ω t).1)).toReal) +
      (-(1 / (n : ℝ)) * Real.log (processPrefixPMF (P.map fun u t ↦ (u t).2) n
          (prefixProj B n fun t ↦ (ω t).2)).toReal) -
      (-(1 / (n : ℝ)) * Real.log (processPrefixPMF P n (prefixProj (A × B) n ω)).toReal) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let x : Fin n → A := fun i ↦ (ω i.val).1
  let y : Fin n → B := fun i ↦ (ω i.val).2
  have hx_eq : x = prefixProj A n fun t ↦ (ω t).1 := rfl
  have hy_eq : y = prefixProj B n fun t ↦ (ω t).2 := rfl
  have hxy_eq : (fun i : Fin n ↦ (x i, y i)) = prefixProj (A × B) n ω := by ext i : 1; rfl
  have hsplit_eq : (channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm =
      processPrefixPMF P n := by
    ext z
    rw [PMF.map_apply, tsum_eq_single (tupleSplitEquiv n A B z)]
    · simp [tupleSplitEquiv, hjoint]
    · intro w hw
      rw [ite_eq_right]
      intro h
      apply hw
      exact Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i).symm)
        (funext fun i ↦ congrArg Prod.snd (congrFun h i).symm)
  have hp_x : p n x = processPrefixPMF (P.map fun u t ↦ (u t).1) n x := by
    rw [← map_fst_processPrefixPMF P n, ← map_fst_channelJointPMF (p n) (W n)]
    have h1 : (channelJointPMF (p n) (W n)).map Prod.fst =
        ((channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm).map
          (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).1) := by
      rw [PMF.map_comp]; rfl
    rw [h1, hsplit_eq]
  have hq_y : channelOutputPMF (p n) (W n) y = processPrefixPMF (P.map fun u t ↦ (u t).2) n y := by
    rw [← map_snd_processPrefixPMF P n, ← map_snd_channelJointPMF (p n) (W n)]
    have h1 : (channelJointPMF (p n) (W n)).map Prod.snd =
        ((channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm).map
          (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).2) := by
      rw [PMF.map_comp]; rfl
    rw [h1, hsplit_eq]
  have hpxy_pos : 0 < (p n x).toReal * (W n x y).toReal := by
    rw [← ENNReal.toReal_mul, ← channelJointPMF_apply, hjoint n x y, hxy_eq]
    exact hpos_xy
  have hpx_pos : 0 < (p n x).toReal := by
    by_contra h0
    have heq0 : (p n x).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
    rw [heq0, zero_mul] at hpxy_pos
    exact lt_irrefl 0 hpxy_pos
  have hw_pos : 0 < (W n x y).toReal := by
    by_contra h0
    have heq0 : (W n x y).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
    rw [heq0, mul_zero] at hpxy_pos
    exact lt_irrefl 0 hpxy_pos
  have hqy_pos : 0 < (channelOutputPMF (p n) (W n) y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact hpxy_pos.trans_le (Finset.single_le_sum
      (f := fun x' ↦ (p n x').toReal * (W n x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
  have hlog_xy : Real.log (processPrefixPMF P n (prefixProj (A × B) n ω)).toReal =
      Real.log (p n x).toReal + Real.log (W n x y).toReal := by
    rw [← hxy_eq, ← hjoint n x y, channelJointPMF_apply, ENNReal.toReal_mul,
      Real.log_mul hpx_pos.ne' hw_pos.ne']
  change generalInfoDensity W p n (x, y) = _
  rw [generalInfoDensity_def, Real.log_div hw_pos.ne' hqy_pos.ne', hlog_xy, ← hx_eq, ← hy_eq,
    ← hp_x, ← hq_y]
  ring

private lemma ae_eventually_processPrefixPMF_pos {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 < (processPrefixPMF μ n (prefixProj α n ω)).toReal := by
  let _ := Fintype.ofFinite α
  rw [ae_all_iff]
  intro n
  have hnull : μ {ω : ℕ → α | ¬ 0 < (processPrefixPMF μ n (prefixProj α n ω)).toReal} = 0 := by
    have heq : {ω : ℕ → α | ¬ 0 < (processPrefixPMF μ n (prefixProj α n ω)).toReal} =
        ⋃ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ (processPrefixPMF μ n w).toReal = 0),
          prefixProj α n ⁻¹' {w} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_lt, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨prefixProj α n ω, le_antisymm h ENNReal.toReal_nonneg, rfl⟩,
        fun ⟨w, hw, hω⟩ ↦ (hω ▸ hw).le⟩
    rw [heq]
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun w hw ↦ ?_
    have hw0 := (Finset.mem_filter.mp hw).2
    rw [toReal_processPrefixPMF_apply, Measure.real, ENNReal.toReal_eq_zero_iff] at hw0
    exact hw0.resolve_right (measure_ne_top μ _)
  exact ae_iff.mpr hnull

/-- **Mutual Information Rate and Spectral Inf-Mutual Information of Stationary Ergodic Processes**:
if `P` is a shift-ergodic probability measure on `ℕ → A × B` (`A, B` finite) whose length-`n`
prefix PMF equals `channelJointPMF (p n) (W n)` under `(Fin n → A) × (Fin n → B) ≃ (Fin n → A × B)`,
then `spectralInfMutualInfo W p` equals `h(X) + h(Y) - h(X, Y)`. -/
theorem spectralInfMutualInfo_eq_entropyRate_sub_of_ergodic {A B : Type*} [Finite A] [Finite B]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (ℕ → A × B)) [IsProbabilityMeasure P] (hP : Ergodic (shift (A × B)) P)
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → A) (Fin n → B))
    (p : ∀ n : ℕ, PMF (Fin n → A))
    (hjoint : ∀ n (x : Fin n → A) (y : Fin n → B),
      channelJointPMF (p n) (W n) (x, y) = processPrefixPMF P n fun i ↦ (x i, y i)) :
    spectralInfMutualInfo W p =
      pathLawEntropyRate (P.map fun ω t ↦ (ω t).1) +
        pathLawEntropyRate (P.map fun ω t ↦ (ω t).2) - pathLawEntropyRate P := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let PX : Measure (ℕ → A) := P.map fun ω t ↦ (ω t).1
  let PY : Measure (ℕ → B) := P.map fun ω t ↦ (ω t).2
  have hmeasX : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hmeasY : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have _ : IsProbabilityMeasure PX :=
    ⟨by rw [Measure.map_apply hmeasX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure PY :=
    ⟨by rw [Measure.map_apply hmeasY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let L : ℝ := pathLawEntropyRate PX + pathLawEntropyRate PY - pathLawEntropyRate P
  let Z : ℕ → (ℕ → A × B) → ℝ := fun n ω ↦
    generalInfoDensity W p n (fun i ↦ (ω i.val).1, fun i ↦ (ω i.val).2)
  have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 L) := by
    have hX_ae := (ae_map_iff hmeasX.aemeasurable
      (measurableSet_tendsto_fun (fun n ↦
        measurable_const.mul (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
          ((measurable_of_countable _).comp (measurable_prefixProj n)))))
        measurable_const)).mp
      (ae_tendsto_neg_log_processPrefixPMF_div PX (ergodic_map_proj_fst P hP))
    have hY_ae := (ae_map_iff hmeasY.aemeasurable
      (measurableSet_tendsto_fun (fun n ↦
        measurable_const.mul (Real.measurable_log.comp (ENNReal.measurable_toReal.comp
          ((measurable_of_countable _).comp (measurable_prefixProj n)))))
        measurable_const)).mp
      (ae_tendsto_neg_log_processPrefixPMF_div PY (ergodic_map_proj_snd P hP))
    filter_upwards [hX_ae, hY_ae, ae_tendsto_neg_log_processPrefixPMF_div P hP,
      ae_eventually_processPrefixPMF_pos P] with ω hωX hωY hωXY hωpos
    have hcomb := (hωX.add hωY).sub hωXY
    refine hcomb.congr fun n ↦ ?_
    exact (info_density_eq_log_pmf_sub P W p hjoint ω (hωpos n)).symm
  have hZm : ∀ n, AEMeasurable (Z n) P := fun n ↦
    ((measurable_of_countable (generalInfoDensity W p n)).comp
      (Measurable.prodMk
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.val))
        (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.val)))).aemeasurable
  have hliminf_P := ProbabilityTheory.probLiminf_const_space_eq_of_ae_tendsto P Z hZm hae_conv
  have hsum_eq : ∀ (n : ℕ) (s : Set ((Fin n → A) × (Fin n → B))),
      (∑ z : (Fin n → A) × (Fin n → B),
        s.indicator (fun z ↦ (channelJointPMF (p n) (W n) z).toReal) z) =
      P.real ((fun ω : ℕ → A × B ↦
        (fun i : Fin n ↦ (ω i.val).1, fun i : Fin n ↦ (ω i.val).2)) ⁻¹' s) :=
    fun n s ↦ by
      let proj : (ℕ → A × B) → (Fin n → A) × (Fin n → B) :=
        fun ω ↦ (fun i : Fin n ↦ (ω i.val).1, fun i : Fin n ↦ (ω i.val).2)
      have hset : proj ⁻¹' s =
          ⋃ z ∈ Finset.univ.filter (fun z : (Fin n → A) × (Fin n → B) ↦ z ∈ s),
            prefixProj (A × B) n ⁻¹' {fun i ↦ (z.1 i, z.2 i)} := by
        ext ω
        simp only [proj, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff,
          funext_iff, prefixProj_apply, Prod.ext_iff]
        constructor
        · intro h
          refine ⟨(fun i ↦ (ω i.val).1, fun i ↦ (ω i.val).2), ?_⟩
          simp [h]
        · rintro ⟨z, hzs, hω⟩
          have hz_mem : z ∈ s := (Finset.mem_filter.mp hzs).2
          convert hz_mem using 1
          ext i <;> [exact (hω i).1; exact (hω i).2]
      have hdisj : ((Finset.univ.filter (fun z : (Fin n → A) × (Fin n → B) ↦ z ∈ s) :
          Finset ((Fin n → A) × (Fin n → B))) : Set ((Fin n → A) × (Fin n → B))).PairwiseDisjoint
          fun z ↦ prefixProj (A × B) n ⁻¹' {fun i ↦ (z.1 i, z.2 i)} := by
        intro z₁ _ z₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        apply hne
        ext i
        · exact (congrArg Prod.fst (congrFun h1 i)).symm.trans (congrArg Prod.fst (congrFun h2 i))
        · exact (congrArg Prod.snd (congrFun h1 i)).symm.trans (congrArg Prod.snd (congrFun h2 i))
      rw [Measure.real, hset, measure_biUnion_finset hdisj
        fun _ _ ↦ (measurable_prefixProj n) (measurableSet_singleton _),
        ENNReal.toReal_sum fun z _ ↦ measure_ne_top P _,
        ← Finset.sum_indicator_subset _ (Finset.filter_subset _ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hzs : z ∈ s <;> simp [hzs, hjoint n z.1 z.2, processPrefixPMF_apply]
  let mTop : ∀ n : ℕ, MeasurableSpace ((Fin n → A) × (Fin n → B)) := fun _ ↦ ⊤
  rw [spectralInfMutualInfo_def]
  change @ProbabilityTheory.probLiminf _ mTop
    (fun n ↦ @PMF.toMeasure _ (mTop n) (channelJointPMF (p n) (W n)))
    (generalInfoDensity W p) = L
  refine @ProbabilityTheory.probLiminf_eq_of_tendsto_prob _ mTop
    (fun n ↦ @PMF.toMeasure _ (mTop n) (channelJointPMF (p n) (W n)))
    (fun n ↦ @PMF.toMeasure.isProbabilityMeasure _ (mTop n) _)
    (generalInfoDensity W p) L (fun β hβ ↦ ?_) (fun α hα ↦ ?_)
  · have htP := ProbabilityTheory.tendsto_lt_of_lt_probLiminf
      ⟨L - 1, by
        have hprob := tendstoInMeasure_of_tendsto_ae
          (fun n ↦ (hZm n).aestronglyMeasurable) hae_conv
        have ht := hprob (ENNReal.ofReal (L - (L - 1))) (ENNReal.ofReal_pos.mpr (by linarith))
        have ht0 : Tendsto (fun n ↦ (P {ω | ENNReal.ofReal (L - (L - 1)) ≤
            edist (Z n ω) L}).toReal) atTop (𝓝 0) := by
          have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
          rw [ENNReal.toReal_zero] at hc
          exact hc
        refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ht0
        rw [measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
        rw [Set.mem_ofPred_eq, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq, abs_sub_comm]
        exact (le_abs_self _).trans' (by linarith [Set.mem_ofPred_eq.mp hω])⟩
      (hliminf_P.symm ▸ hβ)
    refine htP.congr fun n ↦ ?_
    let _ := mTop n
    have _ : MeasurableSingletonClass ((Fin n → A) × (Fin n → B)) := ⟨fun _ ↦ trivial⟩
    rw [measureReal_channelJointPMF_eq_sum, hsum_eq n]
    rfl
  · have hprob := tendstoInMeasure_of_tendsto_ae (fun n ↦ (hZm n).aestronglyMeasurable) hae_conv
    have ht := hprob (ENNReal.ofReal (α - L)) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα))
    have ht0 : Tendsto (fun n ↦ (P {ω | ENNReal.ofReal (α - L) ≤
        edist (Z n ω) L}).toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      rw [ENNReal.toReal_zero] at hc
      exact hc
    have htP : Tendsto (fun n ↦ P.real {ω | α < Z n ω}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ht0
      rw [measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
      rw [Set.mem_ofPred_eq, edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.dist_eq]
      exact (le_abs_self _).trans' (by linarith [Set.mem_ofPred_eq.mp hω])
    refine htP.congr fun n ↦ ?_
    let _ := mTop n
    have _ : MeasurableSingletonClass ((Fin n → A) × (Fin n → B)) := ⟨fun _ ↦ trivial⟩
    rw [measureReal_channelJointPMF_eq_sum, hsum_eq n]
    rfl

/-- **Convergence of Normalized Block Mutual Information to Spectral Inf-Mutual Information**:
under the hypotheses of `spectralInfMutualInfo_eq_entropyRate_sub_of_ergodic`, the normalized
natural-base mutual information `channelMutualInfoNat (p n) (W n) / n` converges to
`spectralInfMutualInfo W p` as `n → ∞`. -/
theorem tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo {A B : Type*}
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Measure (ℕ → A × B)) [IsProbabilityMeasure P] (hP : Ergodic (shift (A × B)) P)
    (W : ∀ n : ℕ, DiscreteChannel (Fin n → A) (Fin n → B))
    (p : ∀ n : ℕ, PMF (Fin n → A))
    (hjoint : ∀ n (x : Fin n → A) (y : Fin n → B),
      channelJointPMF (p n) (W n) (x, y) = processPrefixPMF P n fun i ↦ (x i, y i)) :
    Tendsto (fun n : ℕ ↦ channelMutualInfoNat (p n) (W n) / (n : ℝ))
      atTop (𝓝 (spectralInfMutualInfo W p)) := by
  let PX : Measure (ℕ → A) := P.map fun ω t ↦ (ω t).1
  let PY : Measure (ℕ → B) := P.map fun ω t ↦ (ω t).2
  have hmeasX : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).1) :=
    Measurable.of_eval fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hmeasY : Measurable (fun ω : ℕ → A × B ↦ fun t ↦ (ω t).2) :=
    Measurable.of_eval fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have _ : IsProbabilityMeasure PX :=
    ⟨by rw [Measure.map_apply hmeasX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure PY :=
    ⟨by rw [Measure.map_apply hmeasY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [spectralInfMutualInfo_eq_entropyRate_sub_of_ergodic P hP W p hjoint]
  have hX := tendsto_pmfShannonEntropyReal_processPrefixPMF_div PX
    (ergodic_map_proj_fst P hP).toMeasurePreserving
  have hY := tendsto_pmfShannonEntropyReal_processPrefixPMF_div PY
    (ergodic_map_proj_snd P hP).toMeasurePreserving
  have hXY := tendsto_pmfShannonEntropyReal_processPrefixPMF_div P hP.toMeasurePreserving
  refine ((hX.add hY).sub hXY).congr fun n ↦ ?_
  have hsplit_eq : (channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm =
      processPrefixPMF P n := by
    ext z
    rw [PMF.map_apply, tsum_eq_single (tupleSplitEquiv n A B z)]
    · simp [tupleSplitEquiv, hjoint]
    · intro w hw
      rw [ite_eq_right]
      intro h
      apply hw
      exact Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i).symm)
        (funext fun i ↦ congrArg Prod.snd (congrFun h i).symm)
  have hp_eq : p n = processPrefixPMF PX n := by
    rw [← map_fst_processPrefixPMF P n, ← map_fst_channelJointPMF (p n) (W n)]
    have h1 : (channelJointPMF (p n) (W n)).map Prod.fst =
        ((channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm).map
          (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).1) := by
      rw [PMF.map_comp]; rfl
    rw [h1, hsplit_eq]
  have hq_eq : channelOutputPMF (p n) (W n) = processPrefixPMF PY n := by
    rw [← map_snd_processPrefixPMF P n, ← map_snd_channelJointPMF (p n) (W n)]
    have h1 : (channelJointPMF (p n) (W n)).map Prod.snd =
        ((channelJointPMF (p n) (W n)).map (tupleSplitEquiv n A B).symm).map
          (fun z : Fin n → A × B ↦ fun i : Fin n ↦ (z i).2) := by
      rw [PMF.map_comp]; rfl
    rw [h1, hsplit_eq]
  have hxy_eq : pmfShannonEntropyReal (channelJointPMF (p n) (W n)) =
      pmfShannonEntropyReal (processPrefixPMF P n) := by
    rw [← hsplit_eq, pmfShannonEntropyReal_map_equiv]
  rw [channelMutualInfoNat_eq_entropy_sub, hq_eq, hxy_eq, hp_eq]
  ring

/-- **Point-to-Point Ergodic DMC Specialization**: when a finite-alphabet input process `μ` on
`ℕ → A` is shift-ergodic and `W : DiscreteChannel A B` is a stationary discrete memoryless
channel, `channelMutualInfoNat (processPrefixPMF μ n) (dmcExtend n W) / n` converges to
`spectralInfMutualInfo (fun n ↦ dmcExtend n W) (processPrefixPMF μ)`. -/
theorem tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo_of_dmc {A B : Type*}
    [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (hμ : Ergodic (shift A) μ)
    (W : DiscreteChannel A B) :
    Tendsto (fun n : ℕ ↦ channelMutualInfoNat (processPrefixPMF μ n) (dmcExtend n W) / (n : ℝ))
      atTop (𝓝 (spectralInfMutualInfo (fun n ↦ dmcExtend n W) (processPrefixPMF μ))) :=
  tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo
    (channelJointProcessMeasure μ W) (ergodic_channelJointProcessMeasure μ hμ W)
    (fun n ↦ dmcExtend n W) (processPrefixPMF μ)
    (fun n x y ↦ (processPrefixPMF_channelJointProcessMeasure μ W n fun i ↦ (x i, y i)).symm)

end MutualInfoAEP

end InformationTheory
