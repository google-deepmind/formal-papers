module

public import PaperLib.Statistics.Resampling.Bootstrap
public import TauCeti.Probability.Exchangeability.SamplingWithoutReplacement

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Without-Replacement Subsampling, Ordered $U$-Statistics, and Bootstrap--Subsampling Coupling

This module formalizes Politis and Romano's without-replacement subsampling sample and statistic
laws over arbitrary finite resample and population index types, Hoeffding's complete ordered
$U$-statistics valued in real vector and Banach spaces, sample and kernel permutation invariance,
exact finite-sample unbiasedness under product probability laws and $n$-exchangeable sequences,
Hoeffding's disjoint-block variance bound, the uniform eventwise collision coupling between
without-replacement subsampling and Efron's bootstrap, Politis--Romano subsampling cumulative
distribution estimation, and nontrivial separation and variance witnesses on $\mathrm{Fin}\,2 \to
\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.subsampleSampleLaw`: without-replacement subsampling sample law
  $Q_{\iota, x}^*$ pushing the uniform law on injective selections $k : \iota \to \kappa$ forward
  along $k \mapsto x \circ k$.
- `ProbabilityTheory.subsampleLaw`: pushforward law $Q_{\iota, T, x}^*$ of a statistic
  $T : (\iota \to \alpha) \to \beta$ under `ProbabilityTheory.subsampleSampleLaw`.
- `ProbabilityTheory.orderedUStatistic`: complete ordered $U$-statistic
  $U_\iota(h; x) = |\iota \hookrightarrow \kappa|^{-1} \sum_{e : \iota \hookrightarrow \kappa}
  h(x \circ e)$ with value $0$ when $\iota \hookrightarrow \kappa$ is empty.
- `ProbabilityTheory.integral_subsampleSampleLaw`, `ProbabilityTheory.integral_subsampleLaw`:
  conditional subsampling expectation of a strongly measurable functional equals
  `ProbabilityTheory.orderedUStatistic`.
- `ProbabilityTheory.integral_orderedUStatistic_pi`,
  `ProbabilityTheory.integral_orderedUStatistic_of_exchangeableAt`: exact finite-sample unbiasedness
  under product laws $\mu^{\otimes \kappa}$ and $n$-exchangeable processes.
- `ProbabilityTheory.variance_orderedUStatistic_pi_le`: Hoeffding's disjoint-block variance bound
  $\mathrm{Var}_{\mu^{\otimes n}}(U_{\mathrm{Fin}\,m}(h; \cdot)) \le
  \mathrm{Var}_{\mu^{\otimes m}}(h) / \lfloor n / m \rfloor$.
- `ProbabilityTheory.abs_measureReal_subsampleLaw_sub_bootstrapLaw_le`: uniform collision coupling
  $|Q_{\iota, T, x}^*(B) - P_{\iota, T, x}^*(B)| \le \binom{|\iota|}{2} / |\kappa|$.
- `ProbabilityTheory.subsamplingCdf`, `ProbabilityTheory.integral_subsamplingCdf_sub_sq_le`,
  `ProbabilityTheory.integral_subsamplingCdf_sub_sq_le_one_div_four_mul`: Politis--Romano
  subsampling empirical distribution estimator and its distribution-free mean-square error bounds.

## References

* Kilian Fatras, Thibault Séjourné, Nicolas Courty, Rémi Flamary, *Unbalanced minibatch Optimal
  Transport; applications to Domain Adaptation*, arXiv:2103.03606 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

section SubsampleLaws

/-- The without-replacement subsampling sample law $Q_{\iota, x}^*$ of resample index $\iota$ given
an observed sample $x : \kappa \to \alpha$, defined as the pushforward of the uniform measure on
injective index selections $k : \iota \to \kappa$ along $k \mapsto (i \mapsto x(k(i)))$. When no
embedding $\iota \hookrightarrow \kappa$ exists, `ProbabilityTheory.uniformOn` is the zero measure
and so is $Q_{\iota, x}^*$. -/
noncomputable def subsampleSampleLaw (ι : Type*) {κ α : Type*} [MeasurableSpace κ]
    [MeasurableSpace α] (x : κ → α) : Measure (ι → α) :=
  (uniformOn {k : ι → κ | Function.Injective k}).map (fun k i ↦ x (k i))

/-- Defining formula for `ProbabilityTheory.subsampleSampleLaw`. -/
lemma subsampleSampleLaw_def (ι : Type*) {κ α : Type*} [MeasurableSpace κ] [MeasurableSpace α]
    (x : κ → α) :
    subsampleSampleLaw ι x =
      (uniformOn {k : ι → κ | Function.Injective k}).map (fun k i ↦ x (k i)) := rfl

/-- When no embedding $\iota \hookrightarrow \kappa$ exists, `ProbabilityTheory.subsampleSampleLaw`
is the zero measure. -/
@[simp, grind =]
theorem subsampleSampleLaw_of_isEmpty_embedding (ι : Type*) {κ α : Type*} [MeasurableSpace κ]
    [MeasurableSpace α] [IsEmpty (ι ↪ κ)] (x : κ → α) :
    subsampleSampleLaw ι x = 0 := by
  have hempty : {k : ι → κ | Function.Injective k} = ∅ :=
    Set.ext fun k ↦ ⟨fun hk ↦ isEmptyElim (⟨k, hk⟩ : ι ↪ κ), False.elim⟩
  rw [subsampleSampleLaw_def, hempty, uniformOn_empty_meas, Measure.map_zero]

/-- On a finite population index type $\kappa$ with measurable singletons,
`ProbabilityTheory.subsampleSampleLaw` coincides with without-replacement population sampling from
the deterministic Dirac population $\delta_x$. -/
theorem subsampleSampleLaw_eq_sampleWithoutReplacement_dirac (ι : Type*) {κ α : Type*}
    [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α] (x : κ → α) :
    subsampleSampleLaw ι x =
      TauCeti.Probability.sampleWithoutReplacement (ι := ι) (Measure.dirac x) :=
  (TauCeti.Probability.sampleWithoutReplacement_dirac x).symm

/-- When $\kappa$ is finite with measurable singletons and an embedding $\iota \hookrightarrow
\kappa$ exists, `ProbabilityTheory.subsampleSampleLaw` is a probability measure. -/
theorem isProbabilityMeasure_subsampleSampleLaw {ι κ α : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace α] (hne : Nonempty (ι ↪ κ)) (x : κ → α) :
    IsProbabilityMeasure (subsampleSampleLaw ι x) := by
  obtain ⟨e⟩ := hne
  rw [subsampleSampleLaw_eq_sampleWithoutReplacement_dirac]
  exact TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) e

/-- The without-replacement subsampling statistic law $Q_{\iota, T, x}^* = Q_{\iota, x}^* \circ
T^{-1}$ of a statistic $T : (\iota \to \alpha) \to \beta$ given an observed sample $x : \kappa \to
\alpha$. -/
noncomputable def subsampleLaw (ι : Type*) {κ α β : Type*} [MeasurableSpace κ]
    [MeasurableSpace α] [MeasurableSpace β] (T : (ι → α) → β) (x : κ → α) : Measure β :=
  (subsampleSampleLaw ι x).map T

/-- Defining formula for `ProbabilityTheory.subsampleLaw`. -/
lemma subsampleLaw_def (ι : Type*) {κ α β : Type*} [MeasurableSpace κ] [MeasurableSpace α]
    [MeasurableSpace β] (T : (ι → α) → β) (x : κ → α) :
    subsampleLaw ι T x = (subsampleSampleLaw ι x).map T := rfl

/-- Evaluation of `ProbabilityTheory.subsampleLaw` on a measurable set as the subsampling mass of
its preimage under a measurable statistic $T$. -/
theorem subsampleLaw_apply {ι κ α β : Type*} [MeasurableSpace κ] [MeasurableSpace α]
    [MeasurableSpace β] {T : (ι → α) → β} (hT : Measurable T) (x : κ → α) {s : Set β}
    (hs : MeasurableSet s) :
    subsampleLaw ι T x s = subsampleSampleLaw ι x (T ⁻¹' s) := by
  rw [subsampleLaw_def, Measure.map_apply hT hs]

/-- The subsampling statistic law of the identity map is `ProbabilityTheory.subsampleSampleLaw`. -/
@[simp, grind =]
theorem subsampleLaw_id (ι : Type*) {κ α : Type*} [MeasurableSpace κ] [MeasurableSpace α]
    (x : κ → α) :
    subsampleLaw ι (id : (ι → α) → ι → α) x = subsampleSampleLaw ι x := by
  rw [subsampleLaw_def, Measure.map_id]

/-- Whenever $\iota \hookrightarrow \kappa$ is nonempty and $T : (\iota \to \alpha) \to \beta$ is
almost everywhere measurable under `ProbabilityTheory.subsampleSampleLaw`, its subsampling statistic
law is a probability measure. -/
theorem isProbabilityMeasure_subsampleLaw {ι κ α β : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace α] [MeasurableSpace β]
    (hne : Nonempty (ι ↪ κ)) {T : (ι → α) → β} {x : κ → α}
    (hT : AEMeasurable T (subsampleSampleLaw ι x)) :
    IsProbabilityMeasure (subsampleLaw ι T x) := by
  have := isProbabilityMeasure_subsampleSampleLaw hne x
  rw [subsampleLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance

/-- Whenever $\iota \hookrightarrow \kappa$ is nonempty and $T : (\iota \to \alpha) \to \beta$ is
measurable, its subsampling statistic law is a probability measure. -/
theorem isProbabilityMeasure_subsampleLaw_of_measurable {ι κ α β : Type*} [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α] [MeasurableSpace β]
    (hne : Nonempty (ι ↪ κ)) {T : (ι → α) → β} (hT : Measurable T) (x : κ → α) :
    IsProbabilityMeasure (subsampleLaw ι T x) :=
  isProbabilityMeasure_subsampleLaw hne hT.aemeasurable

end SubsampleLaws

section OrderedUStatistics

/-- The complete ordered $U$-statistic $U_\iota(h; x) = |\iota \hookrightarrow \kappa|^{-1}
\sum_{e : \iota \hookrightarrow \kappa} h(x \circ e)$ of a vector-valued kernel
$h : (\iota \to \alpha) \to E$ on a finite sample $x : \kappa \to \alpha$, taking the value
$0 \in E$ when $\iota \hookrightarrow \kappa$ is empty. -/
noncomputable def orderedUStatistic {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (h : (ι → α) → E) (x : κ → α) : E :=
  ((Fintype.card (ι ↪ κ) : ℕ) : ℝ)⁻¹ • ∑ e : ι ↪ κ, h (x ∘ e)

/-- Defining formula for `ProbabilityTheory.orderedUStatistic`. -/
lemma orderedUStatistic_def {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (h : (ι → α) → E) (x : κ → α) :
    orderedUStatistic h x = ((Fintype.card (ι ↪ κ) : ℕ) : ℝ)⁻¹ • ∑ e : ι ↪ κ, h (x ∘ e) := rfl

/-- When no embedding $\iota \hookrightarrow \kappa$ exists, `ProbabilityTheory.orderedUStatistic`
vanishes identically. -/
@[simp, grind =]
lemma orderedUStatistic_of_isEmpty {ι κ α E : Type*} [Fintype ι] [Fintype κ] [IsEmpty (ι ↪ κ)]
    [AddCommMonoid E] [Module ℝ E] (h : (ι → α) → E) (x : κ → α) :
    orderedUStatistic h x = 0 := by
  simp [orderedUStatistic_def]

/-- When $\iota \hookrightarrow \kappa$ is nonempty, the complete ordered $U$-statistic of a
constant kernel $y \mapsto c$ equals $c$. -/
@[simp]
theorem orderedUStatistic_const {ι κ α E : Type*} [Fintype ι] [Fintype κ] [Nonempty (ι ↪ κ)]
    [AddCommMonoid E] [Module ℝ E] (c : E) (x : κ → α) :
    orderedUStatistic (fun _ : ι → α ↦ c) x = c := by
  have hne : ((Fintype.card (ι ↪ κ) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [orderedUStatistic_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Linearity of `ProbabilityTheory.orderedUStatistic` in kernel addition. -/
theorem orderedUStatistic_add {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (h₁ h₂ : (ι → α) → E) (x : κ → α) :
    orderedUStatistic (fun y ↦ h₁ y + h₂ y) x =
      orderedUStatistic h₁ x + orderedUStatistic h₂ x := by
  rw [orderedUStatistic_def, orderedUStatistic_def, orderedUStatistic_def, Finset.sum_add_distrib,
    smul_add]

/-- Linearity of `ProbabilityTheory.orderedUStatistic` in real scalar multiplication. -/
theorem orderedUStatistic_smul {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (a : ℝ) (h : (ι → α) → E) (x : κ → α) :
    orderedUStatistic (fun y ↦ a • h y) x = a • orderedUStatistic h x := by
  rw [orderedUStatistic_def, orderedUStatistic_def, ← Finset.smul_sum, smul_comm]

/-- Reindexing the observed sample $x$ by an equivalence $\sigma : \kappa' \simeq \kappa$ leaves
`ProbabilityTheory.orderedUStatistic` unchanged. -/
@[simp, grind =]
theorem orderedUStatistic_comp_equiv {ι κ κ' α E : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [AddCommMonoid E] [Module ℝ E] (h : (ι → α) → E) (x : κ → α) (σ : κ' ≃ κ) :
    orderedUStatistic h (x ∘ σ) = orderedUStatistic h x := by
  let Φ : (ι ↪ κ') ≃ (ι ↪ κ) := Equiv.embeddingCongr (Equiv.refl ι) σ
  rw [orderedUStatistic_def, orderedUStatistic_def, Fintype.card_congr Φ]
  exact congrArg _ (Fintype.sum_equiv Φ (fun e ↦ h ((x ∘ σ) ∘ e)) (fun e ↦ h (x ∘ e)) fun _ ↦ rfl)

/-- Precomposing the kernel $h$ with a coordinate equivalence $\tau : \iota \simeq \iota$ leaves
`ProbabilityTheory.orderedUStatistic` unchanged. -/
@[simp]
theorem orderedUStatistic_kernel_comp_equiv {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid E] [Module ℝ E] (h : (ι → α) → E) (x : κ → α) (τ : ι ≃ ι) :
    orderedUStatistic (fun y ↦ h (y ∘ τ)) x = orderedUStatistic h x := by
  let Ψ : (ι ↪ κ) ≃ (ι ↪ κ) := Equiv.embeddingCongr τ.symm (Equiv.refl κ)
  rw [orderedUStatistic_def, orderedUStatistic_def]
  exact congrArg _ (Fintype.sum_equiv Ψ (fun e ↦ h ((x ∘ e) ∘ τ)) (fun e ↦ h (x ∘ e)) fun e ↦
    congrArg h (funext fun _ ↦ by simp [Ψ]))

private lemma integral_subsampleSampleLaw_aux {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [MeasurableSpace (ι ↪ κ)] [MeasurableSingletonClass (ι ↪ κ)]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : (ι → α) → E} (hh : StronglyMeasurable h) (x : κ → α) :
    ∫ y, h y ∂subsampleSampleLaw ι x = orderedUStatistic h x := by
  have hbij : Set.BijOn (fun e : ι ↪ κ ↦ (e : ι → κ)) Set.univ
      {k : ι → κ | Function.Injective k} :=
    ⟨fun e _ ↦ e.injective, fun _ _ _ _ h12 ↦ DFunLike.coe_injective h12,
      fun k hk ↦ ⟨⟨k, hk⟩, Set.mem_univ _, rfl⟩⟩
  have hsel : Measurable (fun k : ι → κ ↦ fun i : ι ↦ x (k i)) := measurable_of_finite _
  have hcoe : Measurable (fun e : ι ↪ κ ↦ (e : ι → κ)) := measurable_of_finite _
  rw [subsampleSampleLaw_def, ← hbij.map_uniformOn, Measure.map_map hsel hcoe,
    integral_map (hsel.comp hcoe).aemeasurable hh.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformOn_univ, orderedUStatistic_def]
  rfl

/-- When $\kappa$ carries measurable singletons and $h : (\iota \to \alpha) \to E$ is strongly
measurable into a real Banach space $E$, the Bochner integral of $h$ against
`ProbabilityTheory.subsampleSampleLaw` equals `ProbabilityTheory.orderedUStatistic` (including the
empty-embedding zero boundary case). -/
theorem integral_subsampleSampleLaw {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : (ι → α) → E} (hh : StronglyMeasurable h) (x : κ → α) :
    ∫ y, h y ∂subsampleSampleLaw ι x = orderedUStatistic h x := by
  let mEmb : MeasurableSpace (ι ↪ κ) := ⊤
  have hsingEmb : @MeasurableSingletonClass (ι ↪ κ) mEmb := ⟨fun _ ↦ trivial⟩
  exact @integral_subsampleSampleLaw_aux ι κ α E _ _ _ _ mEmb hsingEmb _ _ _ _ h hh x

/-- Bochner integration of a strongly measurable map $F : \beta \to E$ against
`ProbabilityTheory.subsampleLaw` along a measurable statistic $T : (\iota \to \alpha) \to \beta$
equals `ProbabilityTheory.orderedUStatistic` of the composite kernel $F \circ T$. -/
theorem integral_subsampleLaw {ι κ α β E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : (ι → α) → β} (hT : Measurable T) {F : β → E} (hF : StronglyMeasurable F) (x : κ → α) :
    ∫ z, F z ∂subsampleLaw ι T x = orderedUStatistic (fun y ↦ F (T y)) x := by
  rw [subsampleLaw_def, integral_map hT.aemeasurable hF.aestronglyMeasurable]
  exact integral_subsampleSampleLaw (hF.comp_measurable hT) x

end OrderedUStatistics

section UnbiasednessAndVariance

/-- If a kernel $h : (\iota \to \alpha) \to E$ into a real normed space $E$ is Bochner integrable
under the product probability measure $\mu^{\otimes \iota}$, then the complete ordered
$U$-statistic $x \mapsto U_\iota(h; x)$ is Bochner integrable under $\mu^{\otimes \kappa}$. -/
theorem integrable_orderedUStatistic_pi {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → E}
    (hh_int : Integrable h (Measure.pi fun _ : ι ↦ μ)) :
    Integrable (fun x : κ → α ↦ orderedUStatistic h x) (Measure.pi fun _ : κ ↦ μ) := by
  simp only [orderedUStatistic_def]
  exact (integrable_finsetSum Finset.univ fun e _ ↦ (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : κ ↦ μ) e).integrable_comp_of_integrable hh_int).smul _

/-- Exact finite-sample unbiasedness under product laws: whenever $\iota \hookrightarrow \kappa$ is
nonempty and $h : (\iota \to \alpha) \to E$ is Bochner integrable under $\mu^{\otimes \iota}$ for a
probability measure $\mu$, the expectation of $U_\iota(h; x)$ under $x \sim \mu^{\otimes \kappa}$
equals $\int h\,\mathrm{d}\mu^{\otimes \iota}$. -/
theorem integral_orderedUStatistic_pi {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hne : Nonempty (ι ↪ κ)) (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (ι → α) → E} (hh_int : Integrable h (Measure.pi fun _ : ι ↦ μ)) :
    ∫ x, orderedUStatistic h x ∂Measure.pi (fun _ : κ ↦ μ) =
      ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ) := by
  have hemb_ne : ((Fintype.card (ι ↪ κ) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
  have hmp : ∀ e : ι ↪ κ, MeasurePreserving (fun x : κ → α ↦ x ∘ e)
      (Measure.pi fun _ : κ ↦ μ) (Measure.pi fun _ : ι ↦ μ) :=
    fun e ↦ TauCeti.measurePreserving_pi_comp_embedding (fun _ : κ ↦ μ) e
  have heval_e : ∀ e : ι ↪ κ, ∫ x, h (x ∘ e) ∂Measure.pi (fun _ : κ ↦ μ) =
      ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ) := fun e ↦
    (integral_map (hmp e).measurable.aemeasurable
      (by rw [(hmp e).map_eq]; exact hh_int.aestronglyMeasurable)).symm.trans
      (by rw [(hmp e).map_eq])
  have hint_e : ∀ e : ι ↪ κ,
      Integrable (fun x : κ → α ↦ h (x ∘ e)) (Measure.pi fun _ : κ ↦ μ) :=
    fun e ↦ (hmp e).integrable_comp_of_integrable hh_int
  simp only [orderedUStatistic_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun e _ ↦ hint_e e]
  simp_rw [heval_e, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hemb_ne, one_smul]

/-- Exchangeable finite-sample unbiasedness: if $X : \mathbb{N} \to \Omega \to \alpha$ is
$n$-exchangeable ($m \le n$) under a measure $P$ with $P$-almost everywhere measurable
coordinates $X_0, \dots, X_{n-1}$, and $h : (\mathrm{Fin}\,m \to \alpha) \to E$ is Bochner
integrable under the $m$-prefix law of $X$, then the expectation of
$U_{\mathrm{Fin}\,m}(h; (X_0(\omega), \dots, X_{n-1}(\omega)))$ under $P$ equals the integral of $h$
against the $m$-prefix law. -/
theorem integral_orderedUStatistic_of_exchangeableAt {Ω α E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : ℕ → Ω → α} {m n : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt P X n) (hmn : m ≤ n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) {h : (Fin m → α) → E}
    (hh_int : Integrable h (TauCeti.Probability.prefixLaw P X m)) :
    ∫ ω, orderedUStatistic (ι := Fin m) h (fun i : Fin n ↦ X i.val ω) ∂P =
      ∫ y, h y ∂TauCeti.Probability.prefixLaw P X m := by
  have hlaw : ∀ e : Fin m ↪ Fin n,
      P.map (fun ω ↦ fun i : Fin m ↦ X (e i).val ω) = TauCeti.Probability.prefixLaw P X m :=
    fun e ↦ by simpa only [TauCeti.Probability.blockLaw_def] using
      hexch.blockLaw_eq_prefixLaw_of_injective e e.injective hX
  have hae_sel : ∀ e : Fin m ↪ Fin n, AEMeasurable (fun ω ↦ fun i : Fin m ↦ X (e i).val ω) P :=
    fun e ↦ AEMeasurable.of_eval fun i ↦ hX (e i)
  have hae_h : ∀ e : Fin m ↪ Fin n,
      AEStronglyMeasurable h (P.map (fun ω ↦ fun i : Fin m ↦ X (e i).val ω)) :=
    fun e ↦ by rw [hlaw e]; exact hh_int.aestronglyMeasurable
  have hint_term : ∀ e : Fin m ↪ Fin n,
      Integrable (fun ω ↦ h (fun i : Fin m ↦ X (e i).val ω)) P :=
    fun e ↦ (integrable_map_measure (hae_h e) (hae_sel e)).mp (by rwa [hlaw e])
  have hint_eval : ∀ e : Fin m ↪ Fin n,
      ∫ ω, h (fun i : Fin m ↦ X (e i).val ω) ∂P = ∫ y, h y ∂TauCeti.Probability.prefixLaw P X m :=
    fun e ↦ (integral_map (hae_sel e) (hae_h e)).symm.trans (by rw [hlaw e])
  have hemb_ne : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩).ne'
  simp only [orderedUStatistic_def, Function.comp_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun e _ ↦ hint_term e]
  simp_rw [hint_eval, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hemb_ne, one_smul]

/-- If $h : (\iota \to \alpha) \to E$ belongs to $L^2(\mu^{\otimes \iota})$ for a probability
measure $\mu$, then $x \mapsto U_\iota(h; x)$ belongs to $L^2(\mu^{\otimes \kappa})$. -/
theorem memLp_two_orderedUStatistic_pi {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → E}
    (hh2 : MemLp h 2 (Measure.pi fun _ : ι ↦ μ)) :
    MemLp (fun x : κ → α ↦ orderedUStatistic h x) 2 (Measure.pi fun _ : κ ↦ μ) := by
  simp only [orderedUStatistic_def]
  exact (memLp_finsetSum Finset.univ fun e _ ↦ hh2.comp_measurePreserving
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : κ ↦ μ) e)).const_smul _

private def blockEmbedding {m n : ℕ} (r : Fin (n / m)) : Fin m ↪ Fin n where
  toFun i := ⟨r.val * m + i.val, by
    calc r.val * m + i.val < r.val * m + m := Nat.add_lt_add_left i.isLt _
      _ = (r.val + 1) * m := (Nat.succ_mul r.val m).symm
      _ ≤ (n / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt r.isLt)
      _ ≤ n := Nat.div_mul_le_self n m⟩
  inj' i₁ i₂ h12 := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h12))

private lemma disjoint_range_blockEmbedding {m n : ℕ} {r s : Fin (n / m)} (hrs : r ≠ s) :
    Disjoint (Set.range (blockEmbedding (m := m) (n := n) r))
      (Set.range (blockEmbedding (m := m) (n := n) s)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i₁, rfl⟩ ⟨i₂, heq⟩
  have hval0 : s.val * m + i₂.val = r.val * m + i₁.val := congrArg Fin.val heq
  have hval : m * s.val + i₂.val = m * r.val + i₁.val := by linarith
  have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
  have hdiv : (m * s.val + i₂.val) / m = (m * r.val + i₁.val) / m := congrArg (· / m) hval
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt i₁.isLt,
    Nat.div_eq_of_lt i₂.isLt, Nat.add_zero, Nat.add_zero] at hdiv
  exact hrs (Fin.ext hdiv.symm)

private lemma perm_average_eq_orderedUStatistic {m n : ℕ} (hmn : m ≤ n) {α E : Type*}
    [AddCommMonoid E] [Module ℝ E] (h : (Fin m → α) → E) (x : Fin n → α) (e₀ : Fin m ↪ Fin n) :
    ((Nat.factorial n : ℕ) : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) =
      orderedUStatistic h x := by
  classical
  let act : Equiv.Perm (Fin n) → (Fin m ↪ Fin n) := fun π ↦ e₀.trans π.toEmbedding
  let P : Fin n → Prop := fun j ↦ j ∉ Set.range e₀
  have hcard_compl : Fintype.card (Subtype P) = n - m := by
    dsimp only [P]
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective e₀.injective,
      Fintype.card_fin]
  have hstab_card :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ ∀ i : Fin m, τ (e₀ i) = e₀ i).card =
        (n - m).factorial := by
    rw [← Fintype.card_coe, ← hcard_compl, ← Fintype.card_perm]
    refine Fintype.card_congr
      { toFun := fun τ ↦ τ.val.subtypePerm fun j ↦ by
          have hτ := (Finset.mem_filter.mp τ.property).2
          exact ⟨fun hj ⟨i, hi⟩ ↦ hj ⟨i, by rw [← hi, hτ i]⟩,
            fun hj ⟨i, hi⟩ ↦ hj ⟨i, τ.val.injective (by rw [hτ i, hi])⟩⟩
        invFun := fun γ ↦ ⟨Equiv.Perm.ofSubtype γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ Equiv.Perm.ofSubtype_apply_of_not_mem γ (by simp [P])⟩⟩
        left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext (Equiv.ext fun j ↦ by
          by_cases hj : P j
          · exact Equiv.Perm.ofSubtype_apply_of_mem _ hj
          · dsimp only [P] at hj
            push Not at hj
            obtain ⟨i, rfl⟩ := hj
            exact (Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp [P])).trans
              ((Finset.mem_filter.mp hτ).2 i).symm)
        right_inv := fun γ ↦ by ext ⟨j, hj⟩; simp }
  have hfiber_eq : ∀ e : Fin m ↪ Fin n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ act π = e).card = (n - m).factorial := by
    intro e
    obtain ⟨σ₀, hσ₀⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    rw [← hstab_card]
    refine Finset.card_bij (fun π _ ↦ σ₀⁻¹ * π) ?_ (fun _ _ _ _ ↦ mul_left_cancel) ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have h1 : π (e₀ i) = e i := DFunLike.congr_fun hπ.2 i
      rw [Equiv.Perm.mul_apply, h1, ← hσ₀ i]
      exact σ₀.symm_apply_apply (e₀ i)
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, DFunLike.ext _ _ fun i ↦ ?_⟩,
        by simp⟩
      change (σ₀ * τ) (e₀ i) = e i
      rw [Equiv.Perm.mul_apply, hτ.2 i, hσ₀ i]
  have hsum_act : ∑ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) =
      (n - m).factorial • ∑ e : Fin m ↪ Fin n, h (x ∘ e) := by
    have hfun : ∀ π : Equiv.Perm (Fin n), h (x ∘ π ∘ e₀) = h (x ∘ act π) := fun _ ↦ rfl
    simp_rw [hfun]
    rw [← Finset.sum_fiberwise_of_maps_to (g := act) (fun _ _ ↦ Finset.mem_univ _),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc ∑ π ∈ Finset.univ.filter (fun π ↦ act π = e), h (x ∘ act π)
        = ∑ _ ∈ Finset.univ.filter (fun π ↦ act π = e), h (x ∘ e) :=
          Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
      _ = (n - m).factorial • h (x ∘ e) := by rw [Finset.sum_const, hfiber_eq e]
  have hcard_emb : Fintype.card (Fin m ↪ Fin n) * (n - m).factorial = n.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_div hmn]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n m))
  have hsub_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hemb_ne : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) ≠ 0 := fun h0 ↦ hn_ne <| by
    have : ((Fintype.card (Fin m ↪ Fin n) * (n - m).factorial : ℕ) : ℝ) = 0 := by
      push_cast; rw [h0, zero_mul]
    rwa [hcard_emb] at this
  rw [orderedUStatistic_def, hsum_act, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hcast : ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hcard_emb
  rw [← hcast]
  field_simp [hemb_ne, hsub_ne]

private lemma indepFun_comp_embedding_of_disjoint {ι₁ ι₂ κ α β₁ β₂ : Type*}
    [Finite ι₁] [Finite ι₂] [Fintype κ] [MeasurableSpace α]
    [MeasurableSpace β₁] [MeasurableSpace β₂] (μ : Measure α) [IsProbabilityMeasure μ]
    (e₁ : ι₁ ↪ κ) (e₂ : ι₂ ↪ κ) {f₁ : (ι₁ → α) → β₁} {f₂ : (ι₂ → α) → β₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hdisj : Disjoint (Set.range e₁) (Set.range e₂)) :
    (fun x : κ → α ↦ f₁ (x ∘ e₁)) ⟂ᵢ[Measure.pi fun _ : κ ↦ μ]
      (fun x : κ → α ↦ f₂ (x ∘ e₂)) := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  let S₁ : Finset κ := Finset.univ.image e₁
  let S₂ : Finset κ := Finset.univ.image e₂
  have hSdisj : Disjoint S₁ S₂ := by rw [← Finset.disjoint_coe]; simpa [S₁, S₂] using hdisj
  have hind_sub := (iIndepFun_pi (μ := fun _ : κ ↦ μ) (X := fun _ (a : α) ↦ a)
    (fun _ ↦ aemeasurable_id)).indepFun_finset S₁ S₂ hSdisj (fun _ ↦ measurable_pi_apply _)
  exact hind_sub.comp
    (hf₁.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
      ⟨e₁ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    (hf₂.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply
      ⟨e₂ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))

private lemma integral_comp_measurePreserving_sm {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → E} (hg : StronglyMeasurable g) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans (by rw [hf.map_eq])

private lemma integrable_sq_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 ν) : Integrable (fun ω ↦ (f ω) ^ 2) ν := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Hoeffding's disjoint-block variance bound for complete ordered $U$-statistics: for
$1 \le m \le n$, a probability measure $\mu$, and a measurable square-integrable real kernel
$h \in L^2(\mu^{\otimes m})$, the variance of $x \mapsto U_{\mathrm{Fin}\,m}(h; x)$ under
$\mu^{\otimes n}$ is at most $\mathrm{Var}_{\mu^{\otimes m}}(h) / \lfloor n / m \rfloor$. -/
theorem variance_orderedUStatistic_pi_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh : Measurable h)
    (hh2 : MemLp h 2 (Measure.pi fun _ : Fin m ↦ μ)) :
    Var[fun x : Fin n → α ↦ orderedUStatistic h x; Measure.pi fun _ : Fin n ↦ μ] ≤
      Var[h; Measure.pi fun _ : Fin m ↦ μ] / ((n / m : ℕ) : ℝ) := by
  let πn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let πm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ μ
  let q : ℕ := n / m
  have hq_pos : 0 < q := Nat.div_pos hmn hm
  have hne_q : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  let c : ℝ := ∫ y, h y ∂πm
  let Z : Fin q → (Fin n → α) → ℝ := fun r x ↦ h (x ∘ blockEmbedding r)
  let B : (Fin n → α) → ℝ := fun x ↦ TauCeti.finiteMean ℝ (fun r : Fin q ↦ Z r x)
  have hmp_emb : ∀ e : Fin m ↪ Fin n, MeasurePreserving (fun x : Fin n → α ↦ x ∘ e) πn πm :=
    fun e ↦ TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e
  have hZ_mem : ∀ r : Fin q, MemLp (Z r) 2 πn := fun r ↦
    hh2.comp_measurePreserving (hmp_emb (blockEmbedding r))
  have hZ_mean : ∀ r : Fin q, πn[Z r] = c := fun r ↦
    integral_comp_measurePreserving_sm (hmp_emb (blockEmbedding r)) hh.stronglyMeasurable
  have hZ_indep : Pairwise fun r s : Fin q ↦ Z r ⟂ᵢ[πn] Z s := fun r s hrs ↦
    indepFun_comp_embedding_of_disjoint μ (blockEmbedding r) (blockEmbedding s) hh hh
      (disjoint_range_blockEmbedding hrs)
  have hZ_var : ∀ r : Fin q, ∫ x, (Z r x - c) ^ 2 ∂πn = Var[h; πm] := fun r ↦ by
    rw [variance_eq_integral hh.aemeasurable]
    exact integral_comp_measurePreserving_sm (hmp_emb (blockEmbedding r))
      ((hh.sub_const c).pow_const 2).stronglyMeasurable
  have hB_mse : ∫ x, (B x - c) ^ 2 ∂πn = Var[h; πm] / (q : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hfm := TauCeti.integral_finiteMean_sub_sq hZ_mem hZ_mean hZ_indep
    simp_rw [hZ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hfm
    rw [hfm]
    field_simp [hq_ne]
  have hB_meas : Measurable B := by
    simp only [B, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun r _ ↦
      hh.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hB_mem : MemLp (fun x ↦ B x - c) 2 πn := by
    have hB_eq : B = fun x ↦ ((Fintype.card (Fin q) : ℝ))⁻¹ * ∑ r : Fin q, Z r x :=
      funext fun x ↦ by simp [B, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    have hB2 : MemLp B 2 πn := by
      rw [hB_eq]
      exact (memLp_finsetSum Finset.univ fun r _ ↦ hZ_mem r).const_mul _
    exact hB2.sub (memLp_const c)
  have hmp_perm : ∀ π : Equiv.Perm (Fin n), MeasurePreserving (fun x : Fin n → α ↦ x ∘ π) πn πn :=
    fun π ↦ by
      have hmp := measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) π.symm
      have hfun : (fun x : Fin n → α ↦ x ∘ π) =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm : (Fin n → α) → Fin n → α) := by
        ext x i
        change x (π i) = Equiv.piCongrLeft (fun _ : Fin n ↦ α) π.symm x i
        rw [Equiv.piCongrLeft_apply_eq_cast]
        simp
      rwa [← hfun] at hmp
  have hperm_int : ∀ π : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → α ↦ (B (x ∘ π) - c) ^ 2) πn := fun π ↦
    integrable_sq_of_memLp_two (hB_mem.comp_measurePreserving (hmp_perm π))
  have hperm_mse : ∀ π : Equiv.Perm (Fin n),
      ∫ x, (B (x ∘ π) - c) ^ 2 ∂πn = Var[h; πm] / (q : ℝ) := fun π ↦ by
    rw [← hB_mse]
    exact integral_comp_measurePreserving_sm (hmp_perm π)
      ((hB_meas.sub_const c).pow_const 2).stronglyMeasurable
  have hU_eq_B : ∀ x : Fin n → α, orderedUStatistic h x - c =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) := fun x ↦ by
    have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hsum_B : ((n.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin n), B (x ∘ π) =
        orderedUStatistic h x := by
      simp only [B, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, Z,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin q,
          ∑ π : Equiv.Perm (Fin n), h (x ∘ ⇑π ∘ ⇑(blockEmbedding r)) =
            (n.factorial : ℝ) * orderedUStatistic h x := fun r ↦ by
        have hp := perm_average_eq_orderedUStatistic hmn h x (blockEmbedding r)
        simp only [smul_eq_mul] at hp
        calc ∑ π : Equiv.Perm (Fin n), h (x ∘ ⇑π ∘ ⇑(blockEmbedding r))
            = (n.factorial : ℝ) * (((n.factorial : ℝ))⁻¹ *
                ∑ π : Equiv.Perm (Fin n), h (x ∘ ⇑π ∘ ⇑(blockEmbedding r))) := by field_simp [hn_ne]
          _ = (n.factorial : ℝ) * orderedUStatistic h x := by rw [hp]
      have hassoc : ∀ (r : Fin q) (π : Equiv.Perm (Fin n)),
          h ((x ∘ ⇑π) ∘ ⇑(blockEmbedding r)) = h (x ∘ ⇑π ∘ ⇑(blockEmbedding r)) := fun _ _ ↦ rfl
      simp_rw [hassoc, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne, hq_ne]
    rw [hcard_perm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_perm,
      nsmul_eq_mul, mul_sub, hsum_B]
    field_simp [hn_ne]
  have hpointwise : ∀ x : Fin n → α, (orderedUStatistic h x - c) ^ 2 ≤
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) ^ 2 := fun x ↦ by
    rw [hU_eq_B x, mul_pow]
    have hN_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun _ ↦ (1 : ℝ)) (fun π ↦ B (x ∘ π) - c)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    calc ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ ^ 2 *
          (∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c)) ^ 2
        ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ ^ 2 *
            ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) ^ 2) := by gcongr
      _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
            ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) ^ 2 := by
          have hne := hN_pos.ne'
          field_simp [hne]
  have hU_meas : Measurable (fun x : Fin n → α ↦ orderedUStatistic h x) := by
    simp only [orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
      hh.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hne_emb : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hU_mean : ∫ x, orderedUStatistic h x ∂πn = c :=
    integral_orderedUStatistic_pi hne_emb μ (hh2.integrable one_le_two)
  have hU_sq_int : Integrable (fun x : Fin n → α ↦ (orderedUStatistic h x - c) ^ 2) πn :=
    integrable_sq_of_memLp_two ((memLp_two_orderedUStatistic_pi μ hh2).sub (memLp_const c))
  have hRHS_int : Integrable (fun x : Fin n → α ↦
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
        ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) ^ 2) πn :=
    (integrable_finsetSum Finset.univ fun π _ ↦ hperm_int π).const_mul _
  rw [variance_eq_integral hU_meas.aemeasurable, hU_mean]
  calc ∫ x, (orderedUStatistic h x - c) ^ 2 ∂πn
      ≤ ∫ x, (((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
          ∑ π : Equiv.Perm (Fin n), (B (x ∘ π) - c) ^ 2) ∂πn :=
        integral_mono hU_sq_int hRHS_int hpointwise
    _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
          ∑ π : Equiv.Perm (Fin n), ∫ x, (B (x ∘ π) - c) ^ 2 ∂πn := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun π _ ↦ hperm_int π]
    _ = Var[h; πm] / (q : ℝ) := by
        simp_rw [hperm_mse, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hN_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hN_ne]

end UnbiasednessAndVariance

section CouplingAndPolitisRomano

/-- Uniform collision coupling between without-replacement subsampling and Efron's bootstrap: for a
nonempty finite population index $\kappa$ with measurable singletons, a finite resample index
$\iota$ with $\iota \hookrightarrow \kappa$ nonempty, any sample $x : \kappa \to \alpha$, any
measurable statistic $T : (\iota \to \alpha) \to \beta$, and any measurable event $B \subseteq
\beta$, the discrepancy between `ProbabilityTheory.subsampleLaw` and
`ProbabilityTheory.bootstrapLaw` is at most $\binom{|\iota|}{2} / |\kappa|$. -/
theorem abs_measureReal_subsampleLaw_sub_bootstrapLaw_le {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [MeasurableSpace α]
    [MeasurableSpace β] (hne : Nonempty (ι ↪ κ)) (x : κ → α) {T : (ι → α) → β} (hT : Measurable T)
    {B : Set β} (hB : MeasurableSet B) :
    |(subsampleLaw ι T x).real B - (bootstrapLaw ι T x).real B| ≤
      ((Fintype.card ι).choose 2 : ℝ) / (Fintype.card κ : ℝ) := by
  obtain ⟨e₀⟩ := hne
  have hQ_prob : IsProbabilityMeasure
      (TauCeti.Probability.sampleWithoutReplacement (ι := ι) (Measure.dirac x)) :=
    TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) e₀
  have hP_prob : IsProbabilityMeasure
      (TauCeti.Probability.sampleWithReplacement (ι := ι) (Measure.dirac x)) :=
    TauCeti.Probability.isProbabilityMeasure_sampleWithReplacement (Measure.dirac x)
  have h1 := TauCeti.Probability.sampleWithoutReplacement_le_sampleWithReplacement_add
    (ρ := Measure.dirac x) (ι := ι) (T ⁻¹' B)
  have h2 := TauCeti.Probability.sampleWithReplacement_le_sampleWithoutReplacement_add
    (ρ := Measure.dirac x) (ι := ι) (T ⁻¹' B)
  have hκ_ne : (Fintype.card κ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have herr_ne_top : ((Fintype.card ι).choose 2 : ℝ≥0∞) / Fintype.card κ ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hκ_ne
  have hQ_ne_top :
      TauCeti.Probability.sampleWithoutReplacement (ι := ι) (Measure.dirac x) (T ⁻¹' B) ≠ ⊤ :=
    measure_ne_top _ _
  have hP_ne_top :
      TauCeti.Probability.sampleWithReplacement (ι := ι) (Measure.dirac x) (T ⁻¹' B) ≠ ⊤ :=
    measure_ne_top _ _
  have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hP_ne_top, herr_ne_top⟩) h1
  rw [ENNReal.toReal_add hP_ne_top herr_ne_top, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at h1r
  have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hQ_ne_top, herr_ne_top⟩) h2
  rw [ENNReal.toReal_add hQ_ne_top herr_ne_top, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at h2r
  rw [subsampleLaw_def, bootstrapLaw_def, map_measureReal_apply hT hB, map_measureReal_apply hT hB,
    subsampleSampleLaw_eq_sampleWithoutReplacement_dirac,
    bootstrapSampleLaw_eq_sampleWithReplacement_dirac]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Politis and Romano's subsampling empirical cumulative distribution estimator
$\widehat{L}_{n, m}(x; t) = U_{\mathrm{Fin}\,m}(y \mapsto \mathbf{1}_{(-\infty, t]}(T(y)); x)$
for a real-valued statistic $T : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$ on an observed sample
$x : \mathrm{Fin}\,n \to \alpha$. -/
noncomputable def subsamplingCdf {m n : ℕ} {α : Type*} (T : (Fin m → α) → ℝ)
    (x : Fin n → α) (t : ℝ) : ℝ :=
  orderedUStatistic (fun y : Fin m → α ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (T y)) x

/-- Defining formula for `ProbabilityTheory.subsamplingCdf`. -/
lemma subsamplingCdf_def {m n : ℕ} {α : Type*} (T : (Fin m → α) → ℝ) (x : Fin n → α) (t : ℝ) :
    subsamplingCdf T x t =
      orderedUStatistic (fun y : Fin m → α ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (T y)) x :=
  rfl

/-- For every measurable statistic $T : (\mathrm{Fin}\,m \to \alpha) \to \mathbb{R}$,
`ProbabilityTheory.subsamplingCdf` coincides with the real mass assigned to $(-\infty, t]$ by
`ProbabilityTheory.subsampleLaw` (including the empty-embedding zero boundary case $m > n$). -/
theorem subsamplingCdf_eq_measureReal_subsampleLaw {m n : ℕ} {α : Type*}
    [MeasurableSpace α] {T : (Fin m → α) → ℝ} (hT : Measurable T) (x : Fin n → α) (t : ℝ) :
    subsamplingCdf T x t = (subsampleLaw (Fin m) T x).real (Set.Iic t) := by
  have hind_sm : StronglyMeasurable (Set.indicator (Set.Iic t) (1 : ℝ → ℝ)) :=
    (measurable_const.indicator measurableSet_Iic).stronglyMeasurable
  exact (integral_subsampleLaw hT hind_sm x).symm.trans (integral_indicator_one measurableSet_Iic)

private lemma memLp_two_indicator_Iic_comp {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {T : (Fin m → α) → ℝ} (hT : Measurable T) (t : ℝ) :
    MemLp (fun y : Fin m → α ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (T y))
      2 (Measure.pi fun _ : Fin m ↦ μ) := by
  have hpre : (fun y : Fin m → α ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (T y)) =
      (T ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [hpre]
  exact memLp_indicator_const 2 (hT measurableSet_Iic).nullMeasurableSet (1 : ℝ)
    (Or.inr (measure_ne_top _ _))

private lemma variance_indicator_one {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {s : Set Ω} (hs : MeasurableSet s) :
    Var[s.indicator (fun _ ↦ (1 : ℝ)); ν] = ν.real s * (1 - ν.real s) := by
  let f : Ω → ℝ := s.indicator (1 : Ω → ℝ)
  have hf_meas : Measurable f := measurable_const.indicator hs
  have hf_mean : ∫ ω, f ω ∂ν = ν.real s := integral_indicator_one hs
  have hf_sq : ∀ ω, (f ω - ν.real s) ^ 2 = (1 - 2 * ν.real s) * f ω + (ν.real s) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp only [f, Set.indicator_of_mem hω, Pi.one_apply]; ring
    · simp only [f, Set.indicator_of_notMem hω]; ring
  have hf_int : Integrable f ν := (integrable_const (1 : ℝ)).indicator hs
  rw [show (s.indicator fun _ : Ω ↦ (1 : ℝ)) = f from rfl,
    variance_eq_integral hf_meas.aemeasurable, hf_mean]
  simp_rw [hf_sq]
  rw [integral_add (hf_int.const_mul _) (integrable_const _), integral_const_mul, hf_mean,
    integral_const, probReal_univ, one_smul]
  ring

/-- Exact finite-sample unbiasedness of `ProbabilityTheory.subsamplingCdf`: for $m \le n$, a
probability measure $\mu$, and a measurable statistic $T : (\mathrm{Fin}\,m \to \alpha) \to
\mathbb{R}$, the expectation of $\widehat{L}_{n, m}(x; t)$ under $x \sim \mu^{\otimes n}$ equals
the true finite-sample cumulative distribution $F_m(t) = (\mu^{\otimes m} \circ T^{-1})((-\infty,
t])$. -/
theorem integral_subsamplingCdf_pi {m n : ℕ} (hmn : m ≤ n) {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {T : (Fin m → α) → ℝ} (hT : Measurable T) (t : ℝ) :
    ∫ x : Fin n → α, subsamplingCdf T x t ∂Measure.pi (fun _ : Fin n ↦ μ) =
      ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hmem := memLp_two_indicator_Iic_comp μ hT t
  simp_rw [subsamplingCdf_def]
  rw [integral_orderedUStatistic_pi hne μ (hmem.integrable one_le_two),
    map_measureReal_apply hT measurableSet_Iic, ← integral_indicator_one (hT measurableSet_Iic)]
  rfl

/-- Politis--Romano variance-form mean-square error bound for `ProbabilityTheory.subsamplingCdf`:
for $1 \le m \le n$, a probability measure $\mu$, and measurable $T : (\mathrm{Fin}\,m \to \alpha)
\to \mathbb{R}$, the mean-square error of $\widehat{L}_{n, m}(\cdot; t)$ around $F_m(t)$ under
$\mu^{\otimes n}$ is at most $F_m(t)(1 - F_m(t)) / \lfloor n / m \rfloor$. -/
theorem integral_subsamplingCdf_sub_sq_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {T : (Fin m → α) → ℝ} (hT : Measurable T) (t : ℝ) :
    ∫ x : Fin n → α,
        (subsamplingCdf T x t - ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)) ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t) *
        (1 - ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)) /
        ((n / m : ℕ) : ℝ) := by
  let ht_kern : (Fin m → α) → ℝ := fun y ↦ Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ)) (T y)
  have hkern_meas : Measurable ht_kern := (measurable_const.indicator measurableSet_Iic).comp hT
  have hU_meas : Measurable (fun x : Fin n → α ↦ subsamplingCdf T x t) := by
    simp only [subsamplingCdf_def, orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
      hkern_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hvar_eq :
      ∫ x : Fin n → α,
          (subsamplingCdf T x t - ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)) ^ 2
          ∂Measure.pi (fun _ : Fin n ↦ μ) =
        Var[fun x : Fin n → α ↦ orderedUStatistic ht_kern x; Measure.pi fun _ : Fin n ↦ μ] := by
    rw [← integral_subsamplingCdf_pi hmn μ hT t, ← variance_eq_integral hU_meas.aemeasurable]; rfl
  have hvar_kern :
      Var[ht_kern; Measure.pi fun _ : Fin m ↦ μ] =
        ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t) *
          (1 - ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)) := by
    change Var[(T ⁻¹' Set.Iic t).indicator (fun _ ↦ (1 : ℝ)); _] = _
    rw [variance_indicator_one _ (hT measurableSet_Iic), map_measureReal_apply hT measurableSet_Iic]
  rw [hvar_eq, ← hvar_kern]
  exact variance_orderedUStatistic_pi_le hm hmn μ hkern_meas (memLp_two_indicator_Iic_comp μ hT t)

/-- Distribution-free worst-case mean-square error bound for `ProbabilityTheory.subsamplingCdf`:
for $1 \le m \le n$, the mean-square error of $\widehat{L}_{n, m}(\cdot; t)$ around $F_m(t)$ under
$\mu^{\otimes n}$ is at most $1 / (4 \lfloor n / m \rfloor)$. -/
theorem integral_subsamplingCdf_sub_sq_le_one_div_four_mul {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {T : (Fin m → α) → ℝ} (hT : Measurable T) (t : ℝ) :
    ∫ x : Fin n → α,
        (subsamplingCdf T x t - ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)) ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      1 / (4 * ((n / m : ℕ) : ℝ)) := by
  set p : ℝ := ((Measure.pi fun _ : Fin m ↦ μ).map T).real (Set.Iic t)
  have hq_pos : (0 : ℝ) < ((n / m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hmn hm)
  have hp_le : p * (1 - p) ≤ 1 / 4 := by linarith [sq_nonneg (p - 1 / 2)]
  refine (integral_subsamplingCdf_sub_sq_le hm hmn μ hT t).trans ?_
  calc p * (1 - p) / ((n / m : ℕ) : ℝ)
      ≤ (1 / 4) / ((n / m : ℕ) : ℝ) := div_le_div_of_nonneg_right hp_le hq_pos.le
    _ = 1 / (4 * ((n / m : ℕ) : ℝ)) := by have hne := hq_pos.ne'; field_simp [hne]

end CouplingAndPolitisRomano

section Witnesses

private lemma fin_two_zero_two_injective : Function.Injective (![0, 2] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- On the two-point sample $![0, 2] : \mathrm{Fin}\,2 \to \mathbb{R}$, without-replacement
subsampling of size $2$ assigns probability $0$ to the diagonal collision event $\{y : y_0 =
y_1\}$. -/
theorem measureReal_subsampleSampleLaw_diag_fin_two_zero_two :
    (subsampleSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)).real {y : Fin 2 → ℝ | y 0 = y 1} = 0 := by
  have hmeas_diag : MeasurableSet {y : Fin 2 → ℝ | y 0 = y 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hsel : Measurable (fun k : Fin 2 → Fin 2 ↦ fun i : Fin 2 ↦ (![0, 2] : Fin 2 → ℝ) (k i)) :=
    measurable_of_finite _
  rw [subsampleSampleLaw_def, map_measureReal_apply hsel hmeas_diag, measureReal_def]
  have hinter : {k : Fin 2 → Fin 2 | Function.Injective k} ∩
      ((fun k i ↦ (![0, 2] : Fin 2 → ℝ) (k i)) ⁻¹' {y : Fin 2 → ℝ | y 0 = y 1}) = ∅ := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun hinj heq ↦ absurd (hinj (fin_two_zero_two_injective heq)) (by decide)
  rw [uniformOn, cond_apply (Set.toFinite _).measurableSet, hinter, measure_empty, mul_zero,
    ENNReal.toReal_zero]

/-- On the two-point sample $![0, 2] : \mathrm{Fin}\,2 \to \mathbb{R}$, Efron's with-replacement
bootstrap of size $2$ assigns probability $1 / 2$ to the diagonal collision event $\{y : y_0 =
y_1\}$. -/
theorem measureReal_bootstrapSampleLaw_diag_fin_two_zero_two :
    (bootstrapSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)).real {y : Fin 2 → ℝ | y 0 = y 1} =
      1 / 2 := by
  have hmeas_diag : MeasurableSet {y : Fin 2 → ℝ | y 0 = y 1} :=
    measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
  have hsel : Measurable (fun k : Fin 2 → Fin 2 ↦ fun i : Fin 2 ↦ (![0, 2] : Fin 2 → ℝ) (k i)) :=
    measurable_of_finite _
  rw [bootstrapSampleLaw_eq_map_uniformOn (Fin 2) (![0, 2] : Fin 2 → ℝ),
    map_measureReal_apply hsel hmeas_diag, measureReal_def]
  have hpre : (fun k : Fin 2 → Fin 2 ↦ fun i : Fin 2 ↦ (![0, 2] : Fin 2 → ℝ) (k i)) ⁻¹'
      {y : Fin 2 → ℝ | y 0 = y 1} = {k : Fin 2 → Fin 2 | k 0 = k 1} :=
    Set.ext fun _ ↦ fin_two_zero_two_injective.eq_iff
  rw [hpre, TauCeti.Probability.uniformOn_apply_eq_apply 0 1 (by decide)]
  norm_num

/-- Sharpness witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ showing that the collision bound
$\binom{2}{2} / 2 = 1 / 2$ of `ProbabilityTheory.abs_measureReal_subsampleLaw_sub_bootstrapLaw_le`
is attained with equality on $\{y : y_0 = y_1\}$. -/
theorem abs_measureReal_subsampleSampleLaw_sub_bootstrapSampleLaw_diag_fin_two :
    |(subsampleSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)).real {y : Fin 2 → ℝ | y 0 = y 1} -
      (bootstrapSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)).real {y : Fin 2 → ℝ | y 0 = y 1}| =
      ((Fintype.card (Fin 2)).choose 2 : ℝ) / (Fintype.card (Fin 2) : ℝ) := by
  rw [measureReal_subsampleSampleLaw_diag_fin_two_zero_two,
    measureReal_bootstrapSampleLaw_diag_fin_two_zero_two, Fintype.card_fin]
  norm_num

/-- Non-tautology separation witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a sample where
`ProbabilityTheory.subsampleSampleLaw` and `ProbabilityTheory.bootstrapSampleLaw` are distinct
measures. -/
theorem exists_subsampleSampleLaw_ne_bootstrapSampleLaw_fin_two :
    ∃ x : Fin 2 → ℝ, subsampleSampleLaw (Fin 2) x ≠ bootstrapSampleLaw (Fin 2) x := by
  refine ⟨![0, 2], fun heq ↦ ?_⟩
  have h := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν.real {y : Fin 2 → ℝ | y 0 = y 1}) heq
  rw [measureReal_subsampleSampleLaw_diag_fin_two_zero_two,
    measureReal_bootstrapSampleLaw_diag_fin_two_zero_two] at h
  norm_num at h

/-- For a constant real kernel $y \mapsto c$ and nonempty $\iota \hookrightarrow \kappa$, the
$U$-statistic variance under $\mu^{\otimes \kappa}$ vanishes identically. -/
theorem variance_orderedUStatistic_const_pi {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [Nonempty (ι ↪ κ)] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    Var[fun x : κ → α ↦ orderedUStatistic (fun _ : ι → α ↦ c) x; Measure.pi fun _ : κ ↦ μ] = 0 := by
  simp_rw [orderedUStatistic_const]
  rw [variance_eq_integral measurable_const.aemeasurable, integral_const, probReal_univ, one_smul]
  simp

/-- On $\mathrm{Fin}\,2 \to \mathbb{R}$ under the two-point uniform law on $\{0, 2\}$, the
degree-$1$ ordered $U$-statistic of coordinate evaluation $y \mapsto y(0)$ has strictly positive
variance $1 / 2$ (attaining Hoeffding's bound $\mathrm{Var}_\mu(\mathrm{id}) / 2 = 1 / 2$). -/
theorem variance_orderedUStatistic_eval_zero_fin_two_pos :
    0 < Var[fun x : Fin 2 → ℝ ↦ orderedUStatistic (fun y : Fin 1 → ℝ ↦ y 0) x;
      bootstrapSampleLaw (Fin 2) (![0, 2] : Fin 2 → ℝ)] := by
  have heq : (fun x : Fin 2 → ℝ ↦ orderedUStatistic (fun y : Fin 1 → ℝ ↦ y 0) x) =
      fun x : Fin 2 → ℝ ↦ ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, x i := funext fun x ↦ by
    let Φ : (Fin 1 ↪ Fin 2) ≃ Fin 2 :=
      { toFun := fun e ↦ e 0
        invFun := fun j ↦ ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
        left_inv := fun e ↦ by ext a; rw [Subsingleton.elim a 0]; rfl
        right_inv := fun _ ↦ rfl }
    rw [orderedUStatistic_def, Fintype.card_congr Φ, smul_eq_mul]
    exact congrArg _ (Fintype.sum_equiv Φ (fun e ↦ x (e 0)) (fun j ↦ x j) fun _ ↦ rfl)
  rw [heq]
  exact variance_sampleMean_bootstrapSampleLaw_fin_two_zero_two_pos

/-- Active non-vacuity witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a probability measure
$\mu$ on $\mathbb{R}$ and a measurable square-integrable kernel $h : (\mathrm{Fin}\,1 \to
\mathbb{R}) \to \mathbb{R}$ with positive $U$-statistic variance under $\mu^{\otimes 2}$. -/
theorem exists_variance_orderedUStatistic_pi_pos_fin_two :
    ∃ (μ : Measure ℝ) (h : (Fin 1 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ Measurable h ∧ MemLp h 2 (Measure.pi fun _ : Fin 1 ↦ μ) ∧
      0 < Var[fun x : Fin 2 → ℝ ↦ orderedUStatistic h x; Measure.pi fun _ : Fin 2 ↦ μ] := by
  have hm1 : MemLp (id : ℝ → ℝ) 2
      (TauCeti.Probability.empiricalMeasureOfFintype (![0, 2] : Fin 2 → ℝ) : Measure ℝ) := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
    exact fun _ _ ↦
      (integrable_dirac' (measurable_id.stronglyMeasurable.norm.pow 2) (by simp)).smul_measure
        (by simp)
  have hh_mem : MemLp (fun y : Fin 1 → ℝ ↦ y 0) 2
      (Measure.pi fun _ : Fin 1 ↦
        (TauCeti.Probability.empiricalMeasureOfFintype (![0, 2] : Fin 2 → ℝ) : Measure ℝ)) :=
    hm1.comp_measurePreserving (measurePreserving_eval _ 0)
  refine ⟨(TauCeti.Probability.empiricalMeasureOfFintype (![0, 2] : Fin 2 → ℝ) : Measure ℝ),
    fun y ↦ y 0, inferInstance, measurable_pi_apply 0, hh_mem, ?_⟩
  rw [← bootstrapSampleLaw_eq_pi (Fin 2) (![0, 2] : Fin 2 → ℝ)]
  exact variance_orderedUStatistic_eval_zero_fin_two_pos

/-- Non-tautology witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ exhibiting a probability measure $\mu$
on $\mathbb{R}$ and a measurable square-integrable kernel with zero $U$-statistic variance under
$\mu^{\otimes 2}$. -/
theorem exists_variance_orderedUStatistic_pi_eq_zero_fin_two :
    ∃ (μ : Measure ℝ) (h : (Fin 1 → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ Measurable h ∧ MemLp h 2 (Measure.pi fun _ : Fin 1 ↦ μ) ∧
      Var[fun x : Fin 2 → ℝ ↦ orderedUStatistic h x; Measure.pi fun _ : Fin 2 ↦ μ] = 0 := by
  have hne : Nonempty (Fin 1 ↪ Fin 2) := ⟨⟨Fin.castLE (by decide), Fin.castLE_injective _⟩⟩
  exact ⟨Measure.dirac 0, fun _ ↦ 0, inferInstance, measurable_const, memLp_const 0,
    variance_orderedUStatistic_const_pi (Measure.dirac 0) 0⟩

end Witnesses

end ProbabilityTheory
