module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Exchangeability.Family

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.Probability.Exchangeability.FullyExchangeable
import TauCeti.Probability.Exchangeability.IID

/-!
# Exchangeable Coordinate Vectors, Permutation Randomization, and Lebesgue Hyperplane Nullity

This module develops distributional symmetry of bundled random coordinate families
$\xi : \Omega \to \iota \to \alpha$ under coordinate permutations $\mathrm{Perm}(\iota)$, bridges
coordinate-vector exchangeability with sequence and finite-block family exchangeability in
`TauCeti.Probability`, establishes Fubini-type permutation randomization identities and supremum
bounds, and proves Lebesgue hyperplane nullity and almost-sure non-degeneracy of absolutely
continuous random vectors on $\mathbb{R}^\iota$ together with the uniform unit-cube law.

## Main declarations

- `ProbabilityTheory.IsExchangeable`: invariance of the pushforward law of a random coordinate
  family $\xi : \Omega \to \iota \to \alpha$ under all permutations
  $\sigma \in \mathrm{Perm}(\iota)$.
- `ProbabilityTheory.isExchangeable_iff_fullyExchangeable`,
  `ProbabilityTheory.isExchangeable_iff_exchangeable`,
  `ProbabilityTheory.IsExchangeable.exchangeableFamily`,
  `ProbabilityTheory.isExchangeable_iff_exchangeableFamily`: two-way bridges between bundled
  coordinate-vector exchangeability and `TauCeti.Probability.FullyExchangeable`,
  `TauCeti.Probability.Exchangeable`, and `TauCeti.Probability.ExchangeableFamily`.
- `ProbabilityTheory.IsExchangeable.comp_embedding`,
  `ProbabilityTheory.IsExchangeable.of_iIndepFun_of_identDistrib`: closure of exchangeability under
  injective coordinate embeddings and countable mutually independent identically distributed
  coordinate families.
- `ProbabilityTheory.IsExchangeable.measureReal_eq_integral_measureReal_perm`,
  `ProbabilityTheory.IsExchangeable.measureReal_le_sSup_measureReal_perm`,
  `ProbabilityTheory.IsExchangeable.measureReal_le_iSup_measureReal_perm`: Fubini-type permutation
  randomization identity and deterministic supremum bounds.
- `MeasureTheory.volume_hyperplane_eq_zero`,
  `ProbabilityTheory.ae_sum_mul_ne_zero_of_map_absolutelyContinuous`,
  `ProbabilityTheory.ae_injective_of_map_absolutelyContinuous`: Lebesgue nullity of proper linear
  hyperplanes in $\mathbb{R}^\iota$ and almost-sure linear non-vanishing and coordinate injectivity
  under Lebesgue absolute continuity.
- `ProbabilityTheory.unitCubeMeasure`, `ProbabilityTheory.exists_isExchangeable`,
  `ProbabilityTheory.exists_not_isExchangeable`: uniform unit-cube probability measure on
  $[0, 1]^\iota$ and nontrivial positive and negative witnesses for
  `ProbabilityTheory.IsExchangeable`.

## References

* Leonardo Cella, Ryan Martin, *Validity, consonant plausibility measures, and conformal
  prediction*, arXiv:2001.09225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ExchangeableDefsAndBridges

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι κ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A random coordinate family $\xi : \Omega \to \iota \to \alpha$ on a measure space
$(\Omega, \mu)$ is exchangeable if for every permutation $\sigma \in \mathrm{Perm}(\iota)$, the
coordinate-permuted
map $\omega \mapsto \xi(\omega) \circ \sigma$ has the same pushforward measure under $\mu$ as
$\xi$. -/
def IsExchangeable (ξ : Ω → ι → α) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι, Measure.map (fun ω j ↦ ξ ω (σ j)) μ = Measure.map ξ μ

/-- Characterization of `ProbabilityTheory.IsExchangeable` as pushforward invariance of $\xi$ under
every coordinate permutation $\sigma \in \mathrm{Perm}(\iota)$. -/
@[simp, grind =]
lemma isExchangeable_iff {ξ : Ω → ι → α} {μ : Measure Ω} :
    IsExchangeable ξ μ ↔
      ∀ σ : Equiv.Perm ι, Measure.map (fun ω j ↦ ξ ω (σ j)) μ = Measure.map ξ μ :=
  Iff.rfl

/-- For an exchangeable random coordinate family $\xi$, permuting coordinates by $\sigma$ preserves
the pushforward measure under $\mu$. -/
lemma IsExchangeable.map_comp_perm {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (σ : Equiv.Perm ι) :
    Measure.map (fun ω j ↦ ξ ω (σ j)) μ = Measure.map ξ μ :=
  hξ σ

/-- A random coordinate family with constant coordinate value $a \in \alpha$ is exchangeable on any
measure space. -/
lemma isExchangeable_const (a : α) (μ : Measure Ω) :
    IsExchangeable (fun (_ : Ω) (_ : ι) ↦ a) μ :=
  fun _ ↦ rfl

/-- Permuting the coordinates of a measurable map $\xi : \Omega \to \iota \to \alpha$ by
$\sigma \in \mathrm{Perm}(\iota)$ preserves measurability. -/
lemma measurable_comp_perm {ξ : Ω → ι → α} (hξ : Measurable ξ) (σ : Equiv.Perm ι) :
    Measurable (fun ω j ↦ ξ ω (σ j)) :=
  (Measurable.of_eval fun j ↦ measurable_pi_apply (σ j)).comp hξ

/-- Permuting the coordinates of a $\mu$-almost everywhere measurable map
$\xi : \Omega \to \iota \to \alpha$ by $\sigma \in \mathrm{Perm}(\iota)$ preserves almost everywhere
measurability. -/
lemma aemeasurable_comp_perm {ξ : Ω → ι → α} {μ : Measure Ω} (hξ : AEMeasurable ξ μ)
    (σ : Equiv.Perm ι) : AEMeasurable (fun ω j ↦ ξ ω (σ j)) μ :=
  (measurable_comp_perm measurable_id σ).comp_aemeasurable hξ

/-- If $\xi$ is exchangeable under $\mu$ and $\mu$-almost everywhere measurable, then for every
measurable set $E \subseteq (\iota \to \alpha)$ and every $\sigma \in \mathrm{Perm}(\iota)$,
$\mu\{\omega \mid \xi(\omega) \circ \sigma \in E\} = \mu\{\omega \mid \xi(\omega) \in E\}$. -/
lemma IsExchangeable.measure_preimage_comp_perm {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (σ : Equiv.Perm ι)
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    μ {ω | (fun j ↦ ξ ω (σ j)) ∈ E} = μ {ω | ξ ω ∈ E} := by
  have h₁ := Measure.map_apply_of_aemeasurable (aemeasurable_comp_perm hξ_meas σ) hE
  have h₂ := Measure.map_apply_of_aemeasurable hξ_meas hE
  exact h₁.symm.trans ((congr_arg (fun m : Measure (ι → α) ↦ m E) (hξ σ)).trans h₂)

/-- Real-measure form of coordinate permutation invariance for measurable preimage events of an
exchangeable random coordinate family. -/
lemma IsExchangeable.measureReal_preimage_comp_perm {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (σ : Equiv.Perm ι)
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    μ.real {ω | (fun j ↦ ξ ω (σ j)) ∈ E} = μ.real {ω | ξ ω ∈ E} := by
  simp only [measureReal_def, hξ.measure_preimage_comp_perm hξ_meas σ hE]

/-- For an $\mathbb{N}$-indexed process $X : \mathbb{N} \to \Omega \to \alpha$, bundled
exchangeability of $\omega \mapsto (n \mapsto X_n(\omega))$ under $\mu$ coincides with full
permutation invariance `TauCeti.Probability.FullyExchangeable` of the path law of $X$. -/
theorem isExchangeable_iff_fullyExchangeable {X : ℕ → Ω → α} {μ : Measure Ω} :
    IsExchangeable (fun ω n ↦ X n ω) μ ↔ TauCeti.Probability.FullyExchangeable μ X := by
  constructor
  · intro h π
    rw [TauCeti.Probability.pathLaw_def]
    exact h π
  · intro h π
    have hπ := h.permute π
    rwa [TauCeti.Probability.pathLaw_def] at hπ

/-- On a finite measure space with $\mu$-almost everywhere measurable coordinates, bundled
exchangeability of $\omega \mapsto (n \mapsto X_n(\omega))$ is equivalent to sequence
exchangeability `TauCeti.Probability.Exchangeable`. -/
theorem isExchangeable_iff_exchangeable {X : ℕ → Ω → α} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ i, AEMeasurable (X i) μ) :
    IsExchangeable (fun ω n ↦ X n ω) μ ↔ TauCeti.Probability.Exchangeable μ X :=
  isExchangeable_iff_fullyExchangeable.trans
    (TauCeti.Probability.exchangeable_iff_fullyExchangeable hX).symm

/-- Any exchangeable, $\mu$-almost everywhere measurable coordinate family
$\xi : \Omega \to \iota \to \alpha$ induces a finite-block exchangeable family
`TauCeti.Probability.ExchangeableFamily` over an arbitrary index set $\iota$ and measure $\mu$. -/
theorem IsExchangeable.exchangeableFamily {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) :
    TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ ξ ω i) := by
  rw [TauCeti.Probability.exchangeableFamily_iff]
  intro m k l hk hl
  obtain ⟨σ, _, hσ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq ⟨k, hk⟩ ⟨l, hl⟩
  have hproj : Measurable (fun (x : ι → α) (i : Fin m) ↦ x (k i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hcomp_l : (fun ω (i : Fin m) ↦ ξ ω (l i)) =
      (fun (x : ι → α) (i : Fin m) ↦ x (k i)) ∘ (fun ω j ↦ ξ ω (σ j)) := by
    ext ω i
    exact (congr_arg (ξ ω) (hσ i)).symm
  have hcomp_k : (fun ω (i : Fin m) ↦ ξ ω (k i)) =
      (fun (x : ι → α) (i : Fin m) ↦ x (k i)) ∘ ξ := rfl
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def, hcomp_k, hcomp_l,
    ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (aemeasurable_comp_perm hξ_meas σ),
    hξ σ, AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hξ_meas]

/-- Over a countable index set $\iota$ and a finite measure $\mu$, bundled coordinate-vector
exchangeability of a $\mu$-almost everywhere measurable map $\xi : \Omega \to \iota \to \alpha$ is
equivalent to finite-block exchangeability `TauCeti.Probability.ExchangeableFamily`. -/
theorem isExchangeable_iff_exchangeableFamily [Countable ι] {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ_meas : AEMeasurable ξ μ) :
    IsExchangeable ξ μ ↔ TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ ξ ω i) := by
  refine ⟨fun hξ ↦ hξ.exchangeableFamily hξ_meas, fun hfam σ ↦ ?_⟩
  have hcoord : ∀ i : ι, AEMeasurable (fun ω ↦ ξ ω i) μ :=
    fun i ↦ (measurable_pi_apply i).comp_aemeasurable hξ_meas
  exact hfam.map_eq_of_injective hcoord σ.injective Function.injective_id

/-- Restricting an exchangeable, $\mu$-almost everywhere measurable coordinate family
$\xi : \Omega \to \iota \to \alpha$ along an injective embedding $e : \kappa \hookrightarrow \iota$
yields an exchangeable coordinate family. -/
theorem IsExchangeable.comp_embedding {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ) (e : κ ↪ ι) :
    IsExchangeable (fun ω j ↦ ξ ω (e j)) μ := by
  intro σ
  let σ' : Equiv.Perm ι := σ.viaEmbedding e
  have h_proj_meas : Measurable (fun (x : ι → α) (j : κ) ↦ x (e j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (e j)
  have h_eq : (fun ω (j : κ) ↦ ξ ω (e (σ j))) =
      (fun (x : ι → α) (j : κ) ↦ x (e j)) ∘ (fun ω i ↦ ξ ω (σ' i)) := by
    ext ω j
    simp [σ', Equiv.Perm.viaEmbedding_apply]
  have h_rhs : (fun ω (j : κ) ↦ ξ ω (e j)) = (fun (x : ι → α) (j : κ) ↦ x (e j)) ∘ ξ := rfl
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable h_proj_meas.aemeasurable
    (aemeasurable_comp_perm hξ_meas σ'),
    hξ σ', AEMeasurable.map_map_of_aemeasurable h_proj_meas.aemeasurable hξ_meas, ← h_rhs]

/-- Over a countable index set $\iota$, if the coordinates of $\xi : \Omega \to \iota \to \alpha$
are mutually independent and pairwise identically distributed on a probability space
$(\Omega, \mu)$,
then $\xi$ is exchangeable under $\mu$. -/
theorem IsExchangeable.of_iIndepFun_of_identDistrib [Countable ι] {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (h_ident : ∀ i j : ι, IdentDistrib (fun ω ↦ ξ ω i) (fun ω ↦ ξ ω j) μ μ) :
    IsExchangeable ξ μ := by
  rcases isEmpty_or_nonempty ι with h_empty | ⟨⟨i₀⟩⟩
  · intro σ
    exact congr_arg (fun f : Ω → ι → α ↦ Measure.map f μ) (Subsingleton.elim _ _)
  · have hξ_meas : AEMeasurable ξ μ :=
      AEMeasurable.of_eval fun i ↦ (h_ident i i₀).aemeasurable_fst
    exact (isExchangeable_iff_exchangeableFamily hξ_meas).mpr
      (TauCeti.Probability.MixedIID.of_iIndepFun_identDistrib_at i₀ h_indep
        (fun i ↦ h_ident i i₀)).exchangeableFamily

end ProbabilityTheory

end ExchangeableDefsAndBridges

section PermutationRandomization

open MeasureTheory

namespace ProbabilityTheory

private lemma measureReal_perm_nonneg_eq_inter {ι α : Type*} [MeasurableSpace (Equiv.Perm ι)]
    (ν : Measure (Equiv.Perm ι)) {S : Set (Equiv.Perm ι)} (hS : ν Sᶜ = 0)
    (f : (ι → α) → ℝ) (x : ι → α) :
    ν.real {σ : Equiv.Perm ι | 0 ≤ f (fun j ↦ x (σ j))} =
      ν.real {σ : Equiv.Perm ι | σ ∈ S ∧ 0 ≤ f (fun j ↦ x (σ j))} := by
  rw [measureReal_def, measureReal_def]
  congr 1
  have h_sub : {σ : Equiv.Perm ι | σ ∈ S ∧ 0 ≤ f (fun j ↦ x (σ j))} ⊆
      {σ : Equiv.Perm ι | 0 ≤ f (fun j ↦ x (σ j))} := fun _ h ↦ h.2
  have h_diff : {σ : Equiv.Perm ι | 0 ≤ f (fun j ↦ x (σ j))} \
      {σ : Equiv.Perm ι | σ ∈ S ∧ 0 ≤ f (fun j ↦ x (σ j))} ⊆ Sᶜ := by
    intro σ hσ
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and] at hσ
    exact fun hin ↦ hσ.2 hin hσ.1
  exact (measure_eq_measure_of_null_sdiff h_sub (measure_mono_null h_diff hS)).symm

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace (Equiv.Perm ι)] [DiscreteMeasurableSpace (Equiv.Perm ι)]

/-- For any probability measure $\nu$ on $\mathrm{Perm}(\iota)$ with finite $\iota$, the sum of
singleton masses $\sum_{\sigma \in \mathrm{Perm}(\iota)} \nu_{\mathbb{R}}(\{\sigma\})$ equals
$1$. -/
lemma sum_measureReal_singleton_perm [Fintype ι] [DecidableEq ι] (ν : Measure (Equiv.Perm ι))
    [IsProbabilityMeasure ν] :
    ∑ σ : Equiv.Perm ι, ν.real ({σ} : Set (Equiv.Perm ι)) = 1 := by
  have h_sum := measureReal_biUnion_finset (μ := ν) (s := (Finset.univ : Finset (Equiv.Perm ι)))
    (f := fun σ ↦ ({σ} : Set (Equiv.Perm ι)))
    (fun σ _ τ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ MeasurableSet.of_discrete)
  have h_univ : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)), ({σ} : Set (Equiv.Perm ι))) =
      Set.univ := by ext σ; simp
  rw [h_univ, probReal_univ] at h_sum
  exact h_sum.symm

/-- For any probability measure $\nu$ on $\mathrm{Perm}(\iota)$ with finite $\iota$ and any
decidable predicate $p$ on $\mathrm{Perm}(\iota)$, $\nu_{\mathbb{R}}\{\sigma \mid p(\sigma)\}$
equals
$\sum_{\sigma \in \mathrm{Perm}(\iota)} \nu_{\mathbb{R}}(\{\sigma\})\,\mathbf{1}_p(\sigma)$. -/
lemma measureReal_setOf_perm_eq_sum [Fintype ι] [DecidableEq ι] (ν : Measure (Equiv.Perm ι))
    [IsProbabilityMeasure ν] (p : Equiv.Perm ι → Prop) [DecidablePred p] :
    ν.real {σ : Equiv.Perm ι | p σ} =
      ∑ σ : Equiv.Perm ι, ν.real ({σ} : Set (Equiv.Perm ι)) * (if p σ then (1 : ℝ) else 0) := by
  have h_eq : {σ : Equiv.Perm ι | p σ} =
      ⋃ σ ∈ Finset.univ.filter p, ({σ} : Set (Equiv.Perm ι)) := by ext σ; simp
  rw [h_eq, measureReal_biUnion_finset (fun σ _ τ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ MeasurableSet.of_discrete), Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> ring

private lemma ae_eq_and_integrable_measureReal_perm [Fintype ι] [DecidableEq ι]
    {ξ : Ω → ι → α} {μ : Measure Ω} [IsFiniteMeasure μ] (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    ((fun ω ↦ ν.real {σ : Equiv.Perm ι | (fun j ↦ ξ ω (σ j)) ∈ E}) =ᵐ[μ]
      fun ω ↦ ∑ σ : Equiv.Perm ι, ν.real ({σ} : Set (Equiv.Perm ι)) *
        ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E}.indicator (1 : Ω → ℝ) ω)) ∧
      Integrable (fun ω ↦ ν.real {σ : Equiv.Perm ι | (fun j ↦ ξ ω (σ j)) ∈ E}) μ := by
  classical
  have h_ind_int (σ : Equiv.Perm ι) : Integrable (fun ω ↦ ν.real ({σ} : Set (Equiv.Perm ι)) *
      ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E}.indicator (1 : Ω → ℝ) ω)) μ :=
    ((integrable_const (1 : ℝ)).indicator
      (hE.preimage (measurable_comp_perm hξ_meas.measurable_mk σ))).const_mul _
  have h_ae : (fun ω ↦ ν.real {σ : Equiv.Perm ι | (fun j ↦ ξ ω (σ j)) ∈ E}) =ᵐ[μ]
      fun ω ↦ ∑ σ : Equiv.Perm ι, ν.real ({σ} : Set (Equiv.Perm ι)) *
        ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E}.indicator (1 : Ω → ℝ) ω) := by
    filter_upwards [hξ_meas.ae_eq_mk] with ω hω
    rw [hω, measureReal_setOf_perm_eq_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : (fun j ↦ hξ_meas.mk ξ ω (σ j)) ∈ E <;> simp [h]
  exact ⟨h_ae, (integrable_finsetSum _ fun σ _ ↦ h_ind_int σ).congr h_ae.symm⟩

/-- Permutation randomization identity: if $\iota$ is finite, $\xi : \Omega \to \iota \to \alpha$
is exchangeable and $\mu$-almost everywhere measurable under a finite measure $\mu$, and $\nu$ is a
probability measure on $\mathrm{Perm}(\iota)$, then for every measurable set
$E \subseteq (\iota \to \alpha)$,
$\mu_{\mathbb{R}}\{\omega \mid \xi(\omega) \in E\} =
\int_\Omega \nu_{\mathbb{R}}\{\sigma \mid \xi(\omega) \circ \sigma \in E\}\,\mathrm{d}\mu(\omega)$.
-/
theorem IsExchangeable.measureReal_eq_integral_measureReal_perm [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    μ.real {ω | ξ ω ∈ E} =
      ∫ ω, ν.real {σ : Equiv.Perm ι | (fun j ↦ ξ ω (σ j)) ∈ E} ∂μ := by
  classical
  cases nonempty_fintype ι
  have h_meas_σ (σ : Equiv.Perm ι) :
      MeasurableSet {ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E} :=
    hE.preimage (measurable_comp_perm hξ_meas.measurable_mk σ)
  have h_ind_int (σ : Equiv.Perm ι) : Integrable (fun ω ↦ ν.real ({σ} : Set (Equiv.Perm ι)) *
      ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E}.indicator (1 : Ω → ℝ) ω)) μ :=
    ((integrable_const (1 : ℝ)).indicator (h_meas_σ σ)).const_mul _
  rw [integral_congr_ae (ae_eq_and_integrable_measureReal_perm hξ_meas ν hE).1,
    integral_finsetSum _ fun σ _ ↦ h_ind_int σ]
  have h_term (σ : Equiv.Perm ι) :
      (∫ ω, ν.real ({σ} : Set (Equiv.Perm ι)) *
        ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E}.indicator (1 : Ω → ℝ) ω) ∂μ) =
        ν.real ({σ} : Set (Equiv.Perm ι)) * μ.real {ω | ξ ω ∈ E} := by
    rw [integral_const_mul, integral_indicator_one (h_meas_σ σ)]
    have h_ae_set : ({ω' | (fun j ↦ hξ_meas.mk ξ ω' (σ j)) ∈ E} : Set Ω) =ᵐ[μ]
        {ω' | (fun j ↦ ξ ω' (σ j)) ∈ E} := by
      filter_upwards [hξ_meas.ae_eq_mk] with ω hω; simp [hω]
    rw [measureReal_congr h_ae_set, hξ.measureReal_preimage_comp_perm hξ_meas σ hE]
  simp_rw [h_term, ← Finset.sum_mul, sum_measureReal_singleton_perm, one_mul]

/-- Almost-sure permutation randomization bound: if $\iota$ is finite,
$\xi : \Omega \to \iota \to \alpha$ is exchangeable and $\mu$-almost everywhere measurable on a
probability space $(\Omega, \mu)$, $\nu$ is a probability measure on $\mathrm{Perm}(\iota)$,
$E \subseteq (\iota \to \alpha)$ is measurable, and $\mu$-almost surely
$\nu_{\mathbb{R}}\{\sigma \mid \xi(\omega) \circ \sigma \in E\} \le B$, then
$\mu_{\mathbb{R}}\{\omega \mid \xi(\omega) \in E\} \le B$. -/
theorem IsExchangeable.measureReal_le_of_ae_measureReal_perm_le [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {E : Set (ι → α)} (hE : MeasurableSet E) {B : ℝ}
    (hB : ∀ᵐ ω ∂μ, ν.real {σ : Equiv.Perm ι | (fun j ↦ ξ ω (σ j)) ∈ E} ≤ B) :
    μ.real {ω | ξ ω ∈ E} ≤ B := by
  classical
  cases nonempty_fintype ι
  rw [hξ.measureReal_eq_integral_measureReal_perm hξ_meas ν hE]
  exact (integral_mono_ae (ae_eq_and_integrable_measureReal_perm hξ_meas ν hE).2
    (integrable_const B) hB).trans_eq (by simp)

/-- Deterministic `sSup` permutation randomization bound: for an exchangeable, $\mu$-almost
everywhere measurable random coordinate family $\xi$ on a probability space $(\Omega, \mu)$ over a
finite index set $\iota$, a probability measure $\nu$ on $\mathrm{Perm}(\iota)$, and a measurable
set $E \subseteq (\iota \to \alpha)$,
$\mu_{\mathbb{R}}\{\omega \mid \xi(\omega) \in E\} \le
\sup\{\nu_{\mathbb{R}}\{\sigma \mid x \circ \sigma \in E\} \mid x \in \alpha^\iota\}$. -/
theorem IsExchangeable.measureReal_le_sSup_measureReal_perm [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    μ.real {ω | ξ ω ∈ E} ≤
      sSup (Set.range fun x : ι → α ↦ ν.real {σ : Equiv.Perm ι | (fun j ↦ x (σ j)) ∈ E}) := by
  have h_bdd : BddAbove (Set.range fun x : ι → α ↦
      ν.real {σ : Equiv.Perm ι | (fun j ↦ x (σ j)) ∈ E}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact measureReal_le_one
  exact hξ.measureReal_le_of_ae_measureReal_perm_le hξ_meas ν hE
    (Filter.Eventually.of_forall fun ω ↦ le_csSup h_bdd (Set.mem_range_self (ξ ω)))

/-- Deterministic `iSup` permutation randomization bound: for an exchangeable, $\mu$-almost
everywhere measurable random coordinate family $\xi$ on a probability space $(\Omega, \mu)$ over a
finite index set $\iota$, a probability measure $\nu$ on $\mathrm{Perm}(\iota)$, and a measurable
set $E \subseteq (\iota \to \alpha)$,
$\mu_{\mathbb{R}}\{\omega \mid \xi(\omega) \in E\} \le
\sup_{x \in \alpha^\iota} \nu_{\mathbb{R}}\{\sigma \mid x \circ \sigma \in E\}$. -/
theorem IsExchangeable.measureReal_le_iSup_measureReal_perm [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {E : Set (ι → α)} (hE : MeasurableSet E) :
    μ.real {ω | ξ ω ∈ E} ≤
      ⨆ x : ι → α, ν.real {σ : Equiv.Perm ι | (fun j ↦ x (σ j)) ∈ E} := by
  simpa only [sSup_range] using hξ.measureReal_le_sSup_measureReal_perm hξ_meas ν hE

/-- Measurable-function `sSup` permutation randomization bound: if $\iota$ is finite,
$\xi : \Omega \to \iota \to \alpha$ is exchangeable and $\mu$-almost everywhere measurable on a
probability space $(\Omega, \mu)$, $f : (\iota \to \alpha) \to \mathbb{R}$ is measurable, and $\nu$
is a probability measure on $\mathrm{Perm}(\iota)$, then
$\mu_{\mathbb{R}}\{\omega \mid 0 \le f(\xi(\omega))\} \le
\sup\{\nu_{\mathbb{R}}\{\sigma \mid 0 \le f(x \circ \sigma)\} \mid x \in \alpha^\iota\}$. -/
theorem IsExchangeable.measureReal_nonneg_le_sSup [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {f : (ι → α) → ℝ} (hf : Measurable f) :
    μ.real {ω | 0 ≤ f (ξ ω)} ≤
      sSup (Set.range fun x : ι → α ↦ ν.real {σ : Equiv.Perm ι | 0 ≤ f (fun j ↦ x (σ j))}) :=
  hξ.measureReal_le_sSup_measureReal_perm hξ_meas ν (measurableSet_Ici.preimage hf)

/-- Measurable-function `iSup` permutation randomization bound: if $\iota$ is finite,
$\xi : \Omega \to \iota \to \alpha$ is exchangeable and $\mu$-almost everywhere measurable on a
probability space $(\Omega, \mu)$, $f : (\iota \to \alpha) \to \mathbb{R}$ is measurable, and $\nu$
is a probability measure on $\mathrm{Perm}(\iota)$, then
$\mu_{\mathbb{R}}\{\omega \mid 0 \le f(\xi(\omega))\} \le
\sup_{x \in \alpha^\iota} \nu_{\mathbb{R}}\{\sigma \mid 0 \le f(x \circ \sigma)\}$. -/
theorem IsExchangeable.measureReal_nonneg_le_iSup [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {f : (ι → α) → ℝ} (hf : Measurable f) :
    μ.real {ω | 0 ≤ f (ξ ω)} ≤
      ⨆ x : ι → α, ν.real {σ : Equiv.Perm ι | 0 ≤ f (fun j ↦ x (σ j))} :=
  hξ.measureReal_le_iSup_measureReal_perm hξ_meas ν (measurableSet_Ici.preimage hf)

/-- Subset-supported measurable-function `sSup` permutation randomization bound: if $\nu$ is a
probability measure on $\mathrm{Perm}(\iota)$ supported on $S \subseteq \mathrm{Perm}(\iota)$
($\nu(S^c) = 0$), then for any exchangeable, $\mu$-almost everywhere measurable $\xi$ over finite
$\iota$ and measurable $f : (\iota \to \alpha) \to \mathbb{R}$,
$\mu_{\mathbb{R}}\{\omega \mid 0 \le f(\xi(\omega))\} \le
\sup\{\nu_{\mathbb{R}}\{\sigma \in S \mid 0 \le f(x \circ \sigma)\} \mid x \in \alpha^\iota\}$. -/
theorem IsExchangeable.measureReal_nonneg_le_sSup_inter [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {S : Set (Equiv.Perm ι)} (hS : ν Sᶜ = 0)
    {f : (ι → α) → ℝ} (hf : Measurable f) :
    μ.real {ω | 0 ≤ f (ξ ω)} ≤
      sSup (Set.range fun x : ι → α ↦
        ν.real {σ : Equiv.Perm ι | σ ∈ S ∧ 0 ≤ f (fun j ↦ x (σ j))}) := by
  refine (hξ.measureReal_nonneg_le_sSup hξ_meas ν hf).trans_eq ?_
  congr 1
  ext y
  simp only [Set.mem_range, measureReal_perm_nonneg_eq_inter ν hS f]

/-- Subset-supported measurable-function `iSup` permutation randomization bound: if $\nu$ is a
probability measure on $\mathrm{Perm}(\iota)$ supported on $S \subseteq \mathrm{Perm}(\iota)$
($\nu(S^c) = 0$), then for any exchangeable, $\mu$-almost everywhere measurable $\xi$ over finite
$\iota$ and measurable $f : (\iota \to \alpha) \to \mathbb{R}$,
$\mu_{\mathbb{R}}\{\omega \mid 0 \le f(\xi(\omega))\} \le
\sup_{x \in \alpha^\iota} \nu_{\mathbb{R}}\{\sigma \in S \mid 0 \le f(x \circ \sigma)\}$. -/
theorem IsExchangeable.measureReal_nonneg_le_iSup_inter [Finite ι]
    {ξ : Ω → ι → α} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    (ν : Measure (Equiv.Perm ι)) [IsProbabilityMeasure ν]
    {S : Set (Equiv.Perm ι)} (hS : ν Sᶜ = 0)
    {f : (ι → α) → ℝ} (hf : Measurable f) :
    μ.real {ω | 0 ≤ f (ξ ω)} ≤
      ⨆ x : ι → α, ν.real {σ : Equiv.Perm ι | σ ∈ S ∧ 0 ≤ f (fun j ↦ x (σ j))} := by
  simpa only [sSup_range] using hξ.measureReal_nonneg_le_sSup_inter hξ_meas ν hS hf

end ProbabilityTheory

end PermutationRandomization

section LebesgueAbsoluteContinuity

open MeasureTheory

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

namespace MeasureTheory

/-- A linear hyperplane $\{x : \iota \to \mathbb{R} \mid \sum_{i \in \iota} c_i x_i = 0\}$ over a
finite index set $\iota$ with at least one nonzero coefficient $c_{i_0} \ne 0$ has Lebesgue measure
$0$. -/
theorem volume_hyperplane_eq_zero [Fintype ι] {c : ι → ℝ} (hc : ∃ i : ι, c i ≠ 0) :
    volume {x : ι → ℝ | ∑ i : ι, c i * x i = 0} = 0 := by
  classical
  rcases hc with ⟨i₀, hi₀⟩
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i : ι, c i • LinearMap.proj i
  have hL_apply : ∀ x : ι → ℝ, L x = ∑ i : ι, c i * x i :=
    fun x ↦ by simp [L, LinearMap.sum_apply]
  have h_set : {x : ι → ℝ | ∑ i : ι, c i * x i = 0} = (LinearMap.ker L : Set (ι → ℝ)) := by
    ext x
    simp [LinearMap.mem_ker, hL_apply]
  rw [h_set]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun h_top ↦ hi₀ ?_
  let v : ι → ℝ := Pi.single i₀ 1
  have h_mem : v ∈ LinearMap.ker L := h_top.symm ▸ trivial
  rw [LinearMap.mem_ker, hL_apply] at h_mem
  have h_val : (∑ i : ι, c i * v i) = c i₀ := by
    rw [Finset.sum_eq_single i₀] <;> simp +contextual [v, Pi.single_eq_of_ne]
  exact h_val ▸ h_mem

end MeasureTheory

namespace ProbabilityTheory

/-- If the pushforward law of $\xi : \Omega \to \iota \to \mathbb{R}$ under $\mu$ is absolutely
continuous with respect to Lebesgue measure on $\mathbb{R}^\iota$, then any nonzero linear form
$\sum_{i \in \iota} c_i \xi_i(\omega)$ is $\mu$-almost surely nonzero. -/
theorem ae_sum_mul_ne_zero_of_map_absolutelyContinuous [Fintype ι]
    {ξ : Ω → ι → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume)
    {c : ι → ℝ} (hc : ∃ i : ι, c i ≠ 0) :
    ∀ᵐ ω ∂μ, ∑ i : ι, c i * ξ ω i ≠ 0 := by
  have h_meas_set : MeasurableSet {x : ι → ℝ | ∑ i : ι, c i * x i = 0} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h_zero : Measure.map ξ μ {x : ι → ℝ | ∑ i : ι, c i * x i = 0} = 0 :=
    h_ac (volume_hyperplane_eq_zero hc)
  rw [Measure.map_apply_of_aemeasurable hξ_meas h_meas_set] at h_zero
  exact compl_mem_ae_iff.mpr h_zero

/-- If the pushforward law of $\xi : \Omega \to \iota \to \mathbb{R}$ under $\mu$ is absolutely
continuous with respect to Lebesgue measure on $\mathbb{R}^\iota$, then $\mu$-almost surely every
coordinate $\xi_i(\omega)$ is nonzero. -/
theorem ae_forall_ne_zero_of_map_absolutelyContinuous [Fintype ι]
    {ξ : Ω → ι → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume) :
    ∀ᵐ ω ∂μ, ∀ i : ι, ξ ω i ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro i
  filter_upwards [ae_sum_mul_ne_zero_of_map_absolutelyContinuous hξ_meas h_ac
    (c := Pi.single i 1) ⟨i, by simp⟩] with ω hω
  simpa [Pi.single_apply] using hω

/-- If the pushforward law of $\xi : \Omega \to \iota \to \mathbb{R}$ under $\mu$ is absolutely
continuous with respect to Lebesgue measure and $\iota$ is nonempty, then $\mu$-almost surely
$\xi(\omega)$ has at least one nonzero coordinate. -/
theorem ae_exists_ne_zero_of_map_absolutelyContinuous [Fintype ι] [Nonempty ι]
    {ξ : Ω → ι → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume) :
    ∀ᵐ ω ∂μ, ∃ i : ι, ξ ω i ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  filter_upwards [ae_forall_ne_zero_of_map_absolutelyContinuous hξ_meas h_ac] with ω hω
  exact ⟨i₀, hω i₀⟩

/-- If the pushforward law of $\xi : \Omega \to \iota \to \mathbb{R}$ under $\mu$ is absolutely
continuous with respect to Lebesgue measure on $\mathbb{R}^\iota$, then $\mu$-almost surely all
coordinates of $\xi(\omega)$ are pairwise distinct. -/
theorem ae_injective_of_map_absolutelyContinuous [Fintype ι]
    {ξ : Ω → ι → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume) :
    ∀ᵐ ω ∂μ, Function.Injective (ξ ω) := by
  classical
  have h_pair : ∀ p : ι × ι, ∀ᵐ ω ∂μ, p.1 ≠ p.2 → ξ ω p.1 ≠ ξ ω p.2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hij)
    · filter_upwards [ae_sum_mul_ne_zero_of_map_absolutelyContinuous hξ_meas h_ac
        (c := Pi.single i 1 - Pi.single j 1)
        ⟨i, by simp [Pi.single_eq_of_ne hij]⟩] with ω hω _ heq
      exact hω (by simp [sub_mul, Pi.single_apply, heq])
  rw [← ae_all_iff] at h_pair
  filter_upwards [h_pair] with ω hω i j heq
  by_contra hij
  exact hω (i, j) hij heq

/-- If $1 \le k$ and $\xi : \Omega \to \mathrm{Fin}\,k \to \mathbb{R}$ has pushforward law under
$\mu$ absolutely continuous with respect to Lebesgue measure, then $\mu$-almost surely the
alternating sum $\sum_{j \in \mathrm{Fin}\,k} (-1)^{(j : \mathbb{N}) + 1} \xi_j(\omega)$ is
nonzero. -/
theorem ae_alternating_sum_ne_zero_of_map_absolutelyContinuous {k : ℕ} (hk : 1 ≤ k)
    {ξ : Ω → Fin k → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume) :
    ∀ᵐ ω ∂μ, ∑ j : Fin k, (-1 : ℝ) ^ ((j : ℕ) + 1) * ξ ω j ≠ 0 :=
  ae_sum_mul_ne_zero_of_map_absolutelyContinuous hξ_meas h_ac
    ⟨⟨0, hk⟩, pow_ne_zero _ (by norm_num)⟩

/-- Coordinate projection along an injective embedding $e : \kappa \hookrightarrow \iota$ between
finite index sets is quasi-measure-preserving with respect to Lebesgue measure on $\mathbb{R}^\iota$
and $\mathbb{R}^\kappa$. -/
theorem quasiMeasurePreserving_comp_embedding_volume [Fintype ι] [Fintype κ] (e : κ ↪ ι) :
    QuasiMeasurePreserving (fun (x : ι → ℝ) (j : κ) ↦ x (e j)) volume volume := by
  classical
  let p : ι → Prop := fun i ↦ i ∈ (Finset.univ.map e : Finset ι)
  let eqRange : κ ≃ Subtype p :=
    { toFun := fun j ↦ ⟨e j, Finset.mem_map_of_mem e (Finset.mem_univ j)⟩
      invFun := fun i ↦ (Finset.mem_map.mp i.property).choose
      left_inv := fun j ↦ e.injective (Finset.mem_map.mp
        (Finset.mem_map_of_mem e (Finset.mem_univ j))).choose_spec.2
      right_inv := fun i ↦ Subtype.ext (Finset.mem_map.mp i.property).choose_spec.2 }
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : κ ↦ ℝ) eqRange.symm
  have h_comp := (h3.quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_fst).comp
    h1.quasiMeasurePreserving
  have h_eq : ((MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) eqRange.symm) ∘ Prod.fst) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p) =
      fun (x : ι → ℝ) (j : κ) ↦ x (e j) := by
    ext x j
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eqRange,
      MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rwa [h_eq] at h_comp

/-- If the pushforward law of $\xi : \Omega \to \iota \to \mathbb{R}$ under $\mu$ is absolutely
continuous with respect to Lebesgue measure, then for any embedding $e : \kappa \hookrightarrow
\iota$ between finite index sets, the restricted family $\omega \mapsto \xi(\omega) \circ e$ also
has pushforward law absolutely continuous with respect to Lebesgue measure. -/
theorem map_comp_embedding_absolutelyContinuous_volume [Fintype ι] [Fintype κ]
    {ξ : Ω → ι → ℝ} {μ : Measure Ω}
    (hξ_meas : AEMeasurable ξ μ) (h_ac : Measure.map ξ μ ≪ volume) (e : κ ↪ ι) :
    Measure.map (fun ω j ↦ ξ ω (e j)) μ ≪ volume := by
  have h_proj_meas : Measurable (fun (x : ι → ℝ) (j : κ) ↦ x (e j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (e j)
  have h_eq : (fun ω (j : κ) ↦ ξ ω (e j)) = (fun (x : ι → ℝ) (j : κ) ↦ x (e j)) ∘ ξ := rfl
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable h_proj_meas.aemeasurable hξ_meas]
  exact (Measure.AbsolutelyContinuous.map h_ac h_proj_meas).trans
    (quasiMeasurePreserving_comp_embedding_volume e).absolutelyContinuous

/-- The uniform probability measure $\bigotimes_{i \in \iota} (\mathrm{vol}|_{[0, 1]})$ on the unit
cube $[0, 1]^\iota \subseteq \mathbb{R}^\iota$. -/
noncomputable def unitCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `ProbabilityTheory.unitCubeMeasure` as the product measure of
$\mathrm{vol}|_{[0, 1]}$. -/
lemma unitCubeMeasure_def (ι : Type*) [Fintype ι] :
    unitCubeMeasure ι = Measure.pi fun _ : ι ↦ volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- On any product rectangle $\prod_{i \in \iota} s_i \subseteq \mathbb{R}^\iota$,
`ProbabilityTheory.unitCubeMeasure` evaluates to
$\prod_{i \in \iota} \mathrm{vol}(s_i \cap [0, 1])$. -/
@[simp, grind =]
lemma unitCubeMeasure_univ_pi (ι : Type*) [Fintype ι] (s : ι → Set ℝ) :
    unitCubeMeasure ι (Set.univ.pi s) = ∏ i : ι, volume (s i ∩ Set.Icc (0 : ℝ) 1) := by
  rw [unitCubeMeasure_def, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Measure.restrict_apply' measurableSet_Icc

/-- The uniform product measure on the unit cube $[0, 1]^\iota$ is a probability measure. -/
instance isProbabilityMeasure_unitCubeMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (unitCubeMeasure ι) := by
  refine ⟨?_⟩
  rw [unitCubeMeasure_def, Measure.pi_univ]
  simp [Real.volume_Icc]

/-- The identity map on $\mathbb{R}^\iota$ is exchangeable under
`ProbabilityTheory.unitCubeMeasure`. -/
lemma isExchangeable_id_unitCubeMeasure (ι : Type*) [Fintype ι] :
    IsExchangeable (id : (ι → ℝ) → ι → ℝ) (unitCubeMeasure ι) := by
  intro σ
  have h_mp := (measurePreserving_piCongrLeft
    (fun _ : ι ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) σ).symm
  have h_eq : (fun (ω : ι → ℝ) j ↦ id ω (σ j)) =
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) σ).symm := by
    ext ω j
    exact (Equiv.piCongrLeft_symm_apply (fun _ : ι ↦ ℝ) σ ω j).symm
  rw [h_eq, Measure.map_id]
  exact h_mp.map_eq

/-- The uniform product measure on $[0, 1]^\iota$ is absolutely continuous with respect to Lebesgue
measure on $\mathbb{R}^\iota$. -/
lemma unitCubeMeasure_absolutelyContinuous_volume (ι : Type*) [Fintype ι] :
    unitCubeMeasure ι ≪ volume := by
  have h_eq : unitCubeMeasure ι =
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Set.Icc (0 : ℝ) 1) :=
    (Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)).symm
  exact h_eq ▸ Measure.restrict_le_self.absolutelyContinuous

/-- Non-vacuity witness: on the nontrivial space $\mathrm{Fin}\,2 \to \mathbb{R}$, there exists an
exchangeable, measurable random vector whose pushforward law under a probability measure is
absolutely continuous with respect to Lebesgue measure. -/
theorem exists_isExchangeable :
    ∃ (μ : Measure (Fin 2 → ℝ)) (ξ : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ IsExchangeable ξ μ ∧ Measurable ξ ∧ Measure.map ξ μ ≪ volume := by
  refine ⟨unitCubeMeasure (Fin 2), id, inferInstance,
    isExchangeable_id_unitCubeMeasure (Fin 2), measurable_id, ?_⟩
  rw [Measure.map_id]
  exact unitCubeMeasure_absolutelyContinuous_volume (Fin 2)

/-- Non-tautology witness: under the non-identically distributed product Gaussian probability
measure $\mathcal{N}(0, 1) \otimes \mathcal{N}(1, 1)$ on $\mathrm{Fin}\,2 \to \mathbb{R}$, the
identity map is not exchangeable. -/
theorem exists_not_isExchangeable :
    ∃ (μ : Measure (Fin 2 → ℝ)) (ξ : (Fin 2 → ℝ) → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ ¬ IsExchangeable ξ μ := by
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun i : Fin 2 ↦ gaussianReal (i : ℝ) 1
  refine ⟨μ, id, inferInstance, fun h ↦ ?_⟩
  have h_swap := h (Equiv.swap (0 : Fin 2) 1)
  dsimp only [id] at h_swap
  rw [Measure.map_id] at h_swap
  have h_eval0 := congr_arg (Measure.map (Function.eval (0 : Fin 2))) h_swap
  have hm0 : Measurable (Function.eval (0 : Fin 2) : (Fin 2 → ℝ) → ℝ) := measurable_pi_apply 0
  have hm_swap : Measurable (fun (ω : Fin 2 → ℝ) (j : Fin 2) ↦ ω (Equiv.swap (0 : Fin 2) 1 j)) :=
    measurable_comp_perm measurable_id (Equiv.swap (0 : Fin 2) 1)
  rw [Measure.map_map hm0 hm_swap] at h_eval0
  have h_comp : (Function.eval (0 : Fin 2) : (Fin 2 → ℝ) → ℝ) ∘
      (fun (ω : Fin 2 → ℝ) (j : Fin 2) ↦ ω (Equiv.swap (0 : Fin 2) 1 j)) =
      Function.eval (1 : Fin 2) := by
    ext ω
    simp [Function.eval]
  rw [h_comp,
    (measurePreserving_eval (fun i : Fin 2 ↦ gaussianReal (i : ℝ) 1) 1).map_eq,
    (measurePreserving_eval (fun i : Fin 2 ↦ gaussianReal (i : ℝ) 1) 0).map_eq] at h_eval0
  have h_int : (∫ x : ℝ, x ∂gaussianReal ((1 : Fin 2) : ℝ) 1) =
      ∫ x : ℝ, x ∂gaussianReal ((0 : Fin 2) : ℝ) 1 := by rw [h_eval0]
  simp [integral_id_gaussianReal] at h_int

end ProbabilityTheory

end LebesgueAbsoluteContinuity
