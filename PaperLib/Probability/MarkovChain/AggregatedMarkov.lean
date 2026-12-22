module

public import PaperLib.Probability.MarkovChain.InhomogeneousChain
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.MarkovChain

/-!
# Aggregated Markov Processes

This module develops the general theory of aggregated Markov chains $Y_n = f(Z_n)$, where
$(Z_n)_{n \in \mathbb{N}}$ is a homogeneous Markov chain on $(S_Z, \mathscr{B}_Z)$ with
transition kernel $P$ and $f : S_Z \to S_Y$ is a measurable aggregating map into
$(S_Y, \mathscr{B}_Y)$. It includes path laws, history filtrations, general intertwining criteria,
preservation of Markovianity under one-to-one aggregating functions (`MeasurableEquiv`,
`MeasurableEmbedding`, and discrete injective maps), and an explicit finite-state witness showing
that an aggregated Markov chain is generally not Markov (even time-inhomogeneously).

## Main declarations

* `ProbabilityTheory.aggregatedPath`, `aggregatedProcess`, `aggregatedChainLaw`,
  `aggregatedFiltration`: pathwise aggregation, aggregated process, pushforward path law, and
  natural aggregated history filtration.
* `ProbabilityTheory.isMarkovChain_piLE_of_map_eq`,
  `ProbabilityTheory.isMarkovChain_aggregatedFiltration_of_map_eq`,
  `ProbabilityTheory.markovChainLaw_inter_preimage_eval_add`: Markovianity under kernel
  intertwining and $n$-step path-space Markov event formula.
* `ProbabilityTheory.equivKernel`, `aggregatedChainLaw_measurableEquiv`,
  `isMarkovChain_aggregated_measurableEquiv`, `aggregatedFiltration_measurableEquiv_eq_piLE`:
  Markov preservation and filtration equality for measurable equivalences.
* `ProbabilityTheory.embeddingKernel`, `aggregatedChainLaw_measurableEmbedding`,
  `isMarkovChain_aggregated_measurableEmbedding`,
  `aggregatedFiltration_measurableEmbedding_eq_piLE`, `aggregatedChainLaw_injective`,
  `isMarkovChain_aggregated_injective`: Markov preservation for measurable embeddings and discrete
  injective maps.
* `ProbabilityTheory.nonMarkovAmpInit`, `nonMarkovAmpKernel`, `nonMarkovAmpProj`,
  `aggregatedChainLaw_nonMarkovAmp_ne_inhomogMarkovLaw`,
  `aggregatedChainLaw_nonMarkovAmp_ne_markovChainLaw`, `not_isMarkovChain_nonMarkovAmp`:
  3-state counterexample proving that surjective many-to-one aggregations need not remain Markov.

## References

* Fangyuan Lin, *Applications of the Theory of Aggregated Markov Processes in Stochastic
  Learning Theory*, arXiv:2311.01476 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

section AggregatedBasics

variable {S_Z S_Y : Type*}

/-- Pathwise composition of a trajectory $\omega : \mathbb{N} \to S_Z$ with $f : S_Z \to S_Y$. -/
def aggregatedPath (f : S_Z → S_Y) (ω : ℕ → S_Z) : ℕ → S_Y := fun n ↦ f (ω n)

/-- Explicit formula for `aggregatedPath`. -/
theorem aggregatedPath_def (f : S_Z → S_Y) (ω : ℕ → S_Z) :
    aggregatedPath f ω = fun n ↦ f (ω n) := by rfl

/-- Evaluating `aggregatedPath f ω` at time $n$ yields $f(\omega(n))$. -/
@[simp]
theorem aggregatedPath_apply (f : S_Z → S_Y) (ω : ℕ → S_Z) (n : ℕ) :
    aggregatedPath f ω n = f (ω n) := by rfl

/-- If $f : S_Z \to S_Y$ is measurable, then `aggregatedPath f` is measurable. -/
theorem measurable_aggregatedPath [MeasurableSpace S_Z] [MeasurableSpace S_Y]
    {f : S_Z → S_Y} (hf : Measurable f) : Measurable (aggregatedPath f) :=
  Measurable.of_eval fun n ↦ hf.comp (measurable_pi_apply n)

/-- The aggregated stochastic process $Y_n(\omega) = f(Z_n(\omega))$. -/
def aggregatedProcess {Ω : Type*} (f : S_Z → S_Y) (Z : ℕ → Ω → S_Z) : ℕ → Ω → S_Y :=
  fun n ω ↦ f (Z n ω)

/-- Explicit formula for `aggregatedProcess`. -/
theorem aggregatedProcess_def {Ω : Type*} (f : S_Z → S_Y) (Z : ℕ → Ω → S_Z) :
    aggregatedProcess f Z = fun n ω ↦ f (Z n ω) := by rfl

/-- Evaluating `aggregatedProcess f Z` at time $n$ and $\omega$ yields $f(Z_n(\omega))$. -/
@[simp]
theorem aggregatedProcess_apply {Ω : Type*} (f : S_Z → S_Y) (Z : ℕ → Ω → S_Z) (n : ℕ) (ω : Ω) :
    aggregatedProcess f Z n ω = f (Z n ω) := by rfl

variable [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- The path law on $\mathbb{N} \to S_Y$ of the aggregated process $Y_n = f(Z_n)$, where $Z_n$ has
Markov chain path law `markovChainLaw ν P`. -/
def aggregatedChainLaw (ν : Measure S_Z) (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    (f : S_Z → S_Y) : Measure (ℕ → S_Y) :=
  (markovChainLaw ν P).map (aggregatedPath f)

/-- Explicit formula for `aggregatedChainLaw`. -/
theorem aggregatedChainLaw_def (ν : Measure S_Z) (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    (f : S_Z → S_Y) :
    aggregatedChainLaw ν P f = (markovChainLaw ν P).map (aggregatedPath f) := by rfl

instance instIsFiniteMeasureAggregatedChainLaw (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (f : S_Z → S_Y) :
    IsFiniteMeasure (aggregatedChainLaw ν P f) := by
  rw [aggregatedChainLaw]; infer_instance

/-- For a probability initial measure $\nu$ and measurable $f$, `aggregatedChainLaw ν P f` is a
probability measure. -/
theorem isProbabilityMeasure_aggregatedChainLaw (ν : Measure S_Z) [IsProbabilityMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Measurable f) :
    IsProbabilityMeasure (aggregatedChainLaw ν P f) :=
  ⟨by rw [aggregatedChainLaw,
    Measure.map_apply (measurable_aggregatedPath hf) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The time-$n$ marginal distribution of `aggregatedChainLaw ν P f` is `((P ^ n) ∘ₘ ν).map f`. -/
theorem aggregatedChainLaw_map_eval (ν : Measure S_Z) (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) (n : ℕ) :
    (aggregatedChainLaw ν P f).map (fun y ↦ y n) = ((P ^ n) ∘ₘ ν).map f := by
  rw [aggregatedChainLaw, Measure.map_map (measurable_pi_apply n) (measurable_aggregatedPath hf)]
  have hcomp : ((fun y : ℕ → S_Y ↦ y n) ∘ aggregatedPath f) = f ∘ fun ω : ℕ → S_Z ↦ ω n := rfl
  rw [hcomp, ← Measure.map_map hf (measurable_pi_apply n), Measure.markovChainLaw_map_eval]

/-- The time-$0$ marginal distribution of `aggregatedChainLaw ν P f` is $\nu.\mathrm{map}\ f$. -/
@[simp]
theorem aggregatedChainLaw_map_eval_zero (ν : Measure S_Z) (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : Measurable f) :
    (aggregatedChainLaw ν P f).map (fun y ↦ y 0) = ν.map f := by
  rw [aggregatedChainLaw_map_eval ν P hf 0, pow_zero, Kernel.one_def, Measure.id_comp]

/-- The history filtration on $\mathbb{N} \to S_Z$ generated by the aggregated process
$Y_k(\omega) = f(\omega(k))$ up to time $n$. -/
def aggregatedFiltration (f : S_Z → S_Y) (hf : Measurable f) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S_Z)) where
  seq n := MeasurableSpace.comap (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) inferInstance
  mono' m n hmn := by
    dsimp only
    have hcomp : (fun (ω : ℕ → S_Z) (i : Fin (m + 1)) ↦ f (ω i.val)) =
        (fun (w : Fin (n + 1) → S_Y) (i : Fin (m + 1)) ↦
          w (Fin.castLE (Nat.add_le_add_right hmn 1) i)) ∘
        fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val) := rfl
    rw [hcomp]
    exact Measurable.comap_le
      ((by fun_prop : Measurable fun (w : Fin (n + 1) → S_Y) (i : Fin (m + 1)) ↦
        w (Fin.castLE (Nat.add_le_add_right hmn 1) i)).comp (comap_measurable _))
  le' n :=
    Measurable.comap_le (Measurable.of_eval fun i : Fin (n +
        1) ↦ hf.comp (measurable_pi_apply i.val))

/-- At time $n$, `aggregatedFiltration f hf n` is the $\sigma$-algebra pulled back along the
aggregated prefix map $\omega \mapsto (f(\omega(0)), \dots, f(\omega(n)))$. -/
@[simp]
theorem aggregatedFiltration_apply (f : S_Z → S_Y) (hf : Measurable f) (n : ℕ) :
    aggregatedFiltration f hf n =
      MeasurableSpace.comap (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) inferInstance := by
  rfl

/-- The aggregated history filtration `aggregatedFiltration f hf` is coarser than
`Filtration.piLE`. -/
theorem aggregatedFiltration_le_piLE (f : S_Z → S_Y) (hf : Measurable f) :
    aggregatedFiltration f hf ≤ Filtration.piLE := by
  intro n
  rw [aggregatedFiltration_apply, Filtration.piLE_eq_comap_prefix]
  have hcomp : (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val)) =
      (fun (w : Fin (n + 1) → S_Z) (i : Fin (n + 1)) ↦ f (w i)) ∘
      fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ ω i.val := rfl
  rw [hcomp]
  exact Measurable.comap_le
    ((Measurable.of_eval fun i : Fin (n + 1) ↦ hf.comp (measurable_pi_apply i)).comp
      (comap_measurable _))

/-- The aggregated coordinate process $n \mapsto f(\omega(n))$ is adapted to
`aggregatedFiltration f hf`. -/
theorem adapted_aggregatedFiltration (f : S_Z → S_Y) (hf : Measurable f) :
    Adapted (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n)) :=
  Filtration.adapted_of_eq_comap_prefix (aggregatedFiltration_apply f hf)

/-- The aggregated coordinate process $n \mapsto f(\omega(n))$ is adapted to `Filtration.piLE`. -/
theorem adapted_piLE_comp (f : S_Z → S_Y) (hf : Measurable f) :
    Adapted Filtration.piLE (fun n (ω : ℕ → S_Z) ↦ f (ω n)) :=
  fun n ↦ hf.comp (Filtration.adapted_piLE n)

/-- If $P$ and $Q$ are intertwined by $f : S_Z \to S_Y$ via $(P\ z).\mathrm{map}\ f = Q\ (f\ z)$,
then $Y_n(\omega) = f(\omega(n))$ is a Markov chain with transition kernel $Q$ relative to
`Filtration.piLE`. -/
theorem isMarkovChain_piLE_of_map_eq (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (Q : Kernel S_Y S_Y) [IsMarkovKernel Q]
    {f : S_Z → S_Y} (hf : Measurable f) (h : ∀ z : S_Z, (P z).map f = Q (f z)) :
    IsMarkovChain Filtration.piLE (fun n (ω : ℕ → S_Z) ↦ f (ω n)) Q (markovChainLaw ν P) := by
  have hZ := isMarkovChain_markovChainLaw ν P
  refine ⟨adapted_piLE_comp f hf, fun n g hg hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hstep := hZ.condExp_eq n (fun z ↦ g (f z)) (hg.comp hf) ⟨C, fun z ↦ hC (f z)⟩
  filter_upwards [hstep] with ω hω
  rw [hω, ← h (ω n), integral_map hf.aemeasurable hg.aestronglyMeasurable]

/-- If $P$ and $Q$ are intertwined by $f : S_Z \to S_Y$ via $(P\ z).\mathrm{map}\ f = Q\ (f\ z)$,
then $Y_n(\omega) = f(\omega(n))$ is a Markov chain with transition kernel $Q$ relative to
`aggregatedFiltration f hf`. -/
theorem isMarkovChain_aggregatedFiltration_of_map_eq (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (Q : Kernel S_Y S_Y) [IsMarkovKernel Q]
    {f : S_Z → S_Y} (hf : Measurable f) (h : ∀ z : S_Z, (P z).map f = Q (f z)) :
    IsMarkovChain (aggregatedFiltration f hf) (fun n (ω : ℕ → S_Z) ↦ f (ω n)) Q
      (markovChainLaw ν P) :=
  (isMarkovChain_piLE_of_map_eq ν P Q hf h).mono
    (aggregatedFiltration_le_piLE f hf) (adapted_aggregatedFiltration f hf)

/-- The $n$-step Markov property for events under `markovChainLaw ν P`: for any event $E$ in
`Filtration.piLE m` and measurable $C \subseteq S_Z$,
$\mathbb{P}(E \cap \{Z_{m+n} \in C\}) = \int_E P^n(Z_m, C)\,d\mathbb{P}$. -/
theorem markovChainLaw_inter_preimage_eval_add (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (m n : ℕ)
    {E : Set (ℕ → S_Z)} (hE : MeasurableSet[Filtration.piLE m] E)
    {C : Set S_Z} (hC : MeasurableSet C) :
    markovChainLaw ν P (E ∩ (fun ω : ℕ → S_Z ↦ ω (m + n)) ⁻¹' C) =
      ∫⁻ ω in E, (P ^ n) (ω m) C ∂markovChainLaw ν P := by
  have hE' := hE
  rw [Filtration.piLE_eq_comap_prefix] at hE'
  obtain ⟨A, hA, rfl⟩ := hE'
  have hshift_pre : (fun ω : ℕ → S_Z ↦ ω (m + n)) ⁻¹' C =
      (shift S_Z)^[m] ⁻¹' ((fun ω : ℕ → S_Z ↦ ω n) ⁻¹' C) := by
    ext ω; simp [shift_iterate_apply, Nat.add_comm]
  have hC_shift : MeasurableSet ((fun ω : ℕ → S_Z ↦ ω (m + n)) ⁻¹' C) :=
    hC.preimage (measurable_pi_apply (m + n))
  rw [Set.inter_comm, ← Measure.restrict_apply hC_shift, hshift_pre,
    ← Measure.map_apply (measurable_shift_iterate m) (hC.preimage (measurable_pi_apply n)),
    ← Measure.map_apply (measurable_pi_apply n) hC,
    Measure.markovChainLaw_restrict_map_shift_iterate ν P m hA,
    Measure.markovChainLaw_map_eval,
    Measure.bind_apply hC (Kernel.aemeasurable _),
    lintegral_map ((P ^ n).measurable_coe hC) (measurable_pi_apply m)]

end AggregatedBasics

section OneToOnePreservation

variable {S_Z S_Y : Type*} [MeasurableSpace S_Z] [MeasurableSpace S_Y]

/-- The transition kernel on $S_Y$ obtained by conjugating $P$ along $e : S_Z \simeq_{\mathrm{m}}
S_Y$. -/
def equivKernel (P : Kernel S_Z S_Z) (e : S_Z ≃ᵐ S_Y) : Kernel S_Y S_Y :=
  (P.comap e.symm e.symm.measurable).map e

/-- Explicit formula for `equivKernel`. -/
theorem equivKernel_def (P : Kernel S_Z S_Z) (e : S_Z ≃ᵐ S_Y) :
    equivKernel P e = (P.comap e.symm e.symm.measurable).map e := by rfl

instance instIsMarkovKernelEquivKernel (P : Kernel S_Z S_Z) [IsMarkovKernel P] (e : S_Z ≃ᵐ S_Y) :
    IsMarkovKernel (equivKernel P e) :=
  Kernel.IsMarkovKernel.map _ e.measurable

/-- Evaluating `equivKernel P e` at $y \in S_Y$ pushes $P(e^{-1}(y), \cdot)$ forward along $e$. -/
@[simp]
theorem equivKernel_apply (P : Kernel S_Z S_Z) (e : S_Z ≃ᵐ S_Y) (y : S_Y) :
    equivKernel P e y = (P (e.symm y)).map e := by
  rw [equivKernel, Kernel.map_apply _ e.measurable, Kernel.comap_apply]

/-- A measurable equivalence $e : S_Z \simeq_{\mathrm{m}} S_Y$ intertwines $P$ and
`equivKernel P e`. -/
theorem map_equiv_eq_equivKernel (P : Kernel S_Z S_Z) (e : S_Z ≃ᵐ S_Y) (z : S_Z) :
    (P z).map e = equivKernel P e (e z) := by simp

/-- A one-to-one measurable aggregating equivalence $e : S_Z \simeq_{\mathrm{m}} S_Y$ maps
`markovChainLaw ν P` to `markovChainLaw (ν.map e) (equivKernel P e)`. -/
theorem aggregatedChainLaw_measurableEquiv (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (e : S_Z ≃ᵐ S_Y) :
    aggregatedChainLaw ν P e = markovChainLaw (ν.map e) (equivKernel P e) :=
  Measure.markovChainLaw_map_comp ν P (equivKernel P e) e.measurable (map_equiv_eq_equivKernel P e)

/-- A process derived from a Markov chain by a one-to-one measurable aggregating equivalence is
always a Markov chain relative to its aggregated history filtration. -/
theorem isMarkovChain_aggregated_measurableEquiv (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] (e : S_Z ≃ᵐ S_Y) :
    IsMarkovChain (aggregatedFiltration e e.measurable) (fun n (ω : ℕ → S_Z) ↦ e (ω n))
      (equivKernel P e) (markovChainLaw ν P) :=
  isMarkovChain_aggregatedFiltration_of_map_eq ν P (equivKernel P e) e.measurable
    (map_equiv_eq_equivKernel P e)

/-- The aggregated history filtration of a measurable equivalence $e : S_Z \simeq_{\mathrm{m}} S_Y$
coincides with the full underlying filtration `Filtration.piLE`. -/
theorem aggregatedFiltration_measurableEquiv_eq_piLE (e : S_Z ≃ᵐ S_Y) :
    aggregatedFiltration e e.measurable = Filtration.piLE := by
  refine Filtration.ext (funext fun n ↦ ?_)
  refine le_antisymm (aggregatedFiltration_le_piLE e e.measurable n) ?_
  rw [Filtration.piLE_eq_comap_prefix, aggregatedFiltration_apply]
  have hcomp : (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ ω i.val) =
      (fun (w : Fin (n + 1) → S_Y) (i : Fin (n + 1)) ↦ e.symm (w i)) ∘
        fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ e (ω i.val) := by
    funext ω i; simp
  rw [hcomp]
  exact Measurable.comap_le
    ((measurable_pi_iff.2 fun i ↦ e.symm.measurable.comp (measurable_pi_apply i)).comp
      (comap_measurable _))

/-- The transition kernel on $S_Y$ obtained by pushing $P$ forward along a measurable embedding
$f : S_Z \to S_Y$ via its measurable left inverse `hf.invFun`. -/
def embeddingKernel [Nonempty S_Z] (P : Kernel S_Z S_Z) {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) : Kernel S_Y S_Y :=
  (P.comap hf.invFun hf.measurable_invFun).map f

/-- Explicit formula for `embeddingKernel`. -/
theorem embeddingKernel_def [Nonempty S_Z] (P : Kernel S_Z S_Z) {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) :
    embeddingKernel P hf = (P.comap hf.invFun hf.measurable_invFun).map f := by rfl

instance instIsMarkovKernelEmbeddingKernel [Nonempty S_Z] (P : Kernel S_Z S_Z) [IsMarkovKernel P]
    {f : S_Z → S_Y} (hf : MeasurableEmbedding f) : IsMarkovKernel (embeddingKernel P hf) :=
  Kernel.IsMarkovKernel.map _ hf.measurable

/-- Evaluating `embeddingKernel P hf` at $y \in S_Y$ pushes $P(\mathrm{invFun}\ y, \cdot)$ forward
along $f$. -/
@[simp]
theorem embeddingKernel_apply [Nonempty S_Z] (P : Kernel S_Z S_Z) {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) (y : S_Y) :
    embeddingKernel P hf y = (P (hf.invFun y)).map f := by
  rw [embeddingKernel, Kernel.map_apply _ hf.measurable, Kernel.comap_apply]

/-- A measurable embedding $f : S_Z \to S_Y$ intertwines $P$ and `embeddingKernel P hf`. -/
theorem map_embedding_eq_embeddingKernel [Nonempty S_Z] (P : Kernel S_Z S_Z) {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) (z : S_Z) :
    (P z).map f = embeddingKernel P hf (f z) := by
  rw [embeddingKernel_apply, hf.leftInverse_invFun z]

/-- A measurable embedding $f : S_Z \to S_Y$ maps `markovChainLaw ν P` to
`markovChainLaw (ν.map f) (embeddingKernel P hf)`. -/
theorem aggregatedChainLaw_measurableEmbedding [Nonempty S_Z] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : MeasurableEmbedding f) :
    aggregatedChainLaw ν P f = markovChainLaw (ν.map f) (embeddingKernel P hf) :=
  Measure.markovChainLaw_map_comp ν P (embeddingKernel P hf) hf.measurable
    (map_embedding_eq_embeddingKernel P hf)

/-- A process derived from a Markov chain by a measurable embedding $f : S_Z \to S_Y$ is a Markov
chain relative to its aggregated history filtration. -/
theorem isMarkovChain_aggregated_measurableEmbedding [Nonempty S_Z] (ν : Measure S_Z)
    [IsFiniteMeasure ν] (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) :
    IsMarkovChain (aggregatedFiltration f hf.measurable) (fun n (ω : ℕ → S_Z) ↦ f (ω n))
      (embeddingKernel P hf) (markovChainLaw ν P) :=
  isMarkovChain_aggregatedFiltration_of_map_eq ν P (embeddingKernel P hf) hf.measurable
    (map_embedding_eq_embeddingKernel P hf)

/-- The aggregated history filtration of a measurable embedding $f : S_Z \to S_Y$ (with nonempty
$S_Z$) coincides with the full underlying filtration `Filtration.piLE`. -/
theorem aggregatedFiltration_measurableEmbedding_eq_piLE [Nonempty S_Z] {f : S_Z → S_Y}
    (hf : MeasurableEmbedding f) :
    aggregatedFiltration f hf.measurable = Filtration.piLE := by
  refine Filtration.ext (funext fun n ↦ ?_)
  refine le_antisymm (aggregatedFiltration_le_piLE f hf.measurable n) ?_
  rw [Filtration.piLE_eq_comap_prefix, aggregatedFiltration_apply]
  have hcomp : (fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ ω i.val) =
      (fun (w : Fin (n + 1) → S_Y) (i : Fin (n + 1)) ↦ hf.invFun (w i)) ∘
        fun (ω : ℕ → S_Z) (i : Fin (n + 1)) ↦ f (ω i.val) := by
    funext ω i; exact (hf.leftInverse_invFun (ω i.val)).symm
  rw [hcomp]
  exact Measurable.comap_le
    ((measurable_pi_iff.2 fun i ↦ hf.measurable_invFun.comp (measurable_pi_apply i)).comp
      (comap_measurable _))

private theorem measurableEmbedding_of_discrete_injective [DiscreteMeasurableSpace S_Z]
    [DiscreteMeasurableSpace S_Y] {f : S_Z → S_Y} (hf : Function.Injective f) :
    MeasurableEmbedding f where
  injective := hf
  measurable := Measurable.of_discrete
  measurableSet_image' _ _ := MeasurableSet.of_discrete

/-- Any one-to-one (injective) function $f : S_Z \to S_Y$ between discrete measurable spaces maps
`markovChainLaw ν P` to a Markov chain path law on $S_Y$. -/
theorem aggregatedChainLaw_injective [Nonempty S_Z] [DiscreteMeasurableSpace S_Z]
    [DiscreteMeasurableSpace S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Function.Injective f) :
    ∃ (Q : Kernel S_Y S_Y) (_ : IsMarkovKernel Q),
      aggregatedChainLaw ν P f = markovChainLaw (ν.map f) Q :=
  ⟨embeddingKernel P (measurableEmbedding_of_discrete_injective hf), inferInstance,
    aggregatedChainLaw_measurableEmbedding ν P (measurableEmbedding_of_discrete_injective hf)⟩

/-- Any one-to-one (injective) function $f : S_Z \to S_Y$ between discrete measurable spaces
preserves the Markov property relative to `aggregatedFiltration f`. -/
theorem isMarkovChain_aggregated_injective [Nonempty S_Z] [DiscreteMeasurableSpace S_Z]
    [DiscreteMeasurableSpace S_Y] (ν : Measure S_Z) [IsFiniteMeasure ν]
    (P : Kernel S_Z S_Z) [IsMarkovKernel P] {f : S_Z → S_Y} (hf : Function.Injective f) :
    ∃ (Q : Kernel S_Y S_Y) (_ : IsMarkovKernel Q),
      IsMarkovChain (aggregatedFiltration f Measurable.of_discrete)
        (fun n (ω : ℕ → S_Z) ↦ f (ω n)) Q (markovChainLaw ν P) :=
  ⟨embeddingKernel P (measurableEmbedding_of_discrete_injective hf), inferInstance,
    isMarkovChain_aggregated_measurableEmbedding ν P (measurableEmbedding_of_discrete_injective hf)⟩

end OneToOnePreservation

section NonMarkovCounterexample

/-- Initial distribution on `Fin 3` assigning mass $1/2$ to $0$ and $1/2$ to $2$. -/
def nonMarkovAmpInit : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

instance instIsProbabilityMeasureNonMarkovAmpInit : IsProbabilityMeasure nonMarkovAmpInit := by
  refine ⟨?_⟩
  simp [nonMarkovAmpInit, ENNReal.inv_two_add_inv_two]

/-- Deterministic Markov transition kernel on `Fin 3`: $0 \mapsto 0$, $1 \mapsto 2$, $2 \mapsto 1$.
-/
def nonMarkovAmpKernel : Kernel (Fin 3) (Fin 3) :=
  Kernel.deterministic (fun z : Fin 3 ↦ match z with | 0 => 0 | 1 => 2 | 2 => 1)
    Measurable.of_discrete

instance instIsMarkovKernelNonMarkovAmpKernel : IsMarkovKernel nonMarkovAmpKernel := by
  rw [nonMarkovAmpKernel]; infer_instance

/-- Surjective many-to-one aggregation `Fin 3 → Bool` identifying $0$ and $1$ (`false`) and mapping
$2 \mapsto \mathrm{true}$. -/
def nonMarkovAmpProj (z : Fin 3) : Bool :=
  match z with
  | 0 => false
  | 1 => false
  | 2 => true

/-- `nonMarkovAmpProj : Fin 3 → Bool` is surjective. -/
theorem surjective_nonMarkovAmpProj : Function.Surjective nonMarkovAmpProj := by
  rintro (_ | _)
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- **Aggregated Markov processes are generally not Markov (path-law negation).** The aggregated
chain `aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj` does not coincide
with `inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ` for any sequence of Markov
kernels `κ : ℕ → Kernel Bool Bool`. -/
theorem aggregatedChainLaw_nonMarkovAmp_ne_inhomogMarkovLaw :
    ∀ (κ : ℕ → Kernel Bool Bool) [∀ n, IsMarkovKernel (κ n)],
      aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj ≠
        inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ := by
  intro κ _ heq
  let μ := markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel
  have hnot_eq : ∀ {a b : Fin 3}, a ≠ b → Measure.dirac a {b} = 0 := fun h ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (mt Set.mem_singleton_iff.1 h)]
  have hpre_eq : ∀ w : Fin 3 → Bool,
      ((aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj).map
          fun y (i : Fin 3) ↦ y i.val) {w} =
        (μ.map fun z (i : Fin 3) ↦ z i.val)
          ((fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ nonMarkovAmpProj (u i)) ⁻¹' {w}) := by
    intro w
    have hc : (fun (y : ℕ → Bool) (i : Fin 3) ↦ y i.val) ∘ aggregatedPath nonMarkovAmpProj =
        (fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ nonMarkovAmpProj (u i)) ∘
          fun (z : ℕ → Fin 3) (i : Fin 3) ↦ z i.val := rfl
    rw [aggregatedChainLaw, Measure.map_map (by fun_prop)
      (measurable_aggregatedPath Measurable.of_discrete), hc,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton w)]
  let wF : Fin 3 → Bool := ![false, false, false]
  let wFT : Fin 3 → Bool := ![false, false, true]
  let wTF : Fin 3 → Bool := ![true, false, true]
  let u₀ : Fin 3 → Fin 3 := ![0, 0, 0]
  let u₂ : Fin 3 → Fin 3 := ![2, 1, 2]
  have hu₀ : ({u₀} : Set (Fin 3 → Fin 3)) ⊆
      (fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ nonMarkovAmpProj (u i)) ⁻¹' {wF} := by
    intro u hu
    rw [Set.mem_singleton_iff] at hu; subst hu
    ext i; fin_cases i <;> rfl
  have hu₂ : ({u₂} : Set (Fin 3 → Fin 3)) ⊆
      (fun (u : Fin 3 → Fin 3) (i : Fin 3) ↦ nonMarkovAmpProj (u i)) ⁻¹' {wTF} := by
    intro u hu
    rw [Set.mem_singleton_iff] at hu; subst hu
    ext i; fin_cases i <;> rfl
  have hmF : 1 / 2 ≤ ((inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ).map
      fun y (i : Fin 3) ↦ y i.val) {wF} := by
    rw [← heq, hpre_eq wF]
    refine le_trans (le_of_eq ?_) (measure_mono hu₀)
    dsimp only [μ]
    rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    simp [nonMarkovAmpInit, nonMarkovAmpKernel, Kernel.deterministic_apply, u₀]
  have hmTF : 1 / 2 ≤ ((inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ).map
      fun y (i : Fin 3) ↦ y i.val) {wTF} := by
    rw [← heq, hpre_eq wTF]
    refine le_trans (le_of_eq ?_) (measure_mono hu₂)
    dsimp only [μ]
    rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    simp [nonMarkovAmpInit, nonMarkovAmpKernel, Kernel.deterministic_apply, u₂]
  have hmFT : ((aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj).map
      fun y (i : Fin 3) ↦ y i.val) {wFT} = 0 := by
    rw [hpre_eq wFT]
    let π : (Fin 3 → Fin 3) → Fin 3 → Bool := fun u i ↦ nonMarkovAmpProj (u i)
    have hset : π ⁻¹' ({wFT} : Set (Fin 3 → Bool)) =
        (Finset.univ.filter (fun u : Fin 3 → Fin 3 ↦ π u = wFT) : Set _) := by
      ext u; simp
    rw [hset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hpu : π u = wFT := (Finset.mem_filter.1 hu).2
    have h0 : nonMarkovAmpProj (u 0) = false := congrFun hpu 0
    have h2 : nonMarkovAmpProj (u 2) = true := congrFun hpu 2
    dsimp only [μ]
    rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_two]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two]
    match h0u : u 0 with
    | 0 =>
      by_cases h1 : u 1 = 0
      · have hk1 : nonMarkovAmpKernel (u 1) {u 2} = 0 := by
          rw [h1, nonMarkovAmpKernel, Kernel.deterministic_apply]
          refine hnot_eq fun heq2 ↦ ?_
          rw [← heq2] at h2; simp [nonMarkovAmpProj] at h2
        simp [hk1]
      · have hk0 : nonMarkovAmpKernel 0 {u 1} = 0 := by
          rw [nonMarkovAmpKernel, Kernel.deterministic_apply]
          exact hnot_eq (fun heq1 ↦ h1 heq1.symm)
        simp [hk0]
    | 1 =>
      have hν1 : nonMarkovAmpInit {1} = 0 := by
        rw [nonMarkovAmpInit, add_apply, smul_apply, smul_apply,
          hnot_eq (by decide), hnot_eq (by decide)]
        simp
      simp [hν1]
    | 2 =>
      rw [h0u] at h0; simp [nonMarkovAmpProj] at h0
  have hmFT' : ((inhomogMarkovLaw (nonMarkovAmpInit.map nonMarkovAmpProj) κ).map
      fun y (i : Fin 3) ↦ y i.val) {wFT} = 0 := heq ▸ hmFT
  rw [inhomogMarkovLaw_map_prefix_apply_singleton, Fin.prod_univ_two] at hmF hmTF hmFT'
  have hνF : (nonMarkovAmpInit.map nonMarkovAmpProj) {false} = 1 / 2 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton false)]
    have hpre : nonMarkovAmpProj ⁻¹' {false} = {0, 1} := by
      ext z; fin_cases z <;> simp [nonMarkovAmpProj]
    rw [hpre, nonMarkovAmpInit]
    simp
  have hνT : (nonMarkovAmpInit.map nonMarkovAmpProj) {true} = 1 / 2 := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    have hpre : nonMarkovAmpProj ⁻¹' {true} = {2} := by
      ext z; fin_cases z <;> simp [nonMarkovAmpProj]
    rw [hpre, nonMarkovAmpInit]
    simp
  change 1 / 2 ≤ (nonMarkovAmpInit.map nonMarkovAmpProj) {false} *
      (κ 0 false {false} * κ 1 false {false}) at hmF
  change (nonMarkovAmpInit.map nonMarkovAmpProj) {false} *
      (κ 0 false {false} * κ 1 false {true}) = 0 at hmFT'
  change 1 / 2 ≤ (nonMarkovAmpInit.map nonMarkovAmpProj) {true} *
      (κ 0 true {false} * κ 1 false {true}) at hmTF
  rw [hνF] at hmF hmFT'; rw [hνT] at hmTF
  have h00_ne : κ 0 false {false} ≠ 0 := fun h00 ↦ by simp [h00] at hmF
  have h101 : κ 1 false {true} = 0 := by
    rcases mul_eq_zero.1 hmFT' with hhalf | hright
    · simp at hhalf
    · exact (mul_eq_zero.1 hright).resolve_left h00_ne
  simp [h101] at hmTF

/-- The aggregated chain `aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj`
does not equal `markovChainLaw (nonMarkovAmpInit.map nonMarkovAmpProj) Q` for any homogeneous
Markov kernel `Q : Kernel Bool Bool`. -/
theorem aggregatedChainLaw_nonMarkovAmp_ne_markovChainLaw :
    ∀ (Q : Kernel Bool Bool) [IsMarkovKernel Q],
      aggregatedChainLaw nonMarkovAmpInit nonMarkovAmpKernel nonMarkovAmpProj ≠
        markovChainLaw (nonMarkovAmpInit.map nonMarkovAmpProj) Q := by
  intro Q _ heq
  exact aggregatedChainLaw_nonMarkovAmp_ne_inhomogMarkovLaw (fun _ ↦ Q)
    (heq.trans (inhomogMarkovLaw_const _ Q).symm)

/-- The process $Y_n = \mathrm{nonMarkovAmpProj}(Z_n)$ is not a homogeneous Markov chain relative
to its natural history filtration `aggregatedFiltration`. -/
theorem not_isMarkovChain_nonMarkovAmp :
    ¬ ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q),
      IsMarkovChain (aggregatedFiltration nonMarkovAmpProj Measurable.of_discrete)
        (fun n (ω : ℕ → Fin 3) ↦ nonMarkovAmpProj (ω n)) Q
        (markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel) := by
  rintro ⟨Q, _, hmc⟩
  have hrec := (isMarkovChain_iff_prefix_recursion
    (X := fun n (ω : ℕ → Fin 3) ↦ nonMarkovAmpProj (ω n)) (κ := Q)
    (μ := markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel)
    (aggregatedFiltration_apply nonMarkovAmpProj (Measurable.of_discrete :
      Measurable nonMarkovAmpProj))).1 hmc
  have h0 : (markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel).map
      (fun ω : ℕ → Fin 3 ↦ nonMarkovAmpProj (ω 0)) =
      nonMarkovAmpInit.map nonMarkovAmpProj := by
    have hc : (fun ω : ℕ → Fin 3 ↦ nonMarkovAmpProj (ω 0)) =
        nonMarkovAmpProj ∘ (fun ω : ℕ → Fin 3 ↦ ω 0) := rfl
    rw [hc, ← Measure.map_map (Measurable.of_discrete : Measurable nonMarkovAmpProj)
      (measurable_pi_apply 0), markovChainLaw_map_eval_zero]
  have hlaw : HasLaw (fun ω (n : ℕ) ↦ nonMarkovAmpProj (ω n))
      (markovChainLaw (nonMarkovAmpInit.map nonMarkovAmpProj) Q)
      (markovChainLaw nonMarkovAmpInit nonMarkovAmpKernel) :=
    (hasLaw_markovChainLaw_iff (nonMarkovAmpInit.map nonMarkovAmpProj) Q
      (X := fun n (ω : ℕ → Fin 3) ↦ nonMarkovAmpProj (ω n))
      fun n ↦ ((Measurable.of_discrete : Measurable nonMarkovAmpProj).comp
        (measurable_pi_apply n)).aemeasurable).2 ⟨h0, hrec⟩
  exact aggregatedChainLaw_nonMarkovAmp_ne_markovChainLaw Q hlaw.map_eq

end NonMarkovCounterexample

end ProbabilityTheory

end
