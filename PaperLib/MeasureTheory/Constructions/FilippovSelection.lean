module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Constructions.SuslinSpace

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Sainte-Beuve–Aumann Selection, Measurable Diagonals, and Filippov's Implicit Function Theorem

This module establishes $s$-finiteness of measure completions `Measure.completion`, constructs the
closed-fiber Polish Baire lift `MeasureTheory.prodSuslinBaireLift` of a product-Suslin scheme,
proves the Sainte-Beuve–Aumann measurable selection theorem into Suslin Borel spaces both over
complete $s$-finite measures (everywhere and on partial domains) and over general $s$-finite
measures without completeness (producing genuinely $(\Sigma_T, \mathcal{B}(X))$-measurable almost
everywhere selectors), establishes measurable-diagonal criteria (`MeasurableEq`) for countable
point-separating families, Suslin spaces, second-countable Hausdorff spaces, and weak-$*$ duals of
separable real seminormed spaces, and deduces Filippov's implicit function theorem with and without
completeness of the base measure.

## Main declarations

- `MeasureTheory.Measure.completion.instIsFiniteMeasure`,
  `MeasureTheory.Measure.completion.instSigmaFinite`,
  `MeasureTheory.Measure.completion.instSFinite`, `MeasureTheory.prodSuslinBaireLift`,
  `MeasureTheory.isClosed_prodSuslinBaireLift`,
  `MeasureTheory.measurableSet_graph_prodSuslinBaireLift`: measure-completion finiteness and
  $s$-finiteness instances and closed-fiber Polish Baire lifts of product-Suslin schemes.
- `MeasureTheory.exists_measurable_mem_of_measurableSet_graph`,
  `MeasureTheory.exists_everywhereMeasurableSelection_of_measurableSet_graph`,
  `MeasureTheory.exists_measurable_mem_dom_of_measurableSet_graph`,
  `MeasureTheory.exists_measurable_ae_mem_dom_of_measurableSet_graph`,
  `MeasureTheory.exists_measurable_ae_mem_of_measurableSet_graph`,
  `MeasureTheory.exists_measurableSelection_of_measurableSet_graph`: Sainte-Beuve–Aumann measurable
  selection theorems into Suslin Borel spaces with and without measure completeness.
- `MeasureTheory.measurableEq_of_countable_separating`,
  `MeasureTheory.IsSuslinSpace.measurableEq`, `MeasureTheory.measurableEq_weakDual`: measurable
  diagonal (`MeasurableEq`) criteria for countable point-separating families, Suslin spaces, and
  weak-$*$ duals.
- `MeasureTheory.exists_measurable_filippov_of_isComplete`,
  `MeasureTheory.exists_measurable_ae_filippov`: Filippov's implicit function theorem over complete
  and general $s$-finite measure spaces.

## References

* Yurii Averboukh, *Control theory approach to continuous-time finite state mean field games*,
  arXiv:2103.07493 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal

section SainteBeuveSelection
namespace MeasureTheory

private noncomputable def liftToNullMeasurableSpace {T : Type*} [MeasurableSpace T]
    {ν μ : Measure T} (hν : ν ≪ μ) : Measure (NullMeasurableSpace T μ) where
  toOuterMeasure := ν.toOuterMeasure
  m_iUnion _ hs hd := measure_iUnion₀ (hd.mono fun _ _ h ↦ h.aedisjoint) fun i ↦
    (show NullMeasurableSet _ μ from hs i).mono_ac hν
  trim_le := by
    nth_rewrite 2 [← ν.trimmed]
    exact OuterMeasure.trim_anti_measurableSpace _ fun _ ↦ MeasurableSet.nullMeasurableSet

namespace Measure.completion

/-- The completion `μ.completion` of a finite measure `μ` is a finite measure on
`NullMeasurableSpace T μ`. -/
instance instIsFiniteMeasure {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] : IsFiniteMeasure μ.completion where
  measure_univ_lt_top := measure_lt_top μ Set.univ

/-- The completion `μ.completion` of a $\sigma$-finite measure `μ` is $\sigma$-finite on
`NullMeasurableSpace T μ`. -/
instance instSigmaFinite {T : Type*} [mT : MeasurableSpace T]
    (μ : Measure T) [hσ : SigmaFinite μ] : SigmaFinite μ.completion :=
  ⟨⟨{ set := @spanningSets T mT μ hσ
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ @measure_spanningSets_lt_top T mT μ hσ n
      spanning := @iUnion_spanningSets T mT μ hσ }⟩⟩

/-- The completion `μ.completion` of an $s$-finite measure `μ` is $s$-finite on
`NullMeasurableSpace T μ`. -/
instance instSFinite {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] : SFinite μ.completion := by
  let m : ℕ → Measure (NullMeasurableSpace T μ) := fun n ↦
    liftToNullMeasurableSpace (Measure.absolutelyContinuous_of_le (sfiniteSeq_le μ n))
  have hm_fin : ∀ n, IsFiniteMeasure (m n) := fun n ↦
    ⟨measure_lt_top (sfiniteSeq μ n) Set.univ⟩
  refine ⟨m, hm_fin, ?_⟩
  ext s hs
  rw [Measure.sum_apply _ hs]
  let s' : Set T := s
  exact (congrArg (fun ν : Measure T ↦ ν s') (sum_sfiniteSeq μ)).symm.trans
    (Measure.sum_apply_of_countable (sfiniteSeq μ) s')

end Measure.completion

/-- Given a product-Suslin scheme $F : (\mathbb{N} \times \mathbb{N})^{<\omega} \to \mathcal{P}(T)$,
its *Baire lift* $\Psi_F : T \to \mathcal{P}((\mathbb{N} \times \mathbb{N})^{\mathbb{N}})$ assigns
to each $t \in T$ the fiber of sequences $\gamma \in (\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$
such that $t \in F(\gamma(0), \dots, \gamma(n - 1))$ for all $n \in \mathbb{N}$. -/
def prodSuslinBaireLift {T : Type*} (F : List (ℕ × ℕ) → Set T) (t : T) : Set (ℕ → ℕ × ℕ) :=
  {γ : ℕ → ℕ × ℕ | ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ γ i)}

/-- Definitional unfolding of `MeasureTheory.prodSuslinBaireLift`. -/
lemma prodSuslinBaireLift_def {T : Type*} (F : List (ℕ × ℕ) → Set T) (t : T) :
    prodSuslinBaireLift F t =
      {γ : ℕ → ℕ × ℕ | ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ γ i)} :=
  rfl

/-- Membership characterization for `MeasureTheory.prodSuslinBaireLift`. -/
@[simp, grind =]
lemma mem_prodSuslinBaireLift_iff {T : Type*} {F : List (ℕ × ℕ) → Set T} {t : T}
    {γ : ℕ → ℕ × ℕ} :
    γ ∈ prodSuslinBaireLift F t ↔ ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ γ i) :=
  Iff.rfl

/-- Every fiber $\Psi_F(t)$ of `MeasureTheory.prodSuslinBaireLift` is closed in the Polish product
space $(\mathbb{N} \times \mathbb{N})^{\mathbb{N}}$. -/
theorem isClosed_prodSuslinBaireLift {T : Type*} (F : List (ℕ × ℕ) → Set T) (t : T) :
    IsClosed (prodSuslinBaireLift F t) := by
  have heq : prodSuslinBaireLift F t =
      ⋂ n : ℕ, (fun γ : ℕ → ℕ × ℕ ↦ fun i : Fin n ↦ γ i) ⁻¹'
        {u : Fin n → ℕ × ℕ | t ∈ F (List.ofFn u)} := by
    ext γ
    simp
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (fun γ : ℕ → ℕ × ℕ ↦ fun i : Fin n ↦ γ i) :=
    continuous_pi fun i : Fin n ↦ continuous_apply (i : ℕ)
  exact (isClosed_discrete _).preimage hcont

/-- For any measurable product-Suslin scheme $F : (\mathbb{N} \times \mathbb{N})^{<\omega} \to
\Sigma_T$, the Baire lift `MeasureTheory.prodSuslinBaireLift` has
$(\Sigma_T \otimes \mathcal{B}((\mathbb{N} \times \mathbb{N})^{\mathbb{N}}))$-measurable graph. -/
theorem measurableSet_graph_prodSuslinBaireLift {T : Type*} [MeasurableSpace T]
    {F : List (ℕ × ℕ) → Set T} (hF : ∀ w, MeasurableSet (F w)) :
    MeasurableSet (SetValuedMap.graph (prodSuslinBaireLift F)) := by
  have heq : SetValuedMap.graph (prodSuslinBaireLift F) =
      ⋂ n : ℕ, ⋃ u : Fin n → ℕ × ℕ,
        F (List.ofFn u) ×ˢ {γ : ℕ → ℕ × ℕ | ∀ i : Fin n, γ i = u i} := by
    ext ⟨t, γ⟩
    simp only [SetValuedMap.mem_graph_iff, mem_prodSuslinBaireLift_iff, mem_iInter, mem_iUnion,
      mem_prod, mem_ofPred_eq]
    refine ⟨fun h n ↦ ⟨fun i ↦ γ i, h n, fun _ ↦ rfl⟩, fun h n ↦ ?_⟩
    obtain ⟨u, huF, huγ⟩ := h n
    have hfn : (fun i : Fin n ↦ γ i) = u := funext huγ
    rwa [hfn]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun u ↦ (hF _).prod ?_
  have hclosed : IsClosed {γ : ℕ → ℕ × ℕ | ∀ i : Fin n, γ i = u i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i : Fin n ↦ isClosed_eq (continuous_apply (i : ℕ)) continuous_const
  exact hclosed.measurableSet

/-- **Sainte-Beuve–Aumann measurable selection theorem** (everywhere form over complete $s$-finite
measures): let $(T, \Sigma_T, \mu)$ be a complete $s$-finite measure space, let $X$ be a Suslin
Borel space, and let $\Phi : T \to \mathcal{P}(X)$ satisfy
$\mathrm{graph}(\Phi) \in \Sigma_T \otimes \mathcal{B}(X)$ and $\Phi(t) \neq \emptyset$ for all
$t \in T$. Then there exists a $\Sigma_T$-measurable selector $f : T \to X$ with
$f(t) \in \Phi(t)$ for all $t \in T$. -/
theorem exists_measurable_mem_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) (hne : ∀ t, (Φ t).Nonempty) :
    ∃ f : T → X, Measurable f ∧ ∀ t, f t ∈ Φ t := by
  rcases isEmpty_or_nonempty T with _ | ⟨⟨t₀⟩⟩
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  · have : Nonempty X := (hne t₀).nonempty
    obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
    let G' : Set (T × (ℕ → ℕ)) := Prod.map id π ⁻¹' SetValuedMap.graph Φ
    have hG'_meas : MeasurableSet G' := (measurable_id.prodMap hπ_cont.measurable) hG
    obtain ⟨F, hF_meas, hF_spec⟩ := isProdSuslinSet_iff.mp hG'_meas.isProdSuslinSet
    let Ψ : T → Set (ℕ → ℕ × ℕ) := prodSuslinBaireLift F
    have hΨ_ne : ∀ t, (Ψ t).Nonempty := fun t ↦ by
      obtain ⟨x, hx⟩ := hne t
      obtain ⟨α, rfl⟩ := hπ_surj x
      have hmemG' : (t, α) ∈ G' := by simpa [G', SetValuedMap.mem_graph_iff] using hx
      obtain ⟨β, hβ⟩ := (hF_spec t α).mp hmemG'
      exact ⟨fun i ↦ (α i, β i), hβ⟩
    have hΨ_eff : IsEffrosMeasurable Ψ :=
      isEffrosMeasurable_of_measurableSet_graph μ (measurableSet_graph_prodSuslinBaireLift hF_meas)
    obtain ⟨σ, hσ⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΨ_ne
      (isClosed_prodSuslinBaireLift F) hΨ_eff
    obtain ⟨hσ_meas, hσ_mem⟩ := isEverywhereMeasurableSelection_iff.mp hσ
    let proj₁ : (ℕ → ℕ × ℕ) → (ℕ → ℕ) := fun γ i ↦ (γ i).1
    have hproj₁_cont : Continuous proj₁ :=
      continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
    refine ⟨fun t ↦ π (proj₁ (σ t)), (hπ_cont.comp hproj₁_cont).measurable.comp hσ_meas, fun t ↦ ?_⟩
    have hmem : (t, proj₁ (σ t)) ∈ G' :=
      (hF_spec t (proj₁ (σ t))).mpr ⟨fun i ↦ (σ t i).2, mem_prodSuslinBaireLift_iff.mp (hσ_mem t)⟩
    simpa [G', SetValuedMap.mem_graph_iff] using hmem

/-- Bundled `IsEverywhereMeasurableSelection` form of the Sainte-Beuve–Aumann measurable selection
theorem over complete $s$-finite measure spaces. -/
theorem exists_everywhereMeasurableSelection_of_measurableSet_graph {T X : Type*}
    [MeasurableSpace T] (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X]
    [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) (hne : ∀ t, (Φ t).Nonempty) :
    ∃ f : T → X, IsEverywhereMeasurableSelection Φ f := by
  obtain ⟨f, hf_meas, hf_mem⟩ := exists_measurable_mem_of_measurableSet_graph μ hG hne
  exact ⟨f, isEverywhereMeasurableSelection_iff.mpr ⟨hf_meas, hf_mem⟩⟩

/-- Partial-domain form of the Sainte-Beuve–Aumann measurable selection theorem over a complete
$s$-finite measure space: if $X \neq \emptyset$ is a Suslin Borel space and
$\mathrm{graph}(\Phi) \in \Sigma_T \otimes \mathcal{B}(X)$, there exists a $\Sigma_T$-measurable
map $f : T \to X$ with $f(t) \in \Phi(t)$ for every $t \in \mathrm{dom}(\Phi)$. -/
theorem exists_measurable_mem_dom_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [IsSuslinSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    ∃ f : T → X, Measurable f ∧ ∀ t ∈ SetValuedMap.dom Φ, f t ∈ Φ t := by
  classical
  let x₀ : X := Classical.arbitrary X
  have hdom_meas : MeasurableSet (SetValuedMap.dom Φ) :=
    measurableSet_dom_of_measurableSet_graph μ hG
  let Φ' : T → Set X := fun t ↦ if t ∈ SetValuedMap.dom Φ then Φ t else {x₀}
  have hG' : MeasurableSet (SetValuedMap.graph Φ') := by
    have heq : SetValuedMap.graph Φ' =
        SetValuedMap.graph Φ ∪ (SetValuedMap.dom Φ)ᶜ ×ˢ {x₀} := by
      ext ⟨t, x⟩
      simp only [SetValuedMap.mem_graph_iff, Φ', mem_union, mem_prod, mem_compl_iff,
        mem_singleton_iff]
      by_cases ht : t ∈ SetValuedMap.dom Φ
      · simp [ht]
      · simp only [ht, ↓reduceIte, not_false_eq_true, true_and]
        exact ⟨fun hx ↦ Or.inr (mem_singleton_iff.mp hx),
          fun h ↦ h.elim (fun hx ↦ absurd (SetValuedMap.mem_dom_iff.mpr ⟨x, hx⟩) ht)
            mem_singleton_iff.mpr⟩
    rw [heq]
    exact hG.union (hdom_meas.compl.prod isClosed_singleton.measurableSet)
  have hne' : ∀ t, (Φ' t).Nonempty := fun t ↦ by
    dsimp only [Φ']
    split_ifs with ht
    · exact SetValuedMap.mem_dom_iff.mp ht
    · exact singleton_nonempty x₀
  obtain ⟨f, hf_meas, hf_mem⟩ := exists_measurable_mem_of_measurableSet_graph μ hG' hne'
  refine ⟨f, hf_meas, fun t ht ↦ ?_⟩
  have h := hf_mem t
  dsimp only [Φ'] at h
  rwa [ite_eq_left_iff.mpr fun hc ↦ absurd ht hc] at h

private lemma exists_nullMeasurable_baireLift {T : Type*} {m₀ : MeasurableSpace T}
    (μ : @Measure T m₀) [@SFinite T m₀ μ] {F : List (ℕ × ℕ) → Set T}
    (hF : ∀ w, @MeasurableSet T m₀ (F w)) :
    ∃ σ : T → ℕ → ℕ × ℕ, @NullMeasurable T (ℕ → ℕ × ℕ) m₀ inferInstance σ μ ∧
      ∀ t ∈ SetValuedMap.dom (prodSuslinBaireLift F), σ t ∈ prodSuslinBaireLift F t := by
  let F' : List (ℕ × ℕ) → Set (@NullMeasurableSpace T m₀ μ) := F
  have hF' : ∀ w, @MeasurableSet (@NullMeasurableSpace T m₀ μ)
      (@NullMeasurableSpace.instMeasurableSpace T m₀ μ) (F' w) :=
    fun w ↦ @MeasurableSet.nullMeasurableSet T m₀ μ (F w) (hF w)
  exact @exists_measurable_mem_dom_of_measurableSet_graph (@NullMeasurableSpace T m₀ μ)
    (ℕ → ℕ × ℕ) (@NullMeasurableSpace.instMeasurableSpace T m₀ μ) (@Measure.completion T m₀ μ)
    (@Measure.completion.instSFinite T m₀ μ _) (@Measure.completion.isComplete T m₀ μ)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (prodSuslinBaireLift F')
    (@measurableSet_graph_prodSuslinBaireLift (@NullMeasurableSpace T m₀ μ)
      (@NullMeasurableSpace.instMeasurableSpace T m₀ μ) F' hF')

/-- **Sainte-Beuve–Aumann almost-everywhere measurable uniformization without completeness**: over
any (not necessarily complete) $s$-finite measure space $(T, \Sigma_T, \mu)$ and nonempty Suslin
Borel space $X$, if $\mathrm{graph}(\Phi) \in \Sigma_T \otimes \mathcal{B}(X)$, there exists a
genuinely $(\Sigma_T, \mathcal{B}(X))$-measurable map $f : T \to X$ such that $f(t) \in \Phi(t)$
for $\mu$-almost every $t \in \mathrm{dom}(\Phi)$. -/
theorem exists_measurable_ae_mem_dom_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [TopologicalSpace X] [IsSuslinSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    ∃ f : T → X, Measurable f ∧ ∀ᵐ t ∂μ, t ∈ SetValuedMap.dom Φ → f t ∈ Φ t := by
  obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
  let G' : Set (T × (ℕ → ℕ)) := Prod.map id π ⁻¹' SetValuedMap.graph Φ
  have hG'_meas : MeasurableSet G' := (measurable_id.prodMap hπ_cont.measurable) hG
  obtain ⟨F, hF_meas, hF_spec⟩ := isProdSuslinSet_iff.mp hG'_meas.isProdSuslinSet
  obtain ⟨σ, hσ_nm, hσ_dom⟩ := exists_nullMeasurable_baireLift μ hF_meas
  have hσ_ae : AEMeasurable σ μ := hσ_nm.aemeasurable
  let σ_m : T → (ℕ → ℕ × ℕ) := hσ_ae.mk σ
  let proj₁ : (ℕ → ℕ × ℕ) → (ℕ → ℕ) := fun γ i ↦ (γ i).1
  have hproj₁_cont : Continuous proj₁ :=
    continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)
  refine ⟨fun t ↦ π (proj₁ (σ_m t)),
    (hπ_cont.comp hproj₁_cont).measurable.comp hσ_ae.measurable_mk, ?_⟩
  filter_upwards [hσ_ae.ae_eq_mk] with t ht_eq ht_dom
  obtain ⟨x, hxΦ⟩ := SetValuedMap.mem_dom_iff.mp ht_dom
  obtain ⟨α, rfl⟩ := hπ_surj x
  have hmemG' : (t, α) ∈ G' := by simpa [G', SetValuedMap.mem_graph_iff] using hxΦ
  obtain ⟨β, hβ⟩ := (hF_spec t α).mp hmemG'
  have ht_Ψ : t ∈ SetValuedMap.dom (prodSuslinBaireLift F) :=
    SetValuedMap.mem_dom_iff.mpr ⟨fun i ↦ (α i, β i), hβ⟩
  have hσ_in : σ_m t ∈ prodSuslinBaireLift F t := by
    change σ t = σ_m t at ht_eq
    rw [← ht_eq]
    exact hσ_dom t ht_Ψ
  have hmem_res : (t, proj₁ (σ_m t)) ∈ G' :=
    (hF_spec t (proj₁ (σ_m t))).mpr ⟨fun i ↦ (σ_m t i).2, mem_prodSuslinBaireLift_iff.mp hσ_in⟩
  simpa [G', SetValuedMap.mem_graph_iff] using hmem_res

/-- **Sainte-Beuve–Aumann almost-everywhere measurable selection theorem without completeness**:
over any $s$-finite measure space $(T, \Sigma_T, \mu)$ and nonempty Suslin Borel space $X$, if
$\mathrm{graph}(\Phi) \in \Sigma_T \otimes \mathcal{B}(X)$ and $\Phi(t) \neq \emptyset$ for
$\mu$-almost every $t \in T$, there exists a genuinely $(\Sigma_T, \mathcal{B}(X))$-measurable map
$f : T \to X$ with $f(t) \in \Phi(t)$ for $\mu$-almost every $t \in T$. -/
theorem exists_measurable_ae_mem_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [TopologicalSpace X] [IsSuslinSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) (hne : ∀ᵐ t ∂μ, (Φ t).Nonempty) :
    ∃ f : T → X, Measurable f ∧ ∀ᵐ t ∂μ, f t ∈ Φ t := by
  obtain ⟨f, hf_meas, hf_dom⟩ := exists_measurable_ae_mem_dom_of_measurableSet_graph μ hG
  refine ⟨f, hf_meas, ?_⟩
  filter_upwards [hf_dom, hne] with t ht hne_t
  exact ht (SetValuedMap.mem_dom_iff.mpr hne_t)

/-- Bundled `IsMeasurableSelection` form of the Sainte-Beuve–Aumann almost-everywhere measurable
selection theorem without completeness. -/
theorem exists_measurableSelection_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [TopologicalSpace X] [IsSuslinSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X}
    (hG : MeasurableSet (SetValuedMap.graph Φ)) (hne : ∀ᵐ t ∂μ, (Φ t).Nonempty) :
    ∃ f : T → X, IsMeasurableSelection Φ μ f := by
  obtain ⟨f, hf_meas, hf_ae⟩ := exists_measurable_ae_mem_of_measurableSet_graph μ hG hne
  exact ⟨f, isMeasurableSelection_iff.mpr ⟨hf_meas, hf_ae⟩⟩

end MeasureTheory
end SainteBeuveSelection

section MeasurableDiagonal
namespace MeasureTheory

/-- If $(Y, \Sigma_Y)$ admits a countable point-separating family of measurable maps
$d_i : Y \to Z_i$ into measurable spaces with measurable diagonals (`MeasurableEq`), then $Y$ has
measurable diagonal (`MeasurableEq Y`). -/
theorem measurableEq_of_countable_separating {Y ι : Type*} [MeasurableSpace Y] [Countable ι]
    {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableEq (Z i)]
    (d : ∀ i, Y → Z i) (hd : ∀ i, Measurable (d i))
    (hsep : ∀ y₁ y₂, (∀ i, d i y₁ = d i y₂) → y₁ = y₂) :
    MeasurableEq Y := by
  refine ⟨?_⟩
  have heq : Set.diagonal Y = ⋂ i : ι, Prod.map (d i) (d i) ⁻¹' Set.diagonal (Z i) := by
    ext ⟨y₁, y₂⟩
    simp only [mem_diagonal_iff, mem_iInter, mem_preimage, Prod.map_apply]
    exact ⟨fun h i ↦ congrArg (d i) h, hsep y₁ y₂⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ ((hd i).prodMap (hd i)) measurableSet_diagonal

/-- Explicit set-measurability form of `MeasureTheory.measurableEq_of_countable_separating`. -/
theorem measurableSet_diagonal_of_countable_separating {Y ι : Type*} [MeasurableSpace Y]
    [Countable ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableEq (Z i)]
    (d : ∀ i, Y → Z i) (hd : ∀ i, Measurable (d i))
    (hsep : ∀ y₁ y₂, (∀ i, d i y₁ = d i y₂) → y₁ = y₂) :
    MeasurableSet (Set.diagonal Y) :=
  (measurableEq_of_countable_separating d hd hsep).measurableSet_diagonal

/-- Any Hausdorff topological space $Y$ with measurable open sets whose square $Y \times Y$ is
hereditarily Lindelöf has measurable diagonal (`MeasurableEq Y`). -/
theorem measurableEq_of_t2Space_of_hereditarilyLindelofSpace_prod {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [HereditarilyLindelofSpace (Y × Y)]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    MeasurableEq Y := by
  refine ⟨?_⟩
  let off : Set (Y × Y) := (Set.diagonal Y)ᶜ
  have hsep : ∀ p : off, ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ p.val.1 ∈ U ∧ p.val.2 ∈ V ∧
      Disjoint U V := fun p ↦ t2_separation p.property
  choose U V hU_open hV_open hpU hpV hUV using hsep
  have hcov : (⋃ p : off, U p ×ˢ V p) = off := by
    refine Subset.antisymm (iUnion_subset fun p ⟨y₁, y₂⟩ ⟨h₁, h₂⟩ hy ↦ ?_) fun ⟨y₁, y₂⟩ h ↦ ?_
    · rw [mem_diagonal_iff] at hy
      exact disjoint_left.mp (hUV p) h₁ (hy ▸ h₂)
    · exact mem_iUnion.mpr ⟨⟨(y₁, y₂), h⟩, hpU _, hpV _⟩
  obtain ⟨t, htc, ht_eq⟩ :=
    eq_open_union_countable (fun p : off ↦ U p ×ˢ V p) fun p ↦ (hU_open p).prod (hV_open p)
  have hoff_meas : MeasurableSet off := by
    rw [← hcov, ← ht_eq]
    exact MeasurableSet.biUnion htc fun p _ ↦
      (hU_open p).measurableSet.prod (hV_open p).measurableSet
  exact MeasurableSet.of_compl hoff_meas

namespace IsSuslinSpace

/-- Every Suslin topological space $Y$ equipped with a $\sigma$-field containing all open sets (in
particular, its Borel $\sigma$-field) has measurable diagonal (`MeasurableEq Y`). -/
instance (priority := 100) measurableEq {Y : Type*} [TopologicalSpace Y]
    [IsSuslinSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    MeasurableEq Y :=
  measurableEq_of_t2Space_of_hereditarilyLindelofSpace_prod

end IsSuslinSpace

/-- For every separable real seminormed space $E$, its weak-$*$ dual `WeakDual ℝ E` equipped with
any $\sigma$-field containing all weak-$*$ open sets (in particular, its Borel $\sigma$-field)
has measurable diagonal (`MeasurableEq (WeakDual ℝ E)`). -/
theorem measurableEq_weakDual (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [MeasurableSpace (WeakDual ℝ E)] [OpensMeasurableSpace (WeakDual ℝ E)] :
    MeasurableEq (WeakDual ℝ E) :=
  inferInstance

/-- For every separable real seminormed space $E$, the diagonal of `WeakDual ℝ E` belongs to the
product $\sigma$-field $\mathcal{B}(E^*) \otimes \mathcal{B}(E^*)$. -/
theorem measurableSet_diagonal_weakDual (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [MeasurableSpace (WeakDual ℝ E)] [OpensMeasurableSpace (WeakDual ℝ E)] :
    MeasurableSet (Set.diagonal (WeakDual ℝ E)) :=
  (measurableEq_weakDual E).measurableSet_diagonal

end MeasureTheory
end MeasurableDiagonal

section FilippovImplicitFunction
namespace MeasureTheory

/-- **Filippov's implicit function theorem** (everywhere form over complete $s$-finite measures):
let $(T, \Sigma_T, \mu)$ be a complete $s$-finite measure space, let $X$ be a Suslin Borel space,
let $(Y, \Sigma_Y)$ have measurable diagonal (`MeasurableEq Y`), let $U : T \to \mathcal{P}(X)$
have measurable graph, and let $\Phi : T \times X \to Y$ and $g : T \to Y$ be measurable with
$g(t) \in \Phi(t, U(t))$ for every $t \in T$. Then there exists a $(\Sigma_T, \mathcal{B}(X))$-
measurable map $f : T \to X$ such that $f(t) \in U(t)$ and $\Phi(t, f(t)) = g(t)$ for all
$t \in T$. -/
theorem exists_measurable_filippov_of_isComplete {T X Y : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [IsSuslinSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {U : T → Set X} (hU : MeasurableSet (SetValuedMap.graph U))
    {Φ : T × X → Y} (hΦ : Measurable Φ) {g : T → Y} (hg : Measurable g)
    (hmem : ∀ t, g t ∈ (fun x ↦ Φ (t, x)) '' U t) :
    ∃ f : T → X, Measurable f ∧ ∀ t, f t ∈ U t ∧ Φ (t, f t) = g t := by
  let Ψ : T → Set X := fun t ↦ {x ∈ U t | Φ (t, x) = g t}
  have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ) := by
    have heq : SetValuedMap.graph Ψ =
        SetValuedMap.graph U ∩ (fun p : T × X ↦ (Φ p, g p.1)) ⁻¹' Set.diagonal Y := by
      ext ⟨t, x⟩
      simp [Ψ, SetValuedMap.mem_graph_iff]
    rw [heq]
    exact hU.inter ((hΦ.prodMk (hg.comp measurable_fst)) measurableSet_diagonal)
  have hΨ_ne : ∀ t, (Ψ t).Nonempty := fun t ↦ by
    obtain ⟨x, hxU, hxg⟩ := hmem t
    exact ⟨x, hxU, hxg⟩
  exact exists_measurable_mem_of_measurableSet_graph μ hΨ_graph hΨ_ne

/-- **Filippov's implicit function theorem** (almost-everywhere genuinely $\Sigma_T$-measurable
form without completeness): let $(T, \Sigma_T, \mu)$ be an $s$-finite measure space, let $X$ be a
nonempty Suslin Borel space, let $(Y, \Sigma_Y)$ have measurable diagonal (`MeasurableEq Y`), let
$U : T \to \mathcal{P}(X)$ have measurable graph, let $\Phi : T \times X \to Y$ be measurable, and
let $g : T \to Y$ be $\mu$-almost-everywhere measurable with $g(t) \in \Phi(t, U(t))$ for
$\mu$-almost every $t \in T$. Then there exists a genuinely $(\Sigma_T, \mathcal{B}(X))$-measurable
map $f : T \to X$ such that $f(t) \in U(t)$ and $\Phi(t, f(t)) = g(t)$ for $\mu$-almost every
$t \in T$. -/
theorem exists_measurable_ae_filippov {T X Y : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [TopologicalSpace X] [IsSuslinSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {U : T → Set X} (hU : MeasurableSet (SetValuedMap.graph U))
    {Φ : T × X → Y} (hΦ : Measurable Φ) {g : T → Y} (hg : AEMeasurable g μ)
    (hmem : ∀ᵐ t ∂μ, g t ∈ (fun x ↦ Φ (t, x)) '' U t) :
    ∃ f : T → X, Measurable f ∧ ∀ᵐ t ∂μ, f t ∈ U t ∧ Φ (t, f t) = g t := by
  let g_m : T → Y := hg.mk g
  let Ψ_m : T → Set X := fun t ↦ {x ∈ U t | Φ (t, x) = g_m t}
  have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ_m) := by
    have heq : SetValuedMap.graph Ψ_m =
        SetValuedMap.graph U ∩ (fun p : T × X ↦ (Φ p, g_m p.1)) ⁻¹' Set.diagonal Y := by
      ext ⟨t, x⟩
      simp [Ψ_m, SetValuedMap.mem_graph_iff]
    rw [heq]
    exact hU.inter ((hΦ.prodMk (hg.measurable_mk.comp measurable_fst)) measurableSet_diagonal)
  have hΨ_ne : ∀ᵐ t ∂μ, (Ψ_m t).Nonempty := by
    filter_upwards [hmem, hg.ae_eq_mk] with t ht hgt
    obtain ⟨x, hxU, hxg⟩ := hgt ▸ ht
    exact ⟨x, hxU, hxg⟩
  obtain ⟨f, hf_meas, hf_ae⟩ := exists_measurable_ae_mem_of_measurableSet_graph μ hΨ_graph hΨ_ne
  refine ⟨f, hf_meas, ?_⟩
  filter_upwards [hf_ae, hg.ae_eq_mk] with t ht hgt
  exact ⟨ht.1, ht.2.trans hgt.symm⟩

end MeasureTheory
end FilippovImplicitFunction
