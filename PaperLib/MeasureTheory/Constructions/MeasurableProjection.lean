module

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.Constructions.SuslinSpace

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Suslin Kernels, Universal Measurability, Measurable Projection, and Graph–Effros Equivalence

This module develops Suslin schemes and Suslin kernels (`MeasureTheory.suslinKernel`),
product-Suslin sets over Baire space (`MeasureTheory.IsProdSuslinSet`), Lusin's universal
measurability theorem (finite-measure inner measurable approximation of Suslin kernels, extension
across countable measure sums and $s$-finite measures, and universal measurability of analytic and
coanalytic subsets of Hausdorff spaces), the Measurable Projection Theorem into Suslin Borel
spaces, `[Nontrivial]` positive and negative product-Suslin witnesses, and the Castaing–Valadier
Graph–Effros equivalence for closed-valued correspondences.

## Main declarations

- `MeasureTheory.suslinKernel`, `MeasureTheory.IsProdSuslinSet`: Suslin kernels of finite-sequence
  schemes $F : \mathbb{N}^{<\omega} \to \mathcal{P}(T)$ and product-Suslin subsets of
  $T \times \mathbb{N}^{\mathbb{N}}$.
- `MeasureTheory.exists_measurableSet_subset_suslinKernel_of_lt`,
  `MeasureTheory.nullMeasurableSet_suslinKernel`,
  `MeasureTheory.IsCoanalyticSet.nullMeasurableSet`: Lusin's inner approximation and universal
  measurability of Suslin kernels, analytic sets, and coanalytic sets under $s$-finite measures.
- `MeasurableSet.isProdSuslinSet`, `MeasurableSet.nullMeasurableSet_fst_image`,
  `MeasurableSet.nullMeasurableSet_snd_image`: product-Suslin sets and the Measurable Projection
  Theorem into Suslin Borel spaces over $s$-finite measure spaces.
- `MeasureTheory.isProdSuslinSet_Iic_prod_univ`,
  `MeasureTheory.not_isProdSuslinSet_Icc_generateFrom_singleton_zero`,
  `MeasureTheory.exists_not_isProdSuslinSet_real`: `[Nontrivial]` positive and negative witnesses
  for product-Suslin sets.
- `MeasureTheory.isMeasurableSetValuedMap_of_measurableSet_graph`,
  `MeasureTheory.IsEffrosMeasurable.measurableSet_graph`,
  `MeasureTheory.measurableSet_graph_tfae`: Castaing–Valadier Graph–Effros equivalence.

## References

* Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero
  integrals*, arXiv:2411.13486 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter Topology TopologicalSpace Cardinal
open scoped ENNReal

section SuslinKernelDefs
namespace MeasureTheory

/-- Given a Suslin scheme $F : \mathbb{N}^{<\omega} \to \mathcal{P}(T)$ indexed by finite lists of
natural numbers, its *Suslin kernel* $\mathcal{A}(F)$ is the set of $t \in T$ for which there
exists $\alpha \in \mathbb{N}^{\mathbb{N}}$ with $t \in F(\alpha(0), \dots, \alpha(n - 1))$ for
every $n \in \mathbb{N}$. -/
def suslinKernel {T : Type*} (F : List ℕ → Set T) : Set T :=
  {t : T | ∃ α : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ α i)}

/-- Definitional unfolding of `MeasureTheory.suslinKernel`. -/
lemma suslinKernel_def {T : Type*} (F : List ℕ → Set T) :
    suslinKernel F = {t : T | ∃ α : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ α i)} := rfl

/-- Membership characterization for `MeasureTheory.suslinKernel`. -/
@[simp, grind =]
lemma mem_suslinKernel_iff {T : Type*} {F : List ℕ → Set T} {t : T} :
    t ∈ suslinKernel F ↔ ∃ α : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ α i) := Iff.rfl

/-- Pointwise inclusion of Suslin schemes induces inclusion of their Suslin kernels. -/
lemma suslinKernel_mono {T : Type*} {F₁ F₂ : List ℕ → Set T} (h : ∀ u, F₁ u ⊆ F₂ u) :
    suslinKernel F₁ ⊆ suslinKernel F₂ := fun _ ⟨α, hα⟩ ↦ ⟨α, fun n ↦ h _ (hα n)⟩

/-- Let $(T, \Sigma_T)$ be a measurable space. A subset
$H \subseteq T \times \mathbb{N}^{\mathbb{N}}$
is a *product-Suslin set* if there exists a family $F : (\mathbb{N} \times \mathbb{N})^{<\omega} \to
\Sigma_T$ of measurable subsets of $T$ such that $(t, \alpha) \in H$ if and only if there exists
$\beta \in \mathbb{N}^{\mathbb{N}}$ with
$t \in F((\alpha(0), \beta(0)), \dots, (\alpha(n - 1), \beta(n - 1)))$ for all
$n \in \mathbb{N}$. -/
def IsProdSuslinSet {T : Type*} [MeasurableSpace T] (H : Set (T × (ℕ → ℕ))) : Prop :=
  ∃ F : List (ℕ × ℕ) → Set T, (∀ w, MeasurableSet (F w)) ∧
    ∀ (t : T) (α : ℕ → ℕ), (t, α) ∈ H ↔
      ∃ β : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ (α i, β i))

/-- Definitional unfolding of `MeasureTheory.IsProdSuslinSet`. -/
lemma isProdSuslinSet_def {T : Type*} [MeasurableSpace T] (H : Set (T × (ℕ → ℕ))) :
    IsProdSuslinSet H = (∃ F : List (ℕ × ℕ) → Set T, (∀ w, MeasurableSet (F w)) ∧
      ∀ (t : T) (α : ℕ → ℕ), (t, α) ∈ H ↔
        ∃ β : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ (α i, β i))) := rfl

/-- Equivalence characterization of `MeasureTheory.IsProdSuslinSet`. -/
@[simp, grind =]
lemma isProdSuslinSet_iff {T : Type*} [MeasurableSpace T] {H : Set (T × (ℕ → ℕ))} :
    IsProdSuslinSet H ↔ ∃ F : List (ℕ × ℕ) → Set T, (∀ w, MeasurableSet (F w)) ∧
      ∀ (t : T) (α : ℕ → ℕ), (t, α) ∈ H ↔
        ∃ β : ℕ → ℕ, ∀ n : ℕ, t ∈ F (List.ofFn fun i : Fin n ↦ (α i, β i)) := Iff.rfl

/-- Uncurried pair characterization of `MeasureTheory.IsProdSuslinSet`. -/
lemma isProdSuslinSet_iff_prod {T : Type*} [MeasurableSpace T] {H : Set (T × (ℕ → ℕ))} :
    IsProdSuslinSet H ↔
      ∃ F : List (ℕ × ℕ) → Set T, (∀ w, MeasurableSet (F w)) ∧
        ∀ p : T × (ℕ → ℕ), p ∈ H ↔
          ∃ β : ℕ → ℕ, ∀ n : ℕ, p.1 ∈ F (List.ofFn fun i : Fin n ↦ (p.2 i, β i)) := by
  rw [isProdSuslinSet_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ⟨t, α⟩ ↦ h t α, fun h t α ↦ h (t, α)⟩

end MeasureTheory
end SuslinKernelDefs

section LusinUniversalMeasurability
namespace MeasureTheory

private def monotoneSuslinScheme {T : Type*} (F : List ℕ → Set T) (u : List ℕ) : Set T :=
  ⋂ k : Fin (u.length + 1), F (u.take k)

private lemma measurableSet_monotoneSuslinScheme {T : Type*} [MeasurableSpace T]
    {F : List ℕ → Set T} (hF : ∀ u, MeasurableSet (F u)) (u : List ℕ) :
    MeasurableSet (monotoneSuslinScheme F u) :=
  MeasurableSet.iInter fun k ↦ hF (u.take k)

private lemma take_ofFn_eq {α : Type*} {n k : ℕ} (f : ℕ → α) (hkn : k ≤ n) :
    (List.ofFn fun i : Fin n ↦ f i).take k = List.ofFn fun i : Fin k ↦ f i :=
  List.ext_getElem (by simp [Nat.min_eq_left hkn]) fun _ _ _ ↦ by simp

private lemma monotoneSuslinScheme_ofFn_anti {T : Type*} (F : List ℕ → Set T)
    {r s : ℕ} (hrs : r ≤ s) (f : ℕ → ℕ) :
    monotoneSuslinScheme F (List.ofFn fun i : Fin s ↦ f i) ⊆
      monotoneSuslinScheme F (List.ofFn fun i : Fin r ↦ f i) := by
  intro t ht
  rw [monotoneSuslinScheme, mem_iInter] at ht ⊢
  intro ⟨k, hk⟩
  simp only [List.length_ofFn] at hk
  have hkr : k ≤ r := Nat.lt_succ_iff.mp hk
  have hks : k ≤ s := hkr.trans hrs
  have h1 : (List.ofFn fun i : Fin r ↦ f i).take k = List.ofFn fun i : Fin k ↦ f i :=
    take_ofFn_eq f hkr
  have h2 : (List.ofFn fun i : Fin s ↦ f i).take k = List.ofFn fun i : Fin k ↦ f i :=
    take_ofFn_eq f hks
  have hlt : k < (List.ofFn fun i : Fin s ↦ f i).length + 1 := by
    simp only [List.length_ofFn]
    exact Nat.lt_succ_of_le hks
  have hmem := ht ⟨k, hlt⟩
  rwa [h2, ← h1] at hmem

private lemma suslinKernel_monotoneSuslinScheme {T : Type*} (F : List ℕ → Set T) :
    suslinKernel (monotoneSuslinScheme F) = suslinKernel F := by
  ext t
  simp only [mem_suslinKernel_iff, monotoneSuslinScheme, mem_iInter]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun n ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, fun n ⟨k, hk⟩ ↦ ?_⟩⟩
  · have hlt : n < (List.ofFn fun i : Fin n ↦ α i).length + 1 := by simp
    simpa [take_ofFn_eq α le_rfl] using hα n ⟨n, hlt⟩
  · simp only [List.length_ofFn] at hk
    rw [take_ofFn_eq α (Nat.lt_succ_iff.mp hk)]
    exact hα k

/-- **Lusin's finite-measure inner approximation of Suslin kernels**: let $\mu$ be a finite measure
on a measurable space $(T, \Sigma_T)$ and let $F : \mathbb{N}^{<\omega} \to \Sigma_T$ be a Suslin
scheme of measurable subsets. For every $c < \mu^*(\mathcal{A}(F))$, there exists a measurable
subset $K \in \Sigma_T$ with $K \subseteq \mathcal{A}(F)$ and $c \le \mu(K)$. -/
theorem exists_measurableSet_subset_suslinKernel_of_lt {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] {F : List ℕ → Set T} (hF : ∀ u, MeasurableSet (F u))
    {c : ℝ≥0∞} (hc : c < μ (suslinKernel F)) :
    ∃ K : Set T, MeasurableSet K ∧ K ⊆ suslinKernel F ∧ c ≤ μ K := by
  set F' := monotoneSuslinScheme F
  have hF'_meas : ∀ u, MeasurableSet (F' u) := measurableSet_monotoneSuslinScheme hF
  have hker_eq : suslinKernel F' = suslinKernel F := suslinKernel_monotoneSuslinScheme F
  rw [← hker_eq] at hc ⊢
  let stageKer : Set (ℕ → ℕ) → Set T :=
    fun S ↦ {t : T | ∃ α ∈ S, ∀ n : ℕ, t ∈ F' (List.ofFn fun i : Fin n ↦ α i)}
  have hstep : ∀ (r : ℕ) (S : Set (ℕ → ℕ)), c < μ (stageKer S) →
      ∃ m : ℕ, c < μ (stageKer (S ∩ {α | α r ≤ m})) := by
    intro r S hS
    have hmono : Monotone fun m : ℕ ↦ stageKer (S ∩ {α | α r ≤ m}) := by
      intro m₁ m₂ hm t ⟨α, ⟨hαS, hαm⟩, hαF⟩
      exact ⟨α, ⟨hαS, hαm.trans hm⟩, hαF⟩
    have hunion : (⋃ m : ℕ, stageKer (S ∩ {α | α r ≤ m})) = stageKer S := by
      ext t
      simp only [stageKer, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun ⟨_, α, ⟨hαS, _⟩, hαF⟩ ↦ ⟨α, hαS, hαF⟩,
        fun ⟨α, hαS, hαF⟩ ↦ ⟨α r, α, ⟨hαS, le_rfl⟩, hαF⟩⟩
    rw [← hunion, hmono.measure_iUnion, lt_iSup_iff] at hS
    exact hS
  classical
  let nextBound : ℕ → Set (ℕ → ℕ) → ℕ := fun r S ↦
    if h : c < μ (stageKer S) then (hstep r S h).choose else 0
  let S : ℕ → Set (ℕ → ℕ) :=
    fun r ↦ Nat.rec Set.univ (fun k Sk ↦ Sk ∩ {α | α k ≤ nextBound k Sk}) r
  let M : ℕ → ℕ := fun r ↦ nextBound r (S r)
  have hS_succ : ∀ r, S (r + 1) = S r ∩ {α | α r ≤ M r} := fun _ ↦ rfl
  have hS_eq : ∀ r, S r = {α : ℕ → ℕ | ∀ i < r, α i ≤ M i} := by
    intro r
    induction r with
    | zero => simp [S]
    | succ r ih =>
      ext α
      simp only [hS_succ, ih, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h1 i) (· ▸ h2),
        fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h r (Nat.lt_succ_self r)⟩⟩
  have hS_lt : ∀ r, c < μ (stageKer (S r)) := by
    intro r
    induction r with
    | zero => simpa [S, stageKer, suslinKernel] using hc
    | succ r ih =>
      rw [hS_succ]
      have hd : nextBound r (S r) = (hstep r (S r) ih).choose :=
        dite_eq_left_of_eq_true (eq_true ih)
      simpa [M, hd] using (hstep r (S r) ih).choose_spec
  let C : ℕ → Set T :=
    fun r ↦ ⋃ w : (i : Fin r) → Set.Iic (M i), F' (List.ofFn fun i : Fin r ↦ (w i : ℕ))
  have hC_meas : ∀ r, MeasurableSet (C r) := fun r ↦
    MeasurableSet.iUnion fun w ↦ hF'_meas _
  have hC_ge : ∀ r, c ≤ μ (C r) := fun r ↦ by
    refine (hS_lt r).le.trans (measure_mono ?_)
    rintro t ⟨α, hαS, hαF⟩
    rw [hS_eq] at hαS
    exact mem_iUnion.mpr ⟨fun i ↦ ⟨α i, hαS i i.isLt⟩, hαF r⟩
  have hC_anti : Antitone C := by
    refine antitone_nat_of_succ_le fun r t ht ↦ ?_
    rcases mem_iUnion.mp ht with ⟨w, hw⟩
    let w' : (i : Fin r) → Set.Iic (M i) := fun i ↦ w i.castSucc
    let extFun : ℕ → ℕ := fun j ↦ if h : j < r + 1 then (w ⟨j, h⟩ : ℕ) else 0
    have heq₁ : (List.ofFn fun i : Fin (r + 1) ↦ (w i : ℕ)) =
        List.ofFn fun i : Fin (r + 1) ↦ extFun i :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [extFun]
    have heq₂ : (List.ofFn fun i : Fin r ↦ (w' i : ℕ)) =
        List.ofFn fun i : Fin r ↦ extFun i :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [w', extFun]
    rw [heq₁] at hw
    refine mem_iUnion.mpr ⟨w', ?_⟩
    rw [heq₂]
    exact monotoneSuslinScheme_ofFn_anti F (Nat.le_succ r) extFun hw
  refine ⟨⋂ r : ℕ, C r, MeasurableSet.iInter hC_meas, ?_, ?_⟩
  · intro t ht
    let Z := ∀ i : ℕ, Set.Iic (M i)
    let D : ℕ → Set Z :=
      fun r ↦ {z : Z | t ∈ F' (List.ofFn fun i : Fin r ↦ (z i : ℕ))}
    have hD_anti : ∀ r, D (r + 1) ⊆ D r := fun r z hz ↦
      monotoneSuslinScheme_ofFn_anti F (Nat.le_succ r) (fun j ↦ (z j : ℕ)) hz
    have hD_ne : ∀ r, (D r).Nonempty := fun r ↦ by
      rcases mem_iUnion.mp (mem_iInter.mp ht r) with ⟨w, hw⟩
      let z : Z := fun j ↦ if h : j < r then w ⟨j, h⟩ else ⟨0, Nat.zero_le _⟩
      refine ⟨z, ?_⟩
      have heq : (List.ofFn fun i : Fin r ↦ (z i : ℕ)) =
          List.ofFn fun i : Fin r ↦ (w i : ℕ) := by
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        simp [z]
      simpa [D, heq] using hw
    have hD_closed : ∀ r, IsClosed (D r) := fun r ↦ by
      have hcont : Continuous (fun z : Z ↦ fun i : Fin r ↦ (z i : ℕ)) :=
        continuous_pi fun i : Fin r ↦ continuous_subtypeVal.comp (continuous_apply (i : ℕ))
      exact (isClosed_discrete {v : Fin r → ℕ | t ∈ F' (List.ofFn v)}).preimage hcont
    obtain ⟨z, hz⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hD_anti hD_ne
        (hD_closed 0).isCompact hD_closed
    exact ⟨fun i ↦ (z i : ℕ), fun n ↦ mem_iInter.mp hz n⟩
  · rw [hC_anti.measure_iInter (fun r ↦ (hC_meas r).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    exact le_iInf hC_ge

/-- Over any finite measure $\mu$ on $(T, \Sigma_T)$, the Suslin kernel of any measurable Suslin
scheme $F : \mathbb{N}^{<\omega} \to \Sigma_T$ is $\mu$-null measurable. -/
theorem nullMeasurableSet_suslinKernel_of_isFiniteMeasure {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsFiniteMeasure μ] {F : List ℕ → Set T} (hF : ∀ u, MeasurableSet (F u)) :
    NullMeasurableSet (suslinKernel F) μ := by
  by_cases hzero : μ (suslinKernel F) = 0
  · exact NullMeasurableSet.of_null hzero
  · have hc_lt : ∀ k : ℕ,
        μ (suslinKernel F) - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ < μ (suslinKernel F) := fun k ↦
      ENNReal.sub_lt_self (measure_ne_top μ _) hzero (by simp)
    choose K hK_meas hK_sub hK_ge using
      fun k : ℕ ↦ exists_measurableSet_subset_suslinKernel_of_lt μ hF (hc_lt k)
    have hU_meas : MeasurableSet (⋃ k : ℕ, K k) := MeasurableSet.iUnion hK_meas
    have hle : μ (suslinKernel F) ≤ μ (⋃ k : ℕ, K k) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      have htend : Tendsto (fun k : ℕ ↦ μ (suslinKernel F) - ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop
          (𝓝 (μ (suslinKernel F))) := by
        simpa using ENNReal.Tendsto.sub tendsto_const_nhds hinv (Or.inl (measure_ne_top μ _))
      exact le_of_tendsto' htend fun k ↦ (hK_ge k).trans (measure_mono (subset_iUnion K k))
    exact hU_meas.nullMeasurableSet.congr
      (ae_eq_of_subset_of_measure_ge (iUnion_subset hK_sub) hle hU_meas.nullMeasurableSet
        (measure_ne_top μ _))

/-- If $(\nu_i)_{i \in \iota}$ is a countable family of measures on $(T, \Sigma_T)$ and $S$ is
$\nu_i$-null measurable for every $i \in \iota$, then $S$ is $(\sum_i \nu_i)$-null measurable. -/
theorem NullMeasurableSet.measure_sum {T ι : Type*} [MeasurableSpace T] [Countable ι]
    {ν : ι → Measure T} {S : Set T} (hS : ∀ i, NullMeasurableSet S (ν i)) :
    NullMeasurableSet S (Measure.sum ν) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Measure.sum_of_isEmpty, NullMeasurableSet.of_null]
  · choose A hAS hA_meas hA_ae using fun i ↦ (hS i).exists_measurable_subset_ae_eq
    choose B hSB hB_meas hB_ae using fun i ↦ (hS i).exists_measurable_superset_ae_eq
    have hA₀_meas : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA_meas
    have hA₀_sub : (⋃ i, A i) ⊆ S := iUnion_subset hAS
    have hS_sub : S ⊆ ⋂ i, B i := subset_iInter hSB
    have h_each_zero : ∀ i, ν i ((⋂ j, B j) \ (⋃ j, A j)) = 0 := fun i ↦ by
      have hsub : (⋂ j, B j) \ (⋃ j, A j) ⊆ B i \ A i :=
        sdiff_subset_sdiff (iInter_subset B i) (subset_iUnion A i)
      have hBA_null : ν i (B i \ A i) = 0 := (ae_eq_set.mp ((hB_ae i).trans (hA_ae i).symm)).1
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hBA_null)
    have hdiff_null : (Measure.sum ν) ((⋂ j, B j) \ (⋃ j, A j)) = 0 := by
      rw [Measure.sum_apply _ ((MeasurableSet.iInter hB_meas).diff hA₀_meas)]
      simp [h_each_zero]
    have hSA_null : (Measure.sum ν) (S \ (⋃ i, A i)) = 0 :=
      nonpos_iff_eq_zero.mp
        ((measure_mono (sdiff_subset_sdiff hS_sub Subset.rfl)).trans_eq hdiff_null)
    have hS_eq : S = (⋃ i, A i) ∪ (S \ (⋃ i, A i)) :=
      (union_sdiff_self.trans (union_eq_self_of_subset_left hA₀_sub)).symm
    rw [hS_eq]
    exact hA₀_meas.nullMeasurableSet.union_null hSA_null

/-- **Lusin's universal measurability theorem for Suslin kernels**: over every $s$-finite measure
$\mu$ on $(T, \Sigma_T)$, the Suslin kernel $\mathcal{A}(F)$ of any measurable Suslin scheme
$F : \mathbb{N}^{<\omega} \to \Sigma_T$ is $\mu$-null measurable. -/
theorem nullMeasurableSet_suslinKernel {T : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    {F : List ℕ → Set T} (hF : ∀ u, MeasurableSet (F u)) :
    NullMeasurableSet (suslinKernel F) μ := by
  rw [← sum_sfiniteSeq μ]
  exact NullMeasurableSet.measure_sum fun n ↦
    nullMeasurableSet_suslinKernel_of_isFiniteMeasure (sfiniteSeq μ n) hF

/-- Over a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, the Suslin kernel of any
measurable Suslin scheme $F : \mathbb{N}^{<\omega} \to \Sigma_T$ is $\Sigma_T$-measurable. -/
theorem measurableSet_suslinKernel {T : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    [μ.IsComplete] {F : List ℕ → Set T} (hF : ∀ u, MeasurableSet (F u)) :
    MeasurableSet (suslinKernel F) :=
  (nullMeasurableSet_suslinKernel μ hF).measurable_of_complete

/-- Every analytic subset $A$ of a Hausdorff topological space $T$ equals the Suslin kernel
$\mathcal{A}(F)$ of a Suslin scheme $F : \mathbb{N}^{<\omega} \to \mathcal{P}(T)$ of closed subsets
of $T$. -/
theorem AnalyticSet.exists_isClosed_suslinKernel_eq {T : Type*} [TopologicalSpace T] [T2Space T]
    {A : Set T} (hA : AnalyticSet A) :
    ∃ F : List ℕ → Set T, (∀ u, IsClosed (F u)) ∧ A = suslinKernel F := by
  obtain ⟨P, tP, hPol, g, hg_cont, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  let _ : TopologicalSpace P := tP
  rcases isEmpty_or_nonempty P with _ | _
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, ?_⟩
    simp [range_eq_empty g, suslinKernel]
  · obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    let f : (ℕ → ℕ) → T := g ∘ h
    have hf_cont : Continuous f := hg_cont.comp hh_cont
    rw [(hh_surj.range_comp g).symm]
    refine ⟨fun u ↦ closure (f '' PiNat.wordCylinder u), fun _ ↦ isClosed_closure,
      Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨α, rfl⟩
      exact ⟨α, fun n ↦
        subset_closure ⟨α, PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp, rfl⟩⟩
    · intro t ⟨α, hα⟩
      by_contra hne
      obtain ⟨U, V, hU_open, hV_open, hfU, htV, hUV⟩ :=
        t2_separation (fun heq : f α = t ↦ hne ⟨α, heq⟩)
      obtain ⟨N, hcyl_sub⟩ :=
        PiNat.exists_prefix_wordCylinder_subset_of_isOpen (hU_open.preimage hf_cont) hfU
      have ht_cl : t ∈ closure U := closure_mono (image_subset_iff.mpr hcyl_sub) (hα N)
      exact (mem_closure_iff.mp ht_cl V hV_open htV).ne_empty
        (disjoint_iff_inter_eq_empty.mp hUV.symm)

/-- Over a complete $s$-finite measure $\mu$ on a Hausdorff space $T$ with measurable open sets,
every analytic subset $A \subseteq T$ is measurable. -/
theorem AnalyticSet.measurableSet_of_isComplete {T : Type*} [TopologicalSpace T] [T2Space T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {A : Set T} (hA : AnalyticSet A)
    (μ : Measure T) [SFinite μ] [μ.IsComplete] : MeasurableSet A :=
  (hA.nullMeasurableSet μ).measurable_of_complete

/-- Over any $s$-finite measure $\mu$ on a Hausdorff space $T$ with measurable open sets, every
coanalytic subset $B \subseteq T$ is $\mu$-null measurable. -/
theorem IsCoanalyticSet.nullMeasurableSet {T : Type*} [TopologicalSpace T] [T2Space T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {B : Set T} (hB : IsCoanalyticSet B)
    (μ : Measure T) [SFinite μ] : NullMeasurableSet B μ :=
  NullMeasurableSet.of_compl (hB.analyticSet_compl.nullMeasurableSet μ)

/-- Over a complete $s$-finite measure $\mu$ on a Hausdorff space $T$ with measurable open sets,
every coanalytic subset $B \subseteq T$ is measurable. -/
theorem IsCoanalyticSet.measurableSet_of_isComplete {T : Type*} [TopologicalSpace T] [T2Space T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {B : Set T} (hB : IsCoanalyticSet B)
    (μ : Measure T) [SFinite μ] [μ.IsComplete] : MeasurableSet B :=
  (hB.nullMeasurableSet μ).measurable_of_complete

end MeasureTheory
end LusinUniversalMeasurability

section MeasurableProjection
namespace MeasureTheory

/-- Every measurable rectangle $A \times C \subseteq T \times \mathbb{N}^{\mathbb{N}}$ with
$A \in \Sigma_T$ and $C \subseteq \mathbb{N}^{\mathbb{N}}$ closed is a product-Suslin set. -/
theorem IsProdSuslinSet.prod {T : Type*} [MeasurableSpace T] {A : Set T} (hA : MeasurableSet A)
    {C : Set (ℕ → ℕ)} (hC : IsClosed C) :
    IsProdSuslinSet (A ×ˢ C) := by
  classical
  let F : List (ℕ × ℕ) → Set T := fun w ↦
    if ∃ γ ∈ C, List.ofFn (fun i : Fin w.length ↦ γ i) = w.map Prod.fst then A else ∅
  have hF_meas : ∀ w, MeasurableSet (F w) := fun w ↦ by
    dsimp only [F]; split_ifs; exacts [hA, MeasurableSet.empty]
  refine ⟨F, hF_meas, fun t α ↦ ?_⟩
  constructor
  · rintro ⟨htA, hαC⟩
    refine ⟨fun _ ↦ 0, fun n ↦ ?_⟩
    have hex : ∃ γ ∈ C,
        List.ofFn (fun i : Fin (List.ofFn fun i : Fin n ↦ (α i, 0)).length ↦ γ i) =
          (List.ofFn fun i : Fin n ↦ (α i, 0)).map Prod.fst := by
      refine ⟨α, hαC, ?_⟩
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      simp
    dsimp only [F]
    split_ifs
    exact htA
  · rintro ⟨β, hβ⟩
    have h0 := hβ 0
    have htA : t ∈ A := by
      dsimp only [F] at h0; split_ifs at h0; exacts [h0, False.elim h0]
    have hex_n : ∀ n : ℕ, ∃ γ ∈ C, ∀ i < n, γ i = α i := fun n ↦ by
      have hn := hβ n
      dsimp only [F] at hn
      split_ifs at hn with h
      · obtain ⟨γ, hγC, hγ_eq⟩ := h
        refine ⟨γ, hγC, fun i hi ↦ ?_⟩
        have hget := congrArg (fun l ↦ l[i]?) hγ_eq
        simpa [hi] using hget
      · exact False.elim hn
    choose γ hγC hγ_eq using hex_n
    have htend : Tendsto γ atTop (𝓝 α) := by
      rw [tendsto_pi_nhds]
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (hγ_eq n i hn).symm
    exact ⟨htA, hC.mem_of_tendsto htend (Eventually.of_forall hγC)⟩

/-- The empty subset of $T \times \mathbb{N}^{\mathbb{N}}$ is a product-Suslin set. -/
theorem IsProdSuslinSet.empty {T : Type*} [MeasurableSpace T] :
    IsProdSuslinSet (∅ : Set (T × (ℕ → ℕ))) := by
  simpa using IsProdSuslinSet.prod MeasurableSet.empty (isClosed_univ (X := ℕ → ℕ))

/-- The full space $T \times \mathbb{N}^{\mathbb{N}}$ is a product-Suslin set. -/
theorem IsProdSuslinSet.univ {T : Type*} [MeasurableSpace T] :
    IsProdSuslinSet (Set.univ : Set (T × (ℕ → ℕ))) := by
  simpa using IsProdSuslinSet.prod (MeasurableSet.univ (α := T)) (isClosed_univ (X := ℕ → ℕ))

/-- A countable union of product-Suslin subsets of $T \times \mathbb{N}^{\mathbb{N}}$ is a
product-Suslin set. -/
theorem IsProdSuslinSet.iUnion {T ι : Type*} [MeasurableSpace T] [Countable ι]
    {H : ι → Set (T × (ℕ → ℕ))} (hH : ∀ i, IsProdSuslinSet (H i)) :
    IsProdSuslinSet (⋃ i, H i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using IsProdSuslinSet.empty
  · obtain ⟨e, he_surj⟩ := exists_surjective_nat ι
    rw [(he_surj.iUnion_comp H).symm]
    choose F hF_meas hF_spec using fun k : ℕ ↦ hH (e k)
    let F_union : List (ℕ × ℕ) → Set T := fun w ↦
      match w with
      | [] => Set.univ
      | head :: tail =>
        F head.2 (List.ofFn fun j : Fin tail.length ↦
          ((w[j.val]?.getD (0, 0)).1, (tail[j.val]?.getD (0, 0)).2))
    have hFu_meas : ∀ w, MeasurableSet (F_union w) := fun w ↦ by
      cases w with
      | nil => exact MeasurableSet.univ
      | cons head tail => exact hF_meas head.2 _
    have hshift : ∀ (α β' : ℕ → ℕ) (m : ℕ),
        F_union (List.ofFn fun i : Fin (m + 1) ↦ (α i, β' i)) =
          F (β' 0) (List.ofFn fun i : Fin m ↦ (α i, β' (i + 1))) := by
      intro α β' m
      have hcons : (List.ofFn fun i : Fin (m + 1) ↦ (α i, β' i)) =
          (α 0, β' 0) :: List.ofFn fun i : Fin m ↦ (α (i + 1), β' (i + 1)) :=
        List.ofFn_succ
      rw [hcons]
      dsimp only [F_union]
      congr 1
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      simp only [List.length_ofFn] at hj₂
      have hj_succ : j < m + 1 := Nat.lt_succ_of_lt hj₂
      simp only [List.getElem_ofFn]
      have hget_w : (((α 0, β' 0) :: List.ofFn fun i : Fin m ↦ (α (i + 1), β' (i + 1)))[j]?) =
          some (α j, β' j) := by rw [← hcons, List.getElem?_ofFn]; simp [hj_succ]
      have hget_t : ((List.ofFn fun i : Fin m ↦ (α (i + 1), β' (i + 1)))[j]?) =
          some (α (j + 1), β' (j + 1)) := by rw [List.getElem?_ofFn]; simp [hj₂]
      rw [hget_w, hget_t]; rfl
    refine ⟨F_union, hFu_meas, fun t α ↦ ?_⟩
    simp only [mem_iUnion, hF_spec]
    constructor
    · rintro ⟨k, β, hβ⟩
      let β' : ℕ → ℕ := fun n ↦ match n with | 0 => k | m + 1 => β m
      refine ⟨β', fun n ↦ ?_⟩
      cases n with
      | zero => simp [F_union]
      | succ m => rw [hshift α β' m]; exact hβ m
    · rintro ⟨β', hβ'⟩
      exact ⟨β' 0, fun m ↦ β' (m + 1), fun m ↦ hshift α β' m ▸ hβ' (m + 1)⟩

/-- A countable intersection of product-Suslin subsets of $T \times \mathbb{N}^{\mathbb{N}}$ is a
product-Suslin set. -/
theorem IsProdSuslinSet.iInter {T ι : Type*} [MeasurableSpace T] [Countable ι]
    {H : ι → Set (T × (ℕ → ℕ))} (hH : ∀ i, IsProdSuslinSet (H i)) :
    IsProdSuslinSet (⋂ i, H i) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using IsProdSuslinSet.univ
  · obtain ⟨e, he_surj⟩ := exists_surjective_nat ι
    rw [(he_surj.iInter_comp H).symm]
    choose F hF_meas hF_spec using fun k : ℕ ↦ hH (e k)
    let F_inter : List (ℕ × ℕ) → Set T := fun w ↦
      let kr := Nat.unpair w.length
      F kr.1 (List.ofFn fun i : Fin kr.2 ↦
        ((w[i.val]?.getD (0, 0)).1, (w[Nat.pair kr.1 i.val]?.getD (0, 0)).2))
    have hFi_meas : ∀ w, MeasurableSet (F_inter w) := fun w ↦ hF_meas _ _
    refine ⟨F_inter, hFi_meas, fun t α ↦ ?_⟩
    simp only [mem_iInter, hF_spec]
    constructor
    · intro hall
      choose β hβ using hall
      let β' : ℕ → ℕ := fun m ↦ β (Nat.unpair m).1 (Nat.unpair m).2
      refine ⟨β', fun n ↦ ?_⟩
      set w := List.ofFn fun j : Fin n ↦ (α j, β' j)
      have hw_len : w.length = n := List.length_ofFn
      set k := (Nat.unpair n).1
      set r := (Nat.unpair n).2
      have hkr : Nat.pair k r = n := Nat.pair_unpair n
      have hlist : (List.ofFn fun i : Fin r ↦
          ((w[i.val]?.getD (0, 0)).1, (w[Nat.pair k i.val]?.getD (0, 0)).2)) =
            List.ofFn fun i : Fin r ↦ (α i, β k i) := by
        refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        simp only [List.length_ofFn] at hj₁
        have hjn : j < n := hj₁.trans_le (hkr ▸ Nat.right_le_pair k r)
        have hpjn : Nat.pair k j < n := hkr ▸ Nat.pair_lt_pair_right k hj₁
        simp [w, hjn, hpjn, β', Nat.unpair_pair]
      dsimp only [F_inter]
      rw [hw_len]
      exact hlist.symm ▸ hβ k r
    · rintro ⟨β', hβ'⟩ k
      refine ⟨fun i ↦ β' (Nat.pair k i), fun r ↦ ?_⟩
      set n := Nat.pair k r
      have hn := hβ' n
      set w := List.ofFn fun j : Fin n ↦ (α j, β' j)
      have hunpair : Nat.unpair w.length = (k, r) := List.length_ofFn ▸ Nat.unpair_pair k r
      dsimp only [F_inter] at hn
      rw [hunpair] at hn
      convert hn using 2
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      simp only [List.length_ofFn] at hj₁
      have hjn : j < n := hj₁.trans_le (Nat.right_le_pair k r)
      have hpjn : Nat.pair k j < n := Nat.pair_lt_pair_right k hj₁
      simp [w, hjn, hpjn]

/-- Binary union of product-Suslin subsets of $T \times \mathbb{N}^{\mathbb{N}}$. -/
theorem IsProdSuslinSet.union {T : Type*} [MeasurableSpace T]
    {H₁ H₂ : Set (T × (ℕ → ℕ))} (h₁ : IsProdSuslinSet H₁) (h₂ : IsProdSuslinSet H₂) :
    IsProdSuslinSet (H₁ ∪ H₂) :=
  union_eq_iUnion ▸ IsProdSuslinSet.iUnion (Bool.forall_bool.mpr ⟨h₂, h₁⟩)

/-- Binary intersection of product-Suslin subsets of $T \times \mathbb{N}^{\mathbb{N}}$. -/
theorem IsProdSuslinSet.inter {T : Type*} [MeasurableSpace T]
    {H₁ H₂ : Set (T × (ℕ → ℕ))} (h₁ : IsProdSuslinSet H₁) (h₂ : IsProdSuslinSet H₂) :
    IsProdSuslinSet (H₁ ∩ H₂) :=
  inter_eq_iInter ▸ IsProdSuslinSet.iInter (Bool.forall_bool.mpr ⟨h₂, h₁⟩)

/-- Every product-measurable subset $G \in \Sigma_T \otimes \mathcal{B}(\mathbb{N}^{\mathbb{N}})$
is a product-Suslin set. -/
theorem _root_.MeasurableSet.isProdSuslinSet {T : Type*} [MeasurableSpace T]
    {G : Set (T × (ℕ → ℕ))} (hG : MeasurableSet G) :
    IsProdSuslinSet G := by
  let M : MeasurableSpace (T × (ℕ → ℕ)) :=
    { MeasurableSet' := fun H ↦ IsProdSuslinSet H ∧ IsProdSuslinSet Hᶜ
      measurableSet_empty := ⟨IsProdSuslinSet.empty, by simpa using IsProdSuslinSet.univ⟩
      measurableSet_compl := fun H hH ↦ ⟨hH.2, by simpa using hH.1⟩
      measurableSet_iUnion := fun H hH ↦
        ⟨IsProdSuslinSet.iUnion fun n ↦ (hH n).1, by
          rw [compl_iUnion]
          exact IsProdSuslinSet.iInter fun n ↦ (hH n).2⟩ }
  suffices hle : Prod.instMeasurableSpace ≤ M from (hle G hG).1
  refine sup_le ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩
    have h1 : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ℕ → ℕ)) := by ext ⟨t, α⟩; simp
    have h2 : (Prod.fst ⁻¹' A)ᶜ = Aᶜ ×ˢ (Set.univ : Set (ℕ → ℕ)) := by ext ⟨t, α⟩; simp
    exact ⟨h1 ▸ IsProdSuslinSet.prod hA isClosed_univ,
      h2 ▸ IsProdSuslinSet.prod hA.compl isClosed_univ⟩
  · have hborel : (MeasurableSpace.pi : MeasurableSpace (ℕ → ℕ)) =
        MeasurableSpace.generateFrom {C : Set (ℕ → ℕ) | IsClosed C} :=
      BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
    rw [hborel, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨C, hC_closed, rfl⟩
    have h1 : Prod.snd ⁻¹' C = (Set.univ : Set T) ×ˢ C := by ext ⟨t, α⟩; simp
    let _ : PseudoMetricSpace (ℕ → ℕ) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ℕ → ℕ)
    obtain ⟨K, hK_closed, -, hK_union, -⟩ := hC_closed.isOpen_compl.exists_iUnion_isClosed
    have h2 : (Prod.snd ⁻¹' C)ᶜ = ⋃ n : ℕ, (Set.univ : Set T) ×ˢ K n := by
      rw [← preimage_compl, ← hK_union]; ext ⟨t, α⟩; simp
    exact ⟨h1 ▸ IsProdSuslinSet.prod MeasurableSet.univ hC_closed,
      h2 ▸ IsProdSuslinSet.iUnion fun n ↦ IsProdSuslinSet.prod MeasurableSet.univ (hK_closed n)⟩

/-- The first-coordinate projection $\mathrm{proj}_T(H)$ of any product-Suslin set
$H \subseteq T \times \mathbb{N}^{\mathbb{N}}$ is the Suslin kernel of a measurable Suslin scheme
on $(T, \Sigma_T)$. -/
theorem IsProdSuslinSet.exists_suslinKernel_fst_image {T : Type*} [MeasurableSpace T]
    {H : Set (T × (ℕ → ℕ))} (hH : IsProdSuslinSet H) :
    ∃ F_ker : List ℕ → Set T, (∀ u, MeasurableSet (F_ker u)) ∧
      Prod.fst '' H = suslinKernel F_ker := by
  obtain ⟨F, hF_meas, hF_spec⟩ := hH
  refine ⟨fun u ↦ F (u.map Nat.unpair), fun u ↦ hF_meas _, ?_⟩
  ext t
  simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, hF_spec,
    mem_suslinKernel_iff, List.map_ofFn]
  constructor
  · rintro ⟨α, β, hαβ⟩
    refine ⟨fun i ↦ Nat.pair (α i) (β i), fun n ↦ ?_⟩
    simpa [Function.comp_def, Nat.unpair_pair] using hαβ n
  · rintro ⟨γ, hγ⟩
    refine ⟨fun i ↦ (Nat.unpair (γ i)).1, fun i ↦ (Nat.unpair (γ i)).2, fun n ↦ ?_⟩
    simpa [Function.comp_def] using hγ n

/-- Over any $s$-finite measure $\mu$ on $(T, \Sigma_T)$, the first-coordinate projection of any
product-Suslin set $H \subseteq T \times \mathbb{N}^{\mathbb{N}}$ is $\mu$-null measurable. -/
theorem IsProdSuslinSet.nullMeasurableSet_fst_image {T : Type*} [MeasurableSpace T]
    {H : Set (T × (ℕ → ℕ))} (hH : IsProdSuslinSet H) (μ : Measure T) [SFinite μ] :
    NullMeasurableSet (Prod.fst '' H) μ :=
  let ⟨_, hF_meas, heq⟩ := hH.exists_suslinKernel_fst_image
  heq ▸ nullMeasurableSet_suslinKernel μ hF_meas

/-- **Measurable Projection Theorem** (first projection): let $(T, \Sigma_T, \mu)$ be an
$s$-finite measure space and let $X$ be a Suslin space equipped with its Borel $\sigma$-field
$\mathcal{B}(X)$. For every $G \in \Sigma_T \otimes \mathcal{B}(X)$, the coordinate projection
$\mathrm{proj}_T(G) = \mathrm{Prod.fst}(G) \subseteq T$ is $\mu$-null measurable. -/
theorem _root_.MeasurableSet.nullMeasurableSet_fst_image {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set (T × X)} (hG : MeasurableSet G) (μ : Measure T) [SFinite μ] :
    NullMeasurableSet (Prod.fst '' G) μ := by
  rcases isEmpty_or_nonempty X with _ | _
  · have heq : Prod.fst '' G = ∅ := eq_empty_of_forall_notMem fun _ ⟨p, _, _⟩ ↦ isEmptyElim p.2
    rw [heq]
    exact nullMeasurableSet_empty
  · obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
    let G' : Set (T × (ℕ → ℕ)) := Prod.map id π ⁻¹' G
    have hG'_meas : MeasurableSet G' := (measurable_id.prodMap hπ_cont.measurable) hG
    have heq : Prod.fst '' G = Prod.fst '' G' := by
      ext t
      simp only [G', mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_preimage,
        Prod.map_apply, id_eq]
      exact ⟨fun ⟨x, hx⟩ ↦ let ⟨α, hα⟩ := hπ_surj x; ⟨α, hα.symm ▸ hx⟩,
        fun ⟨α, hα⟩ ↦ ⟨π α, hα⟩⟩
    rw [heq]
    exact hG'_meas.isProdSuslinSet.nullMeasurableSet_fst_image μ

/-- Under a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, for every Suslin Borel space $X$
and every $G \in \Sigma_T \otimes \mathcal{B}(X)$, the projection $\mathrm{Prod.fst}(G)$ belongs to
$\Sigma_T$. -/
theorem _root_.MeasurableSet.measurableSet_fst_image_of_isComplete {T X : Type*}
    [MeasurableSpace T] [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set (T × X)} (hG : MeasurableSet G) (μ : Measure T) [SFinite μ] [μ.IsComplete] :
    MeasurableSet (Prod.fst '' G) := (hG.nullMeasurableSet_fst_image μ).measurable_of_complete

/-- **Measurable Projection Theorem** (second projection): let $(T, \Sigma_T, \mu)$ be an
$s$-finite measure space and let $X$ be a Suslin space equipped with its Borel $\sigma$-field
$\mathcal{B}(X)$. For every $G \in \mathcal{B}(X) \otimes \Sigma_T$, the coordinate projection
$\mathrm{Prod.snd}(G) \subseteq T$ is $\mu$-null measurable. -/
theorem _root_.MeasurableSet.nullMeasurableSet_snd_image {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set (X × T)} (hG : MeasurableSet G) (μ : Measure T) [SFinite μ] :
    NullMeasurableSet (Prod.snd '' G) μ := by
  have heq : Prod.snd '' G = Prod.fst '' (Prod.swap ⁻¹' G) := by
    ext t
    simp only [mem_image, Prod.exists, exists_eq_right, mem_preimage, Prod.swap_prod_mk,
      exists_and_right]
  rw [heq]
  exact (measurable_swap hG).nullMeasurableSet_fst_image μ

/-- Under a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, for every Suslin Borel space $X$
and every $G \in \mathcal{B}(X) \otimes \Sigma_T$, the projection $\mathrm{Prod.snd}(G)$ belongs to
$\Sigma_T$. -/
theorem _root_.MeasurableSet.measurableSet_snd_image_of_isComplete {T X : Type*}
    [MeasurableSpace T] [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set (X × T)} (hG : MeasurableSet G) (μ : Measure T) [SFinite μ] [μ.IsComplete] :
    MeasurableSet (Prod.snd '' G) := (hG.nullMeasurableSet_snd_image μ).measurable_of_complete

end MeasureTheory
end MeasurableProjection

section ProdSuslinWitnesses
namespace MeasureTheory

/-- On the nontrivial Euclidean Borel space $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, the cylinder
$(-\infty, 0] \times \mathbb{N}^{\mathbb{N}}$ is a product-Suslin set. -/
theorem isProdSuslinSet_Iic_prod_univ :
    Nontrivial ℝ ∧ IsProdSuslinSet (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set (ℕ → ℕ))) :=
  ⟨inferInstance, IsProdSuslinSet.prod isClosed_Iic.measurableSet isClosed_univ⟩

/-- Equipped with the coarse $\sigma$-field $\Sigma_0 := \sigma(\{\{0\}\})$ on the nontrivial space
$\mathbb{R}$, the cylinder $[0, 1] \times \mathbb{N}^{\mathbb{N}}$ is not a product-Suslin set. -/
theorem not_isProdSuslinSet_Icc_generateFrom_singleton_zero :
    Nontrivial ℝ ∧
      ¬ @IsProdSuslinSet ℝ (MeasurableSpace.generateFrom {{(0 : ℝ)}})
          (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ℕ → ℕ))) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let M : MeasurableSpace ℝ :=
    { MeasurableSet' := fun S ↦ ((1 : ℝ) ∈ S ↔ (2 : ℝ) ∈ S)
      measurableSet_empty := by simp
      measurableSet_compl := fun S hS ↦ not_iff_not.mpr hS
      measurableSet_iUnion := fun S hS ↦ by simp [hS] }
  have hle : MeasurableSpace.generateFrom {{(0 : ℝ)}} ≤ M := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro S rfl
    change ((1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) ↔ (2 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ))
    norm_num
  obtain ⟨F, hF_meas, hF_spec⟩ :=
    (@isProdSuslinSet_iff ℝ (MeasurableSpace.generateFrom {{0}}) _).mp h
  have hmem1 : ((1 : ℝ), fun _ : ℕ ↦ 0) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ℕ → ℕ)) :=
    ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
  obtain ⟨β, hβ⟩ := (hF_spec 1 (fun _ ↦ 0)).mp hmem1
  have hβ2 : ∀ n : ℕ, (2 : ℝ) ∈ F (List.ofFn fun i : Fin n ↦ (0, β i)) := fun n ↦
    (hle _ (hF_meas _)).mp (hβ n)
  have hmem2 : ((2 : ℝ), fun _ : ℕ ↦ 0) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (ℕ → ℕ)) :=
    (hF_spec 2 (fun _ ↦ 0)).mpr ⟨β, hβ2⟩
  linarith [hmem2.1.2]

/-- Even on the Euclidean Borel space $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, there exists a
subset $H \subseteq \mathbb{R} \times \mathbb{N}^{\mathbb{N}}$ that is not a product-Suslin set. -/
theorem exists_not_isProdSuslinSet_real :
    ∃ H : Set (ℝ × (ℕ → ℕ)), ¬ IsProdSuslinSet H := by
  by_contra hall
  push Not at hall
  let d : ℕ → (ℕ → ℕ) := denseSeq (ℕ → ℕ)
  have hd : DenseRange d := denseRange_denseSeq (ℕ → ℕ)
  have hC_le : #C(ℕ → ℕ, ℝ) ≤ 𝔠 := by
    have hinj : Injective (fun f : C(ℕ → ℕ, ℝ) ↦ fun k : ℕ ↦ f (d k)) := fun f g hfg ↦
      DFunLike.ext'_iff.mpr (f.continuous.ext_on hd g.continuous (eqOn_range.mpr hfg))
    calc
      #C(ℕ → ℕ, ℝ) ≤ #(ℕ → ℝ) := Cardinal.mk_le_of_injective hinj
      _ = 𝔠 ^ ℵ₀ := by simp [Cardinal.mk_real]
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  have hBorel_le : #{S : Set ℝ // MeasurableSet S} ≤ 𝔠 := by
    classical
    have hparam : ∀ S : {S : Set ℝ // MeasurableSet S},
        ∃ o : Option C(ℕ → ℕ, ℝ), Option.elim o ∅ (fun f ↦ range f) = S.val := by
      intro ⟨S, hS⟩
      obtain ⟨P, tP, hPol, g, hg_cont, hrange⟩ :=
        analyticSet_iff_exists_polishSpace_range.mp hS.analyticSet
      let _ : TopologicalSpace P := tP
      rcases isEmpty_or_nonempty P with _ | _
      · exact ⟨none, by simp [← hrange, range_eq_empty g]⟩
      · obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
        refine ⟨some ⟨g ∘ h, hg_cont.comp hh_cont⟩, ?_⟩
        simpa using (hh_surj.range_comp g).trans hrange
    choose enc henc using hparam
    have henc_inj : Injective enc := fun S₁ S₂ h ↦
      Subtype.ext ((henc S₁).symm.trans (h ▸ henc S₂))
    calc
      #{S : Set ℝ // MeasurableSet S} ≤ #(Option C(ℕ → ℕ, ℝ)) :=
        Cardinal.mk_le_of_injective henc_inj
      _ = #C(ℕ → ℕ, ℝ) + 1 := by simp
      _ ≤ 𝔠 + 1 := by gcongr
      _ = 𝔠 := Cardinal.add_one_eq Cardinal.aleph0_le_continuum
  choose F hF_meas hF_spec using fun H : Set (ℝ × (ℕ → ℕ)) ↦ hall H
  let scheme : Set (ℝ × (ℕ → ℕ)) → (List (ℕ × ℕ) → {S : Set ℝ // MeasurableSet S}) :=
    fun H w ↦ ⟨F H w, hF_meas H w⟩
  have hscheme_inj : Injective scheme := by
    intro H₁ H₂ h12
    ext ⟨t, α⟩
    rw [hF_spec H₁ t α, hF_spec H₂ t α]
    refine exists_congr fun β ↦ forall_congr' fun n ↦ ?_
    have hw : F H₁ (List.ofFn fun i : Fin n ↦ (α i, β i)) =
        F H₂ (List.ofFn fun i : Fin n ↦ (α i, β i)) :=
      congrArg Subtype.val (congrFun h12 _)
    rw [hw]
  have hSet_le : #(Set (ℝ × (ℕ → ℕ))) ≤ 𝔠 := by
    have hList : #(List (ℕ × ℕ)) = ℵ₀ := Cardinal.mk_eq_aleph0 (List (ℕ × ℕ))
    calc
      #(Set (ℝ × (ℕ → ℕ))) ≤ #(List (ℕ × ℕ) → {S : Set ℝ // MeasurableSet S}) :=
        Cardinal.mk_le_of_injective hscheme_inj
      _ = #{S : Set ℝ // MeasurableSet S} ^ #(List (ℕ × ℕ)) := by simp
      _ ≤ 𝔠 ^ ℵ₀ := by
        rw [hList]
        exact Cardinal.power_le_power_right hBorel_le
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  have hprod_ge : 𝔠 ≤ #(ℝ × (ℕ → ℕ)) := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun x : ℝ ↦ (x, fun _ : ℕ ↦ 0))
      fun x y h ↦ congrArg Prod.fst h
  have hgt : 𝔠 < #(Set (ℝ × (ℕ → ℕ))) :=
    hprod_ge.trans_lt (by simpa using Cardinal.cantor #(ℝ × (ℕ → ℕ)))
  exact not_le_of_gt hgt hSet_le

end MeasureTheory
end ProdSuslinWitnesses

section GraphEffrosEquivalence
namespace MeasureTheory

/-- Let $(T, \Sigma_T, \mu)$ be an $s$-finite measure space and let $X$ be a Suslin Borel space. If
$\Phi : T \to \mathcal{P}(X)$ has $(\Sigma_T \otimes \mathcal{B}(X))$-measurable graph, then the
lower inverse $\Phi^{-1}(A)$ is $\mu$-null measurable for every Borel set $A \in \mathcal{B}(X)$. -/
theorem nullMeasurableSet_preimage_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure T) [SFinite μ] {Φ : T → Set X} (hG : MeasurableSet (SetValuedMap.graph Φ))
    {A : Set X} (hA : MeasurableSet A) :
    NullMeasurableSet (SetValuedMap.preimage Φ A) μ := by
  rw [SetValuedMap.preimage_eq_fst_image_graph_inter]
  exact (hG.inter (MeasurableSet.univ.prod hA)).nullMeasurableSet_fst_image μ

/-- Let $(T, \Sigma_T, \mu)$ be an $s$-finite measure space and let $X$ be a Suslin Borel space. If
$\Phi : T \to \mathcal{P}(X)$ has $(\Sigma_T \otimes \mathcal{B}(X))$-measurable graph, then its
effective domain $\mathrm{dom}(\Phi)$ is $\mu$-null measurable. -/
theorem nullMeasurableSet_dom_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure T) [SFinite μ] {Φ : T → Set X} (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    NullMeasurableSet (SetValuedMap.dom Φ) μ := by
  rw [SetValuedMap.dom_eq_fst_image_graph]
  exact hG.nullMeasurableSet_fst_image μ

/-- Over a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, any correspondence
$\Phi : T \to \mathcal{P}(X)$ into a Suslin Borel space $X$ with measurable graph is strongly
(Borel) measurable. -/
theorem isMeasurableSetValuedMap_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure T)
    [SFinite μ] [μ.IsComplete] {Φ : T → Set X} (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    IsMeasurableSetValuedMap Φ :=
  isMeasurableSetValuedMap_iff.mpr fun _ hA ↦
    (nullMeasurableSet_preimage_of_measurableSet_graph μ hG hA).measurable_of_complete

/-- Over a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, any correspondence
$\Phi : T \to \mathcal{P}(X)$ into a Suslin Borel space $X$ with measurable graph is Effros
measurable. -/
theorem isEffrosMeasurable_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure T)
    [SFinite μ] [μ.IsComplete] {Φ : T → Set X} (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    IsEffrosMeasurable Φ :=
  (isMeasurableSetValuedMap_of_measurableSet_graph μ hG).isEffrosMeasurable

/-- Over a complete $s$-finite measure $\mu$ on $(T, \Sigma_T)$, any correspondence
$\Phi : T \to \mathcal{P}(X)$ into a Suslin Borel space $X$ with measurable graph has measurable
effective domain $\mathrm{dom}(\Phi) \in \Sigma_T$. -/
theorem measurableSet_dom_of_measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure T)
    [SFinite μ] [μ.IsComplete] {Φ : T → Set X} (hG : MeasurableSet (SetValuedMap.graph Φ)) :
    MeasurableSet (SetValuedMap.dom Φ) :=
  (nullMeasurableSet_dom_of_measurableSet_graph μ hG).measurable_of_complete

/-- Let $(T, \Sigma_T)$ be a measurable space and let $X$ be a separable pseudometrizable Borel
space. Every Effros-measurable correspondence $\Phi : T \to \mathcal{P}(X)$ with closed values has
$(\Sigma_T \otimes \mathcal{B}(X))$-measurable graph. -/
theorem IsEffrosMeasurable.measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] {Φ : T → Set X} (h_eff : IsEffrosMeasurable Φ)
    (h_closed : ∀ t, IsClosed (Φ t)) :
    MeasurableSet (SetValuedMap.graph Φ) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have heq : SetValuedMap.graph Φ = ∅ :=
      eq_empty_of_forall_notMem fun p _ ↦ isEmptyElim p.2
    rw [heq]
    exact MeasurableSet.empty
  · let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    let x : ℕ → X := denseSeq X
    have hx : DenseRange x := denseRange_denseSeq X
    let rad : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
    have hrad_pos : ∀ n : ℕ, 0 < rad n := fun _ ↦ by positivity
    have heq : SetValuedMap.graph Φ =
        ⋂ n : ℕ, ⋃ m : ℕ,
          SetValuedMap.preimage Φ (Metric.ball (x m) (rad n)) ×ˢ Metric.ball (x m) (rad n) := by
      ext ⟨t, y⟩
      simp only [SetValuedMap.mem_graph_iff, mem_iInter, mem_iUnion, mem_prod,
        SetValuedMap.mem_preimage_iff]
      constructor
      · intro hy n
        obtain ⟨m, hm⟩ := hx.exists_dist_lt y (hrad_pos n)
        exact ⟨m, ⟨y, hy, Metric.mem_ball.mpr hm⟩, Metric.mem_ball.mpr hm⟩
      · intro hmem
        rw [← (h_closed t).closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
        obtain ⟨m, ⟨z, hzΦ, hz_ball⟩, hy_ball⟩ := hmem n
        refine ⟨z, hzΦ, ?_⟩
        have htri : dist y z ≤ dist y (x m) + dist (x m) z := dist_triangle y (x m) z
        have hy_lt : dist y (x m) < rad n := Metric.mem_ball.mp hy_ball
        have hz_lt : dist (x m) z < rad n := by
          simpa [dist_comm] using Metric.mem_ball.mp hz_ball
        have hsum : rad n + rad n = (1 / 2 : ℝ) ^ n := by dsimp only [rad]; rw [pow_succ]; ring
        linarith
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun m ↦ ?_
    exact (isEffrosMeasurable_iff.mp h_eff _ Metric.isOpen_ball).prod
      Metric.isOpen_ball.measurableSet

/-- Strongly (Borel) measurable closed-valued correspondences into separable pseudometrizable Borel
spaces have measurable graph. -/
theorem IsMeasurableSetValuedMap.measurableSet_graph {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] {Φ : T → Set X} (h_meas : IsMeasurableSetValuedMap Φ)
    (h_closed : ∀ t, IsClosed (Φ t)) : MeasurableSet (SetValuedMap.graph Φ) :=
  h_meas.isEffrosMeasurable.measurableSet_graph h_closed

/-- **Castaing–Valadier Graph–Effros equivalence**: over a complete $s$-finite measure space
$(T, \Sigma_T, \mu)$ and a Polish Borel space $X$, for any closed-valued correspondence
$\Phi : T \to \mathcal{P}(X)$, graph measurability, strong (Borel) measurability, and Effros
measurability are equivalent. -/
theorem measurableSet_graph_tfae {T X : Type*} [MeasurableSpace T] (μ : Measure T) [SFinite μ]
    [μ.IsComplete] [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Φ : T → Set X} (h_closed : ∀ t, IsClosed (Φ t)) :
    List.TFAE [MeasurableSet (SetValuedMap.graph Φ),
      IsMeasurableSetValuedMap Φ, IsEffrosMeasurable Φ] := by
  tfae_have 1 → 2 := isMeasurableSetValuedMap_of_measurableSet_graph μ
  tfae_have 2 → 3 := IsMeasurableSetValuedMap.isEffrosMeasurable
  tfae_have 3 → 1 := fun h ↦ h.measurableSet_graph h_closed
  tfae_finish

/-- Over a complete $s$-finite measure space $(T, \Sigma_T, \mu)$ and a Polish Borel space $X$, a
closed-valued correspondence $\Phi : T \to \mathcal{P}(X)$ has measurable graph if and only if it
is strongly (Borel) measurable. -/
theorem measurableSet_graph_iff_isMeasurableSetValuedMap {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X} (h_closed : ∀ t, IsClosed (Φ t)) :
    MeasurableSet (SetValuedMap.graph Φ) ↔ IsMeasurableSetValuedMap Φ :=
  ⟨isMeasurableSetValuedMap_of_measurableSet_graph μ, fun h ↦ h.measurableSet_graph h_closed⟩

/-- Strong (Borel) graph characterization of Effros measurability for closed-valued correspondences
into Polish Borel spaces over complete $s$-finite measure spaces. -/
theorem measurableSet_graph_iff_isEffrosMeasurable {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X} (h_closed : ∀ t, IsClosed (Φ t)) :
    MeasurableSet (SetValuedMap.graph Φ) ↔ IsEffrosMeasurable Φ :=
  ⟨isEffrosMeasurable_of_measurableSet_graph μ, fun h ↦ h.measurableSet_graph h_closed⟩

/-- Equivalence of strong (Borel) and Effros measurability for closed-valued correspondences into
Polish Borel spaces over complete $s$-finite measure spaces. -/
theorem isMeasurableSetValuedMap_iff_isEffrosMeasurable {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] [μ.IsComplete] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Φ : T → Set X} (h_closed : ∀ t, IsClosed (Φ t)) :
    IsMeasurableSetValuedMap Φ ↔ IsEffrosMeasurable Φ :=
  ⟨IsMeasurableSetValuedMap.isEffrosMeasurable,
    fun h ↦ isMeasurableSetValuedMap_of_measurableSet_graph μ (h.measurableSet_graph h_closed)⟩

end MeasureTheory
end GraphEffrosEquivalence
