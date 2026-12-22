module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Shannon–McMillan–Breiman Theorem and Partition Information Functions

This module develops partition information functions, conditional information functions, the
partition $L^1$-continuity bound for dynamical entropy, Chung's maximal tail inequality, and the
Shannon–McMillan–Breiman pointwise and $L^1$ ergodic equipartition theorem:

- `MeasureTheory.infoFun` and `MeasureTheory.condInfoFun`: the partition information function
  $I_\mu(P)(\omega) = \sum_{A \in P} \mathbf{1}_A(\omega)\,(-\log \mu_{\mathbb{R}}(A))$ and
  conditional information function $I_\mu(P \mid \mathcal{G})(\omega)$ with clamped conditional
  probabilities, together with nonnegativity, measurability, integrability, integral-to-entropy
  identities, and the a.e. chain rule `MeasureTheory.infoFun_inf_ae_eq`.
- `MeasureTheory.MeasurePreserving.abs_dynamicalPartitionEntropy_sub_le`: the $L^1$-continuity
  bound $|h_\mu(T, P) - h_\mu(T, Q)| \le H_\mu(P \mid Q) + H_\mu(Q \mid P)$.
- `MeasureTheory.futureSigma`: the future $\sigma$-algebra filtration
  $\mathcal{F}_n = \bigvee_{k=0}^{n-1} T^{-(k+1)} \sigma(P)$ together with the telescoping identity
  `MeasureTheory.MeasurePreserving.infoFun_dynamicalRefinement_ae_eq`.
- `MeasureTheory.chung_maximal_tail_le` and `MeasureTheory.integrable_sup_condInfoFun`: Chung's
  exponential maximal tail bound and integrability of the maximal conditional information function.
- `MeasureTheory.MeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_div`,
  `MeasureTheory.MeasurePreserving.tendsto_integral_abs_infoFun_dynamicalRefinement_div`,
  `Ergodic.ae_tendsto_infoFun_dynamicalRefinement_div`, and
  `Ergodic.tendsto_integral_abs_infoFun_dynamicalRefinement_div`: the Shannon–McMillan–Breiman
  almost-everywhere and $L^1$ convergence theorems.
- Concrete `[Nontrivial]` separation witnesses comparing zero-entropy dynamics on `Bool` with
  positive-entropy Bernoulli shift dynamics on `ℕ → Bool`.

## Main declarations

- `MeasureTheory.infoFun`, `MeasureTheory.condInfoFun`, `MeasureTheory.futureSigma`
- `MeasureTheory.integral_infoFun_eq_partitionEntropy`,
  `MeasureTheory.infoFun_inf_ae_eq`, `MeasureTheory.integral_condInfoFun_eq_condPartitionEntropy`
- `MeasureTheory.MeasurePreserving.abs_dynamicalPartitionEntropy_sub_le`
- `MeasureTheory.MeasurePreserving.infoFun_dynamicalRefinement_ae_eq`
- `MeasureTheory.chung_maximal_tail_le`, `MeasureTheory.integrable_sup_condInfoFun`
- `MeasureTheory.MeasurePreserving.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy`,
  `MeasureTheory.MeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_div`,
  `MeasureTheory.MeasurePreserving.tendsto_integral_abs_infoFun_dynamicalRefinement_div`
- `Ergodic.ae_tendsto_infoFun_dynamicalRefinement_div`,
  `Ergodic.tendsto_integral_abs_infoFun_dynamicalRefinement_div`
- `MeasureTheory.exists_nontrivial_infoFun_dynamicalRefinement_zero_and_pos`
-/

@[expose] public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section InformationFunctions

variable {Ω : Type*} {𝒢 m₀ : MeasurableSpace Ω}

/-- Partition information function $I_\mu(P)(\omega) = \sum_{A \in P} \mathbf{1}_A(\omega)
(-\log \mu_{\mathbb{R}}(A))$ for a finite partition $P$ of `Set.univ`. -/
noncomputable def infoFun (μ : Measure Ω) (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) : ℝ :=
  ∑ A ∈ P.parts, A.indicator (fun _ ↦ -Real.log (μ.real A)) ω

/-- Definitional expansion of `MeasureTheory.infoFun`. -/
lemma infoFun_def (μ : Measure Ω) (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) :
    infoFun μ P ω = ∑ A ∈ P.parts, A.indicator (fun _ ↦ -Real.log (μ.real A)) ω := rfl

/-- On any part $A \in P$, the partition information function takes the constant value
$-\log \mu_{\mathbb{R}}(A)$. -/
lemma infoFun_apply_of_mem (μ : Measure Ω) {P : Finpartition (Set.univ : Set Ω)} {A : Set Ω}
    (hA : A ∈ P.parts) {ω : Ω} (hω : ω ∈ A) :
    infoFun μ P ω = -Real.log (μ.real A) := by
  rw [infoFun_def, Finset.sum_eq_single A]
  · exact Set.indicator_of_mem hω _
  · intro B hB hBA
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint hA hB hBA.symm) hω) _
  · intro h; exact absurd hA h

/-- On a probability space, the partition information function is everywhere nonnegative. -/
lemma infoFun_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) : 0 ≤ infoFun μ P ω := by
  refine Finset.sum_nonneg fun A _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) ω
  have hle : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with h0 | hpos
  · rw [← h0, Real.log_zero, neg_zero]
  · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle)

/-- The indiscrete top partition has identically zero information function on a probability
space. -/
@[simp]
lemma infoFun_top (μ : Measure Ω) [IsProbabilityMeasure μ] (ω : Ω) :
    infoFun μ (⊤ : Finpartition (Set.univ : Set Ω)) ω = 0 := by
  have huniv : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
    one_ne_zero ((measure_univ (μ := μ)).symm.trans
      (by rw [h, Set.bot_eq_empty, measure_empty]))
  rw [infoFun_def, Finpartition.parts_top huniv, Finset.sum_singleton,
    Set.indicator_of_mem (Set.mem_univ ω), probReal_univ, Real.log_one, neg_zero]

/-- Measurability of `MeasureTheory.infoFun` for a measurable finite partition. -/
lemma measurable_infoFun (μ : Measure Ω) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : Measurable (infoFun μ P) := by
  unfold infoFun
  exact Finset.measurable_sum P.parts fun A hA ↦ measurable_const.indicator (hP A hA)

/-- Integrability of `MeasureTheory.infoFun` on a finite measure space. -/
lemma integrable_infoFun (μ : Measure Ω) [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : Integrable (infoFun μ P) μ := by
  unfold infoFun
  exact integrable_finsetSum P.parts fun A hA ↦ (integrable_const _).indicator (hP A hA)

/-- Integrating the partition information function recovers Shannon partition entropy:
$\int I_\mu(P)\,d\mu = H_\mu(P)$. -/
theorem integral_infoFun_eq_partitionEntropy (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∫ ω, infoFun μ P ω ∂μ = partitionEntropy μ P := by
  rw [partitionEntropy_def]
  change ∫ ω, ∑ A ∈ P.parts, A.indicator (fun _ ↦ -Real.log (μ.real A)) ω ∂μ = _
  rw [integral_finsetSum P.parts fun A hA ↦ (integrable_const _).indicator (hP A hA)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [integral_indicator_const _ (hP A hA), smul_eq_mul, Real.negMulLog]; ring

/-- Pullback equivariance of the partition information function under a measure-preserving map. -/
theorem MeasurePreserving.infoFun_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {P : Finpartition (Set.univ : Set Y)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (x : X) :
    infoFun μ (P.preimage f) x = infoFun ν P (f x) := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hfxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ (f x))
  have hBmem : f ⁻¹' A ∈ (P.preimage f).parts :=
    Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hfxA⟩, A, hA, rfl⟩
  rw [infoFun_apply_of_mem μ hBmem hfxA, infoFun_apply_of_mem ν hA hfxA,
    hf.measureReal_preimage (hP A hA).nullMeasurableSet]

/-- Conditional partition information function $I_\mu(P \mid \mathcal{G})(\omega) =
\sum_{A \in P} \mathbf{1}_A(\omega)\,(-\log \max(0, \min(1,
\mu[\mathbf{1}_A \mid \mathcal{G}](\omega))))$. Clamping the conditional probability to $[0, 1]$
leaves the function unchanged $\mu$-a.e. while ensuring pointwise nonnegativity everywhere. -/
noncomputable def condInfoFun (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) : ℝ :=
  ∑ A ∈ P.parts,
    A.indicator (fun x ↦ -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x)))) ω

/-- Definitional expansion of `MeasureTheory.condInfoFun`. -/
lemma condInfoFun_def (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) :
    condInfoFun 𝒢 μ P ω =
      ∑ A ∈ P.parts,
        A.indicator (fun x ↦ -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))))
          ω := rfl

/-- On any part $A \in P$, `condInfoFun 𝒢 μ P` evaluates to
$-\log \max(0, \min(1, \mu[\mathbf{1}_A \mid \mathcal{G}](\omega)))$. -/
lemma condInfoFun_apply_of_mem (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    {P : Finpartition (Set.univ : Set Ω)} {A : Set Ω} (hA : A ∈ P.parts) {ω : Ω} (hω : ω ∈ A) :
    condInfoFun 𝒢 μ P ω =
      -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω))) := by
  rw [condInfoFun_def, Finset.sum_eq_single A]
  · exact Set.indicator_of_mem hω _
  · intro B hB hBA
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (P.disjoint hA hB hBA.symm) hω) _
  · intro h; exact absurd hA h

/-- The conditional partition information function is everywhere nonnegative. -/
lemma condInfoFun_nonneg (𝒢 : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    (P : Finpartition (Set.univ : Set Ω)) (ω : Ω) : 0 ≤ condInfoFun 𝒢 μ P ω := by
  refine Finset.sum_nonneg fun A _ ↦ Set.indicator_nonneg (fun x _ ↦ ?_) ω
  set c : ℝ := max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rcases eq_or_lt_of_le hc0 with h0 | hpos
  · rw [← h0, Real.log_zero, neg_zero]
  · exact neg_nonneg.mpr (Real.log_nonpos hpos.le hc1)

/-- Measurability of `MeasureTheory.condInfoFun` when $P$ is measurable and $\mathcal{G}$ is a
sub-$\sigma$-algebra. -/
lemma measurable_condInfoFun (μ : Measure[m₀] Ω) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (h𝒢 : 𝒢 ≤ m₀) :
    Measurable (condInfoFun 𝒢 μ P) := by
  unfold condInfoFun
  refine Finset.measurable_sum P.parts fun A hA ↦ ?_
  have hce : Measurable (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :=
    (stronglyMeasurable_condExp.mono h𝒢).measurable
  exact ((measurable_const.max (measurable_const.min hce)).log.neg).indicator (hP A hA)

private lemma condExp_indicator_ae_mem_Icc (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, 0 ≤ μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∧
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ≤ 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ≤ᵐ[μ] μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hA) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ A <;> simp [h])
  have hc : μ[fun _ : Ω ↦ (1 : ℝ) | 𝒢] = fun _ ↦ (1 : ℝ) := condExp_const (μ := μ) h𝒢 (1 : ℝ)
  filter_upwards [h0, h1] with ω hω0 hω1
  exact ⟨hω0, by rwa [hc] at hω1⟩

private lemma condExp_indicator_ae_pos_of_mem (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ω ∈ A → 0 < μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω := by
  set S : Set Ω := {ω : Ω | μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ≤ 0}
  have hS_𝒢 : MeasurableSet[𝒢] S := by
    have hce : Measurable[𝒢] (μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :=
      stronglyMeasurable_condExp.measurable
    exact hce measurableSet_Iic
  have hS_meas : MeasurableSet S := h𝒢 S hS_𝒢
  have hint_eq : ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
      ∫ ω in S, μ[A.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∂μ :=
    (setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator hA) hS_𝒢).symm
  have hint_nonpos : ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤ 0 := by
    rw [hint_eq]
    exact setIntegral_nonpos hS_meas fun ω hω ↦ hω
  have hAS_zero : μ (A ∩ S) = 0 := by
    have hreal : μ.real (A ∩ S) = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      have h1 : μ.real (A ∩ S) = ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      linarith
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μ _)
  have hae : ∀ᵐ ω ∂μ, ω ∉ A ∩ S := by
    rw [ae_iff]; simpa using hAS_zero
  filter_upwards [hae] with ω hω hωA
  by_contra hle
  exact hω ⟨hωA, not_lt.mp hle⟩

private lemma condExp_indicator_generateFrom_finpartition_ae_eq (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {Q : Finpartition (Set.univ : Set Ω)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {A : Set Ω} (hA : MeasurableSet A) :
    μ[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] =ᵐ[μ]
      fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω := by
  have h𝒢 : MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) ≤ m₀ :=
    MeasurableSpace.generateFrom_le hQ
  let g : Ω → ℝ := fun ω ↦ ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω
  have hg_sm : StronglyMeasurable[MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] g :=
    (Finset.measurable_sum (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) Q.parts
      fun B hB ↦ Measurable.indicator
        (m := MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)))
        measurable_const (MeasurableSpace.measurableSet_generateFrom hB)).stronglyMeasurable
  have hg_int : Integrable g μ :=
    integrable_finsetSum Q.parts fun B hB ↦ (integrable_const _).indicator (hQ B hB)
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 ((integrable_const (1 : ℝ)).indicator hA)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  classical
  have hparts_s : s = ⋃ B ∈ Q.parts.filter (· ⊆ s), B := by
    rw [← Finpartition.comap_indexedPartition_index_top] at hs
    obtain ⟨U, -, rfl⟩ := hs
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hmem : (Q.indexedPartition.index x : Set Ω) ∈ Q.parts :=
        (Q.indexedPartition.index x).property
      have hx_in : x ∈ (Q.indexedPartition.index x : Set Ω) :=
        Q.indexedPartition.mem_iff_index_eq.mpr rfl
      refine ⟨Q.indexedPartition.index x, ⟨hmem, fun y hy ↦ ?_⟩, hx_in⟩
      have hy_idx : Q.indexedPartition.index y = Q.indexedPartition.index x :=
        Q.indexedPartition.mem_iff_index_eq.mp hy
      simpa [hy_idx] using hx
    · rintro ⟨B, ⟨_, hBs⟩, hxB⟩
      exact hBs hxB
  have hdisj : (Q.parts.filter (· ⊆ s) : Set (Set Ω)).PairwiseDisjoint id :=
    fun B₁ h₁ B₂ h₂ hne ↦ Q.disjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
  have hB_eq (B : Set Ω) (hB : B ∈ Q.parts) :
      ∫ ω in B, g ω ∂μ = ∫ ω in B, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    have hg_on : ∀ ω ∈ B, g ω = μ.real (A ∩ B) / μ.real B := fun ω hω ↦ by
      dsimp only [g]
      rw [Finset.sum_eq_single B]
      · exact Set.indicator_of_mem hω _
      · intro C hC hCB
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (Q.disjoint hB hC hCB.symm) hω) _
      · intro h; exact absurd hB h
    rw [setIntegral_congr_fun (hQ B hB) hg_on, setIntegral_const, smul_eq_mul,
      setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    by_cases hB0 : μ.real B = 0
    · have hBA0 : μ.real (B ∩ A) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hB0) measureReal_nonneg
      rw [hB0, hBA0, zero_mul]
    · exact mul_div_cancel₀ _ hB0
  rw [hparts_s, integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun B _ ↦ hg_int.integrableOn),
    integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun B _ ↦ ((integrable_const (1 : ℝ)).indicator hA).integrableOn)]
  exact Finset.sum_congr rfl fun B hB ↦ hB_eq B (Finset.mem_filter.mp hB).1

/-- Conditioning on the trivial $\sigma$-algebra `⊥` recovers the unconditional information function
$\mu$-a.e. on a probability space. -/
theorem condInfoFun_bot_ae_eq_infoFun (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    condInfoFun ⊥ μ P =ᵐ[μ] infoFun μ P := by
  have hall : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)),
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⊥] ω = μ.real A := by
    rw [ae_ball_iff P.parts.countable_toSet]
    intro A hA
    have hce := condExp_bot (μ := μ) (A.indicator (fun _ ↦ (1 : ℝ)))
    filter_upwards [Eventually.of_forall (congrFun hce)] with ω hω
    rw [hω, integral_indicator_const _ (hP A hA), smul_eq_mul, mul_one]
  filter_upwards [hall] with ω hω
  rw [condInfoFun_def, infoFun_def]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hω A hA]
    have hle : μ.real A ≤ 1 := (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    rw [min_eq_right hle, max_eq_right measureReal_nonneg]
  · simp [hωA]

/-- **Chain rule for partition information functions**: on a finite measure space,
$I_\mu(P \sqcap Q) = I_\mu(Q) + I_\mu(P \mid \sigma(Q))$ $\mu$-almost everywhere. -/
theorem infoFun_inf_ae_eq (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    infoFun μ (P ⊓ Q) =ᵐ[μ] fun ω ↦
      infoFun μ Q ω + condInfoFun (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) μ P ω := by
  have hce : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)),
      μ[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))] ω =
        ∑ B ∈ Q.parts, B.indicator (fun _ ↦ μ.real (A ∩ B) / μ.real B) ω := by
    rw [ae_ball_iff P.parts.countable_toSet]
    intro A hA
    exact condExp_indicator_generateFrom_finpartition_ae_eq μ hQ (hP A hA)
  have hnull : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)), ∀ B ∈ (Q.parts : Set (Set Ω)),
      ω ∈ A ∩ B → 0 < μ.real (A ∩ B) := by
    rw [ae_ball_iff P.parts.countable_toSet]; intro A _
    rw [ae_ball_iff Q.parts.countable_toSet]; intro B _
    by_cases h0 : μ.real (A ∩ B) = 0
    · have hμ0 : μ (A ∩ B) = 0 := by
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top μ _)
      have hae : ∀ᵐ ω ∂μ, ω ∉ A ∩ B := by rw [ae_iff]; simpa using hμ0
      filter_upwards [hae] with ω hω hmem using absurd hmem hω
    · exact Eventually.of_forall fun _ _ ↦ lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
  filter_upwards [hce, hnull] with ω hceω hnullω
  have hsupP : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hsupQ : (⋃ B ∈ Q.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  obtain ⟨A, hA, hωA⟩ := Set.mem_iUnion₂.mp (hsupP.symm ▸ Set.mem_univ ω)
  obtain ⟨B, hB, hωB⟩ := Set.mem_iUnion₂.mp (hsupQ.symm ▸ Set.mem_univ ω)
  have hABmem : A ∩ B ∈ (P ⊓ Q).parts := by
    rw [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image]
    exact ⟨Set.ne_empty_iff_nonempty.mpr ⟨ω, hωA, hωB⟩, (A, B),
      Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩
  rw [infoFun_apply_of_mem μ hABmem ⟨hωA, hωB⟩, infoFun_apply_of_mem μ hB hωB,
    condInfoFun_apply_of_mem (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) μ hA hωA,
    hceω A hA]
  have hsumB : (∑ C ∈ Q.parts, C.indicator (fun _ ↦ μ.real (A ∩ C) / μ.real C) ω) =
      μ.real (A ∩ B) / μ.real B := by
    rw [Finset.sum_eq_single B]
    · exact Set.indicator_of_mem hωB _
    · intro C hC hCB
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (Q.disjoint hB hC hCB.symm) hωB) _
    · intro h; exact absurd hB h
  rw [hsumB]
  have hposAB : 0 < μ.real (A ∩ B) := hnullω A hA B hB ⟨hωA, hωB⟩
  have hleB : μ.real (A ∩ B) ≤ μ.real B := measureReal_mono Set.inter_subset_right
  have hposB : 0 < μ.real B := hposAB.trans_le hleB
  have hdiv_nonneg : 0 ≤ μ.real (A ∩ B) / μ.real B := div_nonneg hposAB.le hposB.le
  have hdiv_le_one : μ.real (A ∩ B) / μ.real B ≤ 1 := (div_le_one hposB).mpr hleB
  rw [min_eq_right hdiv_le_one, max_eq_right hdiv_nonneg,
    Real.log_div hposAB.ne' hposB.ne']
  ring

/-- Integrating the conditional information function given $\sigma(Q)$ recovers the conditional
Shannon partition entropy $H_\mu(P \mid Q)$. -/
theorem integral_condInfoFun_eq_condPartitionEntropy (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    ∫ ω, condInfoFun (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) μ P ω ∂μ =
      condPartitionEntropy μ P Q := by
  have hinf := infoFun_inf_ae_eq μ hP hQ
  have hint_inf : Integrable (infoFun μ (P ⊓ Q)) μ :=
    integrable_infoFun μ fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hP hQ hC
  have hint_Q : Integrable (infoFun μ Q) μ := integrable_infoFun μ hQ
  have hsub : (fun ω ↦ infoFun μ (P ⊓ Q) ω - infoFun μ Q ω) =ᵐ[μ]
      condInfoFun (MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) μ P := by
    filter_upwards [hinf] with ω hω; linarith
  rw [← integral_congr_ae hsub, integral_sub hint_inf hint_Q,
    integral_infoFun_eq_partitionEntropy μ fun _ hC ↦
      Finpartition.measurableSet_of_mem_inf hP hQ hC,
    integral_infoFun_eq_partitionEntropy μ hQ, condPartitionEntropy_def]

/-- **$L^1$-continuity of dynamical partition entropy**: for any measure-preserving transformation
$T$ on a probability space and measurable finite partitions $P, Q$,
$|h_\mu(T, P) - h_\mu(T, Q)| \le H_\mu(P \mid Q) + H_\mu(Q \mid P)$. -/
theorem MeasurePreserving.abs_dynamicalPartitionEntropy_sub_le {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set Ω)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    |dynamicalPartitionEntropy T μ P - dynamicalPartitionEntropy T μ Q| ≤
      condPartitionEntropy μ P Q + condPartitionEntropy μ Q P := by
  have h1 := hT.dynamicalPartitionEntropy_le_add hQ hP
  have h2 := hT.dynamicalPartitionEntropy_le_add hP hQ
  have hnn1 : 0 ≤ condPartitionEntropy μ P Q := condPartitionEntropy_nonneg hP hQ
  have hnn2 : 0 ≤ condPartitionEntropy μ Q P := condPartitionEntropy_nonneg hQ hP
  rw [abs_sub_le_iff]
  constructor <;> linarith

end InformationFunctions

section FutureSigmaDefs

variable {Ω : Type*}

/-- The $n$-step future $\sigma$-algebra $\mathcal{F}_n(T, P) = \bigvee_{k=0}^{n-1}
T^{-(k+1)} \sigma(P)$ generated by the pullbacks $T^{-1}P, \dots, T^{-n}P$. -/
@[instance_reducible]
def futureSigma (T : Ω → Ω) (P : Finpartition (Set.univ : Set Ω)) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k ∈ Finset.range n,
    (MeasurableSpace.generateFrom (P.parts : Set (Set Ω))).comap (T^[k + 1])

/-- Definitional expansion of `MeasureTheory.futureSigma`. -/
lemma futureSigma_def (T : Ω → Ω) (P : Finpartition (Set.univ : Set Ω)) (n : ℕ) :
    futureSigma T P n = ⨆ k ∈ Finset.range n,
      (MeasurableSpace.generateFrom (P.parts : Set (Set Ω))).comap (T^[k + 1]) := rfl

/-- At $n = 0$, the future $\sigma$-algebra is trivial (`⊥`). -/
@[simp, grind =]
lemma futureSigma_zero (T : Ω → Ω) (P : Finpartition (Set.univ : Set Ω)) :
    futureSigma T P 0 = ⊥ := by
  simp [futureSigma_def]

/-- Monotonicity of `MeasureTheory.futureSigma` in the horizon $n$. -/
lemma futureSigma_mono (T : Ω → Ω) (P : Finpartition (Set.univ : Set Ω)) :
    Monotone (futureSigma T P) := fun _ _ hmn ↦
  biSup_mono fun _ hk ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn)

private lemma generateFrom_parts_top_eq_bot :
    MeasurableSpace.generateFrom ((⊤ : Finpartition (Set.univ : Set Ω)).parts : Set (Set Ω)) = ⊥ :=
  le_antisymm (MeasurableSpace.generateFrom_le fun s hs ↦ by
    have hs' := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hs)
    rw [hs']; exact @MeasurableSet.univ Ω ⊥) bot_le

private lemma generateFrom_parts_preimage_eq_comap (P : Finpartition (Set.univ : Set Ω))
    (f : Ω → Ω) :
    MeasurableSpace.generateFrom ((P.preimage f).parts : Set (Set Ω)) =
      (MeasurableSpace.generateFrom (P.parts : Set (Set Ω))).comap f := by
  rw [MeasurableSpace.comap_generateFrom]
  refine le_antisymm (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
    (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
  · obtain ⟨_, A, hA, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
    exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
  · obtain ⟨A, hA, rfl⟩ := hB
    by_cases hne : f ⁻¹' A = ∅
    · rw [hne]
      exact @MeasurableSet.empty Ω
        (MeasurableSpace.generateFrom ((P.preimage f).parts : Set (Set Ω)))
    · exact MeasurableSpace.measurableSet_generateFrom
        (Finpartition.mem_parts_preimage_iff.mpr ⟨hne, A, hA, rfl⟩)

private lemma generateFrom_parts_inf_eq_sup (P Q : Finpartition (Set.univ : Set Ω)) :
    MeasurableSpace.generateFrom ((P ⊓ Q).parts : Set (Set Ω)) =
      MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔
        MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun C hC ↦ ?_) (sup_le ?_ ?_)
  · have hC' : C ∈ (P ⊓ Q).parts := hC
    rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hC'
    obtain ⟨_, ⟨A, B⟩, hAB, rfl⟩ := hC'
    rw [Finset.mem_product] at hAB
    have hL : MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ≤
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔
          MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) := le_sup_left
    have hR : MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) ≤
        MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔
          MeasurableSpace.generateFrom (Q.parts : Set (Set Ω)) := le_sup_right
    exact @MeasurableSet.inter Ω (MeasurableSpace.generateFrom (P.parts : Set (Set Ω)) ⊔
        MeasurableSpace.generateFrom (Q.parts : Set (Set Ω))) _ _
      (hL _ (MeasurableSpace.measurableSet_generateFrom hAB.1))
      (hR _ (MeasurableSpace.measurableSet_generateFrom hAB.2))
  · exact MeasurableSpace.generateFrom_le fun A hA ↦
      @Finpartition.measurableSet_of_mem_of_le Ω
        (MeasurableSpace.generateFrom ((P ⊓ Q).parts : Set (Set Ω))) Set.univ P (P ⊓ Q)
        (fun _ hC ↦ MeasurableSpace.measurableSet_generateFrom hC) inf_le_left A hA
  · exact MeasurableSpace.generateFrom_le fun B hB ↦
      @Finpartition.measurableSet_of_mem_of_le Ω
        (MeasurableSpace.generateFrom ((P ⊓ Q).parts : Set (Set Ω))) Set.univ Q (P ⊓ Q)
        (fun _ hC ↦ MeasurableSpace.measurableSet_generateFrom hC) inf_le_right B hB

private lemma generateFrom_parts_preimage_dynamicalRefinement_eq_futureSigma
    (T : Ω → Ω) (P : Finpartition (Set.univ : Set Ω)) (n : ℕ) :
    MeasurableSpace.generateFrom
        (((P.dynamicalRefinement T n).preimage T).parts : Set (Set Ω)) = futureSigma T P n := by
  induction n with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.preimage_top,
      generateFrom_parts_top_eq_bot, futureSigma_zero]
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one,
      Finpartition.preimage_inf, generateFrom_parts_inf_eq_sup, ih, ← Finpartition.preimage_comp,
      ← Function.iterate_succ, generateFrom_parts_preimage_eq_comap, futureSigma_def,
      futureSigma_def, Finset.range_add_one, Finset.iSup_insert, sup_comm]

end FutureSigmaDefs

section FutureFiltrationAndChung

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every `futureSigma T P n` is a sub-$\sigma$-algebra of the ambient measurable space when $P$
and $T$ are measurable. -/
lemma futureSigma_le {T : Ω → Ω} {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hT : Measurable T) (n : ℕ) :
    futureSigma T P n ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun k _ ↦
    (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_le hP)).trans
      (hT.iterate (k + 1)).comap_le

/-- **Telescoping identity for dynamical partition information**: for any measure-preserving
transformation $T$ of a probability space and measurable finite partition $P$,
$I_\mu(P_T^{(n)})(\omega) = \sum_{k=0}^{n-1} I_\mu(P \mid \mathcal{F}_{n-1-k}(T, P))(T^k \omega)$
for $\mu$-almost every $\omega$. -/
theorem MeasurePreserving.infoFun_dynamicalRefinement_ae_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (n : ℕ) :
    infoFun μ (P.dynamicalRefinement T n) =ᵐ[μ] fun ω ↦
      ∑ k ∈ Finset.range n, condInfoFun (futureSigma T P (n - 1 - k)) μ P (T^[k] ω) := by
  induction n with
  | zero =>
    filter_upwards with ω
    simp [Finpartition.dynamicalRefinement_zero, infoFun_top]
  | succ n ih =>
    have hQn : ∀ B ∈ ((P.dynamicalRefinement T n).preimage T).parts, MeasurableSet B :=
      fun _ hB ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC)
        hT.measurable hB
    have hchain := infoFun_inf_ae_eq μ hP hQn
    rw [generateFrom_parts_preimage_dynamicalRefinement_eq_futureSigma] at hchain
    have hcomp := hT.quasiMeasurePreserving.ae_eq_comp ih
    filter_upwards [hchain, hcomp] with ω hω hωcomp
    rw [Finpartition.dynamicalRefinement_succ, hω, hT.infoFun_preimage
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC)]
    dsimp only [Function.comp_apply] at hωcomp
    rw [hωcomp, Finset.sum_range_succ']
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - 1 - (k + 1) = n - 1 - k by omega, Function.iterate_succ_apply]

/-- **Chung's maximal tail inequality**: for any measurable finite partition $P$ and measurable
self-map $T$ on a probability space, and every threshold $t \ge 0$,
$\mu\bigl(\{\omega \mid \exists n,\, I_\mu(P \mid \mathcal{F}_n(T, P))(\omega) > t\}\bigr) \le
\mathrm{ofReal}(|P| e^{-t})$. -/
theorem chung_maximal_tail_le {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    μ {ω : Ω | ∃ n : ℕ, t < condInfoFun (futureSigma T P n) μ P ω} ≤
      ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-t)) := by
  have hpart_bound (A : Set Ω) (hA : A ∈ P.parts) :
      μ (A ∩ {ω : Ω | ∃ n : ℕ,
        t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω)))}) ≤
        ENNReal.ofReal (Real.exp (-t)) := by
    let B : ℕ → Set Ω := fun n ↦
      {ω : Ω |
        t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω)))}
    have hB_meas (n : ℕ) : MeasurableSet[futureSigma T P n] (B n) := by
      have hce : Measurable[futureSigma T P n]
          (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n]) :=
        stronglyMeasurable_condExp.measurable
      exact ((measurable_const.max (measurable_const.min hce)).log.neg) measurableSet_Ioi
    let D : ℕ → Set Ω := disjointed B
    have hD_meas (n : ℕ) : MeasurableSet[futureSigma T P n] (D n) := by
      dsimp only [D]; rw [disjointed_eq_inter_compl]
      refine (hB_meas n).inter ?_
      refine MeasurableSet.biInter (Set.to_countable (Set.Iio n)) fun k hk ↦ ?_
      exact (futureSigma_mono T P (Nat.le_of_lt hk) _ (hB_meas k)).compl
    have hD_step (n : ℕ) : μ (A ∩ D n) ≤ ENNReal.ofReal (Real.exp (-t)) * μ (D n) := by
      have hDn_m : MeasurableSet (D n) := futureSigma_le hP hT n _ (hD_meas n)
      have hle_on : ∀ ω ∈ D n,
          μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω ≤ Real.exp (-t) := by
        intro ω hω
        have hωB : ω ∈ B n := disjointed_subset B n hω
        set c := μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω
        set cl := max 0 (min 1 c)
        have hlt : t < -Real.log cl := hωB
        have hcl_pos : 0 < cl := by
          by_contra hle
          have h0 : cl = 0 := le_antisymm (not_lt.mp hle) (le_max_left _ _)
          rw [h0, Real.log_zero, neg_zero] at hlt; linarith
        have hcl_lt_one : cl < 1 := by
          by_contra hge
          have h1 : cl = 1 := le_antisymm (max_le zero_le_one (min_le_left _ _)) (not_lt.mp hge)
          rw [h1, Real.log_one, neg_zero] at hlt; linarith
        have hcl_eq : cl = c := by
          have hmin : min 1 c = c := by
            rcases le_or_gt 1 c with h1c | hc1
            · exfalso
              have hcl1 : cl = 1 := by
                dsimp only [cl]; rw [min_eq_left h1c, max_eq_right zero_le_one]
              linarith
            · exact min_eq_right hc1.le
          have h0c : 0 ≤ c := by
            by_contra hcneg
            have h0 : cl = 0 := by
              dsimp only [cl]; rw [hmin, max_eq_left (le_of_not_ge hcneg)]
            linarith
          dsimp only [cl]; rw [hmin, max_eq_right h0c]
        rw [hcl_eq] at hlt hcl_pos
        have hlog : Real.log c < -t := by linarith
        exact ((Real.log_lt_iff_lt_exp hcl_pos).mp hlog).le
      have hint_real : μ.real (A ∩ D n) ≤ Real.exp (-t) * μ.real (D n) := by
        have h1 : μ.real (A ∩ D n) = ∫ ω in D n, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [setIntegral_indicator (hP A hA), setIntegral_const, smul_eq_mul, mul_one,
            Set.inter_comm]
        rw [h1, ← setIntegral_condExp (futureSigma_le hP hT n)
          ((integrable_const (1 : ℝ)).indicator (hP A hA)) (hD_meas n)]
        calc ∫ ω in D n, μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω ∂μ
            ≤ ∫ _ in D n, Real.exp (-t) ∂μ :=
              setIntegral_mono_on integrable_condExp.integrableOn (integrable_const _).integrableOn
                hDn_m hle_on
          _ = Real.exp (-t) * μ.real (D n) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hof := ENNReal.ofReal_le_ofReal hint_real
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal, ofReal_measureReal] at hof
      exact hof
    have hunion : A ∩ {ω : Ω | ∃ n : ℕ,
        t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω)))} =
        ⋃ n : ℕ, A ∩ D n := by
      rw [← Set.inter_iUnion, iUnion_disjointed]
      ext ω; simp [B]
    rw [hunion, measure_iUnion (fun i j hij ↦ (disjoint_disjointed B hij).mono
        Set.inter_subset_right Set.inter_subset_right)
      fun n ↦ (hP A hA).inter (futureSigma_le hP hT n _ (hD_meas n))]
    calc ∑' n : ℕ, μ (A ∩ D n)
        ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-t)) * μ (D n) := tsum_le_tsum hD_step
      _ = ENNReal.ofReal (Real.exp (-t)) * ∑' n : ℕ, μ (D n) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (Real.exp (-t)) * μ (⋃ n : ℕ, D n) := by
          rw [measure_iUnion (disjoint_disjointed B)
            fun n ↦ futureSigma_le hP hT n _ (hD_meas n)]
      _ ≤ ENNReal.ofReal (Real.exp (-t)) * 1 := by
          gcongr; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal (Real.exp (-t)) := mul_one _
  let E : Set Ω → Set Ω := fun A ↦
    A ∩ {ω : Ω | ∃ n : ℕ,
      t < -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω)))}
  have hsub : {ω : Ω | ∃ n : ℕ, t < condInfoFun (futureSigma T P n) μ P ω} ⊆
      ⋃ A ∈ P.parts, E A := by
    rintro ω ⟨n, htn⟩
    have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    obtain ⟨A, hA, hωA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ ω)
    rw [condInfoFun_apply_of_mem (futureSigma T P n) μ hA hωA] at htn
    exact Set.mem_iUnion₂.mpr ⟨A, hA, hωA, n, htn⟩
  calc μ {ω : Ω | ∃ n : ℕ, t < condInfoFun (futureSigma T P n) μ P ω}
      ≤ μ (⋃ A ∈ P.parts, E A) := measure_mono hsub
    _ ≤ ∑ A ∈ P.parts, μ (E A) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ P.parts, ENNReal.ofReal (Real.exp (-t)) := Finset.sum_le_sum hpart_bound
    _ = (P.parts.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-t)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma lintegral_sup_condInfoFun_lt_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)) ∂μ < ⊤ := by
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)
  have hM_meas : Measurable M :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_condInfoFun μ hP (futureSigma_le hP hT n))
  have hpt (ω : Ω) : M ω ≤ 1 + ∑' k : ℕ,
      ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    by_cases htop : M ω = ⊤
    · rw [htop]
      have h1 : ∀ k : ℕ, ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 :=
        fun k ↦ Set.indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, htop]; exact ENNReal.natCast_lt_top k) _
      simp_rw [h1]
      have htsum : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      rw [htsum, add_top]
    · let N : ℕ := ⌊(M ω).toReal⌋₊
      have hsum : (N : ℝ≥0∞) ≤ ∑' k : ℕ,
          ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
        calc (N : ℝ≥0∞) = ∑ k ∈ Finset.range N, (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          _ = ∑ k ∈ Finset.range N,
                ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
              refine Finset.sum_congr rfl fun k hk ↦
                (Set.indicator_of_mem (f := fun _ ↦ (1 : ℝ≥0∞)) ?_).symm
              have hkr : (k : ℝ) < (M ω).toReal :=
                (Nat.cast_lt.mpr (Finset.mem_range.mp hk)).trans_le
                  (Nat.floor_le ENNReal.toReal_nonneg)
              rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal htop]
              exact (ENNReal.ofReal_lt_ofReal_iff
                (lt_of_le_of_lt (Nat.cast_nonneg k) hkr)).mpr hkr
          _ ≤ ∑' k : ℕ, ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
              sum_le_tsum (Finset.range N)
      have hle : M ω ≤ 1 + (N : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg N)]
        exact ENNReal.ofReal_le_ofReal (by linarith [Nat.lt_floor_add_one (M ω).toReal])
      exact hle.trans (add_le_add le_rfl hsum)
  have htail (k : ℕ) : μ {x : Ω | (k : ℝ≥0∞) < M x} ≤
      ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-(k : ℝ))) := by
    have hset : {x : Ω | (k : ℝ≥0∞) < M x} =
        {x : Ω | ∃ n : ℕ, (k : ℝ) < condInfoFun (futureSigma T P n) μ P x} := by
      ext x
      simp only [Set.mem_ofPred_eq, M, lt_iSup_iff, ← ENNReal.ofReal_natCast]
      refine exists_congr fun n ↦ ?_
      constructor
      · intro h; by_contra hle
        exact (ENNReal.ofReal_le_ofReal (not_lt.mp hle)).not_gt h
      · intro h
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg k) h)).mpr h
    rw [hset]
    exact chung_maximal_tail_le hT hP (Nat.cast_nonneg k)
  have hgeom : (∑' k : ℕ, ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-(k : ℝ)))) < ⊤ := by
    have hr : Summable (fun k : ℕ ↦ (P.parts.card : ℝ) * (Real.exp (-1)) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    have heq : (fun k : ℕ ↦ ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-(k : ℝ)))) =
        fun k : ℕ ↦ ENNReal.ofReal ((P.parts.card : ℝ) * (Real.exp (-1)) ^ k) := by
      ext k; congr 2; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hr]
    exact ENNReal.ofReal_lt_top
  have hMk (k : ℕ) : MeasurableSet {x : Ω | (k : ℝ≥0∞) < M x} := hM_meas measurableSet_Ioi
  calc ∫⁻ ω, M ω ∂μ
      ≤ ∫⁻ ω, (1 + ∑' k : ℕ,
          ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ + ∑' k : ℕ,
          ∫⁻ ω, ({x : Ω | (k : ℝ≥0∞) < M x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        rw [lintegral_add_left measurable_const,
          lintegral_tsum fun k ↦ (measurable_const.indicator (hMk k)).aemeasurable]
    _ = 1 + ∑' k : ℕ, μ {x : Ω | (k : ℝ≥0∞) < M x} := by
        rw [lintegral_one, measure_univ]; congr 1; refine tsum_congr fun k ↦ ?_
        exact lintegral_indicator_one (hMk k)
    _ ≤ 1 + ∑' k : ℕ, ENNReal.ofReal ((P.parts.card : ℝ) * Real.exp (-(k : ℝ))) :=
        add_le_add le_rfl (tsum_le_tsum htail)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hgeom⟩

/-- **Integrability of the maximal conditional information function** (Chung's bound):
$\omega \mapsto \sup_n I_\mu(P \mid \mathcal{F}_n(T, P))(\omega)$ is integrable on any probability
space for measurable $T$ and $P$. -/
theorem integrable_sup_condInfoFun {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Integrable (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)).toReal)
      μ := by
  have hM_meas : Measurable
      (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)) :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_condInfoFun μ hP (futureSigma_le hP hT n))
  exact integrable_toReal_of_lintegral_ne_top hM_meas.aemeasurable
    (lintegral_sup_condInfoFun_lt_top hT hP).ne

/-- **Lévy upward convergence of conditional information functions**:
$I_\mu(P \mid \mathcal{F}_n(T, P)) \to I_\mu(P \mid \bigvee_n \mathcal{F}_n(T, P))$ $\mu$-almost
everywhere. -/
theorem ae_tendsto_condInfoFun_futureSigma {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ condInfoFun (futureSigma T P n) μ P ω) atTop
      (𝓝 (condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P ω)) := by
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨futureSigma T P, futureSigma_mono T P, futureSigma_le hP hT⟩
  have hℱ_sup_le : (⨆ n : ℕ, futureSigma T P n) ≤ ‹MeasurableSpace Ω› :=
    iSup_le (futureSigma_le hP hT)
  have hlevy : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)),
      Tendsto (fun n : ℕ ↦ μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω) atTop
        (𝓝 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω)) := by
    rw [ae_ball_iff P.parts.countable_toSet]
    intro A _
    exact tendsto_ae_condExp (ℱ := ℱ) (μ := μ) (A.indicator (fun _ ↦ (1 : ℝ)))
  have hpos : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)),
      ω ∈ A → 0 < μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω := by
    rw [ae_ball_iff P.parts.countable_toSet]
    intro A hA
    exact condExp_indicator_ae_pos_of_mem μ hℱ_sup_le (hP A hA)
  have hIcc : ∀ᵐ ω ∂μ, ∀ A ∈ (P.parts : Set (Set Ω)),
      0 ≤ μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω ∧
        μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω ≤ 1 := by
    rw [ae_ball_iff P.parts.countable_toSet]
    intro A hA
    exact condExp_indicator_ae_mem_Icc μ hℱ_sup_le (hP A hA)
  filter_upwards [hlevy, hpos, hIcc] with ω hω_levy hω_pos hω_Icc
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  obtain ⟨A, hA, hωA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ ω)
  have heq : ∀ n : ℕ, condInfoFun (futureSigma T P n) μ P ω =
      -Real.log (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω))) :=
    fun n ↦ condInfoFun_apply_of_mem (futureSigma T P n) μ hA hωA
  simp_rw [heq]
  rw [condInfoFun_apply_of_mem (⨆ n : ℕ, futureSigma T P n) μ hA hωA]
  have hlim_pos :
      0 < max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω)) := by
    rw [min_eq_right (hω_Icc A hA).2, max_eq_right (hω_Icc A hA).1]
    exact hω_pos A hA hωA
  have hclamp : Tendsto
      (fun n : ℕ ↦ max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | futureSigma T P n] ω))) atTop
      (𝓝 (max 0 (min 1 (μ[A.indicator (fun _ ↦ (1 : ℝ)) | ⨆ n : ℕ, futureSigma T P n] ω)))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.min (hω_levy A hA))
  exact ((Real.continuousAt_log hlim_pos.ne').tendsto.comp hclamp).neg

/-- Integrability of the limiting conditional information function
$I_\mu(P \mid \bigvee_n \mathcal{F}_n(T, P))$. -/
theorem integrable_condInfoFun_iSup {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : Measurable T) {P : Finpartition (Set.univ : Set Ω)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Integrable (condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P) μ := by
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)
  have hM_meas : Measurable M :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_condInfoFun μ hP (futureSigma_le hP hT n))
  have hM_lt_top : ∀ᵐ ω ∂μ, M ω < ⊤ :=
    ae_lt_top hM_meas (lintegral_sup_condInfoFun_lt_top hT hP).ne
  have hbound : ∀ᵐ ω ∂μ, ‖condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P ω‖ ≤ (M ω).toReal := by
    filter_upwards [ae_tendsto_condInfoFun_futureSigma hT hP, hM_lt_top] with ω hω_lim hω_top
    rw [Real.norm_eq_abs, abs_of_nonneg (condInfoFun_nonneg _ μ P ω)]
    refine le_of_tendsto hω_lim (Eventually.of_forall fun n ↦ ?_)
    have hle : ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω) ≤ M ω :=
      le_iSup (fun k ↦ ENNReal.ofReal (condInfoFun (futureSigma T P k) μ P ω)) n
    rw [← ENNReal.toReal_ofReal (condInfoFun_nonneg (futureSigma T P n) μ P ω)]
    exact ENNReal.toReal_mono hω_top.ne hle
  exact (integrable_sup_condInfoFun hT hP).mono'
    (measurable_condInfoFun μ hP (iSup_le (futureSigma_le hP hT))).aestronglyMeasurable hbound

end FutureFiltrationAndChung

section ShannonMcMillanBreiman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {P : Finpartition (Set.univ : Set Ω)}

private lemma tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  let S : ℝ := ∑ k ∈ Finset.range N, |u k - L|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (N + 1) (M + 1), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_le : N ≤ n := by omega
  have h1 : (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, u k - L =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, (u k - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      ← mul_assoc, one_div_mul_cancel hn_pos.ne', one_mul]
  rw [Real.dist_eq, h1, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
  have hsplit : ∑ k ∈ Finset.range n, (u k - L) =
      (∑ k ∈ Finset.range N, (u k - L)) + ∑ k ∈ Finset.Ico N n, (u k - L) :=
    (Finset.sum_range_add_sum_Ico _ hN_le).symm
  have hhead : |∑ k ∈ Finset.range N, (u k - L)| ≤ S := Finset.abs_sum_le_sum_abs _ _
  have htail : |∑ k ∈ Finset.Ico N n, (u k - L)| ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico N n, (u k - L)|
        ≤ ∑ k ∈ Finset.Ico N n, |u k - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := Finset.sum_le_sum fun k hk ↦
          (hN k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hSn : (1 / (n : ℝ)) * S < ε / 2 := by
    have hM_lt : (M : ℝ) < n := Nat.cast_lt.mpr (by omega)
    have h2S : 2 * S / ε < n := hM.trans hM_lt
    have h2Sn : 2 * S < n * ε := (div_lt_iff₀ hε).mp h2S
    rw [one_div, inv_mul_lt_iff₀ hn_pos]; linarith
  have htail_le : (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hle : ((n - N : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n N)
    rw [one_div, inv_mul_le_iff₀ hn_pos]; nlinarith
  calc (1 / (n : ℝ)) * |∑ k ∈ Finset.range n, (u k - L)|
      ≤ (1 / (n : ℝ)) *
          (|∑ k ∈ Finset.range N, (u k - L)| + |∑ k ∈ Finset.Ico N n, (u k - L)|) := by
        rw [hsplit]; gcongr; exact abs_add_le _ _
    _ ≤ (1 / (n : ℝ)) * (S + ((n - N : ℕ) : ℝ) * (ε / 2)) := by gcongr
    _ = (1 / (n : ℝ)) * S + (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Entropy rate as expected limiting conditional information**: for a measure-preserving
transformation $T$ on a probability space and a measurable finite partition $P$,
$\int I_\mu(P \mid \bigvee_n \mathcal{F}_n(T, P))\,d\mu = h_\mu(T, P)$. -/
theorem MeasurePreserving.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∫ ω, condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P ω ∂μ =
      dynamicalPartitionEntropy T μ P := by
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (condInfoFun (futureSigma T P n) μ P ω)
  have hM_meas : Measurable M :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable n))
  have hM_lt_top : ∀ᵐ ω ∂μ, M ω < ⊤ :=
    ae_lt_top hM_meas (lintegral_sup_condInfoFun_lt_top hT.measurable hP).ne
  have hM_int : Integrable (fun ω ↦ (M ω).toReal) μ :=
    integrable_sup_condInfoFun hT.measurable hP
  have hdom : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖condInfoFun (futureSigma T P n) μ P ω‖ ≤ (M ω).toReal := by
    intro n
    filter_upwards [hM_lt_top] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (condInfoFun_nonneg _ μ P ω),
      ← ENNReal.toReal_ofReal (condInfoFun_nonneg _ μ P ω)]
    exact ENNReal.toReal_mono hω.ne
      (le_iSup (fun k ↦ ENNReal.ofReal (condInfoFun (futureSigma T P k) μ P ω)) n)
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω, condInfoFun (futureSigma T P n) μ P ω ∂μ) atTop
      (𝓝 (∫ ω, condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ (M ω).toReal)
      (fun n ↦
        (measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable n)).aestronglyMeasurable)
      hM_int hdom (ae_tendsto_condInfoFun_futureSigma hT.measurable hP)
  have hces := tendsto_cesaro_of_tendsto hlim_int
  have hent := hT.tendsto_partitionEntropy_div hP
  have hseq_eq : ∀ n : ℕ,
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, ∫ ω, condInfoFun (futureSigma T P k) μ P ω ∂μ =
        partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ) := fun n ↦ by
    rw [← integral_infoFun_eq_partitionEntropy μ
      (fun _ hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC),
      integral_congr_ae (hT.infoFun_dynamicalRefinement_ae_eq hP n),
      integral_finsetSum (Finset.range n) (f := fun k ω ↦
        condInfoFun (futureSigma T P (n - 1 - k)) μ P (T^[k] ω)) fun k _ ↦
        (hT.iterate k).integrable_comp_of_integrable (hM_int.mono'
          (measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable _)).aestronglyMeasurable
          (hdom _))]
    have hcomp (k : ℕ) :
        ∫ ω, condInfoFun (futureSigma T P (n - 1 - k)) μ P (T^[k] ω) ∂μ =
          ∫ ω, condInfoFun (futureSigma T P (n - 1 - k)) μ P ω ∂μ := by
      have hmpk := hT.iterate k
      have hm : AEStronglyMeasurable (condInfoFun (futureSigma T P (n - 1 - k)) μ P)
          (μ.map (T^[k])) :=
        hmpk.map_eq.symm ▸
          (measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable _)).aestronglyMeasurable
      rw [← integral_map hmpk.aemeasurable hm, hmpk.map_eq]
    simp_rw [hcomp]
    rw [one_div, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    congr 1
    exact (Finset.sum_range_reflect (fun k ↦ ∫ ω, condInfoFun (futureSigma T P k) μ P ω ∂μ) n).symm
  exact tendsto_nhds_unique (hces.congr hseq_eq) hent

/-- **Shannon–McMillan–Breiman Theorem (almost-everywhere form)**: for any measure-preserving
transformation $T$ of a probability space and measurable finite partition $P$,
$\frac{1}{n} I_\mu(P_T^{(n)})(\omega) \to
\mu[I_\mu(P \mid \bigvee_k \mathcal{F}_k(T, P)) \mid \mathcal{I}_T](\omega)$ for $\mu$-almost
every $\omega$. -/
theorem MeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_div
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω) atTop
      (𝓝 (μ[condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P | MeasurableSpace.invariants T] ω)) := by
  let f : ℕ → Ω → ℝ := fun n ↦ condInfoFun (futureSigma T P n) μ P
  let fInf : Ω → ℝ := condInfoFun (⨆ n : ℕ, futureSigma T P n) μ P
  let M : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (f n ω)
  have hM_meas : Measurable M :=
    Measurable.iSup fun n ↦ ENNReal.measurable_ofReal.comp
      (measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable n))
  have hM_lt_top : ∀ᵐ ω ∂μ, M ω < ⊤ :=
    ae_lt_top hM_meas (lintegral_sup_condInfoFun_lt_top hT.measurable hP).ne
  have hM_int : Integrable (fun ω ↦ (M ω).toReal) μ :=
    integrable_sup_condInfoFun hT.measurable hP
  have hfInf_int : Integrable fInf μ := integrable_condInfoFun_iSup hT.measurable hP
  have hfInf_meas : Measurable fInf :=
    measurable_condInfoFun μ hP (iSup_le (futureSigma_le hP hT.measurable))
  have hf_meas : ∀ n : ℕ, Measurable (f n) :=
    fun n ↦ measurable_condInfoFun μ hP (futureSigma_le hP hT.measurable n)
  let gEnn : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ m : ℕ, ENNReal.ofReal |f (N + m) ω - fInf ω|
  let g : ℕ → Ω → ℝ := fun N ω ↦ (gEnn N ω).toReal
  have hgEnn_meas (N : ℕ) : Measurable (gEnn N) :=
    Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hf_meas (N + m)).sub hfInf_meas))
  have hg_meas (N : ℕ) : Measurable (g N) := ENNReal.measurable_toReal.comp (hgEnn_meas N)
  have hgEnn_le (N : ℕ) : ∀ ω : Ω, gEnn N ω ≤ M ω + ENNReal.ofReal (fInf ω) := fun ω ↦
    iSup_le fun m ↦ by
      calc ENNReal.ofReal |f (N + m) ω - fInf ω|
          ≤ ENNReal.ofReal (f (N + m) ω + fInf ω) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := condInfoFun_nonneg (futureSigma T P (N + m)) μ P ω
            have h2 := condInfoFun_nonneg (⨆ k : ℕ, futureSigma T P k) μ P ω
            rw [abs_le]; constructor <;> linarith
        _ = ENNReal.ofReal (f (N + m) ω) + ENNReal.ofReal (fInf ω) :=
            ENNReal.ofReal_add (condInfoFun_nonneg _ _ _ _) (condInfoFun_nonneg _ _ _ _)
        _ ≤ M ω + ENNReal.ofReal (fInf ω) :=
            add_le_add (le_iSup (fun k ↦ ENNReal.ofReal (f k ω)) (N + m)) le_rfl
  have hgEnn_lt_top (N : ℕ) : ∀ᵐ ω ∂μ, gEnn N ω < ⊤ := by
    filter_upwards [hM_lt_top] with ω hω
    exact (hgEnn_le N ω).trans_lt (ENNReal.add_lt_top.mpr ⟨hω, ENNReal.ofReal_lt_top⟩)
  have hg_bound (N : ℕ) : ∀ᵐ ω ∂μ, ‖g N ω‖ ≤ (M ω).toReal + fInf ω := by
    filter_upwards [hM_lt_top] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsum_top : M ω + ENNReal.ofReal (fInf ω) ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨hω, ENNReal.ofReal_lt_top⟩).ne
    calc (gEnn N ω).toReal
        ≤ (M ω + ENNReal.ofReal (fInf ω)).toReal := ENNReal.toReal_mono hsum_top (hgEnn_le N ω)
      _ = (M ω).toReal + fInf ω := by
          rw [ENNReal.toReal_add hω.ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (condInfoFun_nonneg _ _ _ _)]
  have hg_int (N : ℕ) : Integrable (g N) μ :=
    (hM_int.add hfInf_int).mono' (hg_meas N).aestronglyMeasurable (hg_bound N)
  have hg_tendsto_zero : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ g N ω) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_condInfoFun_futureSigma hT.measurable hP, hM_lt_top] with ω hω _
    rw [Metric.tendsto_atTop] at hω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : gEnn n ω ≤ ENNReal.ofReal (ε / 2) :=
      iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (by
        simpa [Real.dist_eq] using (hN (n + m) (by omega)).le)
    have htr : (gEnn n ω).toReal ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hle
    linarith
  have hg_int_zero : Tendsto (fun N : ℕ ↦ ∫ ω, g N ω ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun ω ↦ (M ω).toReal + fInf ω)
      (fun N ↦ (hg_meas N).aestronglyMeasurable) (hM_int.add hfInf_int) hg_bound hg_tendsto_zero
    simpa only [integral_zero] using hdom
  have hce_g_zero : ∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N : ℕ, μ[g N | MeasurableSpace.invariants T] ω < ε := by
    suffices hinf0 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ N : ℕ,
        μ[g N | MeasurableSpace.invariants T] ω < 1 / ((k : ℝ) + 1) by
      filter_upwards [hinf0] with ω hω ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hω k
      exact ⟨N, hN.trans hk⟩
    rw [ae_all_iff]; intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : Set Ω := {ω : Ω | ∀ N : ℕ, ε ≤ μ[g N | MeasurableSpace.invariants T] ω}
    have hE_zero : μ E = 0 := by
      have hreal : μ.real E = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) measureReal_nonneg
        rw [zero_add]
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_int_zero (ε * δ) (mul_pos hε hδ)
        have hN_lt : ∫ ω, g N ω ∂μ < ε * δ := by
          have := hN N le_rfl
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at this
          exact this
        have hmarkov : ε * μ.real E ≤ ∫ ω, μ[g N | MeasurableSpace.invariants T] ω ∂μ := by
          have hsub : E ⊆ {ω : Ω | ε ≤ μ[g N | MeasurableSpace.invariants T] ω} := fun ω hω ↦ hω N
          have hm1 : ENNReal.ofReal ε * μ {ω : Ω | ε ≤ μ[g N | MeasurableSpace.invariants T] ω} ≤
              ∫⁻ ω, ENNReal.ofReal (μ[g N | MeasurableSpace.invariants T] ω) ∂μ := by
            have h := mul_meas_ge_le_lintegral₀
              (integrable_condExp (m := MeasurableSpace.invariants T)
                (μ := μ) (f := g N)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
              (ENNReal.ofReal ε)
            refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _).trans h
            exact ENNReal.ofReal_le_ofReal hω
          have hce_nn : 0 ≤ᵐ[μ] μ[g N | MeasurableSpace.invariants T] :=
            condExp_nonneg (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp hce_nn] at hm1
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            ((mul_le_mul_right (measure_mono hsub) _).trans hm1)
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le, ← measureReal_def,
            ENNReal.toReal_ofReal (integral_nonneg_of_ae hce_nn)] at htr
          exact htr
        rw [integral_condExp (MeasurableSpace.invariants_le T)] at hmarkov
        exact le_of_mul_le_mul_left (hmarkov.trans hN_lt.le) hε
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
      exact hreal.resolve_right (measure_ne_top μ E)
    have haeE : ∀ᵐ ω ∂μ, ω ∉ E := by rw [ae_iff]; simpa using hE_zero
    filter_upwards [haeE] with ω hω
    simpa [E, ε] using hω
  have htel : ∀ᵐ ω ∂μ, ∀ n : ℕ, infoFun μ (P.dynamicalRefinement T n) ω =
      ∑ k ∈ Finset.range n, f (n - 1 - k) (T^[k] ω) :=
    ae_all_iff.mpr fun n ↦ hT.infoFun_dynamicalRefinement_ae_eq hP n
  have hbirk_fInf := hT.ae_tendsto_birkhoffAverage_condExp hfInf_int
  have hbirk_g : ∀ᵐ ω ∂μ, ∀ N : ℕ, Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (g N) n ω) atTop
      (𝓝 (μ[g N | MeasurableSpace.invariants T] ω)) :=
    ae_all_iff.mpr fun N ↦ hT.ae_tendsto_birkhoffAverage_condExp (hg_int N)
  have horb_fin : ∀ᵐ ω ∂μ, ∀ (N k : ℕ), gEnn N (T^[k] ω) < ⊤ :=
    ae_all_iff.mpr fun N ↦ ae_all_iff.mpr fun k ↦
      (hT.iterate k).quasiMeasurePreserving.ae (hgEnn_lt_top N)
  filter_upwards [htel, hbirk_fInf, hbirk_g, hce_g_zero, horb_fin]
    with ω htelω hbirkω hbirk_gω hce_zeroω hfinω
  suffices hdiff : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω -
        birkhoffAverage ℝ T fInf n ω) atTop (𝓝 0) by
    have hadd := hdiff.add hbirkω
    simpa only [zero_add, sub_add_cancel] using hadd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN_lt⟩ := hce_zeroω (ε / 3) (by positivity)
  have hlim_gN := hbirk_gω N
  have hlim_g0 := hbirk_gω 0
  have htail_zero : Tendsto (fun n : ℕ ↦
      birkhoffAverage ℝ T (g 0) n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) ω) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - (N : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub (by omega), sub_div, div_self hn_ne]
    have hshift : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (g 0) (n - N) ω) atTop
        (𝓝 (μ[g 0 | MeasurableSpace.invariants T] ω)) :=
      hlim_g0.comp (tendsto_sub_atTop_nat N)
    simpa only [one_mul, sub_self] using hlim_g0.sub (hratio.mul hshift)
  have hev1 : ∀ᶠ n : ℕ in atTop, birkhoffAverage ℝ T (g N) n ω < 2 * ε / 3 := by
    filter_upwards [hlim_gN.eventually (Iio_mem_nhds (show μ[g N | MeasurableSpace.invariants T] ω <
      2 * ε / 3 by linarith))] with n hn using hn
  have hev2 : ∀ᶠ n : ℕ in atTop,
      birkhoffAverage ℝ T (g 0) n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) ω < ε / 3 := by
    filter_upwards [htail_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))]
      with n hn using hn
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop (N + 1))))
  refine ⟨M₀, fun n hn ↦ ?_⟩
  obtain ⟨h1n, h2n, hnN⟩ := hM₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, htelω n, birkhoffAverage, birkhoffSum, smul_eq_mul, one_div,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hle_sum : |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω))| ≤
      ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsplit : ∑ k ∈ Finset.range n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| =
      (∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)|) +
      ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| :=
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N)).symm
  have hhead_le : ∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
      birkhoffSum T (g N) n ω := by
    have hle1 : ∑ k ∈ Finset.range (n - N), |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
        ∑ k ∈ Finset.range (n - N), g N (T^[k] ω) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : k < n - N := Finset.mem_range.mp hk
      have hidx : n - 1 - k = N + (n - 1 - k - N) := by omega
      rw [hidx, ← ENNReal.toReal_ofReal (abs_nonneg _)]
      exact ENNReal.toReal_mono (hfinω N k).ne
        (le_iSup (fun m ↦ ENNReal.ofReal |f (N + m) (T^[k] ω) - fInf (T^[k] ω)|) (n - 1 - k - N))
    exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le n N)) fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have htail_le : ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
      birkhoffSum T (g 0) n ω - birkhoffSum T (g 0) (n - N) ω := by
    have hle2 : ∑ k ∈ Finset.Ico (n - N) n, |f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω)| ≤
        ∑ k ∈ Finset.Ico (n - N) n, g 0 (T^[k] ω) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← ENNReal.toReal_ofReal (abs_nonneg _)]
      have h0idx : n - 1 - k = 0 + (n - 1 - k) := by omega
      rw [h0idx]
      exact ENNReal.toReal_mono (hfinω 0 k).ne
        (le_iSup (fun m ↦ ENNReal.ofReal |f (0 + m) (T^[k] ω) - fInf (T^[k] ω)|) (n - 1 - k))
    have hico : ∑ k ∈ Finset.Ico (n - N) n, g 0 (T^[k] ω) =
        birkhoffSum T (g 0) n ω - birkhoffSum T (g 0) (n - N) ω := by
      rw [birkhoffSum, birkhoffSum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le n N),
        add_sub_cancel_left]
    exact hle2.trans_eq hico
  have htail_avg : (n : ℝ)⁻¹ * (birkhoffSum T (g 0) n ω - birkhoffSum T (g 0) (n - N) ω) =
      birkhoffAverage ℝ T (g 0) n ω -
        (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) ω := by
    have hnN_ne : ((n - N : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [birkhoffAverage, smul_eq_mul, mul_sub]
    congr 1; field_simp
  calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (f (n - 1 - k) (T^[k] ω) - fInf (T^[k] ω))|
      ≤ (n : ℝ)⁻¹ * (birkhoffSum T (g N) n ω +
          (birkhoffSum T (g 0) n ω - birkhoffSum T (g 0) (n - N) ω)) := by
        gcongr; exact hle_sum.trans (hsplit ▸ add_le_add hhead_le htail_le)
    _ = birkhoffAverage ℝ T (g N) n ω +
        (birkhoffAverage ℝ T (g 0) n ω -
          (((n - N : ℕ) : ℝ) / (n : ℝ)) * birkhoffAverage ℝ T (g 0) (n - N) ω) := by
        rw [mul_add, ← htail_avg]; rfl
    _ < 2 * ε / 3 + ε / 3 := add_lt_add h1n h2n
    _ = ε := by ring

/-- **Shannon–McMillan–Breiman Theorem ($L^1$ convergence form)**: under a measure-preserving
transformation $T$ of a probability space, $\frac{1}{n} I_\mu(P_T^{(n)})$ converges in $L^1(\mu)$
to $\mu[I_\mu(P \mid \bigvee_k \mathcal{F}_k(T, P)) \mid \mathcal{I}_T]$. -/
theorem MeasurePreserving.tendsto_integral_abs_infoFun_dynamicalRefinement_div
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω -
        μ[condInfoFun (⨆ k : ℕ, futureSigma T P k) μ P | MeasurableSpace.invariants T] ω| ∂μ)
      atTop (𝓝 0) := by
  let u : ℕ → Ω → ℝ := fun n ω ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω
  let v : Ω → ℝ :=
    μ[condInfoFun (⨆ k : ℕ, futureSigma T P k) μ P | MeasurableSpace.invariants T]
  have hu_int (n : ℕ) : Integrable (u n) μ :=
    (integrable_infoFun μ fun _ hC ↦
      P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC).const_mul _
  have hv_int : Integrable v μ := integrable_condExp
  have hv_nn : 0 ≤ᵐ[μ] v :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ condInfoFun_nonneg _ μ P _)
  have hmax_int (n : ℕ) : Integrable (fun ω ↦ max 0 (v ω - u n ω)) μ :=
    (integrable_const (0 : ℝ)).sup (hv_int.sub (hu_int n))
  have hpos_tendsto : Tendsto (fun n : ℕ ↦ ∫ ω, max 0 (v ω - u n ω) ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (fun ω ↦ ‖v ω‖)
      (fun n ↦ (hmax_int n).aestronglyMeasurable) hv_int.norm
      (fun n ↦ by
        filter_upwards [hv_nn] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (v ω - u n ω)), Real.norm_eq_abs,
          abs_of_nonneg hω]
        have hun : 0 ≤ u n ω :=
          mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg n))
            (infoFun_nonneg μ (P.dynamicalRefinement T n) ω)
        exact max_le hω (by linarith))
      (by
        filter_upwards [hT.ae_tendsto_infoFun_dynamicalRefinement_div hP] with ω hω
        simpa only [v, u, sub_self, max_self] using
          tendsto_const_nhds.max (tendsto_const_nhds.sub hω))
    simpa only [sub_self, max_self, integral_zero] using hdom
  have hint_u : Tendsto (fun n : ℕ ↦ ∫ ω, u n ω ∂μ) atTop (𝓝 (∫ ω, v ω ∂μ)) := by
    have hv_val : ∫ ω, v ω ∂μ = dynamicalPartitionEntropy T μ P := by
      rw [integral_condExp (MeasurableSpace.invariants_le T),
        hT.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hP]
    rw [hv_val]
    refine (hT.tendsto_partitionEntropy_div hP).congr fun n ↦ ?_
    rw [← integral_infoFun_eq_partitionEntropy μ fun _ hC ↦
      P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n hC,
      div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹, ← one_div, ← integral_const_mul]
  have hcomb : Tendsto (fun n : ℕ ↦
      ((∫ ω, u n ω ∂μ) - ∫ ω, v ω ∂μ) + 2 * ∫ ω, max 0 (v ω - u n ω) ∂μ) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero] using
      (hint_u.sub (tendsto_const_nhds (x := ∫ ω, v ω ∂μ))).add (hpos_tendsto.const_mul 2)
  refine hcomb.congr fun n ↦ ?_
  have hsub_int : Integrable (fun ω ↦ u n ω - v ω) μ := (hu_int n).sub hv_int
  rw [← integral_sub (hu_int n) hv_int, ← integral_const_mul,
    ← integral_add hsub_int ((hmax_int n).const_mul 2)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [u, v]
  rcases le_total (u n ω) (v ω) with hle | hle
  · rw [max_eq_right (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · rw [max_eq_left (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr hle)]; ring

/-- **Ergodic Shannon–McMillan–Breiman Theorem (almost-everywhere form)**: for an ergodic
transformation $T$ of a probability space and a measurable finite partition $P$,
$\frac{1}{n} I_\mu(P_T^{(n)})(\omega) \to h_\mu(T, P)$ for $\mu$-almost every $\omega$. -/
theorem _root_.Ergodic.ae_tendsto_infoFun_dynamicalRefinement_div [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω) atTop
      (𝓝 (dynamicalPartitionEntropy T μ P)) := by
  let fInf : Ω → ℝ := condInfoFun (⨆ k : ℕ, futureSigma T P k) μ P
  have hfInf_int : Integrable fInf μ := integrable_condInfoFun_iSup hT.measurable hP
  have hce_eq : μ[fInf | MeasurableSpace.invariants T] =ᵐ[μ]
      fun _ ↦ dynamicalPartitionEntropy T μ P := by
    filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hfInf_int,
      hT.ae_tendsto_birkhoffAverage_integral hfInf_int] with ω h1 h2
    rw [tendsto_nhds_unique h1 h2,
      hT.toMeasurePreserving.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hP]
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_infoFun_dynamicalRefinement_div hP, hce_eq]
    with ω hω hce
  rwa [hce] at hω

/-- **Ergodic Shannon–McMillan–Breiman Theorem ($L^1$ form)**: for an ergodic transformation $T$ of
a probability space and a measurable finite partition $P$,
$\int \bigl|\frac{1}{n} I_\mu(P_T^{(n)})(\omega) - h_\mu(T, P)\bigr|\,d\mu(\omega) \to 0$. -/
theorem _root_.Ergodic.tendsto_integral_abs_infoFun_dynamicalRefinement_div [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) ω -
        dynamicalPartitionEntropy T μ P| ∂μ) atTop (𝓝 0) := by
  let fInf : Ω → ℝ := condInfoFun (⨆ k : ℕ, futureSigma T P k) μ P
  have hfInf_int : Integrable fInf μ := integrable_condInfoFun_iSup hT.measurable hP
  have hce_eq : μ[fInf | MeasurableSpace.invariants T] =ᵐ[μ]
      fun _ ↦ dynamicalPartitionEntropy T μ P := by
    filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hfInf_int,
      hT.ae_tendsto_birkhoffAverage_integral hfInf_int] with ω h1 h2
    rw [tendsto_nhds_unique h1 h2,
      hT.toMeasurePreserving.integral_condInfoFun_iSup_eq_dynamicalPartitionEntropy hP]
  refine (hT.toMeasurePreserving.tendsto_integral_abs_infoFun_dynamicalRefinement_div hP).congr
    fun n ↦ integral_congr_ae ?_
  filter_upwards [hce_eq] with ω hω using by rw [hω]

end ShannonMcMillanBreiman

section Witnesses

/-- Nontrivial separation witnesses for the Shannon–McMillan–Breiman limit:
(i) on the nontrivial probability space `Bool` with the uniform probability measure and identity
map, the discrete partition has positive information `Real.log 2` yet dynamical entropy `0`, and
(ii) on `ℕ → Bool` with the uniform Bernoulli shift, the coordinate partition has strictly positive
dynamical entropy `Real.log 2 > 0`. -/
theorem exists_nontrivial_infoFun_dynamicalRefinement_zero_and_pos :
    (∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (μ : Measure X)
        (_ : IsProbabilityMeasure μ) (T : X → X) (P : Finpartition (Set.univ : Set X)),
        MeasurePreserving T μ μ ∧ (∀ A ∈ P.parts, MeasurableSet A) ∧
          (∀ x, infoFun μ P x = Real.log 2) ∧ dynamicalPartitionEntropy T μ P = 0) ∧
    (∃ (Y : Type) (_ : Nontrivial Y) (_ : MeasurableSpace Y) (ν : Measure Y)
        (_ : IsProbabilityMeasure ν) (S : Y → Y) (Q : Finpartition (Set.univ : Set Y)),
        MeasurePreserving S ν ν ∧ (∀ A ∈ Q.parts, MeasurableSet A) ∧
          0 < dynamicalPartitionEntropy S ν Q) := by
  constructor
  · let p : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    have hp : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let P : Finpartition (Set.univ : Set Bool) := Finpartition.ofFibers id
    refine ⟨Bool, inferInstance, inferInstance, p, hp, id, P, MeasurePreserving.id p,
      fun _ _ ↦ MeasurableSet.of_discrete, fun b ↦ ?_, dynamicalPartitionEntropy_id P⟩
    have hmem : ({b} : Set Bool) ∈ P.parts := Finpartition.mem_ofFibers_parts.mpr ⟨b, rfl⟩
    rw [infoFun_apply_of_mem p hmem (Set.mem_singleton b)]
    have hprob : p.real {b} = (2 : ℝ)⁻¹ := by
      rw [Measure.real, ProbabilityTheory.uniformOn_univ, Measure.count_singleton b,
        ENNReal.toReal_div, ENNReal.toReal_one]
      simp [one_div]
    rw [hprob, Real.log_inv, neg_neg]
  · let p : Measure Bool := ProbabilityTheory.uniformOn Set.univ
    have hp : IsProbabilityMeasure p :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ p
    let S : (ℕ → Bool) → (ℕ → Bool) := TauCeti.Probability.shift Bool
    let Q : Finpartition (Set.univ : Set (ℕ → Bool)) := Finpartition.ofFibers fun ω ↦ ω 0
    have hS : MeasurePreserving S ν ν := measurePreserving_shift_infinitePi p
    have hQ : ∀ A ∈ Q.parts, MeasurableSet A := fun _ hA ↦
      Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0) hA
    have hKS : kolmogorovSinaiEntropy S ν = ENNReal.ofReal (Real.log 2) :=
      kolmogorovSinaiEntropy_shift_bool_uniform
    have hgen : kolmogorovSinaiEntropy S ν = ENNReal.ofReal (dynamicalPartitionEntropy S ν Q) := by
      refine hS.kolmogorovSinaiEntropy_eq_of_generateFrom_eq ?_
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
      · change MeasurableSpace.pi ≤ _
        refine iSup_le fun j ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
        change MeasurableSet[MeasurableSpace.generateFrom
          (⋃ k : ℕ, ((Q.preimage (S^[k])).parts : Set (Set (ℕ → Bool))))]
          ((fun ω : ℕ → Bool ↦ ω j) ⁻¹' s)
        have hpre : (fun ω : ℕ → Bool ↦ ω j) ⁻¹' s =
            ⋃ b ∈ s, (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {b} := by
          ext ω; simp
        rw [hpre]
        refine MeasurableSet.biUnion (Set.to_countable s) fun b _ ↦ ?_
        have hshift : ∀ (m : ℕ) (ω : ℕ → Bool) (k : ℕ), S^[m] ω k = ω (k + m) := by
          intro m
          induction m with
          | zero => intro ω k; simp
          | succ m ih =>
            intro ω k
            rw [Function.iterate_succ_apply']
            dsimp only [S]
            rw [TauCeti.Probability.shift_apply, ih]
            congr 1; omega
        have hmem : (fun ω : ℕ → Bool ↦ ω j) ⁻¹' {b} ∈ (Q.preimage (S^[j])).parts := by
          rw [Finpartition.mem_parts_preimage_iff]
          refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ b, rfl⟩,
            (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b},
            Finpartition.mem_ofFibers_parts.mpr ⟨fun _ ↦ b, rfl⟩, ?_⟩
          ext ω; simp [hshift]
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
        exact Finpartition.measurableSet_of_mem_preimage hQ (hS.measurable.iterate j) hj
    refine ⟨ℕ → Bool, inferInstance, inferInstance, ν, inferInstance, S, Q, hS, hQ, ?_⟩
    have heq : dynamicalPartitionEntropy S ν Q = Real.log 2 := by
      rw [hKS] at hgen
      exact ((ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg (by norm_num))
        (dynamicalPartitionEntropy_nonneg S Q)).mp hgen).symm
    rw [heq]; exact Real.log_pos (by norm_num)

end Witnesses

end MeasureTheory
