module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Independence.Conditional

/-!
# Rate–Distortion, Information Bottleneck, and Discrete Markov Chains

Three-variable discrete Markov chains (`IsMarkovTriple`), their equivalence with vanishing
conditional mutual information and `ProbabilityTheory.CondIndepFun`, data-processing inequalities,
the Information Bottleneck expected conditional Kullback–Leibler distortion identity, Barber–Agakov
variational cross-entropy decomposition, and concrete non-vacuity witnesses on `Bool`.

## Main declarations

- `IsMarkovTriple`, `isMarkovTriple_def`, `isMarkovTriple_iff`, `isMarkovTriple_symm`,
  `isMarkovTriple_iff_condMutualInfoRVReal_eq_zero`, `isMarkovTriple_comp_right`,
  `isMarkovTriple_comp_left`, `condIndepFun_iff_isMarkovTriple`,
  `toReal_mutualInfoRV_le_of_isMarkovTriple`, `toReal_mutualInfoRV_le_of_isMarkovTriple_right`,
  `mutualInfoRV_le_of_isMarkovTriple`.
- `condProbRV`, `condProbRV_def`, `condProbRV_nonneg`, `sum_condProbRV_eq_one`,
  `mul_condProbRV_eq_joint`, `expectedCondKLDiv`, `expectedCondKLDiv_def`,
  `expectedCondKLDiv_eq_condMutualInfoRVReal`, `expectedCondKLDiv_eq_sub_mutualInfoRV`,
  `expectedCondKLDiv_nonneg`.
- `expectedLogCondRV`, `expectedLogCondRV_def`,
  `neg_expectedLogCondRV_eq_condKL_add_condEntropy`,
  `shannonEntropyRVReal_add_expectedLogCondRV_le_mutualInfoRV`,
  `shannonEntropyRVReal_add_expectedLogCondRV_eq_mutualInfoRV`.
- `exists_bool_isMarkovTriple_and_non_markov`.

## References

* Fangfang Liu, Wanjie Tong, Yang Yang, Zhengfen Sun, Caili Guo, *Task-Oriented Image Semantic
  Communication Based on Rate-Distortion Theory*, arXiv:2201.10929 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section MarkovTriples

variable {Ω ιX ιM ιZ : Type*} [MeasurableSpace Ω]

/-- Three random variables `X`, `M`, `Z` form a discrete Markov triple `X - M - Z` under `P`
when `P(X = x, M = m, Z = z) * P(M = m) = P(X = x, M = m) * P(M = m, Z = z)` for all values. -/
def IsMarkovTriple (X : Ω → ιX) (M : Ω → ιM) (Z : Ω → ιZ) (P : Measure Ω) : Prop :=
  ∀ (x : ιX) (m : ιM) (z : ιZ),
    P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} * P.real {ω | M ω = m} =
      P.real {ω | X ω = x ∧ M ω = m} * P.real {ω | M ω = m ∧ Z ω = z}

/-- Definitional unfolding of `IsMarkovTriple`. -/
lemma isMarkovTriple_def (X : Ω → ιX) (M : Ω → ιM) (Z : Ω → ιZ) (P : Measure Ω) :
    IsMarkovTriple X M Z P = ∀ (x : ιX) (m : ιM) (z : ιZ),
      P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} * P.real {ω | M ω = m} =
        P.real {ω | X ω = x ∧ M ω = m} * P.real {ω | M ω = m ∧ Z ω = z} := by
  unfold IsMarkovTriple; rfl

/-- Characterization of `IsMarkovTriple` via joint and marginal event probabilities. -/
@[simp, grind =]
theorem isMarkovTriple_iff (X : Ω → ιX) (M : Ω → ιM) (Z : Ω → ιZ) (P : Measure Ω) :
    IsMarkovTriple X M Z P ↔ ∀ (x : ιX) (m : ιM) (z : ιZ),
      P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} * P.real {ω | M ω = m} =
        P.real {ω | X ω = x ∧ M ω = m} * P.real {ω | M ω = m ∧ Z ω = z} := by
  rw [isMarkovTriple_def]

/-- Symmetry of the Markov chain condition: `X - M - Z` implies `Z - M - X`. -/
@[symm]
theorem isMarkovTriple_symm {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ} {P : Measure Ω}
    (h : IsMarkovTriple X M Z P) : IsMarkovTriple Z M X P := by
  intro z m x
  have h1 : {ω | Z ω = z ∧ M ω = m ∧ X ω = x} = {ω | X ω = x ∧ M ω = m ∧ Z ω = z} := by
    ext ω; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩, fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩⟩
  rw [h1, show {ω | Z ω = z ∧ M ω = m} = {ω | M ω = m ∧ Z ω = z} by ext ω; exact and_comm,
    show {ω | M ω = m ∧ X ω = x} = {ω | X ω = x ∧ M ω = m} by ext ω; exact and_comm,
    mul_comm (P.real {ω | M ω = m ∧ Z ω = z})]
  exact h x m z

/-- Equivalence between `IsMarkovTriple X M Z P` and `IsMarkovTriple Z M X P`. -/
theorem isMarkovTriple_comm (X : Ω → ιX) (M : Ω → ιM) (Z : Ω → ιZ) (P : Measure Ω) :
    IsMarkovTriple X M Z P ↔ IsMarkovTriple Z M X P := ⟨isMarkovTriple_symm, isMarkovTriple_symm⟩

/-- Deterministic post-processing of the middle variable on the right forms `X - M - (f ∘ M)`. -/
theorem isMarkovTriple_comp_right (X : Ω → ιX) (M : Ω → ιM) (f : ιM → ιZ) (P : Measure Ω) :
    IsMarkovTriple X M (f ∘ M) P := by
  intro x m z; by_cases hm : f m = z
  · have h1 : {ω | X ω = x ∧ M ω = m ∧ (f ∘ M) ω = z} = {ω | X ω = x ∧ M ω = m} := by
      ext ω; simp only [mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨a, b, _⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b, b ▸ hm⟩⟩
    have h2 : {ω | M ω = m ∧ (f ∘ M) ω = z} = {ω | M ω = m} := by
      ext ω; simp only [mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨a, _⟩ ↦ a, fun a ↦ ⟨a, a ▸ hm⟩⟩
    rw [h1, h2]
  · have h1 : {ω | X ω = x ∧ M ω = m ∧ (f ∘ M) ω = z} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, Function.comp_apply, mem_empty_iff_false, iff_false]
      rintro ⟨_, rfl, rfl⟩; exact hm rfl
    have h2 : {ω | M ω = m ∧ (f ∘ M) ω = z} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, Function.comp_apply, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩; exact hm rfl
    rw [h1, h2, measureReal_empty, zero_mul, mul_zero]

/-- Deterministic post-processing of the middle variable on the left forms `(f ∘ M) - M - Z`. -/
theorem isMarkovTriple_comp_left (f : ιM → ιX) (M : Ω → ιM) (Z : Ω → ιZ) (P : Measure Ω) :
    IsMarkovTriple (f ∘ M) M Z P := isMarkovTriple_symm (isMarkovTriple_comp_right Z M f P)

private lemma measureReal_mono_of_subset {s t : Set Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hst : s ⊆ t) : P.real s ≤ P.real t := measureReal_mono hst (measure_ne_top P t)

private lemma measureReal_eq_zero_of_subset {s t : Set Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hst : s ⊆ t) (ht : P.real t = 0) : P.real s = 0 :=
  le_antisymm ((measureReal_mono_of_subset hst).trans_eq ht) measureReal_nonneg

private lemma measureReal_biUnion_finset_eq {ι : Type*} (F : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ F, MeasurableSet (A i)) (hdisj : (F : Set ι).PairwiseDisjoint A)
    (P : Measure Ω) [IsFiniteMeasure P] : P.real (⋃ i ∈ F, A i) = ∑ i ∈ F, P.real (A i) := by
  classical
  rw [Measure.real, measure_biUnion_finset hdisj hA,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P (A i))]; rfl

private lemma measureReal_inter_preimage_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (U : Ω → α) (hU : Measurable U) (F : Finset α)
    (B : Set Ω) (hB : MeasurableSet B) (P : Measure Ω) [IsFiniteMeasure P] :
    P.real (B ∩ U ⁻¹' (F : Set α)) = ∑ a ∈ F, P.real (B ∩ U ⁻¹' {a}) := by
  have hset : B ∩ U ⁻¹' (F : Set α) = ⋃ a ∈ F, (B ∩ U ⁻¹' {a}) := by
    ext ω; simp only [mem_inter_iff, mem_preimage, Finset.mem_coe, mem_iUnion, mem_singleton_iff]
    exact ⟨fun ⟨hb, ha⟩ ↦ ⟨U ω, ha, hb, rfl⟩, fun ⟨a, ha, hb, heq⟩ ↦ ⟨hb, heq ▸ ha⟩⟩
  have hdisj : (F : Set α).PairwiseDisjoint (fun a ↦ B ∩ U ⁻¹' {a}) := fun a₁ _ a₂ _ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro ω h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hset]; exact measureReal_biUnion_finset_eq F _
    (fun a _ ↦ hB.inter (hU (measurableSet_singleton a))) hdisj P

private lemma measureReal_inter_preimage_pair {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (U : Ω → α) (V : Ω → β) (hU : Measurable U) (hV : Measurable V) (FX : Finset α)
    (FZ : Finset β) (C : Set Ω) (hC : MeasurableSet C) (P : Measure Ω) [IsFiniteMeasure P] :
    P.real ((U ⁻¹' (FX : Set α) ∩ V ⁻¹' (FZ : Set β)) ∩ C) =
      ∑ a ∈ FX, ∑ b ∈ FZ, P.real {ω | U ω = a ∧ ω ∈ C ∧ V ω = b} := by
  have h1 : (U ⁻¹' (FX : Set α) ∩ V ⁻¹' (FZ : Set β)) ∩ C =
      (C ∩ V ⁻¹' (FZ : Set β)) ∩ U ⁻¹' (FX : Set α) := by
    ext ω; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨c, b⟩, a⟩, fun ⟨⟨c, b⟩, a⟩ ↦ ⟨⟨a, b⟩, c⟩⟩
  rw [h1, measureReal_inter_preimage_finset U hU FX _ (hC.inter (hV (Finset.measurableSet FZ))) P]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (C ∩ V ⁻¹' (FZ : Set β)) ∩ U ⁻¹' {a} = (C ∩ U ⁻¹' {a}) ∩ V ⁻¹' (FZ : Set β) := by
    ext ω; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩
  rw [h2, measureReal_inter_preimage_finset V hV FZ _ (hC.inter (hU (measurableSet_singleton a))) P]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 2; ext ω
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨b, a, c⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨b, a⟩, c⟩⟩

private lemma sum_measureReal_and_eq {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (A : Ω → α) (B : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (b : β) :
    (∑ a : α, P.real {ω | A ω = a ∧ B ω = b}) = P.real {ω | B ω = b} := by
  let ρ : Measure (α × β) := P.map fun ω ↦ (A ω, B ω)
  have hAB : AEMeasurable (fun ω ↦ (A ω, B ω)) P := hA.prodMk hB
  have hterm : ∀ a : α, P.real {ω | A ω = a ∧ B ω = b} = ρ.real {(a, b)} := fun a ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hAB (measurableSet_singleton _)]
    congr 2; ext ω; simp
  have hsnd : ρ.snd.real {b} = P.real {ω | B ω = b} := by
    rw [Measure.snd_map_prodMk₀ hA hB, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hB (measurableSet_singleton b)]; rfl
  have hsum : ρ.snd.real {b} = ∑ a : α, ρ.real {(a, b)} := by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton b),
      show Prod.snd ⁻¹' ({b} : Set β) =
        ((Finset.univ ×ˢ ({b} : Finset β) : Finset (α × β)) : Set (α × β)) by
          ext ⟨x, y⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ρ _)]; rfl
  simp_rw [hterm, ← hsum, hsnd]

/-- Deterministic post-processing of the right variable preserves the Markov triple property. -/
theorem IsMarkovTriple.comp_right {ιZ' : Type*} [Finite ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : Measurable X) (hM : Measurable M) (hZ : Measurable Z)
    (h : IsMarkovTriple X M Z P) (g : ιZ → ιZ') : IsMarkovTriple X M (g ∘ Z) P := by
  classical
  let _ : Fintype ιZ := Fintype.ofFinite ιZ
  intro x m z'; let F : Finset ιZ := Finset.univ.filter (fun z ↦ g z = z')
  have h1 : P.real {ω | X ω = x ∧ M ω = m ∧ (g ∘ Z) ω = z'} =
      ∑ z ∈ F, P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} := by
    rw [show {ω | X ω = x ∧ M ω = m ∧ (g ∘ Z) ω = z'} =
        (X ⁻¹' {x} ∩ M ⁻¹' {m}) ∩ Z ⁻¹' (F : Set ιZ) by ext ω; simp [F, and_assoc],
      measureReal_inter_preimage_finset Z hZ F _
        ((hX (measurableSet_singleton x)).inter (hM (measurableSet_singleton m))) P]
    exact Finset.sum_congr rfl fun z _ ↦ by congr 2; ext ω; simp [and_assoc]
  have h2 : P.real {ω | M ω = m ∧ (g ∘ Z) ω = z'} = ∑ z ∈ F, P.real {ω | M ω = m ∧ Z ω = z} := by
    rw [show {ω | M ω = m ∧ (g ∘ Z) ω = z'} = M ⁻¹' {m} ∩ Z ⁻¹' (F : Set ιZ) by ext ω; simp [F],
      measureReal_inter_preimage_finset Z hZ F _ (hM (measurableSet_singleton m)) P]; rfl
  rw [h1, h2, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ h x m z

/-- Deterministic post-processing of the left variable preserves the Markov triple property. -/
theorem IsMarkovTriple.comp_left {ιX' : Type*} [Finite ιX]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : Measurable X) (hM : Measurable M) (hZ : Measurable Z)
    (h : IsMarkovTriple X M Z P) (f : ιX → ιX') : IsMarkovTriple (f ∘ X) M Z P :=
  isMarkovTriple_symm ((isMarkovTriple_symm h).comp_right hZ hM hX f)

/-- A triple `(X, M, Z)` forms a Markov chain `X - M - Z` if and only if the conditional mutual
information `condMutualInfoRVReal X Z M P` vanishes. -/
theorem isMarkovTriple_iff_condMutualInfoRVReal_eq_zero [Fintype ιX] [Fintype ιM] [Fintype ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hM : AEMeasurable M P)
    (hZ : AEMeasurable Z P) : IsMarkovTriple X M Z P ↔ condMutualInfoRVReal X Z M P = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff hX hZ hM, isMarkovTriple_iff]
  refine forall_congr' fun x ↦ forall_comm.trans (forall_congr' fun z ↦ forall_congr' fun m ↦ ?_)
  have h1 : X ⁻¹' {x} ∩ (Z ⁻¹' {z} ∩ M ⁻¹' {m}) = {ω | X ω = x ∧ M ω = m ∧ Z ω = z} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩⟩
  have h4 : Z ⁻¹' {z} ∩ M ⁻¹' {m} = {ω | M ω = m ∧ Z ω = z} := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]; exact and_comm
  rw [h1, show X ⁻¹' {x} ∩ M ⁻¹' {m} = {ω | X ω = x ∧ M ω = m} from rfl, h4,
    show M ⁻¹' {m} = {ω | M ω = m} from rfl]

private lemma condExp_preimage_ae_eq [Finite ιM] [MeasurableSpace ιM]
    [MeasurableSingletonClass ιM] {M : Ω → ιM} {P : Measure Ω} [IsFiniteMeasure P]
    (hM : Measurable M) {A : Set Ω} (hA : MeasurableSet A) :
    P⟦A | MeasurableSpace.comap M inferInstance⟧ =ᵐ[P]
      fun ω ↦ P.real (A ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω}) := by
  classical
  let _ : Fintype ιM := Fintype.ofFinite ιM
  let g : Ω → ℝ := fun ω ↦ P.real (A ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω})
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap M inferInstance] g :=
    (Measurable.of_discrete (f := fun m : ιM ↦ P.real (A ∩ M ⁻¹' {m}) / P.real (M ⁻¹' {m}))).comp
      (measurable_iff_comap_le.2 le_rfl) |>.stronglyMeasurable
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_sm.mono hM.comap_le).aestronglyMeasurable
      (∑ m : ιM, |P.real (A ∩ M ⁻¹' {m}) / P.real (M ⁻¹' {m})|) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (f := fun m : ιM ↦ |P.real (A ∩ M ⁻¹' {m}) / P.real (M ⁻¹' {m})|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (M ω)))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hM.comap_le
    ((integrable_indicator_iff hA).2 integrableOn_const)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hms _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  obtain ⟨B, -, rfl⟩ := hms; let F : Finset ιM := Finset.univ.filter (· ∈ B)
  have hs_eq : M ⁻¹' B = ⋃ m ∈ F, M ⁻¹' {m} := by
    ext ω; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_singleton_iff, F]; exact ⟨fun h ↦ ⟨M ω, h, rfl⟩, fun ⟨m, hm, heq⟩ ↦ heq ▸ hm⟩
  have hdisj : (F : Set ιM).PairwiseDisjoint (fun m ↦ M ⁻¹' {m}) := fun m₁ _ m₂ _ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  rw [hs_eq, integral_biUnion_finset F (fun m _ ↦ hM (measurableSet_singleton m)) hdisj
    (fun _ _ ↦ hg_int.integrableOn)]
  have hpiece : ∀ m ∈ F, ∫ ω in M ⁻¹' {m}, g ω ∂P = P.real (A ∩ M ⁻¹' {m}) := fun m _ ↦ by
    have hcongr : ∫ ω in M ⁻¹' {m}, g ω ∂P =
        ∫ _ in M ⁻¹' {m}, (P.real (A ∩ M ⁻¹' {m}) / P.real (M ⁻¹' {m})) ∂P :=
      setIntegral_congr_fun (hM (measurableSet_singleton m)) fun ω hω ↦ by
        simp only [g, mem_singleton_iff.1 hω]
    rw [hcongr, setIntegral_const, smul_eq_mul]
    change P.real (M ⁻¹' {m}) * (P.real (A ∩ M ⁻¹' {m}) / P.real (M ⁻¹' {m})) = _
    by_cases hm0 : P.real (M ⁻¹' {m}) = 0
    · rw [hm0, zero_mul]; exact (measureReal_eq_zero_of_subset inter_subset_right hm0).symm
    · exact mul_div_cancel₀ _ hm0
  have hinter : A ∩ (⋃ m ∈ F, M ⁻¹' {m}) = A ∩ M ⁻¹' (F : Set ιM) := by ext ω; simp [F]
  rw [Finset.sum_congr rfl hpiece, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  change _ = (P.restrict (⋃ m ∈ F, M ⁻¹' {m})).real A
  rw [Measure.real, Measure.restrict_apply hA, ← Measure.real, hinter]
  exact (measureReal_inter_preimage_finset M hM F A hA P).symm

/-- Equivalence between `ProbabilityTheory.CondIndepFun` given `M` and `IsMarkovTriple X M Z P`
on finite measurable singleton spaces when `Ω` is standard Borel. -/
theorem condIndepFun_iff_isMarkovTriple [StandardBorelSpace Ω] [Finite ιX] [Finite ιM]
    [Finite ιZ] [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : Measurable X) (hM : Measurable M) (hZ : Measurable Z) :
    CondIndepFun (MeasurableSpace.comap M inferInstance) hM.comap_le X Z P ↔
      IsMarkovTriple X M Z P := by
  classical
  let _ : Fintype ιX := Fintype.ofFinite ιX; let _ : Fintype ιZ := Fintype.ofFinite ιZ
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ, isMarkovTriple_iff]
  refine ⟨fun h x m z ↦ ?_, fun h s t hs ht ↦ ?_⟩
  · by_cases hm0 : P.real {ω | M ω = m} = 0
    · rw [measureReal_eq_zero_of_subset (s := {ω | X ω = x ∧ M ω = m ∧ Z ω = z})
          (t := {ω | M ω = m}) (fun _ hω ↦ hω.2.1) hm0, hm0,
        measureReal_eq_zero_of_subset (s := {ω | M ω = m ∧ Z ω = z})
          (t := {ω | M ω = m}) (fun _ hω ↦ hω.1) hm0, mul_zero, mul_zero]
    · have hall : ∀ᵐ ω ∂P,
          P.real ((X ⁻¹' {x} ∩ Z ⁻¹' {z}) ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω}) =
            (P.real (X ⁻¹' {x} ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω})) *
              (P.real (Z ⁻¹' {z} ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω})) := by
        filter_upwards [h {x} {z} (measurableSet_singleton x) (measurableSet_singleton z),
          condExp_preimage_ae_eq (P := P) hM
            ((hX (measurableSet_singleton x)).inter (hZ (measurableSet_singleton z))),
          condExp_preimage_ae_eq (P := P) hM (hX (measurableSet_singleton x)),
          condExp_preimage_ae_eq (P := P) hM (hZ (measurableSet_singleton z))] with
          ω hceω h1ω h2ω h3ω; rw [← h1ω, ← h2ω, ← h3ω, hceω]
      have hex : ∃ ω ∈ {ω | M ω = m},
          P.real ((X ⁻¹' {x} ∩ Z ⁻¹' {z}) ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω}) =
            (P.real (X ⁻¹' {x} ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω})) *
              (P.real (Z ⁻¹' {z} ∩ M ⁻¹' {M ω}) / P.real (M ⁻¹' {M ω})) := by
        by_contra hno; push Not at hno
        exact hm0 (by simp [Measure.real, measure_mono_null (fun ω hω ↦ hno ω hω) (ae_iff.1 hall)])
      obtain ⟨ω, hωm, hdiv⟩ := hex; rw [mem_ofPred_eq] at hωm; rw [hωm] at hdiv
      have s1 : (X ⁻¹' {x} ∩ Z ⁻¹' {z}) ∩ M ⁻¹' {m} = {ω | X ω = x ∧ M ω = m ∧ Z ω = z} := by
        ext ω'; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, c⟩, b⟩⟩
      have s3 : Z ⁻¹' {z} ∩ M ⁻¹' {m} = {ω | M ω = m ∧ Z ω = z} := by
        ext ω'; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
        exact and_comm
      rw [s1, s3] at hdiv
      have hdiv' : P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} / P.real {ω | M ω = m} =
          (P.real {ω | X ω = x ∧ M ω = m} / P.real {ω | M ω = m}) *
            (P.real {ω | M ω = m ∧ Z ω = z} / P.real {ω | M ω = m}) := hdiv
      rw [div_mul_div_comm, div_eq_div_iff hm0 (mul_ne_zero hm0 hm0), ← mul_assoc] at hdiv'
      exact mul_right_cancel₀ hm0 hdiv'
  · filter_upwards [condExp_preimage_ae_eq (P := P) hM ((hX hs).inter (hZ ht)),
      condExp_preimage_ae_eq (P := P) hM (hX hs),
      condExp_preimage_ae_eq (P := P) hM (hZ ht)] with ω h1ω h2ω h3ω
    rw [h1ω, h2ω, h3ω]; set m := M ω
    by_cases hm0 : P.real (M ⁻¹' {m}) = 0
    · rw [measureReal_eq_zero_of_subset inter_subset_right hm0,
        measureReal_eq_zero_of_subset inter_subset_right hm0,
        measureReal_eq_zero_of_subset inter_subset_right hm0, zero_div, zero_mul]
    · let FX : Finset ιX := Finset.univ.filter (· ∈ s)
      let FZ : Finset ιZ := Finset.univ.filter (· ∈ t)
      have hsF : X ⁻¹' s = X ⁻¹' (FX : Set ιX) := by ext ω'; simp [FX]
      have htF : Z ⁻¹' t = Z ⁻¹' (FZ : Set ιZ) := by ext ω'; simp [FZ]
      have hsumX : P.real (X ⁻¹' s ∩ M ⁻¹' {m}) = ∑ x ∈ FX, P.real {ω | X ω = x ∧ M ω = m} := by
        rw [hsF, inter_comm]
        exact (measureReal_inter_preimage_finset X hX FX (M ⁻¹' {m})
          (hM (measurableSet_singleton m)) P).trans (Finset.sum_congr rfl fun x _ ↦ by
            congr 2; ext ω'; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff,
              mem_ofPred_eq]; exact and_comm)
      have hsumZ : P.real (Z ⁻¹' t ∩ M ⁻¹' {m}) = ∑ z ∈ FZ, P.real {ω | M ω = m ∧ Z ω = z} := by
        rw [htF, inter_comm]
        exact measureReal_inter_preimage_finset Z hZ FZ (M ⁻¹' {m})
          (hM (measurableSet_singleton m)) P
      have hsumXZ : P.real ((X ⁻¹' s ∩ Z ⁻¹' t) ∩ M ⁻¹' {m}) =
          ∑ x ∈ FX, ∑ z ∈ FZ, P.real {ω | X ω = x ∧ M ω = m ∧ Z ω = z} := by
        rw [hsF, htF]; exact measureReal_inter_preimage_pair X Z hX hZ FX FZ (M ⁻¹' {m})
          (hM (measurableSet_singleton m)) P
      have hmul_eq : P.real ((X ⁻¹' s ∩ Z ⁻¹' t) ∩ M ⁻¹' {m}) * P.real (M ⁻¹' {m}) =
          P.real (X ⁻¹' s ∩ M ⁻¹' {m}) * P.real (Z ⁻¹' t ∩ M ⁻¹' {m}) := by
        rw [hsumXZ, hsumX, hsumZ, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ h x m z
      rw [div_mul_div_comm, div_eq_div_iff hm0 (mul_ne_zero hm0 hm0), ← mul_assoc, hmul_eq,
        mul_assoc]

/-- **Data Processing Inequality** for a discrete Markov triple `X - M - Z`:
`(mutualInfoRV X Z P).toReal ≤ (mutualInfoRV X M P).toReal`. -/
theorem toReal_mutualInfoRV_le_of_isMarkovTriple [Finite ιX] [Finite ιM] [Finite ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hM : AEMeasurable M P)
    (hZ : AEMeasurable Z P) (hmarkov : IsMarkovTriple X M Z P) :
    (mutualInfoRV X Z P).toReal ≤ (mutualInfoRV X M P).toReal := by
  let _ : Fintype ιX := Fintype.ofFinite ιX; let _ : Fintype ιM := Fintype.ofFinite ιM
  let _ : Fintype ιZ := Fintype.ofFinite ιZ
  have hcmi : condMutualInfoRVReal X Z M P = 0 :=
    (isMarkovTriple_iff_condMutualInfoRVReal_eq_zero hX hM hZ).1 hmarkov
  rw [condMutualInfoRVReal_eq_cond_sub hX hZ hM, sub_eq_zero] at hcmi
  have hswap : condEntropyRVReal X (fun ω ↦ (Z ω, M ω)) P =
      condEntropyRVReal X (fun ω ↦ (M ω, Z ω)) P := by
    change condEntropyRVReal X (MeasurableEquiv.prodComm ∘ fun ω ↦ (M ω, Z ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX (hM.prodMk hZ)
  have hle : condEntropyRVReal X M P ≤ condEntropyRVReal X Z P := by
    rw [hcmi, hswap]; exact condEntropyRVReal_prod_right_le hX hM hZ
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hZ,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hM]; linarith

/-- **Right-hand Data Processing Inequality** for a discrete Markov triple `X - M - Z`:
`(mutualInfoRV X Z P).toReal ≤ (mutualInfoRV M Z P).toReal`. -/
theorem toReal_mutualInfoRV_le_of_isMarkovTriple_right [Finite ιX] [Finite ιM] [Finite ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hM : AEMeasurable M P)
    (hZ : AEMeasurable Z P) (hmarkov : IsMarkovTriple X M Z P) :
    (mutualInfoRV X Z P).toReal ≤ (mutualInfoRV M Z P).toReal := by
  rw [mutualInfoRV_comm hX hZ, mutualInfoRV_comm hM hZ]
  exact toReal_mutualInfoRV_le_of_isMarkovTriple hZ hM hX (isMarkovTriple_symm hmarkov)

/-- **Extended-real Data Processing Inequality** for a discrete Markov triple `X - M - Z`:
`mutualInfoRV X Z P ≤ mutualInfoRV X M P`. -/
theorem mutualInfoRV_le_of_isMarkovTriple [Finite ιX] [Finite ιM] [Finite ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hM : AEMeasurable M P)
    (hZ : AEMeasurable Z P) (hmarkov : IsMarkovTriple X M Z P) :
    mutualInfoRV X Z P ≤ mutualInfoRV X M P :=
  (ENNReal.toReal_le_toReal (mutualInfoRV_ne_top_of_fintype X Z P)
    (mutualInfoRV_ne_top_of_fintype X M P)).1
    (toReal_mutualInfoRV_le_of_isMarkovTriple hX hM hZ hmarkov)

/-- **Right-hand extended-real Data Processing Inequality** for `X - M - Z`:
`mutualInfoRV X Z P ≤ mutualInfoRV M Z P`. -/
theorem mutualInfoRV_le_of_isMarkovTriple_right [Finite ιX] [Finite ιM] [Finite ιZ]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιM] [MeasurableSingletonClass ιM]
    [MeasurableSpace ιZ] [MeasurableSingletonClass ιZ] {X : Ω → ιX} {M : Ω → ιM} {Z : Ω → ιZ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hM : AEMeasurable M P)
    (hZ : AEMeasurable Z P) (hmarkov : IsMarkovTriple X M Z P) :
    mutualInfoRV X Z P ≤ mutualInfoRV M Z P :=
  (ENNReal.toReal_le_toReal (mutualInfoRV_ne_top_of_fintype X Z P)
    (mutualInfoRV_ne_top_of_fintype M Z P)).1
    (toReal_mutualInfoRV_le_of_isMarkovTriple_right hX hM hZ hmarkov)

end MarkovTriples

section InformationBottleneck

variable {Ω α β ιX ιXHat ιY : Type*} [MeasurableSpace Ω]

/-- Empirical conditional probability `P(A = a | B = b) = P(A = a, B = b) / P(B = b)`. -/
def condProbRV (A : Ω → α) (B : Ω → β) (P : Measure Ω) (a : α) (b : β) : ℝ :=
  P.real {ω | A ω = a ∧ B ω = b} / P.real {ω | B ω = b}

/-- Definitional unfolding of `condProbRV`. -/
lemma condProbRV_def (A : Ω → α) (B : Ω → β) (P : Measure Ω) (a : α) (b : β) :
    condProbRV A B P a b = P.real {ω | A ω = a ∧ B ω = b} / P.real {ω | B ω = b} := by
  unfold condProbRV; rfl

/-- Conditional probabilities `condProbRV A B P a b` are nonnegative. -/
theorem condProbRV_nonneg (A : Ω → α) (B : Ω → β) (P : Measure Ω) (a : α) (b : β) :
    0 ≤ condProbRV A B P a b := div_nonneg measureReal_nonneg measureReal_nonneg

/-- Multiplying `P(B = b)` by `condProbRV A B P a b` recovers the joint probability. -/
theorem mul_condProbRV_eq_joint (A : Ω → α) (B : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (a : α) (b : β) :
    P.real {ω | B ω = b} * condProbRV A B P a b = P.real {ω | A ω = a ∧ B ω = b} := by
  rw [condProbRV_def]
  by_cases hb : P.real {ω | B ω = b} = 0
  · rw [hb, zero_mul]; exact (measureReal_eq_zero_of_subset (s := {ω | A ω = a ∧ B ω = b})
      (t := {ω | B ω = b}) (fun _ hω ↦ hω.2) hb).symm
  · exact mul_div_cancel₀ _ hb

/-- For any conditioning value `b` with `P(B = b) ≠ 0`, `∑ a, condProbRV A B P a b = 1`. -/
theorem sum_condProbRV_eq_one [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (A : Ω → α) (B : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    {b : β} (hb : P.real {ω | B ω = b} ≠ 0) : (∑ a : α, condProbRV A B P a b) = 1 := by
  simp_rw [condProbRV_def, ← Finset.sum_div, sum_measureReal_and_eq A B P hA hB b]
  exact div_self hb

/-- Information Bottleneck expected conditional Kullback–Leibler distortion
`E_{P(X, XHat)}[D(P(Y | X) || P(Y | XHat))]`. -/
def expectedCondKLDiv [Fintype ιX] [Fintype ιXHat] (X : Ω → ιX) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) [Fintype ιY] (P : Measure Ω) : ℝ :=
  ∑ x : ιX, ∑ xHat : ιXHat, P.real {ω | X ω = x ∧ XHat ω = xHat} *
    discreteKLDiv (fun y ↦ condProbRV Y X P y x) (fun y ↦ condProbRV Y XHat P y xHat)

/-- Definitional unfolding of `expectedCondKLDiv`. -/
lemma expectedCondKLDiv_def [Fintype ιX] [Fintype ιXHat] (X : Ω → ιX) (XHat : Ω → ιXHat)
    (Y : Ω → ιY) [Fintype ιY] (P : Measure Ω) :
    expectedCondKLDiv X XHat Y P = ∑ x : ιX, ∑ xHat : ιXHat,
      P.real {ω | X ω = x ∧ XHat ω = xHat} *
        discreteKLDiv (fun y ↦ condProbRV Y X P y x) (fun y ↦ condProbRV Y XHat P y xHat) := by
  unfold expectedCondKLDiv; rfl

private lemma condEntropyRVReal_eq_sum_log {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVReal U V P = ∑ v : β, ∑ u : α, P.real {ω | U ω = u ∧ V ω = v} *
      Real.log (P.real {ω | V ω = v} / P.real {ω | U ω = u ∧ V ω = v}) := by
  rw [condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have h1 : (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} = P.real {ω | U ω = u ∧ V ω = v} := by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hU.prodMk hV) (measurableSet_singleton _)]
    congr 2; ext ω; simp
  have h2 : (P.map fun ω ↦ (U ω, V ω)).snd.real {v} = P.real {ω | V ω = v} := by
    rw [Measure.snd_map_prodMk₀ hU hV, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hV (measurableSet_singleton v)]; rfl
  rw [h1, h2]

private lemma sum_triple_log_eq_condEntropyRVReal {γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (Y : Ω → α) (A : Ω → β) (B : Ω → γ)
    (P : Measure Ω) [IsFiniteMeasure P] (hY : AEMeasurable Y P) (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) :
    (∑ a : β, ∑ b : γ, ∑ y : α, P.real {ω | Y ω = y ∧ A ω = a ∧ B ω = b} *
        Real.log (P.real {ω | B ω = b} / P.real {ω | Y ω = y ∧ B ω = b})) =
      condEntropyRVReal Y B P := by
  rw [condEntropyRVReal_eq_sum_log hY hB, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
  have hm := sum_measureReal_and_eq A (fun ω ↦ (Y ω, B ω)) P hA (hY.prodMk hB) (y, b)
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (hm.trans ?_)
  · congr 2; ext ω; simp only [Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  · congr 2; ext ω; simp only [Prod.mk.injEq]

private lemma condEntropyRVReal_pair_eq_of_isMarkovTriple [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {X : Ω → ιX} {XHat : Ω → ιXHat}
    {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (hmarkov : IsMarkovTriple Y X XHat P) :
    condEntropyRVReal Y (fun ω ↦ (X ω, XHat ω)) P = condEntropyRVReal Y X P := by
  have hcmi0 : condMutualInfoRVReal Y XHat X P = 0 :=
    (isMarkovTriple_iff_condMutualInfoRVReal_eq_zero hY hX hXHat).1 hmarkov
  rw [condMutualInfoRVReal_eq_cond_sub hY hXHat hX, sub_eq_zero] at hcmi0
  have hswap : condEntropyRVReal Y (fun ω ↦ (XHat ω, X ω)) P =
      condEntropyRVReal Y (fun ω ↦ (X ω, XHat ω)) P := by
    change condEntropyRVReal Y (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, XHat ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX.prodMk hXHat)
  rw [← hswap, ← hcmi0]

/-- **Information Bottleneck Equivalence (conditional mutual information form)**: under the Markov
chain `Y - X - XHat`, `expectedCondKLDiv X XHat Y P = condMutualInfoRVReal X Y XHat P`. -/
theorem expectedCondKLDiv_eq_condMutualInfoRVReal [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {X : Ω → ιX} {XHat : Ω → ιXHat}
    {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (hmarkov : IsMarkovTriple Y X XHat P) :
    expectedCondKLDiv X XHat Y P = condMutualInfoRVReal X Y XHat P := by
  have hjoint : ∀ (x : ιX) (xHat : ιXHat) (y : ιY),
      P.real {ω | X ω = x ∧ XHat ω = xHat} * condProbRV Y X P y x =
        P.real {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat} := fun x xHat y ↦ by
    rw [condProbRV_def]
    by_cases hx0 : P.real {ω | X ω = x} = 0
    · rw [measureReal_eq_zero_of_subset (s := {ω | X ω = x ∧ XHat ω = xHat})
          (t := {ω | X ω = x}) (fun _ hω ↦ hω.1) hx0, zero_mul,
        measureReal_eq_zero_of_subset (s := {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat})
          (t := {ω | X ω = x}) (fun _ hω ↦ hω.2.1) hx0]
    · have hm := congrArg (· / P.real {ω | X ω = x}) (hmarkov y x xHat)
      rw [mul_div_cancel_right₀ _ hx0] at hm; rw [hm]; ring
  have hterm : ∀ (x : ιX) (xHat : ιXHat) (y : ιY),
      P.real {ω | X ω = x ∧ XHat ω = xHat} *
          (condProbRV Y X P y x * Real.log (condProbRV Y X P y x / condProbRV Y XHat P y xHat)) =
        P.real {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat} *
            Real.log (P.real {ω | XHat ω = xHat} / P.real {ω | Y ω = y ∧ XHat ω = xHat}) -
          P.real {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat} *
            Real.log (P.real {ω | X ω = x} / P.real {ω | Y ω = y ∧ X ω = x}) := fun x xHat y ↦ by
    rw [← mul_assoc, hjoint x xHat y]; set p := P.real {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat}
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
      have hyx_pos : 0 < P.real {ω | Y ω = y ∧ X ω = x} := lt_of_lt_of_le hp_pos
        (measureReal_mono_of_subset (t := {ω | Y ω = y ∧ X ω = x}) fun _ hω ↦ ⟨hω.1, hω.2.1⟩)
      have hx_pos : 0 < P.real {ω | X ω = x} :=
        lt_of_lt_of_le hp_pos (measureReal_mono_of_subset (t := {ω | X ω = x}) fun _ hω ↦ hω.2.1)
      have hyxh_pos : 0 < P.real {ω | Y ω = y ∧ XHat ω = xHat} := lt_of_lt_of_le hp_pos
        (measureReal_mono_of_subset (t := {ω | Y ω = y ∧ XHat ω = xHat})
          fun _ hω ↦ ⟨hω.1, hω.2.2⟩)
      have hxh_pos : 0 < P.real {ω | XHat ω = xHat} := lt_of_lt_of_le hp_pos
        (measureReal_mono_of_subset (t := {ω | XHat ω = xHat}) fun _ hω ↦ hω.2.2)
      rw [condProbRV_def, condProbRV_def]
      have hdiv_eq :
          (P.real {ω | Y ω = y ∧ X ω = x} / P.real {ω | X ω = x}) /
              (P.real {ω | Y ω = y ∧ XHat ω = xHat} / P.real {ω | XHat ω = xHat}) =
            (P.real {ω | XHat ω = xHat} / P.real {ω | Y ω = y ∧ XHat ω = xHat}) /
              (P.real {ω | X ω = x} / P.real {ω | Y ω = y ∧ X ω = x}) := by field_simp
      rw [hdiv_eq, Real.log_div (div_pos hxh_pos hyxh_pos).ne' (div_pos hx_pos hyx_pos).ne']; ring
  have hsum2 : (∑ x : ιX, ∑ xHat : ιXHat, ∑ y : ιY, P.real {ω | Y ω = y ∧ X ω = x ∧ XHat ω = xHat} *
      Real.log (P.real {ω | X ω = x} / P.real {ω | Y ω = y ∧ X ω = x})) =
      condEntropyRVReal Y X P := by
    rw [Finset.sum_comm, ← sum_triple_log_eq_condEntropyRVReal Y XHat X P hY hXHat hX]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; ext ω; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩⟩
  rw [expectedCondKLDiv_def]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, hterm, Finset.sum_sub_distrib]
  rw [sum_triple_log_eq_condEntropyRVReal Y X XHat P hY hX hXHat, hsum2,
    condMutualInfoRVReal_comm hX hY hXHat, condMutualInfoRVReal_eq_cond_sub hY hX hXHat,
    condEntropyRVReal_pair_eq_of_isMarkovTriple hX hXHat hY hmarkov]

/-- **Information Bottleneck Equivalence (mutual information difference form)**: under the Markov
chain `Y - X - XHat`, `expectedCondKLDiv X XHat Y P = (mutualInfoRV X Y P).toReal -
(mutualInfoRV XHat Y P).toReal`. -/
theorem expectedCondKLDiv_eq_sub_mutualInfoRV [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {X : Ω → ιX} {XHat : Ω → ιXHat}
    {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (hmarkov : IsMarkovTriple Y X XHat P) :
    expectedCondKLDiv X XHat Y P =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal := by
  rw [expectedCondKLDiv_eq_condMutualInfoRVReal hX hXHat hY hmarkov,
    condMutualInfoRVReal_comm hX hY hXHat, condMutualInfoRVReal_eq_cond_sub hY hX hXHat,
    condEntropyRVReal_pair_eq_of_isMarkovTriple hX hXHat hY hmarkov,
    mutualInfoRV_comm hX hY, mutualInfoRV_comm hXHat hY,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXHat]; ring

/-- Under the Markov chain `Y - X - XHat`, the expected conditional KL distortion is nonnegative. -/
theorem expectedCondKLDiv_nonneg [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {X : Ω → ιX} {XHat : Ω → ιXHat}
    {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) (hmarkov : IsMarkovTriple Y X XHat P) :
    0 ≤ expectedCondKLDiv X XHat Y P := by
  rw [expectedCondKLDiv_eq_condMutualInfoRVReal hX hXHat hY hmarkov]
  exact condMutualInfoRVReal_nonneg hX hY hXHat

end InformationBottleneck

section VariationalBounds

variable {Ω α β ιX ιXHat ιY : Type*} [MeasurableSpace Ω]

/-- Expected log-likelihood `E_{P(XHat, Y)}[log q(Y | XHat)]` of a variational decoder `q`. -/
def expectedLogCondRV [Fintype ιXHat] [Fintype ιY] (XHat : Ω → ιXHat) (Y : Ω → ιY)
    (P : Measure Ω) (q : ιXHat → ιY → ℝ) : ℝ :=
  ∑ xHat : ιXHat, ∑ y : ιY, P.real {ω | XHat ω = xHat ∧ Y ω = y} * Real.log (q xHat y)

/-- Definitional unfolding of `expectedLogCondRV`. -/
lemma expectedLogCondRV_def [Fintype ιXHat] [Fintype ιY] (XHat : Ω → ιXHat) (Y : Ω → ιY)
    (P : Measure Ω) (q : ιXHat → ιY → ℝ) :
    expectedLogCondRV XHat Y P q =
      ∑ xHat : ιXHat, ∑ y : ιY, P.real {ω | XHat ω = xHat ∧ Y ω = y} * Real.log (q xHat y) := by
  unfold expectedLogCondRV; rfl

/-- **Barber–Agakov variational identity**: `- expectedLogCondRV XHat Y P q` equals the expected
conditional KL divergence between `P(Y | XHat)` and `q(· | XHat)` plus `H(Y | XHat)`. -/
theorem neg_expectedLogCondRV_eq_condKL_add_condEntropy [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {XHat : Ω → ιXHat} {Y : Ω → ιY}
    {P : Measure Ω} [IsFiniteMeasure P] (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (q : ιXHat → ιY → ℝ)
    (hsupp : ∀ xHat y, q xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0) :
    - expectedLogCondRV XHat Y P q =
      (∑ xHat : ιXHat, P.real {ω | XHat ω = xHat} *
        discreteKLDiv (fun y ↦ condProbRV Y XHat P y xHat) (q xHat)) +
        condEntropyRVReal Y XHat P := by
  rw [expectedLogCondRV_def, condEntropyRVReal_eq_sum_log hY hXHat, ← Finset.sum_neg_distrib]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hset : {ω | Y ω = y ∧ XHat ω = xHat} = {ω | XHat ω = xHat ∧ Y ω = y} := by
    ext ω; exact and_comm
  rw [condProbRV_def, hset]
  set p := P.real {ω | XHat ω = xHat ∧ Y ω = y}; set pxh := P.real {ω | XHat ω = xHat}
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hp_pos : 0 < p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hpxh_pos : 0 < pxh := lt_of_lt_of_le hp_pos (measureReal_mono_of_subset fun _ hω ↦ hω.1)
    have hq_ne : q xHat y ≠ 0 := mt (hsupp xHat y) hp0
    have hmul : pxh * ((p / pxh) * Real.log ((p / pxh) / q xHat y)) =
        p * Real.log ((p / pxh) / q xHat y) := by rw [← mul_assoc, mul_div_cancel₀ _ hpxh_pos.ne']
    have hlog : Real.log ((p / pxh) / q xHat y) + Real.log (pxh / p) = - Real.log (q xHat y) := by
      rw [Real.log_div (div_pos hp_pos hpxh_pos).ne' hq_ne,
        Real.log_div hp_pos.ne' hpxh_pos.ne', Real.log_div hpxh_pos.ne' hp_pos.ne']; ring
    rw [hmul, show p * Real.log ((p / pxh) / q xHat y) + p * Real.log (pxh / p) =
      p * (Real.log ((p / pxh) / q xHat y) + Real.log (pxh / p)) by ring, hlog]; ring

/-- **Barber–Agakov variational lower bound**: for any normalized conditional distribution `q`
compatible with the support of `(XHat, Y)`,
`shannonEntropyRVReal Y P + expectedLogCondRV XHat Y P q ≤ (mutualInfoRV XHat Y P).toReal`. -/
theorem shannonEntropyRVReal_add_expectedLogCondRV_le_mutualInfoRV [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {XHat : Ω → ιXHat} {Y : Ω → ιY}
    {P : Measure Ω} [IsProbabilityMeasure P] (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (q : ιXHat → ιY → ℝ) (hq_nn : ∀ xHat y, 0 ≤ q xHat y)
    (hq_sum : ∀ xHat, (∑ y : ιY, q xHat y) = 1)
    (hsupp : ∀ xHat y, q xHat y = 0 → P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0) :
    shannonEntropyRVReal Y P + expectedLogCondRV XHat Y P q ≤ (mutualInfoRV XHat Y P).toReal := by
  have hkl_nn : 0 ≤ ∑ xHat : ιXHat, P.real {ω | XHat ω = xHat} *
      discreteKLDiv (fun y ↦ condProbRV Y XHat P y xHat) (q xHat) := by
    refine Finset.sum_nonneg fun xHat _ ↦ ?_
    by_cases hxh0 : P.real {ω | XHat ω = xHat} = 0
    · simp [hxh0]
    · refine mul_nonneg measureReal_nonneg (discreteKLDiv_nonneg
        (fun y ↦ condProbRV_nonneg Y XHat P y xHat) (hq_nn xHat)
        (sum_condProbRV_eq_one Y XHat P hY hXHat hxh0) (hq_sum xHat) fun y hqy ↦ ?_)
      have hcomm : {ω | Y ω = y ∧ XHat ω = xHat} = {ω | XHat ω = xHat ∧ Y ω = y} := by
        ext ω; exact and_comm
      rw [condProbRV_def, hcomm, hsupp xHat y hqy, zero_div]
  have hid := neg_expectedLogCondRV_eq_condKL_add_condEntropy hXHat hY q hsupp
  rw [mutualInfoRV_comm hXHat hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXHat]; linarith

/-- Exact attainment of the Barber–Agakov bound when `q xHat y = condProbRV Y XHat P y xHat`. -/
theorem shannonEntropyRVReal_add_expectedLogCondRV_eq_mutualInfoRV [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY] {XHat : Ω → ιXHat} {Y : Ω → ιY}
    {P : Measure Ω} [IsProbabilityMeasure P] (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P) :
    shannonEntropyRVReal Y P +
        expectedLogCondRV XHat Y P (fun xHat y ↦ condProbRV Y XHat P y xHat) =
      (mutualInfoRV XHat Y P).toReal := by
  have hsupp : ∀ xHat y, condProbRV Y XHat P y xHat = 0 →
      P.real {ω | XHat ω = xHat ∧ Y ω = y} = 0 := fun xHat y hq ↦ by
    have hcomm : {ω | Y ω = y ∧ XHat ω = xHat} = {ω | XHat ω = xHat ∧ Y ω = y} := by
      ext ω; exact and_comm
    rw [← hcomm, ← mul_condProbRV_eq_joint Y XHat P y xHat, hq, mul_zero]
  have hid := neg_expectedLogCondRV_eq_condKL_add_condEntropy hXHat hY
    (fun xHat y ↦ condProbRV Y XHat P y xHat) hsupp
  simp only [discreteKLDiv_self, mul_zero, Finset.sum_const_zero, zero_add] at hid
  rw [mutualInfoRV_comm hXHat hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXHat]; linarith

end VariationalBounds

section Witnesses

/-- Concrete non-vacuity witness on `Bool` for `IsMarkovTriple` (coordinate projections of the
diagonal triple law) and non-Markov triples (two fair coins and their XOR parity). -/
theorem exists_bool_isMarkovTriple_and_non_markov :
    (∃ (P : Measure (Fin 3 → Bool)) (X M Z : (Fin 3 → Bool) → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable M ∧ Measurable Z ∧
        IsMarkovTriple X M Z P ∧ 0 < mutualInfoRV X Z P) ∧
    (∃ (P : Measure (Bool × Bool)) (X M Z : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable M ∧ Measurable Z ∧
        ¬ IsMarkovTriple X M Z P) := by
  refine ⟨⟨diagonalTripleBoolMeasure, Function.eval 0, Function.eval 1, Function.eval 2,
      inferInstance, measurable_pi_apply 0, measurable_pi_apply 1, measurable_pi_apply 2, ?_, ?_⟩,
    ⟨uniformBoolMeasure.prod uniformBoolMeasure, Prod.fst, fun z ↦ bne z.1 z.2, Prod.snd,
      inferInstance, measurable_fst, Measurable.of_discrete, measurable_snd, ?_⟩⟩
  · intro x m z
    have hmap : ∀ S : Set (Fin 3 → Bool),
        diagonalTripleBoolMeasure.real S = uniformBoolMeasure.real ((fun b _ ↦ b) ⁻¹' S) :=
      fun S ↦ by rw [diagonalTripleBoolMeasure_def, Measure.real, Measure.real,
        Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
    rw [hmap, hmap, hmap, hmap]; cases x <;> cases m <;> cases z <;> simp [Measure.real]
  · have hmap : (diagonalTripleBoolMeasure.map fun ω ↦ (ω 0, ω 2)) = diagonalBoolMeasure := by
      rw [diagonalTripleBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
        diagonalBoolMeasure_def]; rfl
    rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · intro hm; have hspec := hm true false true
    have hsing : ∀ z : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure).real {z} = 4⁻¹ :=
      fun ⟨a, b⟩ ↦ by rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
        ← ENNReal.mul_inv (by simp) (by simp), ENNReal.toReal_inv]; norm_num
    have hsing1 : ∀ S : Set (Bool × Bool), S = {(true, true)} →
        (uniformBoolMeasure.prod uniformBoolMeasure).real S = 4⁻¹ :=
      fun S hS ↦ hS ▸ hsing (true, true)
    have h2 : (uniformBoolMeasure.prod uniformBoolMeasure).real
        {ω : Bool × Bool | bne ω.1 ω.2 = false} = 2⁻¹ := by
      rw [show {ω : Bool × Bool | bne ω.1 ω.2 = false} = {(false, false)} ∪ {(true, true)}
          by ext ⟨a, b⟩; cases a <;> cases b <;> simp,
        Measure.real, measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hff := hsing (false, false); have htt := hsing (true, true)
      rw [Measure.real] at hff htt; linarith
    rw [hsing1 _ (by ext ⟨a, b⟩; cases a <;> cases b <;> simp), h2,
      hsing1 _ (by ext ⟨a, b⟩; cases a <;> cases b <;> simp),
      hsing1 _ (by ext ⟨a, b⟩; cases a <;> cases b <;> simp)] at hspec
    norm_num at hspec

end Witnesses

end InformationTheory

end
