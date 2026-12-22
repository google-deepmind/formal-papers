module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Affinity of Kolmogorov–Sinai Entropy and Dirac Zero-Entropy Reduction

Proves finite-convex affinity of Kolmogorov–Sinai metric entropy
`kolmogorovSinaiEntropy T (a • μ₁ + b • μ₂)` for `T`-invariant probability measures via
two-sided Shannon partition-entropy mixture bounds, dynamical refinement antitonicity, and Fekete
convergence, together with zero-entropy bounds for Dirac measures and strict
concavity-vs.-affinity separation witnesses on the binary shift.

## Main declarations

- `Finpartition.dynamicalRefinement_mono`: refinement monotonicity of `dynamicalRefinement`.
- `MeasureTheory.MeasurePreserving.smul_add_smul`,
  `MeasureTheory.isProbabilityMeasure_smul_add_smul`,
  `MeasureTheory.isProbabilityMeasure_ofReal_smul_add_smul`: invariant convex combinations.
- `MeasureTheory.partitionEntropy_mix_ge`, `MeasureTheory.partitionEntropy_mix_le`: lower concavity
  and binary-entropy upper deficit bounds for `partitionEntropy` of a convex mixture.
- `MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_anti`,
  `MeasureTheory.MeasurePreserving.dynamicalPartitionEntropy_mix_eq`: partition-level affinity.
- `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_mix_eq`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_ofReal_mix_eq`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_toReal_mix_eq`: global KS entropy
  affinity.
- `MeasureTheory.measurePreserving_dirac_of_eq`, `MeasureTheory.partitionEntropy_dirac`,
  `MeasureTheory.kolmogorovSinaiEntropy_dirac`: zero entropy of Dirac measures.
- `MeasureTheory.kolmogorovSinaiEntropy_shift_bool_midpoint_dirac_uniform`,
  `MeasureTheory.exists_nontrivial_partitionEntropy_strict_concave_kolmogorovSinaiEntropy_affine`:
  concrete `Bool`-shift witnesses contrasting strict partition-entropy concavity with exact KS
  entropy affinity.

## References

* Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, Khudoyor Mamayusupov, *Effective
  Intrinsic Ergodicity for renewal-type potentials on S-gap shifts*, arXiv:2606.17031 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function InformationTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Finpartition

/-- Forward dynamical refinement preserves partition refinement order. -/
@[gcongr]
theorem dynamicalRefinement_mono {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (hPQ : P ≤ Q) (T : X → X) :
    ∀ n : ℕ, P.dynamicalRefinement T n ≤ Q.dynamicalRefinement T n
  | 0 => le_rfl
  | n + 1 => by
    rw [dynamicalRefinement_succ, dynamicalRefinement_succ]
    exact inf_le_inf hPQ (preimage_mono (dynamicalRefinement_mono hPQ T n) T)

end Finpartition

namespace MeasureTheory

section AffineCombinations

variable {X : Type*} [MeasurableSpace X]

/-- Any nonnegative linear combination of `T`-invariant measures is `T`-invariant. -/
theorem MeasurePreserving.smul_add_smul {T : X → X} {μ₁ μ₂ : Measure X}
    (h₁ : MeasurePreserving T μ₁ μ₁) (h₂ : MeasurePreserving T μ₂ μ₂) (c₁ c₂ : ℝ≥0∞) :
    MeasurePreserving T (c₁ • μ₁ + c₂ • μ₂) (c₁ • μ₁ + c₂ • μ₂) where
  measurable := h₁.measurable
  map_eq := by
    rw [Measure.map_add _ _ h₁.measurable, Measure.map_smul c₁ h₁.measurable.aemeasurable,
      Measure.map_smul c₂ h₂.measurable.aemeasurable, h₁.map_eq, h₂.map_eq]

/-- A convex combination `(a : ℝ≥0) • μ₁ + (b : ℝ≥0) • μ₂` with `a + b = 1` of probability measures
is a probability measure. -/
theorem isProbabilityMeasure_smul_add_smul (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ₁ + b • μ₂) where
  measure_univ := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    change (a : ℝ≥0∞) * 1 + (b : ℝ≥0∞) * 1 = 1
    rw [mul_one, mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]

/-- A convex combination `ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂` with `0 ≤ a`, `0 ≤ b`, and
`a + b = 1` of probability measures is a probability measure. -/
theorem isProbabilityMeasure_ofReal_smul_add_smul (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsProbabilityMeasure (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) := by
  have ha_coe : ENNReal.ofReal a = (a.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ha]
  have hb_coe : ENNReal.ofReal b = (b.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hb]
  have hab_nn : a.toNNReal + b.toNNReal = 1 := by
    ext; simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, hab]
  rw [ha_coe, hb_coe]
  exact isProbabilityMeasure_smul_add_smul μ₁ μ₂ hab_nn

end AffineCombinations

section PartitionEntropyMix

variable {X : Type*} [MeasurableSpace X]

private lemma sum_parts_measure_eq_one (μ : Measure X) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ∑ A ∈ P.parts, μ A = 1 := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [sup_id_set_eq_sUnion] using P.sup_parts
  exact (measure_biUnion_finset (μ := μ) (f := id) P.disjoint (fun A hA ↦ hP A hA)).symm.trans
    (by simp [hsup])

private noncomputable def partitionPMF (μ : Measure X) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    PMF P.parts :=
  PMF.ofFintype (fun A : P.parts ↦ μ A.val) (by
    rw [Finset.sum_coe_sort P.parts]
    exact sum_parts_measure_eq_one μ hP)

private lemma pmfShannonEntropyReal_partitionPMF (μ : Measure X) [IsProbabilityMeasure μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    pmfShannonEntropyReal (partitionPMF μ hP) = partitionEntropy μ P := by
  rw [pmfShannonEntropyReal_def, partitionEntropy_def, ← Finset.sum_coe_sort P.parts]
  rfl

private lemma mix_partitionPMF_apply (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {a b : ℝ≥0} (hab : a + b = 1) (A : P.parts) :
    ((partitionPMF μ₁ hP).mix hab (partitionPMF μ₂ hP)) A = (a • μ₁ + b • μ₂) A.val := by
  rw [PMF.mix_apply, add_apply, smul_apply, smul_apply]
  rfl

private lemma pmfShannonEntropyReal_mix_partitionPMF (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {a b : ℝ≥0} (hab : a + b = 1) :
    pmfShannonEntropyReal ((partitionPMF μ₁ hP).mix hab (partitionPMF μ₂ hP)) =
      partitionEntropy (a • μ₁ + b • μ₂) P := by
  rw [pmfShannonEntropyReal_def, partitionEntropy_def, ← Finset.sum_coe_sort P.parts]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mix_partitionPMF_apply μ₁ μ₂ hP hab A, Measure.real]

/-- **Concavity of Shannon partition entropy**: for any finite measurable partition `P` and convex
combination `a • μ₁ + b • μ₂` of probability measures,
`a * H_{μ₁}(P) + b * H_{μ₂}(P) ≤ H_{a • μ₁ + b • μ₂}(P)`. -/
theorem partitionEntropy_mix_ge (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ) * partitionEntropy μ₁ P + (b : ℝ) * partitionEntropy μ₂ P ≤
      partitionEntropy (a • μ₁ + b • μ₂) P := by
  rw [← pmfShannonEntropyReal_partitionPMF μ₁ hP, ← pmfShannonEntropyReal_partitionPMF μ₂ hP,
    ← pmfShannonEntropyReal_mix_partitionPMF μ₁ μ₂ hP hab]
  exact add_mul_pmfShannonEntropyReal_le_mix hab _ _

/-- **Upper binary-entropy bound on mixture partition entropy**: for any finite measurable
partition `P` and convex combination `a • μ₁ + b • μ₂` of probability measures,
`H_{a • μ₁ + b • μ₂}(P) ≤ a * H_{μ₁}(P) + b * H_{μ₂}(P) + h_bin(a)`. -/
theorem partitionEntropy_mix_le (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {a b : ℝ≥0} (hab : a + b = 1) :
    partitionEntropy (a • μ₁ + b • μ₂) P ≤
      (a : ℝ) * partitionEntropy μ₁ P + (b : ℝ) * partitionEntropy μ₂ P +
        Real.binEntropy (a : ℝ) := by
  rw [← pmfShannonEntropyReal_partitionPMF μ₁ hP, ← pmfShannonEntropyReal_partitionPMF μ₂ hP,
    ← pmfShannonEntropyReal_mix_partitionPMF μ₁ μ₂ hP hab]
  exact pmfShannonEntropyReal_mix_le_add_binEntropy hab _ _

end PartitionEntropyMix

section DynamicalAndKSAffinity

variable {X : Type*} [MeasurableSpace X]

/-- Refinement antitonicity of dynamical partition entropy: if `P ≤ Q` for finite measurable
partitions, then `h_μ(T, Q) ≤ h_μ(T, P)`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_anti {T : X → X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {P Q : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) (hPQ : P ≤ Q) :
    dynamicalPartitionEntropy T μ Q ≤ dynamicalPartitionEntropy T μ P := by
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hQ)
    (hT.tendsto_partitionEntropy_div hP) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  exact partitionEntropy_anti
    (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n)
    (Finpartition.dynamicalRefinement_mono hPQ T n)

/-- Affinity of dynamical partition entropy on a finite measurable partition `P`:
`h_{a • μ₁ + b • μ₂}(T, P) = a * h_{μ₁}(T, P) + b * h_{μ₂}(T, P)`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_mix_eq {T : X → X} {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : MeasurePreserving T μ₁ μ₁)
    (h₂ : MeasurePreserving T μ₂ μ₂) {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {a b : ℝ≥0} (hab : a + b = 1) :
    dynamicalPartitionEntropy T (a • μ₁ + b • μ₂) P =
      (a : ℝ) * dynamicalPartitionEntropy T μ₁ P + (b : ℝ) * dynamicalPartitionEntropy T μ₂ P := by
  let _ : IsProbabilityMeasure (a • μ₁ + b • μ₂) := isProbabilityMeasure_smul_add_smul μ₁ μ₂ hab
  have hmix : MeasurePreserving T (a • μ₁ + b • μ₂) (a • μ₁ + b • μ₂) :=
    h₁.smul_add_smul h₂ (a : ℝ≥0∞) (b : ℝ≥0∞)
  have ht_mix := hmix.tendsto_partitionEntropy_div hP
  have ht_lin :
      Tendsto (fun n : ℕ ↦
        (a : ℝ) * (partitionEntropy μ₁ (P.dynamicalRefinement T n) / (n : ℝ)) +
        (b : ℝ) * (partitionEntropy μ₂ (P.dynamicalRefinement T n) / (n : ℝ)))
        atTop (𝓝 ((a : ℝ) * dynamicalPartitionEntropy T μ₁ P +
          (b : ℝ) * dynamicalPartitionEntropy T μ₂ P)) :=
    ((h₁.tendsto_partitionEntropy_div hP).const_mul (a : ℝ)).add
      ((h₂.tendsto_partitionEntropy_div hP).const_mul (b : ℝ))
  have ht_bin : Tendsto (fun n : ℕ ↦ Real.binEntropy (a : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_ub := ht_lin.add ht_bin
  rw [add_zero] at ht_ub
  refine le_antisymm ?_ ?_
  · refine le_of_tendsto_of_tendsto ht_mix ht_ub ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A := fun _ ↦
      P.measurableSet_of_mem_dynamicalRefinement hP h₁.measurable n
    have hle := partitionEntropy_mix_le μ₁ μ₂ hPn hab
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    calc partitionEntropy (a • μ₁ + b • μ₂) (P.dynamicalRefinement T n) / (n : ℝ)
        ≤ ((a : ℝ) * partitionEntropy μ₁ (P.dynamicalRefinement T n) +
            (b : ℝ) * partitionEntropy μ₂ (P.dynamicalRefinement T n) +
            Real.binEntropy (a : ℝ)) / (n : ℝ) := hdiv
      _ = (a : ℝ) * (partitionEntropy μ₁ (P.dynamicalRefinement T n) / (n : ℝ)) +
            (b : ℝ) * (partitionEntropy μ₂ (P.dynamicalRefinement T n) / (n : ℝ)) +
            Real.binEntropy (a : ℝ) / (n : ℝ) := by ring
  · refine le_of_tendsto_of_tendsto ht_lin ht_mix ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A := fun _ ↦
      P.measurableSet_of_mem_dynamicalRefinement hP h₁.measurable n
    have hge := partitionEntropy_mix_ge μ₁ μ₂ hPn hab
    have hdiv := div_le_div_of_nonneg_right hge hn_pos.le
    calc (a : ℝ) * (partitionEntropy μ₁ (P.dynamicalRefinement T n) / (n : ℝ)) +
            (b : ℝ) * (partitionEntropy μ₂ (P.dynamicalRefinement T n) / (n : ℝ))
        = ((a : ℝ) * partitionEntropy μ₁ (P.dynamicalRefinement T n) +
            (b : ℝ) * partitionEntropy μ₂ (P.dynamicalRefinement T n)) / (n : ℝ) := by ring
      _ ≤ partitionEntropy (a • μ₁ + b • μ₂) (P.dynamicalRefinement T n) / (n : ℝ) := hdiv

/-- **Affinity of Kolmogorov–Sinai metric entropy** (`ℝ≥0` weights): for `T`-invariant probability
measures `μ₁, μ₂` and `a + b = 1` in `ℝ≥0`,
`h_{a • μ₁ + b • μ₂}(T) = a * h_{μ₁}(T) + b * h_{μ₂}(T)`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_mix_eq {T : X → X} {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : MeasurePreserving T μ₁ μ₁)
    (h₂ : MeasurePreserving T μ₂ μ₂) {a b : ℝ≥0} (hab : a + b = 1) :
    kolmogorovSinaiEntropy T (a • μ₁ + b • μ₂) =
      (a : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₁ + (b : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₂ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b = 1 := by simpa using hab
    subst hb1; simp
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha1 : a = 1 := by simpa using hab
    subst ha1; simp
  let _ : IsProbabilityMeasure (a • μ₁ + b • μ₂) := isProbabilityMeasure_smul_add_smul μ₁ μ₂ hab
  have ha_pos : (0 : ℝ≥0∞) < a := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
  have hb_pos : (0 : ℝ≥0∞) < b := ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb0)
  have hle : kolmogorovSinaiEntropy T (a • μ₁ + b • μ₂) ≤
      (a : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₁ + (b : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₂ := by
    rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun P hP ↦ ?_
    rw [h₁.dynamicalPartitionEntropy_mix_eq h₂ hP hab,
      ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (dynamicalPartitionEntropy_nonneg T P))
        (mul_nonneg b.coe_nonneg (dynamicalPartitionEntropy_nonneg T P)),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
    have hP₁ : ENNReal.ofReal (dynamicalPartitionEntropy T μ₁ P) ≤ kolmogorovSinaiEntropy T μ₁ :=
      le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy T μ₁ Q)) P hP
    have hP₂ : ENNReal.ofReal (dynamicalPartitionEntropy T μ₂ P) ≤ kolmogorovSinaiEntropy T μ₂ :=
      le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy T μ₂ Q)) P hP
    exact add_le_add (by gcongr) (by gcongr)
  have hge : (a : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₁ + (b : ℝ≥0∞) * kolmogorovSinaiEntropy T μ₂ ≤
      kolmogorovSinaiEntropy T (a • μ₁ + b • μ₂) := by
    let MP := {P : Finpartition (Set.univ : Set X) // ∀ A ∈ P.parts, MeasurableSet A}
    have hMP : Nonempty MP :=
      ⟨⟨⊤, fun A hA ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸
        MeasurableSet.univ⟩⟩
    have hrew : ∀ (μ : Measure X), kolmogorovSinaiEntropy T μ =
        ⨆ P : MP, ENNReal.ofReal (dynamicalPartitionEntropy T μ P.val) := fun μ ↦ by
      rw [kolmogorovSinaiEntropy_def, iSup_subtype']
    rw [hrew μ₁, hrew μ₂, ENNReal.mul_iSup, ENNReal.mul_iSup, ENNReal.iSup_add]
    refine iSup_le fun P₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun P₂ ↦ ?_
    have hinf_meas : ∀ A ∈ (P₁.val ⊓ P₂.val).parts, MeasurableSet A :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf P₁.property P₂.property
    have h1_le : dynamicalPartitionEntropy T μ₁ P₁.val ≤
        dynamicalPartitionEntropy T μ₁ (P₁.val ⊓ P₂.val) :=
      h₁.dynamicalPartitionEntropy_anti hinf_meas P₁.property inf_le_left
    have h2_le : dynamicalPartitionEntropy T μ₂ P₂.val ≤
        dynamicalPartitionEntropy T μ₂ (P₁.val ⊓ P₂.val) :=
      h₂.dynamicalPartitionEntropy_anti hinf_meas P₂.property inf_le_right
    have hmix_term :
        (a : ℝ≥0∞) * ENNReal.ofReal (dynamicalPartitionEntropy T μ₁ P₁.val) +
          (b : ℝ≥0∞) * ENNReal.ofReal (dynamicalPartitionEntropy T μ₂ P₂.val) ≤
        ENNReal.ofReal ((a : ℝ) * dynamicalPartitionEntropy T μ₁ (P₁.val ⊓ P₂.val) +
          (b : ℝ) * dynamicalPartitionEntropy T μ₂ (P₁.val ⊓ P₂.val)) := by
      rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (dynamicalPartitionEntropy_nonneg T _))
          (mul_nonneg b.coe_nonneg (dynamicalPartitionEntropy_nonneg T _)),
        ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
      exact add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal h1_le) _)
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2_le) _)
    rw [← h₁.dynamicalPartitionEntropy_mix_eq h₂ hinf_meas hab] at hmix_term
    refine hmix_term.trans ?_
    rw [kolmogorovSinaiEntropy_def]
    exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
      (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
      ENNReal.ofReal (dynamicalPartitionEntropy T (a • μ₁ + b • μ₂) Q)) (P₁.val ⊓ P₂.val) hinf_meas
  exact le_antisymm hle hge

/-- **Affinity of Kolmogorov–Sinai metric entropy** (real weights via `ENNReal.ofReal`): for
`T`-invariant probability measures `μ₁, μ₂` and `0 ≤ a`, `0 ≤ b` with `a + b = 1`,
`h_{ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂}(T) =
  ENNReal.ofReal a * h_{μ₁}(T) + ENNReal.ofReal b * h_{μ₂}(T)`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_ofReal_mix_eq {T : X → X} {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : MeasurePreserving T μ₁ μ₁)
    (h₂ : MeasurePreserving T μ₂ μ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    kolmogorovSinaiEntropy T (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) =
      ENNReal.ofReal a * kolmogorovSinaiEntropy T μ₁ +
        ENNReal.ofReal b * kolmogorovSinaiEntropy T μ₂ := by
  have ha_coe : ENNReal.ofReal a = (a.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ha]
  have hb_coe : ENNReal.ofReal b = (b.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hb]
  have hab_nn : a.toNNReal + b.toNNReal = 1 := by
    ext; simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, hab]
  rw [ha_coe, hb_coe]
  exact h₁.kolmogorovSinaiEntropy_mix_eq h₂ hab_nn

/-- Real-valued **affinity of Kolmogorov–Sinai metric entropy** for finite-entropy invariant
probability measures:
`h_{ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂}(T).toReal =
  a * h_{μ₁}(T).toReal + b * h_{μ₂}(T).toReal`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_toReal_mix_eq {T : X → X} {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : MeasurePreserving T μ₁ μ₁)
    (h₂ : MeasurePreserving T μ₂ μ₂) (hfin₁ : kolmogorovSinaiEntropy T μ₁ < ⊤)
    (hfin₂ : kolmogorovSinaiEntropy T μ₂ < ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (kolmogorovSinaiEntropy T (ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂)).toReal =
      a * (kolmogorovSinaiEntropy T μ₁).toReal + b * (kolmogorovSinaiEntropy T μ₂).toReal := by
  rw [h₁.kolmogorovSinaiEntropy_ofReal_mix_eq h₂ ha hb hab,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end DynamicalAndKSAffinity

section DiracZeroEntropy

variable {X : Type*} [MeasurableSpace X]

/-- Any measurable map `T` fixing a point `x` preserves `Measure.dirac x`. -/
theorem measurePreserving_dirac_of_eq {T : X → X} (hT : Measurable T) {x : X} (hx : T x = x) :
    MeasurePreserving T (Measure.dirac x) (Measure.dirac x) where
  measurable := hT
  map_eq := by rw [Measure.map_dirac' hT x, hx]

/-- Every finite measurable partition has zero Shannon partition entropy under any Dirac measure. -/
@[simp]
theorem partitionEntropy_dirac (x : X) (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    partitionEntropy (Measure.dirac x) P = 0 := by
  rw [partitionEntropy_def]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  by_cases hxA : x ∈ A
  · simp [Measure.real, Measure.dirac_apply' x (hP A hA), hxA]
  · simp [Measure.real, Measure.dirac_apply' x (hP A hA), hxA]

/-- Any transformation has zero Kolmogorov–Sinai entropy with respect to any Dirac measure. -/
@[simp]
theorem kolmogorovSinaiEntropy_dirac (T : X → X) (x : X) :
    kolmogorovSinaiEntropy T (Measure.dirac x) = 0 := by
  rw [kolmogorovSinaiEntropy_def]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) bot_le
  have h1 : partitionEntropy (Measure.dirac x) (P.dynamicalRefinement T 1) / ((1 : ℕ) : ℝ) = 0 := by
    rw [Finpartition.dynamicalRefinement_one,
      partitionEntropy_dirac x P hP, Nat.cast_one, zero_div]
  have hle : dynamicalPartitionEntropy T (Measure.dirac x) P ≤ 0 := by
    rw [dynamicalPartitionEntropy_def]
    refine csInf_le ?_ ⟨1, Set.mem_Ici.mpr le_rfl, h1⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)
  exact (ENNReal.ofReal_eq_zero.mpr hle).le

end DiracZeroEntropy

section Witnesses

open TauCeti.Probability

/-- On `ℕ → Bool`, the midpoint convex combination of `δ_{false^∞}` and the fair coin-flip
Bernoulli measure has Kolmogorov–Sinai entropy `2⁻¹ * log 2` under the one-sided left shift. -/
theorem kolmogorovSinaiEntropy_shift_bool_midpoint_dirac_uniform :
    let μ₁ : Measure (ℕ → Bool) := Measure.dirac (fun _ : ℕ ↦ false)
    let μ₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
    let a : ℝ≥0 := 2⁻¹
    kolmogorovSinaiEntropy (shift Bool) (a • μ₁ + a • μ₂) = ENNReal.ofReal (2⁻¹ * Real.log 2) := by
  let μ₁ : Measure (ℕ → Bool) := Measure.dirac (fun _ : ℕ ↦ false)
  let μ₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
  let a : ℝ≥0 := 2⁻¹
  have hab : a + a = 1 := by ext; norm_num [a]
  have h₁ : MeasurePreserving (shift Bool) μ₁ μ₁ :=
    measurePreserving_dirac_of_eq measurable_shift (funext fun _ ↦ rfl)
  have h₂ : MeasurePreserving (shift Bool) μ₂ μ₂ := measurePreserving_shift_infinitePi _
  dsimp only [μ₁, μ₂, a]
  rw [h₁.kolmogorovSinaiEntropy_mix_eq h₂ hab, kolmogorovSinaiEntropy_dirac (shift Bool),
    kolmogorovSinaiEntropy_shift_bool_uniform, mul_zero, zero_add, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), NNReal.coe_inv, NNReal.coe_ofNat]

/-- Concrete witness separating static partition concavity from dynamical KS affinity on
`(ℕ → Bool, shift Bool)`: for the time-`0` partition `P₀`, midpoint mixing of `δ_{false^∞}` and
the uniform Bernoulli measure produces a strict concavity gap at step `1`, while the
Kolmogorov–Sinai entropy equals the exact affine average `2⁻¹ * log 2`. -/
theorem exists_nontrivial_partitionEntropy_strict_concave_kolmogorovSinaiEntropy_affine :
    ∃ (μ₁ μ₂ : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂)
      (P : Finpartition (Set.univ : Set (ℕ → Bool))),
      (∀ A ∈ P.parts, MeasurableSet A) ∧
      MeasurePreserving (shift Bool) μ₁ μ₁ ∧
      MeasurePreserving (shift Bool) μ₂ μ₂ ∧
      (2⁻¹ : ℝ) * partitionEntropy μ₁ P + (2⁻¹ : ℝ) * partitionEntropy μ₂ P <
        partitionEntropy ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) P ∧
      kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) =
        (2⁻¹ : ℝ≥0∞) * kolmogorovSinaiEntropy (shift Bool) μ₁ +
          (2⁻¹ : ℝ≥0∞) * kolmogorovSinaiEntropy (shift Bool) μ₂ ∧
      0 < kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) ∧
      kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) <
        ENNReal.ofReal (Real.log 2) := by
  let μ₁ : Measure (ℕ → Bool) := Measure.dirac (fun _ : ℕ ↦ false)
  let μ₂ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
  let P := Finpartition.ofFibers fun ω : ℕ → Bool ↦ ω 0
  have hP : ∀ A ∈ P.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0)
  have h₁ : MeasurePreserving (shift Bool) μ₁ μ₁ :=
    measurePreserving_dirac_of_eq measurable_shift (funext fun _ ↦ rfl)
  have h₂ : MeasurePreserving (shift Bool) μ₂ μ₂ := measurePreserving_shift_infinitePi _
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hμ₁_real (b : Bool) : μ₁.real {ω : ℕ → Bool | ω 0 = b} = if b then 0 else 1 := by
    have hs : MeasurableSet {ω : ℕ → Bool | ω 0 = b} :=
      show MeasurableSet ((fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {b}) from
        measurable_pi_apply 0 (measurableSet_singleton b)
    rw [Measure.real, Measure.dirac_apply' _ hs]
    cases b <;> simp
  have hμ₂_real (b : Bool) : μ₂.real {ω : ℕ → Bool | ω 0 = b} = 2⁻¹ := by
    have hpre : {ω : ℕ → Bool | ω 0 = b} = (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ {b}) := by
      ext ω; simp
    have hm : uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
      rw [uniformOn_univ, Measure.count_singleton]; norm_num [one_div]
    rw [Measure.real, hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton b)]
    simp only [Finset.prod_singleton, hm, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  have hp₁ : partitionPMF μ₁ hP ≠ partitionPMF μ₂ hP := by
    intro heq
    let A : P.parts := ⟨{ω : ℕ → Bool | ω 0 = true},
      Finpartition.mem_ofFibers_parts.mpr ⟨fun _ ↦ true, rfl⟩⟩
    have hA1 : partitionPMF μ₁ hP A = μ₁ {ω : ℕ → Bool | ω 0 = true} := rfl
    have hA2 : partitionPMF μ₂ hP A = μ₂ {ω : ℕ → Bool | ω 0 = true} := rfl
    have h10 : μ₁.real {ω : ℕ → Bool | ω 0 = true} = 0 := by simpa using hμ₁_real true
    have h20 : μ₂.real {ω : ℕ → Bool | ω 0 = true} = 2⁻¹ := hμ₂_real true
    have hval := congrArg (fun p : PMF P.parts ↦ (p A).toReal) heq
    rw [hA1, hA2] at hval
    change μ₁.real _ = μ₂.real _ at hval
    rw [h10, h20] at hval
    norm_num at hval
  have hlt_part : (2⁻¹ : ℝ) * partitionEntropy μ₁ P + (2⁻¹ : ℝ) * partitionEntropy μ₂ P <
      partitionEntropy ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) P := by
    rw [← pmfShannonEntropyReal_partitionPMF μ₁ hP, ← pmfShannonEntropyReal_partitionPMF μ₂ hP,
      ← pmfShannonEntropyReal_mix_partitionPMF μ₁ μ₂ hP hab]
    exact lt_of_le_of_ne (add_mul_pmfShannonEntropyReal_le_mix hab _ _)
      ((add_mul_pmfShannonEntropyReal_eq_mix_iff (by norm_num) (by norm_num) hab _ _).not.mpr hp₁)
  have heq_ks : kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) =
      (2⁻¹ : ℝ≥0∞) * kolmogorovSinaiEntropy (shift Bool) μ₁ +
        (2⁻¹ : ℝ≥0∞) * kolmogorovSinaiEntropy (shift Bool) μ₂ := by
    simpa using h₁.kolmogorovSinaiEntropy_mix_eq h₂ hab
  have hmid := kolmogorovSinaiEntropy_shift_bool_midpoint_dirac_uniform
  have hpos : 0 < kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) := by
    rw [hmid, ENNReal.ofReal_pos]
    exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
  have hlt : kolmogorovSinaiEntropy (shift Bool) ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) <
      ENNReal.ofReal (Real.log 2) := by
    rw [hmid, ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)]
    linarith [Real.log_pos one_lt_two]
  exact ⟨μ₁, μ₂, inferInstance, inferInstance, P, hP, h₁, h₂, hlt_part, heq_ks, hpos, hlt⟩

end Witnesses

end MeasureTheory
