module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Product-Measure Total-Variation Telescoping and Barbour's Multivariate Le Cam Inequality

General product-measure, independent-sum, sequential-decorrelation, and partition-mixture
total-variation inequalities, univariate and multivariate Poisson rate-perturbation bounds, the
exact single-step categorical-to-Poisson total-variation identity, and Barbour's multivariate
Le Cam inequality for sums of independent at-most-one-hit count vectors.

Mathlib's `MeasureTheory.tvDist μ ν` uses the signed-measure total-variation normalization
(`tvDist μ ν = 2 * sup_A |μ.real A - ν.real A|` for probability measures), so probability-scale
total-variation distance is `tvDist μ ν / 2`. All main inequalities are stated in both `tvDist` and
`tvDist / 2` normalizations.

## Main declarations

- **Product-measure, convolution, and mixture TV inequalities (`MeasureTheory`)**:
  `MeasureTheory.tvDist_prod_right`, `MeasureTheory.tvDist_prod_left`,
  `MeasureTheory.tvDist_prod_le`, `MeasureTheory.tvDist_prod_div_two_le`,
  `MeasureTheory.tvDist_pi_le`, `MeasureTheory.tvDist_pi_div_two_le`,
  `MeasureTheory.tvDist_conv_le`, `MeasureTheory.tvDist_conv_div_two_le`,
  `MeasureTheory.tvDist_finset_sum_smul_le`, `MeasureTheory.tvDist_finset_sum_smul_ofReal_le`,
  `MeasureTheory.tvDist_finset_sum_smul_ofReal_div_two_le`.
- **Independent sums, sequential decorrelation, and partition disintegration**:
  `ProbabilityTheory.tvDist_map_finset_sum_le_of_iIndepFun`,
  `ProbabilityTheory.tvDist_map_finset_sum_div_two_le_of_iIndepFun`,
  `ProbabilityTheory.tvDist_map_sum_le_of_iIndepFun`,
  `ProbabilityTheory.tvDist_map_sum_div_two_le_of_iIndepFun`,
  `ProbabilityTheory.tvDist_map_pi_le_sum_prefix`,
  `ProbabilityTheory.tvDist_map_pi_div_two_le_sum_prefix`,
  `ProbabilityTheory.tvDist_map_pi_le_sum_suffix`,
  `ProbabilityTheory.tvDist_map_pi_div_two_le_sum_suffix`,
  `ProbabilityTheory.tvDist_map_sum_pi_le_sum_prefix`,
  `ProbabilityTheory.tvDist_map_sum_pi_div_two_le_sum_prefix`,
  `ProbabilityTheory.tvDist_map_sum_pi_le_sum_suffix`,
  `ProbabilityTheory.tvDist_map_sum_pi_div_two_le_sum_suffix`,
  `ProbabilityTheory.tvDist_map_le_sum_cond_of_partition`,
  `ProbabilityTheory.tvDist_map_div_two_le_sum_cond_of_partition`,
  `ProbabilityTheory.tvDist_map_le_sum_cond_const_of_partition`,
  `ProbabilityTheory.tvDist_map_div_two_le_sum_cond_const_of_partition`.
- **Poisson rate-perturbation inequalities (`ProbabilityTheory`)**:
  `ProbabilityTheory.tvDist_poissonMeasure_le_two_mul_one_sub_exp`,
  `ProbabilityTheory.tvDist_poissonMeasure_div_two_le_one_sub_exp`,
  `ProbabilityTheory.tvDist_poissonMeasure_le`,
  `ProbabilityTheory.tvDist_poissonMeasure_div_two_le`,
  `ProbabilityTheory.tvDist_pi_poissonMeasure_le_two_mul_sum_one_sub_exp`,
  `ProbabilityTheory.tvDist_pi_poissonMeasure_div_two_le_sum_one_sub_exp`,
  `ProbabilityTheory.tvDist_pi_poissonMeasure_le`,
  `ProbabilityTheory.tvDist_pi_poissonMeasure_div_two_le`.
- **Single-step categorical identity and Barbour's multivariate Le Cam theorem**:
  `ProbabilityTheory.map_sum_pi_pi_poissonMeasure`,
  `ProbabilityTheory.sum_measureReal_eq_single_one_eq_measureReal_ne_zero`,
  `ProbabilityTheory.tvDist_map_pi_poissonMeasure_eq_of_ae_sum_le_one`,
  `ProbabilityTheory.tvDist_map_pi_poissonMeasure_div_two_eq_of_ae_sum_le_one`,
  `ProbabilityTheory.tvDist_map_pi_poissonMeasure_le_two_mul_sq_of_ae_sum_le_one`,
  `ProbabilityTheory.tvDist_map_pi_poissonMeasure_div_two_le_sq_of_ae_sum_le_one`,
  `ProbabilityTheory.tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_mul_one_sub_exp`,
  `ProbabilityTheory.tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_mul_one_sub_exp`,
  `ProbabilityTheory.tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_sq`,
  `ProbabilityTheory.tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_sq`,
  `ProbabilityTheory.exists_fin_two_multivariateLeCam_pos_and_lt_sum_sq`.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Product-Measure, Convolution, and Finite-Mixture TV Inequalities -/

namespace MeasureTheory

section ProductAndMixtureTV

private lemma etvDist_map_le_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have := Measure.isFiniteMeasure_map μ f; have := Measure.isFiniteMeasure_map ν f
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) (f ⁻¹' A) (hf hA)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ ν B - μ B) (f ⁻¹' A) (hf hA)

private lemma tvDist_map_le_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le_aux hf μ ν)

private lemma tvDist_map_eq_of_measurableEquiv_aux {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  have := Measure.isFiniteMeasure_map μ e; have := Measure.isFiniteMeasure_map ν e
  refine le_antisymm (tvDist_map_le_aux e.measurable μ ν) ?_
  calc tvDist μ ν = tvDist ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by
        rw [Measure.map_map e.symm.measurable e.measurable,
          Measure.map_map e.symm.measurable e.measurable]; simp
    _ ≤ tvDist (μ.map e) (ν.map e) := tvDist_map_le_aux e.symm.measurable (μ.map e) (ν.map e)

private lemma finset_sum_measure_apply {ι E : Type*} [MeasurableSpace E] (s : Finset ι)
    (μ : ι → Measure E) (A : Set E) : (∑ a ∈ s, μ a) A = ∑ a ∈ s, μ a A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma piCongrLeft_const_apply {ι₁ ι₂ E : Type*} [MeasurableSpace E] (e : ι₁ ≃ ι₂)
    (f : ι₁ → E) (j : ι₂) : MeasurableEquiv.piCongrLeft (fun _ : ι₂ ↦ E) e f j = f (e.symm j) := by
  change Equiv.piCongrLeft (fun _ : ι₂ ↦ E) e f j = f (e.symm j)
  conv_lhs => rw [← e.apply_symm_apply j]
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι₂ ↦ E) e f (e.symm j)

/-- Tensoring on the right by a probability measure preserves total-variation distance. -/
theorem tvDist_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) (ρ : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure ρ] :
    tvDist (μ.prod ρ) (ν.prod ρ) = tvDist μ ν := by
  refine le_antisymm ?_ ?_
  · have hstep (σ τ : Measure α) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
        (A : Set (α × β)) (hA : MeasurableSet A) :
        (σ.prod ρ) A ≤ (τ.prod ρ) A + (σ - (σ ⊓ τ)) univ := by
      have : IsFiniteMeasure (σ ⊓ τ) := isFiniteMeasure_of_le σ inf_le_left
      rw [Measure.prod_apply hA, Measure.prod_apply hA]
      conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : σ ⊓ τ ≤ σ)]
      rw [lintegral_add_measure, add_comm]
      refine add_le_add (lintegral_mono' inf_le_right le_rfl) ?_
      calc ∫⁻ x, ρ (Prod.mk x ⁻¹' A) ∂(σ - (σ ⊓ τ))
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(σ - (σ ⊓ τ)) :=
              lintegral_mono fun _ ↦ (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := ρ))
        _ = (σ - (σ ⊓ τ)) univ := by simp
    exact ENNReal.toReal_mono (etvDist_ne_top μ ν) <|
      (etvDist_le_of_forall_le_add (hstep μ ν)
        (fun A hA ↦ by simpa [inf_comm] using hstep ν μ A hA)).trans_eq
        (ProbabilityTheory.etvDist_eq_sub_inf_univ_add (μ := μ) (ν := ν)).symm
  · calc tvDist μ ν = tvDist ((μ.prod ρ).map Prod.fst) ((ν.prod ρ).map Prod.fst) := by
          simp [Measure.map_fst_prod]
      _ ≤ tvDist (μ.prod ρ) (ν.prod ρ) := tvDist_map_le_aux measurable_fst _ _

/-- Tensoring on the left by a probability measure preserves total-variation distance. -/
theorem tvDist_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) (μ ν : Measure β)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (ρ.prod μ) (ρ.prod ν) = tvDist μ ν := by
  have hswap := tvDist_map_eq_of_measurableEquiv_aux (MeasurableEquiv.prodComm (α := α) (β := β))
    (ρ.prod μ) (ρ.prod ν)
  change tvDist ((ρ.prod μ).map Prod.swap) ((ρ.prod ν).map Prod.swap) = _ at hswap
  rw [Measure.prod_swap, Measure.prod_swap] at hswap
  exact hswap.symm.trans (tvDist_prod_right μ ν ρ)

/-- Subadditivity of total-variation distance on binary product probability measures. -/
theorem tvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂ := by
  calc tvDist (μ₁.prod μ₂) (ν₁.prod ν₂)
      ≤ tvDist (μ₁.prod μ₂) (ν₁.prod μ₂) + tvDist (ν₁.prod μ₂) (ν₁.prod ν₂) := tvDist_triangle _ _ _
    _ = tvDist μ₁ ν₁ + tvDist μ₂ ν₂ := by rw [tvDist_prod_right μ₁ ν₁ μ₂, tvDist_prod_left ν₁ μ₂ ν₂]

/-- Probability-scale subadditivity of total-variation distance on binary product measures. -/
theorem tvDist_prod_div_two_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ ν₁ : Measure α) (μ₂ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁.prod μ₂) (ν₁.prod ν₂) / 2 ≤ tvDist μ₁ ν₁ / 2 + tvDist μ₂ ν₂ / 2 := by
  linarith [tvDist_prod_le μ₁ ν₁ μ₂ ν₂]

private lemma tvDist_pi_fin_le : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : Fin n, tvDist (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by
      have h : Measure.pi μ = Measure.pi ν := by rw [Measure.pi_of_empty, Measure.pi_of_empty]
      simp [h]
  | n + 1, X, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove X 0
      calc tvDist (Measure.pi μ) (Measure.pi ν)
          = tvDist ((Measure.pi μ).map e) ((Measure.pi ν).map e) :=
            (tvDist_map_eq_of_measurableEquiv_aux e _ _).symm
        _ = tvDist ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ (Fin.succAbove 0 i)))
              ((ν 0).prod (Measure.pi fun i : Fin n ↦ ν (Fin.succAbove 0 i))) := by
            rw [(measurePreserving_piFinSuccAbove μ 0).map_eq,
              (measurePreserving_piFinSuccAbove ν 0).map_eq]
        _ ≤ tvDist (μ 0) (ν 0) +
              tvDist (Measure.pi fun i : Fin n ↦ μ (Fin.succAbove 0 i))
                (Measure.pi fun i : Fin n ↦ ν (Fin.succAbove 0 i)) := tvDist_prod_le _ _ _ _
        _ ≤ tvDist (μ 0) (ν 0) +
              ∑ i : Fin n, tvDist (μ (Fin.succAbove 0 i)) (ν (Fin.succAbove 0 i)) :=
            add_le_add_right
              (tvDist_pi_fin_le (fun i ↦ μ (Fin.succAbove 0 i)) (fun i ↦ ν (Fin.succAbove 0 i))) _
        _ = ∑ i : Fin (n + 1), tvDist (μ i) (ν i) :=
            (Fin.sum_univ_succAbove (fun i : Fin (n + 1) ↦ tvDist (μ i) (ν i)) 0).symm

/-- Subadditivity of total-variation distance on finite product probability measures. -/
theorem tvDist_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) ≤ ∑ i : ι, tvDist (μ i) (ν i) := by
  let e := Fintype.equivFin ι
  rw [← (measurePreserving_piCongrLeft μ e.symm).map_eq,
    ← (measurePreserving_piCongrLeft ν e.symm).map_eq,
    tvDist_map_eq_of_measurableEquiv_aux (MeasurableEquiv.piCongrLeft X e.symm)]
  exact (tvDist_pi_fin_le (fun k ↦ μ (e.symm k)) (fun k ↦ ν (e.symm k))).trans_eq
    (Equiv.sum_comp e.symm fun i ↦ tvDist (μ i) (ν i))

/-- Probability-scale subadditivity of total-variation distance on finite product measures. -/
theorem tvDist_pi_div_two_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    tvDist (Measure.pi μ) (Measure.pi ν) / 2 ≤ ∑ i : ι, tvDist (μ i) (ν i) / 2 := by
  have h := tvDist_pi_le μ ν; rw [← Finset.sum_div]; linarith

/-- Subadditivity of total-variation distance under additive convolution of probability
measures. -/
theorem tvDist_conv_le {E : Type*} [MeasurableSpace E] [AddMonoid E] [MeasurableAdd₂ E]
    (μ₁ ν₁ μ₂ ν₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) ≤ tvDist μ₁ ν₁ + tvDist μ₂ ν₂ :=
  (tvDist_map_le_aux measurable_add (μ₁.prod μ₂) (ν₁.prod ν₂)).trans (tvDist_prod_le μ₁ ν₁ μ₂ ν₂)

/-- Probability-scale subadditivity of total-variation distance under additive convolution. -/
theorem tvDist_conv_div_two_le {E : Type*} [MeasurableSpace E] [AddMonoid E] [MeasurableAdd₂ E]
    (μ₁ ν₁ μ₂ ν₂ : Measure E) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    tvDist (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) / 2 ≤ tvDist μ₁ ν₁ / 2 + tvDist μ₂ ν₂ / 2 := by
  linarith [tvDist_conv_le μ₁ ν₁ μ₂ ν₂]

/-- Mixture convexity of total-variation distance over finite `ℝ≥0∞`-weighted sums of finite
measures. -/
theorem tvDist_finset_sum_smul_le {ι E : Type*} [MeasurableSpace E] (s : Finset ι)
    (w : ι → ℝ≥0∞) (hw : ∀ a ∈ s, w a ≠ ∞) (μ ν : ι → Measure E)
    [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)] :
    tvDist (∑ a ∈ s, w a • μ a) (∑ a ∈ s, w a • ν a) ≤
      ∑ a ∈ s, (w a).toReal * tvDist (μ a) (ν a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hwa : w a ≠ ∞ := hw a (Finset.mem_insert_self a s)
      have hws : ∀ b ∈ s, w b ≠ ∞ := fun b hb ↦ hw b (Finset.mem_insert_of_mem hb)
      have hfin (τ : ι → Measure E) [∀ b, IsFiniteMeasure (τ b)] :
          IsFiniteMeasure (∑ b ∈ s, w b • τ b) := ⟨by
        rw [finset_sum_measure_apply]
        exact ENNReal.sum_lt_top.mpr fun b hb ↦ by
          simpa using ENNReal.mul_lt_top (hws b hb).lt_top (measure_lt_top (τ b) univ)⟩
      have : IsFiniteMeasure (w a • μ a) :=
        ⟨by simpa using ENNReal.mul_lt_top hwa.lt_top (measure_lt_top (μ a) univ)⟩
      have : IsFiniteMeasure (w a • ν a) :=
        ⟨by simpa using ENNReal.mul_lt_top hwa.lt_top (measure_lt_top (ν a) univ)⟩
      have := hfin μ; have := hfin ν
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      calc tvDist (w a • μ a + ∑ b ∈ s, w b • μ b) (w a • ν a + ∑ b ∈ s, w b • ν b)
          ≤ tvDist (w a • μ a) (w a • ν a) +
              tvDist (∑ b ∈ s, w b • μ b) (∑ b ∈ s, w b • ν b) := tvDist_add_le _ _ _ _
        _ ≤ (w a).toReal * tvDist (μ a) (ν a) + ∑ b ∈ s, (w b).toReal * tvDist (μ b) (ν b) := by
            rw [tvDist_smul hwa (μ a) (ν a)]; exact add_le_add_right (ih hws) _

/-- Mixture convexity of total-variation distance over finite `ENNReal.ofReal`-weighted sums. -/
theorem tvDist_finset_sum_smul_ofReal_le {ι E : Type*} [MeasurableSpace E] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (μ ν : ι → Measure E)
    [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)] :
    tvDist (∑ a ∈ s, ENNReal.ofReal (w a) • μ a) (∑ a ∈ s, ENNReal.ofReal (w a) • ν a) ≤
      ∑ a ∈ s, w a * tvDist (μ a) (ν a) :=
  (tvDist_finset_sum_smul_le s (fun a ↦ ENNReal.ofReal (w a))
    (fun _ _ ↦ ENNReal.ofReal_ne_top) μ ν).trans_eq <|
    Finset.sum_congr rfl fun a ha ↦ by rw [ENNReal.toReal_ofReal (hw a ha)]

/-- Probability-scale mixture convexity over finite `ENNReal.ofReal`-weighted sums. -/
theorem tvDist_finset_sum_smul_ofReal_div_two_le {ι E : Type*} [MeasurableSpace E] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (μ ν : ι → Measure E)
    [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)] :
    tvDist (∑ a ∈ s, ENNReal.ofReal (w a) • μ a) (∑ a ∈ s, ENNReal.ofReal (w a) • ν a) / 2 ≤
      ∑ a ∈ s, w a * (tvDist (μ a) (ν a) / 2) := by
  have h := tvDist_finset_sum_smul_ofReal_le s w hw μ ν
  have hrhs : (∑ a ∈ s, w a * tvDist (μ a) (ν a)) / 2 =
      ∑ a ∈ s, w a * (tvDist (μ a) (ν a) / 2) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

end ProductAndMixtureTV

end MeasureTheory

/-! ### Independent Sums, Sequential Decorrelation, and Partition Disintegration -/

namespace ProbabilityTheory

section IndependentSums

variable {Ω Ω' J E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  [AddCommMonoid E] [MeasurableAdd₂ E] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Total-variation subadditivity for finite `Finset` sums of mutually independent random
variables in a measurable additive commutative monoid. -/
theorem tvDist_map_finset_sum_le_of_iIndepFun {X : J → Ω → E} {Y : J → Ω' → E} (s : Finset J)
    (hX : ∀ j ∈ s, Measurable (X j)) (hY : ∀ j ∈ s, Measurable (Y j))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y Q) :
    tvDist (P.map fun ω ↦ ∑ j ∈ s, X j ω) (Q.map fun ω' ↦ ∑ j ∈ s, Y j ω') ≤
      ∑ j ∈ s, tvDist (P.map (X j)) (Q.map (Y j)) := by
  have hsum_meas : Measurable (fun v : s → E ↦ ∑ j : s, v j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hP_law : P.map (fun ω ↦ ∑ j ∈ s, X j ω) =
      (Measure.pi fun j : s ↦ P.map (X j.val)).map (fun v : s → E ↦ ∑ j : s, v j) := by
    rw [← (hX_ind.precomp Subtype.val_injective).map_fun_eq_pi_map fun j : s ↦
        (hX j.val j.property).aemeasurable,
      Measure.map_map hsum_meas (measurable_pi_iff.mpr fun j ↦ hX j.val j.property)]
    congr 1; funext ω; exact (Finset.sum_attach s fun j ↦ X j ω).symm
  have hQ_law : Q.map (fun ω' ↦ ∑ j ∈ s, Y j ω') =
      (Measure.pi fun j : s ↦ Q.map (Y j.val)).map (fun v : s → E ↦ ∑ j : s, v j) := by
    rw [← (hY_ind.precomp Subtype.val_injective).map_fun_eq_pi_map fun j : s ↦
        (hY j.val j.property).aemeasurable,
      Measure.map_map hsum_meas (measurable_pi_iff.mpr fun j ↦ hY j.val j.property)]
    congr 1; funext ω'; exact (Finset.sum_attach s fun j ↦ Y j ω').symm
  calc tvDist (P.map fun ω ↦ ∑ j ∈ s, X j ω) (Q.map fun ω' ↦ ∑ j ∈ s, Y j ω')
      ≤ tvDist (Measure.pi fun j : s ↦ P.map (X j.val))
          (Measure.pi fun j : s ↦ Q.map (Y j.val)) := by
        rw [hP_law, hQ_law]; exact tvDist_map_le_aux hsum_meas _ _
    _ ≤ ∑ j : s, tvDist (P.map (X j.val)) (Q.map (Y j.val)) := tvDist_pi_le _ _
    _ = ∑ j ∈ s, tvDist (P.map (X j)) (Q.map (Y j)) :=
        Finset.sum_attach s fun j ↦ tvDist (P.map (X j)) (Q.map (Y j))

/-- Probability-scale total-variation subadditivity for `Finset` sums of independent variables. -/
theorem tvDist_map_finset_sum_div_two_le_of_iIndepFun {X : J → Ω → E} {Y : J → Ω' → E}
    (s : Finset J) (hX : ∀ j ∈ s, Measurable (X j)) (hY : ∀ j ∈ s, Measurable (Y j))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y Q) :
    tvDist (P.map fun ω ↦ ∑ j ∈ s, X j ω) (Q.map fun ω' ↦ ∑ j ∈ s, Y j ω') / 2 ≤
      ∑ j ∈ s, tvDist (P.map (X j)) (Q.map (Y j)) / 2 := by
  have h := tvDist_map_finset_sum_le_of_iIndepFun s hX hY hX_ind hY_ind
  rw [← Finset.sum_div]; linarith

/-- Total-variation subadditivity for `Fintype`-indexed sums of independent random variables. -/
theorem tvDist_map_sum_le_of_iIndepFun [Fintype J] {X : J → Ω → E} {Y : J → Ω' → E}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y Q) :
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω) (Q.map fun ω' ↦ ∑ j : J, Y j ω') ≤
      ∑ j : J, tvDist (P.map (X j)) (Q.map (Y j)) :=
  tvDist_map_finset_sum_le_of_iIndepFun Finset.univ (fun j _ ↦ hX j) (fun j _ ↦ hY j) hX_ind hY_ind

/-- Probability-scale total-variation subadditivity for `Fintype`-indexed independent sums. -/
theorem tvDist_map_sum_div_two_le_of_iIndepFun [Fintype J] {X : J → Ω → E} {Y : J → Ω' → E}
    (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y Q) :
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω) (Q.map fun ω' ↦ ∑ j : J, Y j ω') / 2 ≤
      ∑ j : J, tvDist (P.map (X j)) (Q.map (Y j)) / 2 :=
  tvDist_map_finset_sum_div_two_le_of_iIndepFun Finset.univ (fun j _ ↦ hX j) (fun j _ ↦ hY j)
    hX_ind hY_ind

end IndependentSums

section SequentialDecorrelation

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tvDist_map_pair_piCongr {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂)
    (X : ι₂ → Ω → E) (Y : Ω → E) (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) :
    tvDist (P.map fun ω ↦ (fun j : ι₁ ↦ X (e j) ω, Y ω))
        ((P.map fun ω (j : ι₁) ↦ X (e j) ω).prod (P.map Y)) =
      tvDist (P.map fun ω ↦ (fun j : ι₂ ↦ X j ω, Y ω))
        ((P.map fun ω (j : ι₂) ↦ X j ω).prod (P.map Y)) := by
  let eqFun : (ι₁ → E) ≃ᵐ (ι₂ → E) := MeasurableEquiv.piCongrLeft (fun _ ↦ E) e
  let eqPair : ((ι₁ → E) × E) ≃ᵐ ((ι₂ → E) × E) := eqFun.prodCongr (MeasurableEquiv.refl E)
  have h1_meas : Measurable (fun ω (j : ι₁) ↦ X (e j) ω) := measurable_pi_iff.mpr fun j ↦ hX (e j)
  have hfun (ω : Ω) : eqFun (fun k ↦ X (e k) ω) = fun j ↦ X j ω :=
    funext fun j ↦ (piCongrLeft_const_apply e (fun k ↦ X (e k) ω) j).trans
      (congrArg (fun a ↦ X a ω) (e.apply_symm_apply j))
  have hpi : (P.map fun ω (j : ι₁) ↦ X (e j) ω).map eqFun = P.map fun ω (j : ι₂) ↦ X j ω := by
    rw [Measure.map_map eqFun.measurable h1_meas]; congr 1; funext ω; exact hfun ω
  rw [← tvDist_map_eq_of_measurableEquiv_aux eqPair]
  congr 1
  · rw [Measure.map_map eqPair.measurable (h1_meas.prodMk hY)]
    congr 1; funext ω; exact Prod.ext (hfun ω) rfl
  · have hpm := (Measure.map_prod_map (P.map fun ω (j : ι₁) ↦ X (e j) ω) (P.map Y)
      eqFun.measurable measurable_id).symm
    rw [hpi, Measure.map_id] at hpm; exact hpm

/-- **Prefix sequential decorrelation telescoping inequality**: total-variation distance between
the joint law of `X : Fin m → Ω → E` and the product of its marginals is bounded by the sum of
prefix-to-current decorrelation terms
`tvDist (L((X_j)_{j < i}, X_i)) (L((X_j)_{j < i}) ⊗ L(X_i))`. -/
theorem tvDist_map_pi_le_sum_prefix :
    ∀ {m : ℕ} (X : Fin m → Ω → E), (∀ i, Measurable (X i)) →
    tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < i} ↦ X j.val ω, X i ω))
          ((P.map fun ω (j : {j : Fin m // j < i}) ↦ X j.val ω).prod (P.map (X i)))
  | 0, X, _ => by
      have h : (P.map fun ω i ↦ X i ω) = Measure.pi fun i ↦ P.map (X i) := by
        rw [Measure.pi_of_empty,
          show (fun ω (i : Fin 0) ↦ X i ω) = fun _ ↦ isEmptyElim from
            funext fun _ ↦ funext fun i ↦ Fin.elim0 i,
          Measure.map_const, measure_univ, one_smul]
      simp [h]
  | m + 1, X, hX => by
      let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ E) (Fin.last m)
      let e : (Fin (m + 1) → E) ≃ᵐ ((Fin m → E) × E) := e1.trans MeasurableEquiv.prodComm
      have hjoint_map : (P.map fun ω i ↦ X i ω).map e =
          P.map fun ω ↦ (fun j : Fin m ↦ X j.castSucc ω, X (Fin.last m) ω) := by
        rw [Measure.map_map e.measurable (measurable_pi_iff.mpr hX)]
        congr 1; funext ω; apply Prod.ext
        · funext j; simp [e, e1, MeasurableEquiv.prodComm, Fin.init]
        · rfl
      have hpi_map : (Measure.pi fun i ↦ P.map (X i)).map e =
          (Measure.pi fun j : Fin m ↦ P.map (X j.castSucc)).prod (P.map (X (Fin.last m))) := by
        have h1 : (Measure.pi fun i ↦ P.map (X i)).map e1 =
            (P.map (X (Fin.last m))).prod (Measure.pi fun j : Fin m ↦ P.map (X j.castSucc)) := by
          simpa [e1, Fin.succAbove_last] using
            (measurePreserving_piFinSuccAbove (fun i ↦ P.map (X i)) (Fin.last m)).map_eq
        have he : (e : (Fin (m + 1) → E) → (Fin m → E) × E) =
            (MeasurableEquiv.prodComm : E × (Fin m → E) → (Fin m → E) × E) ∘ e1 := rfl
        rw [he, ← Measure.map_map MeasurableEquiv.prodComm.measurable e1.measurable, h1]
        exact Measure.prod_swap
      let eqLast : Fin m ≃ {j : Fin (m + 1) // j < Fin.last m} :=
        { toFun := fun j ↦ ⟨j.castSucc, Fin.castSucc_lt_last j⟩
          invFun := fun j ↦ ⟨j.val.val, j.property⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      let eqCast (k : Fin m) : {j : Fin m // j < k} ≃ {j : Fin (m + 1) // j < k.castSucc} :=
        { toFun := fun j ↦ ⟨j.val.castSucc, Fin.castSucc_lt_castSucc_iff.mpr j.property⟩
          invFun := fun j ↦ ⟨⟨j.val.val, lt_trans j.property k.isLt⟩, j.property⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      have hlast_eq := tvDist_map_pair_piCongr (P := P) eqLast (fun j ↦ X j.val) (X (Fin.last m))
        (fun j ↦ hX j.val) (hX (Fin.last m))
      have hcast_eq (k : Fin m) := tvDist_map_pair_piCongr (P := P) (eqCast k) (fun j ↦ X j.val)
        (X k.castSucc) (fun j ↦ hX j.val) (hX k.castSucc)
      have hih := tvDist_map_pi_le_sum_prefix (fun j : Fin m ↦ X j.castSucc) (fun j ↦ hX j.castSucc)
      let term (i : Fin (m + 1)) : ℝ :=
        tvDist (P.map fun ω ↦ (fun j : {j : Fin (m + 1) // j < i} ↦ X j.val ω, X i ω))
          ((P.map fun ω (j : {j : Fin (m + 1) // j < i}) ↦ X j.val ω).prod (P.map (X i)))
      calc tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i))
          = tvDist ((P.map fun ω i ↦ X i ω).map e) ((Measure.pi fun i ↦ P.map (X i)).map e) :=
            (tvDist_map_eq_of_measurableEquiv_aux e _ _).symm
        _ = tvDist (P.map fun ω ↦ (fun j : Fin m ↦ X j.castSucc ω, X (Fin.last m) ω))
              ((Measure.pi fun j : Fin m ↦ P.map (X j.castSucc)).prod
                (P.map (X (Fin.last m)))) := by rw [hjoint_map, hpi_map]
        _ ≤ tvDist (P.map fun ω ↦ (fun j : Fin m ↦ X j.castSucc ω, X (Fin.last m) ω))
              ((P.map fun ω (j : Fin m) ↦ X j.castSucc ω).prod (P.map (X (Fin.last m)))) +
            tvDist ((P.map fun ω (j : Fin m) ↦ X j.castSucc ω).prod (P.map (X (Fin.last m))))
              ((Measure.pi fun j : Fin m ↦ P.map (X j.castSucc)).prod (P.map (X (Fin.last m)))) :=
            tvDist_triangle _ _ _
        _ = term (Fin.last m) + tvDist (P.map fun ω (j : Fin m) ↦ X j.castSucc ω)
              (Measure.pi fun j : Fin m ↦ P.map (X j.castSucc)) := by
            rw [tvDist_prod_right]; exact congrArg (· + _) hlast_eq
        _ ≤ term (Fin.last m) + ∑ k : Fin m, term k.castSucc :=
            add_le_add_right (hih.trans_eq (Finset.sum_congr rfl fun k _ ↦ hcast_eq k)) _
        _ = ∑ i : Fin (m + 1), term i := by rw [add_comm, ← Fin.sum_univ_castSucc]

/-- Probability-scale prefix sequential decorrelation telescoping inequality. -/
theorem tvDist_map_pi_div_two_le_sum_prefix {m : ℕ} (X : Fin m → Ω → E)
    (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) / 2 ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < i} ↦ X j.val ω, X i ω))
          ((P.map fun ω (j : {j : Fin m // j < i}) ↦ X j.val ω).prod (P.map (X i))) / 2 := by
  have h := tvDist_map_pi_le_sum_prefix (P := P) X hX; rw [← Finset.sum_div]; linarith

/-- **Suffix sequential decorrelation telescoping inequality**: total-variation distance between
the joint law of `X : Fin m → Ω → E` and the product of its marginals is bounded by the sum of
current-to-suffix decorrelation terms
`tvDist (L(X_i, (X_j)_{j > i})) (L(X_i) ⊗ L((X_j)_{j > i}))`. -/
theorem tvDist_map_pi_le_sum_suffix {m : ℕ} (X : Fin m → Ω → E) (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (X i ω, fun j : {j : Fin m // i < j} ↦ X j.val ω))
          ((P.map (X i)).prod (P.map fun ω (j : {j : Fin m // i < j}) ↦ X j.val ω)) := by
  let Y : Fin m → Ω → E := fun i ↦ X i.rev
  have hY : ∀ i, Measurable (Y i) := fun i ↦ hX i.rev
  let eRev : (Fin m → E) ≃ᵐ (Fin m → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ E) Fin.revPerm
  have hjoint : (P.map fun ω i ↦ Y i ω).map eRev = P.map fun ω i ↦ X i ω := by
    rw [Measure.map_map eRev.measurable (measurable_pi_iff.mpr hY)]
    congr 1; funext ω; funext i
    exact (piCongrLeft_const_apply Fin.revPerm (fun a ↦ Y a ω) i).trans (by simp [Y])
  have hpi : (Measure.pi fun i ↦ P.map (Y i)).map eRev = Measure.pi fun i ↦ P.map (X i) :=
    (measurePreserving_piCongrLeft (fun i : Fin m ↦ P.map (X i)) Fin.revPerm).map_eq
  let eqRev (k : Fin m) : {j : Fin m // j < k} ≃ {j : Fin m // k.rev < j} :=
    { toFun := fun j ↦ ⟨j.val.rev, Fin.rev_lt_rev.mpr j.property⟩
      invFun := fun j ↦ ⟨j.val.rev, by simpa using Fin.rev_lt_rev.mpr j.property⟩
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  let sufTerm (i : Fin m) : ℝ :=
    tvDist (P.map fun ω ↦ (X i ω, fun j : {j : Fin m // i < j} ↦ X j.val ω))
      ((P.map (X i)).prod (P.map fun ω (j : {j : Fin m // i < j}) ↦ X j.val ω))
  have hterm (k : Fin m) :
      tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < k} ↦ Y j.val ω, Y k ω))
        ((P.map fun ω (j : {j : Fin m // j < k}) ↦ Y j.val ω).prod (P.map (Y k))) =
      sufTerm k.rev := by
    have hcongr := tvDist_map_pair_piCongr (P := P) (eqRev k) (fun j ↦ X j.val) (X k.rev)
      (fun j ↦ hX j.val) (hX k.rev)
    change tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < k} ↦ Y j.val ω, Y k ω))
        ((P.map fun ω (j : {j : Fin m // j < k}) ↦ Y j.val ω).prod (P.map (Y k))) = _ at hcongr
    rw [hcongr, ← tvDist_map_eq_of_measurableEquiv_aux MeasurableEquiv.prodComm]
    have hsuf_meas : Measurable (fun ω (j : {j : Fin m // k.rev < j}) ↦ X j.val ω) :=
      measurable_pi_iff.mpr fun j ↦ hX j.val
    congr 1
    · rw [Measure.map_map MeasurableEquiv.prodComm.measurable (hsuf_meas.prodMk (hX k.rev))]; rfl
    · exact Measure.prod_swap
  calc tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i))
      = tvDist ((P.map fun ω i ↦ Y i ω).map eRev) ((Measure.pi fun i ↦ P.map (Y i)).map eRev) := by
        rw [hjoint, hpi]
    _ = tvDist (P.map fun ω i ↦ Y i ω) (Measure.pi fun i ↦ P.map (Y i)) :=
        tvDist_map_eq_of_measurableEquiv_aux eRev _ _
    _ ≤ ∑ k : Fin m,
          tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < k} ↦ Y j.val ω, Y k ω))
            ((P.map fun ω (j : {j : Fin m // j < k}) ↦ Y j.val ω).prod (P.map (Y k))) :=
        tvDist_map_pi_le_sum_prefix Y hY
    _ = ∑ k : Fin m, sufTerm k.rev := Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ i : Fin m, sufTerm i := Equiv.sum_comp Fin.revPerm sufTerm

/-- Probability-scale suffix sequential decorrelation telescoping inequality. -/
theorem tvDist_map_pi_div_two_le_sum_suffix {m : ℕ} (X : Fin m → Ω → E)
    (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω i ↦ X i ω) (Measure.pi fun i ↦ P.map (X i)) / 2 ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (X i ω, fun j : {j : Fin m // i < j} ↦ X j.val ω))
          ((P.map (X i)).prod (P.map fun ω (j : {j : Fin m // i < j}) ↦ X j.val ω)) / 2 := by
  have h := tvDist_map_pi_le_sum_suffix (P := P) X hX; rw [← Finset.sum_div]; linarith

/-- Prefix sequential decorrelation bound for sums `∑ i, X i` in an additive commutative monoid. -/
theorem tvDist_map_sum_pi_le_sum_prefix [AddCommMonoid E] [MeasurableAdd₂ E] {m : ℕ}
    (X : Fin m → Ω → E) (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω ↦ ∑ i : Fin m, X i ω)
        ((Measure.pi fun i ↦ P.map (X i)).map fun v ↦ ∑ i : Fin m, v i) ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < i} ↦ X j.val ω, X i ω))
          ((P.map fun ω (j : {j : Fin m // j < i}) ↦ X j.val ω).prod (P.map (X i))) := by
  have hsum : Measurable (fun v : Fin m → E ↦ ∑ i : Fin m, v i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmap : (P.map fun ω i ↦ X i ω).map (fun v ↦ ∑ i : Fin m, v i) =
      P.map fun ω ↦ ∑ i : Fin m, X i ω := Measure.map_map hsum (measurable_pi_iff.mpr hX)
  rw [← hmap]; exact (tvDist_map_le_aux hsum _ _).trans (tvDist_map_pi_le_sum_prefix X hX)

/-- Probability-scale prefix sequential decorrelation bound for sums `∑ i, X i`. -/
theorem tvDist_map_sum_pi_div_two_le_sum_prefix [AddCommMonoid E] [MeasurableAdd₂ E] {m : ℕ}
    (X : Fin m → Ω → E) (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω ↦ ∑ i : Fin m, X i ω)
        ((Measure.pi fun i ↦ P.map (X i)).map fun v ↦ ∑ i : Fin m, v i) / 2 ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (fun j : {j : Fin m // j < i} ↦ X j.val ω, X i ω))
          ((P.map fun ω (j : {j : Fin m // j < i}) ↦ X j.val ω).prod (P.map (X i))) / 2 := by
  have h := tvDist_map_sum_pi_le_sum_prefix (P := P) X hX; rw [← Finset.sum_div]; linarith

/-- Suffix sequential decorrelation bound for sums `∑ i, X i` in an additive commutative monoid. -/
theorem tvDist_map_sum_pi_le_sum_suffix [AddCommMonoid E] [MeasurableAdd₂ E] {m : ℕ}
    (X : Fin m → Ω → E) (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω ↦ ∑ i : Fin m, X i ω)
        ((Measure.pi fun i ↦ P.map (X i)).map fun v ↦ ∑ i : Fin m, v i) ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (X i ω, fun j : {j : Fin m // i < j} ↦ X j.val ω))
          ((P.map (X i)).prod (P.map fun ω (j : {j : Fin m // i < j}) ↦ X j.val ω)) := by
  have hsum : Measurable (fun v : Fin m → E ↦ ∑ i : Fin m, v i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hmap : (P.map fun ω i ↦ X i ω).map (fun v ↦ ∑ i : Fin m, v i) =
      P.map fun ω ↦ ∑ i : Fin m, X i ω := Measure.map_map hsum (measurable_pi_iff.mpr hX)
  rw [← hmap]; exact (tvDist_map_le_aux hsum _ _).trans (tvDist_map_pi_le_sum_suffix X hX)

/-- Probability-scale suffix sequential decorrelation bound for sums `∑ i, X i`. -/
theorem tvDist_map_sum_pi_div_two_le_sum_suffix [AddCommMonoid E] [MeasurableAdd₂ E] {m : ℕ}
    (X : Fin m → Ω → E) (hX : ∀ i, Measurable (X i)) :
    tvDist (P.map fun ω ↦ ∑ i : Fin m, X i ω)
        ((Measure.pi fun i ↦ P.map (X i)).map fun v ↦ ∑ i : Fin m, v i) / 2 ≤
      ∑ i : Fin m,
        tvDist (P.map fun ω ↦ (X i ω, fun j : {j : Fin m // i < j} ↦ X j.val ω))
          ((P.map (X i)).prod (P.map fun ω (j : {j : Fin m // i < j}) ↦ X j.val ω)) / 2 := by
  have h := tvDist_map_sum_pi_le_sum_suffix (P := P) X hX; rw [← Finset.sum_div]; linarith

end SequentialDecorrelation

section PartitionDisintegration

variable {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

private lemma measure_eq_finset_sum_smul_cond_of_partition (P : Measure Ω) [IsFiniteMeasure P]
    (s : Finset ι) (Δ : ι → Set Ω) (hmeas : ∀ a ∈ s, MeasurableSet (Δ a))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) (hcover : ⋃ a ∈ s, Δ a = Set.univ) :
    P = ∑ a ∈ s, P (Δ a) • P[|Δ a] := by
  ext B hB
  rw [finset_sum_measure_apply]
  have hdisj' : (s : Set ι).PairwiseDisjoint (fun a ↦ Δ a ∩ B) :=
    fun _ ha _ hb hab ↦ (hdisj ha hb hab).mono inter_subset_left inter_subset_left
  have hB_eq : B = ⋃ a ∈ s, (Δ a ∩ B) := by
    ext x; have hx : x ∈ ⋃ a ∈ s, Δ a := hcover.symm ▸ Set.mem_univ x
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hx ⊢
    exact ⟨fun hBx ↦ let ⟨a, ha, hax⟩ := hx; ⟨a, ha, hax, hBx⟩, fun ⟨_, _, _, hBx⟩ ↦ hBx⟩
  calc P B = P (⋃ a ∈ s, (Δ a ∩ B)) := by rw [← hB_eq]
    _ = ∑ a ∈ s, P (Δ a ∩ B) := measure_biUnion_finset hdisj' fun a ha ↦ (hmeas a ha).inter hB
    _ = ∑ a ∈ s, (P (Δ a) • P[|Δ a]) B := Finset.sum_congr rfl fun a ha ↦ by
        rw [smul_apply, smul_eq_mul, cond_apply (hmeas a ha)]
        by_cases h0 : P (Δ a) = 0
        · simp [h0, le_antisymm ((measure_mono inter_subset_left).trans_eq h0) zero_le]
        · rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top P (Δ a)), one_mul]

/-- **Finite-partition disintegration convexity of total-variation distance**: for a measurable
partition `(Δ a)_{a ∈ s}` of `Ω`, `tvDist (P.map f) (∑ a ∈ s, P (Δ a) • ν a)` is bounded by
`∑ a ∈ s, P.real (Δ a) * tvDist (P[|Δ a].map f) (ν a)`. -/
theorem tvDist_map_le_sum_cond_of_partition {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ι)
    (Δ : ι → Set Ω) (hmeas : ∀ a ∈ s, MeasurableSet (Δ a))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) (hcover : ⋃ a ∈ s, Δ a = Set.univ)
    {f : Ω → E} (hf : Measurable f) (ν : ι → Measure E) [∀ a, IsFiniteMeasure (ν a)] :
    tvDist (P.map f) (∑ a ∈ s, P (Δ a) • ν a) ≤
      ∑ a ∈ s, P.real (Δ a) * tvDist (P[|Δ a].map f) (ν a) := by
  have hP_eq : P.map f = ∑ a ∈ s, P (Δ a) • (P[|Δ a].map f) := by
    conv_lhs => rw [measure_eq_finset_sum_smul_cond_of_partition P s Δ hmeas hdisj hcover]
    ext B hB
    rw [Measure.map_apply hf hB, finset_sum_measure_apply, finset_sum_measure_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Measure.map_apply hf hB]
  have : ∀ a, IsFiniteMeasure (P[|Δ a].map f) := fun a ↦ by
    have : IsFiniteMeasure P[|Δ a] := ⟨by
      by_cases h0 : P (Δ a) = 0
      · rw [cond_apply' MeasurableSet.univ, Set.inter_univ, h0, mul_zero]; exact ENNReal.zero_lt_top
      · rw [cond_apply' MeasurableSet.univ, Set.inter_univ,
          ENNReal.inv_mul_cancel h0 (measure_ne_top P (Δ a))]
        exact ENNReal.one_lt_top⟩
    exact Measure.isFiniteMeasure_map _ f
  rw [hP_eq]
  exact tvDist_finset_sum_smul_le s (fun a ↦ P (Δ a)) (fun a _ ↦ measure_ne_top P (Δ a))
    (fun a ↦ P[|Δ a].map f) ν

/-- Probability-scale finite-partition disintegration convexity of total-variation distance. -/
theorem tvDist_map_div_two_le_sum_cond_of_partition {P : Measure Ω} [IsFiniteMeasure P]
    (s : Finset ι) (Δ : ι → Set Ω) (hmeas : ∀ a ∈ s, MeasurableSet (Δ a))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) (hcover : ⋃ a ∈ s, Δ a = Set.univ)
    {f : Ω → E} (hf : Measurable f) (ν : ι → Measure E) [∀ a, IsFiniteMeasure (ν a)] :
    tvDist (P.map f) (∑ a ∈ s, P (Δ a) • ν a) / 2 ≤
      ∑ a ∈ s, P.real (Δ a) * (tvDist (P[|Δ a].map f) (ν a) / 2) := by
  have h := tvDist_map_le_sum_cond_of_partition (P := P) s Δ hmeas hdisj hcover hf ν
  have hrhs : (∑ a ∈ s, P.real (Δ a) * tvDist (P[|Δ a].map f) (ν a)) / 2 =
      ∑ a ∈ s, P.real (Δ a) * (tvDist (P[|Δ a].map f) (ν a) / 2) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

/-- Finite-partition disintegration convexity against a fixed target measure `ν`. -/
theorem tvDist_map_le_sum_cond_const_of_partition {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) (Δ : ι → Set Ω) (hmeas : ∀ a ∈ s, MeasurableSet (Δ a))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) (hcover : ⋃ a ∈ s, Δ a = Set.univ)
    {f : Ω → E} (hf : Measurable f) (ν : Measure E) [IsFiniteMeasure ν] :
    tvDist (P.map f) ν ≤ ∑ a ∈ s, P.real (Δ a) * tvDist (P[|Δ a].map f) ν := by
  have hν : ∑ a ∈ s, P (Δ a) • ν = ν := by
    rw [← Finset.sum_smul, ← measure_biUnion_finset hdisj hmeas, hcover, measure_univ, one_smul]
  simpa only [hν] using
    tvDist_map_le_sum_cond_of_partition (P := P) s Δ hmeas hdisj hcover hf (fun _ ↦ ν)

/-- Probability-scale finite-partition disintegration convexity against a fixed target `ν`. -/
theorem tvDist_map_div_two_le_sum_cond_const_of_partition {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset ι) (Δ : ι → Set Ω) (hmeas : ∀ a ∈ s, MeasurableSet (Δ a))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) (hcover : ⋃ a ∈ s, Δ a = Set.univ)
    {f : Ω → E} (hf : Measurable f) (ν : Measure E) [IsFiniteMeasure ν] :
    tvDist (P.map f) ν / 2 ≤ ∑ a ∈ s, P.real (Δ a) * (tvDist (P[|Δ a].map f) ν / 2) := by
  have h := tvDist_map_le_sum_cond_const_of_partition (P := P) s Δ hmeas hdisj hcover hf ν
  have hrhs : (∑ a ∈ s, P.real (Δ a) * tvDist (P[|Δ a].map f) ν) / 2 =
      ∑ a ∈ s, P.real (Δ a) * (tvDist (P[|Δ a].map f) ν / 2) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

end PartitionDisintegration

/-! ### Poisson Rate-Perturbation Total-Variation Inequalities -/

section PoissonRatePerturbation

private lemma tvDist_poissonMeasure_div_two_le_one_sub_exp_of_le {r s : ℝ≥0} (hrs : r ≤ s) :
    tvDist (poissonMeasure r) (poissonMeasure s) / 2 ≤ 1 - Real.exp (-((s : ℝ) - (r : ℝ))) := by
  let d : ℝ≥0 := s - r
  let ρ : Measure (ℕ × ℕ) := (poissonMeasure r).prod (poissonMeasure d)
  have hfst : HasLaw (Prod.fst : ℕ × ℕ → ℕ) (poissonMeasure r) ρ :=
    ⟨measurable_fst.aemeasurable, by simp [ρ, Measure.map_fst_prod]⟩
  have hadd : HasLaw (fun p : ℕ × ℕ ↦ p.1 + p.2) (poissonMeasure s) ρ := by
    refine ⟨measurable_add.aemeasurable, ?_⟩
    change ((poissonMeasure r).prod (poissonMeasure d)).map (fun p : ℕ × ℕ ↦ p.1 + p.2) = _
    rw [← Measure.conv, poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le hrs]
  have hne : {p : ℕ × ℕ | p.1 ≠ p.1 + p.2} = (Set.univ : Set ℕ) ×ˢ ({0}ᶜ : Set ℕ) := by
    ext ⟨a, b⟩; simp
  have hprob : ρ.real {p : ℕ × ℕ | p.1 ≠ p.1 + p.2} = 1 - Real.exp (-(d : ℝ)) := by
    rw [hne, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, measure_univ,
      ENNReal.toReal_one, one_mul, ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_singleton 0),
      TauCeti.Probability.poissonMeasure_real_singleton_zero]
  rw [← NNReal.coe_sub hrs, ← hprob]
  exact tvDist_div_two_le_measureReal_ne_of_hasLaw hfst hadd

/-- Sharp exponential coupling bound for probability-scale total-variation distance between
univariate Poisson distributions. -/
theorem tvDist_poissonMeasure_div_two_le_one_sub_exp (r s : ℝ≥0) :
    tvDist (poissonMeasure r) (poissonMeasure s) / 2 ≤ 1 - Real.exp (-|(r : ℝ) - (s : ℝ)|) := by
  rcases le_total r s with hrs | hsr
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs))]
    exact tvDist_poissonMeasure_div_two_le_one_sub_exp_of_le hrs
  · rw [tvDist_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsr))]
    exact tvDist_poissonMeasure_div_two_le_one_sub_exp_of_le hsr

/-- Sharp exponential coupling bound for `tvDist (poissonMeasure r) (poissonMeasure s)`. -/
theorem tvDist_poissonMeasure_le_two_mul_one_sub_exp (r s : ℝ≥0) :
    tvDist (poissonMeasure r) (poissonMeasure s) ≤ 2 * (1 - Real.exp (-|(r : ℝ) - (s : ℝ)|)) := by
  linarith [tvDist_poissonMeasure_div_two_le_one_sub_exp r s]

/-- Linear rate-perturbation bound for probability-scale TV distance between Poisson laws. -/
theorem tvDist_poissonMeasure_div_two_le (r s : ℝ≥0) :
    tvDist (poissonMeasure r) (poissonMeasure s) / 2 ≤ |(r : ℝ) - (s : ℝ)| := by
  refine (tvDist_poissonMeasure_div_two_le_one_sub_exp r s).trans ?_
  linarith [Real.add_one_le_exp (-|(r : ℝ) - (s : ℝ)|)]

/-- Linear rate-perturbation bound for `tvDist (poissonMeasure r) (poissonMeasure s)`. -/
theorem tvDist_poissonMeasure_le (r s : ℝ≥0) :
    tvDist (poissonMeasure r) (poissonMeasure s) ≤ 2 * |(r : ℝ) - (s : ℝ)| := by
  linarith [tvDist_poissonMeasure_div_two_le r s]

/-- Sharp exponential rate-perturbation bound for probability-scale TV distance between finite
products of independent Poisson distributions. -/
theorem tvDist_pi_poissonMeasure_div_two_le_sum_one_sub_exp {ι : Type*} [Fintype ι]
    (r s : ι → ℝ≥0) :
    tvDist (Measure.pi fun i ↦ poissonMeasure (r i))
        (Measure.pi fun i ↦ poissonMeasure (s i)) / 2 ≤
      ∑ i : ι, (1 - Real.exp (-|(r i : ℝ) - (s i : ℝ)|)) :=
  (tvDist_pi_div_two_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ tvDist_poissonMeasure_div_two_le_one_sub_exp (r i) (s i))

/-- Sharp exponential rate-perturbation bound for `tvDist` between products of Poisson laws. -/
theorem tvDist_pi_poissonMeasure_le_two_mul_sum_one_sub_exp {ι : Type*} [Fintype ι]
    (r s : ι → ℝ≥0) :
    tvDist (Measure.pi fun i ↦ poissonMeasure (r i))
        (Measure.pi fun i ↦ poissonMeasure (s i)) ≤
      2 * ∑ i : ι, (1 - Real.exp (-|(r i : ℝ) - (s i : ℝ)|)) := by
  linarith [tvDist_pi_poissonMeasure_div_two_le_sum_one_sub_exp r s]

/-- Linear rate-perturbation bound for probability-scale TV distance between Poisson products. -/
theorem tvDist_pi_poissonMeasure_div_two_le {ι : Type*} [Fintype ι] (r s : ι → ℝ≥0) :
    tvDist (Measure.pi fun i ↦ poissonMeasure (r i))
        (Measure.pi fun i ↦ poissonMeasure (s i)) / 2 ≤
      ∑ i : ι, |(r i : ℝ) - (s i : ℝ)| :=
  (tvDist_pi_div_two_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ tvDist_poissonMeasure_div_two_le (r i) (s i))

/-- Linear rate-perturbation bound for `tvDist` between finite products of Poisson laws. -/
theorem tvDist_pi_poissonMeasure_le {ι : Type*} [Fintype ι] (r s : ι → ℝ≥0) :
    tvDist (Measure.pi fun i ↦ poissonMeasure (r i))
        (Measure.pi fun i ↦ poissonMeasure (s i)) ≤
      2 * ∑ i : ι, |(r i : ℝ) - (s i : ℝ)| := by
  linarith [tvDist_pi_poissonMeasure_div_two_le r s]

end PoissonRatePerturbation

/-! ### Single-Step Categorical Exact TV Formula and Barbour's Multivariate Le Cam Theorem -/

section MultivariateLeCam

private lemma eq_zero_or_eq_single_one_of_sum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → ℕ} (hv : ∑ i : ι, v i ≤ 1) : v = 0 ∨ ∃ i : ι, v = Pi.single i 1 := by
  by_cases h0 : ∑ i : ι, v i = 0
  · left; funext i; exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
  · right
    obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero hall)
    have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    have hvi : v i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, v j = 0 := by omega
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hvi]
    · simp [Pi.single_eq_of_ne hji,
        (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]

private lemma pi_poissonMeasure_real_singleton {ι : Type*} [Fintype ι] (q : ι → ℝ≥0) (v : ι → ℕ) :
    (Measure.pi fun i ↦ poissonMeasure (q i)).real {v} =
      ∏ i : ι, (poissonMeasure (q i)).real {v i} := by
  rw [measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma pi_poissonMeasure_real_singleton_zero {ι : Type*} [Fintype ι] (q : ι → ℝ≥0) :
    (Measure.pi fun i ↦ poissonMeasure (q i)).real {0} = Real.exp (-(∑ i : ι, (q i : ℝ))) := by
  rw [pi_poissonMeasure_real_singleton]
  simp only [Pi.zero_apply, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    ← Real.exp_sum, Finset.sum_neg_distrib]

private lemma pi_poissonMeasure_real_singleton_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ≥0) (i : ι) :
    (Measure.pi fun j ↦ poissonMeasure (q j)).real {Pi.single i 1} =
      (q i : ℝ) * Real.exp (-(∑ j : ι, (q j : ℝ))) := by
  rw [pi_poissonMeasure_real_singleton]
  have hprod : ∏ j : ι, (poissonMeasure (q j)).real {(Pi.single i (1 : ℕ) : ι → ℕ) j} =
      (poissonMeasure (q i)).real {1} *
        ∏ j ∈ Finset.univ.erase i, (poissonMeasure (q j)).real {0} := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.single_eq_same]
    exact congrArg _ <| Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [hprod, poissonMeasure_real_singleton, Nat.factorial_one, pow_one, Nat.cast_one, div_one]
  simp only [TauCeti.Probability.poissonMeasure_real_singleton_zero, ← Real.exp_sum,
    Finset.sum_neg_distrib]
  rw [mul_comm (Real.exp (-(q i : ℝ))), mul_assoc, ← Real.exp_add]
  congr 2; rw [← neg_add, Finset.add_sum_erase Finset.univ (fun j ↦ (q j : ℝ)) (Finset.mem_univ i)]

section SingleStepAndLeCam

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- For an at-most-one-hit count vector `X : Ω → (ι → ℕ)`, the sum of single-hit probabilities
`∑ i, P.real {ω | X ω = Pi.single i 1}` equals `P.real {ω | X ω ≠ 0}`. -/
theorem sum_measureReal_eq_single_one_eq_measureReal_ne_zero {X : Ω → (ι → ℕ)}
    (hX : Measurable X) (hsum : ∀ᵐ ω ∂P, ∑ i : ι, X ω i ≤ 1) :
    ∑ i : ι, P.real {ω | X ω = Pi.single i 1} = P.real {ω | X ω ≠ 0} := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ι ↦ {ω | X ω = Pi.single i 1}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij <| by
      by_contra hne; have hval := congrFun (hi.symm.trans hj) i
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hae : (⋃ i : ι, {ω | X ω = Pi.single i 1}) =ᵐ[P] {ω | X ω ≠ 0} := by
    filter_upwards [hsum] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ h0 ↦ by simpa using congrFun (hi.symm.trans h0) i, fun hne ↦ ?_⟩
    rcases eq_zero_or_eq_single_one_of_sum_le_one hω with h0 | ⟨i, hi⟩
    · exact absurd h0 hne
    · exact ⟨i, hi⟩
  rw [← measureReal_congr hae, measureReal_def,
    measure_iUnion hdisj fun _ ↦ hX (measurableSet_singleton _),
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  rfl

/-- **Exact single-step categorical-to-Poisson total-variation identity**: if `X : Ω → (ι → ℕ)`
satisfies `∑ i, X ω i ≤ 1` almost surely under `P`, with hit rates
`q i := ⟨P.real {ω | X ω = Pi.single i 1}, measureReal_nonneg⟩` and `q_tot := ∑ i, (q i : ℝ)`, then
`tvDist (P.map X) (Measure.pi fun i ↦ poissonMeasure (q i)) = 2 * q_tot * (1 - exp (-q_tot))`. -/
theorem tvDist_map_pi_poissonMeasure_eq_of_ae_sum_le_one {X : Ω → (ι → ℕ)}
    (hX : Measurable X) (hsum : ∀ᵐ ω ∂P, ∑ i : ι, X ω i ≤ 1) :
    let q : ι → ℝ≥0 := fun i ↦ ⟨P.real {ω | X ω = Pi.single i 1}, measureReal_nonneg⟩
    let q_tot : ℝ := ∑ i : ι, (q i : ℝ)
    tvDist (P.map X) (Measure.pi fun i : ι ↦ poissonMeasure (q i)) =
      2 * q_tot * (1 - Real.exp (-q_tot)) := by
  intro q q_tot
  let μ : Measure (ι → ℕ) := P.map X
  let ν : Measure (ι → ℕ) := Measure.pi fun i : ι ↦ poissonMeasure (q i)
  let S : Set (ι → ℕ) := Set.range fun i : ι ↦ Pi.single i (1 : ℕ)
  have hS_meas : MeasurableSet S := (Set.finite_range _).measurableSet
  have hinj : Function.Injective (fun i : ι ↦ (Pi.single i (1 : ℕ) : ι → ℕ)) := fun i j hij ↦ by
    by_contra hne; have hval := congrFun hij i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
  have hμ_single (i : ι) : μ.real {Pi.single i 1} = (q i : ℝ) := by
    rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton _)]; rfl
  have hν_single (i : ι) : ν.real {Pi.single i 1} = (q i : ℝ) * Real.exp (-q_tot) :=
    pi_poissonMeasure_real_singleton_single_one q i
  have hq_tot_nn : 0 ≤ q_tot := Finset.sum_nonneg fun i _ ↦ (q i).coe_nonneg
  have hS_real (τ : Measure (ι → ℕ)) [IsFiniteMeasure τ] :
      τ.real S = ∑ i : ι, τ.real {Pi.single i 1} := by
    have hS_eq : S = ⋃ i : ι, ({Pi.single i 1} : Set (ι → ℕ)) := by ext v; simp [S, eq_comm]
    rw [hS_eq, measureReal_def,
      measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr (hinj.ne hij))
        (fun _ ↦ measurableSet_singleton _),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top τ _)]
    rfl
  have hS_μ : μ.real S = q_tot := by
    rw [hS_real μ]; exact Finset.sum_congr rfl fun i _ ↦ hμ_single i
  have hS_ν : ν.real S = q_tot * Real.exp (-q_tot) := by
    rw [hS_real ν, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ hν_single i
  have hdiff_S : μ.real S - ν.real S = q_tot * (1 - Real.exp (-q_tot)) := by rw [hS_μ, hS_ν]; ring
  have hdiff_nn : 0 ≤ q_tot * (1 - Real.exp (-q_tot)) :=
    mul_nonneg hq_tot_nn (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_tot_nn)])
  have hlower : 2 * (q_tot * (1 - Real.exp (-q_tot))) ≤ tvDist μ ν := by
    have h := abs_measureReal_sub_le_tvDist_div_two (μ := μ) (ν := ν) (by simp) hS_meas
    rw [hdiff_S, abs_of_nonneg hdiff_nn] at h; linarith
  have hμ_zero : μ.real {0} = 1 - q_tot := by
    have hne0 : μ.real ({0}ᶜ) = q_tot := by
      rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton 0).compl]
      exact (sum_measureReal_eq_single_one_eq_measureReal_ne_zero hX hsum).symm
    linarith [probReal_compl_eq_one_sub (μ := μ) (measurableSet_singleton (0 : ι → ℕ))]
  have hμ_le_ν_offS : ∀ v : ι → ℕ, v ∉ S → μ {v} ≤ ν {v} := fun v hv ↦ by
    by_cases hv0 : v = 0
    · subst hv0; rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hμ_zero, pi_poissonMeasure_real_singleton_zero]; linarith [Real.add_one_le_exp (-q_tot)]
    · have hzero : μ {v} = 0 := by
        rw [Measure.map_apply hX (measurableSet_singleton v)]
        refine measure_mono_null (s := {ω | X ω = v})
          (t := {ω | ¬ ∑ i : ι, X ω i ≤ 1}) (fun ω (hω : X ω = v) hle ↦ ?_) (ae_iff.mp hsum)
        rcases eq_zero_or_eq_single_one_of_sum_le_one (hω ▸ hle) with rfl | ⟨i, rfl⟩
        · exact hv0 rfl
        · exact hv ⟨i, rfl⟩
      rw [hzero]; exact zero_le
  have hν_le_μ_onS : ∀ v : ι → ℕ, v ∈ S → ν {v} ≤ μ {v} := by
    rintro v ⟨i, rfl⟩; rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hν_single i, hμ_single i]
    exact mul_le_of_le_one_right (q i).coe_nonneg
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq_tot_nn))
  have hset_mono (τ₁ τ₂ : Measure (ι → ℕ)) [IsFiniteMeasure τ₂] (B : Set (ι → ℕ))
      (hB : ∀ v ∈ B, τ₁ {v} ≤ τ₂ {v}) : τ₁.real B ≤ τ₂.real B := by
    refine ENNReal.toReal_mono (measure_ne_top τ₂ B) ?_
    have htsum (τ : Measure (ι → ℕ)) : τ B = ∑' v : B, τ {v.val} := by
      conv_lhs => rw [show B = ⋃ v : B, ({v.val} : Set (ι → ℕ)) by ext x; simp]
      exact measure_iUnion (fun _ _ hxy ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy))
        fun _ ↦ measurableSet_singleton _
    rw [htsum τ₁, htsum τ₂]; exact tsum_le_tsum (fun v : B ↦ hB v.val v.property)
  have hupper : tvDist μ ν ≤ 2 * (q_tot * (1 - Real.exp (-q_tot))) := by
    have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal (q_tot * (1 - Real.exp (-q_tot))) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
        ← ENNReal.ofReal_add measureReal_nonneg hdiff_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hA_split (τ : Measure (ι → ℕ)) [IsFiniteMeasure τ] :
          τ.real A = τ.real (A ∩ S) + τ.real (A \ S) := by
        rw [← measureReal_union disjoint_sdiff_inter.symm (hA.diff hS_meas), Set.inter_union_sdiff]
      have hS_split (τ : Measure (ι → ℕ)) [IsFiniteMeasure τ] :
          τ.real S = τ.real (A ∩ S) + τ.real (S \ A) := by
        have hdisj : Disjoint (A ∩ S) (S \ A) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
        rw [← measureReal_union hdisj (hS_meas.diff hA)]
        congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx]
      have h1 := hset_mono μ ν (A \ S) fun v hv ↦ hμ_le_ν_offS v hv.2
      have h2 := hset_mono ν μ (S \ A) fun v hv ↦ hν_le_μ_onS v hv.1
      linarith [hA_split μ, hA_split ν, hS_split μ, hS_split ν, hdiff_S, h1, h2]
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hdiff_nn, ← tvDist] at htr
    exact htr
  linarith [le_antisymm hupper hlower]

/-- Probability-scale exact single-step categorical-to-Poisson total-variation identity. -/
theorem tvDist_map_pi_poissonMeasure_div_two_eq_of_ae_sum_le_one {X : Ω → (ι → ℕ)}
    (hX : Measurable X) (hsum : ∀ᵐ ω ∂P, ∑ i : ι, X ω i ≤ 1) :
    let q : ι → ℝ≥0 := fun i ↦ ⟨P.real {ω | X ω = Pi.single i 1}, measureReal_nonneg⟩
    let q_tot : ℝ := ∑ i : ι, (q i : ℝ)
    tvDist (P.map X) (Measure.pi fun i : ι ↦ poissonMeasure (q i)) / 2 =
      q_tot * (1 - Real.exp (-q_tot)) := by
  have h := tvDist_map_pi_poissonMeasure_eq_of_ae_sum_le_one hX hsum; dsimp only at h ⊢; linarith

/-- Quadratic upper bound for single-step categorical-to-Poisson total-variation distance. -/
theorem tvDist_map_pi_poissonMeasure_le_two_mul_sq_of_ae_sum_le_one {X : Ω → (ι → ℕ)}
    (hX : Measurable X) (hsum : ∀ᵐ ω ∂P, ∑ i : ι, X ω i ≤ 1) :
    let q : ι → ℝ≥0 := fun i ↦ ⟨P.real {ω | X ω = Pi.single i 1}, measureReal_nonneg⟩
    let q_tot : ℝ := ∑ i : ι, (q i : ℝ)
    tvDist (P.map X) (Measure.pi fun i : ι ↦ poissonMeasure (q i)) ≤ 2 * q_tot ^ 2 := by
  intro q q_tot
  have hq_nn : 0 ≤ q_tot := Finset.sum_nonneg fun i _ ↦ (q i).coe_nonneg
  have hexp : 1 - Real.exp (-q_tot) ≤ q_tot := by linarith [Real.add_one_le_exp (-q_tot)]
  have heq := tvDist_map_pi_poissonMeasure_eq_of_ae_sum_le_one hX hsum
  dsimp only at heq; rw [heq]; nlinarith

/-- Probability-scale quadratic bound for single-step categorical-to-Poisson TV distance. -/
theorem tvDist_map_pi_poissonMeasure_div_two_le_sq_of_ae_sum_le_one {X : Ω → (ι → ℕ)}
    (hX : Measurable X) (hsum : ∀ᵐ ω ∂P, ∑ i : ι, X ω i ≤ 1) :
    let q : ι → ℝ≥0 := fun i ↦ ⟨P.real {ω | X ω = Pi.single i 1}, measureReal_nonneg⟩
    let q_tot : ℝ := ∑ i : ι, (q i : ℝ)
    tvDist (P.map X) (Measure.pi fun i : ι ↦ poissonMeasure (q i)) / 2 ≤ q_tot ^ 2 := by
  have h := tvDist_map_pi_poissonMeasure_le_two_mul_sq_of_ae_sum_le_one hX hsum
  dsimp only at h ⊢; linarith

end SingleStepAndLeCam

private lemma map_sum_pi_fin_pi_poissonMeasure {ι : Type*} [Fintype ι] :
    ∀ {n : ℕ} (p : Fin n → ι → ℝ≥0),
    (Measure.pi fun j : Fin n ↦ Measure.pi fun i : ι ↦ poissonMeasure (p j i)).map
        (fun x ↦ ∑ j : Fin n, x j) =
      Measure.pi fun i : ι ↦ poissonMeasure (∑ j : Fin n, p j i)
  | 0, p => by
      have h0 : (Measure.pi fun i : ι ↦ poissonMeasure (0 : ℝ≥0)) = Measure.dirac (0 : ι → ℕ) :=
        Measure.pi_eq fun s hs ↦ by
          rw [Measure.dirac_apply' (0 : ι → ℕ) (MeasurableSet.univ_pi hs)]
          by_cases hmem : (0 : ι → ℕ) ∈ Set.univ.pi s
          · rw [Set.indicator_of_mem hmem]
            refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
            have hi : (0 : ℕ) ∈ s i := hmem i (Set.mem_univ i)
            rw [TauCeti.Probability.poissonMeasure_zero, Measure.dirac_apply' _ (hs i),
              Set.indicator_of_mem hi]; rfl
          · rw [Set.indicator_of_notMem hmem]
            simp only [Set.mem_univ_pi, not_forall] at hmem; obtain ⟨i₀, hi₀⟩ := hmem
            have hnot : (0 : ℕ) ∉ s i₀ := hi₀
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [TauCeti.Probability.poissonMeasure_zero, Measure.dirac_apply' _ (hs i₀),
                Set.indicator_of_notMem hnot])).symm
      simp only [Finset.univ_eq_empty, Finset.sum_empty, h0]
      rw [Measure.pi_of_empty]; exact Measure.map_dirac' measurable_const _
  | n + 1, p => by
      let μ := fun j : Fin (n + 1) ↦ Measure.pi fun i : ι ↦ poissonMeasure (p j i)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ι → ℕ) 0
      have hmp : (Measure.pi μ).map e = (μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ) := by
        simpa [e, Fin.succAbove_zero] using (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hsum_eq : (fun x : Fin (n + 1) → (ι → ℕ) ↦ ∑ j : Fin (n + 1), x j) =
          (fun z : (ι → ℕ) × (ι → ℕ) ↦ z.1 + z.2) ∘
            (Prod.map id (fun y : Fin n → (ι → ℕ) ↦ ∑ j : Fin n, y j)) ∘ e :=
        funext fun x ↦ by simp [e, Fin.sum_univ_succ, Fin.tail]
      have hsum_tail : Measurable (fun y : Fin n → (ι → ℕ) ↦ ∑ j : Fin n, y j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
      rw [hsum_eq, ← Measure.map_map measurable_add
          ((measurable_id.prodMap hsum_tail).comp e.measurable),
        ← Measure.map_map (measurable_id.prodMap hsum_tail) e.measurable, hmp,
        ← Measure.map_prod_map (μ 0) (Measure.pi fun j : Fin n ↦ μ j.succ) measurable_id hsum_tail,
        Measure.map_id, map_sum_pi_fin_pi_poissonMeasure (fun j ↦ p j.succ)]
      change ((Measure.pi fun i : ι ↦ poissonMeasure (p 0 i)) ∗
        (Measure.pi fun i : ι ↦ poissonMeasure (∑ j : Fin n, p j.succ i))) = _
      rw [TauCeti.Probability.pi_poissonMeasure_conv_pi_poissonMeasure]
      exact congrArg Measure.pi <| funext fun i ↦ congrArg poissonMeasure
        (Fin.sum_univ_succ fun j : Fin (n + 1) ↦ p j i).symm

/-- Summing a finite independent family of multivariate independent-Poisson count vectors yields
an independent-Poisson count vector with coordinatewise summed rates. -/
theorem map_sum_pi_pi_poissonMeasure {J ι : Type*} [Fintype J] [Fintype ι] (p : J → ι → ℝ≥0) :
    (Measure.pi fun j : J ↦ Measure.pi fun i : ι ↦ poissonMeasure (p j i)).map
        (fun x ↦ ∑ j : J, x j) =
      Measure.pi fun i : ι ↦ poissonMeasure (∑ j : J, p j i) := by
  let e := Fintype.equivFin J
  let ePi : (Fin (Fintype.card J) → (ι → ℕ)) ≃ᵐ (J → (ι → ℕ)) :=
    MeasurableEquiv.piCongrLeft (fun _ : J ↦ ι → ℕ) e.symm
  have hmp := (measurePreserving_piCongrLeft
    (fun j : J ↦ Measure.pi fun i : ι ↦ poissonMeasure (p j i)) e.symm).map_eq
  have hsum_meas : Measurable (fun x : J → (ι → ℕ) ↦ ∑ j : J, x j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  rw [← hmp, Measure.map_map hsum_meas ePi.measurable]
  have hcomp : (fun x : J → (ι → ℕ) ↦ ∑ j : J, x j) ∘ ePi =
      fun y : Fin (Fintype.card J) → (ι → ℕ) ↦ ∑ k : Fin (Fintype.card J), y k := funext fun y ↦ by
    simp only [Function.comp_apply, ePi, piCongrLeft_const_apply, Equiv.symm_symm]
    exact Equiv.sum_comp e y
  rw [hcomp, map_sum_pi_fin_pi_poissonMeasure]
  exact congrArg Measure.pi <| funext fun i ↦ congrArg poissonMeasure
    (Equiv.sum_comp e.symm fun j ↦ p j i)

section BarbourLeCam

variable {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Barbour's Multivariate Le Cam Theorem (sharp exponential form)**: for mutually independent
at-most-one-hit count vectors `X : J → Ω → (ι → ℕ)`, the total-variation distance between
`∑ j, X j` and the independent Poisson product at rates `∑ j, P.real {ω | X j ω = Pi.single i 1}`
is at most `2 * ∑ j, p_tot j * (1 - exp (-p_tot j))`. -/
theorem tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_mul_one_sub_exp {X : J → Ω → (ι → ℕ)}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hsum : ∀ j, ∀ᵐ ω ∂P, ∑ i : ι, X j ω i ≤ 1) :
    let p : J → ι → ℝ≥0 := fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
    let p_tot : J → ℝ := fun j ↦ ∑ i : ι, (p j i : ℝ)
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω)
        (Measure.pi fun i : ι ↦ poissonMeasure (∑ j : J, p j i)) ≤
      2 * ∑ j : J, p_tot j * (1 - Real.exp (-p_tot j)) := by
  intro p p_tot
  let Q : Measure (J → (ι → ℕ)) :=
    Measure.pi fun j : J ↦ Measure.pi fun i : ι ↦ poissonMeasure (p j i)
  rw [← map_sum_pi_pi_poissonMeasure p]
  refine (tvDist_map_sum_le_of_iIndepFun hX (fun j ↦ measurable_pi_apply j) hind
    (iIndepFun_pi fun _ ↦ aemeasurable_id)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hQ_marg : Q.map (fun x : J → (ι → ℕ) ↦ x j) =
      Measure.pi fun i : ι ↦ poissonMeasure (p j i) := (measurePreserving_eval _ j).map_eq
  rw [hQ_marg, tvDist_map_pi_poissonMeasure_eq_of_ae_sum_le_one (hX j) (hsum j)]; ring

/-- Probability-scale **Barbour's Multivariate Le Cam Theorem (sharp exponential form)**. -/
theorem tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_mul_one_sub_exp {X : J → Ω → (ι → ℕ)}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hsum : ∀ j, ∀ᵐ ω ∂P, ∑ i : ι, X j ω i ≤ 1) :
    let p : J → ι → ℝ≥0 := fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
    let p_tot : J → ℝ := fun j ↦ ∑ i : ι, (p j i : ℝ)
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω)
        (Measure.pi fun i : ι ↦ poissonMeasure (∑ j : J, p j i)) / 2 ≤
      ∑ j : J, p_tot j * (1 - Real.exp (-p_tot j)) := by
  have h := tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_mul_one_sub_exp hX hind hsum
  dsimp only at h ⊢; linarith

/-- **Barbour's Multivariate Le Cam Theorem (quadratic form)**:
`tvDist (P.map fun ω ↦ ∑ j, X j ω) (Measure.pi fun i ↦ poissonMeasure (∑ j, p j i)) ≤
2 * ∑ j, (p_tot j) ^ 2`. -/
theorem tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_sq {X : J → Ω → (ι → ℕ)}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hsum : ∀ j, ∀ᵐ ω ∂P, ∑ i : ι, X j ω i ≤ 1) :
    let p : J → ι → ℝ≥0 := fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
    let p_tot : J → ℝ := fun j ↦ ∑ i : ι, (p j i : ℝ)
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω)
        (Measure.pi fun i : ι ↦ poissonMeasure (∑ j : J, p j i)) ≤
      2 * ∑ j : J, p_tot j ^ 2 := by
  intro p p_tot
  refine (tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_mul_one_sub_exp hX hind hsum).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) zero_le_two
  have hnn : 0 ≤ p_tot j := Finset.sum_nonneg fun i _ ↦ (p j i).coe_nonneg
  have hexp : 1 - Real.exp (-p_tot j) ≤ p_tot j := by linarith [Real.add_one_le_exp (-p_tot j)]
  nlinarith

/-- Probability-scale **Barbour's Multivariate Le Cam Theorem (quadratic form)**:
`tvDist ... / 2 ≤ ∑ j, (p_tot j) ^ 2`. -/
theorem tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_sq {X : J → Ω → (ι → ℕ)}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P)
    (hsum : ∀ j, ∀ᵐ ω ∂P, ∑ i : ι, X j ω i ≤ 1) :
    let p : J → ι → ℝ≥0 := fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
    let p_tot : J → ℝ := fun j ↦ ∑ i : ι, (p j i : ℝ)
    tvDist (P.map fun ω ↦ ∑ j : J, X j ω)
        (Measure.pi fun i : ι ↦ poissonMeasure (∑ j : J, p j i)) / 2 ≤
      ∑ j : J, p_tot j ^ 2 := by
  have h := tvDist_map_sum_pi_poissonMeasure_le_two_mul_sum_sq hX hind hsum
  dsimp only at h ⊢; linarith

end BarbourLeCam

/-- Domain-authentic positive and strictness witness for Barbour's multivariate Le Cam theorem on
`ι = Fin 2` with `J = Fin 2` independent categorical steps: the total-variation distance is
strictly positive and strictly smaller than the quadratic bound `∑ j, (p_tot j) ^ 2`. -/
theorem exists_fin_two_multivariateLeCam_pos_and_lt_sum_sq :
    ∃ (P : Measure (Fin 2 → (Fin 2 → ℕ))) (_ : IsProbabilityMeasure P),
      let X : Fin 2 → (Fin 2 → (Fin 2 → ℕ)) → (Fin 2 → ℕ) := fun j ω ↦ ω j
      let p : Fin 2 → Fin 2 → ℝ≥0 :=
        fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
      let p_tot : Fin 2 → ℝ := fun j ↦ ∑ i : Fin 2, (p j i : ℝ)
      iIndepFun X P ∧ (∀ j : Fin 2, ∀ᵐ ω ∂P, ∑ i : Fin 2, X j ω i ≤ 1) ∧
      0 < tvDist (P.map fun ω ↦ ∑ j : Fin 2, X j ω)
            (Measure.pi fun i : Fin 2 ↦ poissonMeasure (∑ j : Fin 2, p j i)) / 2 ∧
      tvDist (P.map fun ω ↦ ∑ j : Fin 2, X j ω)
            (Measure.pi fun i : Fin 2 ↦ poissonMeasure (∑ j : Fin 2, p j i)) / 2 <
        ∑ j : Fin 2, p_tot j ^ 2 := by
  let e0 : Fin 2 → ℕ := Pi.single (0 : Fin 2) 1
  let e1 : Fin 2 → ℕ := Pi.single (1 : Fin 2) 1
  let μ : Measure (Fin 2 → ℕ) := ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 2 → ℕ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac e0 + ENNReal.ofReal (1 / 4) • Measure.dirac e1
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let P : Measure (Fin 2 → (Fin 2 → ℕ)) := Measure.pi fun _ : Fin 2 ↦ μ
  refine ⟨P, inferInstance, ?_⟩
  let X : Fin 2 → (Fin 2 → (Fin 2 → ℕ)) → (Fin 2 → ℕ) := fun j ω ↦ ω j
  let p : Fin 2 → Fin 2 → ℝ≥0 :=
    fun j i ↦ ⟨P.real {ω | X j ω = Pi.single i 1}, measureReal_nonneg⟩
  let p_tot : Fin 2 → ℝ := fun j ↦ ∑ i : Fin 2, (p j i : ℝ)
  have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hind : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hμ_sum : ∀ᵐ v ∂μ, ∑ i : Fin 2, v i ≤ 1 := by
    rw [ae_iff]
    have h0 : (0 : Fin 2 → ℕ) ∉ {v : Fin 2 → ℕ | ¬ ∑ i : Fin 2, v i ≤ 1} := by simp
    have he0 : e0 ∉ {v : Fin 2 → ℕ | ¬ ∑ i : Fin 2, v i ≤ 1} := by simp [e0]
    have he1 : e1 ∉ {v : Fin 2 → ℕ | ¬ ∑ i : Fin 2, v i ≤ 1} := by simp [e1]
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem h0,
      Set.indicator_of_notMem he0, Set.indicator_of_notMem he1, mul_zero, add_zero]
  have hsum : ∀ j : Fin 2, ∀ᵐ ω ∂P, ∑ i : Fin 2, X j ω i ≤ 1 := fun j ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ μ) j).quasiMeasurePreserving.ae hμ_sum
  have hp_val (j i : Fin 2) : (p j i : ℝ) = 1 / 4 := by
    have hmp : P.map (X j) = μ := (measurePreserving_eval (fun _ : Fin 2 ↦ μ) j).map_eq
    have hpre : P.real {ω | X j ω = Pi.single i 1} = μ.real {Pi.single i 1} := by
      rw [← hmp, measureReal_def, measureReal_def,
        Measure.map_apply (hX j) (measurableSet_singleton _)]; rfl
    change P.real {ω | X j ω = Pi.single i 1} = 1 / 4; rw [hpre]
    have h00 : (0 : Fin 2 → ℕ) ≠ e0 := fun h ↦ by simpa [e0] using congrFun h 0
    have h01 : (0 : Fin 2 → ℕ) ≠ e1 := fun h ↦ by simpa [e1] using congrFun h 1
    have h10 : e0 ≠ e1 := fun h ↦ by simpa [e0, e1] using congrFun h 0
    fin_cases i
    · change μ.real {e0} = 1 / 4
      simp [μ, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _), h00, h10.symm]
    · change μ.real {e1} = 1 / 4
      simp [μ, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _), h01, h10]
  have hptot_val (j : Fin 2) : p_tot j = 1 / 2 := by
    simp only [p_tot, hp_val, Fin.sum_univ_two]; norm_num
  have hlam_val (i : Fin 2) : (∑ j : Fin 2, p j i : ℝ≥0) = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Fin.sum_univ_two, NNReal.coe_add, hp_val 0 i, hp_val 1 i]; norm_num
  refine ⟨hind, hsum, ?_, ?_⟩
  · let v3 : Fin 2 → ℕ := Pi.single (0 : Fin 2) 3
    have hS_meas : Measurable (fun ω : Fin 2 → (Fin 2 → ℕ) ↦ ∑ j : Fin 2, X j ω) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hX j
    have hzero : (P.map fun ω ↦ ∑ j : Fin 2, X j ω).real {v3} = 0 := by
      rw [measureReal_def, Measure.map_apply hS_meas (measurableSet_singleton v3)]
      have hnull : P {ω | ∑ j : Fin 2, X j ω = v3} = 0 :=
        measure_mono_null (s := {ω | ∑ j : Fin 2, X j ω = v3})
          (t := {ω | ¬ (∑ i : Fin 2, X 0 ω i ≤ 1 ∧ ∑ i : Fin 2, X 1 ω i ≤ 1)})
          (fun ω hω hle ↦ by
            have h0 : X 0 ω 0 ≤ 1 := by have := hle.1; rw [Fin.sum_univ_two] at this; omega
            have h1 : X 1 ω 0 ≤ 1 := by have := hle.2; rw [Fin.sum_univ_two] at this; omega
            have hv := congrFun hω 0
            simp only [Finset.sum_apply, Fin.sum_univ_two, v3, Pi.single_eq_same] at hv; omega)
          (ae_iff.mp ((hsum 0).and (hsum 1)))
      change (P {ω | ∑ j : Fin 2, X j ω = v3}).toReal = 0; rw [hnull, ENNReal.toReal_zero]
    have hpos : 0 < (Measure.pi fun i : Fin 2 ↦ poissonMeasure (∑ j : Fin 2, p j i)).real {v3} := by
      rw [pi_poissonMeasure_real_singleton, Fin.prod_univ_two]
      simp only [hlam_val, v3, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        poissonMeasure_real_singleton]; positivity
    have hbound := abs_measureReal_sub_le_tvDist_div_two
      (μ := P.map fun ω ↦ ∑ j : Fin 2, X j ω)
      (ν := Measure.pi fun i : Fin 2 ↦ poissonMeasure (∑ j : Fin 2, p j i))
      (by simp) (measurableSet_singleton v3)
    rw [hzero, zero_sub, abs_neg, abs_of_pos hpos] at hbound; exact lt_of_lt_of_le hpos hbound
  · have hbar := tvDist_map_sum_pi_poissonMeasure_div_two_le_sum_mul_one_sub_exp hX hind hsum
    change tvDist (P.map fun ω ↦ ∑ j : Fin 2, X j ω)
        (Measure.pi fun i : Fin 2 ↦ poissonMeasure (∑ j : Fin 2, p j i)) / 2 ≤
      ∑ j : Fin 2, p_tot j * (1 - Real.exp (-p_tot j)) at hbar
    refine hbar.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_)
    change p_tot j * (1 - Real.exp (-p_tot j)) < p_tot j ^ 2; rw [hptot_val j]
    have hexp : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
    nlinarith

end MultivariateLeCam

end ProbabilityTheory
