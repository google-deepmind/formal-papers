module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.Condexp

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.Invariant

/-!
# Ergodic Decomposition of Invariant Probability Measures

On a standard Borel space $(\Omega, \mathcal{B})$, regular conditional probability given the
invariant $\sigma$-algebra $\mathcal{I}_T$ (`MeasurableSpace.invariants T`) disintegrates any finite
$T$-invariant measure $\mu$ into $T$-invariant probability fibers almost every one of which is
ergodic, while the induced mixing law on the Giry space `ProbabilityMeasure Ω` is uniquely
determined by Choquet barycenter reconstruction:

1. **Generating set-algebra criterion**: for a $\nu$-preserving map $T : \Omega \to \Omega$ on a
   finite measure space and a generating set algebra $\mathcal{A}$, $T$ is ergodic iff
   $\frac{1}{n}\sum_{k=0}^{n-1} \nu_{\mathbb{R}}(A \cap T^{-k} A)\,\nu_{\mathbb{R}}(\Omega) \to
   \nu_{\mathbb{R}}(A)^2$ for all $A \in \mathcal{A}$
   (`MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra`).
2. **Ergodic component kernel and mixing measure**: `ProbabilityTheory.ergodicComponentKernel`,
   `ProbabilityTheory.ergodicComponentProbMeasure`, and `ProbabilityTheory.ergodicMixingMeasure`
   package regular conditional probability given `MeasurableSpace.invariants T` as a Markov kernel
   on $(\Omega, \mathcal{B})$ and push $\mu$ forward to `ProbabilityMeasure Ω`.
3. **Ergodic decomposition theorem**: pointwise $T$-orbit invariance of fibers
   (`ProbabilityTheory.ergodicComponentKernel_comp_apply`), disintegration and conditional
   expectation representation (`ProbabilityTheory.ergodicComponentKernel_comp_self`,
   `ProbabilityTheory.ergodicMixingMeasure_bind`,
   `ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel`), and
   $\mu$-almost-everywhere $T$-invariance, ergodicity, and fiberwise Birkhoff convergence
   (`ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel`,
   `ProbabilityTheory.ae_ergodic_ergodicComponentKernel`,
   `ProbabilityTheory.ae_tendsto_birkhoffAverage_integral_ergodicComponentKernel`).
4. **Giry measurability, Choquet uniqueness, and witnesses**: Giry measurability of $T$-ergodic
   probability measures (`ProbabilityTheory.measurableSet_ergodic_probabilityMeasure`), Choquet
   barycenter uniqueness (`ProbabilityTheory.eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic`),
   Dirac characterization (`ProbabilityTheory.ergodic_iff_ergodicMixingMeasure_eq_dirac`), and
   proper-mixture vs Dirac witnesses on `(Bool, uniformBoolMeasure)`.

## Main declarations

* `MeasureTheory.MeasurePreserving.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra`,
  `MeasureTheory.MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra`:
  generating set-algebra criterion for ergodicity.
* `ProbabilityTheory.ergodicComponentKernel`, `ProbabilityTheory.ergodicComponentProbMeasure`,
  `ProbabilityTheory.ergodicMixingMeasure`: invariant conditional component kernel, bundled fiber
  probability measure, and Giry mixing measure.
* `ProbabilityTheory.ergodicComponentKernel_comp_apply`,
  `ProbabilityTheory.ergodicComponentKernel_comp_self`,
  `ProbabilityTheory.ergodicMixingMeasure_bind`,
  `ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel`,
  `ProbabilityTheory.ae_ergodic_ergodicComponentKernel`,
  `ProbabilityTheory.ae_tendsto_birkhoffAverage_integral_ergodicComponentKernel`:
  the ergodic decomposition theorem.
* `ProbabilityTheory.measurableSet_ergodic_probabilityMeasure`,
  `ProbabilityTheory.eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic`,
  `ProbabilityTheory.ergodic_iff_ergodicMixingMeasure_eq_dirac`:
  Giry measurability and Choquet uniqueness of the ergodic mixing measure.
* `ProbabilityTheory.ergodicMixingMeasure_uniformBoolMeasure_id`,
  `ProbabilityTheory.ergodicMixingMeasure_uniformBoolMeasure_not`,
  `ProbabilityTheory.forall_ne_dirac_ergodicMixingMeasure_uniformBoolMeasure_id`,
  `ProbabilityTheory.exists_nontrivial_ergodicMixingMeasure_dirac_and_not_dirac`:
  concrete non-Dirac and Dirac decomposition witnesses on `Bool`.

## References

* Renaud Leplaideur, *On the speed of convergence of the pressure function at zero temperature*,
  arXiv:2501.10932 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

section GeneratingSetAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {T : Ω → Ω}

private lemma abs_measureReal_inter_preimage_sub_le [IsFiniteMeasure ν]
    (hT : MeasurePreserving T ν ν) {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hTE : T ⁻¹' E = E) (k : ℕ) :
    |ν.real (A ∩ T^[k] ⁻¹' A) - ν.real E| ≤ 2 * ν.real (A ∆ E) := by
  have hTk : MeasurePreserving (T^[k]) ν ν := hT.iterate k
  have hEk : T^[k] ⁻¹' E = E := IsFixedPt.preimage_iterate hTE k
  have hsub : (A ∩ T^[k] ⁻¹' A) ∆ E ⊆ (A ∆ E) ∪ T^[k] ⁻¹' (A ∆ E) := by
    intro x hx
    have hxE : T^[k] x ∈ E ↔ x ∈ E := by rw [← mem_preimage, hEk]
    simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hx ⊢
    grind
  calc
    |ν.real (A ∩ T^[k] ⁻¹' A) - ν.real E|
        ≤ ν.real ((A ∩ T^[k] ⁻¹' A) ∆ E) :=
          abs_measureReal_sub_le_measureReal_symmDiff
            (hA.inter (hTk.measurable hA)).nullMeasurableSet hE.nullMeasurableSet
    _ ≤ ν.real (A ∆ E) + ν.real (T^[k] ⁻¹' (A ∆ E)) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * ν.real (A ∆ E) := by
          rw [hTk.measureReal_preimage (hA.symmDiff hE).nullMeasurableSet]; ring

/-- **Generating set-algebra criterion for ergodicity on a finite measure space.** If $\mathcal{A}$
is an algebra of sets generating the measurable space on $\Omega$ and $T : \Omega \to \Omega$
preserves a finite measure $\nu$, then $T$ is ergodic with respect to $\nu$ if and only if
$\frac{1}{n}\sum_{k=0}^{n-1} \nu_{\mathbb{R}}(A \cap T^{-k} A)\,\nu_{\mathbb{R}}(\Omega)$ converges
to $\nu_{\mathbb{R}}(A)^2$ for every $A \in \mathcal{A}$. -/
theorem MeasurePreserving.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {𝒜 : Set (Set Ω)} (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    Ergodic T ν ↔
      ∀ A ∈ 𝒜,
        Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ)
          atTop (𝓝 ((ν.real A) ^ 2)) := by
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  refine ⟨fun herg A hA ↦ ?_, fun hlim ↦ ?_⟩
  · simpa only [inter_comm, sq] using
      (hT.ergodic_iff_tendsto_cesaro_measureReal_inter.mp herg) A A (h𝒜_meas hA) (h𝒜_meas hA)
  · refine Ergodic.of_preimage_eq hT fun E hE hTE ↦ ?_
    have hcov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ 𝒜 ∧ ν (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, countable_singleton Set.univ, singleton_subset_iff.mpr h𝒜.univ_mem, by simp⟩
    have h_eq : (ν.real E) ^ 2 = ν.real E * ν.real Set.univ := by
      suffices hzero : |(ν.real E) ^ 2 - ν.real E * ν.real Set.univ| ≤ 0 from
        sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let M : ℝ := 4 * ν.real Set.univ + 1
      have hM_pos : 0 < M := by positivity
      let δ : ℝ := ε / M
      have hδ_pos : 0 < δ := div_pos hε hM_pos
      obtain ⟨A, hA_mem, hAE_lt⟩ :=
        exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing hcov hgen.symm hE
          (ENNReal.ofReal_pos.mpr hδ_pos)
      have hA_meas : MeasurableSet A := h𝒜_meas hA_mem
      have hAE_real : ν.real (A ∆ E) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ_pos.le hAE_lt.le
      have hces_bound : ∀ᶠ n : ℕ in atTop,
          |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ -
              ν.real E * ν.real Set.univ| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hconst : ν.real E * ν.real Set.univ =
            (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ν.real E * ν.real Set.univ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_pos.ne', one_mul]
        rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        calc
          (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n,
              (ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ - ν.real E * ν.real Set.univ)|
              ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
                  |ν.real (A ∩ T^[k] ⁻¹' A) * ν.real Set.univ - ν.real E * ν.real Set.univ| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (2 * ν.real (A ∆ E) * ν.real Set.univ) := by
                gcongr with k
                rw [← sub_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
                exact mul_le_mul_of_nonneg_right
                  (abs_measureReal_inter_preimage_sub_le hT hA_meas hE hTE k) measureReal_nonneg
          _ = 2 * ν.real (A ∆ E) * ν.real Set.univ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hlim_bound :
          |(ν.real A) ^ 2 - ν.real E * ν.real Set.univ| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ :=
        le_of_tendsto (((hlim A hA_mem).sub_const (ν.real E * ν.real Set.univ)).abs) hces_bound
      have hsq_bound :
          |(ν.real E) ^ 2 - (ν.real A) ^ 2| ≤ 2 * ν.real (A ∆ E) * ν.real Set.univ := by
        have hfac : (ν.real E) ^ 2 - (ν.real A) ^ 2 =
            (ν.real E - ν.real A) * (ν.real E + ν.real A) := by ring
        have hdiff : |ν.real E - ν.real A| ≤ ν.real (A ∆ E) := by
          rw [abs_sub_comm]
          exact abs_measureReal_sub_le_measureReal_symmDiff
            hA_meas.nullMeasurableSet hE.nullMeasurableSet
        have hsum_nonneg : 0 ≤ ν.real E + ν.real A :=
          add_nonneg measureReal_nonneg measureReal_nonneg
        have hsum_le : ν.real E + ν.real A ≤ 2 * ν.real Set.univ := by
          linarith [measureReal_mono (subset_univ E) (μ := ν),
            measureReal_mono (subset_univ A) (μ := ν)]
        rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
        exact (mul_le_mul hdiff hsum_le hsum_nonneg measureReal_nonneg).trans_eq (by ring)
      calc
        |(ν.real E) ^ 2 - ν.real E * ν.real Set.univ|
            = |((ν.real E) ^ 2 - (ν.real A) ^ 2) +
                ((ν.real A) ^ 2 - ν.real E * ν.real Set.univ)| := by ring_nf
        _ ≤ |(ν.real E) ^ 2 - (ν.real A) ^ 2| +
              |(ν.real A) ^ 2 - ν.real E * ν.real Set.univ| := abs_add_le _ _
        _ ≤ 4 * ν.real (A ∆ E) * ν.real Set.univ := by linarith
        _ ≤ 4 * δ * ν.real Set.univ := by gcongr
        _ ≤ M * δ := by dsimp [M]; nlinarith [measureReal_nonneg (μ := ν) (s := Set.univ)]
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    have hprod : ν.real E * ν.real Eᶜ = 0 := by rw [measureReal_compl hE]; linarith
    rcases mul_eq_zero.mp hprod with hE0 | hEc0
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hE0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (ae_iff.mpr (by simpa using hE0.resolve_right (measure_ne_top ν E))))
    · rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEc0
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inl (ae_iff.mpr (hEc0.resolve_right (measure_ne_top ν Eᶜ))))

/-- **Generating set-algebra criterion for ergodicity on a probability space.** If $\mathcal{A}$ is
an algebra of sets generating the measurable space on $\Omega$ and $T : \Omega \to \Omega$ preserves
a probability measure $\nu$, then $T$ is ergodic with respect to $\nu$ if and only if
$\frac{1}{n}\sum_{k=0}^{n-1} \nu_{\mathbb{R}}(A \cap T^{-k} A) \to \nu_{\mathbb{R}}(A)^2$ for every
$A \in \mathcal{A}$. -/
theorem MeasurePreserving.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
    [IsProbabilityMeasure ν] (hT : MeasurePreserving T ν ν) {𝒜 : Set (Set Ω)}
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω›) :
    Ergodic T ν ↔
      ∀ A ∈ 𝒜,
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ν.real (A ∩ T^[k] ⁻¹' A))
          atTop (𝓝 ((ν.real A) ^ 2)) := by
  simpa only [probReal_univ, mul_one] using
    hT.ergodic_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜 hgen

end GeneratingSetAlgebra

end MeasureTheory

namespace ProbabilityTheory

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- The **ergodic component kernel** of a finite measure $\mu$ on a standard Borel space $\Omega$
with respect to a self-map $T : \Omega \to \Omega$: the regular conditional probability kernel
`condExpKernel μ (MeasurableSpace.invariants T)` viewed as a Markov kernel on $(\Omega,
\mathcal{B})$ along the sub-$\sigma$-algebra inclusion `MeasurableSpace.invariants_le T`. -/
noncomputable def ergodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Kernel Ω Ω :=
  (condExpKernel μ (MeasurableSpace.invariants T)).comap id
    (measurable_id'' (MeasurableSpace.invariants_le T))

/-- Definitional expansion of `ProbabilityTheory.ergodicComponentKernel`. -/
lemma ergodicComponentKernel_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicComponentKernel μ T =
      (condExpKernel μ (MeasurableSpace.invariants T)).comap id
        (measurable_id'' (MeasurableSpace.invariants_le T)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.ergodicComponentKernel` agrees with
`ProbabilityTheory.condExpKernel` given `MeasurableSpace.invariants T`. -/
@[grind =]
lemma ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    ergodicComponentKernel μ T ω = condExpKernel μ (MeasurableSpace.invariants T) ω := by rfl

/-- `ProbabilityTheory.ergodicComponentKernel` is a Markov kernel. -/
instance instIsMarkovKernelErgodicComponentKernel (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) : IsMarkovKernel (ergodicComponentKernel μ T) := by
  rw [ergodicComponentKernel_def]; infer_instance

/-- The fiber of `ProbabilityTheory.ergodicComponentKernel` at $\omega \in \Omega$, bundled as an
element of the Giry space `MeasureTheory.ProbabilityMeasure Ω`. -/
noncomputable def ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) : ProbabilityMeasure Ω :=
  ⟨ergodicComponentKernel μ T ω, inferInstance⟩

/-- Definitional expansion of `ProbabilityTheory.ergodicComponentProbMeasure`. -/
lemma ergodicComponentProbMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    ergodicComponentProbMeasure μ T ω = ⟨ergodicComponentKernel μ T ω, inferInstance⟩ := by rfl

/-- Coercing `ProbabilityTheory.ergodicComponentProbMeasure` to `MeasureTheory.Measure Ω` recovers
the fiber of `ProbabilityTheory.ergodicComponentKernel`. -/
@[simp, grind =]
lemma coe_ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) (ω : Ω) :
    (ergodicComponentProbMeasure μ T ω : Measure Ω) = ergodicComponentKernel μ T ω := by rfl

/-- The fiber map `ProbabilityTheory.ergodicComponentProbMeasure` is measurable into the Giry space
`MeasureTheory.ProbabilityMeasure Ω`. -/
@[fun_prop]
theorem measurable_ergodicComponentProbMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Measurable (ergodicComponentProbMeasure μ T) :=
  (ergodicComponentKernel μ T).measurable.subtype_mk

/-- The **ergodic mixing measure** $\pi_{\mu, T}$ on `MeasureTheory.ProbabilityMeasure Ω`, defined
as the pushforward of $\mu$ along `ProbabilityTheory.ergodicComponentProbMeasure`. -/
noncomputable def ergodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    Measure (ProbabilityMeasure Ω) :=
  μ.map (ergodicComponentProbMeasure μ T)

/-- Definitional expansion of `ProbabilityTheory.ergodicMixingMeasure`. -/
lemma ergodicMixingMeasure_def (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicMixingMeasure μ T = μ.map (ergodicComponentProbMeasure μ T) := by rfl

/-- Evaluation of `ProbabilityTheory.ergodicMixingMeasure` on a Giry-measurable subset of
`MeasureTheory.ProbabilityMeasure Ω`. -/
lemma ergodicMixingMeasure_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    {W : Set (ProbabilityMeasure Ω)} (hW : MeasurableSet W) :
    ergodicMixingMeasure μ T W = μ (ergodicComponentProbMeasure μ T ⁻¹' W) :=
  Measure.map_apply (measurable_ergodicComponentProbMeasure μ T) hW

/-- For a finite measure $\mu$, `ProbabilityTheory.ergodicMixingMeasure` is a finite measure on
`MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsFiniteMeasureErgodicMixingMeasure (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    IsFiniteMeasure (ergodicMixingMeasure μ T) := by
  rw [ergodicMixingMeasure_def]; infer_instance

/-- For a probability measure $\mu$, `ProbabilityTheory.ergodicMixingMeasure` is a probability
measure on `MeasureTheory.ProbabilityMeasure Ω`. -/
instance instIsProbabilityMeasureErgodicMixingMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) : IsProbabilityMeasure (ergodicMixingMeasure μ T) :=
  ⟨by rw [ergodicMixingMeasure_apply μ T MeasurableSet.univ, preimage_univ, measure_univ]⟩

end Definitions

section OrbitInvarianceAndDisintegration

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- **Invariant measurability of fibers.** For every measurable set $s \subseteq \Omega$, the fiber
evaluation $\omega \mapsto \kappa_{\mu, T}(\omega, s)$ is measurable with respect to the invariant
sub-$\sigma$-algebra `MeasurableSpace.invariants T`. -/
theorem measurable_invariants_ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    Measurable[MeasurableSpace.invariants T] (fun ω ↦ ergodicComponentKernel μ T ω s) := by
  simpa only [ergodicComponentKernel_apply] using measurable_condExpKernel hs

/-- **Orbit invariance of bundled fiber probability measures.** Every bundled fiber
`ergodicComponentProbMeasure μ T` is strictly constant along forward steps of $T$. -/
@[simp]
theorem ergodicComponentProbMeasure_comp_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) :
    ergodicComponentProbMeasure μ T (T ω) = ergodicComponentProbMeasure μ T ω := by
  apply TauCeti.MeasureTheory.probabilityMeasureCode_injective
  funext s
  simp only [TauCeti.MeasureTheory.probabilityMeasureCode_apply, coe_ergodicComponentProbMeasure]
  exact congrFun (MeasurableSpace.comp_eq_of_measurable_invariants
    (measurable_invariants_ergodicComponentKernel_apply μ T
      (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s))) ω

/-- **Orbit invariance of ergodic component fibers.** Every fiber of
`ProbabilityTheory.ergodicComponentKernel` satisfies $\kappa_{\mu, T}(T\omega, \cdot) =
\kappa_{\mu, T}(\omega, \cdot)$ pointwise for all $\omega \in \Omega$. -/
@[simp]
theorem ergodicComponentKernel_comp_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    (ω : Ω) :
    ergodicComponentKernel μ T (T ω) = ergodicComponentKernel μ T ω :=
  congrArg ProbabilityMeasure.toMeasure (ergodicComponentProbMeasure_comp_apply μ T ω)

/-- **Disintegration identity (kernel composition form).** Composing
`ProbabilityTheory.ergodicComponentKernel` with $\mu$ reconstructs $\mu$. -/
@[simp]
theorem ergodicComponentKernel_comp_self (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    ergodicComponentKernel μ T ∘ₘ μ = μ := by
  have hm : MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le T
  ext s hs
  rw [Measure.bind_apply hs (ergodicComponentKernel μ T).aemeasurable,
    ← lintegral_trim hm (measurable_invariants_ergodicComponentKernel_apply μ T hs)]
  have hcongr :
      ∫⁻ ω, ergodicComponentKernel μ T ω s ∂(μ.trim hm) =
        ∫⁻ ω, condExpKernel μ (MeasurableSpace.invariants T) ω s ∂(μ.trim hm) :=
    lintegral_congr fun ω ↦ by rw [ergodicComponentKernel_apply]
  have hbind_trim :
      (condExpKernel μ (MeasurableSpace.invariants T) ∘ₘ μ.trim hm) s =
        ∫⁻ ω, condExpKernel μ (MeasurableSpace.invariants T) ω s ∂(μ.trim hm) :=
    Measure.bind_apply hs (condExpKernel μ (MeasurableSpace.invariants T)).aemeasurable
  rw [hcongr, ← hbind_trim, condExpKernel_comp_trim hm]

/-- **Disintegration identity (setwise Lebesgue integral form).** For every measurable set
$s \subseteq \Omega$, $\int^- \omega,\, \kappa_{\mu, T}(\omega, s)\,d\mu(\omega) = \mu(s)$. -/
theorem lintegral_ergodicComponentKernel_apply (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ ω, ergodicComponentKernel μ T ω s ∂μ = μ s := by
  rw [← Measure.bind_apply hs (ergodicComponentKernel μ T).aemeasurable,
    ergodicComponentKernel_comp_self]

/-- **Barycenter reconstruction for the ergodic mixing measure.** Binding
`ProbabilityTheory.ergodicMixingMeasure` along `ProbabilityMeasure.toMeasure` recovers $\mu$. -/
@[simp]
theorem ergodicMixingMeasure_bind (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → Ω) :
    (ergodicMixingMeasure μ T).bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtypeVal
  rw [ergodicMixingMeasure_def,
    Measure.bind_map (measurable_ergodicComponentProbMeasure μ T).aemeasurable hcoe.aemeasurable]
  exact ergodicComponentKernel_comp_self μ T

/-- **Conditional expectation representation.** For every Bochner-integrable observable
$f : \Omega \to F$ into a real Banach space $F$, the conditional expectation
$\mu[f \mid \mathcal{I}_T]$ agrees $\mu$-almost everywhere with fiberwise integration against
`ProbabilityTheory.ergodicComponentKernel`. -/
theorem condExp_invariants_ae_eq_integral_ergodicComponentKernel {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure Ω} [IsFiniteMeasure μ]
    (T : Ω → Ω) {f : Ω → F} (hf : Integrable f μ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂(ergodicComponentKernel μ T ω) := by
  simpa only [ergodicComponentKernel_apply] using
    condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le T) hf

end OrbitInvarianceAndDisintegration

section AeInvarianceAndErgodicity

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- **Almost-everywhere $T$-invariance of ergodic component fibers.** If $T : \Omega \to \Omega$
preserves a finite measure $\mu$ on a standard Borel space $\Omega$, then for $\mu$-almost every
$\omega \in \Omega$, $T$ preserves the probability measure `ergodicComponentKernel μ T ω`. -/
theorem ae_measurePreserving_ergodicComponentKernel [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, MeasurePreserving T (ergodicComponentKernel μ T ω) (ergodicComponentKernel μ T ω) := by
  have hmap :=
    TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant (m := MeasurableSpace.invariants T) hT
      fun s hs ↦ by rw [hs.2]
  filter_upwards [hmap] with ω hω
  rw [ergodicComponentKernel_apply]; exact ⟨hT.measurable, hω⟩

private lemma ae_fiber_const_ergodicComponentKernel_real [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, ∀ᵐ y ∂(ergodicComponentKernel μ T ω),
      (ergodicComponentKernel μ T y).real A = (ergodicComponentKernel μ T ω).real A := by
  let κ : Kernel Ω Ω := ergodicComponentKernel μ T
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hm : MeasurableSpace.invariants T ≤ ‹MeasurableSpace Ω› := MeasurableSpace.invariants_le T
  have hg_meas_inv : Measurable[MeasurableSpace.invariants T] g :=
    ENNReal.measurable_toReal.comp (measurable_invariants_ergodicComponentKernel_apply μ T hA)
  have hg_meas : Measurable g := hg_meas_inv.mono hm le_rfl
  have hg_bound : ∀ ω : Ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_meas_inv : Measurable[MeasurableSpace.invariants T] (fun ω ↦ (g ω) ^ 2) :=
    hg_meas_inv.pow_const 2
  have hg2_bound : ∀ ω : Ω, ‖(g ω) ^ 2‖ ≤ 1 := fun ω ↦ by
    rw [norm_pow, sq_le_one_iff_abs_le_one, abs_norm]; exact hg_bound ω
  have hg2_int : Integrable (fun ω ↦ (g ω) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hce1 : ∀ᵐ ω ∂μ, ∫ y, g y ∂(κ ω) = g ω := by
    have h1 := condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg_int
    rw [condExp_of_stronglyMeasurable hm hg_meas_inv.stronglyMeasurable hg_int] at h1
    exact h1.symm
  have hce2 : ∀ᵐ ω ∂μ, ∫ y, (g y) ^ 2 ∂(κ ω) = (g ω) ^ 2 := by
    have h2 := condExp_invariants_ae_eq_integral_ergodicComponentKernel T hg2_int
    rw [condExp_of_stronglyMeasurable hm hg2_meas_inv.stronglyMeasurable hg2_int] at h2
    exact h2.symm
  filter_upwards [hce1, hce2] with ω hω1 hω2
  have hg_int_ω : Integrable g (κ ω) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
  have hg2_int_ω : Integrable (fun y ↦ (g y) ^ 2) (κ ω) :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1
      (Eventually.of_forall hg2_bound)
  have hsub_int_ω : Integrable (fun y ↦ (g y) ^ 2 - 2 * g ω * g y) (κ ω) :=
    hg2_int_ω.sub (hg_int_ω.const_mul (2 * g ω))
  have hexp_pt : ∀ y : Ω, (g y - g ω) ^ 2 = ((g y) ^ 2 - 2 * g ω * g y) + (g ω) ^ 2 := fun y ↦ by
    ring
  have hsq_int_ω : Integrable (fun y ↦ (g y - g ω) ^ 2) (κ ω) :=
    (hsub_int_ω.add (integrable_const ((g ω) ^ 2))).congr
      (Eventually.of_forall fun y ↦ (hexp_pt y).symm)
  have hint_sq_zero : ∫ y, (g y - g ω) ^ 2 ∂(κ ω) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall hexp_pt),
      integral_add hsub_int_ω (integrable_const ((g ω) ^ 2)),
      integral_sub hg2_int_ω (hg_int_ω.const_mul (2 * g ω)),
      integral_const_mul, integral_const, probReal_univ, one_smul, hω1, hω2]
    ring
  have hae_zero : (fun y ↦ (g y - g ω) ^ 2) =ᵐ[κ ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun y ↦ sq_nonneg _) hsq_int_ω).mp
      hint_sq_zero
  filter_upwards [hae_zero] with y hy using sub_eq_zero.mp (sq_eq_zero_iff.mp hy)

private lemma ae_tendsto_cesaro_ergodicComponentKernel_inter [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {A : Set Ω} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ergodicComponentKernel μ T ω).real (A ∩ T^[k] ⁻¹' A))
        atTop (𝓝 (((ergodicComponentKernel μ T ω).real A) ^ 2)) := by
  let κ : Kernel Ω Ω := ergodicComponentKernel μ T
  let f : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  let g : Ω → ℝ := fun ω ↦ (κ ω).real A
  have hf_meas : Measurable f := measurable_const.indicator hA
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hce_g : μ[f | MeasurableSpace.invariants T] =ᵐ[μ] g := by
    filter_upwards [condExp_invariants_ae_eq_integral_ergodicComponentKernel T hf_int] with ω hω
    rw [hω]; simpa only [f, g, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
  have hbirk_μ : ∀ᵐ y ∂(κ ∘ₘ μ), Tendsto (fun n ↦ birkhoffAverage ℝ T f n y) atTop (𝓝 (g y)) := by
    rw [ergodicComponentKernel_comp_self μ T]
    filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf_int, hce_g] with y hy hgy
    rwa [hgy] at hy
  filter_upwards [Measure.ae_ae_of_ae_comp hbirk_μ,
    ae_fiber_const_ergodicComponentKernel_real (T := T) hA] with ω hω_birk hω_const
  have hpt : ∀ᵐ y ∂(κ ω),
      Tendsto (fun n ↦ f y * birkhoffAverage ℝ T f n y) atTop (𝓝 (f y * g ω)) := by
    filter_upwards [hω_birk, hω_const] with y hy hgy
    dsimp only [g, κ] at hy ⊢; rw [hgy] at hy; exact hy.const_mul (f y)
  have hba_meas : ∀ n : ℕ, Measurable (fun y ↦ f y * birkhoffAverage ℝ T f n y) := fun n ↦ by
    have hsum_meas : Measurable (birkhoffSum T f n) := by
      induction n with
      | zero => rw [birkhoffSum_zero]; exact measurable_zero
      | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hf_meas.comp (hT.measurable.iterate k))
    exact hf_meas.mul (hsum_meas.const_smul (n : ℝ)⁻¹)
  have hba_bound : ∀ (n : ℕ) (y : Ω), ‖f y * birkhoffAverage ℝ T f n y‖ ≤ 1 := fun n y ↦ by
    have hf_le : ∀ z : Ω, |f z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ A <;> simp [f, hz]
    have hsum_le : |birkhoffSum T f n y| ≤ n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [birkhoffSum_succ_apply, Nat.cast_add, Nat.cast_one]
        exact (abs_add_le _ _).trans (add_le_add ih (hf_le _))
    have havg_le : |birkhoffAverage ℝ T f n y| ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans_eq
          (inv_mul_cancel₀ hn_pos.ne'))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hf_le y) havg_le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hdom :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hba_meas n).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun n ↦ Eventually.of_forall (hba_bound n)) hpt
  have hlim_val : ∫ y, f y * g ω ∂(κ ω) = ((κ ω).real A) ^ 2 := by
    rw [integral_mul_const]
    have hf_int_ω : ∫ y, f y ∂(κ ω) = (κ ω).real A := by
      simpa only [f, smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hA
    rw [hf_int_ω]; exact (sq ((κ ω).real A)).symm
  have hterm_val : ∀ n : ℕ,
      ∫ y, f y * birkhoffAverage ℝ T f n y ∂(κ ω) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (κ ω).real (A ∩ T^[k] ⁻¹' A) := fun n ↦ by
    have hfn : (fun y ↦ f y * birkhoffAverage ℝ T f n y) =
        fun y ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A ∩ T^[k] ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y := by
      ext y
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [← mul_assoc, mul_comm (f y), mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hyA : y ∈ A <;> by_cases hyk : T^[k] y ∈ A <;> simp [f, hyA, hyk]
    rw [hfn, integral_const_mul]; congr 1
    rw [integral_finsetSum (Finset.range n) fun k _ ↦
      (integrable_const (1 : ℝ)).indicator (hA.inter ((hT.measurable.iterate k) hA))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [smul_eq_mul, mul_one] using
      integral_indicator_const (1 : ℝ) (hA.inter ((hT.measurable.iterate k) hA))
  exact (hlim_val ▸ hdom).congr hterm_val

/-- **Almost-everywhere ergodicity of ergodic component fibers.** If $T : \Omega \to \Omega$
preserves a finite measure $\mu$ on a standard Borel space $\Omega$, then for $\mu$-almost every
$\omega \in \Omega$, $T$ is ergodic with respect to `ergodicComponentKernel μ T ω`. -/
theorem ae_ergodic_ergodicComponentKernel [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    ∀ᵐ ω ∂μ, Ergodic T (ergodicComponentKernel μ T ω) := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hall : ∀ᵐ ω ∂μ, ∀ A ∈ 𝒜,
      Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ergodicComponentKernel μ T ω).real (A ∩ T^[k] ⁻¹' A))
        atTop (𝓝 (((ergodicComponentKernel μ T ω).real A) ^ 2)) :=
    (ae_ball_iff h𝒜_count).mpr fun A hA ↦
      ae_tendsto_cesaro_ergodicComponentKernel_inter hT
        (h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA)
  filter_upwards [ae_measurePreserving_ergodicComponentKernel hT, hall] with ω hmp hces
  exact (hmp.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜 h𝒜_gen).mpr hces

/-- **Fiberwise Birkhoff ergodic limit.** If $T : \Omega \to \Omega$ preserves a finite measure
$\mu$ on a standard Borel space $\Omega$ and $f : \Omega \to \mathbb{R}$ is $\mu$-integrable, then
for $\mu$-almost every $\omega \in \Omega$, the Birkhoff time averages $A_n f(\omega)$ converge to
$\int_\Omega f(y)\,\kappa_{\mu, T}(\omega, dy)$. -/
theorem ae_tendsto_birkhoffAverage_integral_ergodicComponentKernel [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n ω) atTop
      (𝓝 (∫ y, f y ∂(ergodicComponentKernel μ T ω))) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf,
    condExp_invariants_ae_eq_integral_ergodicComponentKernel T hf] with ω hlim hce
  rwa [hce] at hlim

end AeInvarianceAndErgodicity

section GiryMeasurability

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]

/-- **Giry measurability of the set of ergodic probability measures.** On a countably generated
measurable space $\Omega$, for any measurable map $T : \Omega \to \Omega$, the subset
$\{P \in \mathcal{P}(\Omega) \mid \text{$T$ is ergodic with respect to $P$}\}$ belongs to the Giry
$\sigma$-algebra on `MeasureTheory.ProbabilityMeasure Ω`. -/
theorem measurableSet_ergodic_probabilityMeasure {T : Ω → Ω} (hT : Measurable T) :
    MeasurableSet {P : ProbabilityMeasure Ω | Ergodic T (P : Measure Ω)} := by
  let 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have h𝒜 : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have h𝒜_gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace Ω› :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have h𝒜_meas : ∀ ⦃A : Set Ω⦄, A ∈ 𝒜 → MeasurableSet A := fun A hA ↦
    h𝒜_gen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hchar :
      {P : ProbabilityMeasure Ω | Ergodic T (P : Measure Ω)} =
        (⋂ A ∈ 𝒜, {P : ProbabilityMeasure Ω | (P : Measure Ω) (T ⁻¹' A) = (P : Measure Ω) A}) ∩
          ⋂ A ∈ 𝒜, {P : ProbabilityMeasure Ω |
            Tendsto (fun n : ℕ ↦
              (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (P : Measure Ω).real (A ∩ T^[k] ⁻¹' A))
              atTop (𝓝 (((P : Measure Ω).real A) ^ 2))} := by
    ext P
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun herg ↦ ⟨fun A hA ↦ herg.toMeasurePreserving.measure_preimage
        (h𝒜_meas hA).nullMeasurableSet,
      (herg.toMeasurePreserving.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra
        h𝒜 h𝒜_gen).mp herg⟩, ?_⟩
    rintro ⟨hinv, hces⟩
    have hmap_prob : IsProbabilityMeasure ((P : Measure Ω).map T) :=
      ⟨by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hmp : MeasurePreserving T (P : Measure Ω) (P : Measure Ω) := by
      refine ⟨hT, ext_of_generate_finite 𝒜 h𝒜_gen.symm h𝒜.isSetRing.isSetSemiring.isPiSystem
        (fun A hA ↦ ?_) (by simp)⟩
      rw [Measure.map_apply hT (h𝒜_meas hA)]; exact hinv A hA
    exact (hmp.ergodic_prob_iff_tendsto_cesaro_of_generateFrom_isSetAlgebra h𝒜 h𝒜_gen).mpr hces
  rw [hchar]
  refine MeasurableSet.inter (MeasurableSet.biInter h𝒜_count fun A hA ↦ ?_)
    (MeasurableSet.biInter h𝒜_count fun A hA ↦ ?_)
  · exact measurableSet_eq_fun
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply (hT (h𝒜_meas hA)))
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply (h𝒜_meas hA))
  · refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_) ?_
    · refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_)
      exact TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
        ((h𝒜_meas hA).inter ((hT.iterate k) (h𝒜_meas hA)))
    · exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply_toReal
        (h𝒜_meas hA)).pow_const 2

end GiryMeasurability

section ChoquetUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

private lemma measure_eq_one_of_ae_mem {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s) (h : ∀ᵐ x ∂ν, x ∈ s) :
    ν s = 1 := by
  have h0 : ν sᶜ = 0 := ae_iff.mp h
  rw [← compl_compl s, measure_compl hs.compl (measure_ne_top ν sᶜ), h0, tsub_zero, measure_univ]

/-- Under a $\mu$-preserving transformation $T$ of a finite standard Borel measure space,
`ProbabilityTheory.ergodicMixingMeasure` concentrates almost everywhere on $T$-ergodic probability
measures. -/
theorem ae_ergodic_ergodicMixingMeasure [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    ∀ᵐ P : ProbabilityMeasure Ω ∂(ergodicMixingMeasure μ T), Ergodic T (P : Measure Ω) := by
  rw [ergodicMixingMeasure_def,
    ae_map_iff (measurable_ergodicComponentProbMeasure μ T).aemeasurable
      (measurableSet_ergodic_probabilityMeasure hT.measurable)]
  exact ae_ergodic_ergodicComponentKernel hT

/-- For a $T$-invariant probability measure $\mu$ on a standard Borel space $\Omega$, the Giry-
measurable set of $T$-ergodic probability measures has `ergodicMixingMeasure μ T`-measure $1$. -/
theorem ergodicMixingMeasure_ergodic_eq_one [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    ergodicMixingMeasure μ T {P : ProbabilityMeasure Ω | Ergodic T (P : Measure Ω)} = 1 :=
  measure_eq_one_of_ae_mem (measurableSet_ergodic_probabilityMeasure hT.measurable)
    (ae_ergodic_ergodicMixingMeasure hT)

private noncomputable def empiricalMeasureCode (T : Ω → Ω) (ω : Ω) :
    TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω → ℝ≥0∞ :=
  fun s ↦ ENNReal.ofReal
    (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T (s.val.indicator (1 : Ω → ℝ)) n ω : ℝ) : EReal))
      atTop).toReal

private lemma measurable_empiricalMeasureCode (hT : Measurable T) :
    Measurable (empiricalMeasureCode T) := by
  refine Measurable.of_eval fun s ↦ ENNReal.measurable_ofReal.comp (measurable_ereal_toReal.comp ?_)
  refine Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp ?_
  have hs : Measurable (s.val.indicator (1 : Ω → ℝ)) :=
    measurable_const.indicator (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)
  have hsum : Measurable (birkhoffSum T (s.val.indicator (1 : Ω → ℝ)) n) := by
    induction n with
    | zero => rw [birkhoffSum_zero]; exact measurable_zero
    | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hs.comp (hT.iterate k))
  exact hsum.const_smul (n : ℝ)⁻¹

private lemma ae_empiricalMeasureCode_eq_probabilityMeasureCode {P : ProbabilityMeasure Ω}
    (herg : Ergodic T (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      empiricalMeasureCode T ω = TauCeti.MeasureTheory.probabilityMeasureCode P := by
  have hall : ∀ᵐ ω ∂(P : Measure Ω),
      ∀ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex Ω,
        empiricalMeasureCode T ω s = TauCeti.MeasureTheory.probabilityMeasureCode P s := by
    refine ae_all_iff.mpr fun s ↦ ?_
    have hs := TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s
    filter_upwards [herg.ae_tendsto_birkhoffAverage_indicator_prob hs] with ω hω
    have hlim_ereal :
        Tendsto
          (fun n : ℕ ↦ ((birkhoffAverage ℝ T (s.val.indicator (1 : Ω → ℝ)) n ω : ℝ) : EReal))
          atTop (𝓝 (((P : Measure Ω).real s.val : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hω
    rw [empiricalMeasureCode, hlim_ereal.limsup_eq, EReal.toReal_coe, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top (P : Measure Ω) s.val),
      TauCeti.MeasureTheory.probabilityMeasureCode_apply]
  filter_upwards [hall] with ω hω using funext hω

private lemma map_probabilityMeasureCode_eq_map_empiricalMeasureCode
    {π : Measure (ProbabilityMeasure Ω)} (hT : Measurable T)
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, Ergodic T (P : Measure Ω)) :
    π.map TauCeti.MeasureTheory.probabilityMeasureCode = μ.map (empiricalMeasureCode T) := by
  have hΦ : Measurable (empiricalMeasureCode T) := measurable_empiricalMeasureCode hT
  have hΨ : Measurable (TauCeti.MeasureTheory.probabilityMeasureCode (α := Ω)) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasureCode
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtypeVal
  ext U hU
  rw [Measure.map_apply hΨ hU, Measure.map_apply hΦ hU, ← hbind,
    Measure.bind_apply (hΦ hU) hcoe.aemeasurable]
  have hcongr :
      (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω) (empiricalMeasureCode T ⁻¹' U)) =ᵐ[π]
        (TauCeti.MeasureTheory.probabilityMeasureCode ⁻¹' U).indicator 1 := by
    filter_upwards [herg] with P hP
    have hae := ae_empiricalMeasureCode_eq_probabilityMeasureCode hP
    by_cases hmem : P ∈ TauCeti.MeasureTheory.probabilityMeasureCode ⁻¹' U
    · have huniv : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ empiricalMeasureCode T ⁻¹' U := by
        filter_upwards [hae] with ω hω
        simpa only [mem_preimage, hω] using mem_preimage.mp hmem
      rw [measure_eq_one_of_ae_mem (hΦ hU) huniv, indicator_of_mem hmem, Pi.one_apply]
    · have hsub : empiricalMeasureCode T ⁻¹' U ⊆
          {ω : Ω | empiricalMeasureCode T ω ≠ TauCeti.MeasureTheory.probabilityMeasureCode P} :=
        fun ω hω heq ↦ hmem (mem_preimage.mpr (heq ▸ mem_preimage.mp hω))
      rw [measure_mono_null hsub (ae_iff.mp hae), indicator_of_notMem hmem]
  rw [lintegral_congr_ae hcongr, lintegral_indicator_one (hΨ hU)]

/-- **Choquet uniqueness of the ergodic mixing measure (`Measure.bind` form).** On a standard Borel
space $\Omega$, if $T : \Omega \to \Omega$ preserves a finite measure $\mu$ and $\pi$ is any measure
on `MeasureTheory.ProbabilityMeasure Ω` with barycenter
`π.bind (fun P ↦ (P : Measure Ω)) = μ` such that $T$ is ergodic with respect to $P$ for
$\pi$-almost every $P$, then $\pi$ equals `ProbabilityTheory.ergodicMixingMeasure μ T`. -/
theorem eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {π : Measure (ProbabilityMeasure Ω)}
    (hbind : π.bind (fun P : ProbabilityMeasure Ω ↦ (P : Measure Ω)) = μ)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, Ergodic T (P : Measure Ω)) :
    π = ergodicMixingMeasure μ T := by
  have hΨ : Measurable (TauCeti.MeasureTheory.probabilityMeasureCode (α := Ω)) :=
    TauCeti.MeasureTheory.measurable_probabilityMeasureCode
  have hcode_eq :
      π.map TauCeti.MeasureTheory.probabilityMeasureCode =
        (ergodicMixingMeasure μ T).map TauCeti.MeasureTheory.probabilityMeasureCode :=
    (map_probabilityMeasureCode_eq_map_empiricalMeasureCode hT.measurable hbind herg).trans
      (map_probabilityMeasureCode_eq_map_empiricalMeasureCode hT.measurable
        (ergodicMixingMeasure_bind μ T) (ae_ergodic_ergodicMixingMeasure hT)).symm
  ext W hW
  have hW_comap :
      MeasurableSet[MeasurableSpace.comap
        (TauCeti.MeasureTheory.probabilityMeasureCode (α := Ω)) inferInstance] W := by
    rwa [← TauCeti.MeasureTheory.measurableSpace_probabilityMeasure_eq_comap_probabilityMeasureCode]
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hW_comap
  rw [← Measure.map_apply hΨ hU, ← Measure.map_apply hΨ hU, hcode_eq]

/-- **Choquet uniqueness of the ergodic mixing measure (setwise barycenter integral form).** On a
standard Borel space $\Omega$, if $T : \Omega \to \Omega$ preserves a finite measure $\mu$ and $\pi$
is a measure on `MeasureTheory.ProbabilityMeasure Ω` satisfying
$\int^- P,\, P(B)\,d\pi(P) = \mu(B)$ for every measurable set $B \subseteq \Omega$ and
$\pi$-almost-everywhere $T$-ergodicity, then $\pi = \pi_{\mu, T}$. -/
theorem eq_ergodicMixingMeasure_of_forall_lintegral_eq_of_ae_ergodic [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {π : Measure (ProbabilityMeasure Ω)}
    (hbary : ∀ B : Set Ω, MeasurableSet B → ∫⁻ P, (P : Measure Ω) B ∂π = μ B)
    (herg : ∀ᵐ P : ProbabilityMeasure Ω ∂π, Ergodic T (P : Measure Ω)) :
    π = ergodicMixingMeasure μ T := by
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtypeVal
  refine eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic hT ?_ herg
  ext B hB; rw [Measure.bind_apply hB hcoe.aemeasurable, hbary B hB]

/-- For an ergodic probability measure $\mu$ on a standard Borel space $\Omega$, the ergodic mixing
measure `ergodicMixingMeasure μ T` equals the Dirac mass at `μ.toProbabilityMeasure`. -/
theorem ergodicMixingMeasure_eq_dirac_of_ergodic [IsProbabilityMeasure μ] (hT : Ergodic T μ) :
    ergodicMixingMeasure μ T = Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  let P₀ : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Ω → Measure Ω) :=
    measurable_subtypeVal
  symm
  change Measure.dirac P₀ = _
  refine eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic hT.toMeasurePreserving
    (Measure.dirac_bind hcoe P₀) ?_
  exact (ae_dirac_iff
    (measurableSet_ergodic_probabilityMeasure hT.toMeasurePreserving.measurable)).mpr hT

/-- **Dirac mixing-measure characterization of ergodicity.** On a standard Borel probability space
$(\Omega, \mu)$ with a $\mu$-preserving transformation $T : \Omega \to \Omega$, $T$ is ergodic with
respect to $\mu$ if and only if `ergodicMixingMeasure μ T` equals the Dirac mass at
`⟨μ, inferInstance⟩`. -/
theorem ergodic_iff_ergodicMixingMeasure_eq_dirac [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    Ergodic T μ ↔
      ergodicMixingMeasure μ T = Measure.dirac (α := ProbabilityMeasure Ω) ⟨μ, inferInstance⟩ := by
  let P₀ : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  refine ⟨ergodicMixingMeasure_eq_dirac_of_ergodic, fun hdirac ↦ ?_⟩
  have hone := ergodicMixingMeasure_ergodic_eq_one hT
  rw [hdirac] at hone
  change Measure.dirac P₀ {P : ProbabilityMeasure Ω | Ergodic T (P : Measure Ω)} = 1 at hone
  rw [Measure.dirac_apply' P₀ (measurableSet_ergodic_probabilityMeasure hT.measurable)] at hone
  by_contra hnot
  rw [indicator_of_notMem hnot] at hone; exact zero_ne_one hone

end ChoquetUniqueness

section BoolWitnesses

/-- The bundled Dirac probability measures at `true` and `false` on `Bool` are distinct elements of
`MeasureTheory.ProbabilityMeasure Bool`. -/
theorem probabilityMeasure_dirac_true_ne_false :
    (⟨Measure.dirac true, inferInstance⟩ : ProbabilityMeasure Bool) ≠
      ⟨Measure.dirac false, inferInstance⟩ := by
  intro heq
  simpa using congrArg (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {true}) heq

/-- **Proper two-component ergodic mixing law on `Bool`.** For the uniform probability measure
`MeasureTheory.uniformBoolMeasure` on `Bool` and the identity map `id : Bool → Bool`, the ergodic
mixing measure is the symmetric mixture
$\frac{1}{2}\delta_{\delta_{\mathrm{true}}} + \frac{1}{2}\delta_{\delta_{\mathrm{false}}}$ of the
two ergodic point masses. -/
theorem ergodicMixingMeasure_uniformBoolMeasure_id :
    ergodicMixingMeasure uniformBoolMeasure (id : Bool → Bool) =
      (2 : ℝ≥0∞)⁻¹ •
          Measure.dirac (α := ProbabilityMeasure Bool) ⟨Measure.dirac true, inferInstance⟩ +
        (2 : ℝ≥0∞)⁻¹ •
          Measure.dirac (α := ProbabilityMeasure Bool) ⟨Measure.dirac false, inferInstance⟩ := by
  let P_t : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let P_f : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  have hcoe : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure Bool → Measure Bool) :=
    measurable_subtypeVal
  symm
  change (2 : ℝ≥0∞)⁻¹ • Measure.dirac P_t + (2 : ℝ≥0∞)⁻¹ • Measure.dirac P_f = _
  refine eq_ergodicMixingMeasure_of_bind_eq_of_ae_ergodic
    (MeasurePreserving.id uniformBoolMeasure) ?_ ?_
  · ext s hs
    have heval := TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply hs
    rw [Measure.bind_apply hs hcoe.aemeasurable, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' P_t heval, lintegral_dirac' P_f heval,
      uniformBoolMeasure_def, smul_apply, add_apply]
    simp only [P_t, P_f, ProbabilityMeasure.coe_mk, smul_eq_mul, mul_add, add_comm]
  · have hmeas := measurableSet_ergodic_probabilityMeasure (measurable_id (α := Bool))
    have ht : P_t ∈ {P : ProbabilityMeasure Bool | Ergodic id (P : Measure Bool)} :=
      ergodic_id_dirac_bool true
    have hf : P_f ∈ {P : ProbabilityMeasure Bool | Ergodic id (P : Measure Bool)} :=
      ergodic_id_dirac_bool false
    rw [ae_add_measure_iff]
    constructor
    · rw [ae_iff, smul_apply, ae_iff.mp ((ae_dirac_iff hmeas).mpr ht), smul_zero]
    · rw [ae_iff, smul_apply, ae_iff.mp ((ae_dirac_iff hmeas).mpr hf), smul_zero]

/-- **Dirac ergodic mixing law on `Bool`.** For `MeasureTheory.uniformBoolMeasure` on `Bool` and
Boolean negation `not : Bool → Bool`, the ergodic mixing measure is the Dirac mass at
`⟨uniformBoolMeasure, inferInstance⟩`. -/
theorem ergodicMixingMeasure_uniformBoolMeasure_not :
    ergodicMixingMeasure uniformBoolMeasure not =
      Measure.dirac (α := ProbabilityMeasure Bool) ⟨uniformBoolMeasure, inferInstance⟩ :=
  ergodicMixingMeasure_eq_dirac_of_ergodic ergodic_not_uniformBoolMeasure

/-- The ergodic mixing measure of `(Bool, uniformBoolMeasure, id)` is strictly non-Dirac: it does
not equal `Measure.dirac Q` for any `Q : ProbabilityMeasure Bool`. -/
theorem forall_ne_dirac_ergodicMixingMeasure_uniformBoolMeasure_id (Q : ProbabilityMeasure Bool) :
    ergodicMixingMeasure uniformBoolMeasure (id : Bool → Bool) ≠ Measure.dirac Q := by
  intro heq
  let P_t : ProbabilityMeasure Bool := ⟨Measure.dirac true, inferInstance⟩
  let P_f : ProbabilityMeasure Bool := ⟨Measure.dirac false, inferInstance⟩
  let W : Set (ProbabilityMeasure Bool) :=
    {P : ProbabilityMeasure Bool | (P : Measure Bool) {true} = 1}
  have hW : MeasurableSet W :=
    measurableSet_eq_fun
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
        (MeasurableSet.singleton true))
      measurable_const
  have hval := congrArg (fun π : Measure (ProbabilityMeasure Bool) ↦ π W) heq
  have hlhs : ergodicMixingMeasure uniformBoolMeasure (id : Bool → Bool) W = (2 : ℝ≥0∞)⁻¹ := by
    rw [ergodicMixingMeasure_uniformBoolMeasure_id]
    change ((2 : ℝ≥0∞)⁻¹ • Measure.dirac P_t + (2 : ℝ≥0∞)⁻¹ • Measure.dirac P_f) W = (2 : ℝ≥0∞)⁻¹
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' P_t hW, Measure.dirac_apply' P_f hW]
    have hmem_t : P_t ∈ W := by change (Measure.dirac true : Measure Bool) {true} = 1; simp
    have hmem_f : P_f ∉ W := by change (Measure.dirac false : Measure Bool) {true} ≠ 1; simp
    rw [indicator_of_mem hmem_t, indicator_of_notMem hmem_f]; simp
  rw [hlhs, Measure.dirac_apply' Q hW] at hval
  by_cases hQ : Q ∈ W
  · rw [indicator_of_mem hQ, Pi.one_apply] at hval
    have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 2 * 1 := congrArg (2 * ·) hval
    rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one] at h2
    norm_num at h2
  · rw [indicator_of_notMem hQ] at hval; exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hval

/-- Nontrivial separation witness: on the nontrivial standard Borel space `Bool` equipped with a
probability measure, there exist two measure-preserving transformations whose ergodic mixing
measures are respectively a Dirac mass and a proper non-Dirac mixture of distinct ergodic point
masses. -/
theorem exists_nontrivial_ergodicMixingMeasure_dirac_and_not_dirac :
    ∃ (P : ProbabilityMeasure Bool) (T S : Bool → Bool),
      Nontrivial Bool ∧
        MeasurePreserving T (P : Measure Bool) (P : Measure Bool) ∧
          (∃ Q, ergodicMixingMeasure (P : Measure Bool) T = Measure.dirac Q) ∧
        MeasurePreserving S (P : Measure Bool) (P : Measure Bool) ∧
          (∀ Q, ergodicMixingMeasure (P : Measure Bool) S ≠ Measure.dirac Q) :=
  ⟨⟨uniformBoolMeasure, inferInstance⟩, not, id, inferInstance,
    measurePreserving_not_uniformBoolMeasure,
    ⟨⟨uniformBoolMeasure, inferInstance⟩, ergodicMixingMeasure_uniformBoolMeasure_not⟩,
    MeasurePreserving.id uniformBoolMeasure,
    forall_ne_dirac_ergodicMixingMeasure_uniformBoolMeasure_id⟩

end BoolWitnesses

end ProbabilityTheory
