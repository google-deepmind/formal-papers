module

public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import PaperLib.Dynamics.Ergodic.ProductSpectrum
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Process.PathLaw.Basic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Martingale.Convergence
import TauCeti.Probability.Process.Tail.ShiftInvariant

/-!
# Rokhlin Exactness, Mixing Hierarchy, Covering Criteria, and Density Uniqueness

This module formalizes Rokhlin's theory of exact endomorphisms on finite measure spaces:

1. **Tail $\sigma$-algebra and exactness (`MeasureTheory.tailSigma`, `MeasureTheory.IsExact`)**:
   the asymptotic tail $\sigma$-algebra $\bigcap_{n \ge 0} T^{-n}(\mathcal{B})$, containment of
   `MeasurableSpace.invariants T`, invariance under positive iterates, collapse to the full
   $\sigma$-algebra for measurable equivalences, and Rokhlin exactness (`IsExact T μ`).
2. **Lévy-downward, total-variation, uniform-mixing, and forward-image characterizations**:
   four-way equivalence (`MeasurePreserving.isExact_tfae`) on probability spaces between exactness,
   $L^1$ convergence $\mu[f \mid T^{-n}\mathcal{B}] \to \int f\,d\mu$, uniform total-variation
   convergence $(T^n)_*\nu \to \mu$ for all $\nu \ll \mu$, and uniform mixing over the second set,
   plus Rokhlin's forward-image characterization `isExact_iff_tendsto_measure_image_eq_one`.
3. **Mixing hierarchy, mod-0 invariance, and non-exactness obstructions**:
   every exact system is strongly mixing (`IsExact.isStronglyMixing`), weakly mixing, ergodic, and
   totally ergodic (`IsExact.isTotallyErgodic`); exactness descends along almost-everywhere
   semiconjugacies (`MeasurePreserving.isExact_of_ae_semiconj`) and is invariant under mod-0
   measurable isomorphism (`IsMeasurablyIsomorphic.isExact_iff`); and both invertible measurable
   equivalences (`MeasurableEquiv.not_isExact_of_exists_measurableSet`) and systems with a
   non-ergodic positive iterate (`not_isExact_of_not_ergodic_iterate`) fail exactness.
4. **Knopp–Rokhlin covering criterion and uniqueness of invariant densities**:
   covering criteria on measurable sets and generating set-semirings (`isExact_of_covering`,
   `isExact_of_generateFrom_isSetSemiring`), plus uniqueness of $T$-invariant probability measures
   absolutely continuous with respect to an exact measure or a quasi-ergodic reference measure
   (`IsExact.eq_of_absolutelyContinuous`, `eq_of_forall_preimage_eq_of_absolutelyContinuous`).
5. **Bernoulli shifts, expanding circle maps, and separation witnesses**:
   exactness of one-sided Bernoulli shifts (`Measure.isExact_shift_infinitePi_const`) and
   expanding circle endomorphisms $y \mapsto n \cdot y + x$
   (`AddCircle.isExact_zsmul_haarAddCircle`, `AddCircle.isExact_nsmul_add_haarAddCircle`), together
   with `[Nontrivial]` separation witnesses distinguishing exactness from strong mixing and
   ergodicity.

## Main declarations

- `MeasureTheory.tailSigma`, `MeasureTheory.tailSigma_le`,
  `MeasureTheory.measurableSet_tailSigma_iff`, `MeasureTheory.invariants_le_tailSigma`,
  `MeasureTheory.tailSigma_iterate_eq_of_pos`, `MeasurableEquiv.tailSigma_eq`.
- `MeasureTheory.IsExact`, `MeasureTheory.isExact_iff`, `MeasureTheory.isExact_prob_iff`,
  `MeasureTheory.IsExact.iterate`, `MeasureTheory.isExact_iterate_iff_of_pos`.
- `MeasureTheory.MeasurePreserving.isExact_tfae`,
  `MeasureTheory.isExact_iff_tendsto_measure_image_eq_one`,
  `MeasureTheory.IsExact.isStronglyMixing`, `MeasureTheory.IsExact.isWeaklyMixing`,
  `MeasureTheory.IsExact.ergodic`, `MeasureTheory.IsExact.ergodic_iterate`,
  `MeasureTheory.IsExact.isTotallyErgodic`.
- `MeasureTheory.MeasurePreserving.isExact_of_ae_semiconj`,
  `MeasureTheory.IsMeasurablyIsomorphic.isExact_iff`,
  `MeasurableEquiv.not_isExact_of_exists_measurableSet`,
  `MeasureTheory.not_isExact_of_not_ergodic_iterate`.
- `MeasureTheory.isExact_of_covering`, `MeasureTheory.isExact_of_generateFrom_isSetSemiring`,
  `MeasureTheory.IsExact.eq_of_absolutelyContinuous`,
  `MeasureTheory.eq_of_forall_preimage_eq_of_absolutelyContinuous`.
- `MeasureTheory.Measure.isExact_shift_of_iIndepFun`,
  `MeasureTheory.Measure.isExact_shift_infinitePi_const`,
  `AddCircle.isExact_zsmul_haarAddCircle`, `AddCircle.isExact_nsmul_haarAddCircle`,
  `AddCircle.isExact_nsmul_add_haarAddCircle`.
- `MeasureTheory.isExact_shift_infinitePi_uniformBoolMeasure`,
  `MeasureTheory.not_isExact_coordShift_add_int_bool`,
  `MeasureTheory.not_isExact_not_uniformBoolMeasure`,
  `AddCircle.not_isExact_add_left_haarAddCircle`,
  `MeasureTheory.exists_nontrivial_isExact`,
  `MeasureTheory.exists_nontrivial_isStronglyMixing_and_not_isExact`,
  `MeasureTheory.exists_nontrivial_ergodic_and_not_isExact`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Tail σ-algebra and Rokhlin exactness -/

section Definitions

variable {X : Type*} [mX : MeasurableSpace X]

/-- The **tail $\sigma$-algebra** of a self-map `T : X → X`, defined as the intersection
$\bigcap_{n \in \mathbb{N}} T^{-n}(\mathcal{B})$ of the pullback $\sigma$-algebras along iterates
of `T`. -/
@[instance_reducible]
def tailSigma (T : X → X) : MeasurableSpace X :=
  ⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX

/-- Definitional equality unfolding `MeasureTheory.tailSigma`. -/
lemma tailSigma_def (T : X → X) :
    tailSigma T = ⨅ n : ℕ, MeasurableSpace.comap (T^[n]) mX := rfl

/-- The tail $\sigma$-algebra of any self-map `T : X → X` is coarser than the ambient
$\sigma$-algebra. -/
lemma tailSigma_le (T : X → X) : tailSigma T ≤ mX :=
  (iInf_le (fun n : ℕ ↦ MeasurableSpace.comap (T^[n]) mX) 0).trans_eq
    (by simp [MeasurableSpace.comap_id])

/-- Characterization of sets measurable with respect to `MeasureTheory.tailSigma T`. -/
@[simp]
lemma measurableSet_tailSigma_iff {T : X → X} {A : Set X} :
    MeasurableSet[tailSigma T] A ↔ ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ T^[n] ⁻¹' B = A := by
  rw [tailSigma_def, MeasurableSpace.measurableSet_iInf]
  simp only [MeasurableSpace.measurableSet_comap]

/-- Every `T`-invariant measurable set belongs to the tail $\sigma$-algebra `tailSigma T`. -/
lemma invariants_le_tailSigma (T : X → X) : MeasurableSpace.invariants T ≤ tailSigma T := by
  intro A hA
  rw [measurableSet_tailSigma_iff]
  intro n
  obtain ⟨hAm, hAinv⟩ :=
    MeasurableSpace.measurableSet_invariants.mp (MeasurableSpace.le_invariants_iterate T n A hA)
  exact ⟨A, hAm, hAinv⟩

/-- For a measurable self-map `T : X → X`, the iterated pullback $\sigma$-algebras
`n ↦ comap (T^[n]) mX` form an antitone sequence. -/
lemma comap_iterate_antitone {T : X → X} (hT : Measurable T) :
    Antitone (fun n : ℕ ↦ MeasurableSpace.comap (T^[n]) mX) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

/-- Positive iterates of a measurable self-map `T : X → X` share the same tail $\sigma$-algebra as
`T`. -/
lemma tailSigma_iterate_eq_of_pos {T : X → X} (hT : Measurable T) {m : ℕ} (hm : 1 ≤ m) :
    tailSigma (T^[m]) = tailSigma T := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n ↦ (iInf_le _ n).trans ?_
    rw [← Function.iterate_mul]
    exact comap_iterate_antitone hT (Nat.le_mul_of_pos_left n hm)
  · refine le_iInf fun k ↦ ?_
    rw [← Function.iterate_mul]
    exact iInf_le _ (m * k)

end Definitions

end MeasureTheory

namespace MeasurableEquiv

section

open MeasureTheory

variable {X : Type*} [mX : MeasurableSpace X]

/-- For any measurable equivalence `e : X ≃ᵐ X`, the tail $\sigma$-algebra collapses to the ambient
$\sigma$-algebra. -/
@[simp]
lemma tailSigma_eq (e : X ≃ᵐ X) :
    tailSigma (e : X → X) = mX := by
  refine le_antisymm (tailSigma_le (e : X → X)) fun A hA ↦ ?_
  rw [measurableSet_tailSigma_iff]
  intro n
  refine ⟨e.symm^[n] ⁻¹' A, (e.symm.measurable.iterate n) hA, ?_⟩
  ext x
  simp only [Set.mem_preimage]
  have hinv : e.symm^[n] (e^[n] x) = x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, e.symm_apply_apply]
  rw [hinv]

end

end MeasurableEquiv

namespace MeasureTheory

section Definitions

variable {X : Type*} [mX : MeasurableSpace X]

/-- A transformation `T : X → X` is **exact** (in the sense of Rokhlin) with respect to `μ` if
`μ` is a finite measure preserved by `T` and every `tailSigma T`-measurable set is `μ`-null or
`μ`-conull. -/
def IsExact (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
    ∀ ⦃A : Set X⦄, MeasurableSet[tailSigma T] A → μ A = 0 ∨ μ Aᶜ = 0

/-- Definitional equality unfolding `MeasureTheory.IsExact`. -/
lemma isExact_def (T : X → X) (μ : Measure X) :
    IsExact T μ = (IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
      ∀ ⦃A : Set X⦄, MeasurableSet[tailSigma T] A → μ A = 0 ∨ μ Aᶜ = 0) := rfl

/-- Logical characterization of `MeasureTheory.IsExact`. -/
@[simp, grind =]
lemma isExact_iff {T : X → X} {μ : Measure X} :
    IsExact T μ ↔ IsFiniteMeasure μ ∧ MeasurePreserving T μ μ ∧
      ∀ ⦃A : Set X⦄, MeasurableSet[tailSigma T] A → μ A = 0 ∨ μ Aᶜ = 0 := Iff.rfl

/-- An exact transformation has finite ambient measure. -/
lemma IsExact.isFiniteMeasure {T : X → X} {μ : Measure X} (h : IsExact T μ) :
    IsFiniteMeasure μ := h.1

/-- An exact transformation is measure-preserving. -/
lemma IsExact.measurePreserving {T : X → X} {μ : Measure X} (h : IsExact T μ) :
    MeasurePreserving T μ μ := h.2.1

/-- Every tail-measurable set of an exact transformation is null or conull. -/
lemma IsExact.measure_self_or_compl_eq_zero {T : X → X} {μ : Measure X} (h : IsExact T μ)
    {A : Set X} (hA : MeasurableSet[tailSigma T] A) : μ A = 0 ∨ μ Aᶜ = 0 :=
  h.2.2 hA

/-- Every tail-measurable set of an exact transformation is almost everywhere empty or universal. -/
lemma IsExact.ae_empty_or_univ {T : X → X} {μ : Measure X} (h : IsExact T μ)
    {A : Set X} (hA : MeasurableSet[tailSigma T] A) : A =ᵐ[μ] ∅ ∨ A =ᵐ[μ] Set.univ := by
  simpa only [ae_eq_empty, ae_eq_univ] using h.measure_self_or_compl_eq_zero hA

/-- On a probability space, every tail-measurable set of an exact transformation has measure `0` or
`1`. -/
lemma IsExact.prob_eq_zero_or_one {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (h : IsExact T μ) {A : Set X} (hA : MeasurableSet[tailSigma T] A) : μ A = 0 ∨ μ A = 1 := by
  simpa [prob_compl_eq_zero_iff (tailSigma_le T A hA)] using h.measure_self_or_compl_eq_zero hA

/-- Finite-measure characterization of `MeasureTheory.IsExact`. -/
lemma isExact_of_isFiniteMeasure_iff {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] :
    IsExact T μ ↔ MeasurePreserving T μ μ ∧
      ∀ ⦃A : Set X⦄, MeasurableSet[tailSigma T] A → μ A = 0 ∨ μ Aᶜ = 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Probability-space zero-one characterization of `MeasureTheory.IsExact`. -/
lemma isExact_prob_iff {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] :
    IsExact T μ ↔ MeasurePreserving T μ μ ∧
      ∀ ⦃A : Set X⦄, MeasurableSet[tailSigma T] A → μ A = 0 ∨ μ A = 1 := by
  rw [isExact_of_isFiniteMeasure_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun A hA ↦ ?_
  rw [prob_compl_eq_zero_iff (tailSigma_le T A hA)]

/-- Any measurable map is exact with respect to the zero measure. -/
theorem isExact_zero_measure {T : X → X} (hT : Measurable T) : IsExact T (0 : Measure X) :=
  ⟨inferInstance, ⟨hT, by simp⟩, fun A _ ↦ Or.inl rfl⟩

/-- Exactness is preserved under scaling by a finite nonnegative factor `c ≠ ∞`. -/
theorem IsExact.smul_measure {T : X → X} {μ : Measure X} (h : IsExact T μ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : IsExact T (c • μ) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have : IsFiniteMeasure (c • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩
  refine ⟨this, h.measurePreserving.smul_measure c, fun A hA ↦ ?_⟩
  rcases h.measure_self_or_compl_eq_zero hA with h0 | hc0
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by simp [hc0])

/-- Exactness is invariant under passing to a positive iterate `T^[m]` (`1 ≤ m`) for a
measure-preserving map `T`. -/
theorem isExact_iterate_iff_of_pos {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {m : ℕ} (hm : 1 ≤ m) : IsExact (T^[m]) μ ↔ IsExact T μ := by
  refine ⟨fun hTm ↦ ⟨hTm.1, hT, fun A hA ↦ ?_⟩, fun hEx ↦ ⟨hEx.1, hT.iterate m, fun A hA ↦ ?_⟩⟩
  · rw [← tailSigma_iterate_eq_of_pos hT.measurable hm] at hA
    exact hTm.measure_self_or_compl_eq_zero hA
  · rw [tailSigma_iterate_eq_of_pos hT.measurable hm] at hA
    exact hEx.measure_self_or_compl_eq_zero hA

/-- Every positive iterate `T^[m]` (`1 ≤ m`) of an exact map is exact. -/
theorem IsExact.iterate {T : X → X} {μ : Measure X} (h : IsExact T μ) {m : ℕ} (hm : 1 ≤ m) :
    IsExact (T^[m]) μ :=
  (isExact_iterate_iff_of_pos h.measurePreserving hm).mpr h

end Definitions

/-! ### 2. Lévy-downward characterizations, mixing hierarchy, and mod-0 invariance -/

section CharacterizationsAndHierarchy

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}

private lemma condExp_tailSigma_ae_eq_average (hT : IsExact T μ) (f : X → ℝ) :
    μ[f | tailSigma T] =ᵐ[μ] fun _ ↦ ⨍ x, f x ∂μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  rcases eq_zero_or_neZero μ with rfl | _
  · simp [EventuallyEq, ae_zero]
  have hμ_ne : μ Set.univ ≠ 0 := NeZero.ne _
  by_cases hf : Integrable f μ
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (tailSigma_le T) hf
      (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    rcases hT.measure_self_or_compl_eq_zero hs with h0 | hc0
    · rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    · have hrest : μ.restrict s = μ :=
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hc0)
      rw [hrest, integral_const, smul_eq_mul, average_eq, smul_eq_mul]
      have hreal : μ.real Set.univ ≠ 0 := by
        rw [Ne, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
        exact ⟨hμ_ne, measure_ne_top μ Set.univ⟩
      rw [← mul_assoc, mul_inv_cancel₀ hreal, one_mul]
  · rw [condExp_of_not_integrable hf, average_eq, integral_undef hf, smul_zero]
    rfl

private lemma tendsto_eLpNorm_one_condExp_sub_average (hT : IsExact T μ) (f : X → ℝ) :
    Tendsto (fun n : ℕ ↦
      eLpNorm (μ[f | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ ⨍ y, f y ∂μ) 1 μ)
      atTop (𝓝 0) := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have hanti : Antitone (fun n : ℕ ↦ MeasurableSpace.comap (T^[n]) mX) :=
    comap_iterate_antitone hT.measurePreserving.measurable
  have hle0 : MeasurableSpace.comap (T^[0]) mX ≤ mX := by
    simp [MeasurableSpace.comap_id]
  have hlev := tendsto_eLpNorm_condExp_iInf (μ := μ) hanti hle0 f
  refine hlev.congr fun n ↦ eLpNorm_congr_ae ?_
  exact EventuallyEq.rfl.sub (condExp_tailSigma_ae_eq_average hT f)

/-- If `T` is exact with respect to `μ`, then any measurable set agreeing `μ`-almost everywhere
with a `T^[n]`-preimage for every `n` is `μ`-null or `μ`-conull. -/
theorem IsExact.ae_empty_or_univ_of_forall_ae_eq_preimage (hT : IsExact T μ)
    {A : Set X} (hA : MeasurableSet A)
    (hpre : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A =ᵐ[μ] T^[n] ⁻¹' B) :
    μ A = 0 ∨ μ Aᶜ = 0 := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  rcases eq_zero_or_neZero μ with rfl | _
  · exact Or.inl rfl
  let f : X → ℝ := A.indicator (fun _ ↦ 1)
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hA
  have hcond_eq : ∀ n : ℕ, μ[f | MeasurableSpace.comap (T^[n]) mX] =ᵐ[μ] f := by
    intro n
    obtain ⟨B, hB, hAB⟩ := hpre n
    have hm_le : MeasurableSpace.comap (T^[n]) mX ≤ mX :=
      (hT.measurePreserving.measurable.iterate n).comap_le
    have hsm : AEStronglyMeasurable[MeasurableSpace.comap (T^[n]) mX] f μ := by
      refine ⟨(T^[n] ⁻¹' B).indicator (fun _ ↦ 1), ?_, ?_⟩
      · exact (@stronglyMeasurable_const _ _ (MeasurableSpace.comap (T^[n]) mX) _ _).indicator
          ⟨B, hB, rfl⟩
      · filter_upwards [hAB] with x hx
        by_cases hxA : x ∈ A
        · have hxB : x ∈ T^[n] ⁻¹' B := hx.mp hxA
          simp [f, hxA, hxB]
        · have hxB : x ∉ T^[n] ⁻¹' B := fun h ↦ hxA (hx.mpr h)
          simp [f, hxA, hxB]
    exact condExp_of_aestronglyMeasurable' hm_le hsm hf_int
  have hlim := tendsto_eLpNorm_one_condExp_sub_average hT f
  have hconst : eLpNorm (f - fun _ ↦ ⨍ y, f y ∂μ) 1 μ = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ eLpNorm (f - fun _ ↦ ⨍ y, f y ∂μ) 1 μ) atTop (𝓝 _))
      (hlim.congr fun n ↦ eLpNorm_congr_ae ((hcond_eq n).sub EventuallyEq.rfl))
  have hae_const : f =ᵐ[μ] fun _ ↦ ⨍ y, f y ∂μ := by
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hconst] with x hx
    exact sub_eq_zero.mp hx
  have hf_or : (∀ᵐ x ∂μ, x ∈ A) ∨ (∀ᵐ x ∂μ, x ∉ A) := by
    have h01 : ⨍ y, f y ∂μ = 0 ∨ ⨍ y, f y ∂μ = 1 := by
      obtain ⟨x₀, hx₀⟩ := hae_const.exists
      by_cases hx0A : x₀ ∈ A
      · right; simpa [f, hx0A] using hx₀.symm
      · left; simpa [f, hx0A] using hx₀.symm
    rcases h01 with h0 | h1
    · right
      filter_upwards [hae_const] with x hx
      intro hxA
      simp [f, hxA, h0] at hx
    · left
      filter_upwards [hae_const] with x hx
      by_contra hxA
      simp [f, hxA, h1] at hx
  rcases hf_or with hfull | hempty
  · exact Or.inr (ae_iff.mp (by simpa only [not_not] using hfull))
  · exact Or.inl (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hempty)

/-- **Four-way characterization of Rokhlin exactness on probability spaces (`List.TFAE`).** For a
measure-preserving transformation `T` on a probability space `(X, μ)`, the following are equivalent:
1. `IsExact T μ`;
2. for every integrable `f : X → ℝ`, `μ[f | comap (T^[n]) mX] → ∫ x, f x ∂μ` in `L¹(μ)`;
3. for every probability measure `ν ≪ μ`, `(ν.map (T^[n])).real B → μ.real B` uniformly over all
   measurable sets `B : Set X`;
4. for every measurable `A : Set X`, `μ.real (T^[n] ⁻¹' B ∩ A) → μ.real B * μ.real A` uniformly
   over all measurable sets `B : Set X`. -/
theorem MeasurePreserving.isExact_tfae [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    List.TFAE
      [IsExact T μ,
       ∀ f : X → ℝ, Integrable f μ →
         Tendsto (fun n : ℕ ↦
           eLpNorm (μ[f | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ ∫ x, f x ∂μ) 1 μ)
           atTop (𝓝 0),
       ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
         ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set X⦄, MeasurableSet B →
           |(ν.map (T^[n])).real B - μ.real B| < ε,
       ∀ ⦃A : Set X⦄, MeasurableSet A →
         ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set X⦄, MeasurableSet B →
           |μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B * μ.real A| < ε] := by
  tfae_have 1 → 2 := fun hEx f _ ↦ by
    simpa only [average_eq_integral] using tendsto_eLpNorm_one_condExp_sub_average hEx f
  tfae_have 2 → 3 := by
    intro hcond ν hνp hνμ ε hε
    let ρ : X → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
    have hρ_int : Integrable ρ μ :=
      integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν Set.univ))
    have hρ_integral : ∫ x, ρ x ∂μ = 1 := by
      rw [Measure.integral_toReal_rnDeriv hνμ, probReal_univ]
    have hlim : Tendsto
        (fun n : ℕ ↦ (eLpNorm (μ[ρ | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ 1) 1 μ).toReal)
        atTop (𝓝 0) := by
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcond ρ hρ_int)
      simpa only [Function.comp_def, hρ_integral, ENNReal.toReal_zero] using h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨N, fun n hn B hB ↦ ?_⟩
    have hm_le : MeasurableSpace.comap (T^[n]) mX ≤ mX :=
      (hT.measurable.iterate n).comap_le
    have hTB : MeasurableSet[MeasurableSpace.comap (T^[n]) mX] (T^[n] ⁻¹' B) := ⟨B, hB, rfl⟩
    have hmap_real : (ν.map (T^[n])).real B = ∫ x in T^[n] ⁻¹' B, ρ x ∂μ := by
      rw [measureReal_def, Measure.map_apply (hT.measurable.iterate n) hB,
        ← measureReal_def, Measure.setIntegral_toReal_rnDeriv hνμ]
    have hμB : μ.real B = ∫ x in T^[n] ⁻¹' B, (1 : ℝ) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        ← (hT.iterate n).measure_preimage hB.nullMeasurableSet, measureReal_def]
    have hdiff : (ν.map (T^[n])).real B - μ.real B =
        ∫ x in T^[n] ⁻¹' B, (μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1) ∂μ := by
      rw [hmap_real, hμB, ← setIntegral_condExp hm_le hρ_int hTB,
        ← integral_sub integrable_condExp.integrableOn (integrable_const (1 : ℝ)).integrableOn]
    have hnorm : ∫ x, ‖μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1‖ ∂μ =
        (eLpNorm (μ[ρ | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ 1) 1 μ).toReal := by
      have hasm : AEStronglyMeasurable
          (fun x ↦ μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1) μ :=
        (integrable_condExp.sub (integrable_const 1)).aestronglyMeasurable
      rw [integral_norm_eq_lintegral_eNorm hasm]
      exact congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm hasm).symm
    calc |(ν.map (T^[n])).real B - μ.real B|
        = ‖∫ x in T^[n] ⁻¹' B, (μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1) ∂μ‖ := by
          rw [hdiff, Real.norm_eq_abs]
      _ ≤ ∫ x in T^[n] ⁻¹' B, ‖μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖μ[ρ | MeasurableSpace.comap (T^[n]) mX] x - 1‖ ∂μ :=
          setIntegral_le_integral (integrable_condExp.sub (integrable_const 1)).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = (eLpNorm (μ[ρ | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ 1) 1 μ).toReal := hnorm
      _ < ε := by
          have hNn := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hNn
          exact hNn
  tfae_have 3 → 4 := by
    intro hmap A hA ε hε
    by_cases hμA : μ A = 0
    · refine ⟨0, fun n _ B _ ↦ ?_⟩
      have h0 : μ (T^[n] ⁻¹' B ∩ A) = 0 := measure_mono_null inter_subset_right hμA
      simpa [measureReal_def, hμA, h0] using hε
    · have hcond_prob : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hμA
      obtain ⟨N, hN⟩ := hmap (μ[|A]) hcond_prob cond_absolutelyContinuous ε hε
      refine ⟨N, fun n hn B hB ↦ ?_⟩
      have hN' := hN n hn hB
      have hμA_pos : 0 < μ.real A := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos hμA (measure_ne_top μ A)
      have hμA_le : μ.real A ≤ 1 := by
        rw [← probReal_univ (μ := μ)]
        exact measureReal_mono (subset_univ A)
      have hcond_real : (μ[|A].map (T^[n])).real B =
          (μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) := by
        rw [measureReal_def, Measure.map_apply (hT.measurable.iterate n) hB,
          cond_apply hA, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
          ← measureReal_def, Set.inter_comm A (T^[n] ⁻¹' B)]
      rw [hcond_real] at hN'
      have hmul : μ.real A * |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B| =
          |μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B * μ.real A| := by
        calc μ.real A * |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B|
            = |μ.real A| * |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B| := by
              rw [abs_of_pos hμA_pos]
          _ = |μ.real A * ((μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B)| :=
              (abs_mul _ _).symm
          _ = |μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B * μ.real A| := by
              rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hμA_pos.ne', one_mul, mul_comm (μ.real A)]
      rw [← hmul]
      calc μ.real A * |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B|
          ≤ 1 * |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B| := by gcongr
        _ = |(μ.real A)⁻¹ * μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B| := one_mul _
        _ < ε := hN'
  tfae_have 4 → 1 := by
    intro hunif
    refine isExact_prob_iff.mpr ⟨hT, fun A hA ↦ ?_⟩
    have hAm : MeasurableSet A := tailSigma_le T A hA
    rw [measurableSet_tailSigma_iff] at hA
    have hdiff_zero : |μ.real A - μ.real A * μ.real A| = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]
      obtain ⟨N, hN⟩ := hunif hAm ε hε
      obtain ⟨B, hB, hTB⟩ := hA N
      have hμB : μ.real B = μ.real A := by
        rw [measureReal_def, ← (hT.iterate N).measure_preimage hB.nullMeasurableSet, hTB,
          ← measureReal_def]
      have hinter : T^[N] ⁻¹' B ∩ A = A := by rw [hTB, inter_self]
      have hbd := (hN N le_rfl hB).le
      rwa [hinter, hμB] at hbd
    have hreal_sq : μ.real A * (1 - μ.real A) = 0 := by
      have h1 : μ.real A - μ.real A * μ.real A = 0 := abs_eq_zero.mp hdiff_zero
      linarith
    rcases mul_eq_zero.mp hreal_sq with h0 | h1
    · left
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ A)
    · right
      have hr : μ.real A = 1 := by linarith
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hr
  tfae_finish

/-- Probability-space equivalence between exactness and $L^1$ convergence of conditional
expectations $\mu[f \mid T^{-n}\mathcal{B}] \to \int f\,d\mu$. -/
theorem MeasurePreserving.isExact_iff_tendsto_eLpNorm_condExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsExact T μ ↔
      ∀ f : X → ℝ, Integrable f μ →
        Tendsto (fun n : ℕ ↦
          eLpNorm (μ[f | MeasurableSpace.comap (T^[n]) mX] - fun _ ↦ ∫ x, f x ∂μ) 1 μ)
          atTop (𝓝 0) :=
  hT.isExact_tfae.out 1 2

/-- Probability-space equivalence between exactness and uniform total-variation convergence of
pushforwards $(T^n)_* \nu \to \mu$ for all $\nu \ll \mu$. -/
theorem MeasurePreserving.isExact_iff_tendsto_map_measureReal_of_ac [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsExact T μ ↔
      ∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ μ →
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set X⦄, MeasurableSet B →
          |(ν.map (T^[n])).real B - μ.real B| < ε :=
  hT.isExact_tfae.out 1 3

/-- Probability-space equivalence between exactness and uniform mixing over the second set. -/
theorem MeasurePreserving.isExact_iff_tendsto_uniform_measureReal_inter [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsExact T μ ↔
      ∀ ⦃A : Set X⦄, MeasurableSet A →
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ⦃B : Set X⦄, MeasurableSet B →
          |μ.real (T^[n] ⁻¹' B ∩ A) - μ.real B * μ.real A| < ε :=
  hT.isExact_tfae.out 1 4

/-- **Rokhlin forward-image characterization of exactness.** On a probability space `(X, μ)`, if
`T` is measure-preserving and maps measurable sets to measurable sets along iterates, then `T` is
exact if and only if `μ (T^[n] '' A) → 1` for every measurable set `A` with `μ A ≠ 0`. -/
theorem isExact_iff_tendsto_measure_image_eq_one [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (himg : ∀ (n : ℕ) ⦃A : Set X⦄, MeasurableSet A → MeasurableSet (T^[n] '' A)) :
    IsExact T μ ↔
      ∀ ⦃A : Set X⦄, MeasurableSet A → μ A ≠ 0 →
        Tendsto (fun n : ℕ ↦ μ (T^[n] '' A)) atTop (𝓝 1) := by
  rw [isExact_prob_iff]
  refine ⟨fun ⟨_, hEx⟩ A hA hμA ↦ ?_, fun hlim ↦ ⟨hT, fun A hA ↦ ?_⟩⟩
  · let E : ℕ → Set X := fun n ↦ T^[n] ⁻¹' (T^[n] '' A)
    have hE_mono : Monotone E := by
      intro m n hmn x hx
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      change T^[m + k] x ∈ T^[m + k] '' A
      obtain ⟨a, ha, hax⟩ := hx
      refine ⟨a, ha, ?_⟩
      rw [Nat.add_comm m k, Function.iterate_add_apply, Function.iterate_add_apply, hax]
    have hU_tail : MeasurableSet[tailSigma T] (⋃ n : ℕ, E n) := by
      rw [measurableSet_tailSigma_iff]
      intro k
      have hk_eq : (⋃ n : ℕ, E n) = ⋃ n : ℕ, E (n + k) := by
        ext x
        simp only [mem_iUnion]
        exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hE_mono (Nat.le_add_right n k) hn⟩,
          fun ⟨n, hn⟩ ↦ ⟨n + k, hn⟩⟩
      refine ⟨⋃ n : ℕ, T^[n] ⁻¹' (T^[n + k] '' A), ?_, ?_⟩
      · exact MeasurableSet.iUnion fun n ↦ (hT.measurable.iterate n) (himg (n + k) hA)
      · rw [hk_eq, preimage_iUnion]
        congr 1
        ext n x
        simp only [E, mem_preimage, ← Function.iterate_add_apply]
    have hU_ne0 : μ (⋃ n : ℕ, E n) ≠ 0 := fun h0 ↦ hμA <|
      measure_mono_null ((subset_preimage_image (T^[0]) A).trans (subset_iUnion E 0)) h0
    have hU_one : μ (⋃ n : ℕ, E n) = 1 := (hEx hU_tail).resolve_left hU_ne0
    have hmeas_eq : ∀ n : ℕ, μ (T^[n] '' A) = μ (E n) := fun n ↦
      ((hT.iterate n).measure_preimage (himg n hA).nullMeasurableSet).symm
    simp_rw [hmeas_eq]
    exact hU_one ▸ tendsto_measure_iUnion_atTop hE_mono
  · by_cases hμA : μ A = 0
    · exact Or.inl hμA
    · right
      have hlimA := hlim (tailSigma_le T A hA) hμA
      rw [measurableSet_tailSigma_iff] at hA
      have hle : ∀ n : ℕ, μ (T^[n] '' A) ≤ μ A := fun n ↦ by
        obtain ⟨B, hB, hTB⟩ := hA n
        have himg_sub : T^[n] '' A ⊆ B := by
          rintro _ ⟨x, hx, rfl⟩
          have : x ∈ T^[n] ⁻¹' B := by rwa [hTB]
          exact this
        calc μ (T^[n] '' A) ≤ μ B := measure_mono himg_sub
          _ = μ (T^[n] ⁻¹' B) := ((hT.iterate n).measure_preimage hB.nullMeasurableSet).symm
          _ = μ A := by rw [hTB]
      exact le_antisymm ((measure_mono (subset_univ A)).trans_eq measure_univ)
        (le_of_tendsto' hlimA hle)

/-- **Exactness implies strong mixing** on any finite measure space. -/
theorem IsExact.isStronglyMixing (hT : IsExact T μ) : IsStronglyMixing T μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  refine isStronglyMixing_iff.mpr ⟨this, hT.measurePreserving, fun A B hA hB ↦ ?_⟩
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  let c : ℝ≥0∞ := (μ Set.univ)⁻¹
  have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)
  have hc_ne_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr (NeZero.ne _)
  let μ' : Measure X := c • μ
  have hp' : IsProbabilityMeasure μ' :=
    ⟨by simp [μ', c, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top μ Set.univ)]⟩
  have hT' : IsExact T μ' := hT.smul_measure hc_ne_top
  have hunif := hT'.measurePreserving.isExact_iff_tendsto_uniform_measureReal_inter.mp hT'
  have hμ_pos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ Set.univ)
  have hreal' : ∀ s : Set X, μ'.real s = (μ.real Set.univ)⁻¹ * μ.real s := fun s ↦ by
    simp [μ', c, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif hB (ε / (μ.real Set.univ) ^ 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbd := hN n hn hA
  rw [hreal', hreal', hreal'] at hbd
  have hmul : (μ.real Set.univ) ^ 2 *
      |(μ.real Set.univ)⁻¹ * μ.real (T^[n] ⁻¹' A ∩ B) -
        ((μ.real Set.univ)⁻¹ * μ.real A) * ((μ.real Set.univ)⁻¹ * μ.real B)| =
      |μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ - μ.real A * μ.real B| := by
    rw [← abs_of_pos (sq_pos_of_pos hμ_pos), ← abs_mul]
    congr 1
    have hne : μ.real Set.univ ≠ 0 := hμ_pos.ne'
    field_simp [hne]
  rw [Real.dist_eq, ← hmul]
  calc (μ.real Set.univ) ^ 2 *
        |(μ.real Set.univ)⁻¹ * μ.real (T^[n] ⁻¹' A ∩ B) -
          ((μ.real Set.univ)⁻¹ * μ.real A) * ((μ.real Set.univ)⁻¹ * μ.real B)|
      < (μ.real Set.univ) ^ 2 * (ε / (μ.real Set.univ) ^ 2) := by
        exact mul_lt_mul_of_pos_left hbd (sq_pos_of_pos hμ_pos)
    _ = ε := mul_div_cancel₀ ε (sq_pos_of_pos hμ_pos).ne'

/-- Every exact transformation is weakly mixing. -/
theorem IsExact.isWeaklyMixing (hT : IsExact T μ) : IsWeaklyMixing T μ :=
  hT.isStronglyMixing.isWeaklyMixing

/-- Every exact transformation is ergodic. -/
theorem IsExact.ergodic (hT : IsExact T μ) : Ergodic T μ :=
  hT.isStronglyMixing.ergodic

/-- Every positive iterate `T^[m]` (`1 ≤ m`) of an exact transformation is ergodic. -/
theorem IsExact.ergodic_iterate (hT : IsExact T μ) {m : ℕ} (hm : 1 ≤ m) :
    Ergodic (T^[m]) μ :=
  (hT.iterate hm).ergodic

/-- Every exact transformation is totally ergodic. -/
theorem IsExact.isTotallyErgodic (hT : IsExact T μ) : IsTotallyErgodic T μ :=
  isTotallyErgodic_iff.mpr fun _ hm ↦ hT.ergodic_iterate hm

/-- Contrapositive non-exactness criterion: if some positive iterate `T^[m]` (`1 ≤ m`) fails to
be ergodic, then `T` is not exact. -/
theorem not_isExact_of_not_ergodic_iterate {m : ℕ} (hm : 1 ≤ m) (h : ¬ Ergodic (T^[m]) μ) :
    ¬ IsExact T μ :=
  fun hEx ↦ h (hEx.ergodic_iterate hm)

/-- Non-exactness criterion from an almost-invariant measurable set for a positive iterate `T^[m]`
(`1 ≤ m`) having neither null measure nor null complement. -/
theorem not_isExact_of_iterate_preimage_ae_eq {m : ℕ} (hm : 1 ≤ m)
    {A : Set X} (hA : MeasurableSet A) (hinv : T^[m] ⁻¹' A =ᵐ[μ] A)
    (h0 : μ A ≠ 0) (hc0 : μ Aᶜ ≠ 0) : ¬ IsExact T μ := by
  refine not_isExact_of_not_ergodic_iterate hm fun herg ↦ ?_
  rcases herg.measure_self_or_compl_eq_zero hA.nullMeasurableSet hinv with hA0 | hAc0
  · exact h0 hA0
  · exact hc0 hAc0

/-- **Almost-everywhere factor descent of exactness.** If `T` is exact for `μ`, `S` preserves `ν`,
`φ` preserves `μ` to `ν`, and `φ ∘ T =ᵐ[μ] S ∘ φ`, then `S` is exact for `ν`. -/
theorem MeasurePreserving.isExact_of_ae_semiconj {φ : X → Y} (hφ : MeasurePreserving φ μ ν)
    (hT : IsExact T μ) (hS : MeasurePreserving S ν ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsExact S ν := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν :=
    ⟨by rw [← hφ.map_eq, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ]
        exact measure_lt_top μ Set.univ⟩
  refine ⟨this, hS, fun A hA ↦ ?_⟩
  have hAm : MeasurableSet A := tailSigma_le S A hA
  have hpreA_m : MeasurableSet (φ ⁻¹' A) := hφ.measurable hAm
  rw [measurableSet_tailSigma_iff] at hA
  have hpre_ae : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ φ ⁻¹' A =ᵐ[μ] T^[n] ⁻¹' B := by
    intro n
    obtain ⟨B, hB, hSB⟩ := hA n
    refine ⟨φ ⁻¹' B, hφ.measurable hB, ?_⟩
    have hiter := hT.measurePreserving.ae_semiconj_iterate hsemi n
    filter_upwards [hiter] with x hx
    rw [mem_preimage, mem_preimage, mem_preimage, show φ (T^[n] x) = S^[n] (φ x) from hx, ← hSB]
    rfl
  rcases hT.ae_empty_or_univ_of_forall_ae_eq_preimage hpreA_m hpre_ae with h0 | hc0
  · left; rwa [hφ.measure_preimage hAm.nullMeasurableSet] at h0
  · right; rwa [← preimage_compl, hφ.measure_preimage hAm.compl.nullMeasurableSet] at hc0

/-- Exactness is invariant under conjugation by a measure-preserving measurable equivalence. -/
theorem MeasurePreserving.isExact_conjugate_iff {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν)
    (hT : MeasurePreserving T μ μ) :
    IsExact (e ∘ T ∘ e.symm) ν ↔ IsExact T μ := by
  have hmp_conj : MeasurePreserving (e ∘ T ∘ e.symm) ν ν := (he.comp hT).comp (he.symm e)
  refine ⟨fun hEx ↦ ?_, fun hEx ↦ ?_⟩
  · refine (he.symm e).isExact_of_ae_semiconj hEx hT (Eventually.of_forall fun y ↦ ?_)
    simp [Function.comp_apply]
  · refine he.isExact_of_ae_semiconj hEx hmp_conj (Eventually.of_forall fun x ↦ ?_)
    simp [Function.comp_apply]

/-- Exactness is invariant under mod-0 measurable isomorphism
(`MeasureTheory.IsMeasurablyIsomorphic`). -/
theorem IsMeasurablyIsomorphic.isExact_iff (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) (h : IsMeasurablyIsomorphic T μ S ν) :
    IsExact T μ ↔ IsExact S ν := by
  rw [isMeasurablyIsomorphic_iff] at h
  rcases h with ⟨φ, ψ, hφ, hψ, _, _, hφT, hψS⟩
  exact ⟨fun hTe ↦ hφ.isExact_of_ae_semiconj hTe hS hφT,
    fun hSe ↦ hψ.isExact_of_ae_semiconj hSe hT hψS⟩

end CharacterizationsAndHierarchy

end MeasureTheory

namespace MeasurableEquiv

section

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An invertible measurable equivalence `e : X ≃ᵐ X` on a measure space admitting a measurable
set `A` with `μ A ≠ 0` and `μ Aᶜ ≠ 0` cannot be exact. -/
theorem not_isExact_of_exists_measurableSet (e : X ≃ᵐ X)
    (hA : ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) : ¬ IsExact (e : X → X) μ := by
  intro hEx
  obtain ⟨A, hAm, h0, hc0⟩ := hA
  have hAtail : MeasurableSet[tailSigma (e : X → X)] A := by rwa [e.tailSigma_eq]
  rcases hEx.measure_self_or_compl_eq_zero hAtail with h | h
  · exact h0 h
  · exact hc0 h

end

end MeasurableEquiv

namespace MeasureTheory

/-! ### 3. Knopp–Rokhlin covering criteria and uniqueness of invariant AC measures -/

section CoveringAndUniqueness

variable {X : Type*} [mX : MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- **Knopp–Rokhlin covering criterion for exactness.** Let `T` preserve a probability measure `μ`.
If there exists `c > 0` such that every measurable set `E` of positive measure can be approximated
with relative error `≤ ε` inside some measurable set `I` of positive measure satisfying the
expansion-mixing lower bound `c * μ.real I * μ.real D ≤ μ.real (I ∩ T^[n] ⁻¹' D)`, then `T` is
exact for `μ`. -/
theorem isExact_of_covering [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (c : ℝ) (hc : 0 < c)
    (hcov : ∀ ⦃E : Set X⦄, MeasurableSet E → μ E ≠ 0 → ∀ ε > 0,
      ∃ (n : ℕ) (I : Set X), MeasurableSet I ∧ 0 < μ.real I ∧
        μ.real (I \ E) ≤ ε * μ.real I ∧
        ∀ ⦃D : Set X⦄, MeasurableSet D → c * μ.real I * μ.real D ≤ μ.real (I ∩ T^[n] ⁻¹' D)) :
    IsExact T μ := by
  refine isExact_prob_iff.mpr ⟨hT, fun B hB ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hB0, hB1⟩
  have hBc0 : μ Bᶜ ≠ 0 := by rwa [ne_eq, prob_compl_eq_zero_iff (tailSigma_le T B hB)]
  have hBm : MeasurableSet B := tailSigma_le T B hB
  have hBreal : 0 < μ.real B := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  obtain ⟨n, I, _, hI_pos, hI_err, hI_mix⟩ :=
    hcov hBm.compl hBc0 ((c * μ.real B) / 2) (by positivity)
  rw [measurableSet_tailSigma_iff] at hB
  obtain ⟨D, hD, hTD⟩ := hB n
  have hμD : μ.real D = μ.real B := by
    rw [measureReal_def, ← (hT.iterate n).measure_preimage hD.nullMeasurableSet, hTD,
      ← measureReal_def]
  have hI_diff : I \ Bᶜ = I ∩ T^[n] ⁻¹' D := by
    rw [hTD]
    ext x
    simp [mem_inter_iff]
  have hlow : c * μ.real I * μ.real B ≤ ((c * μ.real B) / 2) * μ.real I := by
    calc c * μ.real I * μ.real B
        = c * μ.real I * μ.real D := by rw [hμD]
      _ ≤ μ.real (I ∩ T^[n] ⁻¹' D) := hI_mix hD
      _ = μ.real (I \ Bᶜ) := by rw [hI_diff]
      _ ≤ ((c * μ.real B) / 2) * μ.real I := hI_err
  linarith [mul_pos hc (mul_pos hI_pos hBreal)]

/-- **Generating set-semiring covering criterion for exactness.** If `C` is a set-semiring
generating the ambient $\sigma$-algebra and covering `(X, μ)` modulo null sets, and there is `c > 0`
such that every `J ∈ C` with `0 < μ.real J` admits `n : ℕ` with
`c * μ.real J * μ.real D ≤ μ.real (J ∩ T^[n] ⁻¹' D)` for all measurable `D`, then `T` is exact for
`μ`. -/
theorem isExact_of_generateFrom_isSetSemiring [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {C : Set (Set X)} (hC : IsSetSemiring C)
    (hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hm : mX = MeasurableSpace.generateFrom C) (c : ℝ) (hc : 0 < c)
    (hJ : ∀ ⦃J : Set X⦄, J ∈ C → 0 < μ.real J →
      ∃ n : ℕ, ∀ ⦃D : Set X⦄, MeasurableSet D →
        c * μ.real J * μ.real D ≤ μ.real (J ∩ T^[n] ⁻¹' D)) :
    IsExact T μ := by
  refine isExact_of_covering hT c hc fun E hE hμE ε hε ↦ ?_
  have hE_pos : 0 < μ.real E := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμE (measure_ne_top μ E)
  let η : ℝ := (min ε 1 * μ.real E) / 4
  have hη : 0 < η := by positivity
  obtain ⟨A, hAC, hEA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    hC hC_cov hm hE (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨P, hPC⟩ := hC.mem_supClosure_iff.mp hAC
  have hEA_real : μ.real (symmDiff E A) ≤ η :=
    symmDiff_comm E A ▸ ENNReal.toReal_le_of_le_ofReal hη.le hEA.le
  have hA_diff_E : μ.real (A \ E) ≤ η :=
    (measureReal_mono (subset_union_right : A \ E ⊆ symmDiff E A)).trans hEA_real
  have hE_diff_A : μ.real (E \ A) ≤ η :=
    (measureReal_mono (subset_union_left : E \ A ⊆ symmDiff E A)).trans hEA_real
  have hA_low : μ.real E / 2 ≤ μ.real A := by
    have hsub : E ⊆ A ∪ (E \ A) := fun x hx ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hx, hxA⟩
    have hle : μ.real E ≤ μ.real A + μ.real (E \ A) :=
      (measureReal_mono hsub).trans (measureReal_union_le A (E \ A))
    have hη_le : η ≤ μ.real E / 4 := by
      have : min ε 1 ≤ 1 := min_le_right ε 1
      dsimp only [η]; nlinarith
    linarith
  have hC_meas : ∀ ⦃J : Set X⦄, J ∈ C → MeasurableSet J := fun _ hJC ↦
    hm ▸ MeasurableSpace.measurableSet_generateFrom hJC
  have hA_eq : A = ⋃ J ∈ P.parts, J := by
    simpa only [Finset.sup_eq_iSup, iSup_eq_iUnion, id_eq] using P.sup_parts.symm
  have hA_real : μ.real A = ∑ J ∈ P.parts, μ.real J :=
    (congrArg μ.real hA_eq).trans
      (measureReal_biUnion_finset P.supIndep.pairwiseDisjoint fun J hJP ↦ hC_meas (hPC hJP))
  have hAE_eq : A \ E = ⋃ J ∈ P.parts, (J \ E) := by
    ext x
    simp [hA_eq]
    tauto
  have hAE_real : μ.real (A \ E) = ∑ J ∈ P.parts, μ.real (J \ E) := by
    rw [hAE_eq]
    refine measureReal_biUnion_finset ?_ fun J hJP ↦ (hC_meas (hPC hJP)).diff hE
    intro J₁ hJ₁ J₂ hJ₂ hne
    exact (P.supIndep.pairwiseDisjoint hJ₁ hJ₂ hne).mono sdiff_subset sdiff_subset
  have hsum_lt : ∑ J ∈ P.parts, μ.real (J \ E) < ∑ J ∈ P.parts, ε * μ.real J := by
    rw [← hAE_real, ← Finset.mul_sum, ← hA_real]
    have h2 : min ε 1 ≤ ε := min_le_left ε 1
    have h3 : (min ε 1 * μ.real E) / 4 < ε * (μ.real E / 2) := by
      have : min ε 1 * μ.real E ≤ ε * μ.real E := mul_le_mul_of_nonneg_right h2 hE_pos.le
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      nlinarith
    have h4 : ε * (μ.real E / 2) ≤ ε * μ.real A := mul_le_mul_of_nonneg_left hA_low hε.le
    dsimp only [η] at hA_diff_E
    linarith
  obtain ⟨J, hJP, hJlt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hJ_pos : 0 < μ.real J := by
    by_contra hle
    have hJ0 : μ.real J = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    have hJE0 : μ.real (J \ E) = 0 :=
      le_antisymm ((measureReal_mono sdiff_subset).trans_eq hJ0) measureReal_nonneg
    rw [hJ0, hJE0, mul_zero] at hJlt
    exact lt_irrefl 0 hJlt
  obtain ⟨n, hn⟩ := hJ (hPC hJP) hJ_pos
  exact ⟨n, J, hC_meas (hPC hJP), hJ_pos, hJlt.le, hn⟩

/-- **Uniqueness of invariant absolutely continuous probability measures (exact case).** If `T`
is exact with respect to a probability measure `μ`, then `μ` is the unique `T`-invariant probability
measure absolutely continuous with respect to `μ`. -/
theorem IsExact.eq_of_absolutelyContinuous [IsProbabilityMeasure μ] (hT : IsExact T μ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν) (hνμ : ν ≪ μ) :
    ν = μ :=
  hT.ergodic.eq_of_absolutelyContinuous hν hνμ

/-- If `T` is exact with respect to a probability measure `μ` and `ν ≪ μ` is a `T`-invariant
probability measure, then `ν.rnDeriv μ` equals `1` almost everywhere. -/
theorem IsExact.rnDeriv_ae_eq_one [IsProbabilityMeasure μ] (hT : IsExact T μ)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : MeasurePreserving T ν ν) (hνμ : ν ≪ μ) :
    ν.rnDeriv μ =ᵐ[μ] 1 := by
  rw [hT.eq_of_absolutelyContinuous hν hνμ]
  exact Measure.rnDeriv_self μ

/-- Any finite-measure-preserving transformation `T` for a measure `μ ≪ λ` is ergodic whenever
every strictly `T`-invariant measurable set is `λ`-null or `λ`-conull. -/
theorem ergodic_of_forall_preimage_eq_of_absolutelyContinuous {lam : Measure X}
    (hlam : ∀ ⦃A : Set X⦄, MeasurableSet A → T ⁻¹' A = A → lam A = 0 ∨ lam Aᶜ = 0)
    (hμ : MeasurePreserving T μ μ) (hμ_ac : μ ≪ lam) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq hμ fun A hA hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  rcases hlam hA hinv with h0 | hc0
  · exact Or.inl (ae_eq_empty.mpr (hμ_ac h0))
  · exact Or.inr (ae_eq_univ.mpr (hμ_ac hc0))

private lemma measurableSet_tendsto_birkhoffAverage {T : X → X} (hT : Measurable T)
    {f : X → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {x : X | Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)} := by
  have hmeas_n : ∀ n : ℕ, Measurable (birkhoffAverage ℝ T f n) := fun n ↦ by
    change Measurable (fun x ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (T^[k] x))
    exact (Finset.measurable_sum _ fun k _ ↦ hf.comp (hT.iterate k)).const_smul (n : ℝ)⁻¹
  have heq : {x : X | Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n),
        {x : X | |birkhoffAverage ℝ T f n x - c| < 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Metric.tendsto_atTop, Real.dist_eq]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ hN n hn⟩
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ ?_
  exact (continuous_abs.measurable.comp ((hmeas_n n).sub measurable_const)) measurableSet_Iio

omit mX in
private lemma preimage_tendsto_birkhoffAverage_indicator {T : X → X} (B : Set X) (c : ℝ) :
    T ⁻¹' {x : X | Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (B.indicator 1) n x) atTop (𝓝 c)} =
      {x : X | Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (B.indicator 1) n x) atTop (𝓝 c)} := by
  classical
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  have hbdd : Bornology.IsBounded (Set.range (B.indicator (1 : X → ℝ))) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, Set.forall_mem_range.mpr fun y ↦ ?_⟩
    by_cases hy : y ∈ B <;> simp [hy]
  have hdiff := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hbdd T x
  constructor
  · intro hTx
    have h0 := hTx.sub hdiff
    simpa only [sub_sub_cancel, sub_zero] using h0
  · intro hx
    have h0 := hdiff.add hx
    simpa only [sub_add_cancel, zero_add] using h0

/-- **Uniqueness of invariant probability measures absolutely continuous with respect to a
quasi-ergodic reference measure.** If `lam : Measure X` (not necessarily finite or `T`-invariant)
gives measure `0` or `0`-complement to every strictly `T`-invariant measurable set, then any two
`T`-invariant probability measures `μ₁, μ₂ ≪ lam` must be equal. -/
theorem eq_of_forall_preimage_eq_of_absolutelyContinuous {lam : Measure X}
    (hlam : ∀ ⦃A : Set X⦄, MeasurableSet A → T ⁻¹' A = A → lam A = 0 ∨ lam Aᶜ = 0)
    {μ₁ μ₂ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : MeasurePreserving T μ₁ μ₁) (hμ₂ : MeasurePreserving T μ₂ μ₂)
    (hμ₁_ac : μ₁ ≪ lam) (hμ₂_ac : μ₂ ≪ lam) : μ₁ = μ₂ := by
  have hErg₁ : Ergodic T μ₁ := ergodic_of_forall_preimage_eq_of_absolutelyContinuous hlam hμ₁ hμ₁_ac
  have hErg₂ : Ergodic T μ₂ := ergodic_of_forall_preimage_eq_of_absolutelyContinuous hlam hμ₂ hμ₂_ac
  ext B hB
  by_contra hne
  have hreal_ne : μ₁.real B ≠ μ₂.real B := fun h ↦ hne <| by
    rwa [measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ B) (measure_ne_top μ₂ B)] at h
  let E : Set X :=
    {x : X | Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (B.indicator 1) n x) atTop (𝓝 (μ₁.real B))}
  have hEm : MeasurableSet E :=
    measurableSet_tendsto_birkhoffAverage hμ₁.measurable
      (measurable_const.indicator hB) (μ₁.real B)
  have hEinv : T ⁻¹' E = E := preimage_tendsto_birkhoffAverage_indicator B (μ₁.real B)
  have hμ₁_E : ∀ᵐ x ∂μ₁, x ∈ E := hErg₁.ae_tendsto_birkhoffAverage_indicator_prob hB
  have hμ₂_notE : ∀ᵐ x ∂μ₂, x ∉ E := by
    filter_upwards [hErg₂.ae_tendsto_birkhoffAverage_indicator_prob hB] with x hx hxE
    exact hreal_ne (tendsto_nhds_unique hxE hx)
  rcases hlam hEm hEinv with h0 | hc0
  · have hE0 : μ₁ E = 0 := hμ₁_ac h0
    have hE1 : μ₁ E = 1 :=
      (prob_compl_eq_zero_iff hEm).mp (ae_iff.mp (by simpa only [not_not] using hμ₁_E))
    rw [hE0] at hE1
    exact zero_ne_one hE1
  · have hEc0 : μ₂ Eᶜ = 0 := hμ₂_ac hc0
    have hE0 : μ₂ E = 0 := by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hμ₂_notE
    have hE1 : μ₂ E = 1 := (prob_compl_eq_zero_iff hEm).mp hEc0
    rw [hE0] at hE1
    exact zero_ne_one hE1

/-- Finite-measure version of `eq_of_forall_preimage_eq_of_absolutelyContinuous`: any two finite
`T`-invariant measures `μ₁, μ₂ ≪ lam` of equal total mass coincide whenever every strictly
`T`-invariant measurable set is `lam`-null or `lam`-conull. -/
theorem eq_of_forall_preimage_eq_of_absolutelyContinuous_of_univ_eq {lam : Measure X}
    (hlam : ∀ ⦃A : Set X⦄, MeasurableSet A → T ⁻¹' A = A → lam A = 0 ∨ lam Aᶜ = 0)
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁]
    (hμ₁ : MeasurePreserving T μ₁ μ₁) (hμ₂ : MeasurePreserving T μ₂ μ₂)
    (hμ₁_ac : μ₁ ≪ lam) (hμ₂_ac : μ₂ ≪ lam) (huniv : μ₁ Set.univ = μ₂ Set.univ) :
    μ₁ = μ₂ := by
  by_cases h0 : μ₁ Set.univ = 0
  · have h1 : μ₁ = 0 := Measure.measure_univ_eq_zero.mp h0
    have h2 : μ₂ = 0 := Measure.measure_univ_eq_zero.mp (huniv ▸ h0)
    rw [h1, h2]
  · let c : ℝ≥0∞ := (μ₁ Set.univ)⁻¹
    have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ₁ Set.univ)
    have hc_ne_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr h0
    have hp₁ : IsProbabilityMeasure (c • μ₁) :=
      ⟨by simp [c, ENNReal.inv_mul_cancel h0 (measure_ne_top μ₁ Set.univ)]⟩
    have hp₂ : IsProbabilityMeasure (c • μ₂) :=
      ⟨by simp [c, ← huniv, ENNReal.inv_mul_cancel h0 (measure_ne_top μ₁ Set.univ)]⟩
    have hμ₁_ac' : c • μ₁ ≪ lam := fun s hs ↦ by
      simp only [smul_apply, smul_eq_mul, hμ₁_ac hs, mul_zero]
    have hμ₂_ac' : c • μ₂ ≪ lam := fun s hs ↦ by
      simp only [smul_apply, smul_eq_mul, hμ₂_ac hs, mul_zero]
    have heq := eq_of_forall_preimage_eq_of_absolutelyContinuous hlam
      (hμ₁.smul_measure c) (hμ₂.smul_measure c) hμ₁_ac' hμ₂_ac'
    ext s hs
    have hse := congrArg (fun ν : Measure X ↦ ν s) heq
    simp only [smul_apply, smul_eq_mul] at hse
    exact (ENNReal.mul_right_inj hc_ne0 hc_ne_top).mp hse

end CoveringAndUniqueness

/-! ### 4. Exactness of one-sided Bernoulli shifts and circle endomorphisms -/

section BernoulliShift

variable {α : Type*} [MeasurableSpace α]

/-- **Exactness of one-sided shifts with independent coordinates.** Any shift-invariant probability
measure on `ℕ → α` whose coordinate evaluations are mutually independent is exact for
`TauCeti.Probability.shift α`. -/
theorem Measure.isExact_shift_of_iIndepFun {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (TauCeti.Probability.shift α) μ μ)
    (hindep : iIndepFun (fun k (x : ℕ → α) ↦ x k) μ) :
    IsExact (TauCeti.Probability.shift α) μ := by
  refine isExact_prob_iff.mpr ⟨hmp, fun A hA ↦ ?_⟩
  rw [tailSigma_def, ← TauCeti.Probability.pathTail_eq_iInf_comap_shift_iterate,
    TauCeti.Probability.pathTail_eq_tailProcess,
    TauCeti.Probability.tailProcess_eq_limsup] at hA
  exact ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun k ↦ (measurable_pi_apply k).comap_le) hindep.iIndep hA

/-- **Exactness of one-sided Bernoulli shifts.** For any probability measure `ρ` on a measurable
space `α`, the one-sided shift `TauCeti.Probability.shift α` is exact with respect to
`Measure.infinitePi (fun _ : ℕ ↦ ρ)`. -/
theorem Measure.isExact_shift_infinitePi_const (ρ : Measure α) [IsProbabilityMeasure ρ] :
    IsExact (TauCeti.Probability.shift α) (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
  have hshift : TauCeti.Probability.shift α = fun x n ↦ x (n + 1) := by
    funext x n; exact TauCeti.Probability.shift_apply x n
  have hmp : MeasurePreserving (TauCeti.Probability.shift α)
      (Measure.infinitePi fun _ : ℕ ↦ ρ) (Measure.infinitePi fun _ : ℕ ↦ ρ) := by
    refine ⟨TauCeti.Probability.measurable_shift, ?_⟩
    rw [hshift]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ρ) (add_left_injective 1)
  exact Measure.isExact_shift_of_iIndepFun hmp
    (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id)

end BernoulliShift

end MeasureTheory

namespace AddCircle

open MeasureTheory
open scoped Pointwise

section ExpandingCircle

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private lemma iterate_zsmul_apply (n : ℤ) (j : ℕ) (y : AddCircle T) :
    (fun z : AddCircle T ↦ n • z)^[j] y = (n ^ j) • y := by
  induction j with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, ← mul_zsmul, mul_comm n, ← pow_succ]

omit hT in
private lemma vadd_eq_self_of_preimage_iterate_zsmul {n : ℤ} {j : ℕ} {s t : Set (AddCircle T)}
    {u : AddCircle T} (hs : (fun y : AddCircle T ↦ n • y)^[j] ⁻¹' t = s)
    (hu : (n ^ j) • u = 0) : u +ᵥ s = s := by
  ext y
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, ← hs, Set.mem_preimage, Set.mem_preimage,
    iterate_zsmul_apply, iterate_zsmul_apply]
  have hneg : (n ^ j) • (-u +ᵥ y) = (n ^ j) • y := by
    rw [vadd_eq_add, smul_add, smul_neg, hu, neg_zero, zero_add]
  rw [hneg]

/-- **Exactness of integer multiplication on `AddCircle T` (Lebesgue volume).** For any integer
`n` with `1 < |n|`, the expanding circle endomorphism `y ↦ n • y` is exact with respect to
`volume` on `AddCircle T`. -/
theorem isExact_zsmul_volume {n : ℤ} (hn : 1 < |n|) :
    IsExact (fun y : AddCircle T ↦ n • y) (volume : Measure (AddCircle T)) := by
  refine isExact_of_isFiniteMeasure_iff.mpr
    ⟨(AddCircle.ergodic_zsmul (T := T) hn).toMeasurePreserving, fun s hs ↦ ?_⟩
  have hsm : MeasurableSet s := tailSigma_le (fun y : AddCircle T ↦ n • y) s hs
  rw [measurableSet_tailSigma_iff] at hs
  let u : ℕ → AddCircle T := fun j ↦ ↑((1 : ℝ) / (n.natAbs ^ j : ℕ) * T)
  have hnat : 1 < n.natAbs := by rwa [Int.abs_eq_natAbs, Nat.one_lt_cast] at hn
  have hu0 : ∀ j : ℕ, addOrderOf (u j) = n.natAbs ^ j := fun j ↦ by
    convert AddCircle.addOrderOf_div_of_gcd_eq_one (p := T) (m := 1)
      (pow_pos (pos_of_gt hnat) j) (Nat.gcd_one_left _)
    norm_cast
  have hnu : ∀ j : ℕ, (n ^ j) • u j = 0 := fun j ↦ by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hu0, Int.natCast_pow, Int.natCast_natAbs, ← abs_pow,
      abs_dvd]
  have hu1 : ∀ j : ℕ, (u j +ᵥ s : Set (AddCircle T)) =ᵐ[volume] s := fun j ↦ by
    obtain ⟨t, _, hst⟩ := hs j
    rw [vadd_eq_self_of_preimage_iterate_zsmul hst (hnu j)]
  have hu2 : Tendsto (addOrderOf ∘ u) atTop atTop := by
    simp only [Function.comp_def, hu0]
    exact tendsto_pow_atTop_atTop_of_one_lt hnat
  rcases AddCircle.ae_empty_or_univ_of_forall_vadd_ae_eq_self hsm.nullMeasurableSet hu1 hu2 with
    h0 | h1
  · exact Or.inl (ae_eq_empty.mp h0)
  · exact Or.inr (ae_eq_univ.mp h1)

/-- **Exactness of integer multiplication on `AddCircle T` (normalized Haar measure).** For any
integer `n` with `1 < |n|`, the expanding circle endomorphism `y ↦ n • y` is exact with respect to
`AddCircle.haarAddCircle`. -/
theorem isExact_zsmul_haarAddCircle {n : ℤ} (hn : 1 < |n|) :
    IsExact (fun y : AddCircle T ↦ n • y) (haarAddCircle : Measure (AddCircle T)) := by
  have hT_pos : 0 < ENNReal.ofReal T := ENNReal.ofReal_pos.mpr hT.out
  have hsmul : (haarAddCircle : Measure (AddCircle T)) =
      (ENNReal.ofReal T)⁻¹ • (volume : Measure (AddCircle T)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel hT_pos.ne' ENNReal.ofReal_ne_top, one_smul]
  rw [hsmul]
  exact (isExact_zsmul_volume hn).smul_measure (ENNReal.inv_ne_top.mpr hT_pos.ne')

/-- **Exactness of natural-number multiplication on `AddCircle T` (normalized Haar measure).** For
any `n : ℕ` with `1 < n`, `y ↦ n • y` is exact with respect to `AddCircle.haarAddCircle`. -/
theorem isExact_nsmul_haarAddCircle {n : ℕ} (hn : 1 < n) :
    IsExact (fun y : AddCircle T ↦ n • y) (haarAddCircle : Measure (AddCircle T)) := by
  have hz : (1 : ℤ) < |(n : ℤ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hn
  simpa only [natCast_zsmul] using isExact_zsmul_haarAddCircle (T := T) hz

/-- **Exactness of affine expanding maps on `AddCircle T`.** For any `n : ℕ` with `1 < n` and
any `x : AddCircle T`, the map `y ↦ n • y + x` is exact with respect to
`AddCircle.haarAddCircle`. -/
theorem isExact_nsmul_add_haarAddCircle {n : ℕ} (hn : 1 < n) (x : AddCircle T) :
    IsExact (fun y : AddCircle T ↦ n • y + x) (haarAddCircle : Measure (AddCircle T)) := by
  have hn1 : (n : ℤ) - 1 ≠ 0 := by omega
  obtain ⟨a, ha'⟩ := IsDivisibleBy.exists_div x hn1
  have ha : (n : ℤ) • a - a = x := by
    rw [sub_eq_add_neg]
    rwa [sub_zsmul, one_zsmul] at ha'
  let e : AddCircle T ≃ᵐ AddCircle T := MeasurableEquiv.addLeft (-a)
  have he : MeasurePreserving e haarAddCircle haarAddCircle :=
    measurePreserving_add_left haarAddCircle (-a)
  have hconj : (e : AddCircle T → AddCircle T) ∘ (fun y ↦ n • y) ∘ e.symm =
      fun y ↦ n • y + x := by
    ext y
    simp only [e, MeasurableEquiv.coe_addLeft, MeasurableEquiv.symm_addLeft,
      Function.comp_apply, neg_neg]
    change -a + n • (a + y) = n • y + x
    rw [← natCast_zsmul, smul_add]
    calc -a + ((n : ℤ) • a + (n : ℤ) • y)
        = (n : ℤ) • y + ((n : ℤ) • a - a) := by abel
      _ = n • y + x := by rw [ha, natCast_zsmul]
  rw [← hconj]
  exact (he.isExact_conjugate_iff (isExact_nsmul_haarAddCircle hn).measurePreserving).mpr
    (isExact_nsmul_haarAddCircle hn)

/-- Left translation `(a + ·)` on `(AddCircle T, haarAddCircle)` is never exact. -/
theorem not_isExact_add_left_haarAddCircle (a : AddCircle T) :
    ¬ IsExact (fun y : AddCircle T ↦ a + y) (haarAddCircle : Measure (AddCircle T)) := by
  let A : Set (AddCircle T) := Metric.closedBall (0 : AddCircle T) (T / 4)
  have hAm : MeasurableSet A := measurableSet_closedBall
  have hA_pos : 0 < haarAddCircle A :=
    Metric.measure_closedBall_pos haarAddCircle 0 (by have := hT.out; positivity)
  have hAc_pos : 0 < haarAddCircle Aᶜ := by
    have hball : haarAddCircle A < 1 := by
      have hvol : volume A = ENNReal.ofReal (T / 2) := by
        rw [AddCircle.volume_closedBall, min_eq_right (by linarith [hT.out] : 2 * (T / 4) ≤ T)]
        ring_nf
      have hhaar : haarAddCircle A = (ENNReal.ofReal T)⁻¹ * ENNReal.ofReal (T / 2) := by
        rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hvol
        have hT0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT.out).ne'
        rw [← hvol, ← mul_assoc, ENNReal.inv_mul_cancel hT0 ENNReal.ofReal_ne_top, one_mul]
      rw [hhaar, ← ENNReal.ofReal_inv_of_pos hT.out,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.out.le)]
      have hmul : T⁻¹ * (T / 2) = 1 / 2 := by
        have hT0 : T ≠ 0 := hT.out.ne'
        field_simp [hT0]
      rw [hmul]
      exact ENNReal.ofReal_lt_one.mpr (by norm_num)
    rw [measure_compl hAm (measure_ne_top haarAddCircle A), measure_univ]
    exact tsub_pos_of_lt hball
  exact (MeasurableEquiv.addLeft a).not_isExact_of_exists_measurableSet
    ⟨A, hAm, hA_pos.ne', hAc_pos.ne'⟩

end ExpandingCircle

end AddCircle

/-! ### 5. Nontrivial separation witnesses -/

namespace MeasureTheory

section Witnesses

private lemma nontrivial_coord_zero_infinitePi_uniformBool (ι : Type*) (i₀ : ι) :
    ∃ A : Set (ι → Bool), MeasurableSet A ∧
      (Measure.infinitePi fun _ : ι ↦ uniformBoolMeasure) A ≠ 0 ∧
      (Measure.infinitePi fun _ : ι ↦ uniformBoolMeasure) Aᶜ ≠ 0 := by
  let P : Measure (ι → Bool) := Measure.infinitePi fun _ : ι ↦ uniformBoolMeasure
  let A : Set (ι → Bool) := (fun f : ι → Bool ↦ f i₀) ⁻¹' {true}
  have hAm : MeasurableSet A := measurable_pi_apply i₀ (measurableSet_singleton true)
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  have hPAc : P Aᶜ = (2 : ℝ≥0∞)⁻¹ := by
    have hAc : Aᶜ = (fun f : ι → Bool ↦ f i₀) ⁻¹' {false} := by
      ext f; dsimp [A]; cases f i₀ <;> simp
    rw [hAc, ← Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  exact ⟨A, hAm, by rw [hPA]; norm_num, by rw [hPAc]; norm_num⟩

/-- **Positive witness for exactness**: the one-sided fair binary Bernoulli shift on `ℕ → Bool`
is exact. -/
theorem isExact_shift_infinitePi_uniformBoolMeasure :
    IsExact (TauCeti.Probability.shift Bool)
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure) :=
  Measure.isExact_shift_infinitePi_const uniformBoolMeasure

/-- **Negative witness separating strong mixing from exactness**: the two-sided fair binary
Bernoulli shift `coordShift (· + (1 : ℤ))` on `ℤ → Bool` is strongly mixing yet not exact. -/
theorem not_isExact_coordShift_add_int_bool :
    ¬ IsExact (coordShift (α := Bool) (· + (1 : ℤ)))
      (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) := by
  let e : (ℤ → Bool) ≃ᵐ (ℤ → Bool) :=
    { toFun := coordShift (· + (1 : ℤ))
      invFun := coordShift (· - (1 : ℤ))
      left_inv := fun f ↦ by ext z; simp
      right_inv := fun f ↦ by ext z; simp
      measurable_toFun := measurable_coordShift _
      measurable_invFun := measurable_coordShift _ }
  exact e.not_isExact_of_exists_measurableSet (nontrivial_coord_zero_infinitePi_uniformBool ℤ 0)

/-- **Negative witness on `Bool`**: Boolean negation `Bool.not` on `(Bool, uniformBoolMeasure)`
is ergodic yet not exact. -/
theorem not_isExact_not_uniformBoolMeasure : ¬ IsExact Bool.not uniformBoolMeasure :=
  fun hEx ↦ not_isStronglyMixing_not_uniformBoolMeasure hEx.isStronglyMixing

/-- **Nontrivial witness for exactness**: on the nontrivial space `ℕ → Bool`, there exist a
probability measure `μ`, a measurable event `A` with `μ A ≠ 0` and `μ Aᶜ ≠ 0`, and an exact
transformation `T`. -/
theorem exists_nontrivial_isExact :
    ∃ (μ : Measure (ℕ → Bool)) (T : (ℕ → Bool) → (ℕ → Bool)),
      IsProbabilityMeasure μ ∧
        (∃ A : Set (ℕ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        IsExact T μ :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure, TauCeti.Probability.shift Bool,
    inferInstance, nontrivial_coord_zero_infinitePi_uniformBool ℕ 0,
    isExact_shift_infinitePi_uniformBoolMeasure⟩

/-- **Nontrivial separation of strong mixing from exactness**: on `ℤ → Bool`, the two-sided fair
binary Bernoulli shift is strongly mixing (hence weakly mixing, totally ergodic, and ergodic) yet
not exact. -/
theorem exists_nontrivial_isStronglyMixing_and_not_isExact :
    ∃ (μ : Measure (ℤ → Bool)) (T : (ℤ → Bool) → (ℤ → Bool)),
      IsProbabilityMeasure μ ∧
        (∃ A : Set (ℤ → Bool), MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        IsStronglyMixing T μ ∧ ¬ IsExact T μ :=
  ⟨Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure, coordShift (· + (1 : ℤ)),
    inferInstance, nontrivial_coord_zero_infinitePi_uniformBool ℤ 0,
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure fun n hn ↦ by
      simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn,
    not_isExact_coordShift_add_int_bool⟩

/-- **Nontrivial separation of ergodicity from exactness**: on `Bool`, `Bool.not` with
`uniformBoolMeasure` is ergodic yet not exact. -/
theorem exists_nontrivial_ergodic_and_not_isExact :
    ∃ (μ : Measure Bool) (T : Bool → Bool),
      IsProbabilityMeasure μ ∧
        (∃ A : Set Bool, MeasurableSet A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0) ∧
        Ergodic T μ ∧ ¬ IsExact T μ := by
  refine ⟨uniformBoolMeasure, Bool.not, inferInstance, ?_,
    ergodic_not_uniformBoolMeasure, not_isExact_not_uniformBoolMeasure⟩
  refine ⟨{true}, measurableSet_singleton true, ?_, ?_⟩
  · rw [uniformBoolMeasure_singleton]; norm_num
  · have hAc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hAc, uniformBoolMeasure_singleton]; norm_num

end Witnesses

end MeasureTheory
